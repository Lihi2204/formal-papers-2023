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

public import PaperLib.Analysis.Calculus.SymmetricDeriv.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.CentralDifference
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Directional Finite-Difference and Complex-Step Derivative Estimators

This module formalizes Sections 2.1, 3.1, and 3.2 of Akleman and Freed (`arXiv:2312.00228`),
covering one-dimensional and directional derivative estimators for real-valued functions on
$\mathbb{R}^n$:

1. **One-Dimensional Derivative Estimators (Section 2.1)**:
   - `centralDiff1D`: classical central finite-difference quotient
     $\frac{F(x_0 + h) - F(x_0 - h)}{2h}$ (`symmDiffQuot`), its convergence to $F'(x_0)$ as
     $h \to 0$, and its $O(h^2)$ truncation error bound under bounded third derivatives.
   - `squireTrappDeriv1D`: Squire–Trapp complex-step derivative estimator
     $\frac{\Im(F(x_0 + i h))}{h}$, its exactness on general real quadratics
     $F(z) = a z^2 + b z + c$ for every $h \ne 0$, its convergence to $F'(x_0)$ as $h \to 0$
     when $F(x_0) \in \mathbb{R}$, and its $O(h^2)$ truncation error bound under Schwarz-conjugate
     reflection and bounded third derivatives.
2. **Directional Derivative Estimators on $\mathbb{R}^n$ (Section 3.1)**:
   - `realToComplexVec`: canonical $\mathbb{R}$-linear embedding
     $\mathbb{R}^n \hookrightarrow \mathbb{C}^n$.
   - `dirCentralDiff`: directional central finite-difference quotient along a ray
     $\mathbf{p}_0 + t \vec{\mathbf{n}}$, antisymmetry in $\vec{\mathbf{n}}$, and convergence
     to $\langle \nabla F(\mathbf{p}_0), \vec{\mathbf{n}} \rangle$.
   - `dirSquireTrapp`: directional Squire–Trapp complex-step derivative
     $\frac{\Im(F(\mathbf{p}_0 + (ih)\vec{\mathbf{n}}))}{h}$, convergence to
     $\langle \nabla F(\mathbf{p}_0), \vec{\mathbf{n}} \rangle$, and exactness on general real
     quadratic forms.
3. **Bidirectional Line Complex-Step Derivative and Erratum Repair (Section 3.2)**:
   - `dirSquireTrappLineRaw` and `dirSquireTrappLineRaw_counterexample`: disproof of the plus-sign
     line formula printed in `Eq:SquireTrapp2`, which cancels the first-order derivative and
     yields $0$ on $F(z) = z_0$.
   - `dirSquireTrappLine`, `dirSquireTrappLine_eq_avg`, `tendsto_dirSquireTrappLine`, and
     `dirSquireTrappLine_quadratic`: repaired minus-sign bidirectional estimator averaging the
     two opposing-ray estimates of the directional derivative.

## Main declarations

- `Papers.arxiv_2312_00228.centralDiff1D`, `Papers.arxiv_2312_00228.tendsto_centralDiff1D`,
  `Papers.arxiv_2312_00228.abs_centralDiff1D_sub_le`
- `Papers.arxiv_2312_00228.squireTrappDeriv1D`,
  `Papers.arxiv_2312_00228.squireTrappDeriv1D_quadratic`,
  `Papers.arxiv_2312_00228.tendsto_squireTrappDeriv1D`,
  `Papers.arxiv_2312_00228.abs_squireTrappDeriv1D_sub_le`
- `Papers.arxiv_2312_00228.realToComplexVec`, `Papers.arxiv_2312_00228.dirCentralDiff`,
  `Papers.arxiv_2312_00228.dirSquireTrapp`,
  `Papers.arxiv_2312_00228.tendsto_dirCentralDiff`,
  `Papers.arxiv_2312_00228.tendsto_dirSquireTrapp`,
  `Papers.arxiv_2312_00228.dirSquireTrapp_quadratic`
- `Papers.arxiv_2312_00228.dirSquireTrappLineRaw`,
  `Papers.arxiv_2312_00228.dirSquireTrappLineRaw_counterexample`,
  `Papers.arxiv_2312_00228.dirSquireTrappLine`,
  `Papers.arxiv_2312_00228.tendsto_dirSquireTrappLine`

## Source correspondence

- `main.tex`:
  - Section 2.1 (lines 80–101): `centralDiff1D`, `tendsto_centralDiff1D`,
    `abs_centralDiff1D_sub_le`, `squireTrappDeriv1D`, `squireTrappDeriv1D_quadratic`,
    `tendsto_squireTrappDeriv1D`, `abs_squireTrappDeriv1D_sub_le`.
  - Section 3.1, `\label{Eq:Classical}` and `\label{Eq:SquireTrapp}` (lines 167–179):
    `rayPoint`, `dirCentralDiff`, `tendsto_dirCentralDiff`, `dirSquireTrapp`,
    `tendsto_dirSquireTrapp`, `dirSquireTrapp_quadratic`.
  - Section 3.2, `\label{Eq:SquireTrapp2}` (lines 181–189): `dirCentralDiff_neg_dir`,
    `dirSquireTrappLineRaw`, `dirSquireTrappLineRaw_counterexample`, `dirSquireTrappLine`,
    `dirSquireTrappLine_eq_avg`, `tendsto_dirSquireTrappLine`, `dirSquireTrappLine_quadratic`.

## Formalization Notes

- Section 3.2, Equation (3) (`\label{Eq:SquireTrapp2}`, `main.tex:187`) prints a plus sign between
  $\Im(F(\mathbf{p}_0 + \vec{\mathbf{n}}_k i h))$ and
  $\Im(F(\mathbf{p}_0 + (-\vec{\mathbf{n}}_k i h)))$. Because the directional derivative along
  $-\vec{\mathbf{n}}_k$ has opposite sign to that along $\vec{\mathbf{n}}_k$, summing the two
  terms cancels the first-order derivative (`dirSquireTrappLineRaw_counterexample`). Subtracting
  the second term (`dirSquireTrappLine`) recovers the true directional derivative as $h \to 0$
  (`tendsto_dirSquireTrappLine`).
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_00228

/-! ### 1. One-Dimensional Derivative Estimators (Section 2.1) -/

section OneDimEstimators

/-- Classical central finite-difference derivative estimator
$\frac{F(x_0 + h) - F(x_0 - h)}{2h}$ for a real function $F : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def centralDiff1D (F : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  symmDiffQuot F x₀ h

/-- Definitional unfolding of `centralDiff1D`. -/
theorem centralDiff1D_def (F : ℝ → ℝ) (x₀ h : ℝ) :
    centralDiff1D F x₀ h = symmDiffQuot F x₀ h :=
  rfl

/-- Pointwise evaluation of `centralDiff1D` as `(F (x₀ + h) - F (x₀ - h)) / (2 * h)`. -/
@[simp, grind =]
theorem centralDiff1D_apply (F : ℝ → ℝ) (x₀ h : ℝ) :
    centralDiff1D F x₀ h = (F (x₀ + h) - F (x₀ - h)) / (2 * h) := by
  rw [centralDiff1D_def, symmDiffQuot_apply, smul_eq_mul, inv_mul_eq_div]

/-- Convergence of the central finite-difference quotient `centralDiff1D F x₀ h` to $F'(x_0)$
as $h \to 0$ ($h \ne 0$) whenever $F$ has derivative $f'$ at $x_0$. -/
theorem tendsto_centralDiff1D {F : ℝ → ℝ} {x₀ f' : ℝ} (hF : HasDerivAt F f' x₀) :
    Tendsto (centralDiff1D F x₀) (𝓝[≠] 0) (𝓝 f') :=
  hF.hasSymmDerivAt

/-- Quantitative $O(h^2)$ truncation error bound for `centralDiff1D`: if the complexified lift
$t \mapsto (F(t) : \mathbb{C})$ has bounded derivatives up to order $3$ with bound $B \ge 0$ on
$[x_0 - |h|, x_0 + |h|]$ and $F$ has derivative $f'$ at $x_0$, then
$|D^{\mathrm{FD}}_h F(x_0) - f'| \le B h^2$ for every $h \ne 0$. -/
theorem abs_centralDiff1D_sub_le {F : ℝ → ℝ} {x₀ h B f' : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B)
    (hbd : CentralDifference.HasBoundedDerivsOn (x₀ - |h|) (x₀ + |h|) 3 B
      (fun t : ℝ ↦ (F t : ℂ)))
    (hF : HasDerivAt F f' x₀) :
    |centralDiff1D F x₀ h - f'| ≤ B * h ^ 2 := by
  have hFc : HasDerivAt (fun t : ℝ ↦ (F t : ℂ)) (f' : ℂ) x₀ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₀ hF).congr_deriv
      (by simp only [Complex.ofRealCLM_apply])
  have hbound := CentralDifference.norm_centralDiff1_sub_of_order3 hh hB hbd hFc
  have heq : CentralDifference.centralDiff1 (fun t : ℝ ↦ (F t : ℂ)) x₀ h - (f' : ℂ) =
      ((centralDiff1D F x₀ h - f' : ℝ) : ℂ) := by
    rw [CentralDifference.centralDiff1_apply, centralDiff1D_apply]
    push_cast
    rfl
  rwa [heq, Complex.norm_real, Real.norm_eq_abs] at hbound

/-- Squire–Trapp complex-step derivative estimator $\frac{\Im(F(x_0 + i h))}{h}$ for a complex
extension $F : \mathbb{C} \to \mathbb{C}$ at $x_0 \in \mathbb{R}$ with step $h \in \mathbb{R}$. -/
noncomputable def squireTrappDeriv1D (F : ℂ → ℂ) (x₀ h : ℝ) : ℝ :=
  (F ((x₀ : ℂ) + Complex.I * (h : ℂ))).im / h

/-- Definitional unfolding of `squireTrappDeriv1D`. -/
theorem squireTrappDeriv1D_def (F : ℂ → ℂ) (x₀ h : ℝ) :
    squireTrappDeriv1D F x₀ h = (F ((x₀ : ℂ) + Complex.I * (h : ℂ))).im / h :=
  rfl

/-- Pointwise evaluation of `squireTrappDeriv1D`. -/
@[simp, grind =]
theorem squireTrappDeriv1D_apply (F : ℂ → ℂ) (x₀ h : ℝ) :
    squireTrappDeriv1D F x₀ h = (F ((x₀ : ℂ) + Complex.I * (h : ℂ))).im / h :=
  rfl

/-- Exactness of Squire and Trapp's complex-step derivative on any real quadratic polynomial
$F(z) = a z^2 + b z + c$ ($a, b, c \in \mathbb{R}$): for every $x_0 \in \mathbb{R}$ and every
$h \ne 0$, $\frac{\Im(F(x_0 + i h))}{h} = 2 a x_0 + b$. -/
theorem squireTrappDeriv1D_quadratic (a b c x₀ h : ℝ) (hh : h ≠ 0) :
    squireTrappDeriv1D (fun z : ℂ ↦ (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ)) x₀ h =
      2 * a * x₀ + b := by
  rw [squireTrappDeriv1D_apply]
  have him : ((a : ℂ) * ((x₀ : ℂ) + Complex.I * (h : ℂ)) ^ 2 +
      (b : ℂ) * ((x₀ : ℂ) + Complex.I * (h : ℂ)) + (c : ℂ)).im =
      (2 * a * x₀ + b) * h := by
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, add_zero, zero_add, one_mul]
    ring
  rw [him, mul_div_cancel_right₀ _ hh]

/-- Convergence of the Squire–Trapp complex-step derivative estimator `squireTrappDeriv1D F x₀ h`
to $f'$ as $h \to 0$ ($h \ne 0$) whenever $F : \mathbb{C} \to \mathbb{C}$ takes a real value at
$x_0$ (`(F (x₀ : ℂ)).im = 0`) and is complex differentiable at $(x_0 : \mathbb{C})$ with real
derivative $(f' : \mathbb{C})$. -/
theorem tendsto_squireTrappDeriv1D {F : ℂ → ℂ} {x₀ f' : ℝ}
    (hreal : (F (x₀ : ℂ)).im = 0)
    (hF : HasDerivAt F (f' : ℂ) (x₀ : ℂ)) :
    Tendsto (squireTrappDeriv1D F x₀) (𝓝[≠] 0) (𝓝 f') := by
  have hline : HasDerivAt (fun t : ℝ ↦ F ((x₀ : ℂ) + Complex.I * (t : ℂ)))
      ((f' : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one])
    have h2 : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa only [mul_one] using (HasDerivAt.const_mul Complex.I h1).const_add (x₀ : ℂ)
    have hF0 : HasDerivAt F (f' : ℂ) ((x₀ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hF
    exact hF0.comp 0 h2
  have him : HasDerivAt (fun t : ℝ ↦ (F ((x₀ : ℂ) + Complex.I * (t : ℂ))).im) f' 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hline).congr_deriv
      (by simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero])
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp him
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero, hreal, sub_zero,
    squireTrappDeriv1D_apply, smul_eq_mul, inv_mul_eq_div]

/-- Quantitative $O(h^2)$ truncation error bound for `squireTrappDeriv1D`: if the imaginary-ray
slice $g(t) = F(x_0 + i t)$ satisfies Schwarz reflection $g(-h) = \overline{g(h)}$, has bounded
derivatives up to order $3$ with bound $B \ge 0$ on $[-|h|, |h|]$, and $F$ is complex
differentiable at $(x_0 : \mathbb{C})$ with real derivative $(f' : \mathbb{C})$, then
$|D^{\mathrm{ST}}_h F(x_0) - f'| \le B h^2$ for every $h \ne 0$. -/
theorem abs_squireTrappDeriv1D_sub_le {F : ℂ → ℂ} {x₀ h B f' : ℝ}
    (hh : h ≠ 0) (hB : 0 ≤ B)
    (hconj : F ((x₀ : ℂ) + Complex.I * ((-h : ℝ) : ℂ)) =
      starRingEnd ℂ (F ((x₀ : ℂ) + Complex.I * (h : ℂ))))
    (hbd : CentralDifference.HasBoundedDerivsOn (-|h|) |h| 3 B
      (fun t : ℝ ↦ F ((x₀ : ℂ) + Complex.I * (t : ℂ))))
    (hF : HasDerivAt F (f' : ℂ) (x₀ : ℂ)) :
    |squireTrappDeriv1D F x₀ h - f'| ≤ B * h ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ F ((x₀ : ℂ) + Complex.I * (t : ℂ))
  have hg0 : HasDerivAt g ((f' : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one])
    have h2 : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa only [mul_one] using (HasDerivAt.const_mul Complex.I h1).const_add (x₀ : ℂ)
    have hF0 : HasDerivAt F (f' : ℂ) ((x₀ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hF
    exact hF0.comp 0 h2
  have hbd0 : CentralDifference.HasBoundedDerivsOn ((0 : ℝ) - |h|) ((0 : ℝ) + |h|) 3 B g := by
    simpa only [zero_sub, zero_add] using hbd
  have hbound := CentralDifference.norm_centralDiff1_sub_of_order3 hh hB hbd0 hg0
  have hdiff : g (0 + h) - g (0 - h) =
      Complex.I * (((2 : ℝ) * (g h).im : ℝ) : ℂ) := by
    simp only [zero_add, zero_sub]
    have hgneg : g (-h) = starRingEnd ℂ (g h) := hconj
    rw [hgneg]
    apply Complex.ext <;> simp [two_mul]
  have hquot : CentralDifference.centralDiff1 g 0 h - (f' : ℂ) * Complex.I =
      Complex.I * ((squireTrappDeriv1D F x₀ h - f' : ℝ) : ℂ) := by
    rw [CentralDifference.centralDiff1_apply, hdiff, squireTrappDeriv1D_apply]
    have h2hc : ((2 * h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hh)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast
    field_simp [h2hc, hhc]
    ring
  rw [hquot, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound

end OneDimEstimators

/-! ### 2. Directional Derivative Estimators on $\mathbb{R}^n$ (Sections 3.1 & 3.2) -/

section DirectionalEstimators

/-- Canonical $\mathbb{R}$-linear embedding $\mathbb{R}^n \hookrightarrow \mathbb{C}^n$
sending a real vector $\mathbf{v} \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$ to
its coordinatewise complexification in $\mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,n)$. -/
noncomputable def realToComplexVec {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun v := (WithLp.equiv 2 (Fin n → ℂ)).symm (fun i ↦ (v i : ℂ))
  map_add' u v := by
    ext i
    simp [Complex.ofReal_add]
  map_smul' c v := by
    ext i
    simp [Complex.ofReal_mul]

/-- Coordinatewise evaluation of `realToComplexVec`. -/
@[simp, grind =]
theorem realToComplexVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    realToComplexVec v i = (v i : ℂ) :=
  rfl

/-- The embedding `realToComplexVec` is continuous. -/
theorem continuous_realToComplexVec (n : ℕ) :
    Continuous (realToComplexVec (n := n)) := by
  refine LinearMap.continuous_of_finiteDimensional _

/-- Ray parametrization $\mathbf{p}(t) = \mathbf{p}_0 + t \vec{\mathbf{n}}$ emanating from
$\mathbf{p}_0$ in direction $\vec{\mathbf{n}}$. -/
def rayPoint {n : ℕ} (p₀ v : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  p₀ + t • v

/-- Definitional unfolding of `rayPoint`. -/
theorem rayPoint_def {n : ℕ} (p₀ v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    rayPoint p₀ v t = p₀ + t • v :=
  rfl

/-- At parameter $t = 0$, `rayPoint p₀ v 0` evaluates to `p₀`. -/
@[simp, grind =]
theorem rayPoint_zero {n : ℕ} (p₀ v : EuclideanSpace ℝ (Fin n)) :
    rayPoint p₀ v 0 = p₀ := by
  simp [rayPoint_def]

/-- Directional central finite-difference derivative estimator
$\frac{F(\mathbf{p}_0 + h \vec{\mathbf{n}}) - F(\mathbf{p}_0 - h \vec{\mathbf{n}})}{2h}$
along direction $\vec{\mathbf{n}}$ at base point $\mathbf{p}_0$. -/
noncomputable def dirCentralDiff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℝ :=
  centralDiff1D (fun t ↦ F (p₀ + t • v)) 0 h

/-- Definitional unfolding of `dirCentralDiff`. -/
theorem dirCentralDiff_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirCentralDiff F p₀ v h = centralDiff1D (fun t ↦ F (p₀ + t • v)) 0 h :=
  rfl

/-- Pointwise evaluation of `dirCentralDiff`. -/
@[simp, grind =]
theorem dirCentralDiff_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirCentralDiff F p₀ v h = (F (p₀ + h • v) - F (p₀ - h • v)) / (2 * h) := by
  rw [dirCentralDiff_def, centralDiff1D_apply, zero_add, zero_sub, neg_smul, ← sub_eq_add_neg]

/-- Antisymmetry of the directional central difference under reversing the ray direction
$\vec{\mathbf{n}} \mapsto -\vec{\mathbf{n}}$. -/
theorem dirCentralDiff_neg_dir {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirCentralDiff F p₀ (-v) h = -dirCentralDiff F p₀ v h := by
  simp only [dirCentralDiff_apply, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Convergence of `dirCentralDiff F p₀ v h` to the directional derivative
$\langle \nabla F(\mathbf{p}_0), \vec{\mathbf{n}} \rangle$ as $h \to 0$ ($h \ne 0$). -/
theorem tendsto_dirCentralDiff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ v g : EuclideanSpace ℝ (Fin n)} (hF : HasGradientAt F g p₀) :
    Tendsto (dirCentralDiff F p₀ v) (𝓝[≠] 0) (𝓝 ⟪g, v⟫) := by
  have hray : HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v 0 := by
    simpa only [one_smul] using
      (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) v).const_add p₀
  have hF0 : HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g)
      (p₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (p₀ + t • v)) ⟪g, v⟫ 0 :=
    (hF0.comp_hasDerivAt 0 hray).congr_deriv
      (by simp only [InnerProductSpace.toDual_apply_apply])
  exact tendsto_centralDiff1D hcomp

/-- Directional Squire–Trapp complex-step derivative estimator
$\frac{\Im(F(\mathbf{p}_0 + (ih)\vec{\mathbf{n}}))}{h}$ along direction $\vec{\mathbf{n}}$ at
base point $\mathbf{p}_0$. -/
noncomputable def dirSquireTrapp {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℝ :=
  (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im / h

/-- Definitional unfolding of `dirSquireTrapp`. -/
theorem dirSquireTrapp_def {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirSquireTrapp F p₀ v h =
      (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im / h :=
  rfl

/-- Pointwise evaluation of `dirSquireTrapp`. -/
@[simp, grind =]
theorem dirSquireTrapp_apply {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirSquireTrapp F p₀ v h =
      (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im / h :=
  rfl

/-- Convergence of `dirSquireTrapp F p₀ v h` to
$\langle \nabla F(\mathbf{p}_0), \vec{\mathbf{n}} \rangle$ as $h \to 0$ ($h \ne 0$) whenever $F$
is real-valued at `realToComplexVec p₀` and complex Fréchet differentiable there with real
gradient `realToComplexVec g`. -/
theorem tendsto_dirSquireTrapp {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℂ}
    {p₀ v g : EuclideanSpace ℝ (Fin n)}
    (hreal : (F (realToComplexVec p₀)).im = 0)
    (hF : HasGradientAt F (realToComplexVec g) (realToComplexVec p₀)) :
    Tendsto (dirSquireTrapp F p₀ v) (𝓝[≠] 0) (𝓝 ⟪g, v⟫) := by
  let Φ : ℂ → ℂ := fun z ↦ F (realToComplexVec p₀ + z • realToComplexVec v)
  have hΦ_real : (Φ 0).im = 0 := by
    simpa only [Φ, zero_smul, add_zero] using hreal
  have hinner : inner ℂ (realToComplexVec g) (realToComplexVec v) = (⟪g, v⟫ : ℂ) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [realToComplexVec_apply, realToComplexVec_apply, RCLike.inner_apply, RCLike.inner_apply,
      Complex.conj_ofReal, Complex.ofReal_mul]
    rfl
  have hΦ_deriv : HasDerivAt Φ ((⟪g, v⟫ : ℂ)) 0 := by
    have hline : HasDerivAt (fun z : ℂ ↦ realToComplexVec p₀ + z • realToComplexVec v)
        (realToComplexVec v) 0 := by
      simpa only [one_smul] using
        (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℂ)) (realToComplexVec v)).const_add
          (realToComplexVec p₀)
    have hF0 : HasFDerivAt F
        (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin n)) (realToComplexVec g))
        (realToComplexVec p₀ + (0 : ℂ) • realToComplexVec v) := by
      simpa only [zero_smul, add_zero] using hF.hasFDerivAt
    exact (hF0.comp_hasDerivAt 0 hline).congr_deriv
      (by simp only [InnerProductSpace.toDual_apply_apply, hinner])
  have ht := tendsto_squireTrappDeriv1D hΦ_real hΦ_deriv
  refine ht.congr fun h ↦ ?_
  simp only [Φ, squireTrappDeriv1D_apply, Complex.ofReal_zero, zero_add, dirSquireTrapp_apply]

/-- Exactness of `dirSquireTrapp` on general real quadratic forms
$F(z) = \sum_{i, j} A_{ij} z_i z_j + \sum_i b_i z_i + c$ ($A_{ij}, b_i, c \in \mathbb{R}$):
for every $h \ne 0$, `dirSquireTrapp F p₀ v h` equals the exact directional derivative
$\sum_{i, j} A_{ij} (p_{0, i} v_j + v_i p_{0, j}) + \sum_i b_i v_i$. -/
theorem dirSquireTrapp_quadratic {n : ℕ} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) (hh : h ≠ 0) :
    dirSquireTrapp
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
        ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ v h =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (p₀ i * v j + v i * p₀ j) + ∑ i : Fin n, b i * v i := by
  rw [dirSquireTrapp_apply]
  have htermA : ∀ i j : Fin n, ((A i j : ℂ) *
      (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v) i *
      (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v) j).im =
      (A i j * (p₀ i * v j + v i * p₀ j)) * h := fun i j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, realToComplexVec_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, add_zero, zero_add, one_mul]
    ring
  have htermB : ∀ i : Fin n, ((b i : ℂ) *
      (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v) i).im =
      (b i * v i) * h := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, realToComplexVec_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, zero_add, one_mul]
    ring
  have hsum_im (s : Finset (Fin n)) (f : Fin n → ℂ) :
      (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
    map_sum Complex.imCLM f s
  have him : (∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) *
      (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v) i *
      (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v) j +
      ∑ i : Fin n, (b i : ℂ) *
      (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v) i + (c : ℂ)).im =
      (∑ i : Fin n, ∑ j : Fin n, A i j * (p₀ i * v j + v i * p₀ j) +
        ∑ i : Fin n, b i * v i) * h := by
    rw [Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero, hsum_im, hsum_im]
    simp only [hsum_im, htermA, htermB, ← Finset.sum_mul, ← add_mul]
  rw [him, mul_div_cancel_right₀ _ hh]

/-- The bidirectional line complex-step expression literally printed in Section 3.2, Equation (3)
(`Eq:SquireTrapp2`), with a plus sign between the $\vec{\mathbf{n}}$ and $-\vec{\mathbf{n}}$
terms. -/
noncomputable def dirSquireTrappLineRaw {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℝ :=
  ((F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im +
   (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec (-v))).im) / (2 * h)

/-- Pointwise evaluation of `dirSquireTrappLineRaw`. -/
@[simp, grind =]
theorem dirSquireTrappLineRaw_apply {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirSquireTrappLineRaw F p₀ v h =
      ((F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im +
       (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec (-v))).im) / (2 * h) :=
  rfl

/-- **Counterexample to Equation (3) (`Eq:SquireTrapp2`) as printed**: for the linear coordinate
function $F(z) = z_0$ on $\mathbb{C}^1$ at $p_0 = 0$, unit direction $v = (1)$, and step $h = 1$,
the exact directional derivative is $\langle \nabla F(0), v \rangle = 1$, whereas the printed
plus-sign formula `dirSquireTrappLineRaw F 0 v 1` evaluates to $0$. -/
theorem dirSquireTrappLineRaw_counterexample :
    let F : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ z 0
    let p₀ : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    dirSquireTrappLineRaw F p₀ v 1 = 0 ∧
    dirSquireTrapp F p₀ v 1 = 1 := by
  dsimp only
  rw [dirSquireTrappLineRaw_apply, dirSquireTrapp_apply]
  have hv0 : ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ : Fin 1 ↦ (1 : ℝ))) 0 = 1 := rfl
  simp only [map_zero, zero_add, map_neg, PiLp.smul_apply, PiLp.neg_apply,
    realToComplexVec_apply, hv0, Complex.ofReal_one, mul_one, smul_eq_mul,
    Complex.I_im, div_one, Complex.mul_im, Complex.I_re, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im]
  norm_num

/-- Repaired bidirectional line Squire–Trapp complex-step derivative estimator obtained by
subtracting the $-\vec{\mathbf{n}}$ imaginary perturbation so the two opposing-ray estimates of
$D_{\vec{\mathbf{n}}} F(\mathbf{p}_0)$ average constructively. -/
noncomputable def dirSquireTrappLine {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℝ :=
  ((F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im -
   (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec (-v))).im) / (2 * h)

/-- Pointwise evaluation of `dirSquireTrappLine`. -/
@[simp, grind =]
theorem dirSquireTrappLine_apply {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirSquireTrappLine F p₀ v h =
      ((F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec v)).im -
       (F (realToComplexVec p₀ + (Complex.I * (h : ℂ)) • realToComplexVec (-v))).im) / (2 * h) :=
  rfl

/-- `dirSquireTrappLine` equals the arithmetic average of `dirSquireTrapp F p₀ v h` and
`-dirSquireTrapp F p₀ (-v) h`. -/
theorem dirSquireTrappLine_eq_avg {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    dirSquireTrappLine F p₀ v h =
      (dirSquireTrapp F p₀ v h + (-dirSquireTrapp F p₀ (-v) h)) / 2 := by
  rw [dirSquireTrappLine_apply, dirSquireTrapp_apply, dirSquireTrapp_apply]
  ring

/-- Convergence of the repaired bidirectional line estimator `dirSquireTrappLine F p₀ v h` to
$\langle \nabla F(\mathbf{p}_0), \vec{\mathbf{n}} \rangle$ as $h \to 0$ ($h \ne 0$). -/
theorem tendsto_dirSquireTrappLine {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℂ}
    {p₀ v g : EuclideanSpace ℝ (Fin n)}
    (hreal : (F (realToComplexVec p₀)).im = 0)
    (hF : HasGradientAt F (realToComplexVec g) (realToComplexVec p₀)) :
    Tendsto (dirSquireTrappLine F p₀ v) (𝓝[≠] 0) (𝓝 ⟪g, v⟫) := by
  have h1 := tendsto_dirSquireTrapp (v := v) hreal hF
  have h2 := (tendsto_dirSquireTrapp (v := -v) hreal hF).neg
  rw [inner_neg_right, neg_neg] at h2
  have havg : Tendsto (fun h ↦ (dirSquireTrapp F p₀ v h + (-dirSquireTrapp F p₀ (-v) h)) / 2)
      (𝓝[≠] 0) (𝓝 ((⟪g, v⟫ + ⟪g, v⟫) / 2)) :=
    (h1.add h2).div_const 2
  have hlim : (⟪g, v⟫ + ⟪g, v⟫) / 2 = ⟪g, v⟫ := by ring
  rw [hlim] at havg
  refine havg.congr fun h ↦ (dirSquireTrappLine_eq_avg F p₀ v h).symm

/-- Exactness of the repaired bidirectional estimator `dirSquireTrappLine` on general real
quadratic forms for every $h \ne 0$. -/
theorem dirSquireTrappLine_quadratic {n : ℕ} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin n)) (h : ℝ) (hh : h ≠ 0) :
    dirSquireTrappLine
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
        ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ v h =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (p₀ i * v j + v i * p₀ j) + ∑ i : Fin n, b i * v i := by
  rw [dirSquireTrappLine_eq_avg, dirSquireTrapp_quadratic A b c p₀ v h hh,
    dirSquireTrapp_quadratic A b c p₀ (-v) h hh]
  have hnegA : ∑ i : Fin n, ∑ j : Fin n, A i j * (p₀ i * (-v) j + (-v) i * p₀ j) =
      -(∑ i : Fin n, ∑ j : Fin n, A i j * (p₀ i * v j + v i * p₀ j)) := by
    simp only [PiLp.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnegB : ∑ i : Fin n, b i * (-v) i = -(∑ i : Fin n, b i * v i) := by
    simp only [PiLp.neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnegA, hnegB]
  ring

end DirectionalEstimators

end Papers.arxiv_2312_00228

end
