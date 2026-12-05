module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_12413.FunctionalPrelims

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The LYZ Ellipsoid of Log-Concave Functions and $\mathrm{GL}(n)$ Invariance

This module formalizes the first half of Section 4 of Zengle Zhang and Jiazu
Zhou, *An affine isoperimetric inequality for log-concave functions* (`arXiv:2310.12413`):

- **Definition 4.1**: quadratic exponent `lyzExponent`,
  functional LYZ ellipsoid $\Gamma_{-2} f$ (`functionalLyzEllipsoid`), gradient-pushforward
  integral representation (`lyzExponent_eq_integral_gradient`), generating symmetric matrix
  $M = [m_{ij}(f)]$ (`lyzMatrix`, `isSymm_lyzMatrix`, `dotProduct_mulVec_lyzMatrix`), positive
  definiteness (`posDef_lyzMatrix`), and total mass $J(\Gamma_{-2} f) = \pi^{n/2} / \sqrt{\det M}$
  (`totalMass_exp_neg_posDef`, `totalMass_functionalLyzEllipsoid`).
- **Property 4.1 & Corollary 4.1**: $\mathrm{GL}(n)$
  equivariance $\Gamma_{-2}(f \circ T) = (\Gamma_{-2} f) \circ T$
  (`functionalLyzEllipsoid_comp_linearEquiv`) and affine invariance of the volume-mass product
  $|K_t(f^\circ)| J(\Gamma_{-2} f)$
  (`volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`,
  `ennreal_volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`).

## Main declarations

- `Papers.arxiv_2310_12413.lyzExponent`, `Papers.arxiv_2310_12413.functionalLyzEllipsoid`,
  `Papers.arxiv_2310_12413.lyzMatrix`
- `Papers.arxiv_2310_12413.lyzExponent_eq_integral_gradient`,
  `Papers.arxiv_2310_12413.posDef_lyzMatrix`,
  `Papers.arxiv_2310_12413.totalMass_functionalLyzEllipsoid`
- `Papers.arxiv_2310_12413.legendreTransform_comp_linearEquiv`,
  `Papers.arxiv_2310_12413.functionalLyzEllipsoid_comp_linearEquiv`,
  `Papers.arxiv_2310_12413.volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 4,
lines `L475--570`:

- `\label{Def.LYZEforLC}`, `\label{Def.2}`: `lyzExponent`, `functionalLyzEllipsoid`,
  `neg_log_functionalLyzEllipsoid`, `lyzExponent_eq_integral_gradient`, `lyzMatrix`,
  `dotProduct_mulVec_lyzMatrix`.
- `\label{affine}`, `\label{affine-legendre}`:
  `legendreTransform_comp_linearEquiv`, `functionalLyzEllipsoid_comp_linearEquiv`.
- Corollary 4.1 (`L546--569`): `volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`,
  `ennreal_volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`.

## Formalization Notes

None (note only the minor orientation typo $(\det T)^{-1}$ for $|\det T|^{-1}$ in the intermediate
proof display `L562`, which cancels against $|\det T|$ in Corollary 4.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix Pointwise RealInnerProductSpace
  Topology

/-! ### 1. Definition 4.1: Functional LYZ ellipsoid and generating matrix -/

/-- Quadratic exponent $-\log \Gamma_{-2} f(x)$ of the functional LYZ ellipsoid:
$$Q_f(x) = \frac{n^2}{8 \, \delta J(f, f)} \int_{\mathbb{R}^n} |\langle x, y \rangle|^2
  \varphi^*(y)^{-1} \, \mathrm{d}\mu_f(y).$$ -/
def lyzExponent {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (((n : ℝ) ^ 2) / (8 * firstVariation φ φ)) *
    ∫ y, |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹ ∂(surfaceAreaMeasure φ)

/-- Definitional unfolding of `lyzExponent`. -/
theorem lyzExponent_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lyzExponent φ x =
      (((n : ℝ) ^ 2) / (8 * firstVariation φ φ)) *
        ∫ y, |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹ ∂(surfaceAreaMeasure φ) := by
  rfl

/-- **Definition 4.1**: the **LYZ ellipsoid** $\Gamma_{-2} f$ of a
log-concave function $f = e^{-\varphi} \in \mathrm{LC}_n$, defined by
$-\log \Gamma_{-2} f(x) = \mathrm{lyzExponent}\,\varphi\,x$. -/
def functionalLyzEllipsoid {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-lyzExponent φ x)

/-- Definitional unfolding of `functionalLyzEllipsoid`. -/
theorem functionalLyzEllipsoid_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    functionalLyzEllipsoid φ x = Real.exp (-lyzExponent φ x) := by
  rfl

/-- Strict positivity of $\Gamma_{-2} f(x)$ for all $x \in \mathbb{R}^n$. -/
theorem functionalLyzEllipsoid_pos {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < functionalLyzEllipsoid φ x :=
  Real.exp_pos _

/-- Defining log identity $-\log \Gamma_{-2} f(x) = \mathrm{lyzExponent}\,\varphi\,x$. -/
@[simp]
theorem neg_log_functionalLyzEllipsoid {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -Real.log (functionalLyzEllipsoid φ x) = lyzExponent φ x := by
  rw [functionalLyzEllipsoid_def, Real.log_exp, neg_neg]

/-- Gradient integral representation (`\label{Def.2}`, equation `(4.1)`):
$$-\log \Gamma_{-2} f(x) = \frac{n^2}{8 \, \delta J(f, f)} \int_{\mathbb{R}^n}
  |\langle x, \nabla \varphi(y) \rangle|^2 \varphi^*(\nabla \varphi(y))^{-1} e^{-\varphi(y)}
  \, \mathrm{d}y.$$ -/
theorem lyzExponent_eq_integral_gradient {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) (x : EuclideanSpace ℝ (Fin n)) :
    lyzExponent φ x =
      (((n : ℝ) ^ 2) / (8 * firstVariation φ φ)) *
        ∫ y, |⟪x, gradient φ y⟫| ^ 2 *
          ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y) := by
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹) :=
    (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable).pow_const 2).mul
      ((lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv)
  rw [lyzExponent_def, integral_surfaceAreaMeasure_eq hφ hmeas.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [smul_eq_mul]
  ring

/-- Generating $n \times n$ real symmetric matrix $M = [m_{ij}(f)]$ of $\Gamma_{-2} f$ (`L506`):
$$m_{ij}(f) = \frac{n^2}{8 \, \delta J(f, f)} \int_{\mathbb{R}^n} (e_i \cdot y)(e_j \cdot y)
  \varphi^*(y)^{-1} \, \mathrm{d}\mu_f(y).$$ -/
def lyzMatrix {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (((n : ℝ) ^ 2) / (8 * firstVariation φ φ)) *
    ∫ y, y i * y j * ((legendreTransform φ y).toReal)⁻¹ ∂(surfaceAreaMeasure φ)

/-- Definitional unfolding of `lyzMatrix`. -/
theorem lyzMatrix_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n) :
    lyzMatrix φ i j =
      (((n : ℝ) ^ 2) / (8 * firstVariation φ φ)) *
        ∫ y, y i * y j * ((legendreTransform φ y).toReal)⁻¹ ∂(surfaceAreaMeasure φ) := by
  rfl

/-- Symmetry of `lyzMatrix φ`. -/
theorem isSymm_lyzMatrix {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (lyzMatrix φ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, lyzMatrix_def, lyzMatrix_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ring

/-- Quadratic-form identity $x \cdot (M x) = -\log \Gamma_{-2} f(x)$ (`L502--507`) whenever
$\|y\|^2 \varphi^*(y)^{-1} \in L^1(\mu_f)$. -/
theorem dotProduct_mulVec_lyzMatrix {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpos : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → 0 < legendreTransform φ y)
    (hint : Integrable (fun y ↦ ‖y‖ ^ 2 * ((legendreTransform φ y).toReal)⁻¹)
      (surfaceAreaMeasure φ))
    (x : EuclideanSpace ℝ (Fin n)) :
    dotProduct x.ofLp (lyzMatrix φ *ᵥ x.ofLp) = lyzExponent φ x := by
  have hlsc : Measurable (fun y ↦ ((legendreTransform φ y).toReal)⁻¹) :=
    (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        y i * y j * ((legendreTransform φ y).toReal)⁻¹) (surfaceAreaMeasure φ) := by
    intro i j
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        y i * y j * ((legendreTransform φ y).toReal)⁻¹) :=
      (((EuclideanSpace.proj i).continuous.measurable).mul
        ((EuclideanSpace.proj j).continuous.measurable)).mul hlsc
    refine hint.mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hnn : 0 ≤ ((legendreTransform φ y).toReal)⁻¹ :=
        inv_nonneg.mpr (EReal.toReal_nonneg (hpos y hy0).le)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_right ?_ hnn
      have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hj : |y j| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
      simpa [sq] using mul_le_mul hi hj (abs_nonneg _) (norm_nonneg y)
  have hexpand : ∀ y : EuclideanSpace ℝ (Fin n),
      |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹ =
        ∑ i : Fin n, ∑ j : Fin n,
          (x i * x j) * (y i * y j * ((legendreTransform φ y).toReal)⁻¹) := by
    intro y
    rw [sq_abs, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, sq,
      Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [lyzExponent_def]
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint_ij i j).const_mul (x i * x j)]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_ij _ j).const_mul _,
    integral_const_mul]
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lyzMatrix_def]
  change x i * ((((n : ℝ) ^ 2) / (8 * firstVariation φ φ) *
      ∫ y, y i * y j * ((legendreTransform φ y).toReal)⁻¹ ∂surfaceAreaMeasure φ) * x j) = _
  ring

/-- Positive definiteness of `lyzMatrix φ` for $n \ge 1$ when $f = e^{-\varphi} \in \mathrm{LC}_n$,
$\varphi^*(y) > 0$ on $\mathbb{R}^n \setminus \{0\}$, and $\|y\|^2 \varphi^*(y)^{-1} \in
L^1(\mu_f)$. -/
theorem posDef_lyzMatrix {n : ℕ} (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ)
    (hpos : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → 0 < legendreTransform φ y)
    (hint : Integrable (fun y ↦ ‖y‖ ^ 2 * ((legendreTransform φ y).toReal)⁻¹)
      (surfaceAreaMeasure φ)) :
    (lyzMatrix φ).PosDef := by
  have hherm : (lyzMatrix φ).IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (isSymm_lyzMatrix φ) i) j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (by simpa [x] using congrArg WithLp.ofLp h0)
  simp only [star_trivial]
  change 0 < dotProduct x.ofLp (lyzMatrix φ *ᵥ x.ofLp)
  rw [dotProduct_mulVec_lyzMatrix hpos hint x, lyzExponent_eq_integral_gradient hφ x]
  have hfv_pos : 0 < firstVariation φ φ := firstVariation_self_pos hn hφ hpos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine mul_pos (div_pos (pow_pos hn_pos 2) (mul_pos (by norm_num) hfv_pos)) ?_
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hw_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-φ y))) :=
    (Real.continuous_exp.comp
      (continuous_of_convexOn_univ hφ.convexOn).neg).measurable.ennreal_ofReal
  have hlsc : Measurable (fun y ↦ ((legendreTransform φ y).toReal)⁻¹) :=
    (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv
  have hg_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹) :=
    (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable).pow_const 2).mul
      hlsc
  have hg_int_mu : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |⟪x, y⟫| ^ 2 * ((legendreTransform φ y).toReal)⁻¹) (surfaceAreaMeasure φ) := by
    refine (hint.const_mul (‖x‖ ^ 2)).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hnn : 0 ≤ ((legendreTransform φ y).toReal)⁻¹ :=
        inv_nonneg.mpr (EReal.toReal_nonneg (hpos y hy0).le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hnn, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hnn
      calc |⟪x, y⟫| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
        _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
  have hg_int_vol : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |⟪x, gradient φ y⟫| ^ 2 *
        ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) volume := by
    rw [surfaceAreaMeasure_def, integrable_map_measure hg_meas.aestronglyMeasurable
      hgrad_meas.aemeasurable, integrable_withDensity_iff hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hg_int_mu
    refine hg_int_mu.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h0_nn : 0 ≤ ((legendreTransform φ 0).toReal)⁻¹ :=
    inv_nonneg.mpr (EReal.toReal_nonneg (legendreTransform_zero_nonneg_of_pos_ne_zero hn hφ hpos))
  have hae_nn : 0 ≤ᶠ[ae volume] fun y : EuclideanSpace ℝ (Fin n) ↦
      |⟪x, gradient φ y⟫| ^ 2 *
        ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y) := by
    refine ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg (sq_nonneg _) ?_) (Real.exp_pos _).le
    by_cases hg0 : gradient φ y = 0
    · rw [hg0]; exact h0_nn
    · exact inv_nonneg.mpr (EReal.toReal_nonneg (hpos (gradient φ y) hg0).le)
  rw [integral_pos_iff_support_of_nonneg_ae hae_nn hg_int_vol]
  by_contra hle
  push Not at hle
  rw [nonpos_iff_eq_zero] at hle
  have hae0 : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ⟪x, gradient φ y⟫ = 0 := by
    filter_upwards [ae_iff.mpr hle, ae_differentiableAt_of_convexOn_univ hφ.convexOn] with y hy0 hd
    by_cases hg0 : gradient φ y = 0
    · rw [hg0, inner_zero_right]
    · have hlt_pos : 0 < (legendreTransform φ (gradient φ y)).toReal := by
        refine EReal.toReal_pos (hpos (gradient φ y) hg0) ?_
        rw [legendreTransform_gradient_eq hφ.convexOn hd]
        exact EReal.coe_ne_top _
      have hexp_ne : Real.exp (-φ y) ≠ 0 := (Real.exp_pos _).ne'
      have hinv_ne : ((legendreTransform φ (gradient φ y)).toReal)⁻¹ ≠ 0 := inv_ne_zero hlt_pos.ne'
      have hsq0 : |⟪x, gradient φ y⟫| ^ 2 = 0 := by
        have h1 : |⟪x, gradient φ y⟫| ^ 2 *
            ((legendreTransform φ (gradient φ y)).toReal)⁻¹ = 0 :=
          (mul_eq_zero.mp hy0).resolve_right hexp_ne
        exact (mul_eq_zero.mp h1).resolve_right hinv_ne
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact hx_ne (eq_zero_of_ae_inner_gradient_eq_zero hφ hae0)

/-- Total mass of a Gaussian with positive-definite quadratic form:
$$\int_{\mathbb{R}^n} e^{-x \cdot (M x)} \, \mathrm{d}x = \frac{\pi^{n/2}}{\sqrt{\det M}}.$$ -/
theorem totalMass_exp_neg_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-dotProduct x.ofLp (M *ᵥ x.ofLp))) volume ∧
      totalMass (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-dotProduct x.ofLp (M *ᵥ x.ofLp))) =
        Real.pi ^ ((n : ℝ) / 2) / Real.sqrt M.det := by
  let b := hM.isHermitian.eigenvectorBasis
  let ev := hM.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ hM.eigenvalues_pos i
  let iso : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving iso volume volume :=
    b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n))
  have hquad : ∀ z : Fin n → ℝ,
      dotProduct (iso z).ofLp (M *ᵥ (iso z).ofLp) = ∑ i : Fin n, ev i * (z i) ^ 2 := by
    intro z
    have hiso : iso z = ∑ i : Fin n, z i • b i := by
      apply b.repr.injective
      ext k
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      have h1 : b.repr (iso z) = WithLp.toLp 2 z := b.repr.apply_symm_apply (WithLp.toLp 2 z)
      rw [h1]
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply,
        orthonormal_iff_ite.mp b.orthonormal]
      simp
    have hmul : M *ᵥ (iso z).ofLp = ∑ i : Fin n, (z i * ev i) • (b i).ofLp := by
      rw [hiso, WithLp.ofLp_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change M *ᵥ (z i • (b i).ofLp) = (z i * ev i) • (b i).ofLp
      rw [Matrix.mulVec_smul, hM.isHermitian.mulVec_eigenvectorBasis i, smul_smul]
    have hinner : dotProduct (iso z).ofLp (M *ᵥ (iso z).ofLp) =
        ⟪iso z, WithLp.toLp 2 (M *ᵥ (iso z).ofLp)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner, hmul]
    have htoLp_sum : WithLp.toLp 2 (∑ i : Fin n, (z i * ev i) • (b i).ofLp) =
        ∑ i : Fin n, (z i * ev i) • b i := by
      ext k; simp
    rw [htoLp_sum, hiso, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal i i]
      simp only [↓reduceIte, mul_one]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal i j]
      simp only [Ne.symm hji, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hprod_eq : (fun z : Fin n → ℝ ↦
      Real.exp (-dotProduct (iso z).ofLp (M *ᵥ (iso z).ofLp))) =
      fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-ev i * (z i) ^ 2) := by
    ext z
    rw [hquad z, ← Finset.sum_neg_distrib]
    have hsum : (∑ i : Fin n, -(ev i * z i ^ 2)) = ∑ i : Fin n, (-ev i * z i ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, Real.exp_sum]
  have hprod_int : Integrable
      (fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-ev i * (z i) ^ 2)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun i t ↦ Real.exp (-ev i * t ^ 2))
      fun i ↦ integrable_exp_neg_mul_sq (hev_pos i)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-dotProduct x.ofLp (M *ᵥ x.ofLp))) volume :=
    (hmp.integrable_comp_emb iso.measurableEmbedding).mp
      (by simpa [Function.comp_def, hprod_eq] using hprod_int)
  refine ⟨hint, ?_⟩
  rw [totalMass_def, ← hmp.integral_comp']
  change ∫ z : Fin n → ℝ, Real.exp (-dotProduct (iso z).ofLp (M *ᵥ (iso z).ofLp)) = _
  rw [hprod_eq, volume_pi,
    integral_fin_nat_prod_eq_prod (fun i (t : ℝ) ↦ Real.exp (-ev i * t ^ 2))]
  have h1d : ∀ i : Fin n, (∫ t : ℝ, Real.exp (-ev i * t ^ 2)) =
      Real.sqrt (Real.pi / ev i) := fun i ↦ integral_gaussian (ev i)
  simp_rw [h1d]
  have hdet : M.det = ∏ i : Fin n, ev i := hM.isHermitian.det_eq_prod_eigenvalues
  calc ∏ i : Fin n, Real.sqrt (Real.pi / ev i)
      = ∏ i : Fin n, (Real.sqrt Real.pi / Real.sqrt (ev i)) :=
        Finset.prod_congr rfl fun i _ ↦ Real.sqrt_div Real.pi_pos.le _
    _ = (∏ _ : Fin n, Real.sqrt Real.pi) / ∏ i : Fin n, Real.sqrt (ev i) := by
        rw [Finset.prod_div_distrib]
    _ = (Real.sqrt Real.pi) ^ n / Real.sqrt (∏ i : Fin n, ev i) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.sqrt_prod _ fun i _ ↦ (hev_pos i).le]
    _ = Real.pi ^ ((n : ℝ) / 2) / Real.sqrt M.det := by
        rw [hdet, Real.sqrt_eq_rpow Real.pi, ← Real.rpow_natCast,
          ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]

/-- Determinant formula for the total mass of the functional LYZ ellipsoid (`L839`):
$$J(\Gamma_{-2} f) = \frac{\pi^{n/2}}{\sqrt{\det M}}.$$ -/
theorem totalMass_functionalLyzEllipsoid {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → 0 < legendreTransform φ y)
    (hint : Integrable (fun y ↦ ‖y‖ ^ 2 * ((legendreTransform φ y).toReal)⁻¹)
      (surfaceAreaMeasure φ)) :
    Integrable (functionalLyzEllipsoid φ) volume ∧
      totalMass (functionalLyzEllipsoid φ) =
        Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (lyzMatrix φ).det := by
  have hpd := posDef_lyzMatrix hn hφ hpos hint
  have hgauss := totalMass_exp_neg_posDef hpd
  have heq : functionalLyzEllipsoid φ =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-dotProduct x.ofLp (lyzMatrix φ *ᵥ x.ofLp)) := by
    ext x
    rw [functionalLyzEllipsoid_def, dotProduct_mulVec_lyzMatrix hpos hint x]
  rwa [heq]

/-! ### 2. Property 4.1 & Corollary 4.1: $\mathrm{GL}(n)$ equivariance and affine invariance -/

/-- Log-concave potentials are closed under precomposition with $T \in \mathrm{GL}(n)$. -/
theorem IsLogConcavePotential.comp_linearEquiv {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsLogConcavePotential (φ ∘ T) := by
  rw [isLogConcavePotential_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [map_add, map_smul, map_smul]
    exact hφ.convexOn.2 trivial trivial ha hb hab
  · have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
    have hmap :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))).map_linearMap_addHaar_eq_smul_addHaar hdet
    have hT_meas : Measurable (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      T.toContinuousLinearEquiv.continuous.measurable
    have hf_meas : AEStronglyMeasurable (fun z ↦ Real.exp (-φ z))
        (Measure.map T.toLinearMap volume) := by
      rw [hmap]
      exact (hφ.integrable.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
    exact (integrable_map_measure hf_meas hT_meas.aemeasurable).mp
      (hmap ▸ hφ.integrable.smul_measure ENNReal.ofReal_ne_top)

/-- Legendre transform of $\varphi \circ T$ (`\label{affine-legendre}`, `L522--526`):
$$(\varphi \circ T)^*(y) = \varphi^*(T^{-t} y).$$ -/
theorem legendreTransform_comp_linearEquiv {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    legendreTransform (φ ∘ T) y = legendreTransform φ (invAdjointEquiv T y) := by
  rw [legendreTransform_apply, legendreTransform_apply, ← T.toEquiv.symm.iSup_comp]
  refine iSup_congr fun z ↦ ?_
  have h := inner_apply_invAdjointEquiv T (T.symm z) y
  rw [T.apply_symm_apply] at h
  change (((⟪T.symm z, y⟫ - φ (T (T.symm z)) : ℝ) : EReal)) = _
  rw [← h, T.apply_symm_apply]

/-- Gradient chain rule $\nabla(\varphi \circ T)(y) = T^t \nabla \varphi(T y)$ at differentiability
points of $\varphi \circ T$. -/
theorem gradient_comp_linearEquiv_ae {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      gradient (φ ∘ T) y = (invAdjointEquiv T).symm (gradient φ (T y)) := by
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hmap :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map_linearMap_addHaar_eq_smul_addHaar hdet
  have hqmp : QuasiMeasurePreserving
      (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume volume := by
    refine ⟨T.toContinuousLinearEquiv.continuous.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_⟩
    change Measure.map T.toLinearMap volume s = 0
    rw [hmap, smul_apply, hs0, smul_zero]
  have hd_T : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, DifferentiableAt ℝ φ (T y) :=
    hqmp.ae (ae_differentiableAt_of_convexOn_univ hφ)
  filter_upwards [hd_T] with y hd
  have hT_fderiv : HasFDerivAt (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      T.toLinearMap.toContinuousLinearMap y :=
    T.toLinearMap.toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt (φ ∘ T)
      ((fderiv ℝ φ (T y)).comp T.toLinearMap.toContinuousLinearMap) y :=
    hd.hasFDerivAt.comp y hT_fderiv
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ← inner_gradient_left]
  have h := inner_apply_invAdjointEquiv T v ((invAdjointEquiv T).symm (gradient φ (T y)))
  rw [LinearEquiv.apply_symm_apply] at h
  change ⟪gradient φ (T y), T v⟫ = ⟪(invAdjointEquiv T).symm (gradient φ (T y)), v⟫
  rw [real_inner_comm, h, real_inner_comm]

private lemma integral_comp_linearEquiv_volume {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) :
    ∫ y, g (T y) = |(LinearMap.det T.toLinearMap)⁻¹| * ∫ z, g z := by
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hmap : Measure.map (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume =
      ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • volume :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map_linearMap_addHaar_eq_smul_addHaar hdet
  have hT_meas : Measurable (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    T.toContinuousLinearEquiv.continuous.measurable
  have hint := (integral_map (μ := volume) hT_meas.aemeasurable hg.aestronglyMeasurable).symm
  rwa [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hint

/-- Self first variation under $T \in \mathrm{GL}(n)$ (`L535`):
$\delta J(f \circ T, f \circ T) = |\det T|^{-1} \delta J(f, f)$. -/
theorem firstVariation_self_comp_linearEquiv {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    firstVariation (φ ∘ T) (φ ∘ T) =
      |(LinearMap.det T.toLinearMap)⁻¹| * firstVariation φ φ := by
  have hφT := hφ.comp_linearEquiv T
  have hlsc1 : Measurable (fun x ↦ (legendreTransform (φ ∘ T) x).toReal) :=
    (lowerSemicontinuous_legendreTransform (φ ∘ T)).measurable.ereal_toReal
  have hlsc2 : Measurable (fun x ↦ (legendreTransform φ x).toReal) :=
    (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
  rw [firstVariation_def, integral_surfaceAreaMeasure_eq hφT hlsc1.aestronglyMeasurable,
    firstVariation_def, integral_surfaceAreaMeasure_eq hφ hlsc2.aestronglyMeasurable]
  have hae : (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(φ ∘ T) y) • (legendreTransform (φ ∘ T) (gradient (φ ∘ T) y)).toReal) =ᵐ[volume]
      fun y ↦ Real.exp (-φ (T y)) • (legendreTransform φ (gradient φ (T y))).toReal := by
    filter_upwards [gradient_comp_linearEquiv_ae hφ.convexOn T] with y hg
    dsimp only [Function.comp_apply]
    rw [hg, legendreTransform_comp_linearEquiv, LinearEquiv.apply_symm_apply]
  rw [integral_congr_ae hae]
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-φ z) • (legendreTransform φ (gradient φ z)).toReal) :=
    (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.convexOn).neg).measurable.smul
      (hlsc2.comp (measurable_gradient φ))
  exact integral_comp_linearEquiv_volume T hg_meas

/-- **Property 4.1** (`\label{affine}`, exponent form): for every
$f = e^{-\varphi} \in \mathrm{LC}_n$ and $T \in \mathrm{GL}(n)$,
`lyzExponent (φ ∘ T) x = lyzExponent φ (T x)`. -/
theorem lyzExponent_comp_linearEquiv {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lyzExponent (φ ∘ T) x = lyzExponent φ (T x) := by
  have hφT := hφ.comp_linearEquiv T
  rw [lyzExponent_eq_integral_gradient hφT x, lyzExponent_eq_integral_gradient hφ (T x),
    firstVariation_self_comp_linearEquiv hφ T]
  have hae : (fun y : EuclideanSpace ℝ (Fin n) ↦
      |⟪x, gradient (φ ∘ T) y⟫| ^ 2 *
        ((legendreTransform (φ ∘ T) (gradient (φ ∘ T) y)).toReal)⁻¹ *
        Real.exp (-(φ ∘ T) y)) =ᵐ[volume]
      fun y ↦ |⟪T x, gradient φ (T y)⟫| ^ 2 *
        ((legendreTransform φ (gradient φ (T y))).toReal)⁻¹ * Real.exp (-φ (T y)) := by
    filter_upwards [gradient_comp_linearEquiv_ae hφ.convexOn T] with y hg
    dsimp only [Function.comp_apply]
    have hinner : ⟪x, (invAdjointEquiv T).symm (gradient φ (T y))⟫ =
        ⟪T x, gradient φ (T y)⟫ := by
      have h := inner_apply_invAdjointEquiv T x ((invAdjointEquiv T).symm (gradient φ (T y)))
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [hg, hinner, legendreTransform_comp_linearEquiv, LinearEquiv.apply_symm_apply]
  rw [integral_congr_ae hae]
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hlsc : Measurable (fun z ↦ ((legendreTransform φ z).toReal)⁻¹) :=
    (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      |⟪T x, gradient φ z⟫| ^ 2 *
        ((legendreTransform φ (gradient φ z)).toReal)⁻¹ * Real.exp (-φ z)) :=
    ((((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
      hgrad_meas).pow_const 2).mul (hlsc.comp hgrad_meas)).mul
      (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.convexOn).neg).measurable
  rw [integral_comp_linearEquiv_volume T hg_meas]
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hc_ne : |(LinearMap.det T.toLinearMap)⁻¹| ≠ 0 := abs_ne_zero.mpr (inv_ne_zero hdet)
  field_simp [hc_ne]

/-- **Property 4.1**: for every $f = e^{-\varphi} \in
\mathrm{LC}_n$ and $T \in \mathrm{GL}(n)$,
$$\Gamma_{-2}(f \circ T) = (\Gamma_{-2} f) \circ T.$$ -/
theorem functionalLyzEllipsoid_comp_linearEquiv {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    functionalLyzEllipsoid (φ ∘ T) = functionalLyzEllipsoid φ ∘ T := by
  ext x
  rw [Function.comp_apply, functionalLyzEllipsoid_def, functionalLyzEllipsoid_def,
    lyzExponent_comp_linearEquiv hφ T x]

/-- Dual log-concave transformation $(f \circ T)^\circ(x) = f^\circ(T^{-t} x)$ (`L555--558`). -/
theorem polarLogConcave_comp_linearEquiv {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    polarLogConcave (φ ∘ T) x = polarLogConcave φ (invAdjointEquiv T x) := by
  rw [polarLogConcave_def, polarLogConcave_def, legendreTransform_comp_linearEquiv]

/-- Upper level set transformation $K_t((f \circ T)^\circ) = T^t(K_t(f^\circ))$ (`L555--558`). -/
theorem upperLevelSet_polarLogConcave_comp_linearEquiv {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    upperLevelSet (polarLogConcave (φ ∘ T)) t =
      (invAdjointEquiv T).symm '' upperLevelSet (polarLogConcave φ) t := by
  ext x
  simp only [mem_upperLevelSet_iff, polarLogConcave_comp_linearEquiv, Set.mem_image]
  constructor
  · intro hx
    exact ⟨invAdjointEquiv T x, hx, (invAdjointEquiv T).symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [LinearEquiv.apply_symm_apply]

private lemma coe_symm_invAdjointEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ((invAdjointEquiv T).symm :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.adjoint T.toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  apply ext_inner_left ℝ
  intro z
  rw [LinearMap.adjoint_inner_right]
  have h := inner_apply_invAdjointEquiv T z ((invAdjointEquiv T).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private lemma det_adjoint_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis f]
  have htr : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint f) =
      (LinearMap.toMatrix b.toBasis b.toBasis f)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply]
    have h1 := LinearMap.adjoint_inner_right f (b i) (b j)
    have hbj : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint f) i j =
        ⟪b i, LinearMap.adjoint f (b j)⟫ := by
      simpa [LinearMap.toMatrix_apply] using b.repr_apply_apply (LinearMap.adjoint f (b j)) i
    have hji : LinearMap.toMatrix b.toBasis b.toBasis f j i = ⟪b j, f (b i)⟫ := by
      simpa [LinearMap.toMatrix_apply] using b.repr_apply_apply (f (b i)) j
    rw [hbj, hji, h1, real_inner_comm]
  rw [htr, Matrix.det_transpose]

private lemma measurable_functionalLyzEllipsoid {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ) :
    Measurable (functionalLyzEllipsoid φ) := by
  have : IsFiniteMeasure (surfaceAreaMeasure φ) := (isFiniteMeasure_surfaceAreaMeasure hφ).1
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.mul
      (StronglyMeasurable.integral_prod_right'
        (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          |⟪p.1, p.2⟫| ^ 2 * ((legendreTransform φ p.2).toReal)⁻¹)
        ((((continuous_abs.comp
          (Continuous.inner continuous_fst continuous_snd)).measurable).pow_const 2).mul
          (((lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv).comp
            measurable_snd)).stronglyMeasurable).measurable).neg)

private lemma totalMass_functionalLyzEllipsoid_comp_linearEquiv {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    totalMass (functionalLyzEllipsoid (φ ∘ T)) =
      |(LinearMap.det T.toLinearMap)⁻¹| * totalMass (functionalLyzEllipsoid φ) := by
  rw [functionalLyzEllipsoid_comp_linearEquiv hφ T, totalMass_def, totalMass_def]
  exact integral_comp_linearEquiv_volume T (measurable_functionalLyzEllipsoid hφ)

/-- **Corollary 4.1** (`L546--569`): for every $f = e^{-\varphi} \in \mathrm{LC}_n$,
$T \in \mathrm{GL}(n)$, and $t \in \mathbb{R}$,
$$|K_t((f \circ T)^\circ)| \, J(\Gamma_{-2}(f \circ T)) = |K_t(f^\circ)| \, J(\Gamma_{-2} f).$$ -/
theorem volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    volume.real (upperLevelSet (polarLogConcave (φ ∘ T)) t) *
        totalMass (functionalLyzEllipsoid (φ ∘ T)) =
      volume.real (upperLevelSet (polarLogConcave φ) t) *
        totalMass (functionalLyzEllipsoid φ) := by
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hadj_eq := coe_symm_invAdjointEquiv T
  have hvol : volume.real (upperLevelSet (polarLogConcave (φ ∘ T)) t) =
      |LinearMap.det T.toLinearMap| * volume.real (upperLevelSet (polarLogConcave φ) t) := by
    rw [upperLevelSet_polarLogConcave_comp_linearEquiv, measureReal_def, measureReal_def]
    change (volume (((invAdjointEquiv T).symm :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ''
      upperLevelSet (polarLogConcave φ) t)).toReal = _
    rw [hadj_eq, Measure.addHaar_image_linearMap, det_adjoint_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hvol, totalMass_functionalLyzEllipsoid_comp_linearEquiv hφ T, abs_inv]
  have habs_ne : |LinearMap.det T.toLinearMap| ≠ 0 := abs_ne_zero.mpr hdet
  field_simp [habs_ne]

/-- Extended-real (`ℝ≥0∞`) volume-mass invariance for Corollary 4.1 (covering both finite and
infinite upper-level-set volume). -/
theorem ennreal_volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    volume (upperLevelSet (polarLogConcave (φ ∘ T)) t) *
        ENNReal.ofReal (totalMass (functionalLyzEllipsoid (φ ∘ T))) =
      volume (upperLevelSet (polarLogConcave φ) t) *
        ENNReal.ofReal (totalMass (functionalLyzEllipsoid φ)) := by
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hadj_eq := coe_symm_invAdjointEquiv T
  have hvol : volume (upperLevelSet (polarLogConcave (φ ∘ T)) t) =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| *
        volume (upperLevelSet (polarLogConcave φ) t) := by
    rw [upperLevelSet_polarLogConcave_comp_linearEquiv]
    change volume (((invAdjointEquiv T).symm :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ''
      upperLevelSet (polarLogConcave φ) t) = _
    rw [hadj_eq, Measure.addHaar_image_linearMap, det_adjoint_eq]
  rw [hvol, totalMass_functionalLyzEllipsoid_comp_linearEquiv hφ T,
    ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
  have hcancel : ENNReal.ofReal |LinearMap.det T.toLinearMap| *
      ENNReal.ofReal |LinearMap.det T.toLinearMap|⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hdet),
      ENNReal.ofReal_one]
  calc (ENNReal.ofReal |LinearMap.det T.toLinearMap| *
          volume (upperLevelSet (polarLogConcave φ) t)) *
        (ENNReal.ofReal |LinearMap.det T.toLinearMap|⁻¹ *
          ENNReal.ofReal (totalMass (functionalLyzEllipsoid φ)))
      = (ENNReal.ofReal |LinearMap.det T.toLinearMap| *
          ENNReal.ofReal |LinearMap.det T.toLinearMap|⁻¹) *
        (volume (upperLevelSet (polarLogConcave φ) t) *
          ENNReal.ofReal (totalMass (functionalLyzEllipsoid φ))) := by ring
    _ = volume (upperLevelSet (polarLogConcave φ) t) *
        ENNReal.ofReal (totalMass (functionalLyzEllipsoid φ)) := by rw [hcancel, one_mul]

end Papers.arxiv_2310_12413
