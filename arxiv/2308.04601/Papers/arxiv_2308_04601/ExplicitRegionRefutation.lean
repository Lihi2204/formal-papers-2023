module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04601.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Refutation of the Explicit Elliptical Boundary Claims for $\mathcal{R}_{a, b}$

This module formalizes the parameterization of the torus image
$\mathcal{R}_{a, b} = q(\mathbb{T}_{a, b}^2)$ for $q(x, y) = x + x^{-1} + y + y^{-1}$, proves
joint non-vacuity of the hypotheses of the outer and inner boundary lemmas on $(a, b) = (10, 4)$,
and establishes formal disproofs (under standard Lean axioms) of the claimed elliptical outer and
inner boundary descriptions of $\mathcal{R}_{a, b}$.

For any $a, b > 0$ with $a \neq b$, the true outer boundary of $\mathcal{R}_{a, b}$ is the
Minkowski sum envelope of two non-homothetic ellipses with foci $(\pm 2, 0)$ and semi-axes
$(a + a^{-1}, |a - a^{-1}|)$ and $(b + b^{-1}, |b - b^{-1}|)$, which strictly exceeds the claimed
outer ellipse at points near $(\alpha, \beta) = (\pi/4, \pi/4)$; likewise, when $a b \neq 1$,
$\mathcal{R}_{a, b}$ strictly penetrates the claimed inner ellipse near
$(\alpha, \beta) = (\pi/4, 5\pi/4)$.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Section 5 (`q(x, y)` and $\mathcal{R}_{a, b}$, L581–591): `boydCore`, `boydRegion`,
    `boydParam`, `mem_boydRegion_iff`, `boydBoundedComponent`.
  - Section 5.3, Lemma 5.4 (`\label{bigEll}`, L741–745) and eq. (19) (`\label{bigell*}`,
    L753–755): `BigEllHyp`, `outerEllipseQuad`, `refute_bigEll_forall`, `refute_bigEll`,
    `refute_bigEll_frontier_forall`, `refute_bigEll_frontier`.
  - Section 5.3, Lemma 5.5 (`\label{smallEll}`, L760–770) and eq. (22) (`\label{innerrab*}`,
    L776–778): `SmallEllHyp`, `innerEllipseQuad`, `bigEll_smallEll_hypotheses_nonvacuous`,
    `refute_smallEll_of_mul_ne_one`, `refute_smallEll_of_same_sign`, `refute_smallEll`,
    `refute_smallEll_frontier_of_mul_ne_one`, `refute_smallEll_frontier_of_same_sign`,
    `refute_smallEll_frontier`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open Real Complex Set Filter Topology

/-! ### Core definitions for the Boyd family torus image $\mathcal{R}_{a, b}$ -/

/-- The Laurent polynomial $q(x, y) = x + x^{-1} + y + y^{-1}$ of the Boyd family. -/
def boydCore : LaurentPoly 2 :=
  varX + laurentVarPow 0 (-1) + varY + laurentVarPow 1 (-1)

/-- The torus image $\mathcal{R}_{a, b} = q(\mathbb{T}_{a, b}^2) \subset \mathbb{C}$. -/
def boydRegion (a b : ℝ) : Set ℂ :=
  torusImage (pairRadii a b) boydCore

/-- The bounded component $V_{a, b}$ of $\mathbb{C} \setminus \mathcal{R}_{a, b}$ containing $0$. -/
def boydBoundedComponent (a b : ℝ) : Set ℂ :=
  connectedComponentIn (boydRegion a b)ᶜ 0

/-- Angular parameterization of $\mathcal{R}_{a, b}$:
$(a + a^{-1}) \cos \alpha + (b + b^{-1}) \cos \beta
+ i[(a - a^{-1}) \sin \alpha + (b - b^{-1}) \sin \beta]$. -/
def boydParam (a b α β : ℝ) : ℂ :=
  ⟨(a + a⁻¹) * Real.cos α + (b + b⁻¹) * Real.cos β,
    (a - a⁻¹) * Real.sin α + (b - b⁻¹) * Real.sin β⟩

/-- Literal hypotheses of the outer boundary lemma: $a, b > 0$, $a \neq b$, and
$\sinh^2((x + y)/2)(1 + \cosh x \cosh y) \ge \max\{\sinh^2 x, \sinh^2 y\}$ for
$x = \log a$, $y = \log b$. -/
def BigEllHyp (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧
    max (Real.sinh (Real.log a) ^ 2) (Real.sinh (Real.log b) ^ 2) ≤
      Real.sinh ((Real.log a + Real.log b) / 2) ^ 2 *
        (1 + Real.cosh (Real.log a) * Real.cosh (Real.log b))

/-- Literal hypotheses of the inner boundary lemma: $a, b > 0$, $a \neq b$,
$\min\{|\tanh y \cosh x|, |\tanh x \cosh y|\} > 1$, and
$\cosh^2((x + y)/2)(\cosh x \cosh y - 1) \ge \max\{\sinh^2 x, \sinh^2 y\}$ for
$x = \log a$, $y = \log b$. -/
def SmallEllHyp (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧
    1 < min |Real.tanh (Real.log b) * Real.cosh (Real.log a)|
      |Real.tanh (Real.log a) * Real.cosh (Real.log b)| ∧
    max (Real.sinh (Real.log a) ^ 2) (Real.sinh (Real.log b) ^ 2) ≤
      Real.cosh ((Real.log a + Real.log b) / 2) ^ 2 *
        (Real.cosh (Real.log a) * Real.cosh (Real.log b) - 1)

/-- Quadratic form defining the claimed outer boundary ellipse of $\mathcal{R}_{a, b}$:
$\mathrm{Re}(r)^2 / (\cosh x + \cosh y)^2 + \mathrm{Im}(r)^2 / (\sinh x + \sinh y)^2$. -/
def outerEllipseQuad (a b : ℝ) (r : ℂ) : ℝ :=
  r.re ^ 2 / (Real.cosh (Real.log a) + Real.cosh (Real.log b)) ^ 2 +
    r.im ^ 2 / (Real.sinh (Real.log a) + Real.sinh (Real.log b)) ^ 2

/-- Quadratic form defining the claimed inner boundary ellipse of $\mathcal{R}_{a, b}$:
$\mathrm{Re}(r)^2 / (\cosh x - \cosh y)^2 + \mathrm{Im}(r)^2 / (\sinh x - \sinh y)^2$. -/
def innerEllipseQuad (a b : ℝ) (r : ℂ) : ℝ :=
  r.re ^ 2 / (Real.cosh (Real.log a) - Real.cosh (Real.log b)) ^ 2 +
    r.im ^ 2 / (Real.sinh (Real.log a) - Real.sinh (Real.log b)) ^ 2

theorem boydCore_def :
    boydCore = varX + laurentVarPow 0 (-1) + varY + laurentVarPow 1 (-1) := by rfl

theorem boydRegion_def (a b : ℝ) :
    boydRegion a b = torusImage (pairRadii a b) boydCore := by rfl

theorem boydBoundedComponent_def (a b : ℝ) :
    boydBoundedComponent a b = connectedComponentIn (boydRegion a b)ᶜ 0 := by rfl

theorem boydParam_def (a b α β : ℝ) :
    boydParam a b α β =
      ⟨(a + a⁻¹) * Real.cos α + (b + b⁻¹) * Real.cos β,
        (a - a⁻¹) * Real.sin α + (b - b⁻¹) * Real.sin β⟩ := by rfl

@[simp] theorem boydParam_re (a b α β : ℝ) :
    (boydParam a b α β).re = (a + a⁻¹) * Real.cos α + (b + b⁻¹) * Real.cos β := by rfl

@[simp] theorem boydParam_im (a b α β : ℝ) :
    (boydParam a b α β).im = (a - a⁻¹) * Real.sin α + (b - b⁻¹) * Real.sin β := by rfl

@[simp] theorem bigEllHyp_iff (a b : ℝ) :
    BigEllHyp a b ↔
      0 < a ∧ 0 < b ∧ a ≠ b ∧
        max (Real.sinh (Real.log a) ^ 2) (Real.sinh (Real.log b) ^ 2) ≤
          Real.sinh ((Real.log a + Real.log b) / 2) ^ 2 *
            (1 + Real.cosh (Real.log a) * Real.cosh (Real.log b)) := by rfl

@[simp] theorem smallEllHyp_iff (a b : ℝ) :
    SmallEllHyp a b ↔
      0 < a ∧ 0 < b ∧ a ≠ b ∧
        1 < min |Real.tanh (Real.log b) * Real.cosh (Real.log a)|
          |Real.tanh (Real.log a) * Real.cosh (Real.log b)| ∧
        max (Real.sinh (Real.log a) ^ 2) (Real.sinh (Real.log b) ^ 2) ≤
          Real.cosh ((Real.log a + Real.log b) / 2) ^ 2 *
            (Real.cosh (Real.log a) * Real.cosh (Real.log b) - 1) := by rfl

theorem outerEllipseQuad_def (a b : ℝ) (r : ℂ) :
    outerEllipseQuad a b r =
      r.re ^ 2 / (Real.cosh (Real.log a) + Real.cosh (Real.log b)) ^ 2 +
        r.im ^ 2 / (Real.sinh (Real.log a) + Real.sinh (Real.log b)) ^ 2 := by rfl

theorem innerEllipseQuad_def (a b : ℝ) (r : ℂ) :
    innerEllipseQuad a b r =
      r.re ^ 2 / (Real.cosh (Real.log a) - Real.cosh (Real.log b)) ^ 2 +
        r.im ^ 2 / (Real.sinh (Real.log a) - Real.sinh (Real.log b)) ^ 2 := by rfl

/-! ### Parameterization of $\mathcal{R}_{a, b}$ -/

private lemma evalLaurent_boydCore (z : Fin 2 → ℂ) :
    evalLaurent boydCore z = z 0 + (z 0)⁻¹ + z 1 + (z 1)⁻¹ := by
  rw [boydCore_def, varX_def, varY_def, laurentVarPow_def, laurentVarPow_def,
    laurentVarPow_def, laurentVarPow_def]
  simp only [evalLaurent_add, evalLaurent_single, one_mul, Fin.prod_univ_two]
  simp

private lemma pairRadii_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < pairRadii a b i := by
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private lemma add_inv_mul_exp_I (a α : ℝ) :
    (a : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
      ((a : ℂ) * Complex.exp ((α : ℂ) * Complex.I))⁻¹ =
      ⟨(a + a⁻¹) * Real.cos α, (a - a⁻¹) * Real.sin α⟩ := by
  have hneg : -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [mul_inv, ← Complex.exp_neg, hneg, ← Complex.ofReal_inv]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring

private lemma fourier_one_coe_eq_exp (t : ℝ) :
    (fourier (T := (1 : ℝ)) 1 (t : UnitAddCircle) : ℂ) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Every point of the angular parameterization lies in $\mathcal{R}_{a, b}$. -/
theorem boydParam_mem_boydRegion {a b : ℝ} (α β : ℝ) :
    boydParam a b α β ∈ boydRegion a b := by
  rw [boydRegion_def, mem_torusImage_iff]
  let θ : UnitAddTorus (Fin 2) :=
    ![((α / (2 * Real.pi) : ℝ) : UnitAddCircle), ((β / (2 * Real.pi) : ℝ) : UnitAddCircle)]
  refine ⟨θ, ?_⟩
  rw [evalLaurent_boydCore]
  simp only [torusParam_apply, pairRadii_zero, pairRadii_one, θ, Matrix.cons_val_zero,
    Matrix.cons_val_one, fourier_one_coe_eq_exp]
  have hα : 2 * Real.pi * (α / (2 * Real.pi)) = α := mul_div_cancel₀ α (by positivity)
  have hβ : 2 * Real.pi * (β / (2 * Real.pi)) = β := mul_div_cancel₀ β (by positivity)
  rw [hα, hβ, add_assoc ((a : ℂ) * _ + _), add_inv_mul_exp_I, add_inv_mul_exp_I]
  apply Complex.ext <;> simp

/-- Characterization of membership in $\mathcal{R}_{a, b}$ via `boydParam`. -/
theorem mem_boydRegion_iff {a b : ℝ} (r : ℂ) :
    r ∈ boydRegion a b ↔ ∃ α β : ℝ, boydParam a b α β = r := by
  constructor
  · intro hr
    rw [boydRegion_def, mem_torusImage_iff] at hr
    obtain ⟨θ, rfl⟩ := hr
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (θ 0)
    obtain ⟨t₁, ht₁⟩ := QuotientAddGroup.mk_surjective (θ 1)
    refine ⟨2 * Real.pi * t₀, 2 * Real.pi * t₁, ?_⟩
    rw [evalLaurent_boydCore]
    simp only [torusParam_apply, pairRadii_zero, pairRadii_one, ← ht₀, ← ht₁,
      fourier_one_coe_eq_exp]
    rw [add_assoc ((a : ℂ) * _ + _), add_inv_mul_exp_I, add_inv_mul_exp_I]
    apply Complex.ext <;> simp
  · rintro ⟨α, β, rfl⟩
    exact boydParam_mem_boydRegion α β

/-! ### Hyperbolic identities and standing-hypothesis non-vacuity -/

private lemma cosh_log_eq {a : ℝ} (ha : 0 < a) :
    Real.cosh (Real.log a) = (a + a⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_log ha, Real.exp_neg, Real.exp_log ha]

private lemma sinh_log_eq {a : ℝ} (ha : 0 < a) :
    Real.sinh (Real.log a) = (a - a⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_log ha, Real.exp_neg, Real.exp_log ha]

private lemma tanh_log_eq {a : ℝ} (ha : 0 < a) :
    Real.tanh (Real.log a) = (a - a⁻¹) / (a + a⁻¹) := by
  rw [Real.tanh_eq_sinh_div_cosh, sinh_log_eq ha, cosh_log_eq ha]
  field_simp

private lemma sinh_half_add_sq (x y : ℝ) :
    Real.sinh ((x + y) / 2) ^ 2 = (Real.cosh (x + y) - 1) / 2 := by
  have h1 := Real.cosh_two_mul ((x + y) / 2)
  have h2 := Real.cosh_sq ((x + y) / 2)
  have h3 : 2 * ((x + y) / 2) = x + y := by ring
  rw [h3] at h1
  linarith

private lemma cosh_half_add_sq (x y : ℝ) :
    Real.cosh ((x + y) / 2) ^ 2 = (Real.cosh (x + y) + 1) / 2 := by
  have h1 := Real.cosh_two_mul ((x + y) / 2)
  have h2 := Real.cosh_sq ((x + y) / 2)
  have h3 : 2 * ((x + y) / 2) = x + y := by ring
  rw [h3] at h1
  linarith

/-- Non-vacuity of the standing hypotheses of both explicit boundary lemmas: the pair
$(a, b) = (10, 4)$ (illustrated in Figure 5 of the paper) simultaneously satisfies `BigEllHyp`
and `SmallEllHyp`. -/
theorem bigEll_smallEll_hypotheses_nonvacuous :
    BigEllHyp 10 4 ∧ SmallEllHyp 10 4 := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h40 : (0 : ℝ) < 40 := by norm_num
  have hcx : Real.cosh (Real.log 10) = 101 / 20 := by
    rw [cosh_log_eq h10]; norm_num
  have hsx : Real.sinh (Real.log 10) = 99 / 20 := by
    rw [sinh_log_eq h10]; norm_num
  have hcy : Real.cosh (Real.log 4) = 17 / 8 := by
    rw [cosh_log_eq h4]; norm_num
  have hsy : Real.sinh (Real.log 4) = 15 / 8 := by
    rw [sinh_log_eq h4]; norm_num
  have htx : Real.tanh (Real.log 10) = 99 / 101 := by
    rw [tanh_log_eq h10]; norm_num
  have hty : Real.tanh (Real.log 4) = 15 / 17 := by
    rw [tanh_log_eq h4]; norm_num
  have hcxy : Real.cosh (Real.log 10 + Real.log 4) = 1601 / 80 := by
    rw [← Real.log_mul h10.ne' h4.ne']
    have hmul : (10 : ℝ) * 4 = 40 := by norm_num
    rw [hmul, cosh_log_eq h40]
    norm_num
  have hsh : Real.sinh ((Real.log 10 + Real.log 4) / 2) ^ 2 = 1521 / 160 := by
    rw [sinh_half_add_sq, hcxy]; norm_num
  have hch : Real.cosh ((Real.log 10 + Real.log 4) / 2) ^ 2 = 1681 / 160 := by
    rw [cosh_half_add_sq, hcxy]; norm_num
  refine ⟨⟨h10, h4, by norm_num, ?_⟩, ⟨h10, h4, by norm_num, ?_, ?_⟩⟩
  · rw [hsx, hsy, hsh, hcx, hcy]; norm_num
  · rw [htx, hty, hcx, hcy]; norm_num
  · rw [hsx, hsy, hch, hcx, hcy]; norm_num

/-! ### Derivative helper and topological ray helpers -/

private lemma exists_gt_of_hasDerivAt_ne_zero {g : ℝ → ℝ} {t₀ d : ℝ}
    (hg : HasDerivAt g d t₀) (hd : d ≠ 0) : ∃ t : ℝ, g t₀ < g t := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, slope g t₀ t < 0 :=
      hslope.eventually (Iio_mem_nhds hd_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hmem⟩ := hev
    refine ⟨t₀ - δ / 2, ?_⟩
    have hdist : dist (t₀ - δ / 2) t₀ < δ := by
      rw [Real.dist_eq]
      have hsub : t₀ - δ / 2 - t₀ = -(δ / 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have hne : t₀ - δ / 2 ∈ ({t₀}ᶜ : Set ℝ) := by
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith
    have hlt : slope g t₀ (t₀ - δ / 2) < 0 := hmem hdist hne
    rw [slope_def_field] at hlt
    have hden : (t₀ - δ / 2) - t₀ < 0 := by linarith
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (g (t₀ - δ / 2) - g t₀) / ((t₀ - δ / 2) - t₀) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr hle) hden.le
    linarith
  · have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, 0 < slope g t₀ t :=
      hslope.eventually (Ioi_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hmem⟩ := hev
    refine ⟨t₀ + δ / 2, ?_⟩
    have hdist : dist (t₀ + δ / 2) t₀ < δ := by
      rw [Real.dist_eq]
      have hsub : t₀ + δ / 2 - t₀ = δ / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hδ)]
      linarith
    have hne : t₀ + δ / 2 ∈ ({t₀}ᶜ : Set ℝ) := by
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith
    have hgt : 0 < slope g t₀ (t₀ + δ / 2) := hmem hdist hne
    rw [slope_def_field] at hgt
    have hden : 0 < (t₀ + δ / 2) - t₀ := by linarith
    have hnum : 0 < g (t₀ + δ / 2) - g t₀ := by
      have := mul_pos hgt hden
      rwa [div_mul_cancel₀ _ hden.ne'] at this
    linarith

private lemma exists_lt_of_hasDerivAt_ne_zero {g : ℝ → ℝ} {t₀ d : ℝ}
    (hg : HasDerivAt g d t₀) (hd : d ≠ 0) : ∃ t : ℝ, g t < g t₀ := by
  obtain ⟨t, ht⟩ := exists_gt_of_hasDerivAt_ne_zero hg.neg (neg_ne_zero.mpr hd)
  simp only [Pi.neg_apply] at ht
  exact ⟨t, by linarith⟩

private lemma exists_ray_mem_frontier_of_not_mem_mem {U : Set ℂ} (hU : IsOpen U)
    {r₀ : ℂ} {T : ℝ} (h1T : 1 ≤ T) (h1 : r₀ ∉ U) (hT : (T : ℂ) * r₀ ∈ U) :
    ∃ t : ℝ, 1 ≤ t ∧ (t : ℂ) * r₀ ∈ frontier U := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * r₀
  have hγ : Continuous γ := Complex.continuous_ofReal.mul continuous_const
  let S : Set ℝ := Icc 1 T ∩ γ ⁻¹' Uᶜ
  have hS_closed : IsClosed S := isClosed_Icc.inter (hU.isClosed_compl.preimage hγ)
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, h1T⟩, ?_⟩
    simpa [γ] using h1
  have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨1, h1S⟩ hS_bdd
  have h1_le : 1 ≤ t₀ := ht₀_mem.1.1
  have ht₀_le : t₀ ≤ T := ht₀_mem.1.2
  have ht₀_notU : γ t₀ ∉ U := ht₀_mem.2
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le fun h ↦ by
    rw [h] at ht₀_notU; exact ht₀_notU hT
  have ht₀_clos : γ t₀ ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont := hγ.continuousAt (x := t₀)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hmap⟩ := hcont ε hε
    let t₁ := min T (t₀ + δ / 2)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_memU : γ t₁ ∈ U := by
      by_contra hnot
      have ht₁S : t₁ ∈ S := ⟨⟨h1_le.trans ht₀_lt_t₁.le, min_le_left _ _⟩, hnot⟩
      exact not_le_of_gt ht₀_lt_t₁ (le_csSup hS_bdd ht₁S)
    refine ⟨γ t₁, ht₁_memU, ?_⟩
    rw [dist_comm]
    refine hmap ?_
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
    have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
    linarith
  refine ⟨t₀, h1_le, ?_⟩
  rw [hU.frontier_eq]
  exact ⟨ht₀_clos, ht₀_notU⟩

private lemma exists_seg_mem_frontier_of_mem_not_mem {V : Set ℂ} (hV : IsOpen V)
    {r₀ : ℂ} (h0 : (0 : ℂ) ∈ V) (h1 : r₀ ∉ V) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (t : ℂ) * r₀ ∈ frontier V := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * r₀
  have hγ : Continuous γ := Complex.continuous_ofReal.mul continuous_const
  let S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Vᶜ
  have hS_closed : IsClosed S := isClosed_Icc.inter (hV.isClosed_compl.preimage hγ)
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa [γ] using h1
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
  have h0_le : 0 ≤ t₀ := ht₀_mem.1.1
  have ht₀_le : t₀ ≤ 1 := ht₀_mem.1.2
  have ht₀_notV : γ t₀ ∉ V := ht₀_mem.2
  have h0_lt : 0 < t₀ := lt_of_le_of_ne h0_le fun h ↦ by
    rw [← h] at ht₀_notV; exact ht₀_notV (by simpa [γ] using h0)
  have ht₀_clos : γ t₀ ∈ closure V := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont := hγ.continuousAt (x := t₀)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hmap⟩ := hcont ε hε
    let t₁ := max 0 (t₀ - δ / 2)
    have ht₁_lt_t₀ : t₁ < t₀ := max_lt h0_lt (by linarith)
    have ht₁_memV : γ t₁ ∈ V := by
      by_contra hnot
      have ht₁S : t₁ ∈ S := ⟨⟨le_max_left _ _, ht₁_lt_t₀.le.trans ht₀_le⟩, hnot⟩
      exact not_le_of_gt ht₁_lt_t₀ (csInf_le hS_bdd ht₁S)
    refine ⟨γ t₁, ht₁_memV, ?_⟩
    rw [dist_comm]
    refine hmap ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt_t₀)]
    have : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
    linarith
  refine ⟨t₀, h0_lt, ht₀_le, ?_⟩
  rw [hV.frontier_eq]
  exact ⟨ht₀_clos, ht₀_notV⟩

private lemma outerEllipseQuad_smul (a b t : ℝ) (r : ℂ) :
    outerEllipseQuad a b ((t : ℂ) * r) = t ^ 2 * outerEllipseQuad a b r := by
  simp only [outerEllipseQuad_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero]
  ring

private lemma innerEllipseQuad_smul (a b t : ℝ) (r : ℂ) :
    innerEllipseQuad a b ((t : ℂ) * r) = t ^ 2 * innerEllipseQuad a b r := by
  simp only [innerEllipseQuad_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero]
  ring

/-! ### Universal and literal refutation of Lemma 5.4 -/

private lemma sinh_injective : Function.Injective Real.sinh := by
  intro x y hxy
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg] at hxy
  have hx : 0 < Real.exp x := Real.exp_pos x
  have hy : 0 < Real.exp y := Real.exp_pos y
  have hprod : (Real.exp x - Real.exp y) * (Real.exp x * Real.exp y + 1) = 0 := by
    have h1 : Real.exp x - (Real.exp x)⁻¹ = Real.exp y - (Real.exp y)⁻¹ := by linarith
    have h2 : (Real.exp x - (Real.exp x)⁻¹) * (Real.exp x * Real.exp y) =
        (Real.exp y - (Real.exp y)⁻¹) * (Real.exp x * Real.exp y) :=
      congr_arg (fun t ↦ t * (Real.exp x * Real.exp y)) h1
    field_simp [hx.ne', hy.ne'] at h2
    linarith
  have hpos : 0 < Real.exp x * Real.exp y + 1 := by positivity
  have hexp : Real.exp x = Real.exp y :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')
  exact Real.exp_injective hexp

private lemma sinh_add_ne_zero_of_bigEllHyp {a b : ℝ} (h : BigEllHyp a b) :
    Real.sinh (Real.log a) + Real.sinh (Real.log b) ≠ 0 := by
  rcases h with ⟨ha, hb, hab, hineq⟩
  intro hsum
  have hneg : Real.sinh (Real.log a) = Real.sinh (-Real.log b) := by
    rw [Real.sinh_neg]; linarith
  have hxy : Real.log a = -Real.log b := sinh_injective hneg
  have hadd0 : Real.log a + Real.log b = 0 := by linarith
  rw [hadd0, zero_div, Real.sinh_zero] at hineq
  have h0 : max (Real.sinh (Real.log a) ^ 2) (Real.sinh (Real.log b) ^ 2) ≤ 0 := by
    simpa using hineq
  have hsa : Real.sinh (Real.log a) ^ 2 ≤ 0 := (le_max_left _ _).trans h0
  have hsb : Real.sinh (Real.log b) ^ 2 ≤ 0 := (le_max_right _ _).trans h0
  have ha0 : Real.sinh (Real.log a) = 0 := sq_eq_zero_iff.mp (le_antisymm hsa (sq_nonneg _))
  have hb0 : Real.sinh (Real.log b) = 0 := sq_eq_zero_iff.mp (le_antisymm hsb (sq_nonneg _))
  have hlog : Real.log a = Real.log b := sinh_injective (ha0.trans hb0.symm)
  exact hab (Real.log_injOn_pos ha hb hlog)

/-- Universal refutation of the outer ellipse inequality (eq. (19) / Lemma 5.4): for EVERY pair
$(a, b)$ satisfying `BigEllHyp a b`, there exists $r \in \mathcal{R}_{a, b}$ strictly outside the
claimed outer ellipse. -/
theorem refute_bigEll_forall {a b : ℝ} (h : BigEllHyp a b) :
    ∃ r ∈ boydRegion a b, 4 < outerEllipseQuad a b r := by
  have hS : Real.sinh (Real.log a) + Real.sinh (Real.log b) ≠ 0 :=
    sinh_add_ne_zero_of_bigEllHyp h
  rcases h with ⟨ha, hb, hab, _⟩
  set x := Real.log a
  set y := Real.log b
  set C := Real.cosh x + Real.cosh y
  set S := Real.sinh x + Real.sinh y
  have hC : C ≠ 0 := by
    have hcx : 0 < Real.cosh x := Real.cosh_pos x
    have hcy : 0 < Real.cosh y := Real.cosh_pos y
    linarith
  have hxy : x ≠ y := fun hlog ↦ hab (Real.log_injOn_pos ha hb hlog)
  let g : ℝ → ℝ := fun β ↦ outerEllipseQuad a b (boydParam a b (Real.pi / 4) β)
  have hg_eq : ∀ β : ℝ, g β =
      (2 * Real.cosh x * Real.cos (Real.pi / 4) + 2 * Real.cosh y * Real.cos β) ^ 2 / C ^ 2 +
      (2 * Real.sinh x * Real.sin (Real.pi / 4) + 2 * Real.sinh y * Real.sin β) ^ 2 / S ^ 2 := by
    intro β
    simp only [g, outerEllipseQuad_def, boydParam_re, boydParam_im]
    have hax : a + a⁻¹ = 2 * Real.cosh x := by linarith [cosh_log_eq ha]
    have hbx : b + b⁻¹ = 2 * Real.cosh y := by linarith [cosh_log_eq hb]
    have has : a - a⁻¹ = 2 * Real.sinh x := by linarith [sinh_log_eq ha]
    have hbs : b - b⁻¹ = 2 * Real.sinh y := by linarith [sinh_log_eq hb]
    rw [hax, hbx, has, hbs]
  have hg_val : g (Real.pi / 4) = 4 := by
    rw [hg_eq]
    have hcs : Real.cos (Real.pi / 4) ^ 2 + Real.sin (Real.pi / 4) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hre : 2 * Real.cosh x * Real.cos (Real.pi / 4) +
        2 * Real.cosh y * Real.cos (Real.pi / 4) = 2 * C * Real.cos (Real.pi / 4) := by ring
    have him : 2 * Real.sinh x * Real.sin (Real.pi / 4) +
        2 * Real.sinh y * Real.sin (Real.pi / 4) = 2 * S * Real.sin (Real.pi / 4) := by ring
    rw [hre, him]
    field_simp [hC, hS]
    linarith
  have hg_deriv : HasDerivAt g (4 * Real.sinh (y - x) / (C * S)) (Real.pi / 4) := by
    have hfun : g = fun β ↦
        (2 * Real.cosh x * Real.cos (Real.pi / 4) + 2 * Real.cosh y * Real.cos β) ^ 2 / C ^ 2 +
        (2 * Real.sinh x * Real.sin (Real.pi / 4) + 2 * Real.sinh y * Real.sin β) ^ 2 / S ^ 2 :=
      funext hg_eq
    rw [hfun]
    have h1 : HasDerivAt
        (fun β ↦ 2 * Real.cosh x * Real.cos (Real.pi / 4) + 2 * Real.cosh y * Real.cos β)
        (2 * Real.cosh y * (-Real.sin (Real.pi / 4))) (Real.pi / 4) :=
      ((Real.hasDerivAt_cos (Real.pi / 4)).const_mul (2 * Real.cosh y)).const_add _
    have h2 : HasDerivAt
        (fun β ↦ 2 * Real.sinh x * Real.sin (Real.pi / 4) + 2 * Real.sinh y * Real.sin β)
        (2 * Real.sinh y * Real.cos (Real.pi / 4)) (Real.pi / 4) :=
      ((Real.hasDerivAt_sin (Real.pi / 4)).const_mul (2 * Real.sinh y)).const_add _
    have hd := ((h1.pow 2).div_const (C ^ 2)).add ((h2.pow 2).div_const (S ^ 2))
    convert hd using 1
    have hsc : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
        _ = 2 / 4 := by rw [h2sq]
        _ = 1 / 2 := by norm_num
    have hsinh_sub : Real.sinh (y - x) =
        Real.sinh y * Real.cosh x - Real.cosh y * Real.sinh x := Real.sinh_sub y x
    have hC_def : C = Real.cosh x + Real.cosh y := rfl
    have hS_def : S = Real.sinh x + Real.sinh y := rfl
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hC, hS]
    rw [hsinh_sub, mul_assoc (2 ^ 3), hsc, hC_def, hS_def]
    ring
  have hd_ne : 4 * Real.sinh (y - x) / (C * S) ≠ 0 := by
    have hsyx : Real.sinh (y - x) ≠ 0 := fun h0 ↦ by
      have : y - x = 0 := sinh_injective (by simpa using h0)
      exact hxy (by linarith)
    exact div_ne_zero (mul_ne_zero (by norm_num) hsyx) (mul_ne_zero hC hS)
  obtain ⟨β, hβ⟩ := exists_gt_of_hasDerivAt_ne_zero hg_deriv hd_ne
  rw [hg_val] at hβ
  exact ⟨boydParam a b (Real.pi / 4) β, boydParam_mem_boydRegion (Real.pi / 4) β, hβ⟩

/-- Literal refutation of eq. (19) deduced from Lemma 5.4. -/
theorem refute_bigEll :
    ¬ (∀ a b : ℝ, BigEllHyp a b → ∀ r ∈ boydRegion a b, outerEllipseQuad a b r ≤ 4) := by
  intro hclaim
  obtain ⟨r, hr, hgt⟩ := refute_bigEll_forall bigEll_smallEll_hypotheses_nonvacuous.1
  exact not_le_of_gt hgt (hclaim 10 4 bigEll_smallEll_hypotheses_nonvacuous.1 r hr)

/-- Universal refutation of the outer boundary equality in Lemma 5.4: for
EVERY pair $(a, b)$ satisfying `BigEllHyp a b`, the frontier of the unbounded component
$U_{a, b}$ is not the claimed ellipse `outerEllipseQuad a b r = 4`. -/
theorem refute_bigEll_frontier_forall {a b : ℝ} (h : BigEllHyp a b) :
    frontier (unboundedComponent (pairRadii a b) boydCore) ≠
      {r : ℂ | outerEllipseQuad a b r = 4} := by
  obtain ⟨r₀, hr₀, hgt⟩ := refute_bigEll_forall h
  rcases h with ⟨ha, hb, _, _⟩
  have hpos := pairRadii_pos ha hb
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    rw [h0, outerEllipseQuad_def] at hgt
    norm_num at hgt
  have hnorm_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀_ne
  let R := torusRadius (pairRadii a b) boydCore
  have hR : 0 ≤ R := torusRadius_nonneg hpos boydCore
  let T : ℝ := (R + 1) / ‖r₀‖ + 1
  have h1T : 1 ≤ T := by
    have : 0 ≤ (R + 1) / ‖r₀‖ := div_nonneg (by linarith) hnorm_pos.le
    linarith
  have h1_notU : r₀ ∉ unboundedComponent (pairRadii a b) boydCore := fun hmem ↦
    unboundedComponent_subset_compl_torusImage (pairRadii a b) boydCore hmem hr₀
  have hT_memU : (T : ℂ) * r₀ ∈ unboundedComponent (pairRadii a b) boydCore := by
    refine exterior_subset_unboundedComponent hpos boydCore ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hcalc : T * ‖r₀‖ = R + 1 + ‖r₀‖ := by
      dsimp only [T]
      field_simp [hnorm_pos.ne']
    linarith
  obtain ⟨t, ht1, ht_front⟩ := exists_ray_mem_frontier_of_not_mem_mem
    (isOpen_unboundedComponent hpos boydCore) h1T h1_notU hT_memU
  intro heq
  have hmem : (t : ℂ) * r₀ ∈ {r : ℂ | outerEllipseQuad a b r = 4} := heq ▸ ht_front
  change outerEllipseQuad a b ((t : ℂ) * r₀) = 4 at hmem
  rw [outerEllipseQuad_smul] at hmem
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have h4lt : 4 < t ^ 2 * outerEllipseQuad a b r₀ := by nlinarith
  linarith

/-- Literal refutation of Lemma 5.4: the outer boundary
$\mathrm{frontier}(U_{a, b})$ is not given by `outerEllipseQuad a b r = 4` under `BigEllHyp`. -/
theorem refute_bigEll_frontier :
    ¬ (∀ a b : ℝ, BigEllHyp a b →
      frontier (unboundedComponent (pairRadii a b) boydCore) =
        {r : ℂ | outerEllipseQuad a b r = 4}) := by
  intro hclaim
  exact refute_bigEll_frontier_forall bigEll_smallEll_hypotheses_nonvacuous.1
    (hclaim 10 4 bigEll_smallEll_hypotheses_nonvacuous.1)

/-! ### Universal and literal refutation of Lemma 5.5 -/

private lemma cosh_sub_ne_zero_of_mul_ne_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hmul : a * b ≠ 1) :
    Real.cosh (Real.log a) - Real.cosh (Real.log b) ≠ 0 := by
  rw [cosh_log_eq ha, cosh_log_eq hb]
  intro h0
  have heq : a + a⁻¹ = b + b⁻¹ := by linarith
  have hprod : (a - b) * (a * b - 1) = 0 := by
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hmul_eq : (a + a⁻¹) * (a * b) = (b + b⁻¹) * (a * b) :=
      congr_arg (fun t ↦ t * (a * b)) heq
    field_simp [ha0, hb0] at hmul_eq
    linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hab (sub_eq_zero.mp h1)
  · exact hmul (sub_eq_zero.mp h2)

private lemma mul_ne_one_of_same_sign {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsign : 0 < Real.log a * Real.log b) : a * b ≠ 1 := by
  intro hmul
  have hadd : Real.log a + Real.log b = 0 := by
    rw [← Real.log_mul ha.ne' hb.ne', hmul, Real.log_one]
  have hprod : Real.log a * Real.log b = -(Real.log a) ^ 2 := by
    have : Real.log b = -Real.log a := by linarith
    rw [this]; ring
  nlinarith [sq_nonneg (Real.log a)]

private lemma zero_not_mem_boydRegion {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hmul : a * b ≠ 1) : (0 : ℂ) ∉ boydRegion a b := by
  rw [mem_boydRegion_iff]
  rintro ⟨α, β, h0⟩
  have hre : (a + a⁻¹) * Real.cos α = -((b + b⁻¹) * Real.cos β) := by
    have := congr_arg Complex.re h0
    simp only [boydParam_re, Complex.zero_re] at this
    linarith
  have him : (a - a⁻¹) * Real.sin α = -((b - b⁻¹) * Real.sin β) := by
    have := congr_arg Complex.im h0
    simp only [boydParam_im, Complex.zero_im] at this
    linarith
  have hre2 : (a + a⁻¹) ^ 2 * Real.cos α ^ 2 = (b + b⁻¹) ^ 2 * Real.cos β ^ 2 := by
    calc
      (a + a⁻¹) ^ 2 * Real.cos α ^ 2 = ((a + a⁻¹) * Real.cos α) ^ 2 := by ring
      _ = (-((b + b⁻¹) * Real.cos β)) ^ 2 := by rw [hre]
      _ = (b + b⁻¹) ^ 2 * Real.cos β ^ 2 := by ring
  have him2 : (a - a⁻¹) ^ 2 * Real.sin α ^ 2 = (b - b⁻¹) ^ 2 * Real.sin β ^ 2 := by
    calc
      (a - a⁻¹) ^ 2 * Real.sin α ^ 2 = ((a - a⁻¹) * Real.sin α) ^ 2 := by ring
      _ = (-((b - b⁻¹) * Real.sin β)) ^ 2 := by rw [him]
      _ = (b - b⁻¹) ^ 2 * Real.sin β ^ 2 := by ring
  have hidA : (a + a⁻¹) ^ 2 - (a - a⁻¹) ^ 2 = 4 := by
    field_simp [ha.ne']; ring
  have hidB : (b + b⁻¹) ^ 2 - (b - b⁻¹) ^ 2 = 4 := by
    field_simp [hb.ne']; ring
  have hdiff_ne : (a + a⁻¹) ^ 2 ≠ (b + b⁻¹) ^ 2 := by
    have hc := cosh_sub_ne_zero_of_mul_ne_one ha hb hab hmul
    rw [cosh_log_eq ha, cosh_log_eq hb] at hc
    have hap : 0 < a + a⁻¹ := by positivity
    have hbp : 0 < b + b⁻¹ := by positivity
    intro heq
    apply hc
    nlinarith
  have hα : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hβ : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
  · have hlt' : (a - a⁻¹) ^ 2 < (b - b⁻¹) ^ 2 := by linarith
    have hbp : 0 < (b + b⁻¹) ^ 2 := by positivity
    have hbp' : 0 < (b - b⁻¹) ^ 2 := lt_of_le_of_lt (sq_nonneg _) hlt'
    have h1 : Real.cos β ^ 2 = (a + a⁻¹) ^ 2 / (b + b⁻¹) ^ 2 * Real.cos α ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hbp.ne']
      linarith [hre2]
    have h2 : Real.sin β ^ 2 = (a - a⁻¹) ^ 2 / (b - b⁻¹) ^ 2 * Real.sin α ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hbp'.ne']
      linarith [him2]
    have hr1 : (a + a⁻¹) ^ 2 / (b + b⁻¹) ^ 2 < 1 := (div_lt_one hbp).mpr hlt
    have hr2 : (a - a⁻¹) ^ 2 / (b - b⁻¹) ^ 2 < 1 := (div_lt_one hbp').mpr hlt'
    nlinarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)]
  · have hgt' : (b - b⁻¹) ^ 2 < (a - a⁻¹) ^ 2 := by linarith
    have hap : 0 < (a + a⁻¹) ^ 2 := by positivity
    have hap' : 0 < (a - a⁻¹) ^ 2 := lt_of_le_of_lt (sq_nonneg _) hgt'
    have h1 : Real.cos α ^ 2 = (b + b⁻¹) ^ 2 / (a + a⁻¹) ^ 2 * Real.cos β ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hap.ne']
      linarith [hre2]
    have h2 : Real.sin α ^ 2 = (b - b⁻¹) ^ 2 / (a - a⁻¹) ^ 2 * Real.sin β ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hap'.ne']
      linarith [him2]
    have hr1 : (b + b⁻¹) ^ 2 / (a + a⁻¹) ^ 2 < 1 := (div_lt_one hap).mpr hgt
    have hr2 : (b - b⁻¹) ^ 2 / (a - a⁻¹) ^ 2 < 1 := (div_lt_one hap').mpr hgt'
    nlinarith [sq_nonneg (Real.cos β), sq_nonneg (Real.sin β)]

/-- Universal refutation of the inner ellipse inequality whenever both denominators of
`innerEllipseQuad` are nonzero ($a, b > 0$, $a \neq b$, $a b \neq 1$): there exists
$r \in \mathcal{R}_{a, b}$ strictly inside the claimed inner ellipse. -/
theorem refute_smallEll_of_mul_ne_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hmul : a * b ≠ 1) :
    ∃ r ∈ boydRegion a b, innerEllipseQuad a b r < 4 := by
  set x := Real.log a
  set y := Real.log b
  set C := Real.cosh x - Real.cosh y
  set S := Real.sinh x - Real.sinh y
  have hxy : x ≠ y := fun hlog ↦ hab (Real.log_injOn_pos ha hb hlog)
  have hC : C ≠ 0 := cosh_sub_ne_zero_of_mul_ne_one ha hb hab hmul
  have hS : S ≠ 0 := fun h0 ↦ hxy (sinh_injective (sub_eq_zero.mp h0))
  let f : ℝ → ℝ := fun β ↦ innerEllipseQuad a b (boydParam a b (Real.pi / 4) (β + Real.pi))
  have hf_eq : ∀ β : ℝ, f β =
      (2 * Real.cosh x * Real.cos (Real.pi / 4) - 2 * Real.cosh y * Real.cos β) ^ 2 / C ^ 2 +
      (2 * Real.sinh x * Real.sin (Real.pi / 4) - 2 * Real.sinh y * Real.sin β) ^ 2 / S ^ 2 := by
    intro β
    simp only [f, innerEllipseQuad_def, boydParam_re, boydParam_im,
      Real.cos_add_pi, Real.sin_add_pi]
    have hax : a + a⁻¹ = 2 * Real.cosh x := by linarith [cosh_log_eq ha]
    have hbx : b + b⁻¹ = 2 * Real.cosh y := by linarith [cosh_log_eq hb]
    have has : a - a⁻¹ = 2 * Real.sinh x := by linarith [sinh_log_eq ha]
    have hbs : b - b⁻¹ = 2 * Real.sinh y := by linarith [sinh_log_eq hb]
    rw [hax, hbx, has, hbs]
    ring
  have hf_val : f (Real.pi / 4) = 4 := by
    rw [hf_eq]
    have hcs : Real.cos (Real.pi / 4) ^ 2 + Real.sin (Real.pi / 4) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hre : 2 * Real.cosh x * Real.cos (Real.pi / 4) -
        2 * Real.cosh y * Real.cos (Real.pi / 4) = 2 * C * Real.cos (Real.pi / 4) := by ring
    have him : 2 * Real.sinh x * Real.sin (Real.pi / 4) -
        2 * Real.sinh y * Real.sin (Real.pi / 4) = 2 * S * Real.sin (Real.pi / 4) := by ring
    rw [hre, him]
    field_simp [hC, hS]
    linarith
  have hf_deriv : HasDerivAt f (4 * Real.sinh (x - y) / (C * S)) (Real.pi / 4) := by
    have hfun : f = fun β ↦
        (2 * Real.cosh x * Real.cos (Real.pi / 4) - 2 * Real.cosh y * Real.cos β) ^ 2 / C ^ 2 +
        (2 * Real.sinh x * Real.sin (Real.pi / 4) - 2 * Real.sinh y * Real.sin β) ^ 2 / S ^ 2 :=
      funext hf_eq
    rw [hfun]
    have h1 : HasDerivAt
        (fun β ↦ 2 * Real.cosh x * Real.cos (Real.pi / 4) - 2 * Real.cosh y * Real.cos β)
        (-(2 * Real.cosh y * (-Real.sin (Real.pi / 4)))) (Real.pi / 4) :=
      ((Real.hasDerivAt_cos (Real.pi / 4)).const_mul (2 * Real.cosh y)).const_sub _
    have h2 : HasDerivAt
        (fun β ↦ 2 * Real.sinh x * Real.sin (Real.pi / 4) - 2 * Real.sinh y * Real.sin β)
        (-(2 * Real.sinh y * Real.cos (Real.pi / 4))) (Real.pi / 4) :=
      ((Real.hasDerivAt_sin (Real.pi / 4)).const_mul (2 * Real.sinh y)).const_sub _
    have hd := ((h1.pow 2).div_const (C ^ 2)).add ((h2.pow 2).div_const (S ^ 2))
    convert hd using 1
    have hsc : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
        _ = 2 / 4 := by rw [h2sq]
        _ = 1 / 2 := by norm_num
    have hsinh_sub : Real.sinh (x - y) =
        Real.sinh x * Real.cosh y - Real.cosh x * Real.sinh y := Real.sinh_sub x y
    have hC_def : C = Real.cosh x - Real.cosh y := rfl
    have hS_def : S = Real.sinh x - Real.sinh y := rfl
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hC, hS]
    rw [hsinh_sub, mul_assoc (2 ^ 3), hsc, hC_def, hS_def]
    ring
  have hd_ne : 4 * Real.sinh (x - y) / (C * S) ≠ 0 := by
    have hsxy : Real.sinh (x - y) ≠ 0 := fun h0 ↦ by
      have : x - y = 0 := sinh_injective (by simpa using h0)
      exact hxy (by linarith)
    exact div_ne_zero (mul_ne_zero (by norm_num) hsxy) (mul_ne_zero hC hS)
  obtain ⟨β, hβ⟩ := exists_lt_of_hasDerivAt_ne_zero hf_deriv hd_ne
  rw [hf_val] at hβ
  exact ⟨boydParam a b (Real.pi / 4) (β + Real.pi),
    boydParam_mem_boydRegion (Real.pi / 4) (β + Real.pi), hβ⟩

/-- Universal refutation of the inner ellipse inequality whenever $\log a$ and $\log b$ have the
same sign ($a, b > 1$ or $0 < a, b < 1$) and $a \neq b$. -/
theorem refute_smallEll_of_same_sign {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hsign : 0 < Real.log a * Real.log b) :
    ∃ r ∈ boydRegion a b, innerEllipseQuad a b r < 4 :=
  refute_smallEll_of_mul_ne_one ha hb hab (mul_ne_one_of_same_sign ha hb hsign)

/-- Literal refutation of eq. (22) deduced from Lemma 5.5, witnessed on
$(a, b) = (10, 4)$ where `SmallEllHyp 10 4` holds and both ellipse denominators are strictly
positive. -/
theorem refute_smallEll :
    ¬ (∀ a b : ℝ, SmallEllHyp a b → ∀ r ∈ boydRegion a b, 4 ≤ innerEllipseQuad a b r) := by
  intro hclaim
  obtain ⟨r, hr, hlt⟩ := refute_smallEll_of_mul_ne_one (a := 10) (b := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact not_le_of_gt hlt (hclaim 10 4 bigEll_smallEll_hypotheses_nonvacuous.2 r hr)

/-- Universal refutation of the inner boundary equality in Lemma 5.5 whenever
$a, b > 0$, $a \neq b$, and $a b \neq 1$: the frontier of $V_{a, b}$ is not the claimed ellipse
`innerEllipseQuad a b r = 4`. -/
theorem refute_smallEll_frontier_of_mul_ne_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hmul : a * b ≠ 1) :
    frontier (boydBoundedComponent a b) ≠ {r : ℂ | innerEllipseQuad a b r = 4} := by
  obtain ⟨r₀, hr₀, hlt⟩ := refute_smallEll_of_mul_ne_one ha hb hab hmul
  have hpos := pairRadii_pos ha hb
  have hV_open : IsOpen (boydBoundedComponent a b) :=
    (isClosed_torusImage hpos boydCore).isOpen_compl.connectedComponentIn
  have h0_memV : (0 : ℂ) ∈ boydBoundedComponent a b :=
    mem_connectedComponentIn (zero_not_mem_boydRegion ha hb hab hmul)
  have hr₀_notV : r₀ ∉ boydBoundedComponent a b := fun hmem ↦
    connectedComponentIn_subset (boydRegion a b)ᶜ 0 hmem hr₀
  obtain ⟨t, ht0, ht1, ht_front⟩ := exists_seg_mem_frontier_of_mem_not_mem hV_open h0_memV hr₀_notV
  intro heq
  have hmem : (t : ℂ) * r₀ ∈ {r : ℂ | innerEllipseQuad a b r = 4} := heq ▸ ht_front
  change innerEllipseQuad a b ((t : ℂ) * r₀) = 4 at hmem
  rw [innerEllipseQuad_smul] at hmem
  have hq_nonneg : 0 ≤ innerEllipseQuad a b r₀ := by
    rw [innerEllipseQuad_def]
    positivity
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hlt4 : t ^ 2 * innerEllipseQuad a b r₀ < 4 := by nlinarith
  linarith

/-- Universal refutation of the inner boundary equality in Lemma 5.5 whenever $\log a$ and $\log b$
have the same sign and $a \neq b$. -/
theorem refute_smallEll_frontier_of_same_sign {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hsign : 0 < Real.log a * Real.log b) :
    frontier (boydBoundedComponent a b) ≠ {r : ℂ | innerEllipseQuad a b r = 4} :=
  refute_smallEll_frontier_of_mul_ne_one ha hb hab (mul_ne_one_of_same_sign ha hb hsign)

/-- Literal refutation of Lemma 5.5: the inner boundary
$\mathrm{frontier}(V_{a, b})$ is not given by `innerEllipseQuad a b r = 4` under `SmallEllHyp`,
witnessed on $(a, b) = (10, 4)$. -/
theorem refute_smallEll_frontier :
    ¬ (∀ a b : ℝ, SmallEllHyp a b →
      frontier (boydBoundedComponent a b) = {r : ℂ | innerEllipseQuad a b r = 4}) := by
  intro hclaim
  exact refute_smallEll_frontier_of_mul_ne_one (a := 10) (b := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hclaim 10 4 bigEll_smallEll_hypotheses_nonvacuous.2)

end Papers.arxiv_2308_04601
