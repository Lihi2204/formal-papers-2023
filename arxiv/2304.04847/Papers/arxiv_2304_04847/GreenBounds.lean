module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Papers.arxiv_2304_04847.CharacteristicRoots
public import Papers.arxiv_2304_04847.GreenZero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Small-Delay Green's Kernel Bounds, Contour Shifting, and Lemma 4.1

Analytic estimates for the delayed Fourier Green's kernel `greenKernel c d r₁` from Eq. `(Green)`
of `arXiv:2304.04847` for small diffusion shift `r₁ ≥ 0`:

1. Band lower bounds `(greenDenom c d r₁ ζ)⁻¹ = O((1 + Re ζ ^ 2)⁻¹)` on horizontal strips,
   holomorphicity, real-axis nonvanishing, and integrability of `greenIntegrand c d r₁ t`.
2. Horizontal Cauchy contour-shift identities on holomorphic strips (`horizontal_shift_eq`,
   `fourier_strip_exp_decay`).
3. Uniform exponential decay, continuity, integrability, uniform `O(r₁)` convergence to
   `greenZeroKernel c d`, and `Lemma 4.1` (`lemma_4_1`, `lemma_4_1_greenKernel`).

## Source correspondence

- Eq. `(Green)` and exponential decay bound: `main.tex`,
  Section 3 (`L232`) and Section 4 (`L395`).
- Lemma 4.1: `main.tex`, Section 4, lines 401–418.
-/

namespace Papers.arxiv_2304_04847

open Complex Filter MeasureTheory Metric Set
open scoped Topology Interval

public section

/-! ### 1. Band Bounds, Holomorphicity, and Integrability -/

/-- Exact relation `greenDenom c d r₁ ζ = -charPolyCE c d r₁ (i ζ)`. -/
theorem greenDenom_eq_neg_charPolyCE (c d r₁ : ℝ) (ζ : ℂ) :
    greenDenom c d r₁ ζ = -charPolyCE c d r₁ (Complex.I * ζ) := by
  simp only [greenDenom_apply, charPolyCE_apply]
  have hI2 : (Complex.I * ζ) ^ 2 = -(ζ ^ 2) := by
    calc (Complex.I * ζ) ^ 2 = Complex.I ^ 2 * ζ ^ 2 := by ring
      _ = -(ζ ^ 2) := by rw [Complex.I_sq]; ring
  rw [hI2, show (r₁ : ℂ) * (Complex.I * ζ) = Complex.I * (r₁ : ℂ) * ζ by ring]
  ring

/-- `greenDenom c d r₁ ζ = 0` iff `charPolyCE c d r₁ (i ζ) = 0`. -/
theorem greenDenom_eq_zero_iff (c d r₁ : ℝ) (ζ : ℂ) :
    greenDenom c d r₁ ζ = 0 ↔ charPolyCE c d r₁ (Complex.I * ζ) = 0 := by
  rw [greenDenom_eq_neg_charPolyCE, neg_eq_zero]

/-- `charPolyCE c d r₁` is entire on `ℂ`. -/
theorem differentiable_charPolyCE (c d r₁ : ℝ) : Differentiable ℂ (charPolyCE c d r₁) := by
  rw [charPolyCE_def]; fun_prop

/-- `greenDenom c d r₁` is entire on `ℂ`. -/
theorem differentiable_greenDenom (c d r₁ : ℝ) : Differentiable ℂ (greenDenom c d r₁) := by
  rw [greenDenom_def]; fun_prop

/-- Explicit complex derivative of `charPolyCE c d r₁` at `z`. -/
theorem hasDerivAt_charPolyCE (c d r₁ : ℝ) (z : ℂ) :
    HasDerivAt (charPolyCE c d r₁)
      (2 * z - ((c : ℂ) + ((c : ℂ) * z + (d : ℂ)) * (r₁ : ℂ)) *
        Complex.exp ((r₁ : ℂ) * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + (d : ℂ)) (c : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
  have h3 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((r₁ : ℂ) * w))
      ((r₁ : ℂ) * Complex.exp ((r₁ : ℂ) * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (r₁ : ℂ)).cexp
  have hsub : charPolyCE c d r₁ =
      fun w : ℂ ↦ w ^ 2 - ((c : ℂ) * w + (d : ℂ)) * Complex.exp ((r₁ : ℂ) * w) := by
    ext w; rw [charPolyCE_apply]; ring
  rw [hsub]
  exact (h1.sub (h2.mul h3)).congr_deriv (by ring)

/-- Derivative relation `deriv (greenDenom c d r₁) ζ = -i * deriv (charPolyCE c d r₁) (i ζ)`. -/
theorem deriv_greenDenom_eq (c d r₁ : ℝ) (ζ : ℂ) :
    deriv (greenDenom c d r₁) ζ = -Complex.I * deriv (charPolyCE c d r₁) (Complex.I * ζ) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I ζ := by
    simpa using (hasDerivAt_id ζ).const_mul Complex.I
  have hcomp : HasDerivAt (fun w : ℂ ↦ -charPolyCE c d r₁ (Complex.I * w))
      (-(deriv (charPolyCE c d r₁) (Complex.I * ζ) * Complex.I)) ζ :=
    ((differentiable_charPolyCE c d r₁ (Complex.I * ζ)).hasDerivAt.comp ζ hlin).neg
  have hfun : greenDenom c d r₁ = fun w : ℂ ↦ -charPolyCE c d r₁ (Complex.I * w) :=
    funext (greenDenom_eq_neg_charPolyCE c d r₁)
  rw [hfun, hcomp.deriv]; ring

private lemma eq_ofReal_of_im_zero {ζ : ℂ} (h1 : 0 ≤ ζ.im) (h2 : ζ.im ≤ 0) : ζ = (ζ.re : ℂ) :=
  Complex.ext rfl (le_antisymm h2 h1)

/-- Unit-modulus identity `‖exp (i ξ t)‖ = 1` for real `ξ, t`. -/
theorem norm_exp_I_mul_ofReal (ξ t : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (ξ * t)

/-- Difference-of-inverses identity `a⁻¹ - b⁻¹ = (b - a) * a⁻¹ * b⁻¹`. -/
theorem inv_sub_inv_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = (b - a) * a⁻¹ * b⁻¹ := by
  calc a⁻¹ - b⁻¹ = a⁻¹ * (b * b⁻¹) - (a * a⁻¹) * b⁻¹ := by simp [ha, hb]
    _ = (b - a) * a⁻¹ * b⁻¹ := by ring

private lemma norm_le_abs_re_add {ζ : ℂ} {Sy : ℝ} (hy : |ζ.im| ≤ Sy) :
    ‖ζ‖ ≤ |ζ.re| + Sy := by
  have h1 : ‖(ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I‖ ≤ |ζ.re| + |ζ.im| :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs])
  rw [Complex.re_add_im] at h1; linarith

/-- Uniform quadratic lower bound on `‖greenDenom c d r₁ ζ‖` for large `|Re ζ|` on strips. -/
theorem greenDenom_large_re_lower {c d a b y₁ y₂ : ℝ} (_hab : a ≤ b) (_hy : y₁ ≤ y₂) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ r₁ ∈ Icc a b, ∀ ζ : ℂ,
      y₁ ≤ ζ.im → ζ.im ≤ y₂ → X₀ ≤ |ζ.re| →
      (1 + ζ.re ^ 2) / 4 ≤ ‖greenDenom c d r₁ ζ‖ := by
  set Sr := max |a| |b|; set Sy := max |y₁| |y₂|; set M := Real.exp (Sr * Sy)
  have hSr : 0 ≤ Sr := le_trans (abs_nonneg a) (le_max_left _ _)
  have hM : 0 < M := Real.exp_pos _
  refine ⟨max 2 (4 * |c| * M + 4 * (|c| * Sy + |d|) * M + 2), le_max_left _ _,
    fun r₁ hr₁ ζ hy₁ hy₂ hxX ↦ ?_⟩
  have hr₁_le : |r₁| ≤ Sr := abs_le.mpr ⟨by linarith [hr₁.1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [hr₁.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hy_le : |ζ.im| ≤ Sy := abs_le.mpr ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|],
    by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|]⟩
  have hexp_le : ‖Complex.exp (Complex.I * (r₁ : ℂ) * ζ)‖ ≤ M := by
    rw [Complex.norm_exp, show (Complex.I * (r₁ : ℂ) * ζ).re = -(r₁ * ζ.im) by
      simp [Complex.mul_re, Complex.mul_im] ]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans
      (by rw [abs_mul]; exact mul_le_mul hr₁_le hy_le (abs_nonneg _) hSr))
  have hlin_le : ‖(c : ℂ) * Complex.I * ζ + (d : ℂ)‖ ≤ |c| * (|ζ.re| + Sy) + |d| := by
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    nlinarith [abs_nonneg c, norm_le_abs_re_add hy_le]
  have hpert_le : ‖((c : ℂ) * Complex.I * ζ + (d : ℂ)) *
      Complex.exp (Complex.I * (r₁ : ℂ) * ζ)‖ ≤ (|c| * M) * |ζ.re| + (|c| * Sy + |d|) * M := by
    rw [norm_mul]
    exact (mul_le_mul hlin_le hexp_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hx2 : 2 ≤ |ζ.re| := le_trans (le_max_left _ _) hxX
  have hx_bd : 4 * |c| * M + 4 * (|c| * Sy + |d|) * M + 2 ≤ |ζ.re| :=
    le_trans (le_max_right _ _) hxX
  have hq1 : (|c| * M) * |ζ.re| ≤ |ζ.re| ^ 2 / 4 := by
    have : 4 * (|c| * M) ≤ |ζ.re| := by linarith [show 0 ≤ (|c| * Sy + |d|) * M by positivity]
    nlinarith [abs_nonneg ζ.re]
  have hq2 : (|c| * Sy + |d|) * M ≤ |ζ.re| ^ 2 / 4 := by
    have : 4 * ((|c| * Sy + |d|) * M) ≤ |ζ.re| := by linarith [show 0 ≤ |c| * M by positivity]
    nlinarith
  have hζ2_ge : |ζ.re| ^ 2 ≤ ‖ζ ^ 2‖ := by
    rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ζ) 2
  have hrev := norm_sub_norm_le (ζ ^ 2)
    (-(((c : ℂ) * Complex.I * ζ + (d : ℂ)) * Complex.exp (Complex.I * (r₁ : ℂ) * ζ)))
  rw [sub_neg_eq_add, norm_neg, ← greenDenom_apply] at hrev
  have h1x : 1 + ζ.re ^ 2 ≤ 2 * |ζ.re| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs ζ.re]
  linarith

private theorem greenDenom_band_lower_bound_Icc {c d a b y₁ y₂ : ℝ} (hab : a ≤ b) (hy : y₁ ≤ y₂)
    (hne : ∀ r₁ ∈ Icc a b, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → greenDenom c d r₁ ζ ≠ 0) :
    ∃ C > 0, ∀ r₁ ∈ Icc a b, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ →
      ‖(greenDenom c d r₁ ζ)⁻¹‖ ≤ C / (1 + ζ.re ^ 2) := by
  obtain ⟨X₀, _, hlarge⟩ := greenDenom_large_re_lower (c := c) (d := d) hab hy
  set K : Set (ℝ × ℂ) := Icc a b ×ˢ (Icc (-X₀) X₀ ×ℂ Icc y₁ y₂)
  have hK_ne : K.Nonempty := ⟨(a, (0 : ℝ) + (y₁ : ℂ) * Complex.I),
    ⟨left_mem_Icc.mpr hab, ⟨by simp; linarith, by simp [hy]⟩⟩⟩
  have hcont : Continuous (fun p : ℝ × ℂ ↦ ‖greenDenom c d p.1 p.2‖) := by
    have hfun : (fun p : ℝ × ℂ ↦ greenDenom c d p.1 p.2) = fun p ↦ p.2 ^ 2 +
        ((c : ℂ) * Complex.I * p.2 + (d : ℂ)) * Complex.exp (Complex.I * (p.1 : ℂ) * p.2) := by
      ext p; simp [greenDenom_apply]
    rw [show (fun p : ℝ × ℂ ↦ ‖greenDenom c d p.1 p.2‖) = fun p ↦ ‖_‖ from rfl]
    refine Continuous.norm ?_; rw [hfun]; fun_prop
  obtain ⟨⟨r_min, ζ_min⟩, hmem_min, hmin⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)).exists_isMinOn
      hK_ne hcont.continuousOn
  set m := ‖greenDenom c d r_min ζ_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne r_min hmem_min.1 ζ_min
    hmem_min.2.2.1 hmem_min.2.2.2)
  set C := max 4 (m⁻¹ * (1 + X₀ ^ 2))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun r₁ hr₁ ζ hy₁ hy₂ ↦ ?_⟩
  rw [norm_inv]
  by_cases hre : X₀ ≤ |ζ.re|
  · exact ((inv_anti₀ (by positivity) (hlarge r₁ hr₁ ζ hy₁ hy₂ hre)).trans_eq (inv_div _ _)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hmem : (r₁, ζ) ∈ K :=
      ⟨hr₁, ⟨abs_le.mp (le_of_not_ge hre), ⟨hy₁, hy₂⟩⟩⟩
    have hm_le : m ≤ ‖greenDenom c d r₁ ζ‖ := hmin hmem
    have hsq_le : 1 + ζ.re ^ 2 ≤ 1 + X₀ ^ 2 := by
      rw [← sq_abs ζ.re]; nlinarith [abs_nonneg ζ.re, le_of_not_ge hre]
    have hpos : 0 < 1 + ζ.re ^ 2 := by positivity
    calc ‖greenDenom c d r₁ ζ‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos hm_le
      _ = (m⁻¹ * (1 + ζ.re ^ 2)) / (1 + ζ.re ^ 2) := by field_simp [hpos.ne']
      _ ≤ C / (1 + ζ.re ^ 2) := by gcongr; exact le_trans (by gcongr) (le_max_right _ _)

/-- Uniform band lower bound on `greenDenom c d r₁ ζ` over `r₁ ∈ Icc 0 R₀` and `y₁ ≤ Im ζ ≤ y₂`.
-/
theorem greenDenom_band_lower_bound {c d R₀ y₁ y₂ : ℝ} (hR₀ : 0 ≤ R₀) (hy : y₁ ≤ y₂)
    (hne : ∀ r₁ ∈ Icc 0 R₀, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → greenDenom c d r₁ ζ ≠ 0) :
    ∃ C > 0, ∀ r₁ ∈ Icc 0 R₀, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ →
      ‖(greenDenom c d r₁ ζ)⁻¹‖ ≤ C / (1 + ζ.re ^ 2) :=
  greenDenom_band_lower_bound_Icc hR₀ hy hne

/-- Uniform band lower bound on `greenDenom c d r₁ ζ` shrunk onto an `Ico 0 R₁`. -/
theorem greenDenom_band_lower_bound_Ico {c d R₀ y₁ y₂ : ℝ} (hR₀ : 0 < R₀) (hy : y₁ ≤ y₂)
    (hne : ∀ r₁ ∈ Ico 0 R₀, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → greenDenom c d r₁ ζ ≠ 0) :
    ∃ R₁ > 0, R₁ ≤ R₀ ∧ ∃ C > 0, ∀ r₁ ∈ Ico 0 R₁, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ →
      ‖(greenDenom c d r₁ ζ)⁻¹‖ ≤ C / (1 + ζ.re ^ 2) := by
  set R₁ : ℝ := R₀ / 2
  have hR₁_pos : 0 < R₁ := half_pos hR₀
  obtain ⟨C, hC_pos, hC⟩ := greenDenom_band_lower_bound hR₁_pos.le hy
    fun r₁ hr₁ ↦ hne r₁ ⟨hr₁.1, lt_of_le_of_lt hr₁.2 (by dsimp [R₁]; linarith)⟩
  exact ⟨R₁, hR₁_pos, by dsimp [R₁]; linarith, C, hC_pos,
    fun r₁ hr₁ ↦ hC r₁ (Ico_subset_Icc_self hr₁)⟩

/-- Band lower bound on `greenDenom c d r₁ ζ` for a single fixed `r₁`. -/
theorem greenDenom_strip_lower_bound_single {c d r₁ y₁ y₂ : ℝ} (hy : y₁ ≤ y₂)
    (hne : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → greenDenom c d r₁ ζ ≠ 0) :
    ∃ C > 0, ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ →
      ‖(greenDenom c d r₁ ζ)⁻¹‖ ≤ C / (1 + ζ.re ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := greenDenom_band_lower_bound_Icc (c := c) (d := d)
    (a := r₁) (b := r₁) le_rfl hy fun r hr ↦ by
      rw [mem_Icc] at hr; have : r = r₁ := le_antisymm hr.2 hr.1; subst this; exact hne
  exact ⟨C, hC_pos, fun ζ hy₁ hy₂ ↦ hC r₁ ⟨le_rfl, le_rfl⟩ ζ hy₁ hy₂⟩

/-- Band nonvanishing of `greenDenom c d r₁` on `|Im ζ| ≤ σ₀` for small `r₁ ≥ 0`. -/
theorem greenDenom_band_nonvanishing (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    let σ₀ := min (|quadRootMinus c d| / 2) (quadRootPlus c d / 2)
    0 < σ₀ ∧ ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → greenDenom c d r₁ ζ ≠ 0 := by
  intro σ₀
  obtain ⟨hσ₀, R₀, hR₀, hne⟩ := ce_band_nonvanishing c d hc hd
  refine ⟨hσ₀, R₀, hR₀, fun r₁ hr₁ ζ hζ ↦ ?_⟩
  have him : |(Complex.I * ζ).re| ≤ σ₀ := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, abs_neg]
    exact hζ
  rw [ne_eq, greenDenom_eq_zero_iff]; exact hne r₁ hr₁ (Complex.I * ζ) him

/-- For `d > 0` and small `r₁ ≥ 0`, `greenDenom c d r₁` never vanishes on the real axis. -/
theorem greenDenom_real_ne_zero (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0 := by
  obtain ⟨R₀, hR₀, hne⟩ := ce_no_imag_roots c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ξ ↦ by
    rw [ne_eq, greenDenom_eq_zero_iff, mul_comm]; exact hne r₁ hr₁ ξ⟩

/-- Integrability of `greenIntegrand c d r₁ t` whenever `greenDenom c d r₁` has no real zeros. -/
theorem integrable_greenIntegrand_of_ne_zero {c d r₁ : ℝ}
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) (t : ℝ) :
    Integrable (fun ξ : ℝ ↦ greenIntegrand c d r₁ t ξ) volume := by
  obtain ⟨C, _, hC⟩ := greenDenom_strip_lower_bound_single (c := c) (d := d) (r₁ := r₁)
    (y₁ := 0) (y₂ := 0) le_rfl fun ζ h1 h2 ↦ by rw [eq_ofReal_of_im_zero h1 h2]; exact hne ζ.re
  have hden : Continuous (fun ξ : ℝ ↦ greenDenom c d r₁ (ξ : ℂ)) :=
    (continuous_greenDenom c d r₁).comp Complex.continuous_ofReal
  have hnum : Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) := by fun_prop
  have hcont : Continuous (fun ξ : ℝ ↦ greenIntegrand c d r₁ t ξ) := by
    rw [greenIntegrand_def]; exact hnum.div hden hne
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [greenIntegrand_apply, norm_div, norm_exp_I_mul_ofReal, one_div, ← norm_inv]
  simpa [div_eq_mul_inv] using hC (ξ : ℂ) (by simp) (by simp)

/-- Integrability of `greenIntegrand c d r₁ t` on `ℝ` for small `r₁ ≥ 0`. -/
theorem integrable_greenIntegrand (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      Integrable (fun ξ : ℝ ↦ greenIntegrand c d r₁ t ξ) volume := by
  obtain ⟨R₀, hR₀, hne⟩ := greenDenom_real_ne_zero c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ t ↦ integrable_greenIntegrand_of_ne_zero (hne r₁ hr₁) t⟩

/-! ### 2. Horizontal Contour-Shift Machinery -/

private lemma norm_exp_I_mul_add_I (y t ξ : ℝ) :
    ‖Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))‖ =
      Real.exp (-y * t) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_im, mul_im, one_mul,
    zero_add, sub_self]
  ring

/-- Uniform exponential bound on `exp (i ζ t)` across a horizontal strip `y₁ ≤ Im ζ ≤ y₂`. -/
theorem norm_exp_I_mul_le_strip {y₁ y₂ t : ℝ} {ζ : ℂ} (h1 : y₁ ≤ ζ.im) (h2 : ζ.im ≤ y₂) :
    ‖Complex.exp (Complex.I * ζ * (t : ℂ))‖ ≤ Real.exp (max (-y₁ * t) (-y₂ * t)) := by
  have hexp_re : (Complex.I * ζ * (t : ℂ)).re = -(ζ.im * t) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [Complex.norm_exp, hexp_re]
  refine Real.exp_le_exp.mpr ?_
  rcases le_total 0 t with ht | ht
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact le_trans (by nlinarith) (le_max_right _ _)

/-- Integrability of `exp (i (ξ + y i) t) * G (ξ + y i)` along a horizontal line. -/
theorem integrable_exp_mul_of_bound {G : ℂ → ℂ} {y t C : ℝ}
    (hcont : Continuous (fun ξ : ℝ ↦ G ((ξ : ℂ) + (y : ℂ) * Complex.I)))
    (hbd : ∀ ξ : ℝ, ‖G ((ξ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + ξ ^ 2)) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        G ((ξ : ℂ) + (y : ℂ) * Complex.I)) volume := by
  have hfc : Continuous (fun ξ : ℝ ↦
      Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        G ((ξ : ℂ) + (y : ℂ) * Complex.I)) :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))).mul hcont
  refine (integrable_inv_one_add_sq.const_mul (Real.exp (-y * t) * C)).mono'
    hfc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_exp_I_mul_add_I]
  simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left (hbd ξ) (Real.exp_pos _).le

/-- Exponential bound `(C / 2) * exp (-y * t)` for a shifted horizontal Fourier integral. -/
theorem fourier_line_norm_le {G : ℂ → ℂ} {y t C : ℝ}
    (hcont : Continuous (fun ξ : ℝ ↦ G ((ξ : ℂ) + (y : ℂ) * Complex.I)))
    (hbd : ∀ ξ : ℝ, ‖G ((ξ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + ξ ^ 2)) :
    |(2 * Real.pi)⁻¹ * (∫ ξ : ℝ,
      Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        G ((ξ : ℂ) + (y : ℂ) * Complex.I)).re| ≤ (C / 2) * Real.exp (-y * t) := by
  have hint := integrable_exp_mul_of_bound (t := t) hcont hbd
  set Ival : ℂ := ∫ ξ : ℝ,
    Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
      G ((ξ : ℂ) + (y : ℂ) * Complex.I)
  have hnorm : ‖Ival‖ ≤ Real.exp (-y * t) * C * Real.pi := by
    calc ‖Ival‖
        ≤ ∫ ξ : ℝ, ‖Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
            G ((ξ : ℂ) + (y : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, (Real.exp (-y * t) * C) * (1 + ξ ^ 2)⁻¹ := by
          refine integral_mono hint.norm (integrable_inv_one_add_sq.const_mul _) fun ξ ↦ ?_
          rw [norm_mul, norm_exp_I_mul_add_I]
          simpa [div_eq_mul_inv, mul_assoc] using
            mul_le_mul_of_nonneg_left (hbd ξ) (Real.exp_pos _).le
      _ = Real.exp (-y * t) * C * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  calc (2 * Real.pi)⁻¹ * |Ival.re|
      ≤ (2 * Real.pi)⁻¹ * ‖Ival‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
        (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-y * t) * C * Real.pi) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (C / 2) * Real.exp (-y * t) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

/-- Vanishing of vertical rectangle sides as `|s A| → ∞`. -/
theorem tendsto_vert_integral_zero {H : ℂ → ℂ} {s : ℝ → ℝ} {y₁ y₂ X₀ M : ℝ}
    (hy : y₁ ≤ y₂) (hs_ge : ∀ᶠ A in atTop, X₀ ≤ |s A|)
    (hs_top : Tendsto (fun A ↦ |s A|) atTop atTop)
    (hbd : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → X₀ ≤ |ζ.re| → ‖H ζ‖ ≤ M / (1 + ζ.re ^ 2)) :
    Tendsto (fun A : ℝ ↦ Complex.I •
      ∫ y : ℝ in y₁..y₂, H ((s A : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hden : Tendsto (fun A : ℝ ↦ 1 + (s A) ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (by simpa only [Function.comp_def, sq_abs] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_top)
  have hlim : Tendsto (fun A : ℝ ↦ M / (1 + (s A) ^ 2) * |y₂ - y₁|) atTop (𝓝 0) := by
    have hinv : Tendsto (fun A : ℝ ↦ M * (1 + (s A) ^ 2)⁻¹ * |y₂ - y₁|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)).mul_const |y₂ - y₁|
    exact hinv.congr (fun A ↦ by ring)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hs_ge] with A hA
  rw [norm_smul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy_u ↦ ?_
  rw [uIoc_of_le hy] at hy_u
  simpa using hbd ((s A : ℂ) + (y : ℂ) * Complex.I) (by simp [hy_u.1.le]) (by simp [hy_u.2])
    (by simpa using hA)

private lemma horizontal_shift_eq {G : ℂ → ℂ} {y₁ y₂ t C : ℝ} (hy : y₁ ≤ y₂)
    (hdiff : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → DifferentiableAt ℂ G ζ)
    (hbound : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → ‖G ζ‖ ≤ C / (1 + ζ.re ^ 2)) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ)) *
        G ((ξ : ℂ) + (y₁ : ℂ) * Complex.I)) =
      (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ)) *
        G ((ξ : ℂ) + (y₂ : ℂ) * Complex.I)) := by
  set F : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I * ζ * (t : ℂ)) * G ζ
  set Mt : ℝ := Real.exp (max (-y₁ * t) (-y₂ * t))
  have hF_bd : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → ‖F ζ‖ ≤ (Mt * C) / (1 + ζ.re ^ 2) := by
    intro ζ h1 h2
    rw [show F ζ = Complex.exp (Complex.I * ζ * (t : ℂ)) * G ζ by rfl, norm_mul]
    calc ‖Complex.exp (Complex.I * ζ * (t : ℂ))‖ * ‖G ζ‖
        ≤ Mt * (C / (1 + ζ.re ^ 2)) := mul_le_mul (norm_exp_I_mul_le_strip h1 h2)
          (hbound ζ h1 h2) (norm_nonneg _) (Real.exp_pos _).le
      _ = (Mt * C) / (1 + ζ.re ^ 2) := by ring
  have hF_diff : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → DifferentiableAt ℂ F ζ := fun ζ h1 h2 ↦
    (((differentiableAt_id.const_mul Complex.I).mul_const (t : ℂ)).cexp).mul (hdiff ζ h1 h2)
  have hint_horiz : ∀ y₀ ∈ Icc y₁ y₂,
      Integrable (fun ξ : ℝ ↦ F ((ξ : ℂ) + (y₀ : ℂ) * Complex.I)) volume := fun y₀ hy₀ ↦ by
    have hcont : Continuous (fun ξ : ℝ ↦ G ((ξ : ℂ) + (y₀ : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun ξ ↦
        (hdiff _ (by simp [hy₀.1]) (by simp [hy₀.2])).continuousAt.comp
          (Complex.continuous_ofReal.add continuous_const).continuousAt
    exact integrable_exp_mul_of_bound (t := t) hcont fun ξ ↦ by
      simpa using hbound ((ξ : ℂ) + (y₀ : ℂ) * Complex.I) (by simp [hy₀.1]) (by simp [hy₀.2])
  have hbot := intervalIntegral_tendsto_integral (hint_horiz y₁ (left_mem_Icc.mpr hy))
    tendsto_neg_atTop_atBot tendsto_id
  have htop := intervalIntegral_tendsto_integral (hint_horiz y₂ (right_mem_Icc.mpr hy))
    tendsto_neg_atTop_atBot tendsto_id
  have hvert1 := tendsto_vert_integral_zero (H := F) (s := id) (X₀ := 0) hy
    (Eventually.of_forall fun _ ↦ abs_nonneg _) tendsto_abs_atTop_atTop
    fun ζ h1 h2 _ ↦ hF_bd ζ h1 h2
  have hvert2 := tendsto_vert_integral_zero (H := F) (s := fun A ↦ -A) (X₀ := 0) hy
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (by simpa using tendsto_abs_atTop_atTop)
    fun ζ h1 h2 _ ↦ hF_bd ζ h1 h2
  have hrect : ∀ A : ℝ, 0 ≤ A →
      (∫ ξ : ℝ in (-A)..A, F ((ξ : ℂ) + (y₁ : ℂ) * Complex.I)) -
        (∫ ξ : ℝ in (-A)..A, F ((ξ : ℂ) + (y₂ : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in y₁..y₂, F ((A : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in y₁..y₂, F (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro A _
    have hdiff_on : DifferentiableOn ℂ F ([[-A, A]] ×ℂ [[y₁, y₂]]) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hy]
      intro ζ hζ; exact (hF_diff ζ hζ.2.1 hζ.2.2).differentiableWithinAt
    simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F ⟨-A, y₁⟩ ⟨A, y₂⟩ hdiff_on
  have hlim : Tendsto (fun A : ℝ ↦
      (∫ ξ : ℝ in (-A)..A, F ((ξ : ℂ) + (y₁ : ℂ) * Complex.I)) -
        (∫ ξ : ℝ in (-A)..A, F ((ξ : ℂ) + (y₂ : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in y₁..y₂, F ((A : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in y₁..y₂, F (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ ξ : ℝ, F ((ξ : ℂ) + (y₁ : ℂ) * Complex.I)) -
        (∫ ξ : ℝ, F ((ξ : ℂ) + (y₂ : ℂ) * Complex.I)))) := by
    simpa using ((hbot.sub htop).add hvert1).sub hvert2
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    (eventually_atTop.mpr ⟨0, hrect⟩))

private lemma horizontal_shift_zero_to_y {G : ℂ → ℂ} {y t C : ℝ}
    (hdiff : ∀ ζ : ℂ, min 0 y ≤ ζ.im → ζ.im ≤ max 0 y → DifferentiableAt ℂ G ζ)
    (hbound : ∀ ζ : ℂ, min 0 y ≤ ζ.im → ζ.im ≤ max 0 y → ‖G ζ‖ ≤ C / (1 + ζ.re ^ 2)) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * G (ξ : ℂ)) =
      (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        G ((ξ : ℂ) + (y : ℂ) * Complex.I)) := by
  rcases le_total 0 y with hy | hy
  · simpa using horizontal_shift_eq (G := G) (y₁ := 0) (y₂ := y) (t := t) hy
      (fun ζ h1 h2 ↦ hdiff ζ (le_trans (min_le_left _ _) h1) (le_trans h2 (le_max_right _ _)))
      (fun ζ h1 h2 ↦ hbound ζ (le_trans (min_le_left _ _) h1) (le_trans h2 (le_max_right _ _)))
  · simpa using (horizontal_shift_eq (G := G) (y₁ := y) (y₂ := 0) (t := t) hy
      (fun ζ h1 h2 ↦ hdiff ζ (le_trans (min_le_right _ _) h1) (le_trans h2 (le_max_left _ _)))
      (fun ζ h1 h2 ↦
        hbound ζ (le_trans (min_le_right _ _) h1) (le_trans h2 (le_max_left _ _)))).symm

/-- Exponential decay `(C / 2) * exp (-σ₀ * |t|)` for an inverse Fourier transform analytic in
`|Im ζ| ≤ σ₀`. -/
theorem fourier_strip_exp_decay {G : ℂ → ℂ} {σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hdiff : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → DifferentiableAt ℂ G ζ)
    (hbound : ∀ ζ : ℂ, |ζ.im| ≤ σ₀ → ‖G ζ‖ ≤ C / (1 + ζ.re ^ 2)) (t : ℝ) :
    |((2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * G (ξ : ℂ)).re| ≤
      (C / 2) * Real.exp (-σ₀ * |t|) := by
  have hshift_to : ∀ y : ℝ, |y| ≤ σ₀ →
      |((2 * Real.pi : ℂ)⁻¹ *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * G (ξ : ℂ)).re| ≤
        (C / 2) * Real.exp (-y * t) := by
    intro y hy
    have hmin : -σ₀ ≤ min 0 y := le_min (neg_nonpos.mpr hσ₀.le) (abs_le.mp hy).1
    have hmax : max 0 y ≤ σ₀ := max_le hσ₀.le (abs_le.mp hy).2
    have hshift := horizontal_shift_zero_to_y (G := G) (y := y) (t := t)
      (fun ζ h1 h2 ↦ hdiff ζ (abs_le.mpr ⟨hmin.trans h1, h2.trans hmax⟩))
      (fun ζ h1 h2 ↦ hbound ζ (abs_le.mpr ⟨hmin.trans h1, h2.trans hmax⟩))
    have hcont : Continuous (fun ξ : ℝ ↦ G ((ξ : ℂ) + (y : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun ξ ↦
        (hdiff _ (by simpa using hy)).continuousAt.comp
          (Complex.continuous_ofReal.add continuous_const).continuousAt
    have hline := fourier_line_norm_le (G := G) (y := y) (t := t) hcont
      fun ξ ↦ by simpa using hbound ((ξ : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy)
    have h2pi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rwa [hshift, h2pi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using hshift_to σ₀ (by rw [abs_of_pos hσ₀])
  · simpa [abs_of_nonpos ht, neg_mul, mul_neg] using
      hshift_to (-σ₀) (by rw [abs_neg, abs_of_pos hσ₀])

/-! ### 3. Exponential Decay, Continuity, Uniform Approximation, and Lemma 4.1 -/

private lemma integrable_exp_neg_mul_abs {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ ↦ Real.exp (-σ * |t|)) volume := by
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * |t|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hσ 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos (mem_Iic.mp ht), mul_neg, neg_mul, neg_neg]
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * |t|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp ht)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- A measurable function with exponential tail decay is integrable on `ℝ`. -/
theorem integrable_of_exp_decay {f : ℝ → ℝ} {σ K : ℝ} (hσ : 0 < σ)
    (hm : AEStronglyMeasurable f volume)
    (hdecay : ∀ t : ℝ, |f t| ≤ K * Real.exp (-σ * |t|)) : Integrable f volume := by
  refine ((integrable_exp_neg_mul_abs hσ).const_mul K).mono' hm
    (Eventually.of_forall fun t ↦ ?_)
  simpa [Real.norm_eq_abs] using hdecay t

/-- Uniform integrability from continuity and exponential decay on small-delay intervals. -/
theorem exists_integrable_of_cont_decay {f : ℝ → ℝ → ℝ}
    (hc : ∃ R₁ > 0, ∀ r₁ ∈ Ico 0 R₁, Continuous (f r₁))
    (hd : ∃ R₂ > 0, ∃ σ > 0, ∃ K > 0, ∀ r₁ ∈ Ico 0 R₂, ∀ t : ℝ,
      |f r₁ t| ≤ K * Real.exp (-σ * |t|)) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Integrable (f r₁) volume := by
  obtain ⟨R₁, hR₁, hc₁⟩ := hc; obtain ⟨R₂, hR₂, σ, hσ, K, _, hdec⟩ := hd
  exact ⟨min R₁ R₂, lt_min hR₁ hR₂, fun r₁ hr₁ ↦ integrable_of_exp_decay hσ
    (hc₁ r₁ ⟨hr₁.1, lt_of_lt_of_le hr₁.2 (min_le_left _ _)⟩).aestronglyMeasurable
    (hdec r₁ ⟨hr₁.1, lt_of_lt_of_le hr₁.2 (min_le_right _ _)⟩)⟩

/-- Continuity of the real part of an inverse Fourier integral dominated by `C / (1 + ξ²)`. -/
theorem continuous_fourier_re_of_bound {g : ℝ → ℂ} {C : ℝ}
    (hg : Continuous g) (hbd : ∀ ξ : ℝ, ‖g ξ‖ ≤ C / (1 + ξ ^ 2)) :
    Continuous (fun t : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * g ξ).re) := by
  have hcont_int : Continuous (fun t : ℝ ↦
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * g ξ) := by
    refine continuous_of_dominated (bound := fun ξ : ℝ ↦ C * (1 + ξ ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul C) ?_
    · exact fun t ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul hg).aestronglyMeasurable
    · refine fun t ↦ Eventually.of_forall fun ξ ↦ ?_
      rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
      simpa [div_eq_mul_inv] using hbd ξ
    · exact Eventually.of_forall fun ξ ↦ by fun_prop
  exact Complex.continuous_re.comp (continuous_const.mul hcont_int)

private lemma greenKernel_eq_fourier_inv (c d r₁ t : ℝ) :
    greenKernel c d r₁ t = ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        (greenDenom c d r₁ (ξ : ℂ))⁻¹).re := by
  have h2pi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [greenKernel_apply, h2pi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  simp only [greenIntegrand_def, div_eq_mul_inv]

/-- Uniform exponential decay of `greenKernel c d r₁ t` for `0 < c`, `0 < d`, and small `r₁ ≥ 0`.
-/
theorem greenKernel_exp_decay (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∃ σ₁ > 0, ∃ K₁ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      |greenKernel c d r₁ t| ≤ K₁ * Real.exp (-σ₁ * |t|) := by
  obtain ⟨hσ₀, R_ce, hR_ce, hne⟩ := greenDenom_band_nonvanishing c d hc hd
  set σ₀ := min (|quadRootMinus c d| / 2) (quadRootPlus c d / 2)
  obtain ⟨R₀, hR₀, hR₀_le, C, hC_pos, hC⟩ := greenDenom_band_lower_bound_Ico hR_ce
    (by linarith : -σ₀ ≤ σ₀) fun r₁ hr₁ ζ h1 h2 ↦ hne r₁ hr₁ ζ (abs_le.mpr ⟨h1, h2⟩)
  refine ⟨R₀, hR₀, σ₀, hσ₀, C / 2, half_pos hC_pos, fun r₁ hr₁ t ↦ ?_⟩
  have hr₁_ce : r₁ ∈ Ico 0 R_ce := ⟨hr₁.1, lt_of_lt_of_le hr₁.2 hR₀_le⟩
  rw [greenKernel_eq_fourier_inv]
  exact fourier_strip_exp_decay (G := fun w ↦ (greenDenom c d r₁ w)⁻¹) hσ₀
    (fun ζ hζ ↦ (differentiable_greenDenom c d r₁ ζ).inv (hne r₁ hr₁_ce ζ hζ))
    (fun ζ hζ ↦ hC r₁ hr₁ ζ (abs_le.mp hζ).1 (abs_le.mp hζ).2) t

/-- Continuity of `greenKernel c d r₁` whenever `greenDenom c d r₁` has no real zeros. -/
theorem greenKernel_continuous_of_ne_zero {c d r₁ : ℝ}
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0) : Continuous (greenKernel c d r₁) := by
  obtain ⟨C, _, hC⟩ := greenDenom_strip_lower_bound_single (c := c) (d := d) (r₁ := r₁)
    (y₁ := 0) (y₂ := 0) le_rfl fun ζ h1 h2 ↦ by rw [eq_ofReal_of_im_zero h1 h2]; exact hne ζ.re
  have hden : Continuous (fun ξ : ℝ ↦ greenDenom c d r₁ (ξ : ℂ)) :=
    (continuous_greenDenom c d r₁).comp Complex.continuous_ofReal
  exact (continuous_fourier_re_of_bound (g := fun ξ : ℝ ↦ (greenDenom c d r₁ (ξ : ℂ))⁻¹)
    (hden.inv₀ hne) fun ξ ↦ by simpa using hC (ξ : ℂ) (by simp) (by simp)).congr
    (fun t ↦ (greenKernel_eq_fourier_inv c d r₁ t).symm)

/-- Continuity of `greenKernel c d r₁` for `d > 0` and small `r₁ ≥ 0`. -/
theorem greenKernel_continuous (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Continuous (greenKernel c d r₁) := by
  obtain ⟨R₀, hR₀, hne⟩ := greenDenom_real_ne_zero c d hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ↦ greenKernel_continuous_of_ne_zero (hne r₁ hr₁)⟩

/-- Integrability of `greenKernel c d r₁` given real-axis nonvanishing and exponential decay. -/
theorem greenKernel_integrable_of_exp_decay {c d r₁ σ₁ K₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hne : ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0)
    (hdecay : ∀ t : ℝ, |greenKernel c d r₁ t| ≤ K₁ * Real.exp (-σ₁ * |t|)) :
    Integrable (greenKernel c d r₁) volume :=
  integrable_of_exp_decay hσ₁ (greenKernel_continuous_of_ne_zero hne).aestronglyMeasurable hdecay

/-- Integrability of `greenKernel c d r₁` for `c > 0`, `d > 0`, and small `r₁ ≥ 0`. -/
theorem greenKernel_integrable (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, Integrable (greenKernel c d r₁) volume :=
  exists_integrable_of_cont_decay (greenKernel_continuous c d hd)
    (greenKernel_exp_decay c d hc hd)

private lemma norm_exp_ofReal_mul_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hderiv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((x : ℂ) * Complex.I)) univ x := fun x _ ↦
    ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp.congr_deriv
      (by simp [mul_comm])).hasDerivWithinAt
  have hnorm : ∀ x ∈ (univ : Set ℝ),
      ‖Complex.I * Complex.exp ((x : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm (mem_univ 0) (mem_univ u)

/-- Explicit real-axis bound `‖(greenDenom c d 0 ξ)⁻¹‖ ≤ max 1 d⁻¹ / (1 + ξ²)`. -/
theorem norm_greenDenom_zero_inv_le (c d : ℝ) (hd : 0 < d) (ξ : ℝ) :
    ‖(greenDenom c d 0 (ξ : ℂ))⁻¹‖ ≤ max 1 d⁻¹ / (1 + ξ ^ 2) := by
  have hpos : 0 < ξ ^ 2 + d := by positivity
  rw [norm_inv]
  refine (inv_anti₀ hpos (norm_greenDenom_zero_ge c d hd ξ)).trans ?_
  have hd_le : 1 ≤ max 1 d⁻¹ * d :=
    (inv_mul_cancel₀ hd.ne').symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
  have hx_le : ξ ^ 2 ≤ max 1 d⁻¹ * ξ ^ 2 := by nlinarith [le_max_left (1 : ℝ) d⁻¹, sq_nonneg ξ]
  rw [le_div_iff₀ (by positivity : 0 < 1 + ξ ^ 2), inv_mul_le_iff₀ hpos]
  nlinarith

/-- Exact difference `greenDenom c d 0 ζ - greenDenom c d r₁ ζ`. -/
theorem greenDenom_zero_sub (c d r₁ : ℝ) (ζ : ℂ) :
    greenDenom c d 0 ζ - greenDenom c d r₁ ζ =
      ((c : ℂ) * Complex.I * ζ + (d : ℂ)) * (1 - Complex.exp (Complex.I * (r₁ : ℂ) * ζ)) := by
  simp only [greenDenom_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  ring

/-- Uniform `O(r₁)` error bound between `greenKernel c d r₁ t` and `greenZeroKernel c d t`. -/
theorem greenKernel_uniform_abs_sub_greenZero (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∃ C > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ,
      |greenKernel c d r₁ t - greenZeroKernel c d t| ≤ C * r₁ := by
  obtain ⟨R_ce, hR_ce, hne⟩ := greenDenom_real_ne_zero c d hd
  obtain ⟨R₀, hR₀, hR₀_le, C₁, hC₁_pos, hC₁⟩ := greenDenom_band_lower_bound_Ico hR_ce
    (y₁ := 0) (y₂ := 0) le_rfl fun r₁ hr₁ ζ h1 h2 ↦ by
      rw [eq_ofReal_of_im_zero h1 h2]; exact hne r₁ hr₁ ζ.re
  set C₀ : ℝ := max 1 d⁻¹
  set C : ℝ := ((|c| + d) * C₁ * C₀) / 2
  refine ⟨R₀, hR₀, C, by positivity, fun r₁ hr₁ t ↦ ?_⟩
  have hr₁_nn : 0 ≤ r₁ := hr₁.1
  have hr₁_ce : r₁ ∈ Ico 0 R_ce := ⟨hr₁_nn, lt_of_lt_of_le hr₁.2 hR₀_le⟩
  have hint₁ := integrable_greenIntegrand_of_ne_zero (hne r₁ hr₁_ce) t
  have hint₀ := integrable_greenIntegrand_zero c d hd t
  rw [greenZeroKernel_eq_greenKernel_zero c d hd t, greenKernel_apply, greenKernel_apply,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), ← Complex.sub_re,
    ← integral_sub hint₁ hint₀]
  have hbound_pt : ∀ ξ : ℝ,
      ‖greenIntegrand c d r₁ t ξ - greenIntegrand c d 0 t ξ‖ ≤
        (|c| + d) * C₁ * C₀ * r₁ * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    have hdiff_id : greenIntegrand c d r₁ t ξ - greenIntegrand c d 0 t ξ =
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
          ((greenDenom c d 0 (ξ : ℂ) - greenDenom c d r₁ (ξ : ℂ)) *
            (greenDenom c d r₁ (ξ : ℂ))⁻¹ * (greenDenom c d 0 (ξ : ℂ))⁻¹) := by
      simp only [greenIntegrand_apply, div_eq_mul_inv]
      rw [← mul_sub, inv_sub_inv_eq (hne r₁ hr₁_ce ξ) (greenDenom_zero_ne_zero c d hd ξ)]
    have hnum_bd : ‖greenDenom c d 0 (ξ : ℂ) - greenDenom c d r₁ (ξ : ℂ)‖ ≤
        (|c| * |ξ| + d) * (r₁ * |ξ|) := by
      rw [greenDenom_zero_sub, norm_mul]
      have h1 : ‖(c : ℂ) * Complex.I * (ξ : ℂ) + (d : ℂ)‖ ≤ |c| * |ξ| + d := by
        refine (norm_add_le _ _).trans ?_
        simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos hd]; rfl
      have h2 : ‖1 - Complex.exp (Complex.I * (r₁ : ℂ) * (ξ : ℂ))‖ ≤ r₁ * |ξ| := by
        rw [norm_sub_rev, show Complex.I * (r₁ : ℂ) * (ξ : ℂ) =
          ((r₁ * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact (norm_exp_ofReal_mul_I_sub_one_le (r₁ * ξ)).trans
          (by rw [abs_mul, abs_of_nonneg hr₁_nn])
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hinv1 : ‖(greenDenom c d r₁ (ξ : ℂ))⁻¹‖ ≤ C₁ / (1 + ξ ^ 2) := by
      simpa using hC₁ r₁ hr₁ (ξ : ℂ) (by simp) (by simp)
    have hpoly : (|c| * |ξ| + d) * |ξ| ≤ (|c| + d) * (1 + ξ ^ 2) := by
      have h1 : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
      have h2 : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg (|ξ| - 1), h1]
      nlinarith [abs_nonneg c, hd.le, h1]
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [hdiff_id, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul]
    calc ‖greenDenom c d 0 (ξ : ℂ) - greenDenom c d r₁ (ξ : ℂ)‖ *
          ‖(greenDenom c d r₁ (ξ : ℂ))⁻¹‖ * ‖(greenDenom c d 0 (ξ : ℂ))⁻¹‖
        ≤ ((|c| * |ξ| + d) * (r₁ * |ξ|)) * (C₁ / (1 + ξ ^ 2)) * (C₀ / (1 + ξ ^ 2)) := by
          gcongr; exact norm_greenDenom_zero_inv_le c d hd ξ
      _ = ((|c| * |ξ| + d) * |ξ|) * r₁ * C₁ * C₀ / ((1 + ξ ^ 2) * (1 + ξ ^ 2)) := by
          field_simp [hpos.ne']
      _ ≤ ((|c| + d) * (1 + ξ ^ 2)) * r₁ * C₁ * C₀ / ((1 + ξ ^ 2) * (1 + ξ ^ 2)) := by gcongr
      _ = (|c| + d) * C₁ * C₀ * r₁ * (1 + ξ ^ 2)⁻¹ := by field_simp [hpos.ne']
  have hnorm_int : ‖∫ ξ : ℝ, (greenIntegrand c d r₁ t ξ - greenIntegrand c d 0 t ξ)‖ ≤
      (|c| + d) * C₁ * C₀ * r₁ * Real.pi := by
    calc ‖∫ ξ : ℝ, (greenIntegrand c d r₁ t ξ - greenIntegrand c d 0 t ξ)‖
        ≤ ∫ ξ : ℝ, ‖greenIntegrand c d r₁ t ξ - greenIntegrand c d 0 t ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, (|c| + d) * C₁ * C₀ * r₁ * (1 + ξ ^ 2)⁻¹ :=
          integral_mono (hint₁.sub hint₀).norm (integrable_inv_one_add_sq.const_mul _) hbound_pt
      _ = (|c| + d) * C₁ * C₀ * r₁ * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  calc (2 * Real.pi)⁻¹ * |(∫ ξ : ℝ, (greenIntegrand c d r₁ t ξ -
        greenIntegrand c d 0 t ξ)).re|
      ≤ (2 * Real.pi)⁻¹ * ‖∫ ξ : ℝ, (greenIntegrand c d r₁ t ξ -
        greenIntegrand c d 0 t ξ)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((|c| + d) * C₁ * C₀ * r₁ * Real.pi) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = C * r₁ := by have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; dsimp [C]; field_simp [hpi]

/-- Lemma 4.1 (`main.tex:401-418`): any exponentially decaying kernel satisfies boundedness
and vanishing of `|G(-N) + G(N)|` as `N → ∞`. -/
theorem lemma_4_1 {G : ℝ → ℝ} {K₁ δ₁ : ℝ} (hK₁ : 0 < K₁) (hδ₁ : 0 < δ₁)
    (hdecay : ∀ t : ℝ, |G t| ≤ K₁ * Real.exp (-δ₁ * |t|)) :
    (∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, |G (-(N : ℝ)) + G (N : ℝ)| < K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |G (-(N : ℝ)) + G (N : ℝ)| < ε) := by
  have hsum_le : ∀ N : ℕ, |G (-(N : ℝ)) + G (N : ℝ)| ≤ 2 * K₁ * Real.exp (-δ₁ * (N : ℝ)) := by
    intro N
    have hN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    have h1 : |G (-(N : ℝ))| ≤ K₁ * Real.exp (-δ₁ * (N : ℝ)) := by
      simpa [abs_neg, hN] using hdecay (-(N : ℝ))
    have h2 : |G (N : ℝ)| ≤ K₁ * Real.exp (-δ₁ * (N : ℝ)) := by simpa [hN] using hdecay (N : ℝ)
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨⟨2 * K₁ + 1, by positivity, fun N ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · have hexp : Real.exp (-δ₁ * (N : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ₁.le) (Nat.cast_nonneg N))
    linarith [hsum_le N, mul_le_of_le_one_right (by positivity : 0 ≤ 2 * K₁) hexp]
  · have hlim : Tendsto (fun N : ℕ ↦ 2 * K₁ * Real.exp (-δ₁ * (N : ℝ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun N : ℕ ↦ -δ₁ * (N : ℝ)) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hδ₁)).mpr tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (2 * K₁)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    exact ⟨N₀, fun N hN ↦ (hsum_le N).trans_lt (hN₀ N hN)⟩

/-- Lemma 4.1 specialized to `greenKernel c d r₁` for `0 < c`, `0 < d`, and small `r₁ ≥ 0`. -/
theorem lemma_4_1_greenKernel (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀,
      (∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
        |greenKernel c d r₁ (-(N : ℝ)) + greenKernel c d r₁ (N : ℝ)| < K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |greenKernel c d r₁ (-(N : ℝ)) + greenKernel c d r₁ (N : ℝ)| < ε) := by
  obtain ⟨R₀, hR₀, σ₁, hσ₁, K₁, hK₁, hdecay⟩ := greenKernel_exp_decay c d hc hd
  exact ⟨R₀, hR₀, fun r₁ hr₁ ↦ lemma_4_1 hK₁ hσ₁ (hdecay r₁ hr₁)⟩

end

end Papers.arxiv_2304_04847
