module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Periodic Bloch Eigenpairs, Argument Bounds, and Zak Phase

Formalization of Section 1.1 of `arXiv:2312.08518` (Ozdemir & Lin): dispersion relation,
eigenvalue equations, normalization, and band gap bounds for the 1D periodic spring-mass chain;
counterexamples and sharp angle repairs for Lemma 1 (`arg`); and exact evaluation plus `N → ∞`
convergence of the continuous and discrete Zak phases (Lemma 2, `Zak_lemma`) for both bands.

## Main declarations

* 1D Bloch dispersion and eigenpairs: `blochCoeff1D_norm_sq`, `blochCoeff1D_norm_sq_ge`,
  `blochCoeff1D_ne_zero`, `blochMatrix1D_mulVec_plus`, `blochMatrix1D_mulVec_minus`,
  `blochEigvec1DPlus_norm_sq`, `blochEigvec1DMinus_norm_sq`, `band1D_gap_bounds`,
  `band1D_gap_attainment`, `band1D_range_of_mem_Icc`, `bandGap1D_sq_mem_Ioo`.
* Lemma 1 (`arg`): `lemma1_counterexample`, `lemma1_pos_lt`, `lemma1_eq`, `lemma1_pos_gt`,
  `lemma1_neg_gt`, `lemma1_neg_lt`.
* Lemma 2 (`Zak_lemma`): `zakPhase_pos_eq_zero`, `zakPhase_neg_eq_pi`,
  `discreteZakPhase_pos_eq_zero`, `discreteZakPhase_neg_eq_pi`,
  `discreteZakPhase_neg_N1_counterexample`, `discreteZakPhase_tendsto`.

## Source correspondence

* Section 1.1 (`paper.tex:106-253`): 1D periodic dimer dispersion, band gap `I(γ)`, Lemma 1
  (`arg`), and Lemma 2 (`Zak_lemma`).

## Formalization notes

* Lemma 1 (`paper.tex:181-190`) states `β < θ/2` for `r < 1` and `β > θ/2` for `r > 1` on all of
  `θ ∈ [-π, π]`. Both strict inequalities fail at `θ = 0` (`β = 0 = θ/2`), reverse on
  `θ ∈ (-π, 0)`, and `z + 1 = 0` at `r = 1, θ = π` (`lemma1_counterexample`). The sharp
  sign-split repairs are proved in `lemma1_pos_lt`, `lemma1_eq`, `lemma1_pos_gt`, `lemma1_neg_gt`,
  and `lemma1_neg_lt`.
* In Lemma 2 (`paper.tex:225-252`), the `N = 1` discrete Zak phase for `γ < 0` encounters `log 0`
  at `μ_{-1} = -π, μ_0 = 0` (`discreteZakPhase_neg_N1_counterexample`); `discreteZakPhase_neg_eq_pi`
  holds for all `2 ≤ N`.
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### 1D Bloch Coupling, Eigenpairs, and Band Gap -/

private lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

private lemma re_ofReal_add_mul_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

private lemma im_ofReal_add_mul_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

private lemma exp_I_mul_real (μ : ℝ) :
    Complex.exp (Complex.I * μ) = (Real.cos μ : ℂ) + (Real.sin μ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_I_mul_real (μ : ℝ) :
    Complex.exp (-Complex.I * μ) = (Real.cos μ : ℂ) - (Real.sin μ : ℂ) * Complex.I := by
  rw [show -Complex.I * (μ : ℂ) = ((-μ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma blochCoeff1D_eq_complex (γ μ : ℝ) :
    blochCoeff1D γ μ =
      ((-(1 + γ) - (1 - γ) * Real.cos μ : ℝ) : ℂ) +
        ((-(1 - γ) * Real.sin μ : ℝ) : ℂ) * Complex.I := by
  rw [blochCoeff1D_def, exp_I_mul_real]; push_cast; ring

private lemma blochCoeff1D_re (γ μ : ℝ) :
    (blochCoeff1D γ μ).re = -(1 + γ) - (1 - γ) * Real.cos μ := by
  rw [blochCoeff1D_eq_complex, re_ofReal_add_mul_I]

private lemma blochCoeff1D_im (γ μ : ℝ) :
    (blochCoeff1D γ μ).im = -(1 - γ) * Real.sin μ := by
  rw [blochCoeff1D_eq_complex, im_ofReal_add_mul_I]

private lemma blochCoeff1D_neg_pi (γ : ℝ) :
    blochCoeff1D γ (-Real.pi) = ((-2 * γ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [blochCoeff1D_re, Real.cos_neg, Real.cos_pi, Complex.ofReal_re]; ring
  · rw [blochCoeff1D_im, Real.sin_neg, Real.sin_pi, Complex.ofReal_im]; ring

private lemma blochCoeff1D_pi (γ : ℝ) :
    blochCoeff1D γ Real.pi = ((-2 * γ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [blochCoeff1D_re, Real.cos_pi, Complex.ofReal_re]; ring
  · rw [blochCoeff1D_im, Real.sin_pi, Complex.ofReal_im]; ring

private lemma blochCoeff1D_zero (γ : ℝ) : blochCoeff1D γ 0 = (-2 : ℂ) := by
  apply Complex.ext
  · simp [blochCoeff1D_re]; ring
  · simp [blochCoeff1D_im]

private lemma blochCoeff1D_neg (γ μ : ℝ) :
    blochCoeff1D γ (-μ) = star (blochCoeff1D γ μ) := by
  apply Complex.ext <;> simp [blochCoeff1D_re, blochCoeff1D_im, Real.cos_neg, Real.sin_neg]

/-- Exact squared modulus `‖a(μ)‖² = 2(1 + γ²) + 2(1 - γ²) cos μ`. -/
theorem blochCoeff1D_norm_sq (γ μ : ℝ) :
    ‖blochCoeff1D γ μ‖ ^ 2 = 2 * (1 + γ ^ 2) + 2 * (1 - γ ^ 2) * Real.cos μ := by
  rw [Complex.sq_norm, Complex.normSq_apply, blochCoeff1D_re, blochCoeff1D_im]
  have htrig := Real.cos_sq_add_sin_sq μ
  calc
    (-(1 + γ) - (1 - γ) * Real.cos μ) * (-(1 + γ) - (1 - γ) * Real.cos μ) +
        -(1 - γ) * Real.sin μ * (-(1 - γ) * Real.sin μ)
      = (1 + γ) ^ 2 + 2 * (1 - γ ^ 2) * Real.cos μ +
          (1 - γ) ^ 2 * (Real.cos μ ^ 2 + Real.sin μ ^ 2) := by ring
    _ = 2 * (1 + γ ^ 2) + 2 * (1 - γ ^ 2) * Real.cos μ := by rw [htrig]; ring

/-- Lower bound `4 γ² ≤ ‖a(μ)‖²` when `|γ| ≤ 1`. -/
theorem blochCoeff1D_norm_sq_ge_of_abs_le {γ : ℝ} (hγ : |γ| ≤ 1) (μ : ℝ) :
    4 * γ ^ 2 ≤ ‖blochCoeff1D γ μ‖ ^ 2 := by
  rw [blochCoeff1D_norm_sq]
  have h1 : 0 ≤ 1 - γ ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one γ).mpr hγ)
  have h2 : 0 ≤ 1 + Real.cos μ := by linarith [Real.neg_one_le_cos μ]
  nlinarith

/-- Uniform lower bound `4 min 1 (γ²) ≤ ‖a(μ)‖²` for all real `γ` and `μ`. -/
theorem blochCoeff1D_norm_sq_ge (γ μ : ℝ) :
    4 * min 1 (γ ^ 2) ≤ ‖blochCoeff1D γ μ‖ ^ 2 := by
  by_cases hγ : γ ^ 2 ≤ 1
  · rw [min_eq_right hγ]
    exact blochCoeff1D_norm_sq_ge_of_abs_le ((sq_le_one_iff_abs_le_one γ).mp hγ) μ
  · have h1 : 1 ≤ γ ^ 2 := le_of_not_ge hγ
    rw [min_eq_left h1, blochCoeff1D_norm_sq]
    have h2 : 0 ≤ 1 - Real.cos μ := by linarith [Real.cos_le_one μ]
    nlinarith

/-- Nonvanishing of `a(μ)` for every nonzero stiffness parameter `γ ≠ 0`. -/
theorem blochCoeff1D_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (μ : ℝ) : blochCoeff1D γ μ ≠ 0 := by
  have hpos : 0 < 4 * min 1 (γ ^ 2) := by have hsq : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ; positivity
  have hle : 0 < ‖blochCoeff1D γ μ‖ ^ 2 := lt_of_lt_of_le hpos (blochCoeff1D_norm_sq_ge γ μ)
  intro hzero; rw [hzero, norm_zero] at hle; norm_num at hle

private lemma blochMatrix1D_mulVec_aux (a : ℂ) (σ : ℝ) (hσ : σ = ‖a‖ ∨ σ = -‖a‖) :
    let v := ((1 / Real.sqrt 2 : ℝ) : ℂ) • cvec2 (star a / (σ : ℂ)) 1
    mat2 2 (star a) a 2 *ᵥ v = ((2 + σ : ℝ) : ℂ) • v := by
  intro v
  have hsq : (σ : ℂ) ^ 2 = a * star a := by
    have hnorm : a * star a = ((‖a‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rcases hσ with rfl | rfl <;> [exact hnorm.symm; (push_cast; rw [neg_sq, hnorm])]
  ext i; fin_cases i
  · change (mat2 2 (star a) a 2 *ᵥ v) 0 = (((2 + σ : ℝ) : ℂ) • v) 0
    simp only [v, cvec2_smul, mat2_mulVec_zero, cvec2_zero, cvec2_one, mul_one]
    by_cases ha : a = 0
    · rcases hσ with rfl | rfl <;> simp [ha]
    · have hσne : (σ : ℂ) ≠ 0 := by
        rcases hσ with rfl | rfl <;>
          exact Complex.ofReal_ne_zero.mpr (by simp [norm_ne_zero_iff.mpr ha])
      push_cast; field_simp [hσne]
  · change (mat2 2 (star a) a 2 *ᵥ v) 1 = (((2 + σ : ℝ) : ℂ) • v) 1
    simp only [v, cvec2_smul, mat2_mulVec_one, cvec2_zero, cvec2_one, mul_one]
    by_cases ha : a = 0
    · rcases hσ with rfl | rfl <;> simp [ha]
    · have hσne : (σ : ℂ) ≠ 0 := by
        rcases hσ with rfl | rfl <;>
          exact Complex.ofReal_ne_zero.mpr (by simp [norm_ne_zero_iff.mpr ha])
      calc a * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (star a / (σ : ℂ))) +
            2 * ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((a * star a) / (σ : ℂ) + 2) := by ring
        _ = ((2 + σ : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
            rw [← hsq]; push_cast; field_simp [hσne]; ring

/-- Eigenvalue equation `M(μ) v₊(μ) = λ₊(μ) v₊(μ)` for the upper 1D Bloch band. -/
theorem blochMatrix1D_mulVec_plus (γ μ : ℝ) :
    blochMatrix1D γ μ *ᵥ blochEigvec1DPlus γ μ =
      (band1DPlus γ μ : ℂ) • blochEigvec1DPlus γ μ := by
  rw [blochMatrix1D_def, blochEigvec1DPlus_def, band1DPlus_def]
  exact blochMatrix1D_mulVec_aux (blochCoeff1D γ μ) ‖blochCoeff1D γ μ‖ (Or.inl rfl)

/-- Eigenvalue equation `M(μ) v₋(μ) = λ₋(μ) v₋(μ)` for the lower 1D Bloch band. -/
theorem blochMatrix1D_mulVec_minus (γ μ : ℝ) :
    blochMatrix1D γ μ *ᵥ blochEigvec1DMinus γ μ =
      (band1DMinus γ μ : ℂ) • blochEigvec1DMinus γ μ := by
  rw [blochMatrix1D_def, blochEigvec1DMinus_def, band1DMinus_def]
  simpa [sub_eq_add_neg, Complex.ofReal_neg] using
    blochMatrix1D_mulVec_aux (blochCoeff1D γ μ) (-‖blochCoeff1D γ μ‖) (Or.inr rfl)

/-- Unit `ℓ²` normalization `‖v₊(μ)‖₂² = 1` whenever `γ ≠ 0`. -/
theorem blochEigvec1DPlus_norm_sq {γ : ℝ} (hγ : γ ≠ 0) (μ : ℝ) :
    ∑ i : Fin 2, ‖blochEigvec1DPlus γ μ i‖ ^ 2 = 1 := by
  rw [blochEigvec1DPlus_def, Fin.sum_univ_two]
  have hna : ‖blochCoeff1D γ μ‖ ≠ 0 := norm_ne_zero_iff.mpr (blochCoeff1D_ne_zero hγ μ)
  have hu : ‖star (blochCoeff1D γ μ) / (‖blochCoeff1D γ μ‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self hna]
  have hs : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 2⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
  simp only [cvec2_smul, cvec2_zero, cvec2_one, norm_mul, mul_one, hu, hs]
  norm_num

/-- Unit `ℓ²` normalization `‖v₋(μ)‖₂² = 1` whenever `γ ≠ 0`. -/
theorem blochEigvec1DMinus_norm_sq {γ : ℝ} (hγ : γ ≠ 0) (μ : ℝ) :
    ∑ i : Fin 2, ‖blochEigvec1DMinus γ μ i‖ ^ 2 = 1 := by
  have hnorm : ∀ i : Fin 2, ‖blochEigvec1DMinus γ μ i‖ = ‖blochEigvec1DPlus γ μ i‖ := fun i ↦ by
    fin_cases i <;> simp [blochEigvec1DMinus_def, blochEigvec1DPlus_def, div_neg]
  simp_rw [hnorm]; exact blochEigvec1DPlus_norm_sq hγ μ

/-- Band gap bounds `λ₋(μ) ≤ 2(1 - |γ|)` and `2(1 + |γ|) ≤ λ₊(μ)` for `γ ∈ [-1, 1]`. -/
theorem band1D_gap_bounds {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (μ : ℝ) :
    band1DMinus γ μ ≤ 2 * (1 - |γ|) ∧ 2 * (1 + |γ|) ≤ band1DPlus γ μ := by
  have hsq : (2 * |γ|) ^ 2 ≤ ‖blochCoeff1D γ μ‖ ^ 2 := by
    calc (2 * |γ|) ^ 2 = 4 * γ ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ ‖blochCoeff1D γ μ‖ ^ 2 := blochCoeff1D_norm_sq_ge_of_abs_le (abs_le.mpr hγ) μ
  have hle : 2 * |γ| ≤ ‖blochCoeff1D γ μ‖ := le_of_sq_le_sq hsq (norm_nonneg _)
  rw [band1DMinus_def, band1DPlus_def]; constructor <;> linarith

/-- Global spectral containment `0 ≤ λ₋(μ)` and `λ₊(μ) ≤ 4` for `γ ∈ [-1, 1]`. -/
theorem band1D_range_of_mem_Icc {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (μ : ℝ) :
    0 ≤ band1DMinus γ μ ∧ band1DPlus γ μ ≤ 4 := by
  have h1 : 0 ≤ 1 - γ ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one γ).mpr (abs_le.mpr hγ))
  have h2 : 0 ≤ 1 - Real.cos μ := by linarith [Real.cos_le_one μ]
  have hsq : ‖blochCoeff1D γ μ‖ ^ 2 ≤ 2 ^ 2 := by rw [blochCoeff1D_norm_sq]; nlinarith
  have hle : ‖blochCoeff1D γ μ‖ ≤ 2 := le_of_sq_le_sq hsq (by norm_num)
  rw [band1DMinus_def, band1DPlus_def]; constructor <;> linarith

/-- Attainment of the band edges `2(1 ± |γ|)` at `μ = π` and `0, 4` at `μ = 0`. -/
theorem band1D_gap_attainment (γ : ℝ) :
    band1DMinus γ Real.pi = 2 * (1 - |γ|) ∧ band1DPlus γ Real.pi = 2 * (1 + |γ|) ∧
      band1DMinus γ 0 = 0 ∧ band1DPlus γ 0 = 4 := by
  have hpi : ‖blochCoeff1D γ Real.pi‖ = 2 * |γ| := by
    rw [blochCoeff1D_pi, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
  have hzero : ‖blochCoeff1D γ 0‖ = 2 := by
    rw [blochCoeff1D_zero, norm_neg, Complex.norm_ofNat]
  simp only [band1DMinus_def, band1DPlus_def, hpi, hzero]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Every frequency `ω ∈ I(γ)` satisfies `λ₋(μ) < ω² < λ₊(μ)` across the Brillouin zone. -/
theorem bandGap1D_sq_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) {ω : ℝ}
    (hω : ω ∈ bandGap1D γ) (μ : ℝ) :
    ω ^ 2 ∈ Set.Ioo (band1DMinus γ μ) (band1DPlus γ μ) := by
  rw [bandGap1D_def] at hω
  have habs : |γ| ≤ 1 := abs_le.mpr hγ
  have hlo : 2 * (1 - |γ|) < ω ^ 2 := by
    simpa [Real.sq_sqrt (show 0 ≤ 2 * (1 - |γ|) by linarith)] using Real.lt_sq_of_sqrt_lt hω.1
  have hhi : ω ^ 2 < 2 * (1 + |γ|) := by
    calc ω ^ 2 < (Real.sqrt (2 * (1 + |γ|))) ^ 2 := by
          nlinarith [hω.2, Real.sqrt_nonneg (2 * (1 + |γ|)),
            lt_of_le_of_lt (Real.sqrt_nonneg _) hω.1]
      _ = 2 * (1 + |γ|) := Real.sq_sqrt (by linarith [abs_nonneg γ])
  have hgap := band1D_gap_bounds hγ μ
  exact ⟨lt_of_le_of_lt hgap.1 hlo, lt_of_lt_of_le hhi hgap.2⟩

/-! ### Lemma 1 (`arg`): Counterexamples and Sharp Bounds -/

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  rw [Complex.arg_of_re_nonneg hz.le, Real.arctan_eq_arcsin]
  have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) * z.re = ‖z‖ := by
    nth_rw 2 [← Real.sqrt_sq hz.le]
    rw [← Real.sqrt_mul (by positivity),
      show (1 + (z.im / z.re) ^ 2) * z.re ^ 2 = z.re ^ 2 + z.im ^ 2 by field_simp [hz.ne'],
      Complex.norm_def, Complex.normSq_apply, sq, sq]
  have hne : Real.sqrt (1 + (z.im / z.re) ^ 2) ≠ 0 := by positivity
  congr 1
  calc z.im / ‖z‖ = z.im / (Real.sqrt (1 + (z.im / z.re) ^ 2) * z.re) := by rw [hsq]
    _ = (z.im / z.re) / Real.sqrt (1 + (z.im / z.re) ^ 2) := by field_simp [hz.ne', hne]

private lemma arg_mul_half_angle_formula {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) =
      Real.arctan (((r - 1) / (r + 1)) * Real.tan (θ / 2)) + θ / 2 := by
  have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf
  set ζ : ℂ := ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) * Complex.exp (-Complex.I * (θ / 2))
  have hcast : (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hζ_eq :
      ζ = (((r + 1) * Real.cos (θ / 2) : ℝ) : ℂ) +
        (((r - 1) * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp [ζ]
    have h1 : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * (θ / 2)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) * Complex.exp (-Complex.I * (θ / 2))
        = (r : ℂ) * (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * (θ / 2))) +
            Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by rw [hcast]; ring
      _ = (r : ℂ) * ((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I) +
            ((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I) := by
          rw [h1, exp_I_mul_real, exp_neg_I_mul_real]
      _ = (((r + 1) * Real.cos (θ / 2) : ℝ) : ℂ) +
            (((r - 1) * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hζre : ζ.re = (r + 1) * Real.cos (θ / 2) := by rw [hζ_eq, re_ofReal_add_mul_I]
  have hζim : ζ.im = (r - 1) * Real.sin (θ / 2) := by rw [hζ_eq, im_ofReal_add_mul_I]
  have hζre_pos : 0 < ζ.re := by rw [hζre]; positivity
  have hζ_ne : ζ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hζre_pos; exact lt_irrefl 0 hζre_pos
  have hζ_arg : ζ.arg = Real.arctan (((r - 1) / (r + 1)) * Real.tan (θ / 2)) := by
    rw [arg_eq_arctan_of_re_pos hζre_pos, hζre, hζim, Real.tan_eq_sin_div_cos]
    congr 1; field_simp [show r + 1 ≠ 0 by linarith, hcos.ne']
  have hexp_arg : (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).arg = θ / 2 := by
    rw [mul_comm, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
    exact ⟨by linarith [hhalf.1, Real.pi_pos], by linarith [hhalf.2, Real.pi_pos]⟩
  have hsum_mem : ζ.arg + (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).arg ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [hζ_arg, hexp_arg]
    have ha := Real.arctan_mem_Ioo (((r - 1) / (r + 1)) * Real.tan (θ / 2))
    exact ⟨by linarith [ha.1, hhalf.1], by linarith [ha.2, hhalf.2]⟩
  have hprod : ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) =
      ζ * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    dsimp [ζ]; rw [mul_assoc, ← Complex.exp_add, ← hcast,
      show -Complex.I * ((θ : ℂ) / 2) + Complex.I * ((θ : ℂ) / 2) = 0 by ring,
      Complex.exp_zero, mul_one]
  rw [hprod, Complex.arg_mul hζ_ne (Complex.exp_ne_zero _) hsum_mem, hζ_arg, hexp_arg]

private lemma arg_conj_unit_add_one {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) 0) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) =
      -Complex.arg ((r : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) + 1) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ) + 1
  have hz_eq : z = ((r * Real.cos θ + 1 : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    dsimp [z]; rw [exp_I_mul_real]; push_cast; ring
  have him : z.im = r * Real.sin θ := by rw [hz_eq, im_ofReal_add_mul_I]
  have hsin_neg : Real.sin θ < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := -θ) (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [Real.sin_neg] at hp; linarith
  have hzne_pi : z.arg ≠ Real.pi := by
    intro hpi
    have hnneg := Complex.arg_nonneg_iff.mp (hpi ▸ Real.pi_pos.le)
    linarith [mul_neg_of_pos_of_neg hr hsin_neg]
  have hconj : star z = (r : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) + 1 := by
    have he : star (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
    simp only [z, star_add, star_mul, star_ofReal', star_one, he, mul_comm]
  have harg := Complex.arg_conj z
  rw [Complex.star_def] at hconj
  rw [ite_eq_right_iff.mpr (fun h ↦ (hzne_pi h).elim), hconj] at harg
  linarith

/-- Sharp Lemma 1 (`0 < r < 1`, `θ ∈ (0, π)`): `arg (r e^{iθ} + 1) ∈ (0, θ/2)`. -/
theorem lemma1_pos_lt {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) ∈ Set.Ioo 0 (θ / 2) := by
  rw [arg_mul_half_angle_formula hr0.le ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]
  have hhalf : θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have htan : 0 < Real.tan (θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2
  have hratio_neg : (r - 1) / (r + 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hratio_gt : -1 < (r - 1) / (r + 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have harc_lt : Real.arctan (((r - 1) / (r + 1)) * Real.tan (θ / 2)) < 0 :=
    Real.arctan_lt_zero.mpr (mul_neg_of_neg_of_pos hratio_neg htan)
  have harc_gt : -(θ / 2) < Real.arctan (((r - 1) / (r + 1)) * Real.tan (θ / 2)) := by
    have h := Real.arctan_lt_arctan_iff.mpr
      (show -Real.tan (θ / 2) < ((r - 1) / (r + 1)) * Real.tan (θ / 2) by nlinarith)
    rwa [Real.arctan_neg, Real.arctan_tan (by linarith [hhalf.1, Real.pi_pos]) hhalf.2] at h
  exact ⟨by linarith, by linarith⟩

/-- Sharp Lemma 1 (`r = 1`, `θ ∈ (-π, π)`): `arg (e^{iθ} + 1) = θ/2`. -/
theorem lemma1_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (Complex.I * θ) + 1) = θ / 2 := by
  have h := arg_mul_half_angle_formula zero_le_one hθ
  norm_num at h; simpa using h

/-- Sharp Lemma 1 (`1 < r`, `θ ∈ (0, π)`): `arg (r e^{iθ} + 1) ∈ (θ/2, θ)`. -/
theorem lemma1_pos_gt {r θ : ℝ} (hr1 : 1 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) ∈ Set.Ioo (θ / 2) θ := by
  rw [arg_mul_half_angle_formula (by linarith) ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]
  have hhalf : θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have htan : 0 < Real.tan (θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2
  have hratio_pos : 0 < (r - 1) / (r + 1) := div_pos (by linarith) (by linarith)
  have hratio_lt : (r - 1) / (r + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have harc_pos : 0 < Real.arctan (((r - 1) / (r + 1)) * Real.tan (θ / 2)) :=
    Real.arctan_pos.mpr (mul_pos hratio_pos htan)
  have harc_lt : Real.arctan (((r - 1) / (r + 1)) * Real.tan (θ / 2)) < θ / 2 := by
    have h := Real.arctan_lt_arctan_iff.mpr
      (show ((r - 1) / (r + 1)) * Real.tan (θ / 2) < Real.tan (θ / 2) by nlinarith)
    rwa [Real.arctan_tan (by linarith [hhalf.1, Real.pi_pos]) hhalf.2] at h
  exact ⟨by linarith, by linarith⟩

/-- Sharp Lemma 1 (`0 < r < 1`, `θ ∈ (-π, 0)`): `arg (r e^{iθ} + 1) ∈ (θ/2, 0)`. -/
theorem lemma1_neg_gt {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Set.Ioo (-Real.pi) 0) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) ∈ Set.Ioo (θ / 2) 0 := by
  have h := lemma1_pos_lt (θ := -θ) hr0 hr1 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [arg_conj_unit_add_one hr0 hθ]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Sharp Lemma 1 (`1 < r`, `θ ∈ (-π, 0)`): `arg (r e^{iθ} + 1) ∈ (θ, θ/2)`. -/
theorem lemma1_neg_lt {r θ : ℝ} (hr1 : 1 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) 0) :
    Complex.arg ((r : ℂ) * Complex.exp (Complex.I * θ) + 1) ∈ Set.Ioo θ (θ / 2) := by
  have hr0 : 0 < r := by linarith
  have h := lemma1_pos_gt (θ := -θ) hr1 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [arg_conj_unit_add_one hr0 hθ]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Explicit counterexamples to the unqualified literal inequalities of Lemma 1. -/
theorem lemma1_counterexample :
    ((-Real.pi / 2) / 2 <
      Complex.arg (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (-Real.pi / 2)) + 1)) ∧
    (Complex.arg ((2 : ℂ) * Complex.exp (Complex.I * (-Real.pi / 2)) + 1) <
      (-Real.pi / 2) / 2) ∧
    (∀ r : ℝ, 0 ≤ r → Complex.arg ((r : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) + 1) = 0) ∧
    ((1 : ℂ) * Complex.exp (Complex.I * Real.pi) + 1 = 0 ∧
      Complex.arg ((1 : ℂ) * Complex.exp (Complex.I * Real.pi) + 1) ≠ Real.pi / 2) := by
  have hmem : (-Real.pi / 2) ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 := (lemma1_neg_gt (r := 1 / 2) (by norm_num) (by norm_num) hmem).1
  have h2 := (lemma1_neg_lt (r := 2) (by norm_num) hmem).2
  have hcast : ((-Real.pi / 2 : ℝ) : ℂ) = (-↑Real.pi / 2 : ℂ) := by push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hcast] using h1
  · simpa [hcast] using h2
  · intro r hr
    simpa [add_comm] using Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ r + 1 by linarith)
  · have hpi : (1 : ℂ) * Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
      rw [one_mul, mul_comm, Complex.exp_pi_mul_I]; norm_num
    refine ⟨hpi, ?_⟩; rw [hpi, Complex.arg_zero]; linarith [Real.pi_pos]

/-! ### Lemma 2 (`Zak_lemma`): Continuous and Discrete Zak Phases -/

private lemma blochEigvec1DMinus_apply_zero (γ μ : ℝ) :
    blochEigvec1DMinus γ μ 0 = -blochEigvec1DPlus γ μ 0 := by
  rw [blochEigvec1DMinus_def, blochEigvec1DPlus_def]; simp [div_neg]

private lemma blochEigvec1DMinus_apply_one (γ μ : ℝ) :
    blochEigvec1DMinus γ μ 1 = blochEigvec1DPlus γ μ 1 := by
  rw [blochEigvec1DMinus_def, blochEigvec1DPlus_def]; simp

/-- Both 1D Bloch bands have identical continuous Zak phase. -/
theorem zakPhase_blochEigvec1DMinus_eq_plus (γ : ℝ) :
    zakPhase (blochEigvec1DMinus γ) = zakPhase (blochEigvec1DPlus γ) := by
  rw [zakPhase_def, zakPhase_def]; congr 1; ext μ
  simp only [Fin.sum_univ_two, blochEigvec1DMinus_apply_zero, blochEigvec1DMinus_apply_one]
  rw [show (fun x ↦ -blochEigvec1DPlus γ x 0) = -(fun x ↦ blochEigvec1DPlus γ x 0) from rfl,
    deriv.neg]
  simp [star_neg]

/-- Both 1D Bloch bands have identical discrete Zak phase at every grid size `N`. -/
theorem discreteZakPhase_blochEigvec1DMinus_eq_plus (γ : ℝ) (N : ℕ) :
    discreteZakPhase (blochEigvec1DMinus γ) N = discreteZakPhase (blochEigvec1DPlus γ) N := by
  rw [discreteZakPhase_def, discreteZakPhase_def]; congr 2; ext n; congr 2
  simp [Fin.sum_univ_two, blochEigvec1DMinus_apply_zero, blochEigvec1DMinus_apply_one]

private lemma re_neg_blochCoeff1D_pos {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    0 < (-blochCoeff1D γ μ).re := by
  rw [Complex.neg_re, blochCoeff1D_re,
    show -(-(1 + γ) - (1 - γ) * Real.cos μ) = (1 + Real.cos μ) + γ * (1 - Real.cos μ) by ring]
  have h1 : 0 ≤ 1 + Real.cos μ := by linarith [Real.neg_one_le_cos μ]
  have h2 : 0 ≤ 1 - Real.cos μ := by linarith [Real.cos_le_one μ]
  have hmin : 0 < 2 * min 1 γ := by positivity
  nlinarith [min_le_left (1 : ℝ) γ, min_le_right (1 : ℝ) γ]

private lemma blochCoeff1D_neg_factor (γ μ : ℝ) :
    blochCoeff1D γ μ =
      -Complex.exp (Complex.I * μ) *
        (((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * μ)) := by
  rw [blochCoeff1D_def]
  have hexp : Complex.exp (Complex.I * μ) * Complex.exp (-Complex.I * μ) = 1 := by
    rw [← Complex.exp_add]; simp
  calc -((1 + γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * Complex.exp (Complex.I * μ)
      = -((1 - γ : ℝ) : ℂ) * Complex.exp (Complex.I * μ) -
          ((1 + γ : ℝ) : ℂ) * (Complex.exp (Complex.I * μ) * Complex.exp (-Complex.I * μ)) := by
        rw [hexp, mul_one]; ring
    _ = -Complex.exp (Complex.I * μ) *
          (((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * μ)) := by ring

private lemma neg_factor_eq_complex (γ μ : ℝ) :
    ((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * μ) =
      (((1 - γ) + (1 + γ) * Real.cos μ : ℝ) : ℂ) +
        ((-(1 + γ) * Real.sin μ : ℝ) : ℂ) * Complex.I := by
  rw [exp_neg_I_mul_real]; push_cast; ring

private lemma re_neg_factor_pos {γ : ℝ} (hγ : γ < 0) (μ : ℝ) :
    0 < (((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * μ)).re := by
  rw [neg_factor_eq_complex, re_ofReal_add_mul_I,
    show (1 - γ) + (1 + γ) * Real.cos μ = (1 + Real.cos μ) + (-γ) * (1 - Real.cos μ) by ring]
  have h1 : 0 ≤ 1 + Real.cos μ := by linarith [Real.neg_one_le_cos μ]
  have h2 : 0 ≤ 1 - Real.cos μ := by linarith [Real.cos_le_one μ]
  have hneg : 0 < -γ := neg_pos.mpr hγ
  have hmin : 0 < 2 * min 1 (-γ) := by positivity
  nlinarith [min_le_left (1 : ℝ) (-γ), min_le_right (1 : ℝ) (-γ)]

private lemma arg_pos_re_hasDerivAt {x y x' y' : ℝ → ℝ}
    (hx : ∀ t, 0 < x t) (hdx : ∀ t, HasDerivAt x (x' t) t)
    (hdy : ∀ t, HasDerivAt y (y' t) t) (hcx' : Continuous x') (hcy' : Continuous y') :
    let θ := fun t ↦ Real.arctan (y t / x t)
    let θ' := fun t ↦ (y' t * x t - y t * x' t) / (x t ^ 2 + y t ^ 2)
    (∀ t, HasDerivAt θ (θ' t) t) ∧ Continuous θ' := by
  intro θ θ'
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hcomp := (Real.hasDerivAt_arctan (y t / x t)).comp t ((hdy t).div (hdx t) (hx t).ne')
    have hid : 1 / (1 + (y t / x t) ^ 2) * ((y' t * x t - y t * x' t) / x t ^ 2) = θ' t := by
      dsimp [θ']; have hne : x t ^ 2 + y t ^ 2 ≠ 0 := by positivity [hx t]
      field_simp [(hx t).ne', hne]
    rwa [hid] at hcomp
  · have hcx : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hdx t).continuousAt
    have hcy : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hdy t).continuousAt
    exact ((hcy'.mul hcx).sub (hcy.mul hcx')).div ((hcx.pow 2).add (hcy.pow 2))
      (fun t ↦ by positivity [hx t])

private lemma zakPhase_unit_phase {η η' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt η (η' t) t) (hcont : Continuous η') :
    zakPhase (fun t ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      cvec2 (-Complex.exp (-Complex.I * (η t : ℂ))) 1) = (η Real.pi - η (-Real.pi)) / 2 := by
  rw [zakPhase_def]
  have hint_eq :
      (fun μ ↦ (Complex.I * (∑ i : Fin 2,
        star (((((1 / Real.sqrt 2 : ℝ) : ℂ) •
          cvec2 (-Complex.exp (-Complex.I * (η μ : ℂ))) 1)) i) *
        deriv (fun x ↦ (((1 / Real.sqrt 2 : ℝ) : ℂ) •
          cvec2 (-Complex.exp (-Complex.I * (η x : ℂ))) 1) i) μ)).re) =
      (fun μ ↦ η' μ / 2) := by
    ext μ
    simp only [Fin.sum_univ_two, cvec2_smul, cvec2_zero, cvec2_one]
    have hconst : deriv (fun _ : ℝ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * 1) μ = 0 := deriv_const μ _
    have hcomp : HasDerivAt (fun x ↦ -Complex.I * (η x : ℂ)) (-Complex.I * (η' μ : ℂ)) μ :=
      (hderiv μ).ofReal_comp.const_mul (-Complex.I)
    have hexp :
        HasDerivAt
          (fun x ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.exp (-Complex.I * (η x : ℂ)))
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (-(Complex.exp (-Complex.I * (η μ : ℂ)) * (-Complex.I * (η' μ : ℂ))))) μ :=
      (hcomp.cexp.neg).const_mul ((1 / Real.sqrt 2 : ℝ) : ℂ)
    rw [hconst, mul_zero, add_zero, hexp.deriv]
    have hconj : star (Complex.exp (-Complex.I * (η μ : ℂ))) =
        Complex.exp (Complex.I * (η μ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
    have hprod :
        Complex.exp (Complex.I * (η μ : ℂ)) * Complex.exp (-Complex.I * (η μ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      push_cast; ring
    have hsimp :
        Complex.I * (star (((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.exp (-Complex.I * (η μ : ℂ))) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (-(Complex.exp (-Complex.I * (η μ : ℂ)) * (-Complex.I * (η' μ : ℂ)))))) =
        (1 / 2 : ℂ) * (η' μ : ℂ) := by
      rw [star_mul, star_neg, star_ofReal', hconj]
      calc Complex.I * (-Complex.exp (Complex.I * (η μ : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (-(Complex.exp (-Complex.I * (η μ : ℂ)) * (-Complex.I * (η' μ : ℂ))))))
          = (-(Complex.I * Complex.I)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (η μ : ℂ)) * Complex.exp (-Complex.I * (η μ : ℂ))) *
              (η' μ : ℂ) := by ring
        _ = (1 / 2 : ℂ) * (η' μ : ℂ) := by rw [Complex.I_mul_I, hs2, hprod]; ring
    rw [hsimp]; simp [div_eq_mul_inv, mul_comm]
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hderiv t).div_const 2)
    ((hcont.div_const 2).intervalIntegrable (-Real.pi) Real.pi)]
  ring

private lemma unit_div_norm_polar {a : ℂ} (ha : a ≠ 0) :
    (a / (‖a‖ : ℂ) = Complex.exp (Complex.I * ((a.arg : ℝ) : ℂ))) ∧
    (star a / (‖a‖ : ℂ) = Complex.exp (-Complex.I * ((a.arg : ℝ) : ℂ))) := by
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hu : a / (‖a‖ : ℂ) = Complex.exp (Complex.I * ((a.arg : ℝ) : ℂ)) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I a
    nth_rw 1 [← hpolar]; rw [mul_div_cancel_left₀ _ hna, mul_comm]
  refine ⟨hu, ?_⟩
  have h := congrArg star hu
  have hconj : star (Complex.exp (Complex.I * ((a.arg : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((a.arg : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  rwa [star_div₀, star_ofReal', hconj] at h

private lemma star_blochCoeff_div_norm_eq_pos {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    star (blochCoeff1D γ μ) / (‖blochCoeff1D γ μ‖ : ℂ) =
      -Complex.exp (-Complex.I * ((Complex.arg (-blochCoeff1D γ μ) : ℝ) : ℂ)) := by
  have h := (unit_div_norm_polar (neg_ne_zero.mpr (blochCoeff1D_ne_zero hγ.ne' μ))).2
  calc star (blochCoeff1D γ μ) / (‖blochCoeff1D γ μ‖ : ℂ)
      = -(star (-blochCoeff1D γ μ) / (‖-blochCoeff1D γ μ‖ : ℂ)) := by
        rw [star_neg, norm_neg, neg_div, neg_neg]
    _ = -Complex.exp (-Complex.I * ((Complex.arg (-blochCoeff1D γ μ) : ℝ) : ℂ)) := by rw [h]

private lemma star_blochCoeff_div_norm_eq_neg {γ : ℝ} (hγ : γ < 0) (μ : ℝ) :
    let b := fun t : ℝ ↦ ((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * t)
    star (blochCoeff1D γ μ) / (‖blochCoeff1D γ μ‖ : ℂ) =
      -Complex.exp (-Complex.I * ((μ + Complex.arg (b μ) : ℝ) : ℂ)) := by
  intro b
  have hbne : b μ ≠ 0 := fun h ↦ by
    have hre := re_neg_factor_pos hγ μ
    change (b μ).re > 0 at hre
    rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hfac := blochCoeff1D_neg_factor γ μ
  have hnb : ‖b μ‖ = ‖blochCoeff1D γ μ‖ := by
    dsimp [b]; rw [hfac, norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hb := (unit_div_norm_polar hbne).2
  have hconj : star (blochCoeff1D γ μ) =
      -Complex.exp (-Complex.I * μ) * star (b μ) := by
    rw [hfac, star_mul, star_neg, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hconj, ← hnb, mul_div_assoc, hb, show -Complex.exp (-Complex.I * μ) *
      Complex.exp (-Complex.I * ((Complex.arg (b μ) : ℝ) : ℂ)) =
    -Complex.exp (-Complex.I * ((μ + Complex.arg (b μ) : ℝ) : ℂ)) by
      rw [neg_mul, ← Complex.exp_add]; congr 2; push_cast; ring]

/-- Continuous Zak phase vanishes for `γ > 0` on both bands (`θ^{Zak} = 0`). -/
theorem zakPhase_pos_eq_zero {γ : ℝ} (hγ : 0 < γ) :
    zakPhase (blochEigvec1DPlus γ) = 0 ∧ zakPhase (blochEigvec1DMinus γ) = 0 := by
  let x : ℝ → ℝ := fun t ↦ (1 + γ) + (1 - γ) * Real.cos t
  let y : ℝ → ℝ := fun t ↦ (1 - γ) * Real.sin t
  let x' : ℝ → ℝ := fun t ↦ -(1 - γ) * Real.sin t
  let y' : ℝ → ℝ := fun t ↦ (1 - γ) * Real.cos t
  have hx : ∀ t, 0 < x t := fun t ↦ by
    have hre := re_neg_blochCoeff1D_pos hγ t; rw [Complex.neg_re, blochCoeff1D_re] at hre
    linarith
  have hdx : ∀ t, HasDerivAt x (x' t) t := fun t ↦ by
    convert ((Real.hasDerivAt_cos t).const_mul (1 - γ)).const_add (1 + γ) using 1; ring
  have hdy : ∀ t, HasDerivAt y (y' t) t := fun t ↦ by
    convert (Real.hasDerivAt_sin t).const_mul (1 - γ) using 1
  obtain ⟨hdθ, hcθ'⟩ := arg_pos_re_hasDerivAt hx hdx hdy
    (continuous_const.mul Real.continuous_sin) (continuous_const.mul Real.continuous_cos)
  have harg : ∀ t, Complex.arg (-blochCoeff1D γ t) = Real.arctan (y t / x t) := fun t ↦ by
    rw [arg_eq_arctan_of_re_pos (re_neg_blochCoeff1D_pos hγ t),
      show (-blochCoeff1D γ t).re = x t by rw [Complex.neg_re, blochCoeff1D_re]; dsimp [x]; ring,
      show (-blochCoeff1D γ t).im = y t by rw [Complex.neg_im, blochCoeff1D_im]; dsimp [y]; ring]
  have hv_eq : blochEigvec1DPlus γ =
      fun t ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        cvec2 (-Complex.exp (-Complex.I * ((Real.arctan (y t / x t) : ℝ) : ℂ))) 1 := by
    ext t i; fin_cases i
    · change blochEigvec1DPlus γ t 0 = (((1 / Real.sqrt 2 : ℝ) : ℂ) •
        cvec2 (-Complex.exp (-Complex.I * ((Real.arctan (y t / x t) : ℝ) : ℂ))) 1) 0
      simp only [blochEigvec1DPlus_def, cvec2_smul, cvec2_zero]
      rw [star_blochCoeff_div_norm_eq_pos hγ t, harg t]
    · simp [blochEigvec1DPlus_def]
  have hplus : zakPhase (blochEigvec1DPlus γ) = 0 := by
    rw [hv_eq, zakPhase_unit_phase hdθ hcθ']
    have hper : Real.arctan (y Real.pi / x Real.pi) =
        Real.arctan (y (-Real.pi) / x (-Real.pi)) := by
      simp [x, y, Real.cos_neg, Real.sin_neg]
    rw [hper, sub_self, zero_div]
  exact ⟨hplus, by rw [zakPhase_blochEigvec1DMinus_eq_plus, hplus]⟩

/-- Continuous Zak phase equals `π` for `γ < 0` on both bands (`θ^{Zak} = π`). -/
theorem zakPhase_neg_eq_pi {γ : ℝ} (hγ : γ < 0) :
    zakPhase (blochEigvec1DPlus γ) = Real.pi ∧ zakPhase (blochEigvec1DMinus γ) = Real.pi := by
  let b : ℝ → ℂ := fun t ↦
    ((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * t)
  let x : ℝ → ℝ := fun t ↦ (1 - γ) + (1 + γ) * Real.cos t
  let y : ℝ → ℝ := fun t ↦ -(1 + γ) * Real.sin t
  let x' : ℝ → ℝ := fun t ↦ -(1 + γ) * Real.sin t
  let y' : ℝ → ℝ := fun t ↦ -(1 + γ) * Real.cos t
  have hbre : ∀ t, (b t).re = x t := fun t ↦ by
    change (((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * t)).re = x t
    rw [neg_factor_eq_complex, re_ofReal_add_mul_I]
  have hbim : ∀ t, (b t).im = y t := fun t ↦ by
    change (((1 - γ : ℝ) : ℂ) + ((1 + γ : ℝ) : ℂ) * Complex.exp (-Complex.I * t)).im = y t
    rw [neg_factor_eq_complex, im_ofReal_add_mul_I]
  have hx : ∀ t, 0 < x t := fun t ↦ by rw [← hbre t]; exact re_neg_factor_pos hγ t
  have hdx : ∀ t, HasDerivAt x (x' t) t := fun t ↦ by
    convert ((Real.hasDerivAt_cos t).const_mul (1 + γ)).const_add (1 - γ) using 1; ring
  have hdy : ∀ t, HasDerivAt y (y' t) t := fun t ↦ by
    convert (Real.hasDerivAt_sin t).const_mul (-(1 + γ)) using 1
  obtain ⟨hdψ, hcψ'⟩ := arg_pos_re_hasDerivAt hx hdx hdy
    (continuous_const.mul Real.continuous_sin) (continuous_const.mul Real.continuous_cos)
  have harg : ∀ t, Complex.arg (b t) = Real.arctan (y t / x t) := fun t ↦ by
    rw [arg_eq_arctan_of_re_pos (re_neg_factor_pos hγ t), hbre t, hbim t]
  have hv_eq : blochEigvec1DPlus γ =
      fun t ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        cvec2 (-Complex.exp (-Complex.I * ((t + Real.arctan (y t / x t) : ℝ) : ℂ))) 1 := by
    ext t i; fin_cases i
    · change blochEigvec1DPlus γ t 0 = (((1 / Real.sqrt 2 : ℝ) : ℂ) •
        cvec2 (-Complex.exp (-Complex.I * ((t + Real.arctan (y t / x t) : ℝ) : ℂ))) 1) 0
      simp only [blochEigvec1DPlus_def, cvec2_smul, cvec2_zero]
      rw [star_blochCoeff_div_norm_eq_neg hγ t, ← harg t]
    · simp [blochEigvec1DPlus_def]
  have hplus : zakPhase (blochEigvec1DPlus γ) = Real.pi := by
    have hdη : ∀ t,
        HasDerivAt (fun s ↦ s + Real.arctan (y s / x s))
          (1 + (y' t * x t - y t * x' t) / (x t ^ 2 + y t ^ 2)) t :=
      fun t ↦ (hasDerivAt_id t).add (hdψ t)
    rw [hv_eq, zakPhase_unit_phase hdη (continuous_const.add hcψ')]
    have hper : Real.arctan (y Real.pi / x Real.pi) =
        Real.arctan (y (-Real.pi) / x (-Real.pi)) := by
      simp [x, y, Real.cos_neg, Real.sin_neg]
    rw [hper]; ring
  exact ⟨hplus, by rw [zakPhase_blochEigvec1DMinus_eq_plus, hplus]⟩

private lemma sum_Ico_sub_int (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : a ≤ a + (k : ℤ) := by omega
    have hadd : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by push_cast; ring
    rw [hadd, ← Finset.insert_Ico_right_eq_Ico_add_one hk,
      Finset.sum_insert Finset.right_notMem_Ico, ih hk]; ring

private lemma blochEigvec1DPlus_overlap (γ μ₁ μ₂ : ℝ) :
    (∑ i : Fin 2, star (blochEigvec1DPlus γ μ₁ i) * blochEigvec1DPlus γ μ₂ i) =
      ((1 / 2 : ℝ) : ℂ) *
        ((blochCoeff1D γ μ₁ / (‖blochCoeff1D γ μ₁‖ : ℂ)) *
          (star (blochCoeff1D γ μ₂) / (‖blochCoeff1D γ μ₂‖ : ℂ)) + 1) := by
  rw [Fin.sum_univ_two]
  simp only [blochEigvec1DPlus_def, cvec2_smul, cvec2_zero, cvec2_one, star_mul, mul_one,
    star_ofReal', star_div₀, star_star]
  have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hrew :
      (blochCoeff1D γ μ₁ / (‖blochCoeff1D γ μ₁‖ : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (star (blochCoeff1D γ μ₂) / (‖blochCoeff1D γ μ₂‖ : ℂ))) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        ((blochCoeff1D γ μ₁ / (‖blochCoeff1D γ μ₁‖ : ℂ)) *
          (star (blochCoeff1D γ μ₂) / (‖blochCoeff1D γ μ₂‖ : ℂ)) + 1) := by ring
  rw [hrew, hs2]

private lemma discreteZakPhase_arg_term (γ μ₁ μ₂ : ℝ) :
    (Complex.log (∑ i : Fin 2,
      star (blochEigvec1DPlus γ μ₁ i) * blochEigvec1DPlus γ μ₂ i)).im =
      Complex.arg ((blochCoeff1D γ μ₁ / (‖blochCoeff1D γ μ₁‖ : ℂ)) *
        (star (blochCoeff1D γ μ₂) / (‖blochCoeff1D γ μ₂‖ : ℂ)) + 1) := by
  rw [Complex.log_im, blochEigvec1DPlus_overlap, Complex.arg_real_mul _ (by norm_num)]

private lemma unit_overlap_term {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hdiff : a₁.arg - a₂.arg ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg ((a₁ / (‖a₁‖ : ℂ)) * (star a₂ / (‖a₂‖ : ℂ)) + 1) = (a₁.arg - a₂.arg) / 2 := by
  rw [(unit_div_norm_polar ha₁).1, (unit_div_norm_polar ha₂).2, ← Complex.exp_add,
    show Complex.I * (a₁.arg : ℂ) + -Complex.I * (a₂.arg : ℂ) =
      Complex.I * ((a₁.arg - a₂.arg : ℝ) : ℂ) by push_cast; ring]
  exact lemma1_eq hdiff

private lemma arg_neg_blochCoeff_mem_Ioo {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    Complex.arg (-blochCoeff1D γ μ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hre := re_neg_blochCoeff1D_pos hγ μ
  have h1 : Complex.arg (-blochCoeff1D γ μ) < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have h2 : -(Real.pi / 2) < Complex.arg (-blochCoeff1D γ μ) := by
    have hpos : 0 < (star (-blochCoeff1D γ μ)).re := by simpa using hre
    have hlt := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
    rw [Complex.star_def, Complex.arg_conj] at hlt
    split_ifs at hlt with hpi <;> linarith [h1, Real.pi_pos]
  exact ⟨h2, h1⟩

/-- Discrete Zak phase vanishes for `γ > 0` and all `1 ≤ N` (`θ_N^{Zak} = 0`). -/
theorem discreteZakPhase_pos_eq_zero {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 1 ≤ N) :
    discreteZakPhase (blochEigvec1DPlus γ) N = 0 ∧
      discreteZakPhase (blochEigvec1DMinus γ) N = 0 := by
  let φ : ℝ → ℝ := fun μ ↦ Complex.arg (-blochCoeff1D γ μ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ μ₁ μ₂ : ℝ,
      Complex.arg ((blochCoeff1D γ μ₁ / (‖blochCoeff1D γ μ₁‖ : ℂ)) *
        (star (blochCoeff1D γ μ₂) / (‖blochCoeff1D γ μ₂‖ : ℂ)) + 1) = (φ μ₁ - φ μ₂) / 2 := by
    intro μ₁ μ₂
    have hrew : (blochCoeff1D γ μ₁ / (‖blochCoeff1D γ μ₁‖ : ℂ)) *
          (star (blochCoeff1D γ μ₂) / (‖blochCoeff1D γ μ₂‖ : ℂ)) =
        (-blochCoeff1D γ μ₁ / (‖-blochCoeff1D γ μ₁‖ : ℂ)) *
          (star (-blochCoeff1D γ μ₂) / (‖-blochCoeff1D γ μ₂‖ : ℂ)) := by
      rw [star_neg, norm_neg, norm_neg, neg_div, neg_div, neg_mul_neg]
    have h1 := arg_neg_blochCoeff_mem_Ioo hγ μ₁
    have h2 := arg_neg_blochCoeff_mem_Ioo hγ μ₂
    rw [hrew]
    exact unit_overlap_term (neg_ne_zero.mpr (blochCoeff1D_ne_zero hγ.ne' μ₁))
      (neg_ne_zero.mpr (blochCoeff1D_ne_zero hγ.ne' μ₂))
      ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hplus : discreteZakPhase (blochEigvec1DPlus γ) N = 0 := by
    rw [discreteZakPhase_def]
    have hsum :
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (Complex.log (∑ i : Fin 2,
            star (blochEigvec1DPlus γ ((n : ℝ) * Real.pi / N) i) *
              blochEigvec1DPlus γ (((n + 1 : ℤ) : ℝ) * Real.pi / N) i)).im) =
        ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (φ ((n : ℝ) * Real.pi / N) / 2 - φ (((n + 1 : ℤ) : ℝ) * Real.pi / N) / 2) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      erw [discreteZakPhase_arg_term γ _ _, hterm]; ring
    rw [hsum, sum_Ico_sub_int (fun n ↦ φ ((n : ℝ) * Real.pi / N) / 2) (by omega),
      show (((-(N : ℤ) : ℤ) : ℝ) * Real.pi / N) = -Real.pi by push_cast; field_simp [hN0],
      show (((N : ℤ) : ℝ) * Real.pi / N) = Real.pi by push_cast; field_simp [hN0]]
    have hper : φ (-Real.pi) = φ Real.pi := by
      dsimp [φ]; rw [blochCoeff1D_neg_pi, blochCoeff1D_pi]
    rw [hper, sub_self, neg_zero]
  exact ⟨hplus, by rw [discreteZakPhase_blochEigvec1DMinus_eq_plus, hplus]⟩

private lemma arg_blochCoeff_neg_mem_Ioo {γ : ℝ} (hγ : γ < 0) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (-Real.pi) 0) :
    Complex.arg (blochCoeff1D γ μ) ∈ Set.Ioo 0 Real.pi := by
  have hsin : Real.sin μ < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := -μ) (by linarith [hμ.2]) (by linarith [hμ.1])
    rw [Real.sin_neg] at hp; linarith
  have him : 0 < (blochCoeff1D γ μ).im := by rw [blochCoeff1D_im]; nlinarith
  have hnonneg : 0 ≤ (blochCoeff1D γ μ).arg := Complex.arg_nonneg_iff.mpr him.le
  exact ⟨lt_of_le_of_ne hnonneg fun h ↦ by
    have := (Complex.arg_eq_zero_iff.mp h.symm).2; linarith,
    Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

/-- Discrete Zak phase equals `π` for `γ < 0` and all `2 ≤ N` (`θ_N^{Zak} = π`). -/
theorem discreteZakPhase_neg_eq_pi {γ : ℝ} (hγ : γ < 0) {N : ℕ} (hN : 2 ≤ N) :
    discreteZakPhase (blochEigvec1DPlus γ) N = Real.pi ∧
      discreteZakPhase (blochEigvec1DMinus γ) N = Real.pi := by
  let α : ℝ → ℝ := fun μ ↦ Complex.arg (blochCoeff1D γ μ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let step : ℤ → ℝ := fun n ↦
    (Complex.log (∑ i : Fin 2,
      star (blochEigvec1DPlus γ ((n : ℝ) * Real.pi / N) i) *
        blochEigvec1DPlus γ (((n + 1 : ℤ) : ℝ) * Real.pi / N) i)).im
  have hsymm : ∀ n : ℤ, step (-n - 1) = step n := fun n ↦ by
    dsimp [step]
    erw [discreteZakPhase_arg_term γ _ _, discreteZakPhase_arg_term γ _ _]
    have hm1 : ((-n - 1 : ℤ) : ℝ) * Real.pi / N = -(((n + 1 : ℤ) : ℝ) * Real.pi / N) := by
      push_cast; ring
    have hm2 : (((-n - 1 + 1 : ℤ) : ℝ) * Real.pi / N) = -((n : ℝ) * Real.pi / N) := by
      push_cast; ring
    rw [hm1, hm2, blochCoeff1D_neg, blochCoeff1D_neg]
    simp only [Complex.star_def, Complex.norm_conj, starRingEnd_self_apply]
    congr 1; ring
  have hsplit :
      (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), step n) =
        2 * ∑ n ∈ Finset.Ico (-(N : ℤ)) 0, step n := by
    have hunion : Finset.Ico (-(N : ℤ)) (N : ℤ) =
        Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Ico] at hn1 hn2; omega
    have hhalf :
        ∑ n ∈ Finset.Ico 0 (N : ℤ), step n = ∑ n ∈ Finset.Ico (-(N : ℤ)) 0, step n := by
      refine Finset.sum_nbij' (fun n ↦ -n - 1) (fun n ↦ -n - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n _; omega
      · intro n _; omega
      · intro n _; exact (hsymm n).symm
    rw [hunion, Finset.sum_union hdisj, hhalf]; ring
  have hα_neg_pi : α (-Real.pi) = 0 := by
    dsimp [α]; rw [blochCoeff1D_neg_pi]; exact Complex.arg_ofReal_of_nonneg (by linarith)
  have hα_zero : α 0 = Real.pi := by
    dsimp [α]; rw [blochCoeff1D_zero, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.arg_ofReal_of_neg (by norm_num)
  have hterm_neg : ∀ n ∈ Finset.Ico (-(N : ℤ)) 0,
      step n = (α ((n : ℝ) * Real.pi / N) - α (((n + 1 : ℤ) : ℝ) * Real.pi / N)) / 2 := by
    intro n hn; simp only [Finset.mem_Ico] at hn
    dsimp [step]; erw [discreteZakPhase_arg_term γ _ _]
    refine unit_overlap_term (blochCoeff1D_ne_zero hγ.ne _) (blochCoeff1D_ne_zero hγ.ne _) ?_
    have hmem_Ioo : ∀ m : ℤ, -(N : ℤ) < m → m < 0 →
        ((m : ℝ) * Real.pi / N) ∈ Set.Ioo (-Real.pi) 0 := fun m hm1 hm2 ↦ by
      have hm1r : -(N : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm2r : (m : ℝ) < 0 := by exact_mod_cast hm2
      exact ⟨by rw [lt_div_iff₀ hNpos]; nlinarith [Real.pi_pos],
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm2r Real.pi_pos) hNpos⟩
    by_cases hn_bot : n = -(N : ℤ)
    · subst hn_bot
      have hμ1 : (((-(N : ℤ) : ℤ) : ℝ) * Real.pi / N) = -Real.pi := by
        push_cast; field_simp [hN0]
      have hμ2 := arg_blochCoeff_neg_mem_Ioo hγ (hmem_Ioo (-(N : ℤ) + 1) (by omega) (by omega))
      dsimp [α] at hα_neg_pi
      rw [hμ1, hα_neg_pi]; exact ⟨by linarith [hμ2.2], by linarith [hμ2.1, Real.pi_pos]⟩
    · by_cases hn_top : n + 1 = 0
      · have hn_eq : n = -1 := by omega
        subst hn_eq
        have hμ1 := arg_blochCoeff_neg_mem_Ioo hγ (hmem_Ioo (-1) (by omega) (by omega))
        have hμ2 : ((((-1 + 1 : ℤ) : ℝ) * Real.pi / N)) = 0 := by simp
        dsimp [α] at hα_zero
        rw [hμ2, hα_zero]; exact ⟨by linarith [hμ1.1], by linarith [hμ1.2, Real.pi_pos]⟩
      · have hμ1 := arg_blochCoeff_neg_mem_Ioo hγ (hmem_Ioo n (by omega) (by omega))
        have hμ2 := arg_blochCoeff_neg_mem_Ioo hγ (hmem_Ioo (n + 1) (by omega) (by omega))
        exact ⟨by linarith [hμ1.1, hμ2.2], by linarith [hμ1.2, hμ2.1]⟩
  have hplus : discreteZakPhase (blochEigvec1DPlus γ) N = Real.pi := by
    rw [discreteZakPhase_def]
    change -(∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), step n) = Real.pi
    rw [hsplit]
    have hsum :
        ∑ n ∈ Finset.Ico (-(N : ℤ)) 0, step n =
          ∑ n ∈ Finset.Ico (-(N : ℤ)) 0,
            (α ((n : ℝ) * Real.pi / N) / 2 - α (((n + 1 : ℤ) : ℝ) * Real.pi / N) / 2) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [hterm_neg n hn]; ring
    rw [hsum, sum_Ico_sub_int (fun n ↦ α ((n : ℝ) * Real.pi / N) / 2) (by omega),
      show (((-(N : ℤ) : ℤ) : ℝ) * Real.pi / N) = -Real.pi by push_cast; field_simp [hN0],
      show (((0 : ℤ) : ℝ) * Real.pi / N) = 0 by simp, hα_neg_pi, hα_zero]
    ring
  exact ⟨hplus, by rw [discreteZakPhase_blochEigvec1DMinus_eq_plus, hplus]⟩

/-- Failure of `N = 1` for `γ < 0`: adjacent overlaps vanish (`log 0`), giving `0 ≠ π`. -/
theorem discreteZakPhase_neg_N1_counterexample {γ : ℝ} (hγ : γ < 0) :
    (∑ i : Fin 2,
      star (blochEigvec1DPlus γ ((-1 : ℤ) * Real.pi / (1 : ℕ)) i) *
        blochEigvec1DPlus γ ((((-1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi / (1 : ℕ)) i) = 0 ∧
    (∑ i : Fin 2,
      star (blochEigvec1DPlus γ ((0 : ℤ) * Real.pi / (1 : ℕ)) i) *
        blochEigvec1DPlus γ ((((0 : ℤ) + 1 : ℤ) : ℝ) * Real.pi / (1 : ℕ)) i) = 0 ∧
    discreteZakPhase (blochEigvec1DPlus γ) 1 = 0 ∧
    discreteZakPhase (blochEigvec1DMinus γ) 1 = 0 ∧
    discreteZakPhase (blochEigvec1DPlus γ) 1 ≠ Real.pi := by
  have ha_pi : blochCoeff1D γ Real.pi / (‖blochCoeff1D γ Real.pi‖ : ℂ) = 1 := by
    rw [blochCoeff1D_pi, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact div_self (by exact_mod_cast (show (-2 * γ : ℝ) ≠ 0 by linarith))
  have ha_pi' : star (blochCoeff1D γ Real.pi) / (‖blochCoeff1D γ Real.pi‖ : ℂ) = 1 := by
    have h := congrArg star ha_pi; rwa [star_div₀, star_ofReal', star_one] at h
  have ha_neg_pi : blochCoeff1D γ (-Real.pi) / (‖blochCoeff1D γ (-Real.pi)‖ : ℂ) = 1 := by
    rwa [blochCoeff1D_neg_pi, ← blochCoeff1D_pi]
  have ha_zero : blochCoeff1D γ 0 / (‖blochCoeff1D γ 0‖ : ℂ) = -1 := by
    rw [blochCoeff1D_zero, norm_neg, Complex.norm_ofNat]; norm_num
  have ha_zero' : star (blochCoeff1D γ 0) / (‖blochCoeff1D γ 0‖ : ℂ) = -1 := by
    have h := congrArg star ha_zero; rwa [star_div₀, star_ofReal', star_neg, star_one] at h
  have h1 : (∑ i : Fin 2,
      star (blochEigvec1DPlus γ ((-1 : ℤ) * Real.pi / (1 : ℕ)) i) *
        blochEigvec1DPlus γ ((((-1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi / (1 : ℕ)) i) = 0 := by
    rw [show (((-1 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) : ℝ)) = -Real.pi by norm_num,
      show ((((-1 : ℤ) + 1 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) : ℝ)) = 0 by norm_num,
      blochEigvec1DPlus_overlap, ha_neg_pi, ha_zero']
    norm_num
  have h2 : (∑ i : Fin 2,
      star (blochEigvec1DPlus γ ((0 : ℤ) * Real.pi / (1 : ℕ)) i) *
        blochEigvec1DPlus γ ((((0 : ℤ) + 1 : ℤ) : ℝ) * Real.pi / (1 : ℕ)) i) = 0 := by
    rw [show (((0 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) : ℝ)) = 0 by norm_num,
      show ((((0 : ℤ) + 1 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) : ℝ)) = Real.pi by norm_num,
      blochEigvec1DPlus_overlap, ha_zero, ha_pi']
    norm_num
  have hdz : discreteZakPhase (blochEigvec1DPlus γ) 1 = 0 := by
    rw [discreteZakPhase_def, show Finset.Ico (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1' := h1; have h2' := h2; simp at h1' h2'
    simp [h1', h2']
  refine ⟨h1, h2, hdz, ?_, ?_⟩
  · rw [discreteZakPhase_blochEigvec1DMinus_eq_plus, hdz]
  · rw [hdz]; exact Real.pi_pos.ne

/-- Convergence `lim_{N → ∞} θ_N^{Zak} = θ^{Zak}` for both 1D Bloch bands whenever `γ ≠ 0`. -/
theorem discreteZakPhase_tendsto {γ : ℝ} (hγ : γ ≠ 0) :
    Filter.Tendsto (discreteZakPhase (blochEigvec1DPlus γ)) Filter.atTop
      (nhds (zakPhase (blochEigvec1DPlus γ))) ∧
    Filter.Tendsto (discreteZakPhase (blochEigvec1DMinus γ)) Filter.atTop
      (nhds (zakPhase (blochEigvec1DMinus γ))) := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · obtain ⟨hzp, hzm⟩ := zakPhase_neg_eq_pi hneg
    refine ⟨hzp ▸ tendsto_const_nhds.congr' ?_, hzm ▸ tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      exact (discreteZakPhase_neg_eq_pi hneg hN).1.symm
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      exact (discreteZakPhase_neg_eq_pi hneg hN).2.symm
  · obtain ⟨hzp, hzm⟩ := zakPhase_pos_eq_zero hpos
    refine ⟨hzp ▸ tendsto_const_nhds.congr' ?_, hzm ▸ tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (discreteZakPhase_pos_eq_zero hpos hN).1.symm
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (discreteZakPhase_pos_eq_zero hpos hN).2.symm

end Papers.arxiv_2312_08518
