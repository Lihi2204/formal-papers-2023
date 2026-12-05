module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Path Integrals, Double Correlation Integrals, and Simplex Symmetry

This module provides the deterministic interval-integral calculus underlying the spatial path
integrals and two-point covariance double integrals of `arXiv:2301.12752v2` (Section 3 and
Appendix B):

- **Path integral and correlation integrals**: `fieldIntegral G Z ω = ∫ z in 0..Z, G z ω`,
  `doubleCorrelationIntegral corr Z = ∫ z₁ in 0..Z, ∫ z₂ in 0..Z, corr z₁ z₂`, and the
  cumulated correlation `cumulatedCorrelation corr Z = ∫ z₂ in 0..Z, corr Z z₂`.
- **Parametric continuity**: for any jointly continuous kernel `corr : ℝ → ℝ → ℝ`, each slice
  `y ↦ corr x y`, every fixed-bounds parametric integral `x ↦ ∫ y in a..b, corr x y`, and the
  variable-endpoint cumulated correlation `Z ↦ cumulatedCorrelation corr Z` are continuous.
- **Derivative and simplex symmetry** (`Lemma 3.4` & `Lemma 3.6` calculus core): for any jointly
  continuous symmetric covariance kernel `corr`, the double correlation integral has derivative
  `2 * cumulatedCorrelation corr Z` at every `Z : ℝ`, and satisfies the simplex symmetry identity
  `doubleCorrelationIntegral corr Z = 2 * ∫ z₁ in 0..Z, ∫ z₂ in 0..z₁, corr z₁ z₂`.

## Main declarations

- `fieldIntegral`, `fieldIntegral_def`, `fieldIntegral_zero`: pathwise spatial integral on `0..Z`.
- `doubleCorrelationIntegral`, `doubleCorrelationIntegral_def`, `doubleCorrelationIntegral_zero`:
  double correlation integral over `[0, Z]^2`.
- `cumulatedCorrelation`, `cumulatedCorrelation_def`, `cumulatedCorrelation_zero`: cumulated
  correlation `θ(Z) = ∫ z₂ in 0..Z, corr Z z₂`.
- `continuous_slice_corr`, `continuous_parametric_intervalIntegral_corr`,
  `continuous_cumulatedCorrelation`: continuity of kernel slices and parametric integrals.
- `hasDerivAt_doubleCorrelationIntegral`, `doubleCorrelationIntegral_eq_two_mul_simplex`:
  differentiability and simplex symmetry of the double correlation integral.

## Source correspondence

- `LASERTEXNTNUPDATE.tex` (`arXiv:2301.12752v2`, Section 3 &
  Appendix B):
  - Theorem 3.2 & Appendix B (`LASERTEXNTNUPDATE.tex:390, 788`, Equations (3.7), (B.12)):
    `fieldIntegral`.
  - Lemma 3.4 (`LASERTEXNTNUPDATE.tex:486-517`, Equations (3.25)–(3.26)):
    `doubleCorrelationIntegral`, `doubleCorrelationIntegral_eq_two_mul_simplex`.
  - Lemma 3.6 (`LASERTEXNTNUPDATE.tex:524-541`, Equations (3.28)–(3.29)): `cumulatedCorrelation`,
    `continuous_cumulatedCorrelation`, `hasDerivAt_doubleCorrelationIntegral`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2301_12752

/-! ### 1. Path Integrals, Double Correlation Integrals, and Cumulated Correlation -/

/-- Pathwise spatial integral `∫ z in 0..Z, G z ω` of a random field `G` from `0` to depth `Z`. -/
def fieldIntegral {Ω : Type*} (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  ∫ z in (0 : ℝ)..Z, G z ω

theorem fieldIntegral_def {Ω : Type*} (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) :
    fieldIntegral G Z ω = ∫ z in (0 : ℝ)..Z, G z ω := rfl

/-- At `Z = 0`, the path integral vanishes identically. -/
@[simp]
theorem fieldIntegral_zero {Ω : Type*} (G : ℝ → Ω → ℝ) (ω : Ω) :
    fieldIntegral G 0 ω = 0 := by
  simp [fieldIntegral]

/-- Double correlation integral `∫ z₁ in 0..Z, ∫ z₂ in 0..Z, corr z₁ z₂` over `[0, Z]^2`. -/
def doubleCorrelationIntegral (corr : ℝ → ℝ → ℝ) (Z : ℝ) : ℝ :=
  ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..Z, corr z₁ z₂

theorem doubleCorrelationIntegral_def (corr : ℝ → ℝ → ℝ) (Z : ℝ) :
    doubleCorrelationIntegral corr Z =
      ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..Z, corr z₁ z₂ := rfl

/-- At `Z = 0`, the double correlation integral vanishes. -/
@[simp]
theorem doubleCorrelationIntegral_zero (corr : ℝ → ℝ → ℝ) :
    doubleCorrelationIntegral corr 0 = 0 := by
  simp [doubleCorrelationIntegral]

/-- Cumulated correlation `θ(Z) = ∫ z₂ in 0..Z, corr Z z₂` at depth `Z`. -/
def cumulatedCorrelation (corr : ℝ → ℝ → ℝ) (Z : ℝ) : ℝ :=
  ∫ z₂ in (0 : ℝ)..Z, corr Z z₂

theorem cumulatedCorrelation_def (corr : ℝ → ℝ → ℝ) (Z : ℝ) :
    cumulatedCorrelation corr Z = ∫ z₂ in (0 : ℝ)..Z, corr Z z₂ := rfl

/-- At `Z = 0`, the cumulated correlation vanishes. -/
@[simp]
theorem cumulatedCorrelation_zero (corr : ℝ → ℝ → ℝ) :
    cumulatedCorrelation corr 0 = 0 := by
  simp [cumulatedCorrelation]

/-! ### 2. Continuity, Differentiability, and Simplex Symmetry -/

private lemma exists_bound_corr_on_box {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (a b c d : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ [[a, b]], ∀ y ∈ [[c, d]], |corr x y| ≤ M := by
  have hcomp : IsCompact ([[a, b]] ×ˢ [[c, d]]) := isCompact_uIcc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcorr.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x hx y hy ↦ ?_⟩
  have hxy := hM (x, y) ⟨hx, hy⟩
  rw [Real.norm_eq_abs] at hxy
  exact hxy.trans (le_max_left M 0)

/-- For a jointly continuous kernel `corr`, each fixed-first-argument slice `y ↦ corr x y` is
continuous. -/
theorem continuous_slice_corr {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (x : ℝ) :
    Continuous (fun y ↦ corr x y) :=
  hcorr.comp (continuous_const.prodMk continuous_id)

/-- For a jointly continuous kernel `corr` and fixed limits `a, b : ℝ`, the parametric interval
integral `x ↦ ∫ y in a..b, corr x y` is continuous. -/
theorem continuous_parametric_intervalIntegral_corr {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) (a b : ℝ) :
    Continuous (fun x ↦ ∫ y in a..b, corr x y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro r hr
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ corr p.1 p.2)
      ([[x₀ - 1, x₀ + 1]] ×ˢ [[a, b]]) :=
    (isCompact_uIcc.prod isCompact_uIcc).uniformContinuousOn_of_continuous hcorr.continuousOn
  obtain ⟨d, hd, hd_spec⟩ := Metric.uniformContinuousOn_iff.mp huc
    (r / (|b - a| + 1)) (by positivity)
  refine ⟨min 1 d, by positivity, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx1 : |x - x₀| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hxB : x ∈ [[x₀ - 1, x₀ + 1]] := by
    rw [uIcc_of_le (by linarith), mem_Icc]
    constructor <;> linarith [(abs_lt.mp hx1).1, (abs_lt.mp hx1).2]
  have hx₀B : x₀ ∈ [[x₀ - 1, x₀ + 1]] := by
    rw [uIcc_of_le (by linarith), mem_Icc]; constructor <;> linarith
  rw [← intervalIntegral.integral_sub ((continuous_slice_corr hcorr x).intervalIntegrable a b)
    ((continuous_slice_corr hcorr x₀).intervalIntegrable a b)]
  have hle : ‖∫ y in a..b, (corr x y - corr x₀ y)‖ ≤ (r / (|b - a| + 1)) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hdist : dist (x, y) (x₀, y) < d := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _)]
      exact lt_of_lt_of_le hx (min_le_right _ _)
    have h' := hd_spec (x, y) ⟨hxB, uIoc_subset_uIcc hy⟩
      (x₀, y) ⟨hx₀B, uIoc_subset_uIcc hy⟩ hdist
    rw [Real.dist_eq] at h'
    rw [Real.norm_eq_abs]
    exact h'.le
  rw [Real.norm_eq_abs] at hle
  calc
    |∫ y in a..b, (corr x y - corr x₀ y)| ≤ (r / (|b - a| + 1)) * |b - a| := hle
    _ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (b - a)]

/-- For a jointly continuous kernel `corr`, the cumulated correlation `Z ↦ ∫ z₂ in 0..Z, corr Z z₂`
is continuous. -/
theorem continuous_cumulatedCorrelation {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2)) :
    Continuous (cumulatedCorrelation corr) := by
  rw [continuous_iff_continuousAt]
  intro Z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨M, _hM0, hM⟩ := exists_bound_corr_on_box hcorr (Z₀ - 1) (Z₀ + 1)
    (min 0 (Z₀ - 1)) (max 0 (Z₀ + 1))
  have hcont_fix := continuous_parametric_intervalIntegral_corr hcorr 0 Z₀
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp (hcont_fix.continuousAt (x := Z₀))
    (ε / 2) (by positivity)
  refine ⟨min (min 1 δ₁) (ε / (2 * (M + 1))), by positivity, fun Z hZ ↦ ?_⟩
  rw [Real.dist_eq] at hZ ⊢
  have hZ1 : |Z - Z₀| < 1 := lt_of_lt_of_le hZ (min_le_of_left_le (min_le_left _ _))
  have hZδ : |Z - Z₀| < δ₁ := lt_of_lt_of_le hZ (min_le_of_left_le (min_le_right _ _))
  have hZM : |Z - Z₀| < ε / (2 * (M + 1)) := lt_of_lt_of_le hZ (min_le_right _ _)
  have hZK₁ : Z ∈ [[Z₀ - 1, Z₀ + 1]] := by
    rw [uIcc_of_le (by linarith), mem_Icc]
    constructor <;> linarith [(abs_lt.mp hZ1).1, (abs_lt.mp hZ1).2]
  have hint1 : IntervalIntegrable (fun z₂ ↦ corr Z z₂) volume 0 Z₀ :=
    (continuous_slice_corr hcorr Z).intervalIntegrable 0 Z₀
  have hint2 : IntervalIntegrable (fun z₂ ↦ corr Z z₂) volume Z₀ Z :=
    (continuous_slice_corr hcorr Z).intervalIntegrable Z₀ Z
  have hsplit : cumulatedCorrelation corr Z - cumulatedCorrelation corr Z₀ =
      ((∫ z₂ in (0 : ℝ)..Z₀, corr Z z₂) - (∫ z₂ in (0 : ℝ)..Z₀, corr Z₀ z₂)) +
        ∫ z₂ in Z₀..Z, corr Z z₂ := by
    simp only [cumulatedCorrelation]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring
  have hterm1 : |(∫ z₂ in (0 : ℝ)..Z₀, corr Z z₂) - (∫ z₂ in (0 : ℝ)..Z₀, corr Z₀ z₂)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁_spec hZδ
  have hsub2 : [[Z₀, Z]] ⊆ [[min 0 (Z₀ - 1), max 0 (Z₀ + 1)]] := by
    intro y hy
    rw [mem_uIcc] at hy
    rw [uIcc_of_le (by linarith [min_le_left (0 : ℝ) (Z₀ - 1), le_max_left (0 : ℝ) (Z₀ + 1)]),
      mem_Icc]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · exact le_trans (min_le_right _ _) (by linarith)
      · exact h2.trans (le_trans (by linarith [(abs_lt.mp hZ1).2]) (le_max_right _ _))
    · constructor
      · exact le_trans (min_le_right _ _) (by linarith [(abs_lt.mp hZ1).1])
      · exact h2.trans (le_trans (by linarith) (le_max_right _ _))
  have hterm2 : |∫ z₂ in Z₀..Z, corr Z z₂| ≤ M * |Z - Z₀| := by
    have hle : ‖∫ z₂ in Z₀..Z, corr Z z₂‖ ≤ M * |Z - Z₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact hM Z hZK₁ y (hsub2 (uIoc_subset_uIcc hy))
    rwa [Real.norm_eq_abs] at hle
  have hb2 : M * |Z - Z₀| < ε / 2 := by
    have hmul : M * |Z - Z₀| ≤ (M + 1) * |Z - Z₀| := by nlinarith [abs_nonneg (Z - Z₀)]
    have hlt : (M + 1) * |Z - Z₀| < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hZM
      linarith
    exact lt_of_le_of_lt hmul hlt
  rw [hsplit]
  linarith [abs_add_le ((∫ z₂ in (0 : ℝ)..Z₀, corr Z z₂) - (∫ z₂ in (0 : ℝ)..Z₀, corr Z₀ z₂))
    (∫ z₂ in Z₀..Z, corr Z z₂)]

/-- For a jointly continuous symmetric kernel `corr`, the double correlation integral
`Z ↦ ∫ z₁ in 0..Z, ∫ z₂ in 0..Z, corr z₁ z₂` is differentiable with derivative
`2 * cumulatedCorrelation corr Z`. -/
theorem hasDerivAt_doubleCorrelationIntegral {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    (hsymm : ∀ x y : ℝ, corr x y = corr y x) (Z : ℝ) :
    HasDerivAt (doubleCorrelationIntegral corr) (2 * cumulatedCorrelation corr Z) Z := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let K₁ : Set ℝ := [[min 0 (Z - 1), max 0 (Z + 1)]]
  let K₂ : Set ℝ := [[Z - 1, Z + 1]]
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ corr p.1 p.2) (K₁ ×ˢ K₂) :=
    (isCompact_uIcc.prod isCompact_uIcc).uniformContinuousOn_of_continuous hcorr.continuousOn
  obtain ⟨M, _hM0, hM⟩ := exists_bound_corr_on_box hcorr
    (min 0 (Z - 1)) (max 0 (Z + 1)) (Z - 1) (Z + 1)
  let η : ℝ := ε / (3 * (|Z| + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη
  have hcont_θ := continuous_cumulatedCorrelation hcorr
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp (hcont_θ.continuousAt (x := Z))
    (ε / 3) (by positivity)
  have hδ : 0 < min (min (min 1 δ₁) δ₂) (ε / (3 * (M + 1))) := by positivity
  refine Filter.eventually_of_mem
    (mem_nhdsWithin.mpr ⟨Ioo (-min (min (min 1 δ₁) δ₂) (ε / (3 * (M + 1))))
      (min (min (min 1 δ₁) δ₂) (ε / (3 * (M + 1)))),
      isOpen_Ioo, ⟨neg_lt_zero.mpr hδ, hδ⟩, fun _ hx ↦ hx⟩) fun t ht ↦ ?_
  obtain ⟨ht_ioo, ht0⟩ := ht
  rw [mem_Ioo] at ht_ioo
  have ht_abs : |t| < min (min (min 1 δ₁) δ₂) (ε / (3 * (M + 1))) := abs_lt.mpr ht_ioo
  have ht1 : |t| < 1 :=
    lt_of_lt_of_le ht_abs (min_le_of_left_le (min_le_of_left_le (min_le_left _ _)))
  have htδ₁ : |t| < δ₁ :=
    lt_of_lt_of_le ht_abs (min_le_of_left_le (min_le_of_left_le (min_le_right _ _)))
  have htδ₂ : |t| < δ₂ := lt_of_lt_of_le ht_abs (min_le_of_left_le (min_le_right _ _))
  have htM : |t| < ε / (3 * (M + 1)) := lt_of_lt_of_le ht_abs (min_le_right _ _)
  let g (w : ℝ) (z₁ : ℝ) : ℝ := ∫ z₂ in (0 : ℝ)..w, corr z₁ z₂
  have hg_cont : ∀ w : ℝ, Continuous (g w) := fun w ↦
    continuous_parametric_intervalIntegral_corr hcorr 0 w
  have hsplit : doubleCorrelationIntegral corr (Z + t) - doubleCorrelationIntegral corr Z =
      (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂) +
        ∫ z₁ in Z..(Z + t), g (Z + t) z₁ := by
    simp only [doubleCorrelationIntegral]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont (Z + t)).intervalIntegrable 0 Z)
      ((hg_cont (Z + t)).intervalIntegrable Z (Z + t))]
    have hsub_inner :
        (∫ z₁ in (0 : ℝ)..Z, g (Z + t) z₁) - (∫ z₁ in (0 : ℝ)..Z, g Z z₁) =
          ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂ := by
      rw [← intervalIntegral.integral_sub (μ := volume) (f := g (Z + t)) (g := g Z)
        ((hg_cont (Z + t)).intervalIntegrable (μ := volume) 0 Z)
        ((hg_cont Z).intervalIntegrable (μ := volume) 0 Z)]
      congr 1 with z₁
      simp only [g]
      have ha := (continuous_slice_corr hcorr z₁).intervalIntegrable (μ := volume) 0 Z
      have hb := (continuous_slice_corr hcorr z₁).intervalIntegrable (μ := volume) Z (Z + t)
      rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
      ring
    linarith
  have h0ZK₁ : [[(0 : ℝ), Z]] ⊆ K₁ := by
    intro x hx
    rw [mem_uIcc] at hx
    simp only [K₁, mem_uIcc]
    left
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · exact le_trans (min_le_left _ _) h1
      · exact h2.trans (le_trans (by linarith) (le_max_right (0 : ℝ) (Z + 1)))
    · constructor
      · exact le_trans (min_le_right _ _) (by linarith)
      · exact h2.trans (le_max_left (0 : ℝ) (Z + 1))
  have hZtK₂ : [[Z, Z + t]] ⊆ K₂ := by
    intro y hy
    rw [mem_uIcc] at hy
    simp only [K₂, mem_uIcc]
    left
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [(abs_lt.mp ht1).1, (abs_lt.mp ht1).2]
    · constructor <;> linarith [(abs_lt.mp ht1).1, (abs_lt.mp ht1).2]
  have hZK₂ : Z ∈ K₂ := by
    simp only [K₂, mem_uIcc]
    left
    constructor <;> linarith
  have h1_bound :
      |t⁻¹ * (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂) -
        cumulatedCorrelation corr Z| < ε / 3 := by
    have hsymm_int : cumulatedCorrelation corr Z = ∫ z₁ in (0 : ℝ)..Z, corr z₁ Z := by
      simp only [cumulatedCorrelation]
      congr 1 with z₁
      exact hsymm Z z₁
    rw [hsymm_int]
    have h_inner_est : ∀ z₁ ∈ [[(0 : ℝ), Z]],
        |t⁻¹ * (∫ z₂ in Z..(Z + t), corr z₁ z₂) - corr z₁ Z| ≤ η := by
      intro z₁ hz₁
      have hconst : corr z₁ Z = t⁻¹ * ∫ z₂ in Z..(Z + t), corr z₁ Z := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
          ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
      rw [hconst, ← mul_sub,
        ← intervalIntegral.integral_sub
          ((continuous_slice_corr hcorr z₁).intervalIntegrable Z (Z + t))
          (continuous_const.intervalIntegrable _ _)]
      rw [abs_mul, abs_inv]
      have hint_le : ‖∫ z₂ in Z..(Z + t), (corr z₁ z₂ - corr z₁ Z)‖ ≤ η * |(Z + t) - Z| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun z₂ hz₂ ↦ ?_
        have hz₂K₂ : z₂ ∈ K₂ := hZtK₂ (uIoc_subset_uIcc hz₂)
        have hdist : dist (z₁, z₂) (z₁, Z) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
            max_eq_right (abs_nonneg _)]
          have hz₂_u : z₂ ∈ [[Z, Z + t]] := uIoc_subset_uIcc hz₂
          rw [mem_uIcc] at hz₂_u
          rcases hz₂_u with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have : |z₂ - Z| ≤ |t| := by
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            exact lt_of_le_of_lt this htδ₁
          · have : |z₂ - Z| ≤ |t| := by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            exact lt_of_le_of_lt this htδ₁
        have hle := hδ₁_spec (z₁, z₂) ⟨h0ZK₁ hz₁, hz₂K₂⟩ (z₁, Z) ⟨h0ZK₁ hz₁, hZK₂⟩ hdist
        rw [Real.dist_eq] at hle
        rw [Real.norm_eq_abs]
        exact hle.le
      rw [Real.norm_eq_abs, add_sub_cancel_left] at hint_le
      calc
        |t|⁻¹ * |∫ z₂ in Z..(Z + t), (corr z₁ z₂ - corr z₁ Z)| ≤ |t|⁻¹ * (η * |t|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (abs_nonneg t))
        _ = η := by
          rw [mul_comm η |t|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]
    have hi_left :
        IntervalIntegrable (fun z₁ ↦ t⁻¹ * ∫ z₂ in Z..(Z + t), corr z₁ z₂) volume 0 Z :=
      ((continuous_parametric_intervalIntegral_corr hcorr Z (Z + t)).const_mul
        t⁻¹).intervalIntegrable 0 Z
    have hi_right : IntervalIntegrable (fun z₁ ↦ corr z₁ Z) volume 0 Z :=
      (hcorr.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 Z
    have hpulled :
        t⁻¹ * (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂) -
          ∫ z₁ in (0 : ℝ)..Z, corr z₁ Z =
          ∫ z₁ in (0 : ℝ)..Z, ((t⁻¹ * ∫ z₂ in Z..(Z + t), corr z₁ z₂) - corr z₁ Z) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_left hi_right]
    rw [hpulled]
    have houter :
        ‖∫ z₁ in (0 : ℝ)..Z, ((t⁻¹ * ∫ z₂ in Z..(Z + t), corr z₁ z₂) - corr z₁ Z)‖ ≤
          η * |Z - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z₁ hz₁ ↦ by
        rw [Real.norm_eq_abs]
        exact h_inner_est z₁ (uIoc_subset_uIcc hz₁)
    rw [Real.norm_eq_abs, sub_zero] at houter
    calc
      |∫ z₁ in (0 : ℝ)..Z, ((t⁻¹ * ∫ z₂ in Z..(Z + t), corr z₁ z₂) - corr z₁ Z)| ≤
          (ε / (3 * (|Z| + 1))) * |Z| := houter
      _ < ε / 3 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg Z]
  have hZtK₁ : [[Z, Z + t]] ⊆ K₁ := by
    intro x hx
    rw [mem_uIcc] at hx
    simp only [K₁, mem_uIcc]
    left
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · exact le_trans (min_le_right _ _) (by linarith)
      · exact h2.trans (le_trans (by linarith [(abs_lt.mp ht1).2]) (le_max_right (0 : ℝ) (Z + 1)))
    · constructor
      · exact le_trans (min_le_right _ _) (by linarith [(abs_lt.mp ht1).1])
      · exact h2.trans (le_trans (by linarith) (le_max_right (0 : ℝ) (Z + 1)))
  have h2_bound :
      |t⁻¹ * (∫ z₁ in Z..(Z + t), g (Z + t) z₁) - cumulatedCorrelation corr Z| ≤ 2 * (ε / 3) := by
    have hconst : cumulatedCorrelation corr Z =
        t⁻¹ * ∫ z₁ in Z..(Z + t), cumulatedCorrelation corr Z := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
        ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    rw [hconst, ← mul_sub,
      ← intervalIntegral.integral_sub ((hg_cont (Z + t)).intervalIntegrable Z (Z + t))
        (continuous_const.intervalIntegrable _ _)]
    rw [abs_mul, abs_inv]
    have h_integrand : ∀ z₁ ∈ [[Z, Z + t]],
        |g (Z + t) z₁ - cumulatedCorrelation corr Z| ≤ 2 * (ε / 3) := by
      intro z₁ hz₁
      have hdecomp : g (Z + t) z₁ - cumulatedCorrelation corr Z =
          (cumulatedCorrelation corr z₁ - cumulatedCorrelation corr Z) +
            ∫ z₂ in z₁..(Z + t), corr z₁ z₂ := by
        simp only [g, cumulatedCorrelation]
        have ha := (continuous_slice_corr hcorr z₁).intervalIntegrable (μ := volume) 0 z₁
        have hb := (continuous_slice_corr hcorr z₁).intervalIntegrable (μ := volume) z₁ (Z + t)
        rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
        ring
      have hz₁_dist : dist z₁ Z < δ₂ := by
        rw [Real.dist_eq]
        rw [mem_uIcc] at hz₁
        rcases hz₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have : |z₁ - Z| ≤ |t| := by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          exact lt_of_le_of_lt this htδ₂
        · have : |z₁ - Z| ≤ |t| := by
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          exact lt_of_le_of_lt this htδ₂
      have hp1 : |cumulatedCorrelation corr z₁ - cumulatedCorrelation corr Z| < ε / 3 := by
        simpa [Real.dist_eq] using hδ₂_spec hz₁_dist
      have hp2 : |∫ z₂ in z₁..(Z + t), corr z₁ z₂| ≤ M * |(Z + t) - z₁| := by
        have hle : ‖∫ z₂ in z₁..(Z + t), corr z₁ z₂‖ ≤ M * |(Z + t) - z₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun z₂ hz₂ ↦ by
            have hz₂K₂ : z₂ ∈ K₂ := by
              have hz₂u := uIoc_subset_uIcc hz₂
              rw [mem_uIcc] at hz₁ hz₂u
              simp only [K₂, mem_uIcc]
              left
              rcases hz₁ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
                rcases hz₂u with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
                constructor <;> linarith [(abs_lt.mp ht1).1, (abs_lt.mp ht1).2]
            rw [Real.norm_eq_abs]
            exact hM z₁ (hZtK₁ hz₁) z₂ hz₂K₂
        rwa [Real.norm_eq_abs] at hle
      have hp2_small : M * |(Z + t) - z₁| < ε / 3 := by
        have hlen : |(Z + t) - z₁| ≤ |t| := by
          rw [mem_uIcc] at hz₁
          rcases hz₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have h1 : M * |(Z + t) - z₁| ≤ (M + 1) * |t| := by
          nlinarith [abs_nonneg ((Z + t) - z₁), abs_nonneg t]
        have h2 : (M + 1) * |t| < ε / 3 := by
          rw [lt_div_iff₀ (by positivity)] at htM
          linarith
        exact lt_of_le_of_lt h1 h2
      rw [hdecomp]
      linarith [abs_add_le (cumulatedCorrelation corr z₁ - cumulatedCorrelation corr Z)
        (∫ z₂ in z₁..(Z + t), corr z₁ z₂)]
    have hint_le : ‖∫ z₁ in Z..(Z + t), (g (Z + t) z₁ - cumulatedCorrelation corr Z)‖ ≤
        (2 * (ε / 3)) * |(Z + t) - Z| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z₁ hz₁ ↦ by
        rw [Real.norm_eq_abs]
        exact h_integrand z₁ (uIoc_subset_uIcc hz₁)
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hint_le
    calc
      |t|⁻¹ * |∫ z₁ in Z..(Z + t), (g (Z + t) z₁ - cumulatedCorrelation corr Z)| ≤
          |t|⁻¹ * ((2 * (ε / 3)) * |t|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (abs_nonneg t))
      _ = 2 * (ε / 3) := by
        rw [mul_comm (2 * (ε / 3)) |t|, ← mul_assoc,
          inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_mul]
  rw [Real.dist_eq, hsplit, smul_eq_mul, mul_add]
  have hrew : t⁻¹ * (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂) +
      t⁻¹ * (∫ z₁ in Z..(Z + t), g (Z + t) z₁) - 2 * cumulatedCorrelation corr Z =
      (t⁻¹ * (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂) - cumulatedCorrelation corr Z) +
        (t⁻¹ * (∫ z₁ in Z..(Z + t), g (Z + t) z₁) - cumulatedCorrelation corr Z) := by ring
  rw [hrew]
  linarith [abs_add_le
    (t⁻¹ * (∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in Z..(Z + t), corr z₁ z₂) - cumulatedCorrelation corr Z)
    (t⁻¹ * (∫ z₁ in Z..(Z + t), g (Z + t) z₁) - cumulatedCorrelation corr Z)]

/-- Simplex symmetry identity (`Lemma 3.4`): for any jointly continuous symmetric covariance
kernel `corr`, the double integral over `[0, Z]^2` is twice the ordered simplex integral
`∫ z₁ in 0..Z, ∫ z₂ in 0..z₁, corr z₁ z₂`. -/
theorem doubleCorrelationIntegral_eq_two_mul_simplex {corr : ℝ → ℝ → ℝ}
    (hcorr : Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2))
    (hsymm : ∀ x y : ℝ, corr x y = corr y x) (Z : ℝ) :
    doubleCorrelationIntegral corr Z =
      2 * ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, corr z₁ z₂ := by
  let lhs : ℝ → ℝ := doubleCorrelationIntegral corr
  let rhs : ℝ → ℝ := fun z ↦ 2 * ∫ z₁ in (0 : ℝ)..z, cumulatedCorrelation corr z₁
  have hlhs : ∀ z : ℝ, HasDerivAt lhs (2 * cumulatedCorrelation corr z) z :=
    hasDerivAt_doubleCorrelationIntegral hcorr hsymm
  have hrhs : ∀ z : ℝ, HasDerivAt rhs (2 * cumulatedCorrelation corr z) z := by
    intro z
    have hftc : HasDerivAt (fun w ↦ ∫ z₁ in (0 : ℝ)..w, cumulatedCorrelation corr z₁)
        (cumulatedCorrelation corr z) z :=
      (continuous_cumulatedCorrelation hcorr).integral_hasStrictDerivAt 0 z |>.hasDerivAt
    exact hftc.const_mul 2
  have hdiff : ∀ z : ℝ, HasDerivAt (fun w ↦ lhs w - rhs w) 0 z := by
    intro z
    have hsub := (hlhs z).sub (hrhs z)
    rwa [sub_self] at hsub
  have hconst : lhs Z - rhs Z = lhs 0 - rhs 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hdiff z).differentiableAt) (fun z ↦ (hdiff z).deriv) Z 0
  have h0 : lhs 0 - rhs 0 = 0 := by simp [lhs, rhs]
  rw [h0, sub_eq_zero] at hconst
  exact hconst

end Papers.arxiv_2301_12752
