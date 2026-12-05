module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin F. Maier, "Maximum-likelihood fits
   of piece-wise Pareto distributions with finite and non-zero core", arXiv:2309.09589 (v1),
   https://arxiv.org/abs/2309.09589. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Pareto

/-!
# Piece-wise Pareto Distributions and General Maximum-Likelihood Setup

Defines the general two-regime piece-wise Pareto probability density function, measure,
cumulative distribution function, moment reduction formulas, sample-threshold partition
$(\Lambda, S)$, and log-likelihood function from Section 2 (`Methods`, Eqs. (1)–(4)) of
Benjamin F. Maier, *Maximum-likelihood fits of piece-wise Pareto distributions with finite and
non-zero core* (`arXiv:2309.09589v1`).

## Main declarations

* `Papers.arxiv_2309_09589.normalizationConst`: normalization factor
  $C(\alpha, x_{\min}, \beta) = \bigl(\frac{x_{\min}}{\alpha - 1} + \int_0^{x_{\min}}
  \gamma(x, x_{\min}, \beta)\,dx\bigr)^{-1}$ (Eq. (2)).
* `Papers.arxiv_2309_09589.piecewiseParetoPDFReal` and `piecewiseParetoPDF`: real-valued and
  `ℝ≥0∞`-valued piece-wise Pareto probability density functions (Eq. (1)), linked to
  `ProbabilityTheory.paretoPDFReal` on $(x_{\min}, \infty)$.
* `Papers.arxiv_2309_09589.piecewiseParetoMeasure`: canonical `Measure ℝ` with density
  `piecewiseParetoPDF` and `IsProbabilityMeasure` proof.
* `Papers.arxiv_2309_09589.cdf_piecewiseParetoMeasure_of_neg`,
  `cdf_piecewiseParetoMeasure_of_mem_Icc`, and `cdf_piecewiseParetoMeasure_of_gt`: exact CDF
  evaluation across $(-\infty, 0)$, $[0, x_{\min}]$, and $(x_{\min}, \infty)$.
* `Papers.arxiv_2309_09589.integral_pow_piecewiseParetoMeasure`: general $k$-th moment formula
  for $\alpha > k + 1$.
* `Papers.arxiv_2309_09589.tailSet`, `coreSet`, `sampleMean`, `piecewiseParetoLikelihood`,
  `piecewiseParetoLogLikelihood`: observation threshold partition $(\Lambda, S)$ and general
  log-likelihood (Eqs. (3)–(4)).

## Source correspondence

* `main.tex` lines 124–164 (`Methods`, Eqs. (1)–(4)).

## Formalization Notes

None in Section 2 (`Methods`).
-/

public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory Real Set Filter

namespace Papers.arxiv_2309_09589

/-! ### Piece-wise Pareto density, normalization, and probability measure -/

/-- Normalization constant $C(\alpha, x_{\min}, \beta)$ for a piece-wise Pareto density with
core kernel $\gamma$, tail exponent $\alpha > 1$, and transition threshold $x_{\min} > 0$
(Eq. (2) of `arXiv:2309.09589v1`). -/
noncomputable def normalizationConst (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ) : ℝ :=
  (xm / (α - 1) + ∫ x in (0 : ℝ)..xm, γ x xm β)⁻¹

lemma normalizationConst_def (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ) :
    normalizationConst γ α xm β = (xm / (α - 1) + ∫ x in (0 : ℝ)..xm, γ x xm β)⁻¹ := by
  rw [normalizationConst]

/-- Real-valued piece-wise Pareto probability density function $p(x)$ on $[0, \infty)$, equal to
$C \gamma(x, x_{\min}, \beta)$ on $[0, x_{\min}]$, $C (x_{\min}/x)^\alpha$ on $(x_{\min}, \infty)$,
and $0$ for $x < 0$ (Eq. (1) of `arXiv:2309.09589v1`). -/
noncomputable def piecewiseParetoPDFReal (γ : ℝ → ℝ → ℝ → ℝ) (α xm β x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ xm then normalizationConst γ α xm β * γ x xm β
  else normalizationConst γ α xm β * (xm / x) ^ α

lemma piecewiseParetoPDFReal_def (γ : ℝ → ℝ → ℝ → ℝ) (α xm β x : ℝ) :
    piecewiseParetoPDFReal γ α xm β x =
      if x < 0 then 0
      else if x ≤ xm then normalizationConst γ α xm β * γ x xm β
      else normalizationConst γ α xm β * (xm / x) ^ α := by
  rw [piecewiseParetoPDFReal]

@[simp]
lemma piecewiseParetoPDFReal_of_neg {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ} (hx : x < 0) :
    piecewiseParetoPDFReal γ α xm β x = 0 := by
  simp [piecewiseParetoPDFReal, hx]

@[simp]
lemma piecewiseParetoPDFReal_of_mem_Icc {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ}
    (hx0 : 0 ≤ x) (hxm : x ≤ xm) :
    piecewiseParetoPDFReal γ α xm β x = normalizationConst γ α xm β * γ x xm β := by
  simp [piecewiseParetoPDFReal, not_lt.mpr hx0, hxm]

@[simp]
lemma piecewiseParetoPDFReal_of_gt {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ}
    (hxm : 0 < xm) (hx : xm < x) :
    piecewiseParetoPDFReal γ α xm β x = normalizationConst γ α xm β * (xm / x) ^ α := by
  have hx0 : ¬ x < 0 := not_lt.mpr (le_of_lt (lt_trans hxm hx))
  simp [piecewiseParetoPDFReal, hx0, not_le.mpr hx]

/-- On the tail $(x_{\min}, \infty)$, `piecewiseParetoPDFReal` is a constant multiple of
Mathlib's `ProbabilityTheory.paretoPDFReal xm (α - 1) x`. -/
lemma piecewiseParetoPDFReal_eq_paretoPDFReal_of_gt {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hx : xm < x) :
    piecewiseParetoPDFReal γ α xm β x =
      (normalizationConst γ α xm β * xm / (α - 1)) *
        ProbabilityTheory.paretoPDFReal xm (α - 1) x := by
  have hx0 : 0 < x := lt_trans hxm hx
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  rw [piecewiseParetoPDFReal_of_gt hxm hx, ProbabilityTheory.paretoPDFReal,
    ite_eq_left (le_of_lt hx)]
  have hpow1 : (xm / x) ^ α = xm ^ α * x ^ (-α) := by
    rw [div_rpow (le_of_lt hxm) (le_of_lt hx0), rpow_neg (le_of_lt hx0), div_eq_mul_inv]
  have hpow2 : xm ^ α = xm * xm ^ (α - 1) := by
    conv_lhs => rw [← sub_add_cancel α 1, rpow_add hxm, rpow_one, mul_comm]
  have hpow3 : -α = -((α - 1) + 1) := by ring
  rw [hpow1, hpow2, hpow3]
  field_simp [hα1]

/-- `ℝ≥0∞`-valued piece-wise Pareto density `ENNReal.ofReal (piecewiseParetoPDFReal γ α xm β x)`. -/
noncomputable def piecewiseParetoPDF (γ : ℝ → ℝ → ℝ → ℝ) (α xm β x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (piecewiseParetoPDFReal γ α xm β x)

lemma piecewiseParetoPDF_def (γ : ℝ → ℝ → ℝ → ℝ) (α xm β x : ℝ) :
    piecewiseParetoPDF γ α xm β x = ENNReal.ofReal (piecewiseParetoPDFReal γ α xm β x) := by
  rw [piecewiseParetoPDF]

/-- Canonical `Measure ℝ` associated with a piece-wise Pareto density. -/
noncomputable def piecewiseParetoMeasure (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ) : Measure ℝ :=
  volume.withDensity (piecewiseParetoPDF γ α xm β)

lemma piecewiseParetoMeasure_def (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ) :
    piecewiseParetoMeasure γ α xm β = volume.withDensity (piecewiseParetoPDF γ α xm β) := by
  rw [piecewiseParetoMeasure]

/-- Measurability of `piecewiseParetoPDFReal` when the core kernel `x ↦ γ x xm β` is measurable. -/
lemma measurable_piecewiseParetoPDFReal {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ}
    (hγ : Measurable (fun x ↦ γ x xm β)) :
    Measurable (piecewiseParetoPDFReal γ α xm β) := by
  unfold piecewiseParetoPDFReal
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iic (measurable_const.mul hγ) ?_
  exact measurable_const.mul ((measurable_const.div measurable_id).pow_const α)

/-- Nonnegativity of `piecewiseParetoPDFReal` when `C ≥ 0`, `γ ≥ 0` on `[0, xm]`, and `xm > 0`. -/
lemma piecewiseParetoPDFReal_nonneg {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ}
    (hxm : 0 < xm) (hC : 0 ≤ normalizationConst γ α xm β)
    (hγ : ∀ x ∈ Icc 0 xm, 0 ≤ γ x xm β) (x : ℝ) :
    0 ≤ piecewiseParetoPDFReal γ α xm β x := by
  unfold piecewiseParetoPDFReal
  split_ifs with hx0 hx1
  · exact le_rfl
  · exact mul_nonneg hC (hγ x ⟨not_lt.mp hx0, hx1⟩)
  · have hxpos : 0 < x := lt_trans hxm (not_le.mp hx1)
    exact mul_nonneg hC (rpow_nonneg (div_nonneg (le_of_lt hxm) (le_of_lt hxpos)) α)

private lemma tail_rpow_integrableOn_Ioi {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    IntegrableOn (fun x ↦ (xm / x) ^ α) (Ioi xm) := by
  have h1 : EqOn (fun x ↦ (xm / x) ^ α) (fun x ↦ xm ^ α * x ^ (-α)) (Ioi xm) := by
    intro x hx
    simp only [mem_Ioi] at hx
    dsimp only
    have hx0 : 0 < x := lt_trans hxm hx
    rw [div_rpow (le_of_lt hxm) (le_of_lt hx0), rpow_neg (le_of_lt hx0), div_eq_mul_inv]
  exact IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (a := -α) (by linarith) hxm).const_mul (xm ^ α))
    h1.symm measurableSet_Ioi

private lemma tail_rpow_integral_Ioi {α xm : ℝ} (hα : 1 < α) (hxm : 0 < xm) :
    ∫ x in Ioi xm, (xm / x) ^ α = xm / (α - 1) := by
  have h1 : EqOn (fun x ↦ (xm / x) ^ α) (fun x ↦ xm ^ α * x ^ (-α)) (Ioi xm) := by
    intro x hx
    simp only [mem_Ioi] at hx
    dsimp only
    have hx0 : 0 < x := lt_trans hxm hx
    rw [div_rpow (le_of_lt hxm) (le_of_lt hx0), rpow_neg (le_of_lt hx0), div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hxm]
  have h1α : 1 - α ≠ 0 := by linarith
  have hpow : xm ^ α * xm ^ (-α + 1) = xm := by
    rw [← rpow_add hxm]
    ring_nf
    exact rpow_one xm
  calc
    xm ^ α * (-xm ^ (-α + 1) / (-α + 1)) = -(xm ^ α * xm ^ (-α + 1)) / (-α + 1) := by ring
    _ = -xm / (-α + 1) := by rw [hpow]
    _ = xm / (α - 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hinv : (-α + 1)⁻¹ = -(α - 1)⁻¹ := by
          have hneg : -α + 1 = -(α - 1) := by ring
          rw [hneg, inv_neg]
        rw [hinv]
        ring

private lemma lintegral_piecewiseParetoPDF_Iio_zero {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ} :
    ∫⁻ x in Iio 0, piecewiseParetoPDF γ α xm β x = 0 := by
  rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iio]
  · simp
  · intro x hx
    simp only [mem_Iio] at hx
    simp [piecewiseParetoPDF, hx]

private lemma lintegral_piecewiseParetoPDF_Icc {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ}
    (hxm : 0 < xm) (hC : 0 ≤ normalizationConst γ α xm β)
    (hγ_int : IntervalIntegrable (fun x ↦ γ x xm β) volume 0 xm)
    (hγ_nonneg : ∀ x ∈ Icc 0 xm, 0 ≤ γ x xm β) :
    ∫⁻ x in Icc 0 xm, piecewiseParetoPDF γ α xm β x =
      ENNReal.ofReal (normalizationConst γ α xm β * ∫ x in (0 : ℝ)..xm, γ x xm β) := by
  have hcongr : EqOn (piecewiseParetoPDF γ α xm β)
      (fun x ↦ ENNReal.ofReal (normalizationConst γ α xm β * γ x xm β)) (Icc 0 xm) := by
    intro x hx
    simp [piecewiseParetoPDF, hx.1, hx.2]
  rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
  have hint_Ioc : IntegrableOn (fun x ↦ normalizationConst γ α xm β * γ x xm β) (Ioc 0 xm) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hxm)).mp
      (hγ_int.const_mul (normalizationConst γ α xm β))
  have hint_Icc : IntegrableOn (fun x ↦ normalizationConst γ α xm β * γ x xm β) (Icc 0 xm) :=
    hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Icc]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le (le_of_lt hxm)]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hC (hγ_nonneg x hx)

private lemma lintegral_piecewiseParetoPDF_Ioi {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hC : 0 ≤ normalizationConst γ α xm β) :
    ∫⁻ x in Ioi xm, piecewiseParetoPDF γ α xm β x =
      ENNReal.ofReal (normalizationConst γ α xm β * (xm / (α - 1))) := by
  have hcongr : EqOn (piecewiseParetoPDF γ α xm β)
      (fun x ↦ ENNReal.ofReal (normalizationConst γ α xm β * (xm / x) ^ α)) (Ioi xm) := by
    intro x hx
    simp only [mem_Ioi] at hx
    simp [piecewiseParetoPDF, hxm, hx]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint : IntegrableOn (fun x ↦ normalizationConst γ α xm β * (xm / x) ^ α) (Ioi xm) :=
    (tail_rpow_integrableOn_Ioi hα hxm).const_mul (normalizationConst γ α xm β)
  rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_const_mul,
    tail_rpow_integral_Ioi hα hxm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [mem_Ioi] at hx
  exact mul_nonneg hC (rpow_nonneg (div_nonneg (le_of_lt hxm) (le_of_lt (lt_trans hxm hx))) α)

/-- Total integral of `piecewiseParetoPDF` equals `1` whenever the normalization denominator
$x_{\min}/(\alpha - 1) + \int_0^{x_{\min}} \gamma(x, x_{\min}, \beta)\,dx$ is strictly positive. -/
theorem lintegral_piecewiseParetoPDF_eq_one {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm)
    (hγ_int : IntervalIntegrable (fun x ↦ γ x xm β) volume 0 xm)
    (hγ_nonneg : ∀ x ∈ Icc 0 xm, 0 ≤ γ x xm β)
    (hden : 0 < xm / (α - 1) + ∫ x in (0 : ℝ)..xm, γ x xm β) :
    ∫⁻ x, piecewiseParetoPDF γ α xm β x = 1 := by
  have hC : 0 ≤ normalizationConst γ α xm β := inv_nonneg.mpr (le_of_lt hden)
  have huniv : (univ : Set ℝ) = Iio 0 ∪ (Icc 0 xm ∪ Ioi xm) := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases hx0 : x < 0
    · exact Or.inl hx0
    · right
      by_cases hxm' : x ≤ xm
      · exact Or.inl ⟨not_lt.mp hx0, hxm'⟩
      · exact Or.inr (not_le.mp hxm')
  have hdisj1 : Disjoint (Iio (0 : ℝ)) (Icc 0 xm ∪ Ioi xm) := by
    rw [disjoint_left]
    intro x hx0 hx1
    simp only [mem_Iio, mem_union, mem_Icc, mem_Ioi] at hx0 hx1
    rcases hx1 with ⟨h0, _⟩ | hxm' <;> linarith
  have hdisj2 : Disjoint (Icc (0 : ℝ) xm) (Ioi xm) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc, mem_Ioi] at hx1 hx2
    linarith [hx1.2]
  rw [← setLIntegral_univ, huniv,
    MeasureTheory.lintegral_union (measurableSet_Icc.union measurableSet_Ioi) hdisj1,
    MeasureTheory.lintegral_union measurableSet_Ioi hdisj2,
    lintegral_piecewiseParetoPDF_Iio_zero,
    lintegral_piecewiseParetoPDF_Icc hxm hC hγ_int hγ_nonneg,
    lintegral_piecewiseParetoPDF_Ioi hα hxm hC, zero_add]
  have hnonneg1 : 0 ≤ normalizationConst γ α xm β * ∫ x in (0 : ℝ)..xm, γ x xm β := by
    refine mul_nonneg hC ?_
    rw [intervalIntegral.integral_of_le (le_of_lt hxm)]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ hγ_nonneg x ⟨le_of_lt hx.1, hx.2⟩
  have hnonneg2 : 0 ≤ normalizationConst γ α xm β * (xm / (α - 1)) :=
    mul_nonneg hC (div_nonneg (le_of_lt hxm) (sub_nonneg.mpr (le_of_lt hα)))
  rw [← ENNReal.ofReal_add hnonneg1 hnonneg2,
    ← mul_add (normalizationConst γ α xm β), add_comm, normalizationConst_def,
    inv_mul_cancel₀ (ne_of_gt hden), ENNReal.ofReal_one]

/-- `piecewiseParetoMeasure` is a probability measure under standard regularity conditions. -/
theorem isProbabilityMeasure_piecewiseParetoMeasure {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm)
    (hγ_int : IntervalIntegrable (fun x ↦ γ x xm β) volume 0 xm)
    (hγ_nonneg : ∀ x ∈ Icc 0 xm, 0 ≤ γ x xm β)
    (hden : 0 < xm / (α - 1) + ∫ x in (0 : ℝ)..xm, γ x xm β) :
    IsProbabilityMeasure (piecewiseParetoMeasure γ α xm β) where
  measure_univ := by
    rw [piecewiseParetoMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_piecewiseParetoPDF_eq_one hα hxm hγ_int hγ_nonneg hden

/-! ### Cumulative distribution function and moments -/

/-- For `x < 0`, the CDF of `piecewiseParetoMeasure` vanishes. -/
theorem cdf_piecewiseParetoMeasure_of_neg {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ}
    (hprob : IsProbabilityMeasure (piecewiseParetoMeasure γ α xm β)) (hx : x < 0) :
    ProbabilityTheory.cdf (piecewiseParetoMeasure γ α xm β) x = 0 := by
  rw [ProbabilityTheory.cdf_eq_real, piecewiseParetoMeasure_def, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  have hsub : Iic x ⊆ Iio 0 := fun y hy ↦ lt_of_le_of_lt hy hx
  have hle : ∫⁻ y in Iic x, piecewiseParetoPDF γ α xm β y ≤
      ∫⁻ y in Iio 0, piecewiseParetoPDF γ α xm β y :=
    MeasureTheory.lintegral_mono_set hsub
  rw [lintegral_piecewiseParetoPDF_Iio_zero, nonpos_iff_eq_zero] at hle
  simp [hle]

/-- For `0 ≤ x ≤ xm`, the CDF of `piecewiseParetoMeasure` equals
$C(\alpha, x_{\min}, \beta) \int_0^x \gamma(t, x_{\min}, \beta)\,dt$. -/
theorem cdf_piecewiseParetoMeasure_of_mem_Icc {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ}
    (hprob : IsProbabilityMeasure (piecewiseParetoMeasure γ α xm β))
    (hx0 : 0 ≤ x) (hxm : x ≤ xm) (hC : 0 ≤ normalizationConst γ α xm β)
    (hγ_int : IntervalIntegrable (fun t ↦ γ t xm β) volume 0 xm)
    (hγ_nonneg : ∀ t ∈ Icc 0 xm, 0 ≤ γ t xm β) :
    ProbabilityTheory.cdf (piecewiseParetoMeasure γ α xm β) x =
      normalizationConst γ α xm β * ∫ t in (0 : ℝ)..x, γ t xm β := by
  rw [ProbabilityTheory.cdf_eq_real, piecewiseParetoMeasure_def, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  have hsplit : Iic x = Iio 0 ∪ Icc 0 x := by
    ext t
    simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    constructor
    · intro htx
      by_cases ht0 : t < 0
      · exact Or.inl ht0
      · exact Or.inr ⟨not_lt.mp ht0, htx⟩
    · rintro (ht0 | ⟨_, htx⟩) <;> linarith
  have hdisj : Disjoint (Iio (0 : ℝ)) (Icc 0 x) := by
    rw [disjoint_left]
    intro t ht0 ht1
    simp only [mem_Iio, mem_Icc] at ht0 ht1
    linarith [ht1.1]
  rw [hsplit, MeasureTheory.lintegral_union measurableSet_Icc hdisj,
    lintegral_piecewiseParetoPDF_Iio_zero, zero_add]
  have hcongr : EqOn (piecewiseParetoPDF γ α xm β)
      (fun t ↦ ENNReal.ofReal (normalizationConst γ α xm β * γ t xm β)) (Icc 0 x) := by
    intro t ht
    simp [piecewiseParetoPDF, ht.1, le_trans ht.2 hxm]
  rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
  have hγ_int_x : IntervalIntegrable (fun t ↦ γ t xm β) volume 0 x :=
    hγ_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hx0, hxm⟩)))
  have hint_Ioc : IntegrableOn (fun t ↦ normalizationConst γ α xm β * γ t xm β) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0).mp
      (hγ_int_x.const_mul (normalizationConst γ α xm β))
  have hint_Icc : IntegrableOn (fun t ↦ normalizationConst γ α xm β * γ t xm β) (Icc 0 x) :=
    hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Icc, ENNReal.toReal_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le hx0]
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg hC (hγ_nonneg t ⟨ht.1, le_trans ht.2 hxm⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg hC (hγ_nonneg t ⟨ht.1, le_trans ht.2 hxm⟩)

/-- For `x > xm`, the CDF of `piecewiseParetoMeasure` equals
$1 - C(\alpha, x_{\min}, \beta) \frac{x_{\min}}{\alpha - 1} (x_{\min}/x)^{\alpha - 1}$. -/
theorem cdf_piecewiseParetoMeasure_of_gt {γ : ℝ → ℝ → ℝ → ℝ} {α xm β x : ℝ}
    (hprob : IsProbabilityMeasure (piecewiseParetoMeasure γ α xm β))
    (hα : 1 < α) (hxm : 0 < xm) (hx : xm < x) (hC : 0 ≤ normalizationConst γ α xm β) :
    ProbabilityTheory.cdf (piecewiseParetoMeasure γ α xm β) x =
      1 - normalizationConst γ α xm β * (xm / (α - 1)) * (xm / x) ^ (α - 1) := by
  have hx0 : 0 < x := lt_trans hxm hx
  have hcompl : ProbabilityTheory.cdf (piecewiseParetoMeasure γ α xm β) x =
      1 - (piecewiseParetoMeasure γ α xm β).real (Ioi x) := by
    rw [ProbabilityTheory.cdf_eq_real, ← compl_Ioi, MeasureTheory.measureReal_def,
      MeasureTheory.measureReal_def, MeasureTheory.prob_compl_eq_one_sub measurableSet_Ioi,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hcompl, piecewiseParetoMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Ioi]
  have hcongr : EqOn (piecewiseParetoPDF γ α xm β)
      (fun t ↦ ENNReal.ofReal (normalizationConst γ α xm β * (xm / t) ^ α)) (Ioi x) := by
    intro t ht
    simp only [mem_Ioi] at ht
    simp [piecewiseParetoPDF, hxm, lt_trans hx ht]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hscale : EqOn (fun t ↦ normalizationConst γ α xm β * (xm / t) ^ α)
      (fun t ↦ (normalizationConst γ α xm β * (xm / x) ^ α) * (x / t) ^ α) (Ioi x) := by
    intro t ht
    simp only [mem_Ioi] at ht
    dsimp only
    have ht0 : 0 < t := lt_trans hx0 ht
    have hdiv : xm / t = (xm / x) * (x / t) := by field_simp [ne_of_gt hx0, ne_of_gt ht0]
    rw [hdiv, mul_rpow (div_nonneg (le_of_lt hxm) (le_of_lt hx0))
      (div_nonneg (le_of_lt hx0) (le_of_lt ht0)), mul_assoc]
  have hint : IntegrableOn (fun t ↦ normalizationConst γ α xm β * (xm / t) ^ α) (Ioi x) :=
    IntegrableOn.congr_fun
      ((tail_rpow_integrableOn_Ioi hα hx0).const_mul
        (normalizationConst γ α xm β * (xm / x) ^ α))
      hscale.symm measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ENNReal.toReal_ofReal]
  · rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
      tail_rpow_integral_Ioi hα hx0]
    congr 1
    have hpow : (xm / x) ^ α = (xm / x) * (xm / x) ^ (α - 1) := by
      conv_lhs => rw [← sub_add_cancel α 1, rpow_add (div_pos hxm hx0), rpow_one, mul_comm]
    rw [hpow]
    field_simp [ne_of_gt hx0, sub_ne_zero.mpr (ne_of_gt hα)]
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [mem_Ioi] at ht
    exact mul_nonneg hC (rpow_nonneg (div_nonneg (le_of_lt hxm) (le_of_lt (lt_trans hx0 ht))) α)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [mem_Ioi] at ht
    exact mul_nonneg hC (rpow_nonneg (div_nonneg (le_of_lt hxm) (le_of_lt (lt_trans hx0 ht))) α)

/-- General $k$-th moment formula for `piecewiseParetoMeasure` when $\alpha > k + 1$. -/
theorem integral_pow_piecewiseParetoMeasure {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ} {k : ℕ}
    (hk : (k : ℝ) + 1 < α) (hxm : 0 < xm)
    (hC : 0 ≤ normalizationConst γ α xm β)
    (hγ_meas : Measurable (fun x ↦ γ x xm β))
    (hγ_nonneg : ∀ x ∈ Icc 0 xm, 0 ≤ γ x xm β)
    (hk_int : IntervalIntegrable (fun x ↦ x ^ k * γ x xm β) volume 0 xm) :
    Integrable (fun x ↦ x ^ k) (piecewiseParetoMeasure γ α xm β) ∧
      ∫ x, x ^ k ∂(piecewiseParetoMeasure γ α xm β) =
        normalizationConst γ α xm β *
          ((∫ x in (0 : ℝ)..xm, x ^ k * γ x xm β) + xm ^ (k + 1) / (α - k - 1)) := by
  have hα : 1 < α := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpdf_meas : Measurable (piecewiseParetoPDF γ α xm β) :=
    (measurable_piecewiseParetoPDFReal hγ_meas).ennreal_ofReal
  have hpdf_lt_top : ∀ᵐ x ∂volume, piecewiseParetoPDF γ α xm β x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [piecewiseParetoMeasure_def, integrable_withDensity_iff hpdf_meas hpdf_lt_top,
    integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top]
  have htoReal : (fun x ↦ (piecewiseParetoPDF γ α xm β x).toReal • x ^ k) =
      (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) := by
    ext x
    rw [smul_eq_mul, piecewiseParetoPDF_def,
      ENNReal.toReal_ofReal (piecewiseParetoPDFReal_nonneg hxm hC hγ_nonneg x)]
  rw [htoReal]
  have hint_Iio : IntegrableOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) (Iio 0) := by
    refine (integrableOn_zero (μ := volume) (s := Iio 0)).congr_fun ?_ measurableSet_Iio
    intro x hx
    simp only [mem_Iio] at hx
    simp [hx]
  have hint_Icc : IntegrableOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) (Icc 0 xm) := by
    have hcongr : EqOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k)
        (fun x ↦ normalizationConst γ α xm β * (x ^ k * γ x xm β)) (Icc 0 xm) := by
      intro x hx
      dsimp only
      rw [piecewiseParetoPDFReal_of_mem_Icc hx.1 hx.2]
      ring
    have hint_Ioc : IntegrableOn (fun x ↦ normalizationConst γ α xm β * (x ^ k * γ x xm β))
        (Ioc 0 xm) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hxm)).mp
        (hk_int.const_mul (normalizationConst γ α xm β))
    exact (hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm).congr_fun hcongr.symm measurableSet_Icc
  have htail_congr : EqOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k)
      (fun x ↦ (normalizationConst γ α xm β * xm ^ α) * x ^ ((k : ℝ) - α)) (Ioi xm) := by
    intro x hx
    simp only [mem_Ioi] at hx
    dsimp only
    have hx0 : 0 < x := lt_trans hxm hx
    rw [piecewiseParetoPDFReal_of_gt hxm hx,
      div_rpow (le_of_lt hxm) (le_of_lt hx0), ← rpow_natCast x k,
      mul_assoc, div_mul_eq_mul_div, mul_div_assoc, ← rpow_sub hx0]
    ring
  have hint_tail_base : IntegrableOn
      (fun x ↦ (normalizationConst γ α xm β * xm ^ α) * x ^ ((k : ℝ) - α)) (Ioi xm) :=
    (integrableOn_Ioi_rpow_of_lt (a := (k : ℝ) - α) (by linarith) hxm).const_mul
      (normalizationConst γ α xm β * xm ^ α)
  have hint_Ioi : IntegrableOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) (Ioi xm) :=
    IntegrableOn.congr_fun hint_tail_base htail_congr.symm measurableSet_Ioi
  have huniv : (univ : Set ℝ) = Iio 0 ∪ (Icc 0 xm ∪ Ioi xm) := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases hx0 : x < 0
    · exact Or.inl hx0
    · right
      by_cases hxm' : x ≤ xm
      · exact Or.inl ⟨not_lt.mp hx0, hxm'⟩
      · exact Or.inr (not_le.mp hxm')
  have hdisj1 : Disjoint (Iio (0 : ℝ)) (Icc 0 xm ∪ Ioi xm) := by
    rw [disjoint_left]
    intro x hx0 hx1
    simp only [mem_Iio, mem_union, mem_Icc, mem_Ioi] at hx0 hx1
    rcases hx1 with ⟨h0, _⟩ | hxm' <;> linarith
  have hdisj2 : Disjoint (Icc (0 : ℝ) xm) (Ioi xm) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc, mem_Ioi] at hx1 hx2
    linarith [hx1.2]
  have hint_all : Integrable (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) := by
    rw [← integrableOn_univ, huniv]
    exact hint_Iio.union (hint_Icc.union hint_Ioi)
  refine ⟨by
    have hcomm : (fun x ↦ x ^ k * (piecewiseParetoPDF γ α xm β x).toReal) =
        (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) := by
      ext x
      rw [piecewiseParetoPDF_def,
        ENNReal.toReal_ofReal (piecewiseParetoPDFReal_nonneg hxm hC hγ_nonneg x), mul_comm]
    rw [hcomm]
    exact hint_all, ?_⟩
  rw [← setIntegral_univ, huniv,
    setIntegral_union hdisj1 (measurableSet_Icc.union measurableSet_Ioi)
      hint_Iio (hint_Icc.union hint_Ioi),
    setIntegral_union hdisj2 measurableSet_Ioi hint_Icc hint_Ioi]
  have hint0 : ∫ x in Iio 0, piecewiseParetoPDFReal γ α xm β x * x ^ k = 0 := by
    have h0 : EqOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k) (fun _ ↦ 0) (Iio 0) := by
      intro x hx
      simp only [mem_Iio] at hx
      simp [hx]
    rw [setIntegral_congr_fun measurableSet_Iio h0, integral_zero]
  have hint1 : ∫ x in Icc 0 xm, piecewiseParetoPDFReal γ α xm β x * x ^ k =
      normalizationConst γ α xm β * ∫ x in (0 : ℝ)..xm, x ^ k * γ x xm β := by
    have h1 : EqOn (fun x ↦ piecewiseParetoPDFReal γ α xm β x * x ^ k)
        (fun x ↦ normalizationConst γ α xm β * (x ^ k * γ x xm β)) (Icc 0 xm) := by
      intro x hx
      dsimp only
      rw [piecewiseParetoPDFReal_of_mem_Icc hx.1 hx.2]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc h1, integral_Icc_eq_integral_Ioc,
      integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt hxm)]
  have hint2 : ∫ x in Ioi xm, piecewiseParetoPDFReal γ α xm β x * x ^ k =
      normalizationConst γ α xm β * (xm ^ (k + 1) / (α - k - 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi htail_congr, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hxm]
    have hden : α - (k : ℝ) - 1 ≠ 0 := by linarith
    have hden' : (k : ℝ) - α + 1 = -(α - (k : ℝ) - 1) := by ring
    have hpow : xm ^ α * xm ^ ((k : ℝ) - α + 1) = xm ^ (k + 1) := by
      rw [← rpow_add hxm, ← rpow_natCast xm (k + 1)]
      push_cast
      ring_nf
    calc
      (normalizationConst γ α xm β * xm ^ α) * (-xm ^ ((k : ℝ) - α + 1) / ((k : ℝ) - α + 1)) =
          normalizationConst γ α xm β * (-(xm ^ α * xm ^ ((k : ℝ) - α + 1)) /
            (-(α - (k : ℝ) - 1))) := by rw [hden']; ring
      _ = normalizationConst γ α xm β * (xm ^ (k + 1) / (α - k - 1)) := by
          rw [hpow, neg_div_neg_eq]
  rw [hint0, hint1, hint2, zero_add]
  ring

/-! ### Data partition $(\Lambda, S)$, sample averages, and general log-likelihood -/

section SampleMean

variable {ι : Type*}

/-- Empirical mean $\langle f(x) \rangle_X = \frac{1}{|X|} \sum_{i \in X} f(x_i)$ over a finite
index set $X$ (Section 2.1 of `arXiv:2309.09589v1`). -/
noncomputable def sampleMean (X : Finset ι) (f : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ X, f (x i)) / (X.card : ℝ)

lemma sampleMean_def (X : Finset ι) (f : ℝ → ℝ) (x : ι → ℝ) :
    sampleMean X f x = (∑ i ∈ X, f (x i)) / (X.card : ℝ) := by
  rw [sampleMean]

lemma card_mul_sampleMean {X : Finset ι} (hX : X.Nonempty) (f : ℝ → ℝ) (x : ι → ℝ) :
    (X.card : ℝ) * sampleMean X f x = ∑ i ∈ X, f (x i) := by
  have hcard : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hX)
  rw [sampleMean_def, mul_div_cancel₀ _ hcard]

end SampleMean

section SampleLikelihood

variable {ι : Type*} [Fintype ι]

/-- Tail observation index set $\Lambda = \{i \in \Omega : x_i > x_{\min}\}$
(Section 2.1 of `arXiv:2309.09589v1`). -/
noncomputable def tailSet (x : ι → ℝ) (xm : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ xm < x i)

@[simp]
theorem mem_tailSet {x : ι → ℝ} {xm : ℝ} {i : ι} : i ∈ tailSet x xm ↔ xm < x i := by
  classical
  simp [tailSet]

/-- Core observation index set $S = \{i \in \Omega : x_i \le x_{\min}\}$
(Section 2.1 of `arXiv:2309.09589v1`). -/
noncomputable def coreSet (x : ι → ℝ) (xm : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ x i ≤ xm)

@[simp]
theorem mem_coreSet {x : ι → ℝ} {xm : ℝ} {i : ι} : i ∈ coreSet x xm ↔ x i ≤ xm := by
  classical
  simp [coreSet]

/-- Total sample count satisfies $n_S + n_\Lambda = |\Omega|$. -/
theorem card_coreSet_add_card_tailSet (x : ι → ℝ) (xm : ℝ) :
    (coreSet x xm).card + (tailSet x xm).card = Fintype.card ι := by
  classical
  have hnot : (Finset.univ.filter fun i ↦ ¬ x i ≤ xm) = tailSet x xm := by
    ext i
    simp [tailSet]
  rw [coreSet, ← hnot, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not (fun i ↦ x i ≤ xm)

/-- On any interval $[y_j, y_{j+1})$ between consecutive unique observations, the tail index
set $\Lambda$ is constant. -/
theorem tailSet_eq_of_mem_Ico {x : ι → ℝ} {a b xm : ℝ}
    (hcover : ∀ i, x i ≤ a ∨ b ≤ x i) (ha : a ≤ xm) (hb : xm < b) :
    tailSet x xm = tailSet x a := by
  classical
  ext i
  simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hxi
    exact lt_of_le_of_lt ha hxi
  · intro hxi
    rcases hcover i with hle | hge
    · linarith
    · exact lt_of_lt_of_le hb hge

/-- On any interval $[y_j, y_{j+1})$ between consecutive unique observations, the core index
set $S$ is constant. -/
theorem coreSet_eq_of_mem_Ico {x : ι → ℝ} {a b xm : ℝ}
    (hcover : ∀ i, x i ≤ a ∨ b ≤ x i) (ha : a ≤ xm) (hb : xm < b) :
    coreSet x xm = coreSet x a := by
  classical
  ext i
  simp only [coreSet, Finset.mem_filter, Finset.mem_univ, true_and, ← not_lt]
  have htail : xm < x i ↔ a < x i := by
    simpa [tailSet] using Finset.ext_iff.mp (tailSet_eq_of_mem_Ico hcover ha hb) i
  rw [htail]

/-- Identity $\langle \ln(x / x_{\min}) \rangle_\Lambda = \langle \ln x \rangle_\Lambda -
\ln x_{\min}$ for $x_{\min} > 0$ and $\Lambda \ne \emptyset$ (Section 2.1). -/
theorem sampleMean_log_div_eq_sub_log {x : ι → ℝ} {xm : ℝ}
    (hΛ : (tailSet x xm).Nonempty) (hxm : 0 < xm) :
    sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x =
      sampleMean (tailSet x xm) Real.log x - Real.log xm := by
  classical
  have hcard : ((tailSet x xm).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hΛ)
  rw [sampleMean_def, sampleMean_def, div_sub' hcard, div_left_inj₀ hcard]
  have hsum : ∑ i ∈ tailSet x xm, Real.log (x i / xm) =
      ∑ i ∈ tailSet x xm, (Real.log (x i) - Real.log xm) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : xm < x i := (Finset.mem_filter.mp hi).2
    exact Real.log_div (ne_of_gt (lt_trans hxm hxi)) (ne_of_gt hxm)
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Strict positivity $\langle \ln(x / x_{\min}) \rangle_\Lambda > 0$ for $x_{\min} > 0$ and
$\Lambda \ne \emptyset$ (Section 2.1). -/
theorem sampleMean_log_div_pos {x : ι → ℝ} {xm : ℝ}
    (hΛ : (tailSet x xm).Nonempty) (hxm : 0 < xm) :
    0 < sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x := by
  classical
  rw [sampleMean_def]
  refine div_pos ?_ (Nat.cast_pos.mpr hΛ.card_pos)
  refine Finset.sum_pos (fun i hi ↦ ?_) hΛ
  have hxi : xm < x i := (Finset.mem_filter.mp hi).2
  exact Real.log_pos ((one_lt_div hxm).mpr hxi)

/-- Likelihood $\mathcal{L}(\Omega \mid \alpha, x_{\min}, \beta) = C^n \prod_{i \in \Lambda}
(x_{\min}/x_i)^\alpha \prod_{i \in S} \gamma(x_i, x_{\min}, \beta)$ (Eq. (3)). -/
noncomputable def piecewiseParetoLikelihood (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ)
    (x : ι → ℝ) : ℝ :=
  normalizationConst γ α xm β ^ Fintype.card ι *
    (∏ i ∈ tailSet x xm, (xm / x i) ^ α) *
    (∏ i ∈ coreSet x xm, γ (x i) xm β)

lemma piecewiseParetoLikelihood_def (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ) (x : ι → ℝ) :
    piecewiseParetoLikelihood γ α xm β x =
      normalizationConst γ α xm β ^ Fintype.card ι *
        (∏ i ∈ tailSet x xm, (xm / x i) ^ α) *
        (∏ i ∈ coreSet x xm, γ (x i) xm β) := by
  rw [piecewiseParetoLikelihood]

/-- General log-likelihood $\ln \mathcal{L}$ written directly in terms of $n$, $n_\Lambda$, $n_S$,
and empirical averages $\langle \cdot \rangle_\Lambda$, $\langle \cdot \rangle_S$
(Eq. (4)). -/
noncomputable def piecewiseParetoLogLikelihood (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ)
    (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.log (normalizationConst γ α xm β) -
    α * ((tailSet x xm).card : ℝ) *
      sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
    ((coreSet x xm).card : ℝ) *
      sampleMean (coreSet x xm) (fun t ↦ Real.log (γ t xm β)) x

lemma piecewiseParetoLogLikelihood_def (γ : ℝ → ℝ → ℝ → ℝ) (α xm β : ℝ) (x : ι → ℝ) :
    piecewiseParetoLogLikelihood γ α xm β x =
      (Fintype.card ι : ℝ) * Real.log (normalizationConst γ α xm β) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x +
        ((coreSet x xm).card : ℝ) *
          sampleMean (coreSet x xm) (fun t ↦ Real.log (γ t xm β)) x := by
  rw [piecewiseParetoLogLikelihood]

/-- Equivalence `Real.log (piecewiseParetoLikelihood γ α xm β x) =
piecewiseParetoLogLikelihood γ α xm β x` under positivity of $C$, tail observations, and core
kernel evaluations (Eq. (4) of `arXiv:2309.09589v1`). -/
theorem log_piecewiseParetoLikelihood_eq {γ : ℝ → ℝ → ℝ → ℝ} {α xm β : ℝ} {x : ι → ℝ}
    (hxm : 0 < xm)
    (hC : 0 < normalizationConst γ α xm β)
    (hΛ : (tailSet x xm).Nonempty)
    (hS : (coreSet x xm).Nonempty)
    (hγ_pos : ∀ i ∈ coreSet x xm, 0 < γ (x i) xm β) :
    Real.log (piecewiseParetoLikelihood γ α xm β x) =
      piecewiseParetoLogLikelihood γ α xm β x := by
  classical
  have hprod1 : 0 < ∏ i ∈ tailSet x xm, (xm / x i) ^ α := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hxi : xm < x i := (Finset.mem_filter.mp hi).2
    exact rpow_pos_of_pos (div_pos hxm (lt_trans hxm hxi)) α
  have hprod2 : 0 < ∏ i ∈ coreSet x xm, γ (x i) xm β :=
    Finset.prod_pos hγ_pos
  rw [piecewiseParetoLikelihood_def,
    Real.log_mul (ne_of_gt (mul_pos (pow_pos hC _) hprod1)) (ne_of_gt hprod2),
    Real.log_mul (ne_of_gt (pow_pos hC _)) (ne_of_gt hprod1),
    Real.log_pow,
    Real.log_prod (fun i hi ↦ by
      have hxi : xm < x i := (Finset.mem_filter.mp hi).2
      exact ne_of_gt (rpow_pos_of_pos (div_pos hxm (lt_trans hxm hxi)) α)),
    Real.log_prod (fun i hi ↦ ne_of_gt (hγ_pos i hi)),
    piecewiseParetoLogLikelihood_def,
    mul_assoc α, card_mul_sampleMean hΛ, card_mul_sampleMean hS]
  have htail_sum : ∑ i ∈ tailSet x xm, Real.log ((xm / x i) ^ α) =
      -(α * ∑ i ∈ tailSet x xm, Real.log (x i / xm)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : xm < x i := (Finset.mem_filter.mp hi).2
    have hxi0 : 0 < x i := lt_trans hxm hxi
    rw [Real.log_rpow (div_pos hxm hxi0), Real.log_div (ne_of_gt hxm) (ne_of_gt hxi0),
      Real.log_div (ne_of_gt hxi0) (ne_of_gt hxm)]
    ring
  rw [htail_sum]
  ring

end SampleLikelihood

end Papers.arxiv_2309_09589
