module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anass Nassabein, Therrar Kadri, Seifideen
   Kadry, Khaled Smaili, "The Exponentiated Hypoexponential Disribution", arXiv:2308.01209 (v1),
   https://arxiv.org/abs/2308.01209. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01209/README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2308_01209.MaxExpExp

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf.Density

/-!
# Exponentiated Hypoexponential Distribution

This module formalizes Section 4 of Anass Nassabein, Therrar Kadri, Seifideen Kadry, and Khaled
Smaili, *"The Exponentiated Hypoexponential Disribution"* (`arXiv:2308.01209v1`):

1. **Exponentiated Hypoexponential Distribution `EHypoexp(α, k)` (Section 4 intro)**:
   - Construction of `ehypoMeasure α k` as `exponentiatedMeasure (hypoexponentialMeasure α) k`
     with probability normalization (`isProbabilityMeasure_ehypoMeasure`,
     `isProbabilityMeasure_ehypoMeasure_iff`), cumulative distribution identities
     (`cdf_ehypoMeasure_eq`, `cdf_ehypoMeasure_of_nonpos`, `cdf_ehypoMeasure_of_nonneg`,
     `cdf_ehypoMeasure_pos_iff`, `cdf_ehypoMeasure_lt_one`), unit-exponent reduction
     `ehypoMeasure_one`, and i.i.d. finite-maximum realization
     `ehypoMeasure_natCast_eq_map_sup'`.
   - Real and extended probability densities `ehypoPDFReal` and `ehypoPDF` (`ehypoPDFReal_of_pos`,
     `ehypoPDFReal_of_nonpos`, `ehypoPDFReal_nonneg`, `measurable_ehypoPDFReal`,
     `measurable_ehypoPDF`), Lebesgue density representation `ehypoMeasure_eq_withDensity`,
     integrability `integrable_ehypoPDFReal`, unit-mass normalization
     `integral_ehypoPDFReal_eq_one`, `HasPDF` / `pdf` identifications
     (`hasPDF_of_hasLaw_ehypoMeasure`, `pdf_eq_ehypoPDF_of_hasLaw_ehypoMeasure`), and hazard rate
     `ehypoHazard`.
2. **Simplex Index Set and Multinomial-Partial-Fraction Coefficients**:
   - The multi-index simplex `simplexIndices k = Finset.univ.piAntidiag k`
     (`mem_simplexIndices_iff`, `ne_zero_of_mem_simplexIndices`) and coefficients
     `ehypoCoeff α g = (Nat.multinomial Finset.univ g : ℝ) * ∏ j, hypoexpCoeff α j ^ g j`.
3. **Closed-Form `MEE` Decompositions for Positive Integer Exponent `k` (Section 4 main results)**:
   - Unit sum of the coefficients `sum_ehypoCoeff_eq_one` (Proposition 2, and its duplicate
     Proposition 1 nested inside Theorem 3).
   - Decomposition of the `EHypoexp(α, k)` CDF into a linear combination of `meeNatMeasure α g`
     CDFs (`cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure`, `cdf_ehypoMeasure_nat_of_nonneg`;
     Theorem 2).
   - Decomposition of the `EHypoexp(α, k)` PDF into a linear combination of `meePDFReal` densities
     (`ehypoPDFReal_nat_eq_sum_meePDFReal`; Theorem 3), proved by differentiating Theorem 2 on
     `(0, ∞)` via `hasDerivAt_cdf_meeNatMeasure` and `HasDerivAt.unique`.
   - Reliability and hazard rate decompositions (`survivalFun_ehypoMeasure_nat_eq_sum`,
     `ehypoHazard_nat_eq_div_sum`; Theorem 4).
4. **Three-Stage Application (Subsection 4.1, Example 4.1)**:
   - Concrete evaluation for `exampleAlpha = ![5, 4, 3]` and `k = 3`: positivity, injectivity,
     partial-fraction weights `hypoexpCoeff_exampleAlpha` (`6`, `-15`, `10`), simplex cardinality
     `card_simplexIndices_fin3_three` (`10`), and closed-form polynomial-exponential expressions
     for the PDF (`ehypoPDFReal_exampleAlpha`), CDF (`cdf_ehypoMeasure_exampleAlpha`), reliability
     (`survivalFun_ehypoMeasure_exampleAlpha`), and hazard rate (`ehypoHazard_exampleAlpha`).

## Main declarations

* `Papers.arxiv_2308_01209.ehypoMeasure`, `Papers.arxiv_2308_01209.ehypoMeasure_def`,
  `Papers.arxiv_2308_01209.isProbabilityMeasure_ehypoMeasure`,
  `Papers.arxiv_2308_01209.isProbabilityMeasure_ehypoMeasure_iff`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_eq`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_of_nonpos`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_of_nonneg`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_pos_iff`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_lt_one`,
  `Papers.arxiv_2308_01209.ehypoMeasure_one`,
  `Papers.arxiv_2308_01209.ehypoMeasure_natCast_eq_map_sup'`.
* `Papers.arxiv_2308_01209.ehypoPDFReal`, `Papers.arxiv_2308_01209.ehypoPDF`,
  `Papers.arxiv_2308_01209.ehypoPDFReal_def`, `Papers.arxiv_2308_01209.ehypoPDF_def`,
  `Papers.arxiv_2308_01209.ehypoPDF_eq_ofReal`,
  `Papers.arxiv_2308_01209.ehypoPDFReal_of_pos`,
  `Papers.arxiv_2308_01209.ehypoPDFReal_of_nonpos`,
  `Papers.arxiv_2308_01209.ehypoPDFReal_nonneg`,
  `Papers.arxiv_2308_01209.measurable_ehypoPDFReal`,
  `Papers.arxiv_2308_01209.measurable_ehypoPDF`,
  `Papers.arxiv_2308_01209.ehypoMeasure_eq_withDensity`,
  `Papers.arxiv_2308_01209.integrable_ehypoPDFReal`,
  `Papers.arxiv_2308_01209.integral_ehypoPDFReal_eq_one`,
  `Papers.arxiv_2308_01209.hasPDF_of_hasLaw_ehypoMeasure`,
  `Papers.arxiv_2308_01209.pdf_eq_ehypoPDF_of_hasLaw_ehypoMeasure`,
  `Papers.arxiv_2308_01209.ehypoHazard`, `Papers.arxiv_2308_01209.ehypoHazard_def`,
  `Papers.arxiv_2308_01209.ehypoHazard_apply`.
* `Papers.arxiv_2308_01209.simplexIndices`, `Papers.arxiv_2308_01209.simplexIndices_def`,
  `Papers.arxiv_2308_01209.mem_simplexIndices_iff`,
  `Papers.arxiv_2308_01209.ne_zero_of_mem_simplexIndices`,
  `Papers.arxiv_2308_01209.ehypoCoeff`, `Papers.arxiv_2308_01209.ehypoCoeff_def`,
  `Papers.arxiv_2308_01209.ehypoCoeff_apply`.
* `Papers.arxiv_2308_01209.sum_ehypoCoeff_eq_one`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_nat_of_nonneg`,
  `Papers.arxiv_2308_01209.ehypoPDFReal_nat_eq_sum_meePDFReal`,
  `Papers.arxiv_2308_01209.survivalFun_ehypoMeasure_nat_eq_sum`,
  `Papers.arxiv_2308_01209.ehypoHazard_nat_eq_div_sum`.
* `Papers.arxiv_2308_01209.exampleAlpha`, `Papers.arxiv_2308_01209.exampleAlpha_def`,
  `Papers.arxiv_2308_01209.exampleAlpha_apply`, `Papers.arxiv_2308_01209.exampleAlpha_pos`,
  `Papers.arxiv_2308_01209.exampleAlpha_injective`,
  `Papers.arxiv_2308_01209.hypoexpCoeff_exampleAlpha`,
  `Papers.arxiv_2308_01209.card_simplexIndices_fin3_three`,
  `Papers.arxiv_2308_01209.ehypoPDFReal_exampleAlpha`,
  `Papers.arxiv_2308_01209.cdf_ehypoMeasure_exampleAlpha`,
  `Papers.arxiv_2308_01209.survivalFun_ehypoMeasure_exampleAlpha`,
  `Papers.arxiv_2308_01209.ehypoHazard_exampleAlpha`.

## Source correspondence

`EHYPO.tex` (`arXiv:2308.01209v1`):
* Section 4 (Exponentiated Hypoexponential Distribution, lines 334–358): `ehypoMeasure`,
  `ehypoMeasure_def`, `isProbabilityMeasure_ehypoMeasure`, `isProbabilityMeasure_ehypoMeasure_iff`,
  `cdf_ehypoMeasure_eq`, `cdf_ehypoMeasure_of_nonpos`, `cdf_ehypoMeasure_of_nonneg`,
  `cdf_ehypoMeasure_pos_iff`, `cdf_ehypoMeasure_lt_one`, `ehypoMeasure_one`,
  `ehypoMeasure_natCast_eq_map_sup'`, `ehypoPDFReal`, `ehypoPDF`, `ehypoMeasure_eq_withDensity`,
  `integrable_ehypoPDFReal`, `integral_ehypoPDFReal_eq_one`, `hasPDF_of_hasLaw_ehypoMeasure`,
  `pdf_eq_ehypoPDF_of_hasLaw_ehypoMeasure`, `ehypoHazard`.
* Theorem 2 (`\label{Thm CDF EHyp}`, Eq. (13), lines 359–392): `simplexIndices`, `ehypoCoeff`,
  `cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure`, `cdf_ehypoMeasure_nat_of_nonneg`.
* Theorem 3 (`\label{Thm PDF EHyp}`, Eq. (16), lines 397–423): `ehypoPDFReal_nat_eq_sum_meePDFReal`.
* Proposition 1 (lines 406–410, nested inside Theorem 3) and Proposition 2 (`\label{sum equal 1}`,
  lines 424–437): `sum_ehypoCoeff_eq_one`.
* Theorem 4 (`\label{Thm Rel EHyp}`, Eqs. (17)–(18), lines 438–481):
  `survivalFun_ehypoMeasure_nat_eq_sum`, `ehypoHazard_nat_eq_div_sum`.
* Subsection 4.1 (`\label{sec:exp-hypo-apps}`, Example 4.1, lines 483–572): `exampleAlpha`,
  `exampleAlpha_pos`, `exampleAlpha_injective`, `hypoexpCoeff_exampleAlpha`,
  `card_simplexIndices_fin3_three`, `ehypoPDFReal_exampleAlpha`, `cdf_ehypoMeasure_exampleAlpha`,
  `survivalFun_ehypoMeasure_exampleAlpha`, `ehypoHazard_exampleAlpha`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_01209

/-! ### 1. Exponentiated Hypoexponential Distribution `EHypoexp(α, k)` -/

section EHypoDistribution

/-- Exponentiated Hypoexponential distribution `EHypoexp(α, k)` on `ℝ`: the Lehmann-alternative
exponentiated measure `(hypoexponentialMeasure α) ^ k` with baseline hypoexponential rates `α`
and exponent `k`. -/
def ehypoMeasure {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) : Measure ℝ :=
  exponentiatedMeasure (hypoexponentialMeasure α) k

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoMeasure`. -/
theorem ehypoMeasure_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) :
    ehypoMeasure α k = exponentiatedMeasure (hypoexponentialMeasure α) k :=
  (rfl)

/-- For strictly positive rates `α` and positive exponent `k`, `ehypoMeasure α k` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_ehypoMeasure {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) :
    IsProbabilityMeasure (ehypoMeasure α k) := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  rw [ehypoMeasure_def]
  exact isProbabilityMeasure_exponentiatedMeasure (hypoexponentialMeasure α) hk

/-- `ehypoMeasure α k` is a probability measure if and only if all rates `α i` and the exponent
`k` are strictly positive. -/
@[simp]
theorem isProbabilityMeasure_ehypoMeasure_iff {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) :
    IsProbabilityMeasure (ehypoMeasure α k) ↔ (∀ i, 0 < α i) ∧ 0 < k := by
  rw [ehypoMeasure_def, isProbabilityMeasure_exponentiatedMeasure_iff]
  refine and_congr_left' ⟨fun hp ↦ ?_, isProbabilityMeasure_hypoexponentialMeasure⟩
  by_contra hα
  rw [hypoexponentialMeasure_eq_zero_of_invalid hα] at hp
  have huniv : (0 : Measure ℝ) Set.univ = 0 := by simp
  exact zero_ne_one (huniv.symm.trans hp.measure_univ)

/-- Cumulative distribution function `F_Y(t) = (F_{S_n}(t)) ^ k` of `ehypoMeasure α k` across all
of `ℝ`. -/
theorem cdf_ehypoMeasure_eq {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {k : ℝ} (hk : 0 < k) (t : ℝ) :
    cdf (ehypoMeasure α k) t = (cdf (hypoexponentialMeasure α) t) ^ k := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  rw [ehypoMeasure_def, cdf_exponentiatedMeasure_eq _ hk t]

/-- On `(-∞, 0]`, the cumulative distribution function of `ehypoMeasure α k` vanishes for any
nonempty family of positive rates and `0 < k`. -/
@[simp]
theorem cdf_ehypoMeasure_of_nonpos {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t ≤ 0) :
    cdf (ehypoMeasure α k) t = 0 := by
  rw [cdf_ehypoMeasure_eq hα hk t,
    TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos hα ht, Real.zero_rpow hk.ne']

/-- On `[0, ∞)`, for pairwise distinct positive rates, the cumulative distribution function of
`ehypoMeasure α k` equals `(1 - ∑ i, hypoexpCoeff α i * Real.exp (-(α i * t))) ^ k`. -/
theorem cdf_ehypoMeasure_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) {k : ℝ} (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t) :
    cdf (ehypoMeasure α k) t =
      (1 - ∑ i, hypoexpCoeff α i * Real.exp (-(α i * t))) ^ k := by
  rw [cdf_ehypoMeasure_eq hα hk t,
    TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hα hinj ht]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hypoexpCoeff_apply, mul_comm]

/-- For a nonempty family of positive rates and `0 < k`, `cdf (ehypoMeasure α k) t` is strictly
positive if and only if `0 < t`. -/
@[simp]
theorem cdf_ehypoMeasure_pos_iff {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    0 < cdf (ehypoMeasure α k) t ↔ 0 < t := by
  refine ⟨fun hpos ↦ not_le.mp fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [cdf_ehypoMeasure_of_nonpos hα hk ht] at hpos
    exact lt_irrefl 0 hpos
  · rw [cdf_ehypoMeasure_eq hα hk t]
    exact Real.rpow_pos_of_pos
      ((TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff hα).mpr ht) k

/-- For a nonempty family of positive rates and `0 < k`, `cdf (ehypoMeasure α k) t < 1` at every
finite point `t`. -/
theorem cdf_ehypoMeasure_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    cdf (ehypoMeasure α k) t < 1 := by
  rw [cdf_ehypoMeasure_eq hα hk t]
  exact Real.rpow_lt_one (cdf_nonneg (hypoexponentialMeasure α) t)
    (TauCeti.Probability.cdf_hypoexponentialMeasure_lt_one hα t) hk

/-- At unit exponent `k = 1`, `ehypoMeasure α 1` reduces to `hypoexponentialMeasure α`. -/
theorem ehypoMeasure_one {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    ehypoMeasure α 1 = hypoexponentialMeasure α := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  rw [ehypoMeasure_def, ProbabilityTheory.exponentiatedMeasure_one]

/-- The maximum of `Fintype.card κ` independent `hypoexponentialMeasure α` random variables has
law `ehypoMeasure α (Fintype.card κ)`. -/
theorem ehypoMeasure_natCast_eq_map_sup' {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {S : κ → Ω → ℝ} (hindep : iIndepFun S P)
    (hlaw : ∀ j, HasLaw (S j) (hypoexponentialMeasure α) P) :
    ehypoMeasure α (Fintype.card κ) =
      P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ S j ω) := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  rw [ehypoMeasure_def, ProbabilityTheory.exponentiatedMeasure_natCast_eq_map_sup' hindep hlaw]

/-- Real-valued probability density function of `EHypoexp(α, k)` on `ℝ`. -/
def ehypoPDFReal {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) : ℝ :=
  exponentiatedPDFReal (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α) k t

/-- Extended nonnegative probability density `ENNReal.ofReal ∘ ehypoPDFReal` of `EHypoexp(α, k)`.
-/
def ehypoPDF {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ehypoPDFReal α k t)

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoPDFReal`. -/
theorem ehypoPDFReal_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) :
    ehypoPDFReal α k t =
      exponentiatedPDFReal (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α) k t :=
  (rfl)

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoPDF`. -/
theorem ehypoPDF_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) :
    ehypoPDF α k t = ENNReal.ofReal (ehypoPDFReal α k t) :=
  (rfl)

/-- Coercion identity expressing `ehypoPDF` as `ENNReal.ofReal` of `ehypoPDFReal`. -/
theorem ehypoPDF_eq_ofReal {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) :
    ehypoPDF α k t = ENNReal.ofReal (ehypoPDFReal α k t) :=
  (rfl)

/-- Explicit formula `k * (F_{S_n}(t)) ^ (k - 1) * f_{S_n}(t)` for `ehypoPDFReal α k t` when
`0 < k` and `0 < t`. -/
@[simp, grind =]
theorem ehypoPDFReal_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    ehypoPDFReal α k t =
      k * (cdf (hypoexponentialMeasure α) t) ^ (k - 1) * hypoexponentialPDFReal α t := by
  have hcdf : 0 < cdf (hypoexponentialMeasure α) t :=
    (TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff hα).mpr ht
  rw [ehypoPDFReal_def, exponentiatedPDFReal_cdf_of_pos _ _ hk hcdf]

/-- `ehypoPDFReal` vanishes on `(-∞, 0]`. -/
@[simp]
theorem ehypoPDFReal_of_nonpos {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) {t : ℝ}
    (ht : t ≤ 0) :
    ehypoPDFReal α k t = 0 := by
  rcases le_or_gt k 0 with hk | hk
  · rw [ehypoPDFReal_def, ProbabilityTheory.exponentiatedPDFReal_of_nonpos_exp _ _ hk t]
  · rw [ehypoPDFReal_def,
      exponentiatedPDFReal_eq_mul_of_nonpos_imp_zero hk
        (fun _ ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α ht),
      TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α ht, mul_zero]

/-- `ehypoPDFReal` is nonnegative everywhere on `ℝ`. -/
theorem ehypoPDFReal_nonneg {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) :
    0 ≤ ehypoPDFReal α k t := by
  rw [ehypoPDFReal_def]
  exact ProbabilityTheory.exponentiatedPDFReal_nonneg
    (TauCeti.Probability.hypoexponentialPDFReal_nonneg α) k t

/-- Borel measurability of `ehypoPDFReal α k`. -/
@[fun_prop]
theorem measurable_ehypoPDFReal {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) :
    Measurable (ehypoPDFReal α k) := by
  have hdef : ehypoPDFReal α k =
      exponentiatedPDFReal (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α) k :=
    funext (ehypoPDFReal_def α k)
  rw [hdef]
  exact ProbabilityTheory.measurable_exponentiatedPDFReal
    (monotone_cdf (hypoexponentialMeasure α)).measurable
    (TauCeti.Probability.measurable_hypoexponentialPDFReal α) k

/-- Borel measurability of `ehypoPDF α k`. -/
@[fun_prop]
theorem measurable_ehypoPDF {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) :
    Measurable (ehypoPDF α k) :=
  (measurable_ehypoPDFReal α k).ennreal_ofReal

private lemma hasDerivAt_cdf_hypoexponentialMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α t) t := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  have hwith : hypoexponentialMeasure α =
      volume.withDensity fun s ↦ ENNReal.ofReal (hypoexponentialPDFReal α s) := by
    rw [TauCeti.Probability.hypoexponentialMeasure_eq_withDensity]
    congr 1
    exact funext (TauCeti.Probability.hypoexponentialPDF_eq_ofReal α)
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hwith
    (TauCeti.Probability.measurable_hypoexponentialPDFReal α).aemeasurable
    (ae_of_all _ (TauCeti.Probability.hypoexponentialPDFReal_nonneg α))
    ((TauCeti.Probability.continuousOn_hypoexponentialPDFReal α).continuousAt
      (Ioi_mem_nhds ht))

private lemma ehypo_density_triple {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) :
    ehypoMeasure α k = volume.withDensity (ehypoPDF α k) ∧
      Integrable (ehypoPDFReal α k) volume ∧
      ∫ t, ehypoPDFReal α k t = 1 := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  have hμ0 : hypoexponentialMeasure α (Set.Iic 0) = 0 := by
    have hae := TauCeti.Probability.ae_pos_hypoexponentialMeasure α
    rw [ae_iff] at hae
    simpa only [not_lt, ← Set.Iic_def] using hae
  have hcont : ContinuousOn (cdf (hypoexponentialMeasure α)) (Set.Ici 0) :=
    (TauCeti.Probability.continuous_cdf_hypoexponentialMeasure hα).continuousOn
  have hderiv : ∀ t > 0, HasDerivAt (cdf (hypoexponentialMeasure α))
      (hypoexponentialPDFReal α t) t :=
    fun t ht ↦ hasDerivAt_cdf_hypoexponentialMeasure hα ht
  have hmeas := TauCeti.Probability.measurable_hypoexponentialPDFReal α
  have hnn := TauCeti.Probability.hypoexponentialPDFReal_nonneg α
  have hdef : ehypoPDFReal α k =
      exponentiatedPDFReal (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α) k :=
    funext (ehypoPDFReal_def α k)
  refine ⟨?_, ?_, ?_⟩
  · have hbridge := ProbabilityTheory.exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi
      (hypoexponentialMeasure α) hk hμ0 hcont hderiv hmeas hnn
    rw [ehypoMeasure_def, hbridge]
    congr 1
    funext t
    rw [ehypoPDF_eq_ofReal, ProbabilityTheory.exponentiatedPDF_eq_ofReal, ehypoPDFReal_def]
  · rw [hdef]
    exact ProbabilityTheory.integrable_exponentiatedPDFReal
      (hypoexponentialMeasure α) hk hμ0 hcont hderiv hmeas hnn
  · rw [hdef]
    exact ProbabilityTheory.integral_exponentiatedPDFReal_eq_one
      (hypoexponentialMeasure α) hk hμ0 hcont hderiv hmeas hnn

/-- Lebesgue density presentation `ehypoMeasure α k = volume.withDensity (ehypoPDF α k)` for
positive rates and positive exponent. -/
theorem ehypoMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) :
    ehypoMeasure α k = volume.withDensity (ehypoPDF α k) :=
  (ehypo_density_triple hα hk).1

/-- `ehypoPDFReal α k` is Lebesgue integrable on `ℝ` for all `α : ι → ℝ` and `k : ℝ`. -/
theorem integrable_ehypoPDFReal {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) :
    Integrable (ehypoPDFReal α k) volume := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : ehypoPDFReal α k = fun _ ↦ 0 := by
      funext t
      rw [ehypoPDFReal_def, ProbabilityTheory.exponentiatedPDFReal_def]
      split_ifs with h
      · rw [TauCeti.Probability.hypoexponentialPDFReal_of_isEmpty α t, mul_zero]
      · rfl
    rw [hzero]
    exact integrable_zero ℝ ℝ volume
  · by_cases h : (∀ i, 0 < α i) ∧ 0 < k
    · exact (ehypo_density_triple h.1 h.2).2.1
    · have hzero : ehypoPDFReal α k = fun _ ↦ 0 := by
        funext t
        rcases le_or_gt k 0 with hk | hk
        · rw [ehypoPDFReal_def, ProbabilityTheory.exponentiatedPDFReal_of_nonpos_exp _ _ hk t]
        · have hα_not : ¬ ∀ i, 0 < α i := fun hα ↦ h ⟨hα, hk⟩
          rw [ehypoPDFReal_def,
            exponentiatedPDFReal_eq_mul_of_nonpos_imp_zero hk
              (fun _ ↦ TauCeti.Probability.hypoexponentialPDFReal_of_not_pos hα_not t),
            TauCeti.Probability.hypoexponentialPDFReal_of_not_pos hα_not t, mul_zero]
      rw [hzero]
      exact integrable_zero ℝ ℝ volume

/-- For a nonempty family of positive rates and `0 < k`, `ehypoPDFReal α k` integrates to `1` over
`ℝ`. -/
theorem integral_ehypoPDFReal_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) :
    ∫ t, ehypoPDFReal α k t = 1 :=
  (ehypo_density_triple hα hk).2.2

/-- Any random variable with law `ehypoMeasure α k` (`α > 0`, `k > 0`) admits a Lebesgue density.
-/
theorem hasPDF_of_hasLaw_ehypoMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {k : ℝ} (hk : 0 < k) (hX : HasLaw X (ehypoMeasure α k) P) :
    HasPDF X P volume := by
  rw [ehypoMeasure_eq_withDensity hα hk] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_ehypoPDF α k).aemeasurable hX

/-- The canonical Lebesgue density of a random variable with law `ehypoMeasure α k` agrees almost
everywhere with `ehypoPDF α k`. -/
theorem pdf_eq_ehypoPDF_of_hasLaw_ehypoMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {k : ℝ} (hk : 0 < k) (hX : HasLaw X (ehypoMeasure α k) P) :
    pdf X P volume =ᵐ[volume] ehypoPDF α k := by
  rw [ehypoMeasure_eq_withDensity hα hk] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_ehypoPDF α k).aemeasurable hX

/-- Hazard rate `h_Y(t) = f_Y(t) / (1 - F_Y(t))` of the Exponentiated Hypoexponential distribution
`EHypoexp(α, k)`. -/
def ehypoHazard {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) : ℝ :=
  exponentiatedHazard (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α) k t

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoHazard`. -/
theorem ehypoHazard_def {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ℝ) :
    ehypoHazard α k =
      fun t ↦ exponentiatedHazard (cdf (hypoexponentialMeasure α))
        (hypoexponentialPDFReal α) k t :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.ehypoHazard`. -/
@[simp, grind =]
theorem ehypoHazard_apply {ι : Type*} [Fintype ι] (α : ι → ℝ) (k t : ℝ) :
    ehypoHazard α k t =
      exponentiatedHazard (cdf (hypoexponentialMeasure α)) (hypoexponentialPDFReal α) k t :=
  (rfl)

/-- Expression of `ehypoHazard α k t` as `ehypoPDFReal α k t / survivalFun (ehypoMeasure α k) t`.
-/
theorem ehypoHazard_eq_div_survivalFun {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ehypoHazard α k t = ehypoPDFReal α k t / survivalFun (ehypoMeasure α k) t := by
  let _ : IsProbabilityMeasure (hypoexponentialMeasure α) :=
    isProbabilityMeasure_hypoexponentialMeasure hα
  rw [ehypoHazard_apply, ehypoMeasure_def, exponentiatedHazard_cdf_eq _ _ hk t,
    ehypoPDFReal_def]

end EHypoDistribution

/-! ### 2. Simplex Index Set and Multinomial-Partial-Fraction Coefficients -/

section SimplexAndCoeff

/-- Simplex index set `E_k = {g : ι → ℕ | ∑ j, g j = k}` of multi-indices summing to `k`. -/
def simplexIndices {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Finset.univ : Finset ι).piAntidiag k

/-- Definitional expansion of `Papers.arxiv_2308_01209.simplexIndices`. -/
theorem simplexIndices_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (simplexIndices k : Finset (ι → ℕ)) = (Finset.univ : Finset ι).piAntidiag k :=
  (rfl)

/-- Membership characterization of `Papers.arxiv_2308_01209.simplexIndices`:
`g ∈ simplexIndices k` if and only if `∑ j, g j = k`. -/
@[simp, grind =]
theorem mem_simplexIndices_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (g : ι → ℕ) :
    g ∈ simplexIndices k ↔ ∑ j, g j = k := by
  rw [simplexIndices_def, Finset.mem_piAntidiag]
  simp only [Finset.mem_univ, implies_true, and_true]

/-- Every multi-index `g ∈ simplexIndices k` with `0 < k` is nonzero. -/
theorem ne_zero_of_mem_simplexIndices {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) {g : ι → ℕ} (hg : g ∈ simplexIndices k) : g ≠ 0 := by
  intro h0
  rw [mem_simplexIndices_iff, h0] at hg
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hg
  omega

/-- Multinomial-partial-fraction coefficient
`B_g = multinomial univ g * ∏ j, hypoexpCoeff α j ^ g j` of the Exponentiated Hypoexponential
distribution. -/
def ehypoCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (g : ι → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ g : ℝ) * ∏ j, hypoexpCoeff α j ^ g j

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoCoeff`. -/
theorem ehypoCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (g : ι → ℕ) :
    ehypoCoeff α g = (Nat.multinomial Finset.univ g : ℝ) * ∏ j, hypoexpCoeff α j ^ g j :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.ehypoCoeff`. -/
@[simp, grind =]
theorem ehypoCoeff_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (g : ι → ℕ) :
    ehypoCoeff α g = (Nat.multinomial Finset.univ g : ℝ) * ∏ j, hypoexpCoeff α j ^ g j :=
  (rfl)

end SimplexAndCoeff

/-! ### 3. Closed-Form `MEE` Decompositions for Positive Integer Exponent `k` -/

section MainDecompositions

/-- For pairwise distinct nonzero rates over a nonempty finite index type, the `ehypoCoeff`
weights over `simplexIndices k` sum to `1`. -/
theorem sum_ehypoCoeff_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α) (k : ℕ) :
    ∑ g ∈ simplexIndices k, ehypoCoeff α g = 1 := by
  have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset ι)
    (fun j ↦ hypoexpCoeff α j) k
  rw [hypoexpCoeff_sum_eq_one hα hinj, one_pow] at hmult
  rw [simplexIndices_def]
  simpa only [ehypoCoeff_apply] using hmult.symm

/-- Decomposition of the `EHypoexp(α, k)` cumulative distribution function for positive integer `k`
as a linear combination of `meeNatMeasure α g` CDFs over `simplexIndices k`. -/
theorem cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    {k : ℕ} (hk : 0 < k) (t : ℝ) :
    cdf (ehypoMeasure α (k : ℝ)) t =
      ∑ g ∈ simplexIndices k, ehypoCoeff α g * cdf (meeNatMeasure α g) t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [cdf_ehypoMeasure_eq hα hk_pos t, Real.rpow_natCast,
    cdf_hypoexponentialMeasure_eq_sum_hypoexpCoeff hα hinj t,
    Finset.sum_pow_eq_sum_piAntidiag, simplexIndices_def]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg_mem : g ∈ simplexIndices k := hg
  have hg_ne : g ≠ 0 := ne_zero_of_mem_simplexIndices hk hg_mem
  rw [ehypoCoeff_apply, cdf_meeNatMeasure_eq_prod hα hg_ne t, mul_assoc]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib]

/-- Explicit closed-form `EHypoexp(α, k)` cumulative distribution function on `[0, ∞)` for
positive integer `k` and pairwise distinct positive rates. -/
theorem cdf_ehypoMeasure_nat_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    cdf (ehypoMeasure α (k : ℝ)) t =
      ∑ g ∈ simplexIndices k,
        ehypoCoeff α g * ∏ j, (1 - Real.exp (-α j * t)) ^ g j := by
  rw [cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure hα hinj hk t]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [cdf_meeNatMeasure_of_nonneg hα g ht]

/-- Decomposition of the `EHypoexp(α, k)` probability density function for positive integer `k` as
a linear combination of `meePDFReal` densities over `simplexIndices k`. -/
theorem ehypoPDFReal_nat_eq_sum_meePDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ehypoPDFReal α (k : ℝ) t =
      ∑ g ∈ simplexIndices k, ehypoCoeff α g * meePDFReal α (fun j ↦ (g j : ℝ)) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ehypoPDFReal_of_nonpos α (k : ℝ) ht]
    symm
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [meePDFReal_of_nonpos α _ ht, mul_zero]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hcdf_eq : cdf (ehypoMeasure α (k : ℝ)) =
        fun s : ℝ ↦ (cdf (hypoexponentialMeasure α) s) ^ k := by
      funext s
      rw [cdf_ehypoMeasure_eq hα hk_pos s, Real.rpow_natCast]
    have hderiv_lhs : HasDerivAt (cdf (ehypoMeasure α (k : ℝ))) (ehypoPDFReal α (k : ℝ) t) t := by
      rw [hcdf_eq, ehypoPDFReal_of_pos hα hk_pos ht]
      have hpow := (hasDerivAt_cdf_hypoexponentialMeasure hα ht).pow k
      have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hk_sub, Real.rpow_natCast]
      exact hpow
    have hsum_eq : cdf (ehypoMeasure α (k : ℝ)) =
        ∑ g ∈ simplexIndices k, fun s : ℝ ↦ ehypoCoeff α g * cdf (meeNatMeasure α g) s := by
      funext s
      rw [cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure hα hinj hk s, Finset.sum_apply]
    have hderiv_rhs : HasDerivAt (cdf (ehypoMeasure α (k : ℝ)))
        (∑ g ∈ simplexIndices k, ehypoCoeff α g * meePDFReal α (fun j ↦ (g j : ℝ)) t) t := by
      rw [hsum_eq]
      exact HasDerivAt.sum fun g hg ↦
        (hasDerivAt_cdf_meeNatMeasure hα (ne_zero_of_mem_simplexIndices hk hg) ht).const_mul
          (ehypoCoeff α g)
    exact hderiv_lhs.unique hderiv_rhs

/-- Decomposition of the `EHypoexp(α, k)` reliability (survival) function for positive integer `k`
as a linear combination of `meeNatMeasure α g` survival functions over `simplexIndices k`. -/
theorem survivalFun_ehypoMeasure_nat_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    {k : ℕ} (hk : 0 < k) (t : ℝ) :
    survivalFun (ehypoMeasure α (k : ℝ)) t =
      ∑ g ∈ simplexIndices k, ehypoCoeff α g * survivalFun (meeNatMeasure α g) t := by
  rw [survivalFun_def, cdf_ehypoMeasure_nat_eq_sum_meeNatMeasure hα hinj hk t,
    ← sum_ehypoCoeff_eq_one (fun i ↦ (hα i).ne') hinj k, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [survivalFun_def]
  ring

/-- Closed-form ratio expression for the hazard rate of `EHypoexp(α, k)` with positive integer
exponent `k`. -/
theorem ehypoHazard_nat_eq_div_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ehypoHazard α (k : ℝ) t =
      (∑ g ∈ simplexIndices k, ehypoCoeff α g * meePDFReal α (fun j ↦ (g j : ℝ)) t) /
        (∑ g ∈ simplexIndices k, ehypoCoeff α g * survivalFun (meeNatMeasure α g) t) := by
  rw [ehypoHazard_eq_div_survivalFun hα (Nat.cast_pos.mpr hk) t,
    ehypoPDFReal_nat_eq_sum_meePDFReal hα hinj hk t,
    survivalFun_ehypoMeasure_nat_eq_sum hα hinj hk t]

end MainDecompositions

/-! ### 4. Three-Stage Application (`α = (5, 4, 3)`, `k = 3`) -/

section ApplicationExample

/-- Three-stage rate vector `(5, 4, 3)` from the application example. -/
def exampleAlpha : Fin 3 → ℝ := ![5, 4, 3]

/-- Definitional expansion of `Papers.arxiv_2308_01209.exampleAlpha`. -/
theorem exampleAlpha_def : exampleAlpha = ![5, 4, 3] :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.exampleAlpha`. -/
@[simp, grind =]
theorem exampleAlpha_apply (i : Fin 3) : exampleAlpha i = (![5, 4, 3] : Fin 3 → ℝ) i :=
  (rfl)

private lemma exampleAlpha_zero : exampleAlpha 0 = 5 := rfl

private lemma exampleAlpha_one : exampleAlpha 1 = 4 := rfl

private lemma exampleAlpha_two : exampleAlpha 2 = 3 := rfl

/-- All three rates of `exampleAlpha` are strictly positive. -/
theorem exampleAlpha_pos : ∀ i : Fin 3, 0 < exampleAlpha i
  | 0 => by rw [exampleAlpha_zero]; norm_num
  | 1 => by rw [exampleAlpha_one]; norm_num
  | 2 => by rw [exampleAlpha_two]; norm_num

/-- The three rates of `exampleAlpha` are pairwise distinct. -/
theorem exampleAlpha_injective : Function.Injective exampleAlpha
  | 0, 0, _ => rfl
  | 0, 1, h => by rw [exampleAlpha_zero, exampleAlpha_one] at h; norm_num at h
  | 0, 2, h => by rw [exampleAlpha_zero, exampleAlpha_two] at h; norm_num at h
  | 1, 0, h => by rw [exampleAlpha_one, exampleAlpha_zero] at h; norm_num at h
  | 1, 1, _ => rfl
  | 1, 2, h => by rw [exampleAlpha_one, exampleAlpha_two] at h; norm_num at h
  | 2, 0, h => by rw [exampleAlpha_two, exampleAlpha_zero] at h; norm_num at h
  | 2, 1, h => by rw [exampleAlpha_two, exampleAlpha_one] at h; norm_num at h
  | 2, 2, _ => rfl

/-- Explicit partial-fraction coefficients `A_0 = 6`, `A_1 = -15`, `A_2 = 10` for `exampleAlpha`.
-/
theorem hypoexpCoeff_exampleAlpha :
    hypoexpCoeff exampleAlpha 0 = 6 ∧
      hypoexpCoeff exampleAlpha 1 = -15 ∧
      hypoexpCoeff exampleAlpha 2 = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · have herase : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [hypoexpCoeff_apply, herase, Finset.prod_pair (by decide),
      exampleAlpha_zero, exampleAlpha_one, exampleAlpha_two]
    norm_num
  · have herase : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
    rw [hypoexpCoeff_apply, herase, Finset.prod_pair (by decide),
      exampleAlpha_zero, exampleAlpha_one, exampleAlpha_two]
    norm_num
  · have herase : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [hypoexpCoeff_apply, herase, Finset.prod_pair (by decide),
      exampleAlpha_zero, exampleAlpha_one, exampleAlpha_two]
    norm_num

/-- The simplex index set `simplexIndices 3` over `Fin 3` has cardinality `10`. -/
theorem card_simplexIndices_fin3_three :
    (simplexIndices (ι := Fin 3) 3).card = 10 := by
  rw [simplexIndices_def, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  decide

private lemma cdf_hypoexponentialMeasure_exampleAlpha_expanded {t : ℝ} (ht : 0 ≤ t) :
    cdf (hypoexponentialMeasure exampleAlpha) t =
      1 - 6 * Real.exp (-5 * t) + 15 * Real.exp (-4 * t) - 10 * Real.exp (-3 * t) := by
  rw [cdf_hypoexponentialMeasure_eq_sum_hypoexpCoeff exampleAlpha_pos exampleAlpha_injective t,
    Fin.sum_univ_three]
  obtain ⟨hA0, hA1, hA2⟩ := hypoexpCoeff_exampleAlpha
  rw [hA0, hA1, hA2, cdf_expMeasure_eq (exampleAlpha_pos 0) t,
    cdf_expMeasure_eq (exampleAlpha_pos 1) t, cdf_expMeasure_eq (exampleAlpha_pos 2) t,
    ite_eq_left ht, ite_eq_left ht, ite_eq_left ht,
    exampleAlpha_zero, exampleAlpha_one, exampleAlpha_two]
  simp only [neg_mul]
  ring

private lemma cdf_hypoexponentialMeasure_exampleAlpha_factored {t : ℝ} (ht : 0 ≤ t) :
    cdf (hypoexponentialMeasure exampleAlpha) t =
      Real.exp (-5 * t) * (-1 + Real.exp t) ^ 3 * (6 + 3 * Real.exp t + Real.exp (2 * t)) := by
  have h1 : Real.exp (-5 * t) * (Real.exp t) ^ 5 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have h4 : Real.exp (-5 * t) * Real.exp t = Real.exp (-4 * t) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (-5 * t) * (Real.exp t) ^ 2 = Real.exp (-3 * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have h2 : Real.exp (2 * t) = (Real.exp t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  calc
    cdf (hypoexponentialMeasure exampleAlpha) t
      = 1 - 6 * Real.exp (-5 * t) + 15 * Real.exp (-4 * t) - 10 * Real.exp (-3 * t) :=
        cdf_hypoexponentialMeasure_exampleAlpha_expanded ht
    _ = Real.exp (-5 * t) * (Real.exp t) ^ 5 - 6 * Real.exp (-5 * t) +
          15 * (Real.exp (-5 * t) * Real.exp t) - 10 * (Real.exp (-5 * t) * (Real.exp t) ^ 2) := by
        rw [h1, h4, h3]
    _ = Real.exp (-5 * t) * (-1 + Real.exp t) ^ 3 * (6 + 3 * Real.exp t + (Real.exp t) ^ 2) := by
        ring
    _ = Real.exp (-5 * t) * (-1 + Real.exp t) ^ 3 * (6 + 3 * Real.exp t + Real.exp (2 * t)) := by
        rw [← h2]

private lemma hypoexponentialPDFReal_exampleAlpha_expanded {t : ℝ} (ht : 0 < t) :
    hypoexponentialPDFReal exampleAlpha t =
      30 * Real.exp (-5 * t) - 60 * Real.exp (-4 * t) + 30 * Real.exp (-3 * t) := by
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective exampleAlpha_pos
    exampleAlpha_injective ht, Fin.sum_univ_three]
  obtain ⟨hA0, hA1, hA2⟩ := hypoexpCoeff_exampleAlpha
  rw [← hypoexpCoeff_apply, ← hypoexpCoeff_apply, ← hypoexpCoeff_apply, hA0, hA1, hA2,
    exampleAlpha_zero, exampleAlpha_one, exampleAlpha_two]
  simp only [neg_mul]
  ring

private lemma hypoexponentialPDFReal_exampleAlpha_factored {t : ℝ} (ht : 0 < t) :
    hypoexponentialPDFReal exampleAlpha t =
      30 * Real.exp (-5 * t) * (-1 + Real.exp t) ^ 2 := by
  rw [hypoexponentialPDFReal_exampleAlpha_expanded ht]
  have h4 : Real.exp (-4 * t) = Real.exp (-5 * t) * Real.exp t := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (-3 * t) = Real.exp (-5 * t) * (Real.exp t) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [h4, h3]
  ring

/-- Closed-form probability density function of `EHypoexp((5, 4, 3), 3)` on `(0, ∞)`. -/
theorem ehypoPDFReal_exampleAlpha {t : ℝ} (ht : 0 < t) :
    ehypoPDFReal exampleAlpha 3 t =
      90 * Real.exp (-15 * t) * (-1 + Real.exp t) ^ 8 *
        (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 2 := by
  rw [ehypoPDFReal_of_pos exampleAlpha_pos (by norm_num : (0 : ℝ) < 3) ht]
  have hsub : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hsub, Real.rpow_natCast, cdf_hypoexponentialMeasure_exampleAlpha_factored ht.le,
    hypoexponentialPDFReal_exampleAlpha_factored ht]
  have hexp : (Real.exp (-5 * t)) ^ 2 * Real.exp (-5 * t) = Real.exp (-15 * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  calc
    3 * (Real.exp (-5 * t) * (-1 + Real.exp t) ^ 3 *
        (6 + 3 * Real.exp t + Real.exp (2 * t))) ^ 2 *
        (30 * Real.exp (-5 * t) * (-1 + Real.exp t) ^ 2)
      = 90 * ((Real.exp (-5 * t)) ^ 2 * Real.exp (-5 * t)) * (-1 + Real.exp t) ^ 8 *
          (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 2 := by ring
    _ = 90 * Real.exp (-15 * t) * (-1 + Real.exp t) ^ 8 *
          (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 2 := by rw [hexp]

/-- Closed-form cumulative distribution function of `EHypoexp((5, 4, 3), 3)` on `[0, ∞)`. -/
theorem cdf_ehypoMeasure_exampleAlpha {t : ℝ} (ht : 0 ≤ t) :
    cdf (ehypoMeasure exampleAlpha 3) t =
      Real.exp (-15 * t) * (-1 + Real.exp t) ^ 9 *
        (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 3 := by
  rw [cdf_ehypoMeasure_eq exampleAlpha_pos (by norm_num : (0 : ℝ) < 3) t]
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast, cdf_hypoexponentialMeasure_exampleAlpha_factored ht]
  have hexp : (Real.exp (-5 * t)) ^ 3 = Real.exp (-15 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  calc
    (Real.exp (-5 * t) * (-1 + Real.exp t) ^ 3 *
        (6 + 3 * Real.exp t + Real.exp (2 * t))) ^ 3
      = (Real.exp (-5 * t)) ^ 3 * (-1 + Real.exp t) ^ 9 *
          (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 3 := by ring
    _ = Real.exp (-15 * t) * (-1 + Real.exp t) ^ 9 *
          (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 3 := by rw [hexp]

/-- Closed-form reliability (survival) function of `EHypoexp((5, 4, 3), 3)` on `[0, ∞)`. -/
theorem survivalFun_ehypoMeasure_exampleAlpha {t : ℝ} (ht : 0 ≤ t) :
    survivalFun (ehypoMeasure exampleAlpha 3) t =
      1 - Real.exp (-15 * t) * (-1 + Real.exp t) ^ 9 *
        (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 3 := by
  rw [survivalFun_def, cdf_ehypoMeasure_exampleAlpha ht]

/-- Closed-form hazard rate of `EHypoexp((5, 4, 3), 3)` on `(0, ∞)`. -/
theorem ehypoHazard_exampleAlpha {t : ℝ} (ht : 0 < t) :
    ehypoHazard exampleAlpha 3 t =
      (3 * (1 - 6 * Real.exp (-5 * t) + 15 * Real.exp (-4 * t) - 10 * Real.exp (-3 * t)) ^ 2 *
        (30 * Real.exp (-5 * t) - 60 * Real.exp (-4 * t) + 30 * Real.exp (-3 * t))) /
        (1 - Real.exp (-15 * t) * (-1 + Real.exp t) ^ 9 *
          (6 + 3 * Real.exp t + Real.exp (2 * t)) ^ 3) := by
  rw [ehypoHazard_eq_div_survivalFun exampleAlpha_pos (by norm_num : (0 : ℝ) < 3) t,
    survivalFun_ehypoMeasure_exampleAlpha ht.le, ehypoPDFReal_of_pos exampleAlpha_pos
      (by norm_num : (0 : ℝ) < 3) ht]
  have hsub : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [hsub, Real.rpow_natCast, cdf_hypoexponentialMeasure_exampleAlpha_expanded ht.le,
    hypoexponentialPDFReal_exampleAlpha_expanded ht]

end ApplicationExample

end Papers.arxiv_2308_01209
