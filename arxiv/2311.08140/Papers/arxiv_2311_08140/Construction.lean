module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski, "On
   the existence of extreme coherent distributions with no atoms", arXiv:2311.08140,
   https://arxiv.org/abs/2311.08140. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2311_08140.TentErgodic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coherent Tent Measure Construction, Supports, and Marginal Structure

Explicit construction and structural properties of the one-parameter family of non-atomic Borel
probability distributions $m_r = \mu_r + \nu_r$ on the unit square $[0, 1]^2$ (`Set.Icc (0 : ℝ) 1 ×
Set.Icc (0 : ℝ) 1`) for $r \in (0, 1)$, combining a weighted diagonal component on $\Delta_r$ with
a uniform graph component along the rescaled tent map $t_r$:

1. The interval inclusion $[0, r] \hookrightarrow [0, 1]$ (`ProbabilityTheory.iccIncl`), the
   normalization constant $c_r = -\log(1 - r)$ (`ProbabilityTheory.coherentNormConst`), and its
   integral representations $\int_0^x \frac{s}{1 - s}\,ds = -\log(1 - x) - x$ and
   $c_r = \int_0^r \left(\frac{s}{1 - s} + 1\right) ds$.
2. The truncated main diagonal $\Delta_r$ (`ProbabilityTheory.diagSet`) and tent graph $\Gamma_r$
   (`ProbabilityTheory.tentGraphSet`) inside $[0, 1]^2$, together with their closed/measurable
   parametrizations `ProbabilityTheory.diagEmbed` and `ProbabilityTheory.tentGraphEmbed`.
3. The component Borel measures $\mu_r$ (`ProbabilityTheory.diagCoherentPart`) and $\nu_r$
   (`ProbabilityTheory.tentCoherentPart`) and their sum $m_r = \mu_r + \nu_r$
   (`ProbabilityTheory.coherentTentMeasure`), with exact cumulative formulas on initial segments,
   finiteness, probability normalization, and atomlessness (`NullSingletonClass`).
4. Exact topological supports $\mathrm{supp}(\mu_r) = \Delta_r$, $\mathrm{supp}(\nu_r) = \Gamma_r$,
   and $\mathrm{supp}(m_r) = \Delta_r \cup \Gamma_r$, uncountability of the support, and vanishing
   two-dimensional Lebesgue measure on both $[0, 1]^2$ and $\mathbb{R}^2$.
5. Marginal symmetry, proportionality $(c_r / r) \cdot \nu_r^x = \mathcal{U}(r)$, the coherent
   marginal weight identity $\int_A (1 - x)\,d\mu_r^x = \int_A x\,d\nu_r^x$, the small-$s$
   quadratic upper bound on $\mu_r^x([0, s])$, and reusable concentration lemmas on $\Delta_r$ and
   $\Gamma_r$ for uniqueness and minimality.

## Main declarations

- `ProbabilityTheory.iccIncl`, `ProbabilityTheory.iccIncl_def`, `ProbabilityTheory.coe_iccIncl`,
  `ProbabilityTheory.continuous_iccIncl`, `ProbabilityTheory.measurable_iccIncl`,
  `ProbabilityTheory.injective_iccIncl`, `ProbabilityTheory.isClosedEmbedding_iccIncl`,
  `ProbabilityTheory.measurableEmbedding_iccIncl`, `ProbabilityTheory.range_iccIncl`,
  `ProbabilityTheory.map_comap_iccIncl_of_compl_range_eq_zero`
- `ProbabilityTheory.coherentNormConst`, `ProbabilityTheory.coherentNormConst_def`,
  `ProbabilityTheory.coherentNormConst_pos`, `ProbabilityTheory.coherentNormConst_ne_zero`,
  `ProbabilityTheory.intervalIntegral_div_one_sub`,
  `ProbabilityTheory.intervalIntegral_div_one_sub_nonneg`,
  `ProbabilityTheory.coherentNormConst_eq_intervalIntegral`
- `ProbabilityTheory.diagSet`, `ProbabilityTheory.diagSet_def`,
  `ProbabilityTheory.mem_diagSet_iff`, `ProbabilityTheory.isClosed_diagSet`,
  `ProbabilityTheory.isCompact_diagSet`, `ProbabilityTheory.measurableSet_diagSet`,
  `ProbabilityTheory.tentGraphSet`, `ProbabilityTheory.tentGraphSet_def`,
  `ProbabilityTheory.mem_tentGraphSet_iff`, `ProbabilityTheory.isClosed_tentGraphSet`,
  `ProbabilityTheory.isCompact_tentGraphSet`, `ProbabilityTheory.measurableSet_tentGraphSet`,
  `ProbabilityTheory.diagEmbed`, `ProbabilityTheory.diagEmbed_def`,
  `ProbabilityTheory.diagEmbed_apply`, `ProbabilityTheory.continuous_diagEmbed`,
  `ProbabilityTheory.isClosedEmbedding_diagEmbed`, `ProbabilityTheory.measurable_diagEmbed`,
  `ProbabilityTheory.measurableEmbedding_diagEmbed`, `ProbabilityTheory.range_diagEmbed`,
  `ProbabilityTheory.tentGraphEmbed`, `ProbabilityTheory.tentGraphEmbed_def`,
  `ProbabilityTheory.tentGraphEmbed_apply`, `ProbabilityTheory.continuous_tentGraphEmbed`,
  `ProbabilityTheory.isClosedEmbedding_tentGraphEmbed`,
  `ProbabilityTheory.measurable_tentGraphEmbed`,
  `ProbabilityTheory.measurableEmbedding_tentGraphEmbed`,
  `ProbabilityTheory.range_tentGraphEmbed`
- `ProbabilityTheory.diagCoherentPart`, `ProbabilityTheory.diagCoherentPart_def`,
  `ProbabilityTheory.tentCoherentPart`, `ProbabilityTheory.tentCoherentPart_def`,
  `ProbabilityTheory.coherentTentMeasure`, `ProbabilityTheory.coherentTentMeasure_def`,
  `ProbabilityTheory.diagCoherentPart_initialSegment`,
  `ProbabilityTheory.diagCoherentPart_real_initialSegment`,
  `ProbabilityTheory.tentCoherentPart_initialSegment`,
  `ProbabilityTheory.tentCoherentPart_initialSegment_eq`,
  `ProbabilityTheory.tentCoherentPart_real_initialSegment`,
  `ProbabilityTheory.tentCoherentPart_real_initialSegment_eq`,
  `ProbabilityTheory.diagCoherentPart_univ`, `ProbabilityTheory.tentCoherentPart_univ`,
  `ProbabilityTheory.instIsFiniteMeasureDiagCoherentPart`,
  `ProbabilityTheory.instIsFiniteMeasureTentCoherentPart`,
  `ProbabilityTheory.instIsProbabilityMeasureCoherentTentMeasure`,
  `ProbabilityTheory.instNullSingletonClassDiagCoherentPart`,
  `ProbabilityTheory.instNullSingletonClassTentCoherentPart`,
  `ProbabilityTheory.instNullSingletonClassCoherentTentMeasure`
- `ProbabilityTheory.support_diagCoherentPart`, `ProbabilityTheory.support_tentCoherentPart`,
  `ProbabilityTheory.support_coherentTentMeasure`, `ProbabilityTheory.not_countable_diagSet`,
  `ProbabilityTheory.not_countable_tentGraphSet`,
  `ProbabilityTheory.not_countable_support_coherentTentMeasure`,
  `ProbabilityTheory.volume_diagSet`, `ProbabilityTheory.volume_tentGraphSet`,
  `ProbabilityTheory.volume_support_coherentTentMeasure`,
  `ProbabilityTheory.volume_image_support_coherentTentMeasure`
- `ProbabilityTheory.diagCoherentPart_compl_diagSet`,
  `ProbabilityTheory.tentCoherentPart_compl_tentGraphSet`,
  `ProbabilityTheory.support_subset_diagSet_iff`,
  `ProbabilityTheory.support_subset_tentGraphSet_iff`,
  `ProbabilityTheory.compl_diagSet_eq_zero_of_le_diagCoherentPart`,
  `ProbabilityTheory.support_subset_diagSet_of_le_diagCoherentPart`,
  `ProbabilityTheory.compl_tentGraphSet_eq_zero_of_le_tentCoherentPart`,
  `ProbabilityTheory.support_subset_tentGraphSet_of_le_tentCoherentPart`,
  `ProbabilityTheory.fst_eq_snd_of_compl_diagSet_eq_zero`,
  `ProbabilityTheory.fst_compl_range_iccIncl_of_compl_diagSet_eq_zero`,
  `ProbabilityTheory.eq_smul_of_compl_diagSet_eq_zero`,
  `ProbabilityTheory.eq_of_compl_diagSet_eq_zero`,
  `ProbabilityTheory.compl_prod_Iic_eq_zero_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.fst_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.snd_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.measure_univ_eq_comap_fst_univ_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.comap_snd_eq_comap_fst_preimage_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.measurePreserving_rescaledTentMapIcc_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.eq_smul_of_compl_tentGraphSet_eq_zero`,
  `ProbabilityTheory.eq_of_compl_tentGraphSet_eq_zero`
- `ProbabilityTheory.diagCoherentPart_fst_eq_snd`,
  `ProbabilityTheory.tentCoherentPart_fst_eq_snd`,
  `ProbabilityTheory.coherentTentMeasure_fst_eq_snd`,
  `ProbabilityTheory.tentCoherentPart_fst_eq_smul_map_uniformIccMeasure`,
  `ProbabilityTheory.smul_tentCoherentPart_fst_eq_map_uniformIccMeasure`,
  `ProbabilityTheory.comap_tentCoherentPart_fst_eq_smul_uniformIccMeasure`,
  `ProbabilityTheory.smul_comap_tentCoherentPart_fst_eq_uniformIccMeasure`,
  `ProbabilityTheory.setLIntegral_one_sub_diagCoherentPart_fst`,
  `ProbabilityTheory.setLIntegral_one_sub_diagCoherentPart_snd`,
  `ProbabilityTheory.setIntegral_one_sub_diagCoherentPart_fst`,
  `ProbabilityTheory.setIntegral_one_sub_diagCoherentPart_snd`,
  `ProbabilityTheory.diagCoherentPart_fst_Iic`,
  `ProbabilityTheory.smul_map_uniformIccMeasure_Iic`,
  `ProbabilityTheory.exists_Iic_diagCoherentPart_fst_lt`,
  `ProbabilityTheory.not_smul_map_uniformIccMeasure_le_diagCoherentPart_fst`

## Source correspondence

- `Ergodicity.tex`:
  - Abstract and Section 1 (lines 55–57, 87, 93–95, 98–107), Eqs. (1.2)–(1.4): diagonal
    $\Delta_r$ and tent graph
    $\Gamma_r$ (`ProbabilityTheory.diagSet`, `ProbabilityTheory.tentGraphSet`), normalization
    constant $c_r = -\log(1 - r) = \int_0^r (\frac{s}{1 - s} + 1)\,ds$
    (`ProbabilityTheory.coherentNormConst`,
    `ProbabilityTheory.coherentNormConst_eq_intervalIntegral`), component measures $\mu_r$,
    $\nu_r$, and probability distribution $m_r = \mu_r + \nu_r$
    (`ProbabilityTheory.diagCoherentPart`, `ProbabilityTheory.tentCoherentPart`,
    `ProbabilityTheory.coherentTentMeasure`,
    `ProbabilityTheory.diagCoherentPart_initialSegment`,
    `ProbabilityTheory.tentCoherentPart_initialSegment`,
    `ProbabilityTheory.instIsProbabilityMeasureCoherentTentMeasure`), atomlessness
    (`ProbabilityTheory.instNullSingletonClassCoherentTentMeasure`), exact supports,
    uncountability, and Lebesgue-null support (`ProbabilityTheory.support_diagCoherentPart`,
    `ProbabilityTheory.support_tentCoherentPart`,
    `ProbabilityTheory.support_coherentTentMeasure`,
    `ProbabilityTheory.not_countable_support_coherentTentMeasure`,
    `ProbabilityTheory.volume_support_coherentTentMeasure`,
    `ProbabilityTheory.volume_image_support_coherentTentMeasure`).
  - Section 2.1, Proposition 2.2 proof and Eq. (2.1) (`\label{nu^x=U(r)}`, lines 141–150):
    marginal symmetry $\mu_r^x = \mu_r^y$ and $\nu_r^x = \nu_r^y$
    (`ProbabilityTheory.diagCoherentPart_fst_eq_snd`,
    `ProbabilityTheory.tentCoherentPart_fst_eq_snd`), uniform marginal proportionality
    $(c_r / r) \cdot \nu_r^x = \mathcal{U}(r)$
    (`ProbabilityTheory.smul_tentCoherentPart_fst_eq_map_uniformIccMeasure`,
    `ProbabilityTheory.smul_comap_tentCoherentPart_fst_eq_uniformIccMeasure`), and the marginal
    integral identity $\int_A (1 - x)\,d\mu_r^x = \int_A x\,d\nu_r^x$
    (`ProbabilityTheory.setLIntegral_one_sub_diagCoherentPart_fst`,
    `ProbabilityTheory.setIntegral_one_sub_diagCoherentPart_fst`).
  - Section 3, Proposition 3.2 proof (lines 334–352), Eqs. (3.6)–(3.8), and uniqueness
    contradiction (lines 385–388):
    support inclusions under measure domination, preimage marginal identity $\pi^y(A) =
    \pi^x(t_r^{-1}(A))$ and $t_r$-invariance for measures supported on $\Gamma_r$
    (`ProbabilityTheory.support_subset_tentGraphSet_of_le_tentCoherentPart`,
    `ProbabilityTheory.support_subset_diagSet_of_le_diagCoherentPart`,
    `ProbabilityTheory.comap_snd_eq_comap_fst_preimage_of_compl_tentGraphSet_eq_zero`,
    `ProbabilityTheory.measurePreserving_rescaledTentMapIcc_of_compl_tentGraphSet_eq_zero`), and
    the small-$s$ upper bound $\mu_r^x([0, s]) < c s$
    (`ProbabilityTheory.exists_Iic_diagCoherentPart_fst_lt`,
    `ProbabilityTheory.not_smul_map_uniformIccMeasure_le_diagCoherentPart_fst`).
  - Section 4, minimality proof (lines 397–426), Eqs. (4.1), (4.2), (4.5): marginal equality and
    proportionality lifting from marginals to $[0, 1]^2$ for measures concentrated on $\Delta_r$
    and $\Gamma_r$ (`ProbabilityTheory.fst_eq_snd_of_compl_diagSet_eq_zero`,
    `ProbabilityTheory.eq_smul_of_compl_diagSet_eq_zero`,
    `ProbabilityTheory.eq_smul_of_compl_tentGraphSet_eq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

open Dynamics Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

section InclusionAndNormConst

/-- Canonical order-preserving inclusion $[0, r] \hookrightarrow [0, 1]$ for $r \le 1$. -/
def iccIncl {r : ℝ} (hr : r ≤ 1) : Set.Icc (0 : ℝ) r → Set.Icc (0 : ℝ) 1 :=
  Set.inclusion (Set.Icc_subset_Icc_right hr)

/-- Definitional unfolding of `ProbabilityTheory.iccIncl`. -/
theorem iccIncl_def {r : ℝ} (hr : r ≤ 1) :
    iccIncl hr = Set.inclusion (Set.Icc_subset_Icc_right hr) := rfl

@[simp, grind =]
theorem coe_iccIncl {r : ℝ} (hr : r ≤ 1) (x : Set.Icc (0 : ℝ) r) :
    (iccIncl hr x : ℝ) = (x : ℝ) := rfl

/-- Continuity of the interval inclusion `ProbabilityTheory.iccIncl`. -/
@[continuity, fun_prop]
theorem continuous_iccIncl {r : ℝ} (hr : r ≤ 1) : Continuous (iccIncl hr) :=
  Continuous.subtype_mk continuous_subtype_val _

/-- Borel measurability of `ProbabilityTheory.iccIncl`. -/
@[fun_prop]
theorem measurable_iccIncl {r : ℝ} (hr : r ≤ 1) : Measurable (iccIncl hr) :=
  (continuous_iccIncl hr).measurable

/-- Injectivity of `ProbabilityTheory.iccIncl`. -/
theorem injective_iccIncl {r : ℝ} (hr : r ≤ 1) : Injective (iccIncl hr) :=
  Set.inclusion_injective (Set.Icc_subset_Icc_right hr)

/-- The inclusion $[0, r] \hookrightarrow [0, 1]$ is a closed topological embedding. -/
theorem isClosedEmbedding_iccIncl {r : ℝ} (hr : r ≤ 1) :
    IsClosedEmbedding (iccIncl hr) :=
  have : CompactSpace (Set.Icc (0 : ℝ) r) := isCompact_iff_compactSpace.mp isCompact_Icc
  (continuous_iccIncl hr).isClosedEmbedding (injective_iccIncl hr)

/-- The inclusion $[0, r] \hookrightarrow [0, 1]$ is a measurable embedding. -/
theorem measurableEmbedding_iccIncl {r : ℝ} (hr : r ≤ 1) :
    MeasurableEmbedding (iccIncl hr) :=
  (isClosedEmbedding_iccIncl hr).measurableEmbedding

/-- The range of `ProbabilityTheory.iccIncl` consists of all $x \in [0, 1]$ with $x \le r$. -/
theorem range_iccIncl {r : ℝ} (hr : r ≤ 1) :
    Set.range (iccIncl hr) = {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ r} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2.2, fun hxr ↦ ⟨⟨(x : ℝ), x.2.1, hxr⟩, Subtype.ext rfl⟩⟩

/-- Any Borel measure $\mu$ on $[0, 1]$ assigning measure zero to the complement of
`Set.range (iccIncl hr)` is recovered by pushing `μ.comap (iccIncl hr)` forward along
`iccIncl hr`. -/
theorem map_comap_iccIncl_of_compl_range_eq_zero {r : ℝ} (hr : r ≤ 1)
    {μ : Measure (Set.Icc (0 : ℝ) 1)} (hμ : μ (Set.range (iccIncl hr))ᶜ = 0) :
    (μ.comap (iccIncl hr)).map (iccIncl hr) = μ := by
  have he := measurableEmbedding_iccIncl hr
  ext A hA
  conv_rhs =>
    rw [← measure_inter_add_sdiff A (isClosedEmbedding_iccIncl hr).isClosed_range.measurableSet,
      measure_mono_null (Set.sdiff_subset_compl _ _) hμ, add_zero]
  rw [Measure.map_apply (measurable_iccIncl hr) hA, he.comap_apply,
    Set.image_preimage_eq_inter_range]

/-- The normalization constant $c_r = -\log(1 - r)$ for the coherent tent distribution $m_r$. -/
noncomputable def coherentNormConst (r : ℝ) : ℝ :=
  -Real.log (1 - r)

/-- Definitional formula for `ProbabilityTheory.coherentNormConst`. -/
theorem coherentNormConst_def (r : ℝ) :
    coherentNormConst r = -Real.log (1 - r) := rfl

/-- Positivity $0 < c_r$ of `ProbabilityTheory.coherentNormConst` for $r \in (0, 1)$. -/
theorem coherentNormConst_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < coherentNormConst r := by
  rw [coherentNormConst_def, neg_pos]
  exact Real.log_neg (sub_pos.mpr hr.2) (sub_lt_self 1 hr.1)

/-- Nonvanishing $c_r \ne 0$ of `ProbabilityTheory.coherentNormConst` for $r \in (0, 1)$. -/
theorem coherentNormConst_ne_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentNormConst r ≠ 0 :=
  (coherentNormConst_pos hr).ne'

/-- Exact primitive evaluation $\int_0^x \frac{s}{1 - s}\,ds = -\log(1 - x) - x$ for
$r \in (0, 1)$ and $x \in [0, r]$. -/
theorem intervalIntegral_div_one_sub {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    ∫ s in (0 : ℝ)..x, s / (1 - s) = -Real.log (1 - x) - x := by
  have hx1 : x < 1 := hx.2.trans_lt hr.2
  have hderiv : ∀ s ∈ Set.uIcc 0 x,
      HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) - t) (s / (1 - s)) s := by
    intro s hs
    rw [Set.uIcc_of_le hx.1] at hs
    have hs_pos : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s) using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) - t) (-(-1 / (1 - s)) - 1) s :=
      (hd1.log hs_pos.ne').neg.sub (hasDerivAt_id' s)
    have hval : -(-1 / (1 - s)) - 1 = s / (1 - s) := by
      field_simp [hs_pos.ne']
      ring
    rwa [hval] at hd2
  have hint : IntervalIntegrable (fun s : ℝ ↦ s / (1 - s)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx.1]
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
      linarith [hs.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Nonnegativity $0 \le \int_0^x \frac{s}{1 - s}\,ds$ for $r \in (0, 1)$ and $x \in [0, r]$. -/
theorem intervalIntegral_div_one_sub_nonneg {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    0 ≤ ∫ s in (0 : ℝ)..x, s / (1 - s) := by
  refine intervalIntegral.integral_nonneg hx.1 fun s hs ↦ ?_
  exact div_nonneg hs.1 (by linarith [hs.2, hx.2, hr.2])

/-- Integral representation $c_r = \int_0^r \left(\frac{s}{1 - s} + 1\right) ds = -\log(1 - r)$
for $r \in (0, 1)$. -/
theorem coherentNormConst_eq_intervalIntegral {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..r, (s / (1 - s) + 1) = coherentNormConst r := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ s / (1 - s)) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr.1.le]
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
      linarith [hs.2, hr.2]
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral_div_one_sub hr ⟨hr.1.le, le_rfl⟩, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, sub_add_cancel, coherentNormConst_def]

end InclusionAndNormConst

section DiagAndTentGraphSets

/-- The truncated main diagonal $\Delta_r = \{(x, x) \in [0, 1]^2 : x \in [0, r]\}$. -/
def diagSet (r : ℝ) : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  {p | (p.1 : ℝ) ∈ Set.Icc 0 r ∧ p.2 = p.1}

/-- Definitional unfolding of `ProbabilityTheory.diagSet`. -/
theorem diagSet_def (r : ℝ) :
    diagSet r = {p | (p.1 : ℝ) ∈ Set.Icc 0 r ∧ p.2 = p.1} := rfl

@[simp, grind =]
theorem mem_diagSet_iff {r : ℝ} {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} :
    p ∈ diagSet r ↔ (p.1 : ℝ) ∈ Set.Icc 0 r ∧ p.2 = p.1 := Iff.rfl

/-- `ProbabilityTheory.diagSet r` is a closed subset of $[0, 1]^2$. -/
theorem isClosed_diagSet (r : ℝ) : IsClosed (diagSet r) :=
  (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isClosed_eq continuous_snd continuous_fst)

/-- `ProbabilityTheory.diagSet r` is compact in $[0, 1]^2$. -/
theorem isCompact_diagSet (r : ℝ) : IsCompact (diagSet r) :=
  (isClosed_diagSet r).isCompact

/-- `ProbabilityTheory.diagSet r` is Borel measurable in $[0, 1]^2$. -/
theorem measurableSet_diagSet (r : ℝ) : MeasurableSet (diagSet r) :=
  (isClosed_diagSet r).measurableSet

/-- The rescaled tent-map graph $\Gamma_r = \{(x, t_r(x)) \in [0, 1]^2 : x \in [0, r]\}$. -/
def tentGraphSet (r : ℝ) : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  {p | (p.1 : ℝ) ∈ Set.Icc 0 r ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)}

/-- Definitional unfolding of `ProbabilityTheory.tentGraphSet`. -/
theorem tentGraphSet_def (r : ℝ) :
    tentGraphSet r =
      {p | (p.1 : ℝ) ∈ Set.Icc 0 r ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} := rfl

@[simp, grind =]
theorem mem_tentGraphSet_iff {r : ℝ} {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1} :
    p ∈ tentGraphSet r ↔
      (p.1 : ℝ) ∈ Set.Icc 0 r ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ) := Iff.rfl

/-- `ProbabilityTheory.tentGraphSet r` is a closed subset of $[0, 1]^2$. -/
theorem isClosed_tentGraphSet (r : ℝ) : IsClosed (tentGraphSet r) :=
  (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isClosed_eq (continuous_subtype_val.comp continuous_snd)
      ((Dynamics.continuous_rescaledTentMap r).comp (continuous_subtype_val.comp continuous_fst)))

/-- `ProbabilityTheory.tentGraphSet r` is compact in $[0, 1]^2$. -/
theorem isCompact_tentGraphSet (r : ℝ) : IsCompact (tentGraphSet r) :=
  (isClosed_tentGraphSet r).isCompact

/-- `ProbabilityTheory.tentGraphSet r` is Borel measurable in $[0, 1]^2$. -/
theorem measurableSet_tentGraphSet (r : ℝ) : MeasurableSet (tentGraphSet r) :=
  (isClosed_tentGraphSet r).measurableSet

/-- Diagonal parametrization $s \mapsto (s, s)$ from $[0, r]$ into $[0, 1]^2$ for $r \in (0, 1)$. -/
def diagEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) r → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  fun s ↦ (iccIncl hr.2.le s, iccIncl hr.2.le s)

/-- Definitional unfolding of `ProbabilityTheory.diagEmbed`. -/
theorem diagEmbed_def {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diagEmbed hr = fun s ↦ (iccIncl hr.2.le s, iccIncl hr.2.le s) := rfl

@[simp, grind =]
theorem diagEmbed_apply {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (s : Set.Icc (0 : ℝ) r) :
    diagEmbed hr s = (iccIncl hr.2.le s, iccIncl hr.2.le s) := rfl

/-- Continuity of `ProbabilityTheory.diagEmbed`. -/
@[continuity, fun_prop]
theorem continuous_diagEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (diagEmbed hr) :=
  (continuous_iccIncl hr.2.le).prodMk (continuous_iccIncl hr.2.le)

/-- `ProbabilityTheory.diagEmbed` is a closed topological embedding into $[0, 1]^2$. -/
theorem isClosedEmbedding_diagEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsClosedEmbedding (diagEmbed hr) := by
  have : CompactSpace (Set.Icc (0 : ℝ) r) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (continuous_diagEmbed hr).isClosedEmbedding fun x y hxy ↦ ?_
  exact injective_iccIncl hr.2.le (congrArg Prod.fst hxy)

/-- Borel measurability of `ProbabilityTheory.diagEmbed`. -/
@[fun_prop]
theorem measurable_diagEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable (diagEmbed hr) :=
  (continuous_diagEmbed hr).measurable

/-- `ProbabilityTheory.diagEmbed` is a measurable embedding into $[0, 1]^2$. -/
theorem measurableEmbedding_diagEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurableEmbedding (diagEmbed hr) :=
  (isClosedEmbedding_diagEmbed hr).measurableEmbedding

/-- The image of $[0, r]$ under `ProbabilityTheory.diagEmbed` is `ProbabilityTheory.diagSet r`. -/
theorem range_diagEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Set.range (diagEmbed hr) = diagSet r := by
  ext p
  simp only [Set.mem_range, diagEmbed_apply, mem_diagSet_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ⟨⟨(p.1 : ℝ), hp1⟩, ?_⟩⟩
  · rw [← hs]
    exact ⟨s.2, rfl⟩
  · refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    rw [coe_iccIncl, hp2]

/-- Tent-graph parametrization $s \mapsto (s, t_r(s))$ from $[0, r]$ into $[0, 1]^2$ for
$r \in (0, 1)$. -/
def tentGraphEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) r → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  fun s ↦ (iccIncl hr.2.le s, iccIncl hr.2.le (Dynamics.rescaledTentMapIcc r hr.1.le s))

/-- Definitional unfolding of `ProbabilityTheory.tentGraphEmbed`. -/
theorem tentGraphEmbed_def {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    tentGraphEmbed hr =
      fun s ↦ (iccIncl hr.2.le s, iccIncl hr.2.le (Dynamics.rescaledTentMapIcc r hr.1.le s)) := rfl

@[simp, grind =]
theorem tentGraphEmbed_apply {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (s : Set.Icc (0 : ℝ) r) :
    tentGraphEmbed hr s =
      (iccIncl hr.2.le s, iccIncl hr.2.le (Dynamics.rescaledTentMapIcc r hr.1.le s)) := rfl

/-- Continuity of `ProbabilityTheory.tentGraphEmbed`. -/
@[continuity, fun_prop]
theorem continuous_tentGraphEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (tentGraphEmbed hr) :=
  (continuous_iccIncl hr.2.le).prodMk
    ((continuous_iccIncl hr.2.le).comp (Dynamics.continuous_rescaledTentMapIcc hr.1.le))

/-- `ProbabilityTheory.tentGraphEmbed` is a closed topological embedding into $[0, 1]^2$. -/
theorem isClosedEmbedding_tentGraphEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsClosedEmbedding (tentGraphEmbed hr) := by
  have : CompactSpace (Set.Icc (0 : ℝ) r) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (continuous_tentGraphEmbed hr).isClosedEmbedding fun x y hxy ↦ ?_
  exact injective_iccIncl hr.2.le (congrArg Prod.fst hxy)

/-- Borel measurability of `ProbabilityTheory.tentGraphEmbed`. -/
@[fun_prop]
theorem measurable_tentGraphEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable (tentGraphEmbed hr) :=
  (continuous_tentGraphEmbed hr).measurable

/-- `ProbabilityTheory.tentGraphEmbed` is a measurable embedding into $[0, 1]^2$. -/
theorem measurableEmbedding_tentGraphEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurableEmbedding (tentGraphEmbed hr) :=
  (isClosedEmbedding_tentGraphEmbed hr).measurableEmbedding

/-- The image of $[0, r]$ under `ProbabilityTheory.tentGraphEmbed` is
`ProbabilityTheory.tentGraphSet r`. -/
theorem range_tentGraphEmbed {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Set.range (tentGraphEmbed hr) = tentGraphSet r := by
  ext p
  simp only [Set.mem_range, tentGraphEmbed_apply, mem_tentGraphSet_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ⟨⟨(p.1 : ℝ), hp1⟩, ?_⟩⟩
  · rw [← hs]
    exact ⟨s.2, rfl⟩
  · refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    rw [coe_iccIncl, Dynamics.coe_rescaledTentMapIcc, hp2]

end DiagAndTentGraphSets

section MeasuresConstruction

private lemma measurable_diagParamDensity {r : ℝ} :
    Measurable (fun s : Set.Icc (0 : ℝ) r ↦ ENNReal.ofReal ((s : ℝ) / (1 - (s : ℝ)))) :=
  (measurable_subtype_coe.div (measurable_const.sub measurable_subtype_coe)).ennreal_ofReal

/-- The diagonal component Borel measure $\mu_r$ on $[0, 1]^2$ for $r \in (0, 1)$, supported on
$\Delta_r$ with cumulative mass $c_r^{-1} \int_0^x \frac{s}{1 - s}\,ds$ on
$\{(s, s) : 0 \le s \le x\}$. -/
noncomputable def diagCoherentPart (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  ((ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).withDensity
    (fun s : Set.Icc (0 : ℝ) r ↦ ENNReal.ofReal ((s : ℝ) / (1 - (s : ℝ))))).map (diagEmbed hr)

/-- Definitional formula for `ProbabilityTheory.diagCoherentPart`. -/
theorem diagCoherentPart_def (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diagCoherentPart r hr =
      ((ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).withDensity
        (fun s : Set.Icc (0 : ℝ) r ↦ ENNReal.ofReal ((s : ℝ) / (1 - (s : ℝ))))).map
        (diagEmbed hr) := rfl

/-- The tent-graph component Borel measure $\nu_r$ on $[0, 1]^2$ for $r \in (0, 1)$, supported on
$\Gamma_r$ with cumulative mass $c_r^{-1} \int_0^x 1\,ds$ on $\{(s, t_r(s)) : 0 \le s \le x\}$. -/
noncomputable def tentCoherentPart (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  (ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).map
    (tentGraphEmbed hr)

/-- Definitional formula for `ProbabilityTheory.tentCoherentPart`. -/
theorem tentCoherentPart_def (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    tentCoherentPart r hr =
      (ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).map
        (tentGraphEmbed hr) := rfl

/-- The extreme non-atomic coherent distribution $m_r = \mu_r + \nu_r$ on $[0, 1]^2$ for
$r \in (0, 1)$. -/
noncomputable def coherentTentMeasure (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  diagCoherentPart r hr + tentCoherentPart r hr

/-- Definitional decomposition $m_r = \mu_r + \nu_r$ of `ProbabilityTheory.coherentTentMeasure`. -/
theorem coherentTentMeasure_def (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentTentMeasure r hr = diagCoherentPart r hr + tentCoherentPart r hr := rfl

private lemma measurableSet_diagInitialSegment (x : ℝ) :
    MeasurableSet {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      (p.1 : ℝ) ∈ Set.Icc 0 x ∧ p.2 = p.1} :=
  ((isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isClosed_eq continuous_snd continuous_fst)).measurableSet

private lemma measurableSet_tentInitialSegment (r x : ℝ) :
    MeasurableSet {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      (p.1 : ℝ) ∈ Set.Icc 0 x ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} :=
  ((isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isClosed_eq (continuous_subtype_val.comp continuous_snd)
      ((Dynamics.continuous_rescaledTentMap r).comp
        (continuous_subtype_val.comp continuous_fst)))).measurableSet

private lemma preimage_diagEmbed_initialSegment {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    diagEmbed hr ⁻¹'
      {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ p.2 = p.1} =
      Set.Iic (⟨x, hx⟩ : Set.Icc (0 : ℝ) r) := by
  ext s
  simp only [Set.mem_preimage, diagEmbed_apply, Set.mem_ofPred_eq, coe_iccIncl, Set.mem_Icc,
    and_true, Set.mem_Iic, ← Subtype.coe_le_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨s.2.1, h⟩⟩

private lemma preimage_tentGraphEmbed_initialSegment {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    tentGraphEmbed hr ⁻¹'
      {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        (p.1 : ℝ) ∈ Set.Icc 0 x ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} =
      Set.Iic (⟨x, hx⟩ : Set.Icc (0 : ℝ) r) := by
  ext s
  simp only [Set.mem_preimage, tentGraphEmbed_apply, Set.mem_ofPred_eq, coe_iccIncl,
    Dynamics.coe_rescaledTentMapIcc, Set.mem_Icc, and_true, Set.mem_Iic, ← Subtype.coe_le_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨s.2.1, h⟩⟩

/-- Cumulative diagonal mass formula $\mu_r(\{(s, s) : 0 \le s \le x\}) =
c_r^{-1} \int_0^x \frac{s}{1 - s}\,ds$ for $r \in (0, 1)$ and $x \in [0, r]$. -/
theorem diagCoherentPart_initialSegment {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    diagCoherentPart r hr {p | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ p.2 = p.1} =
      ENNReal.ofReal ((coherentNormConst r)⁻¹ * ∫ s in (0 : ℝ)..x, s / (1 - s)) := by
  have hc_pos : 0 < coherentNormConst r := coherentNormConst_pos hr
  rw [diagCoherentPart_def,
    Measure.map_apply (measurable_diagEmbed hr) (measurableSet_diagInitialSegment x),
    preimage_diagEmbed_initialSegment hr hx,
    withDensity_apply _ measurableSet_Iic, setLIntegral_smul_measure,
    show (Set.Iic (⟨x, hx⟩ : Set.Icc (0 : ℝ) r)) =
      (Subtype.val : Set.Icc (0 : ℝ) r → ℝ) ⁻¹' Set.Icc 0 x by
      ext s
      simp only [Set.mem_Iic, ← Subtype.coe_le_coe, Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨s.2.1, h⟩, fun h ↦ h.2⟩]
  have hmeas_g : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t / (1 - t))) :=
    (measurable_id.div (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [← setLIntegral_map measurableSet_Icc hmeas_g measurable_subtype_coe,
    Dynamics.map_val_uniformIccMeasure hr.1, setLIntegral_smul_measure,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hx.2)]
  have hcont : ContinuousOn (fun t : ℝ ↦ t / (1 - t)) (Set.Icc 0 x) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
      linarith [ht.2, hx.2, hr.2]
  have hint_Icc : IntegrableOn (fun t : ℝ ↦ t / (1 - t)) (Set.Icc 0 x) volume :=
    hcont.integrableOn_Icc
  have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Icc 0 x), 0 ≤ t / (1 - t) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ div_nonneg ht.1 (by linarith [ht.2, hx.2, hr.2])
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Icc hnonneg,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]
  have hmul : ENNReal.ofReal (r / coherentNormConst r) * (ENNReal.ofReal r)⁻¹ =
      ENNReal.ofReal (coherentNormConst r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hr.1,
      ← ENNReal.ofReal_mul (div_nonneg hr.1.le hc_pos.le),
      div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hr.1.ne', one_mul]
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, hmul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]

/-- Real-valued cumulative diagonal mass formula
$\mu_r(\{(s, s) : 0 \le s \le x\}) = c_r^{-1} \int_0^x \frac{s}{1 - s}\,ds$ for $r \in (0, 1)$
and $x \in [0, r]$. -/
theorem diagCoherentPart_real_initialSegment {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    (diagCoherentPart r hr).real {p | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ p.2 = p.1} =
      (coherentNormConst r)⁻¹ * ∫ s in (0 : ℝ)..x, s / (1 - s) := by
  rw [measureReal_def, diagCoherentPart_initialSegment hr hx,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (coherentNormConst_pos hr).le)
      (intervalIntegral_div_one_sub_nonneg hr hx))]

/-- Cumulative tent-graph mass formula $\nu_r(\{(s, t_r(s)) : 0 \le s \le x\}) = c_r^{-1} x$
for $r \in (0, 1)$ and $x \in [0, r]$. -/
theorem tentCoherentPart_initialSegment_eq {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    tentCoherentPart r hr
      {p | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} =
      ENNReal.ofReal ((coherentNormConst r)⁻¹ * x) := by
  have hc_pos : 0 < coherentNormConst r := coherentNormConst_pos hr
  rw [tentCoherentPart_def,
    Measure.map_apply (measurable_tentGraphEmbed hr) (measurableSet_tentInitialSegment r x),
    preimage_tentGraphEmbed_initialSegment hr hx,
    smul_apply, smul_eq_mul, Dynamics.uniformIccMeasure_Iic hr.1 ⟨x, hx⟩,
    ← ENNReal.ofReal_mul (div_nonneg hr.1.le hc_pos.le)]
  congr 1
  field_simp [hr.1.ne', hc_pos.ne']

/-- Cumulative tent-graph mass formula in integral form
$\nu_r(\{(s, t_r(s)) : 0 \le s \le x\}) = c_r^{-1} \int_0^x 1\,ds$ for $r \in (0, 1)$ and
$x \in [0, r]$. -/
theorem tentCoherentPart_initialSegment {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    tentCoherentPart r hr
      {p | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} =
      ENNReal.ofReal ((coherentNormConst r)⁻¹ * ∫ _ in (0 : ℝ)..x, (1 : ℝ)) := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    tentCoherentPart_initialSegment_eq hr hx]

/-- Real-valued cumulative tent-graph mass formula in integral form
$\nu_r(\{(s, t_r(s)) : 0 \le s \le x\}) = c_r^{-1} \int_0^x 1\,ds$ for $r \in (0, 1)$ and
$x \in [0, r]$. -/
theorem tentCoherentPart_real_initialSegment {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    (tentCoherentPart r hr).real
      {p | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} =
      (coherentNormConst r)⁻¹ * ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
  rw [measureReal_def, tentCoherentPart_initialSegment hr hx, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (coherentNormConst_pos hr).le) hx.1)]

/-- Simplified real-valued cumulative tent-graph mass formula
$\nu_r(\{(s, t_r(s)) : 0 \le s \le x\}) = c_r^{-1} x$ for $r \in (0, 1)$ and $x \in [0, r]$. -/
theorem tentCoherentPart_real_initialSegment_eq {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc 0 r) :
    (tentCoherentPart r hr).real
      {p | (p.1 : ℝ) ∈ Set.Icc 0 x ∧ (p.2 : ℝ) = Dynamics.rescaledTentMap r (p.1 : ℝ)} =
      (coherentNormConst r)⁻¹ * x := by
  rw [tentCoherentPart_real_initialSegment hr hx, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]

/-- Total mass evaluation $\mu_r([0, 1]^2) = c_r^{-1} \int_0^r \frac{s}{1 - s}\,ds$. -/
theorem diagCoherentPart_univ {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diagCoherentPart r hr Set.univ =
      ENNReal.ofReal ((coherentNormConst r)⁻¹ * ∫ s in (0 : ℝ)..r, s / (1 - s)) := by
  have hpre : diagEmbed hr ⁻¹' (Set.univ : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) =
      diagEmbed hr ⁻¹' (diagSet r) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_univ, diagEmbed_apply, mem_diagSet_iff, coe_iccIncl,
      and_true, true_iff]
    exact s.2
  rw [← diagCoherentPart_initialSegment hr ⟨hr.1.le, le_rfl⟩, diagCoherentPart_def,
    Measure.map_apply (measurable_diagEmbed hr) MeasurableSet.univ,
    Measure.map_apply (measurable_diagEmbed hr) (measurableSet_diagInitialSegment r),
    hpre, diagSet_def]

/-- Total mass evaluation $\nu_r([0, 1]^2) = c_r^{-1} r$. -/
theorem tentCoherentPart_univ {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    tentCoherentPart r hr Set.univ = ENNReal.ofReal ((coherentNormConst r)⁻¹ * r) := by
  have hpre : tentGraphEmbed hr ⁻¹' (Set.univ : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) =
      tentGraphEmbed hr ⁻¹' (tentGraphSet r) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_univ, tentGraphEmbed_apply, mem_tentGraphSet_iff,
      coe_iccIncl, Dynamics.coe_rescaledTentMapIcc, and_true, true_iff]
    exact s.2
  rw [← tentCoherentPart_initialSegment_eq hr ⟨hr.1.le, le_rfl⟩, tentCoherentPart_def,
    Measure.map_apply (measurable_tentGraphEmbed hr) MeasurableSet.univ,
    Measure.map_apply (measurable_tentGraphEmbed hr) (measurableSet_tentInitialSegment r r),
    hpre, tentGraphSet_def]

/-- For every $r \in (0, 1)$, `ProbabilityTheory.diagCoherentPart r hr` is a finite Borel measure
on $[0, 1]^2$. -/
instance instIsFiniteMeasureDiagCoherentPart (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsFiniteMeasure (diagCoherentPart r hr) where
  measure_univ_lt_top := by
    rw [diagCoherentPart_univ hr]
    exact ENNReal.ofReal_lt_top

/-- For every $r \in (0, 1)$, `ProbabilityTheory.tentCoherentPart r hr` is a finite Borel measure
on $[0, 1]^2$. -/
instance instIsFiniteMeasureTentCoherentPart (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsFiniteMeasure (tentCoherentPart r hr) where
  measure_univ_lt_top := by
    rw [tentCoherentPart_univ hr]
    exact ENNReal.ofReal_lt_top

/-- For every $r \in (0, 1)$, $m_r = \mu_r + \nu_r$ (`ProbabilityTheory.coherentTentMeasure r hr`)
is a Borel probability measure on $[0, 1]^2$. -/
instance instIsProbabilityMeasureCoherentTentMeasure (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (coherentTentMeasure r hr) where
  measure_univ := by
    have hc_pos : 0 < coherentNormConst r := coherentNormConst_pos hr
    have hnonneg1 : 0 ≤ (coherentNormConst r)⁻¹ * ∫ s in (0 : ℝ)..r, s / (1 - s) :=
      mul_nonneg (inv_nonneg.mpr hc_pos.le)
        (intervalIntegral_div_one_sub_nonneg hr ⟨hr.1.le, le_rfl⟩)
    have hnonneg2 : 0 ≤ (coherentNormConst r)⁻¹ * ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      exact mul_nonneg (inv_nonneg.mpr hc_pos.le) hr.1.le
    have hint : IntervalIntegrable (fun s : ℝ ↦ s / (1 - s)) volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hr.1.le]
      exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        linarith [hs.2, hr.2]
    rw [coherentTentMeasure_def, add_apply, diagCoherentPart_univ hr,
      tentCoherentPart_univ hr,
      show (coherentNormConst r)⁻¹ * r =
        (coherentNormConst r)⁻¹ * ∫ _ in (0 : ℝ)..r, (1 : ℝ) by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one],
      ← ENNReal.ofReal_add hnonneg1 hnonneg2, ← mul_add,
      ← intervalIntegral.integral_add hint intervalIntegrable_const,
      coherentNormConst_eq_intervalIntegral hr, inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]

/-- For every $r \in (0, 1)$, `ProbabilityTheory.diagCoherentPart r hr` has no atoms. -/
instance instNullSingletonClassDiagCoherentPart (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    NullSingletonClass (diagCoherentPart r hr) where
  measure_singleton p := by
    rw [diagCoherentPart_def,
      Measure.map_apply (measurable_diagEmbed hr) (measurableSet_singleton p)]
    have hsub : (diagEmbed hr ⁻¹' {p}).Subsingleton :=
      Set.subsingleton_singleton.preimage (isClosedEmbedding_diagEmbed hr).injective
    have hmeas : MeasurableSet (diagEmbed hr ⁻¹' {p}) :=
      (measurableSet_singleton p).preimage (measurable_diagEmbed hr)
    rw [withDensity_apply _ hmeas,
      show (ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).restrict
        (diagEmbed hr ⁻¹' {p}) = 0 by
        rw [Measure.restrict_eq_zero, smul_apply,
          hsub.measure_zero (Dynamics.uniformIccMeasure r hr.1), smul_zero],
      lintegral_zero_measure]

/-- For every $r \in (0, 1)$, `ProbabilityTheory.tentCoherentPart r hr` has no atoms. -/
instance instNullSingletonClassTentCoherentPart (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    NullSingletonClass (tentCoherentPart r hr) where
  measure_singleton p := by
    rw [tentCoherentPart_def,
      Measure.map_apply (measurable_tentGraphEmbed hr) (measurableSet_singleton p)]
    have hsub : (tentGraphEmbed hr ⁻¹' {p}).Subsingleton :=
      Set.subsingleton_singleton.preimage (isClosedEmbedding_tentGraphEmbed hr).injective
    rw [smul_apply, hsub.measure_zero (Dynamics.uniformIccMeasure r hr.1), smul_zero]

/-- For every $r \in (0, 1)$, $m_r$ (`ProbabilityTheory.coherentTentMeasure r hr`) has no atoms. -/
instance instNullSingletonClassCoherentTentMeasure (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    NullSingletonClass (coherentTentMeasure r hr) where
  measure_singleton p := by
    rw [coherentTentMeasure_def, add_apply, measure_singleton, measure_singleton, add_zero]

end MeasuresConstruction

section SupportsAndLebesgueZero

private lemma exists_subinterval_subset_open_icc {r : ℝ} (hr : 0 < r)
    {U : Set (Set.Icc (0 : ℝ) r)} (hU : IsOpen U) {x : Set.Icc (0 : ℝ) r} (hx : x ∈ U) :
    ∃ m b : ℝ, 0 < m ∧ m < b ∧ b ≤ r ∧
      {y : Set.Icc (0 : ℝ) r | (y : ℝ) ∈ Set.Icc m b} ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let a := max (0 : ℝ) ((x : ℝ) - ε / 2)
  let b := min r ((x : ℝ) + ε / 2)
  have hab : a < b := by
    refine max_lt (lt_min hr (by linarith [x.2.1])) (lt_min ?_ (by linarith))
    linarith [x.2.2]
  refine ⟨(a + b) / 2, b, ?_, by linarith, min_le_left _ _, fun y hy ↦ hball ?_⟩
  · have ha0 : 0 ≤ a := le_max_left _ _
    linarith
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha_le : (x : ℝ) - ε / 2 ≤ a := le_max_right _ _
    have hb_le : b ≤ (x : ℝ) + ε / 2 := min_le_right _ _
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma uniformIccMeasure_subinterval_pos {r m b : ℝ} (hr : 0 < r)
    (hm0 : 0 ≤ m) (hmb : m < b) (hbr : b ≤ r) :
    0 < Dynamics.uniformIccMeasure r hr {y : Set.Icc (0 : ℝ) r | (y : ℝ) ∈ Set.Icc m b} := by
  rw [Dynamics.uniformIccMeasure_apply hr]
  have himg : Subtype.val '' {y : Set.Icc (0 : ℝ) r | (y : ℝ) ∈ Set.Icc m b} = Set.Icc m b := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨y, hy, hyt⟩ ↦ hyt ▸ hy,
      fun ⟨hmt, htb⟩ ↦ ⟨⟨t, hm0.trans hmt, htb.trans hbr⟩, ⟨hmt, htb⟩, rfl⟩⟩
  rw [himg, Real.volume_Icc]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hmb)).ne'

private lemma isOpenPosMeasure_baseParamMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (ENNReal.ofReal (r / coherentNormConst r) •
      Dynamics.uniformIccMeasure r hr.1).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨m, b, hm0, hmb, hbr, hsub⟩ := exists_subinterval_subset_open_icc hr.1 hU hx
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (div_pos hr.1 (coherentNormConst_pos hr))).ne'
      (uniformIccMeasure_subinterval_pos hr.1 hm0.le hmb hbr).ne'

private lemma isOpenPosMeasure_diagParamMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).withDensity
      (fun s : Set.Icc (0 : ℝ) r ↦
        ENNReal.ofReal ((s : ℝ) / (1 - (s : ℝ))))).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨m, b, hm0, hmb, hbr, hsub⟩ := exists_subinterval_subset_open_icc hr.1 hU hx
    let K : Set (Set.Icc (0 : ℝ) r) := {y | (y : ℝ) ∈ Set.Icc m b}
    have hK_meas : MeasurableSet K := (isClosed_Icc.preimage continuous_subtype_val).measurableSet
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
    rw [withDensity_apply _ hK_meas]
    have hbound : ∀ y ∈ K, ENNReal.ofReal m ≤ ENNReal.ofReal ((y : ℝ) / (1 - (y : ℝ))) := by
      intro y hy
      refine ENNReal.ofReal_le_ofReal ?_
      have hy1 : 0 < 1 - (y : ℝ) := by linarith [y.2.2, hr.2]
      have hy_le1 : 1 - (y : ℝ) ≤ 1 := by linarith [y.2.1]
      calc m = m / 1 := (div_one m).symm
        _ ≤ (y : ℝ) / 1 := by gcongr; exact hy.1
        _ ≤ (y : ℝ) / (1 - (y : ℝ)) :=
          div_le_div_of_nonneg_left (hm0.le.trans hy.1) hy1 hy_le1
    have hle : ∫⁻ _ in K, ENNReal.ofReal m
        ∂(ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1) ≤
        ∫⁻ y in K, ENNReal.ofReal ((y : ℝ) / (1 - (y : ℝ)))
        ∂(ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1) :=
      setLIntegral_mono measurable_diagParamDensity hbound
    refine lt_of_lt_of_le ?_ hle
    rw [setLIntegral_const, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm0).ne'
      (ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (div_pos hr.1 (coherentNormConst_pos hr))).ne'
        (uniformIccMeasure_subinterval_pos hr.1 hm0.le hmb hbr).ne').ne'

private lemma support_map_of_isClosedEmbedding {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] {f : X → Y}
    (hf : IsClosedEmbedding f) :
    (μ.map f).support = Set.range f := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed hf.isClosed_range ?_
    rw [mem_ae_iff, Measure.map_apply hf.continuous.measurable
      hf.isClosed_range.isOpen_compl.measurableSet, Set.preimage_compl, Set.preimage_range,
      Set.compl_univ, measure_empty]
  · rintro _ ⟨s, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro V hV
    obtain ⟨W, hWV, hW_open, hfsW⟩ := mem_nhds_iff.mp hV
    refine lt_of_lt_of_le ?_ (measure_mono hWV)
    rw [Measure.map_apply hf.continuous.measurable hW_open.measurableSet]
    exact (hW_open.preimage hf.continuous).measure_pos μ ⟨s, hfsW⟩

/-- For every $r \in (0, 1)$, the topological support of $\mu_r$
(`ProbabilityTheory.diagCoherentPart r hr`) is $\Delta_r$ (`ProbabilityTheory.diagSet r`). -/
theorem support_diagCoherentPart {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (diagCoherentPart r hr).support = diagSet r := by
  have := isOpenPosMeasure_diagParamMeasure hr
  rw [diagCoherentPart_def, support_map_of_isClosedEmbedding _ (isClosedEmbedding_diagEmbed hr),
    range_diagEmbed hr]

/-- For every $r \in (0, 1)$, the topological support of $\nu_r$
(`ProbabilityTheory.tentCoherentPart r hr`) is $\Gamma_r$ (`ProbabilityTheory.tentGraphSet r`). -/
theorem support_tentCoherentPart {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (tentCoherentPart r hr).support = tentGraphSet r := by
  have := isOpenPosMeasure_baseParamMeasure hr
  rw [tentCoherentPart_def,
    support_map_of_isClosedEmbedding _ (isClosedEmbedding_tentGraphEmbed hr),
    range_tentGraphEmbed hr]

/-- For every $r \in (0, 1)$, the topological support of $m_r = \mu_r + \nu_r$
(`ProbabilityTheory.coherentTentMeasure r hr`) is $\Delta_r \cup \Gamma_r$. -/
theorem support_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (coherentTentMeasure r hr).support = diagSet r ∪ tentGraphSet r := by
  rw [coherentTentMeasure_def, Measure.support_add, support_diagCoherentPart hr,
    support_tentCoherentPart hr]

private lemma not_countable_Icc_of_pos {r : ℝ} (hr : 0 < r) :
    ¬ (Set.Icc (0 : ℝ) r).Countable := by
  intro hcnt
  have h0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) r) = 0 := hcnt.measure_zero volume
  rw [Real.volume_Icc, sub_zero] at h0
  exact (ENNReal.ofReal_pos.mpr hr).ne' h0

/-- For every $r \in (0, 1)$, the diagonal segment $\Delta_r$ is uncountable. -/
theorem not_countable_diagSet {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (diagSet r).Countable := by
  intro hcnt
  refine not_countable_Icc_of_pos hr.1 (Set.Countable.mono ?_
    (hcnt.image (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (p.1 : ℝ))))
  intro x hx
  have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hr.2.le⟩
  exact ⟨(⟨x, hx1⟩, ⟨x, hx1⟩), ⟨hx, rfl⟩, rfl⟩

/-- For every $r \in (0, 1)$, the rescaled tent-map graph $\Gamma_r$ is uncountable. -/
theorem not_countable_tentGraphSet {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (tentGraphSet r).Countable := by
  intro hcnt
  refine not_countable_Icc_of_pos hr.1 (Set.Countable.mono ?_
    (hcnt.image (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (p.1 : ℝ))))
  intro x hx
  have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hr.2.le⟩
  have htx : Dynamics.rescaledTentMap r x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Dynamics.mapsTo_rescaledTentMap_Icc hr.1.le hx).1,
      (Dynamics.mapsTo_rescaledTentMap_Icc hr.1.le hx).2.trans hr.2.le⟩
  exact ⟨(⟨x, hx1⟩, ⟨Dynamics.rescaledTentMap r x, htx⟩), ⟨hx, rfl⟩, rfl⟩

/-- For every $r \in (0, 1)$, the support of $m_r$ (`ProbabilityTheory.coherentTentMeasure r hr`)
is uncountable. -/
theorem not_countable_support_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (coherentTentMeasure r hr).support.Countable := by
  rw [support_coherentTentMeasure hr]
  exact fun hcnt ↦ not_countable_diagSet hr (hcnt.mono Set.subset_union_left)

private lemma volume_continuous_graph_eq_zero {g : ℝ → ℝ} (hg : Continuous g) :
    (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.2 = g q.1} = 0 := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 = g q.1} :=
    (isClosed_eq continuous_snd (hg.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.2 = g q.1}) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.2 = g q.1} = {g x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [hpre, measure_singleton]
  simp only [hslice, lintegral_const, zero_mul]

/-- The diagonal segment $\Delta_r$ has Lebesgue measure zero on $[0, 1]^2$. -/
theorem volume_diagSet (r : ℝ) :
    (volume : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) (diagSet r) = 0 := by
  have : NullSingletonClass (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
    rw [← Dynamics.uniformIccMeasure_one]
    infer_instance
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_diagSet r)]
  have hslice : ∀ x : Set.Icc (0 : ℝ) 1,
      (volume : Measure (Set.Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' diagSet r) = 0 := by
    intro x
    have hsub : (Prod.mk x ⁻¹' diagSet r).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
      hy₁.2.trans hy₂.2.symm
    exact hsub.measure_zero volume
  simp only [hslice, lintegral_const, zero_mul]

/-- The tent graph $\Gamma_r$ has Lebesgue measure zero on $[0, 1]^2$. -/
theorem volume_tentGraphSet (r : ℝ) :
    (volume : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) (tentGraphSet r) = 0 := by
  have : NullSingletonClass (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
    rw [← Dynamics.uniformIccMeasure_one]
    infer_instance
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_tentGraphSet r)]
  have hslice : ∀ x : Set.Icc (0 : ℝ) 1,
      (volume : Measure (Set.Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' tentGraphSet r) = 0 := by
    intro x
    have hsub : (Prod.mk x ⁻¹' tentGraphSet r).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
      Subtype.ext (hy₁.2.trans hy₂.2.symm)
    exact hsub.measure_zero volume
  simp only [hslice, lintegral_const, zero_mul]

/-- For every $r \in (0, 1)$, the support of $m_r$ (`ProbabilityTheory.coherentTentMeasure r hr`)
has Lebesgue measure zero on $[0, 1]^2$. -/
theorem volume_support_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (volume : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))
      (coherentTentMeasure r hr).support = 0 := by
  rw [support_coherentTentMeasure hr]
  exact measure_union_null (volume_diagSet r) (volume_tentGraphSet r)

/-- For every $r \in (0, 1)$, the image of the support of $m_r$ in $\mathbb{R}^2$ has
two-dimensional Lebesgue measure zero. -/
theorem volume_image_support_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (volume : Measure (ℝ × ℝ))
      ((Prod.map Subtype.val Subtype.val) '' (coherentTentMeasure r hr).support) = 0 := by
  rw [support_coherentTentMeasure hr, Set.image_union]
  refine measure_union_null ?_ ?_
  · refine measure_mono_null ?_ (volume_continuous_graph_eq_zero continuous_id)
    rintro _ ⟨p, hp, rfl⟩
    exact congrArg Subtype.val hp.2
  · refine measure_mono_null ?_
      (volume_continuous_graph_eq_zero (Dynamics.continuous_rescaledTentMap r))
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2

end SupportsAndLebesgueZero

section ConcentrationHelpers

private lemma measure_eq_inter_of_compl_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) (hnull : μ Sᶜ = 0) (E : Set X) :
    μ E = μ (E ∩ S) := by
  conv_lhs =>
    rw [← measure_inter_add_sdiff E hS, measure_mono_null (Set.sdiff_subset_compl _ _) hnull,
      add_zero]

/-- `ProbabilityTheory.diagCoherentPart r hr` assigns measure zero to the complement of
`ProbabilityTheory.diagSet r`. -/
theorem diagCoherentPart_compl_diagSet {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diagCoherentPart r hr (diagSet r)ᶜ = 0 := by
  rw [diagCoherentPart_def,
    Measure.map_apply (measurable_diagEmbed hr) (measurableSet_diagSet r).compl,
    ← range_diagEmbed hr, Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty]

/-- `ProbabilityTheory.tentCoherentPart r hr` assigns measure zero to the complement of
`ProbabilityTheory.tentGraphSet r`. -/
theorem tentCoherentPart_compl_tentGraphSet {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    tentCoherentPart r hr (tentGraphSet r)ᶜ = 0 := by
  rw [tentCoherentPart_def,
    Measure.map_apply (measurable_tentGraphEmbed hr) (measurableSet_tentGraphSet r).compl,
    ← range_tentGraphEmbed hr, Set.preimage_compl, Set.preimage_range, Set.compl_univ,
    measure_empty]

/-- The support of a Borel measure $\pi$ on $[0, 1]^2$ is contained in $\Delta_r$ if and only if
$\pi(\Delta_r^c) = 0$. -/
theorem support_subset_diagSet_iff {r : ℝ}
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    π.support ⊆ diagSet r ↔ π (diagSet r)ᶜ = 0 :=
  ⟨fun hsub ↦ measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support,
    fun hnull ↦ Measure.support_subset_of_isClosed (isClosed_diagSet r) hnull⟩

/-- The support of a Borel measure $\pi$ on $[0, 1]^2$ is contained in $\Gamma_r$ if and only if
$\pi(\Gamma_r^c) = 0$. -/
theorem support_subset_tentGraphSet_iff {r : ℝ}
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} :
    π.support ⊆ tentGraphSet r ↔ π (tentGraphSet r)ᶜ = 0 :=
  ⟨fun hsub ↦ measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support,
    fun hnull ↦ Measure.support_subset_of_isClosed (isClosed_tentGraphSet r) hnull⟩

/-- If $\pi \le \mu_r$, then $\pi(\Delta_r^c) = 0$. -/
theorem compl_diagSet_eq_zero_of_le_diagCoherentPart {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π ≤ diagCoherentPart r hr) :
    π (diagSet r)ᶜ = 0 :=
  nonpos_iff_eq_zero.mp ((hπ (diagSet r)ᶜ).trans_eq (diagCoherentPart_compl_diagSet hr))

/-- If $\pi \le \mu_r$, then $\mathrm{supp}(\pi) \subseteq \Delta_r$. -/
theorem support_subset_diagSet_of_le_diagCoherentPart {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π ≤ diagCoherentPart r hr) :
    π.support ⊆ diagSet r :=
  support_subset_diagSet_iff.mpr (compl_diagSet_eq_zero_of_le_diagCoherentPart hr hπ)

/-- If $\pi \le \nu_r$, then $\pi(\Gamma_r^c) = 0$. -/
theorem compl_tentGraphSet_eq_zero_of_le_tentCoherentPart {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π ≤ tentCoherentPart r hr) :
    π (tentGraphSet r)ᶜ = 0 :=
  nonpos_iff_eq_zero.mp ((hπ (tentGraphSet r)ᶜ).trans_eq (tentCoherentPart_compl_tentGraphSet hr))

/-- If $\pi \le \nu_r$, then $\mathrm{supp}(\pi) \subseteq \Gamma_r$. -/
theorem support_subset_tentGraphSet_of_le_tentCoherentPart {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π ≤ tentCoherentPart r hr) :
    π.support ⊆ tentGraphSet r :=
  support_subset_tentGraphSet_iff.mpr (compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr hπ)

/-- Any Borel measure $\pi$ on $[0, 1]^2$ concentrated on $\Delta_r$ has identical marginals
$\pi^x = \pi^y$. -/
theorem fst_eq_snd_of_compl_diagSet_eq_zero {r : ℝ}
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (diagSet r)ᶜ = 0) :
    π.fst = π.snd := by
  ext A hA
  rw [Measure.fst_apply hA, Measure.snd_apply hA,
    measure_eq_inter_of_compl_eq_zero (measurableSet_diagSet r) hπ (Prod.fst ⁻¹' A),
    measure_eq_inter_of_compl_eq_zero (measurableSet_diagSet r) hπ (Prod.snd ⁻¹' A)]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_diagSet_iff, and_congr_left_iff]
  rintro ⟨_, hp2⟩
  rw [hp2]

/-- If $\pi$ is concentrated on $\Delta_r$ ($r \le 1$), its first marginal assigns measure zero to
the complement of $[0, r]$ inside $[0, 1]$. -/
theorem fst_compl_range_iccIncl_of_compl_diagSet_eq_zero {r : ℝ} (hr : r ≤ 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (diagSet r)ᶜ = 0) :
    π.fst (Set.range (iccIncl hr))ᶜ = 0 := by
  rw [Measure.fst_apply (isClosedEmbedding_iccIncl hr).isClosed_range.measurableSet.compl]
  refine measure_mono_null ?_ hπ
  intro p hp hdiag
  rw [Set.mem_preimage, range_iccIncl hr, Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
  exact hp hdiag.1.2

private lemma apply_eq_fst_diag_of_compl_diagSet_eq_zero {r : ℝ}
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (diagSet r)ᶜ = 0)
    {E : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hE : MeasurableSet E) :
    π E = π.fst ((fun x : Set.Icc (0 : ℝ) 1 ↦ (x, x)) ⁻¹' E) := by
  have hmeas_diag : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x, x)) :=
    measurable_id.prodMk measurable_id
  rw [Measure.fst_apply (hE.preimage hmeas_diag),
    measure_eq_inter_of_compl_eq_zero (measurableSet_diagSet r) hπ E,
    measure_eq_inter_of_compl_eq_zero (measurableSet_diagSet r) hπ
      (Prod.fst ⁻¹' ((fun x : Set.Icc (0 : ℝ) 1 ↦ (x, x)) ⁻¹' E))]
  congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_diagSet_iff, Set.mem_preimage, and_congr_left_iff]
  rintro ⟨_, rfl⟩
  rfl

/-- Two Borel measures $\pi_1, \pi_2$ concentrated on $\Delta_r$ satisfy $\pi_1 = c \cdot \pi_2$
whenever their first marginals satisfy $\pi_1^x = c \cdot \pi_2^x$. -/
theorem eq_smul_of_compl_diagSet_eq_zero {r : ℝ}
    {π₁ π₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} {c : ℝ≥0∞}
    (hπ₁ : π₁ (diagSet r)ᶜ = 0) (hπ₂ : π₂ (diagSet r)ᶜ = 0) (hfst : π₁.fst = c • π₂.fst) :
    π₁ = c • π₂ := by
  ext E hE
  rw [apply_eq_fst_diag_of_compl_diagSet_eq_zero hπ₁ hE, hfst, smul_apply,
    ← apply_eq_fst_diag_of_compl_diagSet_eq_zero hπ₂ hE, smul_apply]

/-- Two Borel measures $\pi_1, \pi_2$ concentrated on $\Delta_r$ with identical first marginals
are equal. -/
theorem eq_of_compl_diagSet_eq_zero {r : ℝ}
    {π₁ π₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hπ₁ : π₁ (diagSet r)ᶜ = 0) (hπ₂ : π₂ (diagSet r)ᶜ = 0) (hfst : π₁.fst = π₂.fst) :
    π₁ = π₂ := by
  simpa using eq_smul_of_compl_diagSet_eq_zero (c := 1) hπ₁ hπ₂ (by simpa using hfst)

/-- Any Borel measure $\pi$ concentrated on $\Gamma_r$ assigns measure zero to the complement of
$[0, r]^2$ inside $[0, 1]^2$. -/
theorem compl_prod_Iic_eq_zero_of_compl_tentGraphSet_eq_zero {r : ℝ}
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0) :
    π {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}ᶜ = 0 := by
  refine measure_mono_null ?_ hπ
  intro p hp htent
  refine hp ⟨htent.1.2, ?_⟩
  rw [htent.2]
  exact (Dynamics.mapsTo_rescaledTentMap_Icc (htent.1.1.trans htent.1.2) htent.1).2

/-- If $\pi$ is concentrated on $\Gamma_r$ ($r \le 1$), its first marginal assigns measure zero to
the complement of $[0, r]$ inside $[0, 1]$. -/
theorem fst_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero {r : ℝ} (hr : r ≤ 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0) :
    π.fst (Set.range (iccIncl hr))ᶜ = 0 := by
  rw [Measure.fst_apply (isClosedEmbedding_iccIncl hr).isClosed_range.measurableSet.compl]
  refine measure_mono_null ?_ (compl_prod_Iic_eq_zero_of_compl_tentGraphSet_eq_zero hπ)
  intro p hp hle
  rw [Set.mem_preimage, range_iccIncl hr, Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
  exact hp hle.1

/-- If $\pi$ is concentrated on $\Gamma_r$ ($r \le 1$), its second marginal assigns measure zero to
the complement of $[0, r]$ inside $[0, 1]$. -/
theorem snd_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero {r : ℝ} (hr : r ≤ 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0) :
    π.snd (Set.range (iccIncl hr))ᶜ = 0 := by
  rw [Measure.snd_apply (isClosedEmbedding_iccIncl hr).isClosed_range.measurableSet.compl]
  refine measure_mono_null ?_ (compl_prod_Iic_eq_zero_of_compl_tentGraphSet_eq_zero hπ)
  intro p hp hle
  rw [Set.mem_preimage, range_iccIncl hr, Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
  exact hp hle.2

/-- If $\pi$ is concentrated on $\Gamma_r$ ($r \le 1$), its total mass $\pi([0, 1]^2)$ equals the
mass of $[0, r]$ under the comap of $\pi^x$ along `iccIncl hr`. -/
theorem measure_univ_eq_comap_fst_univ_of_compl_tentGraphSet_eq_zero {r : ℝ} (hr : r ≤ 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0) :
    π Set.univ = (π.fst.comap (iccIncl hr)) Set.univ := by
  rw [(measurableEmbedding_iccIncl hr).comap_apply, Set.image_univ, ← π.fst_univ,
    measure_eq_inter_of_compl_eq_zero (isClosedEmbedding_iccIncl hr).isClosed_range.measurableSet
      (fst_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero hr hπ),
    Set.univ_inter]

/-- Preimage marginal identity $\pi^y(A) = \pi^x(t_r^{-1}(A))$ on $[0, r]$ for any Borel measure
$\pi$ on $[0, 1]^2$ concentrated on $\Gamma_r$ ($r \in (0, 1)$). -/
theorem comap_snd_eq_comap_fst_preimage_of_compl_tentGraphSet_eq_zero
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0)
    {A : Set (Set.Icc (0 : ℝ) r)} (hA : MeasurableSet A) :
    π.snd.comap (iccIncl hr.2.le) A =
      π.fst.comap (iccIncl hr.2.le) (Dynamics.rescaledTentMapIcc r hr.1.le ⁻¹' A) := by
  have he := measurableEmbedding_iccIncl hr.2.le
  have hpreA : MeasurableSet (Dynamics.rescaledTentMapIcc r hr.1.le ⁻¹' A) :=
    hA.preimage (Dynamics.measurable_rescaledTentMapIcc hr.1.le)
  rw [he.comap_apply, he.comap_apply,
    Measure.snd_apply (he.measurableSet_image.mpr hA),
    Measure.fst_apply (he.measurableSet_image.mpr hpreA),
    measure_eq_inter_of_compl_eq_zero (measurableSet_tentGraphSet r) hπ
      (Prod.snd ⁻¹' (iccIncl hr.2.le '' A)),
    measure_eq_inter_of_compl_eq_zero (measurableSet_tentGraphSet r) hπ
      (Prod.fst ⁻¹' (iccIncl hr.2.le '' (Dynamics.rescaledTentMapIcc r hr.1.le ⁻¹' A)))]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_tentGraphSet_iff, and_congr_left_iff]
  rintro ⟨hp1, hp2⟩
  refine ⟨fun hpA ↦ ?_, fun hpB ↦ ?_⟩
  · obtain ⟨y, hyA, hy_eq⟩ := hpA
    refine ⟨⟨(p.1 : ℝ), hp1⟩, ?_, Subtype.ext rfl⟩
    have htr_eq : Dynamics.rescaledTentMapIcc r hr.1.le ⟨(p.1 : ℝ), hp1⟩ = y := by
      refine Subtype.ext ?_
      rw [Dynamics.coe_rescaledTentMapIcc, ← hp2, ← hy_eq, coe_iccIncl]
    rwa [Set.mem_preimage, htr_eq]
  · obtain ⟨x, hxB, hx_eq⟩ := hpB
    refine ⟨Dynamics.rescaledTentMapIcc r hr.1.le x, hxB, Subtype.ext ?_⟩
    rw [coe_iccIncl, Dynamics.coe_rescaledTentMapIcc, hp2, ← hx_eq, coe_iccIncl]

/-- If a Borel measure $\pi$ on $[0, 1]^2$ is concentrated on $\Gamma_r$ ($r \in (0, 1)$) and has
symmetric marginals $\pi^x = \pi^y$, then the restricted marginal on $[0, r]$ is invariant under
`Dynamics.rescaledTentMapIcc r hr.1.le`. -/
theorem measurePreserving_rescaledTentMapIcc_of_compl_tentGraphSet_eq_zero
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0)
    (hfst_snd : π.fst = π.snd) :
    MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le)
      (π.fst.comap (iccIncl hr.2.le)) (π.fst.comap (iccIncl hr.2.le)) := by
  rw [Dynamics.measurePreserving_icc_iff_forall_measurableSet_preimage
    (Dynamics.measurable_rescaledTentMapIcc hr.1.le)]
  intro A hA
  rw [← comap_snd_eq_comap_fst_preimage_of_compl_tentGraphSet_eq_zero hr hπ hA, hfst_snd]

private noncomputable def clampedTentGraphMap (r : ℝ) (x : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  (x, ⟨max 0 (min 1 (Dynamics.rescaledTentMap r (x : ℝ))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)

private lemma measurable_clampedTentGraphMap (r : ℝ) :
    Measurable (clampedTentGraphMap r) := by
  refine measurable_id.prodMk (Continuous.measurable (Continuous.subtype_mk ?_ _))
  exact continuous_const.max
    (continuous_const.min ((Dynamics.continuous_rescaledTentMap r).comp continuous_subtype_val))

private lemma apply_eq_fst_clamped_of_compl_tentGraphSet_eq_zero {r : ℝ}
    {π : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hπ : π (tentGraphSet r)ᶜ = 0)
    {E : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} (hE : MeasurableSet E) :
    π E = π.fst (clampedTentGraphMap r ⁻¹' E) := by
  rw [Measure.fst_apply (hE.preimage (measurable_clampedTentGraphMap r)),
    measure_eq_inter_of_compl_eq_zero (measurableSet_tentGraphSet r) hπ E,
    measure_eq_inter_of_compl_eq_zero (measurableSet_tentGraphSet r) hπ
      (Prod.fst ⁻¹' (clampedTentGraphMap r ⁻¹' E))]
  congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_tentGraphSet_iff, Set.mem_preimage, and_congr_left_iff]
  rintro ⟨_, hy⟩
  have hclamp : clampedTentGraphMap r x = (x, y) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change max 0 (min 1 (Dynamics.rescaledTentMap r (x : ℝ))) = (y : ℝ)
    rw [← hy, min_eq_right y.2.2, max_eq_right y.2.1]
  rw [hclamp]

/-- Two Borel measures $\pi_1, \pi_2$ concentrated on $\Gamma_r$ satisfy $\pi_1 = c \cdot \pi_2$
whenever their first marginals satisfy $\pi_1^x = c \cdot \pi_2^x$. -/
theorem eq_smul_of_compl_tentGraphSet_eq_zero {r : ℝ}
    {π₁ π₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} {c : ℝ≥0∞}
    (hπ₁ : π₁ (tentGraphSet r)ᶜ = 0) (hπ₂ : π₂ (tentGraphSet r)ᶜ = 0)
    (hfst : π₁.fst = c • π₂.fst) :
    π₁ = c • π₂ := by
  ext E hE
  rw [apply_eq_fst_clamped_of_compl_tentGraphSet_eq_zero hπ₁ hE, hfst, smul_apply,
    ← apply_eq_fst_clamped_of_compl_tentGraphSet_eq_zero hπ₂ hE, smul_apply]

/-- Two Borel measures $\pi_1, \pi_2$ concentrated on $\Gamma_r$ with identical first marginals
are equal. -/
theorem eq_of_compl_tentGraphSet_eq_zero {r : ℝ}
    {π₁ π₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hπ₁ : π₁ (tentGraphSet r)ᶜ = 0) (hπ₂ : π₂ (tentGraphSet r)ᶜ = 0)
    (hfst : π₁.fst = π₂.fst) :
    π₁ = π₂ := by
  simpa using eq_smul_of_compl_tentGraphSet_eq_zero (c := 1) hπ₁ hπ₂ (by simpa using hfst)

end ConcentrationHelpers

section MarginalsAndBounds

/-- Marginal symmetry $\mu_r^x = \mu_r^y$ of `ProbabilityTheory.diagCoherentPart`. -/
theorem diagCoherentPart_fst_eq_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (diagCoherentPart r hr).fst = (diagCoherentPart r hr).snd :=
  fst_eq_snd_of_compl_diagSet_eq_zero (diagCoherentPart_compl_diagSet hr)

/-- Explicit formula $\nu_r^x = (r / c_r) \cdot \mathcal{U}(r)$ (pushed forward to $[0, 1]$) for
the first marginal of `ProbabilityTheory.tentCoherentPart`. -/
theorem tentCoherentPart_fst_eq_smul_map_uniformIccMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (tentCoherentPart r hr).fst =
      ENNReal.ofReal (r / coherentNormConst r) •
        (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) := by
  rw [tentCoherentPart_def, Measure.fst,
    Measure.map_map measurable_fst (measurable_tentGraphEmbed hr),
    show Prod.fst ∘ tentGraphEmbed hr = iccIncl hr.2.le from rfl,
    Measure.map_smul _ (measurable_iccIncl hr.2.le).aemeasurable]

/-- Marginal symmetry $\nu_r^x = \nu_r^y$ of `ProbabilityTheory.tentCoherentPart`. -/
theorem tentCoherentPart_fst_eq_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (tentCoherentPart r hr).fst = (tentCoherentPart r hr).snd := by
  rw [tentCoherentPart_fst_eq_smul_map_uniformIccMeasure hr, Measure.snd, tentCoherentPart_def,
    Measure.map_map measurable_snd (measurable_tentGraphEmbed hr),
    show (Prod.snd ∘ tentGraphEmbed hr) =
      iccIncl hr.2.le ∘ Dynamics.rescaledTentMapIcc r hr.1.le from rfl,
    Measure.map_smul _ ((measurable_iccIncl hr.2.le).comp
      (Dynamics.measurable_rescaledTentMapIcc hr.1.le)).aemeasurable,
    ← Measure.map_map (measurable_iccIncl hr.2.le)
      (Dynamics.measurable_rescaledTentMapIcc hr.1.le),
    (Dynamics.measurePreserving_rescaledTentMapIcc_uniform hr.1).map_eq]

/-- Marginal symmetry $m_r^x = m_r^y$ of `ProbabilityTheory.coherentTentMeasure`. -/
theorem coherentTentMeasure_fst_eq_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (coherentTentMeasure r hr).fst = (coherentTentMeasure r hr).snd := by
  rw [coherentTentMeasure_def, Measure.fst_add, Measure.snd_add,
    diagCoherentPart_fst_eq_snd hr, tentCoherentPart_fst_eq_snd hr]

/-- Rescaled marginal identity $(c_r / r) \cdot \nu_r^x = \mathcal{U}(r)$ on $[0, 1]$ via
pushforward along `iccIncl hr.2.le`. -/
theorem smul_tentCoherentPart_fst_eq_map_uniformIccMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (coherentNormConst r / r) • (tentCoherentPart r hr).fst =
      (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) := by
  have hc_pos : 0 < coherentNormConst r := coherentNormConst_pos hr
  rw [tentCoherentPart_fst_eq_smul_map_uniformIccMeasure hr, smul_smul,
    ← ENNReal.ofReal_mul (div_nonneg hc_pos.le hr.1.le),
    div_mul_div_cancel₀ hr.1.ne', div_self hc_pos.ne', ENNReal.ofReal_one, one_smul]

/-- Explicit formula $\nu_r^x = (r / c_r) \cdot \mathcal{U}(r)$ on $[0, r]$ via comap along
`iccIncl hr.2.le`. -/
theorem comap_tentCoherentPart_fst_eq_smul_uniformIccMeasure {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (tentCoherentPart r hr).fst.comap (iccIncl hr.2.le) =
      ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1 := by
  have he := measurableEmbedding_iccIncl hr.2.le
  ext A hA
  rw [he.comap_apply, tentCoherentPart_fst_eq_smul_map_uniformIccMeasure hr,
    smul_apply, he.map_apply, Set.preimage_image_eq _ he.injective, smul_apply]

/-- Rescaled marginal identity $(c_r / r) \cdot \nu_r^x = \mathcal{U}(r)$ directly on $[0, r]$
via comap along `iccIncl hr.2.le`. -/
theorem smul_comap_tentCoherentPart_fst_eq_uniformIccMeasure {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (coherentNormConst r / r) •
      (tentCoherentPart r hr).fst.comap (iccIncl hr.2.le) =
      Dynamics.uniformIccMeasure r hr.1 := by
  have hc_pos : 0 < coherentNormConst r := coherentNormConst_pos hr
  rw [comap_tentCoherentPart_fst_eq_smul_uniformIccMeasure hr, smul_smul,
    ← ENNReal.ofReal_mul (div_nonneg hc_pos.le hr.1.le),
    div_mul_div_cancel₀ hr.1.ne', div_self hc_pos.ne', ENNReal.ofReal_one, one_smul]

private lemma diagCoherentPart_fst_eq_map {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (diagCoherentPart r hr).fst =
      (((ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1).withDensity
        (fun s : Set.Icc (0 : ℝ) r ↦ ENNReal.ofReal ((s : ℝ) / (1 - (s : ℝ)))))).map
        (iccIncl hr.2.le) := by
  rw [diagCoherentPart_def, Measure.fst,
    Measure.map_map measurable_fst (measurable_diagEmbed hr),
    show Prod.fst ∘ diagEmbed hr = iccIncl hr.2.le from rfl]

/-- Lebesgue-integral weight identity $\int_A (1 - x)\,d\mu_r^x = \int_A x\,d\nu_r^x$ for every
Borel subset $A \subseteq [0, 1]$ and $r \in (0, 1)$. -/
theorem setLIntegral_one_sub_diagCoherentPart_fst {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂(diagCoherentPart r hr).fst =
      ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(tentCoherentPart r hr).fst := by
  have hm1 : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (1 - (x : ℝ))) :=
    (measurable_const.sub measurable_subtype_coe).ennreal_ofReal
  have hm1' : Measurable (fun s : Set.Icc (0 : ℝ) r ↦
      ENNReal.ofReal (1 - (iccIncl hr.2.le s : ℝ))) :=
    hm1.comp (measurable_iccIncl hr.2.le)
  have hm2 : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (x : ℝ)) :=
    measurable_subtype_coe.ennreal_ofReal
  rw [diagCoherentPart_fst_eq_map hr,
    setLIntegral_map hA hm1 (measurable_iccIncl hr.2.le),
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_diagParamDensity hm1'
      (hA.preimage (measurable_iccIncl hr.2.le)),
    tentCoherentPart_fst_eq_smul_map_uniformIccMeasure hr,
    ← Measure.map_smul _ (measurable_iccIncl hr.2.le).aemeasurable,
    setLIntegral_map hA hm2 (measurable_iccIncl hr.2.le)]
  refine setLIntegral_congr_fun (hA.preimage (measurable_iccIncl hr.2.le)) fun s _ ↦ ?_
  have hs1 : 0 < 1 - (s : ℝ) := by linarith [s.2.2, hr.2]
  change ENNReal.ofReal ((s : ℝ) / (1 - (s : ℝ))) *
    ENNReal.ofReal (1 - (iccIncl hr.2.le s : ℝ)) = ENNReal.ofReal (iccIncl hr.2.le s : ℝ)
  rw [coe_iccIncl, ← ENNReal.ofReal_mul (div_nonneg s.2.1 hs1.le),
    div_mul_cancel₀ (s : ℝ) hs1.ne']

/-- Lebesgue-integral weight identity $\int_A (1 - y)\,d\mu_r^y = \int_A y\,d\nu_r^y$ for the
second marginals of $\mu_r$ and $\nu_r$ on $[0, 1]$. -/
theorem setLIntegral_one_sub_diagCoherentPart_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫⁻ y in A, ENNReal.ofReal (1 - (y : ℝ)) ∂(diagCoherentPart r hr).snd =
      ∫⁻ y in A, ENNReal.ofReal (y : ℝ) ∂(tentCoherentPart r hr).snd := by
  rw [← diagCoherentPart_fst_eq_snd hr, ← tentCoherentPart_fst_eq_snd hr,
    setLIntegral_one_sub_diagCoherentPart_fst hr hA]

/-- Bochner-integral weight identity $\int_A (1 - x)\,d\mu_r^x = \int_A x\,d\nu_r^x$ for every
Borel subset $A \subseteq [0, 1]$ and $r \in (0, 1)$. -/
theorem setIntegral_one_sub_diagCoherentPart_fst {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ x in A, (1 - (x : ℝ)) ∂(diagCoherentPart r hr).fst =
      ∫ x in A, (x : ℝ) ∂(tentCoherentPart r hr).fst := by
  have h1_nn : 0 ≤ᵐ[(diagCoherentPart r hr).fst.restrict A]
      fun x : Set.Icc (0 : ℝ) 1 ↦ 1 - (x : ℝ) :=
    Eventually.of_forall fun x ↦ sub_nonneg.mpr x.2.2
  have h2_nn : 0 ≤ᵐ[(tentCoherentPart r hr).fst.restrict A]
      fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) :=
    Eventually.of_forall fun x ↦ x.2.1
  rw [integral_eq_lintegral_of_nonneg_ae h1_nn
      (continuous_const.sub continuous_subtype_val).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h2_nn continuous_subtype_val.aestronglyMeasurable,
    setLIntegral_one_sub_diagCoherentPart_fst hr hA]

/-- Bochner-integral weight identity $\int_A (1 - y)\,d\mu_r^y = \int_A y\,d\nu_r^y$ for the
second marginals of $\mu_r$ and $\nu_r$ on $[0, 1]$. -/
theorem setIntegral_one_sub_diagCoherentPart_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ y in A, (1 - (y : ℝ)) ∂(diagCoherentPart r hr).snd =
      ∫ y in A, (y : ℝ) ∂(tentCoherentPart r hr).snd := by
  rw [← diagCoherentPart_fst_eq_snd hr, ← tentCoherentPart_fst_eq_snd hr,
    setIntegral_one_sub_diagCoherentPart_fst hr hA]

/-- Cumulative first-marginal mass $\mu_r^x([0, s]) = c_r^{-1} \int_0^s \frac{z}{1 - z}\,dz$
for $r \in (0, 1)$ and $s \in [0, r]$. -/
theorem diagCoherentPart_fst_Iic {r s : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Icc 0 r) :
    (diagCoherentPart r hr).fst {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s} =
      ENNReal.ofReal ((coherentNormConst r)⁻¹ * ∫ z in (0 : ℝ)..s, z / (1 - z)) := by
  have hmeas : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  rw [Measure.fst_apply hmeas, ← diagCoherentPart_initialSegment hr hs,
    measure_eq_inter_of_compl_eq_zero (measurableSet_diagSet r) (diagCoherentPart_compl_diagSet hr)
      (Prod.fst ⁻¹' {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s}),
    measure_eq_inter_of_compl_eq_zero (measurableSet_diagSet r) (diagCoherentPart_compl_diagSet hr)
      {p | (p.1 : ℝ) ∈ Set.Icc 0 s ∧ p.2 = p.1}]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, mem_diagSet_iff, Set.mem_Icc,
    and_congr_left_iff]
  rintro ⟨⟨hp0, _⟩, hp2⟩
  exact ⟨fun hps ↦ ⟨⟨hp0, hps⟩, hp2⟩, fun ⟨⟨_, hps⟩, _⟩ ↦ hps⟩

/-- Evaluation of $(c r) \cdot \mathcal{U}(r)$ (pushed forward along `iccIncl hr.2.le`) on the
initial subinterval $\{x \in [0, 1] : x \le s\}$, yielding $c s$ for $c \ge 0$ and
$s \in [0, r]$. -/
theorem smul_map_uniformIccMeasure_Iic {r c s : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 ≤ c)
    (hs : s ∈ Set.Icc 0 r) :
    (ENNReal.ofReal (c * r) • (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le))
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s} = ENNReal.ofReal (c * s) := by
  have hmeas : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hpre : iccIncl hr.2.le ⁻¹' {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s} =
      Set.Iic (⟨s, hs⟩ : Set.Icc (0 : ℝ) r) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, coe_iccIncl, Set.mem_Iic, ← Subtype.coe_le_coe]
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_iccIncl hr.2.le) hmeas,
    hpre, Dynamics.uniformIccMeasure_Iic hr.1 ⟨s, hs⟩,
    ← ENNReal.ofReal_mul (mul_nonneg hc hr.1.le)]
  congr 1
  change c * r * (s / r) = c * s
  field_simp [hr.1.ne']

/-- Small-$s$ quadratic bound: for every $r \in (0, 1)$ and $c > 0$, there exists $s \in (0, r)$
such that $\mu_r^x([0, s]) < c s$. -/
theorem exists_Iic_diagCoherentPart_fst_lt {r c : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) :
    ∃ s ∈ Set.Ioo (0 : ℝ) r,
      (diagCoherentPart r hr).fst {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s} <
        ENNReal.ofReal (c * s) := by
  have hc_norm : 0 < coherentNormConst r := coherentNormConst_pos hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  let s := min (r / 2) (c * (1 - r) * coherentNormConst r / 2)
  have hs_pos : 0 < s := lt_min (half_pos hr.1) (by positivity)
  have hs_lt_r : s < r := (min_le_left _ _).trans_lt (half_lt_self hr.1)
  have hs_Icc : s ∈ Set.Icc 0 r := ⟨hs_pos.le, hs_lt_r.le⟩
  refine ⟨s, ⟨hs_pos, hs_lt_r⟩, ?_⟩
  rw [diagCoherentPart_fst_Iic hr hs_Icc]
  refine ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hs_pos) |>.mpr ?_
  have hint : IntervalIntegrable (fun z : ℝ ↦ z / (1 - z)) volume 0 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs_pos.le]
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun z hz ↦ by
      linarith [hz.2, hs_lt_r]
  have hint_le : ∫ z in (0 : ℝ)..s, z / (1 - z) ≤ ∫ _ in (0 : ℝ)..s, s / (1 - r) := by
    refine intervalIntegral.integral_mono_on hs_pos.le hint intervalIntegrable_const fun z hz ↦ ?_
    have hz1 : 0 < 1 - z := by linarith [hz.2, hs_lt_r, hr.2]
    calc z / (1 - z) ≤ s / (1 - z) := div_le_div_of_nonneg_right hz.2 hz1.le
      _ ≤ s / (1 - r) :=
        div_le_div_of_nonneg_left hs_pos.le h1r (by linarith [hz.2, hs_lt_r])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hs_bound : s < c * (1 - r) * coherentNormConst r :=
    (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  have hdiv_lt : (coherentNormConst r)⁻¹ * (s / (1 - r)) < c := by
    rw [inv_mul_eq_div, div_div, div_lt_iff₀ (mul_pos h1r hc_norm)]
    linarith
  calc (coherentNormConst r)⁻¹ * ∫ z in (0 : ℝ)..s, z / (1 - z)
      ≤ (coherentNormConst r)⁻¹ * (s * (s / (1 - r))) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hc_norm.le)
    _ = (coherentNormConst r)⁻¹ * (s / (1 - r)) * s := by ring
    _ < c * s := mul_lt_mul_of_pos_right hdiv_lt hs_pos

/-- No positive scalar multiple $a \cdot \mathcal{U}(r)$ ($a > 0$) on $[0, 1]$ is dominated by the
first marginal $\mu_r^x$ of `ProbabilityTheory.diagCoherentPart`. -/
theorem not_smul_map_uniformIccMeasure_le_diagCoherentPart_fst {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ¬ ENNReal.ofReal a • (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) ≤
      (diagCoherentPart r hr).fst := by
  intro hle
  obtain ⟨s, hs, hlt⟩ := exists_Iic_diagCoherentPart_fst_lt hr (div_pos ha hr.1)
  have heval := hle {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ s}
  have ha_eq : a = a / r * r := (div_mul_cancel₀ a hr.1.ne').symm
  rw [ha_eq, smul_map_uniformIccMeasure_Iic hr (div_nonneg ha.le hr.1.le) ⟨hs.1.le, hs.2.le⟩]
    at heval
  exact not_lt_of_ge heval hlt

end MarginalsAndBounds

end ProbabilityTheory
