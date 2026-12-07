module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2307_14290.Defs
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Hölder Bounds, Beta Representations, and Equilibrium Expansions for the CIGF

Formalizes the remainder of Section 3 of
`paper_arXiv.tex` (`arXiv:2307.14290v2`), covering Propositions
3.4–3.6 under standard Lean axioms:

- **Hölder bound and symmetric two-point equality** (Proposition 3.4, and equality remark):
  bounding $G_X(\theta, 1 - \theta)$ for $\theta \in (0, 1)$ by
  $(r - \mathbb{E}[X])^\theta (\mathbb{E}[X] - l)^{1 - \theta}$, with
  equality for the symmetric two-point law $\frac{1}{2}\delta_l + \frac{1}{2}\delta_r$.
- **Beta distribution representation** (Proposition 3.5): expressing $G_X(\alpha, \beta)$ for an
  absolutely continuous law with positive density $f$ on its support via the expectation
  of $[f(F^{-1}(Y))]^{-1}$ under $Y \sim \mathrm{Beta}(\alpha + 1, \beta + 1)$.
- **Equilibrium PDF series expansion** (Proposition 3.6): expanding $G_X(\alpha, \beta)$ for a
  nonnegative law with finite positive mean as a generalized binomial series in Golomb's
  information generating function $\mathcal{IG}_{X_e}(n + \beta)$ of the equilibrium PDF $f_e$.

## Main declarations

- `Papers.arxiv_2307_14290.upperSupport_sub_integral_eq_cumInfoGen_one`,
  `Papers.arxiv_2307_14290.integral_sub_lowerSupport_eq_cumResInfoGen_one`,
  `Papers.arxiv_2307_14290.cigf_le_holder`, `Papers.arxiv_2307_14290.cigf_eq_holder_twoPoint`
- `Papers.arxiv_2307_14290.cigf_eq_beta_mul_integral_inv_pdf_quantile`
- `Papers.arxiv_2307_14290.hasSum_equilibriumPdf_golombInfoGen_cigf`

## Source notes

See `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`) for domain and constant notes
in Section 2 and Table 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Hölder bound and symmetric two-point equality (Proposition 3.4) -/

section HolderBounds

private lemma measure_Iio_and_Ioi_eq_zero_of_supportInterval_ae_eq_Ioo {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {l r : ℝ} (hlr : l < r)
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) :
    μ (Set.Iio l) = 0 ∧ μ (Set.Ioi r) = 0 := by
  have hnull_sdiff : volume (supportInterval μ \ Set.Ioo l r) = 0 :=
    measure_mono_null
      (fun x hx ↦ show ¬(x ∈ supportInterval μ ↔ x ∈ Set.Ioo l r) from fun h ↦ hx.2 (h.mp hx.1))
      (ae_iff.mp (Filter.eventuallyEqSet_iff.mp hsupp))
  have hnull_sdiff2 : volume (Set.Ioo l r \ supportInterval μ) = 0 :=
    measure_mono_null
      (fun x hx ↦ show ¬(x ∈ supportInterval μ ↔ x ∈ Set.Ioo l r) from fun h ↦ hx.2 (h.mpr hx.1))
      (ae_iff.mp (Filter.eventuallyEqSet_iff.mp hsupp))
  have hne_inter : (Set.Ioo l r ∩ supportInterval μ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioo l r ⊆ Set.Ioo l r \ supportInterval μ := fun x hx ↦
      ⟨hx, fun hs ↦ Set.notMem_empty x (hemp ▸ ⟨hx, hs⟩)⟩
    have hpos_Ioo : 0 < volume (Set.Ioo l r) := by simp [hlr]
    exact hpos_Ioo.ne' (measure_mono_null hsub hnull_sdiff2)
  rcases hne_inter with ⟨z, ⟨hzl, hzr⟩, hz⟩
  rw [mem_supportInterval_iff] at hz
  have hl0 : μ (Set.Iio l) = 0 := by
    by_contra hne
    have hpos : 0 < μ (Set.Iio l) := pos_iff_ne_zero.mpr hne
    have hUnion : Set.Iio l = ⋃ n : ℕ, Set.Iic (l - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hxl ↦ ?_, fun ⟨n, hxn⟩ ↦ by
        have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxl)
      exact ⟨n, by linarith⟩
    rw [hUnion] at hpos
    have hex : ∃ n : ℕ, 0 < μ (Set.Iic (l - 1 / ((n : ℝ) + 1))) := by
      by_contra hall
      push Not at hall
      exact hpos.ne' (measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le)
    rcases hex with ⟨n, hn⟩
    let y := l - 1 / ((n : ℝ) + 1)
    have hyl : y < l := sub_lt_self l (by positivity)
    have hcdf_y : 0 < cdf μ y := by
      rw [cdf_eq_real, measureReal_def]
      exact ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)
    have hsub_yl : Set.Ioo y l ⊆ supportInterval μ := fun x hx ↦
      mem_supportInterval_iff.mpr
        ⟨lt_of_lt_of_le hcdf_y (monotone_cdf μ hx.1.le),
          lt_of_lt_of_le hz.2 (antitone_survivalFun μ (hx.2.le.trans hzl.le))⟩
    have hdisj_sub : Set.Ioo y l ⊆ supportInterval μ \ Set.Ioo l r := fun x hx ↦
      ⟨hsub_yl hx, fun hmem ↦ hx.2.not_gt hmem.1⟩
    have hpos_yl : 0 < volume (Set.Ioo y l) := by simp [hyl]
    exact hpos_yl.ne' (measure_mono_null hdisj_sub hnull_sdiff)
  have hr0 : μ (Set.Ioi r) = 0 := by
    by_contra hne
    have hpos : 0 < μ (Set.Ioi r) := pos_iff_ne_zero.mpr hne
    have hUnion : Set.Ioi r = ⋃ n : ℕ, Set.Ioi (r + 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion]
      refine ⟨fun hrx ↦ ?_, fun ⟨n, hxn⟩ ↦ by
        have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hrx)
      exact ⟨n, by linarith⟩
    rw [hUnion] at hpos
    have hex : ∃ n : ℕ, 0 < μ (Set.Ioi (r + 1 / ((n : ℝ) + 1))) := by
      by_contra hall
      push Not at hall
      exact hpos.ne' (measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le)
    rcases hex with ⟨n, hn⟩
    let y := r + 1 / ((n : ℝ) + 1)
    have hry : r < y := lt_add_of_pos_right r (by positivity)
    have hsf_y : 0 < survivalFun μ y := by
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def]
      exact ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)
    have hsub_ry : Set.Ioo r y ⊆ supportInterval μ := fun x hx ↦
      mem_supportInterval_iff.mpr
        ⟨lt_of_lt_of_le hz.1 (monotone_cdf μ (hzr.le.trans hx.1.le)),
          lt_of_lt_of_le hsf_y (antitone_survivalFun μ hx.2.le)⟩
    have hdisj_sub : Set.Ioo r y ⊆ supportInterval μ \ Set.Ioo l r := fun x hx ↦
      ⟨hsub_ry hx, fun hmem ↦ hx.1.not_gt hmem.2⟩
    have hpos_ry : 0 < volume (Set.Ioo r y) := by simp [hry]
    exact hpos_ry.ne' (measure_mono_null hdisj_sub hnull_sdiff)
  exact ⟨hl0, hr0⟩

/-- Proposition 3.4 identity (line 953): for a distribution supported in $(l, r)$,
$\mathbb{E}[X] - l = K_X(1)$. -/
theorem integral_sub_lowerSupport_eq_cumResInfoGen_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {l r : ℝ} (hlr : l < r) (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) :
    (∫ x, x ∂μ) - l = cumResInfoGen μ 1 := by
  obtain ⟨hl0, hr0⟩ := measure_Iio_and_Ioi_eq_zero_of_supportInterval_ae_eq_Ioo hlr hsupp
  let ν : Measure ℝ := μ.map (fun x ↦ x - l)
  have hmeas_sub : Measurable (fun x : ℝ ↦ x - l) := measurable_id.sub_const l
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sub.aemeasurable).mpr inferInstance
  have hν0 : ν (Set.Iio 0) = 0 := by
    dsimp only [ν]
    rw [Measure.map_apply hmeas_sub measurableSet_Iio]
    convert hl0 using 2
    ext x
    simp
  have hν_top : ν (Set.Ioi (r - l)) = 0 := by
    dsimp only [ν]
    rw [Measure.map_apply hmeas_sub measurableSet_Ioi]
    convert hr0 using 2
    ext x
    simp
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ Set.Icc l r := by
    rw [ae_iff]
    have hcomp : {x : ℝ | ¬x ∈ Set.Icc l r} = Set.Iio l ∪ Set.Ioi r := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio,
        Set.mem_Ioi]
    rw [hcomp, measure_union_null hl0 hr0]
  have hint_μ : Integrable id μ := by
    refine (integrable_const (max |l| |r|)).mono' aestronglyMeasurable_id ?_
    filter_upwards [hμ_ae] with x ⟨hxl, hxr⟩
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le l, le_max_left |l| |r|],
      by linarith [le_abs_self r, le_max_right |l| |r|]⟩
  have hint_ν : Integrable id ν := by
    dsimp only [ν]
    rw [integrable_map_measure aestronglyMeasurable_id hmeas_sub.aemeasurable]
    exact hint_μ.sub (integrable_const l)
  have hmean_ν : ∫ y, y ∂ν = (∫ x, x ∂μ) - l := by
    rw [show (∫ y, y ∂ν) = ∫ y, id y ∂ν from rfl]
    dsimp only [ν]
    rw [integral_map hmeas_sub.aemeasurable measurable_id.aestronglyMeasurable,
      show (fun x ↦ id (x - l)) = fun x ↦ id x - l from rfl,
      integral_sub hint_μ (integrable_const l), integral_const, probReal_univ, one_smul]
    rfl
  rw [← hmean_ν, ← integral_survivalFun_Ioi_zero_eq_integral hν0 hint_ν,
    cumResInfoGen_eq_integral, setIntegral_congr_set hsupp]
  have hsf_ν : ∀ t : ℝ, survivalFun ν t = survivalFun μ (l + t) := fun t ↦ by
    dsimp only [ν]
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
      measureReal_def, Measure.map_apply hmeas_sub measurableSet_Ioi]
    congr 2
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_sub_iff_add_lt, add_comm]
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), survivalFun ν t =
      ∫ t in Set.Ioo 0 (r - l), survivalFun μ (l + t) := by
    have hzero : ∀ t ∈ Set.Ioi (0 : ℝ), t ∉ Set.Ioo 0 (r - l) → survivalFun ν t = 0 := by
      intro t ht hnot
      have hge : r - l ≤ t := not_lt.mp fun hlt ↦ hnot ⟨ht, hlt⟩
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
        measure_mono_null (Set.Ioi_subset_Ioi hge) hν_top, ENNReal.toReal_zero]
    have heq_Ioo : ∫ t in Set.Ioi (0 : ℝ), survivalFun ν t =
        ∫ t in Set.Ioo 0 (r - l), survivalFun ν t := by
      refine le_antisymm ?_ (setIntegral_mono_set (integrableOn_survivalFun_Ioi_zero hint_ν)
        (Filter.Eventually.of_forall fun _ ↦ survivalFun_nonneg ν _)
        (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self))
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_mono_ae
        ((integrableOn_survivalFun_Ioi_zero hint_ν).integrable_indicator measurableSet_Ioi)
        (((integrableOn_survivalFun_Ioi_zero hint_ν).mono_set
          Set.Ioo_subset_Ioi_self).integrable_indicator measurableSet_Ioo)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioo 0 (r - l)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.Ioo_subset_Ioi_self ht)]
      · rw [Set.indicator_of_notMem ht]
        by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem ht0, hzero t ht0 ht]
        · rw [Set.indicator_of_notMem ht0]
    rw [heq_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hsf_ν t
  rw [hIoi_eq, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hlr.le),
    ← intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_comp_add_left (fun x ↦ survivalFun μ x)]
  simp [Real.rpow_one]

/-- Proposition 3.4 identity (line 953): for a distribution supported in $(l, r)$,
$r - \mathbb{E}[X] = H_X(1)$. -/
theorem upperSupport_sub_integral_eq_cumInfoGen_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {l r : ℝ} (hlr : l < r) (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) :
    r - ∫ x, x ∂μ = cumInfoGen μ 1 := by
  have hK1 := integral_sub_lowerSupport_eq_cumResInfoGen_one hlr hsupp
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo l r) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hsum : cumInfoGen μ 1 + cumResInfoGen μ 1 = r - l := by
    rw [cumInfoGen_eq_integral, cumResInfoGen_eq_integral, setIntegral_congr_set hsupp,
      setIntegral_congr_set hsupp, ← integral_add
        (hconst_int.mono' ((monotone_cdf μ).measurable.pow_const (1 : ℝ)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            simp [Real.norm_of_nonneg (cdf_nonneg μ x), cdf_le_one μ x]))
        (hconst_int.mono' ((measurable_survivalFun μ).pow_const (1 : ℝ)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            simp [Real.norm_of_nonneg (survivalFun_nonneg μ x), survivalFun_le_one μ x]))]
    have heq : ∫ x in Set.Ioo l r, (cdf μ x ^ (1 : ℝ) + survivalFun μ x ^ (1 : ℝ)) =
        ∫ _ in Set.Ioo l r, (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp [survivalFun_def]
    rw [heq]
    simp [hlr.le]
  linarith

/-- Proposition 3.4 (`\label{prop Holder's inequality}`, Eq. `\eqref{Holder's inequality}`):
Hölder upper bound
$G_X(\theta, 1 - \theta) \le (r - \mathbb{E}[X])^\theta (\mathbb{E}[X] - l)^{1 - \theta}$
for $\theta \in (0, 1)$. -/
theorem cigf_le_holder {μ : Measure ℝ} [IsProbabilityMeasure μ] {l r θ : ℝ}
    (hlr : l < r) (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    cigf μ θ (1 - θ) ≤ (r - ∫ x, x ∂μ) ^ θ * (∫ x, x ∂μ - l) ^ (1 - θ) := by
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
  let p : ℝ := θ⁻¹
  let q : ℝ := (1 - θ)⁻¹
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · exact one_lt_inv₀ hθ0 |>.mpr hθ.2
    · simp [p, q]
  let ν := volume.restrict (supportInterval μ)
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply_univ, measure_congr hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let f : ℝ → ℝ := fun x ↦ cdf μ x ^ θ
  let g : ℝ → ℝ := fun x ↦ survivalFun μ x ^ (1 - θ)
  have hf_mem : MemLp f (ENNReal.ofReal p) ν := by
    refine MemLp.of_bound
      (((monotone_cdf μ).measurable.pow_const θ).aestronglyMeasurable.restrict) 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)]
    exact Real.rpow_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hθ0.le
  have hg_mem : MemLp g (ENNReal.ofReal q) ν := by
    refine MemLp.of_bound
      (((measurable_survivalFun μ).pow_const (1 - θ)).aestronglyMeasurable.restrict) 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (survivalFun_nonneg μ x) _)]
    exact Real.rpow_le_one (survivalFun_nonneg μ x) (survivalFun_le_one μ x) hθ1.le
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (cdf_nonneg μ x) _)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (survivalFun_nonneg μ x) _)
    hf_mem hg_mem
  have hfp : ∫ x in supportInterval μ, f x ^ p = cumInfoGen μ 1 := by
    rw [cumInfoGen_eq_integral]
    refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
    dsimp only [f, p]
    rw [← Real.rpow_mul (cdf_nonneg μ x), mul_inv_cancel₀ hθ0.ne']
  have hgq : ∫ x in supportInterval μ, g x ^ q = cumResInfoGen μ 1 := by
    rw [cumResInfoGen_eq_integral]
    refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
    dsimp only [g, q]
    rw [← Real.rpow_mul (survivalFun_nonneg μ x), mul_inv_cancel₀ hθ1.ne']
  rw [cigf_def]
  calc
    ∫ x in supportInterval μ, cdf μ x ^ θ * survivalFun μ x ^ (1 - θ)
      ≤ (∫ x in supportInterval μ, f x ^ p) ^ (1 / p) *
          (∫ x in supportInterval μ, g x ^ q) ^ (1 / q) := hholder
    _ = cumInfoGen μ 1 ^ θ * cumResInfoGen μ 1 ^ (1 - θ) := by
        rw [hfp, hgq]
        simp [p, q]
    _ = (r - ∫ x, x ∂μ) ^ θ * (∫ x, x ∂μ - l) ^ (1 - θ) := by
        rw [upperSupport_sub_integral_eq_cumInfoGen_one hlr hsupp,
          integral_sub_lowerSupport_eq_cumResInfoGen_one hlr hsupp]

/-- Equality remark following Proposition 3.4 (line 951): for the symmetric two-point law
$\mu = \frac{1}{2}\delta_l + \frac{1}{2}\delta_r$ ($l < r$), Hölder's inequality holds with
equality for every $\theta \in (0, 1)$. -/
theorem cigf_eq_holder_twoPoint {l r : ℝ} (hlr : l < r) (θ : ℝ) :
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac l + (1 / 2 : ℝ≥0∞) • Measure.dirac r
    cigf μ θ (1 - θ) = (r - ∫ x, x ∂μ) ^ θ * (∫ x, x ∂μ - l) ^ (1 - θ) := by
  intro μ
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    simp only [add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hcdf_eq : ∀ x : ℝ, cdf μ x =
      (if l ≤ x then (1 / 2 : ℝ) else 0) + (if r ≤ x then (1 / 2 : ℝ) else 0) := fun x ↦ by
    dsimp only [μ]
    rw [cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h1 : l ≤ x <;> by_cases h2 : r ≤ x <;>
      simp [Set.indicator, h1, h2]
  have hsupp_eq : supportInterval μ = Set.Ico l r := by
    ext x
    simp only [mem_supportInterval_iff, survivalFun_def, hcdf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hle
        rw [ite_eq_right hle, ite_eq_right (fun hrx ↦ hle (hlr.le.trans hrx)), add_zero] at h1
        exact lt_irrefl 0 h1
      · by_contra hge
        have hrx : r ≤ x := not_lt.mp hge
        rw [ite_eq_left (hlr.le.trans hrx), ite_eq_left hrx] at h2
        linarith
    · rintro ⟨hxl, hxr⟩
      rw [ite_eq_left hxl, ite_eq_right (not_le.mpr hxr)]
      norm_num
  have hlhs : cigf μ θ (1 - θ) = (r - l) / 2 := by
    rw [cigf_def, hsupp_eq, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hcongr : EqOn
        (fun x ↦ cdf μ x ^ θ * survivalFun μ x ^ (1 - θ))
        (fun _ ↦ (1 / 2 : ℝ) ^ θ * (1 / 2 : ℝ) ^ (1 - θ)) (Set.Ioo l r) := fun x hx ↦ by
      dsimp only
      rw [survivalFun_def, hcdf_eq, ite_eq_left hx.1.le, ite_eq_right (not_le.mpr hx.2)]
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le), smul_eq_mul,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), add_sub_cancel, Real.rpow_one]
    ring
  have hmean : ∫ x, x ∂μ = (l + r) / 2 := by
    have hint1 : Integrable (fun x : ℝ ↦ x) ((1 / 2 : ℝ≥0∞) • Measure.dirac l) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hint2 : Integrable (fun x : ℝ ↦ x) ((1 / 2 : ℝ≥0∞) • Measure.dirac r) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    dsimp only [μ]
    simp only [integral_add_measure hint1 hint2, integral_smul_measure, integral_dirac,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  rw [hlhs, hmean]
  have hr1 : r - (l + r) / 2 = (r - l) / 2 := by ring
  have hl1 : (l + r) / 2 - l = (r - l) / 2 := by ring
  rw [hr1, hl1, ← Real.rpow_add (by linarith : (0 : ℝ) < (r - l) / 2), add_sub_cancel,
    Real.rpow_one]

end HolderBounds

/-! ### Beta distribution representation (Proposition 3.5) -/

section BetaRepresentation

/-- Proposition 3.5: for an absolutely continuous random variable $X$ with strictly
positive density $f$ on `supportInterval μ` and $\alpha + 1 > 0, \beta + 1 > 0$,
$G_X(\alpha, \beta) = B(\alpha + 1, \beta + 1)\,\mathbb{E}[(f(F^{-1}(Y)))^{-1}]$
where $Y \sim \mathrm{Beta}(\alpha + 1, \beta + 1)$. -/
theorem cigf_eq_beta_mul_integral_inv_pdf_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f)
    (hf_pos : ∀ x ∈ supportInterval μ, 0 < f x)
    {α β : ℝ} (hα : 0 < α + 1) (hβ : 0 < β + 1) :
    cigf μ α β =
      ProbabilityTheory.beta (α + 1) (β + 1) *
        ∫ u, (f (μ.quantile u))⁻¹ ∂ProbabilityTheory.betaMeasure (α + 1) (β + 1) := by
  have : NullSingletonClass μ := ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (MeasurableSet.singleton x)]
    exact setLIntegral_measure_zero {x} _ Real.volume_singleton⟩
  have hbeta_int := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ
    (fun u ↦ (f (μ.quantile u))⁻¹)
  rw [hbeta_int, smul_eq_mul, one_div, ← mul_assoc,
    mul_inv_cancel₀ (ProbabilityTheory.beta_pos hα hβ).ne', one_mul]
  let g : ℝ → ℝ := (supportInterval μ).indicator
    fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹
  have hg_aem : AEStronglyMeasurable g μ := by
    have h1 : Measurable (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) :=
      ((monotone_cdf μ).measurable.pow_const α).mul ((measurable_survivalFun μ).pow_const β)
    have h2 : AEStronglyMeasurable ((supportInterval μ).indicator fun x ↦ (f x)⁻¹) μ := by
      rw [aestronglyMeasurable_indicator_iff (measurableSet_supportInterval μ)]
      exact hf_meas.inv.aestronglyMeasurable
    have hprod : AEStronglyMeasurable
        (fun x ↦ (cdf μ x ^ α * survivalFun μ x ^ β) *
          (supportInterval μ).indicator (fun x ↦ (f x)⁻¹) x) μ :=
      h1.aemeasurable.aestronglyMeasurable.mul h2
    refine hprod.congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ supportInterval μ <;> simp [g, hx]
  have h_congr : EqOn (fun u ↦ (u ^ (α + 1 - 1) * (1 - u) ^ (β + 1 - 1)) • (f (μ.quantile u))⁻¹)
      (fun u ↦ g (μ.quantile u)) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hcdf_q : cdf μ (μ.quantile u) = u := Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
    have hsf_q : survivalFun μ (μ.quantile u) = 1 - u := by rw [survivalFun_def, hcdf_q]
    have hmem : μ.quantile u ∈ supportInterval μ := by
      rw [mem_supportInterval_iff, hcdf_q, hsf_q]
      exact ⟨hu.1, sub_pos.mpr hu.2⟩
    simp [g, hmem, hcdf_q, hsf_q, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo h_congr]
  have hmp := Measure.measurePreserving_quantile μ
  have hmap_int : ∫ u in Set.Ioo (0 : ℝ) 1, g (μ.quantile u) = ∫ x, g x ∂μ := by
    rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg_aem), hmp.map_eq]
  rw [hmap_int, integral_indicator (measurableSet_supportInterval μ), cigf_def]
  have hf_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (f x))
      (volume.restrict (supportInterval μ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_meas.aemeasurable
  have hdens : ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹ ∂μ =
      ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    congrArg (fun ν ↦ ∫ x in supportInterval μ,
      cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹ ∂ν) hμ
  rw [hdens, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf_aem
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ (measurableSet_supportInterval μ)]
  symm
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hf_pos x hx).le, smul_eq_mul, mul_comm (f x), mul_assoc,
    inv_mul_cancel₀ (hf_pos x hx).ne', mul_one]

end BetaRepresentation

/-! ### Equilibrium PDF series expansion (Proposition 3.6) -/

section EquilibriumExpansion

private lemma ringChoose_eq_prod_range_div (α : ℝ) (n : ℕ) :
    Ring.choose α n = (∏ j ∈ Finset.range n, (α - (j : ℝ))) / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, inv_mul_eq_div]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

private lemma summable_abs_ringChoose_mul_rpow {α s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable (fun n : ℕ ↦ |Ring.choose α n| * s ^ n) ∧
      ∑' n : ℕ, |Ring.choose α n| * s ^ n ≤
        (1 - s) ^ α + 2 * ∑ n ∈ Finset.range (Nat.ceil α), |Ring.choose α n| * s ^ n := by
  have hs_abs : |s| < 1 := by rwa [abs_of_pos hs0]
  have hbase := hasSum_ringChoose_one_sub α hs_abs
  let m : ℕ := Nat.ceil α
  have hsign : ∀ n ≥ m,
      |(-1 : ℝ) ^ n * Ring.choose α n * s ^ n| =
        (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (α - (j : ℝ))) /
          |∏ j ∈ Finset.range m, (α - (j : ℝ))| * ((-1 : ℝ) ^ n * Ring.choose α n * s ^ n) ∨
        ∏ j ∈ Finset.range m, (α - (j : ℝ)) = 0 := by
    intro n hn
    by_cases hprod0 : ∏ j ∈ Finset.range m, (α - (j : ℝ)) = 0
    · exact Or.inr hprod0
    · left
      have hsplit : Ring.choose α n =
          (∏ j ∈ Finset.range m, (α - (j : ℝ))) *
            (∏ j ∈ Finset.Ico m n, (α - (j : ℝ))) / (n.factorial : ℝ) := by
        rw [ringChoose_eq_prod_range_div, ← Finset.prod_range_mul_prod_Ico _ hn]
      have htail_sign : (-1 : ℝ) ^ (n - m) * ∏ j ∈ Finset.Ico m n, (α - (j : ℝ)) =
          ∏ j ∈ Finset.Ico m n, ((j : ℝ) - α) := by
        have hcard : (Finset.Ico m n).card = n - m := Nat.card_Ico m n
        rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring
      have htail_nn : 0 ≤ ∏ j ∈ Finset.Ico m n, ((j : ℝ) - α) := by
        refine Finset.prod_nonneg fun j hj ↦ ?_
        have hjm : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
        linarith [Nat.le_ceil α]
      have hpow_m : (-1 : ℝ) ^ n = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hn]
      have hterm : (-1 : ℝ) ^ n * Ring.choose α n * s ^ n =
          ((-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, (α - (j : ℝ))) *
            ((∏ j ∈ Finset.Ico m n, ((j : ℝ) - α)) / (n.factorial : ℝ) * s ^ n) := by
        rw [hsplit, hpow_m, ← htail_sign]
        ring
      have hrest_nn : 0 ≤ (∏ j ∈ Finset.Ico m n, ((j : ℝ) - α)) / (n.factorial : ℝ) * s ^ n :=
        by positivity
      rw [hterm, abs_mul, abs_of_nonneg hrest_nn, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
      have hne_abs : |∏ j ∈ Finset.range m, (α - (j : ℝ))| ≠ 0 := abs_ne_zero.mpr hprod0
      have hm2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      field_simp [hne_abs]
      rw [hm2, sq_abs]
      ring
  have hsum_abs : Summable (fun n : ℕ ↦ |(-1 : ℝ) ^ n * Ring.choose α n * s ^ n|) := by
    rw [← summable_nat_add_iff m]
    by_cases hprod0 : ∏ j ∈ Finset.range m, (α - (j : ℝ)) = 0
    · rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, hj, hj0⟩
      have hα : α = (j : ℝ) := sub_eq_zero.mp hj0
      have hjm : j < m := Finset.mem_range.mp hj
      have hzero_fun :
          (fun k : ℕ ↦ |(-1 : ℝ) ^ (k + m) * Ring.choose α (k + m) * s ^ (k + m)|) =
            fun _ ↦ 0 := by
        ext k
        rw [hα, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_descFactorial,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp
      rw [hzero_fun]
      exact summable_zero
    · let c : ℝ := (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (α - (j : ℝ))) /
          |∏ j ∈ Finset.range m, (α - (j : ℝ))|
      have hcongr : (fun k : ℕ ↦ |(-1 : ℝ) ^ (k + m) * Ring.choose α (k + m) * s ^ (k + m)|) =
          fun k : ℕ ↦ c * ((-1 : ℝ) ^ (k + m) * Ring.choose α (k + m) * s ^ (k + m)) := by
        ext k
        rcases hsign (k + m) (Nat.le_add_left m k) with h | h
        · exact h
        · exact absurd h hprod0
      rw [hcongr]
      exact ((summable_nat_add_iff m).mpr hbase.summable).mul_left c
  have hsum_clean : Summable (fun n : ℕ ↦ |Ring.choose α n| * s ^ n) := by
    refine hsum_abs.congr fun n ↦ ?_
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hs0 n)]
  refine ⟨hsum_clean, ?_⟩
  have htail_eq : ∑' k : ℕ, |Ring.choose α (k + m)| * s ^ (k + m) ≤
      |(1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n| := by
    by_cases hprod0 : ∏ j ∈ Finset.range m, (α - (j : ℝ)) = 0
    · rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, hj, hj0⟩
      have hα : α = (j : ℝ) := sub_eq_zero.mp hj0
      have hjm : j < m := Finset.mem_range.mp hj
      have hzero_fun : (fun k : ℕ ↦ |Ring.choose α (k + m)| * s ^ (k + m)) = fun _ ↦ 0 := by
        ext k
        rw [hα, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_descFactorial,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp
      rw [hzero_fun, tsum_zero]
      exact abs_nonneg _
    · let c : ℝ := (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (α - (j : ℝ))) /
          |∏ j ∈ Finset.range m, (α - (j : ℝ))|
      have hc_abs : |c| = 1 := by
        dsimp only [c]
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs,
          div_self (abs_ne_zero.mpr hprod0)]
      have hcongr : (fun k : ℕ ↦ |Ring.choose α (k + m)| * s ^ (k + m)) =
          fun k : ℕ ↦ c * ((-1 : ℝ) ^ (k + m) * Ring.choose α (k + m) * s ^ (k + m)) := by
        ext k
        have habs_eq : |Ring.choose α (k + m)| * s ^ (k + m) =
            |(-1 : ℝ) ^ (k + m) * Ring.choose α (k + m) * s ^ (k + m)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (pow_pos hs0 _)]
        rw [habs_eq]
        rcases hsign (k + m) (Nat.le_add_left m k) with h | h
        · exact h
        · exact absurd h hprod0
      rw [hcongr, tsum_mul_left]
      have hsplit_sum := (hbase.summable.sum_add_tsum_nat_add m).symm
      rw [hbase.tsum_eq] at hsplit_sum
      have htsum_tail : ∑' k : ℕ, (-1 : ℝ) ^ (k + m) * Ring.choose α (k + m) * s ^ (k + m) =
          (1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n := by
        linarith
      rw [htsum_tail]
      calc
        c * ((1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n)
          ≤ |c * ((1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n)| :=
            le_abs_self _
        _ = |(1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n| := by
            rw [abs_mul, hc_abs, one_mul]
  rw [← hsum_clean.sum_add_tsum_nat_add m]
  have habs_tri : |(1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n| ≤
      (1 - s) ^ α + ∑ n ∈ Finset.range m, |Ring.choose α n| * s ^ n := by
    calc
      |(1 - s) ^ α - ∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n|
        ≤ |(1 - s) ^ α| + |∑ n ∈ Finset.range m, (-1 : ℝ) ^ n * Ring.choose α n * s ^ n| :=
          abs_sub _ _
      _ ≤ (1 - s) ^ α + ∑ n ∈ Finset.range m, |(-1 : ℝ) ^ n * Ring.choose α n * s ^ n| := by
          rw [abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs1) _)]
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = (1 - s) ^ α + ∑ n ∈ Finset.range m, |Ring.choose α n| * s ^ n := by
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (pow_pos hs0 _)]
  linarith

/-- Proposition 3.6: for a nonnegative random
variable $X$ with finite positive mean $\mathbb{E}[X] \in (0, +\infty)$ and equilibrium PDF
$f_e(x) = \overline{F}(x) / \mathbb{E}[X]$,
$G_X(\alpha, \beta) = \sum_{n=0}^\infty \binom{\alpha}{n}(-1)^n (\mathbb{E}[X])^{n+\beta}\,
\mathcal{IG}_{X_e}(n + \beta)$. -/
theorem hasSum_equilibriumPdf_golombInfoGen_cigf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hmean : 0 < ∫ x, x ∂μ) {α β : ℝ}
    (hdom : (α, β) ∈ cigfDomain μ) :
    HasSum (fun n : ℕ ↦
      Ring.choose α n * (-1 : ℝ) ^ n * (∫ x, x ∂μ) ^ (n + β) *
        golombInfoGen (equilibriumPdf μ) (supportInterval μ) (n + β))
      (cigf μ α β) := by
  have h0β : 0 < α → (0, β) ∈ cigfDomain μ := by
    intro hα_pos
    by_cases hne : (supportInterval μ).Nonempty
    · rcases hne with ⟨c, hc⟩
      have hcdf_zero : ∀ x < 0, cdf μ x = 0 := fun x hx ↦ by
        rw [cdf_eq_real, measureReal_def, measure_mono_null (Set.Iic_subset_Iio.mpr hx) h0,
          ENNReal.toReal_zero]
      have hsupp_nonneg : ∀ x ∈ supportInterval μ, 0 ≤ x := fun x hx ↦ by
        by_contra hlt
        exact (mem_supportInterval_iff.mp hx).1.ne' (hcdf_zero x (not_le.mp hlt))
      have hc_mem := mem_supportInterval_iff.mp hc
      rw [mem_cigfDomain_iff]
      simp only [Real.rpow_zero, one_mul]
      have hsplit : supportInterval μ =
          (supportInterval μ ∩ Set.Iic c) ∪ (supportInterval μ ∩ Set.Ioi c) := by
        rw [← Set.inter_union_distrib_left, Set.Iic_union_Ioi, Set.inter_univ]
      rw [hsplit, integrableOn_union]
      refine ⟨?_, ?_⟩
      · have hsub_Icc : supportInterval μ ∩ Set.Iic c ⊆ Set.Icc 0 c := fun x hx ↦
          ⟨hsupp_nonneg x hx.1, hx.2⟩
        have hS1_meas : MeasurableSet (supportInterval μ ∩ Set.Iic c) :=
          (measurableSet_supportInterval μ).inter measurableSet_Iic
        have hfin : volume (supportInterval μ ∩ Set.Iic c) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono hsub_Icc) isCompact_Icc.measure_lt_top).ne
        have hconst : IntegrableOn (fun _ : ℝ ↦ max 1 (survivalFun μ c ^ β))
            (supportInterval μ ∩ Set.Iic c) := integrableOn_const (hs := hfin)
        refine hconst.mono'
          (((measurable_survivalFun μ).pow_const β).aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem hS1_meas] with x hx
        have hsf_x := survivalFun_mem_Ioo_of_mem_supportInterval hx.1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hsf_x.1.le _)]
        rcases le_or_gt 0 β with hβ | hβ
        · exact (Real.rpow_le_one hsf_x.1.le hsf_x.2.le hβ).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hc_mem.2 (antitone_survivalFun μ hx.2) hβ.le).trans
            (le_max_right _ _)
      · have hS2_meas : MeasurableSet (supportInterval μ ∩ Set.Ioi c) :=
          (measurableSet_supportInterval μ).inter measurableSet_Ioi
        have hdom_S2 : IntegrableOn (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β)
            (supportInterval μ ∩ Set.Ioi c) :=
          (mem_cigfDomain_iff.mp hdom).mono_set Set.inter_subset_left
        refine (hdom_S2.const_mul (cdf μ c ^ (-α))).mono'
          (((measurable_survivalFun μ).pow_const β).aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem hS2_meas] with x hx
        have hsf_x := survivalFun_mem_Ioo_of_mem_supportInterval hx.1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hsf_x.1.le _)]
        have hpow_le : cdf μ c ^ α ≤ cdf μ x ^ α :=
          Real.rpow_le_rpow hc_mem.1.le (monotone_cdf μ hx.2.le) hα_pos.le
        calc
          survivalFun μ x ^ β
            = cdf μ c ^ (-α) * (cdf μ c ^ α * survivalFun μ x ^ β) := by
              rw [← mul_assoc, ← Real.rpow_add hc_mem.1, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ cdf μ c ^ (-α) * (cdf μ x ^ α * survivalFun μ x ^ β) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hsf_x.1.le _))
                (Real.rpow_nonneg hc_mem.1.le _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [mem_cigfDomain_iff, hne]
      exact integrableOn_empty
  let meanX : ℝ := ∫ x, x ∂μ
  let ν := volume.restrict (supportInterval μ)
  let F : ℕ → ℝ → ℝ := fun n x ↦
    Ring.choose α n * (-1 : ℝ) ^ n * meanX ^ (n + β) * equilibriumPdf μ x ^ (n + β)
  let bound : ℕ → ℝ → ℝ := fun n x ↦ |Ring.choose α n| * survivalFun μ x ^ ((n : ℝ) + β)
  have hterm_eq : ∀ (n : ℕ) {x : ℝ}, x ∈ supportInterval μ →
      F n x = (-1 : ℝ) ^ n * Ring.choose α n * survivalFun μ x ^ n * survivalFun μ x ^ β := by
    intro n x hx
    rw [mem_supportInterval_iff] at hx
    dsimp only [F]
    rw [equilibriumPdf_def]
    have hsf_pos : 0 < survivalFun μ x := hx.2
    have hmean_pow : meanX ^ ((n : ℝ) + β) ≠ 0 := (Real.rpow_pos_of_pos hmean _).ne'
    rw [Real.div_rpow hsf_pos.le hmean.le]
    dsimp only [meanX] at hmean_pow ⊢
    rw [mul_assoc (Ring.choose α n * (-1 : ℝ) ^ n), mul_div_cancel₀ _ hmean_pow,
      Real.rpow_add hsf_pos, Real.rpow_natCast]
    ring
  have hbound_eq : ∀ (n : ℕ) {x : ℝ}, x ∈ supportInterval μ →
      ‖F n x‖ = bound n x := by
    intro n x hx
    have hsf_pos : 0 < survivalFun μ x := (mem_supportInterval_iff.mp hx).2
    rw [hterm_eq n hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (pow_pos hsf_pos n),
      abs_of_pos (Real.rpow_pos_of_pos hsf_pos β)]
    dsimp only [bound]
    rw [Real.rpow_add hsf_pos, Real.rpow_natCast, mul_assoc]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) ν := by
    intro n
    have hmeas_eq : Measurable (equilibriumPdf μ) := by
      have heq : equilibriumPdf μ = fun x ↦ survivalFun μ x / ∫ y, y ∂μ :=
        funext (equilibriumPdf_def μ)
      rw [heq]
      exact (measurable_survivalFun μ).div measurable_const
    exact ((hmeas_eq.pow_const ((n : ℝ) + β)).const_mul _).aestronglyMeasurable.restrict
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂ν, ‖F n x‖ ≤ bound n x := by
    intro n
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
    exact (hbound_eq n hx).le
  have bound_summable : ∀ᵐ x ∂ν, Summable fun n : ℕ ↦ bound n x := by
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
    have hsf := survivalFun_mem_Ioo_of_mem_supportInterval hx
    have hsum := (summable_abs_ringChoose_mul_rpow (α := α) hsf.1 hsf.2).1.mul_right
      (survivalFun μ x ^ β)
    refine hsum.congr fun n ↦ ?_
    dsimp only [bound]
    rw [Real.rpow_add hsf.1, Real.rpow_natCast, mul_assoc]
  let m : ℕ := Nat.ceil α
  have bound_integrable : Integrable (fun x ↦ ∑' n : ℕ, bound n x) ν := by
    rw [mem_cigfDomain_iff] at hdom
    have hfin_int : Integrable (fun x ↦
        ∑ n ∈ Finset.range m, |Ring.choose α n| * survivalFun μ x ^ ((n : ℝ) + β)) ν := by
      have hstep : ∀ k ≤ m, Integrable (fun x ↦
          ∑ n ∈ Finset.range k, |Ring.choose α n| * survivalFun μ x ^ ((n : ℝ) + β)) ν := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          refine (ih (Nat.le_of_succ_le hk)).add ?_
          have hm_pos : 0 < α := by
            by_contra hle
            have hm0 : m = 0 := Nat.ceil_eq_zero.mpr (not_lt.mp hle)
            omega
          have h0kb : (0, (k : ℝ) + β) ∈ cigfDomain μ :=
            cigfDomain_mono le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) k]) (h0β hm_pos)
          rw [mem_cigfDomain_iff] at h0kb
          simp only [Real.rpow_zero, one_mul] at h0kb
          exact h0kb.const_mul _
      exact hstep m le_rfl
    have hdom_terms : Integrable (fun x ↦
        cdf μ x ^ α * survivalFun μ x ^ β +
          2 * ∑ n ∈ Finset.range m, |Ring.choose α n| * survivalFun μ x ^ ((n : ℝ) + β)) ν :=
      hdom.add (hfin_int.const_mul 2)
    have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑' n : ℕ, bound n x) ν :=
      AEStronglyMeasurable.tsum fun n ↦
        (((measurable_survivalFun μ).pow_const ((n : ℝ) + β)).const_mul
          _).aestronglyMeasurable.restrict
    refine hdom_terms.mono' hsum_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
    have hsf := survivalFun_mem_Ioo_of_mem_supportInterval hx
    have htsum_eq : ∑' n : ℕ, bound n x =
        (∑' n : ℕ, |Ring.choose α n| * survivalFun μ x ^ n) * survivalFun μ x ^ β := by
      rw [← tsum_mul_right]
      congr 1
      ext n
      dsimp only [bound]
      rw [Real.rpow_add hsf.1, Real.rpow_natCast, mul_assoc]
    rw [Real.norm_of_nonneg (tsum_nonneg fun n ↦ by
      dsimp only [bound]
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hsf.1.le _)), htsum_eq]
    have hbound_s := (summable_abs_ringChoose_mul_rpow (α := α) hsf.1 hsf.2).2
    have hmul := mul_le_mul_of_nonneg_right hbound_s (Real.rpow_pos_of_pos hsf.1 β).le
    have hcdf_eq : 1 - survivalFun μ x = cdf μ x := by rw [survivalFun_def]; ring
    rw [hcdf_eq, add_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hsf.1]
  have h_lim : ∀ᵐ x ∂ν, HasSum (fun n : ℕ ↦ F n x) (cdf μ x ^ α * survivalFun μ x ^ β) := by
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
    have hsf := survivalFun_mem_Ioo_of_mem_supportInterval hx
    have hs_abs : |survivalFun μ x| < 1 := by rw [abs_of_pos hsf.1]; exact hsf.2
    have hbin := (hasSum_ringChoose_one_sub α hs_abs).mul_right (survivalFun μ x ^ β)
    have hcdf_eq : 1 - survivalFun μ x = cdf μ x := by rw [survivalFun_def]; ring
    rw [hcdf_eq] at hbin
    refine hbin.congr_fun fun n ↦ ?_
    exact hterm_eq n hx
  have hdc := hasSum_integral_of_dominated_convergence bound hF_meas h_bound bound_summable
    bound_integrable h_lim
  rw [cigf_def]
  refine hdc.congr_fun fun n ↦ ?_
  dsimp only [F, meanX]
  rw [integral_const_mul, golombInfoGen_def]

end EquilibriumExpansion

end Papers.arxiv_2307_14290
