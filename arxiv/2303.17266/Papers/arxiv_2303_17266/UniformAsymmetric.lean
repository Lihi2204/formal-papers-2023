module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carole Bernard, Jinghui Chen,
   Ludger Rüschendorf, Steven Vanduffel, "Coskewness under dependence uncertainty",
   arXiv:2303.17266, https://arxiv.org/abs/2303.17266. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2303_17266.ProductBounds
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Asymmetric Uniform Product-Expectation Bounds (`arxiv_2303_17266`)

Formalization of Section 3.1.2 (uniform distributions with non-zero means, Proposition 3.3)
and its optimal copula constructions (Eq. (3.7) and Eq. (3.8)) from
Carole Bernard, Jinghui Chen, Ludger Rüschendorf, and Steven Vanduffel,
*Coskewness under dependence uncertainty* (`arXiv:2303.17266`).

For odd dimension `d ≥ 3` and identical asymmetric uniform marginals `U[a, b]` with `a < 0 < b`:

1. When `|a| < b` (positive mean, `c = -2a / (b - a) ∈ (0, 1)`), the explicit copula transform
   `asymUniformMaxCoord` of independent `U, V ~ U[0, 1]` yields random variables
   `X i = F⁻¹(asymUniformMaxCoord d a b i U V) ~ U[a, b]` whose absolute values `|X i|` are
   comonotonic and whose product `∏ i, X i` is almost surely non-negative, thereby attaining
   `maxExpectedProduct` with closed form
   `(b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a))`.
2. When `b < |a|` (negative mean, `c = (-b - a) / (b - a) ∈ (0, 1)`), the explicit copula
   transform `asymUniformMinCoord` yields `X i = F⁻¹(asymUniformMinCoord d a b i U V) ~ U[a, b]`
   whose absolute values `|X i|` are comonotonic and whose product `∏ i, X i` is almost surely
   non-positive, thereby attaining `minExpectedProduct` with closed form
   `-((b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a)))`.

## Main declarations

- `Papers.arxiv_2303_17266.asymUniformMaxCoord`,
  `Papers.arxiv_2303_17266.asymUniformMaxCoord_def`,
  `Papers.arxiv_2303_17266.asymUniformMaxCoord_lt`,
  `Papers.arxiv_2303_17266.asymUniformMaxCoord_sub_two`,
  `Papers.arxiv_2303_17266.asymUniformMaxCoord_sub_one`: coordinate transforms of the
  upper-extremal copula for `|a| < b`.
- `Papers.arxiv_2303_17266.asymUniformMinCoord`,
  `Papers.arxiv_2303_17266.asymUniformMinCoord_def`,
  `Papers.arxiv_2303_17266.asymUniformMinCoord_lt`,
  `Papers.arxiv_2303_17266.asymUniformMinCoord_sub_two`,
  `Papers.arxiv_2303_17266.asymUniformMinCoord_sub_one`: coordinate transforms of the
  lower-extremal copula for `b < |a|`.
- `Papers.arxiv_2303_17266.hasLaw_asymUniformMaxCoord`,
  `Papers.arxiv_2303_17266.hasLaw_uniformMeasure_asymUniformMax`,
  `Papers.arxiv_2303_17266.isComonotoneFamily_abs_asymUniformMax`,
  `Papers.arxiv_2303_17266.ae_nonneg_prod_asymUniformMax`,
  `Papers.arxiv_2303_17266.asymUniformMax_attains_maxExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_uniform_neg_pos_of_abs_lt`:
  uniform marginals, comonotonicity of absolute values, sign preservation, and exact attainment
  and value of `maxExpectedProduct` when `|a| < b`.
- `Papers.arxiv_2303_17266.hasLaw_asymUniformMinCoord`,
  `Papers.arxiv_2303_17266.hasLaw_uniformMeasure_asymUniformMin`,
  `Papers.arxiv_2303_17266.isComonotoneFamily_abs_asymUniformMin`,
  `Papers.arxiv_2303_17266.ae_nonpos_prod_asymUniformMin`,
  `Papers.arxiv_2303_17266.asymUniformMin_attains_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_uniform_neg_pos_of_lt_abs`:
  uniform marginals, comonotonicity of absolute values, sign preservation, and exact attainment
  and value of `minExpectedProduct` when `b < |a|`.

## Source correspondence

- Proposition 3.3(1) and Eq. (3.7) (Section 3.1.2):
  `Papers.arxiv_2303_17266.asymUniformMaxCoord`,
  `Papers.arxiv_2303_17266.hasLaw_asymUniformMaxCoord`,
  `Papers.arxiv_2303_17266.isComonotoneFamily_abs_asymUniformMax`,
  `Papers.arxiv_2303_17266.ae_nonneg_prod_asymUniformMax`,
  `Papers.arxiv_2303_17266.asymUniformMax_attains_maxExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_uniform_neg_pos_of_abs_lt`.
- Proposition 3.3(2) and Eq. (3.8) (Section 3.1.2):
  `Papers.arxiv_2303_17266.asymUniformMinCoord`,
  `Papers.arxiv_2303_17266.hasLaw_asymUniformMinCoord`,
  `Papers.arxiv_2303_17266.isComonotoneFamily_abs_asymUniformMin`,
  `Papers.arxiv_2303_17266.ae_nonpos_prod_asymUniformMin`,
  `Papers.arxiv_2303_17266.asymUniformMin_attains_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_uniform_neg_pos_of_lt_abs`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2303_17266

/-! ### 1. Exact Copula Coordinate Transforms -/

/-- Coordinate transform for the maximizing copula of `d` identical `U[a, b]` marginals when
`a < 0 < b` and `|a| < b`, with cutoff `c = -2a / (b - a)`. -/
def asymUniformMaxCoord (d : ℕ) (a b : ℝ) (i : Fin d) (u v : ℝ) : ℝ :=
  let c : ℝ := -2 * a / (b - a)
  let I : ℝ := if c < u then 1 else 0
  let K : ℝ := if c / 2 < u then 1 else 0
  let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
  if i.val < d - 2 then u
  else if i.val = d - 2 then
    (1 - I) * (K * J * u + K * (1 - J) * (c - u) +
      (1 - K) * J * u + (1 - K) * (1 - J) * (c - u)) + I * u
  else
    (1 - I) * (K * J * u + K * (1 - J) * (c - u) +
      (1 - K) * J * (c - u) + (1 - K) * (1 - J) * u) + I * u

/-- Definitional unfolding of `Papers.arxiv_2303_17266.asymUniformMaxCoord`. -/
theorem asymUniformMaxCoord_def (d : ℕ) (a b : ℝ) (i : Fin d) (u v : ℝ) :
    asymUniformMaxCoord d a b i u v =
      let c : ℝ := -2 * a / (b - a)
      let I : ℝ := if c < u then 1 else 0
      let K : ℝ := if c / 2 < u then 1 else 0
      let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
      if i.val < d - 2 then u
      else if i.val = d - 2 then
        (1 - I) * (K * J * u + K * (1 - J) * (c - u) +
          (1 - K) * J * u + (1 - K) * (1 - J) * (c - u)) + I * u
      else
        (1 - I) * (K * J * u + K * (1 - J) * (c - u) +
          (1 - K) * J * (c - u) + (1 - K) * (1 - J) * u) + I * u := (rfl)

/-- Branch formula of `asymUniformMaxCoord` for the first `d - 2` coordinates (`i.val < d - 2`). -/
@[simp]
theorem asymUniformMaxCoord_lt {d : ℕ} (a b : ℝ) {i : Fin d} (hi : i.val < d - 2) (u v : ℝ) :
    asymUniformMaxCoord d a b i u v = u := by
  rw [asymUniformMaxCoord_def]
  simp [hi]

/-- Branch formula of `asymUniformMaxCoord` for coordinate `d - 2`. -/
theorem asymUniformMaxCoord_sub_two {d : ℕ} (a b : ℝ) {i : Fin d} (hi : i.val = d - 2)
    (u v : ℝ) :
    asymUniformMaxCoord d a b i u v =
      if -2 * a / (b - a) < u then u
      else if (1 / 2 : ℝ) < v then u
      else -2 * a / (b - a) - u := by
  rw [asymUniformMaxCoord_def]
  simp only [hi, lt_self_iff_false, ↓reduceIte]
  split_ifs <;> ring

/-- Branch formula of `asymUniformMaxCoord` for coordinate `d - 1` (assuming `2 ≤ d`). -/
theorem asymUniformMaxCoord_sub_one {d : ℕ} (hd2 : 2 ≤ d) (a b : ℝ) {i : Fin d}
    (hi : i.val = d - 1) (u v : ℝ) :
    asymUniformMaxCoord d a b i u v =
      if -2 * a / (b - a) < u then u
      else if (-2 * a / (b - a)) / 2 < u then
        if (1 / 2 : ℝ) < v then u else -2 * a / (b - a) - u
      else
        if (1 / 2 : ℝ) < v then -2 * a / (b - a) - u else u := by
  have hlt : ¬ i.val < d - 2 := by omega
  have hne : i.val ≠ d - 2 := by omega
  rw [asymUniformMaxCoord_def]
  simp only [hlt, hne, ↓reduceIte]
  split_ifs <;> ring

/-- Coordinate transform for the minimizing copula of `d` identical `U[a, b]` marginals when
`a < 0 < b` and `b < |a|`, with cutoff `c = (-b - a) / (b - a)`. -/
def asymUniformMinCoord (d : ℕ) (a b : ℝ) (i : Fin d) (u v : ℝ) : ℝ :=
  let c : ℝ := (-b - a) / (b - a)
  let I : ℝ := if u < c then 1 else 0
  let K : ℝ := if (1 + c) / 2 < u then 1 else 0
  let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
  if i.val < d - 2 then u
  else if i.val = d - 2 then
    (1 - I) * (K * J * u + K * (1 - J) * (1 + c - u) +
      (1 - K) * J * u + (1 - K) * (1 - J) * (1 + c - u)) + I * u
  else
    (1 - I) * (K * J * (1 + c - u) + K * (1 - J) * u +
      (1 - K) * J * u + (1 - K) * (1 - J) * (1 + c - u)) + I * u

/-- Definitional unfolding of `Papers.arxiv_2303_17266.asymUniformMinCoord`. -/
theorem asymUniformMinCoord_def (d : ℕ) (a b : ℝ) (i : Fin d) (u v : ℝ) :
    asymUniformMinCoord d a b i u v =
      let c : ℝ := (-b - a) / (b - a)
      let I : ℝ := if u < c then 1 else 0
      let K : ℝ := if (1 + c) / 2 < u then 1 else 0
      let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
      if i.val < d - 2 then u
      else if i.val = d - 2 then
        (1 - I) * (K * J * u + K * (1 - J) * (1 + c - u) +
          (1 - K) * J * u + (1 - K) * (1 - J) * (1 + c - u)) + I * u
      else
        (1 - I) * (K * J * (1 + c - u) + K * (1 - J) * u +
          (1 - K) * J * u + (1 - K) * (1 - J) * (1 + c - u)) + I * u := (rfl)

/-- Branch formula of `asymUniformMinCoord` for the first `d - 2` coordinates (`i.val < d - 2`). -/
@[simp]
theorem asymUniformMinCoord_lt {d : ℕ} (a b : ℝ) {i : Fin d} (hi : i.val < d - 2) (u v : ℝ) :
    asymUniformMinCoord d a b i u v = u := by
  rw [asymUniformMinCoord_def]
  simp [hi]

/-- Branch formula of `asymUniformMinCoord` for coordinate `d - 2`. -/
theorem asymUniformMinCoord_sub_two {d : ℕ} (a b : ℝ) {i : Fin d} (hi : i.val = d - 2)
    (u v : ℝ) :
    asymUniformMinCoord d a b i u v =
      if u < (-b - a) / (b - a) then u
      else if (1 / 2 : ℝ) < v then u
      else 1 + (-b - a) / (b - a) - u := by
  rw [asymUniformMinCoord_def]
  simp only [hi, lt_self_iff_false, ↓reduceIte]
  split_ifs <;> ring

/-- Branch formula of `asymUniformMinCoord` for coordinate `d - 1` (assuming `2 ≤ d`). -/
theorem asymUniformMinCoord_sub_one {d : ℕ} (hd2 : 2 ≤ d) (a b : ℝ) {i : Fin d}
    (hi : i.val = d - 1) (u v : ℝ) :
    asymUniformMinCoord d a b i u v =
      if u < (-b - a) / (b - a) then u
      else if (1 + (-b - a) / (b - a)) / 2 < u then
        if (1 / 2 : ℝ) < v then 1 + (-b - a) / (b - a) - u else u
      else
        if (1 / 2 : ℝ) < v then u else 1 + (-b - a) / (b - a) - u := by
  have hlt : ¬ i.val < d - 2 := by omega
  have hne : i.val ≠ d - 2 := by omega
  rw [asymUniformMinCoord_def]
  simp only [hlt, hne, ↓reduceIte]
  split_ifs <;> ring

/-! ### 2. Private Measure-Theoretic & Uniform Distribution Helpers -/

private lemma measurable_asymUniformMaxCoord (d : ℕ) (a b : ℝ) (i : Fin d) :
    Measurable fun p : ℝ × ℝ ↦ asymUniformMaxCoord d a b i p.1 p.2 := by
  unfold asymUniformMaxCoord
  dsimp only
  have hI : Measurable fun p : ℝ × ℝ ↦ if -2 * a / (b - a) < p.1 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hK : Measurable fun p : ℝ × ℝ ↦ if -2 * a / (b - a) / 2 < p.1 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hJ : Measurable fun p : ℝ × ℝ ↦ if (1 / 2 : ℝ) < p.2 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
  by_cases h1 : i.val < d - 2
  · simpa only [h1, ↓reduceIte] using measurable_fst
  · by_cases h2 : i.val = d - 2
    · simp only [h2, ↓reduceIte]
      fun_prop
    · simp only [h1, h2, ↓reduceIte]
      fun_prop

private lemma measurable_asymUniformMinCoord (d : ℕ) (a b : ℝ) (i : Fin d) :
    Measurable fun p : ℝ × ℝ ↦ asymUniformMinCoord d a b i p.1 p.2 := by
  unfold asymUniformMinCoord
  dsimp only
  have hI : Measurable fun p : ℝ × ℝ ↦ if p.1 < (-b - a) / (b - a) then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
  have hK : Measurable fun p : ℝ × ℝ ↦
      if (1 + (-b - a) / (b - a)) / 2 < p.1 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hJ : Measurable fun p : ℝ × ℝ ↦ if (1 / 2 : ℝ) < p.2 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
  by_cases h1 : i.val < d - 2
  · simpa only [h1, ↓reduceIte] using measurable_fst
  · by_cases h2 : i.val = d - 2
    · simp only [h2, ↓reduceIte]
      fun_prop
    · simp only [h1, h2, ↓reduceIte]
      fun_prop

private lemma map_sub_left_volume_Ioo {p q : ℝ} :
    (volume.restrict (Set.Ioo p q)).map (fun u : ℝ ↦ (p + q) - u) =
      volume.restrict (Set.Ioo p q) := by
  have hpre : (fun u : ℝ ↦ (p + q) - u) ⁻¹' Set.Ioo p q = Set.Ioo p q := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmeas : Measurable (fun u : ℝ ↦ (p + q) - u) := measurable_const.sub measurable_id
  calc (volume.restrict (Set.Ioo p q)).map (fun u : ℝ ↦ (p + q) - u)
      = (volume.restrict ((fun u : ℝ ↦ (p + q) - u) ⁻¹' Set.Ioo p q)).map
          (fun u : ℝ ↦ (p + q) - u) := by rw [hpre]
    _ = (volume.map (fun u : ℝ ↦ (p + q) - u)).restrict (Set.Ioo p q) :=
          (Measure.restrict_map hmeas measurableSet_Ioo).symm
    _ = volume.restrict (Set.Ioo p q) := by
          rw [(volume.measurePreserving_sub_left (p + q)).map_eq]

private lemma map_piecewise_sub_left_half {p q r : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hr : r = p + q) :
    ∀ {f : ℝ × ℝ → ℝ},
      Measurable f →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ p → u ≠ q → u ∉ Set.Ioo p q →
        ∀ v ∈ Set.Ioo (0 : ℝ) 1, f (u, v) = u) →
      (∀ u ∈ Set.Ioo p q,
        ((∀ v ∈ Set.Ioo (1 / 2 : ℝ) 1, f (u, v) = u) ∧
         (∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2), f (u, v) = r - u)) ∨
        ((∀ v ∈ Set.Ioo (1 / 2 : ℝ) 1, f (u, v) = r - u) ∧
         (∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2), f (u, v) = u))) →
      (unitUniformMeasure.prod unitUniformMeasure).map f = unitUniformMeasure := by
  intro f hf houtside hsplit
  rw [unitUniformMeasure_eq_Ioo]
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [← unitUniformMeasure_eq_Ioo]
    infer_instance
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have hslice : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ p → u ≠ q →
      μ (Prod.mk u ⁻¹' (f ⁻¹' s)) =
        if u ∈ Set.Ioo p q then
          (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u))
        else
          s.indicator 1 u := by
    intro u hu hup huq
    by_cases hupq : u ∈ Set.Ioo p q
    · rw [ite_eq_left hupq]
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
        Set.disjoint_left.mpr fun v hv1 hv2 ↦ not_lt.mpr hv1.2.le hv2.1
      have hμ_decomp : μ = volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)) +
          volume.restrict (Set.Ioo (1 / 2 : ℝ) 1) := by
        have hae : (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 : Set ℝ) =ᵐ[volume]
            Set.Ioo (0 : ℝ) 1 := by
          have hdiff : Set.Ioo (0 : ℝ) 1 \ (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1) =
              {(1 / 2 : ℝ)} := by
            ext v
            simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
            constructor
            · rintro ⟨⟨hv0, hv1⟩, hnot⟩
              push Not at hnot
              have hle1 : (1 / 2 : ℝ) ≤ v := hnot.1 hv0
              have hle2 : v ≤ 1 / 2 := le_of_not_gt fun hgt ↦ not_lt.mpr (hnot.2 hgt) hv1
              linarith
            · rintro rfl
              refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
              simp
          have hsub : Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
            intro v hv
            rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [ae_eq_set]
          refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty, ?_⟩
          rw [hdiff]
          exact measure_singleton _
        rw [← Measure.restrict_union hdisj measurableSet_Ioo]
        exact (Measure.restrict_congr_set hae).symm
      rw [hμ_decomp, add_apply]
      have hvol1 : volume (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have hvol2 : volume (Set.Ioo (1 / 2 : ℝ) 1) = 1 / 2 := by
        rw [Real.volume_Ioo]
        norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one]
      have heval : ∀ (A : Set ℝ) (y : ℝ), MeasurableSet A →
          (∀ v ∈ A, f (u, v) = y) →
          volume.restrict A (Prod.mk u ⁻¹' (f ⁻¹' s)) = volume A * s.indicator 1 y := by
        intro A y hA hfy
        rw [Measure.restrict_apply' hA]
        by_cases hy : y ∈ s
        · have hinter : Prod.mk u ⁻¹' (f ⁻¹' s) ∩ A = A := by
            ext v
            simp only [mem_inter_iff, mem_preimage, and_iff_right_iff_imp]
            intro hv
            simpa only [hfy v hv] using hy
          rw [hinter, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
        · have hinter : Prod.mk u ⁻¹' (f ⁻¹' s) ∩ A = ∅ := by
            ext v
            simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
            intro hfv hv
            exact hy (hfy v hv ▸ hfv)
          rw [hinter, measure_empty, Set.indicator_of_notMem hy, mul_zero]
      rcases hsplit u hupq with ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩
      · rw [heval _ (r - u) measurableSet_Ioo hlo, heval _ u measurableSet_Ioo hhi,
          hvol1, hvol2, mul_add, add_comm]
      · rw [heval _ u measurableSet_Ioo hlo, heval _ (r - u) measurableSet_Ioo hhi,
          hvol1, hvol2, mul_add]
    · rw [ite_eq_right hupq]
      have hconst : ∀ v ∈ Set.Ioo (0 : ℝ) 1, f (u, v) = u := houtside u hu hup huq hupq
      by_cases hus : u ∈ s
      · have hpre : Prod.mk u ⁻¹' (f ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
          ext v
          simp only [mem_inter_iff, mem_preimage, and_iff_right_iff_imp]
          intro hv
          simpa only [hconst v hv] using hus
        change volume.restrict (Set.Ioo (0 : ℝ) 1) (Prod.mk u ⁻¹' (f ⁻¹' s)) = s.indicator 1 u
        rw [Measure.restrict_apply' measurableSet_Ioo, hpre, Real.volume_Ioo, sub_zero,
          ENNReal.ofReal_one, Set.indicator_of_mem hus, Pi.one_apply]
      · have hpre : Prod.mk u ⁻¹' (f ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
          ext v
          simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hfv hv
          exact hus (hconst v hv ▸ hfv)
        change volume.restrict (Set.Ioo (0 : ℝ) 1) (Prod.mk u ⁻¹' (f ⁻¹' s)) = s.indicator 1 u
        rw [Measure.restrict_apply' measurableSet_Ioo, hpre, measure_empty,
          Set.indicator_of_notMem hus]
  have hae_ne : ∀ᵐ u ∂μ, u ≠ p ∧ u ≠ q := by
    have hp0 : ∀ᵐ u ∂μ, u ≠ p := by
      rw [ae_iff]
      have hs' : {u : ℝ | ¬ u ≠ p} = {p} := by ext u; simp
      rw [hs', Measure.restrict_apply (measurableSet_singleton p)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton p)
    have hq0 : ∀ᵐ u ∂μ, u ≠ q := by
      rw [ae_iff]
      have hs' : {u : ℝ | ¬ u ≠ q} = {q} := by ext u; simp
      rw [hs', Measure.restrict_apply (measurableSet_singleton q)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton q)
    exact hp0.and hq0
  have hcongr : (∫⁻ u, μ (Prod.mk u ⁻¹' (f ⁻¹' s)) ∂μ) =
      ∫⁻ u, (if u ∈ Set.Ioo p q then
        (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u))
      else
        s.indicator 1 u) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with u hu ⟨hup, huq⟩
    exact hslice u hu hup huq
  rw [hcongr]
  have hpq_sub : Set.Ioo p q ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨hp.trans_lt hu.1, hu.2.trans_le hq⟩
  have hμ_split : μ = volume.restrict (Set.Ioo p q) +
      volume.restrict (Set.Ioo (0 : ℝ) 1 \ Set.Ioo p q) := by
    have hunion : Set.Ioo p q ∪ (Set.Ioo (0 : ℝ) 1 \ Set.Ioo p q) = Set.Ioo (0 : ℝ) 1 :=
      Set.union_sdiff_cancel hpq_sub
    rw [← Measure.restrict_union disjoint_sdiff_self_right
      (measurableSet_Ioo.diff measurableSet_Ioo), hunion]
  rw [hμ_split, lintegral_add_measure]
  have hpart1 :
      (∫⁻ u, (if u ∈ Set.Ioo p q then
          (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u))
        else s.indicator 1 u) ∂(volume.restrict (Set.Ioo p q))) =
      volume.restrict (Set.Ioo p q) s := by
    have hae1 : (fun u ↦ if u ∈ Set.Ioo p q then
          (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u))
        else s.indicator 1 u) =ᵐ[volume.restrict (Set.Ioo p q)]
        fun u ↦ (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [ite_eq_left hu]
    have hmeas_ind1 : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator hs
    have hmeas_sum : Measurable fun u : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) u +
        s.indicator (1 : ℝ → ℝ≥0∞) (r - u) :=
      hmeas_ind1.add (hmeas_ind1.comp (measurable_const.sub measurable_id))
    rw [lintegral_congr_ae hae1, lintegral_const_mul _ hmeas_sum,
      lintegral_add_left hmeas_ind1 (fun u : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (r - u))]
    have h1 : ∫⁻ u, s.indicator (1 : ℝ → ℝ≥0∞) u ∂(volume.restrict (Set.Ioo p q)) =
        volume.restrict (Set.Ioo p q) s := lintegral_indicator_one hs
    have h2 : ∫⁻ u, s.indicator (1 : ℝ → ℝ≥0∞) (r - u) ∂(volume.restrict (Set.Ioo p q)) =
        volume.restrict (Set.Ioo p q) s := by
      rw [hr]
      have hmp := map_sub_left_volume_Ioo (p := p) (q := q)
      have hmeas_sub : Measurable (fun u : ℝ ↦ (p + q) - u) := measurable_const.sub measurable_id
      have hcomp := lintegral_map hmeas_ind1 hmeas_sub (μ := volume.restrict (Set.Ioo p q))
      rw [hmp, lintegral_indicator_one hs] at hcomp
      exact hcomp.symm
    rw [h1, h2, ← two_mul, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
      one_mul]
  have hpart2 :
      (∫⁻ u, (if u ∈ Set.Ioo p q then
          (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u))
        else s.indicator 1 u) ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 \ Set.Ioo p q))) =
      volume.restrict (Set.Ioo (0 : ℝ) 1 \ Set.Ioo p q) s := by
    have hae2 : (fun u ↦ if u ∈ Set.Ioo p q then
          (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (r - u))
        else s.indicator 1 u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1 \ Set.Ioo p q)]
        fun u ↦ s.indicator 1 u := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff measurableSet_Ioo)] with u hu
      rw [ite_eq_right hu.2]
    rw [lintegral_congr_ae hae2, lintegral_indicator_one hs]
  rw [hpart1, hpart2, ← add_apply, ← hμ_split]

private lemma hasLaw_pair_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ (U ω, V ω)) (unitUniformMeasure.prod unitUniformMeasure) P := by
  refine ⟨hU.aemeasurable.prodMk hV.aemeasurable, ?_⟩
  rw [hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, hU.map_eq, hV.map_eq]

private lemma ae_mem_Ioo_of_hasLaw_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp (hU.map_eq ▸ ae_mem_Ioo_unitUniformMeasure)

private lemma ae_ne_of_hasLaw_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) (c : ℝ) :
    ∀ᵐ ω ∂P, U ω ≠ c := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ≠ c := by
    rw [ae_iff]
    have hs : {u : ℝ | ¬ u ≠ c} = {c} := by ext u; simp
    rw [hs]
    exact measure_singleton c
  exact (ae_map_iff hU.aemeasurable (measurableSet_singleton c).compl).mp (hU.map_eq ▸ h1)

private lemma hasLaw_quantile_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℝ} (hab : a < b) {W : Ω → ℝ} (hW : HasLaw W unitUniformMeasure P) :
    HasLaw (fun ω ↦ (TauCeti.Probability.uniformMeasure a b).quantile (W ω))
      (TauCeti.Probability.uniformMeasure a b) P := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hW_Ioo : HasLaw W (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    rwa [← unitUniformMeasure_eq_Ioo]
  exact (TauCeti.Probability.uniformMeasure a b).measurePreserving_quantile.hasLaw.comp hW_Ioo

private lemma memLp_id_uniformMeasure {a b : ℝ} (p : ℝ≥0∞) :
    MemLp id p (TauCeti.Probability.uniformMeasure a b) := by
  refine MemLp.of_bound aestronglyMeasurable_id (max |a| |b|) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b)] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private lemma integrableOn_quantile_abs_uniformMeasure {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (hab : a < b) :
    IntegrableOn
      (fun u ↦ ∏ _ : Fin d, ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u)
      (Set.Ioo 0 1) volume := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  exact integrableOn_quantile_abs_of_memLp hd (F := fun _ : Fin d ↦
    TauCeti.Probability.uniformMeasure a b) (fun _ ↦ memLp_id_uniformMeasure d)

private lemma integral_pow_abs_uniformMeasure {d : ℕ} {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (∫ x, |x| ^ d ∂(TauCeti.Probability.uniformMeasure a b)) =
      (b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a)) := by
  have hab : a < b := ha.trans hb
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ d) volume a 0 :=
    (continuous_abs.pow d).intervalIntegrable a 0
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ d) volume 0 b :=
    (continuous_abs.pow d).intervalIntegrable 0 b
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : (∫ x in a..0, |x| ^ d) = (-a) ^ (d + 1) / (d + 1 : ℝ) := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ |x| ^ d) (fun x : ℝ ↦ (-x) ^ d) (Set.uIcc a 0) := by
      intro x hx
      rw [Set.uIcc_of_le ha.le] at hx
      dsimp only
      rw [abs_of_nonpos hx.2]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x ^ d), neg_zero, integral_pow]
    simp
  have h2 : (∫ x in (0 : ℝ)..b, |x| ^ d) = b ^ (d + 1) / (d + 1 : ℝ) := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ |x| ^ d) (fun x : ℝ ↦ x ^ d) (Set.uIcc 0 b) := by
      intro x hx
      rw [Set.uIcc_of_le hb.le] at hx
      dsimp only
      rw [abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    simp
  rw [h1, h2, abs_of_neg ha]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hba, hd1]
  ring

private lemma integral_quantile_abs_pow_uniformMeasure {d : ℕ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) :
    (∫ u in (0 : ℝ)..1,
      ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d) =
      (b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a)) := by
  have hab : a < b := ha.trans hb
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let G : Measure ℝ := (TauCeti.Probability.uniformMeasure a b).map (|·|)
  have hmp : MeasurePreserving G.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) G :=
    G.measurePreserving_quantile
  have h1 : (∫ u in (0 : ℝ)..1, G.quantile u ^ d) =
      ∫ u in Set.Ioo (0 : ℝ) 1, G.quantile u ^ d := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
  have h2 : (∫ u in Set.Ioo (0 : ℝ) 1, G.quantile u ^ d) = ∫ y, y ^ d ∂G := by
    have hmeas_q : AEMeasurable G.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (Measure.measurable_quantile G).aemeasurable
    have hcomp := integral_map hmeas_q (f := fun y : ℝ ↦ y ^ d) (by fun_prop)
    rw [hmp.map_eq] at hcomp
    exact hcomp.symm
  have h3 : (∫ y, y ^ d ∂G) = ∫ x, |x| ^ d ∂(TauCeti.Probability.uniformMeasure a b) :=
    integral_map continuous_abs.measurable.aemeasurable (by fun_prop)
  rw [h1, h2, h3, integral_pow_abs_uniformMeasure ha hb]

private lemma odd_sub_two {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) : Odd (d - 2) := by
  rcases hd_odd with ⟨k, rfl⟩
  cases k with
  | zero => omega
  | succ k' =>
    refine ⟨k', ?_⟩
    omega

private lemma prod_fin_split_two {d : ℕ} (hd2 : 2 ≤ d) (g : Fin d → ℝ) (y : ℝ)
    (hconst : ∀ i : Fin d, i.val < d - 2 → g i = y) :
    ∏ i : Fin d, g i = g ⟨d - 2, by omega⟩ * (g ⟨d - 1, by omega⟩ * y ^ (d - 2)) := by
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  have hi12 : i1 ≠ i2 := by
    intro h
    have hv : i1.val = i2.val := congrArg Fin.val h
    change d - 2 = d - 1 at hv
    omega
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < d - 2
  have huniv : (Finset.univ : Finset (Fin d)) = insert i1 (insert i2 S) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, S]
    by_cases hlt : i.val < d - 2
    · exact Or.inr (Or.inr hlt)
    · by_cases heq : i.val = d - 2
      · left; exact Fin.ext heq
      · right; left; exact Fin.ext (by change i.val = d - 1; omega)
  have hi1_not : i1 ∉ insert i2 S := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, S]
    refine ⟨hi12, ?_⟩
    change ¬ d - 2 < d - 2
    omega
  have hi2_not : i2 ∉ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    change ¬ d - 1 < d - 2
    omega
  rw [huniv, Finset.prod_insert hi1_not, Finset.prod_insert hi2_not]
  have hS_prod : ∏ i ∈ S, g i = y ^ S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ hconst i (Finset.mem_filter.mp hi).2
  have hS_card : S.card = d - 2 := by
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hi1_not,
      Finset.card_insert_of_notMem hi2_not] at hcard
    omega
  rw [hS_prod, hS_card]

/-! ### 3. Maximizing Copula for `|a| < b` -/

section AsymmetricMax

/-- Every coordinate of `asymUniformMaxCoord` applied to independent `U, V ~ U[0, 1]` has the
standard unit uniform law `unitUniformMeasure` whenever `a < 0 < b`, `|a| < b`, and `2 ≤ d`. -/
theorem hasLaw_asymUniformMaxCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : |a| < b) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ asymUniformMaxCoord d a b i (U ω) (V ω)) unitUniformMeasure P := by
  have hba : 0 < b - a := sub_pos.mpr (ha.trans hb)
  have hneg_a : -a < b := by rwa [abs_of_neg ha] at hab
  let c : ℝ := -2 * a / (b - a)
  have hc1 : c < 1 := (div_lt_one hba).mpr (by linarith)
  have hpair := hasLaw_pair_unitUniform hU hV hUV
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ asymUniformMaxCoord d a b i p.1 p.2 :=
    measurable_asymUniformMaxCoord d a b i
  have hmap_eq : (unitUniformMeasure.prod unitUniformMeasure).map
      (fun p : ℝ × ℝ ↦ asymUniformMaxCoord d a b i p.1 p.2) = unitUniformMeasure := by
    by_cases hlt : i.val < d - 2
    · have hfn : (fun p : ℝ × ℝ ↦ asymUniformMaxCoord d a b i p.1 p.2) = Prod.fst := by
        ext ⟨u, v⟩
        exact asymUniformMaxCoord_lt a b hlt u v
      rw [hfn, Measure.map_fst_prod, measure_univ, one_smul]
    · by_cases heq : i.val = d - 2
      · refine map_piecewise_sub_left_half (p := 0) (q := c) (r := c) le_rfl hc1.le
          (zero_add c).symm hf_meas ?_ ?_
        · intro u hu _ huc hnot v _
          have hcu : c < u := by
            have hle : c ≤ u := by
              by_contra hlt'
              push Not at hlt'
              exact hnot ⟨hu.1, hlt'⟩
            exact lt_of_le_of_ne hle huc.symm
          rw [asymUniformMaxCoord_sub_two a b heq, ite_eq_left hcu]
        · intro u hu
          left
          refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rw [asymUniformMaxCoord_sub_two a b heq, ite_eq_right (not_lt.mpr hu.2.le),
              ite_eq_left hv.1]
          · rw [asymUniformMaxCoord_sub_two a b heq, ite_eq_right (not_lt.mpr hu.2.le),
              ite_eq_right (not_lt.mpr hv.2.le)]
      · have hi1 : i.val = d - 1 := by omega
        refine map_piecewise_sub_left_half (p := 0) (q := c) (r := c) le_rfl hc1.le
          (zero_add c).symm hf_meas ?_ ?_
        · intro u hu _ huc hnot v _
          have hcu : c < u := by
            have hle : c ≤ u := by
              by_contra hlt'
              push Not at hlt'
              exact hnot ⟨hu.1, hlt'⟩
            exact lt_of_le_of_ne hle huc.symm
          rw [asymUniformMaxCoord_sub_one hd2 a b hi1, ite_eq_left hcu]
        · intro u hu
          by_cases hku : c / 2 < u
          · left
            refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
            · rw [asymUniformMaxCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.2.le),
                ite_eq_left hku, ite_eq_left hv.1]
            · rw [asymUniformMaxCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.2.le),
                ite_eq_left hku, ite_eq_right (not_lt.mpr hv.2.le)]
          · right
            refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
            · rw [asymUniformMaxCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.2.le),
                ite_eq_right hku, ite_eq_left hv.1]
            · rw [asymUniformMaxCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.2.le),
                ite_eq_right hku, ite_eq_right (not_lt.mpr hv.2.le)]
  have hlaw_f : HasLaw (fun p : ℝ × ℝ ↦ asymUniformMaxCoord d a b i p.1 p.2)
      unitUniformMeasure (unitUniformMeasure.prod unitUniformMeasure) :=
    ⟨hf_meas.aemeasurable, hmap_eq⟩
  exact hlaw_f.comp hpair

/-- Each quantile-transformed coordinate `X i = F⁻¹(asymUniformMaxCoord d a b i U V)` has law
`uniformMeasure a b`. -/
theorem hasLaw_uniformMeasure_asymUniformMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : |a| < b) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ (TauCeti.Probability.uniformMeasure a b).quantile
      (asymUniformMaxCoord d a b i (U ω) (V ω)))
      (TauCeti.Probability.uniformMeasure a b) P :=
  hasLaw_quantile_uniformMeasure (ha.trans hb)
    (hasLaw_asymUniformMaxCoord hd2 ha hb hab hU hV hUV i)

private lemma abs_quantile_asymUniformMaxCoord {d : ℕ} (hd2 : 2 ≤ d) {a b u v : ℝ}
    (ha : a < 0) (hb : 0 < b) (hab : |a| < b)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (huc : u ≠ -2 * a / (b - a)) (i : Fin d) :
    |(TauCeti.Probability.uniformMeasure a b).quantile (asymUniformMaxCoord d a b i u v)| =
      (b - a) * |u - (-2 * a / (b - a)) / 2| := by
  have hab_lt : a < b := ha.trans hb
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hneg_a : -a < b := by rwa [abs_of_neg ha] at hab
  let c : ℝ := -2 * a / (b - a)
  have hc1 : c < 1 := (div_lt_one hba).mpr (by linarith)
  have hq_formula : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (TauCeti.Probability.uniformMeasure a b).quantile w = (b - a) * (w - c / 2) := by
    intro w hw
    rw [TauCeti.Probability.quantile_uniformMeasure hab_lt hw]
    dsimp only [c]
    field_simp [hba.ne']
    ring
  have hmem : asymUniformMaxCoord d a b i u v ∈ Set.Ioo (0 : ℝ) 1 := by
    by_cases hlt : i.val < d - 2
    · rw [asymUniformMaxCoord_lt a b hlt]; exact hu
    · by_cases heq : i.val = d - 2
      · rw [asymUniformMaxCoord_sub_two a b heq]
        change (if c < u then u else if (1 / 2 : ℝ) < v then u else c - u) ∈ Set.Ioo 0 1
        split_ifs with h1 _
        · exact hu
        · exact hu
        · have hlt' : u < c := lt_of_le_of_ne (not_lt.mp h1) huc
          exact ⟨by linarith, by linarith [hu.1]⟩
      · have hi1 : i.val = d - 1 := by omega
        rw [asymUniformMaxCoord_sub_one hd2 a b hi1]
        change (if c < u then u else if c / 2 < u then
          if (1 / 2 : ℝ) < v then u else c - u
        else if (1 / 2 : ℝ) < v then c - u else u) ∈ Set.Ioo 0 1
        split_ifs with h1 _ _ _
        · exact hu
        · exact hu
        · have hlt' : u < c := lt_of_le_of_ne (not_lt.mp h1) huc
          exact ⟨by linarith, by linarith [hu.1]⟩
        · have hlt' : u < c := lt_of_le_of_ne (not_lt.mp h1) huc
          exact ⟨by linarith, by linarith [hu.1]⟩
        · exact hu
  rw [hq_formula _ hmem, abs_mul, abs_of_pos hba]
  congr 1
  have hsym : |c - u - c / 2| = |u - c / 2| := by
    have h : c - u - c / 2 = -(u - c / 2) := by ring
    rw [h, abs_neg]
  by_cases hlt : i.val < d - 2
  · rw [asymUniformMaxCoord_lt a b hlt]
  · by_cases heq : i.val = d - 2
    · rw [asymUniformMaxCoord_sub_two a b heq]
      change |((if c < u then u else if (1 / 2 : ℝ) < v then u else c - u) - c / 2)| =
        |u - c / 2|
      split_ifs <;> first | rfl | exact hsym
    · have hi1 : i.val = d - 1 := by omega
      rw [asymUniformMaxCoord_sub_one hd2 a b hi1]
      change |((if c < u then u else if c / 2 < u then
        if (1 / 2 : ℝ) < v then u else c - u
      else if (1 / 2 : ℝ) < v then c - u else u) - c / 2)| = |u - c / 2|
      split_ifs <;> first | rfl | exact hsym

/-- The absolute values `|X i|` of the maximizing uniform construction are comonotonic
(all equal a.e. to `(b - a) * |U - c / 2|`). -/
theorem isComonotoneFamily_abs_asymUniformMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : |a| < b) {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    IsComonotoneFamily P (fun i ω ↦
      |(TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMaxCoord d a b i (U ω) (V ω))|) := by
  let c : ℝ := -2 * a / (b - a)
  let Z : Ω → ℝ := fun ω ↦ |U ω - c / 2|
  have hZ : AEMeasurable Z P :=
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).comp_aemeasurable
      hU.aemeasurable
  have hba : 0 ≤ b - a := sub_nonneg.mpr (ha.trans hb).le
  let f : Fin d → ℝ → ℝ := fun _ z ↦ (b - a) * z
  have hf : ∀ i : Fin d, Monotone (f i) := fun _ x y hxy ↦
    mul_le_mul_of_nonneg_left hxy hba
  refine isComonotoneFamily_of_comp_monotone hZ hf fun i ↦ ?_
  filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU, ae_ne_of_hasLaw_unitUniform hU c]
    with ω hω hne
  exact abs_quantile_asymUniformMaxCoord hd2 ha hb hab hω hne i

/-- In odd dimension `d ≥ 3`, the product `∏ i, X i` of the maximizing asymmetric uniform
construction is almost surely non-negative. -/
theorem ae_nonneg_prod_asymUniformMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : |a| < b) {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, 0 ≤ ∏ i : Fin d,
      (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMaxCoord d a b i (U ω) (V ω)) := by
  have hab_lt : a < b := ha.trans hb
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hneg_a : -a < b := by rwa [abs_of_neg ha] at hab
  let c : ℝ := -2 * a / (b - a)
  have hc1 : c < 1 := (div_lt_one hba).mpr (by linarith)
  have hq_formula : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (TauCeti.Probability.uniformMeasure a b).quantile w = (b - a) * (w - c / 2) := by
    intro w hw
    rw [TauCeti.Probability.quantile_uniformMeasure hab_lt hw]
    dsimp only [c]
    field_simp [hba.ne']
    ring
  filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU, ae_ne_of_hasLaw_unitUniform hU c]
    with ω hu hne
  let u : ℝ := U ω
  let v : ℝ := V ω
  set y : ℝ := (b - a) * (u - c / 2)
  rw [prod_fin_split_two hd2 _ y fun i hlt ↦ by
    rw [asymUniformMaxCoord_lt a b hlt, hq_formula u hu]]
  have hodd : Odd (d - 2) := odd_sub_two hd_odd hd2
  by_cases hcu : c < u
  · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMaxCoord d a b ⟨d - 2, by omega⟩ u v) = y := by
      rw [asymUniformMaxCoord_sub_two a b rfl, ite_eq_left hcu, hq_formula u hu]
    have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMaxCoord d a b ⟨d - 1, by omega⟩ u v) = y := by
      rw [asymUniformMaxCoord_sub_one hd2 a b rfl, ite_eq_left hcu, hq_formula u hu]
    rw [hq1, hq2]
    have hc0 : 0 < c := div_pos (by linarith) hba
    have hpos : 0 ≤ y := mul_nonneg hba.le (by linarith)
    exact mul_nonneg hpos (mul_nonneg hpos (pow_nonneg hpos _))
  · have hlt_c : u < c := lt_of_le_of_ne (not_lt.mp hcu) hne
    have hcmem : c - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.1]⟩
    have hq_sym : (TauCeti.Probability.uniformMeasure a b).quantile (c - u) = -y := by
      rw [hq_formula (c - u) hcmem]
      dsimp only [y]
      ring
    by_cases hku : c / 2 < u
    · have hy_nn : 0 ≤ y := mul_nonneg hba.le (by linarith)
      by_cases hj : (1 / 2 : ℝ) < v
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 2, by omega⟩ u v) = y := by
          rw [asymUniformMaxCoord_sub_two a b rfl, ite_eq_right hcu, ite_eq_left hj,
            hq_formula u hu]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 1, by omega⟩ u v) = y := by
          rw [asymUniformMaxCoord_sub_one hd2 a b rfl, ite_eq_right hcu, ite_eq_left hku,
            ite_eq_left hj, hq_formula u hu]
        rw [hq1, hq2]
        exact mul_nonneg hy_nn (mul_nonneg hy_nn (pow_nonneg hy_nn _))
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 2, by omega⟩ u v) = -y := by
          rw [asymUniformMaxCoord_sub_two a b rfl, ite_eq_right hcu, ite_eq_right hj, hq_sym]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 1, by omega⟩ u v) = -y := by
          rw [asymUniformMaxCoord_sub_one hd2 a b rfl, ite_eq_right hcu, ite_eq_left hku,
            ite_eq_right hj, hq_sym]
        rw [hq1, hq2]
        have hmul : -y * (-y * y ^ (d - 2)) = y * (y * y ^ (d - 2)) := by ring
        rw [hmul]
        exact mul_nonneg hy_nn (mul_nonneg hy_nn (pow_nonneg hy_nn _))
    · have hy_np : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hba.le (by linarith)
      have hy_pow_np : y ^ (d - 2) ≤ 0 := hodd.pow_nonpos hy_np
      by_cases hj : (1 / 2 : ℝ) < v
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 2, by omega⟩ u v) = y := by
          rw [asymUniformMaxCoord_sub_two a b rfl, ite_eq_right hcu, ite_eq_left hj,
            hq_formula u hu]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 1, by omega⟩ u v) = -y := by
          rw [asymUniformMaxCoord_sub_one hd2 a b rfl, ite_eq_right hcu, ite_eq_right hku,
            ite_eq_left hj, hq_sym]
        rw [hq1, hq2]
        have hmul : y * (-y * y ^ (d - 2)) = (-y) * ((-y) * (-y ^ (d - 2))) := by ring
        rw [hmul]
        exact mul_nonneg (neg_nonneg.mpr hy_np)
          (mul_nonneg (neg_nonneg.mpr hy_np) (neg_nonneg.mpr hy_pow_np))
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 2, by omega⟩ u v) = -y := by
          rw [asymUniformMaxCoord_sub_two a b rfl, ite_eq_right hcu, ite_eq_right hj, hq_sym]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMaxCoord d a b ⟨d - 1, by omega⟩ u v) = y := by
          rw [asymUniformMaxCoord_sub_one hd2 a b rfl, ite_eq_right hcu, ite_eq_right hku,
            ite_eq_right hj, hq_formula u hu]
        rw [hq1, hq2]
        have hmul : -y * (y * y ^ (d - 2)) = (-y) * ((-y) * (-y ^ (d - 2))) := by ring
        rw [hmul]
        exact mul_nonneg (neg_nonneg.mpr hy_np)
          (mul_nonneg (neg_nonneg.mpr hy_np) (neg_nonneg.mpr hy_pow_np))

/-- **Attainment of the maximum expected product for asymmetric uniform marginals with `|a| < b`**:
for odd `d ≥ 3`, `a < 0 < b`, `|a| < b`, and independent `U, V ~ U[0, 1]`, the random vector
`X i = F⁻¹(asymUniformMaxCoord d a b i U V)` has `U[a, b]` marginals and attains
`maxExpectedProduct (fun _ : Fin d ↦ uniformMeasure a b)`, equal to both the comonotonic
absolute-value quantile integral and `(b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a))`. -/
theorem asymUniformMax_attains_maxExpectedProduct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hab : |a| < b) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    let F : Fin d → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure a b
    let X : Fin d → Ω → ℝ := fun i ω ↦
      (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMaxCoord d a b i (U ω) (V ω))
    (∀ i, HasLaw (X i) (F i) P) ∧
      expectedProduct P X = maxExpectedProduct F ∧
      maxExpectedProduct F =
        ∫ u in (0 : ℝ)..1,
          ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d ∧
      maxExpectedProduct F = (b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a)) := by
  have hab_lt : a < b := ha.trans hb
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab_lt
  have hX := fun i ↦ hasLaw_uniformMeasure_asymUniformMax hd2 ha hb hab hU hV hUV i
  have hcom := isComonotoneFamily_abs_asymUniformMax (V := V) hd2 ha hb hab hU
  have hnn := ae_nonneg_prod_asymUniformMax (V := V) hd_odd hd2 ha hb hab hU
  have hq := integrableOn_quantile_abs_uniformMeasure (d := d) (by omega) hab_lt
  obtain ⟨h1, h2⟩ := maxExpectedProduct_eq_of_comonotone_abs_nonneg hX hcom hnn hq
  have hpow : (∫ u in (0 : ℝ)..1,
        ∏ _ : Fin d, ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u) =
      ∫ u in (0 : ℝ)..1,
        ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow] at h2
  exact ⟨hX, h1, h2, h2.trans (integral_quantile_abs_pow_uniformMeasure ha hb)⟩

/-- Exact closed-form evaluation of `maxExpectedProduct` for `d` identical `U[a, b]` marginals
when `d` is odd, `2 ≤ d`, `a < 0 < b`, and `|a| < b`. -/
theorem maxExpectedProduct_uniform_neg_pos_of_abs_lt {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hab : |a| < b) :
    maxExpectedProduct (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure a b) =
      ∫ u in (0 : ℝ)..1,
        ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d ∧
      maxExpectedProduct (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure a b) =
        (b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a)) := by
  let P : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hU : HasLaw (Prod.fst : ℝ × ℝ → ℝ) unitUniformMeasure P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hV : HasLaw (Prod.snd : ℝ × ℝ → ℝ) unitUniformMeasure P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hUV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := rfl
        rw [hid, Measure.map_id, hU.map_eq, hV.map_eq])
  obtain ⟨_, _, h1, h2⟩ := asymUniformMax_attains_maxExpectedProduct hd_odd hd2 ha hb hab hU hV hUV
  exact ⟨h1, h2⟩

end AsymmetricMax

/-! ### 4. Minimizing Copula for `b < |a|` -/

section AsymmetricMin

/-- Every coordinate of `asymUniformMinCoord` applied to independent `U, V ~ U[0, 1]` has the
standard unit uniform law `unitUniformMeasure` whenever `a < 0 < b`, `b < |a|`, and `2 ≤ d`. -/
theorem hasLaw_asymUniformMinCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : b < |a|) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ asymUniformMinCoord d a b i (U ω) (V ω)) unitUniformMeasure P := by
  have hba : 0 < b - a := sub_pos.mpr (ha.trans hb)
  have hb_neg_a : b < -a := by rwa [abs_of_neg ha] at hab
  let c : ℝ := (-b - a) / (b - a)
  have hc0 : 0 < c := div_pos (by linarith) hba
  have hpair := hasLaw_pair_unitUniform hU hV hUV
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ asymUniformMinCoord d a b i p.1 p.2 :=
    measurable_asymUniformMinCoord d a b i
  have hmap_eq : (unitUniformMeasure.prod unitUniformMeasure).map
      (fun p : ℝ × ℝ ↦ asymUniformMinCoord d a b i p.1 p.2) = unitUniformMeasure := by
    by_cases hlt : i.val < d - 2
    · have hfn : (fun p : ℝ × ℝ ↦ asymUniformMinCoord d a b i p.1 p.2) = Prod.fst := by
        ext ⟨u, v⟩
        exact asymUniformMinCoord_lt a b hlt u v
      rw [hfn, Measure.map_fst_prod, measure_univ, one_smul]
    · by_cases heq : i.val = d - 2
      · refine map_piecewise_sub_left_half (p := c) (q := 1) (r := 1 + c) hc0.le le_rfl
          (add_comm 1 c) hf_meas ?_ ?_
        · intro u hu huc _ hnot v _
          have huc_lt : u < c := by
            have hle : u ≤ c := by
              by_contra hgt
              push Not at hgt
              exact hnot ⟨hgt, hu.2⟩
            exact lt_of_le_of_ne hle huc
          rw [asymUniformMinCoord_sub_two a b heq, ite_eq_left huc_lt]
        · intro u hu
          left
          refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rw [asymUniformMinCoord_sub_two a b heq, ite_eq_right (not_lt.mpr hu.1.le),
              ite_eq_left hv.1]
          · rw [asymUniformMinCoord_sub_two a b heq, ite_eq_right (not_lt.mpr hu.1.le),
              ite_eq_right (not_lt.mpr hv.2.le)]
      · have hi1 : i.val = d - 1 := by omega
        refine map_piecewise_sub_left_half (p := c) (q := 1) (r := 1 + c) hc0.le le_rfl
          (add_comm 1 c) hf_meas ?_ ?_
        · intro u hu huc _ hnot v _
          have huc_lt : u < c := by
            have hle : u ≤ c := by
              by_contra hgt
              push Not at hgt
              exact hnot ⟨hgt, hu.2⟩
            exact lt_of_le_of_ne hle huc
          rw [asymUniformMinCoord_sub_one hd2 a b hi1, ite_eq_left huc_lt]
        · intro u hu
          by_cases hku : (1 + c) / 2 < u
          · right
            refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
            · rw [asymUniformMinCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.1.le),
                ite_eq_left hku, ite_eq_left hv.1]
            · rw [asymUniformMinCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.1.le),
                ite_eq_left hku, ite_eq_right (not_lt.mpr hv.2.le)]
          · left
            refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
            · rw [asymUniformMinCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.1.le),
                ite_eq_right hku, ite_eq_left hv.1]
            · rw [asymUniformMinCoord_sub_one hd2 a b hi1, ite_eq_right (not_lt.mpr hu.1.le),
                ite_eq_right hku, ite_eq_right (not_lt.mpr hv.2.le)]
  have hlaw_f : HasLaw (fun p : ℝ × ℝ ↦ asymUniformMinCoord d a b i p.1 p.2)
      unitUniformMeasure (unitUniformMeasure.prod unitUniformMeasure) :=
    ⟨hf_meas.aemeasurable, hmap_eq⟩
  exact hlaw_f.comp hpair

/-- Each quantile-transformed coordinate `X i = F⁻¹(asymUniformMinCoord d a b i U V)` has law
`uniformMeasure a b`. -/
theorem hasLaw_uniformMeasure_asymUniformMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : b < |a|) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ (TauCeti.Probability.uniformMeasure a b).quantile
      (asymUniformMinCoord d a b i (U ω) (V ω)))
      (TauCeti.Probability.uniformMeasure a b) P :=
  hasLaw_quantile_uniformMeasure (ha.trans hb)
    (hasLaw_asymUniformMinCoord hd2 ha hb hab hU hV hUV i)

private lemma abs_quantile_asymUniformMinCoord {d : ℕ} (hd2 : 2 ≤ d) {a b u v : ℝ}
    (ha : a < 0) (hb : 0 < b) (hab : b < |a|)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (huc : u ≠ (-b - a) / (b - a)) (i : Fin d) :
    |(TauCeti.Probability.uniformMeasure a b).quantile (asymUniformMinCoord d a b i u v)| =
      (b - a) * |u - (1 + (-b - a) / (b - a)) / 2| := by
  have hab_lt : a < b := ha.trans hb
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hb_neg_a : b < -a := by rwa [abs_of_neg ha] at hab
  let c : ℝ := (-b - a) / (b - a)
  have hc0 : 0 < c := div_pos (by linarith) hba
  have hq_formula : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (TauCeti.Probability.uniformMeasure a b).quantile w = (b - a) * (w - (1 + c) / 2) := by
    intro w hw
    rw [TauCeti.Probability.quantile_uniformMeasure hab_lt hw]
    dsimp only [c]
    field_simp [hba.ne']
    ring
  have hmem : asymUniformMinCoord d a b i u v ∈ Set.Ioo (0 : ℝ) 1 := by
    by_cases hlt : i.val < d - 2
    · rw [asymUniformMinCoord_lt a b hlt]; exact hu
    · by_cases heq : i.val = d - 2
      · rw [asymUniformMinCoord_sub_two a b heq]
        change (if u < c then u else if (1 / 2 : ℝ) < v then u else 1 + c - u) ∈ Set.Ioo 0 1
        split_ifs with h1 _
        · exact hu
        · exact hu
        · have hgt : c < u := lt_of_le_of_ne (not_lt.mp h1) huc.symm
          exact ⟨by linarith [hu.2], by linarith⟩
      · have hi1 : i.val = d - 1 := by omega
        rw [asymUniformMinCoord_sub_one hd2 a b hi1]
        change (if u < c then u else if (1 + c) / 2 < u then
          if (1 / 2 : ℝ) < v then 1 + c - u else u
        else if (1 / 2 : ℝ) < v then u else 1 + c - u) ∈ Set.Ioo 0 1
        split_ifs with h1 _ _ _
        · exact hu
        · have hgt : c < u := lt_of_le_of_ne (not_lt.mp h1) huc.symm
          exact ⟨by linarith [hu.2], by linarith⟩
        · exact hu
        · exact hu
        · have hgt : c < u := lt_of_le_of_ne (not_lt.mp h1) huc.symm
          exact ⟨by linarith [hu.2], by linarith⟩
  rw [hq_formula _ hmem, abs_mul, abs_of_pos hba]
  congr 1
  have hsym : |1 + c - u - (1 + c) / 2| = |u - (1 + c) / 2| := by
    have h : 1 + c - u - (1 + c) / 2 = -(u - (1 + c) / 2) := by ring
    rw [h, abs_neg]
  by_cases hlt : i.val < d - 2
  · rw [asymUniformMinCoord_lt a b hlt]
  · by_cases heq : i.val = d - 2
    · rw [asymUniformMinCoord_sub_two a b heq]
      change |((if u < c then u else if (1 / 2 : ℝ) < v then u else 1 + c - u) -
        (1 + c) / 2)| = |u - (1 + c) / 2|
      split_ifs <;> first | rfl | exact hsym
    · have hi1 : i.val = d - 1 := by omega
      rw [asymUniformMinCoord_sub_one hd2 a b hi1]
      change |((if u < c then u else if (1 + c) / 2 < u then
        if (1 / 2 : ℝ) < v then 1 + c - u else u
      else if (1 / 2 : ℝ) < v then u else 1 + c - u) - (1 + c) / 2)| =
        |u - (1 + c) / 2|
      split_ifs <;> first | rfl | exact hsym

/-- The absolute values `|X i|` of the minimizing uniform construction are comonotonic
(all equal a.e. to `(b - a) * |U - (1 + c) / 2|`). -/
theorem isComonotoneFamily_abs_asymUniformMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : b < |a|) {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    IsComonotoneFamily P (fun i ω ↦
      |(TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMinCoord d a b i (U ω) (V ω))|) := by
  let c : ℝ := (-b - a) / (b - a)
  let Z : Ω → ℝ := fun ω ↦ |U ω - (1 + c) / 2|
  have hZ : AEMeasurable Z P :=
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).comp_aemeasurable
      hU.aemeasurable
  have hba : 0 ≤ b - a := sub_nonneg.mpr (ha.trans hb).le
  let f : Fin d → ℝ → ℝ := fun _ z ↦ (b - a) * z
  have hf : ∀ i : Fin d, Monotone (f i) := fun _ x y hxy ↦
    mul_le_mul_of_nonneg_left hxy hba
  refine isComonotoneFamily_of_comp_monotone hZ hf fun i ↦ ?_
  filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU, ae_ne_of_hasLaw_unitUniform hU c]
    with ω hω hne
  exact abs_quantile_asymUniformMinCoord hd2 ha hb hab hω hne i

/-- In odd dimension `d ≥ 3`, the product `∏ i, X i` of the minimizing asymmetric uniform
construction is almost surely non-positive. -/
theorem ae_nonpos_prod_asymUniformMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : b < |a|) {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, ∏ i : Fin d,
      (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMinCoord d a b i (U ω) (V ω)) ≤ 0 := by
  have hab_lt : a < b := ha.trans hb
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hb_neg_a : b < -a := by rwa [abs_of_neg ha] at hab
  let c : ℝ := (-b - a) / (b - a)
  have hc0 : 0 < c := div_pos (by linarith) hba
  have hc1 : c < 1 := (div_lt_one hba).mpr (by linarith)
  have hq_formula : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      (TauCeti.Probability.uniformMeasure a b).quantile w = (b - a) * (w - (1 + c) / 2) := by
    intro w hw
    rw [TauCeti.Probability.quantile_uniformMeasure hab_lt hw]
    dsimp only [c]
    field_simp [hba.ne']
    ring
  filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU, ae_ne_of_hasLaw_unitUniform hU c]
    with ω hu hne
  let u : ℝ := U ω
  let v : ℝ := V ω
  set y : ℝ := (b - a) * (u - (1 + c) / 2)
  rw [prod_fin_split_two hd2 _ y fun i hlt ↦ by
    rw [asymUniformMinCoord_lt a b hlt, hq_formula u hu]]
  have hodd : Odd (d - 2) := odd_sub_two hd_odd hd2
  by_cases huc : u < c
  · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMinCoord d a b ⟨d - 2, by omega⟩ u v) = y := by
      rw [asymUniformMinCoord_sub_two a b rfl, ite_eq_left huc, hq_formula u hu]
    have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMinCoord d a b ⟨d - 1, by omega⟩ u v) = y := by
      rw [asymUniformMinCoord_sub_one hd2 a b rfl, ite_eq_left huc, hq_formula u hu]
    rw [hq1, hq2]
    have hy_np : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hba.le (by linarith)
    have hmul : y * (y * y ^ (d - 2)) = (y * y) * y ^ (d - 2) := by ring
    rw [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg y) (hodd.pow_nonpos hy_np)
  · have hgt_c : c < u := lt_of_le_of_ne (not_lt.mp huc) hne.symm
    have hcmem : 1 + c - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith⟩
    have hq_sym : (TauCeti.Probability.uniformMeasure a b).quantile (1 + c - u) = -y := by
      rw [hq_formula (1 + c - u) hcmem]
      dsimp only [y]
      ring
    by_cases hku : (1 + c) / 2 < u
    · have hy_nn : 0 ≤ y := mul_nonneg hba.le (by linarith)
      by_cases hj : (1 / 2 : ℝ) < v
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 2, by omega⟩ u v) = y := by
          rw [asymUniformMinCoord_sub_two a b rfl, ite_eq_right huc, ite_eq_left hj,
            hq_formula u hu]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 1, by omega⟩ u v) = -y := by
          rw [asymUniformMinCoord_sub_one hd2 a b rfl, ite_eq_right huc, ite_eq_left hku,
            ite_eq_left hj, hq_sym]
        rw [hq1, hq2]
        have hmul : y * (-y * y ^ (d - 2)) = -(y * (y * y ^ (d - 2))) := by ring
        rw [hmul]
        exact neg_nonpos.mpr (mul_nonneg hy_nn (mul_nonneg hy_nn (pow_nonneg hy_nn _)))
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 2, by omega⟩ u v) = -y := by
          rw [asymUniformMinCoord_sub_two a b rfl, ite_eq_right huc, ite_eq_right hj, hq_sym]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 1, by omega⟩ u v) = y := by
          rw [asymUniformMinCoord_sub_one hd2 a b rfl, ite_eq_right huc, ite_eq_left hku,
            ite_eq_right hj, hq_formula u hu]
        rw [hq1, hq2]
        have hmul : -y * (y * y ^ (d - 2)) = -(y * (y * y ^ (d - 2))) := by ring
        rw [hmul]
        exact neg_nonpos.mpr (mul_nonneg hy_nn (mul_nonneg hy_nn (pow_nonneg hy_nn _)))
    · have hy_np : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hba.le (by linarith)
      have hy_pow_np : y ^ (d - 2) ≤ 0 := hodd.pow_nonpos hy_np
      by_cases hj : (1 / 2 : ℝ) < v
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 2, by omega⟩ u v) = y := by
          rw [asymUniformMinCoord_sub_two a b rfl, ite_eq_right huc, ite_eq_left hj,
            hq_formula u hu]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 1, by omega⟩ u v) = y := by
          rw [asymUniformMinCoord_sub_one hd2 a b rfl, ite_eq_right huc, ite_eq_right hku,
            ite_eq_left hj, hq_formula u hu]
        rw [hq1, hq2]
        have hmul : y * (y * y ^ (d - 2)) = (y * y) * y ^ (d - 2) := by ring
        rw [hmul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg y) hy_pow_np
      · have hq1 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 2, by omega⟩ u v) = -y := by
          rw [asymUniformMinCoord_sub_two a b rfl, ite_eq_right huc, ite_eq_right hj, hq_sym]
        have hq2 : (TauCeti.Probability.uniformMeasure a b).quantile
            (asymUniformMinCoord d a b ⟨d - 1, by omega⟩ u v) = -y := by
          rw [asymUniformMinCoord_sub_one hd2 a b rfl, ite_eq_right huc, ite_eq_right hku,
            ite_eq_right hj, hq_sym]
        rw [hq1, hq2]
        have hmul : -y * (-y * y ^ (d - 2)) = (y * y) * y ^ (d - 2) := by ring
        rw [hmul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg y) hy_pow_np

/-- **Attainment of the minimum expected product for asymmetric uniform marginals with `b < |a|`**:
for odd `d ≥ 3`, `a < 0 < b`, `b < |a|`, and independent `U, V ~ U[0, 1]`, the random vector
`X i = F⁻¹(asymUniformMinCoord d a b i U V)` has `U[a, b]` marginals and attains
`minExpectedProduct (fun _ : Fin d ↦ uniformMeasure a b)`, equal to both the negated comonotonic
absolute-value quantile integral and
`-((b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a)))`. -/
theorem asymUniformMin_attains_minExpectedProduct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hab : b < |a|) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    let F : Fin d → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure a b
    let X : Fin d → Ω → ℝ := fun i ω ↦
      (TauCeti.Probability.uniformMeasure a b).quantile
        (asymUniformMinCoord d a b i (U ω) (V ω))
    (∀ i, HasLaw (X i) (F i) P) ∧
      expectedProduct P X = minExpectedProduct F ∧
      minExpectedProduct F =
        -∫ u in (0 : ℝ)..1,
          ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d ∧
      minExpectedProduct F = -((b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a))) := by
  have hab_lt : a < b := ha.trans hb
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab_lt
  have hX := fun i ↦ hasLaw_uniformMeasure_asymUniformMin hd2 ha hb hab hU hV hUV i
  have hcom := isComonotoneFamily_abs_asymUniformMin (V := V) hd2 ha hb hab hU
  have hnp := ae_nonpos_prod_asymUniformMin (V := V) hd_odd hd2 ha hb hab hU
  have hq := integrableOn_quantile_abs_uniformMeasure (d := d) (by omega) hab_lt
  obtain ⟨h1, h2⟩ := minExpectedProduct_eq_of_comonotone_abs_nonpos hX hcom hnp hq
  have hpow : (∫ u in (0 : ℝ)..1,
        ∏ _ : Fin d, ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u) =
      ∫ u in (0 : ℝ)..1,
        ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow] at h2
  refine ⟨hX, h1, h2, ?_⟩
  rw [h2, integral_quantile_abs_pow_uniformMeasure ha hb]

/-- Exact closed-form evaluation of `minExpectedProduct` for `d` identical `U[a, b]` marginals
when `d` is odd, `2 ≤ d`, `a < 0 < b`, and `b < |a|`. -/
theorem minExpectedProduct_uniform_neg_pos_of_lt_abs {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hab : b < |a|) :
    minExpectedProduct (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure a b) =
      -∫ u in (0 : ℝ)..1,
        ((TauCeti.Probability.uniformMeasure a b).map (|·|)).quantile u ^ d ∧
      minExpectedProduct (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure a b) =
        -((b ^ (d + 1) + |a| ^ (d + 1)) / ((d + 1 : ℝ) * (b - a))) := by
  let P : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hU : HasLaw (Prod.fst : ℝ × ℝ → ℝ) unitUniformMeasure P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hV : HasLaw (Prod.snd : ℝ × ℝ → ℝ) unitUniformMeasure P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hUV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := rfl
        rw [hid, Measure.map_id, hU.map_eq, hV.map_eq])
  obtain ⟨_, _, h1, h2⟩ := asymUniformMin_attains_minExpectedProduct hd_odd hd2 ha hb hab hU hV hUV
  exact ⟨h1, h2⟩

end AsymmetricMin

end Papers.arxiv_2303_17266
