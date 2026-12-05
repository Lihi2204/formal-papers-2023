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
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Group.Measure

/-!
# Extremal Product Bounds for Symmetric Marginals (`arxiv_2303_17266`)

Formalization of Section 3.1.1 (symmetric marginal distributions with zero means,
Theorem 3.1 and Theorem 3.2) of Carole Bernard, Jinghui Chen,
Ludger Rüschendorf, and Steven Vanduffel, *Coskewness under dependence uncertainty*
(`arXiv:2303.17266`).

## Main declarations

- `Papers.arxiv_2303_17266.crossProductMaxOddCoord`,
  `Papers.arxiv_2303_17266.crossProductMinOddCoord`,
  `Papers.arxiv_2303_17266.crossProductMinEvenCoord`:
  coordinate transforms for the extremal cross-product copulas.
- `Papers.arxiv_2303_17266.hasLaw_crossProductMaxOddCoord`,
  `Papers.arxiv_2303_17266.hasLaw_crossProductMinOddCoord`,
  `Papers.arxiv_2303_17266.hasLaw_quantile_crossProductMaxOdd`,
  `Papers.arxiv_2303_17266.hasLaw_quantile_crossProductMinOdd`:
  uniformity of copula coordinates and prescribed marginal laws for arbitrary `F`.
- `Papers.arxiv_2303_17266.crossProductMaxOdd_attains_maxExpectedProduct`,
  `Papers.arxiv_2303_17266.comonotoneEven_attains_maxExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_eq_integral_quantile_abs_of_isNegInvariant`:
  Theorem 3.1 in odd, even, and unified forms.
- `Papers.arxiv_2303_17266.crossProductMinOdd_attains_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minEven_attains_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_eq_neg_integral_quantile_abs_of_isNegInvariant`:
  Theorem 3.2 in odd, even, and unified forms.

## Source correspondence

- Theorem 3.1, Eq. (3.3)–(3.4) (Section 3.1.1):
  `Papers.arxiv_2303_17266.crossProductMaxOddCoord`,
  `Papers.arxiv_2303_17266.crossProductMaxOdd_attains_maxExpectedProduct`,
  `Papers.arxiv_2303_17266.comonotoneEven_attains_maxExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_eq_integral_quantile_abs_of_isNegInvariant`.
- Theorem 3.2, Eq. (3.5)–(3.6) (Section 3.1.1):
  `Papers.arxiv_2303_17266.crossProductMinOddCoord`,
  `Papers.arxiv_2303_17266.crossProductMinEvenCoord`,
  `Papers.arxiv_2303_17266.crossProductMinOdd_attains_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minEven_attains_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_eq_neg_integral_quantile_abs_of_isNegInvariant`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2303_17266

/-! ### 1. Cross-Product Copula Coordinate Transforms -/

/-- Coordinate transform `(u, v) ↦ U_i` of the cross-product copula
Eq. (3.3) maximizing `𝔼[∏ i, X_i]` for symmetric zero-mean
marginals in odd dimension `d ≥ 3`. -/
def crossProductMaxOddCoord (d : ℕ) (i : Fin d) (u v : ℝ) : ℝ :=
  let I : ℝ := if (1 / 2 : ℝ) < u then 1 else 0
  let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
  if i.val < d - 2 then u
  else if i.val = d - 2 then
    I * J * u + I * (1 - J) * (1 - u) + (1 - I) * J * u + (1 - I) * (1 - J) * (1 - u)
  else
    I * J * u + I * (1 - J) * (1 - u) + (1 - I) * J * (1 - u) + (1 - I) * (1 - J) * u

/-- Definitional unfolding of `Papers.arxiv_2303_17266.crossProductMaxOddCoord`. -/
theorem crossProductMaxOddCoord_def (d : ℕ) (i : Fin d) (u v : ℝ) :
    crossProductMaxOddCoord d i u v =
      let I : ℝ := if (1 / 2 : ℝ) < u then 1 else 0
      let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
      if i.val < d - 2 then u
      else if i.val = d - 2 then
        I * J * u + I * (1 - J) * (1 - u) + (1 - I) * J * u + (1 - I) * (1 - J) * (1 - u)
      else
        I * J * u + I * (1 - J) * (1 - u) + (1 - I) * J * (1 - u) + (1 - I) * (1 - J) * u :=
  (rfl)

/-- Branch formula of `crossProductMaxOddCoord` for `i.val < d - 2`. -/
@[simp]
theorem crossProductMaxOddCoord_lt {d : ℕ} {i : Fin d} (hi : i.val < d - 2) (u v : ℝ) :
    crossProductMaxOddCoord d i u v = u := by
  rw [crossProductMaxOddCoord_def]
  simp [hi]

/-- Branch formula of `crossProductMaxOddCoord` for coordinate `d - 2`. -/
theorem crossProductMaxOddCoord_sub_two {d : ℕ} {i : Fin d} (hi : i.val = d - 2) (u v : ℝ) :
    crossProductMaxOddCoord d i u v = if (1 / 2 : ℝ) < v then u else 1 - u := by
  rw [crossProductMaxOddCoord_def]
  simp only [hi, lt_self_iff_false, ↓reduceIte]
  split_ifs <;> ring

/-- Branch formula of `crossProductMaxOddCoord` for coordinate `d - 1` (assuming `2 ≤ d`). -/
theorem crossProductMaxOddCoord_sub_one {d : ℕ} (hd2 : 2 ≤ d) {i : Fin d} (hi : i.val = d - 1)
    (u v : ℝ) :
    crossProductMaxOddCoord d i u v =
      if (1 / 2 : ℝ) < u then
        if (1 / 2 : ℝ) < v then u else 1 - u
      else
        if (1 / 2 : ℝ) < v then 1 - u else u := by
  have hlt : ¬ i.val < d - 2 := by omega
  have hne : i.val ≠ d - 2 := by omega
  rw [crossProductMaxOddCoord_def]
  simp only [hlt, hne, ↓reduceIte]
  split_ifs <;> ring

/-- Coordinate transform `(u, v) ↦ U_i` of the cross-product copula
Eq. (3.5) minimizing `𝔼[∏ i, X_i]` for symmetric zero-mean
marginals in odd dimension `d ≥ 3`. -/
def crossProductMinOddCoord (d : ℕ) (i : Fin d) (u v : ℝ) : ℝ :=
  let I : ℝ := if (1 / 2 : ℝ) < u then 1 else 0
  let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
  if i.val < d - 2 then u
  else if i.val = d - 2 then
    I * J * u + I * (1 - J) * (1 - u) + (1 - I) * J * u + (1 - I) * (1 - J) * (1 - u)
  else
    I * J * (1 - u) + I * (1 - J) * u + (1 - I) * J * u + (1 - I) * (1 - J) * (1 - u)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.crossProductMinOddCoord`. -/
theorem crossProductMinOddCoord_def (d : ℕ) (i : Fin d) (u v : ℝ) :
    crossProductMinOddCoord d i u v =
      let I : ℝ := if (1 / 2 : ℝ) < u then 1 else 0
      let J : ℝ := if (1 / 2 : ℝ) < v then 1 else 0
      if i.val < d - 2 then u
      else if i.val = d - 2 then
        I * J * u + I * (1 - J) * (1 - u) + (1 - I) * J * u + (1 - I) * (1 - J) * (1 - u)
      else
        I * J * (1 - u) + I * (1 - J) * u + (1 - I) * J * u + (1 - I) * (1 - J) * (1 - u) :=
  (rfl)

/-- Branch formula of `crossProductMinOddCoord` for `i.val < d - 2`. -/
@[simp]
theorem crossProductMinOddCoord_lt {d : ℕ} {i : Fin d} (hi : i.val < d - 2) (u v : ℝ) :
    crossProductMinOddCoord d i u v = u := by
  rw [crossProductMinOddCoord_def]
  simp [hi]

/-- Branch formula of `crossProductMinOddCoord` for coordinate `d - 2`. -/
theorem crossProductMinOddCoord_sub_two {d : ℕ} {i : Fin d} (hi : i.val = d - 2) (u v : ℝ) :
    crossProductMinOddCoord d i u v = if (1 / 2 : ℝ) < v then u else 1 - u := by
  rw [crossProductMinOddCoord_def]
  simp only [hi, lt_self_iff_false, ↓reduceIte]
  split_ifs <;> ring

/-- Branch formula of `crossProductMinOddCoord` for coordinate `d - 1` (assuming `2 ≤ d`). -/
theorem crossProductMinOddCoord_sub_one {d : ℕ} (hd2 : 2 ≤ d) {i : Fin d} (hi : i.val = d - 1)
    (u v : ℝ) :
    crossProductMinOddCoord d i u v =
      if (1 / 2 : ℝ) < u then
        if (1 / 2 : ℝ) < v then 1 - u else u
      else
        if (1 / 2 : ℝ) < v then u else 1 - u := by
  have hlt : ¬ i.val < d - 2 := by omega
  have hne : i.val ≠ d - 2 := by omega
  rw [crossProductMinOddCoord_def]
  simp only [hlt, hne, ↓reduceIte]
  split_ifs <;> ring

/-- Coordinate transform `u ↦ U_i` of the minimizing copula Eq. (3.6)
for symmetric zero-mean marginals in even dimension `d ≥ 2`: `U_1 = ... = U_{d-1} = U` and
`U_d = 1 - U`. -/
def crossProductMinEvenCoord (d : ℕ) (i : Fin d) (u : ℝ) : ℝ :=
  if i.val = d - 1 then 1 - u else u

/-- Definitional unfolding of `Papers.arxiv_2303_17266.crossProductMinEvenCoord`. -/
theorem crossProductMinEvenCoord_def (d : ℕ) (i : Fin d) (u : ℝ) :
    crossProductMinEvenCoord d i u = if i.val = d - 1 then 1 - u else u := (rfl)

/-- Branch formula of `crossProductMinEvenCoord` for coordinates `i.val ≠ d - 1`. -/
@[simp]
theorem crossProductMinEvenCoord_of_ne {d : ℕ} {i : Fin d} (hi : i.val ≠ d - 1) (u : ℝ) :
    crossProductMinEvenCoord d i u = u := by
  rw [crossProductMinEvenCoord_def, ite_eq_right]
  exact fun h ↦ absurd h hi

/-- Branch formula of `crossProductMinEvenCoord` for coordinate `i.val = d - 1`. -/
@[simp]
theorem crossProductMinEvenCoord_sub_one {d : ℕ} {i : Fin d} (hi : i.val = d - 1) (u : ℝ) :
    crossProductMinEvenCoord d i u = 1 - u := by
  rw [crossProductMinEvenCoord_def, ite_eq_left hi]

/-! ### 2. Private Measure-Theoretic & Symmetric Quantile Helpers -/

private lemma measurable_crossProductMaxOddCoord (d : ℕ) (i : Fin d) :
    Measurable fun p : ℝ × ℝ ↦ crossProductMaxOddCoord d i p.1 p.2 := by
  unfold crossProductMaxOddCoord
  dsimp only
  have hI : Measurable fun p : ℝ × ℝ ↦ if (1 / 2 : ℝ) < p.1 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hJ : Measurable fun p : ℝ × ℝ ↦ if (1 / 2 : ℝ) < p.2 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
  by_cases h1 : i.val < d - 2
  · simpa only [h1, ↓reduceIte] using measurable_fst
  · by_cases h2 : i.val = d - 2
    · simp only [h2, ↓reduceIte]; fun_prop
    · simp only [h1, h2, ↓reduceIte]; fun_prop

private lemma measurable_crossProductMinOddCoord (d : ℕ) (i : Fin d) :
    Measurable fun p : ℝ × ℝ ↦ crossProductMinOddCoord d i p.1 p.2 := by
  unfold crossProductMinOddCoord
  dsimp only
  have hI : Measurable fun p : ℝ × ℝ ↦ if (1 / 2 : ℝ) < p.1 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hJ : Measurable fun p : ℝ × ℝ ↦ if (1 / 2 : ℝ) < p.2 then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
  by_cases h1 : i.val < d - 2
  · simpa only [h1, ↓reduceIte] using measurable_fst
  · by_cases h2 : i.val = d - 2
    · simp only [h2, ↓reduceIte]; fun_prop
    · simp only [h1, h2, ↓reduceIte]; fun_prop

private lemma map_sub_left_volume_Ioo_unit :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  calc (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u)
      = (volume.restrict ((fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1)).map
          (fun u : ℝ ↦ 1 - u) := by rw [hpre]
    _ = (volume.map (fun u : ℝ ↦ 1 - u)).restrict (Set.Ioo (0 : ℝ) 1) :=
          (Measure.restrict_map hmeas measurableSet_Ioo).symm
    _ = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
          rw [(volume.measurePreserving_sub_left 1).map_eq]

private lemma map_piecewise_unit_half {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hsplit : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ((∀ v ∈ Set.Ioo (1 / 2 : ℝ) 1, f (u, v) = u) ∧
       (∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2), f (u, v) = 1 - u)) ∨
      ((∀ v ∈ Set.Ioo (1 / 2 : ℝ) 1, f (u, v) = 1 - u) ∧
       (∀ v ∈ Set.Ioo (0 : ℝ) (1 / 2), f (u, v) = u))) :
    (unitUniformMeasure.prod unitUniformMeasure).map f = unitUniformMeasure := by
  rw [unitUniformMeasure_eq_Ioo]
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [← unitUniformMeasure_eq_Ioo]
    infer_instance
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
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
  have hvol1 : volume (Set.Ioo (0 : ℝ) (1 / 2)) = 1 / 2 := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hvol2 : volume (Set.Ioo (1 / 2 : ℝ) 1) = 1 / 2 := by
    rw [Real.volume_Ioo]
    norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one]
  have heval : ∀ (u : ℝ) (A : Set ℝ) (y : ℝ), MeasurableSet A →
      (∀ v ∈ A, f (u, v) = y) →
      volume.restrict A (Prod.mk u ⁻¹' (f ⁻¹' s)) = volume A * s.indicator 1 y := by
    intro u A y hA hfy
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
  have hslice : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      μ (Prod.mk u ⁻¹' (f ⁻¹' s)) =
        (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (1 - u)) := by
    intro u hu
    rw [hμ_decomp, add_apply]
    rcases hsplit u hu with ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩
    · rw [heval u _ (1 - u) measurableSet_Ioo hlo, heval u _ u measurableSet_Ioo hhi,
        hvol1, hvol2, mul_add, add_comm]
    · rw [heval u _ u measurableSet_Ioo hlo, heval u _ (1 - u) measurableSet_Ioo hhi,
        hvol1, hvol2, mul_add]
  have hcongr : (∫⁻ u, μ (Prod.mk u ⁻¹' (f ⁻¹' s)) ∂μ) =
      ∫⁻ u, (1 / 2 : ℝ≥0∞) * (s.indicator 1 u + s.indicator 1 (1 - u)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hslice u hu
  have hmeas_ind : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  have hmeas_sum : Measurable fun u : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) u +
      s.indicator (1 : ℝ → ℝ≥0∞) (1 - u) :=
    hmeas_ind.add (hmeas_ind.comp (measurable_const.sub measurable_id))
  rw [hcongr, lintegral_const_mul _ hmeas_sum,
    lintegral_add_left hmeas_ind (fun u : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (1 - u))]
  have h1 : ∫⁻ u, s.indicator (1 : ℝ → ℝ≥0∞) u ∂μ = μ s := lintegral_indicator_one hs
  have h2 : ∫⁻ u, s.indicator (1 : ℝ → ℝ≥0∞) (1 - u) ∂μ = μ s := by
    have hmp := map_sub_left_volume_Ioo_unit
    have hmeas_sub : Measurable (fun u : ℝ ↦ (1 : ℝ) - u) := measurable_const.sub measurable_id
    calc ∫⁻ u, s.indicator (1 : ℝ → ℝ≥0∞) (1 - u) ∂μ
        = ∫⁻ y, s.indicator (1 : ℝ → ℝ≥0∞) y ∂(μ.map (fun u : ℝ ↦ 1 - u)) :=
          (lintegral_map hmeas_ind hmeas_sub).symm
      _ = ∫⁻ y, s.indicator (1 : ℝ → ℝ≥0∞) y ∂μ := by rw [hmp]
      _ = μ s := lintegral_indicator_one hs
  rw [h1, h2, ← two_mul, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma hasLaw_pair_unitUniform_sym {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ (U ω, V ω)) (unitUniformMeasure.prod unitUniformMeasure) P :=
  ⟨hU.aemeasurable.prodMk hV.aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV |>.trans
      (by rw [hU.map_eq, hV.map_eq])⟩

private lemma ae_mem_Ioo_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitUniformMeasure_eq_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  exact (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp (hU.map_eq ▸ h1)

private lemma ae_ne_half_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, U ω ≠ (1 / 2 : ℝ) := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    have hs : {u : ℝ | ¬ u ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by ext u; simp
    rw [hs, unitUniformMeasure_def, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  exact (ae_map_iff hU.aemeasurable (measurableSet_singleton (1 / 2 : ℝ)).compl).mp
    (hU.map_eq ▸ h1)

private lemma hasLaw_quantile_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    HasLaw (fun ω ↦ μ.quantile (U ω)) μ P := by
  have hU_Ioo : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    rwa [← unitUniformMeasure_eq_Ioo]
  exact μ.measurePreserving_quantile.hasLaw.comp hU_Ioo

private lemma map_neg_eq_of_isNegInvariant (μ : Measure ℝ) [μ.IsNegInvariant] :
    μ.map (fun x : ℝ ↦ -x) = μ :=
  Measure.IsNegInvariant.neg_eq_self

private lemma half_le_cdf_zero_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] :
    (1 / 2 : ℝ) ≤ cdf μ 0 := by
  have hsum : μ.real (Set.Iic 0) + μ.real (Set.Ioi 0) = 1 := by
    rw [← measureReal_union (μ := μ)
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2) measurableSet_Ioi,
      Set.Iic_union_Ioi]
    simp [measureReal_def]
  have hneg : μ.real (Set.Ioi 0) = μ.real (Set.Iio 0) := by
    have hmap : (μ.map (fun x : ℝ ↦ -x)).real (Set.Ioi 0) = μ.real (Set.Ioi 0) := by
      rw [map_neg_eq_of_isNegInvariant μ]
    rw [← hmap, map_measureReal_apply measurable_neg measurableSet_Ioi]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp
    rw [hpre]
  have hmono : μ.real (Set.Iio 0) ≤ μ.real (Set.Iic 0) :=
    measureReal_mono Set.Iio_subset_Iic_self
  rw [cdf_eq_real]
  linarith

private lemma quantile_nonpos_of_le_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    μ.quantile u ≤ 0 := by
  have hu1 : u < 1 := by linarith
  exact (μ.quantile_le_iff hu0 hu1).mpr (hu.trans (half_le_cdf_zero_of_isNegInvariant μ))

private lemma quantile_one_sub_eq_neg_upperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    μ.quantile (1 - u) = -μ.upperQuantile u := by
  have hset : {y : ℝ | 1 - u ≤ cdf μ y} = Set.Ici (-μ.upperQuantile u) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    have hcdf : cdf μ y = 1 - μ.real (Set.Iio (-y)) := by
      have hmap : (μ.map (fun x : ℝ ↦ -x)).real (Set.Iic y) = μ.real (Set.Iic y) := by
        rw [map_neg_eq_of_isNegInvariant μ]
      rw [cdf_eq_real, ← hmap, map_measureReal_apply measurable_neg measurableSet_Iic]
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic y = Set.Ici (-y) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_Ici]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hcompl : μ.real (Set.Iio (-y)) + μ.real (Set.Ici (-y)) = 1 := by
        rw [← measureReal_union (μ := μ) (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
          (measure_ne_top μ _) (measure_ne_top μ _), Set.Iio_union_Ici]
        simp [measureReal_def]
      rw [hpre]
      linarith
    rw [hcdf]
    constructor
    · intro hle
      have hle' : μ.real (Set.Iio (-y)) ≤ u := by linarith
      have hneg_le : -y ≤ μ.upperQuantile u := (μ.le_upperQuantile_iff hu0 hu1).mpr hle'
      linarith
    · intro hle
      have hneg_le : -y ≤ μ.upperQuantile u := by linarith
      have hle' : μ.real (Set.Iio (-y)) ≤ u := (μ.le_upperQuantile_iff hu0 hu1).mp hneg_le
      linarith
  rw [μ.quantile_def (1 - u), hset, csInf_Ici]

private lemma ae_continuousAt_quantile (μ : Measure ℝ) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ContinuousAt μ.quantile u := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ 1 - a n
  have ha0 : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have hab : ∀ n, a n < b n := by
    intro n
    dsimp only [a, b]
    have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha_le : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hb1 : ∀ n, b n < 1 := fun n ↦ by dsimp only [b]; linarith [ha0 n]
  let S : ℕ → Set ℝ := fun n ↦ Set.Ioo (a n) (b n) ∩ {t : ℝ | ¬ ContinuousAt μ.quantile t}
  have hS_null : ∀ n, volume (S n) = 0 := by
    intro n
    let f : ℝ → ℝ := fun t ↦ μ.quantile (max (a n) (min (b n) t))
    have hf_mono : Monotone f := by
      intro s t hst
      have hmem_fn : ∀ r : ℝ, max (a n) (min (b n) r) ∈ Set.Ioo (0 : ℝ) 1 := by
        intro r
        refine ⟨lt_of_lt_of_le (ha0 n) (le_max_left _ _), ?_⟩
        exact max_lt_iff.mpr ⟨(hab n).trans (hb1 n), (min_le_left _ _).trans_lt (hb1 n)⟩
      exact μ.monotoneOn_quantile (hmem_fn s) (hmem_fn t)
        (max_le_max_left (a n) (min_le_min_left (b n) hst))
    have hsub : S n ⊆ {t : ℝ | ¬ ContinuousAt f t} := by
      rintro u ⟨hu_mem, hnot⟩ hcont
      apply hnot
      have hev : μ.quantile =ᶠ[nhds u] f := by
        filter_upwards [Ioo_mem_nhds hu_mem.1 hu_mem.2] with t ht
        simp [f, min_eq_right ht.2.le, max_eq_right ht.1.le]
      exact hcont.congr_of_eventuallyEq hev
    exact measure_mono_null hsub (hf_mono.countable_not_continuousAt.measure_zero volume)
  have hcover : Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | ¬ ContinuousAt μ.quantile t} ⊆ ⋃ n : ℕ, S n := by
    rintro u ⟨⟨hu0, hu1⟩, hnot⟩
    have hpos : 0 < min u (1 - u) := lt_min hu0 (sub_pos.mpr hu1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hlt_a : a n < min u (1 - u) := by
      dsimp only [a]
      have hle : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact hle.trans_lt hn
    refine Set.mem_iUnion.mpr ⟨n, ⟨?_, ?_⟩, hnot⟩
    · exact hlt_a.trans_le (min_le_left _ _)
    · have h2 : a n < 1 - u := hlt_a.trans_le (min_le_right _ _)
      dsimp only [b]
      linarith
  rw [ae_iff, Measure.restrict_apply']
  · have hinter : {a : ℝ | ¬ ContinuousAt μ.quantile a} ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | ¬ ContinuousAt μ.quantile t} := Set.inter_comm _ _
    rw [hinter]
    exact measure_mono_null hcover (measure_iUnion_null hS_null)
  · exact measurableSet_Ioo

private lemma ae_quantile_one_sub_neg_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] :
    ∀ᵐ u ∂unitUniformMeasure, μ.quantile (1 - u) = -μ.quantile u := by
  rw [unitUniformMeasure_eq_Ioo]
  filter_upwards [ae_continuousAt_quantile μ, ae_restrict_mem measurableSet_Ioo] with u hcont hu
  have hup : μ.upperQuantile u = μ.quantile u :=
    μ.upperQuantile_eq_quantile_of_continuousWithinAt hcont.continuousWithinAt
  rw [quantile_one_sub_eq_neg_upperQuantile μ hu.1 hu.2, hup]

private lemma quantile_nonneg_of_half_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] {u : ℝ} (hu : 1 / 2 < u) (hu1 : u < 1) :
    0 ≤ μ.quantile u := by
  have hne : (Set.Ioo (1 / 2 : ℝ) u ∩ {t : ℝ | ContinuousAt μ.quantile t}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioo (1 / 2 : ℝ) u ⊆
        Set.Ioo (0 : ℝ) 1 ∩ {t : ℝ | ¬ ContinuousAt μ.quantile t} := by
      intro t ht
      refine ⟨⟨by linarith [ht.1], ht.2.trans hu1⟩, fun hcont ↦ ?_⟩
      have hmem : t ∈ Set.Ioo (1 / 2 : ℝ) u ∩ {s : ℝ | ContinuousAt μ.quantile s} :=
        ⟨ht, hcont⟩
      rw [hemp] at hmem
      exact hmem
    have hnull : volume (Set.Ioo (1 / 2 : ℝ) u) = 0 := by
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ContinuousAt μ.quantile t :=
        ae_continuousAt_quantile μ
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hae
      exact measure_mono_null hsub hae
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  rcases hne with ⟨t, ht, hcont⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2.trans hu1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
  have h1t_le : 1 - t ≤ 1 / 2 := by linarith [ht.1]
  have hup : μ.upperQuantile t = μ.quantile t :=
    μ.upperQuantile_eq_quantile_of_continuousWithinAt hcont.continuousWithinAt
  have hneg : μ.quantile (1 - t) = -μ.quantile t := by
    rw [quantile_one_sub_eq_neg_upperQuantile μ ht0 ht1, hup]
  have hnonpos : μ.quantile (1 - t) ≤ 0 := quantile_nonpos_of_le_half μ h1t0 h1t_le
  have ht_nn : 0 ≤ μ.quantile t := by linarith
  exact ht_nn.trans (μ.monotoneOn_quantile ⟨ht0, ht1⟩ ⟨by linarith, hu1⟩ ht.2.le)

private lemma odd_sub_two_sym {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) : Odd (d - 2) := by
  rcases hd_odd with ⟨k, rfl⟩
  cases k with
  | zero => omega
  | succ k' => exact ⟨k', by omega⟩

private lemma card_filter_lt_sub_two (d : ℕ) (hd2 : 2 ≤ d) :
    (Finset.univ.filter fun j : Fin d ↦ j.val < d - 2).card = d - 2 := by
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by
    have hv : i1.val = i2.val := congrArg Fin.val h
    change d - 2 = d - 1 at hv; omega
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < d - 2
  have huniv : (Finset.univ : Finset (Fin d)) = insert i1 (insert i2 S) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, S]
    by_cases hlt : j.val < d - 2
    · exact Or.inr (Or.inr hlt)
    · by_cases heq : j.val = d - 2
      · left; exact Fin.ext heq
      · right; left; exact Fin.ext (by change j.val = d - 1; omega)
  have hi1_not : i1 ∉ insert i2 S := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, S]
    refine ⟨hi12, ?_⟩; change ¬ d - 2 < d - 2; omega
  have hi2_not : i2 ∉ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    change ¬ d - 1 < d - 2; omega
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hi1_not,
    Finset.card_insert_of_notMem hi2_not] at hcard
  dsimp only [S] at hcard
  omega

private lemma prod_fin_split_two_sym {d : ℕ} (hd2 : 2 ≤ d) (g : Fin d → ℝ) :
    ∏ i : Fin d, g i = g ⟨d - 2, by omega⟩ * (g ⟨d - 1, by omega⟩ *
      ∏ i ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < d - 2), g i) := by
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by
    have hv : i1.val = i2.val := congrArg Fin.val h
    change d - 2 = d - 1 at hv; omega
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < d - 2
  have huniv : (Finset.univ : Finset (Fin d)) = insert i1 (insert i2 S) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, S]
    by_cases hlt : j.val < d - 2
    · exact Or.inr (Or.inr hlt)
    · by_cases heq : j.val = d - 2
      · left; exact Fin.ext heq
      · right; left; exact Fin.ext (by change j.val = d - 1; omega)
  have hi1_not : i1 ∉ insert i2 S := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, S]
    refine ⟨hi12, ?_⟩; change ¬ d - 2 < d - 2; omega
  have hi2_not : i2 ∉ S := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    change ¬ d - 1 < d - 2; omega
  conv_lhs => rw [huniv]
  rw [Finset.prod_insert hi1_not, Finset.prod_insert hi2_not]

private lemma ae_abs_quantile_eq_folded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [μ.IsNegInvariant] {U : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P,
      |μ.quantile (U ω)| = μ.quantile (1 / 2 + |U ω - 1 / 2|) ∧
      |μ.quantile (1 - U ω)| = μ.quantile (1 / 2 + |U ω - 1 / 2|) := by
  have hae_sym : ∀ᵐ ω ∂P, μ.quantile (1 - U ω) = -μ.quantile (U ω) :=
    (ae_map_iff hU.aemeasurable
      (measurableSet_eq_fun
        ((Measure.measurable_quantile μ).comp (measurable_const.sub measurable_id))
        (Measure.measurable_quantile μ).neg)).mp
      (hU.map_eq ▸ ae_quantile_one_sub_neg_of_isNegInvariant μ)
  filter_upwards [ae_mem_Ioo_unitUniform hU, ae_ne_half_unitUniform hU, hae_sym]
    with ω hu hne hsym
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfold : 1 / 2 + |U ω - 1 / 2| = 1 - U ω := by
      rw [abs_of_neg (by linarith)]; ring
    have hnp : μ.quantile (U ω) ≤ 0 := quantile_nonpos_of_le_half μ hu.1 hlt.le
    rw [hfold, abs_of_nonpos hnp, hsym, abs_neg, abs_of_nonpos hnp]
    exact ⟨rfl, rfl⟩
  · have hfold : 1 / 2 + |U ω - 1 / 2| = U ω := by
      rw [abs_of_pos (by linarith)]; ring
    have hnn : 0 ≤ μ.quantile (U ω) := quantile_nonneg_of_half_lt μ hgt hu.2
    rw [hfold, abs_of_nonneg hnn, hsym, abs_neg, abs_of_nonneg hnn]
    exact ⟨rfl, rfl⟩

private lemma intervalIntegral_ite_le_half (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, if u ≤ 1 / 2 then a else b) = (a + b) / 2 := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ if u ≤ 1 / 2 then a else b) volume 0 (1 / 2) :=
    (intervalIntegrable_const (c := a)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_left hu.2).symm
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ if u ≤ 1 / 2 then a else b) volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := b)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_right (not_le.mpr hu.1)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), if u ≤ 1 / 2 then a else b) = a / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (1 / 2) →
        (if u ≤ 1 / 2 then a else b) = a :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_left hu.2
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hi2 : (∫ u in (1 / 2 : ℝ)..1, if u ≤ 1 / 2 then a else b) = b / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) 1 →
        (if u ≤ 1 / 2 then a else b) = b :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_right (not_le.mpr hu.1)
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hi1, hi2]
  ring

private lemma intervalIntegral_ite_half_lt (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, if (1 / 2 : ℝ) < u then a else b) = (a + b) / 2 := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ if (1 / 2 : ℝ) < u then a else b) volume 0 (1 / 2) :=
    (intervalIntegrable_const (c := b)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_right (not_lt.mpr hu.2)).symm
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ if (1 / 2 : ℝ) < u then a else b) volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := a)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_left hu.1).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), if (1 / 2 : ℝ) < u then a else b) = b / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (1 / 2) →
        (if (1 / 2 : ℝ) < u then a else b) = b :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_right (not_lt.mpr hu.2)
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hi2 : (∫ u in (1 / 2 : ℝ)..1, if (1 / 2 : ℝ) < u then a else b) = a / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) 1 →
        (if (1 / 2 : ℝ) < u then a else b) = a :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_left hu.1
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hi1, hi2]
  ring

/-! ### 3. Marginal Laws of Cross-Product Copulas -/

/-- Every coordinate of `crossProductMaxOddCoord` applied to independent `U, V ~ U[0, 1]` has the
standard unit uniform law `unitUniformMeasure` whenever `2 ≤ d`. -/
theorem hasLaw_crossProductMaxOddCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ crossProductMaxOddCoord d i (U ω) (V ω)) unitUniformMeasure P := by
  have hpair := hasLaw_pair_unitUniform_sym hU hV hUV
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ crossProductMaxOddCoord d i p.1 p.2 :=
    measurable_crossProductMaxOddCoord d i
  have hmap_eq : (unitUniformMeasure.prod unitUniformMeasure).map
      (fun p : ℝ × ℝ ↦ crossProductMaxOddCoord d i p.1 p.2) = unitUniformMeasure := by
    by_cases hlt : i.val < d - 2
    · have hfn : (fun p : ℝ × ℝ ↦ crossProductMaxOddCoord d i p.1 p.2) = Prod.fst := by
        ext ⟨u, v⟩; exact crossProductMaxOddCoord_lt hlt u v
      rw [hfn, Measure.map_fst_prod, measure_univ, one_smul]
    · by_cases heq : i.val = d - 2
      · refine map_piecewise_unit_half hf_meas fun u _ ↦ Or.inl ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
        · rw [crossProductMaxOddCoord_sub_two heq, ite_eq_left hv.1]
        · rw [crossProductMaxOddCoord_sub_two heq, ite_eq_right (not_lt.mpr hv.2.le)]
      · have hsub1 : i.val = d - 1 := by omega
        refine map_piecewise_unit_half hf_meas fun u _ ↦ ?_
        by_cases hu_half : (1 / 2 : ℝ) < u
        · refine Or.inl ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rw [crossProductMaxOddCoord_sub_one hd2 hsub1, ite_eq_left hu_half,
              ite_eq_left hv.1]
          · rw [crossProductMaxOddCoord_sub_one hd2 hsub1, ite_eq_left hu_half,
              ite_eq_right (not_lt.mpr hv.2.le)]
        · refine Or.inr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rw [crossProductMaxOddCoord_sub_one hd2 hsub1, ite_eq_right hu_half,
              ite_eq_left hv.1]
          · rw [crossProductMaxOddCoord_sub_one hd2 hsub1, ite_eq_right hu_half,
              ite_eq_right (not_lt.mpr hv.2.le)]
  refine ⟨hf_meas.comp_aemeasurable hpair.aemeasurable, ?_⟩
  change Measure.map
    ((fun p : ℝ × ℝ ↦ crossProductMaxOddCoord d i p.1 p.2) ∘ (fun ω ↦ (U ω, V ω))) P =
    unitUniformMeasure
  rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hpair.aemeasurable,
    hpair.map_eq, hmap_eq]

/-- Every coordinate of `crossProductMinOddCoord` applied to independent `U, V ~ U[0, 1]` has the
standard unit uniform law `unitUniformMeasure` whenever `2 ≤ d`. -/
theorem hasLaw_crossProductMinOddCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ crossProductMinOddCoord d i (U ω) (V ω)) unitUniformMeasure P := by
  have hpair := hasLaw_pair_unitUniform_sym hU hV hUV
  have hf_meas : Measurable fun p : ℝ × ℝ ↦ crossProductMinOddCoord d i p.1 p.2 :=
    measurable_crossProductMinOddCoord d i
  have hmap_eq : (unitUniformMeasure.prod unitUniformMeasure).map
      (fun p : ℝ × ℝ ↦ crossProductMinOddCoord d i p.1 p.2) = unitUniformMeasure := by
    by_cases hlt : i.val < d - 2
    · have hfn : (fun p : ℝ × ℝ ↦ crossProductMinOddCoord d i p.1 p.2) = Prod.fst := by
        ext ⟨u, v⟩; exact crossProductMinOddCoord_lt hlt u v
      rw [hfn, Measure.map_fst_prod, measure_univ, one_smul]
    · by_cases heq : i.val = d - 2
      · refine map_piecewise_unit_half hf_meas fun u _ ↦ Or.inl ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
        · rw [crossProductMinOddCoord_sub_two heq, ite_eq_left hv.1]
        · rw [crossProductMinOddCoord_sub_two heq, ite_eq_right (not_lt.mpr hv.2.le)]
      · have hsub1 : i.val = d - 1 := by omega
        refine map_piecewise_unit_half hf_meas fun u _ ↦ ?_
        by_cases hu_half : (1 / 2 : ℝ) < u
        · refine Or.inr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rw [crossProductMinOddCoord_sub_one hd2 hsub1, ite_eq_left hu_half,
              ite_eq_left hv.1]
          · rw [crossProductMinOddCoord_sub_one hd2 hsub1, ite_eq_left hu_half,
              ite_eq_right (not_lt.mpr hv.2.le)]
        · refine Or.inl ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · rw [crossProductMinOddCoord_sub_one hd2 hsub1, ite_eq_right hu_half,
              ite_eq_left hv.1]
          · rw [crossProductMinOddCoord_sub_one hd2 hsub1, ite_eq_right hu_half,
              ite_eq_right (not_lt.mpr hv.2.le)]
  refine ⟨hf_meas.comp_aemeasurable hpair.aemeasurable, ?_⟩
  change Measure.map
    ((fun p : ℝ × ℝ ↦ crossProductMinOddCoord d i p.1 p.2) ∘ (fun ω ↦ (U ω, V ω))) P =
    unitUniformMeasure
  rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hpair.aemeasurable,
    hpair.map_eq, hmap_eq]

/-- Every coordinate of `crossProductMinEvenCoord` applied to `U ~ U[0, 1]` has law
`unitUniformMeasure`. -/
theorem hasLaw_crossProductMinEvenCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) (i : Fin d) :
    HasLaw (fun ω ↦ crossProductMinEvenCoord d i (U ω)) unitUniformMeasure P := by
  by_cases hi : i.val = d - 1
  · have hfn : (fun ω ↦ crossProductMinEvenCoord d i (U ω)) = fun ω ↦ 1 - U ω :=
      funext fun ω ↦ crossProductMinEvenCoord_sub_one hi (U ω)
    rw [hfn]
    refine ⟨(measurable_const.sub measurable_id).comp_aemeasurable hU.aemeasurable, ?_⟩
    change Measure.map ((fun u : ℝ ↦ 1 - u) ∘ U) P = unitUniformMeasure
    rw [← AEMeasurable.map_map_of_aemeasurable (g := fun u : ℝ ↦ 1 - u)
        (measurable_const.sub measurable_id).aemeasurable hU.aemeasurable,
      hU.map_eq, unitUniformMeasure_eq_Ioo, map_sub_left_volume_Ioo_unit]
  · have hfn : (fun ω ↦ crossProductMinEvenCoord d i (U ω)) = U :=
      funext fun ω ↦ crossProductMinEvenCoord_of_ne hi (U ω)
    rwa [hfn]

/-- Quantile transform `X_i := F_i⁻¹(crossProductMaxOddCoord d i U V)` has law `F_i` for any
probability measure `F_i` whenever `2 ≤ d`. -/
theorem hasLaw_quantile_crossProductMaxOdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ (F i).quantile (crossProductMaxOddCoord d i (U ω) (V ω))) (F i) P :=
  hasLaw_quantile_unitUniform (hasLaw_crossProductMaxOddCoord hd2 hU hV hUV i)

/-- Quantile transform `X_i := F_i⁻¹(crossProductMinOddCoord d i U V)` has law `F_i` for any
probability measure `F_i` whenever `2 ≤ d`. -/
theorem hasLaw_quantile_crossProductMinOdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) (i : Fin d) :
    HasLaw (fun ω ↦ (F i).quantile (crossProductMinOddCoord d i (U ω) (V ω))) (F i) P :=
  hasLaw_quantile_unitUniform (hasLaw_crossProductMinOddCoord hd2 hU hV hUV i)

/-! ### 4. Theorem 3.1 and Theorem 3.2 -/

private lemma isComonotoneFamily_of_ae_eq_folded_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ} {U : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) {X : Fin d → Ω → ℝ}
    (hX : ∀ i, ∀ᵐ ω ∂P, |X i ω| = (F i).quantile (1 / 2 + |U ω - 1 / 2|)) :
    IsComonotoneFamily P (fun i ω ↦ |X i ω|) := by
  let Z : Ω → ℝ := fun ω ↦ 1 / 2 + |U ω - 1 / 2|
  have hZ : AEMeasurable Z P :=
    (measurable_const.add (continuous_abs.measurable.comp
      (measurable_id.sub measurable_const))).comp_aemeasurable hU.aemeasurable
  have hZIoo : ∀ᵐ ω ∂P, Z ω ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_mem_Ioo_unitUniform hU, ae_ne_half_unitUniform hU] with ω hu hne
    dsimp only [Z]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith [hu.1, hu.2]
    · rw [abs_of_pos (by linarith)]; constructor <;> linarith [hu.1, hu.2]
  exact isComonotoneFamily_of_comp_monotoneOn_Ioo hZ hZIoo (fun i ↦ (F i).monotoneOn_quantile) hX

/-- For symmetric marginals `F` (`[∀ i, (F i).IsNegInvariant]`) and `2 ≤ d`, the absolute values
`|F_i⁻¹(crossProductMaxOddCoord d i U V)|` form a comonotone family. -/
theorem isComonotoneFamily_abs_crossProductMaxOdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    IsComonotoneFamily P
      (fun i ω ↦ |(F i).quantile (crossProductMaxOddCoord d i (U ω) (V ω))|) := by
  refine isComonotoneFamily_of_ae_eq_folded_quantile (F := F) hU fun i ↦ ?_
  filter_upwards [ae_abs_quantile_eq_folded (μ := F i) hU] with ω ⟨h1, h2⟩
  by_cases hlt : i.val < d - 2
  · rw [crossProductMaxOddCoord_lt hlt, h1]
  · by_cases heq : i.val = d - 2
    · rw [crossProductMaxOddCoord_sub_two heq]
      split_ifs <;> first | exact h1 | exact h2
    · have hsub1 : i.val = d - 1 := by omega
      rw [crossProductMaxOddCoord_sub_one hd2 hsub1]
      split_ifs <;> first | exact h1 | exact h2

/-- For symmetric marginals `F` (`[∀ i, (F i).IsNegInvariant]`) and `2 ≤ d`, the absolute values
`|F_i⁻¹(crossProductMinOddCoord d i U V)|` form a comonotone family. -/
theorem isComonotoneFamily_abs_crossProductMinOdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd2 : 2 ≤ d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    IsComonotoneFamily P
      (fun i ω ↦ |(F i).quantile (crossProductMinOddCoord d i (U ω) (V ω))|) := by
  refine isComonotoneFamily_of_ae_eq_folded_quantile (F := F) hU fun i ↦ ?_
  filter_upwards [ae_abs_quantile_eq_folded (μ := F i) hU] with ω ⟨h1, h2⟩
  by_cases hlt : i.val < d - 2
  · rw [crossProductMinOddCoord_lt hlt, h1]
  · by_cases heq : i.val = d - 2
    · rw [crossProductMinOddCoord_sub_two heq]
      split_ifs <;> first | exact h1 | exact h2
    · have hsub1 : i.val = d - 1 := by omega
      rw [crossProductMinOddCoord_sub_one hd2 hsub1]
      split_ifs <;> first | exact h1 | exact h2

/-- For odd `d ≥ 3` and symmetric marginals `F`, the product
`∏ i, F_i⁻¹(crossProductMaxOddCoord d i U V)` is almost surely non-negative. -/
theorem ae_nonneg_prod_crossProductMaxOdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, 0 ≤ ∏ i : Fin d, (F i).quantile (crossProductMaxOddCoord d i (U ω) (V ω)) := by
  have hodd : Odd (d - 2) := odd_sub_two_sym hd_odd hd2
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin d, (F i).quantile (1 - U ω) = -(F i).quantile (U ω) :=
    ae_all_iff.mpr fun i ↦
      (ae_map_iff hU.aemeasurable
        (measurableSet_eq_fun ((Measure.measurable_quantile (F i)).comp
          (measurable_const.sub measurable_id)) (Measure.measurable_quantile (F i)).neg)).mp
        (hU.map_eq ▸ ae_quantile_one_sub_neg_of_isNegInvariant (F i))
  filter_upwards [ae_mem_Ioo_unitUniform hU, ae_ne_half_unitUniform hU, hae_all]
    with ω hu hne hsym
  let u : ℝ := U ω
  let v : ℝ := V ω
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < d - 2
  rw [prod_fin_split_two_sym hd2]
  have hrest : (∏ i ∈ S, (F i).quantile (crossProductMaxOddCoord d i u v)) =
      ∏ i ∈ S, (F i).quantile u :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [crossProductMaxOddCoord_lt (Finset.mem_filter.mp hj).2]
  rw [hrest]
  by_cases hu_half : (1 / 2 : ℝ) < u
  · have hnn : ∀ i : Fin d, 0 ≤ (F i).quantile u := fun i ↦
      quantile_nonneg_of_half_lt (F i) hu_half hu.2
    have hprodS : 0 ≤ ∏ i ∈ S, (F i).quantile u := Finset.prod_nonneg fun i _ ↦ hnn i
    by_cases hv : (1 / 2 : ℝ) < v
    · have hq1 : (F i1).quantile (crossProductMaxOddCoord d i1 u v) = (F i1).quantile u := by
        rw [crossProductMaxOddCoord_sub_two rfl, ite_eq_left hv]
      have hq2 : (F i2).quantile (crossProductMaxOddCoord d i2 u v) = (F i2).quantile u := by
        rw [crossProductMaxOddCoord_sub_one hd2 rfl, ite_eq_left hu_half, ite_eq_left hv]
      rw [hq1, hq2]
      exact mul_nonneg (hnn i1) (mul_nonneg (hnn i2) hprodS)
    · have hq1 : (F i1).quantile (crossProductMaxOddCoord d i1 u v) = -(F i1).quantile u := by
        rw [crossProductMaxOddCoord_sub_two rfl, ite_eq_right hv, hsym i1]
      have hq2 : (F i2).quantile (crossProductMaxOddCoord d i2 u v) = -(F i2).quantile u := by
        rw [crossProductMaxOddCoord_sub_one hd2 rfl, ite_eq_left hu_half,
          ite_eq_right hv, hsym i2]
      rw [hq1, hq2]
      have hmul : -(F i1).quantile u * (-(F i2).quantile u * ∏ i ∈ S, (F i).quantile u) =
          (F i1).quantile u * ((F i2).quantile u * ∏ i ∈ S, (F i).quantile u) := by ring
      rw [hmul]
      exact mul_nonneg (hnn i1) (mul_nonneg (hnn i2) hprodS)
  · have hu_lt : u < 1 / 2 := lt_of_le_of_ne (not_lt.mp hu_half) hne
    have hnp : ∀ i : Fin d, (F i).quantile u ≤ 0 := fun i ↦
      quantile_nonpos_of_le_half (F i) hu.1 hu_lt.le
    have hprodS : ∏ i ∈ S, (F i).quantile u ≤ 0 := by
      have hneg_prod : 0 ≤ ∏ i ∈ S, (-(F i).quantile u) :=
        Finset.prod_nonneg fun i _ ↦ neg_nonneg.mpr (hnp i)
      rw [Finset.prod_neg, card_filter_lt_sub_two d hd2, hodd.neg_one_pow, neg_one_mul]
        at hneg_prod
      linarith
    by_cases hv : (1 / 2 : ℝ) < v
    · have hq1 : (F i1).quantile (crossProductMaxOddCoord d i1 u v) = (F i1).quantile u := by
        rw [crossProductMaxOddCoord_sub_two rfl, ite_eq_left hv]
      have hq2 : (F i2).quantile (crossProductMaxOddCoord d i2 u v) = -(F i2).quantile u := by
        rw [crossProductMaxOddCoord_sub_one hd2 rfl, ite_eq_right hu_half,
          ite_eq_left hv, hsym i2]
      rw [hq1, hq2]
      exact mul_nonneg_of_nonpos_of_nonpos (hnp i1)
        (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hnp i2)) hprodS)
    · have hq1 : (F i1).quantile (crossProductMaxOddCoord d i1 u v) = -(F i1).quantile u := by
        rw [crossProductMaxOddCoord_sub_two rfl, ite_eq_right hv, hsym i1]
      have hq2 : (F i2).quantile (crossProductMaxOddCoord d i2 u v) = (F i2).quantile u := by
        rw [crossProductMaxOddCoord_sub_one hd2 rfl, ite_eq_right hu_half,
          ite_eq_right hv]
      rw [hq1, hq2]
      exact mul_nonneg (neg_nonneg.mpr (hnp i1)) (mul_nonneg_of_nonpos_of_nonpos (hnp i2) hprodS)

/-- For odd `d ≥ 3` and symmetric marginals `F`, the product
`∏ i, F_i⁻¹(crossProductMinOddCoord d i U V)` is almost surely non-positive. -/
theorem ae_nonpos_prod_crossProductMinOdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant] {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, ∏ i : Fin d, (F i).quantile (crossProductMinOddCoord d i (U ω) (V ω)) ≤ 0 := by
  have hodd : Odd (d - 2) := odd_sub_two_sym hd_odd hd2
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin d, (F i).quantile (1 - U ω) = -(F i).quantile (U ω) :=
    ae_all_iff.mpr fun i ↦
      (ae_map_iff hU.aemeasurable
        (measurableSet_eq_fun ((Measure.measurable_quantile (F i)).comp
          (measurable_const.sub measurable_id)) (Measure.measurable_quantile (F i)).neg)).mp
        (hU.map_eq ▸ ae_quantile_one_sub_neg_of_isNegInvariant (F i))
  filter_upwards [ae_mem_Ioo_unitUniform hU, ae_ne_half_unitUniform hU, hae_all]
    with ω hu hne hsym
  let u : ℝ := U ω
  let v : ℝ := V ω
  let i1 : Fin d := ⟨d - 2, by omega⟩
  let i2 : Fin d := ⟨d - 1, by omega⟩
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < d - 2
  rw [prod_fin_split_two_sym hd2]
  have hrest : (∏ i ∈ S, (F i).quantile (crossProductMinOddCoord d i u v)) =
      ∏ i ∈ S, (F i).quantile u :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [crossProductMinOddCoord_lt (Finset.mem_filter.mp hj).2]
  rw [hrest]
  by_cases hu_half : (1 / 2 : ℝ) < u
  · have hnn : ∀ i : Fin d, 0 ≤ (F i).quantile u := fun i ↦
      quantile_nonneg_of_half_lt (F i) hu_half hu.2
    have hprodS : 0 ≤ ∏ i ∈ S, (F i).quantile u := Finset.prod_nonneg fun i _ ↦ hnn i
    by_cases hv : (1 / 2 : ℝ) < v
    · have hq1 : (F i1).quantile (crossProductMinOddCoord d i1 u v) = (F i1).quantile u := by
        rw [crossProductMinOddCoord_sub_two rfl, ite_eq_left hv]
      have hq2 : (F i2).quantile (crossProductMinOddCoord d i2 u v) = -(F i2).quantile u := by
        rw [crossProductMinOddCoord_sub_one hd2 rfl, ite_eq_left hu_half,
          ite_eq_left hv, hsym i2]
      rw [hq1, hq2]
      exact mul_nonpos_of_nonneg_of_nonpos (hnn i1)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnn i2)) hprodS)
    · have hq1 : (F i1).quantile (crossProductMinOddCoord d i1 u v) = -(F i1).quantile u := by
        rw [crossProductMinOddCoord_sub_two rfl, ite_eq_right hv, hsym i1]
      have hq2 : (F i2).quantile (crossProductMinOddCoord d i2 u v) = (F i2).quantile u := by
        rw [crossProductMinOddCoord_sub_one hd2 rfl, ite_eq_left hu_half,
          ite_eq_right hv]
      rw [hq1, hq2]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnn i1))
        (mul_nonneg (hnn i2) hprodS)
  · have hu_lt : u < 1 / 2 := lt_of_le_of_ne (not_lt.mp hu_half) hne
    have hnp : ∀ i : Fin d, (F i).quantile u ≤ 0 := fun i ↦
      quantile_nonpos_of_le_half (F i) hu.1 hu_lt.le
    have hprodS : ∏ i ∈ S, (F i).quantile u ≤ 0 := by
      have hneg_prod : 0 ≤ ∏ i ∈ S, (-(F i).quantile u) :=
        Finset.prod_nonneg fun i _ ↦ neg_nonneg.mpr (hnp i)
      rw [Finset.prod_neg, card_filter_lt_sub_two d hd2, hodd.neg_one_pow, neg_one_mul]
        at hneg_prod
      linarith
    by_cases hv : (1 / 2 : ℝ) < v
    · have hq1 : (F i1).quantile (crossProductMinOddCoord d i1 u v) = (F i1).quantile u := by
        rw [crossProductMinOddCoord_sub_two rfl, ite_eq_left hv]
      have hq2 : (F i2).quantile (crossProductMinOddCoord d i2 u v) = (F i2).quantile u := by
        rw [crossProductMinOddCoord_sub_one hd2 rfl, ite_eq_right hu_half,
          ite_eq_left hv]
      rw [hq1, hq2]
      exact mul_nonpos_of_nonpos_of_nonneg (hnp i1) (mul_nonneg_of_nonpos_of_nonpos (hnp i2) hprodS)
    · have hq1 : (F i1).quantile (crossProductMinOddCoord d i1 u v) = -(F i1).quantile u := by
        rw [crossProductMinOddCoord_sub_two rfl, ite_eq_right hv, hsym i1]
      have hq2 : (F i2).quantile (crossProductMinOddCoord d i2 u v) = -(F i2).quantile u := by
        rw [crossProductMinOddCoord_sub_one hd2 rfl, ite_eq_right hu_half,
          ite_eq_right hv, hsym i2]
      rw [hq1, hq2]
      have hmul : -(F i1).quantile u * (-(F i2).quantile u * ∏ i ∈ S, (F i).quantile u) =
          (F i1).quantile u * ((F i2).quantile u * ∏ i ∈ S, (F i).quantile u) := by ring
      rw [hmul]
      exact mul_nonpos_of_nonpos_of_nonneg (hnp i1) (mul_nonneg_of_nonpos_of_nonpos (hnp i2) hprodS)

/-- **Theorem 3.1 (odd dimension)**: for odd `d ≥ 3` and symmetric
marginals `F`, the cross-product copula Eq. (3.3) attains
`maxExpectedProduct F = ∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem crossProductMaxOdd_attains_maxExpectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d)
    {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    (∀ i, HasLaw (fun ω ↦ (F i).quantile (crossProductMaxOddCoord d i (U ω) (V ω))) (F i) P) ∧
      expectedProduct P (fun i ω ↦ (F i).quantile (crossProductMaxOddCoord d i (U ω) (V ω))) =
        maxExpectedProduct F ∧
      maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hX := fun i ↦ hasLaw_quantile_crossProductMaxOdd hd2 F hU hV hUV i
  have hcom := isComonotoneFamily_abs_crossProductMaxOdd (F := F) (V := V) hd2 hU
  have hnn := ae_nonneg_prod_crossProductMaxOdd (F := F) (V := V) hd_odd hd2 hU
  obtain ⟨h1, h2⟩ := maxExpectedProduct_eq_of_comonotone_abs_nonneg hX hcom hnn hq
  exact ⟨hX, h1, h2⟩

/-- **Theorem 3.1 (even dimension)**: for even `d ≥ 2` and symmetric
marginals `F`, the comonotonic vector `X_i = F_i⁻¹(U)` (Eq. (3.4))
attains `maxExpectedProduct F = ∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem comonotoneEven_attains_maxExpectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd_even : Even d)
    {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    (∀ i, HasLaw (fun ω ↦ (F i).quantile (U ω)) (F i) P) ∧
      expectedProduct P (fun i ω ↦ (F i).quantile (U ω)) = maxExpectedProduct F ∧
      maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hX := fun i ↦ hasLaw_quantile_unitUniform (μ := F i) hU
  have hcom : IsComonotoneFamily P (fun i ω ↦ |(F i).quantile (U ω)|) := by
    refine isComonotoneFamily_of_ae_eq_folded_quantile (F := F) hU fun i ↦ ?_
    filter_upwards [ae_abs_quantile_eq_folded (μ := F i) hU] with ω ⟨h1, _⟩
    exact h1
  have hnn : ∀ᵐ ω ∂P, 0 ≤ ∏ i : Fin d, (F i).quantile (U ω) := by
    filter_upwards [ae_mem_Ioo_unitUniform hU, ae_ne_half_unitUniform hU] with ω hu hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnp : ∀ i : Fin d, (F i).quantile (U ω) ≤ 0 := fun i ↦
        quantile_nonpos_of_le_half (F i) hu.1 hlt.le
      have hneg_prod : 0 ≤ ∏ i : Fin d, (-(F i).quantile (U ω)) :=
        Finset.prod_nonneg fun i _ ↦ neg_nonneg.mpr (hnp i)
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hd_even.neg_one_pow, one_mul]
        at hneg_prod
      exact hneg_prod
    · exact Finset.prod_nonneg fun i _ ↦ quantile_nonneg_of_half_lt (F i) hgt hu.2
  obtain ⟨h1, h2⟩ := maxExpectedProduct_eq_of_comonotone_abs_nonneg hX hcom hnn hq
  exact ⟨hX, h1, h2⟩

/-- **Theorem 3.1 (unified)**: for any `d ≥ 2` and symmetric marginals
`F`, `maxExpectedProduct F = ∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem maxExpectedProduct_eq_integral_quantile_abs_of_isNegInvariant {d : ℕ} (hd2 : 2 ≤ d)
    (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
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
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · exact (comonotoneEven_attains_maxExpectedProduct (F := F) hd_even hq hU).2.2
  · exact (crossProductMaxOdd_attains_maxExpectedProduct (F := F) hd_odd hd2 hq hU hV hUV).2.2

/-- **Theorem 3.2 (odd dimension)**: for odd `d ≥ 3` and symmetric
marginals `F`, the cross-product copula Eq. (3.5) attains
`minExpectedProduct F = -∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem crossProductMinOdd_attains_minExpectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd_odd : Odd d) (hd2 : 2 ≤ d)
    {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {U V : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    (∀ i, HasLaw (fun ω ↦ (F i).quantile (crossProductMinOddCoord d i (U ω) (V ω))) (F i) P) ∧
      expectedProduct P (fun i ω ↦ (F i).quantile (crossProductMinOddCoord d i (U ω) (V ω))) =
        minExpectedProduct F ∧
      minExpectedProduct F = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hX := fun i ↦ hasLaw_quantile_crossProductMinOdd hd2 F hU hV hUV i
  have hcom := isComonotoneFamily_abs_crossProductMinOdd (F := F) (V := V) hd2 hU
  have hnp := ae_nonpos_prod_crossProductMinOdd (F := F) (V := V) hd_odd hd2 hU
  obtain ⟨h1, h2⟩ := minExpectedProduct_eq_of_comonotone_abs_nonpos hX hcom hnp hq
  exact ⟨hX, h1, h2⟩

/-- **Theorem 3.2 (even dimension)**: for even `d ≥ 2` and symmetric
marginals `F`, the copula Eq. (3.6) (`U_1 = ... = U_{d-1} = U`,
`U_d = 1 - U`) attains
`minExpectedProduct F = -∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem minEven_attains_minExpectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd_even : Even d) (hd2 : 2 ≤ d)
    {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    (∀ i, HasLaw (fun ω ↦ (F i).quantile (crossProductMinEvenCoord d i (U ω))) (F i) P) ∧
      expectedProduct P (fun i ω ↦ (F i).quantile (crossProductMinEvenCoord d i (U ω))) =
        minExpectedProduct F ∧
      minExpectedProduct F = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hX := fun i ↦ hasLaw_quantile_unitUniform (μ := F i) (hasLaw_crossProductMinEvenCoord hU i)
  have hcom : IsComonotoneFamily P
      (fun i ω ↦ |(F i).quantile (crossProductMinEvenCoord d i (U ω))|) := by
    refine isComonotoneFamily_of_ae_eq_folded_quantile (F := F) hU fun i ↦ ?_
    filter_upwards [ae_abs_quantile_eq_folded (μ := F i) hU] with ω ⟨h1, h2⟩
    by_cases hi : i.val = d - 1
    · rw [crossProductMinEvenCoord_sub_one hi, h2]
    · rw [crossProductMinEvenCoord_of_ne hi, h1]
  have hae_sym_last : ∀ᵐ ω ∂P,
      (F ⟨d - 1, by omega⟩).quantile (1 - U ω) = -(F ⟨d - 1, by omega⟩).quantile (U ω) :=
    (ae_map_iff hU.aemeasurable
      (measurableSet_eq_fun ((Measure.measurable_quantile (F ⟨d - 1, by omega⟩)).comp
        (measurable_const.sub measurable_id))
        (Measure.measurable_quantile (F ⟨d - 1, by omega⟩)).neg)).mp
      (hU.map_eq ▸ ae_quantile_one_sub_neg_of_isNegInvariant (F ⟨d - 1, by omega⟩))
  have hnp : ∀ᵐ ω ∂P, ∏ i : Fin d, (F i).quantile (crossProductMinEvenCoord d i (U ω)) ≤ 0 := by
    filter_upwards [ae_mem_Ioo_unitUniform hU, ae_ne_half_unitUniform hU, hae_sym_last]
      with ω hu hne hsym
    let i1 : Fin d := ⟨d - 1, by omega⟩
    let S : Finset (Fin d) := Finset.univ.erase i1
    have huniv : (Finset.univ : Finset (Fin d)) = insert i1 S :=
      (Finset.insert_erase (Finset.mem_univ i1)).symm
    have hi1_not : i1 ∉ S := Finset.notMem_erase i1 Finset.univ
    rw [huniv, Finset.prod_insert hi1_not]
    have hrest : ∏ i ∈ S, (F i).quantile (crossProductMinEvenCoord d i (U ω)) =
        ∏ i ∈ S, (F i).quantile (U ω) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne_i : i.val ≠ d - 1 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      rw [crossProductMinEvenCoord_of_ne hne_i]
    rw [hrest, crossProductMinEvenCoord_sub_one rfl, hsym]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnp_all : ∀ i : Fin d, (F i).quantile (U ω) ≤ 0 := fun i ↦
        quantile_nonpos_of_le_half (F i) hu.1 hlt.le
      have hneg_prod : 0 ≤ ∏ i ∈ S, (-(F i).quantile (U ω)) :=
        Finset.prod_nonneg fun i _ ↦ neg_nonneg.mpr (hnp_all i)
      have hScard : S.card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
      have hodd_sub1 : Odd (d - 1) := by
        rcases hd_even with ⟨k, rfl⟩
        exact ⟨k - 1, by omega⟩
      rw [Finset.prod_neg, hScard, hodd_sub1.neg_one_pow, neg_one_mul] at hneg_prod
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hnp_all i1)) (by linarith)
    · have hnn_all : ∀ i : Fin d, 0 ≤ (F i).quantile (U ω) := fun i ↦
        quantile_nonneg_of_half_lt (F i) hgt hu.2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnn_all i1))
        (Finset.prod_nonneg fun i _ ↦ hnn_all i)
  obtain ⟨h1, h2⟩ := minExpectedProduct_eq_of_comonotone_abs_nonpos hX hcom hnp hq
  exact ⟨hX, h1, h2⟩

/-- **Theorem 3.2 (unified)**: for any `d ≥ 2` and symmetric marginals
`F`, `minExpectedProduct F = -∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem minExpectedProduct_eq_neg_integral_quantile_abs_of_isNegInvariant {d : ℕ} (hd2 : 2 ≤ d)
    (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] [∀ i, (F i).IsNegInvariant]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    minExpectedProduct F = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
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
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · exact (minEven_attains_minExpectedProduct (F := F) hd_even hd2 hq hU).2.2
  · exact (crossProductMinOdd_attains_minExpectedProduct (F := F) hd_odd hd2 hq hU hV hUV).2.2

end Papers.arxiv_2303_17266

end

end
