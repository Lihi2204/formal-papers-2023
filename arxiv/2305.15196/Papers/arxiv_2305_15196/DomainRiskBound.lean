module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15196.DomainGeneralization

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Multi-Source Domain Generalization Risk Bounds

This module proves the unit-interval layer-cake risk contraction inequality and the repaired
multi-source domain generalization target risk bounds (both the sharpened `(1 / 2)`-weighted form
and the unit-weighted form, together with optimal simplex-weight attainment) from Section 2 of
Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and Kyunghyun Park, *Feature-aligned N-BEATS with
Sinkhorn divergence* (`arXiv:2305.15196v1`).

## Main declarations

* `Papers.arxiv_2305_15196.abs_domainRisk_sub_le_half_tildeHDivergence`: layer-cake expected `L¹`
  risk contraction `|R_μ(h, f) - R_ν(h, f)| ≤ (1 / 2) d_{H̃}(μ, ν)` for Borel-measurable
  `[0, 1]`-valued `h, f ∈ H`.
* `Papers.arxiv_2305_15196.domain_generalization_risk_bound`: sharpened multi-source target risk
  bound with `(1 / 2)` weights on both `d_{H̃}` divergence terms.
* `Papers.arxiv_2305_15196.domain_generalization_risk_bound_unit`: multi-source target risk bound
  with unit divergence weights.
* `Papers.arxiv_2305_15196.domain_generalization_risk_bound_joint`: joint-measure multi-source
  target risk bound under deterministic `j`-th output labeling.
* `Papers.arxiv_2305_15196.exists_argmin_domain_generalization_risk_bound`: existence of simplex
  weights minimizing `hDivergence` and `tildeHDivergence` respectively and satisfying the uniform
  multi-source target risk bound across all `h ∈ H`.
* `Papers.arxiv_2305_15196.exists_argmin_sourceMarginalHull_domain_generalization_risk_bound`:
  existence of optimal source-hull measures `mixtureMarginal P πStar ∈ sourceMarginalHull P`
  attaining the minimum divergence over `sourceMarginalHull P` and satisfying the uniform risk
  bound across all `h ∈ H`.
* `Papers.arxiv_2305_15196.exists_domainRiskBound_witness`: concrete non-degenerate standing-
  hypothesis witness on distinct Euclidean Dirac measures and continuous `[0, 1]`-valued
  hypotheses certifying positive `tildeHDivergence` and the repaired risk bound.

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v1`):
* `\label{pro:error_analy}` (lines 154–161): `abs_domainRisk_sub_le_half_tildeHDivergence`,
  `domain_generalization_risk_bound`, `domain_generalization_risk_bound_unit`,
  `domain_generalization_risk_bound_joint`, `exists_argmin_domain_generalization_risk_bound`,
  `exists_argmin_sourceMarginalHull_domain_generalization_risk_bound`,
  `exists_domainRiskBound_witness`.

## Formalization notes

In `\label{pro:error_analy}` (lines 155–160 of `iclr2024_final.tex`), two statement discrepancies
arise when restating Theorem 1 of Albuquerque et al. (2019) for `[0, 1]`-valued hypotheses:
1. Writing `d_H(ℙ^T_𝒳, ℙ^*_𝒳)` instead of `d_{H̃}(ℙ^T_𝒳, ℙ^*_𝒳)` in the second term fails even
   for binary `{0, 1}`-valued measurable hypotheses with `f^k, f^T ∈ H`
   (`Papers.arxiv_2305_15196.exists_counterexample_domainRisk_hDivergence`).
2. Omitting the realizability assumption `f^k ∈ H`, `f^T ∈ H` fails even after replacing `d_H` by
   `d_{H̃}` (`Papers.arxiv_2305_15196.exists_counterexample_domainRisk_unrealizable`).
Both conditions are incorporated in `domain_generalization_risk_bound` and
`domain_generalization_risk_bound_unit`; see `Papers/arxiv_2305_15196/README.md`
(`## Formalization Notes`) for further details.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory BigOperators Convexity

private noncomputable abbrev eventInd {α : ℕ} (h : EuclideanSpace ℝ (Fin α) → ℝ) :
    EuclideanSpace ℝ (Fin α) → ℝ :=
  ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator (1 : EuclideanSpace ℝ (Fin α) → ℝ)

private lemma real_sign_eq_one_iff {u : ℝ} : Real.sign u = 1 ↔ 0 < u := by
  refine ⟨fun hs ↦ ?_, Real.sign_of_pos⟩
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · exact hu
  · rw [Real.sign_zero] at hs; norm_num at hs
  · rw [Real.sign_of_neg hu] at hs; norm_num at hs

private lemma measurable_abs_sub {X : Type*} [MeasurableSpace X] {u v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun x ↦ |u x - v x| :=
  continuous_abs.measurable.comp (hu.sub hv)

private lemma integrable_of_measurable_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ϕ : X → ℝ} (hϕ : Measurable ϕ) (B : ℝ) (hB : ∀ x, ‖ϕ x‖ ≤ B) :
    Integrable ϕ μ :=
  Integrable.of_bound hϕ.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

private lemma bddAbove_hDivergence_image {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove ((fun h ↦ |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ν|) '' H) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨h, _, rfl⟩
  have hmem : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure ρ],
      (∫ x, eventInd h x ∂ρ) ∈ Set.Icc (0 : ℝ) 1 := fun ρ _ ↦ by
    have hbdd : ∀ x, eventInd h x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      by_cases hx : h x = 1 <;> simp [eventInd, hx]
    refine ⟨integral_nonneg fun x ↦ (hbdd x).1, ?_⟩
    by_cases hi : Integrable (eventInd h) ρ
    · exact (integral_mono hi (integrable_const (1 : ℝ)) fun x ↦ (hbdd x).2).trans_eq (by simp)
    · rw [integral_undef hi]; exact zero_le_one
  exact abs_le.mpr ⟨by linarith [(hmem μ).1, (hmem ν).2], by linarith [(hmem μ).2, (hmem ν).1]⟩

/-! ### Layer-cake risk contraction -/

private lemma isProbabilityMeasure_restrict_unitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma unit_interval_layer_cake {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t, (Set.Iio u).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = u := by
  rw [integral_indicator measurableSet_Iio, setIntegral_const, Measure.real,
    Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio u ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) u := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨ht, h0, _⟩ ↦ ⟨h0, ht⟩, fun ⟨h0, ht⟩ ↦ ⟨ht, h0, le_trans ht.le hu.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hu.1, smul_eq_mul, mul_one]

private lemma domainRisk_eq_layer_cake {α : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure ρ]
    {g₁ g₂ : EuclideanSpace ℝ (Fin α) → ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₁_bdd : ∀ x, g₁ x ∈ Set.Icc (0 : ℝ) 1) (hg₂_bdd : ∀ x, g₂ x ∈ Set.Icc (0 : ℝ) 1) :
    domainRisk ρ g₂ g₁ =
      ∫ t, (∫ x, eventInd (fun y ↦ Real.sign (|g₁ y - g₂ y| - t)) x ∂ρ)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let τ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob_τ : IsProbabilityMeasure τ := isProbabilityMeasure_restrict_unitIcc
  let S : Set (EuclideanSpace ℝ (Fin α) × ℝ) := {z | z.2 < |g₁ z.1 - g₂ z.1|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_snd
      (measurable_abs_sub (hg₁_meas.comp measurable_fst) (hg₂_meas.comp measurable_fst))
  let Φ : EuclideanSpace ℝ (Fin α) × ℝ → ℝ :=
    S.indicator (1 : EuclideanSpace ℝ (Fin α) × ℝ → ℝ)
  have hΦ_meas : Measurable Φ := measurable_one.indicator hS
  have hΦ_int : Integrable Φ (ρ.prod τ) :=
    integrable_of_measurable_bdd hΦ_meas 1 fun z ↦ by by_cases hz : z ∈ S <;> simp [Φ, hz]
  have hleft : (∫ z, Φ z ∂(ρ.prod τ)) = domainRisk ρ g₂ g₁ := by
    rw [integral_prod Φ hΦ_int, domainRisk_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hdiff : |g₁ x - g₂ x| ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr
        ⟨by linarith [(hg₁_bdd x).1, (hg₂_bdd x).2],
          by linarith [(hg₁_bdd x).2, (hg₂_bdd x).1]⟩⟩
    have hslice : (fun t ↦ Φ (x, t)) = (Set.Iio |g₁ x - g₂ x|).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t; by_cases ht : t < |g₁ x - g₂ x| <;> simp [Φ, S, ht]
    dsimp only
    rw [hslice]
    exact unit_interval_layer_cake hdiff
  have hright :
      (∫ z, Φ z ∂(ρ.prod τ)) =
        ∫ t, (∫ x, eventInd (fun y ↦ Real.sign (|g₁ y - g₂ y| - t)) x ∂ρ) ∂τ := by
    rw [integral_prod_symm Φ hΦ_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hiff : t < |g₁ x - g₂ x| ↔ Real.sign (|g₁ x - g₂ x| - t) = 1 := by
      rw [real_sign_eq_one_iff, sub_pos]
    by_cases ht : t < |g₁ x - g₂ x|
    · simp [Φ, S, eventInd, ht, hiff.mp ht]
    · simp [Φ, S, eventInd, ht, mt hiff.mpr ht]
  exact hleft.symm.trans hright

/-- For probability measures `μ` and `ν` on `ℝ^α` and Borel-measurable `[0, 1]`-valued hypotheses
`g₁, g₂ ∈ H`, the expected `L¹` risk difference is bounded by
`(1 / 2) * tildeHDivergence H μ ν`. -/
theorem abs_domainRisk_sub_le_half_tildeHDivergence {α : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g₁ g₂ : EuclideanSpace ℝ (Fin α) → ℝ}
    (hg₁_mem : g₁ ∈ H) (hg₂_mem : g₂ ∈ H)
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₁_bdd : ∀ x, g₁ x ∈ Set.Icc (0 : ℝ) 1) (hg₂_bdd : ∀ x, g₂ x ∈ Set.Icc (0 : ℝ) 1) :
    |domainRisk μ g₂ g₁ - domainRisk ν g₂ g₁| ≤ (1 / 2 : ℝ) * tildeHDivergence H μ ν := by
  let τ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob_τ : IsProbabilityMeasure τ := isProbabilityMeasure_restrict_unitIcc
  let S : Set (EuclideanSpace ℝ (Fin α) × ℝ) := {z | z.2 < |g₁ z.1 - g₂ z.1|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_snd
      (measurable_abs_sub (hg₁_meas.comp measurable_fst) (hg₂_meas.comp measurable_fst))
  let Φ : EuclideanSpace ℝ (Fin α) × ℝ → ℝ :=
    S.indicator (1 : EuclideanSpace ℝ (Fin α) × ℝ → ℝ)
  have hΦ_meas : Measurable Φ := measurable_one.indicator hS
  have hΦ_μ : Integrable Φ (μ.prod τ) :=
    integrable_of_measurable_bdd hΦ_meas 1 fun z ↦ by by_cases hz : z ∈ S <;> simp [Φ, hz]
  have hΦ_ν : Integrable Φ (ν.prod τ) :=
    integrable_of_measurable_bdd hΦ_meas 1 fun z ↦ by by_cases hz : z ∈ S <;> simp [Φ, hz]
  let gt : ℝ → EuclideanSpace ℝ (Fin α) → ℝ := fun t x ↦ Real.sign (|g₁ x - g₂ x| - t)
  have hslice_eq : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin α))) (t : ℝ),
      (∫ x, eventInd (gt t) x ∂ρ) = ∫ x, Φ (x, t) ∂ρ := fun ρ t ↦ by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hiff : t < |g₁ x - g₂ x| ↔ Real.sign (|g₁ x - g₂ x| - t) = 1 := by
      rw [real_sign_eq_one_iff, sub_pos]
    by_cases ht : t < |g₁ x - g₂ x|
    · simp [Φ, S, eventInd, gt, ht, hiff.mp ht]
    · simp [Φ, S, eventInd, gt, ht, mt hiff.mpr ht]
  have hIμ : Integrable (fun t ↦ ∫ x, eventInd (gt t) x ∂μ) τ := by
    simpa [hslice_eq μ] using hΦ_μ.integral_prod_right
  have hIν : Integrable (fun t ↦ ∫ x, eventInd (gt t) x ∂ν) τ := by
    simpa [hslice_eq ν] using hΦ_ν.integral_prod_right
  rw [domainRisk_eq_layer_cake μ hg₁_meas hg₂_meas hg₁_bdd hg₂_bdd,
    domainRisk_eq_layer_cake ν hg₁_meas hg₂_meas hg₁_bdd hg₂_bdd, ← integral_sub hIμ hIν]
  calc
    |∫ t, ((∫ x, eventInd (gt t) x ∂μ) - ∫ x, eventInd (gt t) x ∂ν) ∂τ| ≤
        ∫ t, |(∫ x, eventInd (gt t) x ∂μ) - ∫ x, eventInd (gt t) x ∂ν| ∂τ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm fun t ↦
          (∫ x, eventInd (gt t) x ∂μ) - ∫ x, eventInd (gt t) x ∂ν
    _ ≤ ∫ _, (1 / 2 : ℝ) * tildeHDivergence H μ ν ∂τ := by
      refine integral_mono_ae (hIμ.sub hIν).abs (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [tildeHDivergence_def, hDivergence_def]
      have hmem : gt t ∈ tildeHypothesisSet H :=
        mem_tildeHypothesisSet_iff.mpr ⟨g₁, hg₁_mem, g₂, hg₂_mem, t, ht, rfl⟩
      have hle := le_csSup (bddAbove_hDivergence_image (tildeHypothesisSet H) μ ν)
        ⟨gt t, hmem, rfl⟩
      linarith
    _ = (1 / 2 : ℝ) * tildeHDivergence H μ ν := by simp

/-! ### Multi-source domain generalization risk bounds -/

private lemma integrable_finset_sum_fn {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    simp only [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a t)).fun_add
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fn {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ x, (∑ i ∈ s, g i x) ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    simp only [Finset.sum_cons]
    rw [integral_add (hg a (Finset.mem_cons_self a t))
      (integrable_finset_sum_fn t fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private lemma abs_sub_convex_comb_le {α K : ℕ} {π : Fin K → ℝ}
    (hπ_nonneg : ∀ j, 0 ≤ π j) (hπ_sum : ∑ j : Fin K, π j = 1)
    (h : EuclideanSpace ℝ (Fin α) → ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ) (x : EuclideanSpace ℝ (Fin α)) :
    |h x - ∑ j : Fin K, π j * f j x| ≤ ∑ j : Fin K, π j * |h x - f j x| := by
  have hdecomp : h x - ∑ j : Fin K, π j * f j x = ∑ j : Fin K, π j * (h x - f j x) := by
    calc
      h x - ∑ j : Fin K, π j * f j x = (∑ j : Fin K, π j) * h x - ∑ j : Fin K, π j * f j x := by
        rw [hπ_sum, one_mul]
      _ = ∑ j : Fin K, π j * (h x - f j x) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hπ_nonneg j)]

private lemma sum_domainRisk_mixtureMarginal_le {α β K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] {πStar : Fin K → ℝ}
    (hπ : πStar ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {h : EuclideanSpace ℝ (Fin α) → ℝ} (hh : h ∈ H)
    {f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ} (hf : ∀ k, f k ∈ H) :
    ∑ j : Fin K, πStar j * domainRisk (mixtureMarginal P πStar) (f j) h ≤
      ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
        (1 / 2 : ℝ) * (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
          (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) := by
  obtain ⟨hπ_nonneg, hπ_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  set Moff : ℝ := (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
    (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst)
  have hMoff_nonneg : 0 ≤ Moff := by
    obtain ⟨p₀, hp₀⟩ := offDiagSourcePairs_nonempty hK
    exact le_trans (tildeHDivergence_nonneg H (P p₀.1).fst (P p₀.2).fst)
      (Finset.le_sup' (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) hp₀)
  have hpair : ∀ i j : Fin K,
      domainRisk (P i).fst (f j) h ≤ domainRisk (P j).fst (f j) h + (1 / 2 : ℝ) * Moff := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hMoff_nonneg)
    · have hsub := abs_domainRisk_sub_le_half_tildeHDivergence (P i).fst (P j).fst hh (hf j)
        (hH h hh).1 (hH (f j) (hf j)).1 (hH h hh).2 (hH (f j) (hf j)).2
      have hmem_ij : (i, j) ∈ offDiagSourcePairs K :=
        (mem_offDiagSourcePairs_iff (p := (i, j))).mpr hij
      have hle_sup : tildeHDivergence H (P i).fst (P j).fst ≤ Moff :=
        Finset.le_sup' (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) hmem_ij
      have h1 : domainRisk (P i).fst (f j) h - domainRisk (P j).fst (f j) h ≤
          (1 / 2 : ℝ) * Moff :=
        ((le_abs_self _).trans hsub).trans (mul_le_mul_of_nonneg_left hle_sup (by norm_num))
      exact sub_le_iff_le_add'.mp h1
  have hmix : ∀ j : Fin K,
      domainRisk (mixtureMarginal P πStar) (f j) h =
        ∑ i : Fin K, πStar i * domainRisk (P i).fst (f j) h := fun j ↦ by
    simp only [domainRisk_def]
    refine integral_mixtureMarginal P hπ
      (measurable_abs_sub (hH h hh).1 (hH (f j) (hf j)).1) 1 fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_le.mpr ⟨by linarith [((hH h hh).2 x).1, ((hH (f j) (hf j)).2 x).2],
      by linarith [((hH h hh).2 x).2, ((hH (f j) (hf j)).2 x).1]⟩
  calc
    ∑ j : Fin K, πStar j * domainRisk (mixtureMarginal P πStar) (f j) h =
        ∑ j : Fin K, πStar j * ∑ i : Fin K, πStar i * domainRisk (P i).fst (f j) h :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmix j]
    _ ≤ ∑ j : Fin K, πStar j *
          ∑ i : Fin K, πStar i * (domainRisk (P j).fst (f j) h + (1 / 2 : ℝ) * Moff) := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_nonneg j)
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpair i j) (hπ_nonneg i)
    _ = ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h + (1 / 2 : ℝ) * Moff := by
      have hinner : ∀ j : Fin K,
          (∑ i : Fin K, πStar i * (domainRisk (P j).fst (f j) h + (1 / 2 : ℝ) * Moff)) =
            domainRisk (P j).fst (f j) h + (1 / 2 : ℝ) * Moff := fun j ↦ by
        rw [← Finset.sum_mul, hπ_sum, one_mul]
      simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul]

/-- Sharpened multi-source domain generalization risk bound with `(1 / 2)` divergence weights:
for `K ≥ 2`, Borel-measurable `[0, 1]`-valued hypotheses `H`, and `h, f^k, f^T ∈ H`, the target
`L¹` risk `domainRisk PT.fst fT h` is bounded by the `πStar`-weighted source risks, half the
target-to-mixture `d_{H̃}` divergence, half the maximum pairwise source `d_{H̃}` divergence, and
`lambdaDiscrepancy`. -/
theorem domain_generalization_risk_bound {α β K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {πStar : Fin K → ℝ}
    (hπ : πStar ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {h : EuclideanSpace ℝ (Fin α) → ℝ} (hh : h ∈ H)
    {f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ} (hf : ∀ k, f k ∈ H)
    {fT : EuclideanSpace ℝ (Fin α) → ℝ} (hfT : fT ∈ H) :
    domainRisk PT.fst fT h ≤
      ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
        (1 / 2 : ℝ) * tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
        (1 / 2 : ℝ) * (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
          (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
        lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT := by
  obtain ⟨hπ_nonneg, hπ_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  let μT := PT.fst
  let μStar := mixtureMarginal P πStar
  have hprob_Star : IsProbabilityMeasure μStar := isProbabilityMeasure_mixtureMarginal P hπ
  let fBar : EuclideanSpace ℝ (Fin α) → ℝ := fun x ↦ ∑ k : Fin K, πStar k * f k x
  have hfBar_meas : Measurable fBar :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (hH (f k) (hf k)).1
  have hfBar_bdd : ∀ x, fBar x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hπ_nonneg k) ((hH (f k) (hf k)).2 x).1, ?_⟩
    calc
      ∑ k : Fin K, πStar k * f k x ≤ ∑ k : Fin K, πStar k * 1 :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ((hH (f k) (hf k)).2 x).2 (hπ_nonneg k)
      _ = 1 := by simp [hπ_sum]
  have hint_diff : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure ρ]
      {u v : EuclideanSpace ℝ (Fin α) → ℝ},
      Measurable u → Measurable v → (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) →
        (∀ x, v x ∈ Set.Icc (0 : ℝ) 1) → Integrable (fun x ↦ |u x - v x|) ρ :=
    fun ρ _ u v hu hv hub hvb ↦
      integrable_of_measurable_bdd (measurable_abs_sub hu hv) 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_le.mpr ⟨by linarith [(hub x).1, (hvb x).2], by linarith [(hub x).2, (hvb x).1]⟩
  have hconv_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure ρ],
      (∫ x, |h x - fBar x| ∂ρ) ≤ ∑ j : Fin K, πStar j * domainRisk ρ (f j) h := fun ρ _ ↦ by
    have hsum_int : Integrable (fun x ↦ ∑ j : Fin K, πStar j * |h x - f j x|) ρ :=
      integrable_finset_sum_fn Finset.univ fun j _ ↦
        (hint_diff ρ (hH h hh).1 (hH (f j) (hf j)).1 (hH h hh).2 (hH (f j) (hf j)).2).const_mul _
    calc
      (∫ x, |h x - fBar x| ∂ρ) ≤ ∫ x, (∑ j : Fin K, πStar j * |h x - f j x|) ∂ρ :=
        integral_mono (hint_diff ρ (hH h hh).1 hfBar_meas (hH h hh).2 hfBar_bdd) hsum_int
          fun x ↦ abs_sub_convex_comb_le hπ_nonneg hπ_sum h f x
      _ = ∑ j : Fin K, πStar j * domainRisk ρ (f j) h := by
        rw [integral_finset_sum_fn Finset.univ fun j _ ↦
          (hint_diff ρ (hH h hh).1 (hH (f j) (hf j)).1
            (hH h hh).2 (hH (f j) (hf j)).2).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, domainRisk_def]
  have htri_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure ρ],
      domainRisk ρ fT h ≤ (∫ x, |h x - fBar x| ∂ρ) + ∫ x, |fBar x - fT x| ∂ρ := fun ρ _ ↦ by
    rw [domainRisk_def, ← integral_add
      (hint_diff ρ (hH h hh).1 hfBar_meas (hH h hh).2 hfBar_bdd)
      (hint_diff ρ hfBar_meas (hH fT hfT).1 hfBar_bdd (hH fT hfT).2)]
    exact integral_mono (hint_diff ρ (hH h hh).1 (hH fT hfT).1 (hH h hh).2 (hH fT hfT).2)
      ((hint_diff ρ (hH h hh).1 hfBar_meas (hH h hh).2 hfBar_bdd).add
        (hint_diff ρ hfBar_meas (hH fT hfT).1 hfBar_bdd (hH fT hfT).2))
      fun x ↦ abs_sub_le (h x) (fBar x) (fT x)
  have hmix_bound := sum_domainRisk_mixtureMarginal_le hK P hπ hH hh hf
  rw [lambdaDiscrepancy_def]
  rcases min_cases (∫ x, |fBar x - fT x| ∂μT) (∫ x, |fBar x - fT x| ∂μStar) with
    ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    have hshift :
        ∑ j : Fin K, πStar j * domainRisk μT (f j) h ≤
          ∑ j : Fin K, πStar j * domainRisk μStar (f j) h +
            (1 / 2 : ℝ) * tildeHDivergence H μT μStar := by
      calc
        ∑ j : Fin K, πStar j * domainRisk μT (f j) h ≤
            ∑ j : Fin K, πStar j *
              (domainRisk μStar (f j) h + (1 / 2 : ℝ) * tildeHDivergence H μT μStar) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ_nonneg j)
          have hsub := abs_domainRisk_sub_le_half_tildeHDivergence μT μStar hh (hf j)
            (hH h hh).1 (hH (f j) (hf j)).1 (hH h hh).2 (hH (f j) (hf j)).2
          exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hsub)
        _ = ∑ j : Fin K, πStar j * domainRisk μStar (f j) h +
              (1 / 2 : ℝ) * tildeHDivergence H μT μStar := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    have hmain : (∫ x, |h x - fBar x| ∂μT) ≤
        ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
          (1 / 2 : ℝ) * tildeHDivergence H μT μStar +
          (1 / 2 : ℝ) * (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
            (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) := by
      have h1 := (hconv_int μT).trans hshift
      have h2 := add_le_add hmix_bound (le_rfl :
        (1 / 2 : ℝ) * tildeHDivergence H μT μStar ≤ (1 / 2 : ℝ) * tildeHDivergence H μT μStar)
      refine h1.trans (h2.trans (le_of_eq ?_))
      ring
    exact (htri_int μT).trans (add_le_add hmain le_rfl)
  · rw [hmin]
    have hshift :
        domainRisk μT fT h ≤ domainRisk μStar fT h + (1 / 2 : ℝ) * tildeHDivergence H μT μStar :=
      sub_le_iff_le_add'.mp ((le_abs_self _).trans
        (abs_domainRisk_sub_le_half_tildeHDivergence μT μStar hh hfT
          (hH h hh).1 (hH fT hfT).1 (hH h hh).2 (hH fT hfT).2))
    have h1 := (htri_int μStar).trans
      (add_le_add ((hconv_int μStar).trans hmix_bound) le_rfl)
    refine hshift.trans ((add_le_add h1 le_rfl).trans (le_of_eq ?_))
    ring

/-- Multi-source domain generalization risk bound with unit divergence weights: for `K ≥ 2`,
Borel-measurable `[0, 1]`-valued hypotheses `H`, and `h, f^k, f^T ∈ H`, the target `L¹` risk is
bounded by the `πStar`-weighted source risks, `tildeHDivergence H PT.fst μStar`, the maximum
off-diagonal pairwise source `tildeHDivergence`, and `lambdaDiscrepancy`. -/
theorem domain_generalization_risk_bound_unit {α β K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {πStar : Fin K → ℝ}
    (hπ : πStar ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {h : EuclideanSpace ℝ (Fin α) → ℝ} (hh : h ∈ H)
    {f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ} (hf : ∀ k, f k ∈ H)
    {fT : EuclideanSpace ℝ (Fin α) → ℝ} (hfT : fT ∈ H) :
    domainRisk PT.fst fT h ≤
      ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
        tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
        (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
          (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
        lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT := by
  have hhalf : ∀ {x : ℝ}, 0 ≤ x → (1 / 2 : ℝ) * x ≤ x := fun hx ↦ by linarith
  have hd_le := hhalf (tildeHDivergence_nonneg H PT.fst (mixtureMarginal P πStar))
  obtain ⟨p₀, hp₀⟩ := offDiagSourcePairs_nonempty hK
  have hsup_le := hhalf (le_trans (tildeHDivergence_nonneg H (P p₀.1).fst (P p₀.2).fst)
    (Finset.le_sup' (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) hp₀))
  refine (domain_generalization_risk_bound hK P PT hπ hH hh hf hfT).trans ?_
  exact add_le_add (add_le_add (add_le_add le_rfl hd_le) hsup_le) le_rfl

/-- Joint-measure multi-source domain generalization risk bound under deterministic `j`-th output
labeling `z.2 j = f k z.1` `P k`-almost everywhere and `z.2 j = fT z.1` `PT`-almost
everywhere. -/
theorem domain_generalization_risk_bound_joint {α β K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {πStar : Fin K → ℝ}
    (hπ : πStar ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {h : EuclideanSpace ℝ (Fin α) → ℝ} (hh : h ∈ H)
    {f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ} (hf : ∀ k, f k ∈ H)
    {fT : EuclideanSpace ℝ (Fin α) → ℝ} (hfT : fT ∈ H)
    (j : Fin β)
    (hlabel : ∀ k, ∀ᵐ z ∂(P k), z.2 j = f k z.1)
    (hlabelT : ∀ᵐ z ∂PT, z.2 j = fT z.1) :
    ∫ z, |h z.1 - z.2 j| ∂PT ≤
      ∑ k : Fin K, πStar k * (∫ z, |h z.1 - z.2 j| ∂(P k)) +
        (1 / 2 : ℝ) * tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
        (1 / 2 : ℝ) * (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
          (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
        lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT := by
  have hbase := domain_generalization_risk_bound hK P PT hπ hH hh hf hfT
  rw [domainRisk_eq_joint_integral PT j (hH fT hfT).1 (hH h hh).1 hlabelT] at hbase
  have hsrc :
      (∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h) =
        ∑ k : Fin K, πStar k * (∫ z, |h z.1 - z.2 j| ∂(P k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [domainRisk_eq_joint_integral (P k) j (hH (f k) (hf k)).1 (hH h hh).1 (hlabel k)]
  rw [hsrc] at hbase
  exact hbase

/-- Existence of optimal simplex weights minimizing `hDivergence` and `tildeHDivergence`
respectively and satisfying the uniform multi-source target risk bound across all `h ∈ H`. -/
theorem exists_argmin_domain_generalization_risk_bound {α β K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ} (hf : ∀ k, f k ∈ H)
    {fT : EuclideanSpace ℝ (Fin α) → ℝ} (hfT : fT ∈ H) :
    (∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun π ↦ hDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) πStar ∧
      ∀ h ∈ H,
        domainRisk PT.fst fT h ≤
          ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
            tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
            (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
              (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
            lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT) ∧
    (∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun π ↦ tildeHDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) πStar ∧
      ∀ h ∈ H,
        domainRisk PT.fst fT h ≤
          ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
            tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
            (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
              (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
            lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT) := by
  have hK1 : 1 ≤ K := by omega
  have hH_meas : ∀ g ∈ H, Measurable g := fun g hg ↦ (hH g hg).1
  obtain ⟨π₁, hπ₁, hmin₁⟩ := exists_isMinOn_hDivergence_stdSimplex hK1 P PT hH_meas
  obtain ⟨π₂, hπ₂, hmin₂⟩ := exists_isMinOn_tildeHDivergence_stdSimplex hK1 P PT hH_meas
  exact ⟨⟨π₁, hπ₁, hmin₁, fun h hh ↦
      domain_generalization_risk_bound_unit hK P PT hπ₁ hH hh hf hfT⟩,
    ⟨π₂, hπ₂, hmin₂, fun h hh ↦
      domain_generalization_risk_bound_unit hK P PT hπ₂ hH hh hf hfT⟩⟩

/-- Existence of optimal source-hull measures `mixtureMarginal P πStar ∈ sourceMarginalHull P`
minimizing `hDivergence` and `tildeHDivergence` respectively over `sourceMarginalHull P` and
satisfying the uniform multi-source target risk bound across all `h ∈ H`. -/
theorem exists_argmin_sourceMarginalHull_domain_generalization_risk_bound
    {α β K : ℕ} (hK : 2 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    {f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ} (hf : ∀ k, f k ∈ H)
    {fT : EuclideanSpace ℝ (Fin α) → ℝ} (hfT : fT ∈ H) :
    (∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun μ ↦ hDivergence H PT.fst μ) (sourceMarginalHull P)
        (mixtureMarginal P πStar) ∧
      ∀ h ∈ H,
        domainRisk PT.fst fT h ≤
          ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
            tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
            (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
              (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
            lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT) ∧
    (∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun μ ↦ tildeHDivergence H PT.fst μ) (sourceMarginalHull P)
        (mixtureMarginal P πStar) ∧
      ∀ h ∈ H,
        domainRisk PT.fst fT h ≤
          ∑ k : Fin K, πStar k * domainRisk (P k).fst (f k) h +
            tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
            (offDiagSourcePairs K).sup' (offDiagSourcePairs_nonempty hK)
              (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
            lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT) := by
  have hK1 : 1 ≤ K := by omega
  have hH_meas : ∀ g ∈ H, Measurable g := fun g hg ↦ (hH g hg).1
  obtain ⟨π₁, hπ₁, hmin₁⟩ := exists_isMinOn_hDivergence_sourceMarginalHull hK1 P PT hH_meas
  obtain ⟨π₂, hπ₂, hmin₂⟩ :=
    exists_isMinOn_tildeHDivergence_sourceMarginalHull hK1 P PT hH_meas
  exact ⟨⟨π₁, hπ₁, hmin₁, fun h hh ↦
      domain_generalization_risk_bound_unit hK P PT hπ₁ hH hh hf hfT⟩,
    ⟨π₂, hπ₂, hmin₂, fun h hh ↦
      domain_generalization_risk_bound_unit hK P PT hπ₂ hH hh hf hfT⟩⟩

/-- Concrete non-degenerate standing-hypothesis witness on distinct Euclidean Dirac measures and
continuous `[0, 1]`-valued hypotheses certifying positive `tildeHDivergence` and the repaired
multi-source risk bound. -/
theorem exists_domainRiskBound_witness :
    ∃ (P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (PT : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (H : Set (EuclideanSpace ℝ (Fin 1) → ℝ))
      (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (fT : EuclideanSpace ℝ (Fin 1) → ℝ)
      (πStar : Fin 2 → ℝ),
      (∀ k, IsProbabilityMeasure (P k)) ∧
      IsProbabilityMeasure PT ∧
      (P 0).fst ≠ (P 1).fst ∧
      (∀ g ∈ H, Continuous g ∧ Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      h ∈ H ∧ (∀ k, f k ∈ H) ∧ fT ∈ H ∧
      (∀ k, ∀ᵐ z ∂(P k), z.2 0 = f k z.1) ∧
      (∀ᵐ z ∂PT, z.2 0 = fT z.1) ∧
      πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) ∧
      0 < tildeHDivergence H (P 0).fst (P 1).fst ∧
      domainRisk PT.fst fT h ≤
        ∑ k : Fin 2, πStar k * domainRisk (P k).fst (f k) h +
          (1 / 2 : ℝ) * tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
          (1 / 2 : ℝ) * (offDiagSourcePairs 2).sup' (offDiagSourcePairs_nonempty (by decide))
            (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
          lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let xT : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let yT : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := fun k ↦
    if k = 0 then Measure.dirac (x₀, y₀) else Measure.dirac (x₁, y₁)
  let PT : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    Measure.dirac (xT, yT)
  let h₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ min 1 (max 0 (x 0))
  let h₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let H : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := {h₁, h₂}
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k ↦ if k = 0 then h₂ else h₁
  let πStar : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hP_prob : ∀ k : Fin 2, IsProbabilityMeasure (P k) := fun k ↦ by
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, P, reduceIte] <;> infer_instance
  have hP0 : (P 0).fst = Measure.dirac x₀ := by
    simp [P, Measure.fst, Measure.map_dirac' measurable_fst]
  have hP1 : (P 1).fst = Measure.dirac x₁ := by
    simp [P, Measure.fst, Measure.map_dirac' measurable_fst]
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp [x₀, x₁] at hv
  have hP_ne : (P 0).fst ≠ (P 1).fst := by
    rw [hP0, hP1]
    intro h
    have h0 : Measure.dirac x₀ {x₀} = 1 := by simp
    have h1 : Measure.dirac x₁ {x₀} = 0 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton x₀), hx_ne]
    rw [h, h1] at h0
    exact zero_ne_one h0
  have hH_props :
      ∀ g ∈ H, Continuous g ∧ Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro g (rfl | rfl)
    · have hc : Continuous h₁ :=
        continuous_const.min (continuous_const.max (PiLp.continuous_apply 2 _ 0))
      exact ⟨hc, hc.measurable, fun x ↦ ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩⟩
    · exact ⟨continuous_const, continuous_const.measurable, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hπ : πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) := by
    rw [StdSimplex.mem_range_toFun_comp_weights_iff]
    exact ⟨fun _ ↦ by norm_num, by simp [πStar]⟩
  have htilde_pos : 0 < tildeHDivergence H (P 0).fst (P 1).fst := by
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sign (|h₁ x - h₂ x| - (1 / 2 : ℝ))
    have hφ_mem : φ ∈ tildeHypothesisSet H :=
      mem_tildeHypothesisSet_iff.mpr
        ⟨h₁, Or.inl rfl, h₂, Or.inr rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hφ0 : φ x₀ ≠ 1 := mt real_sign_eq_one_iff.mp (by simp [h₁, h₂, x₀])
    have hφ1 : φ x₁ = 1 := real_sign_eq_one_iff.mpr (by simp [h₁, h₂, x₁]; norm_num)
    have hind0 : eventInd φ x₀ = 0 := by simp [eventInd, hφ0]
    have hind1 : eventInd φ x₁ = 1 := by simp [eventInd, hφ1]
    have hdiff : |(∫ x, eventInd φ x ∂(P 0).fst) - ∫ x, eventInd φ x ∂(P 1).fst| = 1 := by
      rw [hP0, hP1, integral_dirac, integral_dirac, hind0, hind1]
      norm_num
    have hle :
        (1 : ℝ) ≤
          sSup ((fun ψ ↦ |(∫ x, eventInd ψ x ∂(P 0).fst) - ∫ x, eventInd ψ x ∂(P 1).fst|) ''
            tildeHypothesisSet H) := by
      rw [← hdiff]
      exact le_csSup (bddAbove_hDivergence_image (tildeHypothesisSet H) (P 0).fst (P 1).fst)
        ⟨φ, hφ_mem, rfl⟩
    rw [tildeHDivergence_def, hDivergence_def]
    linarith
  have hH_meas : ∀ g ∈ H, Measurable g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 :=
    fun g hg ↦ ⟨(hH_props g hg).2.1, (hH_props g hg).2.2⟩
  refine ⟨P, PT, H, h₂, f, h₁, πStar, hP_prob, inferInstance, hP_ne, hH_props,
    Or.inr rfl, fun k ↦ by fin_cases k <;> simp [f, H], Or.inl rfl, ?_, ?_, hπ, htilde_pos,
    domain_generalization_risk_bound (by decide) P PT hπ hH_meas (Or.inr rfl)
      (fun k ↦ by fin_cases k <;> simp [f, H]) (Or.inl rfl)⟩
  · intro k
    fin_cases k <;> simp [P, f, h₁, h₂, x₀, x₁, y₀, y₁]
  · simp [PT, h₁, xT, yT]; norm_num

end Papers.arxiv_2305_15196
