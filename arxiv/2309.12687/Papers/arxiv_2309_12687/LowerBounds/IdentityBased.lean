module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.LowerBounds.Common

import Papers.arxiv_2309_12687.IdentityBased.Likelihood
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Identity-Based Sample-Complexity Lower Bound (`lemma:lb_identitybased`)

This module formalizes the information-theoretic sample-complexity lower bound for
fixed-confidence `δ`-PC mode estimation under identity-based sampling (`lb_identitybased`,
`lb_identitybased_ennreal`).

## Main declarations

- `lb_identitybased`: `E_d[τ_δ] ≥ log (1 / (2.4 * δ)) / log ((N - d₁ + d₀ + 1) / N)` for any
  `δ`-PC identity-based algorithm with finite expected stopping time.
- `lb_identitybased_ennreal`: unconditional `ℝ≥0∞` form without assuming finite expectation.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- `\label{lemma:lb_identitybased}`: `lb_identitybased`, `lb_identitybased_ennreal`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12687

section IdentityBasedLowerBound

private def altIdSizes {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) (j : Fin K) : ℕ :=
  if j = ⟨1, by omega⟩ then d.sizes ⟨0, by omega⟩ + 1 else d.sizes j

private def altIdPartition {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) : CommunityPartition K where
  sizes := altIdSizes hK d
  pos j := by
    dsimp only [altIdSizes]
    split_ifs
    · omega
    · exact d.pos j
  mode := ⟨1, by omega⟩
  mode_strict j hj := by
    dsimp only [altIdSizes]
    simp only [↓reduceIte, hj]
    rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj0
    · omega
    · have hj_le := hd.sizes_le_one hK (fun hval ↦ hj0 (Fin.ext hval))
      have hlt := hd.sizes_one_lt_zero hK
      omega

private lemma altIdPartition_le {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) (j : Fin K) : d.sizes j ≤ (altIdPartition hK d hd).sizes j := by
  dsimp only [altIdPartition, altIdSizes]
  split_ifs with hj1
  · rw [hj1]
    exact (hd.sizes_one_lt_zero hK).le.trans (Nat.le_succ _)
  · exact le_rfl

private lemma altIdPartition_totalSize {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) :
    (altIdPartition hK d hd).totalSize =
      d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 := by
  let i1 : Fin K := ⟨1, by omega⟩
  set rem := ∑ j ∈ Finset.univ.erase i1, d.sizes j
  have hle : d.sizes i1 ≤ d.totalSize := (d.sizes_lt_totalSize hK i1).le
  have h1 : d.totalSize = d.sizes i1 + rem := by
    rw [CommunityPartition.totalSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
  have h2 : (altIdPartition hK d hd).totalSize = (d.sizes ⟨0, by omega⟩ + 1) + rem := by
    rw [CommunityPartition.totalSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
    dsimp only [altIdPartition, altIdSizes, i1]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hj).1
    simp only [hj_ne, ↓reduceIte]
  have hi1_eq : d.sizes i1 = d.sizes ⟨1, by omega⟩ := rfl
  omega

private lemma altId_rate_pos {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K} (hd : IsOrdered d) :
    0 < Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
      (d.totalSize : ℝ)) := by
  have : NeZero K := ⟨by omega⟩
  have hN_pos : 0 < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
  have hlt1 : d.sizes ⟨1, by omega⟩ < d.sizes ⟨0, by omega⟩ := hd.sizes_one_lt_zero hK
  have hltN : d.sizes ⟨1, by omega⟩ < d.totalSize := d.sizes_lt_totalSize hK _
  have hnat : d.totalSize < d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 := by
    omega
  exact Real.log_pos ((one_lt_div hN_pos).mpr (Nat.cast_lt.mpr hnat))

private local instance instMeasurableSpace_stoppedPrefix (K : ℕ) :
    MeasurableSpace (Option (Σ t : ℕ, Fin t → Fin K × Bool)) := ⊤

private local instance instDiscreteMeasurableSpace_stoppedPrefix (K : ℕ) :
    DiscreteMeasurableSpace (Option (Σ t : ℕ, Fin t → Fin K × Bool)) := ⟨fun _ ↦ trivial⟩

private def stoppedPrefixMap {K : ℕ} (alg : IdentityBasedAlg K) (y : ℕ → Fin K × Bool) :
    Option (Σ t : ℕ, Fin t → Fin K × Bool) :=
  match alg.stop y with
  | ⊤ => none
  | (t : ℕ) => some ⟨t, fun s : Fin t ↦ y s.1⟩

private def stoppedPrefixLen {K : ℕ} : Option (Σ t : ℕ, Fin t → Fin K × Bool) → ℝ
  | none => 0
  | some s => (s.1 : ℝ)

private lemma measurable_stoppedPrefixMap {K : ℕ} (alg : IdentityBasedAlg K) :
    Measurable (stoppedPrefixMap alg) := by
  refine measurable_to_countable' fun x ↦ ?_
  rcases x with _ | ⟨t, w⟩
  · have hpre : stoppedPrefixMap alg ⁻¹' {none} = {y | alg.stop y = ⊤} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        stoppedPrefixMap]
      cases h : alg.stop y <;> simp
    rw [hpre]
    exact alg.isStoppingTime.measurable' (MeasurableSet.singleton ⊤)
  · have hpre : stoppedPrefixMap alg ⁻¹' {some ⟨t, w⟩} =
        {y | alg.stop y = (t : WithTop ℕ)} ∩
          {y : ℕ → Fin K × Bool | (fun s : Fin t ↦ y s.1) = w} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, stoppedPrefixMap]
      cases h : alg.stop y with
      | top => simp
      | coe k =>
        change (some ⟨k, fun s : Fin k ↦ y s.1⟩ : Option (Σ t : ℕ, Fin t → Fin K × Bool)) =
            some ⟨t, w⟩ ↔ (k : WithTop ℕ) = (t : WithTop ℕ) ∧ (fun s : Fin t ↦ y s.1) = w
        constructor
        · intro hsome
          obtain ⟨rfl, hw⟩ := Sigma.mk.inj (Option.some.inj hsome)
          exact ⟨rfl, eq_of_heq hw⟩
        · rintro ⟨hk, hw⟩
          have hkt : k = t := by exact_mod_cast hk
          subst hkt
          simp [hw]
    rw [hpre]
    have hm1 : MeasurableSet {y | alg.stop y = (t : WithTop ℕ)} :=
      (idFiltration K).le t _ (alg.isStoppingTime.measurableSet_eq t)
    have hm2_fun : Measurable (fun (y : ℕ → Fin K × Bool) (s : Fin t) ↦ y s.1) :=
      Measurable.of_eval fun s ↦ measurable_pi_apply s.1
    have hm2 : MeasurableSet {y : ℕ → Fin K × Bool | (fun s : Fin t ↦ y s.1) = w} :=
      hm2_fun (MeasurableSet.singleton w)
    exact hm1.inter hm2

private lemma stoppedPrefix_eq_of_prefix {K : ℕ} (alg : IdentityBasedAlg K) {t : ℕ}
    {y₁ y₂ : ℕ → Fin K × Bool} (hpre : (fun s : Fin t ↦ y₁ s.1) = fun s : Fin t ↦ y₂ s.1)
    (hstop : alg.stop y₁ = (t : WithTop ℕ)) :
    alg.stop y₂ = (t : WithTop ℕ) ∧ alg.est y₁ = alg.est y₂ := by
  have hstop_meas : MeasurableSet[ProbabilityTheory.prefixFiltration
      (fun k (y : ℕ → Fin K × Bool) ↦ y k) measurable_pi_apply t]
      {y | alg.stop y = (t : WithTop ℕ)} := by
    rw [← idFiltration_def]
    exact alg.isStoppingTime.measurableSet_eq t
  have hstop₂ : alg.stop y₂ = (t : WithTop ℕ) :=
    (eq_mem_iff_of_measurableSet_prefixFiltration hstop_meas hpre).mp hstop
  have hest_meas : MeasurableSet[ProbabilityTheory.prefixFiltration
      (fun k (y : ℕ → Fin K × Bool) ↦ y k) measurable_pi_apply t]
      ({y | alg.est y = alg.est y₁} ∩ {y | alg.stop y = (t : WithTop ℕ)}) := by
    rw [← idFiltration_def]
    exact (alg.isStoppingTime.measurableSet_inter_eq_iff _ t).mp
      ((alg.est_measurable (MeasurableSet.singleton (alg.est y₁))).inter
        (alg.isStoppingTime.measurableSet_eq' t))
  have hmem₁ : y₁ ∈ {y | alg.est y = alg.est y₁} ∩ {y | alg.stop y = (t : WithTop ℕ)} :=
    ⟨rfl, hstop⟩
  have hmem₂ := (eq_mem_iff_of_measurableSet_prefixFiltration hest_meas hpre).mp hmem₁
  exact ⟨hstop₂, hmem₂.1.symm⟩

private lemma map_stoppedPrefix_singleton_of_exists {K : ℕ} (alg : IdentityBasedAlg K)
    (sizes : Fin K → ℕ) (hs : ∃ j : Fin K, 0 < sizes j)
    {t : ℕ} {w : Fin t → Fin K × Bool}
    (hex : ∃ y : ℕ → Fin K × Bool, stoppedPrefixMap alg y = some ⟨t, w⟩) :
    ((identityBasedMeasure sizes).map (stoppedPrefixMap alg)) {some ⟨t, w⟩} =
      ENNReal.ofReal (idLikelihood sizes w) := by
  have hmeas := measurable_stoppedPrefixMap alg
  rw [Measure.map_apply hmeas (MeasurableSet.singleton _)]
  obtain ⟨y₀, hy₀⟩ := hex
  have hstop₀ : alg.stop y₀ = (t : WithTop ℕ) := by
    dsimp only [stoppedPrefixMap] at hy₀
    cases h : alg.stop y₀ with
    | top => simp [h] at hy₀
    | coe s =>
      rw [h] at hy₀
      have hs_eq : s = t := congrArg Sigma.fst (Option.some.inj hy₀)
      simp [hs_eq]
  have hpre₀ : (fun s : Fin t ↦ y₀ s.1) = w := by
    dsimp only [stoppedPrefixMap] at hy₀
    rw [hstop₀] at hy₀
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj hy₀)).2
  have hset : stoppedPrefixMap alg ⁻¹' {some ⟨t, w⟩} =
      {y : ℕ → Fin K × Bool | (fun s : Fin t ↦ y s.1) = w} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hy
      dsimp only [stoppedPrefixMap] at hy
      cases h : alg.stop y with
      | top => simp [h] at hy
      | coe s =>
        rw [h] at hy
        obtain ⟨rfl, hw⟩ := Sigma.mk.inj (Option.some.inj hy)
        exact eq_of_heq hw
    · intro hw
      have hstop_y : alg.stop y = (t : WithTop ℕ) :=
        (stoppedPrefix_eq_of_prefix alg (hpre₀.trans hw.symm) hstop₀).1
      simp [stoppedPrefixMap, hstop_y, hw]
  rw [hset, identityBasedMeasure_prefix_singleton sizes hs t w]

private lemma map_stoppedPrefix_singleton_of_not_exists {K : ℕ} (alg : IdentityBasedAlg K)
    (sizes : Fin K → ℕ) {t : ℕ} {w : Fin t → Fin K × Bool}
    (hno : ¬ ∃ y : ℕ → Fin K × Bool, stoppedPrefixMap alg y = some ⟨t, w⟩) :
    ((identityBasedMeasure sizes).map (stoppedPrefixMap alg)) {some ⟨t, w⟩} = 0 := by
  rw [Measure.map_apply (measurable_stoppedPrefixMap alg) (MeasurableSet.singleton _)]
  have hpre_empty : stoppedPrefixMap alg ⁻¹' {some ⟨t, w⟩} = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hy
    exact hno ⟨y, hy⟩
  rw [hpre_empty, measure_empty]

private lemma exists_preimage_of_map_singleton_ne_zero {K : ℕ} (alg : IdentityBasedAlg K)
    (sizes : Fin K → ℕ) {t : ℕ} {w : Fin t → Fin K × Bool}
    (hne : ((identityBasedMeasure sizes).map (stoppedPrefixMap alg)) {some ⟨t, w⟩} ≠ 0) :
    ∃ y : ℕ → Fin K × Bool, stoppedPrefixMap alg y = some ⟨t, w⟩ := by
  by_contra hno
  exact hne (map_stoppedPrefix_singleton_of_not_exists alg sizes hno)

/-- **Identity-based sample-complexity lower bound (`ℝ` form, Lemma `lemma:lb_identitybased`).**
For any ordered partition `d` with `2 ≤ K`, `δ ∈ (0, 1)`, and `δ`-PC identity-based algorithm
`alg` with finite expected stopping time,
`Real.log (1 / (2.4 * δ)) / Real.log (((N - d₁ + d₀ + 1 : ℕ) : ℝ) / N) ≤ E_d[τ_δ]`. -/
theorem lb_identitybased {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (alg : IdentityBasedAlg K)
    (halg : IsDeltaPCIdentityBased K alg δ)
    (hτ : ∫⁻ y, ENat.toENNReal (alg.stop y) ∂identityBasedMeasure d.sizes ≠ ⊤) :
    Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ)) ≤
      (∫⁻ y, ENat.toENNReal (alg.stop y) ∂identityBasedMeasure d.sizes).toReal := by
  classical
  have : NeZero K := ⟨by omega⟩
  have hrate_pos := altId_rate_pos hK hd
  by_cases hbig : 5 / 12 ≤ δ
  · have hle_one : 1 / (2.4 * δ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) hle_one)
      hrate_pos.le).trans ENNReal.toReal_nonneg
  · push Not at hbig
    have hδ12 : δ < 1 / 2 := by linarith
    let d' := altIdPartition hK d hd
    let P₀ : Measure (ℕ → Fin K × Bool) := identityBasedMeasure d.sizes
    let P₁ : Measure (ℕ → Fin K × Bool) := identityBasedMeasure d'.sizes
    have hd_pos : ∃ j : Fin K, 0 < d.sizes j := ⟨⟨0, by omega⟩, d.pos _⟩
    have hd'_pos : ∃ j : Fin K, 0 < d'.sizes j := ⟨⟨0, by omega⟩, d'.pos _⟩
    have hP₀_prob : IsProbabilityMeasure P₀ :=
      isProbabilityMeasure_identityBasedMeasure d.sizes hd_pos
    have hP₁_prob : IsProbabilityMeasure P₁ :=
      isProbabilityMeasure_identityBasedMeasure d'.sizes hd'_pos
    let ν₀ := P₀.map (stoppedPrefixMap alg)
    let ν₁ := P₁.map (stoppedPrefixMap alg)
    have hmeas_Φ : Measurable (stoppedPrefixMap alg) := measurable_stoppedPrefixMap alg
    have hν₀_prob : IsProbabilityMeasure ν₀ :=
      (Measure.isProbabilityMeasure_map_iff hmeas_Φ.aemeasurable).mpr hP₀_prob
    have hν₁_prob : IsProbabilityMeasure ν₁ :=
      (Measure.isProbabilityMeasure_map_iff hmeas_Φ.aemeasurable).mpr hP₁_prob
    have hP0_top : P₀ {y | alg.stop y = ⊤} = 0 := by
      simpa only [not_ne_iff] using
        ae_iff.mp (alg.isStoppingTime.ae_ne_top_of_lintegral_toENNReal_ne_top hτ)
    have hν₀_none : ν₀ {none} = 0 := by
      rw [Measure.map_apply hmeas_Φ (MeasurableSet.singleton none)]
      have hpre : stoppedPrefixMap alg ⁻¹' {none} = {y | alg.stop y = ⊤} := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          stoppedPrefixMap]
        cases h : alg.stop y <;> simp
      rwa [hpre]
    have hN_pos : 0 < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
    have hN'_eq : (d'.totalSize : ℝ) =
        ((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) := by
      rw [altIdPartition_totalSize hK d hd]
    have hratio_eq : (((∑ i : Fin K, d'.sizes i : ℕ) : ℝ) / ((∑ i : Fin K, d.sizes i : ℕ) : ℝ)) =
        ((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ) := by
      rw [← CommunityPartition.totalSize_def d', ← CommunityPartition.totalSize_def d, hN'_eq]
    have hac : ν₀ ≪ ν₁ := by
      refine ac_of_singleton_zero_imp fun x hx ↦ ?_
      rcases x with _ | ⟨t, w⟩
      · exact hν₀_none
      · by_cases hex : ∃ y : ℕ → Fin K × Bool, stoppedPrefixMap alg y = some ⟨t, w⟩
        · rw [show ν₁ {some ⟨t, w⟩} = ENNReal.ofReal (idLikelihood d'.sizes w) from
            map_stoppedPrefix_singleton_of_exists alg d'.sizes hd'_pos hex] at hx
          have hlik' : idLikelihood d'.sizes w = 0 :=
            le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (idLikelihood_nonneg _ _)
          have hlik_le := idLikelihood_ratio_le (altIdPartition_le hK d hd) w
          rw [hlik', mul_zero] at hlik_le
          have hlik0 : idLikelihood d.sizes w = 0 :=
            le_antisymm hlik_le (idLikelihood_nonneg _ _)
          rw [show ν₀ {some ⟨t, w⟩} = ENNReal.ofReal (idLikelihood d.sizes w) from
            map_stoppedPrefix_singleton_of_exists alg d.sizes hd_pos hex, hlik0,
            ENNReal.ofReal_zero]
        · exact map_stoppedPrefix_singleton_of_not_exists alg d.sizes hex
    let c : ℝ := Real.log
      (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
        (d.totalSize : ℝ))
    have hc_pos : 0 < c := hrate_pos
    have hllr_bound : ∀ {x : Option (Σ t : ℕ, Fin t → Fin K × Bool)},
        ν₀ {x} ≠ 0 → ν₁ {x} ≠ 0 ∧ llr ν₀ ν₁ x ≤ stoppedPrefixLen x * c := by
      intro x hx0
      rcases x with _ | ⟨t, w⟩
      · exact absurd hν₀_none hx0
      · have hx1 : ν₁ {some ⟨t, w⟩} ≠ 0 :=
          fun h0 ↦ hx0 (hac (measure_mono_null Set.Subset.rfl h0))
        have hex : ∃ y : ℕ → Fin K × Bool, stoppedPrefixMap alg y = some ⟨t, w⟩ :=
          exists_preimage_of_map_singleton_ne_zero alg d.sizes hx0
        refine ⟨hx1, ?_⟩
        rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton ν₀ ν₁ _ hx1
          (measure_ne_top ν₁ _)]
        have hν₀_val : ν₀.real {some ⟨t, w⟩} = idLikelihood d.sizes w := by
          rw [measureReal_def,
            show ν₀ {some ⟨t, w⟩} = ENNReal.ofReal (idLikelihood d.sizes w) from
              map_stoppedPrefix_singleton_of_exists alg d.sizes hd_pos hex,
            ENNReal.toReal_ofReal (idLikelihood_nonneg _ _)]
        have hν₁_val : ν₁.real {some ⟨t, w⟩} = idLikelihood d'.sizes w := by
          rw [measureReal_def,
            show ν₁ {some ⟨t, w⟩} = ENNReal.ofReal (idLikelihood d'.sizes w) from
              map_stoppedPrefix_singleton_of_exists alg d'.sizes hd'_pos hex,
            ENNReal.toReal_ofReal (idLikelihood_nonneg _ _)]
        rw [hν₀_val, hν₁_val]
        have hlik0_pos : 0 < idLikelihood d.sizes w := by
          refine lt_of_le_of_ne (idLikelihood_nonneg _ _) (fun heq ↦ hx0 ?_)
          rw [show ν₀ {some ⟨t, w⟩} = ENNReal.ofReal (idLikelihood d.sizes w) from
            map_stoppedPrefix_singleton_of_exists alg d.sizes hd_pos hex, ← heq,
            ENNReal.ofReal_zero]
        have hlik1_pos : 0 < idLikelihood d'.sizes w := by
          refine lt_of_le_of_ne (idLikelihood_nonneg _ _) (fun heq ↦ hx1 ?_)
          rw [show ν₁ {some ⟨t, w⟩} = ENNReal.ofReal (idLikelihood d'.sizes w) from
            map_stoppedPrefix_singleton_of_exists alg d'.sizes hd'_pos hex, ← heq,
            ENNReal.ofReal_zero]
        have hratio_le : idLikelihood d.sizes w / idLikelihood d'.sizes w ≤
            (((∑ i : Fin K, d'.sizes i : ℕ) : ℝ) / ((∑ i : Fin K, d.sizes i : ℕ) : ℝ)) ^ t :=
          (div_le_iff₀ hlik1_pos).mpr (idLikelihood_ratio_le (altIdPartition_le hK d hd) w)
        rw [hratio_eq] at hratio_le
        calc Real.log (idLikelihood d.sizes w / idLikelihood d'.sizes w)
            ≤ Real.log ((((d.totalSize - d.sizes ⟨1, by omega⟩ +
                d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) / (d.totalSize : ℝ)) ^ t) :=
              Real.log_le_log (div_pos hlik0_pos hlik1_pos) hratio_le
          _ = stoppedPrefixLen (some ⟨t, w⟩) * c := by
              rw [Real.log_pow]; rfl
    have hlen_lint : ∫⁻ x, ENNReal.ofReal (stoppedPrefixLen x) ∂ν₀ =
        ∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀ := by
      have hmeas_len : Measurable (stoppedPrefixLen (K := K)) := measurable_from_top
      calc ∫⁻ x, ENNReal.ofReal (stoppedPrefixLen x) ∂ν₀
          = ∫⁻ y, ENNReal.ofReal (stoppedPrefixLen (stoppedPrefixMap alg y)) ∂P₀ :=
            lintegral_map (ENNReal.measurable_ofReal.comp hmeas_len) hmeas_Φ
        _ = ∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀ := by
            refine lintegral_congr_ae ?_
            filter_upwards [alg.isStoppingTime.ae_ne_top_of_lintegral_toENNReal_ne_top hτ]
              with y hy
            cases hstop : alg.stop y with
            | top => exact absurd hstop hy
            | coe t =>
              simp only [stoppedPrefixMap, hstop, stoppedPrefixLen, ENNReal.ofReal_natCast]
              exact (ENat.toENNReal_coe t).symm
    have hlen_nn : ∀ x : Option (Σ t : ℕ, Fin t → Fin K × Bool), 0 ≤ stoppedPrefixLen x := by
      rintro (_ | ⟨t, _⟩) <;> simp [stoppedPrefixLen]
    have hlen_int : Integrable (stoppedPrefixLen (K := K)) ν₀ := by
      rw [← lintegral_ofReal_ne_top_iff_integrable
        (measurable_from_top.aestronglyMeasurable) (ae_of_all _ hlen_nn), hlen_lint]
      exact hτ
    have hlen_bochner : ∫ x, stoppedPrefixLen x ∂ν₀ =
        (∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hlen_nn)
        measurable_from_top.aestronglyMeasurable, hlen_lint]
    have hkl_ne_top : klDiv ν₀ ν₁ ≠ ⊤ := by
      rw [klDiv_eq_lintegral_klFun_of_ac hac]
      have hbound_ae : ∀ᵐ x ∂ν₁,
          ENNReal.ofReal (klFun (ν₀.rnDeriv ν₁ x).toReal) ≤
            ν₀.rnDeriv ν₁ x * ENNReal.ofReal (stoppedPrefixLen x * c) + 1 := by
        filter_upwards [ae_measure_singleton_ne_zero ν₁] with x hx1
        have hrn_eq : ν₀.rnDeriv ν₁ x = ν₀ {x} / ν₁ {x} :=
          Measure.rnDeriv_eq_measure_singleton_div hx1 (measure_ne_top ν₁ _)
        by_cases hx0 : ν₀ {x} = 0
        · simp [hrn_eq, hx0, klFun_zero]
        · have hbound_x := (hllr_bound hx0).2
          rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton ν₀ ν₁ x hx1
            (measure_ne_top ν₁ _)] at hbound_x
          set r : ℝ := (ν₀.rnDeriv ν₁ x).toReal
          have hr_eq : r = ν₀.real {x} / ν₁.real {x} := by
            simp only [r, hrn_eq, ENNReal.toReal_div, measureReal_def]
          have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
          have hkl_le : klFun r ≤ r * (stoppedPrefixLen x * c) + 1 := by
            rw [klFun_apply, hr_eq]
            have hmul : r * Real.log (ν₀.real {x} / ν₁.real {x}) ≤ r * (stoppedPrefixLen x * c) :=
              mul_le_mul_of_nonneg_left hbound_x (hr_eq ▸ hr_nn)
            rw [hr_eq] at hmul
            linarith [show 0 ≤ ν₀.real {x} / ν₁.real {x} from hr_eq ▸ hr_nn]
          have hofReal_r : ENNReal.ofReal r = ν₀.rnDeriv ν₁ x := by
            refine ENNReal.ofReal_toReal ?_
            rw [hrn_eq]
            exact ENNReal.div_ne_top (measure_ne_top ν₀ _) hx1
          calc ENNReal.ofReal (klFun r)
              ≤ ENNReal.ofReal (r * (stoppedPrefixLen x * c) + 1) :=
                ENNReal.ofReal_le_ofReal hkl_le
            _ = ENNReal.ofReal r * ENNReal.ofReal (stoppedPrefixLen x * c) + 1 := by
                rw [ENNReal.ofReal_add (mul_nonneg hr_nn (mul_nonneg (hlen_nn x) hc_pos.le))
                  zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_mul hr_nn]
            _ = ν₀.rnDeriv ν₁ x * ENNReal.ofReal (stoppedPrefixLen x * c) + 1 := by
                rw [hofReal_r]
      have hlint_le : ∫⁻ x, ENNReal.ofReal (klFun (ν₀.rnDeriv ν₁ x).toReal) ∂ν₁ ≤
          ENNReal.ofReal c * (∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀) + 1 := by
        calc ∫⁻ x, ENNReal.ofReal (klFun (ν₀.rnDeriv ν₁ x).toReal) ∂ν₁
            ≤ ∫⁻ x, (ν₀.rnDeriv ν₁ x * ENNReal.ofReal (stoppedPrefixLen x * c) + 1) ∂ν₁ :=
              lintegral_mono_ae hbound_ae
          _ = (∫⁻ x, ν₀.rnDeriv ν₁ x * ENNReal.ofReal (stoppedPrefixLen x * c) ∂ν₁) +
                ∫⁻ _ : Option (Σ t : ℕ, Fin t → Fin K × Bool), 1 ∂ν₁ :=
              lintegral_add_right _ measurable_const
          _ = (∫⁻ x, ENNReal.ofReal (stoppedPrefixLen x * c) ∂ν₀) + 1 := by
              rw [lintegral_rnDeriv_mul hac measurable_from_top.aemeasurable, lintegral_const,
                measure_univ, one_mul]
          _ = ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (stoppedPrefixLen x) ∂ν₀) + 1 := by
              simp_rw [mul_comm (stoppedPrefixLen _) c, ENNReal.ofReal_mul hc_pos.le]
              rw [lintegral_const_mul _ measurable_from_top]
          _ = ENNReal.ofReal c * (∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀) + 1 := by
              rw [hlen_lint]
      refine ne_top_of_le_ne_top ?_ hlint_le
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hτ, ENNReal.one_ne_top⟩
    have hllr_int : Integrable (llr ν₀ ν₁) ν₀ := (klDiv_ne_top_iff.mp hkl_ne_top).2
    have hkl_le_exp : (klDiv ν₀ ν₁).toReal ≤
        (∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀).toReal * c := by
      rw [toReal_klDiv_of_measure_eq hac (by simp)]
      have hmono_ae : ∀ᵐ x ∂ν₀, llr ν₀ ν₁ x ≤ stoppedPrefixLen x * c := by
        filter_upwards [ae_measure_singleton_ne_zero ν₀] with x hx0
        exact (hllr_bound hx0).2
      calc ∫ x, llr ν₀ ν₁ x ∂ν₀
          ≤ ∫ x, stoppedPrefixLen x * c ∂ν₀ :=
            integral_mono_ae hllr_int (hlen_int.mul_const c) hmono_ae
        _ = (∫ x, stoppedPrefixLen x ∂ν₀) * c := integral_mul_const c _
        _ = (∫⁻ y, ENat.toENNReal (alg.stop y) ∂P₀).toReal * c := by rw [hlen_bochner]
    let E : Set (ℕ → Fin K × Bool) := {y | alg.stop y ≠ ⊤ ∧ alg.est y = ⟨0, by omega⟩}
    let E_α : Set (Option (Σ t : ℕ, Fin t → Fin K × Bool)) := stoppedPrefixMap alg '' E
    have hpre_E : stoppedPrefixMap alg ⁻¹' E_α = E := by
      ext y
      constructor
      · rintro ⟨y', hy', hyy'⟩
        have hy'_fin : alg.stop y' ≠ ⊤ := hy'.1
        lift alg.stop y' to ℕ using hy'_fin with t ht
        dsimp only [stoppedPrefixMap] at hyy'
        rw [← ht] at hyy'
        cases hy_stop : alg.stop y with
        | top => simp [hy_stop] at hyy'
        | coe s =>
          rw [hy_stop] at hyy'
          obtain ⟨rfl, hw⟩ := Sigma.mk.inj (Option.some.inj hyy')
          have hest : alg.est y' = alg.est y :=
            (stoppedPrefix_eq_of_prefix alg (eq_of_heq hw) ht.symm).2
          exact ⟨by simp [hy_stop], hest.symm.trans hy'.2⟩
      · intro hy
        exact ⟨y, hy, rfl⟩
    have hν₀_E : 1 - δ ≤ ν₀.real E_α := by
      rw [map_measureReal_apply hmeas_Φ MeasurableSet.of_discrete, hpre_E]
      have herr := halg d
      rw [hd.mode_eq] at herr
      have hsub : {y : ℕ → Fin K × Bool | alg.stop y ≠ ⊤} ⊆
          E ∪ {y | alg.stop y ≠ ⊤ ∧ alg.est y ≠ 0} := by
        intro y hy
        by_cases he : alg.est y = 0
        · exact Or.inl ⟨hy, he⟩
        · exact Or.inr ⟨hy, he⟩
      have hfin_real : P₀.real {y | alg.stop y ≠ ⊤} = 1 := by
        have huniv : P₀ {y | alg.stop y ≠ ⊤} = 1 := by
          have hcov : Set.univ ⊆ {y | alg.stop y ≠ ⊤} ∪ {y | alg.stop y = ⊤} := fun y _ ↦
            by by_cases ht : alg.stop y = ⊤ <;> [exact Or.inr ht; exact Or.inl ht]
          have hle : 1 ≤ P₀ {y | alg.stop y ≠ ⊤} := by
            calc (1 : ℝ≥0∞) = P₀ Set.univ := measure_univ.symm
              _ ≤ P₀ ({y | alg.stop y ≠ ⊤} ∪ {y | alg.stop y = ⊤}) := measure_mono hcov
              _ ≤ P₀ {y | alg.stop y ≠ ⊤} + P₀ {y | alg.stop y = ⊤} := measure_union_le _ _
              _ = P₀ {y | alg.stop y ≠ ⊤} := by rw [hP0_top, add_zero]
          exact le_antisymm prob_le_one hle
        rw [measureReal_def, huniv, ENNReal.toReal_one]
      have hle_sum : P₀.real {y | alg.stop y ≠ ⊤} ≤
          P₀.real E + P₀.real {y | alg.stop y ≠ ⊤ ∧ alg.est y ≠ 0} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith
    have hν₁_E_le : ν₁.real E_α ≤ δ := by
      rw [map_measureReal_apply hmeas_Φ MeasurableSet.of_discrete, hpre_E]
      have herr := halg d'
      have hmode : d'.mode = ⟨1, by omega⟩ := rfl
      have hne01 : (⟨0, by omega⟩ : Fin K) ≠ d'.mode := by
        rw [hmode]; simp [Fin.ext_iff]
      have hsub : E ⊆ {y | alg.stop y ≠ ⊤ ∧ alg.est y ≠ d'.mode} := fun y hy ↦
        ⟨hy.1, by rw [hy.2]; exact hne01⟩
      exact (measureReal_mono hsub).trans herr
    have hν₁_E_pos : 0 < ν₁.real E_α := by
      by_contra! hle0
      have hr0 : ν₁.real E_α = 0 := le_antisymm hle0 measureReal_nonneg
      have hm0 : ν₁ E_α = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hr0).resolve_right (measure_ne_top ν₁ _)
      have hν₀_0 : ν₀ E_α = 0 := hac hm0
      have hν₀_r0 : ν₀.real E_α = 0 := by simp [measureReal_def, hν₀_0]
      linarith
    have hq_mem : ν₁.real E_α ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hν₁_E_pos, hν₁_E_le.trans_lt hδ12 |>.trans (by norm_num)⟩
    have hdpi := InformationTheory.binaryKLDiv_measureReal_le_toReal_klDiv (μ := ν₀) (ν := ν₁)
      MeasurableSet.of_discrete hq_mem hkl_ne_top
    have hkl_low := (binaryKLDiv_ge_log_one_div_24 hδ).trans
      (binaryKLDiv_ge_of_le_ge hδ.1 hδ12 hν₀_E measureReal_le_one hν₁_E_pos hν₁_E_le)
    have hmain := (hkl_low.trans hdpi).trans hkl_le_exp
    exact (div_le_iff₀ hc_pos).mpr hmain

/-- **Identity-based sample-complexity lower bound (`ℝ≥0∞` form, Lemma `lemma:lb_identitybased`).**
Without assuming finite expectation,
`ENNReal.ofReal (Real.log (1 / (2.4 * δ)) / Real.log (((N - d₁ + d₀ + 1 : ℕ) : ℝ) / N))`
is bounded above by `∫⁻ y, ENat.toENNReal (alg.stop y) ∂identityBasedMeasure d.sizes`. -/
theorem lb_identitybased_ennreal {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (alg : IdentityBasedAlg K)
    (halg : IsDeltaPCIdentityBased K alg δ) :
    ENNReal.ofReal (Real.log (1 / (2.4 * δ)) /
        Real.log (((d.totalSize - d.sizes ⟨1, by omega⟩ + d.sizes ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (d.totalSize : ℝ))) ≤
      ∫⁻ y, ENat.toENNReal (alg.stop y) ∂identityBasedMeasure d.sizes := by
  by_cases hτ : ∫⁻ y, ENat.toENNReal (alg.stop y) ∂identityBasedMeasure d.sizes = ⊤
  · rw [hτ]; exact le_top
  · exact (ENNReal.ofReal_le_iff_le_toReal hτ).mpr (lb_identitybased hK hd hδ alg halg hτ)

end IdentityBasedLowerBound

end Papers.arxiv_2309_12687
