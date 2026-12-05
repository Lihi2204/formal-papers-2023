module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.Extensions
public import Papers.arxiv_2305_04852.Validity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Unknown-Variance Gaussian Inference for Isotonic Subgroup Selection

This module formalizes Section 4.2.1 and the corresponding proof in Appendix A.4 of Müller, Reeve,
Cannings, and Samworth (`arXiv:2305.04852v1`), proved under standard Lean axioms, together with a
finite-product Ville maximal inequality shared with `BoundedInference`.

## Main declarations

* `Papers.«arxiv-2305.04852».classNormal`, `Papers.«arxiv-2305.04852».classNormalUpp`:
  monotone and upper-superlevel Gaussian noise classes with conditional `N(η(X), σ^2)` responses.
* `Papers.«arxiv-2305.04852».sigmaHat0Sq`, `Papers.«arxiv-2305.04852».meanResp1`,
  `Papers.«arxiv-2305.04852».sigmaHat1Sq`, `Papers.«arxiv-2305.04852».pBarTerm`,
  `Papers.«arxiv-2305.04852».pBar`:
  sequential constrained/unconstrained variance estimators and universal-inference local `p`-value
  `\bar{p}_\tau`.
* `Papers.«arxiv-2305.04852».condSampleMeasure_pBar_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pBar_le_le_of_mem_classNormalUpp`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pBar_le_le_of_mem_classNormal`:
  conditional super-uniformity of `pBar` across all `τ ∈ ℝ` without knowledge of `σ > 0`.
* `Papers.«arxiv-2305.04852».issBarSelectionSet`,
  `Papers.«arxiv-2305.04852».issBarSelectionSet_mem_typeIControlSets_iUnion_classNormalUpp`,
  `Papers.«arxiv-2305.04852».issBarSelectionSet_mem_typeIControlSets_iUnion_classNormal`:
  adaptive unknown-variance ISS selection set and uniform Type I error control over
  `⋃ σ > 0, classNormalUpp d τ σ` and `⋃ σ > 0, classNormal d σ`.

## Source correspondence

* Section 4.2.1 & Appendix A.4 (`ISS.tex` lines 783–801, 1931–2025): `classNormal`,
  `classNormalUpp`, `\label{def:pValue_normal}` (`sigmaHat0Sq`, `meanResp1`, `sigmaHat1Sq`,
  `pBarTerm`, `pBar`), `\label{lemma:validLocalPValNormality}` (`condSampleMeasure_pBar_le_le`,
  `condSampleMeasure_pBar_le_le_of_mem_classNormal`), and `issBarSelectionSet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-! ### Section 1: Finite-Product Ville Helper & Ordered-List Measurability -/

private lemma measurableSet_iff_const_gauss {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    (Q : Prop) (hP : MeasurableSet {ω : Ω | P ω}) : MeasurableSet {ω : Ω | P ω ↔ Q} := by
  by_cases hQ : Q
  · simpa only [hQ, iff_true] using hP
  · have h : {ω : Ω | P ω ↔ Q} = ({ω : Ω | P ω})ᶜ := by ext ω; simp [hQ]
    exact h ▸ hP.compl

private lemma measurableSet_orderedLowerIndex_eq_gauss {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {fX : Ω → Fin n → (Fin d → ℝ)}
    (hfx : Measurable fx) (hfX : Measurable fX) (L : List (Fin n)) :
    MeasurableSet {ω : Ω | orderedLowerIndex (fx ω) (fX ω) = L} := by
  have hpi_le : ∀ i : Fin n, MeasurableSet {ω : Ω | fX ω i ≤ fx ω} := fun i ↦ by
    have hp : {ω : Ω | fX ω i ≤ fx ω} = ⋂ j : Fin d, {ω : Ω | fX ω i j ≤ fx ω j} := by
      ext ω; simp [Pi.le_def]
    rw [hp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hfX))
      ((measurable_pi_apply j).comp hfx)
  have hnn_meas : ∀ a b : Fin n, MeasurableSet {ω : Ω | nnDistOrder (fx ω) (fX ω) a b} :=
    fun a b ↦ by
      have hna : Measurable fun ω : Ω ↦ ‖fX ω a - fx ω‖ :=
        continuous_norm.measurable.comp (((measurable_pi_apply a).comp hfX).sub hfx)
      have hnb : Measurable fun ω : Ω ↦ ‖fX ω b - fx ω‖ :=
        continuous_norm.measurable.comp (((measurable_pi_apply b).comp hfX).sub hfx)
      have hnn : {ω : Ω | nnDistOrder (fx ω) (fX ω) a b} =
          {ω : Ω | ‖fX ω a - fx ω‖ < ‖fX ω b - fx ω‖} ∪
          ({ω : Ω | ‖fX ω a - fx ω‖ = ‖fX ω b - fx ω‖} ∩ {ω : Ω | a ≤ b}) := by
        ext ω; simp [nnDistOrder_def]
      rw [hnn]
      exact (measurableSet_lt hna hnb).union
        ((measurableSet_eq_fun hna hnb).inter (MeasurableSet.const (a ≤ b)))
  have hord_iff : ∀ ω : Ω, orderedLowerIndex (fx ω) (fX ω) = L ↔
      L.Nodup ∧ (∀ i : Fin n, i ∈ L ↔ fX ω i ≤ fx ω) ∧
        List.Pairwise (nnDistOrder (fx ω) (fX ω)) L := fun ω ↦ by
    refine ⟨?_, fun ⟨hnodup, hmem, hpair⟩ ↦ ?_⟩
    · rintro rfl
      exact ⟨nodup_orderedLowerIndex _ _, fun _ ↦ mem_orderedLowerIndex,
        pairwise_nnDistOrder_orderedLowerIndex _ _⟩
    · have htoFin : L.toFinset = lowerIndices (fx ω) (fX ω) := by ext i; simp [hmem i]
      rw [orderedLowerIndex_def, ← htoFin]
      exact (List.toFinset_sort _ hnodup).mpr hpair
  have h_eq : {ω : Ω | orderedLowerIndex (fx ω) (fX ω) = L} =
      ({ω : Ω | L.Nodup} ∩ ⋂ i : Fin n, {ω : Ω | (fX ω i ≤ fx ω) ↔ i ∈ L}) ∩
      {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) L} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hord_iff ω, and_assoc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i ↦ (h2 i).symm, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i ↦ (h2 i).symm, h3⟩⟩
  rw [h_eq]
  refine ((MeasurableSet.const L.Nodup).inter (MeasurableSet.iInter fun i ↦
    measurableSet_iff_const_gauss (i ∈ L) (hpi_le i))).inter ?_
  suffices ∀ M : List (Fin n),
      MeasurableSet {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) M} from this L
  intro M; induction M with
  | nil => simp
  | cons a tl ih =>
    have hcons : {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) (a :: tl)} =
        (⋂ b ∈ tl.toFinset, {ω : Ω | nnDistOrder (fx ω) (fX ω) a b}) ∩
        {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) tl} := by
      ext ω; simp [List.pairwise_cons]
    rw [hcons]
    exact (MeasurableSet.biInter tl.toFinset.countable_toSet fun b _ ↦ hnn_meas a b).inter ih

/-- Borel measurability criterion for statistics factoring through `orderedLowerIndex`. -/
lemma measurable_via_orderedLowerIndex_ext {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {f𝒟 : Ω → Sample d n}
    (hfx : Measurable fx) (hf𝒟 : Measurable f𝒟)
    (F : (Fin d → ℝ) → Sample d n → ℝ)
    (pieceVal : List (Fin n) → Sample d n → ℝ)
    (hpiece_meas : ∀ L : List (Fin n), L.Nodup → Measurable (fun ω : Ω ↦ pieceVal L (f𝒟 ω)))
    (hpiece_eq : ∀ ω : Ω,
      F (fx ω) (f𝒟 ω) = pieceVal (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω)) :
    Measurable (fun ω : Ω ↦ F (fx ω) (f𝒟 ω)) := by
  classical
  let validLists : Finset (List (Fin n)) :=
    ((Finset.univ : Finset (Finset (Fin n))).biUnion
      fun s ↦ s.toList.permutations.toFinset).filter List.Nodup
  have hmem_valid : ∀ ω : Ω,
      orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω)) ∈ validLists := fun ω ↦ by
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨lowerIndices (fx ω) (sampleCovariates (f𝒟 ω)), Finset.mem_univ _, by
      rw [List.mem_toFinset, List.mem_permutations, orderedLowerIndex_def]
      exact Finset.sort_perm_toList _ _⟩, nodup_orderedLowerIndex _ _⟩
  have heq : (fun ω : Ω ↦ F (fx ω) (f𝒟 ω)) =
      fun ω : Ω ↦ ∑ L ∈ validLists,
        ({ω' : Ω | orderedLowerIndex (fx ω') (sampleCovariates (f𝒟 ω')) = L}).indicator
          (fun ω' ↦ pieceVal L (f𝒟 ω')) ω := by
    ext ω
    rw [Finset.sum_eq_single (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω)))]
    · rw [Set.indicator_of_mem (by simp), hpiece_eq ω]
    · intro _ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro habs; exact absurd (hmem_valid ω) habs
  rw [heq]
  exact Finset.measurable_fun_sum validLists fun L hL ↦
    (hpiece_meas L (Finset.mem_filter.mp hL).2).indicator
      (measurableSet_orderedLowerIndex_eq_gauss hfx (measurable_sampleCovariates.comp hf𝒟) L)

lemma measurable_finset_inf'_ext {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ℕ) (hs : s.Nonempty) (g : ℕ → Ω → ℝ) (hg : ∀ k ∈ s, Measurable (g k)) :
    Measurable (fun ω : Ω ↦ s.inf' hs (fun k ↦ g k ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t _ hne' ih =>
    simp_rw [Finset.inf'_cons hne']
    exact (hg a (Finset.mem_cons_self a t)).inf
      (ih fun k hk ↦ hg k (Finset.mem_cons_of_mem hk))

/-- Pushforward of a finite product probability measure along an injective coordinate map. -/
lemma map_pi_emb_eq_pi_ext {n K : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {emb : Fin K → Fin n} (hemb : Function.Injective emb) :
    (Measure.pi μ).map (fun (y : Fin n → ℝ) (j : Fin K) ↦ y (emb j)) =
      Measure.pi (fun j : Fin K ↦ μ (emb j)) := by
  classical
  have hproj_meas : Measurable (fun (y : Fin n → ℝ) (j : Fin K) ↦ y (emb j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (emb j)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (y : Fin n → ℝ) (j : Fin K) ↦ y (emb j)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i : Fin n ↦
        if h : ∃ j : Fin K, emb j = i then s h.choose else Set.univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hy i
      split_ifs with hex
      · have hj := hex.choose_spec
        simpa [hj] using hy hex.choose
      · exact Set.mem_univ _
    · intro hy j
      have hex : ∃ j' : Fin K, emb j' = emb j := ⟨j, rfl⟩
      have hi := hy (emb j)
      have hjeq : hex.choose = j := hemb hex.choose_spec
      simpa only [hex, ↓reduceDIte, hjeq] using hi
  rw [hpre, Measure.pi_pi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ ∃ j : Fin K, emb j = i)
    (fun i : Fin n ↦ μ i (if h : ∃ j : Fin K, emb j = i then s h.choose else Set.univ))
  have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬∃ j : Fin K, emb j = i),
      μ i (if h : ∃ j : Fin K, emb j = i then s h.choose else Set.univ) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hnot := (Finset.mem_filter.mp hi).2
      simp only [hnot, ↓reduceDIte, measure_univ]
  rw [← hsplit, hrest, mul_one]
  have himg : Finset.univ.filter (fun i : Fin n ↦ ∃ j : Fin K, emb j = i) =
      (Finset.univ : Finset (Fin K)).image emb := by
    ext i; simp
  rw [himg, Finset.prod_image fun a _ b _ hab ↦ hemb hab]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hex : ∃ j' : Fin K, emb j' = emb j := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte, hemb hex.choose_spec]

/-- Finite-product Ville maximal inequality for non-negative prefix processes whose one-step
conditional integrals do not increase. -/
theorem mul_measure_pi_exists_ge_le {K : ℕ} :
    ∀ (μ : Fin K → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
      (M : ∀ k : ℕ, k ≤ K → (Fin K → ℝ) → ℝ≥0∞),
      (∀ (k : ℕ) (hk : k ≤ K), Measurable (M k hk)) →
      (∀ (k : ℕ) (hk : k ≤ K) (z₁ z₂ : Fin K → ℝ),
        (∀ j : Fin K, j.val < k → z₁ j = z₂ j) → M k hk z₁ = M k hk z₂) →
      (∀ (k : ℕ) (hk : k < K) (z : Fin K → ℝ),
        ∫⁻ y : ℝ, M (k + 1) hk (Function.update z ⟨k, hk⟩ y) ∂(μ ⟨k, hk⟩) ≤ M k hk.le z) →
      ∀ c : ℝ≥0∞,
        c * (Measure.pi μ) {z : Fin K → ℝ | ∃ (k : ℕ) (hk : k ≤ K), c ≤ M k hk z} ≤
          M 0 (Nat.zero_le K) (fun _ ↦ 0) := by
  induction K with
  | zero =>
    intro μ _ M _ hdep _ c
    let m₀ := M 0 le_rfl (fun _ ↦ 0)
    have hM0_eq : ∀ z : Fin 0 → ℝ, M 0 le_rfl z = m₀ := fun z ↦
      hdep 0 le_rfl z (fun _ ↦ 0) fun j ↦ Fin.elim0 j
    by_cases hc : c ≤ m₀
    · calc c * (Measure.pi μ) {z : Fin 0 → ℝ | ∃ (k : ℕ) (hk : k ≤ 0), c ≤ M k hk z}
          ≤ c * (Measure.pi μ) Set.univ := mul_le_mul_right (measure_mono (Set.subset_univ _)) c
        _ = c := by rw [measure_univ, mul_one]
        _ ≤ m₀ := hc
    · have hemp : {z : Fin 0 → ℝ | ∃ (k : ℕ) (hk : k ≤ 0), c ≤ M k hk z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro k hk
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rw [hM0_eq z]
        exact hc
      rw [hemp, measure_empty, mul_zero]
      exact zero_le
  | succ K ih =>
    intro μ _ M hmeas hdep hstep c
    let m₀ := M 0 (Nat.zero_le (K + 1)) (fun _ ↦ 0)
    have hM0_eq : ∀ z : Fin (K + 1) → ℝ, M 0 (Nat.zero_le (K + 1)) z = m₀ := fun z ↦
      hdep 0 _ z (fun _ ↦ 0) fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
    by_cases hc : c ≤ m₀
    · calc c * (Measure.pi μ) {z : Fin (K + 1) → ℝ | ∃ (k : ℕ) (hk : k ≤ K + 1), c ≤ M k hk z}
          ≤ c * (Measure.pi μ) Set.univ := mul_le_mul_right (measure_mono (Set.subset_univ _)) c
        _ = c := by rw [measure_univ, mul_one]
        _ ≤ m₀ := hc
    · let μ' : Fin K → Measure ℝ := fun j ↦ μ j.succ
      let E : Set (Fin (K + 1) → ℝ) :=
        {z | ∃ (k' : ℕ) (hk' : k' ≤ K), c ≤ M (k' + 1) (Nat.succ_le_succ hk') z}
      have hE_eq : {z : Fin (K + 1) → ℝ | ∃ (k : ℕ) (hk : k ≤ K + 1), c ≤ M k hk z} = E := by
        ext z
        simp only [Set.mem_ofPred_eq, E]
        constructor
        · rintro ⟨k, hk, hck⟩
          rcases k with _ | k'
          · rw [hM0_eq z] at hck; exact absurd hck hc
          · exact ⟨k', Nat.le_of_succ_le_succ hk, hck⟩
        · rintro ⟨k', hk', hck⟩
          exact ⟨k' + 1, Nat.succ_le_succ hk', hck⟩
      have hE_meas : MeasurableSet E := by
        have hun : E = ⋃ k' : Fin (K + 1),
            {z | c ≤ M (k'.val + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ k'.isLt)) z} := by
          ext z
          simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
          exact ⟨fun ⟨k', hk', h⟩ ↦ ⟨⟨k', Nat.lt_succ_of_le hk'⟩, h⟩,
            fun ⟨k', h⟩ ↦ ⟨k'.val, Nat.le_of_lt_succ k'.isLt, h⟩⟩
        rw [hun]
        exact MeasurableSet.iUnion fun k' ↦ measurableSet_le measurable_const (hmeas _ _)
      rw [hE_eq]
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0).symm
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      have he_cons : ∀ (z₀ : ℝ) (z' : Fin K → ℝ), e (z₀, z') = Fin.cons z₀ z' := fun z₀ z' ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;>
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hmeas_pre : MeasurableSet (e ⁻¹' E) := hE_meas.preimage e.measurable
      have hpi_eq : (Measure.pi μ) E = ((μ 0).prod (Measure.pi μ')) (e ⁻¹' E) := by
        rw [← hmp.measure_preimage hE_meas.nullMeasurableSet]
        simp [μ', e]
      have hslice_meas : Measurable
          (fun z₀ : ℝ ↦ (Measure.pi μ') (Prod.mk z₀ ⁻¹' (e ⁻¹' E))) :=
        measurable_measure_prodMk_left hmeas_pre
      rw [hpi_eq, Measure.prod_apply hmeas_pre, ← lintegral_const_mul c hslice_meas]
      let M' : ℝ → ∀ k' : ℕ, k' ≤ K → (Fin K → ℝ) → ℝ≥0∞ :=
        fun z₀ k' hk' z' ↦ M (k' + 1) (Nat.succ_le_succ hk') (Fin.cons z₀ z')
      have hpoint : ∀ z₀ : ℝ,
          c * (Measure.pi μ') (Prod.mk z₀ ⁻¹' (e ⁻¹' E)) ≤
            M 1 (Nat.succ_le_succ (Nat.zero_le K))
              (Function.update (fun _ ↦ 0) ⟨0, Nat.succ_pos K⟩ z₀) := fun z₀ ↦ by
        have hcons_meas :
            Measurable (fun z' : Fin K → ℝ ↦ (Fin.cons z₀ z' : Fin (K + 1) → ℝ)) := by
          have heq : (fun z' : Fin K → ℝ ↦ (Fin.cons z₀ z' : Fin (K + 1) → ℝ)) =
              fun z' ↦ e (z₀, z') := funext fun z' ↦ (he_cons z₀ z').symm
          rw [heq]
          exact e.measurable.comp (measurable_const.prodMk measurable_id)
        have hM'_meas : ∀ (k' : ℕ) (hk' : k' ≤ K), Measurable (M' z₀ k' hk') :=
          fun k' hk' ↦ (hmeas _ _).comp hcons_meas
        have hM'_dep : ∀ (k' : ℕ) (hk' : k' ≤ K) (z₁ z₂ : Fin K → ℝ),
            (∀ j : Fin K, j.val < k' → z₁ j = z₂ j) → M' z₀ k' hk' z₁ = M' z₀ k' hk' z₂ :=
          fun k' hk' z₁ z₂ h ↦ hdep (k' + 1) _ _ _ fun i ↦
            Fin.cases (fun _ ↦ rfl) (fun j hj ↦ h j (by simp only [Fin.val_succ] at hj; omega)) i
        have hM'_step : ∀ (k' : ℕ) (hk' : k' < K) (z' : Fin K → ℝ),
            ∫⁻ y : ℝ, M' z₀ (k' + 1) hk' (Function.update z' ⟨k', hk'⟩ y) ∂(μ' ⟨k', hk'⟩) ≤
              M' z₀ k' hk'.le z' := fun k' hk' z' ↦ by
          have hupd : ∀ y : ℝ,
              (Fin.cons z₀ (Function.update z' ⟨k', hk'⟩ y) : Fin (K + 1) → ℝ) =
                Function.update (Fin.cons z₀ z' : Fin (K + 1) → ℝ)
                  ⟨k' + 1, Nat.succ_lt_succ hk'⟩ y := fun y ↦ by
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · have h0ne : (0 : Fin (K + 1)) ≠ ⟨k' + 1, Nat.succ_lt_succ hk'⟩ :=
                Fin.ne_of_val_ne (Nat.zero_ne_add_one k')
              simp [h0ne]
            · by_cases hjk : j = ⟨k', hk'⟩
              · subst hjk; simp
              · have hne : j.succ ≠ ⟨k' + 1, Nat.succ_lt_succ hk'⟩ :=
                  fun h ↦ hjk (Fin.ext (Nat.succ.inj (Fin.ext_iff.mp h)))
                simp [hjk, hne]
          simp_rw [M', hupd]
          exact hstep (k' + 1) (Nat.succ_lt_succ hk') (Fin.cons z₀ z' : Fin (K + 1) → ℝ)
        have hset_eq : Prod.mk z₀ ⁻¹' (e ⁻¹' E) =
            {z' : Fin K → ℝ | ∃ (k' : ℕ) (hk' : k' ≤ K), c ≤ M' z₀ k' hk' z'} := by
          ext z'
          simp only [Set.mem_preimage, he_cons z₀ z', E, M', Set.mem_ofPred_eq]
        have h0_eq : M' z₀ 0 (Nat.zero_le K) (fun _ ↦ 0) =
            M 1 (Nat.succ_le_succ (Nat.zero_le K))
              (Function.update (fun _ ↦ 0) ⟨0, Nat.succ_pos K⟩ z₀) := by
          dsimp [M']
          congr 1
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        rw [hset_eq, ← h0_eq]
        exact ih μ' (M' z₀) hM'_meas hM'_dep hM'_step c
      exact (lintegral_mono hpoint).trans (hstep 0 (Nat.succ_pos K) (fun _ ↦ 0))

/-! ### Section 2: Unknown-Variance Gaussian Inference (Section 4.2.1) -/

/-- Distributional class `\mathcal{P}_{\mathrm{N}, d}(\sigma)` of monotone regression laws with
conditional `N(η(X), σ^2)` response distributions. -/
def classNormal (d : ℕ) (σ : ℝ) : Set (CovariateResponseLaw d) :=
  {P ∈ classMon d σ | ∀ x : Fin d → ℝ,
    P.cond x = gaussianReal (P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩}

lemma classNormal_def (d : ℕ) (σ : ℝ) :
    classNormal d σ = {P ∈ classMon d σ | ∀ x : Fin d → ℝ,
      P.cond x = gaussianReal (P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩} := by rfl

@[simp]
lemma mem_classNormal_iff {d : ℕ} {σ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classNormal d σ ↔ P ∈ classMon d σ ∧
      ∀ x : Fin d → ℝ, P.cond x = gaussianReal (P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

lemma classNormal_subset_classMon (d : ℕ) (σ : ℝ) :
    classNormal d σ ⊆ classMon d σ := fun _ hP ↦ hP.1

/-- Misspecification-robust Gaussian class whose `τ`-superlevel set is an upper set. -/
def classNormalUpp (d : ℕ) (τ σ : ℝ) : Set (CovariateResponseLaw d) :=
  {P ∈ classUpp d τ σ | ∀ x : Fin d → ℝ,
    P.cond x = gaussianReal (P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩}

lemma classNormalUpp_def (d : ℕ) (τ σ : ℝ) :
    classNormalUpp d τ σ = {P ∈ classUpp d τ σ | ∀ x : Fin d → ℝ,
      P.cond x = gaussianReal (P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩} := by rfl

@[simp]
lemma mem_classNormalUpp_iff {d : ℕ} {τ σ : ℝ} {P : CovariateResponseLaw d} :
    P ∈ classNormalUpp d τ σ ↔ P ∈ classUpp d τ σ ∧
      ∀ x : Fin d → ℝ, P.cond x = gaussianReal (P.regFun x) ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

lemma classNormal_subset_classNormalUpp (d : ℕ) (τ σ : ℝ) :
    classNormal d σ ⊆ classNormalUpp d τ σ := fun _ ⟨h1, h2⟩ ↦
  ⟨classMon_subset_classUpp τ σ h1, h2⟩

/-- Null-constrained variance estimator
`\hat{\sigma}^2_{0, k} = k^{-1} \sum_{j=1}^k (Y_{(j)}(x) - \tau)_+^2`. -/
def sigmaHat0Sq {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (max (concomitantResponse x 𝒟 j - τ) 0) ^ 2

lemma sigmaHat0Sq_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    sigmaHat0Sq x τ 𝒟 k = if k = 0 then 0
      else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (max (concomitantResponse x 𝒟 j - τ) 0) ^ 2 := by
  rfl

lemma sigmaHat0Sq_nonneg {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    0 ≤ sigmaHat0Sq x τ 𝒟 k := by
  rw [sigmaHat0Sq_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sequential concomitant sample mean `\bar{Y}_{1, k}` with `\bar{Y}_{1, 0} := 0`. -/
def meanResp1 {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, concomitantResponse x 𝒟 j

lemma meanResp1_def {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) :
    meanResp1 x 𝒟 k =
      if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, concomitantResponse x 𝒟 j := by rfl

/-- Unconstrained variance estimator `\hat{\sigma}^2_{1, k}` with `\hat{\sigma}^2_{1, k} := 1` for
`k ∈ {0, 1}`. -/
def sigmaHat1Sq {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) : ℝ :=
  if k ≤ 1 then 1
  else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (concomitantResponse x 𝒟 j - meanResp1 x 𝒟 k) ^ 2

lemma sigmaHat1Sq_def {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) :
    sigmaHat1Sq x 𝒟 k = if k ≤ 1 then 1
      else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (concomitantResponse x 𝒟 j - meanResp1 x 𝒟 k) ^ 2 := by
  rfl

lemma sigmaHat1Sq_nonneg {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (k : ℕ) :
    0 ≤ sigmaHat1Sq x 𝒟 k := by
  rw [sigmaHat1Sq_def]
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Step-`k` universal-inference Gaussian `p`-value term `\bar{p}^k_\tau(x, \mathcal{D})`, equal to
`1` when `\hat{\sigma}_{0, k} = 0`. -/
def pBarTerm {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) (k : ℕ) : ℝ :=
  let σ₀ := Real.sqrt (sigmaHat0Sq x τ 𝒟 k)
  if σ₀ = 0 then 1
  else (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2))) *
    ∏ j ∈ Finset.range k,
      (Real.sqrt (sigmaHat1Sq x 𝒟 j) *
        Real.exp ((concomitantResponse x 𝒟 j - meanResp1 x 𝒟 j) ^ 2 / (2 * sigmaHat1Sq x 𝒟 j)))

lemma pBarTerm_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    pBarTerm x τ 𝒟 k =
      let σ₀ := Real.sqrt (sigmaHat0Sq x τ 𝒟 k)
      if σ₀ = 0 then 1
      else (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2))) *
        ∏ j ∈ Finset.range k,
          (Real.sqrt (sigmaHat1Sq x 𝒟 j) *
            Real.exp ((concomitantResponse x 𝒟 j - meanResp1 x 𝒟 j) ^ 2 /
              (2 * sigmaHat1Sq x 𝒟 j))) := by rfl

/-- Unknown-variance Gaussian local `p`-value `\bar{p}_\tau(x, \mathcal{D})`. -/
def pBar {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) : ℝ :=
  if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
  else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
    (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    (fun k ↦ pBarTerm x τ 𝒟 k)) ⊓ 1

lemma pBar_def {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) :
    pBar x τ 𝒟 =
      if h0 : lowerCount x (sampleCovariates 𝒟) = 0 then 1
      else ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h0))
        (fun k ↦ pBarTerm x τ 𝒟 k)) ⊓ 1 := by rfl

lemma pBar_le_one {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) :
    pBar x τ 𝒟 ≤ 1 := by
  rw [pBar_def]; split_ifs <;> simp

lemma pBar_nonneg {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) (𝒟 : Sample d n) :
    0 ≤ pBar x τ 𝒟 := by
  rw [pBar_def]
  split_ifs with h0
  · exact zero_le_one
  · refine le_inf (Finset.le_inf' _ _ fun k _ ↦ ?_) zero_le_one
    rw [pBarTerm_def]; dsimp only
    split_ifs with hσ0
    · exact zero_le_one
    · have hpos : 0 < Real.sqrt (sigmaHat0Sq x τ 𝒟 k) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ0)
      exact mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))

lemma measurable_pBar_comp {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {f𝒟 : Ω → Sample d n}
    (hfx : Measurable fx) (hf𝒟 : Measurable f𝒟) (τ : ℝ) :
    Measurable fun ω : Ω ↦ pBar (fx ω) τ (f𝒟 ω) := by
  let yAt : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 j ↦ match L[j]? with | some i => (𝒟 i).2 | none => 0
  let s0 : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 k ↦ if k = 0 then 0
      else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (max (yAt L 𝒟 j - τ) 0) ^ 2
  let m1 : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 k ↦ if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, yAt L 𝒟 j
  let s1 : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 k ↦ if k ≤ 1 then 1
      else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (yAt L 𝒟 j - m1 L 𝒟 k) ^ 2
  let termL : List (Fin n) → Sample d n → ℕ → ℝ :=
    fun L 𝒟 k ↦
      let σ₀ := Real.sqrt (s0 L 𝒟 k)
      if σ₀ = 0 then 1
      else (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2))) *
        ∏ j ∈ Finset.range k,
          (Real.sqrt (s1 L 𝒟 j) * Real.exp ((yAt L 𝒟 j - m1 L 𝒟 j) ^ 2 / (2 * s1 L 𝒟 j)))
  refine measurable_via_orderedLowerIndex_ext hfx hf𝒟 (fun x 𝒟 ↦ pBar x τ 𝒟)
    (fun L 𝒟 ↦ if hL : L.length = 0 then 1
      else ((Finset.Icc 1 L.length).inf'
        (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hL)) (termL L 𝒟)) ⊓ 1)
    (fun L _ ↦ ?_) (fun ω ↦ ?_)
  · have hyAt : ∀ j : ℕ, Measurable fun ω : Ω ↦ yAt L (f𝒟 ω) j := fun j ↦ by
      dsimp only [yAt]
      cases L[j]? with
      | none => exact measurable_const
      | some i => exact measurable_snd.comp ((measurable_pi_apply i).comp hf𝒟)
    have hm1 : ∀ k : ℕ, Measurable fun ω : Ω ↦ m1 L (f𝒟 ω) k := fun k ↦ by
      dsimp only [m1]
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ hyAt j)
    have hs0 : ∀ k : ℕ, Measurable fun ω : Ω ↦ s0 L (f𝒟 ω) k := fun k ↦ by
      dsimp only [s0]
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
          (((hyAt j).sub measurable_const).max measurable_const).pow_const 2)
    have hs1 : ∀ k : ℕ, Measurable fun ω : Ω ↦ s1 L (f𝒟 ω) k := fun k ↦ by
      dsimp only [s1]
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
          ((hyAt j).sub (hm1 k)).pow_const 2)
    split_ifs with hL
    · exact measurable_const
    · refine (measurable_finset_inf'_ext _ _ _ fun k _ ↦ ?_).inf measurable_const
      dsimp only [termL]
      have hσ0 : Measurable fun ω : Ω ↦ Real.sqrt (s0 L (f𝒟 ω) k) :=
        Real.continuous_sqrt.measurable.comp (hs0 k)
      have hprod : Measurable fun ω : Ω ↦ ∏ j ∈ Finset.range k,
          (Real.sqrt (s1 L (f𝒟 ω) j) *
            Real.exp ((yAt L (f𝒟 ω) j - m1 L (f𝒟 ω) j) ^ 2 / (2 * s1 L (f𝒟 ω) j))) :=
        Finset.measurable_prod _ fun j _ ↦
          (Real.continuous_sqrt.measurable.comp (hs1 j)).mul
            (Real.continuous_exp.measurable.comp
              ((((hyAt j).sub (hm1 j)).pow_const 2).div (measurable_const.mul (hs1 j))))
      exact Measurable.ite (measurableSet_eq_fun hσ0 measurable_const) measurable_const
        ((measurable_const.div ((hσ0.pow_const k).mul measurable_const)).mul hprod)
  · have hy_eq : ∀ j : ℕ,
        concomitantResponse (fx ω) (f𝒟 ω) j =
          yAt (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) j := fun j ↦ by
      rw [concomitantResponse_def]
      rfl
    have hs0_eq : ∀ k : ℕ, sigmaHat0Sq (fx ω) τ (f𝒟 ω) k =
        s0 (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) k := fun k ↦ by
      simp only [sigmaHat0Sq_def, s0, hy_eq]
    have hm1_eq : ∀ k : ℕ, meanResp1 (fx ω) (f𝒟 ω) k =
        m1 (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) k := fun k ↦ by
      simp only [meanResp1_def, m1, hy_eq]
    have hs1_eq : ∀ k : ℕ, sigmaHat1Sq (fx ω) (f𝒟 ω) k =
        s1 (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) k := fun k ↦ by
      simp only [sigmaHat1Sq_def, s1, hy_eq, hm1_eq]
    have hterm_eq : ∀ k : ℕ, pBarTerm (fx ω) τ (f𝒟 ω) k =
        termL (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω))) (f𝒟 ω) k := fun k ↦ by
      simp only [pBarTerm_def, termL, hs0_eq, hs1_eq, hm1_eq, hy_eq]
    simp only [pBar_def, length_orderedLowerIndex, hterm_eq]

lemma measurable_pBar {d n : ℕ} (x : Fin d → ℝ) (τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pBar x τ 𝒟 :=
  measurable_pBar_comp measurable_const measurable_id τ

lemma measurable_pBar_samplePoint {d n : ℕ} (i : Fin n) (τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pBar ((𝒟 i).1) τ 𝒟 :=
  measurable_pBar_comp (measurable_fst.comp (measurable_pi_apply i)) measurable_id τ

private lemma measure_pi_eq_first_two_zero {K : ℕ} (h2 : 2 ≤ K) (μ : Fin K → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [NullSingletonClass (μ ⟨1, by omega⟩)] :
    (Measure.pi μ) {z : Fin K → ℝ | z ⟨0, by omega⟩ = z ⟨1, by omega⟩} = 0 := by
  let emb : Fin 2 → Fin K := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hemb : Function.Injective emb := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [emb] at hab ⊢
  have hmap := map_pi_emb_eq_pi_ext μ hemb
  let proj : (Fin K → ℝ) → (Fin 2 → ℝ) := fun z j ↦ z (emb j)
  have hproj_m : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (emb j)
  let D : Set (Fin 2 → ℝ) := {w | w 0 = w 1}
  have hD_m : MeasurableSet D :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hpre : proj ⁻¹' D = {z : Fin K → ℝ | z ⟨0, by omega⟩ = z ⟨1, by omega⟩} := by
    ext z; simp [proj, D, emb]
  rw [← hpre, ← Measure.map_apply hproj_m hD_m, hmap]
  let ν : Fin 2 → Measure ℝ := fun j ↦ μ (emb j)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
  have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
  have h1 : (Measure.pi ν) D = ((ν 0).prod (Measure.pi fun j : Fin 1 ↦ ν j.succ)) (e ⁻¹' D) := by
    rw [← hmp.measure_preimage hD_m.nullMeasurableSet]
    simp [e]
  rw [h1, Measure.prod_apply (hD_m.preimage e.measurable)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hD_m.preimage e.measurable))).mpr
    (Eventually.of_forall fun w₀ ↦ ?_)
  dsimp only [Pi.zero_apply]
  have heq_set : Prod.mk w₀ ⁻¹' (e ⁻¹' D) =
      (Function.eval (0 : Fin 1)) ⁻¹' ({w₀} : Set ℝ) := by
    ext w'
    simp [D, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, eq_comm]
  rw [heq_set, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton w₀),
    (measurePreserving_eval (fun j : Fin 1 ↦ ν j.succ) 0).map_eq]
  change μ ⟨1, by omega⟩ {w₀} = 0
  exact measure_singleton w₀

private lemma gaussian_null_mle_bound {k : ℕ} (hk : 1 ≤ k) {τ σ_star : ℝ} (hσ_star : 0 < σ_star)
    (t_star y : ℕ → ℝ) (ht : ∀ j < k, t_star j ≤ τ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hσ₀_sq : σ₀ ^ 2 = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (max (y j - τ) 0) ^ 2) :
    ∏ j ∈ Finset.range k, gaussianPDFReal (t_star j) ⟨σ_star ^ 2, sq_nonneg σ_star⟩ (y j) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ ^ k * (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2))) := by
  let v_star : ℝ≥0 := ⟨σ_star ^ 2, sq_nonneg σ_star⟩
  have hv_coe : (v_star : ℝ) = σ_star ^ 2 := rfl
  change ∏ j ∈ Finset.range k, gaussianPDFReal (t_star j) v_star (y j) ≤
    (Real.sqrt (2 * Real.pi))⁻¹ ^ k * (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_ge : (k : ℝ) * σ₀ ^ 2 ≤ ∑ j ∈ Finset.range k, (y j - t_star j) ^ 2 := by
    have hsum_eq : (k : ℝ) * σ₀ ^ 2 = ∑ j ∈ Finset.range k, (max (y j - τ) 0) ^ 2 := by
      rw [hσ₀_sq, mul_inv_cancel_left₀ hk_pos.ne']
    rw [hsum_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have htj := ht j (Finset.mem_range.mp hj)
    rcases le_or_gt (y j - τ) 0 with hle | hgt
    · rw [max_eq_right hle, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hgt.le]
      exact pow_le_pow_left₀ hgt.le (by linarith) 2
  have hprod_eq : ∏ j ∈ Finset.range k, gaussianPDFReal (t_star j) v_star (y j) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ k *
        (σ_star⁻¹ ^ k * Real.exp (-(∑ j ∈ Finset.range k, (y j - t_star j) ^ 2) /
          (2 * σ_star ^ 2))) := by
    have h1 : ∀ j ∈ Finset.range k,
        gaussianPDFReal (t_star j) v_star (y j) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * σ_star⁻¹) *
            Real.exp (-(y j - t_star j) ^ 2 / (2 * σ_star ^ 2)) := fun j _ ↦ by
      rw [gaussianPDFReal_def, hv_coe, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hσ_star.le, mul_inv]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      mul_pow, ← Real.exp_sum, mul_assoc]
    congr 3
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hprod_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp_le : Real.exp (-(∑ j ∈ Finset.range k, (y j - t_star j) ^ 2) / (2 * σ_star ^ 2)) ≤
      Real.exp (-((k : ℝ) * σ₀ ^ 2) / (2 * σ_star ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsum_ge (by positivity)
  refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans ?_
  let u : ℝ := σ₀ ^ 2 / σ_star ^ 2
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_exp : u * Real.exp (1 - u) ≤ 1 := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1 - u))
    rwa [← Real.exp_add, show u - 1 + (1 - u) = 0 by ring, Real.exp_zero] at hmul
  have hfactor : (σ₀ / σ_star) * Real.exp ((1 - u) / 2) ≤ 1 := by
    have hsq : ((σ₀ / σ_star) * Real.exp ((1 - u) / 2)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, div_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * ((1 - u) / 2) = 1 - u by push_cast; ring, one_pow]
      exact hu_exp
    exact le_of_sq_le_sq hsq zero_le_one
  have hpow_le : ((σ₀ / σ_star) * Real.exp ((1 - u) / 2)) ^ k ≤ 1 :=
    (pow_le_pow_left₀ (by positivity) hfactor k).trans_eq (one_pow k)
  rw [mul_pow, div_pow, ← Real.exp_nat_mul] at hpow_le
  have hexp_split : Real.exp ((k : ℝ) * ((1 - u) / 2)) =
      Real.exp ((k : ℝ) / 2) * Real.exp (-((k : ℝ) * σ₀ ^ 2) / (2 * σ_star ^ 2)) := by
    rw [← Real.exp_add]
    congr 1; dsimp [u]; field_simp [hσ_star.ne']; ring
  rw [hexp_split] at hpow_le
  rw [le_div_iff₀ (by positivity)]
  have hrew : (σ_star⁻¹ ^ k * Real.exp (-((k : ℝ) * σ₀ ^ 2) / (2 * σ_star ^ 2))) *
      (σ₀ ^ k * Real.exp ((k : ℝ) / 2)) =
      σ₀ ^ k / σ_star ^ k *
        (Real.exp ((k : ℝ) / 2) * Real.exp (-((k : ℝ) * σ₀ ^ 2) / (2 * σ_star ^ 2))) := by
    rw [inv_pow]; ring
  rw [hrew]
  exact hpow_le

/-- Conditional super-uniformity of `pBar` under independent Gaussian conditional errors with
dominated means `η(z) ≤ τ` for all `z ≤ x` and arbitrary `σ > 0`, `τ ∈ ℝ`, and `α ∈ (0, 1)`. -/
theorem condSampleMeasure_pBar_le_le {d n : ℕ} {x : Fin d → ℝ} {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : IsJointProbLaw P)
    (hgauss : ∀ z : Fin d → ℝ, P.cond z = gaussianReal (P.regFun z) ⟨σ ^ 2, sq_nonneg σ⟩)
    (hnull : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pBar x τ 𝒟 ≤ α} ≤ α := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP.isProbabilityMeasure_cond (X i)
  rw [P.condSampleMeasure_real_apply X (measurableSet_le (measurable_pBar x τ) measurable_const)]
  change (Measure.pi fun i : Fin n ↦ P.cond (X i)).real
    {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α} ≤ α
  let L := orderedLowerIndex x X
  let K := L.length
  by_cases hK0 : K = 0
  · have hcnt0 : lowerCount x X = 0 := by rw [← length_orderedLowerIndex]; exact hK0
    have hemp : {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [pBar_def, sampleCovariates_mk]
      simp only [hcnt0, ↓reduceDIte]
      exact not_le.mpr hα.2
    rw [hemp, measureReal_empty]; exact hα.1.le
  · let emb : Fin K → Fin n := fun j ↦ L[j.1]
    have hemb : Function.Injective emb :=
      List.nodup_iff_injective_get.mp (nodup_orderedLowerIndex x X)
    let proj : (Fin n → ℝ) → (Fin K → ℝ) := fun y j ↦ y (emb j)
    have hproj_m : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (emb j)
    let v_star : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hv_ne : v_star ≠ 0 := by
      intro h0
      have : (v_star : ℝ) = 0 := congrArg NNReal.toReal h0
      exact (pow_ne_zero 2 hσ.ne') this
    let t_star : Fin K → ℝ := fun j ↦ P.regFun (X (emb j))
    have ht_le : ∀ j : Fin K, t_star j ≤ τ := fun j ↦
      hnull (X (emb j)) (mem_orderedLowerIndex.mp (List.getElem_mem j.isLt))
    let μK : Fin K → Measure ℝ := fun j ↦ gaussianReal (t_star j) v_star
    have hμK_eq : (fun j : Fin K ↦ P.cond (X (emb j))) = μK := funext fun j ↦ hgauss (X (emb j))
    have hmap_proj : (Measure.pi fun i : Fin n ↦ P.cond (X i)).map proj = Measure.pi μK := by
      rw [map_pi_emb_eq_pi_ext (fun i ↦ P.cond (X i)) hemb, hμK_eq]
    let zAt : (Fin K → ℝ) → ℕ → ℝ := fun z j ↦ if hj : j < K then z ⟨j, hj⟩ else 0
    let vm1 : (Fin K → ℝ) → ℕ → ℝ := fun z k ↦
      if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, zAt z j
    let vs1 : (Fin K → ℝ) → ℕ → ℝ := fun z k ↦
      if k ≤ 1 then 1 else (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (zAt z j - vm1 z k) ^ 2
    let vpos1 : (Fin K → ℝ) → ℕ → ℝ≥0 := fun z k ↦
      if vs1 z k ≤ 0 then 1 else Real.toNNReal (vs1 z k)
    have hvpos1_ne : ∀ (z : Fin K → ℝ) (k : ℕ), vpos1 z k ≠ 0 := fun z k ↦ by
      dsimp only [vpos1]
      split_ifs with h
      · exact one_ne_zero
      · exact (Real.toNNReal_pos.mpr (not_le.mp h)).ne'
    let M : ∀ k : ℕ, k ≤ K → (Fin K → ℝ) → ℝ≥0∞ := fun k hk z ↦
      ∏ j : Fin k,
        ENNReal.ofReal (gaussianPDFReal (vm1 z j.val) (vpos1 z j.val)
            (z ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) /
          gaussianPDFReal (t_star ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) v_star
            (z ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))
    have hzAt_m : ∀ j : ℕ, Measurable fun z : Fin K → ℝ ↦ zAt z j := fun j ↦ by
      by_cases hj : j < K
      · simp only [zAt, hj, ↓reduceDIte]; exact measurable_pi_apply (⟨j, hj⟩ : Fin K)
      · simp only [zAt, hj, ↓reduceDIte]; exact measurable_const
    have hvm1_m : ∀ j : ℕ, Measurable fun z : Fin K → ℝ ↦ vm1 z j := fun j ↦ by
      dsimp only [vm1]; split_ifs
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_fun_sum _ fun r _ ↦ hzAt_m r)
    have hvs1_m : ∀ j : ℕ, Measurable fun z : Fin K → ℝ ↦ vs1 z j := fun j ↦ by
      dsimp only [vs1]; split_ifs
      · exact measurable_const
      · exact measurable_const.mul (Finset.measurable_fun_sum _ fun r _ ↦
          ((hzAt_m r).sub (hvm1_m j)).pow_const 2)
    have hvpos1_m : ∀ j : ℕ, Measurable fun z : Fin K → ℝ ↦ vpos1 z j := fun j ↦
      Measurable.ite (measurableSet_le (hvs1_m j) measurable_const) measurable_const
        (measurable_real_toNNReal.comp (hvs1_m j))
    have hM_meas : ∀ (k : ℕ) (hk : k ≤ K), Measurable (M k hk) := fun k hk ↦ by
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      let idx : Fin K := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
      have hidx_m : Measurable (fun z : Fin K → ℝ ↦ z idx) := measurable_pi_apply idx
      have hnum_m : Measurable (fun z : Fin K → ℝ ↦
          gaussianPDFReal (vm1 z j.val) (vpos1 z j.val) (z idx)) :=
        measurable_uncurry_gaussianPDFReal.comp
          ((hvm1_m j.val).prodMk ((hvpos1_m j.val).prodMk hidx_m))
      have hden_m : Measurable (fun z : Fin K → ℝ ↦
          gaussianPDFReal (t_star idx) v_star (z idx)) :=
        (measurable_gaussianPDFReal (t_star idx) v_star).comp hidx_m
      exact (hnum_m.div hden_m).ennreal_ofReal
    have hprefix_eq : ∀ {z₁ z₂ : Fin K → ℝ} {j : ℕ},
        (∀ r : Fin K, r.val < j → z₁ r = z₂ r) →
        vm1 z₁ j = vm1 z₂ j ∧ vpos1 z₁ j = vpos1 z₂ j := fun {z₁ z₂ j} h ↦ by
      have hz_eq : ∀ r ∈ Finset.range j, zAt z₁ r = zAt z₂ r := fun r hr ↦ by
        dsimp only [zAt]; split_ifs with hrK
        · exact h ⟨r, hrK⟩ (Finset.mem_range.mp hr)
        · rfl
      have hm_eq : vm1 z₁ j = vm1 z₂ j := by
        dsimp only [vm1]; split_ifs
        · rfl
        · congr 1; exact Finset.sum_congr rfl hz_eq
      have hs_eq : vs1 z₁ j = vs1 z₂ j := by
        dsimp only [vs1]; split_ifs
        · rfl
        · congr 1; refine Finset.sum_congr rfl fun r hr ↦ by rw [hz_eq r hr, hm_eq]
      exact ⟨hm_eq, by dsimp only [vpos1]; simp_rw [hs_eq]⟩
    have hM_dep : ∀ (k : ℕ) (hk : k ≤ K) (z₁ z₂ : Fin K → ℝ),
        (∀ j : Fin K, j.val < k → z₁ j = z₂ j) → M k hk z₁ = M k hk z₂ :=
      fun k hk z₁ z₂ h ↦ Finset.prod_congr rfl fun j _ ↦ by
        obtain ⟨hm_eq, hv_eq⟩ := hprefix_eq (j := j.val) fun r hr ↦ h r (hr.trans j.isLt)
        rw [hm_eq, hv_eq, h ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ j.isLt]
    have hM_step : ∀ (k : ℕ) (hk : k < K) (z : Fin K → ℝ),
        ∫⁻ y : ℝ, M (k + 1) hk (Function.update z ⟨k, hk⟩ y) ∂(μK ⟨k, hk⟩) ≤ M k hk.le z :=
      fun k hk z ↦ by
        have hsplit_M : ∀ y : ℝ, M (k + 1) hk (Function.update z ⟨k, hk⟩ y) =
            M k hk.le z *
              ENNReal.ofReal (gaussianPDFReal (vm1 z k) (vpos1 z k) y /
                gaussianPDFReal (t_star ⟨k, hk⟩) v_star y) := fun y ↦ by
          dsimp only [M]
          rw [Fin.prod_univ_castSucc]
          have hinit : (∏ j : Fin k,
                ENNReal.ofReal (gaussianPDFReal (vm1 (Function.update z ⟨k, hk⟩ y) j.val)
                    (vpos1 (Function.update z ⟨k, hk⟩ y) j.val)
                    (Function.update z ⟨k, hk⟩ y ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩) /
                  gaussianPDFReal (t_star ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩) v_star
                    (Function.update z ⟨k, hk⟩ y ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩))) =
              M k hk.le z := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hlt : ∀ r : Fin K, r.val < j.val →
                Function.update z ⟨k, hk⟩ y r = z r := fun r hr ↦ by
              have hne : r ≠ ⟨k, hk⟩ := Fin.ne_of_val_ne (hr.trans j.isLt).ne
              exact Function.update_of_ne hne y z
            obtain ⟨hm_eq, hv_eq⟩ := hprefix_eq hlt
            have hne_j : (⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ : Fin K) ≠ ⟨k, hk⟩ :=
              Fin.ne_of_val_ne j.isLt.ne
            have hzj : Function.update z ⟨k, hk⟩ y ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ =
                z ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ :=
              Function.update_of_ne hne_j y z
            rw [hm_eq, hv_eq, hzj]
          have hlast : (vm1 (Function.update z ⟨k, hk⟩ y) k = vm1 z k) ∧
              (vpos1 (Function.update z ⟨k, hk⟩ y) k = vpos1 z k) :=
            hprefix_eq fun r hr ↦ by
              have hne : r ≠ ⟨k, hk⟩ := Fin.ne_of_val_ne hr.ne
              exact Function.update_of_ne hne y z
          simp only [Fin.val_castSucc, Fin.val_last, hinit, hlast.1, hlast.2, Function.update_self]
          rfl
        simp_rw [hsplit_M]
        have hf_m : Measurable fun y : ℝ ↦
            ENNReal.ofReal (gaussianPDFReal (vm1 z k) (vpos1 z k) y /
              gaussianPDFReal (t_star ⟨k, hk⟩) v_star y) :=
          ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _)).ennreal_ofReal
        rw [lintegral_const_mul _ hf_m]
        have hint1 : ∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal (vm1 z k) (vpos1 z k) y /
              gaussianPDFReal (t_star ⟨k, hk⟩) v_star y) ∂(μK ⟨k, hk⟩) = 1 := by
          dsimp only [μK]
          rw [gaussianReal_of_var_ne_zero _ hv_ne,
            lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf_m]
          have hcongr : ∀ y : ℝ,
              gaussianPDF (t_star ⟨k, hk⟩) v_star y *
                ENNReal.ofReal (gaussianPDFReal (vm1 z k) (vpos1 z k) y /
                  gaussianPDFReal (t_star ⟨k, hk⟩) v_star y) =
              gaussianPDF (vm1 z k) (vpos1 z k) y := fun y ↦ by
            have hp_pos := gaussianPDFReal_pos (t_star ⟨k, hk⟩) v_star y hv_ne
            rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul hp_pos.le,
              mul_div_cancel₀ _ hp_pos.ne']
          simp_rw [Pi.mul_apply, hcongr]
          exact lintegral_gaussianPDF_eq_one _ (hvpos1_ne z k)
        rw [hint1, mul_one]
    let c_thr : ℝ≥0∞ := ENNReal.ofReal (1 / α)
    have hville := mul_measure_pi_exists_ge_le μK M hM_meas hM_dep hM_step c_thr
    have hM0_one : M 0 (Nat.zero_le K) (fun _ ↦ 0) = 1 := by simp [M]
    rw [hM0_one] at hville
    let E_ville : Set (Fin K → ℝ) := {z | ∃ (k : ℕ) (hk : k ≤ K), c_thr ≤ M k hk z}
    have hE_ville_m : MeasurableSet E_ville := by
      have hun : E_ville = ⋃ k : Fin (K + 1),
          {z | c_thr ≤ M k.val (Nat.le_of_lt_succ k.isLt) z} := by
        ext z; simp only [E_ville, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩,
          fun ⟨k, h⟩ ↦ ⟨k.val, Nat.le_of_lt_succ k.isLt, h⟩⟩
      rw [hun]
      exact MeasurableSet.iUnion fun k ↦
        measurableSet_le measurable_const (hM_meas k.val (Nat.le_of_lt_succ k.isLt))
    let E_deg : Set (Fin K → ℝ) := {z | ∃ h2 : 2 ≤ K, z ⟨0, by omega⟩ = z ⟨1, by omega⟩}
    have hE_deg_m : MeasurableSet E_deg := by
      by_cases h2 : 2 ≤ K
      · have heq : E_deg = {z : Fin K → ℝ | z ⟨0, by omega⟩ = z ⟨1, by omega⟩} := by
          ext z; simp [E_deg, h2]
        rw [heq]
        exact measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
      · have heq : E_deg = ∅ := by ext z; simp [E_deg, h2]
        rw [heq]; exact MeasurableSet.empty
    have hdeg_zero : (Measure.pi μK) E_deg = 0 := by
      by_cases h2 : 2 ≤ K
      · let _ : NullSingletonClass (μK ⟨1, by omega⟩) := nullSingletonClass_gaussianReal hv_ne
        have heq : E_deg = {z : Fin K → ℝ | z ⟨0, by omega⟩ = z ⟨1, by omega⟩} := by
          ext z; simp [E_deg, h2]
        rw [heq]; exact measure_pi_eq_first_two_zero h2 μK
      · have heq : E_deg = ∅ := by ext z; simp [E_deg, h2]
        rw [heq, measure_empty]
    have hsub_ev : {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α} ⊆
        proj ⁻¹' (E_ville ∪ E_deg) := by
      intro y hy
      rw [Set.mem_ofPred_eq] at hy
      let z := proj y
      by_cases hdeg : z ∈ E_deg
      · exact Or.inr hdeg
      · refine Or.inl ?_
        have hcnt_eq : lowerCount x X = K := (length_orderedLowerIndex x X).symm
        have hcnt_ne : lowerCount x X ≠ 0 := hcnt_eq ▸ hK0
        rw [pBar_def, sampleCovariates_mk] at hy
        simp only [hcnt_ne, ↓reduceDIte] at hy
        have hmin_le : (Finset.Icc 1 (lowerCount x X)).inf'
            (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hcnt_ne))
            (fun k ↦ pBarTerm x τ (fun i ↦ (X i, y i)) k) ≤ α := by
          rcases min_cases
            ((Finset.Icc 1 (lowerCount x X)).inf'
              (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hcnt_ne))
              (fun k ↦ pBarTerm x τ (fun i ↦ (X i, y i)) k)) 1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact h ▸ hy
          · linarith [h ▸ hy, hα.2]
        obtain ⟨k, hk_mem, hk_le⟩ := (Finset.inf'_le_iff _).mp hmin_le
        obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp (hcnt_eq ▸ hk_mem)
        let 𝒟y : Sample d n := fun i ↦ (X i, y i)
        have hcon_eq : ∀ j < K, concomitantResponse x 𝒟y j = zAt z j := fun j hj ↦ by
          rw [concomitantResponse_def, sampleCovariates_mk, List.getElem?_eq_getElem hj]
          simp [zAt, hj, z, proj, emb, 𝒟y]
        have hm1_eq : ∀ j ≤ K, meanResp1 x 𝒟y j = vm1 z j := fun j hj ↦ by
          dsimp only [meanResp1, vm1]
          split_ifs
          · rfl
          · congr 1; exact Finset.sum_congr rfl fun r hr ↦
              hcon_eq r (lt_of_lt_of_le (Finset.mem_range.mp hr) hj)
        have hs1_eq : ∀ j ≤ K, sigmaHat1Sq x 𝒟y j = vs1 z j := fun j hj ↦ by
          dsimp only [sigmaHat1Sq, vs1]
          split_ifs
          · rfl
          · congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [hcon_eq r (lt_of_lt_of_le (Finset.mem_range.mp hr) hj), hm1_eq j hj]
        have hvs1_pos : ∀ j < K, 0 < vs1 z j := fun j hj ↦ by
          dsimp only [vs1]
          split_ifs with hj1
          · exact zero_lt_one
          · have hj2 : 2 ≤ j := by omega
            have hK2 : 2 ≤ K := hj2.trans hj.le
            have hne01 : z ⟨0, by omega⟩ ≠ z ⟨1, by omega⟩ := fun heq ↦ hdeg ⟨hK2, heq⟩
            have hsq01 : 0 < (zAt z 0 - vm1 z j) ^ 2 + (zAt z 1 - vm1 z j) ^ 2 := by
              have h0lt : 0 < K := by omega
              have h1lt : 1 < K := by omega
              have hz0 : zAt z 0 = z ⟨0, h0lt⟩ := by simp [zAt, h0lt]
              have hz1 : zAt z 1 = z ⟨1, h1lt⟩ := by simp [zAt, h1lt]
              rw [hz0, hz1]
              by_contra hle; push Not at hle
              have h0 : z ⟨0, h0lt⟩ - vm1 z j = 0 :=
                sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (z ⟨1, h1lt⟩ - vm1 z j)])
                  (sq_nonneg _))
              have h1 : z ⟨1, h1lt⟩ - vm1 z j = 0 :=
                sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (z ⟨0, h0lt⟩ - vm1 z j)])
                  (sq_nonneg _))
              exact hne01 (by linarith)
            have hsub01 : ({0, 1} : Finset ℕ) ⊆ Finset.range j := fun r hr ↦ by
              rcases Finset.mem_insert.mp hr with rfl | hr1
              · exact Finset.mem_range.mpr (by omega)
              · rw [Finset.mem_singleton.mp hr1]; exact Finset.mem_range.mpr (by omega)
            have hsum_ge := (by simp : (zAt z 0 - vm1 z j) ^ 2 + (zAt z 1 - vm1 z j) ^ 2 =
                ∑ r ∈ ({0, 1} : Finset ℕ), (zAt z r - vm1 z j) ^ 2).trans_le
              (Finset.sum_le_sum_of_subset_of_nonneg hsub01 fun _ _ _ ↦ sq_nonneg _)
            have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            exact mul_pos (inv_pos.mpr hj_pos) (hsq01.trans_le hsum_ge)
        rw [pBarTerm_def] at hk_le
        dsimp only at hk_le
        set σ₀ := Real.sqrt (sigmaHat0Sq x τ 𝒟y k)
        have hσ₀_ne : σ₀ ≠ 0 := fun h0 ↦ by rw [ite_eq_left h0] at hk_le; linarith [hα.2]
        rw [ite_eq_right hσ₀_ne] at hk_le
        have hσ₀_pos : 0 < σ₀ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ₀_ne)
        have hσ₀_sq : σ₀ ^ 2 = (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (max (zAt z j - τ) 0) ^ 2 := by
          dsimp [σ₀]
          rw [Real.sq_sqrt (sigmaHat0Sq_nonneg x τ 𝒟y k), sigmaHat0Sq_def,
            ite_eq_right (by omega : k ≠ 0)]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hcon_eq j (lt_of_lt_of_le (Finset.mem_range.mp hj) hkK)]
        have hmle := gaussian_null_mle_bound hk1 hσ
          (fun j ↦ if hj : j < K then t_star ⟨j, hj⟩ else τ) (zAt z)
          (fun j hj ↦ by
            have hjK : j < K := lt_of_lt_of_le hj hkK
            simp only [hjK, ↓reduceDIte]
            exact ht_le _) hσ₀_pos hσ₀_sq
        have hpbar_pos : 0 < (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2))) *
            ∏ j ∈ Finset.range k,
              (Real.sqrt (sigmaHat1Sq x 𝒟y j) *
                Real.exp ((concomitantResponse x 𝒟y j - meanResp1 x 𝒟y j) ^ 2 /
                  (2 * sigmaHat1Sq x 𝒟y j))) :=
          mul_pos (by positivity) (Finset.prod_pos fun j hj ↦ by
            have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hkK
            rw [hs1_eq j hjK.le]
            exact mul_pos (Real.sqrt_pos.mpr (hvs1_pos j hjK)) (Real.exp_pos _))
        refine ⟨k, hkK, ?_⟩
        have hprod_num : ∏ j ∈ Finset.range k,
              gaussianPDFReal (vm1 z j) (vpos1 z j) (zAt z j) =
            (Real.sqrt (2 * Real.pi))⁻¹ ^ k *
              (∏ j ∈ Finset.range k,
                (Real.sqrt (sigmaHat1Sq x 𝒟y j) *
                  Real.exp ((concomitantResponse x 𝒟y j - meanResp1 x 𝒟y j) ^ 2 /
                    (2 * sigmaHat1Sq x 𝒟y j))))⁻¹ := by
          have hterm : ∀ j ∈ Finset.range k,
              gaussianPDFReal (vm1 z j) (vpos1 z j) (zAt z j) =
                (Real.sqrt (2 * Real.pi))⁻¹ *
                  (Real.sqrt (sigmaHat1Sq x 𝒟y j) *
                    Real.exp ((concomitantResponse x 𝒟y j - meanResp1 x 𝒟y j) ^ 2 /
                      (2 * sigmaHat1Sq x 𝒟y j)))⁻¹ := fun j hj ↦ by
            have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hkK
            have hs_pos := hvs1_pos j hjK
            have hv_eq : (vpos1 z j : ℝ) = vs1 z j := by
              dsimp only [vpos1]
              rw [ite_eq_right (not_le.mpr hs_pos), Real.coe_toNNReal _ hs_pos.le]
            rw [gaussianPDFReal_def]
            dsimp only
            rw [hv_eq, hcon_eq j hjK, hm1_eq j hjK.le, hs1_eq j hjK.le,
              Real.sqrt_mul (by positivity), mul_inv, mul_inv, ← Real.exp_neg, neg_div, mul_assoc]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_range, Finset.prod_inv_distrib]
        have hden_pos : 0 < ∏ j ∈ Finset.range k,
            gaussianPDFReal (if hj : j < K then t_star ⟨j, hj⟩ else τ) v_star (zAt z j) :=
          Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos _ v_star _ hv_ne
        have hlr_ge : 1 / α ≤
            (∏ j ∈ Finset.range k, gaussianPDFReal (vm1 z j) (vpos1 z j) (zAt z j)) /
              (∏ j ∈ Finset.range k,
                gaussianPDFReal (if hj : j < K then t_star ⟨j, hj⟩ else τ) v_star (zAt z j)) := by
          have hp_inv : 1 / α ≤
              ((1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2))) *
                ∏ j ∈ Finset.range k,
                  (Real.sqrt (sigmaHat1Sq x 𝒟y j) *
                    Real.exp ((concomitantResponse x 𝒟y j - meanResp1 x 𝒟y j) ^ 2 /
                      (2 * sigmaHat1Sq x 𝒟y j))))⁻¹ := by
            rw [one_div]; exact inv_anti₀ hpbar_pos hk_le
          refine hp_inv.trans ?_
          rw [mul_inv, one_div, inv_inv, hprod_num, le_div_iff₀ hden_pos]
          have hrhs : (σ₀ ^ k * Real.exp ((k : ℝ) / 2) *
                (∏ j ∈ Finset.range k,
                  (Real.sqrt (sigmaHat1Sq x 𝒟y j) *
                    Real.exp ((concomitantResponse x 𝒟y j - meanResp1 x 𝒟y j) ^ 2 /
                      (2 * sigmaHat1Sq x 𝒟y j))))⁻¹) *
              ((Real.sqrt (2 * Real.pi))⁻¹ ^ k * (1 / (σ₀ ^ k * Real.exp ((k : ℝ) / 2)))) =
              (Real.sqrt (2 * Real.pi))⁻¹ ^ k *
                (∏ j ∈ Finset.range k,
                  (Real.sqrt (sigmaHat1Sq x 𝒟y j) *
                    Real.exp ((concomitantResponse x 𝒟y j - meanResp1 x 𝒟y j) ^ 2 /
                      (2 * sigmaHat1Sq x 𝒟y j))))⁻¹ := by
            field_simp [(pow_pos hσ₀_pos k).ne', (Real.exp_pos ((k : ℝ) / 2)).ne']
          rw [← hrhs]
          refine mul_le_mul_of_nonneg_left hmle ?_
          exact mul_nonneg (by positivity) (inv_nonneg.mpr (Finset.prod_nonneg fun j _ ↦
            mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))
        have hM_eq : M k hkK z = ENNReal.ofReal
            ((∏ j ∈ Finset.range k, gaussianPDFReal (vm1 z j) (vpos1 z j) (zAt z j)) /
              (∏ j ∈ Finset.range k,
                gaussianPDFReal (if hj : j < K then t_star ⟨j, hj⟩ else τ) v_star (zAt z j))) := by
          dsimp only [M]
          rw [← Finset.prod_div_distrib,
            ENNReal.ofReal_prod_of_nonneg fun j _ ↦
              div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),
            ← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hjK : j.val < K := lt_of_lt_of_le j.isLt hkK
          simp [zAt, hjK]
        rw [hM_eq]
        exact ENNReal.ofReal_le_ofReal hlr_ge
    have hpull : (Measure.pi fun i : Fin n ↦ P.cond (X i))
          {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α} ≤
        (Measure.pi μK) E_ville := by
      calc (Measure.pi fun i : Fin n ↦ P.cond (X i))
            {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α}
          ≤ (Measure.pi fun i : Fin n ↦ P.cond (X i)) (proj ⁻¹' (E_ville ∪ E_deg)) :=
            measure_mono hsub_ev
        _ = (Measure.pi μK) (E_ville ∪ E_deg) := by
            rw [← Measure.map_apply hproj_m (hE_ville_m.union hE_deg_m), hmap_proj]
        _ ≤ (Measure.pi μK) E_ville + (Measure.pi μK) E_deg := measure_union_le _ _
        _ = (Measure.pi μK) E_ville := by rw [hdeg_zero, add_zero]
    have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα.1
    have hmul_le : ENNReal.ofReal (1 / α) *
        (Measure.pi fun i : Fin n ↦ P.cond (X i))
          {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α} ≤ 1 :=
      (mul_le_mul_right hpull c_thr).trans hville
    have hfin : ENNReal.ofReal (1 / α) *
        (Measure.pi fun i : Fin n ↦ P.cond (X i))
          {y : Fin n → ℝ | pBar x τ (fun i ↦ (X i, y i)) ≤ α} ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hreal := (ENNReal.toReal_le_toReal hfin ENNReal.one_lt_top.ne).mpr hmul_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1α_pos.le, ENNReal.toReal_one,
      ← Measure.real] at hreal
    nlinarith [mul_le_mul_of_nonneg_left hreal hα.1.le, one_div_mul_cancel hα.1.ne']

/-- Conditional validity of `pBar` across `classNormalUpp d τ σ` at any null point
`x ∉ superLevelSet τ P.regFun`. -/
theorem condSampleMeasure_pBar_le_le_of_mem_classNormalUpp {d n : ℕ} {x : Fin d → ℝ}
    {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classNormalUpp d τ σ)
    (hx : x ∉ superLevelSet τ P.regFun) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pBar x τ 𝒟 ≤ α} ≤ α := by
  obtain ⟨hP_upp, hgauss⟩ := mem_classNormalUpp_iff.mp hP
  obtain ⟨hP_prob, hUpp, _⟩ := mem_classUpp_iff.mp hP_upp
  refine condSampleMeasure_pBar_le_le hσ hα hP_prob hgauss (fun z hzx ↦ ?_) X
  by_contra hlt; push Not at hlt
  exact hx (hUpp hzx (mem_superLevelSet_iff.mpr hlt.le))

/-- Conditional validity of `pBar` across `classNormal d σ` whenever `P.regFun x < τ`. -/
theorem condSampleMeasure_pBar_le_le_of_mem_classNormal {d n : ℕ} {x : Fin d → ℝ}
    {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classNormal d σ)
    (hx : P.regFun x < τ) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pBar x τ 𝒟 ≤ α} ≤ α :=
  condSampleMeasure_pBar_le_le_of_mem_classNormalUpp hσ hα
    (classNormal_subset_classNormalUpp d τ σ hP) (by simp [mem_superLevelSet_iff, not_le.mpr hx]) X

/-- Adaptive unknown-variance ISS selection set built with `pBar`. -/
def issBarSelectionSet {d n m : ℕ} (τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    Set (Fin d → ℝ) :=
  pValSelectionSet (fun x 𝒟' ↦ pBar x τ 𝒟') α hm 𝒟

lemma issBarSelectionSet_def {d n m : ℕ} (τ α : ℝ) (hm : m ≤ n) (𝒟 : Sample d n) :
    issBarSelectionSet τ α hm 𝒟 = pValSelectionSet (fun x 𝒟' ↦ pBar x τ 𝒟') α hm 𝒟 := by rfl

/-- Type I error control of `issBarSelectionSet` uniformly across `⋃ σ > 0, classNormalUpp d τ σ`
without knowledge of `σ`. -/
theorem issBarSelectionSet_mem_typeIControlSets_iUnion_classNormalUpp {d n m : ℕ} {τ α : ℝ}
    (hm : m ≤ n) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issBarSelectionSet (d := d) (n := n) (m := m) τ α hm ∈
      typeIControlSets n τ α (⋃ (σ : ℝ) (_ : 0 < σ), classNormalUpp d τ σ) := by
  rw [funext (issBarSelectionSet_def τ α hm)]
  refine pValSelectionSet_mem_typeIControlSets hm hα
    (fun x ↦ measurable_pBar x τ)
    (fun j ↦ measurable_pBar_samplePoint (Fin.castLE hm j) τ)
    (fun P hP ↦ ?_) (fun P hP ↦ ?_) (fun P hP x hx X t ht ↦ ?_)
  · obtain ⟨σ, _, hPσ⟩ := Set.mem_iUnion₂.mp hP
    exact (mem_classUpp_iff.mp hPσ.1).1
  · obtain ⟨σ, _, hPσ⟩ := Set.mem_iUnion₂.mp hP
    exact (mem_classUpp_iff.mp hPσ.1).2.1
  · obtain ⟨σ, hσ, hPσ⟩ := Set.mem_iUnion₂.mp hP
    exact condSampleMeasure_pBar_le_le_of_mem_classNormalUpp hσ ht hPσ hx X

/-- Type I error control of `issBarSelectionSet` uniformly across `⋃ σ > 0, classNormal d σ`. -/
theorem issBarSelectionSet_mem_typeIControlSets_iUnion_classNormal {d n m : ℕ} {τ α : ℝ}
    (hm : m ≤ n) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issBarSelectionSet (d := d) (n := n) (m := m) τ α hm ∈
      typeIControlSets n τ α (⋃ (σ : ℝ) (_ : 0 < σ), classNormal d σ) := by
  refine typeIControlSets_antitone τ α (fun P hP ↦ ?_)
    (issBarSelectionSet_mem_typeIControlSets_iUnion_classNormalUpp hm hα)
  obtain ⟨σ, hσ, hPσ⟩ := Set.mem_iUnion₂.mp hP
  exact Set.mem_iUnion₂.mpr ⟨σ, hσ, classNormal_subset_classNormalUpp d τ σ hPσ⟩

end

end Papers.arxiv_2305_04852
