module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.EntropicRegularization

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Borel Schrödinger Potentials under Compact Support Continuity

This module removes unassumed global uniform-boundedness and global ambient measurability
hypotheses from the Section 2 Schrödinger-system and optimality theorems of Nenna and Pegon
(2024, `arXiv:2307.03023v3`) whenever `c` is continuous on compact marginal supports
`Set.univ.pi K` (`ContinuousOn c (Set.univ.pi K)`):

* `exists_measurable_ae_eq_of_continuousOn`: produces a globally bounded `Measurable` extension
  `c_m` agreeing pointwise with `c` on `Set.univ.pi K` and `(Measure.pi μ)`-a.e.
* `exists_bounded_ae_eq_of_isSchroedingerPotential`: shows via `ℝ≥0∞`-Tonelli that any Borel
  measurable tuple `φ` satisfying `IsSchroedingerPotential c ε μ φ` is automatically
  `(μ i)`-a.e. bounded on every coordinate.
* `exists_bounded_ae_eq_of_schroedingerSystem`: shows via `ℝ≥0∞`-Tonelli that any Borel
  measurable tuple `φ` solving the Schrödinger system (`\label{eq:Ssystem}`) is automatically
  `(μ i)`-a.e. bounded on every coordinate.
* `isSchroedingerPotential_iff_schroedingerSystem_of_continuousOn`: full characterization
  `\label{eq:structure}` `↔` `\label{eq:Ssystem}` for arbitrary Borel measurable `φ` and
  `ContinuousOn c (Set.univ.pi K)`.
* `isSchroedingerPotential_optimality_of_continuousOn`: primal-dual attainment
  `\label{eq:veps-rewritten}` for arbitrary Borel measurable `φ`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

section CompactExtension

private abbrev compEmb {ι : Type*} {X : ι → Type*} (K : ∀ i, Set (X i)) :
    (∀ i, K i) → (∀ i, X i) :=
  fun y i ↦ (y i : X i)

private theorem range_compEmb {ι : Type*} {X : ι → Type*} (K : ∀ i, Set (X i)) :
    Set.range (compEmb K) = Set.univ.pi K := by
  ext x
  simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun ⟨y, hy⟩ i ↦ hy ▸ (y i).2, fun hx ↦ ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩⟩

private theorem continuous_comp_compEmb {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {K : ∀ i, Set (X i)} {c : (∀ i, X i) → ℝ}
    (hc : ContinuousOn c (Set.univ.pi K)) :
    Continuous (c ∘ compEmb K) :=
  (continuousOn_iff_continuous_domRestrict.1 hc).comp
    ((continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk
      fun y i _ ↦ (y i).2)

private theorem measurableEmbedding_compEmb {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) :
    MeasurableEmbedding (compEmb K) := by
  have : Countable ι := Finite.to_countable
  have hinj : Function.Injective (compEmb K) :=
    fun _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i)
  have hrange : Set.range (compEmb K) = Set.univ.pi K := range_compEmb K
  have hrange_meas : MeasurableSet (Set.univ.pi K) :=
    MeasurableSet.univ_pi fun i ↦ (hK i).measurableSet
  have hle : (inferInstance : MeasurableSpace (∀ i, K i)) ≤
      MeasurableSpace.comap (compEmb K) inferInstance := by
    refine iSup_le fun i s hs ↦ ?_
    rcases hs with ⟨A, hA, rfl⟩
    have hA_img : MeasurableSet ((Subtype.val : K i → X i) '' A) :=
      (MeasurableEmbedding.subtype_coe (hK i).measurableSet).measurableSet_image.2 hA
    refine ⟨Function.eval i ⁻¹' ((Subtype.val : K i → X i) '' A),
      measurable_pi_apply i hA_img, ?_⟩
    ext y
    simp only [Set.mem_preimage]
    change ((y i : X i) ∈ (Subtype.val : K i → X i) '' A) ↔ y i ∈ A
    exact Subtype.val_injective.mem_set_image
  exact ⟨hinj, Measurable.of_eval fun i ↦
    continuous_subtype_val.measurable.comp (measurable_pi_apply i), fun s hs ↦ by
      rcases hle s hs with ⟨t, ht, hts⟩
      rw [← hts, Set.image_preimage_eq_inter_range, hrange]
      exact ht.inter hrange_meas⟩

/-- Any cost `c` continuous on a compact product `Set.univ.pi K` admits a globally bounded
`Measurable` extension `c_m` agreeing pointwise with `c` on `Set.univ.pi K` and
`(Measure.pi μ)`-almost everywhere. -/
theorem exists_measurable_ae_eq_of_continuousOn {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    ∃ (c' : (∀ i, X i) → ℝ) (B : ℝ),
      Measurable c' ∧ 0 ≤ B ∧ (∀ x, |c' x| ≤ B) ∧ (∀ x ∈ Set.univ.pi K, c' x = c x) ∧
      c' =ᵐ[Measure.pi μ] c := by
  let _ : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, SecondCountableTopology (K i) := fun i ↦ inferInstance
  let emb := compEmb K
  have hemb := measurableEmbedding_compEmb hK
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := continuous_comp_compEmb hc
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hc
  let B : ℝ := max B₀ 0
  let c' : (∀ i, X i) → ℝ := Function.extend emb cK (fun _ ↦ 0)
  have hc'_meas : Measurable c' := hemb.measurable_extend hcK.measurable measurable_const
  have hc'_eq : ∀ x ∈ Set.univ.pi K, c' x = c x := fun x hx ↦ by
    have hmem : x ∈ Set.range emb := by rwa [range_compEmb]
    rcases hmem with ⟨y, rfl⟩
    exact hemb.injective.extend_apply cK (fun _ ↦ 0) y
  have hc'_bdd : ∀ x, |c' x| ≤ B := fun x ↦ by
    by_cases hx : x ∈ Set.range emb
    · rcases hx with ⟨y, rfl⟩
      change |Function.extend emb cK (fun _ ↦ 0) (emb y)| ≤ B
      rw [hemb.injective.extend_apply cK (fun _ ↦ 0) y]
      have hbx : |c (emb y)| ≤ B₀ := by
        simpa [Real.norm_eq_abs] using hB₀ (emb y) (range_compEmb K ▸ Set.mem_range_self y)
      exact hbx.trans (le_max_left B₀ 0)
    · rw [show c' x = 0 from Function.extend_apply' _ _ _ hx, abs_zero]
      exact le_max_right B₀ 0
  have hpiK : (Measure.pi μ) (Set.univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling (TauCeti.Measure.isMultiCoupling_pi μ)
      (fun i ↦ (hK i).measurableSet) hμK
  have hc'_ae : c' =ᵐ[Measure.pi μ] c := (ae_iff.2 hpiK).mono fun x hx ↦ hc'_eq x hx
  exact ⟨c', B, hc'_meas, le_max_right B₀ 0, hc'_bdd, hc'_eq, hc'_ae⟩

end CompactExtension

section SpliceAndGibbsHelpers

private def spliceMeas' {m : ℕ} (X : Fin m → Type*) [∀ i, MeasurableSpace (X i)] (i : Fin m) :
    X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ≃ᵐ ∀ j : Fin m, X j :=
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  ((MeasurableEquiv.piUnique (fun x : Subtype (· = i) ↦ X x.1)).symm.prodCongr
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd X (fun j ↦ j = i)).symm

private theorem spliceCoord_self_b {m : ℕ} {X : Fin m → Type*} (i : Fin m) (x_i : X i)
    (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    spliceCoord i x_i y_minus i = x_i :=
  dite_eq_left (rfl : i = i)

private theorem spliceCoord_of_ne_b {m : ℕ} {X : Fin m → Type*} {i j : Fin m} (hji : j ≠ i)
    (x_i : X i) (y_minus : ∀ k : {k : Fin m // k ≠ i}, X k.1) :
    spliceCoord i x_i y_minus j = y_minus ⟨j, hji⟩ :=
  dite_eq_right hji

private theorem spliceMeas'_apply {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    spliceMeas' X i (x_i, y_minus) = spliceCoord i x_i y_minus := by
  ext j
  by_cases hji : j = i
  · subst hji
    rw [spliceCoord_self_b]
    simp [spliceMeas', MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique, uniqueElim]
  · rw [spliceCoord_of_ne_b hji]
    simp [spliceMeas', MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, hji]

private theorem measurable_spliceCoord_b {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (i : Fin m) :
    Measurable (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦
      spliceCoord i q.1 q.2) := by
  have heq : (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦ spliceCoord i q.1 q.2) =
      spliceMeas' X i :=
    funext fun ⟨x_i, y_minus⟩ ↦ (spliceMeas'_apply i x_i y_minus).symm
  rw [heq]
  exact (spliceMeas' X i).measurable

private theorem measurable_spliceCoord_fix_b {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (i : Fin m) (x_i : X i) :
    Measurable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
      spliceCoord i x_i y_minus) :=
  (measurable_spliceCoord_b i).comp (measurable_const.prodMk measurable_id)

private theorem measurePreserving_spliceMeas' {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m) :
    MeasurePreserving (spliceMeas' X i)
      ((μ i).prod (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1))
      (Measure.pi μ) := by
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  have hmp1 := measurePreserving_piEquivPiSubtypeProd μ (fun j ↦ j = i)
  have hmp2 := measurePreserving_piUnique (fun x : Subtype (· = i) ↦ μ x.1)
  have hpi_eq : @Measure.pi (Subtype (· = i)) (fun x ↦ X x.1)
      (Fintype.subtypeEq i) _ (fun x ↦ μ x.1) =
      @Measure.pi (Subtype (· = i)) (fun x ↦ X x.1)
      (Subtype.fintype _) _ (fun x ↦ μ x.1) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_eq] at hmp2
  exact hmp1.symm.comp (hmp2.symm.prod
    (MeasurePreserving.id (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)))

private theorem sum_spliceCoord_b {m : ℕ} {X : Fin m → Type*} (φ : ∀ i, X i → ℝ)
    (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    ∑ j : Fin m, φ j (spliceCoord i x_i y_minus j) =
      φ i x_i + ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), spliceCoord_self_b]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (fun _ ↦ by simp)
    (fun j ↦ φ j (spliceCoord i x_i y_minus j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spliceCoord_of_ne_b j.2]

private theorem pi_minus_compl_eq_zero {m : ℕ} {X : Fin m → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (i : Fin m) :
    (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)
      (Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1)ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1) :=
    MeasurableSet.univ_pi fun j ↦ (hK j.1).measurableSet
  refine (MeasureTheory.prob_compl_eq_zero_iff hmeas).2 ?_
  rw [Measure.pi_pi]
  exact Finset.prod_eq_one fun j _ ↦
    (MeasureTheory.prob_compl_eq_zero_iff (hK j.1).measurableSet).1 (hμK j.1)

/-- Congruence of `gibbsPlan` under `(Measure.pi μ)`-a.e. equality of costs. -/
theorem gibbsPlan_eq_of_ae_cost_eq {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {c c' : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)}
    (hcc' : c =ᵐ[Measure.pi μ] c') (φ : ∀ i, X i → ℝ) :
    gibbsPlan c ε μ φ = gibbsPlan c' ε μ φ := by
  refine withDensity_congr_ae (hcc'.mono fun x hx ↦ ?_)
  simp [hx]

/-- Congruence of `gibbsPlan` under coordinatewise `μ i`-a.e. equality of potentials. -/
theorem gibbsPlan_eq_of_ae_coord_eq {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {ε : ℝ} {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {φ₁ φ₂ : ∀ i, X i → ℝ}
    (hφ : ∀ i, φ₁ i =ᵐ[μ i] φ₂ i) :
    gibbsPlan c ε μ φ₁ = gibbsPlan c ε μ φ₂ := by
  have hae_coord : ∀ i : Fin m, ∀ᵐ x ∂Measure.pi μ, φ₁ i (x i) = φ₂ i (x i) := fun i ↦ by
    have hqm : QuasiMeasurePreserving (Function.eval i : (∀ j, X j) → X i) (Measure.pi μ)
        (μ i) :=
      ⟨(measurable_pi_apply i).aemeasurable,
        by rw [(TauCeti.Measure.isMultiCoupling_pi μ).marginal_eq i]⟩
    exact hqm.ae_eq_comp (hφ i)
  have hae_all : ∀ᵐ x ∂Measure.pi μ, ∀ i, φ₁ i (x i) = φ₂ i (x i) := ae_all_iff.2 hae_coord
  refine withDensity_congr_ae (hae_all.mono fun x hx ↦ ?_)
  have hsum : ∑ i, φ₁ i (x i) = ∑ i, φ₂ i (x i) := Finset.sum_congr rfl fun i _ ↦ hx i
  simp [hsum]

private theorem sum_div_card_fin_b (m : ℕ) [NeZero m] (M : ℝ) :
    ∑ _ : Fin m, (M / (m : ℝ)) = M := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hm_ne]

private theorem sum_erase_const_b {m : ℕ} (i : Fin m) (s : ℝ) :
    (∑ _ : {j : Fin m // j ≠ i}, s) = (∑ _ : Fin m, s) - s := by
  have h1 := Finset.add_sum_erase Finset.univ (fun _ : Fin m ↦ s) (Finset.mem_univ i)
  have h2 : (∑ _ : {j : Fin m // j ≠ i}, s) = ∑ _ ∈ Finset.univ.erase i, s := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
  linarith

private theorem ae_slice_integrand_eq {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c c_m : (∀ i, X i) → ℝ} (hc_eq : ∀ x ∈ Set.univ.pi K, c_m x = c x)
    {ε : ℝ} {φ₁ φ₂ : ∀ i, X i → ℝ} (hφ : ∀ i, φ₁ i =ᵐ[μ i] φ₂ i)
    (i : Fin m) {x_i : X i} (hx_i : x_i ∈ K i) :
    (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₁ j.1 (y_minus j) -
          c (spliceCoord i x_i y_minus)) / ε)) =ᵐ[
        Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1]
      (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₂ j.1 (y_minus j) -
          c_m (spliceCoord i x_i y_minus)) / ε)) := by
  let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
  have hK_ae : ∀ᵐ y_minus ∂μ_minus, y_minus ∈ Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1 :=
    ae_iff.2 (pi_minus_compl_eq_zero hK hμK i)
  have hφ_ae : ∀ᵐ y_minus ∂μ_minus,
      ∀ j : {j : Fin m // j ≠ i}, φ₁ j.1 (y_minus j) = φ₂ j.1 (y_minus j) := by
    rw [ae_all_iff]
    intro j
    have hqm : QuasiMeasurePreserving
        (Function.eval j : (∀ k : {k : Fin m // k ≠ i}, X k.1) → X j.1) μ_minus (μ j.1) :=
      ⟨(measurable_pi_apply j).aemeasurable,
        by rw [(TauCeti.Measure.isMultiCoupling_pi _).marginal_eq j]⟩
    exact hqm.ae_eq_comp (hφ j.1)
  filter_upwards [hK_ae, hφ_ae] with y_minus hyK hyφ
  have hspK : spliceCoord i x_i y_minus ∈ Set.univ.pi K := fun k _ ↦ by
    by_cases hki : k = i
    · subst hki; rwa [spliceCoord_self_b]
    · rw [spliceCoord_of_ne_b hki]; exact hyK ⟨k, hki⟩ (Set.mem_univ _)
  have hsum : ∑ j : {j : Fin m // j ≠ i}, φ₁ j.1 (y_minus j) =
      ∑ j : {j : Fin m // j ≠ i}, φ₂ j.1 (y_minus j) :=
    Finset.sum_congr rfl fun j _ ↦ hyφ j
  rw [hc_eq _ hspK, hsum]

end SpliceAndGibbsHelpers

section BorelBoundedness

private theorem abs_le_bound_of_sandwich {B ε r v : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (h1 : Real.exp (v / ε) * (Real.exp (-B / ε) * r) ≤ 1)
    (h2 : 1 ≤ Real.exp (v / ε) * (Real.exp (B / ε) * r)) :
    |v| ≤ B + ε * |Real.log r| := by
  have hlog1 : v / ε + (-B / ε + Real.log r) ≤ 0 := by
    have hp : 0 < Real.exp (v / ε) * (Real.exp (-B / ε) * r) :=
      mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hr)
    have hl := Real.log_le_log hp h1
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) hr).ne',
      Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp, Real.log_exp, Real.log_one] at hl
    exact hl
  have hlog2 : 0 ≤ v / ε + (B / ε + Real.log r) := by
    have hl := Real.log_le_log zero_lt_one h2
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) hr).ne',
      Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp, Real.log_exp, Real.log_one] at hl
    exact hl
  have hv1 : v ≤ B - ε * Real.log r := by
    have := mul_le_mul_of_nonneg_left hlog1 hε.le
    have hmul : ε * (v / ε + (-B / ε + Real.log r)) = v - B + ε * Real.log r := by
      field_simp [hε.ne']; ring
    linarith
  have hv2 : -B - ε * Real.log r ≤ v := by
    have := mul_le_mul_of_nonneg_left hlog2 hε.le
    have hmul : ε * (v / ε + (B / ε + Real.log r)) = v + B + ε * Real.log r := by
      field_simp [hε.ne']; ring
    linarith
  have hε1 : ε * (-|Real.log r|) ≤ ε * Real.log r :=
    mul_le_mul_of_nonneg_left (neg_abs_le (Real.log r)) hε.le
  have hε2 : ε * Real.log r ≤ ε * |Real.log r| :=
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log r)) hε.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem lintegral_sandwich_of_bound {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {c_m : (∀ i, X i) → ℝ} {B : ℝ} (hc_m_bdd : ∀ x, |c_m x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) (φ : ∀ i, X i → ℝ) (i : Fin m) (x_i : X i) :
    let μ_minus := Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1
    let I_minus := ∫⁻ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
      ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j)) / ε)) ∂μ_minus
    let Z_minus := ∫⁻ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
      ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        c_m (spliceCoord i x_i y_minus)) / ε)) ∂μ_minus
    ENNReal.ofReal (Real.exp (-B / ε)) * I_minus ≤ Z_minus ∧
      Z_minus ≤ ENNReal.ofReal (Real.exp (B / ε)) * I_minus := by
  dsimp only
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y_minus ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hB_le : -B ≤ -c_m (spliceCoord i x_i y_minus) := by
      linarith [le_abs_self (c_m (spliceCoord i x_i y_minus)), hc_m_bdd (spliceCoord i x_i y_minus)]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y_minus ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hB_le : -c_m (spliceCoord i x_i y_minus) ≤ B := by
      linarith [neg_abs_le (c_m (spliceCoord i x_i y_minus)), hc_m_bdd (spliceCoord i x_i y_minus)]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hε.le

/-- Any Borel measurable tuple `φ` satisfying `IsSchroedingerPotential c ε μ φ` for `c`
continuous on compact product support `Set.univ.pi K` is `(μ i)`-almost everywhere uniformly
bounded on every coordinate `i`. -/
theorem exists_bounded_ae_eq_of_isSchroedingerPotential {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hschr : IsSchroedingerPotential c ε μ φ) :
    ∃ (φ' : ∀ i, X i → ℝ) (C : Fin m → ℝ),
      (∀ i, Measurable (φ' i)) ∧ (∀ i x, |φ' i x| ≤ C i) ∧ (∀ i, φ' i =ᵐ[μ i] φ i) := by
  obtain ⟨c_m, B, hc_m_meas, hB_nn, hc_m_bdd, _, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  have hschr_m : IsSchroedingerPotential c_m ε μ φ := by
    rwa [isSchroedingerPotential_iff, gibbsPlan_eq_of_ae_cost_eq hc_m_ae φ]
  have hcoord : ∀ i : Fin m, ∃ (φ'_i : X i → ℝ) (C_i : ℝ),
      Measurable φ'_i ∧ (∀ x, |φ'_i x| ≤ C_i) ∧ φ'_i =ᵐ[μ i] φ i := by
    intro i
    let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
    let Z_minus : X i → ℝ≥0∞ := fun x_i ↦
      ∫⁻ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
          c_m (spliceCoord i x_i y_minus)) / ε)) ∂μ_minus
    let I_minus : ℝ≥0∞ :=
      ∫⁻ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j)) / ε))
        ∂μ_minus
    have hZ_meas : Measurable Z_minus := by
      have hm_joint : Measurable (fun q : X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ↦
          ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (q.2 j) -
            c_m (spliceCoord i q.1 q.2)) / ε))) := by
        refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (Measurable.div_const (Measurable.sub ?_
            (hc_m_meas.comp (measurable_spliceCoord_b i))) ε))
        exact Finset.measurable_sum Finset.univ fun j _ ↦
          (hφm j.1).comp ((measurable_pi_apply j).comp measurable_snd)
      exact hm_joint.lintegral_prod_right'
    have hZ_lo : ∀ x_i, ENNReal.ofReal (Real.exp (-B / ε)) * I_minus ≤ Z_minus x_i :=
      fun x_i ↦ (lintegral_sandwich_of_bound hc_m_bdd hε φ i x_i).1
    have hZ_hi : ∀ x_i, Z_minus x_i ≤ ENNReal.ofReal (Real.exp (B / ε)) * I_minus :=
      fun x_i ↦ (lintegral_sandwich_of_bound hc_m_bdd hε φ i x_i).2
    let dens : X i → ℝ≥0∞ := fun x_i ↦ ENNReal.ofReal (Real.exp (φ i x_i / ε)) * Z_minus x_i
    have hdens_meas : Measurable dens :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hφm i).div_const ε))).mul
        hZ_meas
    have hdens_eq : (μ i).withDensity dens = μ i := by
      suffices h_eq : (μ i).withDensity dens = (gibbsPlan c_m ε μ φ).map (Function.eval i) from
        h_eq.trans (hschr_m.marginal_eq i)
      refine Measure.ext fun A hA ↦ ?_
      rw [withDensity_apply _ hA, Measure.map_apply (measurable_pi_apply i) hA,
        gibbsPlan_def, withDensity_apply _ (measurable_pi_apply i hA)]
      have hcomp_mp := measurePreserving_spliceMeas' μ i
      rw [← hcomp_mp.setLIntegral_comp_preimage_emb (spliceMeas' X i).measurableEmbedding
        (fun x ↦ ENNReal.ofReal (Real.exp ((∑ j, φ j (x j) - c_m x) / ε)))
        (Function.eval i ⁻¹' A)]
      have hpre : spliceMeas' X i ⁻¹' (Function.eval i ⁻¹' A) = A ×ˢ Set.univ := by
        ext ⟨x_i, y_minus⟩
        simp [spliceMeas'_apply, spliceCoord_self_b]
      rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod]
      swap
      · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (Measurable.div_const (Measurable.sub
            (Finset.measurable_sum Finset.univ fun j _ ↦
              (hφm j).comp ((measurable_pi_apply j).comp (spliceMeas' X i).measurable))
            (hc_m_meas.comp (spliceMeas' X i).measurable)) ε))).aemeasurable
      refine setLIntegral_congr_fun hA fun x_i _ ↦ ?_
      have hfactor : ∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          ENNReal.ofReal (Real.exp ((∑ j, φ j (spliceMeas' X i (x_i, y_minus) j) -
            c_m (spliceMeas' X i (x_i, y_minus))) / ε)) =
          ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
            ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c_m (spliceCoord i x_i y_minus)) / ε)) := fun y_minus ↦ by
        rw [spliceMeas'_apply, sum_spliceCoord_b]
        have harg : (φ i x_i + ∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c_m (spliceCoord i x_i y_minus)) / ε =
            φ i x_i / ε + (∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c_m (spliceCoord i x_i y_minus)) / ε := by ring
        rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae_dens : dens =ᵐ[μ i] 1 :=
      (withDensity_eq_iff_of_sigmaFinite hdens_meas.aemeasurable
        aemeasurable_const).1 (by simpa using hdens_eq)
    obtain ⟨x₀, hx₀⟩ := hae_dens.exists
    simp only [dens, Pi.one_apply] at hx₀
    have hI_ne0 : I_minus ≠ 0 := by
      intro h0
      have hZ0 : Z_minus x₀ = 0 := le_antisymm (by simpa [h0] using hZ_hi x₀) bot_le
      simp [hZ0] at hx₀
    have hI_netop : I_minus ≠ ⊤ := by
      intro htop
      have hposB : ENNReal.ofReal (Real.exp (-B / ε)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      have hZtop : Z_minus x₀ = ⊤ :=
        top_le_iff.1 (by simpa [htop, ENNReal.mul_top hposB] using hZ_lo x₀)
      have hpose : ENNReal.ofReal (Real.exp (φ i x₀ / ε)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      have h1top : (1 : ℝ≥0∞) = ⊤ := by
        simpa [hZtop, ENNReal.mul_top hpose] using hx₀.symm
      exact ENNReal.one_ne_top h1top
    let r : ℝ := I_minus.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hI_ne0 hI_netop
    have hI_eq : ENNReal.ofReal r = I_minus := ENNReal.ofReal_toReal hI_netop
    let C_i : ℝ := B + ε * |Real.log r|
    have hC_nn : 0 ≤ C_i := add_nonneg hB_nn (mul_nonneg hε.le (abs_nonneg _))
    have hae_bdd : ∀ᵐ x_i ∂μ i, |φ i x_i| ≤ C_i := by
      filter_upwards [hae_dens] with x_i hx_i
      simp only [dens, Pi.one_apply] at hx_i
      have hlo1 : ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
          (ENNReal.ofReal (Real.exp (-B / ε)) * ENNReal.ofReal r) ≤ 1 := by
        calc ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
              (ENNReal.ofReal (Real.exp (-B / ε)) * ENNReal.ofReal r)
            ≤ ENNReal.ofReal (Real.exp (φ i x_i / ε)) * Z_minus x_i := by
              rw [hI_eq]; exact mul_le_mul' le_rfl (hZ_lo x_i)
          _ = 1 := hx_i
      have hhi1 : 1 ≤ ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
          (ENNReal.ofReal (Real.exp (B / ε)) * ENNReal.ofReal r) := by
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (φ i x_i / ε)) * Z_minus x_i := hx_i.symm
          _ ≤ ENNReal.ofReal (Real.exp (φ i x_i / ε)) *
              (ENNReal.ofReal (Real.exp (B / ε)) * ENNReal.ofReal r) := by
              rw [hI_eq]; exact mul_le_mul' le_rfl (hZ_hi x_i)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_one] at hlo1
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hhi1
      have hhi1' : 1 ≤ Real.exp (φ i x_i / ε) * (Real.exp (B / ε) * r) := by
        simpa [ENNReal.toReal_ofReal (mul_pos (Real.exp_pos _)
          (mul_pos (Real.exp_pos _) hr_pos)).le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi1
      exact abs_le_bound_of_sandwich hε hr_pos hlo1 hhi1'
    let S_i : Set (X i) := {x_i | |φ i x_i| ≤ C_i}
    have hS_meas : MeasurableSet S_i :=
      measurableSet_le (continuous_abs.measurable.comp (hφm i)) measurable_const
    refine ⟨S_i.indicator (φ i), C_i, (hφm i).indicator hS_meas, fun x_i ↦ ?_, ?_⟩
    · by_cases hxS : x_i ∈ S_i
      · rw [Set.indicator_of_mem hxS]; exact hxS
      · simpa [Set.indicator_of_notMem hxS] using hC_nn
    · exact hae_bdd.mono fun x_i hx_i ↦ Set.indicator_of_mem hx_i (φ i)
  choose φ' C hφ'm hφ'bdd hφ'ae using hcoord
  exact ⟨φ', C, hφ'm, hφ'bdd, hφ'ae⟩

/-- Any Borel measurable tuple `φ` solving the Schrödinger system (`\label{eq:Ssystem}`) for `c`
continuous on compact product support `Set.univ.pi K` is `(μ i)`-almost everywhere uniformly
bounded on every coordinate `i`. -/
theorem exists_bounded_ae_eq_of_schroedingerSystem {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hsys : ∀ i : Fin m, ∀ᵐ x_i ∂μ i,
      φ i x_i = -ε * Real.log
        (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c (spliceCoord i x_i y_minus)) / ε)
          ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)) :
    ∃ (φ' : ∀ i, X i → ℝ) (C : Fin m → ℝ),
      (∀ i, Measurable (φ' i)) ∧ (∀ i x, |φ' i x| ≤ C i) ∧ (∀ i, φ' i =ᵐ[μ i] φ i) := by
  obtain ⟨c_m, B, hc_m_meas, hB_nn, hc_m_bdd, hc_m_eq, _⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  let J : Fin m → ℝ≥0∞ := fun i ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (φ i x / ε)) ∂μ i
  have hJ_pos : ∀ i : Fin m, 0 < J i := fun i ↦ by
    rw [pos_iff_ne_zero]
    intro h0
    have hm_exp : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (φ i x / ε))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hφm i).div_const ε))
    obtain ⟨x, hx⟩ := (lintegral_eq_zero_iff hm_exp).1 h0 |>.exists
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx
  let I_minus : Fin m → ℝ≥0∞ := fun i ↦
    ∫⁻ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
      ENNReal.ofReal (Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j)) / ε))
      ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1
  have hI_eq_prod : ∀ i : Fin m, I_minus i = ∏ j : {j : Fin m // j ≠ i}, J j.1 := fun i ↦ by
    dsimp only [I_minus, J]
    have hfn_eq : (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
        ENNReal.ofReal (Real.exp ((∑ j, φ j.1 (y_minus j)) / ε))) =
        fun y_minus ↦ ∏ j, ENNReal.ofReal (Real.exp (φ j.1 (y_minus j) / ε)) := by
      ext y_minus
      rw [Finset.sum_div, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le]
    rw [hfn_eq]
    exact TauCeti.lintegral_fintype_prod_eq_prod (fun j : {j : Fin m // j ≠ i} ↦ μ j.1)
      fun j ↦ ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hφm j.1).div_const ε))
  have hsys_m : ∀ i : Fin m, ∀ᵐ x_i ∂μ i,
      φ i x_i = -ε * Real.log
        (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c_m (spliceCoord i x_i y_minus)) / ε)
          ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) := by
    intro i
    filter_upwards [hsys i, ae_iff.2 (hμK i)] with x_i hx hxK
    have hcongr := integral_congr_ae (ae_slice_integrand_eq hK hμK hc_m_eq (ε := ε)
      (φ₁ := φ) (φ₂ := φ) (fun _ ↦ Filter.EventuallyEq.rfl) i hxK)
    rw [hx, hcongr]
  have h_of_others_ne_top : ∀ i : Fin m, (∀ j : {j : Fin m // j ≠ i}, J j.1 ≠ ⊤) →
      ∃ C_i : ℝ, 0 ≤ C_i ∧ (∀ᵐ x_i ∂μ i, |φ i x_i| ≤ C_i) ∧ J i ≠ ⊤ := by
    intro i hne_top
    let μ_minus := Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1
    have hI_pos : 0 < I_minus i := by
      rw [hI_eq_prod i, pos_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hJ_pos j.1).ne'
    have hI_netop : I_minus i ≠ ⊤ := by
      rw [hI_eq_prod i]
      exact ENNReal.prod_ne_top fun j _ ↦ hne_top j
    let r : ℝ := (I_minus i).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hI_pos.ne' hI_netop
    have hI_eq : ENNReal.ofReal r = I_minus i := ENNReal.ofReal_toReal hI_netop
    let C_i : ℝ := B + ε * |Real.log r|
    have hC_nn : 0 ≤ C_i := add_nonneg hB_nn (mul_nonneg hε.le (abs_nonneg _))
    let f_x : X i → (∀ j : {j : Fin m // j ≠ i}, X j.1) → ℝ := fun x_i y_minus ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
        c_m (spliceCoord i x_i y_minus)) / ε)
    have hf_meas : ∀ x_i, Measurable (f_x x_i) := fun x_i ↦
      Real.measurable_exp.comp (Measurable.div_const (Measurable.sub
        (Finset.measurable_sum Finset.univ fun j _ ↦ (hφm j.1).comp (measurable_pi_apply j))
        (hc_m_meas.comp (measurable_spliceCoord_fix_b i x_i))) ε)
    have hf_int : ∀ x_i, Integrable (f_x x_i) μ_minus := fun x_i ↦ by
      refine ⟨(hf_meas x_i).aestronglyMeasurable, lt_top_iff_ne_top.2 ?_⟩
      have hfn : (fun y_minus ↦ ‖f_x x_i y_minus‖ₑ) =
          fun y_minus ↦ ENNReal.ofReal (f_x x_i y_minus) :=
        funext fun y_minus ↦ Real.eNorm_of_nonneg (Real.exp_pos _).le
      change (∫⁻ y_minus, ‖f_x x_i y_minus‖ₑ ∂μ_minus) ≠ ⊤
      rw [hfn]
      have hhi := (lintegral_sandwich_of_bound (μ := μ) hc_m_bdd hε φ i x_i).2
      change (∫⁻ y_minus, ENNReal.ofReal (f_x x_i y_minus) ∂μ_minus) ≤
        ENNReal.ofReal (Real.exp (B / ε)) * I_minus i at hhi
      have hmul_ne : ENNReal.ofReal (Real.exp (B / ε)) * I_minus i ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_netop
      exact ne_top_of_le_ne_top hmul_ne hhi
    have hZ_bounds : ∀ x_i, Real.exp (-B / ε) * r ≤ (∫ y_minus, f_x x_i y_minus ∂μ_minus) ∧
        (∫ y_minus, f_x x_i y_minus ∂μ_minus) ≤ Real.exp (B / ε) * r := fun x_i ↦ by
      have h_ofReal_int :
          ENNReal.ofReal (∫ y_minus, f_x x_i y_minus ∂μ_minus) =
            ∫⁻ y_minus, ENNReal.ofReal (f_x x_i y_minus) ∂μ_minus :=
        ofReal_integral_eq_lintegral_ofReal (hf_int x_i) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      have hsand := lintegral_sandwich_of_bound (μ := μ) hc_m_bdd hε φ i x_i
      dsimp only at hsand
      change ENNReal.ofReal (Real.exp (-B / ε)) * I_minus i ≤
          ∫⁻ y_minus, ENNReal.ofReal (f_x x_i y_minus) ∂μ_minus ∧
        ∫⁻ y_minus, ENNReal.ofReal (f_x x_i y_minus) ∂μ_minus ≤
          ENNReal.ofReal (Real.exp (B / ε)) * I_minus i at hsand
      rw [← h_ofReal_int, ← hI_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hsand
      have hlo : Real.exp (-B / ε) * r ≤ ∫ y_minus, f_x x_i y_minus ∂μ_minus :=
        (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).1 hsand.1
      have hhi : ∫ y_minus, f_x x_i y_minus ∂μ_minus ≤ Real.exp (B / ε) * r :=
        (ENNReal.ofReal_le_ofReal_iff (mul_pos (Real.exp_pos _) hr_pos).le).1 hsand.2
      exact ⟨hlo, hhi⟩
    have hae_bdd : ∀ᵐ x_i ∂μ i, |φ i x_i| ≤ C_i := by
      filter_upwards [hsys_m i] with x_i hx_i
      have hZ_lo := (hZ_bounds x_i).1
      have hZ_hi := (hZ_bounds x_i).2
      have hZ_pos : 0 < ∫ y_minus, f_x x_i y_minus ∂μ_minus :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr_pos) hZ_lo
      have hexp_eq : Real.exp (φ i x_i / ε) = (∫ y_minus, f_x x_i y_minus ∂μ_minus)⁻¹ := by
        have hdiv : φ i x_i / ε = -Real.log (∫ y_minus, f_x x_i y_minus ∂μ_minus) := by
          rw [hx_i]
          field_simp [hε.ne']
          rfl
        rw [hdiv, Real.exp_neg, Real.exp_log hZ_pos]
      have h1 : Real.exp (φ i x_i / ε) * (Real.exp (-B / ε) * r) ≤ 1 := by
        rw [hexp_eq]
        exact (inv_mul_le_one₀ hZ_pos).2 hZ_lo
      have h2 : 1 ≤ Real.exp (φ i x_i / ε) * (Real.exp (B / ε) * r) := by
        rw [hexp_eq]
        exact (one_le_inv_mul₀ hZ_pos).2 hZ_hi
      exact abs_le_bound_of_sandwich hε hr_pos h1 h2
    have hJ_ne : J i ≠ ⊤ := by
      let M_i : ℝ := Real.exp (C_i / ε)
      have hle_J : J i ≤ ENNReal.ofReal M_i := by
        calc J i ≤ ∫⁻ _ : X i, ENNReal.ofReal M_i ∂μ i := by
              refine lintegral_mono_ae (hae_bdd.mono fun x_i hx_i ↦ ?_)
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
              exact div_le_div_of_nonneg_right ((le_abs_self _).trans hx_i) hε.le
          _ = ENNReal.ofReal M_i := by simp
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_J
    exact ⟨C_i, hC_nn, hae_bdd, hJ_ne⟩
  have hJ_ne_top : ∀ i : Fin m, J i ≠ ⊤ := by
    intro i htop
    by_cases hex : ∀ j : {j : Fin m // j ≠ i}, J j.1 ≠ ⊤
    · obtain ⟨_, _, _, hne⟩ := h_of_others_ne_top i hex
      exact hne htop
    · rw [not_forall] at hex
      rcases hex with ⟨j₀, hj₀⟩
      have hj₀' : J j₀.1 = ⊤ := not_ne_iff.1 hj₀
      have hI_top : I_minus i = ⊤ := by
        rw [hI_eq_prod i, ← Finset.mul_prod_erase Finset.univ
          (fun j : {j : Fin m // j ≠ i} ↦ J j.1) (Finset.mem_univ j₀), hj₀',
          ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hJ_pos k.1).ne')]
      have hphi_zero : φ i =ᵐ[μ i] 0 := by
        filter_upwards [hsys_m i] with x_i hx_i
        let f_x : (∀ j : {j : Fin m // j ≠ i}, X j.1) → ℝ := fun y_minus ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c_m (spliceCoord i x_i y_minus)) / ε)
        have hnot_int : ¬ Integrable f_x (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) := by
          intro hint
          have hfin : (∫⁻ y_minus, ENNReal.ofReal (f_x y_minus)
              ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) < ⊤ := by
            have hfn : (fun y_minus ↦ ENNReal.ofReal (f_x y_minus)) =
                fun y_minus ↦ ‖f_x y_minus‖ₑ :=
              funext fun y_minus ↦ (Real.eNorm_of_nonneg (Real.exp_pos _).le).symm
            rw [hfn]
            exact hint.hasFiniteIntegral
          have hlo := (lintegral_sandwich_of_bound (μ := μ) hc_m_bdd hε φ i x_i).1
          have hposB : ENNReal.ofReal (Real.exp (-B / ε)) ≠ 0 :=
            (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          change ENNReal.ofReal (Real.exp (-B / ε)) * I_minus i ≤
            ∫⁻ y_minus, ENNReal.ofReal (f_x y_minus)
              ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1 at hlo
          rw [hI_top, ENNReal.mul_top hposB] at hlo
          exact not_lt_of_ge hlo hfin
        have hzero :
            (∫ y_minus, f_x y_minus ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) = 0 :=
          MeasureTheory.integral_undef hnot_int
        change φ i x_i = -ε * Real.log
          (∫ y_minus, f_x y_minus ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) at hx_i
        rw [hzero, Real.log_zero, mul_zero] at hx_i
        exact hx_i
      have hJ_one : J i = 1 := by
        have hcongr : (fun x ↦ ENNReal.ofReal (Real.exp (φ i x / ε))) =ᵐ[μ i] fun _ ↦ 1 :=
          hphi_zero.mono fun x hx ↦ by simp [hx]
        change ∫⁻ x, ENNReal.ofReal (Real.exp (φ i x / ε)) ∂μ i = 1
        rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, one_mul]
      exact ENNReal.one_ne_top (hJ_one.symm.trans htop)
  have hcoord : ∀ i : Fin m, ∃ (φ'_i : X i → ℝ) (C_i : ℝ),
      Measurable φ'_i ∧ (∀ x, |φ'_i x| ≤ C_i) ∧ φ'_i =ᵐ[μ i] φ i := fun i ↦ by
    obtain ⟨C_i, hC_nn, hae_bdd, -⟩ := h_of_others_ne_top i fun j ↦ hJ_ne_top j.1
    let S_i : Set (X i) := {x_i | |φ i x_i| ≤ C_i}
    have hS_meas : MeasurableSet S_i :=
      measurableSet_le (continuous_abs.measurable.comp (hφm i)) measurable_const
    refine ⟨S_i.indicator (φ i), C_i, (hφm i).indicator hS_meas, fun x_i ↦ ?_, ?_⟩
    · by_cases hxS : x_i ∈ S_i
      · rw [Set.indicator_of_mem hxS]; exact hxS
      · simpa [Set.indicator_of_notMem hxS] using hC_nn
    · exact hae_bdd.mono fun x_i hx_i ↦ Set.indicator_of_mem hx_i (φ i)
  choose φ' C hφ'm hφ'bdd hφ'ae using hcoord
  exact ⟨φ', C, hφ'm, hφ'bdd, hφ'ae⟩

end BorelBoundedness

section ContinuousOnSchroedinger

/-- Equivalence of `IsSchroedingerPotential` and the Schrödinger system (`\label{eq:Ssystem}`)
for arbitrary Borel measurable potentials `φ` whenever `c` is continuous on compact marginal
supports `Set.univ.pi K` (no global uniform boundedness on `φ` or ambient measurability of `c`
required). -/
theorem isSchroedingerPotential_iff_schroedingerSystem_of_continuousOn {m : ℕ} [NeZero m]
    {X : Fin m → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i)) :
    IsSchroedingerPotential c ε μ φ ↔
      ∀ i : Fin m, ∀ᵐ x_i ∂μ i,
        φ i x_i = -ε * Real.log
          (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
            Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε)
            ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) := by
  obtain ⟨c_m, B, hc_m_meas, hB_nn, hc_m_bdd, hc_m_eq, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  let c' : (∀ i, X i) → ℝ := fun x ↦ c_m x + B
  have hc'_meas : Measurable c' := hc_m_meas.add measurable_const
  have hc'_nonneg : ∀ x, 0 ≤ c' x := fun x ↦ by
    linarith [neg_abs_le (c_m x), hc_m_bdd x]
  let s : ℝ := B / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = B := sum_div_card_fin_b m B
  let toShifted : (∀ i, X i → ℝ) → (∀ i, X i → ℝ) := fun ψ i x ↦ ψ i x + s
  have hgibbs_shift : ∀ ψ : ∀ i, X i → ℝ,
      gibbsPlan c ε μ ψ = gibbsPlan c' ε μ (toShifted ψ) := fun ψ ↦ by
    rw [gibbsPlan_eq_of_ae_cost_eq hc_m_ae.symm ψ]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hsum_eq : ∑ i, toShifted ψ i (x i) = ∑ i, ψ i (x i) + B := by
      simp only [toShifted, Finset.sum_add_distrib, hsum_s]
    have harg : (∑ i, toShifted ψ i (x i) - c' x) / ε = (∑ i, ψ i (x i) - c_m x) / ε := by
      dsimp only [c']; rw [hsum_eq]; ring
    dsimp only
    rw [harg]
  have hsys_equiv : ∀ (ψ : ∀ i, X i → ℝ) (C : Fin m → ℝ),
      (∀ i, Measurable (ψ i)) → (∀ i x, |ψ i x| ≤ C i) → (∀ i, ψ i =ᵐ[μ i] φ i) →
      (IsSchroedingerPotential c' ε μ (toShifted ψ) ↔
        ∀ i : Fin m, ∀ᵐ x_i ∂μ i,
          φ i x_i = -ε * Real.log
            (∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
              Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
                c (spliceCoord i x_i y_minus)) / ε)
              ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)) := by
    intro ψ C hψm hC hψae
    have hschr' := isSchroedingerPotential_iff_schroedingerSystem hc'_meas hc'_nonneg hε (μ := μ)
      (φ := toShifted ψ) (C := fun i ↦ C i + |s|)
      (fun i ↦ (hψm i).add measurable_const)
      (fun i x ↦ by have := hC i x; have := abs_add_le (ψ i x) s; linarith)
    rw [hschr']
    refine forall_congr' fun i ↦ ?_
    let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
    have hsum_erase : ∑ _ : {j : Fin m // j ≠ i}, s = B - s := by
      simpa [hsum_s] using sum_erase_const_b i s
    have hZ_rel : ∀ x_i ∈ K i,
        ∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, toShifted ψ j.1 (y_minus j) -
            c' (spliceCoord i x_i y_minus)) / ε) ∂μ_minus =
        Real.exp (-s / ε) *
          ∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
            Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
              c (spliceCoord i x_i y_minus)) / ε) ∂μ_minus := fun x_i hx_i ↦ by
      have hcongr_c := ae_slice_integrand_eq hK hμK hc_m_eq (ε := ε)
        (fun j ↦ (hψae j).symm) i hx_i
      have h_int_eq := integral_congr_ae hcongr_c
      rw [h_int_eq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y_minus ↦ ?_)
      have hsum_pt : ∑ j : {j : Fin m // j ≠ i}, toShifted ψ j.1 (y_minus j) =
          ∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) + (B - s) := by
        simp only [toShifted, Finset.sum_add_distrib, hsum_erase]
      dsimp only [c']
      rw [hsum_pt, ← Real.exp_add]
      congr 1; ring
    have hZ_pos : ∀ x_i ∈ K i,
        0 < ∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (y_minus j) -
            c (spliceCoord i x_i y_minus)) / ε) ∂μ_minus := fun x_i hx_i ↦ by
      have h_int_eq := integral_congr_ae
        (ae_slice_integrand_eq hK hμK hc_m_eq (ε := ε) (fun j ↦ (hψae j).symm) i hx_i)
      rw [h_int_eq]
      have hm1 : Measurable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) -
            c_m (spliceCoord i x_i y_minus)) / ε)) :=
        Real.measurable_exp.comp (Measurable.div_const (Measurable.sub
          (Finset.measurable_sum Finset.univ fun j _ ↦ (hψm j.1).comp (measurable_pi_apply j))
          (hc_m_meas.comp (measurable_spliceCoord_fix_b i x_i))) ε)
      have h_int : Integrable (fun y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
          Real.exp ((∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) -
            c_m (spliceCoord i x_i y_minus)) / ε)) μ_minus := by
        refine Integrable.of_bound hm1.aestronglyMeasurable
          (Real.exp ((∑ j : {j : Fin m // j ≠ i}, C j.1 + B) / ε)) (ae_of_all _ fun y_minus ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
        have hsum : ∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) ≤
            ∑ j : {j : Fin m // j ≠ i}, C j.1 :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hC j.1 (y_minus j))
        linarith [neg_abs_le (c_m (spliceCoord i x_i y_minus)),
          hc_m_bdd (spliceCoord i x_i y_minus)]
      exact integral_exp_pos h_int
    have hae_xi : ∀ᵐ x_i ∂μ i, x_i ∈ K i := ae_iff.2 (hμK i)
    have hmul_s : -ε * (-s / ε) = s := by field_simp [hε.ne']
    constructor
    · intro h
      filter_upwards [h, hψae i, hae_xi] with x_i hx hpx hxK
      rw [hZ_rel x_i hxK, Real.log_mul (Real.exp_pos _).ne' (hZ_pos x_i hxK).ne',
        Real.log_exp] at hx
      dsimp only [toShifted] at hx
      linarith
    · intro h
      filter_upwards [h, hψae i, hae_xi] with x_i hx hpx hxK
      rw [hZ_rel x_i hxK, Real.log_mul (Real.exp_pos _).ne' (hZ_pos x_i hxK).ne', Real.log_exp]
      dsimp only [toShifted]
      linarith
  constructor
  · intro hschr
    obtain ⟨ψ, C, hψm, hC, hψae⟩ :=
      exists_bounded_ae_eq_of_isSchroedingerPotential hK hμK hc hε hφm hschr
    have hschr' : IsSchroedingerPotential c' ε μ (toShifted ψ) := by
      rwa [isSchroedingerPotential_iff, ← hgibbs_shift ψ, gibbsPlan_eq_of_ae_coord_eq hψae]
    exact (hsys_equiv ψ C hψm hC hψae).1 hschr'
  · intro hsys
    obtain ⟨ψ, C, hψm, hC, hψae⟩ :=
      exists_bounded_ae_eq_of_schroedingerSystem hK hμK hc hε hφm hsys
    have hschr' := (hsys_equiv ψ C hψm hC hψae).2 hsys
    rwa [isSchroedingerPotential_iff, ← hgibbs_shift ψ, gibbsPlan_eq_of_ae_coord_eq hψae] at hschr'

private theorem motEps_eq_of_ae_cost_eq {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {c c' : (∀ i, X i) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {μ : ∀ i, Measure (X i)} (hcc' : c =ᵐ[Measure.pi μ] c') :
    motEps c' ε μ = motEps c ε μ := by
  simp only [motEps_of_pos hε]
  congr 1
  ext v
  constructor <;> rintro ⟨γ, hγ, hcγ, hkl, rfl⟩
  · have hac : γ ≪ Measure.pi μ := (InformationTheory.klDiv_ne_top_iff.1 hkl).1
    have hγcc' : c =ᵐ[γ] c' := hac hcc'
    exact ⟨γ, hγ, hcγ.congr hγcc'.symm, hkl, by rw [integral_congr_ae hγcc'.symm]⟩
  · have hac : γ ≪ Measure.pi μ := (InformationTheory.klDiv_ne_top_iff.1 hkl).1
    have hγcc' : c =ᵐ[γ] c' := hac hcc'
    exact ⟨γ, hγ, hcγ.congr hγcc', hkl, by rw [integral_congr_ae hγcc']⟩

/-- Optimality of arbitrary Borel measurable Schrödinger potentials under
`ContinuousOn c (Set.univ.pi K)` (`\label{eq:veps-rewritten}`): if `φ` satisfies
`IsSchroedingerPotential c ε μ φ`, then `gibbsPlan c ε μ φ` attains `motEps c ε μ` and
`motEps c ε μ = dualValue μ φ`. -/
theorem isSchroedingerPotential_optimality_of_continuousOn {m : ℕ} [NeZero m]
    {X : Fin m → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hschr : IsSchroedingerPotential c ε μ φ) :
    let γ_ε := gibbsPlan c ε μ φ
    Integrable c γ_ε ∧
    InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤ ∧
    ∫ x, c x ∂γ_ε + ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal = dualValue μ φ ∧
    motEps c ε μ = dualValue μ φ := by
  obtain ⟨ψ, C, hψm, hC, hψae⟩ :=
    exists_bounded_ae_eq_of_isSchroedingerPotential hK hμK hc hε hφm hschr
  obtain ⟨c_m, M, hc_m_meas, -, hc_m_bdd, _, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  let c' : (∀ i, X i) → ℝ := fun x ↦ c_m x + M
  have hc'_meas : Measurable c' := hc_m_meas.add measurable_const
  have hc'_nonneg : ∀ x, 0 ≤ c' x := fun x ↦ by
    linarith [neg_abs_le (c_m x), hc_m_bdd x]
  have hint_c' : Integrable c' (Measure.pi μ) :=
    Integrable.of_bound hc'_meas.aestronglyMeasurable (2 * M) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc'_nonneg x)]
      linarith [le_abs_self (c_m x), hc_m_bdd x])
  have hae : (fun x ↦ c x + M) =ᵐ[Measure.pi μ] c' :=
    hc_m_ae.symm.mono fun x hx ↦ by dsimp only [c']; rw [hx]
  let s : ℝ := M / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = M := sum_div_card_fin_b m M
  let ψ' : ∀ i, X i → ℝ := fun i x ↦ ψ i x + s
  have hgibbs_ψ : gibbsPlan c ε μ φ = gibbsPlan c ε μ ψ :=
    gibbsPlan_eq_of_ae_coord_eq fun i ↦ (hψae i).symm
  have hgibbs : gibbsPlan c ε μ φ = gibbsPlan c' ε μ ψ' := by
    rw [hgibbs_ψ]
    refine withDensity_congr_ae (hae.mono fun x hx ↦ ?_)
    have hsum_eq : ∑ i, ψ' i (x i) = ∑ i, ψ i (x i) + M := by
      simp only [ψ', Finset.sum_add_distrib, hsum_s]
    simp only [← hx, hsum_eq]
    ring_nf
  have hschr' : IsSchroedingerPotential c' ε μ ψ' := by
    rwa [isSchroedingerPotential_iff, ← hgibbs]
  have hopt' := isSchroedingerPotential_optimality hc'_meas hc'_nonneg hε hint_c'
    (φ := ψ') (C := fun i ↦ C i + |s|) (fun i ↦ (hψm i).add measurable_const)
    (fun i x ↦ by have := hC i x; have := abs_add_le (ψ i x) s; linarith) hschr'
  rcases hopt' with ⟨hint_c', hkl_ne, hobj_eq, hmot_eq⟩
  rw [← hgibbs] at hint_c' hkl_ne hobj_eq
  have : IsProbabilityMeasure (gibbsPlan c ε μ φ) := hschr.isProbabilityMeasure 0
  have hac : gibbsPlan c ε μ φ ≪ Measure.pi μ := by
    rw [hgibbs]; exact withDensity_absolutelyContinuous _ _
  have hae_c : (fun x ↦ c' x - M) =ᵐ[gibbsPlan c ε μ φ] c := by
    filter_upwards [hac hae] with x hx
    linarith
  have hint_c : Integrable c (gibbsPlan c ε μ φ) :=
    (hint_c'.sub (integrable_const M)).congr hae_c
  have hint_eq : ∫ x, c x ∂gibbsPlan c ε μ φ = ∫ x, c' x ∂gibbsPlan c ε μ φ - M := by
    rw [← integral_congr_ae hae_c, integral_sub hint_c' (integrable_const M), integral_const]
    simp
  have hval_ψ : dualValue μ ψ = dualValue μ φ := by
    rw [dualValue_def, dualValue_def]
    exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hψae i)
  have hval_eq : dualValue μ ψ' = dualValue μ φ + M := by
    rw [← hval_ψ, dualValue_def, dualValue_def]
    have hψ_int : ∀ i, Integrable (ψ i) (μ i) := fun i ↦
      Integrable.of_bound (hψm i).aestronglyMeasurable (C i) (ae_of_all _ (hC i))
    have h1 : ∀ i, ∫ x, ψ' i x ∂μ i = ∫ x, ψ i x ∂μ i + s := fun i ↦ by
      rw [integral_add (hψ_int i) (integrable_const _), integral_const]; simp
    simp_rw [h1, Finset.sum_add_distrib, hsum_s]
  have hmot_shift : motEps c' ε μ = motEps c ε μ + M := by
    rw [motEps_eq_of_ae_cost_eq hε hae, motEps_add_const_of_continuousOn hK hμK hc hε.le M]
  refine ⟨hint_c, hkl_ne, ?_, ?_⟩ <;> linarith

end ContinuousOnSchroedinger

end Papers.arxiv_2307_03023
