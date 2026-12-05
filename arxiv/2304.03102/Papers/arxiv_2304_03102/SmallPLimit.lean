module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.SmallPComparison
public import PaperLib.Probability.StatisticalMechanics.GibbsExistence

/-!
# Weak-Limit Specification and Small-Parameter Quasilocal Gibbs Theorem

Weak-$*$ convergence of `approxVolKernel`, construction of the limiting finite-volume specification
`limVolKernel`, verification of the Georgii specification axioms (Markov, exterior measurability,
properness, consistency, quasilocality, and DLR compatibility), and the main theorem
`smallP_quasilocallyGibbs` under standard Lean axioms.

## Main declarations

- `limVolKernel`: weak-$*$ limit Georgii finite-volume specification on `secondLayerSpace G`.
- `isMarkovKernel_limVolKernel`, `isExteriorMeasurableVolKernelOn_limVolKernel`,
  `isProperVolKernelOn_limVolKernel`, `isQuasilocalVolKernelOn_limVolKernel`,
  `isConsistentVolKernelOn_limVolKernel`, `isVolDLRCompatibleOn_limVolKernel`: Georgii
  specification and DLR compatibility properties of `limVolKernel`.
- `smallP_quasilocallyGibbs`: `IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p)`
  for every `p ∈ Set.Ioo 0 (p1Threshold dMax)` on any locally finite tree of maximum degree at
  most `dMax + 1`.

## Source correspondence

Formalizes the weak-$*$ limit construction and Theorem 1 (`thm: NonGibbsGeneral`, part (a)) in
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section WeakLimitSpecification

private lemma tendsto_mul_three_halves_inv_pow (C : ℝ) :
    Tendsto (fun N ↦ C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (3 / 2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))

private lemma exists_approx_measurable_cylinderEventsOn {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (f : C(secondLayerSpace G, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (g : secondLayerSpace G → ℝ),
      Measurable[cylinderEventsOn (secondLayerSpace G) (hG.ballFinset ρ m : Set V)] g ∧
        (∀ ω, |f ω - g ω| ≤ ε) ∧ (∀ ω, ∃ ω₀, g ω = f ω₀) := by
  classical
  have : CompactSpace (secondLayerSpace G) := compactSpace_secondLayerSpace
  have hloc : ∀ ω : secondLayerSpace G, ∃ J : Finset V,
      ∀ η : secondLayerSpace G, (∀ k ∈ J, η.1 k = ω.1 k) → |f η - f ω| < ε / 2 := fun ω ↦ by
    have hnhd : {η : secondLayerSpace G | |f η - f ω| < ε / 2} ∈ 𝓝 ω :=
      f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f ω) (half_pos hε))
    rw [nhds_subtype, Filter.mem_comap, nhds_pi] at hnhd
    obtain ⟨t, ht, hsub⟩ := hnhd
    obtain ⟨J, hJf, U, hU, hJU⟩ := Filter.mem_pi.mp ht
    refine ⟨hJf.toFinset, fun η heq ↦ hsub (hJU fun k hk ↦ ?_)⟩
    rw [heq k (hJf.mem_toFinset.mpr hk)]; exact mem_of_mem_nhds (hU k)
  choose J hJ using hloc
  let U : secondLayerSpace G → Set (secondLayerSpace G) :=
    fun ω ↦ {η : secondLayerSpace G | ∀ k ∈ J ω, η.1 k = ω.1 k}
  have hU_open : ∀ ω, IsOpen (U ω) := fun ω ↦ by
    rw [show U ω = ⋂ k ∈ J ω, (fun η : secondLayerSpace G ↦ η.1 k) ⁻¹' {ω.1 k} from by
      ext; simp [U]]
    exact (J ω).finite_toSet.isOpen_biInter fun k _ ↦
      (isOpen_discrete _).preimage ((continuous_apply k).comp continuous_subtype_val)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun ω _ ↦
    Set.mem_iUnion.mpr ⟨ω, fun _ _ ↦ rfl⟩
  obtain ⟨m, hm⟩ := exists_ballFinset_superset hG ρ (s.biUnion J)
  let B := hG.ballFinset ρ m
  let res : secondLayerSpace G → (B → Bool) := fun η k ↦ η.1 k.1
  let val : (B → Bool) → ℝ := fun v ↦ if h : ∃ ω, res ω = v then f h.choose else 0
  have hg_meas :
      Measurable[cylinderEventsOn (secondLayerSpace G) (B : Set V)] (val ∘ res) := by
    rw [cylinderEventsOn_eq_comap_restrict (secondLayerSpace G) (B : Set V)]
    exact Measurable.of_discrete.comp (measurable_iff_comap_le.mpr le_rfl)
  refine ⟨m, val ∘ res, hg_meas, fun η ↦ ?_, fun η ↦ ?_⟩
  · have hex : ∃ ω, res ω = res η := ⟨η, rfl⟩
    let ω₀ := hex.choose
    have hω₀_eq : ∀ k ∈ B, ω₀.1 k = η.1 k := fun k hk ↦ congrFun hex.choose_spec ⟨k, hk⟩
    have hη_mem := hs (Set.mem_univ η)
    simp only [Set.mem_iUnion, exists_prop] at hη_mem
    obtain ⟨ωi, hωis, hηUi⟩ := hη_mem
    have hJsub : J ωi ⊆ B := (Finset.subset_biUnion_of_mem J hωis).trans (hm m le_rfl)
    have h1 := hJ ωi η hηUi
    have h2 := hJ ωi ω₀ fun k hk ↦ (hω₀_eq k (hJsub hk)).trans (hηUi k hk)
    have hval_eq : (val ∘ res) η = f ω₀ := dite_eq_left hex
    rw [hval_eq]; linarith [abs_sub_le (f η) (f ωi) (f ω₀), abs_sub_comm (f ω₀) (f ωi)]
  · have hex : ∃ ω, res ω = res η := ⟨η, rfl⟩
    exact ⟨hex.choose, dite_eq_left hex⟩

private lemma cauchySeq_approxVolKernel_integral {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dMax : ℕ} (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) (η' : secondLayerSpace G)
    (f : C(secondLayerSpace G, ℝ)) :
    CauchySeq fun n ↦ ∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n η') := by
  have : CompactSpace (secondLayerSpace G) := compactSpace_secondLayerSpace
  have : Countable V := hG.countable_of_locallyFinite
  have hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  let Mf := ‖BoundedContinuousFunction.mkOfCompact f‖
  have hf_bdd : ∀ ω', |f ω'| ≤ Mf := fun ω' ↦ by
    simpa [Mf, Real.norm_eq_abs] using
      (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm ω'
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨m, g', hg'_cyl, hfg', hg'_img⟩ :=
    exists_approx_measurable_cylinderEventsOn hG ρ f (half_pos (half_pos hε))
  have hg'_bdd : ∀ ω', |g' ω'| ≤ Mf := fun ω' ↦ by
    obtain ⟨ω₀, hω₀⟩ := hg'_img ω'; rw [hω₀]; exact hf_bdd ω₀
  obtain ⟨C, hC_nn, hC⟩ := approxVolKernel_integral_sub_le hG ρ hdeg hp Λ (hG.ballFinset ρ m) Mf
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_mul_three_halves_inv_pow C)
    (ε / 3) (by positivity)
  let N := max N₀ (radBound (G := G) Λ ρ)
  refine ⟨N + 1, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  have hint_diff : ∀ n, |∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n η') -
      ∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n η')| ≤ ε / 4 := fun n ↦ by
    have := isMarkovKernel_approxVolKernel hp01 hG ρ Λ n
    have hm_f : Integrable f (approxVolKernel p hG ρ Λ n η') :=
      Integrable.of_bound f.continuous.measurable.aestronglyMeasurable Mf
        (Eventually.of_forall fun ω' ↦ (Real.norm_eq_abs _).trans_le (hf_bdd ω'))
    have hm_g : Integrable g' (approxVolKernel p hG ρ Λ n η') :=
      Integrable.of_bound (hg'_cyl.mono (cylinderEventsOn_le _ _) le_rfl).aestronglyMeasurable
        Mf (Eventually.of_forall fun ω' ↦ (Real.norm_eq_abs _).trans_le (hg'_bdd ω'))
    rw [← integral_sub hm_f hm_g, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω' ↦
      (Real.norm_eq_abs _).trans_le (hfg' ω'))).trans_eq (by simp; ring)
  have hC_N : C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) < ε / 3 := by
    have h := hN₀ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (by positivity))] at h
  have hgg := hC g' hg'_cyl hg'_bdd N n₁ n₂ η' η' (le_max_right _ _) hn₁ hn₂ (fun _ _ ↦ rfl)
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n₁ η'))
    (∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n₁ η'))
    (∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n₂ η')),
    abs_sub_le (∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n₁ η'))
    (∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n₂ η'))
    (∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n₂ η')),
    hint_diff n₁, hint_diff n₂, abs_sub_comm (∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n₂ η'))
    (∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n₂ η'))]

private noncomputable def limVolProb {V : Type*} {G : SimpleGraph V} {dMax : ℕ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) (η' : secondLayerSpace G) :
    Measure (secondLayerSpace G) := by
  classical
  have : Countable V := hG.countable_of_locallyFinite
  have : CompactSpace (secondLayerSpace G) := compactSpace_secondLayerSpace
  let hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  let μs : ℕ → ProbabilityMeasure (secondLayerSpace G) := fun n ↦
    ⟨approxVolKernel p hG ρ Λ n η',
      (isMarkovKernel_approxVolKernel hp01 hG ρ Λ n).isProbabilityMeasure η'⟩
  exact ((exists_mapClusterPt_probabilityMeasure (L := atTop) μs).choose :
    Measure (secondLayerSpace G))

private lemma isProbabilityMeasure_limVolProb {V : Type*} {G : SimpleGraph V} {dMax : ℕ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) (η' : secondLayerSpace G) :
    IsProbabilityMeasure (limVolProb hG ρ hp Λ η') := by
  classical
  have : Countable V := hG.countable_of_locallyFinite
  have : CompactSpace (secondLayerSpace G) := compactSpace_secondLayerSpace
  dsimp only [limVolProb]; infer_instance

private lemma tendsto_limVolProb_integral {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dMax : ℕ} (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) (η' : secondLayerSpace G)
    (f : C(secondLayerSpace G, ℝ)) :
    Tendsto (fun n ↦ ∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n η')) atTop
      (𝓝 (∫ ω', f ω' ∂(limVolProb hG ρ hp Λ η'))) := by
  have : Countable V := hG.countable_of_locallyFinite
  have : CompactSpace (secondLayerSpace G) := compactSpace_secondLayerSpace
  let hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  let μs : ℕ → ProbabilityMeasure (secondLayerSpace G) := fun n ↦
    ⟨approxVolKernel p hG ρ Λ n η',
      (isMarkovKernel_approxVolKernel hp01 hG ρ Λ n).isProbabilityMeasure η'⟩
  let μlim := (exists_mapClusterPt_probabilityMeasure (L := atTop) μs).choose
  have hclus : MapClusterPt μlim atTop μs :=
    (exists_mapClusterPt_probabilityMeasure (L := atTop) μs).choose_spec
  have hclus_f : ClusterPt (∫ ω', f ω' ∂(μlim : Measure _))
      (Filter.map (fun n ↦ ∫ ω', f ω' ∂(μs n : Measure _)) atTop) :=
    (hclus.continuousAt_comp
      (ProbabilityMeasure.continuous_integral_continuousMap f).continuousAt).clusterPt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_approxVolKernel_integral hG ρ hdeg hp Λ η' f)
  have hμs_eq : ∀ dec₁ dec₂ : DecidableEq V,
      (fun n ↦ (⟨@approxVolKernel V dec₁ G p hG _ ρ Λ n η',
        (@isMarkovKernel_approxVolKernel V dec₁ G p hp01 hG _ ρ Λ n).isProbabilityMeasure
          η'⟩ : ProbabilityMeasure _)) =
      (fun n ↦ ⟨@approxVolKernel V dec₂ G p hG _ ρ Λ n η',
        (@isMarkovKernel_approxVolKernel V dec₂ G p hp01 hG _ ρ Λ n).isProbabilityMeasure
          η'⟩) := fun dec₁ dec₂ ↦ by
    cases Subsingleton.elim dec₁ dec₂; rfl
  have heq : (μlim : Measure _) = limVolProb hG ρ hp Λ η' := by
    dsimp only [limVolProb, μlim, μs]
    exact congrArg (fun s ↦ ((exists_mapClusterPt_probabilityMeasure (L := atTop) s).choose :
      Measure (secondLayerSpace G))) (hμs_eq _ _)
  rw [← heq]
  simpa [μs] using (eq_of_nhds_neBot (hclus_f.mono hL)) ▸ hL

private def cylPiSystem {V : Type*} (G : SimpleGraph V) : Set (Set (secondLayerSpace G)) :=
  { A | ∃ Δ : Finset V, MeasurableSet[cylinderEventsOn (secondLayerSpace G) (Δ : Set V)] A }

private lemma isPiSystem_cylPiSystem {V : Type*} (G : SimpleGraph V) :
    IsPiSystem (cylPiSystem G) := by
  classical
  rintro A₁ ⟨Δ₁, h₁⟩ A₂ ⟨Δ₂, h₂⟩ _
  exact ⟨Δ₁ ∪ Δ₂, (cylinderEventsOn_mono _ Finset.subset_union_left _ h₁).inter
    (cylinderEventsOn_mono _ Finset.subset_union_right _ h₂)⟩

private lemma generateFrom_cylPiSystem {V : Type*} (G : SimpleGraph V) :
    (inferInstance : MeasurableSpace (secondLayerSpace G)) =
      MeasurableSpace.generateFrom (cylPiSystem G) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A ⟨Δ, hA⟩ ↦
    cylinderEventsOn_le _ _ _ hA)
  rw [← cylinderEventsOn_univ (secondLayerSpace G), cylinderEventsOn_def, cylinderEvents_univ]
  change MeasurableSpace.comap (Subtype.val : secondLayerSpace G → V → Bool)
    (⨆ k : V, MeasurableSpace.comap (fun σ : V → Bool ↦ σ k) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]; refine iSup_le fun k ↦ ?_
  rw [MeasurableSpace.comap_comp]; rintro A ⟨s, _, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨{k}, ?_⟩
  rw [cylinderEventsOn_def]
  exact (measurable_cylinderEvent_apply (by simp)).comp (measurable_iff_comap_le.mpr le_rfl)
    (.of_discrete)

private def extPiSystem {V : Type*} (G : SimpleGraph V) (Λ : Finset V) :
    Set (Set (secondLayerSpace G)) :=
  { B | ∃ W : Finset V, (W : Set V) ⊆ (Λ : Set V)ᶜ ∧
    MeasurableSet[cylinderEventsOn (secondLayerSpace G) (W : Set V)] B }

private lemma isPiSystem_extPiSystem {V : Type*} (G : SimpleGraph V) (Λ : Finset V) :
    IsPiSystem (extPiSystem G Λ) := by
  classical
  rintro B₁ ⟨W₁, hW₁, h₁⟩ B₂ ⟨W₂, hW₂, h₂⟩ _
  exact ⟨W₁ ∪ W₂, Finset.coe_union W₁ W₂ ▸ Set.union_subset hW₁ hW₂,
    (cylinderEventsOn_mono _ Finset.subset_union_left _ h₁).inter
      (cylinderEventsOn_mono _ Finset.subset_union_right _ h₂)⟩

private lemma generateFrom_extPiSystem {V : Type*} (G : SimpleGraph V) (Λ : Finset V) :
    cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ =
      MeasurableSpace.generateFrom (extPiSystem G Λ) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B ⟨W, hW, hB⟩ ↦
    cylinderEventsOn_mono _ hW _ hB)
  rw [cylinderEventsOn_def, cylinderEvents, MeasurableSpace.comap_iSup]
  refine iSup_le fun k ↦ ?_
  rw [MeasurableSpace.comap_iSup]; refine iSup_le fun hk ↦ ?_
  rw [MeasurableSpace.comap_comp]; rintro B ⟨s, _, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨{k}, by simpa using hk, ?_⟩
  rw [cylinderEventsOn_def]
  exact (measurable_cylinderEvent_apply (by simp)).comp (measurable_iff_comap_le.mpr le_rfl)
    (.of_discrete)

private lemma tendsto_limVolProb_cyl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dMax : ℕ} (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) (η' : secondLayerSpace G)
    {A : Set (secondLayerSpace G)} (hA : A ∈ cylPiSystem G) :
    Tendsto (fun n ↦ (approxVolKernel p hG ρ Λ n η').real A) atTop
      (𝓝 ((limVolProb hG ρ hp Λ η').real A)) ∧
    Tendsto (fun n ↦ approxVolKernel p hG ρ Λ n η' A) atTop
      (𝓝 (limVolProb hG ρ hp Λ η' A)) := by
  have := isProbabilityMeasure_limVolProb hG ρ hp Λ η'
  have hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  obtain ⟨Δ, hAΔ⟩ := hA
  have hA_amb := cylinderEventsOn_le (secondLayerSpace G) (Δ : Set V) A hAΔ
  let fA : C(secondLayerSpace G, ℝ) :=
    ⟨A.indicator fun _ ↦ (1 : ℝ),
      continuous_of_measurable_cylinderEventsOn (measurable_const.indicator hAΔ)⟩
  have ht := tendsto_limVolProb_integral hG ρ hdeg hp Λ η' fA
  have ht_real : Tendsto (fun n ↦ (approxVolKernel p hG ρ Λ n η').real A) atTop
      (𝓝 ((limVolProb hG ρ hp Λ η').real A)) := by
    simp only [fA, ContinuousMap.coe_mk, ← Pi.one_def, integral_indicator_one hA_amb] at ht
    exact ht
  have ht_enn : Tendsto (fun n ↦ approxVolKernel p hG ρ Λ n η' A) atTop
      (𝓝 (limVolProb hG ρ hp Λ η' A)) := by
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_real
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
    exact h1.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      have := isMarkovKernel_approxVolKernel hp01 hG ρ Λ n
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ⟨ht_real, ht_enn⟩

private lemma limVolProb_ext_measurable {V : Type*} {G : SimpleGraph V}
    {dMax : ℕ} (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V)
    (A : Set (secondLayerSpace G)) (hA : MeasurableSet A) :
    Measurable[cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ]
      fun η' ↦ limVolProb hG ρ hp Λ η' A := by
  let _ := Classical.decEq V
  have hPi : @Measurable (secondLayerSpace G) (Measure (secondLayerSpace G))
      (cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ) inferInstance
      (limVolProb hG ρ hp Λ) := by
    refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (secondLayerSpace G)
      (secondLayerSpace G) (cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ) inferInstance
      (limVolProb hG ρ hp Λ) (fun η' ↦ isProbabilityMeasure_limVolProb hG ρ hp Λ η')
      (cylPiSystem G) (generateFrom_cylPiSystem G) (isPiSystem_cylPiSystem G) fun B hB ↦ ?_
    exact @ENNReal.measurable_of_tendsto (secondLayerSpace G)
      (cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ)
      (fun n η' ↦ approxVolKernel p hG ρ Λ n η' B) _
      (fun n ↦ (approxVolKernel_ext_props p hG ρ Λ n B).1)
      (tendsto_pi_nhds.mpr fun η' ↦ (tendsto_limVolProb_cyl hG ρ hdeg hp Λ η' hB).2)
  exact (@Measure.measurable_coe (secondLayerSpace G) inferInstance A hA).comp hPi

/-- Weak-$*$ limit Georgii finite-volume specification on `secondLayerSpace G` in the small-$p$
regime. -/
noncomputable def limVolKernel {V : Type*} {G : SimpleGraph V} (p : ℝ) (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) (dMax : ℕ) (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) :
    Kernel (secondLayerSpace G) (secondLayerSpace G) := by
  classical
  exact
    { toFun := limVolProb hG ρ hp Λ
      measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦
        (limVolProb_ext_measurable hG ρ hdeg hp Λ A hA).mono (cylinderEventsOn_le _ _) le_rfl }

private lemma limVolKernel_apply_eq {V : Type*} {G : SimpleGraph V} {p : ℝ} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) (η' : secondLayerSpace G) :
    limVolKernel p hG ρ dMax hdeg hp Λ η' = limVolProb hG ρ hp Λ η' := rfl

/-- Every `limVolKernel` is a Markov kernel. -/
theorem isMarkovKernel_limVolKernel {V : Type*} {G : SimpleGraph V} {p : ℝ} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ : Finset V) :
    IsMarkovKernel (limVolKernel p hG ρ dMax hdeg hp Λ) :=
  ⟨fun η' ↦ by rw [limVolKernel_apply_eq]; exact isProbabilityMeasure_limVolProb hG ρ hp Λ η'⟩

/-- `limVolKernel` is exterior-measurable (`cylinderEventsOn S (Λ : Set V)ᶜ`). -/
theorem isExteriorMeasurableVolKernelOn_limVolKernel {V : Type*} {G : SimpleGraph V} {p : ℝ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) :
    IsExteriorMeasurableVolKernelOn (secondLayerSpace G) (limVolKernel p hG ρ dMax hdeg hp) := by
  classical
  rw [isExteriorMeasurableVolKernelOn_iff]
  intro Λ A hA
  simpa only [limVolKernel_apply_eq] using limVolProb_ext_measurable hG ρ hdeg hp Λ A hA

/-- `limVolKernel` is proper on exterior events in `cylinderEventsOn (secondLayerSpace G) Λᶜ`. -/
theorem isProperVolKernelOn_limVolKernel {V : Type*} {G : SimpleGraph V} {p : ℝ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) :
    IsProperVolKernelOn (secondLayerSpace G) (limVolKernel p hG ρ dMax hdeg hp) := by
  classical
  have hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  rw [isProperVolKernelOn_iff]
  intro Λ A hA ω
  have hle : cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ ≤
      (inferInstance : MeasurableSpace (secondLayerSpace G)) :=
    cylinderEventsOn_le (secondLayerSpace G) (Λ : Set V)ᶜ
  have := isMarkovKernel_limVolKernel hG ρ hdeg hp Λ
  have htrim : (limVolKernel p hG ρ dMax hdeg hp Λ ω).trim hle = (Measure.dirac ω).trim hle := by
    refine ext_of_generate_finite (extPiSystem G Λ) (generateFrom_extPiSystem G Λ)
      (isPiSystem_extPiSystem G Λ) (fun B ⟨W, hW, hBW⟩ ↦ ?_) ?_
    · have hBmC : MeasurableSet[cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ] B :=
        cylinderEventsOn_mono _ hW _ hBW
      rw [trim_measurableSet_eq hle hBmC, trim_measurableSet_eq hle hBmC,
        Measure.dirac_apply' _ (hle B hBmC)]
      obtain ⟨R, hR⟩ := exists_ballFinset_superset hG ρ W
      have hsub : ∀ n ≥ R, (W : Set V) ⊆ (hG.ballFinset ρ n \ Λ : Finset V) := fun n hn x hx ↦
        Finset.mem_sdiff.mpr ⟨hR n hn hx, by simpa using hW hx⟩
      have hev : ∀ᶠ n in atTop, approxVolKernel p hG ρ Λ n ω B = B.indicator 1 ω :=
        eventually_atTop.mpr ⟨R, fun n hn ↦
          approxVolKernel_proper_of_subset hp01 hG ρ (hsub n hn) hBW ω⟩
      have ht := (tendsto_limVolProb_cyl hG ρ hdeg hp Λ ω ⟨W, hBW⟩).2
      rw [← limVolKernel_apply_eq hG ρ hdeg hp] at ht
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · rw [trim_measurableSet_eq hle MeasurableSet.univ,
        trim_measurableSet_eq hle MeasurableSet.univ, measure_univ, measure_univ]
  rw [← trim_measurableSet_eq hle hA, htrim, trim_measurableSet_eq hle hA,
    Measure.dirac_apply' _ (hle A hA)]

/-- `limVolKernel` is quasilocal on `secondLayerSpace G`. -/
theorem isQuasilocalVolKernelOn_limVolKernel {V : Type*} {G : SimpleGraph V} {p : ℝ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) :
    IsQuasilocalVolKernelOn (secondLayerSpace G) (limVolKernel p hG ρ dMax hdeg hp) := by
  classical
  rw [isQuasilocalVolKernelOn_iff]
  intro Λ Δ f hf ⟨M, hM⟩ Λs hΛs ε hε
  obtain ⟨C, hC_nn, hC⟩ := approxVolKernel_integral_sub_le hG ρ hdeg hp Λ Δ M
  let fc : C(secondLayerSpace G, ℝ) := ⟨f, continuous_of_measurable_cylinderEventsOn hf⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_mul_three_halves_inv_pow C) ε hε
  let N := max N₀ (radBound (G := G) Λ ρ)
  obtain ⟨K₀, hK₀⟩ := hΛs.exists_subset_finset (hG.ballFinset ρ (N + 1))
  refine ⟨K₀, fun k hk ζ η heq ↦ ?_⟩
  have hζ := tendsto_limVolProb_integral hG ρ hdeg hp Λ ζ fc
  have hη := tendsto_limVolProb_integral hG ρ hdeg hp Λ η fc
  change Tendsto (fun n ↦ ∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n ζ)) atTop
    (𝓝 (∫ ω', f ω' ∂(limVolKernel p hG ρ dMax hdeg hp Λ ζ))) at hζ
  change Tendsto (fun n ↦ ∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n η)) atTop
    (𝓝 (∫ ω', f ω' ∂(limVolKernel p hG ρ dMax hdeg hp Λ η))) at hη
  have hbound : ∀ᶠ n in atTop, |∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n ζ) -
      ∫ ω', f ω' ∂(approxVolKernel p hG ρ Λ n η)| ≤ C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) :=
    eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hC f hf hM N n n ζ η (le_max_right _ _) hn hn
      fun x hx ↦ heq x (hK₀ k hk hx)⟩
  have hC_N : C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) < ε := by
    have h := hN₀ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (by positivity))] at h
  exact (le_of_tendsto (hζ.sub hη).abs hbound).trans hC_N.le

/-- `limVolKernel` satisfies the Georgii consistency condition across nested finite volumes. -/
theorem isConsistentVolKernelOn_limVolKernel {V : Type*} {G : SimpleGraph V} {p : ℝ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) :
    IsConsistentVolKernelOn (secondLayerSpace G) (limVolKernel p hG ρ dMax hdeg hp) := by
  classical
  have : Countable V := hG.countable_of_locallyFinite
  have hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  rw [isConsistentVolKernelOn_iff]
  intro Λ Δ hΛΔ A hA ω
  let γ := limVolKernel p hG ρ dMax hdeg hp
  have := isMarkovKernel_limVolKernel hG ρ hdeg hp Λ
  have := isMarkovKernel_limVolKernel hG ρ hdeg hp Δ
  let ν₁ : Measure (secondLayerSpace G) := (γ Δ ω).bind (γ Λ)
  have hν₁ : ν₁ = γ Δ ω := by
    refine ext_of_generate_finite (cylPiSystem G) (generateFrom_cylPiSystem G)
      (isPiSystem_cylPiSystem G) (fun B ⟨Γ, hBΓ⟩ ↦ ?_) (by simp [ν₁])
    have hB_amb := cylinderEventsOn_le (secondLayerSpace G) (Γ : Set V) B hBΓ
    rw [Measure.bind_apply hB_amb (Kernel.measurable (γ Λ)).aemeasurable]
    let φn : ℕ → secondLayerSpace G → ℝ := fun n η ↦ (approxVolKernel p hG ρ Λ n η).real B
    let φ : secondLayerSpace G → ℝ := fun η ↦ (γ Λ η).real B
    obtain ⟨C, hC_nn, hC⟩ := approxVolKernel_integral_sub_le hG ρ hdeg hp Λ Γ 1
    let fB : secondLayerSpace G → ℝ := B.indicator 1
    have hunif : ∀ N ≥ radBound (G := G) Λ ρ, ∀ n ≥ N + 1, ∀ η,
        |φn n η - φ η| ≤ C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) := fun N hN n hn η ↦ by
      have hm_lim := (tendsto_limVolProb_cyl hG ρ hdeg hp Λ η ⟨Γ, hBΓ⟩).1
      rw [← limVolKernel_apply_eq hG ρ hdeg hp] at hm_lim
      refine le_of_tendsto (tendsto_const_nhds.sub hm_lim).abs (eventually_atTop.mpr
        ⟨N + 1, fun m hm ↦ ?_⟩)
      have h1 := hC fB (measurable_const.indicator hBΓ)
        (fun ω' ↦ by by_cases h : ω' ∈ B <;> simp [fB, h]) N n m η η hN hn hm (fun _ _ ↦ rfl)
      simp only [fB, integral_indicator_one hB_amb] at h1
      exact h1
    have hφ_cont : Continuous φ := by
      rw [continuous_iff_continuousAt]; intro η₀; rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_mul_three_halves_inv_pow C)
        (ε / 3) (by positivity)
      let N := max N₀ (radBound (G := G) Λ ρ)
      have hC_N : C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) < ε / 3 := by
        have h := hN₀ N (le_max_left _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (by positivity))] at h
      have hnhd : ∀ᶠ η in 𝓝 η₀, |φn (N + 1) η - φn (N + 1) η₀| < ε / 3 :=
        (approxVolKernel_ext_props p hG ρ Λ (N + 1) B).2.continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds (φn (N + 1) η₀) (by positivity))
      filter_upwards [hnhd] with η h3
      have h1 := hC_N.trans_le' (hunif N (le_max_right _ _) (N + 1) le_rfl η)
      have h2 := hC_N.trans_le' (hunif N (le_max_right _ _) (N + 1) le_rfl η₀)
      rw [Real.dist_eq]
      calc |φ η - φ η₀|
          ≤ |φ η - φn (N + 1) η| + |φn (N + 1) η - φ η₀| := abs_sub_le _ _ _
        _ ≤ |φ η - φn (N + 1) η| + (|φn (N + 1) η - φn (N + 1) η₀| +
            |φn (N + 1) η₀ - φ η₀|) := add_le_add le_rfl (abs_sub_le _ _ _)
        _ < ε / 3 + (ε / 3 + ε / 3) := by
            rw [abs_sub_comm (φ η) (φn (N + 1) η)]
            exact add_lt_add h1 (add_lt_add h3 h2)
        _ = ε := by ring
    have hI_weak : Tendsto (fun m ↦ ∫ η, φ η ∂(approxVolKernel p hG ρ Δ m ω)) atTop
        (𝓝 (∫ η, φ η ∂(γ Δ ω))) :=
      tendsto_limVolProb_integral hG ρ hdeg hp Δ ω ⟨φ, hφ_cont⟩
    have hI_diff : Tendsto (fun m ↦ ∫ η, φ η ∂(approxVolKernel p hG ρ Δ m ω) -
        ∫ η, φn m η ∂(approxVolKernel p hG ρ Δ m ω)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) ?_ ((tendsto_mul_three_halves_inv_pow C).comp (tendsto_sub_atTop_nat 1)))
      filter_upwards [eventually_atTop.mpr ⟨radBound (G := G) Λ ρ + 1, fun m hm ↦ hm⟩] with m hm
      have := isMarkovKernel_approxVolKernel hp01 hG ρ Δ m
      have hi1 : Integrable φ (approxVolKernel p hG ρ Δ m ω) := Integrable.of_bound
        hφ_cont.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      have hi2 : Integrable (φn m) (approxVolKernel p hG ρ Δ m ω) := Integrable.of_bound
        (ENNReal.measurable_toReal.comp
          (Kernel.measurable_coe (approxVolKernel p hG ρ Λ m) hB_amb)).aestronglyMeasurable 1
        (Eventually.of_forall fun η ↦ by
          have := isMarkovKernel_approxVolKernel hp01 hG ρ Λ m
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      rw [← integral_sub hi1 hi2]
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun η ↦ ?_)).trans_eq
        (by rw [probReal_univ, mul_one])
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hunif (m - 1) (by omega) m (by omega) η
    have hI_rhs : Tendsto (fun m ↦ ∫ η, φn m η ∂(approxVolKernel p hG ρ Δ m ω)) atTop
        (𝓝 ((γ Δ ω).real B)) := by
      have hcons : ∀ m, ∫ η, φn m η ∂(approxVolKernel p hG ρ Δ m ω) =
          (approxVolKernel p hG ρ Δ m ω).real B := fun m ↦ by
        have := isMarkovKernel_approxVolKernel hp01 hG ρ Λ m
        have := isMarkovKernel_approxVolKernel hp01 hG ρ Δ m
        simp_rw [φn, measureReal_def]
        rw [integral_toReal (Kernel.measurable_coe (approxVolKernel p hG ρ Λ m) hB_amb).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
          approxVolKernel_consistent hp01 hG ρ hΛΔ m hB_amb ω]
      simp_rw [hcons]
      have ht := (tendsto_limVolProb_cyl hG ρ hdeg hp Δ ω ⟨Γ, hBΓ⟩).1
      rwa [← limVolKernel_apply_eq hG ρ hdeg hp] at ht
    have hreal : ∫ η, φ η ∂(γ Δ ω) = (γ Δ ω).real B :=
      tendsto_nhds_unique hI_weak (by simpa using hI_diff.add hI_rhs)
    simp_rw [φ, measureReal_def] at hreal
    rw [integral_toReal (Kernel.measurable_coe (γ Λ) hB_amb).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)] at hreal
    exact (ENNReal.toReal_eq_toReal_iff'
      (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ prob_le_one) (by simp)))
      (measure_ne_top _ _)).mp hreal
  rw [← Measure.bind_apply hA (Kernel.measurable (γ Λ)).aemeasurable]
  change ν₁ A = γ Δ ω A; rw [hν₁]

/-- `secondLayerMeasure G p` is DLR-compatible with `limVolKernel` on `secondLayerSpace G`. -/
theorem isVolDLRCompatibleOn_limVolKernel {V : Type*} {G : SimpleGraph V} {p : ℝ}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) :
    IsVolDLRCompatibleOn (secondLayerSpace G) (limVolKernel p hG ρ dMax hdeg hp)
      (secondLayerMeasure G p) := by
  classical
  have hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  let γ := limVolKernel p hG ρ dMax hdeg hp
  let μ := secondLayerMeasure G p
  have hStep1 : ∀ (Λ : Finset V) {A : Set (secondLayerSpace G)}, A ∈ cylPiSystem G →
      ∀ {B : Set (secondLayerSpace G)}, B ∈ extPiSystem G Λ →
      μ (A ∩ B) = ∫⁻ ω' in B, γ Λ ω' A ∂μ := by
    intro Λ A hA B ⟨W, hW, hBW⟩
    have hA_amb := generateFrom_cylPiSystem G ▸ MeasurableSpace.measurableSet_generateFrom hA
    obtain ⟨R, hR⟩ := exists_ballFinset_superset hG ρ W
    have hev : ∀ᶠ n in atTop, μ.real (A ∩ B) =
        ∫ ω' in B, (approxVolKernel p hG ρ Λ n ω').real A ∂μ :=
      eventually_atTop.mpr ⟨R, fun n hn ↦ by
        have := isMarkovKernel_approxVolKernel hp01 hG ρ Λ n
        have hdlr := approxVolKernel_dlr_of_subset (p := p) hG ρ
          (fun x hx ↦ Finset.mem_sdiff.mpr ⟨hR n hn hx, by simpa using hW hx⟩) hA_amb hBW
        simp_rw [measureReal_def]
        rw [hdlr, integral_toReal
          (Kernel.measurable_coe (approxVolKernel p hG ρ Λ n) hA_amb).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]⟩
    have htend_int : Tendsto (fun n ↦ ∫ ω' in B, (approxVolKernel p hG ρ Λ n ω').real A ∂μ)
        atTop (𝓝 (∫ ω' in B, (γ Λ ω').real A ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (ENNReal.measurable_toReal.comp
          (Kernel.measurable_coe (approxVolKernel p hG ρ Λ n) hA_amb)).aestronglyMeasurable)
        (integrableOn_const (measure_ne_top μ B))
        (fun n ↦ Eventually.of_forall fun ω' ↦ by
          have := isMarkovKernel_approxVolKernel hp01 hG ρ Λ n
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        (Eventually.of_forall fun ω' ↦ by
          have ht := (tendsto_limVolProb_cyl hG ρ hdeg hp Λ ω' hA).1
          rwa [← limVolKernel_apply_eq hG ρ hdeg hp] at ht)
    have hreal : μ.real (A ∩ B) = ∫ ω' in B, (γ Λ ω').real A ∂μ :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hev) htend_int
    have := isMarkovKernel_limVolKernel hG ρ hdeg hp Λ
    simp_rw [measureReal_def] at hreal
    rw [integral_toReal (Kernel.measurable_coe (γ Λ) hA_amb).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦ prob_le_one) (by simp)))).mp hreal
  have hStep2 : ∀ (Λ : Finset V) {A : Set (secondLayerSpace G)}, A ∈ cylPiSystem G →
      ∀ {B : Set (secondLayerSpace G)},
        MeasurableSet[cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ] B →
        μ (A ∩ B) = ∫⁻ ω' in B, γ Λ ω' A ∂μ := by
    intro Λ A hA B hB
    have hA_amb := generateFrom_cylPiSystem G ▸ MeasurableSpace.measurableSet_generateFrom hA
    have hle : cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ ≤
        (inferInstance : MeasurableSpace (secondLayerSpace G)) :=
      cylinderEventsOn_le (secondLayerSpace G) (Λ : Set V)ᶜ
    let μ₁ := μ.restrict A; let μ₂ := μ.withDensity fun ω' ↦ γ Λ ω' A
    have : IsFiniteMeasure (μ₁.trim hle) := ⟨by
      rw [trim_measurableSet_eq hle MeasurableSet.univ, Measure.restrict_apply_univ]
      exact measure_lt_top μ A⟩
    have heq : μ₁.trim hle = μ₂.trim hle := by
      refine ext_of_generate_finite (extPiSystem G Λ) (generateFrom_extPiSystem G Λ)
        (isPiSystem_extPiSystem G Λ) (fun B' hB' ↦ ?_) ?_
      · have hB'mC : MeasurableSet[cylinderEventsOn (secondLayerSpace G) (Λ : Set V)ᶜ] B' :=
          generateFrom_extPiSystem G Λ ▸ MeasurableSpace.measurableSet_generateFrom hB'
        have hB'amb := hle B' hB'mC
        rw [trim_measurableSet_eq hle hB'mC, trim_measurableSet_eq hle hB'mC,
          Measure.restrict_apply hB'amb, Set.inter_comm, withDensity_apply _ hB'amb,
          hStep1 Λ hA hB']
      · rw [trim_measurableSet_eq hle MeasurableSet.univ,
          trim_measurableSet_eq hle MeasurableSet.univ, Measure.restrict_apply_univ,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        simpa using hStep1 Λ hA ⟨∅, by simp, MeasurableSet.univ⟩
    have hB_amb := hle B hB
    have := congrArg (fun m ↦ m B) heq
    rwa [trim_measurableSet_eq hle hB, trim_measurableSet_eq hle hB,
      Measure.restrict_apply hB_amb, Set.inter_comm, withDensity_apply _ hB_amb] at this
  rw [isVolDLRCompatibleOn_iff]
  intro Λ A B hA hB
  have hB_amb := cylinderEventsOn_le (secondLayerSpace G) (Λ : Set V)ᶜ B hB
  have := isMarkovKernel_limVolKernel hG ρ hdeg hp Λ
  let ν₁ := μ.restrict B; let ν₂ := (μ.restrict B).bind (γ Λ)
  have heq : ν₁ = ν₂ := by
    refine ext_of_generate_finite (cylPiSystem G) (generateFrom_cylPiSystem G)
      (isPiSystem_cylPiSystem G) (fun A' hA' ↦ ?_) (by
        simp [ν₁, ν₂, Measure.bind_apply MeasurableSet.univ (Kernel.measurable (γ Λ)).aemeasurable])
    have hA'amb := generateFrom_cylPiSystem G ▸ MeasurableSpace.measurableSet_generateFrom hA'
    rw [show ν₁ A' = μ (A' ∩ B) from Measure.restrict_apply hA'amb,
      Measure.bind_apply hA'amb (Kernel.measurable (γ Λ)).aemeasurable]
    exact hStep2 Λ hA' hB
  have := congrArg (fun m ↦ m A) heq
  rwa [Measure.restrict_apply hA, Measure.bind_apply hA (Kernel.measurable (γ Λ)).aemeasurable]
    at this

/-- On any locally finite tree `G` of bounded maximum degree `∀ x, G.degree x ≤ dMax + 1`, for
every `p ∈ (0, p1Threshold dMax)`, the second-layer image measure `secondLayerMeasure G p` is
quasilocally Gibbs on `secondLayerSpace G`. -/
theorem smallP_quasilocallyGibbs {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) {dMax : ℕ} (hdeg_le : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) :
    ProbabilityTheory.IsQuasilocallyGibbsOn (secondLayerSpace G) (secondLayerMeasure G p) := by
  simp only [isQuasilocallyGibbsOn_iff, isSpecificationOn_iff]
  exact ⟨limVolKernel p hG ρ dMax hdeg_le hp,
    ⟨fun Λ ↦ isMarkovKernel_limVolKernel hG ρ hdeg_le hp Λ,
     isExteriorMeasurableVolKernelOn_limVolKernel hG ρ hdeg_le hp,
     isProperVolKernelOn_limVolKernel hG ρ hdeg_le hp,
     isConsistentVolKernelOn_limVolKernel hG ρ hdeg_le hp⟩,
    isQuasilocalVolKernelOn_limVolKernel hG ρ hdeg_le hp,
    isVolDLRCompatibleOn_limVolKernel hG ρ hdeg_le hp⟩

end WeakLimitSpecification

end Papers.arxiv_2304_03102
