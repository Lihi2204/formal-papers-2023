module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tattwamasi Amrutam, Yair Hartman, Hanna
   Oppelmayer, "On the amenable subalgebras of group von Neumann algebras", arXiv:2309.10494v2,
   https://arxiv.org/abs/2309.10494v2, DOI: https://doi.org/10.1016/j.jfa.2024.110718. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10494.ChabautySubalgebra
public import Papers.arxiv_2309_10494.Defs
public import Papers.arxiv_2309_10494.MaximalAmenable
public import Papers.arxiv_2309_10494.NormalClosure

import Mathlib.GroupTheory.FreeGroup.Basic
import Papers.arxiv_2309_10494.ClosedAmenable
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Main Theorem on Amenable Invariant Random Subalgebras (`arXiv:2309.10494`)

Formalization of Theorem B (`thm:maintheorem`), normal-closure containment and amenability, the
trivial amenable radical corollary, and concrete joint non-vacuity and sharpness witnesses from
Tattwamasi Amrutam, Yair Hartman, and Hanna Oppelmayer, *"On the amenable subalgebras of group von
Neumann algebras"* (`arXiv:2309.10494`, *J. Funct. Anal.* 2025), under standard Lean axioms.

## Main declarations

* **Theorem B (`thm:maintheorem`)**: `thm_maintheorem`, `measure_le_amenableRadical_eq_one`.
* **Normal Closure Containment and Amenability**: `normalClosure_le_amenableRadicalSubVNA`,
  `isAmenableSubgroupVN_normalClosure_of_ae_amenable`.
* **Trivial Amenable Radical Corollary**: `trivSubVNA`, `trivSubVNA_def`, `trivSubVNA_toVNA`,
  `smul_trivSubVNA_group`, `isAmenableSubgroupVN_trivSubVNA`, `isIRA_dirac_trivSubVNA`,
  `ae_isAmenable_dirac_trivSubVNA`, `ae_eq_trivSubVNA_of_isAmenable_of_amenableRadical_eq_bot`,
  `eq_dirac_trivSubVNA_of_isAmenable_of_amenableRadical_eq_bot`.
* **Joint Non-Vacuity & Sharpness Witnesses**: `lamplighterAlg_abelian`,
  `isAmenableSubgroupVN_lamplighterAlgSubVNA`, `bernoulliIRA_ae_amenable`,
  `bernoulliIRA_ne_dirac_trivSubVNA`, `bernoulliIRA_witness_thm_maintheorem`,
  `nontrivial_quotient_freeGroup_unique_amenableIRA`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2309_10494

open VonNeumannAlgebra ContinuousMap
open scoped Papers.arxiv_2309_10494

/-! ### Section 1: Theorem B (`thm:maintheorem`) and Normal Closure Amenability -/

section MainTheorem

/-- **Theorem B (`thm:maintheorem`):** Let `G` be a countable discrete group and `μ` an IRA on
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. If `μ`-almost every subalgebra is amenable, then
`μ`-almost every subalgebra is contained in `L(Rad(G))`. -/
theorem thm_maintheorem {G : Type*} [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [BorelSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    {μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))}
    (hira : IsIRA G (groupVonNeumannAlgebra G) μ)
    (ham : ∀ᵐ M ∂μ, IsAmenableSubgroupVN M) :
    ∀ᵐ M ∂μ, M.1.toVNA ≤ subgroupVonNeumannAlgebra G (Group.amenableRadical G) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have _ : IsProbabilityMeasure μ := hira.isProbabilityMeasure
  have _ : BorelSpace (amenableSubalgebrasL G) := Subtype.borelSpace _
  have hmeas_am : MeasurableSet (amenableSubalgebrasL G) := measurableSet_amenableSubalgebrasL G
  have hemb : MeasurableEmbedding
      (Subtype.val : amenableSubalgebrasL G → SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :=
    MeasurableEmbedding.subtype_coe hmeas_am
  let μ_am : Measure (amenableSubalgebrasL G) := μ.comap Subtype.val
  have hcompl_null : μ (amenableSubalgebrasL G)ᶜ = 0 := by
    have hmem : ∀ᵐ M ∂μ, M ∈ amenableSubalgebrasL G := by
      filter_upwards [ham] with M hM
      exact mem_amenableSubalgebrasL_iff.mpr hM
    exact ae_iff.mp hmem
  have hmeas_am_one : μ (amenableSubalgebrasL G) = 1 := by
    have hadd := measure_add_measure_compl hmeas_am (μ := μ)
    rw [hcompl_null, add_zero, hira.isProbabilityMeasure.measure_univ] at hadd
    exact hadd
  have _ : IsProbabilityMeasure μ_am :=
    ⟨by rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, hmeas_am_one]⟩
  have _ : SMulInvariantMeasure G (amenableSubalgebrasL G) μ_am := by
    refine ⟨fun g s hs ↦ ?_⟩
    rw [hemb.comap_apply, hemb.comap_apply]
    have himg : (Subtype.val : amenableSubalgebrasL G → _) '' ((g • ·) ⁻¹' s) =
        (g • ·) ⁻¹' (Subtype.val '' s) := by
      ext M
      constructor
      · rintro ⟨N, hNs, rfl⟩
        exact ⟨g • N, hNs, coe_smul_amenableSubalgebrasL g N⟩
      · rintro ⟨N, hNs, hNeq⟩
        have hM_mem : M ∈ amenableSubalgebrasL G := by
          have hinv := smul_mem_amenableSubalgebrasL g⁻¹ N.2
          rw [show (N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) = g • M from hNeq,
            inv_smul_smul] at hinv
          exact hinv
        refine ⟨⟨M, hM_mem⟩, ?_, rfl⟩
        have hsub : g • (⟨M, hM_mem⟩ : amenableSubalgebrasL G) = N := Subtype.ext hNeq.symm
        rwa [Set.mem_preimage, hsub]
    rw [himg]
    exact hira.smulInvariantMeasure.measure_preimage_smul g (hemb.measurableSet_image.mpr hs)
  have h_ae_s : ∀ s : G, ∀ᵐ M ∂μ, s ∉ Group.amenableRadical G →
      ∀ a : M.1.toVNA, groupTrace G (⟨a.1, M.2 a.2⟩ * star (leftRegularElem G s)) = 0 := by
    intro s
    by_cases hs : s ∈ Group.amenableRadical G
    · exact Filter.Eventually.of_forall fun _ hnot ↦ absurd hs hnot
    · obtain ⟨X_s, _, _, _, _, _, _, _, hbd_s, x_s, hsx_s⟩ :=
        Group.exists_metrizable_boundary_not_mem_ker hs
      have _ : Nonempty X_s := hbd_s.1
      let _ : MeasurableSpace (CompactConvexProbStates X_s) := borel (CompactConvexProbStates X_s)
      have _ : BorelSpace (CompactConvexProbStates X_s) := ⟨rfl⟩
      obtain ⟨D_s, _, _, hEmb_s, -⟩ :=
        exists_countable_isEmbedding_compactConvexProbStates (X := X_s)
      have _ : T2Space (CompactConvexProbStates X_s) := hEmb_s.t2Space
      have _ : MeasurableConstSMul G (CompactConvexProbStates X_s) :=
        ⟨fun g ↦ (continuous_const_smul g).measurable⟩
      let ν_s : Measure (CompactConvexProbStates X_s) := μ_am.map (hypMap G X_s x_s)
      have hmeas_hyp : Measurable (hypMap G X_s x_s) := measurable_hypMap G X_s x_s
      have _ : IsProbabilityMeasure ν_s :=
        (Measure.isProbabilityMeasure_map_iff hmeas_hyp.aemeasurable).mpr inferInstance
      have _ : SMulInvariantMeasure G (CompactConvexProbStates X_s) ν_s :=
        MeasureTheory.smulInvariantMeasure_map μ_am (hypMap G X_s x_s) (hypMap_smul G X_s x_s)
          hmeas_hyp
      have h_ae_top : ∀ᵐ K ∂ν_s, K = CompactConvexProbStates.top :=
        hbd_s.ae_eq_top_of_invariant_measure_compactConvexProbStates ν_s
      have h_ae_am : ∀ᵐ M ∂μ_am, hypMap G X_s x_s M = CompactConvexProbStates.top :=
        (ae_map_iff hmeas_hyp.aemeasurable isClosed_singleton.measurableSet).mp h_ae_top
      have h_ae_hyp : ∀ᵐ M ∂μ, ∃ hamM : M ∈ amenableSubalgebrasL G,
          (hypMap G X_s x_s ⟨M, hamM⟩).carrier = probStateSet X_s := by
        rw [ae_iff]
        let B_am : Set (amenableSubalgebrasL G) :=
          {M | hypMap G X_s x_s M ≠ CompactConvexProbStates.top}
        have hB_am_null : μ_am B_am = 0 := ae_iff.mp h_ae_am
        have hB_img_null : μ (Subtype.val '' B_am) = 0 := by
          rwa [← hemb.comap_apply]
        have hsub : {M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G) |
            ¬ ∃ hamM : M ∈ amenableSubalgebrasL G,
              (hypMap G X_s x_s ⟨M, hamM⟩).carrier = probStateSet X_s} ⊆
            (amenableSubalgebrasL G)ᶜ ∪ Subtype.val '' B_am := by
          intro M hM
          by_cases hMam : M ∈ amenableSubalgebrasL G
          · right
            refine ⟨⟨M, hMam⟩, fun htop ↦ hM ⟨hMam, ?_⟩, rfl⟩
            rw [htop]
            rfl
          · left; exact hMam
        exact measure_mono_null hsub (measure_union_null hcompl_null hB_img_null)
      filter_upwards [h_ae_hyp] with M ⟨hamM, htop⟩ _
      have hdirac : (diracState x_s).1 ∈ (hypMap G X_s x_s ⟨M, hamM⟩).carrier := by
        rw [htop]
        exact (diracState x_s).2
      rw [hypMap_carrier] at hdirac
      have hinv : complexDiracState X_s x_s ∈ mTauInvariantStates G M (mulEmbed G X_s x_s) :=
        (restrictMulEmbedReal_mem_mTauInvariant_iff G X_s M x_s x_s).mp hdirac
      exact singularity M s (mulEmbed G X_s x_s) (conj_mulEmbed G X_s x_s) x_s hsx_s hinv
  filter_upwards [ae_all_iff.mpr h_ae_s] with M hM a ha
  exact (mem_subgroupVonNeumannAlgebra_iff_fourier (Group.amenableRadical G)).mpr
    ⟨M.2 ha, fun s hs ↦ hM s hs ⟨a, ha⟩⟩

/-- Measure-one formulation of Theorem B: `μ {M | M ≤ L(Rad(G))} = 1`. -/
theorem measure_le_amenableRadical_eq_one {G : Type*} [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [BorelSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    {μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))}
    (hira : IsIRA G (groupVonNeumannAlgebra G) μ)
    (ham : ∀ᵐ M ∂μ, IsAmenableSubgroupVN M) :
    μ {M | M.1.toVNA ≤ (amenableRadicalSubVNA G).1.toVNA} = 1 := by
  have _ : IsProbabilityMeasure μ := hira.isProbabilityMeasure
  let S : Set (SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :=
    {M | M.1.toVNA ≤ (amenableRadicalSubVNA G).1.toVNA}
  have hS_meas : MeasurableSet S := (isClosed_subVNA_le _).measurableSet
  have hcompl : μ Sᶜ = 0 := by
    have hset : Sᶜ =
        {M | ¬ M.1.toVNA ≤ subgroupVonNeumannAlgebra G (Group.amenableRadical G)} := by
      ext M
      simp [S, amenableRadicalSubVNA_toVNA]
    rw [hset]
    exact ae_iff.mp (thm_maintheorem hira ham)
  have hadd := measure_add_measure_compl hS_meas (μ := μ)
  rw [hcompl, add_zero, hira.isProbabilityMeasure.measure_univ] at hadd
  exact hadd

/-- **Normal closure containment (`main.tex:642`):** For an amenable IRA `μ` on `L(G)` with `G`
countable, `normalClosure (groupVonNeumannAlgebra G) μ` is contained in `L(Rad(G))`. -/
theorem normalClosure_le_amenableRadicalSubVNA {G : Type*} [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [BorelSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    {μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))}
    (hira : IsIRA G (groupVonNeumannAlgebra G) μ)
    (ham : ∀ᵐ M ∂μ, IsAmenableSubgroupVN M) :
    (normalClosure (groupVonNeumannAlgebra G) μ).1.toVNA ≤ (amenableRadicalSubVNA G).1.toVNA :=
  normalClosure_le_of_measure_one (measure_le_amenableRadical_eq_one hira ham)

/-- **Normal closure amenability (`main.tex:642`):** For an amenable IRA `μ` on `L(G)` with `G`
countable, `normalClosure (groupVonNeumannAlgebra G) μ` is amenable. -/
theorem isAmenableSubgroupVN_normalClosure_of_ae_amenable {G : Type*} [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [BorelSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    {μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))}
    (hira : IsIRA G (groupVonNeumannAlgebra G) μ)
    (ham : ∀ᵐ M ∂μ, IsAmenableSubgroupVN M) :
    IsAmenableSubgroupVN (normalClosure (groupVonNeumannAlgebra G) μ) := by
  have hle := normalClosure_le_amenableRadicalSubVNA hira ham
  have hrad := isAmenableSubgroupVN_amenableRadicalSubVNA G
  rw [isAmenableSubgroupVN_def, ← vectorTrace_groupDelta_one G] at hrad ⊢
  exact isAmenableTracial_of_le (isTracialCyclicVector_groupDelta_one G) hle
    (amenableRadicalSubVNA G).2 hrad

end MainTheorem

/-! ### Section 2: Trivial Amenable Radical Corollary (`main.tex:251`) -/

section TrivialAmenableRadical

/-- The trivial scalar subalgebra `ℂ · 1 = ⊥` inside `SubVonNeumannAlgebra M`. -/
noncomputable def trivSubVNA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : SubVonNeumannAlgebra M :=
  ⟨⊥, by rw [EffrosMarechal.toVNA_bot]; exact bot_le⟩

/-- Definitional unfolding of `trivSubVNA`. -/
theorem trivSubVNA_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    trivSubVNA M = ⟨⊥, by rw [EffrosMarechal.toVNA_bot]; exact bot_le⟩ := by
  rfl

/-- Underlying von Neumann algebra of `trivSubVNA M` is `⊥`. -/
@[simp, grind =]
theorem trivSubVNA_toVNA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    (trivSubVNA M).1.toVNA = ⊥ :=
  EffrosMarechal.toVNA_bot

/-- `trivSubVNA (groupVonNeumannAlgebra G)` is fixed by the `G`-conjugation action. -/
@[simp]
theorem smul_trivSubVNA_group {G : Type*} [Group G] (g : G) :
    g • trivSubVNA (groupVonNeumannAlgebra G) = trivSubVNA (groupVonNeumannAlgebra G) := by
  refine Subtype.ext (EffrosMarechal.toVNA_injective ?_)
  rw [subGroupVN_smul_toVNA, trivSubVNA_toVNA]
  ext T
  rw [VonNeumannAlgebra.mem_mapLinearIsometryEquiv_iff, VonNeumannAlgebra.mem_bot,
    VonNeumannAlgebra.mem_bot]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hconj := congrArg (lpReindexEquiv (Equiv.mulLeft g⁻¹)).conjStarAlgEquiv hc
    rw [StarAlgEquiv.apply_symm_apply, AlgHomClass.commutes] at hconj
    exact hconj
  · rintro ⟨c, rfl⟩
    exact ⟨c, (AlgHomClass.commutes _ c).symm⟩

/-- `trivSubVNA (groupVonNeumannAlgebra G)` is amenable. -/
theorem isAmenableSubgroupVN_trivSubVNA (G : Type*) [Group G] :
    IsAmenableSubgroupVN (trivSubVNA (groupVonNeumannAlgebra G)) := by
  rw [isAmenableSubgroupVN_iff_isInjective]
  refine isInjective_of_abelian_le_tracial (isTracialCyclicVector_groupDelta_one G)
    (trivSubVNA (groupVonNeumannAlgebra G)).2 fun a ha b hb ↦ ?_
  rw [trivSubVNA_toVNA, VonNeumannAlgebra.mem_bot] at ha hb
  obtain ⟨ca, rfl⟩ := ha
  obtain ⟨cb, rfl⟩ := hb
  rw [← map_mul, ← map_mul, mul_comm]

/-- The Dirac measure `δ_{ℂ·1}` at `trivSubVNA (groupVonNeumannAlgebra G)` is always an IRA on
`L(G)`. -/
theorem isIRA_dirac_trivSubVNA (G : Type*) [Group G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [OpensMeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))] :
    IsIRA G (groupVonNeumannAlgebra G)
      (Measure.dirac (trivSubVNA (groupVonNeumannAlgebra G))) := by
  refine isIRA_iff.mpr ⟨Measure.dirac.isProbabilityMeasure, ⟨fun g s _ ↦ ?_⟩⟩
  rw [Measure.dirac_apply, Measure.dirac_apply]
  by_cases hx : trivSubVNA (groupVonNeumannAlgebra G) ∈ s
  · have hx' : trivSubVNA (groupVonNeumannAlgebra G) ∈ (g • ·) ⁻¹' s := by
      simpa only [Set.mem_preimage, smul_trivSubVNA_group] using hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
  · have hx' : trivSubVNA (groupVonNeumannAlgebra G) ∉ (g • ·) ⁻¹' s := by
      simpa only [Set.mem_preimage, smul_trivSubVNA_group] using hx
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

/-- The Dirac measure `δ_{ℂ·1}` is almost surely amenable. -/
theorem ae_isAmenable_dirac_trivSubVNA (G : Type*) [Group G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [OpensMeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))] :
    ∀ᵐ M ∂Measure.dirac (trivSubVNA (groupVonNeumannAlgebra G)), IsAmenableSubgroupVN M := by
  rw [MeasureTheory.ae_dirac_eq]
  exact isAmenableSubgroupVN_trivSubVNA G

/-- **Trivial amenable radical corollary (`main.tex:251`, a.e. form):** If `G` is countable with
`Group.amenableRadical G = ⊥`, then any amenable IRA `μ` on `L(G)` satisfies `M = trivSubVNA`
for `μ`-almost every `M`. -/
theorem ae_eq_trivSubVNA_of_isAmenable_of_amenableRadical_eq_bot
    {G : Type*} [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [BorelSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    (hrad : Group.amenableRadical G = ⊥)
    {μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))}
    (hira : IsIRA G (groupVonNeumannAlgebra G) μ)
    (ham : ∀ᵐ M ∂μ, IsAmenableSubgroupVN M) :
    ∀ᵐ M ∂μ, M = trivSubVNA (groupVonNeumannAlgebra G) := by
  filter_upwards [thm_maintheorem hira ham] with M hM
  rw [hrad, subgroupVonNeumannAlgebra_bot] at hM
  refine Subtype.ext (EffrosMarechal.toVNA_injective ?_)
  rw [trivSubVNA_toVNA]
  exact le_antisymm hM bot_le

/-- **Trivial amenable radical corollary (`main.tex:251`):** If `G` is countable with
`Group.amenableRadical G = ⊥`, then the unique amenable IRA on `L(G)` is `δ_{ℂ·1}`. -/
theorem eq_dirac_trivSubVNA_of_isAmenable_of_amenableRadical_eq_bot
    {G : Type*} [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [BorelSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    (hrad : Group.amenableRadical G = ⊥)
    {μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))}
    (hira : IsIRA G (groupVonNeumannAlgebra G) μ)
    (ham : ∀ᵐ M ∂μ, IsAmenableSubgroupVN M) :
    μ = Measure.dirac (trivSubVNA (groupVonNeumannAlgebra G)) := by
  have _ : IsProbabilityMeasure μ := hira.isProbabilityMeasure
  let x₀ := trivSubVNA (groupVonNeumannAlgebra G)
  have hae : ∀ᵐ M ∂μ, M = x₀ :=
    ae_eq_trivSubVNA_of_isAmenable_of_amenableRadical_eq_bot hrad hira ham
  have hcompl : μ {x₀}ᶜ = 0 := ae_iff.mp hae
  have hsing : μ {x₀} = 1 := by
    have hadd := measure_add_measure_compl (isClosed_singleton.measurableSet : MeasurableSet {x₀})
      (μ := μ)
    rw [hcompl, add_zero, hira.isProbabilityMeasure.measure_univ] at hadd
    exact hadd
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.dirac_apply' x₀ hs]
  by_cases hx : x₀ ∈ s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    refine le_antisymm (measure_mono (Set.subset_univ s) |>.trans_eq
      hira.isProbabilityMeasure.measure_univ) ?_
    exact hsing.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))
  · rw [Set.indicator_of_notMem hx]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hx) hcompl

end TrivialAmenableRadical

/-! ### Section 3: Concrete Joint Non-Vacuity & Sharpness Witnesses -/

section JointWitnesses

open scoped Pointwise in
/-- Every symmetric lamp subalgebra `lamplighterAlg S` of `L(Lamplighter3)` is abelian. -/
theorem lamplighterAlg_abelian (S : Set ℤ)
    (a b : lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2)
    (ha : a ∈ lamplighterAlg S) (hb : b ∈ lamplighterAlg S) :
    a * b = b * a := by
  let s : Set (lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    leftRegularCLM Lamplighter3 '' (lampSubgroup S : Set Lamplighter3)
  have hstar : star s ⊆ s := by
    rintro T hT
    obtain ⟨x, hx, hEq⟩ := Set.mem_star.mp hT
    refine ⟨x⁻¹, (lampSubgroup S).inv_mem hx, ?_⟩
    rw [← star_star T, ← hEq, star_leftRegularCLM]
  have hcomm_s : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx' : x.right = 1 := (mem_lampSubgroup_iff.mp hx).1
    have hy' : y.right = 1 := (mem_lampSubgroup_iff.mp hy).1
    have hxy : x * y = y * x := by
      refine SemidirectProduct.ext ?_ ?_
      · simp only [SemidirectProduct.mul_left, hx', hy', map_one, MulAut.one_apply]
        exact mul_comm x.left y.left
      · simp only [SemidirectProduct.mul_right, hx', hy', mul_one]
    rw [← leftRegularCLM_mul, ← leftRegularCLM_mul, hxy]
  have hs_sub : s ⊆ s.centralizer := fun x hx y hy ↦ (hcomm_s x hx y hy).symm
  have hcc : s.centralizer.centralizer ⊆ s.centralizer := Set.centralizer_subset hs_sub
  have ha_sub : a ∈ subgroupVonNeumannAlgebra Lamplighter3 (lampSubgroup S) :=
    lamplighterAlg_le_lampSubgroup S ha
  have hb_sub : b ∈ subgroupVonNeumannAlgebra Lamplighter3 (lampSubgroup S) :=
    lamplighterAlg_le_lampSubgroup S hb
  rw [subgroupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_adjoin_of_star_subset hstar]
    at ha_sub hb_sub
  exact (ha_sub b (hcc hb_sub)).symm

/-- Every symmetric lamp subalgebra `lamplighterAlgSubVNA S` is amenable. -/
theorem isAmenableSubgroupVN_lamplighterAlgSubVNA (S : Set ℤ) :
    IsAmenableSubgroupVN (lamplighterAlgSubVNA S) := by
  rw [isAmenableSubgroupVN_iff_isInjective]
  refine isInjective_of_abelian_le_tracial (isTracialCyclicVector_groupDelta_one Lamplighter3)
    (lamplighterAlgSubVNA S).2 fun a ha b hb ↦ ?_
  rw [lamplighterAlgSubVNA_toVNA] at ha hb
  exact lamplighterAlg_abelian S a b ha hb

/-- `bernoulliIRA` is almost surely supported on amenable subalgebras of `L(Lamplighter3)`. -/
theorem bernoulliIRA_ae_amenable :
    ∀ᵐ M ∂bernoulliIRA, IsAmenableSubgroupVN M := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have hset : {M : SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3) |
      IsAmenableSubgroupVN M} = amenableSubalgebrasL Lamplighter3 := by
    ext M
    exact mem_amenableSubalgebrasL_iff.symm
  have hmeas : MeasurableSet {M : SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3) |
      IsAmenableSubgroupVN M} := by
    rw [hset]
    exact measurableSet_amenableSubalgebrasL Lamplighter3
  rw [bernoulliIRA_def, ae_map_iff measurable_lamplighterPsi.aemeasurable hmeas]
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [lamplighterPsi_def]
    exact isAmenableSubgroupVN_lamplighterAlgSubVNA (bernoulliSupport ω)

/-- `bernoulliIRA` is not equal to the trivial Dirac measure `δ_{ℂ·1}`. -/
theorem bernoulliIRA_ne_dirac_trivSubVNA :
    bernoulliIRA ≠ Measure.dirac (trivSubVNA (groupVonNeumannAlgebra Lamplighter3)) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  let botChab : TopologicalGroup.ChabautySubgroups Lamplighter3 := ⟨⟨⊥, isClosed_discrete _⟩⟩
  have hmem : trivSubVNA (groupVonNeumannAlgebra Lamplighter3) ∈
      Set.range (subgroupToSubVNA Lamplighter3) := by
    refine ⟨botChab, Subtype.ext (EffrosMarechal.toVNA_injective ?_)⟩
    rw [subgroupToSubVNA_toVNA, trivSubVNA_toVNA]
    exact subgroupVonNeumannAlgebra_bot
  have hzero : bernoulliIRA {trivSubVNA (groupVonNeumannAlgebra Lamplighter3)} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hmem) bernoulliIRA_subgroups_measure_zero
  intro hEq
  have hone : (Measure.dirac (trivSubVNA (groupVonNeumannAlgebra Lamplighter3)))
      {trivSubVNA (groupVonNeumannAlgebra Lamplighter3)} = 1 := by
    rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet, Set.indicator_of_mem rfl,
      Pi.one_apply]
  rw [hEq, hone] at hzero
  exact one_ne_zero hzero

private lemma bernoulliIRA_ne_dirac
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3)) :
    bernoulliIRA ≠ Measure.dirac M := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  let f₀ : ℤ →₀ ZMod 3 := Finsupp.single (0 : ℤ) (1 : ZMod 3)
  let g₁ : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd f₀)
  let g₂ : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd (-f₀))
  let T₀ : groupVonNeumannAlgebra Lamplighter3 :=
    ⟨leftRegularCLM Lamplighter3 g₁ + leftRegularCLM Lamplighter3 g₂,
      add_mem (leftRegularCLM_mem_groupVonNeumannAlgebra g₁)
        (leftRegularCLM_mem_groupVonNeumannAlgebra g₂)⟩
  have hpre : lamplighterPsi ⁻¹' memOpSet T₀ = {ω : ℤ → Bool | ω 0 = true} := by
    ext ω
    rw [Set.mem_preimage, mem_memOpSet_iff, lamplighterPsi_toVNA]
    constructor
    · intro hT
      by_contra hfalse
      have hfalse' : ω 0 ≠ true := hfalse
      have hf_not : f₀ ∉ lampsS (bernoulliSupport ω) := by
        intro hf
        have h0 : (0 : ℤ) ∈ bernoulliSupport ω :=
          (mem_lampsS_iff.mp hf) (by simp [f₀])
        exact hfalse' (mem_bernoulliSupport_iff.mp h0)
      have hg₁_not : g₁ ∉ lampSubgroup (bernoulliSupport ω) := by
        intro hg
        exact hf_not (by simpa [g₁, mem_lampSubgroup_iff] using hg)
      have hfour := ((mem_subgroupVonNeumannAlgebra_iff_fourier
        (lampSubgroup (bernoulliSupport ω))).mp
        (lamplighterAlg_le_lampSubgroup (bernoulliSupport ω) hT)).2 g₁ hg₁_not
      rw [groupTrace_mul_star_leftRegularElem] at hfour
      have hne : g₁ ≠ g₂ := fun h ↦ by
        have heq := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
        have hval := DFunLike.congr_fun heq 0
        have hval' : (1 : ZMod 3) = -1 := by simpa [f₀] using hval
        revert hval'
        decide
      have hval : (T₀.1 (groupDelta (1 : Lamplighter3))) g₁ = 1 := by
        change (leftRegularCLM Lamplighter3 g₁ (groupDelta (1 : Lamplighter3))) g₁ +
          (leftRegularCLM Lamplighter3 g₂ (groupDelta (1 : Lamplighter3))) g₁ = 1
        rw [leftRegularCLM_groupDelta, leftRegularCLM_groupDelta, mul_one, mul_one,
          groupDelta_eq_single, groupDelta_eq_single, lp.single_apply, lp.single_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
      rw [hval] at hfour
      exact one_ne_zero hfour
    · intro htrue
      have htrue' : ω 0 = true := htrue
      have hf_mem : f₀ ∈ lampsS (bernoulliSupport ω) := by
        rw [mem_lampsS_iff]
        intro k hk
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, f₀, Finsupp.single_apply] at hk
        split_ifs at hk with h0
        · subst h0
          exact mem_bernoulliSupport_iff.mpr htrue'
        · exact absurd rfl hk
      exact symmLeftRegular_mem_lamplighterAlg hf_mem
  have hmeas_op : MeasurableSet (memOpSet T₀) := measurableSet_memOpSet T₀
  have hhalf : bernoulliIRA (memOpSet T₀) = (1 / 2 : ℝ≥0∞) := by
    rw [bernoulliIRA_def, Measure.map_apply measurable_lamplighterPsi hmeas_op, hpre]
    let s0 : Finset ℤ := {0}
    have hpi : {ω : ℤ → Bool | ω 0 = true} = (s0 : Set ℤ).pi fun _ ↦ ({true} : Set Bool) := by
      ext ω
      simp [s0]
    rw [hpi, bernoulliShiftMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
    simp only [s0, Finset.prod_singleton]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)]
    have hnn : unitInterval.toNNReal ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ = (2⁻¹ : ℝ≥0) := by
      apply NNReal.coe_injective
      simp
    rw [hnn, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, one_div]
  intro hEq
  rw [hEq, Measure.dirac_apply' M hmeas_op] at hhalf
  by_cases hM : M ∈ memOpSet T₀
  · rw [Set.indicator_of_mem hM, Pi.one_apply] at hhalf
    have h1 := congrArg ENNReal.toReal hhalf
    norm_num at h1
  · rw [Set.indicator_of_notMem hM] at hhalf
    have h0 := congrArg ENNReal.toReal hhalf
    norm_num at h0

/-- **Joint Non-Vacuity Witness for Theorem B:** `bernoulliIRA` on `L(Lamplighter3)` is a
concrete non-Dirac amenable IRA not supported on subgroup von Neumann algebras, jointly
satisfying all hypotheses of `thm_maintheorem` and yielding `normalClosure ≤ L(Rad)` and
amenability of the normal closure. -/
theorem bernoulliIRA_witness_thm_maintheorem :
    IsIRA Lamplighter3 (groupVonNeumannAlgebra Lamplighter3) bernoulliIRA ∧
      (∀ᵐ M ∂bernoulliIRA, IsAmenableSubgroupVN M) ∧
      (∀ M : SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3),
        bernoulliIRA ≠ Measure.dirac M) ∧
      (∀ ν : Measure (TopologicalGroup.ChabautySubgroups Lamplighter3),
        IsProbabilityMeasure ν →
        bernoulliIRA ≠ ν.map (subgroupToSubVNA Lamplighter3)) ∧
      bernoulliIRA (Set.range (subgroupToSubVNA Lamplighter3)) = 0 ∧
      (∀ᵐ M ∂bernoulliIRA,
        M.1.toVNA ≤ subgroupVonNeumannAlgebra Lamplighter3 (Group.amenableRadical Lamplighter3)) ∧
      (normalClosure (groupVonNeumannAlgebra Lamplighter3) bernoulliIRA).1.toVNA ≤
        (amenableRadicalSubVNA Lamplighter3).1.toVNA ∧
      IsAmenableSubgroupVN (normalClosure (groupVonNeumannAlgebra Lamplighter3) bernoulliIRA) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have hira := isIRA_bernoulliIRA
  have ham := bernoulliIRA_ae_amenable
  have hnon_irs : ∀ ν : Measure (TopologicalGroup.ChabautySubgroups Lamplighter3),
      IsProbabilityMeasure ν → bernoulliIRA ≠ ν.map (subgroupToSubVNA Lamplighter3) := by
    intro ν hν hEq
    have hrange_meas : MeasurableSet (Set.range (subgroupToSubVNA Lamplighter3)) :=
      (isCompact_range (continuous_subgroupToSubVNA Lamplighter3)).isClosed.measurableSet
    have hzero := bernoulliIRA_subgroups_measure_zero
    rw [hEq, Measure.map_apply (continuous_subgroupToSubVNA Lamplighter3).measurable hrange_meas,
      Set.preimage_range, hν.measure_univ] at hzero
    exact one_ne_zero hzero
  exact ⟨hira, ham, bernoulliIRA_ne_dirac, hnon_irs, bernoulliIRA_subgroups_measure_zero,
    thm_maintheorem hira ham, normalClosure_le_amenableRadicalSubVNA hira ham,
    isAmenableSubgroupVN_normalClosure_of_ae_amenable hira ham⟩

/-- **Sharpness Witness for Trivial-Radical Corollary:** The quotient
`G₀ := FreeGroup (Fin 2) ⧸ Group.amenableRadical (FreeGroup (Fin 2))` is a nontrivial countable
group with trivial amenable radical (`Group.amenableRadical G₀ = ⊥`), and every amenable IRA on
`L(G₀)` equals `δ_{ℂ·1}`. -/
theorem nontrivial_quotient_freeGroup_unique_amenableIRA :
    let G₀ := FreeGroup (Fin 2) ⧸ Group.amenableRadical (FreeGroup (Fin 2))
    Nontrivial G₀ ∧ Countable G₀ ∧ Group.amenableRadical G₀ = ⊥ ∧
      ∀ (μ : Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra G₀))),
        IsIRA G₀ (groupVonNeumannAlgebra G₀) μ →
        (∀ᵐ M ∂μ, IsAmenableSubgroupVN M) →
        μ = Measure.dirac (trivSubVNA (groupVonNeumannAlgebra G₀)) := by
  intro G₀
  have hne_top := Group.amenableRadical_freeGroup_ne_top
  have hquot_bot := Group.amenableRadical_quotient_eq_bot (FreeGroup (Fin 2))
  have hnt : Nontrivial G₀ := not_subsingleton_iff_nontrivial.1 fun hsub ↦ hne_top <| by
    rw [eq_top_iff]
    intro g _
    exact (QuotientGroup.eq_one_iff g).1 (hsub.elim _ _)
  have hsurj : Function.Surjective (FreeGroup.mk (α := Fin 2)) := fun x ↦ by
    induction x using FreeGroup.induction_on with
    | one => exact ⟨[], FreeGroup.one_eq_mk.symm⟩
    | of a => exact ⟨[(a, true)], rfl⟩
    | inv_of a _ => exact ⟨[(a, false)], rfl⟩
    | mul x y ihx ihy =>
      obtain ⟨L₁, rfl⟩ := ihx
      obtain ⟨L₂, rfl⟩ := ihy
      exact ⟨L₁ ++ L₂, FreeGroup.mul_mk.symm⟩
  have _ : Countable (FreeGroup (Fin 2)) := hsurj.countable
  have hcount : Countable G₀ := Quotient.countable
  refine ⟨hnt, hcount, hquot_bot, fun μ hira ham ↦ ?_⟩
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G₀ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  exact eq_dirac_trivSubVNA_of_isAmenable_of_amenableRadical_eq_bot hquot_bot hira ham

end JointWitnesses

end Papers.arxiv_2309_10494
