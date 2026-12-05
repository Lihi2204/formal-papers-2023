module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09940.PoissonLimitUniformRects

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Poisson Process Vague Convergence in the Uniform (0, 1) Regime

This module proves Theorem 5 (`main.tex` lines 217–298) in the uniform $(0, 1)$ case: vague
convergence in distribution of the rescaled point process `uniformRescaledPointMeasure c G L` on
$\mathbb{R}_{\ge 0}^2$ to a non-homogeneous Poisson process with intensity $e^{-sy} \, ds \, dy$
(`tendsto_uniformRescaledPointMeasure_poisson`).

## Main declarations

* `Papers.arxiv_2307_09940.tendsto_uniformRescaledPointMeasure_poisson`
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2307_09940

private lemma lintegral_eval_poissonLocallyFiniteLaw {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (Λ : Measure X) [IsLocallyFiniteMeasure Λ]
    {K : Set X} (hKm : MeasurableSet K) (hfin : Λ K < ∞) :
    (∫⁻ μ : LocallyFiniteMeasure X, (μ : Measure X) K
      ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X))) = Λ K := by
  have hprm := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw Λ
  have hlaw := hprm.hasLaw hKm hfin
  have h1 :
      (∫⁻ x : ℝ≥0∞, x
        ∂(Measure.map (fun μ : LocallyFiniteMeasure X ↦ (μ : Measure X) K)
          (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)))) =
      ∫⁻ μ : LocallyFiniteMeasure X, (μ : Measure X) K
        ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)) :=
    lintegral_map' measurable_id.aemeasurable hlaw.aemeasurable
  have h2 :
      (∫⁻ x : ℝ≥0∞, x
        ∂((ProbabilityTheory.poissonMeasure (Λ K).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞))) =
      ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(ProbabilityTheory.poissonMeasure (Λ K).toNNReal) :=
    lintegral_map measurable_id (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞))
  rw [← h1, hlaw.map_eq, h2, TauCeti.Probability.lintegral_natCast_poissonMeasure,
    ENNReal.coe_toNNReal hfin.ne]

/-- **Theorem 5 (Uniform $(0, 1)$, vague convergence to a non-homogeneous Poisson process)**
(`main.tex` lines 217–298): when $C \sim \mathrm{Unif}(0, 1)$, the rescaled point measure
`uniformRescaledPointMeasure c G L` converges in distribution (for the vague topology on
`LocallyFiniteMeasure (ℝ≥0 × ℝ≥0)`) to the non-homogeneous Poisson point process with intensity
measure `uniformIntensityMeasure` ($e^{-sy}\,ds\,dy$ on $\mathbb{R}_{\ge 0}^2$). -/
theorem tendsto_uniformRescaledPointMeasure_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P) :
    Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨P, inferInstance⟩ (uniformRescaledPointMeasure c G L) :
        ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ≥0))))
      atTop (𝓝 uniformIntensityMeasure.poissonLocallyFiniteLaw) := by
  classical
  have hlim_eq : uniformIntensityMeasure.poissonLocallyFiniteLaw =
      ProbabilityMeasure.map
        ⟨(uniformIntensityMeasure.poissonLocallyFiniteLaw :
          Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ≥0))), inferInstance⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  rw [hlim_eq]
  let 𝒟 : Set C_c(ℝ≥0 × ℝ≥0, ℝ) := {g : C_c(ℝ≥0 × ℝ≥0, ℝ) | ∀ x, 0 ≤ g x}
  refine tendsto_probabilityMeasure_map_of_dense_laplace_of_bdd_expected_compact
    (P := fun _ : ℕ ↦ P)
    (ξ := fun L : ℕ ↦ uniformRescaledPointMeasure c G L)
    (ξ' := (id : LocallyFiniteMeasure (ℝ≥0 × ℝ≥0) → LocallyFiniteMeasure (ℝ≥0 × ℝ≥0)))
    (fun L ↦ measurable_uniformRescaledPointMeasure hc_meas hG_meas L)
    measurable_id (𝒟 := 𝒟) (fun _ hg ↦ hg)
    (fun f hf ↦ ⟨tsupport f, f.hasCompactSupport, Subset.rfl,
      fun _ hε ↦ ⟨f, hf, Subset.rfl, fun x ↦ by simpa using hε.le⟩⟩)
    (fun K hK ↦ ?_) (fun f hf ↦ ?_)
  · obtain ⟨v₀, hv₀⟩ := (hK.image (continuous_subtype_val.comp continuous_fst)).bddAbove
    obtain ⟨y₀, hy₀⟩ := (hK.image (continuous_subtype_val.comp continuous_snd)).bddAbove
    let V : ℝ := max v₀ 1
    let Y : ℝ := max y₀ 1
    have hV1 : 1 ≤ V := le_max_right _ _
    have hY1 : 1 ≤ Y := le_max_right _ _
    let Box : Set (ℝ≥0 × ℝ≥0) :=
      {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ V ∧ (p.2 : ℝ) ≤ Y}
    have hK_sub : K ⊆ Box := fun p hp ↦
      ⟨(hv₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _),
       (hy₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
    let C : ℝ≥0 := ⟨1 + V * Y, by positivity⟩
    refine ⟨C, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (Nat.ceil Y + 1)] with L hL1
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have hYL : Y ≤ (L : ℝ) :=
        (Nat.le_ceil Y).trans (by exact_mod_cast (by omega : Nat.ceil Y ≤ L))
      calc (∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) K ∂P)
          ≤ ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) Box ∂P :=
            lintegral_mono fun ω ↦ measure_mono hK_sub
        _ ≤ ENNReal.ofReal (1 + V * Y) :=
            uniformRescaledPointMeasure_box_lintegral_le hc_meas hG_meas hc_law hL1R
              (zero_le_one.trans hV1) (zero_le_one.trans hY1) hYL
        _ = C := ENNReal.ofReal_coe_nnreal (p := C)
    · have hbox_meas : MeasurableSet Box := by
        have heq : Box =
            {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ V} ∩ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ Y} := by
          ext ⟨s, y⟩; rfl
        rw [heq]
        exact ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic).inter
          ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic)
      have hΛ_box : uniformIntensityMeasure Box ≤ ENNReal.ofReal (V * Y) := by
        have hsub : Box ⊆
            {p : ℝ≥0 × ℝ≥0 | (0 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ V ∧ (p.2 : ℝ) ≤ Y} :=
          fun p hp ↦ ⟨p.1.2, hp.1, hp.2⟩
        simpa using (measure_mono hsub).trans
          (uniformIntensityMeasure_strip_le le_rfl (zero_le_one.trans hV1)
            (zero_le_one.trans hY1))
      have hΛ_K : uniformIntensityMeasure K ≤ C := by
        calc uniformIntensityMeasure K
            ≤ uniformIntensityMeasure Box := measure_mono hK_sub
          _ ≤ ENNReal.ofReal (V * Y) := hΛ_box
          _ ≤ ENNReal.ofReal (1 + V * Y) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = C := ENNReal.ofReal_coe_nnreal (p := C)
      calc (∫⁻ μ : LocallyFiniteMeasure (ℝ≥0 × ℝ≥0), (μ : Measure (ℝ≥0 × ℝ≥0)) K
              ∂(uniformIntensityMeasure.poissonLocallyFiniteLaw :
                Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ≥0))))
          = uniformIntensityMeasure K :=
            lintegral_eval_poissonLocallyFiniteLaw uniformIntensityMeasure
              hK.isClosed.measurableSet hK.measure_lt_top
        _ ≤ C := hΛ_K
  · dsimp only [𝒟] at hf
    simp only [id_eq, Measure.integral_exp_neg_poissonLocallyFiniteLaw uniformIntensityMeasure hf]
    obtain ⟨v₀_raw, hv₀⟩ :=
      (f.hasCompactSupport.image (continuous_subtype_val.comp continuous_fst)).bddAbove
    obtain ⟨y₀_raw, hy₀⟩ :=
      (f.hasCompactSupport.image (continuous_subtype_val.comp continuous_snd)).bddAbove
    let V : ℝ := max v₀_raw 1
    let Y : ℝ := max y₀_raw 1
    have hV1 : 1 ≤ V := le_max_right _ _
    have hY1 : 1 ≤ Y := le_max_right _ _
    have hVpos : 0 < V := zero_lt_one.trans_le hV1
    have hYpos : 0 < Y := zero_lt_one.trans_le hY1
    let K : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ V ∧ (p.2 : ℝ) ≤ Y}
    have hK : IsCompact K := by
      have heq : K =
          (Subtype.val ⁻¹' Set.Icc 0 V) ×ˢ (Subtype.val ⁻¹' Set.Icc 0 Y) := by
        ext ⟨s, y⟩
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨s.2, h1⟩, ⟨y.2, h2⟩⟩, fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod
        (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc)
    have hfs : tsupport f ⊆ K := fun p hp ↦
      ⟨(hv₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _),
       (hy₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨Mf_raw, hMf_raw⟩ :=
      (f.hasCompactSupport.image f.continuous).bddAbove
    let Mf : ℝ := max Mf_raw 1
    have hMf1 : 1 ≤ Mf := le_max_right _ _
    have hf_le : ∀ x, f x ≤ Mf := fun x ↦ by
      by_cases hx : x ∈ tsupport f
      · exact (hMf_raw ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact zero_le_one.trans hMf1
    let C₀ : ℝ := 1 + V * Y
    have hC₀ : 0 ≤ C₀ := by positivity
    refine tendsto_laplace_of_simple_rect_approx
      (fun L ↦ measurable_uniformRescaledPointMeasure hc_meas hG_meas L)
      hf hK hfs hMf1 hf_le hC₀ fun ε hε ↦ ?_
    obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
    let δ : ℝ := min (V / 2) (min (r / 2) (ε / (4 * (Y + 1))))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hVpos) (lt_min (half_pos hr) (div_pos hε (by positivity)))
    have hδV : δ < V := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hVpos)
    obtain ⟨m, _hm1, w, z, u_gap, v_gap, hwz_props, hI_disj, huv_props, huv_sum, hI_cov⟩ :=
      exists_disjoint_Icc_partition hδV (half_pos hr)
        (show 0 < ε / (4 * (Y + 1)) by positivity)
    obtain ⟨n, _hn1, a, b, hab_props, hJ_disj, hJ_cov⟩ :=
      exists_disjoint_Ioo_partition hYpos (half_pos hr)
    let P_cnt : ℕ := m * n
    let e : Fin m × Fin n ≃ Fin P_cnt := finProdFinEquiv
    let R_pair : Fin m × Fin n → Set (ℝ≥0 × ℝ≥0) := fun jk ↦
      {p : ℝ≥0 × ℝ≥0 | w jk.1 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z jk.1 ∧
        a jk.2 < (p.2 : ℝ) ∧ (p.2 : ℝ) < b jk.2}
    let R : Fin P_cnt → Set (ℝ≥0 × ℝ≥0) := fun p ↦ R_pair (e.symm p)
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ (hδ_pos.trans (hwz_props j).1).le
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ (hab_props k).1
    let c_p : Fin P_cnt → ℝ := fun p ↦
      let jk := e.symm p
      f (⟨w jk.1, hw_nn jk.1⟩, ⟨a jk.2, ha_nn jk.2⟩)
    let E_bad : Set (ℝ≥0 × ℝ≥0) := K \ (⋃ p : Fin P_cnt, R p)
    have hR_meas : ∀ p, MeasurableSet (R p) := fun p ↦ by
      let jk := e.symm p
      have heq : R p =
          ({p' : ℝ≥0 × ℝ≥0 | w jk.1 ≤ (p'.1 : ℝ)} ∩
            {p' : ℝ≥0 × ℝ≥0 | (p'.1 : ℝ) ≤ z jk.1}) ∩
          ({p' : ℝ≥0 × ℝ≥0 | a jk.2 < (p'.2 : ℝ)} ∩
            {p' : ℝ≥0 × ℝ≥0 | (p'.2 : ℝ) < b jk.2}) := by
        ext ⟨s, y⟩
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
          fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
      rw [heq]
      exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
        (((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Ioi).inter
          ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iio))
    have hR_sub : ∀ p, R p ⊆ K := fun p ⟨s, y⟩ ⟨_h1, h2, _h3, h4⟩ ↦
      ⟨h2.trans (hwz_props _).2.2.1.le, h4.le.trans (hab_props _).2.2.1⟩
    have hR_disj : Pairwise (Disjoint on R) := fun p₁ p₂ hp ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ⟨s, y⟩ h1 h2
      have hne : e.symm p₁ ≠ e.symm p₂ := fun heq ↦ hp (e.symm.injective heq)
      by_cases hj : (e.symm p₁).1 = (e.symm p₂).1
      · have hk : (e.symm p₁).2 ≠ (e.symm p₂).2 := fun hk' ↦ hne (Prod.ext hj hk')
        exact Set.disjoint_left.mp (hJ_disj hk) h1.2.2 h2.2.2
      · exact Set.disjoint_left.mp (hI_disj hj) ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩
    have hE_meas : MeasurableSet E_bad :=
      hK.isClosed.measurableSet.diff (MeasurableSet.iUnion hR_meas)
    have hfg_pt : ∀ x ∈ K, x ∉ E_bad →
        |f x - ∑ p, (R p).indicator (fun _ ↦ c_p p) x| ≤ ε := by
      intro x hxK hxE
      have hxU : x ∈ ⋃ p : Fin P_cnt, R p := by
        by_contra hnot
        exact hxE ⟨hxK, hnot⟩
      obtain ⟨p₀, hp₀⟩ := Set.mem_iUnion.mp hxU
      have hsum : (∑ p, (R p).indicator (fun _ ↦ c_p p) x) = c_p p₀ := by
        rw [Finset.sum_eq_single p₀]
        · exact Set.indicator_of_mem hp₀ _
        · intro p _ hpp₀
          exact Set.indicator_of_notMem (fun hp ↦ Set.disjoint_left.mp (hR_disj hpp₀) hp hp₀) _
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hsum]
      let jk := e.symm p₀
      let pt : ℝ≥0 × ℝ≥0 := (⟨w jk.1, hw_nn jk.1⟩, ⟨a jk.2, ha_nn jk.2⟩)
      have hptK : pt ∈ K := ⟨(hwz_props jk.1).2.1.le.trans (hwz_props jk.1).2.2.1.le,
        (hab_props jk.2).2.1.le.trans (hab_props jk.2).2.2.1⟩
      have hdist : dist x pt < r := by
        have hd1 : dist x.1 pt.1 < r / 2 := by
          rw [NNReal.dist_eq]
          change |(x.1 : ℝ) - w jk.1| < r / 2
          have hlo : (w jk.1 : ℝ) ≤ x.1 := hp₀.1
          have hhi : (x.1 : ℝ) ≤ z jk.1 := hp₀.2.1
          rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
          linarith [(hwz_props jk.1).2.2.2]
        have hd2 : dist x.2 pt.2 < r / 2 := by
          rw [NNReal.dist_eq]
          change |(x.2 : ℝ) - a jk.2| < r / 2
          have hlo : (a jk.2 : ℝ) ≤ x.2 := hp₀.2.2.1.le
          have hhi : (x.2 : ℝ) ≤ b jk.2 := hp₀.2.2.2.le
          rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
          linarith [(hab_props jk.2).2.2.2]
        rw [Prod.dist_eq]
        exact max_lt (hd1.trans (half_lt_self hr)) (hd2.trans (half_lt_self hr))
      exact (huc x hxK pt hptK hdist).le
    let E₁ : Set (ℝ≥0 × ℝ≥0) :=
      {p : ℝ≥0 × ℝ≥0 | (0 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ δ ∧ (p.2 : ℝ) ≤ Y}
    let E₂ : Fin (m + 1) → Set (ℝ≥0 × ℝ≥0) := fun q ↦
      {p : ℝ≥0 × ℝ≥0 | u_gap q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v_gap q ∧ (p.2 : ℝ) ≤ Y}
    let E₃ : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = Y}
    let E₄ : Fin n → Set (ℝ≥0 × ℝ≥0) := fun k ↦ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = a k}
    have hE_cov : E_bad ⊆ E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin n, E₄ k) := by
      rintro ⟨s, y⟩ ⟨⟨hsV, hyY⟩, hnotR⟩
      have hnot_pair : ∀ j k, ⟨s, y⟩ ∉ R_pair (j, k) := fun j k hm ↦
        hnotR (Set.mem_iUnion.mpr ⟨e (j, k), by simpa [R] using hm⟩)
      by_cases hsδ : (s : ℝ) ≤ δ
      · exact Or.inl (Or.inl (Or.inl ⟨s.2, hsδ, hyY⟩))
      · have hs_mem : (s : ℝ) ∈ Set.Icc δ V := ⟨(not_le.mp hsδ).le, hsV⟩
        by_cases hsI : (s : ℝ) ∈ ⋃ j : Fin m, Set.Icc (w j) (z j)
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsI
          have hy_not : (y : ℝ) ∉ ⋃ k : Fin n, Set.Ioo (a k) (b k) := by
            intro hyU
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hyU
            exact hnot_pair j k ⟨hj.1, hj.2, hk.1, hk.2⟩
          rcases hJ_cov y ⟨y.2, hyY⟩ hy_not with hy_eq | ⟨k, hy_eq⟩
          · exact Or.inl (Or.inr hy_eq)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hy_eq⟩)
        · obtain ⟨q, hq⟩ := hI_cov s hs_mem hsI
          exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨q, hq.1, hq.2, hyY⟩)))
    have hE₁_meas : MeasurableSet E₁ := by
      have heq : E₁ =
          ({p : ℝ≥0 × ℝ≥0 | (0 : ℝ) ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ δ}) ∩
            {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ Y} := by
        ext ⟨s, y⟩
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [heq]
      exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
        ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic)
    have hE₂_meas : ∀ q, MeasurableSet (E₂ q) := fun q ↦ by
      have heq : E₂ q =
          ({p : ℝ≥0 × ℝ≥0 | u_gap q ≤ (p.1 : ℝ)} ∩
            {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ v_gap q}) ∩
            {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ Y} := by
        ext ⟨s, y⟩
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [heq]
      exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
        ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic)
    have hE₃_meas : MeasurableSet E₃ :=
      (NNReal.continuous_coe.measurable.comp measurable_snd) (measurableSet_singleton Y)
    have hE₄_meas : ∀ k, MeasurableSet (E₄ k) := fun k ↦
      (NNReal.continuous_coe.measurable.comp measurable_snd) (measurableSet_singleton (a k))
    have hΛ_E₁ : uniformIntensityMeasure E₁ ≤ ENNReal.ofReal (δ * Y) := by
      simpa [E₁] using uniformIntensityMeasure_strip_le le_rfl hδ_pos.le hYpos.le
    have hΛ_E₂ : ∀ q, uniformIntensityMeasure (E₂ q) ≤
        ENNReal.ofReal ((v_gap q - u_gap q) * Y) := fun q ↦
      uniformIntensityMeasure_strip_le (hδ_pos.trans_le (huv_props q).1).le
        (huv_props q).2.1 hYpos.le
    have hΛ_E_bad : uniformIntensityMeasure.real E_bad ≤ ε := by
      have hle : uniformIntensityMeasure E_bad ≤ ENNReal.ofReal (ε / 2) := by
        calc uniformIntensityMeasure E_bad
            ≤ uniformIntensityMeasure
                (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin n, E₄ k)) :=
              measure_mono hE_cov
          _ ≤ uniformIntensityMeasure E₁ +
                ∑ q : Fin (m + 1), uniformIntensityMeasure (E₂ q) := by
              have h3 : uniformIntensityMeasure E₃ = 0 := uniformIntensityMeasure_slice_eq_zero Y
              have h4 : uniformIntensityMeasure (⋃ k : Fin n, E₄ k) = 0 := by
                refine le_antisymm ?_ bot_le
                exact ((measure_iUnion_le _).trans_eq (tsum_fintype _)).trans_eq
                  (Finset.sum_eq_zero fun k _ ↦ uniformIntensityMeasure_slice_eq_zero (a k))
              calc uniformIntensityMeasure
                    (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin n, E₄ k))
                  ≤ uniformIntensityMeasure (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃) +
                      uniformIntensityMeasure (⋃ k : Fin n, E₄ k) := measure_union_le _ _
                _ ≤ uniformIntensityMeasure (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q)) +
                      uniformIntensityMeasure E₃ + 0 := by
                    rw [h4]; gcongr; exact measure_union_le _ _
                _ ≤ uniformIntensityMeasure E₁ +
                      uniformIntensityMeasure (⋃ q : Fin (m + 1), E₂ q) := by
                    rw [h3, add_zero, add_zero]; exact measure_union_le _ _
                _ ≤ uniformIntensityMeasure E₁ +
                      ∑ q : Fin (m + 1), uniformIntensityMeasure (E₂ q) := by
                    gcongr; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
          _ ≤ ENNReal.ofReal (δ * Y) +
                ∑ q : Fin (m + 1), ENNReal.ofReal ((v_gap q - u_gap q) * Y) :=
              add_le_add hΛ_E₁ (Finset.sum_le_sum fun q _ ↦ hΛ_E₂ q)
          _ = ENNReal.ofReal (δ * Y + ∑ q : Fin (m + 1), (v_gap q - u_gap q) * Y) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
                  mul_nonneg (sub_nonneg.mpr (huv_props q).2.1) hYpos.le),
                ← ENNReal.ofReal_add (mul_nonneg hδ_pos.le hYpos.le)
                  (Finset.sum_nonneg fun q _ ↦
                    mul_nonneg (sub_nonneg.mpr (huv_props q).2.1) hYpos.le)]
          _ ≤ ENNReal.ofReal (ε / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← Finset.sum_mul]
              have hY1_pos : 0 < Y + 1 := by linarith
              have hδY : δ * Y ≤ ε / 4 := by
                have h1 : δ ≤ ε / (4 * (Y + 1)) := (min_le_right _ _).trans (min_le_right _ _)
                calc δ * Y ≤ δ * (Y + 1) := by gcongr; linarith
                  _ ≤ (ε / (4 * (Y + 1))) * (Y + 1) := by gcongr
                  _ = ε / 4 := by field_simp [hY1_pos.ne']
              have hsumY : (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * Y ≤ ε / 4 := by
                calc (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * Y
                    ≤ (ε / (4 * (Y + 1))) * Y := by gcongr
                  _ ≤ (ε / (4 * (Y + 1))) * (Y + 1) := by gcongr; linarith
                  _ = ε / 4 := by field_simp [hY1_pos.ne']
              linarith
      calc uniformIntensityMeasure.real E_bad
          ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
        _ ≤ ε := by linarith
    have hΛ_K : uniformIntensityMeasure.real K ≤ C₀ := by
      have hle : uniformIntensityMeasure K ≤ ENNReal.ofReal (V * Y) := by
        have hsub : K ⊆
            {p : ℝ≥0 × ℝ≥0 | (0 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ V ∧ (p.2 : ℝ) ≤ Y} :=
          fun p hp ↦ ⟨p.1.2, hp.1, hp.2⟩
        simpa using (measure_mono hsub).trans
          (uniformIntensityMeasure_strip_le le_rfl hVpos.le hYpos.le)
      calc uniformIntensityMeasure.real K
          ≤ (ENNReal.ofReal (V * Y)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = V * Y := ENNReal.toReal_ofReal (mul_nonneg hVpos.le hYpos.le)
        _ ≤ C₀ := by dsimp [C₀]; linarith
    refine ⟨P_cnt, R, c_p, E_bad,
      fun p ↦ ⟨hR_meas p, hR_sub p, hf _, hf_le _⟩, hR_disj, hE_meas, Set.sdiff_subset,
      hfg_pt, hΛ_K, hΛ_E_bad, ?_, ?_⟩
    · let L₀ : ℕ := Nat.ceil (4 * ((m : ℝ) + 2) * Y / ε) + Nat.ceil Y + 1
      filter_upwards [eventually_ge_atTop (max L₀ 1)] with L hL
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL1)
      have hYL_le : Y ≤ (L : ℝ) :=
        (Nat.le_ceil Y).trans (by exact_mod_cast (by omega : Nat.ceil Y ≤ L))
      have h_E₁_lint :
          ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₁ ∂P ≤
            ENNReal.ofReal (δ * Y + Y / L) := by
        simpa [E₁] using uniformRescaledPointMeasure_strip_lintegral_le
          hc_meas hG_meas hc_law hLpos le_rfl hδ_pos.le hYpos.le
      have h_E₂_lint : ∀ q,
          ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q) ∂P ≤
            ENNReal.ofReal ((v_gap q - u_gap q) * Y + Y / L) := fun q ↦
        uniformRescaledPointMeasure_strip_lintegral_le hc_meas hG_meas hc_law hLpos
          (hδ_pos.trans_le (huv_props q).1).le (huv_props q).2.1 hYpos.le
      have h_E₃_lint :
          ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₃ ∂P = 0 :=
        uniformRescaledPointMeasure_slice_lintegral_zero hc_meas hG_meas hc_law hLpos Y
      have h_E₄_lint : ∀ k,
          ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₄ k) ∂P = 0 :=
        fun k ↦ uniformRescaledPointMeasure_slice_lintegral_zero hc_meas hG_meas hc_law hLpos (a k)
      have h_pt_union : ∀ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E_bad ≤
          (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₁ +
            (∑ q : Fin (m + 1),
              (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q)) +
            (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₃ +
            ∑ k : Fin n,
              (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₄ k) := by
        intro ω
        let ν : Measure (ℝ≥0 × ℝ≥0) := uniformRescaledPointMeasure c G L ω
        calc ν E_bad
            ≤ ν (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin n, E₄ k)) :=
              measure_mono hE_cov
          _ ≤ ν (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃) + ν (⋃ k : Fin n, E₄ k) :=
              measure_union_le _ _
          _ ≤ ν (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q)) + ν E₃ + ∑ k : Fin n, ν (E₄ k) := by
              gcongr
              · exact measure_union_le _ _
              · exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
          _ ≤ ν E₁ + ∑ q : Fin (m + 1), ν (E₂ q) + ν E₃ + ∑ k : Fin n, ν (E₄ k) := by
              gcongr
              exact (measure_union_le _ _).trans
                (by gcongr; exact (measure_iUnion_le _).trans_eq (tsum_fintype _))
      have hmeas_E₁ : Measurable (fun ω ↦
          (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₁) :=
        (Measure.measurable_coe hE₁_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_uniformRescaledPointMeasure hc_meas hG_meas L))
      have hmeas_E₂ : ∀ q, Measurable (fun ω ↦
          (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q)) := fun q ↦
        (Measure.measurable_coe (hE₂_meas q)).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_uniformRescaledPointMeasure hc_meas hG_meas L))
      have hmeas_E₃ : Measurable (fun ω ↦
          (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₃) :=
        (Measure.measurable_coe hE₃_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_uniformRescaledPointMeasure hc_meas hG_meas L))
      have hmeas_E₄ : ∀ k, Measurable (fun ω ↦
          (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₄ k)) := fun k ↦
        (Measure.measurable_coe (hE₄_meas k)).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_uniformRescaledPointMeasure hc_meas hG_meas L))
      have h_E_bad_lint :
          ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E_bad ∂P ≤
            ENNReal.ofReal ε := by
        calc ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E_bad ∂P
            ≤ ∫⁻ ω, ((uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₁ +
                (∑ q : Fin (m + 1),
                  (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q)) +
                (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₃ +
                ∑ k : Fin n,
                  (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₄ k)) ∂P :=
              lintegral_mono h_pt_union
          _ = (∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₁ ∂P) +
                (∑ q : Fin (m + 1),
                  ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q) ∂P) +
                (∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₃ ∂P) +
                ∑ k : Fin n,
                  ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₄ k) ∂P := by
              have hS₂ : Measurable (fun ω ↦ ∑ q : Fin (m + 1),
                  (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q)) :=
                Finset.measurable_fun_sum Finset.univ fun q _ ↦ hmeas_E₂ q
              have h1 := lintegral_add_left (μ := P) ((hmeas_E₁.add hS₂).add hmeas_E₃)
                (fun ω ↦ ∑ k : Fin n,
                  (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₄ k))
              have h2 := lintegral_add_left (μ := P) (hmeas_E₁.add hS₂)
                (fun ω ↦ (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E₃)
              have h3 := lintegral_add_left (μ := P) hmeas_E₁
                (fun ω ↦ ∑ q : Fin (m + 1),
                  (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) (E₂ q))
              have h4 := lintegral_finsetSum (μ := P) Finset.univ fun q _ ↦ hmeas_E₂ q
              have h5 := lintegral_finsetSum (μ := P) Finset.univ fun k _ ↦ hmeas_E₄ k
              simp only [Pi.add_apply] at h1 h2 h3
              rw [h1, h2, h3, h4, h5]
          _ ≤ ENNReal.ofReal (δ * Y + Y / L) +
                ∑ q : Fin (m + 1), ENNReal.ofReal ((v_gap q - u_gap q) * Y + Y / L) := by
              rw [h_E₃_lint, Finset.sum_eq_zero (fun k _ ↦ h_E₄_lint k), add_zero, add_zero]
              exact add_le_add h_E₁_lint (Finset.sum_le_sum fun q _ ↦ h_E₂_lint q)
          _ = ENNReal.ofReal ((δ * Y + Y / L) +
                ∑ q : Fin (m + 1), ((v_gap q - u_gap q) * Y + Y / L)) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
                  add_nonneg (mul_nonneg (sub_nonneg.mpr (huv_props q).2.1) hYpos.le)
                    (div_nonneg hYpos.le hLpos.le)),
                ← ENNReal.ofReal_add
                  (add_nonneg (mul_nonneg hδ_pos.le hYpos.le) (div_nonneg hYpos.le hLpos.le))
                  (Finset.sum_nonneg fun q _ ↦
                    add_nonneg (mul_nonneg (sub_nonneg.mpr (huv_props q).2.1) hYpos.le)
                      (div_nonneg hYpos.le hLpos.le))]
          _ ≤ ENNReal.ofReal ε := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
                Finset.card_fin, nsmul_eq_mul]
              have hY1_pos : 0 < Y + 1 := by linarith
              have hδY : δ * Y ≤ ε / 4 := by
                have h1 : δ ≤ ε / (4 * (Y + 1)) := (min_le_right _ _).trans (min_le_right _ _)
                calc δ * Y ≤ δ * (Y + 1) := by gcongr; linarith
                  _ ≤ (ε / (4 * (Y + 1))) * (Y + 1) := by gcongr
                  _ = ε / 4 := by field_simp [hY1_pos.ne']
              have hsumY : (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * Y ≤ ε / 4 := by
                calc (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * Y
                    ≤ (ε / (4 * (Y + 1))) * Y := by gcongr
                  _ ≤ (ε / (4 * (Y + 1))) * (Y + 1) := by gcongr; linarith
                  _ = ε / 4 := by field_simp [hY1_pos.ne']
              have hprod_le : ((m + 2 : ℕ) : ℝ) * (Y / L) ≤ ε / 4 := by
                have hm2_nn : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
                have hceil : 4 * ((m : ℝ) + 2) * Y / ε ≤ (L : ℝ) := by
                  calc 4 * ((m : ℝ) + 2) * Y / ε
                      ≤ (Nat.ceil (4 * ((m : ℝ) + 2) * Y / ε) : ℝ) := Nat.le_ceil _
                    _ ≤ (L₀ : ℝ) := by
                        exact_mod_cast (by omega : Nat.ceil (4 * ((m : ℝ) + 2) * Y / ε) ≤ L₀)
                    _ ≤ (L : ℝ) := by exact_mod_cast hLL₀
                rw [← mul_div_assoc, div_le_iff₀ hLpos]
                calc ((m + 2 : ℕ) : ℝ) * Y
                    = (4 * ((m : ℝ) + 2) * Y / ε) * (ε / 4) := by
                        push_cast; field_simp [hε.ne']
                  _ ≤ (L : ℝ) * (ε / 4) := by gcongr
                  _ = (ε / 4) * (L : ℝ) := mul_comm _ _
              have hsum_eq :
                  (δ * Y + Y / L) + ((∑ q : Fin (m + 1), (v_gap q - u_gap q)) * Y +
                    ((m + 1 : ℕ) : ℝ) * (Y / L)) =
                  δ * Y + (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * Y +
                    ((m + 2 : ℕ) : ℝ) * (Y / L) := by
                push_cast; ring
              linarith
      have hK_lint :
          ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) K ∂P ≤
            ENNReal.ofReal C₀ :=
        uniformRescaledPointMeasure_box_lintegral_le hc_meas hG_meas hc_law hL1R
          hVpos.le hYpos.le hYL_le
      have hint_K : Integrable
          (fun ω ↦ (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real K) P := by
        refine ⟨((Measure.measurable_coe hK.isClosed.measurableSet).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_uniformRescaledPointMeasure hc_meas
              hG_meas L))).ennreal_toReal.aestronglyMeasurable,
          ?_⟩
        rw [HasFiniteIntegral]
        refine (lintegral_mono fun ω ↦ ?_).trans_lt (hK_lint.trans_lt ENNReal.ofReal_lt_top)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
      have hint_E : Integrable
          (fun ω ↦ (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real E_bad) P := by
        refine ⟨((Measure.measurable_coe hE_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_uniformRescaledPointMeasure hc_meas
              hG_meas L))).ennreal_toReal.aestronglyMeasurable,
          ?_⟩
        rw [HasFiniteIntegral]
        refine (lintegral_mono fun ω ↦ ?_).trans_lt (h_E_bad_lint.trans_lt ENNReal.ofReal_lt_top)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal ((measure_mono Set.sdiff_subset).trans_lt
            hK.measure_lt_top).ne]
      have hK_int_le :
          ∫ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real K ∂P ≤ C₀ := by
        have h1 : ENNReal.ofReal
            (∫ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real K ∂P) ≤
            ENNReal.ofReal C₀ := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_K
            (ae_of_all _ fun _ ↦ measureReal_nonneg)]
          refine (lintegral_mono fun ω ↦ ?_).trans hK_lint
          rw [Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
        exact (ENNReal.ofReal_le_ofReal_iff hC₀).mp h1
      have hE_int_le :
          ∫ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real E_bad ∂P ≤ ε := by
        have h1 : ENNReal.ofReal
            (∫ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real E_bad ∂P) ≤
            ENNReal.ofReal ε := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_E
            (ae_of_all _ fun _ ↦ measureReal_nonneg)]
          refine (lintegral_mono fun ω ↦ ?_).trans h_E_bad_lint
          rw [Measure.real, ENNReal.ofReal_toReal ((measure_mono Set.sdiff_subset).trans_lt
            hK.measure_lt_top).ne]
        exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h1
      exact ⟨hint_K, hint_E, hK_int_le, hE_int_le⟩
    · have hreal := tendsto_uniform_laplace_rects hc_meas hG_meas hindep hc_law hG_cond
        (fun j ↦ hδ_pos.trans (hwz_props j).1) (fun j ↦ (hwz_props j).2.1) hI_disj
        (fun k ↦ (hab_props k).1) (fun k ↦ (hab_props k).2.1) hJ_disj
        (t := fun j k ↦ f (⟨w j, hw_nn j⟩, ⟨a k, ha_nn k⟩)) (fun j k ↦ hf _)
      have hsum1 : ∀ (L : ℝ) (ω : Ω),
          (∑ p : Fin P_cnt, c_p p *
            (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real (R p)) =
          ∑ j : Fin m, ∑ k : Fin n,
            f (⟨w j, hw_nn j⟩, ⟨a k, ha_nn k⟩) *
              (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real
                {p : ℝ≥0 × ℝ≥0 | w j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z j ∧
                  a k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b k} := by
        intro L ω
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp [c_p, R, R_pair]
      have hsum2 :
          (∑ p : Fin P_cnt, (1 - Real.exp (-c_p p)) * uniformIntensityMeasure.real (R p)) =
          ∑ j : Fin m, ∑ k : Fin n,
            (1 - Real.exp (-f (⟨w j, hw_nn j⟩, ⟨a k, ha_nn k⟩))) *
              uniformIntensityMeasure.real
                {p : ℝ≥0 × ℝ≥0 | w j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z j ∧
                  a k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b k} := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp [c_p, R, R_pair]
      simp_rw [hsum1, hsum2]
      exact hreal.comp tendsto_natCast_atTop_atTop

end Papers.arxiv_2307_09940
