module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04023.Symmetry

import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Intensity Monotonicity and Mixing for Classical and Monotone WDRCMs

Formalizes the monotone coupling in intensity $\lambda \le \lambda'$ under `IsMonotone`
(Section 2), the equivalence of the supremum and infimum definitions of the critical
annulus-crossing intensity $\widehat{\lambda}_c$, and the verification of both `IsMonotone` and
`IsMixing` for every `ClassicalWDRCM` from Emmanuel Jacob, *Only long edges can erase the
subcritical annulus-crossing phase of weight-dependent random connection models*
(`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.wdrcmMeasure_mono_intensity`: under `IsMonotone M`, monotone events
  in vertices and edges are non-decreasing in intensity $\lambda$.
- `Papers.arxiv_2311_04023.annulusCrossingProbReal_mono`,
  `Papers.arxiv_2311_04023.localCrossingProbReal_mono`,
  `Papers.arxiv_2311_04023.longEdgeProbReal_mono`,
  `Papers.arxiv_2311_04023.shiftedLongEdgeProbReal_mono`,
  `Papers.arxiv_2311_04023.badLongEdgeProbReal_mono`: event probability monotonicity.
- `Papers.arxiv_2311_04023.criticalAnnulusIntensity_eq_inf`: equality
  $\widehat{\lambda}_c = \inf\{\lambda > 0 : \limsup_{r \to \infty} \mathbb{P}_\lambda(C(r))
  > 0\}$ under `IsMonotone M`.
- `Papers.arxiv_2311_04023.ClassicalWDRCM.isMonotone`,
  `Papers.arxiv_2311_04023.ClassicalWDRCM.isMixing`: classical WDRCMs satisfy both the
  monotonicity and mixing hypotheses (with every index $\zeta > 0$).

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Section 2, `arXiv:2311.04023v3`):
  - Monotone coupling of $\mathcal{G}^\lambda$ and $\mathcal{G}^{\lambda'}$ under the monotonicity
    hypothesis: `wdrcmMeasure_mono_intensity`, `annulusCrossingProbReal_mono`,
    `badLongEdgeProbReal_mono`.
  - Equivalence $\sup\{\lambda > 0 : \mathbb{P}_\lambda(C(r)) \to 0\} = \inf\{\lambda > 0 :
    \limsup \mathbb{P}_\lambda(C(r)) > 0\}$: `criticalAnnulusIntensity_eq_inf`.
  - Classical WDRCM implies both monotonicity and mixing: `ClassicalWDRCM.isMonotone`,
    `ClassicalWDRCM.isMixing`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Measurable configuration union and monotone intensity coupling -/

/-- Joint measurability of configuration union `(ξ₁, ξ₂) ↦ ξ₁.union ξ₂` on `MarkedConfig d`. -/
private lemma measurable_union_markedConfig (d : ℕ) :
    Measurable (fun p : MarkedConfig d × MarkedConfig d ↦ p.1.union p.2) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let g : MarkedConfig d × MarkedPoint d → ℝ≥0∞ :=
    ({q : MarkedConfig d × MarkedPoint d | q.2 ∈ q.1.pts}).indicator 1
  have hg : Measurable g :=
    measurable_one.indicator (measurableSet_mem_pts.preimage measurable_swap)
  have hm_sum : Measurable fun p : MarkedConfig d × MarkedConfig d ↦
      ∑' y : ↑(p.1.pts ∩ Λ), g (p.2, y.1) :=
    (measurable_tsum_window_prod hΛb hΛm hg).comp measurable_swap
  have hm_inter_enn : Measurable fun p : MarkedConfig d × MarkedConfig d ↦
      ((p.1.pts ∩ p.2.pts ∩ Λ).ncard : ℝ≥0∞) := by
    convert hm_sum using 1
    ext ⟨ξ₁, ξ₂⟩
    have hfin : (ξ₁.pts ∩ Λ).Finite := ξ₁.finite_inter hΛb
    let : Fintype ↑(ξ₁.pts ∩ Λ) := hfin.fintype
    have hind (y : ↑(ξ₁.pts ∩ Λ)) :
        g (ξ₂, y.1) = if y.1 ∈ ξ₂.pts then (1 : ℝ≥0∞) else 0 := by
      dsimp only [g]
      rw [indicator_apply]
      simp only [mem_ofPred_eq, Pi.one_apply]
    simp_rw [hind, tsum_fintype]
    have hcard :
        (∑ y : ↑(ξ₁.pts ∩ Λ), if y.1 ∈ ξ₂.pts then (1 : ℝ≥0∞) else 0) =
          (((Finset.univ.filter fun y : ↑(ξ₁.pts ∩ Λ) ↦ y.1 ∈ ξ₂.pts).card : ℕ) : ℝ≥0∞) := by
      rw [← Finset.sum_filter]
      simp
    rw [hcard]
    congr 1
    have himg : (Subtype.val '' ((Finset.univ.filter fun y : ↑(ξ₁.pts ∩ Λ) ↦ y.1 ∈ ξ₂.pts :
        Finset ↑(ξ₁.pts ∩ Λ)) : Set ↑(ξ₁.pts ∩ Λ))) = ξ₁.pts ∩ ξ₂.pts ∩ Λ := by
      ext z
      simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, mem_inter_iff]
      constructor
      · rintro ⟨a, ⟨ha1, haΛ⟩, ha2, rfl⟩
        exact ⟨⟨ha1, ha2⟩, haΛ⟩
      · rintro ⟨⟨h1, h2⟩, hΛ⟩
        exact ⟨z, ⟨h1, hΛ⟩, h2, rfl⟩
    rw [← Set.ncard_coe_finset, ← (Subtype.val_injective (α := MarkedPoint d)).injOn.ncard_image,
      himg]
  have hm_inter : Measurable fun p : MarkedConfig d × MarkedConfig d ↦
      (p.1.pts ∩ p.2.pts ∩ Λ).ncard := by
    intro s _
    have hcnt : ((Nat.cast : ℕ → ℝ≥0∞) '' s).Countable := (Set.to_countable s).image _
    convert hm_inter_enn hcnt.measurableSet using 1
    ext p
    simp [Nat.cast_inj]
  have heq_ncard : (fun p : MarkedConfig d × MarkedConfig d ↦
      ((p.1.union p.2).pts ∩ Λ).ncard) =
      fun p ↦ (p.1.pts ∩ Λ).ncard + (p.2.pts ∩ Λ).ncard -
        (p.1.pts ∩ p.2.pts ∩ Λ).ncard := by
    ext ⟨ξ₁, ξ₂⟩
    dsimp only
    have hset : (ξ₁.union ξ₂).pts ∩ Λ = (ξ₁.pts ∩ Λ) ∪ (ξ₂.pts ∩ Λ) := by
      ext z; simp [PointConfig.pts_union, union_inter_distrib_right]
    have hinter : (ξ₁.pts ∩ Λ) ∩ (ξ₂.pts ∩ Λ) = ξ₁.pts ∩ ξ₂.pts ∩ Λ := by
      ext z; simp only [mem_inter_iff]; tauto
    have hadd := Set.ncard_union_add_ncard_inter (ξ₁.pts ∩ Λ) (ξ₂.pts ∩ Λ)
      (ξ₁.finite_inter hΛb) (ξ₂.finite_inter hΛb)
    rw [← hset, hinter] at hadd
    omega
  rw [heq_ncard]
  exact (((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_fst).add
    ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_snd)).sub hm_inter

/-- Lifting `pairGraph` into `EdgeUniforms` via `indexOfPt` yields an exact slice identity on
`edgeUniformMeasure`. -/
private lemma edgeUniformMeasure_preimage_eq_infinitePi {d : ℕ} (M : GeneralizedWDRCM d)
    {E : Set (WDRCMSample d)} (hE : MeasurableSet E)
    (Q : (ξ : MarkedConfig d) → SimpleGraph ξ.pts → Prop)
    (hE_eq : ∀ ω : WDRCMSample d, ω ∈ E ↔ Q ω.1 (connectionGraph M ω))
    (ξ : MarkedConfig d) :
    MeasurableSet {W : Sym2 ξ.pts → ℝ | Q ξ (pairGraph M ξ W)} ∧
      edgeUniformMeasure (Prod.mk ξ ⁻¹' E) =
        Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
          {W : Sym2 ξ.pts → ℝ | Q ξ (pairGraph M ξ W)} := by
  classical
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let f : ξ.pts → ℕ × ℕ := fun a ↦ indexOfPt ξ a.1
  have hf_inj : Injective f := fun a b h ↦ Subtype.ext (injOn_indexOfPt ξ a.2 b.2 h)
  let φ : EdgeUniforms → Sym2 ξ.pts → ℝ := fun U e ↦ U (e.map f)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (e.map f)
  let liftW : (Sym2 ξ.pts → ℝ) → EdgeUniforms := fun W e ↦
    if h : ∃ a b : ξ.pts, e = s(f a, f b) then W s(h.choose, h.choose_spec.choose) else 0
  have hliftW_meas : Measurable liftW := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    dsimp only [liftW]
    split_ifs with h
    · exact measurable_pi_apply _
    · exact measurable_const
  let S_W : Set (Sym2 ξ.pts → ℝ) := {W | Q ξ (pairGraph M ξ W)}
  have hSW_eq : S_W = liftW ⁻¹' (Prod.mk ξ ⁻¹' E) := by
    ext W
    simp only [S_W, mem_ofPred_eq, mem_preimage, hE_eq]
    have hg_eq : connectionGraph M (ξ, liftW W) = pairGraph M ξ W := by
      ext a b
      rw [connectionGraph_adj_iff, pairGraph_adj_iff]
      refine and_congr_right fun _ ↦ ?_
      dsimp only [liftW]
      have hex : ∃ a' b' : ξ.pts, s(indexOfPt ξ a.1, indexOfPt ξ b.1) = s(f a', f b') :=
        ⟨a, b, rfl⟩
      split_ifs with h
      · have hsym := h.choose_spec.choose_spec
        have hpair : s(h.choose, h.choose_spec.choose) = s(a, b) :=
          Sym2.map.injective hf_inj (by simpa only [Sym2.map_mk] using hsym.symm)
        rw [hpair]
      · exact absurd hex h
    rw [hg_eq]
  have hSW_meas : MeasurableSet S_W := by
    rw [hSW_eq]
    exact hliftW_meas (measurable_const.prodMk measurable_id hE)
  have hpre : Prod.mk ξ ⁻¹' E = φ ⁻¹' S_W := by
    ext U
    simp only [mem_preimage, S_W, mem_ofPred_eq, hE_eq]
    have hg_eq : connectionGraph M (ξ, U) = pairGraph M ξ (φ U) := by
      ext a b
      rw [connectionGraph_adj_iff, pairGraph_adj_iff]
      rfl
    rw [hg_eq]
  refine ⟨hSW_meas, ?_⟩
  rw [hpre, ← Measure.map_apply hφ_meas hSW_meas, edgeUniformMeasure_def]
  change (Measure.infinitePi (fun _ : Sym2 (ℕ × ℕ) ↦ μ₀)).map φ S_W =
    (Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ μ₀)) S_W
  rw [Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective hf_inj)]

/-- Monotone coupling in intensity $\lambda_1 \le \lambda_2$ under `IsMonotone M`: any
measurable event characterized by a graph predicate monotone under vertex and edge addition has
non-decreasing $\mathbb{P}_\lambda$-measure. -/
theorem wdrcmMeasure_mono_intensity {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) {E : Set (WDRCMSample d)} (hE : MeasurableSet E)
    (Q : (ξ : MarkedConfig d) → SimpleGraph ξ.pts → Prop)
    (hE_eq : ∀ ω : WDRCMSample d, ω ∈ E ↔ Q ω.1 (connectionGraph M ω))
    (hQ_mono : ∀ (ξ₁ ξ₂ : MarkedConfig d) (hsub : ξ₁.pts ⊆ ξ₂.pts)
      (G₁ : SimpleGraph ξ₁.pts) (G₂ : SimpleGraph ξ₂.pts),
      (∀ x y : ξ₁.pts, G₁.Adj x y → G₂.Adj ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩) →
      Q ξ₁ G₁ → Q ξ₂ G₂) :
    wdrcmMeasure d lam₁ E ≤ wdrcmMeasure d lam₂ E := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hslice_mono : ∀ (ξ₁ ξ₂ : MarkedConfig d), ξ₁.pts ⊆ ξ₂.pts →
      edgeUniformMeasure (Prod.mk ξ₁ ⁻¹' E) ≤ edgeUniformMeasure (Prod.mk ξ₂ ⁻¹' E) := by
    intro ξ₁ ξ₂ hsub
    obtain ⟨hSW₁_meas, hprob₁⟩ := edgeUniformMeasure_preimage_eq_infinitePi M hE Q hE_eq ξ₁
    obtain ⟨_, hprob₂⟩ := edgeUniformMeasure_preimage_eq_infinitePi M hE Q hE_eq ξ₂
    rw [hprob₁, hprob₂]
    let incl : ξ₁.pts ↪ ξ₂.pts :=
      ⟨fun x ↦ ⟨x.1, hsub x.2⟩,
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ξ₂.pts → MarkedPoint d) h)⟩
    let res : (Sym2 ξ₂.pts → ℝ) → (Sym2 ξ₁.pts → ℝ) := fun W e ↦ W (e.map incl)
    have hres_meas : Measurable res := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply _
    have hmap_res : (Measure.infinitePi (fun _ : Sym2 ξ₂.pts ↦ μ₀)).map res =
        Measure.infinitePi (fun _ : Sym2 ξ₁.pts ↦ μ₀) :=
      Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective incl.injective)
    rw [← hmap_res, Measure.map_apply hres_meas hSW₁_meas]
    refine measure_mono fun W₂ hW₂ ↦ ?_
    simp only [mem_preimage, mem_ofPred_eq] at hW₂ ⊢
    refine hQ_mono ξ₁ ξ₂ hsub (pairGraph M ξ₁ (res W₂)) (pairGraph M ξ₂ W₂) ?_ hW₂
    intro x y hxy
    rw [pairGraph_adj_iff] at hxy ⊢
    refine ⟨fun h ↦ hxy.1 (Subtype.ext (congrArg (Subtype.val : ξ₂.pts → MarkedPoint d) h)), ?_⟩
    have her_sub : (ξ₁.eraseSet {x.1, y.1}).pts ⊆ (ξ₂.eraseSet {x.1, y.1}).pts := by
      intro z hz
      simp only [PointConfig.pts_eraseSet, Set.mem_sdiff] at hz ⊢
      exact ⟨hsub hz.1, hz.2⟩
    exact hxy.2.trans_le ((isMonotone_iff M).mp hmono x.1 y.1 _ _ her_sub)
  have hm_fn : Measurable fun ξ : MarkedConfig d ↦ edgeUniformMeasure (Prod.mk ξ ⁻¹' E) := by
    have heq : (fun ξ : MarkedConfig d ↦ edgeUniformMeasure (Prod.mk ξ ⁻¹' E)) =
        fun ξ ↦ ∫⁻ U : EdgeUniforms, E.indicator (1 : WDRCMSample d → ℝ≥0∞) (ξ, U)
          ∂edgeUniformMeasure := by
      ext ξ
      have hm_slice : MeasurableSet (Prod.mk ξ ⁻¹' E) :=
        (measurable_const.prodMk measurable_id) hE
      rw [← lintegral_indicator_one hm_slice]
      rfl
    rw [heq]
    exact (measurable_one.indicator hE).lintegral_prod_right'
  let δ : ℝ≥0 := lam₂ - lam₁
  let P₁ := poissonConfigMeasure lam₁ (markedLebesgueMeasure d)
  let Pδ := poissonConfigMeasure δ (markedLebesgueMeasure d)
  let P₂ := poissonConfigMeasure lam₂ (markedLebesgueMeasure d)
  have hlaw : (P₁.prod Pδ).map (fun p : MarkedConfig d × MarkedConfig d ↦ p.1.union p.2) =
      P₂ := by
    simpa only [δ, add_tsub_cancel_of_le hlam] using
      map_union_prod_poissonConfigMeasure lam₁ δ (markedLebesgueMeasure d)
  rw [wdrcmMeasure_def, Measure.prod_apply hE, wdrcmMeasure_def, Measure.prod_apply hE]
  calc ∫⁻ ξ₁, edgeUniformMeasure (Prod.mk ξ₁ ⁻¹' E) ∂P₁
      = ∫⁻ p : MarkedConfig d × MarkedConfig d, edgeUniformMeasure (Prod.mk p.1 ⁻¹' E)
          ∂(P₁.prod Pδ) := by
          rw [← lintegral_map hm_fn measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    _ ≤ ∫⁻ p : MarkedConfig d × MarkedConfig d,
          edgeUniformMeasure (Prod.mk (p.1.union p.2) ⁻¹' E) ∂(P₁.prod Pδ) := by
          refine lintegral_mono fun p ↦ hslice_mono p.1 (p.1.union p.2) ?_
          rw [PointConfig.pts_union]
          exact subset_union_left
    _ = ∫⁻ ξ₂, edgeUniformMeasure (Prod.mk ξ₂ ⁻¹' E) ∂P₂ := by
          rw [← lintegral_map hm_fn (measurable_union_markedConfig d), hlaw]

/-- Transferring a walk along a subgraph embedding `incl` preserves its support coordinates. -/
private lemma walk_map_of_mono {d : ℕ} {ξ₁ ξ₂ : MarkedConfig d} {hsub : ξ₁.pts ⊆ ξ₂.pts}
    {G₁ : SimpleGraph ξ₁.pts} {G₂ : SimpleGraph ξ₂.pts}
    (hadj : ∀ x y : ξ₁.pts, G₁.Adj x y → G₂.Adj ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩)
    {a b : ξ₁.pts} (w : G₁.Walk a b) :
    ∃ w' : G₂.Walk ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩,
      ∀ z' ∈ w'.support, ∃ z ∈ w.support, z'.1 = z.1 := by
  let hom : G₁ →g G₂ := ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun {x y} h ↦ hadj x y h⟩
  refine ⟨w.map hom, fun z' hz' ↦ ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
  rcases hz' with ⟨z, hz, rfl⟩
  exact ⟨z, hz, rfl⟩

/-- Under `IsMonotone M`, $\lambda \mapsto \mathbb{P}_\lambda(C(r))$ is non-decreasing. -/
theorem annulusCrossingProbReal_mono {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    annulusCrossingProbReal M lam₁ r ≤ annulusCrossingProbReal M lam₂ r := by
  simp only [annulusCrossingProbReal_def, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine wdrcmMeasure_mono_intensity M hmono hlam (measurableSet_annulusCrossingEvent M r)
    (fun ξ G ↦ ∃ (a b : ξ.pts), a.1.1 ∈ Metric.ball 0 r ∧
      b.1.1 ∈ (Metric.ball 0 (2 * r))ᶜ ∧ G.Reachable a b)
    (fun _ ↦ by simp only [annulusCrossingEvent_def, pathEvent_def, mem_ofPred_eq])
    fun ξ₁ ξ₂ hsub G₁ G₂ hadj ⟨a, b, ha, hb, ⟨w⟩⟩ ↦ ?_
  obtain ⟨w', _⟩ := walk_map_of_mono hadj w
  exact ⟨⟨a.1, hsub a.2⟩, ⟨b.1, hsub b.2⟩, ha, hb, ⟨w'⟩⟩

/-- Under `IsMonotone M`, $\lambda \mapsto \mathbb{P}_\lambda(G(r, x))$ is non-decreasing. -/
theorem localCrossingProbReal_mono {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localCrossingProbReal M lam₁ r x ≤ localCrossingProbReal M lam₂ r x := by
  simp only [localCrossingProbReal_def, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine wdrcmMeasure_mono_intensity M hmono hlam (measurableSet_localCrossingEvent M r x)
    (fun ξ G ↦ ∃ (a b : ξ.pts) (w : G.Walk a b), a.1.1 ∈ Metric.ball x r ∧
      b.1.1 ∈ (Metric.ball x (2 * r))ᶜ ∧ ∀ z ∈ w.support, z.1.1 ∈ Metric.ball x (3 * r))
    (fun _ ↦ by simp only [localCrossingEvent_def, restrictedPathEvent_def, mem_ofPred_eq])
    fun ξ₁ ξ₂ hsub G₁ G₂ hadj ⟨a, b, w, ha, hb, hw⟩ ↦ ?_
  obtain ⟨w', hw'⟩ := walk_map_of_mono hadj w
  refine ⟨⟨a.1, hsub a.2⟩, ⟨b.1, hsub b.2⟩, w', ha, hb, fun z' hz' ↦ ?_⟩
  rcases hw' z' hz' with ⟨z, hz, hz_eq⟩
  rw [hz_eq]
  exact hw z hz

/-- Under `IsMonotone M`, $\lambda \mapsto \mathbb{P}_\lambda(L(r, c))$ is non-decreasing. -/
theorem longEdgeProbReal_mono {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) (r c : ℝ) :
    longEdgeProbReal M lam₁ r c ≤ longEdgeProbReal M lam₂ r c := by
  simp only [longEdgeProbReal_def, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine wdrcmMeasure_mono_intensity M hmono hlam (measurableSet_longEdgeEvent M r c)
    (fun ξ G ↦ ∃ a b : ξ.pts, G.Adj a b ∧ a.1.1 ∈ Metric.ball 0 r ∧ c * r < dist b.1.1 a.1.1)
    (fun _ ↦ by simp only [longEdgeEvent_def, mem_ofPred_eq])
    fun ξ₁ ξ₂ hsub G₁ G₂ hadj ⟨a, b, hab, ha, hd⟩ ↦
      ⟨⟨a.1, hsub a.2⟩, ⟨b.1, hsub b.2⟩, hadj a b hab, ha, hd⟩

/-- Under `IsMonotone M`, shifted long-edge probabilities are non-decreasing in $\lambda$. -/
theorem shiftedLongEdgeProbReal_mono {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) :
    shiftedLongEdgeProbReal M lam₁ v r c ≤ shiftedLongEdgeProbReal M lam₂ v r c := by
  rw [shiftedLongEdgeProbReal_eq, shiftedLongEdgeProbReal_eq]
  exact longEdgeProbReal_mono M hmono hlam r c

/-- Under `IsMonotone M`, $\lambda \mapsto \mathbb{P}_\lambda(F(r))$ is non-decreasing. -/
theorem badLongEdgeProbReal_mono {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    badLongEdgeProbReal M lam₁ r ≤ badLongEdgeProbReal M lam₂ r := by
  rw [badLongEdgeProbReal_eq_longEdgeProbReal, badLongEdgeProbReal_eq_longEdgeProbReal]
  exact longEdgeProbReal_mono M hmono hlam (20 * r) (1 / 20)

/-! ### 2. Critical annulus-crossing threshold equivalence -/

/-- A function $f : \mathbb{R} \to [0, 1]$ satisfies $\mathbb{P}_\lambda(C(r)) \to 0$ iff
$\neg (0 < \limsup_{r \to \infty} f(r))$. -/
theorem tendsto_zero_iff_not_pos_limsup_unit {f : ℝ → ℝ}
    (h0 : ∀ r, 0 ≤ f r) (h1 : ∀ r, f r ≤ 1) :
    Tendsto f atTop (nhds 0) ↔ ¬ 0 < limsup f atTop := by
  have hbu : atTop.IsBoundedUnder (· ≤ ·) f :=
    Filter.isBoundedUnder_of ⟨1, fun r ↦ h1 r⟩
  have hbl : atTop.IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0, fun r ↦ h0 r⟩
  constructor
  · intro ht
    rw [ht.limsup_eq]
    exact lt_irrefl 0
  · intro hnot
    have hle : limsup f atTop ≤ 0 := not_lt.mp hnot
    have hinf : 0 ≤ liminf f atTop :=
      le_liminf_of_le hbu.isCobounded_ge (Eventually.of_forall h0)
    exact tendsto_of_le_liminf_of_limsup_le hinf hle hbu hbl

/-- Under `IsMonotone M`, if $\mathbb{P}_{\lambda_2}(C(r)) \to 0$ and $\lambda_1 \le \lambda_2$,
then $\mathbb{P}_{\lambda_1}(C(r)) \to 0$. -/
theorem tendsto_annulusCrossingProbReal_mono {d : ℕ} (M : GeneralizedWDRCM d)
    (hmono : IsMonotone M) {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂)
    (h2 : Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam₂ r) atTop (nhds 0)) :
    Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam₁ r) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (annulusCrossingProbReal_nonneg M lam₁)
    (fun r ↦ annulusCrossingProbReal_mono M hmono hlam r)

/-- Under `IsMonotone M`, the supremum and infimum characterizations of $\widehat{\lambda}_c$
coincide:
$$\sup\{\lambda > 0 : \mathbb{P}_\lambda(C(r)) \to 0\} =
  \inf\{\lambda > 0 : \limsup_{r \to \infty} \mathbb{P}_\lambda(C(r)) > 0\}.$$ -/
theorem criticalAnnulusIntensity_eq_inf {d : ℕ} (M : GeneralizedWDRCM d) (hmono : IsMonotone M) :
    criticalAnnulusIntensity M = criticalAnnulusIntensityInf M := by
  rw [criticalAnnulusIntensity_def, criticalAnnulusIntensityInf_def]
  set S₁ : Set ℝ≥0∞ := {t | ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) = t ∧
    Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop (nhds 0)}
  set S₂ : Set ℝ≥0∞ := {t | ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) = t ∧
    0 < limsup (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop}
  refine le_antisymm ?_ ?_
  · refine sSup_le fun t₁ ⟨lam₁, _, ht₁, hten₁⟩ ↦ le_sInf fun t₂ ⟨lam₂, _, ht₂, hlim₂⟩ ↦ ?_
    rw [← ht₁, ← ht₂]
    by_contra hlt
    have hle : lam₂ ≤ lam₁ := ENNReal.coe_le_coe.mp (le_of_not_ge hlt)
    have hten₂ := tendsto_annulusCrossingProbReal_mono M hmono hle hten₁
    exact (tendsto_zero_iff_not_pos_limsup_unit
      (annulusCrossingProbReal_nonneg M lam₂)
      (annulusCrossingProbReal_le_one M lam₂)).mp hten₂ hlim₂
  · by_contra hlt
    obtain ⟨lam, hlo, hhi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hlt)
    have hlam_pos : 0 < lam := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hlo)
    by_cases hten : Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop (nhds 0)
    · exact hlo.not_ge (le_sSup ⟨lam, hlam_pos, rfl, hten⟩)
    · have hlim : 0 < limsup (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop :=
        not_not.mp <| (tendsto_zero_iff_not_pos_limsup_unit
          (annulusCrossingProbReal_nonneg M lam)
          (annulusCrossingProbReal_le_one M lam)).not.mp hten
      exact hhi.not_ge (sInf_le ⟨lam, hlam_pos, rfl, hlim⟩)

/-! ### 3. Monotonicity and mixing for ClassicalWDRCM -/

/-- Every `ClassicalWDRCM` satisfies `IsMonotone`. -/
theorem ClassicalWDRCM.isMonotone {d : ℕ} (C : ClassicalWDRCM d) :
    IsMonotone C.toGeneralizedWDRCM :=
  (isMonotone_iff _).mpr fun x y _ _ _ ↦ by
    rw [ClassicalWDRCM.toGeneralizedWDRCM_p, ClassicalWDRCM.toGeneralizedWDRCM_p]

/-- Auxiliary walk transfer lemma: if `G₁` and `G₂` have the same adjacency on pairs satisfying
a support predicate `P`, any walk supported inside `P` transfers with the same support. -/
private lemma walk_transfer_on {V : Type*} {G₁ G₂ : SimpleGraph V} {P : V → Prop}
    (hadj : ∀ u v : V, P u → P v → G₁.Adj u v → G₂.Adj u v)
    {a b : V} (w : G₁.Walk a b) (hw : ∀ z ∈ w.support, P z) :
    ∃ w' : G₂.Walk a b, w'.support = w.support := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons u v c h rest ih =>
    have hu : P u := hw u (SimpleGraph.Walk.start_mem_support _)
    have hv : P v := hw v (SimpleGraph.Walk.support_cons _ _ ▸
      List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    obtain ⟨w_rest, hw_rest⟩ := ih fun z hz ↦
      hw z (SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz)
    refine ⟨SimpleGraph.Walk.cons (hadj u v hu hv h) w_rest, ?_⟩
    simp only [SimpleGraph.Walk.support_cons, hw_rest]

/-- Under a `ClassicalWDRCM C`, the slice probability of `localCrossingEvent M r v` depends only
on the configuration window `ξ.window (ball v (3 * r) ×ˢ univ)`. -/
private lemma slice_localCrossing_eq_window {d : ℕ} (C : ClassicalWDRCM d) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (ξ : MarkedConfig d) :
    let Wv : Set (MarkedPoint d) := Metric.ball v (3 * r) ×ˢ univ
    edgeUniformMeasure (Prod.mk ξ ⁻¹' localCrossingEvent C.toGeneralizedWDRCM r v) =
      edgeUniformMeasure
        (Prod.mk (ξ.window Wv) ⁻¹' localCrossingEvent C.toGeneralizedWDRCM r v) := by
  let M := C.toGeneralizedWDRCM
  let E := localCrossingEvent M r v
  let Wv : Set (MarkedPoint d) := Metric.ball v (3 * r) ×ˢ univ
  let ξw := ξ.window Wv
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let Q : (η : MarkedConfig d) → SimpleGraph η.pts → Prop :=
    fun η G ↦ ∃ (a b : η.pts) (w : G.Walk a b),
      a.1.1 ∈ Metric.ball v r ∧ b.1.1 ∈ (Metric.ball v (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ Metric.ball v (3 * r)
  have hE_eq : ∀ ω : WDRCMSample d, ω ∈ E ↔ Q ω.1 (connectionGraph M ω) := fun _ ↦ by
    simp only [E, localCrossingEvent_def, restrictedPathEvent_def, mem_ofPred_eq, Q]
  obtain ⟨_, hprob⟩ :=
    edgeUniformMeasure_preimage_eq_infinitePi M (measurableSet_localCrossingEvent M r v) Q hE_eq ξ
  obtain ⟨hSWw_meas, hprob_w⟩ :=
    edgeUniformMeasure_preimage_eq_infinitePi M (measurableSet_localCrossingEvent M r v) Q hE_eq ξw
  change edgeUniformMeasure (Prod.mk ξ ⁻¹' localCrossingEvent M r v) =
    edgeUniformMeasure (Prod.mk ξw ⁻¹' localCrossingEvent M r v)
  rw [hprob, hprob_w]
  have hsub : ξw.pts ⊆ ξ.pts := by rw [PointConfig.pts_window]; exact inter_subset_left
  let incl : ξw.pts ↪ ξ.pts :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩,
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ξ.pts → MarkedPoint d) h)⟩
  let res : (Sym2 ξ.pts → ℝ) → (Sym2 ξw.pts → ℝ) := fun W e ↦ W (e.map incl)
  have hres_meas : Measurable res := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply _
  have hmap_res : (Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ μ₀)).map res =
      Measure.infinitePi (fun _ : Sym2 ξw.pts ↦ μ₀) :=
    Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective incl.injective)
  rw [← hmap_res, Measure.map_apply hres_meas hSWw_meas]
  congr 1
  ext W
  simp only [mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, w, ha, hb, hw⟩
    have ha_w : a.1 ∈ ξw.pts := by
      rw [PointConfig.pts_window]
      exact ⟨a.2, hw a (SimpleGraph.Walk.start_mem_support _), mem_univ _⟩
    have hb_w : b.1 ∈ ξw.pts := by
      rw [PointConfig.pts_window]
      exact ⟨b.2, hw b (SimpleGraph.Walk.end_mem_support _), mem_univ _⟩
    let liftW_walk : ∀ {p q : ξ.pts} (q_w : (pairGraph M ξ W).Walk p q)
        (hp : p.1 ∈ ξw.pts) (hq : q.1 ∈ ξw.pts),
        (∀ z ∈ q_w.support, z.1.1 ∈ Metric.ball v (3 * r)) →
        ∃ w' : (pairGraph M ξw (res W)).Walk ⟨p.1, hp⟩ ⟨q.1, hq⟩,
          ∀ z' ∈ w'.support, z'.1.1 ∈ Metric.ball v (3 * r) := by
      intro p q q_w
      induction q_w with
      | nil =>
        intro hp _ hsup
        refine ⟨SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact hsup _ (SimpleGraph.Walk.start_mem_support _)
      | @cons p m q hadj rest ih =>
        intro hp hq hsup
        have hm_w : m.1 ∈ ξw.pts := by
          rw [PointConfig.pts_window]
          exact ⟨m.2, hsup m (SimpleGraph.Walk.support_cons _ _ ▸
            List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)), mem_univ _⟩
        obtain ⟨w_rest, hw_rest⟩ := ih hm_w hq fun z hz ↦
          hsup z (SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz)
        have hadj' : (pairGraph M ξw (res W)).Adj ⟨p.1, hp⟩ ⟨m.1, hm_w⟩ := by
          rw [pairGraph_adj_iff] at hadj ⊢
          refine ⟨fun h ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : ξw.pts → MarkedPoint d) h)),
            ?_⟩
          have h2 := hadj.2
          dsimp only [M] at h2 ⊢
          rw [ClassicalWDRCM.toGeneralizedWDRCM_p] at h2 ⊢
          exact h2
        refine ⟨SimpleGraph.Walk.cons hadj' w_rest, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hsup _ (SimpleGraph.Walk.start_mem_support _)
        · exact hw_rest z hz
    obtain ⟨w', hw'⟩ := liftW_walk w ha_w hb_w hw
    exact ⟨⟨a.1, ha_w⟩, ⟨b.1, hb_w⟩, w', ha, hb, hw'⟩
  · rintro ⟨a, b, w', ha, hb, hw'⟩
    obtain ⟨w, hw⟩ := walk_map_of_mono (ξ₁ := ξw) (ξ₂ := ξ) (hsub := hsub)
      (G₁ := pairGraph M ξw (res W)) (G₂ := pairGraph M ξ W)
      (fun x y h ↦ by
        rw [pairGraph_adj_iff] at h ⊢
        refine ⟨fun he ↦ h.1 (Subtype.ext (congrArg (Subtype.val : ξ.pts → MarkedPoint d) he)), ?_⟩
        have h2 := h.2
        dsimp only [M] at h2 ⊢
        rw [ClassicalWDRCM.toGeneralizedWDRCM_p] at h2 ⊢
        exact h2) w'
    refine ⟨⟨a.1, hsub a.2⟩, ⟨b.1, hsub b.2⟩, w, ha, hb, fun z hz ↦ ?_⟩
    rcases hw z hz with ⟨z₀, hz₀, hz_eq⟩
    rw [hz_eq]
    exact hw' z₀ hz₀

/-- On any fixed configuration `ξ`, the conditional crossing events `G(r, 0)` and `G(r, x)`
are independent under `edgeUniformMeasure` whenever `‖x‖ > 6 * r`. -/
private lemma slice_localCrossing_inter_eq_mul {d : ℕ} (C : ClassicalWDRCM d) (r : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 6 * r < ‖x‖) (ξ : MarkedConfig d) :
    let M := C.toGeneralizedWDRCM
    edgeUniformMeasure (Prod.mk ξ ⁻¹'
      (localCrossingOriginEvent M r ∩ localCrossingEvent M r x)) =
      edgeUniformMeasure (Prod.mk ξ ⁻¹' localCrossingOriginEvent M r) *
        edgeUniformMeasure (Prod.mk ξ ⁻¹' localCrossingEvent M r x) := by
  dsimp only
  let M := C.toGeneralizedWDRCM
  let E₁ := localCrossingOriginEvent M r
  let E₂ := localCrossingEvent M r x
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 * r)
  let B₂ := Metric.ball x (3 * r)
  have hB_disj : Disjoint B₁ B₂ := by
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy₁
    rw [Metric.mem_ball] at hy₂
    have htri : ‖x‖ ≤ ‖y‖ + dist y x := by
      calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
        _ = dist 0 x := dist_comm x 0
        _ ≤ dist 0 y + dist y x := dist_triangle 0 y x
        _ = dist y 0 + dist y x := by rw [dist_comm 0 y]
        _ = ‖y‖ + dist y x := by rw [dist_zero_right]
    linarith
  let Q₁ : (η : MarkedConfig d) → SimpleGraph η.pts → Prop :=
    fun η G ↦ ∃ (a b : η.pts) (w : G.Walk a b),
      a.1.1 ∈ Metric.ball 0 r ∧ b.1.1 ∈ (Metric.ball 0 (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ B₁
  let Q₂ : (η : MarkedConfig d) → SimpleGraph η.pts → Prop :=
    fun η G ↦ ∃ (a b : η.pts) (w : G.Walk a b),
      a.1.1 ∈ Metric.ball x r ∧ b.1.1 ∈ (Metric.ball x (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ B₂
  let Q₁₂ : (η : MarkedConfig d) → SimpleGraph η.pts → Prop := fun η G ↦ Q₁ η G ∧ Q₂ η G
  have hE₁_eq : ∀ ω, ω ∈ E₁ ↔ Q₁ ω.1 (connectionGraph M ω) := fun _ ↦ by
    simp only [E₁, localCrossingOriginEvent_def, localCrossingEvent_def, restrictedPathEvent_def,
      mem_ofPred_eq, Q₁, B₁]
  have hE₂_eq : ∀ ω, ω ∈ E₂ ↔ Q₂ ω.1 (connectionGraph M ω) := fun _ ↦ by
    simp only [E₂, localCrossingEvent_def, restrictedPathEvent_def, mem_ofPred_eq, Q₂, B₂]
  have hE₁₂_eq : ∀ ω, ω ∈ E₁ ∩ E₂ ↔ Q₁₂ ω.1 (connectionGraph M ω) := fun ω ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(hE₁_eq ω).mp h1, (hE₂_eq ω).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hE₁_eq ω).mpr h1, (hE₂_eq ω).mpr h2⟩⟩
  let S₁ : Set (Sym2 ξ.pts → ℝ) := {W | Q₁ ξ (pairGraph M ξ W)}
  let S₂ : Set (Sym2 ξ.pts → ℝ) := {W | Q₂ ξ (pairGraph M ξ W)}
  obtain ⟨hmS₁, hprob₁⟩ :=
    edgeUniformMeasure_preimage_eq_infinitePi M (measurableSet_localCrossingOriginEvent M r)
      Q₁ hE₁_eq ξ
  obtain ⟨hmS₂, hprob₂⟩ :=
    edgeUniformMeasure_preimage_eq_infinitePi M (measurableSet_localCrossingEvent M r x)
      Q₂ hE₂_eq ξ
  obtain ⟨_, hprob₁₂⟩ :=
    edgeUniformMeasure_preimage_eq_infinitePi M
      ((measurableSet_localCrossingOriginEvent M r).inter (measurableSet_localCrossingEvent M r x))
      Q₁₂ hE₁₂_eq ξ
  change edgeUniformMeasure (Prod.mk ξ ⁻¹' (E₁ ∩ E₂)) =
    edgeUniformMeasure (Prod.mk ξ ⁻¹' E₁) * edgeUniformMeasure (Prod.mk ξ ⁻¹' E₂)
  rw [hprob₁₂, hprob₁, hprob₂]
  rw [show {W : Sym2 ξ.pts → ℝ | Q₁₂ ξ (pairGraph M ξ W)} = S₁ ∩ S₂ by
    ext W; simp only [Q₁₂, S₁, S₂, mem_inter_iff, mem_ofPred_eq]]
  change Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ μ₀) (S₁ ∩ S₂) =
    Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ μ₀) S₁ *
      Measure.infinitePi (fun _ : Sym2 ξ.pts ↦ μ₀) S₂
  classical
  let ι := Sym2 ξ.pts
  let K₁ : Set ι := {e | ∀ z ∈ e, z.1.1 ∈ B₁}
  let K₂ : Set ι := {e | ∀ z ∈ e, z.1.1 ∈ B₂}
  have hK_disj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨z, hz⟩ : ∃ z : ξ.pts, z ∈ e :=
      Quot.inductionOn e fun (u, _) ↦ ⟨u, Sym2.mem_mk_left u _⟩
    exact hB_disj.le_bot ⟨h1 z hz, h2 z hz⟩
  have hagree₁ : ∀ W W' : ι → ℝ, (∀ e ∈ K₁, W e = W' e) → (W ∈ S₁ ↔ W' ∈ S₁) := by
    intro W W' hW
    suffices h : ∀ V V' : ι → ℝ, (∀ e ∈ K₁, V e = V' e) → V ∈ S₁ → V' ∈ S₁ from
      ⟨h W W' hW, h W' W fun e he ↦ (hW e he).symm⟩
    rintro V V' hV ⟨a, b, w, ha, hb, hw⟩
    obtain ⟨w', hw'⟩ := walk_transfer_on (G₁ := pairGraph M ξ V) (G₂ := pairGraph M ξ V')
      (P := fun z : ξ.pts ↦ z.1.1 ∈ B₁)
      (fun u v hu hv hadj ↦ by
        rw [pairGraph_adj_iff] at hadj ⊢
        have hmem : s(u, v) ∈ K₁ := fun z hz ↦ by
          rw [Sym2.mem_iff] at hz
          exact hz.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)
        exact ⟨hadj.1, hV s(u, v) hmem ▸ hadj.2⟩)
      w hw
    exact ⟨a, b, w', ha, hb, fun z hz ↦ hw z (hw' ▸ hz)⟩
  have hagree₂ : ∀ W W' : ι → ℝ, (∀ e ∈ K₂, W e = W' e) → (W ∈ S₂ ↔ W' ∈ S₂) := by
    intro W W' hW
    suffices h : ∀ V V' : ι → ℝ, (∀ e ∈ K₂, V e = V' e) → V ∈ S₂ → V' ∈ S₂ from
      ⟨h W W' hW, h W' W fun e he ↦ (hW e he).symm⟩
    rintro V V' hV ⟨a, b, w, ha, hb, hw⟩
    obtain ⟨w', hw'⟩ := walk_transfer_on (G₁ := pairGraph M ξ V) (G₂ := pairGraph M ξ V')
      (P := fun z : ξ.pts ↦ z.1.1 ∈ B₂)
      (fun u v hu hv hadj ↦ by
        rw [pairGraph_adj_iff] at hadj ⊢
        have hmem : s(u, v) ∈ K₂ := fun z hz ↦ by
          rw [Sym2.mem_iff] at hz
          exact hz.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)
        exact ⟨hadj.1, hV s(u, v) hmem ▸ hadj.2⟩)
      w hw
    exact ⟨a, b, w', ha, hb, fun z hz ↦ hw z (hw' ▸ hz)⟩
  let κ : Bool → Type := fun b ↦ {e : ι // cond b (e ∈ K₁) (e ∉ K₁)}
  let e_idx : ((b : Bool) × κ b) ≃ ι :=
    { toFun := fun p ↦ p.2.1
      invFun := fun e ↦ if h : e ∈ K₁ then ⟨true, ⟨e, h⟩⟩ else ⟨false, ⟨e, h⟩⟩
      left_inv := fun ⟨b, ⟨e, he⟩⟩ ↦ by
        dsimp only
        cases b
        · simp only [Bool.cond_false] at he
          simp [he]
        · simp only [Bool.cond_true] at he
          simp [he]
      right_inv := fun e ↦ by
        dsimp only
        by_cases h : e ∈ K₁
        · have hinv : (if h' : e ∈ K₁ then (⟨true, ⟨e, h'⟩⟩ : (b : Bool) × κ b) else
              ⟨false, ⟨e, h'⟩⟩) = ⟨true, ⟨e, h⟩⟩ := by simp [h]
          rw [hinv]
        · have hinv : (if h' : e ∈ K₁ then (⟨true, ⟨e, h'⟩⟩ : (b : Bool) × κ b) else
              ⟨false, ⟨e, h'⟩⟩) = ⟨false, ⟨e, h⟩⟩ := by simp [h]
          rw [hinv] }
  let ν : (b : Bool) → Measure (κ b → ℝ) := fun _ ↦ Measure.infinitePi (fun _ ↦ μ₀)
  let Φ : ((b : Bool) → κ b → ℝ) → (ι → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx) ∘
      (MeasurableEquiv.piCurry (fun _ : Bool ↦ fun _ ↦ ℝ)).symm
  have hΦ_meas : Measurable Φ := by fun_prop
  have hΦ_map : (Measure.infinitePi ν).map Φ = Measure.infinitePi (fun _ : ι ↦ μ₀) := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.infinitePi_map_piCurry_symm (fun b (_ : κ b) ↦ μ₀),
      Measure.infinitePi_map_piCongrLeft (fun _ : ι ↦ μ₀) e_idx]
  have hΦ_true : ∀ (g : (b : Bool) → κ b → ℝ) (e : ι) (he : e ∈ K₁),
      Φ g e = g true ⟨e, he⟩ := fun g e he ↦ by
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx)
      ((MeasurableEquiv.piCurry (fun _ : Bool ↦ fun _ ↦ ℝ)).symm g)
      (e_idx ⟨true, ⟨e, he⟩⟩) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hΦ_false : ∀ (g : (b : Bool) → κ b → ℝ) (e : ι) (he : e ∉ K₁),
      Φ g e = g false ⟨e, he⟩ := fun g e he ↦ by
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx)
      ((MeasurableEquiv.piCurry (fun _ : Bool ↦ fun _ ↦ ℝ)).symm g)
      (e_idx ⟨false, ⟨e, he⟩⟩) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  let lift₁ : (κ true → ℝ) → (ι → ℝ) := fun u e ↦ if h : e ∈ K₁ then u ⟨e, h⟩ else 0
  let lift₂ : (κ false → ℝ) → (ι → ℝ) := fun v e ↦ if h : e ∉ K₁ then v ⟨e, h⟩ else 0
  have hlift₁_meas : Measurable lift₁ := measurable_pi_iff.mpr fun e ↦ by
    dsimp only [lift₁]
    split_ifs <;> fun_prop
  have hlift₂_meas : Measurable lift₂ := measurable_pi_iff.mpr fun e ↦ by
    dsimp only [lift₂]
    split_ifs <;> fun_prop
  let S₁' : Set (κ true → ℝ) := lift₁ ⁻¹' S₁
  let S₂' : Set (κ false → ℝ) := lift₂ ⁻¹' S₂
  have hmS₁' : MeasurableSet S₁' := hlift₁_meas hmS₁
  have hmS₂' : MeasurableSet S₂' := hlift₂_meas hmS₂
  have hpre_S₁ : Φ ⁻¹' S₁ = (fun g : (b : Bool) → κ b → ℝ ↦ g true) ⁻¹' S₁' := by
    ext g
    simp only [mem_preimage, S₁']
    refine hagree₁ (Φ g) (lift₁ (g true)) fun e he ↦ ?_
    rw [hΦ_true g e he]
    simp [lift₁, he]
  have hpre_S₂ : Φ ⁻¹' S₂ = (fun g : (b : Bool) → κ b → ℝ ↦ g false) ⁻¹' S₂' := by
    ext g
    simp only [mem_preimage, S₂']
    refine hagree₂ (Φ g) (lift₂ (g false)) fun e he ↦ ?_
    have he_not : e ∉ K₁ := fun h1 ↦ hK_disj.le_bot ⟨h1, he⟩
    rw [hΦ_false g e he_not]
    simp [lift₂, he_not]
  have hind : IndepFun (fun g : (b : Bool) → κ b → ℝ ↦ g true)
      (fun g : (b : Bool) → κ b → ℝ ↦ g false) (Measure.infinitePi ν) :=
    (iIndepFun_infinitePi (P := ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).indepFun
      (by decide : true ≠ false)
  have hind_mul := hind.measure_inter_preimage_eq_mul S₁' S₂' hmS₁' hmS₂'
  rw [← hΦ_map, Measure.map_apply hΦ_meas (hmS₁.inter hmS₂),
    Measure.map_apply hΦ_meas hmS₁, Measure.map_apply hΦ_meas hmS₂, preimage_inter,
    hpre_S₁, hpre_S₂]
  exact hind_mul

/-- Every `ClassicalWDRCM` satisfies `IsMixing` for every index $\zeta > 0$ (in fact, disjoint
$3r$-balls give exact zero covariance). -/
theorem ClassicalWDRCM.isMixing {d : ℕ} (C : ClassicalWDRCM d) {zeta : ℝ} (hzeta : 0 < zeta) :
    IsMixing C.toGeneralizedWDRCM zeta := by
  rw [isMixing_iff]
  refine ⟨hzeta, 1, zero_lt_one, fun lam _ r _hr x hx ↦ ?_⟩
  let M := C.toGeneralizedWDRCM
  let E₁ := localCrossingOriginEvent M r
  let E₂ := localCrossingEvent M r x
  have hE₁ : MeasurableSet E₁ := measurableSet_localCrossingOriginEvent M r
  have hE₂ : MeasurableSet E₂ := measurableSet_localCrossingEvent M r x
  have hcov : cov[E₁.indicator (1 : WDRCMSample d → ℝ),
      E₂.indicator (1 : WDRCMSample d → ℝ); wdrcmMeasure d lam] = 0 := by
    rw [covariance_indicator_one_eq _ hE₁ hE₂]
    have hprob_eq : wdrcmMeasure d lam (E₁ ∩ E₂) =
        wdrcmMeasure d lam E₁ * wdrcmMeasure d lam E₂ := by
      let W₁ : Set (MarkedPoint d) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 * r) ×ˢ univ
      let W₂ : Set (MarkedPoint d) := Metric.ball x (3 * r) ×ˢ univ
      have hW₁ : MeasurableSet W₁ := measurableSet_ball.prod MeasurableSet.univ
      have hW₂ : MeasurableSet W₂ := measurableSet_ball.prod MeasurableSet.univ
      have hW_disj : Disjoint W₁ W₂ := by
        refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
        have h1 : ‖p.1‖ < 3 * r := by simpa [W₁, Metric.mem_ball, dist_zero_right] using hp₁.1
        have h2 : dist p.1 x < 3 * r := by simpa [W₂, Metric.mem_ball] using hp₂.1
        have htri : ‖x‖ ≤ ‖p.1‖ + dist p.1 x := by
          calc ‖x‖ = dist 0 x := by rw [dist_comm, dist_zero_right]
            _ ≤ dist 0 p.1 + dist p.1 x := dist_triangle 0 p.1 x
            _ = dist p.1 0 + dist p.1 x := by rw [dist_comm 0 p.1]
            _ = ‖p.1‖ + dist p.1 x := by rw [dist_zero_right]
        linarith
      let Pξ := poissonConfigMeasure lam (markedLebesgueMeasure d)
      let F₁ : MarkedConfig d → ℝ≥0∞ := fun ξ ↦ edgeUniformMeasure (Prod.mk ξ ⁻¹' E₁)
      let F₂ : MarkedConfig d → ℝ≥0∞ := fun ξ ↦ edgeUniformMeasure (Prod.mk ξ ⁻¹' E₂)
      have hF₁_meas : Measurable F₁ := by
        have heq : F₁ = fun ξ ↦ ∫⁻ U : EdgeUniforms, E₁.indicator (1 : WDRCMSample d → ℝ≥0∞)
            (ξ, U) ∂edgeUniformMeasure := by
          ext ξ
          have hm_slice : MeasurableSet (Prod.mk ξ ⁻¹' E₁) :=
            (measurable_const.prodMk measurable_id) hE₁
          dsimp only [F₁]
          rw [← lintegral_indicator_one hm_slice]
          rfl
        rw [heq]
        exact (measurable_one.indicator hE₁).lintegral_prod_right'
      have hF₂_meas : Measurable F₂ := by
        have heq : F₂ = fun ξ ↦ ∫⁻ U : EdgeUniforms, E₂.indicator (1 : WDRCMSample d → ℝ≥0∞)
            (ξ, U) ∂edgeUniformMeasure := by
          ext ξ
          have hm_slice : MeasurableSet (Prod.mk ξ ⁻¹' E₂) :=
            (measurable_const.prodMk measurable_id) hE₂
          dsimp only [F₂]
          rw [← lintegral_indicator_one hm_slice]
          rfl
        rw [heq]
        exact (measurable_one.indicator hE₂).lintegral_prod_right'
      have hwin_indep :
          IndepFun (fun ξ : MarkedConfig d ↦ ξ.window W₁)
            (fun ξ : MarkedConfig d ↦ ξ.window W₂) Pξ := by
        have hprm :=
          isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (markedLebesgueMeasure d)
        have hind := (hprm.indepFun_restrict hW₁ hW₂ hW_disj).comp
          PointConfig.measurable_ofMeasure PointConfig.measurable_ofMeasure
        have hw {V : Set (MarkedPoint d)} (hV : MeasurableSet V) :
            PointConfig.ofMeasure ∘ (fun ξ : MarkedConfig d ↦ ξ.toMeasure.restrict V) =
              PointConfig.window V := funext fun ξ ↦ by
          rw [Function.comp_apply, ← ξ.toMeasure_window hV, PointConfig.ofMeasure_toMeasure]
        rwa [hw hW₁, hw hW₂] at hind
      have hF_indep : IndepFun (fun ξ ↦ F₁ (ξ.window W₁)) (fun ξ ↦ F₂ (ξ.window W₂)) Pξ :=
        hwin_indep.comp hF₁_meas hF₂_meas
      have hw₁_meas : Measurable (PointConfig.window W₁ : MarkedConfig d → MarkedConfig d) :=
        measurable_window_of_measurableSet hW₁
      have hw₂_meas : Measurable (PointConfig.window W₂ : MarkedConfig d → MarkedConfig d) :=
        measurable_window_of_measurableSet hW₂
      have hF₁_win : ∀ ξ : MarkedConfig d, F₁ ξ = F₁ (ξ.window W₁) := fun ξ ↦ by
        dsimp only [F₁, E₁]
        rw [localCrossingOriginEvent_def]
        exact slice_localCrossing_eq_window C r 0 ξ
      have hF₂_win : ∀ ξ : MarkedConfig d, F₂ ξ = F₂ (ξ.window W₂) := fun ξ ↦ by
        dsimp only [F₂, E₂]
        exact slice_localCrossing_eq_window C r x ξ
      rw [wdrcmMeasure_def, Measure.prod_apply (hE₁.inter hE₂), Measure.prod_apply hE₁,
        Measure.prod_apply hE₂]
      calc ∫⁻ ξ, edgeUniformMeasure (Prod.mk ξ ⁻¹' (E₁ ∩ E₂)) ∂Pξ
          = ∫⁻ ξ, F₁ ξ * F₂ ξ ∂Pξ := lintegral_congr fun ξ ↦
              slice_localCrossing_inter_eq_mul C r hx ξ
        _ = ∫⁻ ξ, F₁ (ξ.window W₁) * F₂ (ξ.window W₂) ∂Pξ := lintegral_congr fun ξ ↦ by
              rw [hF₁_win ξ, hF₂_win ξ]
        _ = (∫⁻ ξ, F₁ (ξ.window W₁) ∂Pξ) * (∫⁻ ξ, F₂ (ξ.window W₂) ∂Pξ) :=
              lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
                (hF₁_meas.comp hw₁_meas) (hF₂_meas.comp hw₂_meas) hF_indep
        _ = (∫⁻ ξ, F₁ ξ ∂Pξ) * (∫⁻ ξ, F₂ ξ ∂Pξ) := by
              congr 1 <;> refine lintegral_congr fun ξ ↦ ?_
              · exact (hF₁_win ξ).symm
              · exact (hF₂_win ξ).symm
    simp only [Measure.real, hprob_eq, ENNReal.toReal_mul, sub_self]
  rw [hcov, abs_zero]
  positivity

end Papers.arxiv_2311_04023
