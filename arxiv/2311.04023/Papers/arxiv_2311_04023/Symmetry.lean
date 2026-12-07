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

public import Papers.arxiv_2311_04023.Events

import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Spatial Translation Invariance, Covariance Symmetry, and Void-Ball Bound

Formalizes translation invariance of the marked Poisson vertex process, `wdrcmMeasure` invariance
under translation-covariant graph predicates, translation invariance of $G(r, x)$, $L(r, c)$, and
$\mathrm{Cov}(\mathbf{1}_{G(r, x)}, \mathbf{1}_{G(r, y)})$, and the void-ball annulus bound from
Sections 2–3 of Emmanuel Jacob, *Only long edges can erase the subcritical annulus-crossing phase
of weight-dependent random connection models* (`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.measurePreserving_shiftMarkedPoint`,
  `Papers.arxiv_2311_04023.measurePreserving_shiftMarkedConfig`: translation invariance of the
  marked reference measure and Poisson vertex configuration law.
- `Papers.arxiv_2311_04023.pairGraph`, `Papers.arxiv_2311_04023.shiftVertexEmb`,
  `Papers.arxiv_2311_04023.wdrcmMeasure_graph_shift_invariant`: translation invariance of
  $\mathbb{P}_\lambda$ on graph-covariant measurable events.
- `Papers.arxiv_2311_04023.localCrossingProbReal_eq_origin`,
  `Papers.arxiv_2311_04023.shiftedLongEdgeProbReal_eq`,
  `Papers.arxiv_2311_04023.covariance_indicator_one_eq`,
  `Papers.arxiv_2311_04023.covariance_localCrossing_eq`: spatial translation identities.
- `Papers.arxiv_2311_04023.annulusCrossingProbReal_le_one_sub_exp`: void-ball crossing bound
  $\mathbb{P}_\lambda(C(r)) \le 1 - \exp(-\lambda \mathrm{vol}(B(0, r)))$.

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Sections 2–3, `arXiv:2311.04023v3`):
  - Spatial homogeneity of $G(r, x)$ and $L(r, c)$: `localCrossingProbReal_eq_origin`,
    `shiftedLongEdgeProbReal_eq`, `covariance_localCrossing_eq`.
  - Void-ball bound $\mathbb{P}_\lambda(C(r)) \le 1 - \exp(-\lambda |B(0, r)|)$:
    `annulusCrossingProbReal_le_one_sub_exp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Spatial translation invariance of the marked Poisson law -/

/-- Borel measurability of `shiftMarkedPoint v`. -/
theorem measurable_shiftMarkedPoint {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (shiftMarkedPoint v) := by
  have heq : shiftMarkedPoint v = fun x : MarkedPoint d ↦ (x.1 + v, x.2) :=
    funext (shiftMarkedPoint_def v)
  rw [heq]
  exact (measurable_add_const v).prodMap measurable_id

/-- Spatial translation `shiftMarkedPoint v` preserves `markedLebesgueMeasure d`. -/
theorem measurePreserving_shiftMarkedPoint {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (shiftMarkedPoint v) (markedLebesgueMeasure d) (markedLebesgueMeasure d) := by
  have h1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v) volume volume :=
    measurePreserving_add_right volume v
  have hmp : MeasurePreserving (Prod.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v) id)
      (markedLebesgueMeasure d) (markedLebesgueMeasure d) := by
    rw [markedLebesgueMeasure_def]
    exact h1.prod (MeasurePreserving.id _)
  have heq : shiftMarkedPoint v = Prod.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v) id :=
    funext (shiftMarkedPoint_def v)
  rwa [heq]

/-- Pushing `ξ.toMeasure` forward along `shiftMarkedPoint v` equals
`(shiftMarkedConfig v ξ).toMeasure`. -/
private lemma toMeasure_shiftMarkedConfig {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ξ : MarkedConfig d) :
    (shiftMarkedConfig v ξ).toMeasure = ξ.toMeasure.map (shiftMarkedPoint v) := by
  have hinj : Injective (shiftMarkedPoint v) := shiftMarkedPoint_injective v
  have hmeas : Measurable (shiftMarkedPoint v) := measurable_shiftMarkedPoint v
  ext A hA
  rw [(shiftMarkedConfig v ξ).toMeasure_apply hA, Measure.map_apply hmeas hA,
    ξ.toMeasure_apply (hmeas hA), pts_shiftMarkedConfig, ← image_inter_preimage,
    hinj.injOn.encard_image]

/-- Borel measurability of `shiftMarkedConfig v`. -/
theorem measurable_shiftMarkedConfig {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (shiftMarkedConfig v) := by
  have heq : shiftMarkedConfig v =
      PointConfig.ofMeasure ∘ (fun ξ : MarkedConfig d ↦ ξ.toMeasure.map (shiftMarkedPoint v)) := by
    ext ξ
    rw [Function.comp_apply, ← toMeasure_shiftMarkedConfig v ξ, PointConfig.ofMeasure_toMeasure]
  rw [heq]
  exact PointConfig.measurable_ofMeasure.comp
    ((Measure.measurable_map _ (measurable_shiftMarkedPoint v)).comp
      PointConfig.measurable_toMeasure)

/-- Spatial translation `shiftMarkedConfig v` preserves
`poissonConfigMeasure lam (markedLebesgueMeasure d)`. -/
theorem measurePreserving_shiftMarkedConfig {d : ℕ} (lam : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (shiftMarkedConfig v)
      (poissonConfigMeasure lam (markedLebesgueMeasure d))
      (poissonConfigMeasure lam (markedLebesgueMeasure d)) := by
  refine ⟨measurable_shiftMarkedConfig v, ?_⟩
  let P := poissonConfigMeasure lam (markedLebesgueMeasure d)
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (markedLebesgueMeasure d)
  have hmap_pt := (measurePreserving_shiftMarkedPoint v).map_eq
  have hprm_shift : IsPoissonRandomMeasure P
      (fun ξ : MarkedConfig d ↦ (shiftMarkedConfig v ξ).toMeasure)
      (lam • markedLebesgueMeasure d) := by
    have h1 := hprm.map (measurable_shiftMarkedPoint v)
    have hmap_smul :
        Measure.map (shiftMarkedPoint v) (lam • markedLebesgueMeasure d) =
          lam • markedLebesgueMeasure d := by
      rw [Measure.map_smul, hmap_pt]
      exact (measurable_shiftMarkedPoint v).aemeasurable
    rw [hmap_smul] at h1
    simpa only [toMeasure_shiftMarkedConfig v] using h1
  have hmeq : P.map (PointConfig.toMeasure ∘ shiftMarkedConfig v) =
      P.map PointConfig.toMeasure := hprm_shift.map_eq hprm
  have hof := congrArg
    (fun M : Measure (Measure (MarkedPoint d)) ↦ M.map PointConfig.ofMeasure) hmeq
  rw [Measure.map_map PointConfig.measurable_ofMeasure
        (PointConfig.measurable_toMeasure.comp (measurable_shiftMarkedConfig v)),
      Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure] at hof
  have hid1 : PointConfig.ofMeasure ∘ PointConfig.toMeasure ∘ shiftMarkedConfig v =
      shiftMarkedConfig v := by
    funext ξ; exact PointConfig.ofMeasure_toMeasure _
  have hid2 : (PointConfig.ofMeasure ∘ PointConfig.toMeasure : MarkedConfig d → MarkedConfig d) =
      id := by
    funext ξ; exact PointConfig.ofMeasure_toMeasure ξ
  rw [hid1, hid2, Measure.map_id] at hof
  exact hof

/-! ### 2. Graph translation invariance of `wdrcmMeasure` -/

/-- Connection graph on `ξ.pts` induced directly by pair-indexed uniforms `W : Sym2 ξ.pts → ℝ`. -/
def pairGraph {d : ℕ} (M : GeneralizedWDRCM d)
    (ξ : MarkedConfig d) (W : Sym2 ξ.pts → ℝ) : SimpleGraph ξ.pts where
  Adj x y := x ≠ y ∧ W s(x, y) < M.p x.1 y.1 (ξ.eraseSet {x.1, y.1})
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    rw [Sym2.eq_swap, show ({y.1, x.1} : Set (MarkedPoint d)) = {x.1, y.1} from pair_comm y.1 x.1,
      M.p_symm y.1 x.1]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `pairGraph`. -/
@[simp]
theorem pairGraph_adj_iff {d : ℕ} (M : GeneralizedWDRCM d) (ξ : MarkedConfig d)
    (W : Sym2 ξ.pts → ℝ) (x y : ξ.pts) :
    (pairGraph M ξ W).Adj x y ↔
      x ≠ y ∧ W s(x, y) < M.p x.1 y.1 (ξ.eraseSet {x.1, y.1}) := Iff.rfl

/-- Canonical vertex embedding `ξ.pts ↪ (shiftMarkedConfig v ξ).pts` induced by spatial shift. -/
def shiftVertexEmb {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ξ : MarkedConfig d) :
    ξ.pts ↪ (shiftMarkedConfig v ξ).pts where
  toFun x := ⟨shiftMarkedPoint v x.1, by rw [pts_shiftMarkedConfig]; exact ⟨x.1, x.2, rfl⟩⟩
  inj' a b h := Subtype.ext (shiftMarkedPoint_injective v (congrArg Subtype.val h))

/-- Deleting two shifted points commutes with spatial translation of configurations. -/
private lemma eraseSet_pair_shiftMarkedConfig {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ξ : MarkedConfig d) (a b : MarkedPoint d) :
    (shiftMarkedConfig v ξ).eraseSet {shiftMarkedPoint v a, shiftMarkedPoint v b} =
      shiftMarkedConfig v (ξ.eraseSet {a, b}) := by
  ext q
  simp only [PointConfig.pts_eraseSet, pts_shiftMarkedConfig, Set.mem_sdiff, mem_image,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hne⟩
    refine ⟨c, ⟨hc, ?_⟩, rfl⟩
    rintro (rfl | rfl)
    · exact hne (Or.inl rfl)
    · exact hne (Or.inr rfl)
  · rintro ⟨c, ⟨hc, hne⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro (h1 | h2)
    · exact hne (Or.inl (shiftMarkedPoint_injective v h1))
    · exact hne (Or.inr (shiftMarkedPoint_injective v h2))

/-- Translation invariance of `wdrcmMeasure d lam` for any measurable events determined by
translation-covariant graph predicates `Q₁`, `Q₂`. -/
theorem wdrcmMeasure_graph_shift_invariant {d : ℕ} (lam : ℝ≥0)
    (M : GeneralizedWDRCM d) (v : EuclideanSpace ℝ (Fin d))
    {E₁ E₂ : Set (WDRCMSample d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (Q₁ : (ξ : MarkedConfig d) → SimpleGraph ξ.pts → Prop)
    (Q₂ : (ξ : MarkedConfig d) → SimpleGraph ξ.pts → Prop)
    (hE₁_eq : ∀ ω : WDRCMSample d, ω ∈ E₁ ↔ Q₁ ω.1 (connectionGraph M ω))
    (hE₂_eq : ∀ ω : WDRCMSample d, ω ∈ E₂ ↔ Q₂ ω.1 (connectionGraph M ω))
    (hQ_shift : ∀ (ξ : MarkedConfig d) (G : SimpleGraph ξ.pts),
      Q₁ ξ G ↔ Q₂ (shiftMarkedConfig v ξ) (G.map (shiftVertexEmb v ξ))) :
    wdrcmMeasure d lam E₁ = wdrcmMeasure d lam E₂ := by
  classical
  let Pξ := poissonConfigMeasure lam (markedLebesgueMeasure d)
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  rw [wdrcmMeasure_def, Measure.prod_apply hE₁, Measure.prod_apply hE₂]
  have hslice_eq : ∀ ξ : MarkedConfig d,
      edgeUniformMeasure (Prod.mk ξ ⁻¹' E₁) =
        edgeUniformMeasure (Prod.mk (shiftMarkedConfig v ξ) ⁻¹' E₂) := by
    intro ξ
    let f₁ : ξ.pts → ℕ × ℕ := fun a ↦ indexOfPt ξ a.1
    let f₂ : ξ.pts → ℕ × ℕ := fun a ↦
      indexOfPt (shiftMarkedConfig v ξ) (shiftMarkedPoint v a.1)
    have hf₁_inj : Injective f₁ := fun a b h ↦ Subtype.ext (injOn_indexOfPt ξ a.2 b.2 h)
    have hf₂_inj : Injective f₂ := fun a b h ↦ by
      have ha' : shiftMarkedPoint v a.1 ∈ (shiftMarkedConfig v ξ).pts := by
        rw [pts_shiftMarkedConfig]; exact ⟨a.1, a.2, rfl⟩
      have hb' : shiftMarkedPoint v b.1 ∈ (shiftMarkedConfig v ξ).pts := by
        rw [pts_shiftMarkedConfig]; exact ⟨b.1, b.2, rfl⟩
      exact Subtype.ext (shiftMarkedPoint_injective v
        (injOn_indexOfPt (shiftMarkedConfig v ξ) ha' hb' h))
    let φ₁ : EdgeUniforms → Sym2 ξ.pts → ℝ := fun U e ↦ U (e.map f₁)
    let φ₂ : EdgeUniforms → Sym2 ξ.pts → ℝ := fun U e ↦ U (e.map f₂)
    have hφ₁_meas : Measurable φ₁ := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (e.map f₁)
    have hφ₂_meas : Measurable φ₂ := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (e.map f₂)
    let liftW : (Sym2 ξ.pts → ℝ) → EdgeUniforms := fun W e ↦
      if h : ∃ a b : ξ.pts, e = s(f₁ a, f₁ b) then W s(h.choose, h.choose_spec.choose) else 0
    have hliftW_meas : Measurable liftW := by
      refine measurable_pi_iff.mpr fun e ↦ ?_
      dsimp only [liftW]
      split_ifs with h
      · exact measurable_pi_apply _
      · exact measurable_const
    let S_W : Set (Sym2 ξ.pts → ℝ) := liftW ⁻¹' (Prod.mk ξ ⁻¹' E₁)
    have hSW_meas : MeasurableSet S_W := hliftW_meas (measurable_const.prodMk measurable_id hE₁)
    have hSW_iff : ∀ W : Sym2 ξ.pts → ℝ, W ∈ S_W ↔ Q₁ ξ (pairGraph M ξ W) := by
      intro W
      simp only [S_W, mem_preimage]
      rw [hE₁_eq]
      have hg_eq : connectionGraph M (ξ, liftW W) = pairGraph M ξ W := by
        ext a b
        rw [connectionGraph_adj_iff, pairGraph_adj_iff]
        refine and_congr_right fun _ ↦ ?_
        dsimp only [liftW]
        have hex : ∃ a' b' : ξ.pts,
            s(indexOfPt ξ a.1, indexOfPt ξ b.1) = s(f₁ a', f₁ b') := ⟨a, b, rfl⟩
        split_ifs with h
        · have hsym := h.choose_spec.choose_spec
          have hpair : s(h.choose, h.choose_spec.choose) = s(a, b) :=
            Sym2.map.injective hf₁_inj (by simpa only [Sym2.map_mk] using hsym.symm)
          rw [hpair]
        · exact absurd hex h
      rw [hg_eq]
    have hpre₁ : Prod.mk ξ ⁻¹' E₁ = φ₁ ⁻¹' S_W := by
      ext U
      simp only [mem_preimage, hSW_iff, hE₁_eq]
      have hg_eq : connectionGraph M (ξ, U) = pairGraph M ξ (φ₁ U) := by
        ext a b
        rw [connectionGraph_adj_iff, pairGraph_adj_iff]
        rfl
      rw [hg_eq]
    have hpre₂ : Prod.mk (shiftMarkedConfig v ξ) ⁻¹' E₂ = φ₂ ⁻¹' S_W := by
      ext U
      simp only [mem_preimage, hSW_iff, hE₂_eq]
      have hmap_eq : (pairGraph M ξ (φ₂ U)).map (shiftVertexEmb v ξ) =
          connectionGraph M (shiftMarkedConfig v ξ, U) := by
        ext z₁ z₂
        rw [SimpleGraph.map_adj, connectionGraph_adj_iff]
        constructor
        · rintro ⟨a, b, hab, rfl, rfl⟩
          rw [pairGraph_adj_iff] at hab
          refine ⟨(shiftVertexEmb v ξ).injective.ne hab.1, ?_⟩
          change U s(f₂ a, f₂ b) < M.p (shiftMarkedPoint v a.1) (shiftMarkedPoint v b.1)
            ((shiftMarkedConfig v ξ).eraseSet {shiftMarkedPoint v a.1, shiftMarkedPoint v b.1})
          rw [eraseSet_pair_shiftMarkedConfig, M.p_translate]
          exact hab.2
        · rintro ⟨hz_ne, hU⟩
          have hz₁ : z₁.1 ∈ shiftMarkedPoint v '' ξ.pts := pts_shiftMarkedConfig v ξ ▸ z₁.2
          have hz₂ : z₂.1 ∈ shiftMarkedPoint v '' ξ.pts := pts_shiftMarkedConfig v ξ ▸ z₂.2
          rcases hz₁ with ⟨a, ha, ha_eq⟩
          rcases hz₂ with ⟨b, hb, hb_eq⟩
          have ha_emb : shiftVertexEmb v ξ ⟨a, ha⟩ = z₁ := Subtype.ext ha_eq
          have hb_emb : shiftVertexEmb v ξ ⟨b, hb⟩ = z₂ := Subtype.ext hb_eq
          refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, ha_emb, hb_emb⟩
          rw [pairGraph_adj_iff]
          refine ⟨fun h ↦ hz_ne (by rw [← ha_emb, ← hb_emb, h]), ?_⟩
          rw [← ha_emb, ← hb_emb] at hU
          change U s(f₂ ⟨a, ha⟩, f₂ ⟨b, hb⟩) < M.p (shiftMarkedPoint v a) (shiftMarkedPoint v b)
            ((shiftMarkedConfig v ξ).eraseSet {shiftMarkedPoint v a, shiftMarkedPoint v b}) at hU
          rw [eraseSet_pair_shiftMarkedConfig, M.p_translate] at hU
          exact hU
      rw [← hmap_eq]
      exact (hQ_shift ξ (pairGraph M ξ (φ₂ U))).symm
    rw [hpre₁, hpre₂, ← Measure.map_apply hφ₁_meas hSW_meas, ← Measure.map_apply hφ₂_meas hSW_meas,
      edgeUniformMeasure_def]
    change (Measure.infinitePi (fun _ : Sym2 (ℕ × ℕ) ↦ μ₀)).map φ₁ S_W =
      (Measure.infinitePi (fun _ : Sym2 (ℕ × ℕ) ↦ μ₀)).map φ₂ S_W
    rw [Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective hf₁_inj),
      Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective hf₂_inj)]
  simp_rw [hslice_eq]
  have hm_fn : Measurable fun ξ' : MarkedConfig d ↦ edgeUniformMeasure (Prod.mk ξ' ⁻¹' E₂) := by
    have heq : (fun ξ' : MarkedConfig d ↦ edgeUniformMeasure (Prod.mk ξ' ⁻¹' E₂)) =
        fun ξ' : MarkedConfig d ↦
          ∫⁻ U : EdgeUniforms, E₂.indicator (1 : WDRCMSample d → ℝ≥0∞) (ξ', U)
            ∂edgeUniformMeasure := by
      ext ξ'
      have hm_slice : MeasurableSet (Prod.mk ξ' ⁻¹' E₂) :=
        (measurable_const.prodMk measurable_id) hE₂
      rw [← lintegral_indicator_one hm_slice]
      rfl
    rw [heq]
    exact (measurable_one.indicator hE₂).lintegral_prod_right'
  have hmp := measurePreserving_shiftMarkedConfig (d := d) lam v
  calc ∫⁻ ξ, edgeUniformMeasure (Prod.mk (shiftMarkedConfig v ξ) ⁻¹' E₂) ∂Pξ
      = ∫⁻ ξ', edgeUniformMeasure (Prod.mk ξ' ⁻¹' E₂) ∂(Pξ.map (shiftMarkedConfig v)) :=
          (lintegral_map hm_fn hmp.measurable).symm
    _ = ∫⁻ ξ', edgeUniformMeasure (Prod.mk ξ' ⁻¹' E₂) ∂Pξ := by rw [hmp.map_eq]

/-! ### 3. Translation invariance of crossings, long edges, and covariances -/

/-- Walk-shift equivalence for local crossing events under spatial translation by `v`. -/
private lemma exists_localWalk_shift_iff {d : ℕ} (v a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (ξ : MarkedConfig d) (G : SimpleGraph ξ.pts) :
    (∃ (a' b' : ξ.pts) (w : G.Walk a' b'),
      a'.1.1 ∈ Metric.ball a r ∧ b'.1.1 ∈ (Metric.ball a (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ Metric.ball a (3 * r)) ↔
    (∃ (a' b' : (shiftMarkedConfig v ξ).pts) (w : (G.map (shiftVertexEmb v ξ)).Walk a' b'),
      a'.1.1 ∈ Metric.ball (a + v) r ∧ b'.1.1 ∈ (Metric.ball (a + v) (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ Metric.ball (a + v) (3 * r)) := by
  let emb := shiftVertexEmb v ξ
  let hom : G →g G.map emb :=
    ⟨emb, fun {x y} h ↦ ⟨fun heq ↦ h.ne (emb.injective heq), x, y, h, rfl, rfl⟩⟩
  constructor
  · rintro ⟨u, wEnd, w, hu, hwEnd, hw⟩
    refine ⟨emb u, emb wEnd, w.map hom, ?_, ?_, ?_⟩
    · simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using hu
    · simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using hwEnd
    · intro z hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z₀, hz₀, rfl⟩
      change (emb z₀).1.1 ∈ Metric.ball (a + v) (3 * r)
      simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using hw z₀ hz₀
  · rintro ⟨u', wEnd', w', hu', hwEnd', hw'⟩
    have hu_ex : u'.1 ∈ shiftMarkedPoint v '' ξ.pts := pts_shiftMarkedConfig v ξ ▸ u'.2
    have hw_ex : wEnd'.1 ∈ shiftMarkedPoint v '' ξ.pts := pts_shiftMarkedConfig v ξ ▸ wEnd'.2
    rcases hu_ex with ⟨u, hu, hu_eq⟩
    rcases hw_ex with ⟨wEnd, hwEnd, hwEnd_eq⟩
    let liftWalk : ∀ {p' q' : (shiftMarkedConfig v ξ).pts}
        (q : (G.map emb).Walk p' q') (p q₀ : ξ.pts), emb p = p' → emb q₀ = q' →
        (∀ z' ∈ q.support, z'.1.1 ∈ Metric.ball (a + v) (3 * r)) →
        ∃ w : G.Walk p q₀, ∀ z ∈ w.support, z.1.1 ∈ Metric.ball a (3 * r) := by
      intro p' q' q
      induction q with
      | nil =>
        intro p q₀ hp hq hsup
        have hpq : p = q₀ := emb.injective (hp.trans hq.symm)
        subst hpq
        refine ⟨SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        have hmem := hsup (emb p) (by rw [hp]; simp)
        rw [hz]
        simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using hmem
      | @cons p' m' q' hadj rest ih =>
        intro p q₀ hp hq hsup
        obtain ⟨c, d, hcd, hc_eq, hd_eq⟩ := (SimpleGraph.map_adj emb G p' m').mp hadj
        have hpc : p = c := emb.injective (hp.trans hc_eq.symm)
        obtain ⟨w_rest, hw_rest⟩ := ih d q₀ hd_eq hq fun z' hz' ↦
          hsup z' (SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz')
        refine ⟨SimpleGraph.Walk.cons (hpc ▸ hcd) w_rest, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with hz_eq | hz
        · have hmem := hsup p' (SimpleGraph.Walk.start_mem_support _)
          rw [← hp] at hmem
          rw [hz_eq]
          simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using hmem
        · exact hw_rest z hz
    obtain ⟨w, hw⟩ := liftWalk w' ⟨u, hu⟩ ⟨wEnd, hwEnd⟩
      (Subtype.ext hu_eq) (Subtype.ext hwEnd_eq) hw'
    refine ⟨⟨u, hu⟩, ⟨wEnd, hwEnd⟩, w, ?_, ?_, hw⟩
    · rw [← hu_eq] at hu'
      simpa [shiftMarkedPoint_def, Metric.mem_ball] using hu'
    · rw [← hwEnd_eq] at hwEnd'
      simpa [shiftMarkedPoint_def, Metric.mem_ball] using hwEnd'

/-- Translation invariance of local annulus-crossing probability:
$\mathbb{P}_\lambda(G(r, x)) = \mathbb{P}_\lambda(G(r, 0))$. -/
theorem localCrossingProbReal_eq_origin {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localCrossingProbReal M lam r x = localCrossingProbReal M lam r 0 := by
  simp only [localCrossingProbReal_def, Measure.real]
  congr 1
  symm
  refine wdrcmMeasure_graph_shift_invariant lam M x
    (measurableSet_localCrossingEvent M r 0) (measurableSet_localCrossingEvent M r x)
    (fun ξ G ↦ ∃ (a b : ξ.pts) (w : G.Walk a b),
      a.1.1 ∈ Metric.ball 0 r ∧ b.1.1 ∈ (Metric.ball 0 (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ Metric.ball 0 (3 * r))
    (fun ξ G ↦ ∃ (a b : ξ.pts) (w : G.Walk a b),
      a.1.1 ∈ Metric.ball x r ∧ b.1.1 ∈ (Metric.ball x (2 * r))ᶜ ∧
      ∀ z ∈ w.support, z.1.1 ∈ Metric.ball x (3 * r))
    (fun _ ↦ by simp only [localCrossingEvent_def, restrictedPathEvent_def, mem_ofPred_eq])
    (fun _ ↦ by simp only [localCrossingEvent_def, restrictedPathEvent_def, mem_ofPred_eq])
    fun ξ G ↦ by simpa using exists_localWalk_shift_iff x 0 r ξ G

/-- Translation invariance of shifted long-edge probability:
$\mathbb{P}_\lambda(\exists \mathbf{x} \sim \mathbf{y}, x \in B(v, r), |y - x| > c r) =
 \mathbb{P}_\lambda(L(r, c))$. -/
theorem shiftedLongEdgeProbReal_eq {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    (v : EuclideanSpace ℝ (Fin d)) (r c : ℝ) :
    shiftedLongEdgeProbReal M lam v r c = longEdgeProbReal M lam r c := by
  simp only [shiftedLongEdgeProbReal_def, longEdgeProbReal_def, Measure.real]
  congr 1
  symm
  refine wdrcmMeasure_graph_shift_invariant lam M v
    (measurableSet_longEdgeEvent M r c) (measurableSet_shiftedLongEdgeEvent M v r c)
    (fun ξ G ↦ ∃ a b : ξ.pts, G.Adj a b ∧ a.1.1 ∈ Metric.ball 0 r ∧ c * r < dist b.1.1 a.1.1)
    (fun ξ G ↦ ∃ a b : ξ.pts, G.Adj a b ∧ a.1.1 ∈ Metric.ball v r ∧ c * r < dist b.1.1 a.1.1)
    (fun _ ↦ by simp only [longEdgeEvent_def, mem_ofPred_eq])
    (fun _ ↦ by simp only [shiftedLongEdgeEvent_def, mem_ofPred_eq])
    fun ξ G ↦ by
      let emb := shiftVertexEmb v ξ
      constructor
      · rintro ⟨a, b, hab, haB, hdist⟩
        refine ⟨emb a, emb b, ⟨fun h ↦ hab.ne (emb.injective h), a, b, hab, rfl, rfl⟩, ?_, ?_⟩
        · simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using haB
        · simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, dist_add_right] using hdist
      · rintro ⟨a', b', ⟨_, a, b, hab, ha_eq, hb_eq⟩, haB, hdist⟩
        refine ⟨a, b, hab, ?_, ?_⟩
        · have haB' := haB
          rw [← ha_eq] at haB'
          simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, Metric.mem_ball] using haB'
        · have hdist' := hdist
          rw [← ha_eq, ← hb_eq] at hdist'
          simpa [emb, shiftVertexEmb, shiftMarkedPoint_def, dist_add_right] using hdist'

/-- Covariance of indicator functions of measurable events equals `P.real (A ∩ B) - P.real A *
P.real B`. -/
theorem covariance_indicator_one_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator (1 : Ω → ℝ), B.indicator (1 : Ω → ℝ); P] =
      P.real (A ∩ B) - P.real A * P.real B := by
  have hmA : MemLp (A.indicator (1 : Ω → ℝ)) 2 P := (memLp_const 1).indicator hA.nullMeasurableSet
  have hmB : MemLp (B.indicator (1 : Ω → ℝ)) 2 P := (memLp_const 1).indicator hB.nullMeasurableSet
  rw [covariance_eq_sub hmA hmB, integral_indicator_one hA, integral_indicator_one hB]
  have hmul : A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) = (A ∩ B).indicator 1 := by
    ext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  rw [hmul, integral_indicator_one (hA.inter hB)]

/-- Translation invariance of the covariance between two local crossing events:
$\mathrm{Cov}(\mathbf{1}_{G(r, x)}, \mathbf{1}_{G(r, y)}) =
 \mathrm{Cov}(\mathbf{1}_{G(r)}, \mathbf{1}_{G(r, y - x)})$. -/
theorem covariance_localCrossing_eq {d : ℕ} (M : GeneralizedWDRCM d) (lam : ℝ≥0)
    (r : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    cov[(localCrossingEvent M r x).indicator (1 : WDRCMSample d → ℝ),
        (localCrossingEvent M r y).indicator (1 : WDRCMSample d → ℝ); wdrcmMeasure d lam] =
      cov[(localCrossingOriginEvent M r).indicator (1 : WDRCMSample d → ℝ),
        (localCrossingEvent M r (y - x)).indicator (1 : WDRCMSample d → ℝ);
        wdrcmMeasure d lam] := by
  have hmx := measurableSet_localCrossingEvent M r x
  have hmy := measurableSet_localCrossingEvent M r y
  have hm0 := measurableSet_localCrossingOriginEvent M r
  have hmyx := measurableSet_localCrossingEvent M r (y - x)
  rw [covariance_indicator_one_eq _ hmx hmy, covariance_indicator_one_eq _ hm0 hmyx]
  have hpx : (wdrcmMeasure d lam).real (localCrossingEvent M r x) =
      (wdrcmMeasure d lam).real (localCrossingOriginEvent M r) := by
    rw [← localCrossingProbReal_def, localCrossingOriginEvent_def, ← localCrossingProbReal_def]
    exact localCrossingProbReal_eq_origin M lam r x
  have hpy : (wdrcmMeasure d lam).real (localCrossingEvent M r y) =
      (wdrcmMeasure d lam).real (localCrossingEvent M r (y - x)) := by
    rw [← localCrossingProbReal_def, ← localCrossingProbReal_def]
    exact (localCrossingProbReal_eq_origin M lam r y).trans
      (localCrossingProbReal_eq_origin M lam r (y - x)).symm
  have hp_inter : (wdrcmMeasure d lam).real
        (localCrossingEvent M r x ∩ localCrossingEvent M r y) =
      (wdrcmMeasure d lam).real
        (localCrossingOriginEvent M r ∩ localCrossingEvent M r (y - x)) := by
    simp only [Measure.real]
    congr 1
    refine wdrcmMeasure_graph_shift_invariant lam M (-x) (hmx.inter hmy) (hm0.inter hmyx)
      (fun ξ G ↦ (∃ (a b : ξ.pts) (w : G.Walk a b),
        a.1.1 ∈ Metric.ball x r ∧ b.1.1 ∈ (Metric.ball x (2 * r))ᶜ ∧
        ∀ z ∈ w.support, z.1.1 ∈ Metric.ball x (3 * r)) ∧
        (∃ (a b : ξ.pts) (w : G.Walk a b),
          a.1.1 ∈ Metric.ball y r ∧ b.1.1 ∈ (Metric.ball y (2 * r))ᶜ ∧
          ∀ z ∈ w.support, z.1.1 ∈ Metric.ball y (3 * r)))
      (fun ξ G ↦ (∃ (a b : ξ.pts) (w : G.Walk a b),
        a.1.1 ∈ Metric.ball 0 r ∧ b.1.1 ∈ (Metric.ball 0 (2 * r))ᶜ ∧
        ∀ z ∈ w.support, z.1.1 ∈ Metric.ball 0 (3 * r)) ∧
        (∃ (a b : ξ.pts) (w : G.Walk a b),
          a.1.1 ∈ Metric.ball (y - x) r ∧ b.1.1 ∈ (Metric.ball (y - x) (2 * r))ᶜ ∧
          ∀ z ∈ w.support, z.1.1 ∈ Metric.ball (y - x) (3 * r)))
      (fun _ ↦ by
        simp only [mem_inter_iff, localCrossingEvent_def, restrictedPathEvent_def, mem_ofPred_eq])
      (fun _ ↦ by
        simp only [mem_inter_iff, localCrossingOriginEvent_def, localCrossingEvent_def,
          restrictedPathEvent_def, mem_ofPred_eq])
      fun ξ G ↦ by
        have h1 := exists_localWalk_shift_iff (-x) x r ξ G
        have h2 := exists_localWalk_shift_iff (-x) y r ξ G
        rw [add_neg_cancel] at h1
        rw [← sub_eq_add_neg] at h2
        exact and_congr h1 h2
  rw [hpx, hpy, hp_inter]

/-! ### 4. Void-ball annulus-crossing bound -/

/-- Void-ball upper bound:
$\mathbb{P}_\lambda(C(r)) \le 1 - \exp(-\lambda \mathrm{vol}(B(0, r)))$. -/
theorem annulusCrossingProbReal_le_one_sub_exp {d : ℕ} (M : GeneralizedWDRCM d)
    (lam : ℝ≥0) (r : ℝ) :
    annulusCrossingProbReal M lam r ≤
      1 - Real.exp (-((lam : ℝ) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal)) := by
  let B_mark : Set (MarkedPoint d) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ×ˢ univ
  have hBm : MeasurableSet B_mark := measurableSet_ball.prod MeasurableSet.univ
  have hsub : annulusCrossingEvent M r ⊆
      ({ω : WDRCMSample d | ω.1.pts ∩ B_mark = ∅})ᶜ := by
    intro ω hω h_empty
    rw [annulusCrossingEvent_def, pathEvent_def] at hω
    rcases hω with ⟨x, _, hxB, _, _⟩
    have hx_mem : x.1 ∈ ω.1.pts ∩ B_mark := ⟨x.2, hxB, mem_univ _⟩
    rw [h_empty] at hx_mem
    exact hx_mem
  have hm_empty : MeasurableSet {ω : WDRCMSample d | ω.1.pts ∩ B_mark = ∅} :=
    (measurableSet_pts_inter_eq_empty hBm).preimage measurable_fst
  have hmass : markedLebesgueMeasure d B_mark =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [markedLebesgueMeasure_def, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hlt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ∞ :=
    measure_ball_lt_top
  have hvoid : wdrcmMeasure d lam {ω : WDRCMSample d | ω.1.pts ∩ B_mark = ∅} =
      ENNReal.expNeg ((lam : ℝ≥0∞) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) := by
    rw [wdrcmMeasure_def, show {ω : WDRCMSample d | ω.1.pts ∩ B_mark = ∅} =
        {ξ : MarkedConfig d | ξ.pts ∩ B_mark = ∅} ×ˢ (univ : Set EdgeUniforms) by ext; simp,
      Measure.prod_prod, measure_univ, mul_one,
      poissonConfigMeasure_inter_eq_empty lam (markedLebesgueMeasure d) hBm, hmass]
  have hcompl : (wdrcmMeasure d lam).real ({ω : WDRCMSample d | ω.1.pts ∩ B_mark = ∅})ᶜ =
      1 - Real.exp (-((lam : ℝ) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal)) := by
    rw [probReal_compl_eq_one_sub hm_empty, Measure.real, hvoid]
    have hvol_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        ENNReal.ofReal (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal :=
      (ENNReal.ofReal_toReal hlt_top.ne).symm
    rw [hvol_eq, ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg, ← ENNReal.coe_mul,
      ENNReal.expNeg_coe, ENNReal.coe_toReal]
    simp [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [annulusCrossingProbReal_def]
  calc (wdrcmMeasure d lam).real (annulusCrossingEvent M r)
      ≤ (wdrcmMeasure d lam).real ({ω : WDRCMSample d | ω.1.pts ∩ B_mark = ∅})ᶜ :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = 1 - Real.exp (-((lam : ℝ) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal)) := hcompl

end Papers.arxiv_2311_04023
