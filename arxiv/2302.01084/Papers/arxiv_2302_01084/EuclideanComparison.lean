module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Satomi, "Inequality on the optimal
   constant of Young's convolution inequality for locally compact groups and their closed
   subgroups", arXiv:2302.01084, https://arxiv.org/abs/2302.01084, DOI:
   https://doi.org/10.1007/s10231-023-01382-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.BecknerGaussian
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2302_01084.OrderReversing
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.MeasureTheory.Constructions.OpenSection
import PaperLib.Topology.LocallyCompactGroupLie.Basic
import PaperLib.Topology.LocallyCompactGroupLie.MalcevIwasawa
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Normal-Quotient Product Inequality, Beckner Constants, and Real Comparison

This module formalizes three further components of Takashi Satomi, *Inequality on the optimal
constant of Young's convolution inequality for locally compact groups and their closed subgroups*:

1. The normal-quotient product inequality `youngConst_le_mul_quotient`
   (`eq:Young-product-normal`):
   $Y(p_1, p_2; G) \le Y(p_1, p_2; H) Y(p_1, p_2; G / H)$ for any closed normal subgroup
   $H \trianglelefteq G$, proved under standard Lean axioms.
2. **Fact 2.3** (`fact:Beckner`): Beckner's explicit sharp Euclidean Young constants
   `youngConst_multiplicative_euclidean`, `youngConst_multiplicative_fin`,
   `youngConst_multiplicative_real`, `youngConst_multiplicative_euclidean_eq_pow`, and the strict
   interior bound `youngConst_multiplicative_real_lt_one`, proved under standard Lean axioms.
3. **Corollary 2.2** (`cor:Young-R-compare`): the eight-way equivalence `youngConst_real_tfae`
   characterizing $Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})$ and $Y(p_1, p_2; G) \ne 1$, using
   `TopologicalGroup.iwasawa_noncompact_connected_exists_closed_real` for the implication from
   noncompactness of $G_0$ to a closed copy of $\mathbb{R}$ (with all other implications proved
   under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

/-! ### Normal-Quotient Product Inequality (`eq:Young-product-normal`) -/

section NormalQuotientProduct

private lemma enorm_twistedConv_ofReal_eq_lintegral'' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] (μG : Measure G)
    {φ₁ φ₂ : G → ℝ} (hφ₁_nn : ∀ g, 0 ≤ φ₁ g) (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) (p₁ : ℝ≥0∞) (z : G)
    (hint : Integrable (fun g : G ↦ φ₁ g * (φ₂ (g⁻¹ * z) *
      modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)) μG) :
    ‖twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)) z‖ₑ =
      ∫⁻ g : G, ENNReal.ofReal (φ₁ g * (φ₂ (g⁻¹ * z) *
        modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)) ∂μG := by
  let F : G → ℝ :=
    fun g ↦ φ₁ g * (φ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)
  have hF_nn : ∀ g, 0 ≤ F g := fun g ↦ mul_nonneg (hφ₁_nn g)
    (mul_nonneg (hφ₂_nn _) (Real.rpow_nonneg (modularFun_nonneg _) _))
  have hcast : twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)) z =
      ((∫ g : G, F g ∂μG : ℝ) : ℂ) :=
    (twistedConv_apply p₁ μG _ _ z).trans ((integral_congr_ae (Filter.Eventually.of_forall
      fun g ↦ by simp [F])).trans (Complex.ofRealLI.integral_comp_comm (μ := μG) F))
  rw [hcast, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hF_nn),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hF_nn)]

private lemma integrable_twistedConv_of_compact_bdd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [IsFiniteMeasureOnCompacts μG] {p₁ : ℝ≥0∞} {K : Set G} (hK : IsCompact K)
    {M : ℝ} (hM : 0 ≤ M) {ψ₁ ψ₂ : G → ℝ} (hψ₁_m : Measurable ψ₁) (hψ₂_m : Measurable ψ₂)
    (hψ₁_nn : ∀ g, 0 ≤ ψ₁ g) (hψ₂_nn : ∀ g, 0 ≤ ψ₂ g) (hψ₁_supp : ∀ g ∉ K, ψ₁ g = 0)
    (hψ₁_le : ∀ g, ψ₁ g ≤ M) (hψ₂_le : ∀ g, ψ₂ g ≤ M) (z : G) :
    Integrable (fun g : G ↦ ψ₁ g * (ψ₂ (g⁻¹ * z) *
      modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)) μG := by
  set β := (holderConj p₁)⁻¹.toReal
  have hmc : Continuous (fun g : G ↦ modularFun G (g⁻¹ * z) ^ β) :=
    (continuous_modularFun.comp (continuous_inv.mul continuous_const)).rpow_const
      fun _ ↦ Or.inl (modularFun_ne_zero _)
  obtain ⟨B, hB⟩ := (hK.image hmc).bddAbove
  refine Integrable.mono' ((integrableOn_const (C := M * (M * max B 0))
    hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet)
    ((hψ₁_m.mul ((hψ₂_m.comp (measurable_inv.mul_const z)).mul
      hmc.measurable)).aestronglyMeasurable) (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hψ₁_nn g)
    (mul_nonneg (hψ₂_nn _) (Real.rpow_nonneg (modularFun_nonneg _) _)))]
  by_cases hgK : g ∈ K
  · rw [indicator_of_mem hgK]
    exact mul_le_mul (hψ₁_le g) (mul_le_mul (hψ₂_le _)
      ((hB ⟨g, hgK, rfl⟩).trans (le_max_left B 0))
      (Real.rpow_nonneg (modularFun_nonneg _) _) hM)
      (mul_nonneg (hψ₂_nn _) (Real.rpow_nonneg (modularFun_nonneg _) _)) hM
  · rw [indicator_of_notMem hgK, hψ₁_supp g hgK, zero_mul]

private def conjNormalAut {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal] (g : G) : H ≃ₜ* H where
  toFun h := ⟨g⁻¹ * (h : G) * g, Subgroup.Normal.conj_mem' inferInstance h.1 h.2 g⟩
  invFun h := ⟨g * (h : G) * g⁻¹, (inferInstance : H.Normal).conj_mem h.1 h.2 g⟩
  left_inv h := Subtype.ext (by group)
  right_inv h := Subtype.ext (by group)
  map_mul' a b := Subtype.ext (by
    change g⁻¹ * ((a : G) * (b : G)) * g = (g⁻¹ * (a : G) * g) * (g⁻¹ * (b : G) * g)
    group)
  continuous_toFun := (((continuous_const.mul continuous_subtype_val).mul
    continuous_const).subtype_mk _)
  continuous_invFun := (((continuous_const.mul continuous_subtype_val).mul
    continuous_const).subtype_mk _)

private lemma mem_normal_of_mk'_eq {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    {a b : G} (h : QuotientGroup.mk' H a = QuotientGroup.mk' H b) : b⁻¹ * a ∈ H := by
  have h1 : QuotientGroup.mk' H (b⁻¹ * a) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
  exact h1

private lemma mk'_eq_one_iff {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {x : G} :
    QuotientGroup.mk' H x = 1 ↔ x ∈ H := by
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

private lemma isHaarMeasure_normal_prod_equiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    (s : G ⧸ H → G) (hs_m : Measurable s) (hs_eq : ∀ q, QuotientGroup.mk' H (s q) = q) :
    let _ : LocallyCompactSpace H := hH.locallyCompactSpace
    let _ : LocallyCompactSpace (G ⧸ H) := locallyCompactSpace_quotientGroup H
    let _ : BorelSpace (G ⧸ H) := borelSpace_quotientGroup H hH
    let e : (G ⧸ H) × H ≃ᵐ G :=
      { toFun := fun p ↦ s p.1 * (p.2 : G)
        invFun := fun g ↦ (QuotientGroup.mk' H g,
          ⟨(s (QuotientGroup.mk' H g))⁻¹ * g,
            mem_normal_of_mk'_eq H (hs_eq (QuotientGroup.mk' H g)).symm⟩)
        left_inv := fun ⟨q, h⟩ ↦ by
          have hq : QuotientGroup.mk' H (s q * (h : G)) = q := by
            rw [map_mul, hs_eq, (mk'_eq_one_iff H).mpr h.2, mul_one]
          ext
          · exact hq
          · change (s (QuotientGroup.mk' H (s q * (h : G))))⁻¹ * (s q * (h : G)) = (h : G)
            rw [hq]; simp
        right_inv := fun g ↦ by simp
        measurable_toFun :=
          (hs_m.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
        measurable_invFun :=
          (continuous_quotient_mk'.measurable).prodMk
            (((hs_m.comp continuous_quotient_mk'.measurable).inv.mul
              measurable_id).subtype_mk) }
    ((Measure.haar : Measure (G ⧸ H)).prod (Measure.haar : Measure H)).map e |>.IsHaarMeasure := by
  have _ : LocallyCompactSpace H := hH.locallyCompactSpace
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : T2Space (G ⧸ H) := t2Space_quotientGroup H hH
  have _ : LocallyCompactSpace (G ⧸ H) := locallyCompactSpace_quotientGroup H
  have _ : SecondCountableTopology (G ⧸ H) := secondCountableTopology_quotientGroup H
  have _ : BorelSpace (G ⧸ H) := borelSpace_quotientGroup H hH
  let μQ : Measure (G ⧸ H) := Measure.haar
  let μH : Measure H := Measure.haar
  let π := QuotientGroup.mk' H
  let e : (G ⧸ H) × H ≃ᵐ G :=
    { toFun := fun p ↦ s p.1 * (p.2 : G)
      invFun := fun g ↦ (π g, ⟨(s (π g))⁻¹ * g, mem_normal_of_mk'_eq H (hs_eq (π g)).symm⟩)
      left_inv := fun ⟨q, h⟩ ↦ by
        have hq : π (s q * (h : G)) = q := by
          rw [map_mul, hs_eq, (mk'_eq_one_iff H).mpr h.2, mul_one]
        ext
        · exact hq
        · change (s (π (s q * (h : G))))⁻¹ * (s q * (h : G)) = (h : G)
          rw [hq]; simp
      right_inv := fun g ↦ by simp
      measurable_toFun :=
        (hs_m.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
      measurable_invFun :=
        (continuous_quotient_mk'.measurable).prodMk
          (((hs_m.comp continuous_quotient_mk'.measurable).inv.mul
            measurable_id).subtype_mk) }
  let μ' : Measure G := (μQ.prod μH).map e
  have he_mp : MeasurePreserving e (μQ.prod μH) μ' := ⟨e.measurable, rfl⟩
  have _ : IsFiniteMeasureOnCompacts μ' := ⟨fun K hK ↦ by
    rw [← lintegral_indicator_one hK.isClosed.measurableSet,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding]
    let K_H : Set H := ((↑) : H → G) ⁻¹' (K⁻¹ * K)
    have hKH_c : IsCompact K_H :=
      (Topology.IsClosedEmbedding.subtypeVal hH).isCompact_preimage (hK.inv.mul hK)
    have hK_Q : IsCompact (π '' K) := hK.image continuous_quotient_mk'
    have hm_ind : Measurable (fun p : (G ⧸ H) × H ↦ K.indicator (1 : G → ℝ≥0∞) (e p)) :=
      (measurable_const.indicator hK.isClosed.measurableSet).comp e.measurable
    rw [lintegral_prod _ hm_ind.aemeasurable]
    refine (lintegral_mono (g := (π '' K).indicator (fun _ ↦ μH K_H)) fun q ↦ ?_).trans_lt ?_
    · by_cases hq : q ∈ π '' K
      · rw [indicator_of_mem hq]
        rcases hq with ⟨k, hkK, rfl⟩
        let hq' : H := ⟨(s (π k))⁻¹ * k, mem_normal_of_mk'_eq H (hs_eq (π k)).symm⟩
        have hsub : {h : H | s (π k) * (h : G) ∈ K} ⊆ hq' • K_H := fun h hh ↦ by
          refine ⟨hq'⁻¹ * h, ?_, by simp⟩
          change ((hq'⁻¹ * h : H) : G) ∈ K⁻¹ * K
          refine ⟨k⁻¹, Set.inv_mem_inv.mpr hkK, s (π k) * (h : G), hh, ?_⟩
          simp [hq', mul_assoc]
        have h_eq : (fun h : H ↦ K.indicator (1 : G → ℝ≥0∞) (e (π k, h))) =
            {h : H | s (π k) * (h : G) ∈ K}.indicator 1 := by
          ext h; change K.indicator (1 : G → ℝ≥0∞) (s (π k) * (h : G)) = _
          by_cases hh : s (π k) * (h : G) ∈ K <;> simp [hh]
        have hS_m : MeasurableSet {h : H | s (π k) * (h : G) ∈ K} :=
          hK.isClosed.measurableSet.preimage (measurable_const.mul measurable_subtype_coe)
        rw [h_eq, lintegral_indicator_one hS_m]
        calc μH {h : H | s (π k) * (h : G) ∈ K}
            ≤ μH (hq' • K_H) := measure_mono hsub
          _ = μH K_H := by
              have hsm : hq' • K_H = (fun x ↦ hq'⁻¹ * x) ⁻¹' K_H := by
                ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
              rw [hsm, measure_preimage_mul]
      · rw [indicator_of_notMem hq]
        have h0 : ∀ h : H, s q * (h : G) ∉ K := fun h hh ↦ hq ⟨s q * (h : G), hh, by
          rw [map_mul, hs_eq, (mk'_eq_one_iff H).mpr h.2, mul_one]⟩
        have h_eq : (fun h : H ↦ K.indicator (1 : G → ℝ≥0∞) (e (q, h))) = fun _ ↦ 0 := by
          ext h; exact indicator_of_notMem (h0 h) 1
        rw [h_eq, lintegral_zero]
    · rw [lintegral_indicator hK_Q.isClosed.measurableSet, setLIntegral_const]
      exact ENNReal.mul_lt_top hKH_c.measure_lt_top hK_Q.measure_lt_top⟩
  have _ : μ'.IsMulLeftInvariant := ⟨fun g₀ ↦ by
    ext A hA
    rw [Measure.map_apply (measurable_const_mul g₀) hA,
      ← lintegral_indicator_one (hA.preimage (measurable_const_mul g₀)),
      ← lintegral_indicator_one hA,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding]
    have hm1 : Measurable (fun p : (G ⧸ H) × H ↦
        (A.indicator (1 : G → ℝ≥0∞)) (g₀ * e p)) :=
      (measurable_const.indicator hA).comp ((measurable_const_mul g₀).comp e.measurable)
    have hm2 : Measurable (fun p : (G ⧸ H) × H ↦
        (A.indicator (1 : G → ℝ≥0∞)) (e p)) :=
      (measurable_const.indicator hA).comp e.measurable
    have hind : ∀ p : (G ⧸ H) × H,
        (((g₀ * ·) ⁻¹' A).indicator (1 : G → ℝ≥0∞)) (e p) = A.indicator 1 (g₀ * e p) :=
      fun p ↦ by by_cases hx : g₀ * e p ∈ A <;> simp [hx]
    simp_rw [hind]
    rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    have hq_shift : ∀ q : G ⧸ H,
        ∫⁻ h : H, A.indicator (1 : G → ℝ≥0∞) (g₀ * e (q, h)) ∂μH =
          ∫⁻ h : H, A.indicator (1 : G → ℝ≥0∞) (e (π g₀ * q, h)) ∂μH := fun q ↦ by
      have hc : π (g₀ * s q) = π (s (π g₀ * q)) := by rw [map_mul, hs_eq, hs_eq]
      let c : H := ⟨(s (π g₀ * q))⁻¹ * (g₀ * s q), mem_normal_of_mk'_eq H hc⟩
      have heq : (fun h : H ↦ A.indicator (1 : G → ℝ≥0∞) (g₀ * e (q, h))) =
          fun h : H ↦ A.indicator (1 : G → ℝ≥0∞) (e (π g₀ * q, c * h)) := by
        ext h; change A.indicator (1 : G → ℝ≥0∞) (g₀ * (s q * (h : G))) =
          A.indicator (1 : G → ℝ≥0∞) (s (π g₀ * q) * ((c * h : H) : G))
        congr 1; dsimp [c]; group
      rw [heq]
      exact lintegral_mul_left_eq_self
        (fun h : H ↦ A.indicator (1 : G → ℝ≥0∞) (e (π g₀ * q, h))) c
    simp_rw [hq_shift]
    exact lintegral_mul_left_eq_self
      (fun q : G ⧸ H ↦ ∫⁻ h : H, A.indicator (1 : G → ℝ≥0∞) (e (q, h)) ∂μH) (π g₀)⟩
  have _ : Measure.IsOpenPosMeasure μ' := ⟨fun U hU ⟨x, hxU⟩ ↦ by
    have hm_cont : Continuous (fun p : G × G ↦ p.1 * p.2) := continuous_mul
    have hnhds : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 (x, (1 : G)) :=
      hm_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hxU))
    obtain ⟨V, hV_nhds, W, hW_nhds, hVW⟩ := mem_nhds_prod_iff.mp hnhds
    obtain ⟨V₀, hV₀V, hV₀_open, hxV₀⟩ := mem_nhds_iff.mp hV_nhds
    obtain ⟨W₀, hW₀W, hW₀_open, h1W₀⟩ := mem_nhds_iff.mp hW_nhds
    let WH : Set H := ((↑) : H → G) ⁻¹' W₀
    have hWH_open : IsOpen WH := hW₀_open.preimage continuous_subtype_val
    have hWH_pos : 0 < μH WH := hWH_open.measure_pos μH ⟨1, h1W₀⟩
    have hπV_open : IsOpen (π '' V₀) := QuotientGroup.isOpenMap_coe V₀ hV₀_open
    have hπV_pos : 0 < μQ (π '' V₀) := hπV_open.measure_pos μQ ⟨π x, x, hxV₀, rfl⟩
    rw [← lintegral_indicator_one hU.measurableSet,
      ← he_mp.lintegral_comp_emb e.measurableEmbedding]
    have hm_ind : Measurable (fun p : (G ⧸ H) × H ↦ U.indicator (1 : G → ℝ≥0∞) (e p)) :=
      (measurable_const.indicator hU.measurableSet).comp e.measurable
    rw [lintegral_prod _ hm_ind.aemeasurable]
    have hlb : (π '' V₀).indicator (fun _ ↦ μH WH) ≤
        fun q : G ⧸ H ↦ ∫⁻ h : H, U.indicator (1 : G → ℝ≥0∞) (e (q, h)) ∂μH := fun q ↦ by
      by_cases hq : q ∈ π '' V₀
      · rw [indicator_of_mem hq]
        rcases hq with ⟨v, hvV₀, rfl⟩
        let h₀ : H := ⟨(s (π v))⁻¹ * v, mem_normal_of_mk'_eq H (hs_eq (π v)).symm⟩
        have hsub : h₀ • WH ⊆ {h : H | s (π v) * (h : G) ∈ U} := by
          rintro _ ⟨w, hwW, rfl⟩
          change s (π v) * ((h₀ * w : H) : G) ∈ U
          have heq : s (π v) * ((h₀ * w : H) : G) = v * (w : G) := by
            dsimp [h₀]; group
          rw [heq]
          exact @hVW (v, (w : G)) ⟨hV₀V hvV₀, hW₀W hwW⟩
        have h_eq : (fun h : H ↦ U.indicator (1 : G → ℝ≥0∞) (e (π v, h))) =
            {h : H | s (π v) * (h : G) ∈ U}.indicator 1 := by
          ext h; change U.indicator (1 : G → ℝ≥0∞) (s (π v) * (h : G)) = _
          by_cases hh : s (π v) * (h : G) ∈ U <;> simp [hh]
        have hS_m : MeasurableSet {h : H | s (π v) * (h : G) ∈ U} :=
          hU.measurableSet.preimage (measurable_const.mul measurable_subtype_coe)
        dsimp only
        rw [h_eq, lintegral_indicator_one hS_m]
        calc μH WH = μH (h₀ • WH) := by
              have hsm : h₀ • WH = (fun x ↦ h₀⁻¹ * x) ⁻¹' WH := by
                ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
              rw [hsm, measure_preimage_mul]
          _ ≤ μH {h : H | s (π v) * (h : G) ∈ U} := measure_mono hsub
      · rw [indicator_of_notMem hq]; exact zero_le
    refine ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos hWH_pos.ne' hπV_pos.ne') ?_)
    calc μH WH * μQ (π '' V₀)
        = ∫⁻ q : G ⧸ H, (π '' V₀).indicator (fun _ ↦ μH WH) q ∂μQ := by
          rw [lintegral_indicator hπV_open.measurableSet, setLIntegral_const]
      _ ≤ _ := lintegral_mono hlb⟩
  exact {}

private lemma youngConst_le_mul_quotient_compact_bdd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space (G ⧸ H)]
    [LocallyCompactSpace (G ⧸ H)] [SecondCountableTopology (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (s : G ⧸ H → G) (hs_m : Measurable s) (hs_eq : ∀ q, QuotientGroup.mk' H (s q) = q)
    (e : (G ⧸ H) × H ≃ᵐ G)
    (he_apply : ∀ q h, e (q, h) = s q * (h : G))
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    (μ' : Measure G) [μ'.IsHaarMeasure]
    (hμ' : μ' = (μQ.prod μH).map e)
    (α : G → ℝ) (hα_pos : ∀ g, 0 < α g)
    (hα_fwd : ∀ (g : G) (f : H → ℝ≥0∞),
      ∫⁻ h : H, f (conjNormalAut H g h) ∂μH = ENNReal.ofReal (α g) * ∫⁻ h : H, f h ∂μH)
    (hα_bwd : ∀ (g : G) (f : H → ℝ≥0∞),
      ∫⁻ h : H, f ((conjNormalAut H g).symm h) ∂μH =
        ENNReal.ofReal (α g)⁻¹ * ∫⁻ h : H, f h ∂μH)
    (hα_eq : ∀ g : G, α g = modularFun (G ⧸ H) (QuotientGroup.mk' H g) / modularFun G g)
    (hmod_H : ∀ h : H, modularFun G (h : G) = modularFun H h)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (hp₁_top : p₁ < ∞) (hp₂_top : p₂ < ∞)
    (hp : 1 < youngTargetExp p₁ p₂) (hp_top : youngTargetExp p₁ p₂ < ∞)
    {K : Set G} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M) {ψ₁ ψ₂ : G → ℝ}
    (hψ₁_m : Measurable ψ₁) (hψ₂_m : Measurable ψ₂) (hψ₁_nn : ∀ g, 0 ≤ ψ₁ g)
    (hψ₂_nn : ∀ g, 0 ≤ ψ₂ g) (hψ₁_supp : ∀ g ∉ K, ψ₁ g = 0) (hψ₂_supp : ∀ g ∉ K, ψ₂ g = 0)
    (hψ₁_le : ∀ g, ψ₁ g ≤ M) (hψ₂_le : ∀ g, ψ₂ g ≤ M) :
    eLpNorm (twistedConv p₁ μ' (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ)))
        (youngTargetExp p₁ p₂) μ' ≤
      ENNReal.ofReal (youngConst p₁ p₂ H * youngConst p₁ p₂ (G ⧸ H)) *
        eLpNorm ψ₁ p₁ μ' * eLpNorm ψ₂ p₂ μ' := by
  set p := youngTargetExp p₁ p₂
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  have hr_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top.ne hp.le
  have hr₁ : 0 < p₁.toReal := ENNReal.toReal_pos h.ne_zero_left hp₁_top.ne
  have hr₂ : 0 < p₂.toReal := ENNReal.toReal_pos h.ne_zero_right hp₂_top.ne
  set β : ℝ := (holderConj p₁)⁻¹.toReal
  have hβ_eq : β = 1 - p₁.toReal⁻¹ := by
    dsimp [β]; rw [inv_holderConj_toReal h.one_le_left, ENNReal.toReal_inv]
  let π := QuotientGroup.mk' H
  have he_mp : MeasurePreserving e (μQ.prod μH) μ' := ⟨e.measurable, hμ'.symm⟩
  let F₁ (q : G ⧸ H) : ℝ≥0∞ :=
    (∫⁻ h₀ : H, ENNReal.ofReal (ψ₁ (s q * (h₀ : G))) ^ p₁.toReal ∂μH) ^ p₁.toReal⁻¹
  let F₂ (q : G ⧸ H) : ℝ≥0∞ :=
    (∫⁻ v : H, ENNReal.ofReal (ψ₂ (s q * (v : G))) ^ p₂.toReal ∂μH) ^ p₂.toReal⁻¹
  have hF₁_m : Measurable F₁ :=
    (((ENNReal.measurable_ofReal.comp (hψ₁_m.comp ((hs_m.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd)))).pow_const _).lintegral_prod_right'
      ).pow_const _
  have hF₂_m : Measurable F₂ :=
    (((ENNReal.measurable_ofReal.comp (hψ₂_m.comp ((hs_m.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd)))).pow_const _).lintegral_prod_right'
      ).pow_const _
  let KH : Set H := ((↑) : H → G) ⁻¹' (K⁻¹ * K)
  have hKH_c : IsCompact KH :=
    (Topology.IsClosedEmbedding.subtypeVal hH).isCompact_preimage (hK.inv.mul hK)
  have hF_bound : ∀ (ψ : G → ℝ) (hψ_nn : ∀ g, 0 ≤ ψ g) (hψ_supp : ∀ g ∉ K, ψ g = 0)
      (hψ_le : ∀ g, ψ g ≤ M) {r' : ℝ} (hr' : 0 < r') (q : G ⧸ H),
      (∫⁻ h₀ : H, ENNReal.ofReal (ψ (s q * (h₀ : G))) ^ r' ∂μH) ^ r'⁻¹ ≤
        (ENNReal.ofReal M ^ r' * μH KH) ^ r'⁻¹ := fun ψ hnn hsupp hle {r'} hr' q ↦ by
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hr'.le)
    by_cases hq : q ∈ π '' K
    · rcases hq with ⟨k, hkK, rfl⟩
      let hq' : H := ⟨(s (π k))⁻¹ * k, mem_normal_of_mk'_eq H (hs_eq (π k)).symm⟩
      have hsub : ∀ h₀ : H, s (π k) * (h₀ : G) ∈ K → h₀ ∈ hq' • KH := fun h₀ hh₀ ↦ by
        refine ⟨hq'⁻¹ * h₀, ?_, by simp⟩
        change ((hq'⁻¹ * h₀ : H) : G) ∈ K⁻¹ * K
        exact ⟨k⁻¹, Set.inv_mem_inv.mpr hkK, s (π k) * (h₀ : G), hh₀, by simp [hq', mul_assoc]⟩
      calc ∫⁻ h₀ : H, ENNReal.ofReal (ψ (s (π k) * (h₀ : G))) ^ r' ∂μH
          ≤ ∫⁻ h₀ : H, (hq' • KH).indicator (fun _ ↦ ENNReal.ofReal M ^ r') h₀ ∂μH := by
            refine lintegral_mono fun h₀ ↦ ?_
            by_cases hh : s (π k) * (h₀ : G) ∈ K
            · rw [indicator_of_mem (hsub h₀ hh)]
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hle _)) hr'.le
            · simp [hsupp _ hh, hr']
        _ = ENNReal.ofReal M ^ r' * μH (hq' • KH) := by
            rw [lintegral_indicator ((hKH_c.smul hq').isClosed.measurableSet), setLIntegral_const]
        _ = ENNReal.ofReal M ^ r' * μH KH := by
            have hsm : hq' • KH = (fun x ↦ hq'⁻¹ * x) ⁻¹' KH := by
              ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
            rw [hsm, measure_preimage_mul]
    · have h0 : ∀ h₀ : H, ψ (s q * (h₀ : G)) = 0 := fun h₀ ↦ hsupp _ fun hm ↦ hq
        ⟨s q * (h₀ : G), hm, by rw [map_mul, hs_eq, (mk'_eq_one_iff H).mpr h₀.2, mul_one]⟩
      simp [h0, hr']
  have hF₁_lt : ∀ q, F₁ q < ∞ := fun q ↦ (hF_bound ψ₁ hψ₁_nn hψ₁_supp hψ₁_le hr₁ q).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hr₁.le)
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hr₁.le ENNReal.ofReal_ne_top).ne
        hKH_c.measure_lt_top.ne))
  have hF₂_lt : ∀ q, F₂ q < ∞ := fun q ↦ (hF_bound ψ₂ hψ₂_nn hψ₂_supp hψ₂_le hr₂ q).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hr₂.le)
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hr₂.le ENNReal.ofReal_ne_top).ne
        hKH_c.measure_lt_top.ne))
  let G₁ : G ⧸ H → ℝ := fun q ↦ (F₁ q).toReal
  let G₂ : G ⧸ H → ℝ := fun q ↦ (F₂ q).toReal
  have hG₁_m : Measurable G₁ := hF₁_m.ennreal_toReal
  have hG₂_m : Measurable G₂ := hF₂_m.ennreal_toReal
  have hG₁_nn : ∀ q, 0 ≤ G₁ q := fun _ ↦ ENNReal.toReal_nonneg
  have hG₂_nn : ∀ q, 0 ≤ G₂ q := fun _ ↦ ENNReal.toReal_nonneg
  have hG₁_eq : ∀ q, ENNReal.ofReal (G₁ q) = F₁ q := fun q ↦ ENNReal.ofReal_toReal (hF₁_lt q).ne
  have hG₂_eq : ∀ q, ENNReal.ofReal (G₂ q) = F₂ q := fun q ↦ ENNReal.ofReal_toReal (hF₂_lt q).ne
  let I (q q' : G ⧸ H) (h' : H) : ℝ≥0∞ :=
    ∫⁻ h₀ : H, ENNReal.ofReal (ψ₁ (s q * (h₀ : G)) *
      (ψ₂ ((s q * (h₀ : G))⁻¹ * (s q' * (h' : G))) *
        modularFun G ((s q * (h₀ : G))⁻¹ * (s q' * (h' : G))) ^ β)) ∂μH
  have hI_meas : ∀ q', Measurable (fun w : (G ⧸ H) × H ↦ I w.1 q' w.2) := fun q' ↦ by
    have harg1 : Measurable (fun p : H × ((G ⧸ H) × H) ↦ s p.2.1 * (p.1 : G)) :=
      (hs_m.comp (measurable_fst.comp measurable_snd)).mul
        (measurable_subtype_coe.comp measurable_fst)
    have harg2 : Measurable (fun p : H × ((G ⧸ H) × H) ↦
        (s p.2.1 * (p.1 : G))⁻¹ * (s q' * (p.2.2 : G))) :=
      harg1.inv.mul (measurable_const.mul (measurable_subtype_coe.comp
        (measurable_snd.comp measurable_snd)))
    exact (ENNReal.measurable_ofReal.comp ((hψ₁_m.comp harg1).mul ((hψ₂_m.comp harg2).mul
      ((measurable_modularFun.comp harg2).pow_const _)))).lintegral_prod_left'
  have hI_fiber : ∀ q q' : G ⧸ H,
      (∫⁻ h' : H, I q q' h' ^ p.toReal ∂μH) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (youngConst p₁ p₂ H) *
          (F₁ q * (F₂ (q⁻¹ * q') * ENNReal.ofReal (modularFun (G ⧸ H) (q⁻¹ * q') ^ β))) :=
    fun q q' ↦ by
      set z : G ⧸ H := q⁻¹ * q'
      have hω : π (s z) = π ((s q)⁻¹ * s q') := by rw [hs_eq, map_mul, map_inv, hs_eq, hs_eq]
      let ω : H := ⟨(s z)⁻¹ * ((s q)⁻¹ * s q'), mem_normal_of_mk'_eq H hω.symm⟩
      let f₁ : H → ℝ := fun u ↦ ψ₁ (s q * ((conjNormalAut H (s z)).symm u : G))
      let f₂ : H → ℝ := fun v ↦ ψ₂ (s z * (v : G))
      have hf₁_m : Measurable f₁ := hψ₁_m.comp (measurable_const.mul
        (measurable_subtype_coe.comp (conjNormalAut H (s z)).symm.continuous.measurable))
      have hf₂_m : Measurable f₂ :=
        hψ₂_m.comp (measurable_const.mul measurable_subtype_coe)
      have hf₁_nn : ∀ u, 0 ≤ f₁ u := fun _ ↦ hψ₁_nn _
      have hf₂_nn : ∀ v, 0 ≤ f₂ v := fun _ ↦ hψ₂_nn _
      let KH₁ : Set H := conjNormalAut H (s z) '' (((↑) : H → G) ⁻¹' ((s q)⁻¹ • K))
      have hKH₁_c : IsCompact KH₁ :=
        ((Topology.IsClosedEmbedding.subtypeVal hH).isCompact_preimage
          (hK.smul (s q)⁻¹)).image (conjNormalAut H (s z)).continuous
      have hI_eq : ∀ h' : H, I q q' h' =
          ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) *
            ‖twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ)) (fun v ↦ (f₂ v : ℂ)) (ω * h')‖ₑ :=
        fun h' ↦ by
          have hint : Integrable (fun u : H ↦ f₁ u * (f₂ (u⁻¹ * (ω * h')) *
              modularFun H (u⁻¹ * (ω * h')) ^ β)) μH :=
            integrable_twistedConv_of_compact_bdd μH hKH₁_c hM hf₁_m hf₂_m hf₁_nn hf₂_nn
              (fun u hu ↦ hψ₁_supp _ fun hm ↦ hu ⟨(conjNormalAut H (s z)).symm u,
                ⟨s q * ((conjNormalAut H (s z)).symm u : G), hm, by simp⟩, by simp⟩)
              (fun _ ↦ hψ₁_le _) (fun _ ↦ hψ₂_le _) (ω * h')
          rw [enorm_twistedConv_ofReal_eq_lintegral'' μH hf₁_nn hf₂_nn p₁ (ω * h') hint,
            ENNReal.ofReal_mul (hα_pos _).le, mul_assoc,
            ← lintegral_const_mul (f := fun u : H ↦ ENNReal.ofReal (f₁ u *
              (f₂ (u⁻¹ * (ω * h')) * modularFun H (u⁻¹ * (ω * h')) ^ β))) _
              (ENNReal.measurable_ofReal.comp ((hf₁_m.mul
                ((hf₂_m.comp (measurable_inv.mul_const _)).mul
                  ((measurable_modularFun.comp (measurable_inv.mul_const _)).pow_const _)))))]
          have hsub : I q q' h' = ENNReal.ofReal (α (s z)) *
              ∫⁻ u : H, ENNReal.ofReal (ψ₁ (s q * ((conjNormalAut H (s z)).symm u : G)) *
                (ψ₂ ((s q * ((conjNormalAut H (s z)).symm u : G))⁻¹ * (s q' * (h' : G))) *
                  modularFun G ((s q * ((conjNormalAut H (s z)).symm u : G))⁻¹ *
                    (s q' * (h' : G))) ^ β)) ∂μH := by
            let Φ : H → ℝ≥0∞ := fun h₀ ↦ ENNReal.ofReal (ψ₁ (s q * (h₀ : G)) *
              (ψ₂ ((s q * (h₀ : G))⁻¹ * (s q' * (h' : G))) *
                modularFun G ((s q * (h₀ : G))⁻¹ * (s q' * (h' : G))) ^ β))
            have hΦ : ∀ h₀ : H, Φ h₀ =
                (fun u : H ↦ Φ ((conjNormalAut H (s z)).symm u)) (conjNormalAut H (s z) h₀) :=
              fun h₀ ↦ by simp
            dsimp only [I]
            calc ∫⁻ h₀ : H, Φ h₀ ∂μH
                = ∫⁻ h₀ : H, (fun u : H ↦ Φ ((conjNormalAut H (s z)).symm u))
                    (conjNormalAut H (s z) h₀) ∂μH := lintegral_congr hΦ
              _ = ENNReal.ofReal (α (s z)) *
                    ∫⁻ u : H, Φ ((conjNormalAut H (s z)).symm u) ∂μH :=
                  hα_fwd (s z) (fun u : H ↦ Φ ((conjNormalAut H (s z)).symm u))
          rw [hsub]
          congr 1; refine lintegral_congr fun u ↦ ?_
          have harg : (s q * ((conjNormalAut H (s z)).symm u : G))⁻¹ * (s q' * (h' : G)) =
              s z * ((u⁻¹ * (ω * h') : H) : G) := by
            change (s q * (s z * (u : G) * (s z)⁻¹))⁻¹ * (s q' * (h' : G)) =
              s z * ((u : G)⁻¹ * (((s z)⁻¹ * ((s q)⁻¹ * s q')) * (h' : G)))
            group
          rw [harg, modularFun_mul, hmod_H,
            Real.mul_rpow (modularFun_nonneg _) (modularFun_nonneg _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (modularFun_nonneg _) _)]
          congr 1; dsimp only [f₁, f₂]; ring
      simp_rw [hI_eq]
      have hconv_m : Measurable (fun v : H ↦ ‖twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ))
          (fun v ↦ (f₂ v : ℂ)) v‖ₑ ^ p.toReal) :=
        ((measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hf₁_m)
          (Complex.measurable_ofReal.comp hf₂_m)).eNorm).pow_const _
      have hconv_m' : Measurable (fun h' : H ↦ ‖twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ))
          (fun v ↦ (f₂ v : ℂ)) (ω * h')‖ₑ ^ p.toReal) :=
        hconv_m.comp (measurable_const_mul ω)
      have hsh : ∫⁻ h' : H, (ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) *
          ‖twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ)) (fun v ↦ (f₂ v : ℂ)) (ω * h')‖ₑ) ^ p.toReal ∂μH =
          ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) ^ p.toReal *
            eLpNorm (twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ)) (fun v ↦ (f₂ v : ℂ)))
              p μH ^ p.toReal := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
        rw [lintegral_const_mul _ hconv_m']
        have hlin := lintegral_mul_left_eq_self (μ := μH)
          (fun v : H ↦
            ‖twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ)) (fun v ↦ (f₂ v : ℂ)) v‖ₑ ^ p.toReal) ω
        rw [hlin,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
            (measurable_twistedConv p₁
              (show Measurable (fun u : H ↦ (f₁ u : ℂ)) from Complex.measurable_ofReal.comp hf₁_m)
              (show Measurable (fun v : H ↦ (f₂ v : ℂ)) from
                Complex.measurable_ofReal.comp hf₂_m)).aestronglyMeasurable,
          one_div, ENNReal.rpow_inv_rpow hr.ne']
      rw [hsh, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
        ENNReal.rpow_rpow_inv hr.ne', ENNReal.rpow_rpow_inv hr.ne']
      have hf₁_lp : eLpNorm f₁ p₁ μH = ENNReal.ofReal (α (s z) ^ (-p₁.toReal⁻¹)) * F₁ q := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_left hp₁_top.ne
          hf₁_m.aestronglyMeasurable]
        have heq1 : (fun u : H ↦ ‖f₁ u‖ₑ ^ p₁.toReal) =
            fun u : H ↦ (fun h₀ : H ↦ ENNReal.ofReal (ψ₁ (s q * (h₀ : G))) ^ p₁.toReal)
              ((conjNormalAut H (s z)).symm u) := by
          ext u; simp [f₁, Real.eNorm_eq_ofReal (hψ₁_nn _)]
        rw [heq1, hα_bwd (s z) (fun h₀ : H ↦ ENNReal.ofReal (ψ₁ (s q * (h₀ : G))) ^ p₁.toReal),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (hα_pos _)),
          ← Real.rpow_neg_one (α (s z)), ← Real.rpow_mul (hα_pos _).le, neg_one_mul]
      have hf₂_lp : eLpNorm f₂ p₂ μH = F₂ z := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top.ne
          hf₂_m.aestronglyMeasurable, one_div]
        congr 2 with v; simp [f₂, Real.eNorm_eq_ofReal (hψ₂_nn _)]
      have hconv_le := eLpNorm_twistedConv_le_youngConst μH h
        (Complex.measurable_ofReal.comp hf₁_m) (Complex.measurable_ofReal.comp hf₂_m)
      dsimp only [Function.comp_def] at hconv_le
      rw [eLpNorm_ofReal_comp hf₁_m, eLpNorm_ofReal_comp hf₂_m, hf₁_lp, hf₂_lp] at hconv_le
      have hscal : ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) *
          ENNReal.ofReal (α (s z) ^ (-p₁.toReal⁻¹)) =
          ENNReal.ofReal (modularFun (G ⧸ H) z ^ β) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (hα_pos _).le
          (Real.rpow_nonneg (modularFun_nonneg _) _))]
        congr 1
        have h1 : α (s z) * modularFun G (s z) ^ β * α (s z) ^ (-p₁.toReal⁻¹) =
            (α (s z) * α (s z) ^ (-p₁.toReal⁻¹)) * modularFun G (s z) ^ β := by ring
        have h2 : α (s z) * α (s z) ^ (-p₁.toReal⁻¹) = α (s z) ^ β := by
          nth_rw 1 [← Real.rpow_one (α (s z))]
          rw [← Real.rpow_add (hα_pos _), ← sub_eq_add_neg, ← hβ_eq]
        rw [h1, h2, ← Real.mul_rpow (hα_pos _).le (modularFun_nonneg _), hα_eq (s z), hs_eq z,
          div_mul_cancel₀ _ (modularFun_ne_zero _)]
      calc ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) *
            eLpNorm (twistedConv p₁ μH (fun u ↦ (f₁ u : ℂ)) (fun v ↦ (f₂ v : ℂ))) p μH
          ≤ ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) *
              (ENNReal.ofReal (youngConst p₁ p₂ H) *
                (ENNReal.ofReal (α (s z) ^ (-p₁.toReal⁻¹)) * F₁ q) * F₂ z) := by gcongr
        _ = ENNReal.ofReal (youngConst p₁ p₂ H) *
              (F₁ q * (F₂ z * (ENNReal.ofReal (α (s z) * modularFun G (s z) ^ β) *
                ENNReal.ofReal (α (s z) ^ (-p₁.toReal⁻¹))))) := by ring
        _ = ENNReal.ofReal (youngConst p₁ p₂ H) *
              (F₁ q * (F₂ z * ENNReal.ofReal (modularFun (G ⧸ H) z ^ β))) := by rw [hscal]
  have hQ_bound : ∀ q' : G ⧸ H,
      (∫⁻ h' : H, (∫⁻ q : G ⧸ H, I q q' h' ∂μQ) ^ p.toReal ∂μH) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (youngConst p₁ p₂ H) *
          ‖twistedConv p₁ μQ (fun q ↦ (G₁ q : ℂ)) (fun q ↦ (G₂ q : ℂ)) q'‖ₑ := fun q' ↦ by
    have hmink := lintegral_rpow_lintegral_le (μ := μQ) (ν := μH) (F := fun w ↦ I w.1 q' w.2)
      hr_ge (hI_meas q')
    dsimp only at hmink
    have hrhs_m : Measurable (fun q : G ⧸ H ↦
        F₁ q * (F₂ (q⁻¹ * q') * ENNReal.ofReal (modularFun (G ⧸ H) (q⁻¹ * q') ^ β))) :=
      hF₁_m.mul ((hF₂_m.comp (measurable_inv.mul_const q')).mul
        (ENNReal.measurable_ofReal.comp ((measurable_modularFun.comp
          (measurable_inv.mul_const q')).pow_const _)))
    have hKQ_c : IsCompact (π '' K) := hK.image continuous_quotient_mk'
    set M₁ := ((ENNReal.ofReal M ^ p₁.toReal * μH KH) ^ p₁.toReal⁻¹).toReal
    set M₂ := ((ENNReal.ofReal M ^ p₂.toReal * μH KH) ^ p₂.toReal⁻¹).toReal
    have hM₁_nn : 0 ≤ M₁ := ENNReal.toReal_nonneg
    have hM₂_nn : 0 ≤ M₂ := ENNReal.toReal_nonneg
    have hG₁_supp : ∀ q ∉ π '' K, G₁ q = 0 := fun q hq ↦ by
      have h0 : F₁ q = 0 := by
        have hvan : ∀ h₀ : H, ψ₁ (s q * (h₀ : G)) = 0 := fun h₀ ↦ hψ₁_supp _ fun hm ↦ hq
          ⟨s q * (h₀ : G), hm, by rw [map_mul, hs_eq, (mk'_eq_one_iff H).mpr h₀.2, mul_one]⟩
        simp [F₁, hvan, hr₁]
      simp [G₁, h0]
    have hG₁_le : ∀ q, G₁ q ≤ max M₁ M₂ := fun q ↦ by
      have hlt : ENNReal.ofReal M ^ p₁.toReal * μH KH < ∞ :=
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr₁.le ENNReal.ofReal_ne_top)
          hKH_c.measure_lt_top
      exact (ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hr₁.le) hlt.ne).ne
        (hF_bound ψ₁ hψ₁_nn hψ₁_supp hψ₁_le hr₁ q)).trans (le_max_left M₁ M₂)
    have hG₂_le : ∀ q, G₂ q ≤ max M₁ M₂ := fun q ↦ by
      have hlt : ENNReal.ofReal M ^ p₂.toReal * μH KH < ∞ :=
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr₂.le ENNReal.ofReal_ne_top)
          hKH_c.measure_lt_top
      exact (ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hr₂.le) hlt.ne).ne
        (hF_bound ψ₂ hψ₂_nn hψ₂_supp hψ₂_le hr₂ q)).trans (le_max_right M₁ M₂)
    have hintQ := integrable_twistedConv_of_compact_bdd (p₁ := p₁) μQ hKQ_c
      (le_max_of_le_left hM₁_nn) hG₁_m hG₂_m hG₁_nn hG₂_nn hG₁_supp hG₁_le hG₂_le q'
    have hconvQ : ‖twistedConv p₁ μQ (fun q ↦ (G₁ q : ℂ)) (fun q ↦ (G₂ q : ℂ)) q'‖ₑ =
        ∫⁻ q : G ⧸ H, F₁ q * (F₂ (q⁻¹ * q') * ENNReal.ofReal (modularFun (G ⧸ H) (q⁻¹ * q') ^ β))
          ∂μQ := by
      rw [enorm_twistedConv_ofReal_eq_lintegral'' μQ hG₁_nn hG₂_nn p₁ q' hintQ]
      congr with q
      rw [ENNReal.ofReal_mul (hG₁_nn q), ENNReal.ofReal_mul (hG₂_nn _), hG₁_eq, hG₂_eq]
    exact (hmink.trans (lintegral_mono fun q ↦ hI_fiber q q')).trans_eq
      (by rw [lintegral_const_mul _ hrhs_m, hconvQ])
  have heLp_G₁ : eLpNorm G₁ p₁ μQ = eLpNorm ψ₁ p₁ μ' := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_left hp₁_top.ne hG₁_m.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_left hp₁_top.ne hψ₁_m.aestronglyMeasurable]
    congr 1
    have hprod_int : ∫⁻ g : G, ‖ψ₁ g‖ₑ ^ p₁.toReal ∂μ' =
        ∫⁻ q : G ⧸ H, ∫⁻ h₀ : H, ENNReal.ofReal (ψ₁ (s q * (h₀ : G))) ^ p₁.toReal ∂μH ∂μQ := by
      have hm_e : Measurable (fun p : (G ⧸ H) × H ↦ ‖ψ₁ (e p)‖ₑ ^ p₁.toReal) :=
        (hψ₁_m.eNorm.pow_const _).comp e.measurable
      rw [← he_mp.lintegral_comp_emb e.measurableEmbedding, lintegral_prod _ hm_e.aemeasurable]
      congr with q; congr with h₀; rw [he_apply, Real.eNorm_eq_ofReal (hψ₁_nn _)]
    rw [hprod_int]; congr with q
    rw [Real.eNorm_eq_ofReal (hG₁_nn q), hG₁_eq q, ENNReal.rpow_inv_rpow hr₁.ne']
  have heLp_G₂ : eLpNorm G₂ p₂ μQ = eLpNorm ψ₂ p₂ μ' := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top.ne
        hG₂_m.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top.ne
        hψ₂_m.aestronglyMeasurable]
    congr 1
    have hprod_int : ∫⁻ g : G, ‖ψ₂ g‖ₑ ^ p₂.toReal ∂μ' =
        ∫⁻ q : G ⧸ H, ∫⁻ v : H, ENNReal.ofReal (ψ₂ (s q * (v : G))) ^ p₂.toReal ∂μH ∂μQ := by
      have hm_e : Measurable (fun p : (G ⧸ H) × H ↦ ‖ψ₂ (e p)‖ₑ ^ p₂.toReal) :=
        (hψ₂_m.eNorm.pow_const _).comp e.measurable
      rw [← he_mp.lintegral_comp_emb e.measurableEmbedding, lintegral_prod _ hm_e.aemeasurable]
      congr with q; congr with v; rw [he_apply, Real.eNorm_eq_ofReal (hψ₂_nn _)]
    rw [hprod_int]; congr with q
    rw [Real.eNorm_eq_ofReal (hG₂_nn q), hG₂_eq q, ENNReal.rpow_inv_rpow hr₂.ne']
  have hmC : AEStronglyMeasurable
      (twistedConv p₁ μ' (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ))) μ' :=
    (measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hψ₁_m)
      (Complex.measurable_ofReal.comp hψ₂_m)).aestronglyMeasurable
  have hm_convQ : Measurable (twistedConv p₁ μQ (fun q ↦ (G₁ q : ℂ)) (fun q ↦ (G₂ q : ℂ))) :=
    measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hG₁_m)
      (Complex.measurable_ofReal.comp hG₂_m)
  have hpow : eLpNorm (twistedConv p₁ μ' (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ))) p μ' ^
      p.toReal ≤
      (ENNReal.ofReal (youngConst p₁ p₂ H) *
        eLpNorm (twistedConv p₁ μQ (fun q ↦ (G₁ q : ℂ)) (fun q ↦ (G₂ q : ℂ))) p μQ) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hmC, one_div,
      ENNReal.rpow_inv_rpow hr.ne']
    have hpt : ∀ z : G, ‖twistedConv p₁ μ' (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ)) z‖ₑ =
        ∫⁻ g : G, ENNReal.ofReal (ψ₁ g * (ψ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ β)) ∂μ' :=
      fun z ↦ enorm_twistedConv_ofReal_eq_lintegral'' μ' hψ₁_nn hψ₂_nn p₁ z
        (integrable_twistedConv_of_compact_bdd μ' hK hM hψ₁_m hψ₂_m hψ₁_nn hψ₂_nn
          hψ₁_supp hψ₁_le hψ₂_le z)
    simp_rw [hpt]
    have hprod_G : ∫⁻ z : G, (∫⁻ g : G, ENNReal.ofReal (ψ₁ g *
          (ψ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ β)) ∂μ') ^ p.toReal ∂μ' =
        ∫⁻ q' : G ⧸ H, ∫⁻ h' : H, (∫⁻ q : G ⧸ H, I q q' h' ∂μQ) ^ p.toReal ∂μH ∂μQ := by
      have hm_outer : Measurable (fun z : G ↦ (∫⁻ g : G, ENNReal.ofReal (ψ₁ g *
          (ψ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ β)) ∂μ') ^ p.toReal) :=
        ((ENNReal.measurable_ofReal.comp ((hψ₁_m.comp measurable_fst).mul
          ((hψ₂_m.comp (measurable_fst.inv.mul measurable_snd)).mul
            ((measurable_modularFun.comp
              (measurable_fst.inv.mul measurable_snd)).pow_const _)))).lintegral_prod_left'
          ).pow_const _
      have hm_outer_e : Measurable (fun p₀ : (G ⧸ H) × H ↦ (∫⁻ g : G, ENNReal.ofReal (ψ₁ g *
          (ψ₂ (g⁻¹ * e p₀) * modularFun G (g⁻¹ * e p₀) ^ β)) ∂μ') ^ p.toReal) :=
        hm_outer.comp e.measurable
      rw [← he_mp.lintegral_comp_emb e.measurableEmbedding,
        lintegral_prod _ hm_outer_e.aemeasurable]
      congr with q'; congr with h'; congr 1
      rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]
      have hm_in : Measurable (fun p₀ : (G ⧸ H) × H ↦ ENNReal.ofReal (ψ₁ (e p₀) *
          (ψ₂ ((e p₀)⁻¹ * e (q', h')) * modularFun G ((e p₀)⁻¹ * e (q', h')) ^ β))) :=
        ENNReal.measurable_ofReal.comp ((hψ₁_m.comp e.measurable).mul
          ((hψ₂_m.comp (e.measurable.inv.mul_const _)).mul
            ((measurable_modularFun.comp (e.measurable.inv.mul_const _)).pow_const _)))
      rw [lintegral_prod _ hm_in.aemeasurable]
      congr with q; congr with h₀; simp [he_apply]
    rw [hprod_G, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hm_convQ.aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ hr.le, one_div, ENNReal.rpow_inv_rpow hr.ne',
      ← lintegral_const_mul _ (hm_convQ.eNorm.pow_const _)]
    refine lintegral_mono fun q' ↦ ?_
    have hq_pow := ENNReal.rpow_le_rpow (hQ_bound q') hr.le
    rw [one_div, ENNReal.rpow_inv_rpow hr.ne', ENNReal.mul_rpow_of_nonneg _ _ hr.le] at hq_pow
    exact hq_pow
  have h1 := (ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hr.le)).trans_eq
    (by rw [ENNReal.rpow_rpow_inv hr.ne'])
  rw [ENNReal.rpow_rpow_inv hr.ne'] at h1
  have hQ_young := eLpNorm_twistedConv_le_youngConst μQ h
    (Complex.measurable_ofReal.comp hG₁_m) (Complex.measurable_ofReal.comp hG₂_m)
  dsimp only [Function.comp_def] at hQ_young
  rw [eLpNorm_ofReal_comp hG₁_m, eLpNorm_ofReal_comp hG₂_m, heLp_G₁, heLp_G₂] at hQ_young
  calc eLpNorm (twistedConv p₁ μ' (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ))) p μ'
      ≤ ENNReal.ofReal (youngConst p₁ p₂ H) *
          eLpNorm (twistedConv p₁ μQ (fun q ↦ (G₁ q : ℂ)) (fun q ↦ (G₂ q : ℂ))) p μQ := h1
    _ ≤ ENNReal.ofReal (youngConst p₁ p₂ H) *
          (ENNReal.ofReal (youngConst p₁ p₂ (G ⧸ H)) *
            eLpNorm ψ₁ p₁ μ' * eLpNorm ψ₂ p₂ μ') := by gcongr
    _ = ENNReal.ofReal (youngConst p₁ p₂ H * youngConst p₁ p₂ (G ⧸ H)) *
          eLpNorm ψ₁ p₁ μ' * eLpNorm ψ₂ p₂ μ' := by
        rw [ENNReal.ofReal_mul (youngConst_nonneg p₁ p₂ H)]; ring

/-- **Normal-Quotient Product Inequality** (`eq:Young-product-normal`): for any closed normal
subgroup $H \trianglelefteq G$ of a second-countable locally compact Hausdorff Borel group $G$
and any admissible Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; G) \le Y(p_1, p_2; H) Y(p_1, p_2; G / H)$. -/
theorem youngConst_le_mul_quotient {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : LocallyCompactSpace H := hH.locallyCompactSpace
    let _ : LocallyCompactSpace (G ⧸ H) := locallyCompactSpace_quotientGroup H
    let _ : BorelSpace (G ⧸ H) := borelSpace_quotientGroup H hH
    youngConst p₁ p₂ G ≤ youngConst p₁ p₂ H * youngConst p₁ p₂ (G ⧸ H) := by
  have _ : LocallyCompactSpace H := hH.locallyCompactSpace
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : T2Space (G ⧸ H) := t2Space_quotientGroup H hH
  have _ : LocallyCompactSpace (G ⧸ H) := locallyCompactSpace_quotientGroup H
  have _ : SecondCountableTopology (G ⧸ H) := secondCountableTopology_quotientGroup H
  have _ : BorelSpace (G ⧸ H) := borelSpace_quotientGroup H hH
  dsimp only
  by_cases hb : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1
  · rw [youngConst_eq_one_of_boundary (G := G) h hb,
      youngConst_eq_one_of_boundary (G := H) h hb,
      youngConst_eq_one_of_boundary (G := G ⧸ H) h hb, mul_one]
  obtain ⟨_, hp₁_top, _, hp₂_top, hp, hp_top⟩ := h.interior_of_not_boundary hb
  set p := youngTargetExp p₁ p₂
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  let π := QuotientGroup.mk' H
  obtain ⟨s, hs_b⟩ := exists_isBorelRightInverse_of_isOpenMap
    (q := π) continuous_quotient_mk' QuotientGroup.isOpenQuotientMap_mk.isOpenMap
    (QuotientGroup.mk'_surjective H)
  have hs_m : Measurable s := hs_b.measurable
  have hs_eq : ∀ q, π (s q) = q := hs_b.apply_eq
  let e : (G ⧸ H) × H ≃ᵐ G :=
    { toFun := fun p ↦ s p.1 * (p.2 : G)
      invFun := fun g ↦ (π g, ⟨(s (π g))⁻¹ * g, mem_normal_of_mk'_eq H (hs_eq (π g)).symm⟩)
      left_inv := fun ⟨q, h₀⟩ ↦ by
        have hq : π (s q * (h₀ : G)) = q := by
          rw [map_mul, hs_eq, (mk'_eq_one_iff H).mpr h₀.2, mul_one]
        ext
        · exact hq
        · change (s (π (s q * (h₀ : G))))⁻¹ * (s q * (h₀ : G)) = (h₀ : G)
          rw [hq]; simp
      right_inv := fun g ↦ by simp
      measurable_toFun :=
        (hs_m.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
      measurable_invFun :=
        (continuous_quotient_mk'.measurable).prodMk
          (((hs_m.comp continuous_quotient_mk'.measurable).inv.mul
            measurable_id).subtype_mk) }
  let μQ : Measure (G ⧸ H) := Measure.haar
  let μH : Measure H := Measure.haar
  let μ' : Measure G := (μQ.prod μH).map e
  have _ : μ'.IsHaarMeasure := isHaarMeasure_normal_prod_equiv H hH s hs_m hs_eq
  have he_mp : MeasurePreserving e (μQ.prod μH) μ' := ⟨e.measurable, rfl⟩
  let α (g : G) : ℝ :=
    (Measure.haarScalarFactor (μH.map (conjNormalAut H g)) μH : ℝ)
  have hα_pos : ∀ g : G, 0 < α g := fun g ↦
    NNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _)
  have hα_fwd : ∀ (g : G) (f : H → ℝ≥0∞),
      ∫⁻ h₀ : H, f (conjNormalAut H g h₀) ∂μH = ENNReal.ofReal (α g) * ∫⁻ h₀ : H, f h₀ ∂μH :=
    fun g f ↦ by
      let cg := conjNormalAut H g
      let ν : Measure H := μH.map cg
      have h_eq : ν = Measure.haarScalarFactor ν μH • μH :=
        Measure.isMulLeftInvariant_eq_smul ν μH
      have he_m : MeasurableEmbedding cg := cg.toHomeomorph.measurableEmbedding
      calc ∫⁻ h₀ : H, f (cg h₀) ∂μH
          = ∫⁻ h₀ : H, f h₀ ∂ν := (he_m.lintegral_map f).symm
        _ = ∫⁻ h₀ : H, f h₀ ∂(Measure.haarScalarFactor ν μH • μH) := by
            conv_lhs => rw [h_eq]
        _ = ENNReal.ofReal (α g) * ∫⁻ h₀ : H, f h₀ ∂μH := by
            rw [lintegral_smul_measure]
            change (Measure.haarScalarFactor ν μH : ℝ≥0∞) * ∫⁻ h₀ : H, f h₀ ∂μH = _
            rw [ENNReal.ofReal_coe_nnreal]
  have hα_bwd : ∀ (g : G) (f : H → ℝ≥0∞),
      ∫⁻ h₀ : H, f ((conjNormalAut H g).symm h₀) ∂μH =
        ENNReal.ofReal (α g)⁻¹ * ∫⁻ h₀ : H, f h₀ ∂μH := fun g f ↦ by
    have h1 := hα_fwd g (fun h₀ ↦ f ((conjNormalAut H g).symm h₀))
    simp only [ContinuousMulEquiv.symm_apply_apply] at h1
    have heq := congrArg (ENNReal.ofReal (α g)⁻¹ * ·) h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hα_pos g).le),
      inv_mul_cancel₀ (hα_pos g).ne', ENNReal.ofReal_one, one_mul] at heq
    exact heq.symm
  have hα_eq : ∀ g : G, α g = modularFun (G ⧸ H) (π g) / modularFun G g := fun g ↦ by
    obtain ⟨K₀, hK₀_c, hK₀_n⟩ := exists_compact_mem_nhds (1 : G)
    let f : G → ℝ≥0∞ := K₀.indicator 1
    have hf_m : Measurable f := measurable_const.indicator hK₀_c.isClosed.measurableSet
    have hf_pos : 0 < ∫⁻ x : G, f x ∂μ' := by
      rw [lintegral_indicator_one hK₀_c.isClosed.measurableSet]
      exact (isOpen_interior.measure_pos μ' ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_n⟩).trans_le
        (measure_mono interior_subset)
    have hf_lt : ∫⁻ x : G, f x ∂μ' < ∞ := by
      rw [lintegral_indicator_one hK₀_c.isClosed.measurableSet]; exact hK₀_c.measure_lt_top
    have hlhs : ∫⁻ x : G, f (x * g) ∂μ' =
        ENNReal.ofReal (modularFun G g)⁻¹ * ∫⁻ x : G, f x ∂μ' :=
      lintegral_mul_right_eq_div_modularFun f g
    have hrhs : ∫⁻ x : G, f (x * g) ∂μ' =
        ENNReal.ofReal (α g * (modularFun (G ⧸ H) (π g))⁻¹) * ∫⁻ x : G, f x ∂μ' := by
      have hm_e : Measurable (fun p : (G ⧸ H) × H ↦ f (e p)) := hf_m.comp e.measurable
      have hm_eg : Measurable (fun p : (G ⧸ H) × H ↦ f (e p * g)) :=
        (hf_m.comp (measurable_mul_const g)).comp e.measurable
      have hf_prod : ∫⁻ x : G, f x ∂μ' =
          ∫⁻ q : G ⧸ H, ∫⁻ h₀ : H, f (s q * (h₀ : G)) ∂μH ∂μQ := by
        rw [← he_mp.lintegral_comp_emb e.measurableEmbedding, lintegral_prod _ hm_e.aemeasurable]
        rfl
      rw [← he_mp.lintegral_comp_emb e.measurableEmbedding, lintegral_prod _ hm_eg.aemeasurable]
      have hinner : ∀ q : G ⧸ H,
          ∫⁻ h₀ : H, f (e (q, h₀) * g) ∂μH =
            ENNReal.ofReal (α g) * ∫⁻ h₀ : H, f (s (q * π g) * (h₀ : G)) ∂μH := fun q ↦ by
        have hc : π (s q * g) = π (s (q * π g)) := by rw [map_mul, hs_eq, hs_eq]
        let b : H := ⟨(s (q * π g))⁻¹ * (s q * g), mem_normal_of_mk'_eq H hc⟩
        have heq : (fun h₀ : H ↦ f (e (q, h₀) * g)) =
            fun h₀ : H ↦ f (s (q * π g) * ((b * conjNormalAut H g h₀ : H) : G)) := by
          ext h₀
          change f (s q * (h₀ : G) * g) =
            f (s (q * π g) * (((s (q * π g))⁻¹ * (s q * g)) * (g⁻¹ * (h₀ : G) * g)))
          congr 1; group
        have hfwd := hα_fwd g (fun u : H ↦ f (s (q * π g) * ((b * u : H) : G)))
        rw [heq, hfwd]
        congr 1; exact lintegral_mul_left_eq_self (fun u : H ↦ f (s (q * π g) * (u : G))) b
      simp_rw [hinner]
      have hq_m : Measurable (fun q : G ⧸ H ↦ ∫⁻ h₀ : H, f (s q * (h₀ : G)) ∂μH) :=
        (hf_m.comp ((hs_m.comp measurable_fst).mul
          (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
      have hq_m' : Measurable (fun q : G ⧸ H ↦ ∫⁻ h₀ : H, f (s (q * π g) * (h₀ : G)) ∂μH) :=
        hq_m.comp (measurable_mul_const (π g))
      have hq_shift := lintegral_mul_right_eq_div_modularFun (μ := μQ)
        (fun q : G ⧸ H ↦ ∫⁻ h₀ : H, f (s q * (h₀ : G)) ∂μH) (π g)
      rw [lintegral_const_mul _ hq_m', hq_shift, ← hf_prod, ← mul_assoc,
        ← ENNReal.ofReal_mul (hα_pos g).le]
    have hmul := (ENNReal.mul_left_inj hf_pos.ne' hf_lt.ne).mp (hlhs.symm.trans hrhs)
    have hlin := (ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.mpr (modularFun_nonneg g))
      (mul_nonneg (hα_pos g).le (inv_nonneg.mpr (modularFun_nonneg _)))).mp hmul
    calc α g
        = (α g * (modularFun (G ⧸ H) (π g))⁻¹) * modularFun (G ⧸ H) (π g) := by
          rw [mul_assoc, inv_mul_cancel₀ (modularFun_ne_zero _), mul_one]
      _ = (modularFun G g)⁻¹ * modularFun (G ⧸ H) (π g) := by rw [← hlin]
      _ = modularFun (G ⧸ H) (π g) / modularFun G g := by
          rw [mul_comm, ← div_eq_mul_inv]
  have hmod_H : ∀ h₀ : H, modularFun G (h₀ : G) = modularFun H h₀ := fun h₀ ↦ by
    obtain ⟨KH, hKH_c, hKH_n⟩ := exists_compact_mem_nhds (1 : H)
    let fH : H → ℝ≥0∞ := KH.indicator 1
    have hfH_pos : 0 < ∫⁻ u : H, fH u ∂μH := by
      rw [lintegral_indicator_one hKH_c.isClosed.measurableSet]
      exact (isOpen_interior.measure_pos μH ⟨1, mem_interior_iff_mem_nhds.mpr hKH_n⟩).trans_le
        (measure_mono interior_subset)
    have hfH_lt : ∫⁻ u : H, fH u ∂μH < ∞ := by
      rw [lintegral_indicator_one hKH_c.isClosed.measurableSet]; exact hKH_c.measure_lt_top
    have h1 : ∫⁻ u : H, fH (conjNormalAut H (h₀ : G) u) ∂μH =
        ENNReal.ofReal (modularFun H h₀)⁻¹ * ∫⁻ u : H, fH u ∂μH := by
      have heq : (fun u : H ↦ fH (conjNormalAut H (h₀ : G) u)) =
          fun u : H ↦ fH (h₀⁻¹ * (u * h₀)) := by
        ext u; congr 1; apply Subtype.ext
        change (h₀ : G)⁻¹ * (u : G) * (h₀ : G) = (h₀ : G)⁻¹ * ((u : G) * (h₀ : G))
        rw [mul_assoc]
      rw [heq, lintegral_mul_right_eq_div_modularFun (fun u : H ↦ fH (h₀⁻¹ * u)) h₀,
        lintegral_mul_left_eq_self fH h₀⁻¹]
    have h2 := (hα_fwd (h₀ : G) fH).symm.trans h1
    have hmul := (ENNReal.mul_left_inj hfH_pos.ne' hfH_lt.ne).mp h2
    have hlin := (ENNReal.ofReal_eq_ofReal_iff (hα_pos _).le
      (inv_nonneg.mpr (modularFun_nonneg _))).mp hmul
    have hπ1 : π (h₀ : G) = 1 := (mk'_eq_one_iff H).mpr h₀.2
    have h3 := hα_eq (h₀ : G)
    rw [hlin, hπ1, modularFun_one, one_div] at h3
    exact inv_inj.mp h3.symm
  refine (youngConst_le_iff_nonneg μ' h
    (mul_nonneg (youngConst_nonneg p₁ p₂ H) (youngConst_nonneg p₁ p₂ (G ⧸ H)))).mpr
    fun φ₁ φ₂ hφ₁ hφ₂ hφ₁_nn hφ₂_nn ↦ ?_
  set α₁ := (holderConj p₁)⁻¹.toReal
  let C := CompactExhaustion.choice G
  let tr (φ : G → ℝ) (n : ℕ) (g : G) : ℝ := (C n).indicator (fun x ↦ min (φ x) n) g
  have htr_m : ∀ {φ : G → ℝ}, Measurable φ → ∀ n, Measurable (tr φ n) := fun hφ n ↦
    (hφ.min measurable_const).indicator (C.isCompact n).isClosed.measurableSet
  have htr_nn : ∀ {φ : G → ℝ}, (∀ g, 0 ≤ φ g) → ∀ n g, 0 ≤ tr φ n g := fun hnn n g ↦
    indicator_nonneg (fun x _ ↦ le_min (hnn x) (Nat.cast_nonneg n)) g
  have htr_le : ∀ {φ : G → ℝ}, (∀ g, 0 ≤ φ g) → ∀ n g, tr φ n g ≤ φ g := fun hnn n g ↦ by
    by_cases hg : g ∈ C n <;> simp [tr, hg, hnn g]
  have htr_mono : ∀ {φ : G → ℝ}, (∀ g, 0 ≤ φ g) → ∀ g, Monotone (fun n ↦ tr φ n g) :=
    fun hnn g i j hij ↦ by
      by_cases hg : g ∈ C i
      · simp [tr, hg, C.subset hij hg, min_le_min_left _ (Nat.cast_le.mpr hij)]
      · simp [tr, hg, htr_nn hnn j g]
  let K (z : G) : ℝ≥0∞ :=
    ∫⁻ g : G, ENNReal.ofReal (φ₁ g * (φ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α₁)) ∂μ'
  let Kn (n : ℕ) (z : G) : ℝ≥0∞ := ∫⁻ g : G,
    ENNReal.ofReal (tr φ₁ n g * (tr φ₂ n (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α₁)) ∂μ'
  have hfn_mono : ∀ z g, Monotone (fun n ↦
      ENNReal.ofReal (tr φ₁ n g * (tr φ₂ n (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α₁))) :=
    fun z g i j hij ↦ ENNReal.ofReal_le_ofReal (mul_le_mul (htr_mono hφ₁_nn g hij)
      (mul_le_mul (htr_mono hφ₂_nn _ hij) le_rfl (Real.rpow_nonneg (modularFun_nonneg _) _)
        (htr_nn hφ₂_nn j _)) (mul_nonneg (htr_nn hφ₂_nn i _)
          (Real.rpow_nonneg (modularFun_nonneg _) _)) (htr_nn hφ₁_nn j g))
  have hfn_m : ∀ n z, Measurable (fun g : G ↦
      ENNReal.ofReal (tr φ₁ n g * (tr φ₂ n (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α₁))) :=
    fun n z ↦ ENNReal.measurable_ofReal.comp ((htr_m hφ₁ n).mul
      (((htr_m hφ₂ n).comp (measurable_inv.mul_const z)).mul
        ((measurable_modularFun.comp (measurable_inv.mul_const z)).pow_const _)))
  have hKn_eq : ∀ n z, Kn n z =
      ‖twistedConv p₁ μ' (fun g ↦ (tr φ₁ n g : ℂ)) (fun g ↦ (tr φ₂ n g : ℂ)) z‖ₑ := fun n z ↦
    (enorm_twistedConv_ofReal_eq_lintegral'' μ' (htr_nn hφ₁_nn n) (htr_nn hφ₂_nn n) p₁ z
      (integrable_twistedConv_of_compact_bdd μ' (C.isCompact n) (Nat.cast_nonneg n)
        (htr_m hφ₁ n) (htr_m hφ₂ n) (htr_nn hφ₁_nn n) (htr_nn hφ₂_nn n)
        (fun g hg ↦ by simp [tr, hg]) (fun g ↦ by by_cases hg : g ∈ C n <;> simp [tr, hg])
        (fun g ↦ by by_cases hg : g ∈ C n <;> simp [tr, hg]) z)).symm
  have hKn_sup : ∀ z, (⨆ n, Kn n z) = K z := fun z ↦ by
    dsimp only [Kn, K]
    rw [← lintegral_iSup (fun n ↦ hfn_m n z) (fun i j hij g ↦ hfn_mono z g hij)]; congr with g
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (mul_le_mul (htr_le hφ₁_nn n g)
      (mul_le_mul (htr_le hφ₂_nn n _) le_rfl (Real.rpow_nonneg (modularFun_nonneg _) _) (hφ₂_nn _))
      (mul_nonneg (htr_nn hφ₂_nn n _) (Real.rpow_nonneg (modularFun_nonneg _) _)) (hφ₁_nn g))) ?_
    rcases C.exists_mem g with ⟨n₀, hn₀⟩; rcases C.exists_mem (g⁻¹ * z) with ⟨n₁, hn₁⟩
    rcases exists_nat_ge (φ₁ g) with ⟨n₂, hn₂⟩; rcases exists_nat_ge (φ₂ (g⁻¹ * z)) with ⟨n₃, hn₃⟩
    let m := max (max n₀ n₁) (max n₂ n₃); refine le_iSup_of_le m (le_of_eq ?_)
    have hm₀ : g ∈ C m := C.subset ((le_max_left n₀ n₁).trans (le_max_left _ _)) hn₀
    have hm₁ : g⁻¹ * z ∈ C m := C.subset ((le_max_right n₀ n₁).trans (le_max_left _ _)) hn₁
    have hm₂ : φ₁ g ≤ m :=
      hn₂.trans (Nat.cast_le.mpr ((le_max_left n₂ n₃).trans (le_max_right _ _)))
    have hm₃ : φ₂ (g⁻¹ * z) ≤ m :=
      hn₃.trans (Nat.cast_le.mpr ((le_max_right n₂ n₃).trans (le_max_right _ _)))
    dsimp only [tr]
    rw [indicator_of_mem hm₀, indicator_of_mem hm₁, min_eq_left hm₂, min_eq_left hm₃]
  have hKn_m : ∀ n, Measurable (fun z ↦ Kn n z ^ p.toReal) := fun n ↦
    ((ENNReal.measurable_ofReal.comp (((htr_m hφ₁ n).comp measurable_fst).mul
      (((htr_m hφ₂ n).comp (measurable_fst.inv.mul measurable_snd)).mul
        ((measurable_modularFun.comp
          (measurable_fst.inv.mul measurable_snd)).pow_const _)))).lintegral_prod_left'
      ).pow_const _
  have hmC : AEStronglyMeasurable
      (twistedConv p₁ μ' (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))) μ' :=
    (measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hφ₁)
      (Complex.measurable_ofReal.comp hφ₂)).aestronglyMeasurable
  have hpow : eLpNorm (twistedConv p₁ μ' (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))) p μ' ^
      p.toReal ≤
      (ENNReal.ofReal (youngConst p₁ p₂ H * youngConst p₁ p₂ (G ⧸ H)) *
        eLpNorm φ₁ p₁ μ' * eLpNorm φ₂ p₂ μ') ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hmC, one_div,
      ENNReal.rpow_inv_rpow hr.ne']
    have hK_bound : ∫⁻ z : G,
        ‖twistedConv p₁ μ' (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)) z‖ₑ ^ p.toReal ∂μ' ≤
        ∫⁻ z : G, K z ^ p.toReal ∂μ' := by
      refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hr.le
      rw [twistedConv_apply]; refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      congr with g
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hφ₁_nn g) (mul_nonneg (hφ₂_nn _)
          (Real.rpow_nonneg (modularFun_nonneg _) _)))]
    refine hK_bound.trans ?_
    rw [show (fun z ↦ K z ^ p.toReal) = fun z ↦ ⨆ n, Kn n z ^ p.toReal by
        ext z; rw [← hKn_sup z, ENNReal.iSup_rpow_of_pos hr],
      lintegral_iSup hKn_m
        (fun i j hij z ↦ ENNReal.rpow_le_rpow (lintegral_mono fun g ↦ hfn_mono z g hij) hr.le)]
    refine iSup_le fun n ↦ ?_
    have hm₁C : Measurable (fun g ↦ (tr φ₁ n g : ℂ)) := Complex.measurable_ofReal.comp (htr_m hφ₁ n)
    have hm₂C : Measurable (fun g ↦ (tr φ₂ n g : ℂ)) := Complex.measurable_ofReal.comp (htr_m hφ₂ n)
    rw [show ∫⁻ z : G, Kn n z ^ p.toReal ∂μ' =
        eLpNorm (twistedConv p₁ μ' (fun g ↦ (tr φ₁ n g : ℂ)) (fun g ↦ (tr φ₂ n g : ℂ)))
          p μ' ^ p.toReal by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
        (measurable_twistedConv p₁ hm₁C hm₂C).aestronglyMeasurable,
        one_div, ENNReal.rpow_inv_rpow hr.ne']
      congr with z; congr 1; exact hKn_eq n z]
    have htr_bound := youngConst_le_mul_quotient_compact_bdd H hH s hs_m hs_eq e
      (fun _ _ ↦ rfl) μQ μH μ' rfl α hα_pos hα_fwd hα_bwd hα_eq hmod_H h
      hp₁_top hp₂_top hp hp_top (C.isCompact n) (Nat.cast_nonneg n)
      (htr_m hφ₁ n) (htr_m hφ₂ n) (htr_nn hφ₁_nn n) (htr_nn hφ₂_nn n)
      (fun g hg ↦ by simp [tr, hg]) (fun g hg ↦ by simp [tr, hg])
      (fun g ↦ by by_cases hg : g ∈ C n <;> simp [tr, hg])
      (fun g ↦ by by_cases hg : g ∈ C n <;> simp [tr, hg])
    have hn₁ : eLpNorm (tr φ₁ n) p₁ μ' ≤ eLpNorm φ₁ p₁ μ' :=
      eLpNorm_mono_real (htr_m hφ₁ n).aestronglyMeasurable fun g ↦
        (Real.norm_of_nonneg (htr_nn hφ₁_nn n g)).trans_le (htr_le hφ₁_nn n g)
    have hn₂ : eLpNorm (tr φ₂ n) p₂ μ' ≤ eLpNorm φ₂ p₂ μ' :=
      eLpNorm_mono_real (htr_m hφ₂ n).aestronglyMeasurable fun g ↦
        (Real.norm_of_nonneg (htr_nn hφ₂_nn n g)).trans_le (htr_le hφ₂_nn n g)
    refine ENNReal.rpow_le_rpow (htr_bound.trans ?_) hr.le
    gcongr
  have hres := ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hr.le)
  rwa [ENNReal.rpow_rpow_inv hr.ne', ENNReal.rpow_rpow_inv hr.ne'] at hres

end NormalQuotientProduct

/-! ### Fact 2.3: Beckner's Sharp Constants on $\mathbb{R}^n$ and $\mathbb{R}$ -/

section BecknerFact

/-- Beckner's factor $B(p)$ from Fact 2.3: $p^{1/p} / (p')^{1/p'}$ for $1 < p < \infty$, and $1$
at $p = 1, \infty$. -/
noncomputable def becknerB (p : ℝ≥0∞) : ℝ := becknerFactor p

/-- Definitional unfolding of `becknerB`. -/
theorem becknerB_def (p : ℝ≥0∞) : becknerB p = becknerFactor p := by rfl

/-- At $p = 1$, `becknerB 1 = 1`. -/
@[simp] theorem becknerB_one : becknerB 1 = 1 := becknerFactor_one

/-- At $p = \infty$, `becknerB ∞ = 1`. -/
@[simp] theorem becknerB_top : becknerB ∞ = 1 := becknerFactor_top

/-- Explicit formula for `becknerB p` on the interior $1 < p < \infty$:
$B(p) = p^{1/p} / (p')^{1/p'}$. -/
theorem becknerB_of_interior {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ∞) :
    becknerB p =
      p.toReal ^ (1 / p.toReal) / (holderConj p).toReal ^ (1 / (holderConj p).toReal) := by
  have hnot : ¬ (p ≤ 1 ∨ p = ∞) := by
    rintro (hle | rfl); exacts [not_lt_of_ge hle hp₁, lt_irrefl ∞ hp_top]
  have hp_inv_lt : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp₁
  have hr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top.ne).mpr hp₁
  have hconj_tr : (holderConj p).toReal = p.toReal / (p.toReal - 1) := by
    rw [holderConj_def, ENNReal.toReal_inv,
      ENNReal.toReal_sub_of_le hp_inv_lt.le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv]
    field_simp [(zero_lt_one.trans hr1).ne', (sub_pos.mpr hr1).ne']
  rw [becknerB_def, becknerFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hconj_tr]

private lemma eLpNorm_twistedConv_multiplicative_euclidean {n : ℕ} {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂)
    {φ₁ φ₂ : Multiplicative (EuclideanSpace ℝ (Fin n)) → ℂ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    let E := EuclideanSpace ℝ (Fin n)
    let μ : Measure (Multiplicative E) := (volume : Measure E)
    eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ ≤
      ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ n) *
        eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure (Multiplicative E) := (volume : Measure E)
  have _ : μ.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure E)
  let ψ₁ : E → ℂ := fun x ↦ φ₁ (Multiplicative.ofAdd x)
  let ψ₂ : E → ℂ := fun x ↦ φ₂ (Multiplicative.ofAdd x)
  have hψ₁ : Measurable ψ₁ := hφ₁
  have hψ₂ : Measurable ψ₂ := hφ₂
  have hconv : twistedConv p₁ μ φ₁ φ₂ =
      fun x : Multiplicative E ↦ ∫ y : E, ψ₁ y * ψ₂ (x.toAdd - y) ∂(volume : Measure E) := by
    ext x; rw [twistedConv_apply]
    change (∫ g : Multiplicative E, φ₁ g * (φ₂ (g⁻¹ * x) *
        ((modularFun (Multiplicative E) (g⁻¹ * x) ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))
        ∂(volume : Measure E)) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun y : E ↦ ?_)
    let g : Multiplicative E := Multiplicative.ofAdd y
    have hmod : modularFun (Multiplicative E) (g⁻¹ * x) = 1 :=
      modularFun_eq_one_of_commGroup (g⁻¹ * x)
    have hxy : g⁻¹ * x = Multiplicative.ofAdd (x.toAdd - y) := by
      change Multiplicative.ofAdd (-y + x.toAdd) = Multiplicative.ofAdd (x.toAdd - y)
      rw [sub_eq_add_neg, add_comm]
    change φ₁ g * (φ₂ (g⁻¹ * x) *
        ((modularFun (Multiplicative E) (g⁻¹ * x) ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ)) =
      ψ₁ y * ψ₂ (x.toAdd - y)
    rw [hmod, Real.one_rpow, Complex.ofReal_one, mul_one, hxy]
  have hle := eLpNorm_conv_le_becknerEuclideanYoungConst_of_isAddHaarMeasure
    (μ := (volume : Measure E)) h.one_le_left h.one_le_right h.one_le_inv_add_inv hψ₁ hψ₂
  rw [finrank_euclideanSpace_fin] at hle
  rw [hconv, youngTargetExp_def]
  exact hle

/-- **Fact 2.3** (`fact:Beckner`) for `Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
theorem youngConst_multiplicative_euclidean {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) (n : ℕ) :
    youngConst p₁ p₂ (Multiplicative (EuclideanSpace ℝ (Fin n))) =
      becknerEuclideanYoungConst p₁ p₂ n := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure (Multiplicative E) := (volume : Measure E)
  have _ : μ.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure E)
  have hub : youngConst p₁ p₂ (Multiplicative E) ≤ becknerEuclideanYoungConst p₁ p₂ n := by
    rw [← youngConst_eq_sSup_of_isHaarMeasure μ h]
    refine csSup_le (youngRatioSet_nonempty μ h.one_le_left h.one_le_right) ?_
    rintro r hr; rcases mem_youngRatioSet_iff.mp hr with ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩
    have hle := eLpNorm_twistedConv_multiplicative_euclidean h hm₁ hm₂
    dsimp only at hle
    rw [hn₁, hn₂, mul_one, mul_one] at hle
    exact ENNReal.toReal_le_of_le_ofReal (becknerEuclideanYoungConst_pos p₁ p₂ n).le hle
  refine le_antisymm hub ?_
  by_cases hn : n = 0
  · subst hn; simp only [becknerEuclideanYoungConst_zero]
    exact (youngConst_eq_one_of_compactSpace (G := Multiplicative (EuclideanSpace ℝ (Fin 0))) h).ge
  by_cases hb : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1
  · rw [youngConst_eq_one_of_boundary (G := Multiplicative E) h hb]
    rcases hb with rfl | rfl | hsum
    · simp
    · simp
    · rw [becknerEuclideanYoungConst_of_inv_add_inv_eq_one hsum]
  obtain ⟨hp₁, hp₁_top, hp₂, hp₂_top, _, hp_top⟩ := h.interior_of_not_boundary hb
  have hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹ :=
    lt_of_le_of_ne h.one_le_inv_add_inv (mt (fun he ↦ hb (Or.inr (Or.inr he.symm))) id)
  by_contra! hlt
  obtain ⟨R, f₁, f₂, _, hf₁_c, hf₂_c, hf₁_nn, hf₂_nn, hf₁_s, hf₂_s,
      _, _, _, _, hstrict⟩ :=
    exists_support_subset_ball_lt_conv_becknerEuclideanYoungConst (d := n)
      hp₁ hp₁_top hp₂ hp₂_top hp₁₂ hlt
  let φ₁ : Multiplicative E → ℝ := fun g ↦ f₁ g.toAdd
  let φ₂ : Multiplicative E → ℝ := fun g ↦ f₂ g.toAdd
  have hφ₁_m : Measurable φ₁ := hf₁_c.measurable
  have hφ₂_m : Measurable φ₂ := hf₂_c.measurable
  have hnorm₁ : eLpNorm φ₁ p₁ μ =
      (∫⁻ u : E, ENNReal.ofReal (f₁ u ^ p₁.toReal) ∂(volume : Measure E)) ^ (1 / p₁.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_left hp₁_top.ne hφ₁_m.aestronglyMeasurable]
    change (∫⁻ u : E, ‖φ₁ (Multiplicative.ofAdd u)‖ₑ ^ p₁.toReal ∂(volume : Measure E)) ^
        (1 / p₁.toReal) = _
    congr 1; congr with u
    rw [show φ₁ (Multiplicative.ofAdd u) = f₁ u from rfl, Real.eNorm_eq_ofReal (hf₁_nn u),
      ENNReal.ofReal_rpow_of_nonneg (hf₁_nn u) (ENNReal.toReal_nonneg)]
  have hnorm₂ : eLpNorm φ₂ p₂ μ =
      (∫⁻ u : E, ENNReal.ofReal (f₂ u ^ p₂.toReal) ∂(volume : Measure E)) ^ (1 / p₂.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top.ne
      hφ₂_m.aestronglyMeasurable]
    change (∫⁻ u : E, ‖φ₂ (Multiplicative.ofAdd u)‖ₑ ^ p₂.toReal ∂(volume : Measure E)) ^
        (1 / p₂.toReal) = _
    congr 1; congr with u
    rw [show φ₂ (Multiplicative.ofAdd u) = f₂ u from rfl, Real.eNorm_eq_ofReal (hf₂_nn u),
      ENNReal.ofReal_rpow_of_nonneg (hf₂_nn u) (ENNReal.toReal_nonneg)]
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hconv_eq : eLpNorm (twistedConv p₁ μ (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)))
      (youngTargetExp p₁ p₂) μ =
      (∫⁻ z : E, (∫⁻ y : E, ENNReal.ofReal (f₁ y * f₂ (z - y)) ∂(volume : Measure E)) ^
        ((p₁⁻¹ + p₂⁻¹ - 1)⁻¹).toReal ∂(volume : Measure E)) ^
        (1 / ((p₁⁻¹ + p₂⁻¹ - 1)⁻¹).toReal) := by
    have hp_ne : youngTargetExp p₁ p₂ ≠ 0 :=
      (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne'
    have hmC : AEStronglyMeasurable (twistedConv p₁ μ (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)))
        μ := (measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hφ₁_m)
      (Complex.measurable_ofReal.comp hφ₂_m)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top.ne hmC]
    change (∫⁻ z : E, ‖twistedConv p₁ μ (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))
        (Multiplicative.ofAdd z)‖ₑ ^ (youngTargetExp p₁ p₂).toReal ∂(volume : Measure E)) ^
        (1 / (youngTargetExp p₁ p₂).toReal) = _
    rw [youngTargetExp_def]
    congr 1; congr with z
    have hsupp : Function.support (fun y : E ↦ f₁ y * f₂ (z - y)) ⊆ Metric.closedBall (0 : E) R :=
      fun y hy ↦ Metric.ball_subset_closedBall (hf₁_s fun h0 ↦ hy (by simp [h0]))
    have hint : Integrable (fun y : E ↦ f₁ y * f₂ (z - y)) (volume : Measure E) :=
      (hf₁_c.mul (hf₂_c.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK hsupp)
    have htw_eq : twistedConv p₁ μ (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))
        (Multiplicative.ofAdd z) =
        ((∫ y : E, f₁ y * f₂ (z - y) ∂(volume : Measure E) : ℝ) : ℂ) := by
      rw [twistedConv_apply]
      change (∫ g : Multiplicative E, (φ₁ g : ℂ) * ((φ₂ (g⁻¹ * Multiplicative.ofAdd z) : ℂ) *
          ((modularFun (Multiplicative E) (g⁻¹ * Multiplicative.ofAdd z) ^
            (holderConj p₁)⁻¹.toReal : ℝ) : ℂ)) ∂(volume : Measure E)) = _
      have hfun : ∀ y : E, (fun g : Multiplicative E ↦ (φ₁ g : ℂ) *
          ((φ₂ (g⁻¹ * Multiplicative.ofAdd z) : ℂ) *
            ((modularFun (Multiplicative E) (g⁻¹ * Multiplicative.ofAdd z) ^
              (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))) (Multiplicative.ofAdd y) =
          ((f₁ y * f₂ (z - y) : ℝ) : ℂ) := fun y ↦ by
        let g : Multiplicative E := Multiplicative.ofAdd y
        have hmod : modularFun (Multiplicative E) (g⁻¹ * Multiplicative.ofAdd z) = 1 :=
          modularFun_eq_one_of_commGroup _
        have hyz : g⁻¹ * Multiplicative.ofAdd z = Multiplicative.ofAdd (z - y) := by
          change Multiplicative.ofAdd (-y + z) = Multiplicative.ofAdd (z - y)
          rw [sub_eq_add_neg, add_comm]
        change (φ₁ g : ℂ) * ((φ₂ (g⁻¹ * Multiplicative.ofAdd z) : ℂ) *
            ((modularFun (Multiplicative E) (g⁻¹ * Multiplicative.ofAdd z) ^
              (holderConj p₁)⁻¹.toReal : ℝ) : ℂ)) = ((f₁ y * f₂ (z - y) : ℝ) : ℂ)
        rw [hmod, Real.one_rpow, Complex.ofReal_one, mul_one, hyz]
        change ((f₁ y : ℝ) : ℂ) * ((f₂ (z - y) : ℝ) : ℂ) = _
        rw [Complex.ofReal_mul]
      exact (integral_congr_ae (Filter.Eventually.of_forall hfun)).trans
        (Complex.ofRealLI.integral_comp_comm _)
    rw [htw_eq, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (hf₁_nn y) (hf₂_nn _)),
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hf₁_nn y) (hf₂_nn _))]
  have hle := (youngConst_le_iff_nonneg μ h (youngConst_nonneg p₁ p₂ (Multiplicative E))).mp
    le_rfl φ₁ φ₂ hφ₁_m hφ₂_m hf₁_nn hf₂_nn
  rw [hnorm₁, hnorm₂, hconv_eq] at hle
  exact hstrict.not_ge hle

/-- **Fact 2.3** (`fact:Beckner`) on `Multiplicative (Fin n → ℝ)`:
$Y(p_1, p_2; \mathbb{R}^n) = (B(p_1) B(p_2) / B(p))^{n / 2}$. -/
theorem youngConst_multiplicative_fin {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) (n : ℕ) :
    youngConst p₁ p₂ (Multiplicative (Fin n → ℝ)) =
      (becknerB p₁ * becknerB p₂ / becknerB (youngTargetExp p₁ p₂)) ^ ((n : ℝ) / 2) := by
  let e : Multiplicative (EuclideanSpace ℝ (Fin n)) ≃ₜ* Multiplicative (Fin n → ℝ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (EuclideanSpace.equiv (Fin n) ℝ x.toAdd)
      invFun := fun y ↦ Multiplicative.ofAdd ((EuclideanSpace.equiv (Fin n) ℝ).symm y.toAdd)
      left_inv := fun x ↦ Multiplicative.toAdd.injective
        ((EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x.toAdd)
      right_inv := fun y ↦ Multiplicative.toAdd.injective
        ((EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply y.toAdd)
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective
        (map_add (EuclideanSpace.equiv (Fin n) ℝ) x.toAdd y.toAdd)
      continuous_toFun := (EuclideanSpace.equiv (Fin n) ℝ).continuous
      continuous_invFun := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous }
  rw [← youngConst_congr e h, youngConst_multiplicative_euclidean h n,
    becknerEuclideanYoungConst_def, becknerB_def, becknerB_def, becknerB_def, youngTargetExp_def]

/-- **Fact 2.3** (`fact:Beckner`) on `Multiplicative ℝ`:
$Y(p_1, p_2; \mathbb{R}) = B(p_1) B(p_2) / B(p)$ (in the square-root form
`becknerEuclideanYoungConst p₁ p₂ 1`). -/
theorem youngConst_multiplicative_real {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ (Multiplicative ℝ) = becknerEuclideanYoungConst p₁ p₂ 1 := by
  let e : Multiplicative ℝ ≃ₜ* Multiplicative (Fin 1 → ℝ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (fun _ ↦ x.toAdd)
      invFun := fun v ↦ Multiplicative.ofAdd (v.toAdd 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i; rfl)
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (funext fun _ ↦ rfl)
      continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply 0 }
  rw [youngConst_congr e h, youngConst_multiplicative_fin h 1, becknerEuclideanYoungConst_def,
    becknerB_def, becknerB_def, becknerB_def, youngTargetExp_def]

/-- Tensor-power identity $Y(p_1, p_2; \mathbb{R}^n) = Y(p_1, p_2; \mathbb{R})^n$. -/
theorem youngConst_multiplicative_euclidean_eq_pow {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) (n : ℕ) :
    youngConst p₁ p₂ (Multiplicative (EuclideanSpace ℝ (Fin n))) =
      youngConst p₁ p₂ (Multiplicative ℝ) ^ n := by
  rw [youngConst_multiplicative_euclidean h n, youngConst_multiplicative_real h,
    becknerEuclideanYoungConst_def, becknerEuclideanYoungConst_def,
    ← Real.rpow_natCast _ n, ← Real.rpow_mul (div_nonneg
      (mul_nonneg (becknerFactor_pos p₁).le (becknerFactor_pos p₂).le)
      (becknerFactor_pos _).le)]
  congr 1; push_cast; ring

/-- **Strict interior bound on $\mathbb{R}$**: for $1 < p_1, p_2 < \infty$ with
$1 / p_1 + 1 / p_2 > 1$, one has $Y(p_1, p_2; \mathbb{R}) < 1$. -/
theorem youngConst_multiplicative_real_lt_one {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) :
    youngConst p₁ p₂ (Multiplicative ℝ) < 1 := by
  have h : IsValidYoungExponents p₁ p₂ :=
    (isValidYoungExponents_iff p₁ p₂).mpr ⟨hp₁.le, hp₂.le, hp₁₂.le⟩
  rw [youngConst_multiplicative_real h]
  exact becknerEuclideanYoungConst_lt_one hp₁ hp₁_top hp₂ hp₂_top hp₁₂ le_rfl

end BecknerFact

/-! ### Corollary 2.2: Characterization of $Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})$ -/

section Corollary22

/-- If a normal subgroup $N \trianglelefteq G$ is compact and the quotient $G / N$ is compact,
then $G$ is compact. -/
theorem compactSpace_of_compact_normal_compact_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [CompactSpace N]
    [CompactSpace (G ⧸ N)] : CompactSpace G := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hU_cov ↦ ?_⟩
  let π := QuotientGroup.mk' N
  have hN_comp : IsCompact (N : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hfib : ∀ q : G ⧸ N, ∃ (g : G) (s : Finset ι) (V : Set G),
      π g = q ∧ IsOpen V ∧ g ∈ V ∧ V * (N : Set G) ⊆ ⋃ i ∈ s, U i := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hgN_comp : IsCompact (g • (N : Set G)) := hN_comp.smul g
    obtain ⟨s, hs⟩ := hgN_comp.elim_finite_subcover U hU_open fun x _ ↦ hU_cov (mem_univ x)
    let W : Set G := ⋃ i ∈ s, U i
    have hW_open : IsOpen W := isOpen_biUnion fun i _ ↦ hU_open i
    have hprod : ({g} : Set G) ×ˢ (univ : Set N) ⊆
        (fun p : G × N ↦ p.1 * (p.2 : G)) ⁻¹' W := by
      rintro ⟨g', n⟩ ⟨rfl, _⟩
      exact hs (Set.smul_mem_smul_set n.2)
    obtain ⟨V, O, hV_open, _, hgV, hNO, hVO⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (hW_open.preimage (continuous_fst.mul
        (continuous_subtype_val.comp continuous_snd))) hprod
    refine ⟨g, s, V, rfl, hV_open, hgV (mem_singleton g), ?_⟩
    rintro _ ⟨v, hvV, n, hnN, rfl⟩
    exact @hVO (v, ⟨n, hnN⟩) ⟨hvV, hNO (mem_univ _)⟩
  choose g s V hπg hV_open hgV hVN using hfib
  have hQ_cov : (univ : Set (G ⧸ N)) ⊆ ⋃ q : G ⧸ N, π '' V q := fun q _ ↦
    mem_iUnion.mpr ⟨q, g q, hgV q, hπg q⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun q ↦ π '' V q)
    (fun q ↦ QuotientGroup.isOpenMap_coe _ (hV_open q)) hQ_cov
  refine ⟨J.biUnion s, fun x _ ↦ ?_⟩
  obtain ⟨q, hqJ, v, hvV, hvx⟩ := mem_iUnion₂.mp (hJ (mem_univ (π x)))
  have hmem : v⁻¹ * x ∈ N := mem_normal_of_mk'_eq N hvx.symm
  have hx_mem : x ∈ V q * (N : Set G) := ⟨v, hvV, v⁻¹ * x, hmem, mul_inv_cancel_left v x⟩
  obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hVN q hx_mem)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨q, hqJ, his⟩, hxi⟩

private lemma compactSpace_openSubgroup_of_compact_component {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hcomp : CompactSpace (Subgroup.connectedComponentOfOne G)) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) := by
  let G₀ := Subgroup.connectedComponentOfOne G
  let Q := G ⧸ G₀
  have _ : T2Space Q := t2Space_quotientGroup G₀ Subgroup.isClosed_connectedComponentOfOne
  have _ : LocallyCompactSpace Q := locallyCompactSpace_quotientGroup G₀
  obtain ⟨KQ, hKQ_comp, _⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := Q) Filter.univ_mem
  let π := QuotientGroup.mk' G₀
  let U : OpenSubgroup G := KQ.comap π QuotientGroup.continuous_mk
  have hG₀_le : G₀ ≤ U.toSubgroup := Subgroup.connectedComponentOfOne_le_of_isOpen U.isOpen
  let φ : U.toSubgroup →* KQ.toSubgroup :=
    { toFun := fun u ↦ ⟨π u.1, u.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
  have hφ_cont : Continuous φ :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective G₀ q; exact ⟨⟨g, hq⟩, rfl⟩
  have hφ_open : IsOpenMap φ := fun V hV ↦ by
    have hV_G : IsOpen (((↑) : U.toSubgroup → G) '' V) :=
      U.isOpen.isOpenMap_subtype_val V hV
    have hπV : IsOpen (π '' (((↑) : U.toSubgroup → G) '' V)) :=
      QuotientGroup.isOpenMap_coe _ hV_G
    have heq : φ '' V = ((↑) : KQ.toSubgroup → Q) ⁻¹'
        (π '' (((↑) : U.toSubgroup → G) '' V)) := by
      ext ⟨q, hq⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨u, huV, huq⟩; exact ⟨u.1, ⟨u, huV, rfl⟩, congrArg Subtype.val huq⟩
      · rintro ⟨g, ⟨u, huV, rfl⟩, hgu⟩; exact ⟨u, huV, Subtype.ext hgu⟩
    rw [heq]; exact hπV.preimage continuous_subtype_val
  let eQ : (U.toSubgroup ⧸ φ.ker) ≃ₜ KQ.toSubgroup :=
    { QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj with
      continuous_toFun := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
        hφ_cont
      continuous_invFun := by
        have hqm := (hφ_open.isQuotientMap hφ_cont hφ_surj)
        have hcomp_eq : (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm ∘ φ =
            QuotientGroup.mk' φ.ker := funext fun _ ↦
          (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).injective
            (MulEquiv.apply_symm_apply _ _)
        exact hqm.continuous_iff.mpr (hcomp_eq ▸ QuotientGroup.continuous_mk) }
  have _ : CompactSpace (U.toSubgroup ⧸ φ.ker) := eQ.symm.compactSpace
  let eK : G₀ ≃ₜ φ.ker :=
    { toFun := fun x ↦ ⟨⟨x.1, hG₀_le x.2⟩, by
        change φ ⟨x.1, hG₀_le x.2⟩ = 1
        exact Subtype.ext ((mk'_eq_one_iff G₀).mpr x.2)⟩
      invFun := fun y ↦ ⟨y.1.1, by
        have hy : φ y.1 = 1 := y.2
        exact (mk'_eq_one_iff G₀).mp (congrArg Subtype.val hy)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        Continuous.subtype_mk (p := fun u : U.toSubgroup ↦ u ∈ φ.ker)
          (Continuous.subtype_mk continuous_subtype_val (fun x : G₀ ↦ hG₀_le x.2))
          (fun x : G₀ ↦ Subtype.ext ((mk'_eq_one_iff G₀).mpr x.2))
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
          (fun y : φ.ker ↦ (mk'_eq_one_iff G₀).mp (congrArg Subtype.val (y.2 : φ y.1 = 1))) }
  have _ : CompactSpace φ.ker := eK.compactSpace
  have _ : CompactSpace U.toSubgroup :=
    compactSpace_of_compact_normal_compact_quotient φ.ker
  exact ⟨U, isCompact_iff_compactSpace.mpr inferInstance⟩

/-- **Corollary 2.2** (`cor:Young-R-compare`): eight equivalent conditions characterizing when
$Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})$ (equivalently, $Y(p_1, p_2; G) \ne 1$) for a
second-countable locally compact Hausdorff Borel group $G$ and interior Young exponents
$1 < p_1, p_2 < \infty$ with $1 / p_1 + 1 / p_2 > 1$. -/
theorem youngConst_real_tfae {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) :
    let _ : LocallyCompactSpace (Subgroup.connectedComponentOfOne G) :=
      Subgroup.isClosed_connectedComponentOfOne.locallyCompactSpace
    List.TFAE
      [ ¬ ∃ U : OpenSubgroup G, IsCompact (U : Set G),
        ¬ CompactSpace (Subgroup.connectedComponentOfOne G),
        ∃ H : Subgroup G, IsClosed (H : Set G) ∧ Nonempty (H ≃ₜ* Multiplicative ℝ),
        ∃ H : Subgroup (Subgroup.connectedComponentOfOne G),
          IsClosed (H : Set (Subgroup.connectedComponentOfOne G)) ∧
          Nonempty (H ≃ₜ* Multiplicative ℝ),
        youngConst p₁ p₂ G ≤ youngConst p₁ p₂ (Multiplicative ℝ),
        youngConst p₁ p₂ (Subgroup.connectedComponentOfOne G) ≤ youngConst p₁ p₂ (Multiplicative ℝ),
        youngConst p₁ p₂ G ≠ 1,
        youngConst p₁ p₂ (Subgroup.connectedComponentOfOne G) ≠ 1 ] := by
  have _ : LocallyCompactSpace (Subgroup.connectedComponentOfOne G) :=
    Subgroup.isClosed_connectedComponentOfOne.locallyCompactSpace
  have _ : SecondCountableTopology (Subgroup.connectedComponentOfOne G) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : ConnectedSpace (Subgroup.connectedComponentOfOne G) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have h : IsValidYoungExponents p₁ p₂ :=
    (isValidYoungExponents_iff p₁ p₂).mpr ⟨hp₁.le, hp₂.le, hp₁₂.le⟩
  have hR_lt : youngConst p₁ p₂ (Multiplicative ℝ) < 1 :=
    youngConst_multiplicative_real_lt_one hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  tfae_have 1 → 2 := fun hno hc ↦ hno (compactSpace_openSubgroup_of_compact_component hc)
  tfae_have 2 → 4 := fun hnc ↦
    TopologicalGroup.iwasawa_noncompact_connected_exists_closed_real
      (Subgroup.connectedComponentOfOne G) hnc
  tfae_have 4 → 3 := by
    rintro ⟨H, hH, ⟨e⟩⟩
    let G₀ := Subgroup.connectedComponentOfOne G
    let H' : Subgroup G := H.map G₀.subtype
    have hH'_cl : IsClosed (H' : Set G) := by
      rw [Subgroup.coe_map]
      exact (Topology.IsClosedEmbedding.subtypeVal
        Subgroup.isClosed_connectedComponentOfOne).isClosedMap _ hH
    let toH : H' → H := fun x ↦ ⟨⟨x.1, by rcases x.2 with ⟨y, _, hy⟩; exact hy ▸ y.2⟩, by
      rcases x.2 with ⟨y, hyH, hyx⟩
      have : y = ⟨x.1, hyx ▸ y.2⟩ := Subtype.ext hyx
      exact this ▸ hyH⟩
    let e' : H' ≃ₜ* Multiplicative ℝ :=
      { toFun := fun x ↦ e (toH x)
        invFun := fun r ↦ ⟨((e.symm r : H) : G), ⟨e.symm r, (e.symm r).2, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (congrArg (fun z : H ↦ (z.1 : G)) (e.symm_apply_apply _))
        right_inv := fun r ↦ e.apply_symm_apply r
        map_mul' := fun a b ↦ by
          have hmul : toH (a * b) = toH a * toH b := Subtype.ext (Subtype.ext rfl)
          rw [hmul, map_mul]
        continuous_toFun := e.continuous.comp
          (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val
            (fun x : H' ↦ by rcases x.2 with ⟨y, _, hy⟩; exact hy ▸ y.2))
            (fun x : H' ↦ (toH x).2))
        continuous_invFun :=
          Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_subtype_val).comp e.symm.continuous)
            (fun r ↦ ⟨e.symm r, (e.symm r).2, rfl⟩) }
    exact ⟨H', hH'_cl, ⟨e'⟩⟩
  tfae_have 3 → 5 := by
    rintro ⟨H, hH, ⟨e⟩⟩
    have _ : LocallyCompactSpace H := hH.locallyCompactSpace
    exact (youngConst_le_subgroup H hH h).trans_eq (youngConst_congr e h)
  tfae_have 5 → 7 := fun hle ↦ (hle.trans_lt hR_lt).ne
  tfae_have 4 → 6 := by
    rintro ⟨H, hH, ⟨e⟩⟩
    have _ : LocallyCompactSpace H := hH.locallyCompactSpace
    exact (youngConst_le_subgroup H hH h).trans_eq (youngConst_congr e h)
  tfae_have 6 → 8 := fun hle ↦ (hle.trans_lt hR_lt).ne
  tfae_have 8 → 7 := fun hne heq ↦ by
    have h1 := youngConst_le_subgroup (Subgroup.connectedComponentOfOne G)
      Subgroup.isClosed_connectedComponentOfOne h
    have h2 := youngConst_le_one (G := Subgroup.connectedComponentOfOne G) h
    rw [heq] at h1
    exact hne (le_antisymm h2 h1)
  tfae_have 7 → 1 := fun hne ⟨U, hU⟩ ↦
    hne (youngConst_eq_one_of_open_compact_subgroup U hU h)
  tfae_finish

end Corollary22

end Papers.arxiv_2302_01084
