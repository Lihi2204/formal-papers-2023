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

public import PaperLib.Geometry.Lie.MatrixLieGroup.SpecialLinearTwo
public import PaperLib.MeasureTheory.Integral.LocalYoungLie
public import Papers.arxiv_2302_01084.LieDimensionBound

import Mathlib.Topology.Constructions

/-!
# Local Sharp Young Inequality, Nielsen's Exact Formula, and `SL(2, ℝ)` Bounds

This module completes the formalization of Section 1 and Section 2.2 of Takashi Satomi,
*Inequality on the optimal constant of Young's convolution inequality for locally compact groups
and their closed subgroups*:

1. **Fact 2.6** (`fact:Bennett-Bez-Buschenhenke-Cowling-Flock`) and **local optimality**:
   for every finite-dimensional real Lie group $G$ (not necessarily connected), admissible Young
   exponents $(p_1, p_2)$, and $Y_0 > Y(p_1, p_2; \mathbb{R})^{\dim G}$, there exists an open
   identity neighborhood $V \subseteq G$ on which `twistedConv` satisfies Young's convolution
   inequality with constant $Y_0$ (`exists_open_twistedConv_le_of_isFiniteDimRealLieGroup`).
   Conversely, in the interior exponent regime, $Y(p_1, p_2; \mathbb{R})^{\dim G}$ is best possible
   on every nonempty open set $V \subseteq G$
   (`exists_normalized_twistedConv_gt_youngConst_real_pow`), which in particular yields the global
   lower bound $Y(p_1, p_2; \mathbb{R})^{\dim G} \le Y(p_1, p_2; G)$
   (`youngConst_real_pow_lieDim_le`).
2. **Compact-normal quotient invariance** (`youngConst_quotient_compact_normal_eq`):
   $Y(p_1, p_2; G / K) = Y(p_1, p_2; G)$ for every compact normal subgroup $K \trianglelefteq G$,
   proved under standard Lean axioms.
3. **Fact 2.5** (`fact:Nielsen`): exact evaluation
   $Y(p_1, p_2; G) = Y(p_1, p_2; \mathbb{R})^{\dim G - \mathrm{rank}(\ker(\tilde{G} \to G))}$ for
   simply connected solvable Lie groups (`youngConst_eq_of_simplyConnected_isSolvable`,
   `youngConst_eq_pow_sub_freeRank_of_simplyConnected_isSolvable`) and connected nilpotent Lie
   groups (`youngConst_eq_of_isNilpotent`, `youngConst_eq_pow_sub_freeRank_of_isNilpotent`),
   derived without any additional megatheorems by combining Corollary 1.3 with the global Lie lower
   bound and compact-normal quotient invariance modulo the unique central maximal compact subgroup.
4. **Connected Lie group noncompactness criterion** (`maxCompactDim_lt_lieDim_iff_not_compactSpace`,
   `maxCompactDim_lt_lieDim_iff_youngConst_le_real`) and **`SL(2, ℝ)` bounds** (`eq:SL2-bound`):
   $Y(p_1, p_2; \mathrm{SL}_2(\mathbb{R})) \le Y(p_1, p_2; \mathbb{R})^2$ globally
   (`youngConst_sl2_real_le`), contrasted with the local bound for any
   $Y_0 > Y(p_1, p_2; \mathbb{R})^3$ (`exists_open_twistedConv_le_sl2_real`).
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal MatrixGroups NNReal Pointwise

universe u

/-! ### Bridge to `MeasureTheory.modularTwistedConv`, Fact 2.6, and Global Lie Lower Bound -/

section LocalYoung

/-- For $p_1 \ge 1$, the paper's modular-twisted convolution `twistedConv p₁ μ φ₁ φ₂` coincides
pointwise with `MeasureTheory.modularTwistedConv p₁ μ φ₁ φ₂`. -/
theorem twistedConv_eq_modularTwistedConv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    {p₁ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (μ : Measure G) (φ₁ φ₂ : G → ℂ) :
    twistedConv p₁ μ φ₁ φ₂ = MeasureTheory.modularTwistedConv p₁ μ φ₁ φ₂ := by
  ext g'
  rw [twistedConv_apply, MeasureTheory.modularTwistedConv_apply, inv_holderConj_toReal hp₁]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [modularFun_eq_inv_modularCharacter, mul_assoc]

/-- **Fact 2.6** (`fact:Bennett-Bez-Buschenhenke-Cowling-Flock`): on any finite-dimensional real
Lie group $G$ (not necessarily connected) equipped with left Haar measure $\mu$, for any admissible
exponents $(p_1, p_2)$ and any $Y_0 > Y(p_1, p_2; \mathbb{R})^{\dim G}$, there exists an open
identity neighborhood $V \subseteq G$ such that
$\|\varphi_1 * (\varphi_2 \Delta^{1 / p_1'})\|_p \le Y_0 \|\varphi_1\|_{p_1} \|\varphi_2\|_{p_2}$
for all measurable $\varphi_1, \varphi_2 : G \to \mathbb{C}$ supported in $V$. -/
theorem exists_open_twistedConv_le_of_isFiniteDimRealLieGroup
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) {Y₀ : ℝ}
    (hY₀ : youngConst p₁ p₂ (Multiplicative ℝ) ^ TopologicalGroup.lieDim G < Y₀) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ φ₁ φ₂ : G → ℂ, Measurable φ₁ → Measurable φ₂ →
        (∀ x, x ∉ V → φ₁ x = 0) → (∀ x, x ∉ V → φ₂ x = 0) →
        eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ ≤
          ENNReal.ofReal Y₀ * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  have hY₀' : becknerEuclideanYoungConst p₁ p₂ (TopologicalGroup.lieDim G) < Y₀ := by
    rwa [← youngConst_multiplicative_euclidean h (TopologicalGroup.lieDim G),
      youngConst_multiplicative_euclidean_eq_pow h (TopologicalGroup.lieDim G)]
  obtain ⟨V, hV_open, h1V, hV⟩ :=
    MeasureTheory.exists_open_modularTwistedConv_le_of_isFiniteDimRealLieGroup
      hG μ h.one_le_left h.one_le_right h.one_le_inv_add_inv hY₀'
  refine ⟨V, hV_open, h1V, fun φ₁ φ₂ hφ₁ hφ₂ hs₁ hs₂ ↦ ?_⟩
  rw [twistedConv_eq_modularTwistedConv h.one_le_left, youngTargetExp_def]
  exact hV φ₁ φ₂ hφ₁ hφ₂ hs₁ hs₂

/-- **Local optimality in Fact 2.6** (Cowling--Martini--Müller--Parcet, Proposition 2.4(i)), proved
under standard Lean axioms: for every nonempty open set $V \subseteq G$, interior exponents
$1 < p_1, p_2 < \infty$ with $1 < p_1^{-1} + p_2^{-1}$, and every
$Y_0 < Y(p_1, p_2; \mathbb{R})^{\dim G}$, there exist normalized compactly supported continuous
functions $\varphi_1, \varphi_2$ supported in $V$ violating the bound with constant $Y_0$. -/
theorem exists_normalized_twistedConv_gt_youngConst_real_pow
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {V : Set G} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ}
    (hY₀ : Y₀ < youngConst p₁ p₂ (Multiplicative ℝ) ^ TopologicalGroup.lieDim G) :
    ∃ φ₁ φ₂ : G → ℂ, Continuous φ₁ ∧ HasCompactSupport φ₁ ∧
      Continuous φ₂ ∧ HasCompactSupport φ₂ ∧
      tsupport φ₁ ⊆ V ∧ tsupport φ₂ ⊆ V ∧
      eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      ENNReal.ofReal Y₀ < eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ := by
  have h : IsValidYoungExponents p₁ p₂ :=
    (isValidYoungExponents_iff p₁ p₂).mpr ⟨hp₁.le, hp₂.le, hp₁₂.le⟩
  have hY₀' : Y₀ < becknerEuclideanYoungConst p₁ p₂ (TopologicalGroup.lieDim G) := by
    rwa [← youngConst_multiplicative_euclidean h (TopologicalGroup.lieDim G),
      youngConst_multiplicative_euclidean_eq_pow h (TopologicalGroup.lieDim G)]
  obtain ⟨φ₁, φ₂, hc₁, hs₁, hc₂, hs₂, hv₁, hv₂, hn₁, hn₂, hgt⟩ :=
    MeasureTheory.exists_normalized_modularTwistedConv_gt_becknerEuclideanYoungConst
      hG μ hV_open hV_ne hp₁ hp₁_top hp₂ hp₂_top hp₁₂ hY₀'
  refine ⟨φ₁, φ₂, hc₁, hs₁, hc₂, hs₂, hv₁, hv₂, hn₁, hn₂, ?_⟩
  rwa [twistedConv_eq_modularTwistedConv hp₁.le, youngTargetExp_def]

/-- **Global Euclidean-power lower bound on Lie groups**, proved under standard Lean axioms: for
every second-countable finite-dimensional real Lie group $G$ and all admissible Young exponents
$(p_1, p_2)$, $Y(p_1, p_2; \mathbb{R})^{\dim G} \le Y(p_1, p_2; G)$. -/
theorem youngConst_real_pow_lieDim_le
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ (Multiplicative ℝ) ^ TopologicalGroup.lieDim G ≤ youngConst p₁ p₂ G := by
  have _ : T2Space G := hG.t2Space
  by_cases hb : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1
  · rw [youngConst_eq_one_of_boundary (G := Multiplicative ℝ) h hb,
      youngConst_eq_one_of_boundary (G := G) h hb, one_pow]
  obtain ⟨hp₁, hp₁_top, hp₂, hp₂_top, _, _⟩ := h.interior_of_not_boundary hb
  have hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹ :=
    lt_of_le_of_ne h.one_le_inv_add_inv (mt (fun he ↦ hb (Or.inr (Or.inr he.symm))) id)
  by_contra! hlt
  let μ : Measure G := Measure.haar
  obtain ⟨φ₁, φ₂, hc₁, _, hc₂, _, _, _, hn₁, hn₂, hgt⟩ :=
    exists_normalized_twistedConv_gt_youngConst_real_pow hG μ isOpen_univ ⟨1, trivial⟩
      hp₁ hp₁_top hp₂ hp₂_top hp₁₂ hlt
  have hfin : eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ < ∞ :=
    (eLpNorm_twistedConv_le_mul μ h hc₁.measurable hc₂.measurable).trans_lt
      (by rw [hn₁, hn₂, mul_one]; exact ENNReal.one_lt_top)
  have hmem : (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal ∈
      youngRatioSet p₁ p₂ μ :=
    mem_youngRatioSet_iff.mpr ⟨φ₁, φ₂, hc₁.measurable, hc₂.measurable, hn₁, hn₂, rfl⟩
  have hle_sup : (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal ≤
      youngConst p₁ p₂ G := by
    rw [youngConst_def]
    exact le_csSup (bddAbove_youngRatioSet μ h) hmem
  have hYG_pos : 0 < youngConst p₁ p₂ G := youngConst_pos h
  have hlt_real : youngConst p₁ p₂ G <
      (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal := by
    have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hYG_pos.le hfin.ne).mp hgt
    exact h1
  exact hlt_real.not_ge hle_sup

end LocalYoung

/-! ### Compact-Normal Quotient Invariance -/

section CompactNormalQuotient

private lemma isHaarMeasure_map_quotient_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [K.Normal] (hK : IsCompact (K : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] :
    let _ : BorelSpace (G ⧸ K) := borelSpace_quotientGroup K hK.isClosed
    (μG.map (QuotientGroup.mk' K)).IsHaarMeasure := by
  classical
  have hK_cl : IsClosed (K : Set G) := hK.isClosed
  let _ : T2Space (G ⧸ K) := t2Space_quotientGroup K hK_cl
  let _ : LocallyCompactSpace (G ⧸ K) := locallyCompactSpace_quotientGroup K
  let _ : BorelSpace (G ⧸ K) := borelSpace_quotientGroup K hK_cl
  let qHom := QuotientGroup.mk' K
  let ν : Measure (G ⧸ K) := μG.map qHom
  have hq_m : Measurable qHom := continuous_quotient_mk'.measurable
  have _ : IsFiniteMeasureOnCompacts ν := ⟨fun C hC ↦ by
    have hloc : ∀ q : G ⧸ K, ∃ L : Set G, IsCompact L ∧ q ∈ qHom '' interior L := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨L, hLc, hLn⟩ := exists_compact_mem_nhds g
      exact ⟨L, hLc, g, mem_interior_iff_mem_nhds.mpr hLn, rfl⟩
    choose L hL_c hq_mem using hloc
    have hcov : C ⊆ ⋃ q : G ⧸ K, qHom '' interior (L q) := fun q _ ↦
      Set.mem_iUnion.mpr ⟨q, hq_mem q⟩
    obtain ⟨J, hJ⟩ := hC.elim_finite_subcover (fun q ↦ qHom '' interior (L q))
      (fun q ↦ (QuotientGroup.isOpenQuotientMap_mk (N := K)).isOpenMap _ isOpen_interior) hcov
    let M : Set G := (⋃ q ∈ J, L q) * (K : Set G)
    have hM_comp : IsCompact M := (J.isCompact_biUnion fun q _ ↦ hL_c q).mul hK
    have hpre_sub : qHom ⁻¹' C ⊆ M := fun x hx ↦ by
      obtain ⟨q, hqJ, y, hyL, hyx⟩ := Set.mem_iUnion₂.mp (hJ hx)
      have hmemK : y⁻¹ * x ∈ K := by
        have h1 : qHom (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, hyx, inv_mul_cancel]
        rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
      exact ⟨y, Set.mem_biUnion hqJ (interior_subset hyL), y⁻¹ * x, hmemK,
        mul_inv_cancel_left y x⟩
    rw [Measure.map_apply hq_m hC.isClosed.measurableSet]
    exact (measure_mono hpre_sub).trans_lt hM_comp.measure_lt_top⟩
  have _ : ν.IsMulLeftInvariant := ⟨fun q₀ ↦ by
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    ext A hA
    rw [Measure.map_apply (measurable_const_mul _) hA,
      Measure.map_apply hq_m (hA.preimage (measurable_const_mul _)),
      Measure.map_apply hq_m hA]
    have hpre : qHom ⁻¹' (((g₀ : G ⧸ K) * ·) ⁻¹' A) = (g₀ * ·) ⁻¹' (qHom ⁻¹' A) := by
      ext x
      change (g₀ : G ⧸ K) * qHom x ∈ A ↔ qHom (g₀ * x) ∈ A
      rw [map_mul]; rfl
    rw [hpre, measure_preimage_mul]⟩
  have _ : Measure.IsOpenPosMeasure ν := ⟨fun U hU ⟨q₀, hq₀⟩ ↦ by
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    rw [Measure.map_apply hq_m hU.measurableSet]
    have hpos : 0 < μG (qHom ⁻¹' U) :=
      (hU.preimage (continuous_quotient_mk' : Continuous qHom)).measure_pos μG ⟨g₀, hq₀⟩
    exact hpos.ne'⟩
  exact ⟨⟩

/-- **Compact-normal quotient invariance**: for any compact normal subgroup $K \trianglelefteq G$
of a second-countable locally compact Hausdorff Borel group $G$ and any admissible Young exponents
$(p_1, p_2)$, $Y(p_1, p_2; G / K) = Y(p_1, p_2; G)$ (proved under standard Lean axioms). -/
theorem youngConst_quotient_compact_normal_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [K.Normal] (hK : IsCompact (K : Set G))
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : LocallyCompactSpace (G ⧸ K) := locallyCompactSpace_quotientGroup K
    let _ : BorelSpace (G ⧸ K) := borelSpace_quotientGroup K hK.isClosed
    youngConst p₁ p₂ (G ⧸ K) = youngConst p₁ p₂ G := by
  have hK_cl : IsClosed (K : Set G) := hK.isClosed
  have _ : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : LocallyCompactSpace K := hK_cl.locallyCompactSpace
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : T2Space (G ⧸ K) := t2Space_quotientGroup K hK_cl
  let _ : LocallyCompactSpace (G ⧸ K) := locallyCompactSpace_quotientGroup K
  let _ : SecondCountableTopology (G ⧸ K) := secondCountableTopology_quotientGroup K
  let _ : BorelSpace (G ⧸ K) := borelSpace_quotientGroup K hK_cl
  dsimp only
  refine le_antisymm ?_ ?_
  · let qHom := QuotientGroup.mk' K
    have hq_m : Measurable qHom := continuous_quotient_mk'.measurable
    let μG : Measure G := Measure.haar
    let μQ : Measure (G ⧸ K) := Measure.haar
    let ν : Measure (G ⧸ K) := μG.map qHom
    have _ : ν.IsHaarMeasure := isHaarMeasure_map_quotient_of_isCompact K hK μG
    have hμQ_smul : μQ = Measure.haarScalarFactor μQ ν • ν :=
      Measure.isMulLeftInvariant_eq_smul μQ ν
    have hc_ne : Measure.haarScalarFactor μQ ν ≠ 0 :=
      (Measure.haarScalarFactor_pos_of_isHaarMeasure μQ ν).ne'
    have hν_smul : ν = Measure.haarScalarFactor ν μQ • μQ :=
      Measure.isMulLeftInvariant_eq_smul ν μQ
    have hcν_pos : (0 : ℝ≥0∞) < Measure.haarScalarFactor ν μQ :=
      ENNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure ν μQ)
    have hcν_top : (Measure.haarScalarFactor ν μQ : ℝ≥0∞) < ∞ := ENNReal.coe_lt_top
    have hmod_eq : ∀ g : G, modularFun (G ⧸ K) (qHom g) = modularFun G g := fun g ↦ by
      obtain ⟨C₀, hC₀_c, hC₀_n⟩ := exists_compact_mem_nhds (1 : G ⧸ K)
      let f : G ⧸ K → ℝ≥0∞ := C₀.indicator 1
      have hf_m : Measurable f := measurable_const.indicator hC₀_c.isClosed.measurableSet
      have hf_pos : 0 < ∫⁻ q, f q ∂μQ := by
        rw [lintegral_indicator_one hC₀_c.isClosed.measurableSet]
        exact (isOpen_interior.measure_pos μQ ⟨1, mem_interior_iff_mem_nhds.mpr hC₀_n⟩).trans_le
          (measure_mono interior_subset)
      have hf_lt : ∫⁻ q, f q ∂μQ < ∞ := by
        rw [lintegral_indicator_one hC₀_c.isClosed.measurableSet]
        exact hC₀_c.measure_lt_top
      have hν_pos : 0 < ∫⁻ q, f q ∂ν := by
        rw [hν_smul, lintegral_smul_measure]
        exact ENNReal.mul_pos hcν_pos.ne' hf_pos.ne'
      have hν_lt : ∫⁻ q, f q ∂ν < ∞ := by
        rw [hν_smul, lintegral_smul_measure]
        exact ENNReal.mul_lt_top hcν_top hf_lt
      have hlhs : ∫⁻ q, f (q * qHom g) ∂ν =
          ENNReal.ofReal (modularFun (G ⧸ K) (qHom g))⁻¹ * ∫⁻ q, f q ∂ν := by
        rw [hν_smul, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_mul_right_eq_div_modularFun (μ := μQ) f (qHom g)]
        change (Measure.haarScalarFactor ν μQ : ℝ≥0∞) *
            (ENNReal.ofReal (modularFun (G ⧸ K) (qHom g))⁻¹ * ∫⁻ q, f q ∂μQ) =
          ENNReal.ofReal (modularFun (G ⧸ K) (qHom g))⁻¹ *
            ((Measure.haarScalarFactor ν μQ : ℝ≥0∞) * ∫⁻ q, f q ∂μQ)
        ring
      have hrhs : ∫⁻ q, f (q * qHom g) ∂ν =
          ENNReal.ofReal (modularFun G g)⁻¹ * ∫⁻ q, f q ∂ν := by
        have hl1 : ∫⁻ q, f (q * qHom g) ∂ν = ∫⁻ x, f (qHom x * qHom g) ∂μG :=
          lintegral_map (f := fun q ↦ f (q * qHom g)) (hf_m.comp (measurable_mul_const _)) hq_m
        have hl2 : ∫⁻ q, f q ∂ν = ∫⁻ x, f (qHom x) ∂μG := lintegral_map hf_m hq_m
        rw [hl1, hl2]
        have heq : (fun x : G ↦ f (qHom x * qHom g)) = fun x : G ↦ f (qHom (x * g)) := by
          ext x; rw [map_mul]
        rw [heq, lintegral_mul_right_eq_div_modularFun (μ := μG) (fun x ↦ f (qHom x)) g]
      have hmul := (ENNReal.mul_left_inj hν_pos.ne' hν_lt.ne).mp (hlhs.symm.trans hrhs)
      have hinv := (ENNReal.ofReal_eq_ofReal_iff
        (inv_nonneg.mpr (modularFun_nonneg _)) (inv_nonneg.mpr (modularFun_nonneg _))).mp hmul
      exact inv_inj.mp hinv
    have hsub : youngRatioSet p₁ p₂ ν ⊆ youngRatioSet p₁ p₂ μG := by
      rintro r hr
      obtain ⟨ψ₁, ψ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩ := mem_youngRatioSet_iff.mp hr
      have hconv : twistedConv p₁ μG (ψ₁ ∘ qHom) (ψ₂ ∘ qHom) =
          twistedConv p₁ ν ψ₁ ψ₂ ∘ qHom := by
        ext g'
        rw [twistedConv_apply, Function.comp_apply, twistedConv_apply]
        let F : G ⧸ K → ℂ := fun q ↦ ψ₁ q * (ψ₂ (q⁻¹ * qHom g') *
          ((modularFun (G ⧸ K) (q⁻¹ * qHom g') ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))
        have hF_m : Measurable F := hm₁.mul ((hm₂.comp (measurable_inv.mul_const _)).mul
          (Complex.measurable_ofReal.comp
            ((measurable_modularFun.comp (measurable_inv.mul_const _)).pow_const _)))
        have hint : (∫ q, F q ∂ν) = ∫ g, F (qHom g) ∂μG :=
          integral_map hq_m.aemeasurable hF_m.aestronglyMeasurable
        refine Eq.trans ?_ hint.symm
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        dsimp only [F, Function.comp_apply]
        rw [← map_inv, ← map_mul, hmod_eq (g⁻¹ * g')]
      have hsm_conv : AEStronglyMeasurable (twistedConv p₁ ν ψ₁ ψ₂) ν :=
        (measurable_twistedConv p₁ hm₁ hm₂).aestronglyMeasurable
      refine mem_youngRatioSet_iff.mpr
        ⟨ψ₁ ∘ qHom, ψ₂ ∘ qHom, hm₁.comp hq_m, hm₂.comp hq_m,
          (eLpNorm_map_measure hm₁.aestronglyMeasurable hq_m.aemeasurable).symm.trans hn₁,
          (eLpNorm_map_measure hm₂.aestronglyMeasurable hq_m.aemeasurable).symm.trans hn₂, ?_⟩
      congr 1
      rw [hconv]
      exact eLpNorm_map_measure hsm_conv hq_m.aemeasurable
    dsimp only [μQ] at hμQ_smul
    rw [youngConst_def, youngConst_def, hμQ_smul, youngRatioSet_smul_haar ν hc_ne h]
    exact csSup_le_csSup (bddAbove_youngRatioSet μG h)
      (youngRatioSet_nonempty ν h.one_le_left h.one_le_right) hsub
  · have hprod := youngConst_le_mul_quotient K hK_cl h
    dsimp only at hprod
    have hK1 : youngConst p₁ p₂ K = 1 := youngConst_eq_one_of_compactSpace (G := K) h
    rwa [hK1, one_mul] at hprod

end CompactNormalQuotient

/-! ### Fact 2.5: Nielsen's Exact Formula for Simply Connected Solvable and Nilpotent Lie Groups -/

section NielsenFact

/-- **Fact 2.5(a)** (`fact:Nielsen`, dimension form): for every simply connected solvable
finite-dimensional real Lie group $G$ and all admissible Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; G) = Y(p_1, p_2; \mathbb{R})^{\dim G}$. -/
theorem youngConst_eq_of_simplyConnected_isSolvable
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [SimplyConnectedSpace G]
    [Group.IsSolvable G] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G = youngConst p₁ p₂ (Multiplicative ℝ) ^ TopologicalGroup.lieDim G := by
  have _ : SecondCountableTopology G := hG.secondCountableTopology_of_connected
  have hA : IsFiniteSemisimpleCenterLieGroup G := .of_isSolvable hG
  have hub := youngConst_noncompact_dim_bound hA h
  rw [TopologicalGroup.maxCompactDim_eq_zero_of_simplyConnected_isSolvable hG, Nat.sub_zero] at hub
  exact le_antisymm hub (youngConst_real_pow_lieDim_le hG h)

/-- **Fact 2.5(a)** (`fact:Nielsen`, universal-cover rank form): for every simply connected
solvable finite-dimensional real Lie group $G$ and all admissible Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; G) = Y(p_1, p_2; \mathbb{R})^{\dim G - \mathrm{rank}(\ker(\tilde{G} \to G))}$. -/
theorem youngConst_eq_pow_sub_freeRank_of_simplyConnected_isSolvable
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [SimplyConnectedSpace G]
    [Group.IsSolvable G] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : Group.FG (FundamentalGroup G 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient G hG).1
    let K := (TauCeti.UniversalCover.projHom (G := G) :
      TauCeti.UniversalCover (1 : G) →* G).ker
    let _ : CommGroup K :=
      { (inferInstance : Group K) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
          (TauCeti.UniversalCover.ker_projHom_le_center b.2) a.1) }
    let _ : Group.FG K := Group.fg_of_surjective
      (f := (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.toMonoidHom)
      (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.surjective
    youngConst p₁ p₂ G =
      youngConst p₁ p₂ (Multiplicative ℝ) ^
        (TopologicalGroup.lieDim G - CommGroup.freeRank K) := by
  intro _ K _ _
  have hker := maxCompactDim_eq_freeRank_ker_projHom_of_isSolvable hG
  dsimp only at hker
  rw [← hker, TopologicalGroup.maxCompactDim_eq_zero_of_simplyConnected_isSolvable hG,
    Nat.sub_zero]
  exact youngConst_eq_of_simplyConnected_isSolvable hG h

/-- **Fact 2.5(b)** (`fact:Nielsen`, maximal-compact dimension form): for every connected nilpotent
finite-dimensional real Lie group $G$ and all admissible Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; G) = Y(p_1, p_2; \mathbb{R})^{\dim G - r(G)}$. -/
theorem youngConst_eq_of_isNilpotent
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [Group.IsNilpotent G] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G =
      youngConst p₁ p₂ (Multiplicative ℝ) ^
        (TopologicalGroup.lieDim G - TopologicalGroup.maxCompactDim G) := by
  have _ : T2Space G := hG.t2Space
  have _ : SecondCountableTopology G := hG.secondCountableTopology_of_connected
  have hA : IsFiniteSemisimpleCenterLieGroup G := .of_isSolvable hG
  refine le_antisymm (youngConst_noncompact_dim_bound hA h) ?_
  obtain ⟨_, ⟨K, hK_max, hK_cent, _⟩, hdim_quot⟩ :=
    TopologicalGroup.isCentral_of_isCompact_of_isNilpotent hG
  have _ : K.Normal := ⟨fun k hk g ↦ by
    rw [Subgroup.mem_center_iff.mp (hK_cent hk) g, mul_inv_cancel_right]; exact hk⟩
  have hK_cl : IsClosed (K : Set G) := hK_max.isClosed
  let _ : LocallyCompactSpace (G ⧸ K) := locallyCompactSpace_quotientGroup K
  let _ : SecondCountableTopology (G ⧸ K) := secondCountableTopology_quotientGroup K
  let _ : BorelSpace (G ⧸ K) := borelSpace_quotientGroup K hK_cl
  have hQ_lie := hG.quotient_normal K hK_cl
  have hQ_eq := youngConst_quotient_compact_normal_eq K hK_max.isCompact h
  dsimp only at hQ_eq
  rw [← hQ_eq, ← hdim_quot K hK_max]
  exact youngConst_real_pow_lieDim_le hQ_lie h

/-- **Fact 2.5(b)** (`fact:Nielsen`, universal-cover rank form): for every connected nilpotent
finite-dimensional real Lie group $G$ and all admissible Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; G) = Y(p_1, p_2; \mathbb{R})^{\dim G - \mathrm{rank}(\ker(\tilde{G} \to G))}$. -/
theorem youngConst_eq_pow_sub_freeRank_of_isNilpotent
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    [Group.IsNilpotent G] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : Group.FG (FundamentalGroup G 1) :=
      (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient G hG).1
    let K := (TauCeti.UniversalCover.projHom (G := G) :
      TauCeti.UniversalCover (1 : G) →* G).ker
    let _ : CommGroup K :=
      { (inferInstance : Group K) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
          (TauCeti.UniversalCover.ker_projHom_le_center b.2) a.1) }
    let _ : Group.FG K := Group.fg_of_surjective
      (f := (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.toMonoidHom)
      (TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (G := G)).symm.surjective
    youngConst p₁ p₂ G =
      youngConst p₁ p₂ (Multiplicative ℝ) ^
        (TopologicalGroup.lieDim G - CommGroup.freeRank K) := by
  intro _ K _ _
  have hker := maxCompactDim_eq_freeRank_ker_projHom_of_isSolvable hG
  dsimp only at hker
  rw [← hker]
  exact youngConst_eq_of_isNilpotent hG h

end NielsenFact

/-! ### Connected Lie Noncompactness Equivalence and `SL(2, ℝ)` Bounds (`eq:SL2-bound`) -/

section ConnectedAndSL2

/-- For any connected finite-dimensional real Lie group $G$, $r(G) < \dim G$ if and only if $G$ is
not compact (`Young-subgroup-English.tex`, Section 2.2, line 341). -/
theorem maxCompactDim_lt_lieDim_iff_not_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G] :
    TopologicalGroup.maxCompactDim G < TopologicalGroup.lieDim G ↔ ¬ CompactSpace G := by
  rw [← TopologicalGroup.maxCompactDim_eq_lieDim_iff_compactSpace hG]
  have hle := TopologicalGroup.maxCompactDim_le_lieDim hG
  omega

/-- For any connected finite-dimensional real Lie group $G$ and interior Young exponents
$1 < p_1, p_2 < \infty$ with $1 < p_1^{-1} + p_2^{-1}$, $r(G) < \dim G$ is equivalent to the
conditions $Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})$ and $Y(p_1, p_2; G) \ne 1$ of
Corollary 2.2. -/
theorem maxCompactDim_lt_lieDim_iff_youngConst_le_real {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) :
    (TopologicalGroup.maxCompactDim G < TopologicalGroup.lieDim G ↔
      youngConst p₁ p₂ G ≤ youngConst p₁ p₂ (Multiplicative ℝ)) ∧
    (TopologicalGroup.maxCompactDim G < TopologicalGroup.lieDim G ↔
      youngConst p₁ p₂ G ≠ 1) := by
  have _ : T2Space G := hG.t2Space
  have _ : SecondCountableTopology G := hG.secondCountableTopology_of_connected
  have hG₀_top : Subgroup.connectedComponentOfOne G = ⊤ :=
    top_unique fun x _ ↦ by
      change x ∈ (Subgroup.connectedComponentOfOne G : Set G)
      rw [Subgroup.coe_connectedComponentOfOne, PreconnectedSpace.connectedComponent_eq_univ]
      trivial
  have hcomp_iff : CompactSpace (Subgroup.connectedComponentOfOne G) ↔ CompactSpace G := by
    rw [hG₀_top]
    exact ⟨fun _ ↦ (Homeomorph.Set.univ G).compactSpace,
      fun _ ↦ (Homeomorph.Set.univ G).symm.compactSpace⟩
  have htfae := youngConst_real_tfae (G := G) hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  dsimp only at htfae
  have h25 : ¬ CompactSpace (Subgroup.connectedComponentOfOne G) ↔
      youngConst p₁ p₂ G ≤ youngConst p₁ p₂ (Multiplicative ℝ) :=
    htfae.out 2 5
  have h27 : ¬ CompactSpace (Subgroup.connectedComponentOfOne G) ↔
      youngConst p₁ p₂ G ≠ 1 :=
    htfae.out 2 7
  rw [maxCompactDim_lt_lieDim_iff_not_compactSpace hG, ← hcomp_iff]
  exact ⟨h25, h27⟩

/-- `SL(2, ℝ)` belongs to class $\mathcal{A}$ (`IsFiniteSemisimpleCenterLieGroup`). -/
theorem isFiniteSemisimpleCenterLieGroup_sl2_real :
    IsFiniteSemisimpleCenterLieGroup SL(2, ℝ) := by
  rw [isFiniteSemisimpleCenterLieGroup_iff]
  refine ⟨PaperLib.TopologicalGroup.isFiniteDimRealLieGroup_sl2_real,
    PaperLib.TopologicalGroup.connectedSpace_sl2_real, ?_⟩
  let eqQ : (SL(2, ℝ) ⧸ TopologicalGroup.lieRadical SL(2, ℝ)) ≃* SL(2, ℝ) :=
    (QuotientGroup.congr _ (⊥ : Subgroup SL(2, ℝ)) (MulEquiv.refl SL(2, ℝ))
      ((Subgroup.map_id _).trans PaperLib.TopologicalGroup.lieRadical_sl2_real)).trans
      QuotientGroup.quotientBot
  have _ : Finite (Subgroup.center SL(2, ℝ)) := Matrix.SpecialLinearGroup.finite_center
  refine Finite.of_injective
    (fun z : Subgroup.center (SL(2, ℝ) ⧸ TopologicalGroup.lieRadical SL(2, ℝ)) ↦
      (⟨eqQ z.1, Subgroup.mem_center_iff.mpr fun g ↦ by
        rw [← eqQ.apply_symm_apply g, ← map_mul, ← map_mul,
          Subgroup.mem_center_iff.mp z.2 (eqQ.symm g)]⟩ : Subgroup.center SL(2, ℝ)))
    fun a b hab ↦ Subtype.ext (eqQ.injective (congrArg Subtype.val hab))

/-- **Global `SL(2, ℝ)` upper bound** (`eq:SL2-bound`): for all admissible Young exponents
$(p_1, p_2)$, $Y(p_1, p_2; \mathrm{SL}_2(\mathbb{R})) \le Y(p_1, p_2; \mathbb{R})^2$. -/
theorem youngConst_sl2_real_le {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : LocallyCompactSpace SL(2, ℝ) :=
      isFiniteSemisimpleCenterLieGroup_sl2_real.locallyCompactSpace
    let _ : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
    let _ : BorelSpace SL(2, ℝ) := ⟨rfl⟩
    youngConst p₁ p₂ SL(2, ℝ) ≤ youngConst p₁ p₂ (Multiplicative ℝ) ^ 2 := by
  let _ : LocallyCompactSpace SL(2, ℝ) :=
    isFiniteSemisimpleCenterLieGroup_sl2_real.locallyCompactSpace
  let _ : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
  let _ : BorelSpace SL(2, ℝ) := ⟨rfl⟩
  dsimp only
  have hbound := youngConst_noncompact_dim_bound isFiniteSemisimpleCenterLieGroup_sl2_real h
  rwa [PaperLib.TopologicalGroup.lieDim_sl2_real,
    PaperLib.TopologicalGroup.maxCompactDim_sl2_real] at hbound

/-- **Global `SL(2, ℝ)` lower bound**: for all admissible Young exponents $(p_1, p_2)$,
$Y(p_1, p_2; \mathbb{R})^3 \le Y(p_1, p_2; \mathrm{SL}_2(\mathbb{R}))$. -/
theorem youngConst_real_cube_le_sl2_real {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : LocallyCompactSpace SL(2, ℝ) :=
      isFiniteSemisimpleCenterLieGroup_sl2_real.locallyCompactSpace
    let _ : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
    let _ : BorelSpace SL(2, ℝ) := ⟨rfl⟩
    youngConst p₁ p₂ (Multiplicative ℝ) ^ 3 ≤ youngConst p₁ p₂ SL(2, ℝ) := by
  let _ : LocallyCompactSpace SL(2, ℝ) :=
    isFiniteSemisimpleCenterLieGroup_sl2_real.locallyCompactSpace
  let _ : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
  let _ : BorelSpace SL(2, ℝ) := ⟨rfl⟩
  have _ : SecondCountableTopology SL(2, ℝ) :=
    isFiniteSemisimpleCenterLieGroup_sl2_real.secondCountableTopology
  dsimp only
  have hlb := youngConst_real_pow_lieDim_le
    PaperLib.TopologicalGroup.isFiniteDimRealLieGroup_sl2_real h
  rwa [PaperLib.TopologicalGroup.lieDim_sl2_real] at hlb

/-- **Local `SL(2, ℝ)` bound** (`Young-subgroup-English.tex`, Section 2.2, lines 401--402): for
all admissible Young exponents $(p_1, p_2)$ and any $Y_0 > Y(p_1, p_2; \mathbb{R})^3$, there exists
an open identity neighborhood $V \subseteq \mathrm{SL}_2(\mathbb{R})$ on which `twistedConv`
satisfies Young's convolution inequality with constant $Y_0$. -/
theorem exists_open_twistedConv_le_sl2_real
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) {Y₀ : ℝ}
    (hY₀ : youngConst p₁ p₂ (Multiplicative ℝ) ^ 3 < Y₀) :
    let _ : LocallyCompactSpace SL(2, ℝ) :=
      isFiniteSemisimpleCenterLieGroup_sl2_real.locallyCompactSpace
    let _ : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
    let _ : BorelSpace SL(2, ℝ) := ⟨rfl⟩
    ∀ (μ : Measure SL(2, ℝ)) [μ.IsHaarMeasure],
      ∃ V : Set SL(2, ℝ), IsOpen V ∧ (1 : SL(2, ℝ)) ∈ V ∧
        ∀ φ₁ φ₂ : SL(2, ℝ) → ℂ, Measurable φ₁ → Measurable φ₂ →
          (∀ x, x ∉ V → φ₁ x = 0) → (∀ x, x ∉ V → φ₂ x = 0) →
          eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ ≤
            ENNReal.ofReal Y₀ * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  let _ : LocallyCompactSpace SL(2, ℝ) :=
    isFiniteSemisimpleCenterLieGroup_sl2_real.locallyCompactSpace
  let _ : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
  let _ : BorelSpace SL(2, ℝ) := ⟨rfl⟩
  have _ : T2Space SL(2, ℝ) := isFiniteSemisimpleCenterLieGroup_sl2_real.t2Space
  dsimp only
  intro μ _
  refine exists_open_twistedConv_le_of_isFiniteDimRealLieGroup
    PaperLib.TopologicalGroup.isFiniteDimRealLieGroup_sl2_real μ h ?_
  rwa [PaperLib.TopologicalGroup.lieDim_sl2_real]

end ConnectedAndSL2

end Papers.arxiv_2302_01084
