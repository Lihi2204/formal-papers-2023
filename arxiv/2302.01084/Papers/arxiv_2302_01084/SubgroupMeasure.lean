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

public import Papers.arxiv_2302_01084.Boundary

import PaperLib.MeasureTheory.Constructions.OpenSection
import PaperLib.Topology.LocallyCompactGroupLie.QuotientInd
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma

/-!
# Representing the Haar Measure via a Closed Subgroup

This module formalizes Section 4.1 (Lemma 4.1 and Example 4.2) of Takashi Satomi, *Inequality on
the optimal constant of Young's convolution inequality for locally compact groups and their closed
subgroups*, establishing the Borel structure on $X := H \backslash G$ and $G / H$, the modular
extension $\delta : G \to \mathbb{R}_{> 0}$ and quotient measure $d\overline{g}$ on $X$ (Lemma 4.1),
and the right-coset representations of $L^p$ norms and twisted convolution (Example 4.2), all
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

/-! ### Right-Coset Space $X := H \backslash G$ and Quotient Borel Structure -/

/-- The right-coset space $X := H \backslash G$ of a subgroup $H \le G$. -/
abbrev RightCoset {G : Type*} [Group G] (H : Subgroup G) : Type _ :=
  Quotient (QuotientGroup.rightRel H)
/-- The canonical right-coset projection $G \to H \backslash G$, $g \mapsto \overline{g} = H g$. -/
abbrev rightCosetMk {G : Type*} [Group G] (H : Subgroup G) : G → RightCoset H := Quotient.mk''

section RightCosetBasic
variable {G : Type*} [Group G]
theorem rightCosetMk_surjective (H : Subgroup G) : Function.Surjective (rightCosetMk H) :=
  Quotient.mk''_surjective
theorem rightCosetMk_eq_iff {H : Subgroup G} {g₁ g₂ : G} :
    rightCosetMk H g₁ = rightCosetMk H g₂ ↔ ∃ h : H, (h : G) * g₁ = g₂ := by
  rw [Quotient.eq'', QuotientGroup.rightRel_apply]
  exact ⟨fun hm ↦ ⟨⟨g₂ * g₁⁻¹, hm⟩, by simp⟩, fun ⟨h, hh⟩ ↦ hh ▸ by simp⟩
@[simp] theorem rightCosetMk_mul_left (H : Subgroup G) (h : H) (g : G) :
    rightCosetMk H ((h : G) * g) = rightCosetMk H g :=
  rightCosetMk_eq_iff.mpr ⟨h⁻¹, inv_mul_cancel_left (h : G) g⟩
theorem isOpenQuotientMap_rightCosetMk [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : IsOpenQuotientMap (rightCosetMk H) :=
  ContRepresentation.isOpenQuotientMap_rightCosetMk H
@[fun_prop] theorem continuous_rightCosetMk [TopologicalSpace G] (H : Subgroup G) :
    Continuous (rightCosetMk H) := continuous_quotient_mk'
theorem isOpenMap_rightCosetMk [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsOpenMap (rightCosetMk H) := (isOpenQuotientMap_rightCosetMk H).isOpenMap
@[fun_prop] theorem measurable_rightCosetMk [MeasurableSpace G] (H : Subgroup G) :
    Measurable (rightCosetMk H) := measurable_quotient_mk''
theorem t2Space_rightCoset [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : T2Space (RightCoset H) :=
  ContRepresentation.t2Space_rightCoset_of_isClosed hH
theorem locallyCompactSpace_rightCoset [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (H : Subgroup G) : LocallyCompactSpace (RightCoset H) :=
  (isOpenQuotientMap_rightCosetMk H).locallyCompactSpace
theorem secondCountableTopology_rightCoset [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (H : Subgroup G) : SecondCountableTopology (RightCoset H) :=
  (isOpenQuotientMap_rightCosetMk H).secondCountableTopology
theorem sigmaCompactSpace_rightCoset [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (H : Subgroup G) :
    SigmaCompactSpace (RightCoset H) := by
  have _ := locallyCompactSpace_rightCoset H; have _ := secondCountableTopology_rightCoset H
  infer_instance
theorem t2Space_quotientGroup [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) : T2Space (G ⧸ H) := by
  have _ : IsClosed (H : Set G) := hH; infer_instance
theorem locallyCompactSpace_quotientGroup [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (H : Subgroup G) : LocallyCompactSpace (G ⧸ H) :=
  QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
theorem secondCountableTopology_quotientGroup [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (H : Subgroup G) : SecondCountableTopology (G ⧸ H) :=
  QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
end RightCosetBasic

private lemma exists_borel_section {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T1Space Y] {q : X → Y}
    (hq_c : Continuous q) (hq_o : IsOpenMap q) (hq_s : Function.Surjective q) :
    ∃ c : Y → X, @Measurable Y X (borel Y) _ c ∧ ∀ y, q (c y) = y := by
  let _ : MeasurableSpace Y := borel Y; have _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨c, hc⟩ := exists_isBorelRightInverse_of_isOpenMap hq_c hq_o hq_s
  exact ⟨c, hc.measurable, hc.apply_eq⟩

private lemma borelSpace_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T1Space Y] [MeasurableSpace Y]
    {q : X → Y} (hq_c : Continuous q) (hq_o : IsOpenMap q) (hq_s : Function.Surjective q)
    (hq_iff : ∀ s : Set Y, MeasurableSet s ↔ MeasurableSet (q ⁻¹' s)) : BorelSpace Y := by
  obtain ⟨c, hc_m, hc_eq⟩ := exists_borel_section hq_c hq_o hq_s
  refine ⟨le_antisymm (fun s hs ↦ ?_)
    (MeasurableSpace.generateFrom_le fun u hu ↦ (hq_iff u).mpr (hu.preimage hq_c).measurableSet)⟩
  exact (show s = c ⁻¹' (q ⁻¹' s) by ext y; simp [hc_eq y]) ▸ hc_m ((hq_iff s).mp hs)

section QuotientBorel
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
theorem borelSpace_rightCoset {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    BorelSpace (RightCoset H) := by
  have _ := t2Space_rightCoset hH
  exact borelSpace_of_isOpenMap (continuous_rightCosetMk H) (isOpenMap_rightCosetMk H)
    (rightCosetMk_surjective H) fun _ ↦ Iff.rfl
theorem borelSpace_quotientGroup (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G)) :
    BorelSpace (G ⧸ H) := by
  have _ := t2Space_quotientGroup H hH
  exact borelSpace_of_isOpenMap continuous_quotient_mk' QuotientGroup.isOpenQuotientMap_mk.isOpenMap
    Quotient.mk''_surjective fun _ ↦ Iff.rfl
/-- Joint measurability descent on $(H \backslash G) \times W$ for any measurable space $W$. -/
theorem measurable_of_rightCoset_prod_left {H : Subgroup G} (hH : IsClosed (H : Set G))
    {W β : Type*} [MeasurableSpace W] [MeasurableSpace β] {Φ : RightCoset H × W → β}
    (hΦ : Measurable (fun p : G × W ↦ Φ (rightCosetMk H p.1, p.2))) : Measurable Φ := by
  have _ := t2Space_rightCoset hH; have _ := borelSpace_rightCoset hH
  obtain ⟨c, hc⟩ := exists_isBorelRightInverse_of_isOpenMap
    (continuous_rightCosetMk H) (isOpenMap_rightCosetMk H) (rightCosetMk_surjective H)
  exact (show Φ = (fun p : G × W ↦ Φ (rightCosetMk H p.1, p.2)) ∘ Prod.map c id by
    ext ⟨x, _⟩; simp [hc.apply_eq x]) ▸ hΦ.comp (hc.measurable.prodMap measurable_id)
/-- Joint measurability descent on $W \times (H \backslash G)$ for any measurable space $W$. -/
theorem measurable_of_rightCoset_prod_right {H : Subgroup G} (hH : IsClosed (H : Set G))
    {W β : Type*} [MeasurableSpace W] [MeasurableSpace β] {Φ : W × RightCoset H → β}
    (hΦ : Measurable (fun p : W × G ↦ Φ (p.1, rightCosetMk H p.2))) : Measurable Φ := by
  have hm : Measurable (Φ ∘ Prod.swap) := measurable_of_rightCoset_prod_left hH
    (by simpa [Function.comp_def] using hΦ.comp measurable_swap)
  simpa [Function.comp_def] using hm.comp measurable_swap
/-- Joint measurability descent on $(H \backslash G) \times (H \backslash G)$. -/
theorem measurable_of_rightCoset_prod_mk {H : Subgroup G} (hH : IsClosed (H : Set G))
    {β : Type*} [MeasurableSpace β] {Φ : RightCoset H × RightCoset H → β}
    (hΦ : Measurable (fun p : G × G ↦ Φ (rightCosetMk H p.1, rightCosetMk H p.2))) :
    Measurable Φ := by
  have _ := t2Space_rightCoset hH; have _ := borelSpace_rightCoset hH
  obtain ⟨c, hc⟩ := exists_isBorelRightInverse_of_isOpenMap
    (continuous_rightCosetMk H) (isOpenMap_rightCosetMk H) (rightCosetMk_surjective H)
  exact (show Φ = (fun p : G × G ↦ Φ (rightCosetMk H p.1, rightCosetMk H p.2)) ∘ Prod.map c c by
    ext ⟨x, y⟩; simp [hc.apply_eq]) ▸ hΦ.comp (hc.measurable.prodMap hc.measurable)
end QuotientBorel

/-! ### Lemma 4.1: Modular Extension and Right-Coset Quotient Measure -/

section ModularExtension
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
/-- Predicate characterizing Lemma 4.1(1): $\delta : G \to \mathbb{R}_{> 0}$ is continuous,
extends $\Delta_H$, and makes $(\int_H \phi(h g) \, d\mu_H(h)) \delta(g)$ left-$H$-invariant. -/
def IsModularExtension (H : Subgroup G) [LocallyCompactSpace H] (μH : Measure H)
    (δ : G → ℝ) : Prop :=
  Continuous δ ∧ (∀ g : G, 0 < δ g) ∧ (∀ h : H, δ (h : G) = modularFun H h) ∧
    ∀ φ : G → ℂ, Measurable φ → ∀ (h' : H) (g : G),
      (∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH) * (δ ((h' : G) * g) : ℂ) =
        (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ)
theorem isModularExtension_def (H : Subgroup G) [LocallyCompactSpace H] (μH : Measure H)
    (δ : G → ℝ) : IsModularExtension H μH δ = (Continuous δ ∧ (∀ g : G, 0 < δ g) ∧
    (∀ h : H, δ (h : G) = modularFun H h) ∧ ∀ φ : G → ℂ, Measurable φ → ∀ (h' : H) (g : G),
      (∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH) * (δ ((h' : G) * g) : ℂ) =
        (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ)) := by rfl
@[simp, grind =] theorem isModularExtension_iff {H : Subgroup G} [LocallyCompactSpace H]
    {μH : Measure H} {δ : G → ℝ} : IsModularExtension H μH δ ↔ Continuous δ ∧
    (∀ g : G, 0 < δ g) ∧ (∀ h : H, δ (h : G) = modularFun H h) ∧
    ∀ φ : G → ℂ, Measurable φ → ∀ (h' : H) (g : G),
      (∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH) * (δ ((h' : G) * g) : ℂ) =
        (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ) := by rfl
theorem IsModularExtension.continuous {H : Subgroup G} [LocallyCompactSpace H] {μH : Measure H}
    {δ : G → ℝ} (hδ : IsModularExtension H μH δ) : Continuous δ := hδ.1
theorem IsModularExtension.pos {H : Subgroup G} [LocallyCompactSpace H] {μH : Measure H}
    {δ : G → ℝ} (hδ : IsModularExtension H μH δ) (g : G) : 0 < δ g := hδ.2.1 g
theorem IsModularExtension.nonneg {H : Subgroup G} [LocallyCompactSpace H] {μH : Measure H}
    {δ : G → ℝ} (hδ : IsModularExtension H μH δ) (g : G) : 0 ≤ δ g := (hδ.pos g).le
theorem IsModularExtension.ne_zero {H : Subgroup G} [LocallyCompactSpace H] {μH : Measure H}
    {δ : G → ℝ} (hδ : IsModularExtension H μH δ) (g : G) : δ g ≠ 0 := (hδ.pos g).ne'
theorem IsModularExtension.coe_eq_modularFun {H : Subgroup G} [LocallyCompactSpace H]
    {μH : Measure H} {δ : G → ℝ} (hδ : IsModularExtension H μH δ) (h : H) :
    δ (h : G) = modularFun H h := hδ.2.2.1 h
theorem IsModularExtension.one {H : Subgroup G} [LocallyCompactSpace H] {μH : Measure H}
    {δ : G → ℝ} (hδ : IsModularExtension H μH δ) : δ 1 = 1 := by simpa using hδ.coe_eq_modularFun 1
end ModularExtension

private lemma integral_mul_right_eq_div_modularFun {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular] (ψ : H → ℂ) (h' : H) :
    ∫ h : H, ψ (h * h') ∂μH = ((modularFun H h' : ℂ)⁻¹) * ∫ h : H, ψ h ∂μH := by
  have h1 : ∫ h : H, ψ (h * h') ∂μH = ∫ h : H, ψ (h⁻¹ * h') / (modularFun H h : ℂ) ∂μH := by
    simpa only [inv_inv] using
      integral_inv_eq_integral_div_modularFun (μ := μH) (fun u ↦ ψ (u⁻¹ * h'))
  have h2 : ∫ h : H, ψ h ∂μH = ∫ h : H, ψ h⁻¹ / (modularFun H h : ℂ) ∂μH := by
    simpa only [inv_inv] using integral_inv_eq_integral_div_modularFun (μ := μH) (fun u ↦ ψ u⁻¹)
  rw [h1, ← integral_mul_left_eq_self (fun h ↦ ψ (h⁻¹ * h') / (modularFun H h : ℂ)) h',
    h2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only; rw [mul_inv_rev, inv_mul_cancel_right, modularFun_mul, Complex.ofReal_mul,
    div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

section ModularExtensionHaar
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [LocallyCompactSpace H] {μH : Measure H} [μH.IsHaarMeasure] {δ : G → ℝ}

private lemma integral_mul_left_of_delta_mul
    (hδ_mul : ∀ (h : H) (g : G), δ ((h : G) * g) = modularFun H h * δ g)
    (φ : G → ℂ) (h' : H) (g : G) :
    (∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH) * (δ ((h' : G) * g) : ℂ) =
      (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hrw : ∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH =
      ((modularFun H h' : ℂ)⁻¹) * ∫ h : H, φ ((h : G) * g) ∂μH := by
    simpa only [Subgroup.coe_mul, mul_assoc] using
      integral_mul_right_eq_div_modularFun μH (fun h : H ↦ φ ((h : G) * g)) h'
  have hm : (modularFun H h' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modularFun_ne_zero h')
  rw [hrw, hδ_mul h' g, Complex.ofReal_mul]
  calc (((modularFun H h' : ℂ)⁻¹) * ∫ h : H, φ ((h : G) * g) ∂μH) *
        ((modularFun H h' : ℂ) * (δ g : ℂ))
      = (∫ h : H, φ ((h : G) * g) ∂μH) *
          (((modularFun H h' : ℂ)⁻¹) * (modularFun H h' : ℂ)) * (δ g : ℂ) := by ring
    _ = (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ) := by rw [inv_mul_cancel₀ hm, mul_one]

/-- Any $\delta$ satisfying `IsModularExtension` satisfies $\delta(h' g) = \Delta_H(h') \delta(g)$
(`eq:delta-distribute-obtain`). -/
theorem IsModularExtension.mul_left (hδ : IsModularExtension H μH δ)
    (h' : H) (g : G) : δ ((h' : G) * g) = modularFun H h' * δ g := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : H)
  let S : Set G := (· * g⁻¹) ⁻¹' (((↑) : H → G) '' K)
  have hS_meas : MeasurableSet S := ((hK_comp.image continuous_subtype_val).isClosed.measurableSet
    ).preimage (measurable_id.mul_const g⁻¹)
  let φ : G → ℂ := S.indicator fun _ ↦ 1
  have hφ_on : (fun h : H ↦ φ ((h : G) * g)) = K.indicator fun _ ↦ 1 := by
    ext h; have hmem : (h : G) * g ∈ S ↔ h ∈ K := by
      simp [S, mul_inv_cancel_right, Subtype.val_injective.mem_set_image]
    by_cases hh : h ∈ K <;> simp [φ, hh, hmem.mpr, mt hmem.mp]
  have hK_pos : 0 < μH K := (isOpen_interior.measure_pos μH
    ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩).trans_le (measure_mono interior_subset)
  have hint_ne : ∫ h : H, φ ((h : G) * g) ∂μH ≠ 0 := by
    rw [hφ_on, integral_indicator_const (1 : ℂ) hK_comp.isClosed.measurableSet,
      Complex.real_smul, mul_one, Ne, Complex.ofReal_eq_zero]
    exact (ENNReal.toReal_pos hK_pos.ne' hK_comp.measure_lt_top.ne).ne'
  have h1 := hδ.2.2.2 φ (measurable_const.indicator hS_meas) h' g
  have h2 : ∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH =
      ((modularFun H h' : ℂ)⁻¹) * ∫ h : H, φ ((h : G) * g) ∂μH := by
    simpa only [Subgroup.coe_mul, mul_assoc] using
      integral_mul_right_eq_div_modularFun μH (fun h : H ↦ φ ((h : G) * g)) h'
  rw [h2, mul_assoc, mul_comm _ (δ ((h' : G) * g) : ℂ), ← mul_assoc] at h1
  have h3 : ((modularFun H h' : ℂ)⁻¹) * (δ ((h' : G) * g) : ℂ) = (δ g : ℂ) :=
    mul_right_cancel₀ hint_ne (by simpa [mul_comm, mul_left_comm] using h1)
  have hm : (modularFun H h' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modularFun_ne_zero h')
  exact Complex.ofReal_injective
    (by rw [Complex.ofReal_mul, ← h3, ← mul_assoc, mul_inv_cancel₀ hm, one_mul])

theorem IsModularExtension.mul_left_coe (hδ : IsModularExtension H μH δ)
    (h' : H) (g : G) : δ ((h' : G) * g) = δ (h' : G) * δ g := by
  rw [hδ.mul_left h' g, hδ.coe_eq_modularFun h']
theorem IsModularExtension.lintegral_mul_left_eq (hδ : IsModularExtension H μH δ)
    (f : G → ℝ≥0∞) (h' : H) (g : G) :
    (∫⁻ h : H, f ((h : G) * ((h' : G) * g)) ∂μH) * ENNReal.ofReal (δ ((h' : G) * g)) =
      (∫⁻ h : H, f ((h : G) * g) ∂μH) * ENNReal.ofReal (δ g) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hrw : (∫⁻ h : H, f ((h : G) * ((h' : G) * g)) ∂μH) =
      ENNReal.ofReal (modularFun H h')⁻¹ * ∫⁻ h : H, f ((h : G) * g) ∂μH := by
    simpa only [Subgroup.coe_mul, mul_assoc] using
      lintegral_mul_right_eq_div_modularFun (μ := μH) (fun h : H ↦ f ((h : G) * g)) h'
  rw [hrw, hδ.mul_left h' g, ENNReal.ofReal_mul (modularFun_nonneg h')]
  calc (ENNReal.ofReal (modularFun H h')⁻¹ * ∫⁻ h : H, f ((h : G) * g) ∂μH) *
        (ENNReal.ofReal (modularFun H h') * ENNReal.ofReal (δ g))
      = (∫⁻ h : H, f ((h : G) * g) ∂μH) *
          (ENNReal.ofReal (modularFun H h')⁻¹ * ENNReal.ofReal (modularFun H h')) *
          ENNReal.ofReal (δ g) := by ring
    _ = (∫⁻ h : H, f ((h : G) * g) ∂μH) * ENNReal.ofReal (δ g) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (modularFun_nonneg h')),
          inv_mul_cancel₀ (modularFun_ne_zero h'), ENNReal.ofReal_one, mul_one]
theorem IsModularExtension.integral_mul_left_eq (hδ : IsModularExtension H μH δ)
    (φ : G → ℂ) (h' : H) (g : G) :
    (∫ h : H, φ ((h : G) * ((h' : G) * g)) ∂μH) * (δ ((h' : G) * g) : ℂ) =
      (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ) :=
  integral_mul_left_of_delta_mul hδ.mul_left φ h' g
theorem isModularExtension_of_mul_left (hδ_cont : Continuous δ) (hδ_pos : ∀ g : G, 0 < δ g)
    (hδ_one : δ 1 = 1) (hδ_mul : ∀ (h : H) (g : G), δ ((h : G) * g) = modularFun H h * δ g) :
    IsModularExtension H μH δ :=
  ⟨hδ_cont, hδ_pos, fun h ↦ by simpa [hδ_one] using hδ_mul h 1,
    fun φ _ h' g ↦ integral_mul_left_of_delta_mul hδ_mul φ h' g⟩
end ModularExtensionHaar

section CutoffAndQuotientMeasure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma exists_rightCoset_cutoff {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ b : G → ℝ, Continuous b ∧ (∀ g : G, 0 ≤ b g) ∧ (∀ g : G, ∃ h : H, 1 ≤ b ((h : G) * g)) ∧
      ∀ K : Set (RightCoset H), IsCompact K →
        ∃ L : Set G, IsCompact L ∧ rightCosetMk H ⁻¹' K ∩ Function.support b ⊆ L := by
  have _ := t2Space_rightCoset hH; have _ := locallyCompactSpace_rightCoset H
  have _ := sigmaCompactSpace_rightCoset H; let π := rightCosetMk H
  let D₀ := CompactExhaustion.choice (RightCoset H); let D := D₀.shiftr
  let C := CompactExhaustion.choice G
  let K (n : ℕ) : Set (RightCoset H) := D (n + 1) \ interior (D n)
  let V (n : ℕ) : Set (RightCoset H) := interior (D (n + 2)) \ D (n - 1)
  have hK_c : ∀ n, IsCompact (K n) := fun n ↦ (D.isCompact (n + 1)).diff isOpen_interior
  have hV_o : ∀ n, IsOpen (V n) := fun n ↦ isOpen_interior.sdiff (D.isCompact (n - 1)).isClosed
  have hKV : ∀ n, K n ⊆ V n := fun n _ hx ↦ ⟨D.subset_interior_succ (n + 1) hx.1, fun hm ↦
    hx.2 (by cases n with | zero => exact hm.elim | succ m => exact D.subset_interior_succ m hm)⟩
  have hcov : ∀ n, ∃ k, K n ⊆ π '' (C k) := fun n ↦ by
    obtain ⟨k, hk⟩ := (hK_c n).elim_directed_cover (fun k ↦ π '' interior (C k))
      (fun _ ↦ isOpenMap_rightCosetMk H _ isOpen_interior)
      (fun x _ ↦ by
        obtain ⟨g, rfl⟩ := rightCosetMk_surjective H x; rcases C.exists_mem g with ⟨k, hgk⟩
        exact mem_iUnion.mpr ⟨k + 1, g, C.subset_interior_succ k hgk, rfl⟩)
      (Monotone.directed_le fun _ _ hij ↦ image_mono (interior_mono (C.subset hij)))
    exact ⟨k, hk.trans (image_mono interior_subset)⟩
  choose k hk using hcov
  have hury : ∀ n, ∃ f : C(G, ℝ), Set.EqOn f 1 (C (k n) ∩ π ⁻¹' (K n)) ∧
      IsCompact (tsupport f) ∧ tsupport f ⊆ π ⁻¹' (V n) ∧ ∀ g, f g ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    exists_continuousMap_one_of_isCompact_subset_isOpen
      ((C.isCompact (k n)).inter_right ((hK_c n).isClosed.preimage (continuous_rightCosetMk H)))
      ((hV_o n).preimage (continuous_rightCosetMk H))
      (inter_subset_right.trans (preimage_mono (hKV n)))
  choose f hf_one hf_comp hf_supp hf_Icc using hury
  let b : G → ℝ := fun g ↦ ∑' n : ℕ, f n g
  have hb_sum : ∀ {m : ℕ} {g : G}, π g ∈ D (m + 1) →
      b g = ∑ n ∈ Finset.range (m + 2), f n g := fun hg ↦ tsum_eq_sum fun n hn ↦ by_contra
    fun hne ↦ (hf_supp n (subset_tsupport _ hne)).2
      (D.subset (by have := Finset.mem_range.not.mp hn; omega) hg)
  have hsum_c : ∀ N : ℕ, Continuous (fun g : G ↦ ∑ n ∈ Finset.range N, f n g) := fun N ↦ by
    induction N with
    | zero => simpa using continuous_const
    | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (f N).continuous
  refine ⟨b, continuous_iff_continuousAt.mpr fun g ↦ ?_,
    fun g ↦ tsum_nonneg fun n ↦ (hf_Icc n g).1, fun g ↦ ?_, fun KX hKX ↦ ?_⟩
  · set m := D₀.find (π g)
    exact (hsum_c (m + 3)).continuousAt.congr_of_eventuallyEq (Filter.mem_of_superset
      ((isOpen_interior.preimage (continuous_rightCosetMk H)).mem_nhds
        (D.subset_interior_succ (m + 1) (D₀.mem_find (π g))))
      fun _ hg' ↦ hb_sum (m := m + 1) (interior_subset hg'))
  · set n := D₀.find (π g); have hs := D₀.mem_sdiff_shiftr_find (π g)
    have hπg_K : π g ∈ K n := ⟨hs.1, fun hint ↦ hs.2 (interior_subset hint)⟩
    obtain ⟨g₁, hg₁C, hg₁_eq⟩ := hk n hπg_K; obtain ⟨h, hh⟩ := rightCosetMk_eq_iff.mp hg₁_eq.symm
    have hπg₁ : π g₁ ∈ K n := by simpa [hg₁_eq] using hπg_K
    refine ⟨h, ?_⟩; rw [hh, hb_sum (m := n) hπg₁.1]
    exact (hf_one n ⟨hg₁C, hπg₁⟩).symm.trans_le
      (Finset.single_le_sum (fun i _ ↦ (hf_Icc i g₁).1) (Finset.mem_range.mpr (by omega)))
  · obtain ⟨M, hM⟩ := D.exists_superset_of_isCompact hKX
    refine ⟨⋃ n ∈ Finset.range (M + 3), tsupport (f n),
      Finset.isCompact_biUnion _ fun n _ ↦ hf_comp n, fun g ⟨hgK, hgb⟩ ↦ ?_⟩
    rw [Function.mem_support, hb_sum (D.subset (Nat.le_succ M) (hM hgK))] at hgb
    obtain ⟨n, hn_m, hfn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgb
    exact mem_biUnion (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hn_m) (by omega)))
      (subset_tsupport (f n) hfn)

omit [T2Space G] [SecondCountableTopology G] in
private lemma cutoff_fiber_props_aux {H : Subgroup G} (hH : IsClosed (H : Set G))
    (μH : Measure H) [μH.IsHaarMeasure] (e : H ≃ₜ H) {b : G → ℝ}
    (hb_c : Continuous b) (hb_nn : ∀ g, 0 ≤ b g) (hb_one : ∀ g : G, ∃ h : H, 1 ≤ b ((h : G) * g))
    (hb_supp : ∀ K : Set (RightCoset H), IsCompact K →
      ∃ L : Set G, IsCompact L ∧ rightCosetMk H ⁻¹' K ∩ Function.support b ⊆ L) :
    Continuous (fun g : G ↦ ∫ h : H, b (((e h : H) : G) * g) ∂μH) ∧
      (∀ g : G, 0 < ∫ h : H, b (((e h : H) : G) * g) ∂μH) ∧
      (∀ g : G, Integrable (fun h : H ↦ b (((e h : H) : G) * g)) μH) := by
  have _ := locallyCompactSpace_rightCoset H
  have hloc : ∀ g₀ : G, ∃ S ∈ 𝓝 g₀, ∃ KH : Set H, IsCompact KH ∧
      ∀ g ∈ S, ∀ h : H, h ∉ KH → b (((e h : H) : G) * g) = 0 := fun g₀ ↦ by
    obtain ⟨KX, hKX_c, hKX_n⟩ := exists_compact_mem_nhds (rightCosetMk H g₀)
    obtain ⟨WG, hWG_c, hWG_n⟩ := exists_compact_mem_nhds g₀
    obtain ⟨L, hL_c, hL_sub⟩ := hb_supp KX hKX_c
    refine ⟨rightCosetMk H ⁻¹' KX ∩ WG,
      Filter.inter_mem ((continuous_rightCosetMk H).continuousAt hKX_n) hWG_n,
      e ⁻¹' (((↑) : H → G) ⁻¹' (L * WG⁻¹)), e.isCompact_preimage.mpr
        ((Topology.IsClosedEmbedding.subtypeVal hH).isCompact_preimage (hL_c.mul hWG_c.inv)),
      fun g ⟨hgK, hgW⟩ h hhK ↦ by_contra fun hne ↦ hhK ⟨((e h : H) : G) * g,
        hL_sub ⟨by simpa using hgK, hne⟩, g⁻¹, Set.inv_mem_inv.mpr hgW, mul_inv_cancel_right _ g⟩⟩
  have hcs : ∀ g : G, HasCompactSupport (fun h : H ↦ b (((e h : H) : G) * g)) := fun g ↦ by
    obtain ⟨S, hS_n, KH, hKH_c, hv⟩ := hloc g
    exact HasCompactSupport.of_support_subset_isCompact hKH_c fun h hh ↦
      by_contra fun hnot ↦ hh (hv g (mem_of_mem_nhds hS_n) h hnot)
  have hc_h : ∀ g : G, Continuous (fun h : H ↦ b (((e h : H) : G) * g)) := fun _ ↦
    hb_c.comp ((continuous_subtype_val.comp e.continuous).mul continuous_const)
  refine ⟨continuous_iff_continuousAt.mpr fun g₀ ↦ ?_, fun g ↦ ?_,
    fun g ↦ (hc_h g).integrable_of_hasCompactSupport (hcs g)⟩
  · obtain ⟨S, hS_n, KH, hKH_c, hv⟩ := hloc g₀
    exact (continuousOn_integral_of_compact_support (f := fun g (h : H) ↦ b (((e h : H) : G) * g))
      hKH_c (hb_c.comp (((continuous_subtype_val.comp e.continuous).comp continuous_snd).mul
        continuous_fst)).continuousOn fun g h hg hh ↦ hv g hg h hh).continuousAt hS_n
  · obtain ⟨h₀, hh₀⟩ := hb_one g
    exact (hc_h g).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := e.symm h₀) (hcs g)
      (fun _ ↦ hb_nn _) (by simpa using (zero_lt_one.trans_le hh₀).ne')

/-- **Lemma 4.1(1)** (`lem:subgroup-measure`, item 1): existence of a continuous extension
$\delta : G \to \mathbb{R}_{> 0}$ of $\Delta_H$ satisfying `IsModularExtension H μH δ`. -/
theorem exists_modularExtension (H : Subgroup G) (hH : IsClosed (H : Set G))
    [LocallyCompactSpace H] (μH : Measure H) [μH.IsHaarMeasure] :
    ∃ δ : G → ℝ, IsModularExtension H μH δ := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨b, hb_c, hb_nn, hb_one, hb_supp⟩ := exists_rightCoset_cutoff hH
  obtain ⟨hI_c, hI_pos, _⟩ :=
    cutoff_fiber_props_aux hH μH (Homeomorph.refl H) hb_c hb_nn hb_one hb_supp
  let I : G → ℝ := fun g ↦ ∫ h : H, b ((h : G) * g) ∂μH
  have hI_sh : ∀ (h₀ : H) (g : G), I ((h₀ : G) * g) = (modularFun H h₀)⁻¹ * I g := fun h₀ g ↦ by
    have hC := integral_mul_right_eq_div_modularFun μH (fun h : H ↦ (b ((h : G) * g) : ℂ)) h₀
    simp only [Subgroup.coe_mul, mul_assoc] at hC
    have h1 := Complex.ofRealLI.integral_comp_comm (μ := μH) fun h : H ↦ b ((h : G) * (h₀ * g))
    have h2 := Complex.ofRealLI.integral_comp_comm (μ := μH) fun h : H ↦ b ((h : G) * g)
    exact Complex.ofReal_injective
      (by simpa [I, Subgroup.coe_mul, mul_assoc] using h1.symm.trans (hC.trans (congrArg _ h2)))
  refine ⟨fun g ↦ I 1 / I g, isModularExtension_of_mul_left
    (continuous_const.div hI_c fun g ↦ (hI_pos g).ne')
    (fun g ↦ div_pos (hI_pos 1) (hI_pos g)) (div_self (hI_pos 1).ne') fun h₀ g ↦ ?_⟩
  rw [hI_sh h₀ g, div_mul_eq_div_div_swap, div_inv_eq_mul, mul_comm]
end CutoffAndQuotientMeasure

/-! ### Right-Coset Fiber Integrals and Lemma 4.1(2) -/

section RightCosetFiberAndMeasure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [LocallyCompactSpace H] (μG : Measure G) (μH : Measure H)
  [μH.IsHaarMeasure] (δ : G → ℝ) (hδ : IsModularExtension H μH δ)

/-- Right-coset fiber `lintegral`
$\overline{g} \mapsto (\int_H^- f(h g) \, d\mu_H(h)) \delta(g)$. -/
noncomputable def rightCosetFiberLintegral (f : G → ℝ≥0∞) (x : RightCoset H) : ℝ≥0∞ :=
  Quotient.liftOn' x (fun g ↦ (∫⁻ h : H, f ((h : G) * g) ∂μH) * ENNReal.ofReal (δ g))
    fun g₁ g₂ hab ↦ by
      obtain ⟨h', rfl⟩ := rightCosetMk_eq_iff.mp (Quotient.eq''.mpr hab)
      exact (hδ.lintegral_mul_left_eq f h' g₁).symm
@[simp] theorem rightCosetFiberLintegral_mk (f : G → ℝ≥0∞) (g : G) :
    rightCosetFiberLintegral H μH δ hδ f (rightCosetMk H g) =
      (∫⁻ h : H, f ((h : G) * g) ∂μH) * ENNReal.ofReal (δ g) := by rfl
theorem measurable_rightCosetFiberLintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rightCosetFiberLintegral H μH δ hδ f) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  refine measurable_from_quotient.mpr ?_; simp_rw [Function.comp_def, rightCosetFiberLintegral_mk]
  exact ((hf.comp ((measurable_subtype_coe.comp measurable_fst).mul
    measurable_snd)).lintegral_prod_left').mul
    (ENNReal.measurable_ofReal.comp hδ.continuous.measurable)

/-- Right-coset complex Bochner fiber integral
$\overline{g} \mapsto (\int_H \phi(h g) \, d\mu_H(h)) \delta(g)$. -/
noncomputable def rightCosetFiberIntegral (φ : G → ℂ) (x : RightCoset H) : ℂ :=
  Quotient.liftOn' x (fun g ↦ (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ))
    fun g₁ g₂ hab ↦ by
      obtain ⟨h', rfl⟩ := rightCosetMk_eq_iff.mp (Quotient.eq''.mpr hab)
      exact (hδ.integral_mul_left_eq φ h' g₁).symm
@[simp] theorem rightCosetFiberIntegral_mk (φ : G → ℂ) (g : G) :
    rightCosetFiberIntegral H μH δ hδ φ (rightCosetMk H g) =
      (∫ h : H, φ ((h : G) * g) ∂μH) * (δ g : ℂ) := by rfl
theorem measurable_rightCosetFiberIntegral {φ : G → ℂ} (hφ : Measurable φ) :
    Measurable (rightCosetFiberIntegral H μH δ hδ φ) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  refine measurable_from_quotient.mpr ?_; simp_rw [Function.comp_def, rightCosetFiberIntegral_mk]
  exact (((hφ.comp ((measurable_subtype_coe.comp measurable_fst).mul
    measurable_snd)).stronglyMeasurable.integral_prod_left').measurable).mul
    (Complex.measurable_ofReal.comp hδ.continuous.measurable)

/-- Right-coset real Bochner fiber integral
$\overline{g} \mapsto (\int_H \phi(h g) \, d\mu_H(h)) \delta(g)$. -/
noncomputable def rightCosetFiberIntegralReal (φ : G → ℝ) (x : RightCoset H) : ℝ :=
  (rightCosetFiberIntegral H μH δ hδ (fun g ↦ (φ g : ℂ)) x).re
theorem rightCosetFiberIntegralReal_def (φ : G → ℝ) : rightCosetFiberIntegralReal H μH δ hδ φ =
    fun x ↦ (rightCosetFiberIntegral H μH δ hδ (fun g ↦ (φ g : ℂ)) x).re := by rfl
@[simp] theorem rightCosetFiberIntegralReal_mk (φ : G → ℝ) (g : G) :
    rightCosetFiberIntegralReal H μH δ hδ φ (rightCosetMk H g) =
      (∫ h : H, φ ((h : G) * g) ∂μH) * δ g := by
  rw [rightCosetFiberIntegralReal_def]; dsimp only; rw [rightCosetFiberIntegral_mk]
  have hc : ∫ h : H, (φ ((h : G) * g) : ℂ) ∂μH = ((∫ h : H, φ ((h : G) * g) ∂μH : ℝ) : ℂ) :=
    Complex.ofRealLI.integral_comp_comm (μ := μH) _
  rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Predicate characterizing a Borel measure $\nu$ on $X = H \backslash G$ satisfying Lemma 4.1(2)
with respect to left Haar measures $\mu_G$ on $G$ and $\mu_H$ on $H$ and $\delta$. -/
def IsRightCosetQuotientMeasure (ν : Measure (RightCoset H)) : Prop :=
  IsFiniteMeasureOnCompacts ν ∧ SigmaFinite ν ∧
    (∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x : RightCoset H, rightCosetFiberLintegral H μH δ hδ f x ∂ν = ∫⁻ g : G, f g ∂μG) ∧
    (∀ φ : G → ℂ, Integrable φ μG →
      ∫ x : RightCoset H, rightCosetFiberIntegral H μH δ hδ φ x ∂ν = ∫ g : G, φ g ∂μG)
theorem isRightCosetQuotientMeasure_def (ν : Measure (RightCoset H)) :
    IsRightCosetQuotientMeasure H μG μH δ hδ ν = (IsFiniteMeasureOnCompacts ν ∧ SigmaFinite ν ∧
      (∀ f : G → ℝ≥0∞, Measurable f →
        ∫⁻ x : RightCoset H, rightCosetFiberLintegral H μH δ hδ f x ∂ν = ∫⁻ g : G, f g ∂μG) ∧
      (∀ φ : G → ℂ, Integrable φ μG →
        ∫ x : RightCoset H, rightCosetFiberIntegral H μH δ hδ φ x ∂ν = ∫ g : G, φ g ∂μG)) := by rfl
@[simp, grind =] theorem isRightCosetQuotientMeasure_iff {ν : Measure (RightCoset H)} :
    IsRightCosetQuotientMeasure H μG μH δ hδ ν ↔ IsFiniteMeasureOnCompacts ν ∧ SigmaFinite ν ∧
      (∀ f : G → ℝ≥0∞, Measurable f →
        ∫⁻ x : RightCoset H, rightCosetFiberLintegral H μH δ hδ f x ∂ν = ∫⁻ g : G, f g ∂μG) ∧
      (∀ φ : G → ℂ, Integrable φ μG →
        ∫ x : RightCoset H, rightCosetFiberIntegral H μH δ hδ φ x ∂ν = ∫ g : G, φ g ∂μG) := by rfl
end RightCosetFiberAndMeasure

section QuotientMeasureProjections
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [LocallyCompactSpace H] {μG : Measure G} {μH : Measure H}
  [μH.IsHaarMeasure] {δ : G → ℝ} {hδ : IsModularExtension H μH δ} {ν : Measure (RightCoset H)}
theorem IsRightCosetQuotientMeasure.isFiniteMeasureOnCompacts
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) : IsFiniteMeasureOnCompacts ν := hν.1
theorem IsRightCosetQuotientMeasure.sigmaFinite
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) : SigmaFinite ν := hν.2.1
theorem lintegral_rightCosetQuotientMeasure (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : RightCoset H, rightCosetFiberLintegral H μH δ hδ f x ∂ν = ∫⁻ g : G, f g ∂μG :=
  hν.2.2.1 f hf
theorem integral_rightCosetQuotientMeasure (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {φ : G → ℂ} (hφ : Integrable φ μG) :
    ∫ x : RightCoset H, rightCosetFiberIntegral H μH δ hδ φ x ∂ν = ∫ g : G, φ g ∂μG :=
  hν.2.2.2 φ hφ
theorem integral_real_rightCosetQuotientMeasure (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {φ : G → ℝ} (hφ : Integrable φ μG) :
    ∫ x : RightCoset H, rightCosetFiberIntegralReal H μH δ hδ φ x ∂ν = ∫ g : G, φ g ∂μG := by
  have hC := hν.2.2.2 (fun g ↦ (φ g : ℂ)) (Complex.ofRealCLM.integrable_comp hφ)
  have hfib : rightCosetFiberIntegral H μH δ hδ (fun g ↦ (φ g : ℂ)) =
      fun x ↦ (rightCosetFiberIntegralReal H μH δ hδ φ x : ℂ) := by
    ext x; obtain ⟨g, rfl⟩ := rightCosetMk_surjective H x
    rw [rightCosetFiberIntegral_mk, rightCosetFiberIntegralReal_mk]
    exact (congrArg (· * (δ g : ℂ)) (Complex.ofRealLI.integral_comp_comm (μ := μH) _)).trans
      (Complex.ofReal_mul _ _).symm
  have hL := Complex.ofRealLI.integral_comp_comm (μ := ν) (rightCosetFiberIntegralReal H μH δ hδ φ)
  have hR := Complex.ofRealLI.integral_comp_comm (μ := μG) φ
  exact Complex.ofRealLI.injective (hL.symm.trans ((hfib ▸ hC).trans hR))
end QuotientMeasureProjections

/-- **Lemma 4.1(2)** (`lem:subgroup-measure`, item 2): existence of a locally finite
$\sigma$-finite Borel measure $\nu$ on $X = H \backslash G$ satisfying
`IsRightCosetQuotientMeasure H μG μH δ hδ ν`. -/
theorem exists_rightCosetQuotientMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    [LocallyCompactSpace H] (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] (δ : G → ℝ) (hδ : IsModularExtension H μH δ) :
    ∃ ν : Measure (RightCoset H), IsRightCosetQuotientMeasure H μG μH δ hδ ν := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ := t2Space_rightCoset hH; have _ := locallyCompactSpace_rightCoset H
  have _ := sigmaCompactSpace_rightCoset H; have _ := borelSpace_rightCoset hH
  obtain ⟨b, hb_c, hb_nn, hb_one, hb_supp⟩ := exists_rightCoset_cutoff hH
  obtain ⟨hw_c, hw_pos, hw_int⟩ :=
    cutoff_fiber_props_aux hH μH (Homeomorph.inv H) hb_c hb_nn hb_one hb_supp
  let w : G → ℝ := fun g ↦ ∫ h : H, b (((h⁻¹ : H) : G) * g) ∂μH
  have hw_inv : ∀ (h₀ : H) (g : G), w ((h₀ : G) * g) = w g := fun h₀ g ↦ by
    dsimp only [w]
    exact (congrArg (fun fn ↦ ∫ h : H, fn h ∂μH) (funext fun h : H ↦ by
      simp [mul_inv_rev, mul_assoc])).trans
      (integral_mul_left_eq_self (fun u : H ↦ b (((u⁻¹ : H) : G) * g)) h₀⁻¹)
  let c : G → ℝ := fun g ↦ b g / w g
  have hc_c : Continuous c := hb_c.div hw_c fun g ↦ (hw_pos g).ne'
  have hc_nn : ∀ g : G, 0 ≤ c g := fun g ↦ div_nonneg (hb_nn g) (hw_pos g).le
  have hc_eq : ∀ g : G, (fun h : H ↦ c (((h⁻¹ : H) : G) * g)) =
      fun h : H ↦ b (((h⁻¹ : H) : G) * g) / w g := by
    intro g; ext h; dsimp only [c]; rw [hw_inv h⁻¹ g]
  have hc_int1 : ∀ g : G, ∫ h : H, c (((h⁻¹ : H) : G) * g) ∂μH = 1 := fun g ↦ by
    rw [hc_eq g, integral_div]; exact div_self (hw_pos g).ne'
  have hc_lint1 : ∀ g : G, ∫⁻ h : H, ENNReal.ofReal (c (((h⁻¹ : H) : G) * g)) ∂μH = 1 := fun g ↦ by
    have hi : Integrable (fun h : H ↦ c (((h⁻¹ : H) : G) * g)) μH := by
      rw [hc_eq g]; exact (hw_int g).div_const (w g)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦ hc_nn _),
      hc_int1 g, ENNReal.ofReal_one]
  have hc_inv_m : ∀ g : G, Measurable (fun h : H ↦ ENNReal.ofReal (c (((h⁻¹ : H) : G) * g))) :=
    fun g ↦ ENNReal.measurable_ofReal.comp (hc_c.comp
      ((continuous_subtype_val.comp continuous_inv).mul continuous_const)).measurable
  have hton : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g : G, ∫⁻ h : H, ENNReal.ofReal (c g) * f ((h : G) * g) ∂μH ∂μG = ∫⁻ g : G, f g ∂μG :=
    fun f hf ↦ by
      rw [lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp
        (hc_c.measurable.comp measurable_fst)).mul (hf.comp ((measurable_subtype_coe.comp
          measurable_snd).mul measurable_fst))).aemeasurable)]
      have hsh : (fun h : H ↦ ∫⁻ g : G, ENNReal.ofReal (c g) * f ((h : G) * g) ∂μG) =
          fun h : H ↦ ∫⁻ g : G, ENNReal.ofReal (c (((h⁻¹ : H) : G) * g)) * f g ∂μG := by
        ext h; rw [← lintegral_mul_left_eq_self _ ((h⁻¹ : H) : G)]; congr with g; simp
      rw [hsh, lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp (hc_c.measurable.comp
        ((measurable_subtype_coe.comp measurable_fst.inv).mul measurable_snd))).mul
          (hf.comp measurable_snd)).aemeasurable)]; congr with g
      rw [lintegral_mul_const'' (f g) (f := fun h : H ↦ ENNReal.ofReal (c (((h⁻¹ : H) : G) * g)))
        (hc_inv_m g).aemeasurable, hc_lint1 g, one_mul]
  let ρ : G → ℝ := fun g ↦ c g / δ g
  have hρ_c : Continuous ρ := hc_c.div hδ.continuous fun g ↦ hδ.ne_zero g
  have hρ_nn : ∀ g : G, 0 ≤ ρ g := fun g ↦ div_nonneg (hc_nn g) (hδ.nonneg g)
  let μw : Measure G := μG.withDensity fun g ↦ ENNReal.ofReal (ρ g)
  let ν : Measure (RightCoset H) := μw.map (rightCosetMk H)
  have hν_comp : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    obtain ⟨L, hL_c, hL_sub⟩ := hb_supp K hK; obtain ⟨M, hM⟩ := (hL_c.image hρ_c).bddAbove
    rw [Measure.map_apply (measurable_rightCosetMk H) hK.isClosed.measurableSet,
      withDensity_apply _ (hK.isClosed.preimage (continuous_rightCosetMk H)).measurableSet,
      ← lintegral_indicator (hK.isClosed.preimage (continuous_rightCosetMk H)).measurableSet]
    refine (lintegral_mono (g := L.indicator fun _ ↦ ENNReal.ofReal (max M 0)) fun g ↦ ?_
      ).trans_lt ?_
    · by_cases hgK : g ∈ rightCosetMk H ⁻¹' K
      · rw [indicator_of_mem hgK]; by_cases hgb : b g = 0
        · simp [ρ, c, hgb]
        · rw [indicator_of_mem (hL_sub ⟨hgK, hgb⟩)]
          exact ENNReal.ofReal_le_ofReal ((hM ⟨g, hL_sub ⟨hgK, hgb⟩, rfl⟩).trans (le_max_left M 0))
      · rw [indicator_of_notMem hgK]; exact zero_le
    · rw [lintegral_indicator hL_c.isClosed.measurableSet, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL_c.measure_lt_top⟩
  have hν_sf : SigmaFinite ν := let D := CompactExhaustion.choice (RightCoset H)
    ⟨⟨⟨fun n ↦ D n, fun _ ↦ trivial, fun n ↦ (D.isCompact n).measure_lt_top, D.iUnion_eq⟩⟩⟩
  have hlint : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x : RightCoset H, rightCosetFiberLintegral H μH δ hδ f x ∂ν = ∫⁻ g : G, f g ∂μG :=
    fun f hf ↦ by
      have hfm : Measurable (fun g ↦ (∫⁻ h : H, f ((h : G) * g) ∂μH) * ENNReal.ofReal (δ g)) :=
        ((hf.comp ((measurable_subtype_coe.comp measurable_fst).mul
          measurable_snd)).lintegral_prod_left').mul
          (ENNReal.measurable_ofReal.comp hδ.continuous.measurable)
      rw [lintegral_map (measurable_rightCosetFiberLintegral H μH δ hδ hf)
        (measurable_rightCosetMk H)]
      simp_rw [rightCosetFiberLintegral_mk]
      refine (lintegral_withDensity_eq_lintegral_mul₀ (μ := μG)
        (f := fun g ↦ ENNReal.ofReal (ρ g))
        (ENNReal.measurable_ofReal.comp hρ_c.measurable).aemeasurable hfm.aemeasurable).trans ?_
      rw [← hton f hf]; congr with g; dsimp only [Pi.mul_apply]
      rw [← mul_comm (ENNReal.ofReal (δ g)), ← mul_assoc, ← ENNReal.ofReal_mul (hρ_nn g),
        div_mul_cancel₀ (c g) (hδ.ne_zero g),
        ← lintegral_const_mul _ (hf.comp (measurable_subtype_coe.mul_const g))
          (f := fun h : H ↦ f ((h : G) * g))]
  refine ⟨ν, hν_comp, hν_sf, hlint, fun φ hφ ↦ ?_⟩
  let φ₀ := hφ.1.mk φ; have hφ₀_m : Measurable φ₀ := hφ.1.stronglyMeasurable_mk.measurable
  have hφ₀_ae : φ =ᵐ[μG] φ₀ := hφ.1.ae_eq_mk; have hφ₀_int : Integrable φ₀ μG := hφ.congr hφ₀_ae
  have hfib_ae : rightCosetFiberIntegral H μH δ hδ φ =ᵐ[ν]
      rightCosetFiberIntegral H μH δ hδ φ₀ := by
    obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null hφ₀_ae
    have hind : Measurable (N.indicator (1 : G → ℝ≥0∞)) := measurable_const.indicator hN_m
    have hz : ∫⁻ x, rightCosetFiberLintegral H μH δ hδ (N.indicator 1) x ∂ν = 0 := by
      rw [hlint _ hind, lintegral_indicator_one hN_m, hN_0]
    filter_upwards [(lintegral_eq_zero_iff (measurable_rightCosetFiberLintegral H μH δ hδ hind)
      ).mp hz] with x hx
    obtain ⟨g, rfl⟩ := rightCosetMk_surjective H x
    change rightCosetFiberLintegral H μH δ hδ (N.indicator 1) (rightCosetMk H g) = 0 at hx
    rw [rightCosetFiberLintegral_mk, mul_eq_zero] at hx; simp only [rightCosetFiberIntegral_mk]
    congr 1; refine integral_congr_ae (((lintegral_eq_zero_iff
      (hind.comp (measurable_subtype_coe.mul_const g))).mp
        (hx.resolve_right (ENNReal.ofReal_pos.mpr (hδ.pos g)).ne')).mono fun h hh ↦ ?_)
    by_contra hne; have hm : (h : G) * g ∈ N := hN_sub hne; simp [hm] at hh
  rw [integral_congr_ae hfib_ae, integral_congr_ae hφ₀_ae,
    integral_map (measurable_rightCosetMk H).aemeasurable
      (measurable_rightCosetFiberIntegral H μH δ hδ hφ₀_m).aestronglyMeasurable]
  simp_rw [rightCosetFiberIntegral_mk]
  let ρNN : G → ℝ≥0 := fun g ↦ ⟨ρ g, hρ_nn g⟩
  have hμw_eq : μw = μG.withDensity fun g ↦ (ρNN g : ℝ≥0∞) := by
    dsimp only [μw]; congr with g; exact ENNReal.ofReal_eq_coe_nnreal (hρ_nn g)
  rw [hμw_eq, integral_withDensity_eq_integral_smul (hρ_c.measurable.subtype_mk : Measurable ρNN)]
  let F : G → H → ℂ := fun g h ↦ (c g : ℂ) * φ₀ ((h : G) * g)
  let F' : H → G → ℂ := fun h g ↦ (c ((h : G)⁻¹ * g) : ℂ) * φ₀ g
  have hsmul : (fun g : G ↦ ρNN g • ((∫ h : H, φ₀ ((h : G) * g) ∂μH) * (δ g : ℂ))) =
      fun g : G ↦ ∫ h : H, F g h ∂μH := by
    ext g; rw [NNReal.smul_def, Complex.real_smul]
    have hcδ : (ρ g : ℂ) * (δ g : ℂ) = (c g : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ (c g) (hδ.ne_zero g)]
    calc (ρ g : ℂ) * ((∫ h : H, φ₀ ((h : G) * g) ∂μH) * (δ g : ℂ))
        = ((ρ g : ℂ) * (δ g : ℂ)) * ∫ h : H, φ₀ ((h : G) * g) ∂μH := by ring
      _ = ∫ h : H, F g h ∂μH := by rw [hcδ, integral_const_mul]
  have hF_m : Measurable (Function.uncurry F) :=
    (Complex.measurable_ofReal.comp (hc_c.measurable.comp measurable_fst)).mul
      (hφ₀_m.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst))
  have hF'_m : Measurable (Function.uncurry F') :=
    (Complex.measurable_ofReal.comp (hc_c.measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).inv.mul measurable_snd))).mul
      (hφ₀_m.comp measurable_snd)
  have hF_int : Integrable (Function.uncurry F) (μG.prod μH) := by
    refine ⟨hF_m.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_prod _ hF_m.eNorm.aemeasurable, show (fun g ↦ ∫⁻ h, ‖Function.uncurry F (g, h)‖ₑ
      ∂μH) = fun g ↦ ∫⁻ h, ENNReal.ofReal (c g) * ‖φ₀ ((h : G) * g)‖ₑ ∂μH by
        ext g; congr with h; dsimp [Function.uncurry, F]
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hc_nn g)],
      hton _ hφ₀_m.eNorm]
    exact hasFiniteIntegral_iff_eNorm.mp hφ₀_int.2
  have hF'_int : Integrable (Function.uncurry F') (μH.prod μG) := by
    refine ⟨hF'_m.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_prod_symm _ hF'_m.eNorm.aemeasurable, show (fun g ↦ ∫⁻ h,
      ‖Function.uncurry F' (h, g)‖ₑ ∂μH) = fun g ↦ ‖φ₀ g‖ₑ by
        ext g; rw [show (fun h : H ↦ ‖Function.uncurry F' (h, g)‖ₑ) =
            fun h : H ↦ ENNReal.ofReal (c (((h⁻¹ : H) : G) * g)) * ‖φ₀ g‖ₑ by
          ext h; dsimp [Function.uncurry, F']
          rw [← Subgroup.coe_inv, eNorm_mul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (hc_nn _)],
          lintegral_mul_const'' ‖φ₀ g‖ₑ (f := fun h : H ↦ ENNReal.ofReal (c (((h⁻¹ : H) : G) * g)))
            (hc_inv_m g).aemeasurable, hc_lint1 g, one_mul]]
    exact hasFiniteIntegral_iff_eNorm.mp hφ₀_int.2
  rw [hsmul, integral_integral_swap hF_int, show (fun h : H ↦ ∫ g : G, F g h ∂μG) =
      fun h : H ↦ ∫ g : G, F' h g ∂μG by
        ext h; rw [← integral_mul_left_eq_self (fun g : G ↦ F g h) (h : G)⁻¹]
        congr with g; simp [F, F'],
    integral_integral_swap hF'_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only [F']; rw [integral_mul_const]
  have hc1 : ∫ h : H, (c ((h : G)⁻¹ * g) : ℂ) ∂μH = 1 :=
    (Complex.ofRealLI.integral_comp_comm (μ := μH) (fun h : H ↦ c ((h : G)⁻¹ * g))).trans
      (by simpa using congrArg (Complex.ofReal : ℝ → ℂ) (hc_int1 g))
  rw [hc1, one_mul]

/-! ### Example 4.2: Subgroup Representations of $L^p$ Norms and Twisted Convolution -/

section CosetRepPointwise
variable {G : Type*} [Group G] {H : Subgroup G}
/-- The function $s(h, g) := \phi_1(h g) \delta(g)^{1 / p_1}$ from Example 4.2(1). -/
noncomputable def cosetRep_s (φ₁ δ : G → ℝ) (p₁ : ℝ≥0∞) (h : H) (g : G) : ℝ :=
  φ₁ ((h : G) * g) * δ g ^ p₁.toReal⁻¹
theorem cosetRep_s_def (φ₁ δ : G → ℝ) (p₁ : ℝ≥0∞) :
    cosetRep_s (H := H) φ₁ δ p₁ = fun (h : H) (g : G) ↦ φ₁ ((h : G) * g) * δ g ^ p₁.toReal⁻¹ := by
  rfl
@[simp] theorem cosetRep_s_apply (φ₁ δ : G → ℝ) (p₁ : ℝ≥0∞) (h : H) (g : G) :
    cosetRep_s φ₁ δ p₁ h g = φ₁ ((h : G) * g) * δ g ^ p₁.toReal⁻¹ := by rfl
/-- The function $t(g, g') := (\phi_2(g^{-1} g')^{p_2} \delta(g'))^{1 / p}$ from Example 4.2(2). -/
noncomputable def cosetRep_t (φ₂ δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) (g g' : G) : ℝ :=
  (φ₂ (g⁻¹ * g') ^ p₂.toReal * δ g') ^ (youngTargetExp p₁ p₂).toReal⁻¹
theorem cosetRep_t_def (φ₂ δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) : cosetRep_t φ₂ δ p₁ p₂ =
    fun g g' ↦ (φ₂ (g⁻¹ * g') ^ p₂.toReal * δ g') ^ (youngTargetExp p₁ p₂).toReal⁻¹ := by rfl
@[simp] theorem cosetRep_t_apply (φ₂ δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) (g g' : G) :
    cosetRep_t φ₂ δ p₁ p₂ g g' =
      (φ₂ (g⁻¹ * g') ^ p₂.toReal * δ g') ^ (youngTargetExp p₁ p₂).toReal⁻¹ := by rfl
/-- The function $u(g, h, g') := (\phi_2(g^{-1} h g')^{p_2} \Delta(g^{-1} h g') \delta(g) /
\delta(h))^{1 / p_1'}$ from Example 4.2(3). -/
noncomputable def cosetRep_u [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ₂ δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) (g : G) (h : H) (g' : G) : ℝ :=
  (φ₂ (g⁻¹ * (h : G) * g') ^ p₂.toReal * modularFun G (g⁻¹ * (h : G) * g') * δ g /
    δ (h : G)) ^ (holderConj p₁).toReal⁻¹
theorem cosetRep_u_def [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ₂ δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) : cosetRep_u (H := H) φ₂ δ p₁ p₂ =
      fun (g : G) (h : H) (g' : G) ↦ (φ₂ (g⁻¹ * (h : G) * g') ^ p₂.toReal *
        modularFun G (g⁻¹ * (h : G) * g') * δ g / δ (h : G)) ^ (holderConj p₁).toReal⁻¹ := by rfl
@[simp] theorem cosetRep_u_apply [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (φ₂ δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) (g : G) (h : H) (g' : G) :
    cosetRep_u φ₂ δ p₁ p₂ g h g' = (φ₂ (g⁻¹ * (h : G) * g') ^ p₂.toReal *
      modularFun G (g⁻¹ * (h : G) * g') * δ g / δ (h : G)) ^ (holderConj p₁).toReal⁻¹ := by rfl
end CosetRepPointwise

/-- Pointwise factoring identity (`eq:subgroup-represent-convolution-claim`, lines 775–776). -/
theorem cosetRep_conv_integrand_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {H : Subgroup G} {δ φ₁ φ₂ : G → ℝ} (hδ_pos : ∀ g, 0 < δ g)
    (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) (hp₁ : 1 < p₁)
    (hp₁_top : p₁ < ∞) (hp₂_top : p₂ < ∞) (hp_top : youngTargetExp p₁ p₂ < ∞)
    (g g' : G) (h₀ h' : H) :
    φ₁ ((h₀ : G) * g) * (φ₂ ((((h₀ : G) * g)⁻¹) * ((h' : G) * g')) *
        modularFun G ((((h₀ : G) * g)⁻¹) * ((h' : G) * g')) ^ (holderConj p₁)⁻¹.toReal) * δ g =
      cosetRep_s φ₁ δ p₁ h₀ g * cosetRep_t φ₂ δ p₁ p₂ (((h'⁻¹ * h₀ : H) : G) * g) g' *
        cosetRep_u φ₂ δ p₁ p₂ g (h₀⁻¹ * h') g' *
        δ ((h₀⁻¹ * h' : H) : G) ^ (holderConj p₁)⁻¹.toReal /
        δ g' ^ (youngTargetExp p₁ p₂).toReal⁻¹ := by
  set z : G := (((h₀ : G) * g)⁻¹) * ((h' : G) * g')
  have hz_t : ((((h'⁻¹ * h₀ : H) : G) * g)⁻¹) * g' = z := by simp [z, mul_inv_rev, mul_assoc]
  have hz_u : g⁻¹ * ((h₀⁻¹ * h' : H) : G) * g' = z := by simp [z, mul_inv_rev, mul_assoc]
  have hr₂ : 0 < p₂.toReal := ENNReal.toReal_pos h.ne_zero_right hp₂_top.ne
  have hr : 0 < (youngTargetExp p₁ p₂).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne' hp_top.ne
  have hq₁_inv : 0 < (holderConj p₁)⁻¹.toReal := by
    rw [inv_holderConj_toReal h.one_le_left, sub_pos, ENNReal.toReal_inv]
    exact inv_lt_one_of_one_lt₀
      (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top.ne).mpr hp₁)
  have hδg := hδ_pos g; have hδg' := hδ_pos g'
  have hδh := hδ_pos ((h₀⁻¹ * h' : H) : G); have hΔ := modularFun_pos z
  rw [cosetRep_s_apply, cosetRep_t_apply, cosetRep_u_apply, hz_t, hz_u,
    ← ENNReal.toReal_inv (youngTargetExp p₁ p₂), ← ENNReal.toReal_inv (holderConj p₁)]
  set a := (youngTargetExp p₁ p₂)⁻¹.toReal; set b := (holderConj p₁)⁻¹.toReal
  have ha_pos : 0 < a := by simpa [a, ENNReal.toReal_inv] using inv_pos.mpr hr
  have hab_p₂ : p₂.toReal * a + p₂.toReal * b = 1 := by
    rw [← mul_add, inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left h,
      ENNReal.toReal_inv, mul_inv_cancel₀ hr₂.ne']
  have hb_p₁ : p₁.toReal⁻¹ + b = 1 := by
    dsimp [b]; rw [inv_holderConj_toReal h.one_le_left, ENNReal.toReal_inv]; ring
  rw [Real.mul_rpow (Real.rpow_nonneg (hφ₂_nn z) _) hδg'.le, ← Real.rpow_mul (hφ₂_nn z),
    div_eq_mul_inv _ (δ ((h₀⁻¹ * h' : H) : G)),
    Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hφ₂_nn z) _) hΔ.le) hδg.le)
      (inv_nonneg.mpr hδh.le),
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hφ₂_nn z) _) hΔ.le) hδg.le,
    Real.mul_rpow (Real.rpow_nonneg (hφ₂_nn z) _) hΔ.le, ← Real.rpow_mul (hφ₂_nn z),
    Real.inv_rpow hδh.le]
  have hφ₂_c : φ₂ z ^ (p₂.toReal * a) * φ₂ z ^ (p₂.toReal * b) = φ₂ z := by
    rw [← Real.rpow_add_of_nonneg (hφ₂_nn z) (mul_nonneg hr₂.le ha_pos.le)
      (mul_nonneg hr₂.le hq₁_inv.le), hab_p₂, Real.rpow_one]
  have hδg_c : δ g ^ p₁.toReal⁻¹ * δ g ^ b = δ g := by
    rw [← Real.rpow_add hδg, hb_p₁, Real.rpow_one]
  have hc₁ := inv_mul_cancel₀ (Real.rpow_pos_of_pos hδh b).ne'
  have hc₂ := div_self (Real.rpow_pos_of_pos hδg' a).ne'
  calc φ₁ ((h₀ : G) * g) * (φ₂ z * modularFun G z ^ b) * δ g
      = φ₁ ((h₀ : G) * g) * (φ₂ z ^ (p₂.toReal * a) * φ₂ z ^ (p₂.toReal * b)) *
          modularFun G z ^ b * (δ g ^ p₁.toReal⁻¹ * δ g ^ b) *
          ((δ ((h₀⁻¹ * h' : H) : G) ^ b)⁻¹ * δ ((h₀⁻¹ * h' : H) : G) ^ b) *
          (δ g' ^ a / δ g' ^ a) := by rw [hφ₂_c, hδg_c, hc₁, hc₂]; ring
    _ = _ := by rw [div_eq_mul_inv (δ g' ^ a), div_eq_mul_inv]; ring

section Example42Defs
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [LocallyCompactSpace H] (μH : Measure H) [μH.IsHaarMeasure]
  (δ : G → ℝ) (hδ : IsModularExtension H μH δ)

/-- Right-coset functional $S(\overline{g}) := \int_H^- \phi_1(h g)^{p_1} \, d\mu_H(h) \, \delta(g)$
from Example 4.2(1). -/
noncomputable def cosetRep_S (φ₁ : G → ℝ) (p₁ : ℝ≥0∞) (x : RightCoset H) : ℝ≥0∞ :=
  rightCosetFiberLintegral H μH δ hδ (fun g ↦ ENNReal.ofReal (φ₁ g) ^ p₁.toReal) x
theorem cosetRep_S_def (φ₁ : G → ℝ) (p₁ : ℝ≥0∞) : cosetRep_S H μH δ hδ φ₁ p₁ =
    rightCosetFiberLintegral H μH δ hδ (fun g ↦ ENNReal.ofReal (φ₁ g) ^ p₁.toReal) := by rfl
@[simp] theorem cosetRep_S_mk (φ₁ : G → ℝ) (p₁ : ℝ≥0∞) (g : G) :
    cosetRep_S H μH δ hδ φ₁ p₁ (rightCosetMk H g) =
      (∫⁻ h : H, ENNReal.ofReal (φ₁ ((h : G) * g)) ^ p₁.toReal ∂μH) * ENNReal.ofReal (δ g) := by rfl
theorem cosetRep_S_mk_eq_lintegral_s (φ₁ : G → ℝ) {p₁ : ℝ≥0∞} (hp₁ : 0 < p₁.toReal) (g : G) :
    cosetRep_S H μH δ hδ φ₁ p₁ (rightCosetMk H g) =
      ∫⁻ h : H, ENNReal.ofReal (cosetRep_s φ₁ δ p₁ h g) ^ p₁.toReal ∂μH := by
  rw [cosetRep_S_mk, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; congr with h
  have hd := hδ.pos g
  rw [cosetRep_s_apply, ENNReal.ofReal_mul' (Real.rpow_nonneg hd.le _),
    ENNReal.mul_rpow_of_nonneg _ _ hp₁.le, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd _),
    ← Real.rpow_mul hd.le, inv_mul_cancel₀ hp₁.ne', Real.rpow_one]
theorem measurable_cosetRep_S {φ₁ : G → ℝ} (hφ₁ : Measurable φ₁) (p₁ : ℝ≥0∞) :
    Measurable (cosetRep_S H μH δ hδ φ₁ p₁) :=
  measurable_rightCosetFiberLintegral H μH δ hδ ((ENNReal.measurable_ofReal.comp hφ₁).pow_const _)

/-- Right-coset functional $T(\overline{g}, \overline{g'}) :=
\int_H^- \phi_2(g^{-1} h g')^{p_2} \, d\mu_H(h) \, \delta(g')$ from Example 4.2(2). -/
noncomputable def cosetRep_T (φ₂ : G → ℝ) (p₂ : ℝ≥0∞) (x x' : RightCoset H) : ℝ≥0∞ :=
  Quotient.liftOn' x
    (fun g ↦ rightCosetFiberLintegral H μH δ hδ
      (fun y ↦ ENNReal.ofReal (φ₂ (g⁻¹ * y)) ^ p₂.toReal) x')
    fun g₁ g₂ hab ↦ by
      have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
      obtain ⟨h₀, rfl⟩ := rightCosetMk_eq_iff.mp (Quotient.eq''.mpr hab)
      obtain ⟨g', rfl⟩ := rightCosetMk_surjective H x'
      simp only [rightCosetFiberLintegral_mk]; congr 1
      exact (lintegral_mul_left_eq_self
        (fun u : H ↦ ENNReal.ofReal (φ₂ (g₁⁻¹ * ((u : G) * g'))) ^ p₂.toReal) h₀⁻¹).symm.trans
        (by congr with h; simp [mul_inv_rev, mul_assoc])
@[simp] theorem cosetRep_T_mk (φ₂ : G → ℝ) (p₂ : ℝ≥0∞) (g g' : G) :
    cosetRep_T H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') =
      (∫⁻ h : H, ENNReal.ofReal (φ₂ (g⁻¹ * (h : G) * g')) ^ p₂.toReal ∂μH) *
        ENNReal.ofReal (δ g') := by
  change (∫⁻ h : H, ENNReal.ofReal (φ₂ (g⁻¹ * ((h : G) * g'))) ^ p₂.toReal ∂μH) *
    ENNReal.ofReal (δ g') = _; simp_rw [← mul_assoc]
theorem cosetRep_T_mk_eq_lintegral_t {φ₂ : G → ℝ} (hφ₂_nn : ∀ g, 0 ≤ φ₂ g)
    {p₁ p₂ : ℝ≥0∞} (hp : 0 < (youngTargetExp p₁ p₂).toReal) (g g' : G) :
    cosetRep_T H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') =
      ∫⁻ h : H, ENNReal.ofReal (cosetRep_t φ₂ δ p₁ p₂ (((h⁻¹ : H) : G) * g) g') ^
        (youngTargetExp p₁ p₂).toReal ∂μH := by
  rw [cosetRep_T_mk, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; congr with h
  have harg : (((h⁻¹ : H) : G) * g)⁻¹ * g' = g⁻¹ * (h : G) * g' := by simp [mul_inv_rev, mul_assoc]
  have hb : 0 ≤ φ₂ (g⁻¹ * (h : G) * g') ^ p₂.toReal * δ g' :=
    mul_nonneg (Real.rpow_nonneg (hφ₂_nn _) _) (hδ.nonneg g')
  rw [cosetRep_t_apply, harg, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb _) hp.le,
    ← Real.rpow_mul hb, inv_mul_cancel₀ hp.ne', Real.rpow_one,
    ENNReal.ofReal_mul (Real.rpow_nonneg (hφ₂_nn _) _),
    ENNReal.ofReal_rpow_of_nonneg (hφ₂_nn _) (by positivity)]
theorem measurable_cosetRep_T [LocallyCompactSpace G] (hH : IsClosed (H : Set G)) {φ₂ : G → ℝ}
    (hφ₂ : Measurable φ₂) (p₂ : ℝ≥0∞) :
    Measurable (Function.uncurry (cosetRep_T H μH δ hδ φ₂ p₂)) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  refine measurable_of_rightCoset_prod_mk hH ?_; simp_rw [Function.uncurry, cosetRep_T_mk]
  exact (((ENNReal.measurable_ofReal.comp (hφ₂.comp
    (((measurable_fst.comp measurable_snd).inv.mul (measurable_subtype_coe.comp measurable_fst)).mul
      (measurable_snd.comp measurable_snd)))).pow_const _).lintegral_prod_left').mul
    (ENNReal.measurable_ofReal.comp (hδ.continuous.measurable.comp measurable_snd))
end Example42Defs

section Example42LCDefs
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [LocallyCompactSpace H] (μH : Measure H) [μH.IsHaarMeasure]
  (δ : G → ℝ) (hδ : IsModularExtension H μH δ)

/-- Right-coset functional $U(\overline{g}, \overline{g'}) :=
\int_H^- \phi_2(g^{-1} h^{-1} g')^{p_2} \Delta(g^{-1} h^{-1} g') \, d\mu_H(h) \, \delta(g)$ from
Example 4.2(3). -/
noncomputable def cosetRep_U (φ₂ : G → ℝ) (p₂ : ℝ≥0∞) (x x' : RightCoset H) : ℝ≥0∞ :=
  Quotient.liftOn' x'
    (fun g' ↦ rightCosetFiberLintegral H μH δ hδ
      (fun y ↦ ENNReal.ofReal (φ₂ (y⁻¹ * g')) ^ p₂.toReal *
        ENNReal.ofReal (modularFun G (y⁻¹ * g'))) x)
    fun g₁' g₂' hab ↦ by
      have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
      obtain ⟨h', rfl⟩ := rightCosetMk_eq_iff.mp (Quotient.eq''.mpr hab)
      obtain ⟨g, rfl⟩ := rightCosetMk_surjective H x
      simp only [rightCosetFiberLintegral_mk]; congr 1
      exact (lintegral_mul_left_eq_self
        (fun u : H ↦ ENNReal.ofReal (φ₂ (((u : G) * g)⁻¹ * g₁')) ^ p₂.toReal *
          ENNReal.ofReal (modularFun G (((u : G) * g)⁻¹ * g₁'))) h'⁻¹).symm.trans
        (by congr with h; simp [mul_inv_rev, mul_assoc])
@[simp] theorem cosetRep_U_mk (φ₂ : G → ℝ) (p₂ : ℝ≥0∞) (g g' : G) :
    cosetRep_U H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') =
      (∫⁻ h : H, ENNReal.ofReal (φ₂ (g⁻¹ * (h : G)⁻¹ * g')) ^ p₂.toReal *
        ENNReal.ofReal (modularFun G (g⁻¹ * (h : G)⁻¹ * g')) ∂μH) * ENNReal.ofReal (δ g) := by
  change (∫⁻ h : H, ENNReal.ofReal (φ₂ (((h : G) * g)⁻¹ * g')) ^ p₂.toReal *
    ENNReal.ofReal (modularFun G (((h : G) * g)⁻¹ * g')) ∂μH) * ENNReal.ofReal (δ g) = _
  simp_rw [mul_inv_rev]
theorem cosetRep_U_mk_eq_lintegral_u {φ₂ : G → ℝ} (hφ₂_nn : ∀ g, 0 ≤ φ₂ g)
    {p₁ p₂ : ℝ≥0∞} (hq₁ : 0 < (holderConj p₁).toReal) (g g' : G) :
    cosetRep_U H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') =
      ∫⁻ h : H, ENNReal.ofReal (cosetRep_u φ₂ δ p₁ p₂ g h g') ^ (holderConj p₁).toReal ∂μH := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let Ψ : H → ℝ≥0∞ := fun u ↦ (ENNReal.ofReal (φ₂ (g⁻¹ * (u : G) * g')) ^ p₂.toReal *
    ENNReal.ofReal (modularFun G (g⁻¹ * (u : G) * g'))) * ENNReal.ofReal (δ g)
  rw [cosetRep_U_mk, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (rfl : _ = ∫⁻ h : H, Ψ h⁻¹ ∂μH).trans
    ((lintegral_inv_eq_lintegral_div_modularFun (μ := μH) Ψ).trans ?_)
  congr with h; dsimp only [Ψ]
  have hnum : 0 ≤ φ₂ (g⁻¹ * (h : G) * g') ^ p₂.toReal *
      modularFun G (g⁻¹ * (h : G) * g') * δ g :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hφ₂_nn _) _) (modularFun_nonneg _)) (hδ.nonneg g)
  have hb : 0 ≤ φ₂ (g⁻¹ * (h : G) * g') ^ p₂.toReal *
      modularFun G (g⁻¹ * (h : G) * g') * δ g / δ (h : G) := div_nonneg hnum (hδ.nonneg _)
  rw [cosetRep_u_apply, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb _) hq₁.le,
    ← Real.rpow_mul hb, inv_mul_cancel₀ hq₁.ne', Real.rpow_one, div_eq_mul_inv,
    hδ.coe_eq_modularFun h, ENNReal.ofReal_mul hnum,
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hφ₂_nn _) _) (modularFun_nonneg _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (hφ₂_nn _) _),
    ENNReal.ofReal_rpow_of_nonneg (hφ₂_nn _) (by positivity)]
theorem measurable_cosetRep_U (hH : IsClosed (H : Set G)) {φ₂ : G → ℝ} (hφ₂ : Measurable φ₂)
    (p₂ : ℝ≥0∞) : Measurable (Function.uncurry (cosetRep_U H μH δ hδ φ₂ p₂)) := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  refine measurable_of_rightCoset_prod_mk hH ?_; simp_rw [Function.uncurry, cosetRep_U_mk]
  have harg : Measurable (fun q : H × (G × G) ↦ q.2.1⁻¹ * (q.1 : G)⁻¹ * q.2.2) :=
    ((measurable_fst.comp measurable_snd).inv.mul
      (measurable_subtype_coe.comp measurable_fst).inv).mul (measurable_snd.comp measurable_snd)
  exact ((((ENNReal.measurable_ofReal.comp (hφ₂.comp harg)).pow_const _).mul
    (ENNReal.measurable_ofReal.comp (measurable_modularFun.comp harg))).lintegral_prod_left').mul
    (ENNReal.measurable_ofReal.comp (hδ.continuous.measurable.comp measurable_fst))

/-- Right-coset fiber `lintegral` of the twisted convolution integrand from Example 4.2(4). -/
noncomputable def cosetConvFiber (φ₁ φ₂ : G → ℝ) (p₁ : ℝ≥0∞)
    (x : RightCoset H) (h' : H) (g' : G) : ℝ≥0∞ :=
  rightCosetFiberLintegral H μH δ hδ (fun y ↦ ENNReal.ofReal (φ₁ y * (φ₂ (y⁻¹ * ((h' : G) * g')) *
    modularFun G (y⁻¹ * ((h' : G) * g')) ^ (holderConj p₁)⁻¹.toReal))) x
theorem cosetConvFiber_def (φ₁ φ₂ : G → ℝ) (p₁ : ℝ≥0∞) : cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ =
    fun (x : RightCoset H) (h' : H) (g' : G) ↦ rightCosetFiberLintegral H μH δ hδ (fun y ↦
      ENNReal.ofReal (φ₁ y * (φ₂ (y⁻¹ * ((h' : G) * g')) *
        modularFun G (y⁻¹ * ((h' : G) * g')) ^ (holderConj p₁)⁻¹.toReal))) x := by rfl
@[simp] theorem cosetConvFiber_mk (φ₁ φ₂ : G → ℝ) (p₁ : ℝ≥0∞) (g : G) (h' : H) (g' : G) :
    cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ (rightCosetMk H g) h' g' =
      (∫⁻ h : H, ENNReal.ofReal (φ₁ ((h : G) * g) * (φ₂ ((((h : G) * g)⁻¹) * ((h' : G) * g')) *
        modularFun G ((((h : G) * g)⁻¹) * ((h' : G) * g')) ^ (holderConj p₁)⁻¹.toReal)) ∂μH) *
        ENNReal.ofReal (δ g) := by rfl

/-- The rescaled kernel $F(\overline{g}, h', g') = \mathrm{cosetConvFiber} \cdot \delta(g')^{1/p}$
appearing in Example 4.2(5) and Section 4.3 (`eq:conclusion`). -/
noncomputable def cosetConvKernel (φ₁ φ₂ : G → ℝ) (p₁ p₂ : ℝ≥0∞)
    (x : RightCoset H) (h' : H) (g' : G) : ℝ≥0∞ :=
  cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ x h' g' *
    ENNReal.ofReal (δ g' ^ (youngTargetExp p₁ p₂).toReal⁻¹)
theorem cosetConvKernel_def (φ₁ φ₂ : G → ℝ) (p₁ p₂ : ℝ≥0∞) :
    cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ = fun (x : RightCoset H) (h' : H) (g' : G) ↦
      cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ x h' g' *
        ENNReal.ofReal (δ g' ^ (youngTargetExp p₁ p₂).toReal⁻¹) := by rfl
@[simp] theorem cosetConvKernel_mk (φ₁ φ₂ : G → ℝ) (p₁ p₂ : ℝ≥0∞) (g : G) (h' : H) (g' : G) :
    cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ (rightCosetMk H g) h' g' =
      cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ (rightCosetMk H g) h' g' *
        ENNReal.ofReal (δ g' ^ (youngTargetExp p₁ p₂).toReal⁻¹) := by rfl

theorem cosetConvFiber_mk_eq_lintegral {φ₁ φ₂ : G → ℝ} (hφ₂_nn : ∀ g, 0 ≤ φ₂ g)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞)
    (hp₂_top : p₂ < ∞) (hp_top : youngTargetExp p₁ p₂ < ∞) (g : G) (h' : H) (g' : G) :
    cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ (rightCosetMk H g) h' g' =
      ∫⁻ h₀ : H, ENNReal.ofReal (cosetRep_s φ₁ δ p₁ h₀ g *
        cosetRep_t φ₂ δ p₁ p₂ (((h'⁻¹ * h₀ : H) : G) * g) g' *
        cosetRep_u φ₂ δ p₁ p₂ g (h₀⁻¹ * h') g' *
        δ ((h₀⁻¹ * h' : H) : G) ^ (holderConj p₁)⁻¹.toReal /
        δ g' ^ (youngTargetExp p₁ p₂).toReal⁻¹) ∂μH := by
  rw [cosetConvFiber_mk, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; congr with h₀
  rw [← ENNReal.ofReal_mul' (hδ.nonneg g),
    cosetRep_conv_integrand_eq hδ.pos hφ₂_nn h hp₁ hp₁_top hp₂_top hp_top g g' h₀ h']

theorem cosetConvKernel_mk_eq_lintegral {φ₁ φ₂ : G → ℝ} (hφ₂_nn : ∀ g, 0 ≤ φ₂ g)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞)
    (hp₂_top : p₂ < ∞) (hp_top : youngTargetExp p₁ p₂ < ∞) (g : G) (h' : H) (g' : G) :
    cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ (rightCosetMk H g) h' g' =
      ∫⁻ h₀ : H, ENNReal.ofReal (cosetRep_s φ₁ δ p₁ h₀ g *
        cosetRep_t φ₂ δ p₁ p₂ (((h'⁻¹ * h₀ : H) : G) * g) g' *
        cosetRep_u φ₂ δ p₁ p₂ g (h₀⁻¹ * h') g' *
        δ ((h₀⁻¹ * h' : H) : G) ^ (holderConj p₁)⁻¹.toReal) ∂μH := by
  rw [cosetConvKernel_mk, cosetConvFiber_mk_eq_lintegral H μH δ hδ hφ₂_nn h hp₁ hp₁_top hp₂_top
    hp_top, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; congr with h₀
  have hd : 0 < δ g' ^ (youngTargetExp p₁ p₂).toReal⁻¹ := Real.rpow_pos_of_pos (hδ.pos g') _
  rw [← ENNReal.ofReal_mul' hd.le, div_mul_cancel₀ _ hd.ne']

theorem measurable_cosetConvKernel (hH : IsClosed (H : Set G)) {φ₁ φ₂ : G → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (p₁ p₂ : ℝ≥0∞) (g' : G) :
    Measurable (fun p : RightCoset H × H ↦
      cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ p.1 p.2 g') := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  refine measurable_of_rightCoset_prod_left hH ?_; simp_rw [cosetConvKernel_mk, cosetConvFiber_mk]
  have hy : Measurable (fun q : H × (G × H) ↦ (q.1 : G) * q.2.1) :=
    (measurable_subtype_coe.comp measurable_fst).mul (measurable_fst.comp measurable_snd)
  have hz : Measurable (fun q : H × (G × H) ↦ ((q.1 : G) * q.2.1)⁻¹ * ((q.2.2 : G) * g')) :=
    hy.inv.mul ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).mul_const g')
  exact (((ENNReal.measurable_ofReal.comp ((hφ₁.comp hy).mul ((hφ₂.comp hz).mul
    ((measurable_modularFun.comp hz).pow_const _)))).lintegral_prod_left').mul
    (ENNReal.measurable_ofReal.comp (hδ.continuous.measurable.comp measurable_fst))).mul_const _
end Example42LCDefs

private lemma lintegral_ofReal_rpow_eq_eLpNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {φ : α → ℝ} (hφ : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) {q : ℝ≥0∞} (hq₁ : 1 ≤ q)
    (hq_top : q < ∞) : ∫⁻ x : α, ENNReal.ofReal (φ x) ^ q.toReal ∂μ = eLpNorm φ q μ ^ q.toReal := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top.ne hφ.aestronglyMeasurable,
    one_div, ENNReal.rpow_inv_rpow hr.ne']
  congr with x; rw [Real.eNorm_eq_ofReal (hφ_nn x)]

private lemma enorm_twistedConv_ofReal_eq_lintegral {G : Type*} [Group G] [TopologicalSpace G]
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

section Example42Integrals
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [LocallyCompactSpace H] (μG : Measure G)
  (μH : Measure H) [μH.IsHaarMeasure] (δ : G → ℝ) (hδ : IsModularExtension H μH δ)

omit [LocallyCompactSpace G] in
/-- **Example 4.2(1)** (`eq:subgroup-represent-phi1-integral`):
$\int_X S(\overline{g}) \, d\overline{g} = \|\phi_1\|_{p_1}^{p_1}$. -/
theorem lintegral_cosetRep_S {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) {φ₁ : G → ℝ} (hφ₁ : Measurable φ₁)
    (hφ₁_nn : ∀ g, 0 ≤ φ₁ g) {p₁ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₁_top : p₁ < ∞) :
    ∫⁻ x : RightCoset H, cosetRep_S H μH δ hδ φ₁ p₁ x ∂ν = eLpNorm φ₁ p₁ μG ^ p₁.toReal :=
  (lintegral_rightCosetQuotientMeasure hν ((ENNReal.measurable_ofReal.comp hφ₁).pow_const _)).trans
    (lintegral_ofReal_rpow_eq_eLpNorm μG hφ₁ hφ₁_nn hp₁ hp₁_top)

omit [LocallyCompactSpace G] in
/-- **Example 4.2(2)**: $\int_X T(\overline{g}, \overline{g'}) \, d\overline{g'} =
\|\phi_2\|_{p_2}^{p_2}$ for every $\overline{g} \in X$. -/
theorem lintegral_cosetRep_T [μG.IsHaarMeasure] {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) {φ₂ : G → ℝ} (hφ₂ : Measurable φ₂)
    (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) {p₂ : ℝ≥0∞} (hp₂ : 1 ≤ p₂) (hp₂_top : p₂ < ∞) (x : RightCoset H) :
    ∫⁻ x' : RightCoset H, cosetRep_T H μH δ hδ φ₂ p₂ x x' ∂ν = eLpNorm φ₂ p₂ μG ^ p₂.toReal := by
  obtain ⟨g, rfl⟩ := rightCosetMk_surjective H x
  exact (lintegral_rightCosetQuotientMeasure hν (f := fun y ↦ ENNReal.ofReal (φ₂ (g⁻¹ * y)) ^
    p₂.toReal) ((ENNReal.measurable_ofReal.comp (hφ₂.comp (measurable_const_mul g⁻¹))).pow_const _)
    ).trans ((lintegral_mul_left_eq_self (fun y ↦ ENNReal.ofReal (φ₂ y) ^ p₂.toReal) g⁻¹).trans
      (lintegral_ofReal_rpow_eq_eLpNorm μG hφ₂ hφ₂_nn hp₂ hp₂_top))

/-- **Example 4.2(3)** (`eq:subgroup-represent-phi2-g-integral`):
$\int_X U(\overline{g}, \overline{g'}) \, d\overline{g} = \|\phi_2\|_{p_2}^{p_2}$. -/
theorem lintegral_cosetRep_U [μG.IsHaarMeasure] {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) {φ₂ : G → ℝ} (hφ₂ : Measurable φ₂)
    (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) {p₂ : ℝ≥0∞} (hp₂ : 1 ≤ p₂) (hp₂_top : p₂ < ∞) (x' : RightCoset H) :
    ∫⁻ x : RightCoset H, cosetRep_U H μH δ hδ φ₂ p₂ x x' ∂ν = eLpNorm φ₂ p₂ μG ^ p₂.toReal := by
  obtain ⟨g', rfl⟩ := rightCosetMk_surjective H x'
  refine (lintegral_rightCosetQuotientMeasure hν (f := fun y ↦ ENNReal.ofReal (φ₂ (y⁻¹ * g')) ^
    p₂.toReal * ENNReal.ofReal (modularFun G (y⁻¹ * g'))) (((ENNReal.measurable_ofReal.comp
      (hφ₂.comp (measurable_inv.mul_const g'))).pow_const _).mul (ENNReal.measurable_ofReal.comp
        (measurable_modularFun.comp (measurable_inv.mul_const g'))))).trans ?_
  rw [← lintegral_mul_left_eq_self _ g']; simp_rw [mul_inv_rev, inv_mul_cancel_right]
  exact (lintegral_inv_mul_modularFun (fun g ↦ ENNReal.ofReal (φ₂ g) ^ p₂.toReal)).trans
    (lintegral_ofReal_rpow_eq_eLpNorm μG hφ₂ hφ₂_nn hp₂ hp₂_top)

/-- **Example 4.2(4)** (`eq:subgroup-represent-convolution-claim`): `lintegral` representation of
$\phi_1 * (\phi_2 \Delta^{1 / p_1'})(h' g')$ over $X \times H$. -/
theorem lintegral_cosetConvFiber {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) {φ₁ φ₂ : G → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (p₁ : ℝ≥0∞) (h' : H) (g' : G) :
    ∫⁻ g : G, ENNReal.ofReal (φ₁ g * (φ₂ (g⁻¹ * ((h' : G) * g')) *
        modularFun G (g⁻¹ * ((h' : G) * g')) ^ (holderConj p₁)⁻¹.toReal)) ∂μG =
      ∫⁻ x : RightCoset H, cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ x h' g' ∂ν :=
  (lintegral_rightCosetQuotientMeasure hν (ENNReal.measurable_ofReal.comp (hφ₁.mul
    ((hφ₂.comp (measurable_inv.mul_const _)).mul
      ((measurable_modularFun.comp (measurable_inv.mul_const _)).pow_const _))))).symm

/-- Bochner bridge for Example 4.2(4) whenever the convolution integrand is integrable. -/
theorem enorm_twistedConv_eq_lintegral_cosetConvFiber {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) {φ₁ φ₂ : G → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hφ₁_nn : ∀ g, 0 ≤ φ₁ g)
    (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) (p₁ : ℝ≥0∞) (h' : H) (g' : G)
    (hint : Integrable (fun g : G ↦ φ₁ g * (φ₂ (g⁻¹ * ((h' : G) * g')) *
      modularFun G (g⁻¹ * ((h' : G) * g')) ^ (holderConj p₁)⁻¹.toReal)) μG) :
    ‖twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)) ((h' : G) * g')‖ₑ =
      ∫⁻ x : RightCoset H, cosetConvFiber H μH δ hδ φ₁ φ₂ p₁ x h' g' ∂ν :=
  (enorm_twistedConv_ofReal_eq_lintegral μG hφ₁_nn hφ₂_nn p₁ _ hint).trans
    (lintegral_cosetConvFiber H μG μH δ hδ hν hφ₁ hφ₂ p₁ h' g')

private lemma cosetConvOuterFiber_eq_fiberLintegral {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) {φ₁ φ₂ : G → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) {p₁ p₂ : ℝ≥0∞}
    (hp : 0 < (youngTargetExp p₁ p₂).toReal) (g' : G) :
    (∫⁻ h' : H, (∫⁻ x : RightCoset H,
      cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ x h' g' ∂ν) ^ (youngTargetExp p₁ p₂).toReal ∂μH) =
      rightCosetFiberLintegral H μH δ hδ (fun z ↦ (∫⁻ g : G, ENNReal.ofReal (φ₁ g * (φ₂ (g⁻¹ * z) *
        modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)) ∂μG) ^ (youngTargetExp p₁ p₂).toReal)
        (rightCosetMk H g') := by
  rw [rightCosetFiberLintegral_mk, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  congr with h'; have hd := hδ.pos g'; simp_rw [cosetConvKernel_def]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_cosetConvFiber H μG μH δ hδ hν hφ₁ hφ₂ p₁ h' g',
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd _),
    ← Real.rpow_mul hd.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Outer right-coset integrand $\overline{g'} \mapsto
\int_H^- (\int_X^- F(\overline{g}, h', g') \, d\overline{g})^p \, d\mu_H(h')$ in Example 4.2(5). -/
noncomputable def cosetConvOuterFiber {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) (φ₁ φ₂ : G → ℝ)
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (p₁ p₂ : ℝ≥0∞)
    (hp : 0 < (youngTargetExp p₁ p₂).toReal) (x' : RightCoset H) : ℝ≥0∞ :=
  Quotient.liftOn' x'
    (fun g' ↦ ∫⁻ h' : H, (∫⁻ x : RightCoset H,
      cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ x h' g' ∂ν) ^ (youngTargetExp p₁ p₂).toReal ∂μH)
    fun g₁' g₂' hab ↦ (cosetConvOuterFiber_eq_fiberLintegral H μG μH δ hδ hν hφ₁ hφ₂ hp g₁').trans
      ((congrArg _ (Quotient.eq''.mpr hab)).trans
        (cosetConvOuterFiber_eq_fiberLintegral H μG μH δ hδ hν hφ₁ hφ₂ hp g₂').symm)

@[simp] theorem cosetConvOuterFiber_mk {ν : Measure (RightCoset H)}
    (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν) (φ₁ φ₂ : G → ℝ)
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (p₁ p₂ : ℝ≥0∞)
    (hp : 0 < (youngTargetExp p₁ p₂).toReal) (g' : G) :
    cosetConvOuterFiber H μG μH δ hδ hν φ₁ φ₂ hφ₁ hφ₂ p₁ p₂ hp (rightCosetMk H g') =
      ∫⁻ h' : H, (∫⁻ x : RightCoset H,
        cosetConvKernel H μH δ hδ φ₁ φ₂ p₁ p₂ x h' g' ∂ν) ^ (youngTargetExp p₁ p₂).toReal ∂μH := by
  rfl

private lemma lintegral_cosetConvOuterFiber_eq_lintegral_K [μG.IsHaarMeasure]
    {ν : Measure (RightCoset H)} (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {φ₁ φ₂ : G → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) {p₁ p₂ : ℝ≥0∞}
    (hp : 0 < (youngTargetExp p₁ p₂).toReal) :
    ∫⁻ x' : RightCoset H, cosetConvOuterFiber H μG μH δ hδ hν φ₁ φ₂ hφ₁ hφ₂ p₁ p₂ hp x' ∂ν =
      ∫⁻ z : G, (∫⁻ g : G, ENNReal.ofReal (φ₁ g * (φ₂ (g⁻¹ * z) *
        modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)) ∂μG) ^
          (youngTargetExp p₁ p₂).toReal ∂μG := by
  have heq : cosetConvOuterFiber H μG μH δ hδ hν φ₁ φ₂ hφ₁ hφ₂ p₁ p₂ hp =
      rightCosetFiberLintegral H μH δ hδ (fun z ↦ (∫⁻ g : G, ENNReal.ofReal (φ₁ g *
        (φ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ (holderConj p₁)⁻¹.toReal)) ∂μG) ^
          (youngTargetExp p₁ p₂).toReal) := by
    ext x'; obtain ⟨g', rfl⟩ := rightCosetMk_surjective H x'
    exact cosetConvOuterFiber_eq_fiberLintegral H μG μH δ hδ hν hφ₁ hφ₂ hp g'
  rw [heq]; exact lintegral_rightCosetQuotientMeasure hν (((ENNReal.measurable_ofReal.comp
    ((hφ₁.comp measurable_fst).mul ((hφ₂.comp (measurable_fst.inv.mul measurable_snd)).mul
      ((measurable_modularFun.comp (measurable_fst.inv.mul measurable_snd)).pow_const _)))
      ).lintegral_prod_left').pow_const _)

/-- **Example 4.2(5)** (`item:subgroup-represent-Lp-norm`, unconditional upper bound):
$\|\phi_1 * (\phi_2 \Delta^{1 / p_1'})\|_p^p$ is bounded above by the iterated right-coset integral
of `cosetConvKernel`. -/
theorem eLpNorm_twistedConv_rpow_le_cosetConvOuterFiber [μG.IsHaarMeasure]
    {ν : Measure (RightCoset H)} (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {φ₁ φ₂ : G → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hφ₁_nn : ∀ g, 0 ≤ φ₁ g)
    (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (hp_top : youngTargetExp p₁ p₂ < ∞) :
    eLpNorm (twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)))
        (youngTargetExp p₁ p₂) μG ^ (youngTargetExp p₁ p₂).toReal ≤
      ∫⁻ x' : RightCoset H, cosetConvOuterFiber H μG μH δ hδ hν φ₁ φ₂ hφ₁ hφ₂ p₁ p₂
        (ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne' hp_top.ne)
        x' ∂ν := by
  have hp0 : youngTargetExp p₁ p₂ ≠ 0 := (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne'
  have hr : 0 < (youngTargetExp p₁ p₂).toReal := ENNReal.toReal_pos hp0 hp_top.ne
  have hmC : AEStronglyMeasurable
      (twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))) μG :=
    (measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hφ₁)
      (Complex.measurable_ofReal.comp hφ₂)).aestronglyMeasurable
  rw [lintegral_cosetConvOuterFiber_eq_lintegral_K H μG μH δ hδ hν hφ₁ hφ₂ hr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hmC,
    one_div, ENNReal.rpow_inv_rpow hr.ne']
  refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hr.le
  rw [twistedConv_apply]; refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_; congr with g
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (hφ₁_nn g) (mul_nonneg (hφ₂_nn _)
      (Real.rpow_nonneg (modularFun_nonneg _) _)))]

/-- **Example 4.2(5)** (`item:subgroup-represent-Lp-norm`, exact equality for finite $L^{p_i}$
norms): $\|\phi_1 * (\phi_2 \Delta^{1 / p_1'})\|_p^p$ equals the iterated right-coset integral. -/
theorem eLpNorm_twistedConv_rpow_eq_cosetConvOuterFiber [μG.IsHaarMeasure]
    {ν : Measure (RightCoset H)} (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {φ₁ φ₂ : G → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (hφ₁_nn : ∀ g, 0 ≤ φ₁ g)
    (hφ₂_nn : ∀ g, 0 ≤ φ₂ g) {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (hp_top : youngTargetExp p₁ p₂ < ∞)
    (hφ₁_lt : eLpNorm φ₁ p₁ μG < ∞) (hφ₂_lt : eLpNorm φ₂ p₂ μG < ∞) :
    eLpNorm (twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)))
        (youngTargetExp p₁ p₂) μG ^ (youngTargetExp p₁ p₂).toReal =
      ∫⁻ x' : RightCoset H, cosetConvOuterFiber H μG μH δ hδ hν φ₁ φ₂ hφ₁ hφ₂ p₁ p₂
        (ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne' hp_top.ne)
        x' ∂ν := by
  set α := (holderConj p₁)⁻¹.toReal
  have hp0 : youngTargetExp p₁ p₂ ≠ 0 := (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne'
  have hr : 0 < (youngTargetExp p₁ p₂).toReal := ENNReal.toReal_pos hp0 hp_top.ne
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
    ∫⁻ g : G, ENNReal.ofReal (φ₁ g * (φ₂ (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α)) ∂μG
  let Kn (n : ℕ) (z : G) : ℝ≥0∞ := ∫⁻ g : G,
    ENNReal.ofReal (tr φ₁ n g * (tr φ₂ n (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α)) ∂μG
  have hfn_mono : ∀ z g, Monotone (fun n ↦
      ENNReal.ofReal (tr φ₁ n g * (tr φ₂ n (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α))) :=
    fun z g i j hij ↦ ENNReal.ofReal_le_ofReal (mul_le_mul (htr_mono hφ₁_nn g hij)
      (mul_le_mul (htr_mono hφ₂_nn _ hij) le_rfl (Real.rpow_nonneg (modularFun_nonneg _) _)
        (htr_nn hφ₂_nn j _)) (mul_nonneg (htr_nn hφ₂_nn i _)
          (Real.rpow_nonneg (modularFun_nonneg _) _)) (htr_nn hφ₁_nn j g))
  have hfn_m : ∀ n z, Measurable (fun g : G ↦
      ENNReal.ofReal (tr φ₁ n g * (tr φ₂ n (g⁻¹ * z) * modularFun G (g⁻¹ * z) ^ α))) :=
    fun n z ↦ ENNReal.measurable_ofReal.comp ((htr_m hφ₁ n).mul
      (((htr_m hφ₂ n).comp (measurable_inv.mul_const z)).mul
        ((measurable_modularFun.comp (measurable_inv.mul_const z)).pow_const _)))
  have hKn_eq : ∀ n z, Kn n z =
      ‖twistedConv p₁ μG (fun g ↦ (tr φ₁ n g : ℂ)) (fun g ↦ (tr φ₂ n g : ℂ)) z‖ₑ := fun n z ↦ by
    have hmc : Continuous (fun g : G ↦ modularFun G (g⁻¹ * z) ^ α) :=
      (continuous_modularFun.comp (continuous_inv.mul continuous_const)).rpow_const
        fun _ ↦ Or.inl (modularFun_ne_zero _)
    obtain ⟨M, hM⟩ := ((C.isCompact n).image hmc).bddAbove
    refine (enorm_twistedConv_ofReal_eq_lintegral μG (htr_nn hφ₁_nn n) (htr_nn hφ₂_nn n) p₁ z
      (Integrable.mono' ((integrableOn_const (C := (n : ℝ) * (n * max M 0))
        (C.isCompact n).measure_lt_top.ne).integrable_indicator
        (C.isCompact n).isClosed.measurableSet)
        ((htr_m hφ₁ n).mul (((htr_m hφ₂ n).comp (measurable_inv.mul_const z)).mul
          hmc.measurable)).aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_))).symm
    rw [Real.norm_of_nonneg (mul_nonneg (htr_nn hφ₁_nn n g)
      (mul_nonneg (htr_nn hφ₂_nn n _) (Real.rpow_nonneg (modularFun_nonneg _) _)))]
    by_cases hgC : g ∈ C n
    · rw [indicator_of_mem hgC]; dsimp only [tr]; rw [indicator_of_mem hgC]
      have h₂ : (C n).indicator (fun x ↦ min (φ₂ x) n) (g⁻¹ * z) ≤ n := by
        by_cases h' : g⁻¹ * z ∈ C n <;> simp [h']
      exact mul_le_mul (min_le_right _ _) (mul_le_mul h₂
        ((hM ⟨g, hgC, rfl⟩).trans (le_max_left M 0))
        (Real.rpow_nonneg (modularFun_nonneg _) _) (Nat.cast_nonneg n))
        (mul_nonneg (htr_nn hφ₂_nn n _) (Real.rpow_nonneg (modularFun_nonneg _) _))
        (Nat.cast_nonneg n)
    · simp [tr, hgC]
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
  have hK_m : Measurable K := (ENNReal.measurable_ofReal.comp ((hφ₁.comp measurable_fst).mul
    ((hφ₂.comp (measurable_fst.inv.mul measurable_snd)).mul ((measurable_modularFun.comp
      (measurable_fst.inv.mul measurable_snd)).pow_const _)))).lintegral_prod_left'
  have hKn_m : ∀ n, Measurable (fun z ↦ Kn n z ^ (youngTargetExp p₁ p₂).toReal) := fun n ↦
    ((ENNReal.measurable_ofReal.comp (((htr_m hφ₁ n).comp measurable_fst).mul
      (((htr_m hφ₂ n).comp (measurable_fst.inv.mul measurable_snd)).mul
        ((measurable_modularFun.comp
          (measurable_fst.inv.mul measurable_snd)).pow_const _)))).lintegral_prod_left'
      ).pow_const _
  have hKr_lt : ∫⁻ z : G, K z ^ (youngTargetExp p₁ p₂).toReal ∂μG < ∞ := by
    rw [show (fun z ↦ K z ^ (youngTargetExp p₁ p₂).toReal) =
        fun z ↦ ⨆ n, Kn n z ^ (youngTargetExp p₁ p₂).toReal by
          ext z; rw [← hKn_sup z, ENNReal.iSup_rpow_of_pos hr],
      lintegral_iSup hKn_m
        (fun i j hij z ↦ ENNReal.rpow_le_rpow (lintegral_mono fun g ↦ hfn_mono z g hij) hr.le)]
    refine (iSup_le fun n ↦ ?_).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hr.le (ENNReal.mul_ne_top hφ₁_lt.ne hφ₂_lt.ne))
    have hm₁C : Measurable (fun g ↦ (tr φ₁ n g : ℂ)) := Complex.measurable_ofReal.comp (htr_m hφ₁ n)
    have hm₂C : Measurable (fun g ↦ (tr φ₂ n g : ℂ)) := Complex.measurable_ofReal.comp (htr_m hφ₂ n)
    rw [show ∫⁻ z : G, Kn n z ^ (youngTargetExp p₁ p₂).toReal ∂μG =
        eLpNorm (twistedConv p₁ μG (fun g ↦ (tr φ₁ n g : ℂ)) (fun g ↦ (tr φ₂ n g : ℂ)))
          (youngTargetExp p₁ p₂) μG ^ (youngTargetExp p₁ p₂).toReal by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
        (measurable_twistedConv p₁ hm₁C hm₂C).aestronglyMeasurable,
        one_div, ENNReal.rpow_inv_rpow hr.ne']
      congr with z; congr 1; exact hKn_eq n z]
    refine ENNReal.rpow_le_rpow ((eLpNorm_twistedConv_le_mul μG h hm₁C hm₂C).trans
      (mul_le_mul ?_ ?_ zero_le zero_le)) hr.le
    · rw [eLpNorm_ofReal_comp (htr_m hφ₁ n)]; exact eLpNorm_mono_real
        (htr_m hφ₁ n).aestronglyMeasurable fun g ↦
          (Real.norm_of_nonneg (htr_nn hφ₁_nn n g)).trans_le (htr_le hφ₁_nn n g)
    · rw [eLpNorm_ofReal_comp (htr_m hφ₂ n)]; exact eLpNorm_mono_real
        (htr_m hφ₂ n).aestronglyMeasurable fun g ↦
          (Real.norm_of_nonneg (htr_nn hφ₂_nn n g)).trans_le (htr_le hφ₂_nn n g)
  have hK_ae : ∀ᵐ z ∂μG, K z < ∞ := by
    filter_upwards [ae_lt_top (hK_m.pow_const _) hKr_lt.ne] with z hz
    by_contra htop; rw [eq_top_iff.mpr (le_of_not_gt htop), ENNReal.top_rpow_of_pos hr] at hz
    exact lt_irrefl ∞ hz
  have hmC : AEStronglyMeasurable
      (twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))) μG :=
    (measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hφ₁)
      (Complex.measurable_ofReal.comp hφ₂)).aestronglyMeasurable
  rw [lintegral_cosetConvOuterFiber_eq_lintegral_K H μG μH δ hδ hν hφ₁ hφ₂ hr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hmC,
    one_div, ENNReal.rpow_inv_rpow hr.ne']
  refine lintegral_congr_ae (hK_ae.mono fun z hz ↦ ?_); dsimp only; congr 1
  refine enorm_twistedConv_ofReal_eq_lintegral μG hφ₁_nn hφ₂_nn p₁ z ⟨(hφ₁.mul
    ((hφ₂.comp (measurable_inv.mul_const z)).mul ((measurable_modularFun.comp
      (measurable_inv.mul_const z)).pow_const _))).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (lintegral_congr fun g ↦ ?_).trans_lt hz
  exact Real.eNorm_eq_ofReal (mul_nonneg (hφ₁_nn g)
    (mul_nonneg (hφ₂_nn _) (Real.rpow_nonneg (modularFun_nonneg _) _)))
end Example42Integrals

end Papers.arxiv_2302_01084
