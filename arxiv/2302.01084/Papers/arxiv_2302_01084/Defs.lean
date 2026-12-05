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

public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Optimal Constant of Young's Convolution Inequality on Locally Compact Groups

This module formalizes the foundational definitions (`holderConj`, `youngTargetExp`,
`IsValidYoungExponents`, `modularFun`, `groupConv`, `twistedConv`, `youngConst`) and classical
upper bound $Y(p_1, p_2; G) \le 1$, Haar-scaling and isomorphism invariance, strict positivity,
and nonnegative reduction from Section 1 and Section 2.1 of Takashi Satomi, *Inequality on the
optimal constant of Young's convolution inequality for locally compact groups and their closed
subgroups*, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

/-! ### Exponents and Hölder Conjugates -/

/-- The Hölder conjugate exponent $p' = (1 - p^{-1})^{-1}$ in $[0, \infty]$. -/
noncomputable def holderConj (p : ℝ≥0∞) : ℝ≥0∞ := (1 - p⁻¹)⁻¹
theorem holderConj_def (p : ℝ≥0∞) : holderConj p = (1 - p⁻¹)⁻¹ := by rfl
/-- The target exponent $p = (p_1^{-1} + p_2^{-1} - 1)^{-1}$ in Young's convolution inequality. -/
noncomputable def youngTargetExp (p₁ p₂ : ℝ≥0∞) : ℝ≥0∞ := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
theorem youngTargetExp_def (p₁ p₂ : ℝ≥0∞) : youngTargetExp p₁ p₂ = (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ := by rfl
/-- Admissibility condition $1 \le p_1, p_2 \le \infty$ and $1 / p_1 + 1 / p_2 \ge 1$. -/
def IsValidYoungExponents (p₁ p₂ : ℝ≥0∞) : Prop := 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ 1 ≤ p₁⁻¹ + p₂⁻¹
theorem isValidYoungExponents_def (p₁ p₂ : ℝ≥0∞) :
    IsValidYoungExponents p₁ p₂ = (1 ≤ p₁ ∧ 1 ≤ p₂ ∧ 1 ≤ p₁⁻¹ + p₂⁻¹) := by rfl
@[simp, grind =] theorem isValidYoungExponents_iff (p₁ p₂ : ℝ≥0∞) :
    IsValidYoungExponents p₁ p₂ ↔ 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ 1 ≤ p₁⁻¹ + p₂⁻¹ := by rfl

section Exponents
variable {p p₁ p₂ : ℝ≥0∞}
theorem IsValidYoungExponents.one_le_left (h : IsValidYoungExponents p₁ p₂) : 1 ≤ p₁ := h.1
theorem IsValidYoungExponents.one_le_right (h : IsValidYoungExponents p₁ p₂) : 1 ≤ p₂ := h.2.1
theorem IsValidYoungExponents.one_le_inv_add_inv (h : IsValidYoungExponents p₁ p₂) :
    1 ≤ p₁⁻¹ + p₂⁻¹ := h.2.2
theorem IsValidYoungExponents.symm (h : IsValidYoungExponents p₁ p₂) :
    IsValidYoungExponents p₂ p₁ := ⟨h.2.1, h.1, add_comm p₁⁻¹ p₂⁻¹ ▸ h.2.2⟩
theorem IsValidYoungExponents.ne_zero_left (h : IsValidYoungExponents p₁ p₂) : p₁ ≠ 0 :=
  (zero_lt_one.trans_le h.1).ne'
theorem IsValidYoungExponents.ne_zero_right (h : IsValidYoungExponents p₁ p₂) : p₂ ≠ 0 :=
  (zero_lt_one.trans_le h.2.1).ne'
@[simp] theorem holderConj_one : holderConj 1 = ∞ := by simp [holderConj_def]
@[simp] theorem holderConj_top : holderConj ∞ = 1 := by simp [holderConj_def]
theorem inv_holderConj (q : ℝ≥0∞) : (holderConj q)⁻¹ = 1 - q⁻¹ := by rw [holderConj_def, inv_inv]
theorem one_le_holderConj (q : ℝ≥0∞) : 1 ≤ holderConj q := by simp [holderConj_def]
theorem inv_add_inv_holderConj (hp : 1 ≤ p) : p⁻¹ + (holderConj p)⁻¹ = 1 :=
  inv_holderConj p ▸ add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)
theorem holderConj_symm (hp : 1 ≤ p) : holderConj (holderConj p) = p := by
  rw [holderConj_def, inv_holderConj, ENNReal.sub_eq_of_eq_add (tsub_le_self.trans_lt
    ENNReal.one_lt_top).ne (add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)).symm, inv_inv]
theorem inv_holderConj_toReal (hp : 1 ≤ p) : (holderConj p)⁻¹.toReal = 1 - p⁻¹.toReal := by
  rw [inv_holderConj, ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp) ENNReal.one_ne_top,
    ENNReal.toReal_one]
theorem inv_youngTargetExp (q₁ q₂ : ℝ≥0∞) : (youngTargetExp q₁ q₂)⁻¹ = q₁⁻¹ + q₂⁻¹ - 1 :=
  inv_inv _
theorem one_le_youngTargetExp (h : IsValidYoungExponents p₁ p₂) : 1 ≤ youngTargetExp p₁ p₂ := by
  simpa [youngTargetExp_def] using ENNReal.inv_le_inv.mpr (tsub_le_iff_right.mpr
    (add_le_add (ENNReal.inv_le_one.mpr h.1) (ENNReal.inv_le_one.mpr h.2.1)))
theorem inv_add_inv_eq_one_add_inv_youngTargetExp (h : IsValidYoungExponents p₁ p₂) :
    p₁⁻¹ + p₂⁻¹ = 1 + (youngTargetExp p₁ p₂)⁻¹ := by
  rw [inv_youngTargetExp, add_comm (1 : ℝ≥0∞), tsub_add_cancel_of_le h.2.2]
theorem youngTargetExp_comm (q₁ q₂ : ℝ≥0∞) : youngTargetExp q₁ q₂ = youngTargetExp q₂ q₁ := by
  rw [youngTargetExp_def, youngTargetExp_def, add_comm]
theorem youngTargetExp_eq_top_iff (h : IsValidYoungExponents p₁ p₂) :
    youngTargetExp p₁ p₂ = ∞ ↔ p₁⁻¹ + p₂⁻¹ = 1 := by
  rw [youngTargetExp_def, ENNReal.inv_eq_top, tsub_eq_zero_iff_le]
  exact ⟨fun hle ↦ le_antisymm hle h.2.2, fun heq ↦ heq.le⟩
@[simp] theorem youngTargetExp_one_left (q₂ : ℝ≥0∞) : youngTargetExp 1 q₂ = q₂ := by
  rw [youngTargetExp_def, inv_one, ENNReal.add_sub_cancel_left ENNReal.one_ne_top, inv_inv]
@[simp] theorem youngTargetExp_one_right (q₁ : ℝ≥0∞) : youngTargetExp q₁ 1 = q₁ :=
  (youngTargetExp_comm q₁ 1).trans (youngTargetExp_one_left q₁)
theorem inv_youngTargetExp_toReal (h : IsValidYoungExponents p₁ p₂) :
    (youngTargetExp p₁ p₂)⁻¹.toReal = p₁⁻¹.toReal + p₂⁻¹.toReal - 1 := by
  have h1 : p₁⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.mpr h.1).trans_lt ENNReal.one_lt_top).ne
  have h2 : p₂⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.mpr h.2.1).trans_lt ENNReal.one_lt_top).ne
  rw [inv_youngTargetExp, ENNReal.toReal_sub_of_le h.2.2 (ENNReal.add_ne_top.mpr ⟨h1, h2⟩),
    ENNReal.toReal_add h1 h2, ENNReal.toReal_one]
theorem inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left
    (h : IsValidYoungExponents p₁ p₂) :
    (youngTargetExp p₁ p₂)⁻¹.toReal + (holderConj p₁)⁻¹.toReal = p₂⁻¹.toReal := by
  rw [inv_youngTargetExp_toReal h, inv_holderConj_toReal h.1]; ring
theorem inv_youngTargetExp_add_inv_holderConj_left (h : IsValidYoungExponents p₁ p₂) :
    (youngTargetExp p₁ p₂)⁻¹ + (holderConj p₁)⁻¹ = p₂⁻¹ := by
  have h1 := ((ENNReal.inv_le_one.mpr (one_le_youngTargetExp h)).trans_lt ENNReal.one_lt_top).ne
  have h2 := ((ENNReal.inv_le_one.mpr (one_le_holderConj p₁)).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      ((ENNReal.inv_le_one.mpr h.2.1).trans_lt ENNReal.one_lt_top).ne,
    ENNReal.toReal_add h1 h2, inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left h]
theorem inv_youngTargetExp_add_inv_holderConj_right (h : IsValidYoungExponents p₁ p₂) :
    (youngTargetExp p₁ p₂)⁻¹ + (holderConj p₂)⁻¹ = p₁⁻¹ :=
  youngTargetExp_comm p₁ p₂ ▸ inv_youngTargetExp_add_inv_holderConj_left h.symm
theorem inv_youngTargetExp_toReal_add_inv_holderConj_toReal_right
    (h : IsValidYoungExponents p₁ p₂) :
    (youngTargetExp p₁ p₂)⁻¹.toReal + (holderConj p₂)⁻¹.toReal = p₁⁻¹.toReal :=
  youngTargetExp_comm p₁ p₂ ▸ inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left h.symm
/-- Off the boundary $\{p_1 = 1\} \cup \{p_2 = 1\} \cup \{p_1^{-1} + p_2^{-1} = 1\}$, all three
exponents $p_1, p_2, p$ lie strictly in $(1, \infty)$. -/
theorem IsValidYoungExponents.interior_of_not_boundary (h : IsValidYoungExponents p₁ p₂)
    (hb : ¬ (p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1)) :
    1 < p₁ ∧ p₁ < ∞ ∧ 1 < p₂ ∧ p₂ < ∞ ∧ 1 < youngTargetExp p₁ p₂ ∧ youngTargetExp p₁ p₂ < ∞ := by
  push Not at hb; rcases hb with ⟨hp₁_ne, hp₂_ne, hsum_ne⟩
  have hp₁_gt := lt_of_le_of_ne h.1 hp₁_ne.symm; have hp₂_gt := lt_of_le_of_ne h.2.1 hp₂_ne.symm
  have hsub_lt : p₁⁻¹ + p₂⁻¹ - 1 < 1 := ENNReal.sub_lt_of_lt_add h.2.2 (ENNReal.add_lt_add
    (by simpa using ENNReal.inv_lt_inv.mpr hp₁_gt) (by simpa using ENNReal.inv_lt_inv.mpr hp₂_gt))
  exact ⟨hp₁_gt, lt_top_iff_ne_top.mpr fun ht ↦
      (not_lt_of_ge (ENNReal.one_le_inv.mp (by simpa [ht] using h.2.2))) hp₂_gt,
    hp₂_gt, lt_top_iff_ne_top.mpr fun ht ↦
      (not_lt_of_ge (ENNReal.one_le_inv.mp (by simpa [ht] using h.2.2))) hp₁_gt,
    by simpa [youngTargetExp_def] using ENNReal.inv_lt_inv.mpr hsub_lt,
    lt_top_iff_ne_top.mpr (mt (youngTargetExp_eq_top_iff h).mp hsum_ne)⟩
/-- Characterization of the boundary cases of Young's convolution inequality. -/
theorem boundary_iff_not_interior (h : IsValidYoungExponents p₁ p₂) :
    (p₁ = 1 ∨ p₂ = 1 ∨ youngTargetExp p₁ p₂ = ∞) ↔
      ¬ (1 < p₁ ∧ p₁ < ∞ ∧ 1 < p₂ ∧ p₂ < ∞ ∧
        1 < youngTargetExp p₁ p₂ ∧ youngTargetExp p₁ p₂ < ∞) := by
  rw [youngTargetExp_eq_top_iff h]
  refine ⟨?_, fun hnot ↦ by_contra fun hb ↦ hnot (h.interior_of_not_boundary hb)⟩
  rintro (rfl | rfl | hsum) hint
  exacts [lt_irrefl _ hint.1, lt_irrefl _ hint.2.2.1,
    ((youngTargetExp_eq_top_iff h).mpr hsum ▸ hint.2.2.2.2.2).false]
end Exponents

/-! ### The Modular Function -/

/-- The modular function $\Delta : G \to \mathbb{R}_{> 0}$ of a locally compact group $G$. -/
noncomputable def modularFun (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (g : G) : ℝ := (Measure.modularCharacter g : ℝ)⁻¹
theorem modularFun_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : modularFun G = fun g ↦ (Measure.modularCharacter g : ℝ)⁻¹ := by rfl
theorem modularFun_eq_inv_modularCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) :
    modularFun G g = (Measure.modularCharacter g : ℝ)⁻¹ := by rfl

section ModularFun
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
theorem modularFun_pos (g : G) : 0 < modularFun G g := inv_pos.mpr
  (NNReal.coe_pos.mpr (TauCeti.modularCharacter_apply g ▸ Measure.modularCharacterFun_pos g))
theorem modularFun_nonneg (g : G) : 0 ≤ modularFun G g := (modularFun_pos g).le
theorem modularFun_ne_zero (g : G) : modularFun G g ≠ 0 := (modularFun_pos g).ne'
@[simp] theorem modularFun_one : modularFun G 1 = 1 := by simp [modularFun_def]
theorem modularFun_mul (g h : G) : modularFun G (g * h) = modularFun G g * modularFun G h := by
  simp only [modularFun_eq_inv_modularCharacter, map_mul, NNReal.coe_mul, mul_inv]
theorem modularFun_inv (g : G) : modularFun G g⁻¹ = (modularFun G g)⁻¹ := by
  simp only [modularFun_eq_inv_modularCharacter, map_inv, NNReal.coe_inv, inv_inv]
@[fun_prop] theorem continuous_modularFun : Continuous (modularFun G) :=
  Continuous.inv₀ (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter) fun g ↦
    fun h0 ↦ modularFun_ne_zero g (by simp [modularFun_eq_inv_modularCharacter, h0])
@[fun_prop] theorem measurable_modularFun [MeasurableSpace G] [OpensMeasurableSpace G] :
    Measurable (modularFun G) := continuous_modularFun.measurable
theorem modularFun_eq_one_of_isUnimodularGroup (hG : MeasureTheory.IsUnimodularGroup G) (g : G) :
    modularFun G g = 1 := by simp [modularFun_eq_inv_modularCharacter, hG g]
theorem modularFun_eq_one_of_compactSpace {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (h : H) : modularFun H h = 1 :=
  modularFun_eq_one_of_isUnimodularGroup (MeasureTheory.isUnimodularGroup_of_compactSpace H) h
theorem modularFun_eq_one_of_commGroup {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [LocallyCompactSpace A] (a : A) : modularFun A a = 1 :=
  modularFun_eq_one_of_isUnimodularGroup (MeasureTheory.isUnimodularGroup_of_commGroup A) a
/-- Invariance of the modular function under topological group isomorphism. -/
theorem modularFun_congr {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] (e : G ≃ₜ* H) (g : G) : modularFun H (e g) = modularFun G g := by
  borelize G H; let μG : Measure G := Measure.haar; let μH : Measure H := μG.map e
  have _ : μH.IsHaarMeasure := e.isHaarMeasure_map μG
  obtain ⟨⟨f, hf_c⟩, hf_k, hf_nn, hf_1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hf0 : ∫ y, f y ∂μH ≠ 0 :=
    (hf_c.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_k hf_nn hf_1).ne'
  have hden : ∫ y, f y ∂μH = ∫ x, (f ∘ e) x ∂μG :=
    integral_map e.continuous.measurable.aemeasurable hf_c.aestronglyMeasurable
  have hnum : ∫ y, f (y * e g) ∂μH = ∫ x, (f ∘ e) (x * g) ∂μG :=
    (integral_map (μ := μG) (φ := e) e.continuous.measurable.aemeasurable
      (f := fun y ↦ f (y * e g))
      (hf_c.comp (continuous_id.mul continuous_const)).aestronglyMeasurable).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg f (map_mul e x g).symm))
  rw [modularFun_eq_inv_modularCharacter, modularFun_eq_inv_modularCharacter,
    TauCeti.modularCharacter_eq_integral_div hf_c hf_k hf0 (e g),
    TauCeti.modularCharacter_eq_integral_div (hf_c.comp e.continuous)
      (hf_k.comp_homeomorph e.toHomeomorph) (hden ▸ hf0) g, hnum, hden]; rfl

section Integration
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
theorem integral_inv_eq_integral_div_modularFun_real (φ : G → ℝ) :
    ∫ g, φ g⁻¹ ∂μ = ∫ g, φ g / modularFun G g ∂μ := by
  rw [TauCeti.integral_inv_eq_integral_modularCharacter_smul_of_regular]; congr with g
  rw [modularFun_eq_inv_modularCharacter, smul_eq_mul, div_inv_eq_mul, mul_comm]
theorem integral_inv_eq_integral_div_modularFun (φ : G → ℂ) :
    ∫ g, φ g⁻¹ ∂μ = ∫ g, φ g / (modularFun G g : ℂ) ∂μ := by
  rw [TauCeti.integral_inv_eq_integral_modularCharacter_smul_of_regular]; congr with g
  rw [modularFun_eq_inv_modularCharacter, Complex.real_smul, Complex.ofReal_inv, div_inv_eq_mul,
    mul_comm]
theorem lintegral_inv_eq_lintegral_div_modularFun (f : G → ℝ≥0∞) :
    ∫⁻ g, f g⁻¹ ∂μ = ∫⁻ g, f g * ENNReal.ofReal (modularFun G g)⁻¹ ∂μ := by
  rw [TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular]; congr with g
  rw [modularFun_eq_inv_modularCharacter, inv_inv, ENNReal.ofReal_coe_nnreal, mul_comm]
theorem lintegral_inv_mul_modularFun (f : G → ℝ≥0∞) :
    ∫⁻ g, f g⁻¹ * ENNReal.ofReal (modularFun G g⁻¹) ∂μ = ∫⁻ g, f g ∂μ := by
  rw [lintegral_inv_eq_lintegral_div_modularFun (fun g ↦ f g * ENNReal.ofReal (modularFun G g))]
  congr with g; rw [mul_assoc, ← ENNReal.ofReal_mul (modularFun_nonneg g),
    mul_inv_cancel₀ (modularFun_ne_zero g), ENNReal.ofReal_one, mul_one]
theorem lintegral_mul_right_eq_div_modularFun (f : G → ℝ≥0∞) (g : G) :
    ∫⁻ x, f (x * g) ∂μ = ENNReal.ofReal (modularFun G g)⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular,
    modularFun_eq_inv_modularCharacter, inv_inv, ENNReal.ofReal_coe_nnreal]
end Integration
end ModularFun

/-! ### Group Convolution and the Optimal Constant `youngConst` -/

/-- Convolution $(\phi_1 * \phi_2)(g') = \int_G \phi_1(g) \phi_2(g^{-1} g') \, d\mu(g)$. -/
noncomputable def groupConv {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) : ℂ := ∫ g, φ₁ g * φ₂ (g⁻¹ * g') ∂μ
theorem groupConv_def {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) (φ₁ φ₂ : G → ℂ) :
    groupConv μ φ₁ φ₂ = fun g' ↦ ∫ g, φ₁ g * φ₂ (g⁻¹ * g') ∂μ := by rfl
@[simp] theorem groupConv_apply {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) :
    groupConv μ φ₁ φ₂ g' = ∫ g, φ₁ g * φ₂ (g⁻¹ * g') ∂μ := by rfl

section ConvDefs
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G]
/-- Modular-twisted convolution $\phi_1 * (\phi_2 \Delta^{1 / p_1'})$. -/
noncomputable def twistedConv (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) : G → ℂ :=
  groupConv μ φ₁ (fun g ↦ φ₂ g * ((modularFun G g ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))
theorem twistedConv_def (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) : twistedConv p₁ μ φ₁ φ₂ =
    groupConv μ φ₁ fun g ↦ φ₂ g * ((modularFun G g ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ) := by rfl
@[simp] theorem twistedConv_apply (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) :
    twistedConv p₁ μ φ₁ φ₂ g' = ∫ g, φ₁ g * (φ₂ (g⁻¹ * g') *
      ((modularFun G (g⁻¹ * g') ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ)) ∂μ := by rfl
private lemma twistedConv_smul (p₁ : ℝ≥0∞) (μ : Measure G) (c₁ c₂ : ℂ) (φ₁ φ₂ : G → ℂ) :
    twistedConv p₁ μ (c₁ • φ₁) (c₂ • φ₂) = (c₁ * c₂) • twistedConv p₁ μ φ₁ φ₂ := by
  ext g'; simp only [twistedConv_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr with g; ring
/-- $L^p$-norms of $\phi_1 * (\phi_2 \Delta^{1 / p_1'})$ over normalized measurable pairs. -/
def youngRatioSet (p₁ p₂ : ℝ≥0∞) (μ : Measure G) : Set ℝ :=
  { r | ∃ φ₁ φ₂ : G → ℂ, Measurable φ₁ ∧ Measurable φ₂ ∧ eLpNorm φ₁ p₁ μ = 1 ∧
      eLpNorm φ₂ p₂ μ = 1 ∧
      r = (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal }
theorem youngRatioSet_def (p₁ p₂ : ℝ≥0∞) (μ : Measure G) : youngRatioSet p₁ p₂ μ =
  { r | ∃ φ₁ φ₂ : G → ℂ, Measurable φ₁ ∧ Measurable φ₂ ∧ eLpNorm φ₁ p₁ μ = 1 ∧
      eLpNorm φ₂ p₂ μ = 1 ∧
      r = (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal } := by rfl
@[simp, grind =] theorem mem_youngRatioSet_iff {p₁ p₂ : ℝ≥0∞} {μ : Measure G} {r : ℝ} :
    r ∈ youngRatioSet p₁ p₂ μ ↔ ∃ φ₁ φ₂ : G → ℂ, Measurable φ₁ ∧ Measurable φ₂ ∧
      eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      r = (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal := by rfl
/-- Subset of `youngRatioSet` restricted to nonnegative real measurable test functions. -/
def youngNonnegRatioSet (p₁ p₂ : ℝ≥0∞) (μ : Measure G) : Set ℝ :=
  { r | ∃ φ₁ φ₂ : G → ℝ, Measurable φ₁ ∧ Measurable φ₂ ∧ (∀ g, 0 ≤ φ₁ g) ∧ (∀ g, 0 ≤ φ₂ g) ∧
      eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      r = (eLpNorm (twistedConv p₁ μ (fun g ↦ ↑(φ₁ g)) (fun g ↦ ↑(φ₂ g)))
        (youngTargetExp p₁ p₂) μ).toReal }
theorem youngNonnegRatioSet_def (p₁ p₂ : ℝ≥0∞) (μ : Measure G) : youngNonnegRatioSet p₁ p₂ μ =
  { r | ∃ φ₁ φ₂ : G → ℝ, Measurable φ₁ ∧ Measurable φ₂ ∧ (∀ g, 0 ≤ φ₁ g) ∧ (∀ g, 0 ≤ φ₂ g) ∧
      eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      r = (eLpNorm (twistedConv p₁ μ (fun g ↦ ↑(φ₁ g)) (fun g ↦ ↑(φ₂ g)))
        (youngTargetExp p₁ p₂) μ).toReal } := by rfl
@[simp, grind =] theorem mem_youngNonnegRatioSet_iff {p₁ p₂ : ℝ≥0∞} {μ : Measure G} {r : ℝ} :
    r ∈ youngNonnegRatioSet p₁ p₂ μ ↔ ∃ φ₁ φ₂ : G → ℝ, Measurable φ₁ ∧ Measurable φ₂ ∧
      (∀ g, 0 ≤ φ₁ g) ∧ (∀ g, 0 ≤ φ₂ g) ∧ eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      r = (eLpNorm (twistedConv p₁ μ (fun g ↦ ↑(φ₁ g)) (fun g ↦ ↑(φ₂ g)))
        (youngTargetExp p₁ p₂) μ).toReal := by rfl
end ConvDefs

/-- The optimal constant $Y(p_1, p_2; G)$ of Young's convolution inequality on $G$. -/
noncomputable def youngConst (p₁ p₂ : ℝ≥0∞) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] : ℝ :=
  sSup (youngRatioSet p₁ p₂ (Measure.haar : Measure G))
theorem youngConst_def (p₁ p₂ : ℝ≥0∞) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    youngConst p₁ p₂ G = sSup (youngRatioSet p₁ p₂ (Measure.haar : Measure G)) := by rfl

/-! ### Non-Emptiness, Haar Scaling Invariance, and Isomorphism Invariance -/

private lemma enorm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
theorem eLpNorm_ofReal_comp {α : Type*} [MeasurableSpace α] {φ : α → ℝ} (hφ : Measurable φ)
    (p : ℝ≥0∞) (μ : Measure α) : eLpNorm (fun x ↦ (φ x : ℂ)) p μ = eLpNorm φ p μ := by
  have h1 := (eLpNorm_norm (p := p) (μ := μ) (fun x ↦ (φ x : ℂ))
    (Complex.measurable_ofReal.comp hφ).aestronglyMeasurable).symm
  simp_rw [Complex.norm_real] at h1; exact h1.trans (eLpNorm_norm φ hφ.aestronglyMeasurable)

section Invariance
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G]
private lemma youngNonnegRatioSet_subset {p₁ p₂ : ℝ≥0∞} {μ : Measure G} :
    youngNonnegRatioSet p₁ p₂ μ ⊆ youngRatioSet p₁ p₂ μ := by
  rintro r ⟨φ₁, φ₂, hm₁, hm₂, _, _, hn₁, hn₂, rfl⟩
  exact ⟨_, _, Complex.measurable_ofReal.comp hm₁, Complex.measurable_ofReal.comp hm₂,
    (eLpNorm_ofReal_comp hm₁ p₁ μ).trans hn₁, (eLpNorm_ofReal_comp hm₂ p₂ μ).trans hn₂, rfl⟩
omit [IsTopologicalGroup G] in
private lemma exists_normalized_indicator [T2Space G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ φ : G → ℝ, Measurable φ ∧ (∀ g, 0 ≤ φ g) ∧ eLpNorm φ p μ = 1 := by
  obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hK_pos : 0 < μ K := (isOpen_interior.measure_pos μ
    ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩).trans_le (measure_mono interior_subset)
  have hμr : 0 < (μ K).toReal := ENNReal.toReal_pos hK_pos.ne' hK.measure_lt_top.ne
  set c : ℝ := (μ K).toReal ^ (-(1 / p.toReal)); have hc : 0 < c := Real.rpow_pos_of_pos hμr _
  refine ⟨K.indicator fun _ ↦ c, measurable_const.indicator hKm,
    fun g ↦ Set.indicator_nonneg (fun _ _ ↦ hc.le) g, ?_⟩
  rw [eLpNorm_indicator_const' hKm.nullMeasurableSet hK_pos.ne' (zero_lt_one.trans_le hp).ne',
    Real.eNorm_eq_ofReal hc.le, ← ENNReal.ofReal_toReal hK.measure_lt_top.ne,
    ENNReal.ofReal_rpow_of_pos hμr, ← ENNReal.ofReal_mul hc.le,
    ← Real.rpow_add hμr, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
theorem youngNonnegRatioSet_nonempty [T2Space G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) : (youngNonnegRatioSet p₁ p₂ μ).Nonempty := by
  obtain ⟨φ₁, hm₁, hnn₁, hn₁⟩ := exists_normalized_indicator μ hp₁
  obtain ⟨φ₂, hm₂, hnn₂, hn₂⟩ := exists_normalized_indicator μ hp₂
  exact ⟨_, φ₁, φ₂, hm₁, hm₂, hnn₁, hnn₂, hn₁, hn₂, rfl⟩
theorem youngRatioSet_nonempty [T2Space G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) : (youngRatioSet p₁ p₂ μ).Nonempty :=
  (youngNonnegRatioSet_nonempty μ hp₁ hp₂).mono youngNonnegRatioSet_subset
private lemma youngRatioSet_smul_subset (ν : Measure G) {c : ℝ≥0} (hc : c ≠ 0)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngRatioSet p₁ p₂ (c • ν) ⊆ youngRatioSet p₁ p₂ ν := by
  rintro r ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩; set p := youngTargetExp p₁ p₂
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hnorm : ∀ {q : ℝ≥0∞} {φ : G → ℂ}, eLpNorm φ q (c • ν) = 1 →
      eLpNorm ((((c : ℝ) ^ q.toReal⁻¹ : ℝ) : ℂ) • φ) q ν = 1 := fun hq ↦ by
    rw [eLpNorm_const_smul, enorm_ofReal_nonneg (Real.rpow_nonneg hc_pos.le _),
      ← ENNReal.ofReal_rpow_of_pos hc_pos, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.coe_rpow_of_ne_zero hc, ← smul_eq_mul, ← ENNReal.smul_def,
      ← eLpNorm_smul_measure_of_ne_zero' hc, hq]
  set a₁ : ℝ := (c : ℝ) ^ p₁.toReal⁻¹; set a₂ : ℝ := (c : ℝ) ^ p₂.toReal⁻¹
  refine ⟨(a₁ : ℂ) • φ₁, (a₂ : ℂ) • φ₂, hm₁.const_smul _, hm₂.const_smul _, hnorm hn₁, hnorm hn₂,
    ?_⟩
  have hexp : p₁.toReal⁻¹ + p₂.toReal⁻¹ = 1 + p.toReal⁻¹ := by
    have htr := inv_youngTargetExp_toReal h; simp only [ENNReal.toReal_inv] at htr; linarith
  have hconv_c : twistedConv p₁ (c • ν) φ₁ φ₂ = ((c : ℝ) : ℂ) • twistedConv p₁ ν φ₁ φ₂ := by
    ext g'; simp [twistedConv_apply, integral_smul_nnreal_measure, NNReal.smul_def]
  congr 1; rw [hconv_c, eLpNorm_smul_measure_of_ne_zero' hc, ENNReal.smul_def, smul_eq_mul,
    eLpNorm_const_smul, twistedConv_smul, ← Complex.ofReal_mul, eLpNorm_const_smul, ← mul_assoc]
  congr 1; rw [show a₁ * a₂ = (c : ℝ) ^ p.toReal⁻¹ * (c : ℝ) by
      rw [← Real.rpow_add hc_pos, hexp, Real.rpow_add hc_pos, Real.rpow_one, mul_comm],
    enorm_ofReal_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _) hc_pos.le),
    enorm_ofReal_nonneg hc_pos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _),
    ← ENNReal.ofReal_rpow_of_pos hc_pos, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_rpow_of_ne_zero hc]
theorem youngRatioSet_smul_haar (ν : Measure G) {c : ℝ≥0} (hc : c ≠ 0)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngRatioSet p₁ p₂ (c • ν) = youngRatioSet p₁ p₂ ν :=
  Subset.antisymm (youngRatioSet_smul_subset ν hc h)
    (by simpa [inv_smul_smul₀ hc] using youngRatioSet_smul_subset (c • ν) (inv_ne_zero hc) h)
theorem youngConst_eq_sSup_of_isHaarMeasure [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    sSup (youngRatioSet p₁ p₂ μ) = youngConst p₁ p₂ G := by
  rw [youngConst_def, Measure.isMulLeftInvariant_eq_smul_of_regular μ (Measure.haar : Measure G),
    youngRatioSet_smul_haar _ (Measure.haarScalarFactor_pos_of_isHaarMeasure μ _).ne' h]
end Invariance

private lemma youngRatioSet_haar_subset_of_equiv {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B]
    [MeasurableSpace B] [BorelSpace B] (f : A ≃ₜ* B)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngRatioSet p₁ p₂ (Measure.haar : Measure B) ⊆
      youngRatioSet p₁ p₂ (Measure.haar : Measure A) := by
  let μA : Measure A := Measure.haar; let μB : Measure B := μA.map f
  have _ : μB.IsHaarMeasure := f.isHaarMeasure_map μA
  have _ : μB.Regular := Measure.Regular.map (μ := μA) f.toHomeomorph
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular (Measure.haar : Measure B) μB,
    youngRatioSet_smul_haar _ (Measure.haarScalarFactor_pos_of_isHaarMeasure _ μB).ne' h]
  rintro r ⟨ψ₁, ψ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩; have hf : Measurable f := f.continuous.measurable
  have hconv : twistedConv p₁ μA (ψ₁ ∘ f) (ψ₂ ∘ f) = twistedConv p₁ μB ψ₁ ψ₂ ∘ f := by
    ext a; simp only [twistedConv_apply, Function.comp_apply]
    rw [show μB = μA.map f.toHomeomorph.toMeasurableEquiv from rfl,
      integral_map_equiv f.toHomeomorph.toMeasurableEquiv]; congr with x
    change _ = ψ₁ (f x) * (ψ₂ ((f x)⁻¹ * f a) *
      ((modularFun B ((f x)⁻¹ * f a) ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))
    rw [show (f x)⁻¹ * f a = f (x⁻¹ * a) by rw [map_mul, map_inv], modularFun_congr f]
  refine ⟨ψ₁ ∘ f, ψ₂ ∘ f, hm₁.comp hf, hm₂.comp hf,
    (eLpNorm_map_measure hm₁.aestronglyMeasurable hf.aemeasurable).symm.trans hn₁,
    (eLpNorm_map_measure hm₂.aestronglyMeasurable hf.aemeasurable).symm.trans hn₂, ?_⟩
  congr 1; rw [hconv]
  by_cases hsm : AEStronglyMeasurable (twistedConv p₁ μB ψ₁ ψ₂) μB
  · exact eLpNorm_map_measure hsm hf.aemeasurable
  · exact (eLpNorm_of_not_aestronglyMeasurable hsm).trans (eLpNorm_of_not_aestronglyMeasurable
      fun hc ↦ hsm (f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        |>.aestronglyMeasurable_map_iff.mpr hc)).symm

/-- Invariance of `youngConst` under topological group isomorphisms `e : G ≃ₜ* H`. -/
theorem youngConst_congr {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ* H) {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G = youngConst p₁ p₂ H :=
  congrArg sSup (Subset.antisymm
    (youngRatioSet_haar_subset_of_equiv e.symm h) (youngRatioSet_haar_subset_of_equiv e h))

/-! ### Classical Young's Convolution Inequality and Consequences -/

section ClassicalYoung
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
omit [LocallyCompactSpace G] in
theorem measurable_groupConv {μ : Measure G} [SigmaFinite μ] {φ₁ φ₂ : G → ℂ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) : Measurable (groupConv μ φ₁ φ₂) :=
  (((hφ₁.comp measurable_snd).mul
    (hφ₂.comp (measurable_snd.inv.mul measurable_fst))).stronglyMeasurable).integral_prod_right'
    |>.measurable
theorem measurable_twistedConv {μ : Measure G} [SigmaFinite μ] (p₁ : ℝ≥0∞) {φ₁ φ₂ : G → ℂ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) : Measurable (twistedConv p₁ μ φ₁ φ₂) :=
  measurable_groupConv hφ₁
    (hφ₂.mul (Complex.measurable_ofReal.comp (measurable_modularFun.pow_const _)))
omit [SecondCountableTopology G] [BorelSpace G] in
private lemma enorm_twistedConv_le (μ : Measure G) (p₁ : ℝ≥0∞) (φ₁ φ₂ : G → ℂ) (g' : G) :
    ‖twistedConv p₁ μ φ₁ φ₂ g'‖ₑ ≤ ∫⁻ g, ‖φ₁ g‖ₑ * (‖φ₂ (g⁻¹ * g')‖ₑ *
      ENNReal.ofReal (modularFun G (g⁻¹ * g') ^ (holderConj p₁)⁻¹.toReal)) ∂μ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_; congr with g
  rw [eNorm_mul, eNorm_mul, enorm_ofReal_nonneg (Real.rpow_nonneg (modularFun_nonneg _) _)]
private lemma lintegral_shift_modular_rpow (μ : Measure G) [μ.IsHaarMeasure]
    (f : G → ℝ≥0∞) (g' : G) {a q : ℝ} (hq : 0 < q) (hab : a * q = 1) :
    ∫⁻ g, (f (g⁻¹ * g') * ENNReal.ofReal (modularFun G (g⁻¹ * g') ^ a)) ^ q ∂μ =
      ∫⁻ g, f g ^ q ∂μ := by
  have hrw : (fun g ↦ (f (g⁻¹ * g') * ENNReal.ofReal (modularFun G (g⁻¹ * g') ^ a)) ^ q) =
      fun g ↦ f (g⁻¹ * g') ^ q * ENNReal.ofReal (modularFun G (g⁻¹ * g')) := by
    ext g; have hd : 0 < modularFun G (g⁻¹ * g') := modularFun_pos _
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_pos
      (Real.rpow_pos_of_pos hd _), ← Real.rpow_mul hd.le, hab, Real.rpow_one]
  rw [hrw, ← lintegral_mul_left_eq_self _ g']; simp_rw [mul_inv_rev, inv_mul_cancel_right]
  exact lintegral_inv_mul_modularFun (fun g ↦ f g ^ q)
/-- Classical Young's convolution inequality on any second-countable locally compact Borel
group: $\|\phi_1 * (\phi_2 \Delta^{1 / p_1'})\|_p \le \|\phi_1\|_{p_1} \|\phi_2\|_{p_2}$. -/
theorem eLpNorm_twistedConv_le_mul (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    {φ₁ φ₂ : G → ℂ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ ≤
      eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  set p := youngTargetExp p₁ p₂; have hp_one : 1 ≤ p := one_le_youngTargetExp h
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp_one).ne'
  have hconv_sm : AEStronglyMeasurable (twistedConv p₁ μ φ₁ φ₂) μ :=
    (measurable_twistedConv p₁ hφ₁ hφ₂).aestronglyMeasurable
  set f₁ : G → ℝ≥0∞ := fun g ↦ ‖φ₁ g‖ₑ; set f₂ : G → ℝ≥0∞ := fun g ↦ ‖φ₂ g‖ₑ
  have hf₁ : Measurable f₁ := hφ₁.eNorm; have hf₂ : Measurable f₂ := hφ₂.eNorm
  set α : ℝ := (holderConj p₁)⁻¹.toReal
  by_cases hp_top : p = ∞
  · have _ : p₁.HolderConjugate p₂ :=
      ENNReal.holderConjugate_iff.mpr ((youngTargetExp_eq_top_iff h).mp hp_top)
    have hα_p₂ : (holderConj p₁)⁻¹ = p₂⁻¹ := by
      have hp' : p⁻¹ + (holderConj p₁)⁻¹ = p₂⁻¹ := inv_youngTargetExp_add_inv_holderConj_left h
      rwa [hp_top, ENNReal.inv_top, zero_add] at hp'
    rw [hp_top, eLpNorm_exponent_top hconv_sm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun g' ↦ ?_)
    rw [twistedConv_apply]
    refine (TauCeti.enorm_integral_mul_le (p := p₁) (q := p₂)).trans (mul_le_mul_right ?_ _)
    rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
    · rw [show (fun g ↦ φ₂ (g⁻¹ * g') * ((modularFun G (g⁻¹ * g') ^ α : ℝ) : ℂ)) =
          φ₂ ∘ fun g ↦ g⁻¹ * g' by ext g; dsimp [α]; rw [hα_p₂]; simp,
        eLpNorm_exponent_top (hφ₂.comp (measurable_inv.mul_const g')).aestronglyMeasurable,
        eLpNorm_exponent_top hφ₂.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound ((Measure.quasiMeasurePreserving_inv_mul_of_regular
        μ g').ae (eNorm_ae_le_eLpNormEssSup φ₂ μ))
    · have hr₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos h.ne_zero_right hp₂_top
      have hm₂' : Measurable (fun g ↦ φ₂ (g⁻¹ * g') * ((modularFun G (g⁻¹ * g') ^ α : ℝ) : ℂ)) :=
        (hφ₂.comp (measurable_inv.mul_const g')).mul (Complex.measurable_ofReal.comp
          ((measurable_modularFun.comp (measurable_inv.mul_const g')).pow_const α))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top
          hm₂'.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top hφ₂.aestronglyMeasurable]
      refine le_of_eq (congrArg (· ^ (1 / p₂.toReal)) ?_)
      simp_rw [eNorm_mul, enorm_ofReal_nonneg (Real.rpow_nonneg (modularFun_nonneg _) _)]
      exact lintegral_shift_modular_rpow μ f₂ g' hr₂_pos
        (by dsimp [α]; rw [hα_p₂, ENNReal.toReal_inv, inv_mul_cancel₀ hr₂_pos.ne'])
  set K : G → ℝ≥0∞ := fun g' ↦
    ∫⁻ g, f₁ g * (f₂ (g⁻¹ * g') * ENNReal.ofReal (modularFun G (g⁻¹ * g') ^ α)) ∂μ
  have hsum_ne : p₁⁻¹ + p₂⁻¹ ≠ 1 := mt (youngTargetExp_eq_top_iff h).mpr hp_top
  have hp₁_lt : p₁ < ∞ := lt_top_iff_ne_top.mpr fun ht ↦ hsum_ne
    (le_antisymm (by simpa [ht] using ENNReal.inv_le_one.mpr h.2.1) h.2.2)
  have hp₂_lt : p₂ < ∞ := lt_top_iff_ne_top.mpr fun ht ↦ hsum_ne
    (le_antisymm (by simpa [ht] using ENNReal.inv_le_one.mpr h.1) h.2.2)
  set r₁ := p₁.toReal; set r₂ := p₂.toReal; set r := p.toReal
  have hr₁_ge : 1 ≤ r₁ := by simpa using ENNReal.toReal_mono hp₁_lt.ne h.1
  have hr₂_ge : 1 ≤ r₂ := by simpa using ENNReal.toReal_mono hp₂_lt.ne h.2.1
  have hr_ge : 1 ≤ r := by simpa using ENNReal.toReal_mono hp_top hp_one
  have hr₁_pos := zero_lt_one.trans_le hr₁_ge; have hr₂_pos := zero_lt_one.trans_le hr₂_ge
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  set w₀ : ℝ := r⁻¹; set w₁ : ℝ := 1 - r₂⁻¹; set w₂ : ℝ := α
  have hw₀ : 0 ≤ w₀ := by positivity
  have hw₁ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr₂_ge); have hw₂ : 0 ≤ w₂ := by positivity
  have hw₂_eq : w₂ = 1 - r₁⁻¹ := (inv_holderConj_toReal h.1).trans (by simp [r₁])
  have hw₀_eq : w₀ = r₁⁻¹ + r₂⁻¹ - 1 := by simpa [w₀, r, r₁, r₂] using inv_youngTargetExp_toReal h
  set I₁ : ℝ≥0∞ := ∫⁻ g, f₁ g ^ r₁ ∂μ; set I₂ : ℝ≥0∞ := ∫⁻ g, f₂ g ^ r₂ ∂μ
  have hKr_le : ∀ g' : G, K g' ^ r ≤
      (I₁ ^ (w₁ * r) * I₂ ^ (w₂ * r)) * ∫⁻ g, f₁ g ^ r₁ * f₂ (g⁻¹ * g') ^ r₂ ∂μ := fun g' ↦ by
    set F₀ : G → ℝ≥0∞ := fun g ↦ f₁ g ^ r₁ * f₂ (g⁻¹ * g') ^ r₂
    set F₂ : G → ℝ≥0∞ := fun g ↦ f₂ (g⁻¹ * g') ^ r₂ * ENNReal.ofReal (modularFun G (g⁻¹ * g'))
    have hm_sh := hf₂.comp (measurable_inv.mul_const g')
    have hhold := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ
      (f := ![F₀, fun g ↦ f₁ g ^ r₁, F₂]) (p := ![w₀, w₁, w₂])
      (fun i _ ↦ by
        fin_cases i
        · exact ((hf₁.pow_const r₁).mul (hm_sh.pow_const r₂)).aemeasurable
        · exact (hf₁.pow_const r₁).aemeasurable
        · exact ((hm_sh.pow_const r₂).mul (ENNReal.measurable_ofReal.comp
            (measurable_modularFun.comp (measurable_inv.mul_const g')))).aemeasurable)
      (by simp [Fin.sum_univ_three]; linarith)
      (fun i _ ↦ by fin_cases i <;> [exact hw₀; exact hw₁; exact hw₂])
    simp only [Fin.prod_univ_three, Matrix.cons_val] at hhold
    have hF₂_int : ∫⁻ g, F₂ g ∂μ = I₂ := by
      simpa only [ENNReal.rpow_one, Real.rpow_one] using
        lintegral_shift_modular_rpow μ (fun u ↦ f₂ u ^ r₂) g' (a := 1) zero_lt_one (mul_one 1)
    have hK_le : K g' ≤ (∫⁻ g, F₀ g ∂μ) ^ w₀ * I₁ ^ w₁ * I₂ ^ w₂ := by
      rw [← hF₂_int]; refine (lintegral_mono fun g ↦ le_of_eq ?_).trans hhold
      dsimp only [F₀, F₂]; set u₁ := f₁ g; set u₂ := f₂ (g⁻¹ * g')
      have hd : 0 < modularFun G (g⁻¹ * g') := modularFun_pos _
      rw [ENNReal.mul_rpow_of_nonneg _ _ hw₀, ENNReal.mul_rpow_of_nonneg _ _ hw₂,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos hd, show (u₁ ^ (r₁ * w₀) * u₂ ^ (r₂ * w₀)) * u₁ ^ (r₁ * w₁) *
          (u₂ ^ (r₂ * w₂) * ENNReal.ofReal (modularFun G (g⁻¹ * g') ^ w₂)) =
          (u₁ ^ (r₁ * w₀) * u₁ ^ (r₁ * w₁)) * (u₂ ^ (r₂ * w₀) * u₂ ^ (r₂ * w₂)) *
            ENNReal.ofReal (modularFun G (g⁻¹ * g') ^ w₂) by ring,
        ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr₁_pos.le hw₀) (mul_nonneg hr₁_pos.le hw₁),
        ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr₂_pos.le hw₀) (mul_nonneg hr₂_pos.le hw₂),
        show r₁ * w₀ + r₁ * w₁ = 1 by
          rw [← mul_add, show w₀ + w₁ = r₁⁻¹ by linarith, mul_inv_cancel₀ hr₁_pos.ne'],
        show r₂ * w₀ + r₂ * w₂ = 1 by
          rw [← mul_add, show w₀ + w₂ = r₂⁻¹ by linarith, mul_inv_cancel₀ hr₂_pos.ne'],
        ENNReal.rpow_one, ENNReal.rpow_one, mul_assoc]
    refine (ENNReal.rpow_le_rpow hK_le hr_pos.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show w₀ * r = 1 from inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one]; ring
  have hprod_m : Measurable (fun z : G × G ↦ f₁ z.1 ^ r₁ * f₂ (z.1⁻¹ * z.2) ^ r₂) :=
    ((hf₁.pow_const r₁).comp measurable_fst).mul
      ((hf₂.pow_const r₂).comp (measurable_fst.inv.mul measurable_snd))
  have htonelli : ∫⁻ g', ∫⁻ g, f₁ g ^ r₁ * f₂ (g⁻¹ * g') ^ r₂ ∂μ ∂μ = I₁ * I₂ := by
    rw [lintegral_lintegral_swap (((hf₁.pow_const r₁).comp measurable_snd).mul
      ((hf₂.pow_const r₂).comp (measurable_snd.inv.mul measurable_fst))).aemeasurable]
    simp_rw [show ∀ g, ∫⁻ g', f₁ g ^ r₁ * f₂ (g⁻¹ * g') ^ r₂ ∂μ = f₁ g ^ r₁ * I₂ from fun g ↦ by
      rw [lintegral_const_mul _ (f := fun g' ↦ f₂ (g⁻¹ * g') ^ r₂)
        ((hf₂.comp (measurable_const_mul g⁻¹)).pow_const _),
        lintegral_mul_left_eq_self (fun u ↦ f₂ u ^ r₂) g⁻¹]]
    exact lintegral_mul_const I₂ (hf₁.pow_const r₁)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hconv_sm]
  refine (ENNReal.rpow_le_rpow ((lintegral_mono fun g' ↦
    (ENNReal.rpow_le_rpow (enorm_twistedConv_le μ p₁ φ₁ φ₂ g') hr_pos.le).trans
      (hKr_le g')).trans_eq ((lintegral_const_mul _ hprod_m.lintegral_prod_left').trans
        (congrArg _ htonelli))) (by positivity)).trans_eq ?_
  rw [show (I₁ ^ (w₁ * r) * I₂ ^ (w₂ * r)) * (I₁ * I₂) =
        (I₁ ^ (w₁ * r) * I₁ ^ (1 : ℝ)) * (I₂ ^ (w₂ * r) * I₂ ^ (1 : ℝ)) by
          simp only [ENNReal.rpow_one]; ring,
    ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hw₁ hr_pos.le) zero_le_one,
    ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hw₂ hr_pos.le) zero_le_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (w₁ * r + 1) * (1 / r) = 1 / r₁ by
      rw [show (w₁ * r + 1) * (1 / r) = w₁ + w₀ by dsimp [w₀]; field_simp, one_div]; linarith,
    show (w₂ * r + 1) * (1 / r) = 1 / r₂ by
      rw [show (w₂ * r + 1) * (1 / r) = w₂ + w₀ by dsimp [w₀]; field_simp, one_div]; linarith,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_left hp₁_lt.ne hφ₁.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_lt.ne hφ₂.aestronglyMeasurable]
private lemma youngRatioSet_le_one (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) : ∀ r ∈ youngRatioSet p₁ p₂ μ, r ≤ 1 := by
  rintro r ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩
  have hle := eLpNorm_twistedConv_le_mul μ h hm₁ hm₂; rw [hn₁, hn₂, mul_one] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
theorem bddAbove_youngRatioSet (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) : BddAbove (youngRatioSet p₁ p₂ μ) :=
  ⟨1, youngRatioSet_le_one μ h⟩
theorem bddAbove_youngNonnegRatioSet (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) : BddAbove (youngNonnegRatioSet p₁ p₂ μ) :=
  (bddAbove_youngRatioSet μ h).mono youngNonnegRatioSet_subset
theorem youngConst_nonneg (p₁ p₂ : ℝ≥0∞) (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] :
    0 ≤ youngConst p₁ p₂ H := by
  rw [youngConst_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, _, _, _, _, rfl⟩; positivity
theorem youngConst_le_one [T2Space G] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G ≤ 1 := youngConst_def p₁ p₂ G ▸
  csSup_le (youngRatioSet_nonempty _ h.1 h.2.1) (youngRatioSet_le_one _ h)
private lemma eLpNorm_inv_toReal_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} {φ : α → ℂ} (h0 : eLpNorm φ q μ ≠ 0) (ht : eLpNorm φ q μ ≠ ∞) :
    eLpNorm ((((eLpNorm φ q μ).toReal⁻¹ : ℝ) : ℂ) • φ) q μ = 1 := by
  have ha : 0 < (eLpNorm φ q μ).toReal := ENNReal.toReal_pos h0 ht
  rw [eLpNorm_const_smul, enorm_ofReal_nonneg (inv_nonneg.mpr ha.le),
    ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_toReal ht, ENNReal.inv_mul_cancel h0 ht]
/-- Strict positivity $0 < Y(p_1, p_2; G)$ on any second-countable locally compact Borel group. -/
theorem youngConst_pos {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    0 < youngConst p₁ p₂ G := by
  let μ : Measure G := Measure.haar
  obtain ⟨f, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : G)
  have hf1_pos : 0 < f 1 := lt_of_le_of_ne (hf_nn 1) (Ne.symm hf_one)
  have hU_pos := (isOpen_lt continuous_const f.continuous).measure_pos μ ⟨1, hf1_pos⟩
  let fC : G → ℂ := fun g ↦ (f g : ℂ)
  have hfC_m : Measurable fC := (Complex.continuous_ofReal.comp f.continuous).measurable
  have hlp : ∀ {q : ℝ≥0∞}, 1 ≤ q → 0 < eLpNorm fC q μ ∧ eLpNorm fC q μ < ∞ := fun hq ↦ by
    rw [eLpNorm_ofReal_comp f.continuous.measurable]
    exact ⟨pos_iff_ne_zero.mpr fun hz ↦ hU_pos.ne' (measure_mono_null (fun _ (hx : 0 < f _) ↦
        hx.ne') ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').mp hz)),
      (f.continuous.memLp_of_hasCompactSupport hf_comp).eLpNorm_lt_top⟩
  obtain ⟨h1_pos, h1_lt⟩ := hlp h.1; obtain ⟨h2_pos, h2_lt⟩ := hlp h.2.1
  set c₁ : ℝ := (eLpNorm fC p₁ μ).toReal⁻¹; set c₂ : ℝ := (eLpNorm fC p₂ μ).toReal⁻¹
  have hc₁ := inv_pos.mpr (ENNReal.toReal_pos h1_pos.ne' h1_lt.ne)
  have hc₂ := inv_pos.mpr (ENNReal.toReal_pos h2_pos.ne' h2_lt.ne)
  let φ₁ : G → ℂ := (c₁ : ℂ) • fC; let φ₂ : G → ℂ := (c₂ : ℂ) • fC
  have hm₁ : Measurable φ₁ := hfC_m.const_smul _; have hm₂ : Measurable φ₂ := hfC_m.const_smul _
  have hn₁ : eLpNorm φ₁ p₁ μ = 1 := eLpNorm_inv_toReal_smul h1_pos.ne' h1_lt.ne
  have hn₂ : eLpNorm φ₂ p₂ μ = 1 := eLpNorm_inv_toReal_smul h2_pos.ne' h2_lt.ne
  have hconv_ne : ∀ g', 0 < f g' → twistedConv p₁ μ φ₁ φ₂ g' ≠ 0 := fun g' hg' ↦ by
    set hR : G → ℝ := fun g ↦
      c₁ * f g * (c₂ * f (g⁻¹ * g') * modularFun G (g⁻¹ * g') ^ (holderConj p₁)⁻¹.toReal)
    have hfun : (fun g ↦ φ₁ g * (φ₂ (g⁻¹ * g') *
        ((modularFun G (g⁻¹ * g') ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))) =
        fun g ↦ (hR g : ℂ) := by ext g; dsimp [φ₁, φ₂, fC, hR]; push_cast; ring
    rw [twistedConv_apply, show ∫ g, _ ∂μ = ((∫ g, hR g ∂μ : ℝ) : ℂ) from
      (integral_congr_ae (Filter.Eventually.of_forall (congrFun hfun))).trans
        (Complex.ofRealLI.integral_comp_comm hR), Ne, Complex.ofReal_eq_zero]
    have hhR_c : Continuous hR := (continuous_const.mul f.continuous).mul
      ((continuous_const.mul (f.continuous.comp (continuous_inv.mul continuous_const))).mul
        ((continuous_modularFun.comp (continuous_inv.mul continuous_const)).rpow_const
          fun _ ↦ Or.inl (modularFun_ne_zero _)))
    exact (hhR_c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
      ((hf_comp.mul_left).mul_right) (fun g ↦ mul_nonneg (mul_nonneg hc₁.le (hf_nn g))
        (mul_nonneg (mul_nonneg hc₂.le (hf_nn _)) (Real.rpow_nonneg (modularFun_nonneg _) _)))
      (by dsimp [hR]; simp only [inv_one, one_mul]; exact (mul_pos (mul_pos hc₁ hf1_pos)
            (mul_pos (mul_pos hc₂ hg') (Real.rpow_pos_of_pos (modularFun_pos _) _))).ne')).ne'
  have hlp_ne0 : eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ ≠ 0 := fun hz ↦
    hU_pos.ne' (measure_mono_null (fun g' (hg' : 0 < f g') ↦ hconv_ne g' hg')
      ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne').mp hz))
  have hlp_lt : eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ < ∞ :=
    (eLpNorm_twistedConv_le_mul μ h hm₁ hm₂).trans_lt (by rw [hn₁, hn₂, mul_one]; simp)
  exact youngConst_def p₁ p₂ G ▸ (ENNReal.toReal_pos hlp_ne0 hlp_lt.ne).trans_le
    (le_csSup (bddAbove_youngRatioSet μ h) ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩)
/-- Sharp Young convolution inequality with optimal constant `youngConst p₁ p₂ G`. -/
theorem eLpNorm_twistedConv_le_youngConst [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    {φ₁ φ₂ : G → ℂ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ ≤
      ENNReal.ofReal (youngConst p₁ p₂ G) * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  by_cases h0₁ : eLpNorm φ₁ p₁ μ = 0
  · have hae₁ := (eLpNorm_eq_zero_iff h.ne_zero_left).mp h0₁
    rw [show twistedConv p₁ μ φ₁ φ₂ = 0 by
      ext g'; exact integral_eq_zero_of_ae (hae₁.mono fun _ hg ↦ by simp [hg])]; simp
  by_cases h0₂ : eLpNorm φ₂ p₂ μ = 0
  · have hae₂ := (eLpNorm_eq_zero_iff h.ne_zero_right).mp h0₂
    rw [show twistedConv p₁ μ φ₁ φ₂ = 0 by
      ext g'; exact integral_eq_zero_of_ae
        (((Measure.quasiMeasurePreserving_inv_mul_of_regular μ g').ae_eq_comp hae₂).mono
          fun _ (hg : φ₂ _ = 0) ↦ by simp [hg])]; simp
  have hY_pos := ENNReal.ofReal_pos.mpr (youngConst_pos (G := G) h)
  by_cases ht₁ : eLpNorm φ₁ p₁ μ = ∞
  · rw [ht₁, ENNReal.mul_top hY_pos.ne', ENNReal.top_mul h0₂]; exact le_top
  by_cases ht₂ : eLpNorm φ₂ p₂ μ = ∞
  · rw [ht₂, mul_assoc, ENNReal.mul_top h0₁, ENNReal.mul_top hY_pos.ne']; exact le_top
  set a₁ : ℝ := (eLpNorm φ₁ p₁ μ).toReal; set a₂ : ℝ := (eLpNorm φ₂ p₂ μ).toReal
  have ha₁ : 0 < a₁ := ENNReal.toReal_pos h0₁ ht₁; have ha₂ : 0 < a₂ := ENNReal.toReal_pos h0₂ ht₂
  let ψ₁ : G → ℂ := ((a₁⁻¹ : ℝ) : ℂ) • φ₁; let ψ₂ : G → ℂ := ((a₂⁻¹ : ℝ) : ℂ) • φ₂
  have hm₁ : Measurable ψ₁ := hφ₁.const_smul _; have hm₂ : Measurable ψ₂ := hφ₂.const_smul _
  have hn₁ : eLpNorm ψ₁ p₁ μ = 1 := eLpNorm_inv_toReal_smul h0₁ ht₁
  have hn₂ : eLpNorm ψ₂ p₂ μ = 1 := eLpNorm_inv_toReal_smul h0₂ ht₂
  have hψ_lt : eLpNorm (twistedConv p₁ μ ψ₁ ψ₂) (youngTargetExp p₁ p₂) μ < ∞ :=
    (eLpNorm_twistedConv_le_mul μ h hm₁ hm₂).trans_lt (by rw [hn₁, hn₂, mul_one]; simp)
  have hψ_le : eLpNorm (twistedConv p₁ μ ψ₁ ψ₂) (youngTargetExp p₁ p₂) μ ≤
      ENNReal.ofReal (youngConst p₁ p₂ G) := ENNReal.ofReal_toReal hψ_lt.ne ▸
    ENNReal.ofReal_le_ofReal (youngConst_eq_sSup_of_isHaarMeasure μ h ▸
      le_csSup (bddAbove_youngRatioSet μ h) ⟨ψ₁, ψ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩)
  have hscale : twistedConv p₁ μ φ₁ φ₂ = ((a₁ * a₂ : ℝ) : ℂ) • twistedConv p₁ μ ψ₁ ψ₂ := by
    have h₁ : (a₁ : ℂ) • ψ₁ = φ₁ := by dsimp [ψ₁]; exact smul_inv_smul₀ ha₁.ne' φ₁
    have h₂ : (a₂ : ℂ) • ψ₂ = φ₂ := by dsimp [ψ₂]; exact smul_inv_smul₀ ha₂.ne' φ₂
    rw [← h₁, ← h₂, twistedConv_smul, Complex.ofReal_mul]
  rw [hscale, eLpNorm_const_smul, enorm_ofReal_nonneg (mul_nonneg ha₁.le ha₂.le),
    ENNReal.ofReal_mul ha₁.le, ENNReal.ofReal_toReal ht₁, ENNReal.ofReal_toReal ht₂]
  exact (mul_le_mul_right hψ_le _).trans_eq (by ring)
/-- Reduction of `youngConst` to nonnegative real measurable functions. -/
theorem youngConst_eq_sSup_nonneg [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G = sSup (youngNonnegRatioSet p₁ p₂ μ) := by
  rw [← youngConst_eq_sSup_of_isHaarMeasure μ h]
  refine le_antisymm (csSup_le (youngRatioSet_nonempty μ h.1 h.2.1) ?_)
    (csSup_le_csSup (bddAbove_youngRatioSet μ h)
      (youngNonnegRatioSet_nonempty μ h.1 h.2.1) youngNonnegRatioSet_subset)
  rintro r ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩
  let ψ₁ : G → ℝ := fun g ↦ ‖φ₁ g‖; let ψ₂ : G → ℝ := fun g ↦ ‖φ₂ g‖
  have hψ₁_m : Measurable ψ₁ := hm₁.norm; have hψ₂_m : Measurable ψ₂ := hm₂.norm
  have hψ₁_n := (eLpNorm_norm φ₁ hm₁.aestronglyMeasurable).trans hn₁
  have hψ₂_n := (eLpNorm_norm φ₂ hm₂.aestronglyMeasurable).trans hn₂
  have hdom : ∀ g', ‖twistedConv p₁ μ φ₁ φ₂ g'‖ₑ ≤
      ‖twistedConv p₁ μ (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ)) g'‖ₑ := fun g' ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    set F : G → ℂ := fun g ↦
      φ₁ g * (φ₂ (g⁻¹ * g') * ((modularFun G (g⁻¹ * g') ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))
    have hfun : (fun g ↦ (ψ₁ g : ℂ) * ((ψ₂ (g⁻¹ * g') : ℂ) *
        ((modularFun G (g⁻¹ * g') ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))) =
        fun g ↦ (‖F g‖ : ℂ) := by
      ext g; simp [F, ψ₁, ψ₂, abs_of_pos (Real.rpow_pos_of_pos (modularFun_pos _) _)]
    rw [twistedConv_apply, twistedConv_apply, show ∫ g, _ ∂μ = ((∫ g, ‖F g‖ ∂μ : ℝ) : ℂ) from
      (integral_congr_ae (Filter.Eventually.of_forall (congrFun hfun))).trans
        (Complex.ofRealLI.integral_comp_comm _),
      Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact norm_integral_le_integral_norm F
  have hle_lp := eLpNorm_mono_eNorm (p := youngTargetExp p₁ p₂) (μ := μ)
    (measurable_twistedConv p₁ hm₁ hm₂).aestronglyMeasurable hdom
  have hlt_top : eLpNorm (twistedConv p₁ μ (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ)))
      (youngTargetExp p₁ p₂) μ < ∞ := by
    refine (eLpNorm_twistedConv_le_mul μ h (φ₁ := fun g ↦ (ψ₁ g : ℂ)) (φ₂ := fun g ↦ (ψ₂ g : ℂ))
      (Complex.measurable_ofReal.comp hψ₁_m) (Complex.measurable_ofReal.comp hψ₂_m)).trans_lt ?_
    rw [eLpNorm_ofReal_comp hψ₁_m, eLpNorm_ofReal_comp hψ₂_m, hψ₁_n, hψ₂_n, mul_one]; simp
  exact (ENNReal.toReal_mono hlt_top.ne hle_lp).trans (le_csSup (bddAbove_youngNonnegRatioSet μ h)
    ⟨ψ₁, ψ₂, hψ₁_m, hψ₂_m, fun _ ↦ norm_nonneg _, fun _ ↦ norm_nonneg _, hψ₁_n, hψ₂_n, rfl⟩)
/-- Upper-bound criterion for `youngConst` in terms of nonnegative real measurable functions. -/
theorem youngConst_le_iff_nonneg [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) {C : ℝ} (hC : 0 ≤ C) :
    youngConst p₁ p₂ G ≤ C ↔
      ∀ φ₁ φ₂ : G → ℝ, Measurable φ₁ → Measurable φ₂ → (∀ g, 0 ≤ φ₁ g) → (∀ g, 0 ≤ φ₂ g) →
        eLpNorm (twistedConv p₁ μ (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)))
          (youngTargetExp p₁ p₂) μ ≤ ENNReal.ofReal C * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  refine ⟨fun hle φ₁ φ₂ hm₁ hm₂ _ _ ↦ ?_, fun hub ↦ ?_⟩
  · refine (eLpNorm_twistedConv_le_youngConst μ h (φ₁ := fun g ↦ ↑(φ₁ g)) (φ₂ := fun g ↦ ↑(φ₂ g))
      (Complex.measurable_ofReal.comp hm₁) (Complex.measurable_ofReal.comp hm₂)).trans ?_
    rw [eLpNorm_ofReal_comp hm₁, eLpNorm_ofReal_comp hm₂]; gcongr
  · rw [youngConst_eq_sSup_nonneg μ h]
    refine csSup_le (youngNonnegRatioSet_nonempty μ h.1 h.2.1) ?_
    rintro r ⟨φ₁, φ₂, hm₁, hm₂, hnn₁, hnn₂, hn₁, hn₂, rfl⟩
    have hle := hub φ₁ φ₂ hm₁ hm₂ hnn₁ hnn₂; rw [hn₁, hn₂, mul_one, mul_one] at hle
    exact ENNReal.toReal_le_of_le_ofReal hC hle
end ClassicalYoung
end Papers.arxiv_2302_01084
