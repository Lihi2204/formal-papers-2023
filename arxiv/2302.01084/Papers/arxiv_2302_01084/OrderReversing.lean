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

public import Papers.arxiv_2302_01084.SubgroupMeasure

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Order-Reversing Monotonicity of `youngConst` for Closed Subgroups

This module formalizes Fact 4.3, Example 4.4, Theorem 1.2 (`youngConst_le_subgroup`), and
Example 2.1 (`youngConst_bot_eq_one`, `youngConst_le_one_of_bot`,
`youngConst_eq_connectedComponentOfOne_of_isOpen`) from Takashi Satomi, *Inequality on the optimal
constant of Young's convolution inequality for locally compact groups and their closed subgroups*,
all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

/-! ### Fact 4.3: Generalized Multi-Factor Hölder Inequality -/

private lemma ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (∏ j ∈ s, g j) ^ r = ∏ j ∈ s, g j ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma ennreal_prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) (a : ℝ≥0∞)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) : ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ← ENNReal.rpow_add_of_nonneg _ _ (hf i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- **Fact 4.3** (`fact:Holder`): multi-factor generalized Hölder inequality for `lintegral`. -/
theorem generalized_holder_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {k l : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i) {p_mat : Fin k → Fin l → ℝ}
    (hp : ∀ i j, 0 ≤ p_mat i j) {φ : Fin l → α → ℝ≥0∞} (hφ : ∀ j, Measurable (φ j)) :
    (∫⁻ x, ∏ j, φ j x ^ ((∑ i, p_mat i j * c i) / (∑ i, c i)) ∂μ) ^ (∑ i, c i) ≤
      ∏ i, (∫⁻ x, ∏ j, φ j x ^ p_mat i j ∂μ) ^ c i := by
  set c_sum : ℝ := ∑ i, c i
  by_cases hc0 : c_sum = 0
  · have hci : ∀ i ∈ (Finset.univ : Finset (Fin k)), c i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hc i).mp hc0
    simp only [hc0, ENNReal.rpow_zero]
    exact (Finset.prod_eq_one fun i hi ↦ by simp [hci i hi]).ge
  have hc_pos : 0 < c_sum := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hc i) (Ne.symm hc0)
  let w : Fin k → ℝ := fun i ↦ c i / c_sum
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hc i) hc_pos.le
  have hw_sum : ∑ i, w i = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, div_self hc_pos.ne']
  let F : Fin k → α → ℝ≥0∞ := fun i x ↦ ∏ j, φ j x ^ p_mat i j
  have hF_m : ∀ i ∈ (Finset.univ : Finset (Fin k)), AEMeasurable (F i) μ := fun i _ ↦
    (Finset.measurable_prod _ fun j _ ↦ (hφ j).pow_const (p_mat i j)).aemeasurable
  have hhold := ENNReal.lintegral_prod_norm_pow_le Finset.univ hF_m hw_sum (fun i _ ↦ hw_nn i)
  have hlhs_eq : (fun x ↦ ∏ i, F i x ^ w i) =
      fun x ↦ ∏ j, φ j x ^ ((∑ i, p_mat i j * c i) / c_sum) := by
    ext x
    have hrw : ∀ i, F i x ^ w i = ∏ j, φ j x ^ (p_mat i j * w i) := fun i ↦ by
      rw [ennreal_finset_prod_rpow _ _ (hw_nn i)]
      exact Finset.prod_congr rfl fun j _ ↦ (ENNReal.rpow_mul _ _ _).symm
    simp_rw [hrw]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ennreal_prod_rpow_eq_rpow_sum _ _ fun i _ ↦ mul_nonneg (hp i j) (hw_nn i)]
    congr 1; simp only [w, ← mul_div_assoc, ← Finset.sum_div]
  rw [hlhs_eq] at hhold
  refine (ENNReal.rpow_le_rpow hhold hc_pos.le).trans_eq ?_
  rw [ennreal_finset_prod_rpow _ _ hc_pos.le]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.rpow_mul]; congr 1; exact div_mul_cancel₀ _ hc_pos.ne'

/-! ### Example 4.4: Applications of Hölder's Inequality to `cosetRep` -/

private lemma holderConj_lt_top_of_one_lt {q : ℝ≥0∞} (hq : 1 < q) : holderConj q < ∞ := by
  rw [holderConj_def, ENNReal.inv_lt_top, tsub_pos_iff_lt]
  simpa using ENNReal.inv_lt_inv.mpr hq

private lemma holderConj_toReal_pos {q : ℝ≥0∞} (hq : 1 < q) : 0 < (holderConj q).toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_holderConj q)).ne'
    (holderConj_lt_top_of_one_lt hq).ne

private lemma measurable_cosetRep_t_H {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    {φ₂ : G → ℝ} (hφ₂ : Measurable φ₂) (δ : G → ℝ) (p₁ p₂ : ℝ≥0∞) (g g' : G) :
    Measurable (fun h : H ↦ ENNReal.ofReal (cosetRep_t φ₂ δ p₁ p₂ (((h⁻¹ : H) : G) * g) g')) := by
  simp_rw [cosetRep_t_apply]
  have harg : Measurable (fun h : H ↦ (((h⁻¹ : H) : G) * g)⁻¹ * g') :=
    ((measurable_subtype_coe.comp measurable_inv).mul_const g).inv.mul_const g'
  exact ENNReal.measurable_ofReal.comp
    ((((hφ₂.comp harg).pow_const _).mul_const _).pow_const _)

private lemma measurable_cosetRep_u_H {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} {φ₂ : G → ℝ} (hφ₂ : Measurable φ₂) {δ : G → ℝ} (hδ_c : Continuous δ)
    (p₁ p₂ : ℝ≥0∞) (g g' : G) :
    Measurable (fun h : H ↦ ENNReal.ofReal (cosetRep_u φ₂ δ p₁ p₂ g h g')) := by
  simp_rw [cosetRep_u_apply]
  have harg : Measurable (fun h : H ↦ g⁻¹ * (h : G) * g') :=
    ((measurable_const_mul g⁻¹).comp measurable_subtype_coe).mul_const g'
  exact ENNReal.measurable_ofReal.comp (((((((hφ₂.comp harg).pow_const _).mul
    (measurable_modularFun.comp harg)).mul_const _).div
      (hδ_c.measurable.comp measurable_subtype_coe))).pow_const _)

/-- **Example 4.4(1)** (`item:Holder-apply-H`): $H$-fiber Hölder inequality for $t$ and $u$. -/
theorem cosetRep_holder_H {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [LocallyCompactSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] (δ : G → ℝ) (hδ : IsModularExtension H μH δ)
    {φ₂ : G → ℝ} (hφ₂ : Measurable φ₂) (hφ₂_nn : ∀ g, 0 ≤ φ₂ g)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (hp₁ : 1 < p₁) (hp₂_top : p₂ < ∞) (hp_top : youngTargetExp p₁ p₂ < ∞) (g g' : G) :
    (∫⁻ h : H, ENNReal.ofReal (cosetRep_t φ₂ δ p₁ p₂ (((h⁻¹ : H) : G) * g) g' *
        cosetRep_u φ₂ δ p₁ p₂ g h g') ^ p₂.toReal ∂μH) ^ p₂.toReal⁻¹ ≤
      cosetRep_T H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') ^
          (youngTargetExp p₁ p₂).toReal⁻¹ *
        cosetRep_U H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') ^
          (holderConj p₁).toReal⁻¹ := by
  set p := youngTargetExp p₁ p₂
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne' hp_top.ne
  have hp₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos h.ne_zero_right hp₂_top.ne
  have hq₁_pos : 0 < (holderConj p₁).toReal := holderConj_toReal_pos hp₁
  have hsum : p.toReal⁻¹ + (holderConj p₁).toReal⁻¹ = p₂.toReal⁻¹ := by
    simpa only [ENNReal.toReal_inv] using inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left h
  let c : Fin 2 → ℝ := ![p.toReal⁻¹, (holderConj p₁).toReal⁻¹]
  let p_mat : Fin 2 → Fin 2 → ℝ := ![![p.toReal, 0], ![0, (holderConj p₁).toReal]]
  let φ : Fin 2 → H → ℝ≥0∞ := ![
    fun w ↦ ENNReal.ofReal (cosetRep_t φ₂ δ p₁ p₂ (((w⁻¹ : H) : G) * g) g'),
    fun w ↦ ENNReal.ofReal (cosetRep_u φ₂ δ p₁ p₂ g w g')]
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by
    fin_cases i
    · exact inv_nonneg.mpr hp_pos.le
    · exact inv_nonneg.mpr hq₁_pos.le
  have hp_mat : ∀ i j, 0 ≤ p_mat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [p_mat, hp_pos.le, hq₁_pos.le]
  have hφ : ∀ j, Measurable (φ j) := fun j ↦ by
    fin_cases j
    · exact measurable_cosetRep_t_H hφ₂ δ p₁ p₂ g g'
    · exact measurable_cosetRep_u_H hφ₂ hδ.continuous p₁ p₂ g g'
  have hhold := generalized_holder_lintegral μH hc hp_mat hφ
  have hcsum : ∑ i, c i = p₂.toReal⁻¹ := by simpa [c, Fin.sum_univ_two] using hsum
  have havg0 : (∑ i, p_mat i 0 * c i) / (∑ i, c i) = p₂.toReal := by
    rw [hcsum, Fin.sum_univ_two]; simp [p_mat, c, mul_inv_cancel₀ hp_pos.ne']
  have havg1 : (∑ i, p_mat i 1 * c i) / (∑ i, c i) = p₂.toReal := by
    rw [hcsum, Fin.sum_univ_two]; simp [p_mat, c, mul_inv_cancel₀ hq₁_pos.ne']
  have hlhs_eq : (∫⁻ w, ∏ j, φ j w ^ ((∑ i, p_mat i j * c i) / (∑ i, c i)) ∂μH) ^ (∑ i, c i) =
      (∫⁻ w : H, ENNReal.ofReal (cosetRep_t φ₂ δ p₁ p₂ (((w⁻¹ : H) : G) * g) g' *
        cosetRep_u φ₂ δ p₁ p₂ g w g') ^ p₂.toReal ∂μH) ^ p₂.toReal⁻¹ := by
    have hint : ∀ w : H, ∏ j, φ j w ^ ((∑ i, p_mat i j * c i) / (∑ i, c i)) =
        ENNReal.ofReal (cosetRep_t φ₂ δ p₁ p₂ (((w⁻¹ : H) : G) * g) g' *
          cosetRep_u φ₂ δ p₁ p₂ g w g') ^ p₂.toReal := fun w ↦ by
      rw [Fin.prod_univ_two, havg0, havg1, ← ENNReal.mul_rpow_of_nonneg _ _ hp₂_pos.le]
      congr 1; dsimp only [φ]
      have ht_nn : 0 ≤ cosetRep_t φ₂ δ p₁ p₂ (((w⁻¹ : H) : G) * g) g' := by
        rw [cosetRep_t_apply]
        exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hφ₂_nn _) _) (hδ.nonneg g')) _
      exact (ENNReal.ofReal_mul ht_nn).symm
    simp_rw [hint, hcsum]
  have hrhs0 : (∫⁻ w, ∏ j, φ j w ^ p_mat 0 j ∂μH) =
      cosetRep_T H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') := by
    rw [cosetRep_T_mk_eq_lintegral_t H μH δ hδ hφ₂_nn hp_pos]
    congr with w; simp [Fin.prod_univ_two, p_mat, φ, p]
  have hrhs1 : (∫⁻ w, ∏ j, φ j w ^ p_mat 1 j ∂μH) =
      cosetRep_U H μH δ hδ φ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') := by
    rw [cosetRep_U_mk_eq_lintegral_u H μH δ hδ hφ₂_nn hq₁_pos]
    congr with w; simp [Fin.prod_univ_two, p_mat, φ]
  rw [hlhs_eq] at hhold; rw [Fin.prod_univ_two, hrhs0, hrhs1] at hhold; exact hhold

/-- **Example 4.4(2)** (`item:Holder-apply-X`, `eq:Holder-apply-X-claim`):
$X$-integral Hölder inequality for $S$, $T$, and $U$. -/
theorem cosetRep_holder_X {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    [LocallyCompactSpace H] (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] (δ : G → ℝ) (hδ : IsModularExtension H μH δ)
    {ν : Measure (RightCoset H)} (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {φ₁ φ₂ : G → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hφ₁_nn : ∀ g, 0 ≤ φ₁ g) (hφ₂_nn : ∀ g, 0 ≤ φ₂ g)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp_top : youngTargetExp p₁ p₂ < ∞) (x' : RightCoset H) :
    (∫⁻ x : RightCoset H,
      cosetRep_S H μH δ hδ φ₁ p₁ x ^ p₁.toReal⁻¹ *
        cosetRep_T H μH δ hδ φ₂ p₂ x x' ^ (youngTargetExp p₁ p₂).toReal⁻¹ *
        cosetRep_U H μH δ hδ φ₂ p₂ x x' ^ (holderConj p₁).toReal⁻¹ ∂ν) ^
        (youngTargetExp p₁ p₂).toReal ≤
      (eLpNorm φ₁ p₁ μG ^ (p₁.toReal / (holderConj p₂).toReal) *
        eLpNorm φ₂ p₂ μG ^ (p₂.toReal / (holderConj p₁).toReal)) ^
          (youngTargetExp p₁ p₂).toReal *
        ∫⁻ x : RightCoset H,
          cosetRep_S H μH δ hδ φ₁ p₁ x * cosetRep_T H μH δ hδ φ₂ p₂ x x' ∂ν := by
  set p := youngTargetExp p₁ p₂
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_youngTargetExp h)).ne' hp_top.ne
  have hq₁_pos : 0 < (holderConj p₁).toReal := holderConj_toReal_pos hp₁
  have hq₂_pos : 0 < (holderConj p₂).toReal := holderConj_toReal_pos hp₂
  have _ : BorelSpace (RightCoset H) := borelSpace_rightCoset hH
  have hS_m : Measurable (cosetRep_S H μH δ hδ φ₁ p₁) := measurable_cosetRep_S H μH δ hδ hφ₁ p₁
  have hT_m : Measurable (fun x ↦ cosetRep_T H μH δ hδ φ₂ p₂ x x') :=
    (measurable_cosetRep_T H μH δ hδ hH hφ₂ p₂).comp (measurable_id.prodMk measurable_const)
  have hU_m : Measurable (fun x ↦ cosetRep_U H μH δ hδ φ₂ p₂ x x') :=
    (measurable_cosetRep_U H μH δ hδ hH hφ₂ p₂).comp (measurable_id.prodMk measurable_const)
  let c : Fin 3 → ℝ :=
    ![p.toReal / (holderConj p₂).toReal, p.toReal / (holderConj p₁).toReal, 1]
  let p_mat : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1], ![1, 1, 0]]
  let φ : Fin 3 → RightCoset H → ℝ≥0∞ := ![
    cosetRep_S H μH δ hδ φ₁ p₁,
    fun x ↦ cosetRep_T H μH δ hδ φ₂ p₂ x x',
    fun x ↦ cosetRep_U H μH δ hδ φ₂ p₂ x x']
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by
    fin_cases i
    · exact div_nonneg hp_pos.le hq₂_pos.le
    · exact div_nonneg hp_pos.le hq₁_pos.le
    · exact zero_le_one
  have hp_mat : ∀ i j, 0 ≤ p_mat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [p_mat]
  have hφ : ∀ j, Measurable (φ j) := fun j ↦ by
    fin_cases j; exacts [hS_m, hT_m, hU_m]
  have hhold := generalized_holder_lintegral ν hc hp_mat hφ
  have hrel₁ : (holderConj p₁).toReal⁻¹ = 1 - p₁⁻¹.toReal := by
    rw [← ENNReal.toReal_inv]; exact inv_holderConj_toReal h.one_le_left
  have hrel₂ : (holderConj p₂).toReal⁻¹ = 1 - p₂⁻¹.toReal := by
    rw [← ENNReal.toReal_inv]; exact inv_holderConj_toReal h.one_le_right
  have hrelp : p.toReal⁻¹ = p₁⁻¹.toReal + p₂⁻¹.toReal - 1 := by
    rw [← ENNReal.toReal_inv]; exact inv_youngTargetExp_toReal h
  have hsum_inv : (holderConj p₂).toReal⁻¹ + (holderConj p₁).toReal⁻¹ = 1 - p.toReal⁻¹ := by
    rw [hrel₁, hrel₂, hrelp]; ring
  have hc0 : c 0 = p.toReal / (holderConj p₂).toReal := rfl
  have hc1 : c 1 = p.toReal / (holderConj p₁).toReal := rfl
  have hc2 : c 2 = 1 := rfl
  have hcsum : ∑ i, c i = p.toReal := by
    rw [Fin.sum_univ_three, hc0, hc1, hc2]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hsum_inv, mul_sub, mul_one,
      mul_inv_cancel₀ hp_pos.ne', sub_add_cancel]
  have havg0 : (∑ i, p_mat i 0 * c i) / (∑ i, c i) = p₁.toReal⁻¹ := by
    rw [hcsum, Fin.sum_univ_three]
    change (1 * c 0 + 0 * c 1 + 1 * c 2) / p.toReal = p₁.toReal⁻¹
    rw [hc0, hc2, one_mul, zero_mul, add_zero, one_mul, add_div,
      div_div_cancel_left₀ hp_pos.ne', one_div]
    have hr := inv_youngTargetExp_toReal_add_inv_holderConj_toReal_right h
    simp only [ENNReal.toReal_inv] at hr
    exact (add_comm _ _).trans hr
  have havg1 : (∑ i, p_mat i 1 * c i) / (∑ i, c i) = p.toReal⁻¹ := by
    rw [hcsum, Fin.sum_univ_three]
    change (0 * c 0 + 0 * c 1 + 1 * c 2) / p.toReal = p.toReal⁻¹
    rw [hc2, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_div]
  have havg2 : (∑ i, p_mat i 2 * c i) / (∑ i, c i) = (holderConj p₁).toReal⁻¹ := by
    rw [hcsum, Fin.sum_univ_three]
    change (0 * c 0 + 1 * c 1 + 0 * c 2) / p.toReal = (holderConj p₁).toReal⁻¹
    rw [hc1, zero_mul, zero_mul, zero_add, one_mul, add_zero, div_div_cancel_left₀ hp_pos.ne']
  have hlhs_eq : (∫⁻ x, ∏ j, φ j x ^ ((∑ i, p_mat i j * c i) / (∑ i, c i)) ∂ν) ^ (∑ i, c i) =
      (∫⁻ x : RightCoset H, cosetRep_S H μH δ hδ φ₁ p₁ x ^ p₁.toReal⁻¹ *
        cosetRep_T H μH δ hδ φ₂ p₂ x x' ^ p.toReal⁻¹ *
        cosetRep_U H μH δ hδ φ₂ p₂ x x' ^ (holderConj p₁).toReal⁻¹ ∂ν) ^ p.toReal := by
    have hint : ∀ x, ∏ j, φ j x ^ ((∑ i, p_mat i j * c i) / (∑ i, c i)) =
        cosetRep_S H μH δ hδ φ₁ p₁ x ^ p₁.toReal⁻¹ *
          cosetRep_T H μH δ hδ φ₂ p₂ x x' ^ p.toReal⁻¹ *
          cosetRep_U H μH δ hδ φ₂ p₂ x x' ^ (holderConj p₁).toReal⁻¹ := fun x ↦ by
      rw [Fin.prod_univ_three, havg0, havg1, havg2]; rfl
    simp_rw [hint, hcsum]
  have hrhs0 : (∫⁻ x, ∏ j, φ j x ^ p_mat 0 j ∂ν) ^ c 0 =
      (eLpNorm φ₁ p₁ μG ^ (p₁.toReal / (holderConj p₂).toReal)) ^ p.toReal := by
    have hp0_eq : (fun x ↦ ∏ j, φ j x ^ p_mat 0 j) = cosetRep_S H μH δ hδ φ₁ p₁ := by
      ext x; simp [Fin.prod_univ_three, p_mat, φ]
    rw [hp0_eq, lintegral_cosetRep_S H μG μH δ hδ hν hφ₁ hφ₁_nn h.one_le_left hp₁_top,
      hc0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1; ring
  have hrhs1 : (∫⁻ x, ∏ j, φ j x ^ p_mat 1 j ∂ν) ^ c 1 =
      (eLpNorm φ₂ p₂ μG ^ (p₂.toReal / (holderConj p₁).toReal)) ^ p.toReal := by
    have hp1_eq : (fun x ↦ ∏ j, φ j x ^ p_mat 1 j) =
        fun x ↦ cosetRep_U H μH δ hδ φ₂ p₂ x x' := by
      ext x; simp [Fin.prod_univ_three, p_mat, φ]
    rw [hp1_eq, lintegral_cosetRep_U H μG μH δ hδ hν hφ₂ hφ₂_nn h.one_le_right hp₂_top x',
      hc1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1; ring
  have hrhs2 : (∫⁻ x, ∏ j, φ j x ^ p_mat 2 j ∂ν) ^ c 2 =
      ∫⁻ x : RightCoset H, cosetRep_S H μH δ hδ φ₁ p₁ x * cosetRep_T H μH δ hδ φ₂ p₂ x x' ∂ν := by
    have hp2_eq : (fun x ↦ ∏ j, φ j x ^ p_mat 2 j) =
        fun x ↦ cosetRep_S H μH δ hδ φ₁ p₁ x * cosetRep_T H μH δ hδ φ₂ p₂ x x' := by
      ext x; simp [Fin.prod_univ_three, p_mat, φ]
    rw [hp2_eq, hc2, ENNReal.rpow_one]
  rw [hlhs_eq, Fin.prod_univ_three, hrhs0, hrhs1, hrhs2,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hhold
  exact hhold

/-! ### Theorem 1.2: Order-Reversing Monotonicity for Closed Subgroups -/

private lemma enorm_twistedConv_ofReal_eq_lintegral' {G : Type*} [Group G] [TopologicalSpace G]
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

private lemma youngConst_le_subgroup_of_compact_bdd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    [LocallyCompactSpace H] [SecondCountableTopology H]
    (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    (δ : G → ℝ) (hδ : IsModularExtension H μH δ)
    {ν : Measure (RightCoset H)} (hν : IsRightCosetQuotientMeasure H μG μH δ hδ ν)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp : 1 < youngTargetExp p₁ p₂) (hp_top : youngTargetExp p₁ p₂ < ∞)
    {K : Set G} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M) {ψ₁ ψ₂ : G → ℝ}
    (hψ₁_m : Measurable ψ₁) (hψ₂_m : Measurable ψ₂) (hψ₁_nn : ∀ g, 0 ≤ ψ₁ g)
    (hψ₂_nn : ∀ g, 0 ≤ ψ₂ g) (hψ₁_supp : ∀ g ∉ K, ψ₁ g = 0)
    (hψ₁_le : ∀ g, ψ₁ g ≤ M) (hψ₂_le : ∀ g, ψ₂ g ≤ M) :
    eLpNorm (twistedConv p₁ μG (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ)))
        (youngTargetExp p₁ p₂) μG ≤
      ENNReal.ofReal (youngConst p₁ p₂ H) * eLpNorm ψ₁ p₁ μG * eLpNorm ψ₂ p₂ μG := by
  set p := youngTargetExp p₁ p₂
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  have hp_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top.ne hp.le
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos h.ne_zero_left hp₁_top.ne
  have hp₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos h.ne_zero_right hp₂_top.ne
  have hq₁_pos : 0 < (holderConj p₁).toReal := holderConj_toReal_pos hp₁
  have hq₂_pos : 0 < (holderConj p₂).toReal := holderConj_toReal_pos hp₂
  have _ : BorelSpace (RightCoset H) := borelSpace_rightCoset hH
  have _ : SigmaFinite ν := hν.sigmaFinite
  have hstep1 := eLpNorm_twistedConv_rpow_le_cosetConvOuterFiber H μG μH δ hδ hν hψ₁_m hψ₂_m
    hψ₁_nn hψ₂_nn h hp_top
  have hfiber_bound : ∀ g g' : G,
      (∫⁻ h' : H, cosetConvKernel H μH δ hδ ψ₁ ψ₂ p₁ p₂ (rightCosetMk H g) h' g' ^
          p.toReal ∂μH) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (youngConst p₁ p₂ H) *
          (cosetRep_S H μH δ hδ ψ₁ p₁ (rightCosetMk H g) ^ p₁.toReal⁻¹ *
            cosetRep_T H μH δ hδ ψ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') ^ p.toReal⁻¹ *
            cosetRep_U H μH δ hδ ψ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') ^
              (holderConj p₁).toReal⁻¹) := fun g g' ↦ by
    let f₁ : H → ℝ := fun h₀ ↦ cosetRep_s ψ₁ δ p₁ h₀ g
    let f₂ : H → ℝ := fun w ↦
      cosetRep_t ψ₂ δ p₁ p₂ (((w⁻¹ : H) : G) * g) g' * cosetRep_u ψ₂ δ p₁ p₂ g w g'
    have hf₁_m : Measurable f₁ := by
      dsimp only [f₁]; simp_rw [cosetRep_s_apply]
      exact (hψ₁_m.comp (measurable_subtype_coe.mul_const g)).mul_const _
    have hf₂_m : Measurable f₂ := by
      dsimp only [f₂]; simp_rw [cosetRep_t_apply, cosetRep_u_apply]
      have ht_m : Measurable (fun w : H ↦
          (ψ₂ ((((w⁻¹ : H) : G) * g)⁻¹ * g') ^ p₂.toReal * δ g') ^ p.toReal⁻¹) :=
        (((hψ₂_m.comp (((measurable_subtype_coe.comp measurable_inv).mul_const g).inv.mul_const
          g')).pow_const _).mul_const _).pow_const _
      have hu_m : Measurable (fun w : H ↦
          (ψ₂ (g⁻¹ * (w : G) * g') ^ p₂.toReal * modularFun G (g⁻¹ * (w : G) * g') * δ g /
            δ (w : G)) ^ (holderConj p₁).toReal⁻¹) := by
        have harg : Measurable (fun w : H ↦ g⁻¹ * (w : G) * g') :=
          ((measurable_const_mul g⁻¹).comp measurable_subtype_coe).mul_const g'
        exact ((((hψ₂_m.comp harg).pow_const _).mul
          (measurable_modularFun.comp harg)).mul_const _ |>.div
            (hδ.continuous.measurable.comp measurable_subtype_coe)).pow_const _
      exact ht_m.mul hu_m
    have hf₁_nn : ∀ h₀, 0 ≤ f₁ h₀ := fun h₀ ↦ by
      dsimp only [f₁]; rw [cosetRep_s_apply]
      exact mul_nonneg (hψ₁_nn _) (Real.rpow_nonneg (hδ.nonneg g) _)
    have hf₂_nn : ∀ w, 0 ≤ f₂ w := fun w ↦ by
      dsimp only [f₂]; rw [cosetRep_t_apply, cosetRep_u_apply]
      exact mul_nonneg
        (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hψ₂_nn _) _) (hδ.nonneg g')) _)
        (Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hψ₂_nn _) _)
          (modularFun_nonneg _)) (hδ.nonneg g)) (hδ.nonneg _)) _)
    let K₁ : Set H := ((↑) : H → G) ⁻¹' ((· * g⁻¹) '' K)
    have hK₁_c : IsCompact K₁ := (Topology.IsClosedEmbedding.subtypeVal hH).isCompact_preimage
      (hK.image (continuous_id.mul continuous_const))
    have hker_eq : ∀ h' : H,
        cosetConvKernel H μH δ hδ ψ₁ ψ₂ p₁ p₂ (rightCosetMk H g) h' g' =
          ‖twistedConv p₁ μH (fun h₀ ↦ (f₁ h₀ : ℂ)) (fun w ↦ (f₂ w : ℂ)) h'‖ₑ := fun h' ↦ by
      rw [cosetConvKernel_mk_eq_lintegral H μH δ hδ hψ₂_nn h hp₁ hp₁_top hp₂_top hp_top]
      have harg_eq : ∀ h₀ : H,
          cosetRep_s ψ₁ δ p₁ h₀ g * cosetRep_t ψ₂ δ p₁ p₂ (((h'⁻¹ * h₀ : H) : G) * g) g' *
            cosetRep_u ψ₂ δ p₁ p₂ g (h₀⁻¹ * h') g' *
            δ ((h₀⁻¹ * h' : H) : G) ^ (holderConj p₁)⁻¹.toReal =
            f₁ h₀ * (f₂ (h₀⁻¹ * h') *
              modularFun H (h₀⁻¹ * h') ^ (holderConj p₁)⁻¹.toReal) := fun h₀ ↦ by
        have hinv : (h₀⁻¹ * h')⁻¹ = h'⁻¹ * h₀ := by simp [mul_inv_rev]
        rw [hδ.coe_eq_modularFun (h₀⁻¹ * h')]; dsimp only [f₁, f₂]; rw [hinv]; ring
      simp_rw [harg_eq]
      let B : H → ℝ := fun h₀ ↦ M * δ g ^ p₁.toReal⁻¹ *
        (((M ^ p₂.toReal * δ g') ^ p.toReal⁻¹) *
          ((M ^ p₂.toReal * modularFun G (g⁻¹ * ((h₀⁻¹ * h' : H) : G) * g') * δ g /
            δ ((h₀⁻¹ * h' : H) : G)) ^ (holderConj p₁).toReal⁻¹) *
          modularFun H (h₀⁻¹ * h') ^ (holderConj p₁)⁻¹.toReal)
      have hB_c : Continuous B := by
        have hc_w : Continuous (fun h₀ : H ↦ ((h₀⁻¹ * h' : H) : G)) :=
          continuous_subtype_val.comp (continuous_inv.mul continuous_const)
        have hc_arg : Continuous (fun h₀ : H ↦ g⁻¹ * ((h₀⁻¹ * h' : H) : G) * g') :=
          (continuous_const.mul hc_w).mul continuous_const
        exact continuous_const.mul ((continuous_const.mul
          ((((continuous_const.mul (continuous_modularFun.comp hc_arg)).mul continuous_const).div
            (hδ.continuous.comp hc_w) fun _ ↦ hδ.ne_zero _).rpow_const
              fun _ ↦ Or.inr (by positivity))).mul
          ((continuous_modularFun.comp (continuous_inv.mul continuous_const)).rpow_const
            fun _ ↦ Or.inr (by positivity)))
      obtain ⟨C₀, hC₀⟩ := (hK₁_c.image hB_c).bddAbove
      have hint : Integrable (fun h₀ : H ↦ f₁ h₀ * (f₂ (h₀⁻¹ * h') *
          modularFun H (h₀⁻¹ * h') ^ (holderConj p₁)⁻¹.toReal)) μH := by
        refine Integrable.mono' ((integrableOn_const (C := max C₀ 0)
          hK₁_c.measure_lt_top.ne).integrable_indicator hK₁_c.isClosed.measurableSet)
          ((hf₁_m.mul ((hf₂_m.comp (measurable_inv.mul_const h')).mul
            ((measurable_modularFun.comp (measurable_inv.mul_const h')).pow_const _))
            ).aestronglyMeasurable) (Filter.Eventually.of_forall fun h₀ ↦ ?_)
        have hnn : 0 ≤ f₁ h₀ * (f₂ (h₀⁻¹ * h') *
            modularFun H (h₀⁻¹ * h') ^ (holderConj p₁)⁻¹.toReal) :=
          mul_nonneg (hf₁_nn h₀) (mul_nonneg (hf₂_nn _) (Real.rpow_nonneg (modularFun_nonneg _) _))
        rw [Real.norm_of_nonneg hnn]
        by_cases hh₀ : h₀ ∈ K₁
        · rw [indicator_of_mem hh₀]
          refine le_trans ?_ ((hC₀ ⟨h₀, hh₀, rfl⟩).trans (le_max_left C₀ 0))
          have h1 : f₁ h₀ ≤ M * δ g ^ p₁.toReal⁻¹ := by
            dsimp only [f₁]; rw [cosetRep_s_apply]
            exact mul_le_mul_of_nonneg_right (hψ₁_le _) (Real.rpow_nonneg (hδ.nonneg g) _)
          have h2 : cosetRep_t ψ₂ δ p₁ p₂ ((((h₀⁻¹ * h')⁻¹ : H) : G) * g) g' ≤
              (M ^ p₂.toReal * δ g') ^ p.toReal⁻¹ := by
            rw [cosetRep_t_apply]
            exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hψ₂_nn _) _) (hδ.nonneg g'))
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hψ₂_nn _) (hψ₂_le _) hp₂_pos.le)
                (hδ.nonneg g')) (by positivity)
          have h3 : cosetRep_u ψ₂ δ p₁ p₂ g (h₀⁻¹ * h') g' ≤
              (M ^ p₂.toReal * modularFun G (g⁻¹ * ((h₀⁻¹ * h' : H) : G) * g') * δ g /
                δ ((h₀⁻¹ * h' : H) : G)) ^ (holderConj p₁).toReal⁻¹ := by
            rw [cosetRep_u_apply]
            refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (hψ₂_nn _) _) (modularFun_nonneg _)) (hδ.nonneg g))
              (hδ.nonneg _)) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hψ₂_nn _) (hψ₂_le _) hp₂_pos.le)
                  (modularFun_nonneg _)) (hδ.nonneg g)) (hδ.nonneg _)) (by positivity)
          have hu_nn : 0 ≤ cosetRep_u ψ₂ δ p₁ p₂ g (h₀⁻¹ * h') g' := by
            rw [cosetRep_u_apply]
            exact Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (hψ₂_nn _) _) (modularFun_nonneg _)) (hδ.nonneg g))
              (hδ.nonneg _)) _
          have h4 := Real.rpow_nonneg (modularFun_nonneg (h₀⁻¹ * h')) (holderConj p₁)⁻¹.toReal
          have h23 := mul_le_mul h2 h3 hu_nn
            (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hM _) (hδ.nonneg g')) _)
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h23 h4)
            (mul_nonneg (hf₂_nn _) h4) (mul_nonneg hM (Real.rpow_nonneg (hδ.nonneg g) _))
        · have hnot : (h₀ : G) * g ∉ K := fun hm ↦ hh₀ ⟨(h₀ : G) * g, hm, mul_inv_cancel_right _ g⟩
          have hf0 : f₁ h₀ = 0 := by simp [f₁, cosetRep_s_apply, hψ₁_supp _ hnot]
          rw [indicator_of_notMem hh₀, hf0, zero_mul]
      exact (enorm_twistedConv_ofReal_eq_lintegral' μH hf₁_nn hf₂_nn p₁ h' hint).symm
    simp_rw [hker_eq]
    have hm₁C : Measurable (fun h₀ : H ↦ (f₁ h₀ : ℂ)) := Complex.measurable_ofReal.comp hf₁_m
    have hm₂C : Measurable (fun w : H ↦ (f₂ w : ℂ)) := Complex.measurable_ofReal.comp hf₂_m
    have hconv_sm : AEStronglyMeasurable
        (twistedConv p₁ μH (fun h₀ ↦ (f₁ h₀ : ℂ)) (fun w ↦ (f₂ w : ℂ))) μH :=
      (measurable_twistedConv p₁ hm₁C hm₂C).aestronglyMeasurable
    rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hconv_sm]
    refine (eLpNorm_twistedConv_le_youngConst μH h hm₁C hm₂C).trans ?_
    have hf₁_eq :
        eLpNorm f₁ p₁ μH = cosetRep_S H μH δ hδ ψ₁ p₁ (rightCosetMk H g) ^ p₁.toReal⁻¹ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_left hp₁_top.ne
        hf₁_m.aestronglyMeasurable, one_div]
      refine congrArg (· ^ p₁.toReal⁻¹) ?_
      rw [cosetRep_S_mk_eq_lintegral_s H μH δ hδ ψ₁ hp₁_pos g]
      congr with h₀; congr 1; exact Real.eNorm_eq_ofReal (hf₁_nn h₀)
    have hf₂_le : eLpNorm f₂ p₂ μH ≤
        cosetRep_T H μH δ hδ ψ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') ^ p.toReal⁻¹ *
          cosetRep_U H μH δ hδ ψ₂ p₂ (rightCosetMk H g) (rightCosetMk H g') ^
            (holderConj p₁).toReal⁻¹ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h.ne_zero_right hp₂_top.ne
        hf₂_m.aestronglyMeasurable, one_div]
      refine (le_of_eq (congrArg (· ^ p₂.toReal⁻¹) ?_)).trans
        (cosetRep_holder_H H μH δ hδ hψ₂_m hψ₂_nn h hp₁ hp₂_top hp_top g g')
      congr with w; congr 1; exact Real.eNorm_eq_ofReal (hf₂_nn w)
    rw [eLpNorm_ofReal_comp hf₁_m, eLpNorm_ofReal_comp hf₂_m, hf₁_eq, mul_assoc, mul_assoc]
    gcongr
  have houter : ∀ g' : G,
      cosetConvOuterFiber H μG μH δ hδ hν ψ₁ ψ₂ hψ₁_m hψ₂_m p₁ p₂ hp_pos (rightCosetMk H g') ≤
        ENNReal.ofReal (youngConst p₁ p₂ H) ^ p.toReal *
          (eLpNorm ψ₁ p₁ μG ^ (p₁.toReal / (holderConj p₂).toReal) *
            eLpNorm ψ₂ p₂ μG ^ (p₂.toReal / (holderConj p₁).toReal)) ^ p.toReal *
          ∫⁻ x : RightCoset H,
            cosetRep_S H μH δ hδ ψ₁ p₁ x *
              cosetRep_T H μH δ hδ ψ₂ p₂ x (rightCosetMk H g') ∂ν := fun g' ↦ by
    rw [cosetConvOuterFiber_mk]
    have hmink := ENNReal.rpow_le_rpow
      (lintegral_rpow_lintegral_le (μ := ν) (ν := μH) hp_ge
        (measurable_cosetConvKernel H μH δ hδ hH hψ₁_m hψ₂_m p₁ p₂ g')) hp_pos.le
    rw [one_div, ENNReal.rpow_inv_rpow hp_pos.ne'] at hmink
    refine hmink.trans ?_
    have hrhs_m : Measurable (fun x : RightCoset H ↦
        cosetRep_S H μH δ hδ ψ₁ p₁ x ^ p₁.toReal⁻¹ *
          cosetRep_T H μH δ hδ ψ₂ p₂ x (rightCosetMk H g') ^ p.toReal⁻¹ *
          cosetRep_U H μH δ hδ ψ₂ p₂ x (rightCosetMk H g') ^ (holderConj p₁).toReal⁻¹) :=
      (((measurable_cosetRep_S H μH δ hδ hψ₁_m p₁).pow_const _).mul
        (((measurable_cosetRep_T H μH δ hδ hH hψ₂_m p₂).comp
          (measurable_id.prodMk measurable_const)).pow_const _)).mul
            (((measurable_cosetRep_U H μH δ hδ hH hψ₂_m p₂).comp
              (measurable_id.prodMk measurable_const)).pow_const _)
    have hX_le : (∫⁻ x : RightCoset H, (∫⁻ h' : H, cosetConvKernel H μH δ hδ ψ₁ ψ₂ p₁ p₂ x h' g' ^
        p.toReal ∂μH) ^ p.toReal⁻¹ ∂ν) ^ p.toReal ≤
        (ENNReal.ofReal (youngConst p₁ p₂ H) * ∫⁻ x : RightCoset H,
          cosetRep_S H μH δ hδ ψ₁ p₁ x ^ p₁.toReal⁻¹ *
            cosetRep_T H μH δ hδ ψ₂ p₂ x (rightCosetMk H g') ^ p.toReal⁻¹ *
            cosetRep_U H μH δ hδ ψ₂ p₂ x (rightCosetMk H g') ^ (holderConj p₁).toReal⁻¹ ∂ν) ^
            p.toReal := by
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      rw [← lintegral_const_mul _ hrhs_m]
      refine lintegral_mono fun x ↦ ?_
      obtain ⟨g, rfl⟩ := rightCosetMk_surjective H x
      simpa only [one_div] using hfiber_bound g g'
    refine hX_le.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_assoc]
    have hholderX := cosetRep_holder_X H hH μG μH δ hδ hν hψ₁_m hψ₂_m hψ₁_nn hψ₂_nn
      h hp₁ hp₁_top hp₂ hp₂_top hp_top (rightCosetMk H g')
    gcongr
  have hton : ∫⁻ x' : RightCoset H, ∫⁻ x : RightCoset H,
      cosetRep_S H μH δ hδ ψ₁ p₁ x * cosetRep_T H μH δ hδ ψ₂ p₂ x x' ∂ν ∂ν =
      eLpNorm ψ₁ p₁ μG ^ p₁.toReal * eLpNorm ψ₂ p₂ μG ^ p₂.toReal := by
    have hST_m : Measurable (fun q : RightCoset H × RightCoset H ↦
        cosetRep_S H μH δ hδ ψ₁ p₁ q.2 * cosetRep_T H μH δ hδ ψ₂ p₂ q.2 q.1) :=
      ((measurable_cosetRep_S H μH δ hδ hψ₁_m p₁).comp measurable_snd).mul
        ((measurable_cosetRep_T H μH δ hδ hH hψ₂_m p₂).comp measurable_swap)
    rw [lintegral_lintegral_swap hST_m.aemeasurable]
    rw [show (fun x ↦ ∫⁻ x', cosetRep_S H μH δ hδ ψ₁ p₁ x *
        cosetRep_T H μH δ hδ ψ₂ p₂ x x' ∂ν) =
        fun x ↦ cosetRep_S H μH δ hδ ψ₁ p₁ x *
          ∫⁻ x', cosetRep_T H μH δ hδ ψ₂ p₂ x x' ∂ν by
      ext x; exact lintegral_const_mul _ ((measurable_cosetRep_T H μH δ hδ hH hψ₂_m p₂).comp
        (measurable_const.prodMk measurable_id))]
    simp_rw [lintegral_cosetRep_T H μG μH δ hδ hν hψ₂_m hψ₂_nn h.one_le_right hp₂_top]
    rw [lintegral_mul_const _ (measurable_cosetRep_S H μH δ hδ hψ₁_m p₁),
      lintegral_cosetRep_S H μG μH δ hδ hν hψ₁_m hψ₁_nn h.one_le_left hp₁_top]
  have hrhs_pow :
      ENNReal.ofReal (youngConst p₁ p₂ H) ^ p.toReal *
        (eLpNorm ψ₁ p₁ μG ^ (p₁.toReal / (holderConj p₂).toReal) *
          eLpNorm ψ₂ p₂ μG ^ (p₂.toReal / (holderConj p₁).toReal)) ^ p.toReal *
        (eLpNorm ψ₁ p₁ μG ^ p₁.toReal * eLpNorm ψ₂ p₂ μG ^ p₂.toReal) =
      (ENNReal.ofReal (youngConst p₁ p₂ H) * eLpNorm ψ₁ p₁ μG * eLpNorm ψ₂ p₂ μG) ^ p.toReal := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have h1 : (p₁.toReal / (holderConj p₂).toReal) * p.toReal + p₁.toReal = p.toReal := by
      have hr := inv_youngTargetExp_toReal_add_inv_holderConj_toReal_right h
      simp only [ENNReal.toReal_inv] at hr
      calc (p₁.toReal / (holderConj p₂).toReal) * p.toReal + p₁.toReal
          = p₁.toReal * p.toReal * (p.toReal⁻¹ + (holderConj p₂).toReal⁻¹) := by
              field_simp [hp_pos.ne']; ring
        _ = p.toReal := by rw [hr]; field_simp [hp₁_pos.ne']
    have h2 : (p₂.toReal / (holderConj p₁).toReal) * p.toReal + p₂.toReal = p.toReal := by
      have hr := inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left h
      simp only [ENNReal.toReal_inv] at hr
      calc (p₂.toReal / (holderConj p₁).toReal) * p.toReal + p₂.toReal
          = p₂.toReal * p.toReal * (p.toReal⁻¹ + (holderConj p₁).toReal⁻¹) := by
              field_simp [hp_pos.ne']; ring
        _ = p.toReal := by rw [hr]; field_simp [hp₂_pos.ne']
    rw [mul_assoc (ENNReal.ofReal _ ^ p.toReal), mul_mul_mul_comm (eLpNorm ψ₁ p₁ μG ^ _),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hp₁_pos.le,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hp₂_pos.le, h1, h2, ← mul_assoc]
  have hfull : eLpNorm (twistedConv p₁ μG (fun g ↦ (ψ₁ g : ℂ)) (fun g ↦ (ψ₂ g : ℂ))) p μG ^
      p.toReal ≤
      (ENNReal.ofReal (youngConst p₁ p₂ H) * eLpNorm ψ₁ p₁ μG * eLpNorm ψ₂ p₂ μG) ^ p.toReal := by
    have h_int_outer : ∫⁻ x' : RightCoset H, cosetConvOuterFiber H μG μH δ hδ hν ψ₁ ψ₂
        hψ₁_m hψ₂_m p₁ p₂ hp_pos x' ∂ν ≤
        ∫⁻ x' : RightCoset H, ENNReal.ofReal (youngConst p₁ p₂ H) ^ p.toReal *
          (eLpNorm ψ₁ p₁ μG ^ (p₁.toReal / (holderConj p₂).toReal) *
            eLpNorm ψ₂ p₂ μG ^ (p₂.toReal / (holderConj p₁).toReal)) ^ p.toReal *
          ∫⁻ x : RightCoset H, cosetRep_S H μH δ hδ ψ₁ p₁ x *
            cosetRep_T H μH δ hδ ψ₂ p₂ x x' ∂ν ∂ν :=
      lintegral_mono fun x' ↦ by obtain ⟨g', rfl⟩ := rightCosetMk_surjective H x'; exact houter g'
    have hinner_m : Measurable (fun x' : RightCoset H ↦
        ∫⁻ x : RightCoset H, cosetRep_S H μH δ hδ ψ₁ p₁ x *
          cosetRep_T H μH δ hδ ψ₂ p₂ x x' ∂ν) :=
      (((measurable_cosetRep_S H μH δ hδ hψ₁_m p₁).comp measurable_fst).mul
        (measurable_cosetRep_T H μH δ hδ hH hψ₂_m p₂)).lintegral_prod_left'
    refine hstep1.trans (h_int_outer.trans_eq ?_)
    rw [lintegral_const_mul _ hinner_m, hton, hrhs_pow]
  have hres := ENNReal.rpow_le_rpow hfull (inv_nonneg.mpr hp_pos.le)
  rwa [ENNReal.rpow_rpow_inv hp_pos.ne', ENNReal.rpow_rpow_inv hp_pos.ne'] at hres

/-- **Theorem 1.2** (`thm:Young-order-reversing`): order-reversing monotonicity of the optimal
Young constant for any closed subgroup $H \le G$ of a second-countable locally compact Hausdorff
Borel group $G$: $Y(p_1, p_2; G) \le Y(p_1, p_2; H)$. -/
theorem youngConst_le_subgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : LocallyCompactSpace H := hH.locallyCompactSpace
    youngConst p₁ p₂ G ≤ youngConst p₁ p₂ H := by
  have _ : LocallyCompactSpace H := hH.locallyCompactSpace
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  dsimp only
  by_cases hb : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1
  · rw [youngConst_eq_one_of_boundary (G := G) h hb, youngConst_eq_one_of_boundary (G := H) h hb]
  obtain ⟨hp₁, hp₁_top, hp₂, hp₂_top, hp, hp_top⟩ := h.interior_of_not_boundary hb
  set p := youngTargetExp p₁ p₂
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  let μG : Measure G := Measure.haar
  let μH : Measure H := Measure.haar
  obtain ⟨δ, hδ⟩ := exists_modularExtension H hH μH
  obtain ⟨ν, hν⟩ := exists_rightCosetQuotientMeasure H hH μG μH δ hδ
  refine (youngConst_le_iff_nonneg μG h (youngConst_nonneg p₁ p₂ H)).mpr
    fun φ₁ φ₂ hφ₁ hφ₂ hφ₁_nn hφ₂_nn ↦ ?_
  set α := (holderConj p₁)⁻¹.toReal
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
    refine (enorm_twistedConv_ofReal_eq_lintegral' μG (htr_nn hφ₁_nn n) (htr_nn hφ₂_nn n) p₁ z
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
  have hKn_m : ∀ n, Measurable (fun z ↦ Kn n z ^ p.toReal) := fun n ↦
    ((ENNReal.measurable_ofReal.comp (((htr_m hφ₁ n).comp measurable_fst).mul
      (((htr_m hφ₂ n).comp (measurable_fst.inv.mul measurable_snd)).mul
        ((measurable_modularFun.comp
          (measurable_fst.inv.mul measurable_snd)).pow_const _)))).lintegral_prod_left'
      ).pow_const _
  have hmC : AEStronglyMeasurable
      (twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))) μG :=
    (measurable_twistedConv p₁ (Complex.measurable_ofReal.comp hφ₁)
      (Complex.measurable_ofReal.comp hφ₂)).aestronglyMeasurable
  have hpow : eLpNorm (twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ))) p μG ^
      p.toReal ≤
      (ENNReal.ofReal (youngConst p₁ p₂ H) * eLpNorm φ₁ p₁ μG * eLpNorm φ₂ p₂ μG) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hmC, one_div,
      ENNReal.rpow_inv_rpow hr.ne']
    have hK_bound : ∫⁻ z : G,
        ‖twistedConv p₁ μG (fun g ↦ (φ₁ g : ℂ)) (fun g ↦ (φ₂ g : ℂ)) z‖ₑ ^ p.toReal ∂μG ≤
        ∫⁻ z : G, K z ^ p.toReal ∂μG := by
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
    rw [show ∫⁻ z : G, Kn n z ^ p.toReal ∂μG =
        eLpNorm (twistedConv p₁ μG (fun g ↦ (tr φ₁ n g : ℂ)) (fun g ↦ (tr φ₂ n g : ℂ)))
          p μG ^ p.toReal by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
        (measurable_twistedConv p₁ hm₁C hm₂C).aestronglyMeasurable,
        one_div, ENNReal.rpow_inv_rpow hr.ne']
      congr with z; congr 1; exact hKn_eq n z]
    have htr_bound := youngConst_le_subgroup_of_compact_bdd H hH μG μH δ hδ hν h hp₁ hp₁_top
      hp₂ hp₂_top hp hp_top (C.isCompact n) (Nat.cast_nonneg n) (htr_m hφ₁ n) (htr_m hφ₂ n)
      (htr_nn hφ₁_nn n) (htr_nn hφ₂_nn n) (fun g hg ↦ by simp [tr, hg])
      (fun g ↦ by by_cases hg : g ∈ C n <;> simp [tr, hg])
      (fun g ↦ by by_cases hg : g ∈ C n <;> simp [tr, hg])
    have hn₁ : eLpNorm (tr φ₁ n) p₁ μG ≤ eLpNorm φ₁ p₁ μG :=
      eLpNorm_mono_real (htr_m hφ₁ n).aestronglyMeasurable fun g ↦
        (Real.norm_of_nonneg (htr_nn hφ₁_nn n g)).trans_le (htr_le hφ₁_nn n g)
    have hn₂ : eLpNorm (tr φ₂ n) p₂ μG ≤ eLpNorm φ₂ p₂ μG :=
      eLpNorm_mono_real (htr_m hφ₂ n).aestronglyMeasurable fun g ↦
        (Real.norm_of_nonneg (htr_nn hφ₂_nn n g)).trans_le (htr_le hφ₂_nn n g)
    refine ENNReal.rpow_le_rpow (htr_bound.trans ?_) hr.le
    gcongr
  have hres := ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hr.le)
  rwa [ENNReal.rpow_rpow_inv hr.ne', ENNReal.rpow_rpow_inv hr.ne'] at hres

/-! ### Example 2.1: Trivial Subgroup and Open Identity Component -/

/-- **Example 2.1(1)** (`item:Young-order-reversing-example-classic`):
for the trivial subgroup $H = \{1\}$, $Y(p_1, p_2; \{1\}) = 1$. -/
theorem youngConst_bot_eq_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ (⊥ : Subgroup G) = 1 :=
  youngConst_eq_one_of_compactSpace (G := (⊥ : Subgroup G)) h

/-- **Example 2.1(1)** (`eq:Young-order-reversing-example-classic-state`): deduction of the
classical Young inequality $Y(p_1, p_2; G) \le 1$ from Theorem 1.2 applied to $H = \{1\}$. -/
theorem youngConst_le_one_of_bot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G ≤ 1 :=
  (youngConst_le_subgroup (⊥ : Subgroup G) isClosed_singleton h).trans_eq
    (youngConst_bot_eq_one h)

/-- **Example 2.1(2)** (`item:Young-order-reversing-example-component`): whenever the identity
component $G_0 \le G$ is open, $Y(p_1, p_2; G) = Y(p_1, p_2; G_0)$. -/
theorem youngConst_eq_connectedComponentOfOne_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (hopen : IsOpen (Subgroup.connectedComponentOfOne G : Set G))
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    let _ : LocallyCompactSpace (Subgroup.connectedComponentOfOne G) := hopen.locallyCompactSpace
    youngConst p₁ p₂ G = youngConst p₁ p₂ (Subgroup.connectedComponentOfOne G) := by
  let _ : LocallyCompactSpace (Subgroup.connectedComponentOfOne G) := hopen.locallyCompactSpace
  exact le_antisymm
    (youngConst_le_subgroup (Subgroup.connectedComponentOfOne G)
      Subgroup.isClosed_connectedComponentOfOne h)
    (youngConst_openSubgroup_le ⟨Subgroup.connectedComponentOfOne G, hopen⟩ h)

end Papers.arxiv_2302_01084
