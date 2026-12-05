module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.AttributeTestingUpper

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint-Hypothesis Non-Vacuity Witness for Attribute Testing (`arXiv:2312.03867v2`)

Concrete, non-degenerate joint-hypothesis non-vacuity witness
`cor_attr_sample_complexity_nonvacuous` for Theorem 2 (`thm_attr_upper`) and Corollary 2
(`cor_attr_sample_complexity`) in `AttributeTestingUpper.lean`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section AttributeTestingWitness

private lemma isProbDist_invFin {K : ℕ} (hK : 0 < K) :
    IsProbDist (fun _ : Fin K ↦ (K : ℝ)⁻¹) :=
  isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')]⟩

private noncomputable def attrWitnessNullPMF (K : ℕ) (hK : 0 < K) :
    PMF (AuditOutcome Unit (Fin K)) :=
  PMF.ofFintype (fun _ : AuditOutcome Unit (Fin K) ↦ ((4 * K : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      show 1 * (K * (2 * 2)) = 4 * K by ring]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _))

private lemma groupMarginal_attrWitnessNullPMF {K : ℕ} (hK : 0 < K) (g : Fin K) :
    groupMarginal (attrWitnessNullPMF K hK) AuditOutcome.group g = (K : ℝ)⁻¹ := by
  rw [groupMarginal_apply]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_unique,
    Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [hg']) (by simp)]
  simp only [AuditOutcome.group_apply, ↓reduceIte, Fintype.sum_bool, attrWitnessNullPMF,
    PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [show (((4 * (K : ℝ))⁻¹ + (4 * (K : ℝ))⁻¹) +
      ((4 * (K : ℝ))⁻¹ + (4 * (K : ℝ))⁻¹)) = 4 * (4 * (K : ℝ))⁻¹ by ring,
    mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num), mul_one]

private lemma condGroupQoS_attrWitnessNullPMF {K : ℕ} (hK : 0 < K) (g : Fin K) :
    condGroupQoS (attrWitnessNullPMF K hK) AuditOutcome.group predIndicator g = 1 / 2 := by
  have hm := groupMarginal_attrWitnessNullPMF hK g
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [condGroupQoS_eq_div (by rw [hm]; exact inv_ne_zero hK0), hm]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_unique,
    Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [hg']) (by simp)]
  simp only [AuditOutcome.group_apply, ↓reduceIte, Fintype.sum_bool, predIndicator_apply,
    AuditOutcome.pred_apply, Bool.false_eq_true, mul_one, mul_zero, add_zero,
    attrWitnessNullPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [show ((4 * (K : ℝ))⁻¹ + (4 * (K : ℝ))⁻¹) / (K : ℝ)⁻¹ =
      (2 * (4 * (K : ℝ))⁻¹) * (K : ℝ) by rw [div_inv_eq_mul]; ring,
    mul_inv_rev, show 2 * ((K : ℝ)⁻¹ * (4 : ℝ)⁻¹) * (K : ℝ) =
      ((K : ℝ)⁻¹ * (K : ℝ)) * (2 * (4 : ℝ)⁻¹) by ring,
    inv_mul_cancel₀ hK0, one_mul]
  norm_num

private lemma cvarFairness_attrWitnessNullPMF {K : ℕ} (hK : 0 < K) :
    cvarFairness 0 (fun _ : Fin K ↦ (K : ℝ)⁻¹)
      (attrWitnessNullPMF K hK) AuditOutcome.group predIndicator = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hw := isProbDist_invFin hK
  have havg : avgQualityOfService (attrWitnessNullPMF K hK) AuditOutcome.group predIndicator
      (fun _ : Fin K ↦ (K : ℝ)⁻¹) = 1 / 2 := by
    rw [avgQualityOfService_def]
    simp_rw [condGroupQoS_attrWitnessNullPMF hK]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hK0, one_mul]
  rw [cvarFairness_zero hw]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [groupFairnessGap_def, condGroupQoS_attrWitnessNullPMF hK g, havg, sub_self, abs_zero,
    mul_zero]

private noncomputable def attrWitnessAltPMF (K m : ℕ) (hK : 0 < K) :
    PMF (AuditOutcome Unit (Fin K)) :=
  let f : AuditOutcome Unit (Fin K) → ℝ := fun z ↦
    if z.group.1 < m then (if z.pred then (2 * (K : ℝ))⁻¹ else 0)
    else (if z.pred then 0 else (2 * (K : ℝ))⁻¹)
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (f z)) (by
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hf_nn : ∀ z : AuditOutcome Unit (Fin K), 0 ≤ f z := fun z ↦ by
      dsimp [f]; split_ifs <;> positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hf_nn z]
    have hf_sum : ∑ z : AuditOutcome Unit (Fin K), f z = 1 := by
      simp_rw [Fintype.sum_prod_type]
      rw [Fintype.sum_unique]
      have hpt (g : Fin K) :
          (∑ y : Bool, ∑ yHat : Bool, f (default, g, y, yHat)) = (K : ℝ)⁻¹ := by
        rw [Fintype.sum_bool]; simp_rw [Fintype.sum_bool]
        dsimp [f]
        by_cases hg : g.1 < m
        · simp only [AuditOutcome.group_apply, AuditOutcome.pred_apply, hg, ↓reduceIte,
            Bool.false_eq_true, add_zero]
          ring
        · simp only [AuditOutcome.group_apply, AuditOutcome.pred_apply, hg, ↓reduceIte,
            Bool.false_eq_true, zero_add]
          ring
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hK0]
    rw [hf_sum, ENNReal.ofReal_one])

private lemma attrWitnessAltPMF_toReal {K m : ℕ} (hK : 0 < K) (z : AuditOutcome Unit (Fin K)) :
    (attrWitnessAltPMF K m hK z).toReal =
      if z.group.1 < m then (if z.pred then (2 * (K : ℝ))⁻¹ else 0)
      else (if z.pred then 0 else (2 * (K : ℝ))⁻¹) := by
  unfold attrWitnessAltPMF
  dsimp only
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> positivity)]

private lemma groupMarginal_attrWitnessAltPMF {K m : ℕ} (hK : 0 < K) (g : Fin K) :
    groupMarginal (attrWitnessAltPMF K m hK) AuditOutcome.group g = (K : ℝ)⁻¹ := by
  rw [groupMarginal_apply]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_unique,
    Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [hg']) (by simp)]
  by_cases hg : g.1 < m
  · simp only [AuditOutcome.group_apply, ↓reduceIte, Fintype.sum_bool, attrWitnessAltPMF_toReal,
      AuditOutcome.pred_apply, hg, Bool.false_eq_true, add_zero]
    rw [mul_inv_rev, ← two_mul, mul_left_comm, mul_inv_cancel₀ (by norm_num), mul_one]
  · simp only [AuditOutcome.group_apply, ↓reduceIte, Fintype.sum_bool, attrWitnessAltPMF_toReal,
      AuditOutcome.pred_apply, hg, Bool.false_eq_true, zero_add]
    rw [mul_inv_rev, ← two_mul, mul_left_comm, mul_inv_cancel₀ (by norm_num), mul_one]

private lemma condGroupQoS_attrWitnessAltPMF {K m : ℕ} (hK : 0 < K) (g : Fin K) :
    condGroupQoS (attrWitnessAltPMF K m hK) AuditOutcome.group predIndicator g =
      if g.1 < m then 1 else 0 := by
  have hm_eq := groupMarginal_attrWitnessAltPMF (m := m) hK g
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [condGroupQoS_eq_div (by rw [hm_eq]; exact inv_ne_zero hK0), hm_eq]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_unique,
    Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [hg']) (by simp)]
  by_cases hg : g.1 < m
  · simp only [AuditOutcome.group_apply, ↓reduceIte, Fintype.sum_bool, attrWitnessAltPMF_toReal,
      AuditOutcome.pred_apply, predIndicator_apply, hg, Bool.false_eq_true, mul_one, mul_zero,
      add_zero]
    rw [mul_inv_rev, ← two_mul, mul_left_comm, mul_inv_cancel₀ (by norm_num), mul_one,
      div_self (inv_ne_zero hK0)]
  · simp only [AuditOutcome.group_apply, ↓reduceIte, Fintype.sum_bool, attrWitnessAltPMF_toReal,
      AuditOutcome.pred_apply, predIndicator_apply, hg, Bool.false_eq_true, mul_one, mul_zero,
      add_zero, zero_div]

private lemma cvarFairness_attrWitnessAltPMF {K m : ℕ} (hm : 0 < m) (hK : K = 2 * m) :
    cvarFairness 0 (fun _ : Fin K ↦ (K : ℝ)⁻¹)
      (attrWitnessAltPMF K m (by omega)) AuditOutcome.group predIndicator = 1 / 2 := by
  have hK_pos : 0 < K := by omega
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hw := isProbDist_invFin hK_pos
  have hcard : (Finset.univ.filter fun g : Fin K ↦ g.1 < m).card = m := by
    have himg : Finset.univ.filter (fun g : Fin K ↦ g.1 < m) =
        Finset.univ.image (Fin.castLE (by omega : m ≤ K)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hg ↦ ⟨⟨g.1, hg⟩, Fin.ext rfl⟩, by rintro ⟨i, -, rfl⟩; exact i.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have havg : avgQualityOfService (attrWitnessAltPMF K m hK_pos) AuditOutcome.group predIndicator
      (fun _ : Fin K ↦ (K : ℝ)⁻¹) = 1 / 2 := by
    rw [avgQualityOfService_def]
    simp_rw [condGroupQoS_attrWitnessAltPMF hK_pos]
    rw [← Finset.mul_sum, Finset.sum_boole, hcard]
    have hK_real : (K : ℝ) = 2 * (m : ℝ) := mod_cast hK
    rw [hK_real, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hm0, one_mul, one_div]
  rw [cvarFairness_zero hw]
  have hgap (g : Fin K) : groupFairnessGap (attrWitnessAltPMF K m hK_pos) AuditOutcome.group
      predIndicator (fun _ : Fin K ↦ (K : ℝ)⁻¹) g = 1 / 2 := by
    rw [groupFairnessGap_def, condGroupQoS_attrWitnessAltPMF hK_pos g, havg]
    split_ifs <;> norm_num
  simp_rw [hgap]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hK0, one_mul]

/-- Joint-hypothesis non-vacuity witness for `thm_attr_upper` and `cor_attr_sample_complexity`
on `K = 620000` groups (`G = Fin K`, `X = Unit`, `Z = AuditOutcome X G`), uniform weights
`w g = K⁻¹`, `α = 0`, `ε = 1 / 2`, and `n = ⌈25600 / ((1 - α) ^ 2 * ε ^ 4)⌉₊ = 409600`. -/
theorem cor_attr_sample_complexity_nonvacuous :
    let K : ℕ := 620000
    let G := Fin K
    let X := Unit
    let Z := AuditOutcome X G
    let α : ℝ := 0
    let ε : ℝ := 1 / 2
    let w : G → ℝ := fun _ ↦ (K : ℝ)⁻¹
    let L : Z → ℝ := predIndicator
    let group : Z → G := AuditOutcome.group
    let n : ℕ := ⌈25600 / ((1 - α) ^ 2 * ε ^ 4)⌉₊
    0 < n ∧ n = 409600 ∧
    0 ≤ α ∧ α < 1 ∧ 0 < ε ∧
    (∀ g : G, 0 < w g) ∧
    (∀ g : G, (n : ℝ) / 2 * w g ≤ 1) ∧
    (∀ g : G, w g ≤ 1 - α) ∧
    (∀ g : G, w g ≤ (1 / 38400 : ℝ) * ε ^ 4 * (1 - α) ^ 2) ∧
    (∀ z : Z, L z = 0 ∨ L z = 1) ∧
    ∃ (hw : IsProbDist w) (P₀ P₁ : PMF Z)
      (hg₀ : ∀ g : G, 0 < groupMarginal P₀ group g)
      (hg₁ : ∀ g : G, 0 < groupMarginal P₁ group g),
      P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L) ∧
      P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε ∧
      cvarFairness α w P₀ group L = 0 ∧
      ε ≤ cvarFairness α w P₁ group L ∧
      let Q : G → PMF ℕ := attrCountPMF n w hw
      let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
      let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
      let e₀ := ∑' ω : MultiGroupSample G Z,
        if cvarThresholdDecision α ε w p₁ p₂ L ω = true
        then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₀ group g (hg₀ g)) ω).toReal else 0
      let e₁ := ∑' ω : MultiGroupSample G Z,
        if cvarThresholdDecision α ε w p₁ p₂ L ω = false
        then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₁ group g (hg₁ g)) ω).toReal else 0
      e₀ ≤ 384 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) ∧
      e₁ ≤ 384 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) ∧
      (e₀ + e₁) / 2 ≤ 256 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) ∧
      1 ≤ n ∧ (e₀ + e₁) / 2 ≤ 1 / 100 := by
  intro K G X Z α ε w L group n
  have hK_pos : 0 < K := by dsimp [K]; norm_num
  have hK_eq : K = 2 * 310000 := rfl
  have hm_pos : 0 < (310000 : ℕ) := by norm_num
  have hn_eq : n = 409600 := by
    have hval : 25600 / ((1 - α) ^ 2 * ε ^ 4) = ((409600 : ℕ) : ℝ) := by
      dsimp [α, ε]; norm_num
    dsimp [n]; rw [hval, Nat.ceil_natCast]
  have hn_pos : 0 < n := by rw [hn_eq]; norm_num
  have hα0 : 0 ≤ α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hw_pos : ∀ g : G, 0 < w g := fun _ ↦ by dsimp [w, K]; norm_num
  have hw_cap : ∀ g : G, (n : ℝ) / 2 * w g ≤ 1 := fun _ ↦ by
    rw [hn_eq]; dsimp [w, K]; norm_num
  have hw_le : ∀ g : G, w g ≤ 1 - α := fun _ ↦ by dsimp [w, K, α]; norm_num
  have hw_small : ∀ g : G, w g ≤ (1 / 38400 : ℝ) * ε ^ 4 * (1 - α) ^ 2 := fun _ ↦ by
    dsimp [w, K, α, ε]; norm_num
  have hL : ∀ z : Z, L z = 0 ∨ L z = 1 := fun z ↦ predIndicator_mem_zero_one z
  have hw : IsProbDist w := by
    dsimp [w, G]
    exact isProbDist_invFin hK_pos
  let P₀ : PMF Z := attrWitnessNullPMF K hK_pos
  let P₁ : PMF Z := attrWitnessAltPMF K 310000 hK_pos
  have hg₀ : ∀ g : G, 0 < groupMarginal P₀ group g := fun g ↦ by
    dsimp [G, X, Z, P₀, group]
    rw [groupMarginal_attrWitnessNullPMF hK_pos g]
    exact inv_pos.mpr (Nat.cast_pos.mpr hK_pos)
  have hg₁ : ∀ g : G, 0 < groupMarginal P₁ group g := fun g ↦ by
    dsimp [G, X, Z, P₁, group]
    rw [groupMarginal_attrWitnessAltPMF hK_pos g]
    exact inv_pos.mpr (Nat.cast_pos.mpr hK_pos)
  have hP₀ : cvarFairness α w P₀ group L = 0 := by
    dsimp [G, X, Z, α, w, P₀, group, L]
    exact cvarFairness_attrWitnessNullPMF hK_pos
  have hP₁ : ε ≤ cvarFairness α w P₁ group L := by
    dsimp [G, X, Z, ε, α, w, P₁, group, L]
    exact (cvarFairness_attrWitnessAltPMF hm_pos hK_eq).ge
  have hthm := thm_attr_upper hn_pos hα0 hα1 hε0 hw hw_pos hw_cap hw_le hL hg₀ hg₁ hP₀ hP₁
  have hcor := cor_attr_sample_complexity hα0 hα1 hε0 hw hw_pos hw_small hL hg₀ hg₁ hP₀ hP₁
  dsimp only at hthm hcor
  refine ⟨hn_pos, hn_eq, hα0, hα1, hε0, hw_pos, hw_cap, hw_le, hw_small, hL,
    hw, P₀, P₁, hg₀, hg₁, mem_nullRegion_iff.mpr hP₀, mem_altRegion_iff.mpr hP₁, hP₀, hP₁, ?_⟩
  intro Q p₁ p₂ e₀ e₁
  exact ⟨hthm.1, hthm.2.1, hthm.2.2, hcor.1, hcor.2⟩

end AttributeTestingWitness

end Papers.arxiv_2312_03867
