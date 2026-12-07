module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper
copyright (c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_12634.QUniformOrderLaws

/-!
# Bivariate Marginal Laws from the Joint $q$-Ordered $q$-Uniform Distribution

This module proves that any random vector `Y : Fin ν → Ω → ℝ` satisfying
`IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν)` (under
`[IsFiniteMeasure P]`, `0 < q < 1`, `0 < t`) has bivariate marginal $q$-distributions and joint
$q$-densities matching Theorems 3.6 and 3.8 of Malvina
Vamvakari, *On $q$-Order Statistics* (`arXiv:2311.12634`).

## Main declarations

* **Bivariate grid characterization**:
  - `Papers.arxiv_2311_12634.isMultivariateQContinuousOn_pair_of_cdf_grid`.
* **Bivariate extreme marginal laws (Theorem 3.6)**:
  - `Papers.arxiv_2311_12634.qUniformMinMaxSupportQDensity`,
    `Papers.arxiv_2311_12634.qUniformMinMaxSupportQDensity_def`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_cdf_minMax`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.`
    `qUniformJointOrder_isMultivariateQContinuousOn_minMax`.
* **Bivariate $(k, r)$-th marginal laws (Theorem 3.8)**:
  - `Papers.arxiv_2311_12634.qUniformKRSupportQDensity`,
    `Papers.arxiv_2311_12634.qUniformKRSupportQDensity_def`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_cdf_kr`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.`
    `qUniformJointOrder_isMultivariateQContinuousOn_kr`.
-/

public section

namespace Papers.arxiv_2311_12634

open MeasureTheory ProbabilityTheory QCalculus
open scoped ENNReal NNReal ProbabilityTheory

private lemma grid_strictAnti_biv {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    StrictAnti fun m : ℕ ↦ t * q ^ m :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_left (pow_right_strictAnti₀ hq0 hq1 hmn) ht

private lemma choose_two_add_eq' (a b : ℕ) :
    (a + b).choose 2 = a * b + a.choose 2 + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ihb =>
    have h1 : (a + b + 1).choose 2 = (a + b).choose 2 + (a + b) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2 : (b + 1).choose 2 = b.choose 2 + b := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Nat.add_succ, h1, h2, ihb, Nat.mul_succ]; omega

/-! ### Bivariate grid characterization -/

section BivariateGridHelpers

/-- Bivariate `IsMultivariateQContinuousOn` characterization from upper-triangular grid CDF
matching (`n₂ ≤ n₁`) and mixed partial `qDeriv` identity on `n₂ + gap ≤ n₁`. -/
theorem isMultivariateQContinuousOn_pair_of_cdf_grid {q β : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β) {gap : ℕ} (hgap : 1 ≤ gap)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → ℝ} {f : (Fin 2 → ℝ) → ℝ} {F : ℝ → ℝ → ℝ}
    (hXm : AEMeasurable (fun ω i ↦ ![X₁, X₂] i ω) P)
    (hsupp : (P.map fun ω i ↦ ![X₁, X₂] i ω)
      (Set.range fun n : Fin 2 → ℕ ↦ fun i ↦ β * q ^ (n i))ᶜ = 0)
    (hsupp_ord : ∀ᵐ ω ∂P, X₁ ω ≤ q ^ gap * X₂ ω)
    (hf_nn : ∀ n₁ n₂ : ℕ, 0 ≤ f ![β * q ^ n₁, β * q ^ n₂])
    (hf_zero : ∀ n₁ n₂ : ℕ, ¬ n₂ + gap ≤ n₁ → f ![β * q ^ n₁, β * q ^ n₂] = 0)
    (hF : ∀ n₁ n₂ : ℕ, n₂ ≤ n₁ →
      P.real {ω | X₁ ω ≤ β * q ^ n₁ ∧ X₂ ω ≤ β * q ^ n₂} = F (β * q ^ n₁) (β * q ^ n₂))
    (hd : ∀ n₁ n₂ : ℕ, n₂ + gap ≤ n₁ →
      qDeriv q (fun z' ↦ qDeriv q (fun y' ↦ F y' z') (β * q ^ n₁)) (β * q ^ n₂) =
        f ![β * q ^ n₁, β * q ^ n₂]) :
    IsMultivariateQContinuousOn q β P ![X₁, X₂] f := by
  refine isMultivariateQContinuousOn_of_singleton_grid hq0 hq1 hβ hXm hsupp
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have heq : (fun i : Fin 2 ↦ β * q ^ (n i)) = ![β * q ^ (n 0), β * q ^ (n 1)] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; exact hf_nn (n 0) (n 1)
  have heq : (fun i : Fin 2 ↦ β * q ^ (n i)) = ![β * q ^ (n 0), β * q ^ (n 1)] := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  have hprod : (∏ i : Fin 2, (1 - q) * β * q ^ (n i)) =
      ((1 - q) * (β * q ^ (n 0))) * ((1 - q) * (β * q ^ (n 1))) := by
    rw [Fin.prod_univ_two]; ring
  have hevent : {ω | ∀ i : Fin 2, ![X₁, X₂] i ω = β * q ^ (n i)} =
      {ω | X₁ ω = β * q ^ (n 0) ∧ X₂ ω = β * q ^ (n 1)} := by
    ext ω; simp [Fin.forall_fin_two]
  rw [hprod, hevent]
  set n₁ := n 0
  set n₂ := n 1
  set y := β * q ^ n₁
  set z := β * q ^ n₂
  by_cases hgap_le : n₂ + gap ≤ n₁
  · have hX₁m : AEMeasurable X₁ P := (measurable_pi_apply 0).comp_aemeasurable hXm
    have hX₂m : AEMeasurable X₂ P := (measurable_pi_apply 1).comp_aemeasurable hXm
    let A : Set Ω := {ω | X₁ ω ≤ y ∧ X₂ ω ≤ z}
    let B : Set Ω := {ω | X₁ ω ≤ q * y ∧ X₂ ω ≤ z}
    let C : Set Ω := {ω | X₁ ω ≤ y ∧ X₂ ω ≤ q * z}
    let D : Set Ω := {ω | X₁ ω ≤ q * y ∧ X₂ ω ≤ q * z}
    let E : Set Ω := {ω | X₁ ω = y ∧ X₂ ω = z}
    have hB_nm : NullMeasurableSet B P :=
      (hX₁m.nullMeasurableSet_preimage measurableSet_Iic).inter
        (hX₂m.nullMeasurableSet_preimage measurableSet_Iic)
    have hC_nm : NullMeasurableSet C P :=
      (hX₁m.nullMeasurableSet_preimage measurableSet_Iic).inter
        (hX₂m.nullMeasurableSet_preimage measurableSet_Iic)
    have hBA : B ⊆ A := fun ω hω ↦ ⟨hω.1.trans (mul_le_of_le_one_left
      (mul_pos hβ (pow_pos hq0 _)).le hq1.le), hω.2⟩
    have hCA : C ⊆ A := fun ω hω ↦ ⟨hω.1, hω.2.trans (mul_le_of_le_one_left
      (mul_pos hβ (pow_pos hq0 _)).le hq1.le)⟩
    have hBC_A : B ∪ C ⊆ A := Set.union_subset hBA hCA
    have hBC_inter : B ∩ C = D := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, C, D]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, (mul_le_of_le_one_left
        (mul_pos hβ (pow_pos hq0 _)).le hq1.le).trans' h.2⟩, ⟨(mul_le_of_le_one_left
        (mul_pos hβ (pow_pos hq0 _)).le hq1.le).trans' h.1, h.2⟩⟩⟩
    have hae_grid : ∀ᵐ ω ∂P, ∃ m₁ m₂ : ℕ, X₁ ω = β * q ^ m₁ ∧ X₂ ω = β * q ^ m₂ := by
      have hGc_pre : P ((fun ω i ↦ ![X₁, X₂] i ω) ⁻¹'
          (Set.range fun m : Fin 2 → ℕ ↦ fun i ↦ β * q ^ (m i))ᶜ) = 0 := by
        rwa [← Measure.map_apply_of_aemeasurable hXm
          (Set.countable_range _).measurableSet.compl]
      filter_upwards [ae_iff.mpr hGc_pre] with ω hω
      obtain ⟨m, hm⟩ := hω
      exact ⟨m 0, m 1, (congrFun hm 0).symm, (congrFun hm 1).symm⟩
    have hE_congr : P.real E = P.real (A \ (B ∪ C)) := by
      refine measureReal_congr ?_
      filter_upwards [hae_grid] with ω ⟨m₁, m₂, hm₁, hm₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, E, A, B, C, hm₁, hm₂]
      constructor
      · rintro ⟨h1, h2⟩
        have hlt1 : q * y < β * q ^ m₁ := h1 ▸ mul_lt_of_lt_one_left
          (mul_pos hβ (pow_pos hq0 _)) hq1
        have hlt2 : q * z < β * q ^ m₂ := h2 ▸ mul_lt_of_lt_one_left
          (mul_pos hβ (pow_pos hq0 _)) hq1
        exact ⟨⟨h1.le, h2.le⟩, fun h ↦ by
          rcases h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hlt1.not_ge h'
          · exact hlt2.not_ge h'⟩
      · rintro ⟨⟨h1y, h2z⟩, hnot⟩
        have hm₁_ge : n₁ ≤ m₁ := (grid_strictAnti_biv hq0 hq1 hβ).le_iff_ge.mp h1y
        have hm₂_ge : n₂ ≤ m₂ := (grid_strictAnti_biv hq0 hq1 hβ).le_iff_ge.mp h2z
        have hnotB : ¬ (β * q ^ m₁ ≤ q * y) := fun h ↦ hnot (Or.inl ⟨h, h2z⟩)
        have hnotC : ¬ (β * q ^ m₂ ≤ q * z) := fun h ↦ hnot (Or.inr ⟨h1y, h⟩)
        have hm₁_lt : m₁ < n₁ + 1 := by
          rw [show q * y = β * q ^ (n₁ + 1) by dsimp [y]; rw [pow_succ']; ring] at hnotB
          exact not_le.mp fun h ↦ hnotB ((grid_strictAnti_biv hq0 hq1 hβ).antitone h)
        have hm₂_lt : m₂ < n₂ + 1 := by
          rw [show q * z = β * q ^ (n₂ + 1) by dsimp [z]; rw [pow_succ']; ring] at hnotC
          exact not_le.mp fun h ↦ hnotC ((grid_strictAnti_biv hq0 hq1 hβ).antitone h)
        have hm₁_eq : m₁ = n₁ := by omega
        have hm₂_eq : m₂ = n₂ := by omega
        exact ⟨by simp [hm₁_eq, y], by simp [hm₂_eq, z]⟩
    have hdiff_eq : P.real (A \ (B ∪ C)) = P.real A - P.real (B ∪ C) := by
      have hdisj_sdiff : Disjoint (A \ (B ∪ C)) (B ∪ C) := disjoint_sdiff_self_left
      have hu_sdiff : (A \ (B ∪ C)) ∪ (B ∪ C) = A := Set.sdiff_union_of_subset hBC_A
      have h_eq := measureReal_union₀ (hB_nm.union hC_nm) hdisj_sdiff.aedisjoint
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [hu_sdiff] at h_eq
      linarith
    have hunion_eq : P.real (B ∪ C) + P.real D = P.real B + P.real C := by
      rw [← hBC_inter]
      exact measureReal_union_add_inter₀ hC_nm (measure_ne_top _ _) (measure_ne_top _ _)
    have hqy : q * y = β * q ^ (n₁ + 1) := by dsimp [y]; rw [pow_succ']; ring
    have hqz : q * z = β * q ^ (n₂ + 1) := by dsimp [z]; rw [pow_succ']; ring
    have hA_val : P.real A = F y z := hF n₁ n₂ (by omega)
    have hB_val : P.real B = F (q * y) z := by
      dsimp [B]; rw [hqy, hF (n₁ + 1) n₂ (by omega)]
    have hC_val : P.real C = F y (q * z) := by
      dsimp [C]; rw [hqz, hF n₁ (n₂ + 1) (by omega)]
    have hD_val : P.real D = F (q * y) (q * z) := by
      dsimp [D]; rw [hqy, hqz, hF (n₁ + 1) (n₂ + 1) (by omega)]
    have hd_val := hd n₁ n₂ hgap_le
    have hq_exp : ((1 - q) * y) * ((1 - q) * z) *
        qDeriv q (fun z' ↦ qDeriv q (fun y' ↦ F y' z') y) z =
        F y z - F (q * y) z - F y (q * z) + F (q * y) (q * z) := by
      have hz0 : z ≠ 0 := (mul_pos hβ (pow_pos hq0 _)).ne'
      have hy0 : y ≠ 0 := (mul_pos hβ (pow_pos hq0 _)).ne'
      have hz_ne : (1 - q) * z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1.ne') hz0
      have hy_ne : (1 - q) * y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1.ne') hy0
      rw [qDeriv_of_ne_zero hz0, qDeriv_of_ne_zero hy0, qDeriv_of_ne_zero hy0]
      calc ((1 - q) * y) * ((1 - q) * z) *
            (((F y z - F (q * y) z) / ((1 - q) * y) -
              (F y (q * z) - F (q * y) (q * z)) / ((1 - q) * y)) / ((1 - q) * z))
          = ((1 - q) * y) * (((F y z - F (q * y) z) / ((1 - q) * y)) -
              ((F y (q * z) - F (q * y) (q * z)) / ((1 - q) * y))) := by
            rw [mul_assoc, mul_div_cancel₀ _ hz_ne]
        _ = ((1 - q) * y) * (((F y z - F (q * y) z) -
              (F y (q * z) - F (q * y) (q * z))) / ((1 - q) * y)) := by
            rw [← sub_div]
        _ = (F y z - F (q * y) z) - (F y (q * z) - F (q * y) (q * z)) :=
            mul_div_cancel₀ _ hy_ne
        _ = F y z - F (q * y) z - F y (q * z) + F (q * y) (q * z) := by ring
    rw [hE_congr, hdiff_eq, ← hd_val]
    linarith [hunion_eq, hA_val, hB_val, hC_val, hD_val, hq_exp]
  · have hae_ne : ∀ᵐ ω ∂P, ¬ (X₁ ω = y ∧ X₂ ω = z) := by
      filter_upwards [hsupp_ord] with ω hω
      rintro ⟨h1, h2⟩
      rw [h1, h2] at hω
      have hpow : q ^ gap * (β * q ^ n₂) = β * q ^ (n₂ + gap) := by rw [pow_add]; ring
      rw [hpow] at hω
      exact hgap_le ((grid_strictAnti_biv hq0 hq1 hβ).le_iff_ge.mp hω)
    have hzero_ev : P {ω | X₁ ω = y ∧ X₂ ω = z} = 0 := by
      simpa only [not_not] using ae_iff.mp hae_ne
    rw [measureReal_def, hzero_ev, ENNReal.toReal_zero, hf_zero n₁ n₂ hgap_le, mul_zero]

end BivariateGridHelpers

/-! ### Bivariate marginal laws from `qUniformJointOrderClosedQDensity` (Theorems 3.6 & 3.8) -/

section BivariateOrderLaws

/-- Supported bivariate joint $q$-density of $(Y_{(1)}, Y_{(\nu)})$ equal to
`qUniformMinMaxQDensity q t ν y z` on `y ≤ q ^ (ν - 1) * z` and `0` elsewhere. -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformMinMaxSupportQDensity (q t : ℝ) (ν : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if x 0 ≤ q ^ (ν - 1) * x 1 then qUniformMinMaxQDensity q t ν (x 0) (x 1) else 0

/-- Unfolding identity for `Papers.arxiv_2311_12634.qUniformMinMaxSupportQDensity`. -/
theorem qUniformMinMaxSupportQDensity_def (q t : ℝ) (ν : ℕ) (x : Fin 2 → ℝ) :
    qUniformMinMaxSupportQDensity q t ν x =
      if x 0 ≤ q ^ (ν - 1) * x 1 then qUniformMinMaxQDensity q t ν (x 0) (x 1) else 0 :=
  rfl

/-- Supported bivariate joint $q$-density of $(Y_{(k)}, Y_{(r)})$ equal to
`qUniformKRQDensity q t ν k r y z` on `y ≤ q ^ (r - k) * z` and `0` elsewhere. -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformKRSupportQDensity (q t : ℝ) (ν k r : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if x 0 ≤ q ^ (r - k) * x 1 then qUniformKRQDensity q t ν k r (x 0) (x 1) else 0

/-- Unfolding identity for `Papers.arxiv_2311_12634.qUniformKRSupportQDensity`. -/
theorem qUniformKRSupportQDensity_def (q t : ℝ) (ν k r : ℕ) (x : Fin 2 → ℝ) :
    qUniformKRSupportQDensity q t ν k r x =
      if x 0 ≤ q ^ (r - k) * x 1 then qUniformKRQDensity q t ν k r (x 0) (x 1) else 0 :=
  rfl

private lemma finset_Ico_sum_powersetCard_qPow {q : ℝ} (a m₂ m₁ : ℕ) (hm : m₂ ≤ m₁) :
    (∑ A ∈ (Finset.Ico m₂ m₁).powersetCard a, q ^ (∑ x ∈ A, x)) =
      q ^ (a * m₂) * (q ^ (a.choose 2) * QAnalogue.qBinom q (m₁ - m₂) a) := by
  have hbij : (∑ A ∈ (Finset.Ico m₂ m₁).powersetCard a, q ^ (∑ x ∈ A, x)) =
      ∑ B ∈ (Finset.range (m₁ - m₂)).powersetCard a, q ^ (a * m₂ + ∑ x ∈ B, x) := by
    refine Finset.sum_bij (fun A _ ↦ A.image (· - m₂)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powersetCard] at hA ⊢
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy_ico := Finset.mem_Ico.mp (hA.1 hy)
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn, hA.2]
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := Finset.mem_Ico.mp (hA.1 hx)
        have hy' := Finset.mem_Ico.mp (hA.1 hy)
        omega
    · intro A₁ hA₁ A₂ hA₂ heq
      ext x
      have h1 : x ∈ A₁ → x - m₂ ∈ A₂.image (· - m₂) := fun hx ↦
        heq ▸ Finset.mem_image_of_mem _ hx
      have h2 : x ∈ A₂ → x - m₂ ∈ A₁.image (· - m₂) := fun hx ↦
        heq.symm ▸ Finset.mem_image_of_mem _ hx
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h1 hx)
        have hx' := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hA₁).1 hx)
        have hy' := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hA₂).1 hy)
        rwa [show x = y by omega]
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h2 hx)
        have hx' := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hA₂).1 hx)
        have hy' := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hA₁).1 hy)
        rwa [show x = y by omega]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      refine ⟨B.image (· + m₂), Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hy_lt := Finset.mem_range.mp (hB.1 hy)
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by omega⟩
      · rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), hB.2]
      · rw [Finset.image_image]
        ext x
        simp only [Finset.mem_image, Function.comp_apply, Nat.add_sub_cancel]
        exact ⟨fun ⟨y, hy, heq⟩ ↦ heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · intro A hA
      have hsub := (Finset.mem_powersetCard.mp hA).1
      have hcard := (Finset.mem_powersetCard.mp hA).2
      have hsum : ∑ x ∈ A.image (· - m₂), x = ∑ x ∈ A, (x - m₂) := by
        refine Finset.sum_image fun x hx y hy hxy ↦ ?_
        have hx' := Finset.mem_Ico.mp (hsub hx)
        have hy' := Finset.mem_Ico.mp (hsub hy)
        omega
      rw [hsum]
      have hsum_add : a * m₂ + ∑ x ∈ A, (x - m₂) = ∑ x ∈ A, x := by
        calc a * m₂ + ∑ x ∈ A, (x - m₂)
            = (∑ _x ∈ A, m₂) + ∑ x ∈ A, (x - m₂) := by
              rw [Finset.sum_const, hcard, smul_eq_mul]
          _ = ∑ x ∈ A, (m₂ + (x - m₂)) := (Finset.sum_add_distrib).symm
          _ = ∑ x ∈ A, x := Finset.sum_congr rfl fun x hx ↦
              Nat.add_sub_cancel' (Finset.mem_Ico.mp (hsub hx)).1
      rw [hsum_add]
  rw [hbij]
  simp_rw [pow_add, ← Finset.mul_sum, sum_range_powersetCard_qPow a (m₁ - m₂)]

/-- Bivariate extreme marginal CDF from `qUniformJointOrderClosedQDensity`: matches
`qUniformMinMaxCDF` on all grid pairs `m₂ ≤ m₁` (`Vamvakari.tex` Theorem 3.6). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_cdf_minMax {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hν : 2 ≤ ν) {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) :
    P.real {ω | Y ⟨0, by omega⟩ ω ≤ t * q ^ m₁ ∧ Y ⟨ν - 1, by omega⟩ ω ≤ t * q ^ m₂} =
      qUniformMinMaxCDF q t ν (t * q ^ m₁) (t * q ^ m₂) := by
  classical
  let i₀ : Fin ν := ⟨0, by omega⟩
  let i₁ : Fin ν := ⟨ν - 1, by omega⟩
  have hY₀m : AEMeasurable (Y i₀) P := (measurable_pi_apply i₀).comp_aemeasurable hY.1
  have hY₁m : AEMeasurable (Y i₁) P := (measurable_pi_apply i₁).comp_aemeasurable hY.1
  have hm2 : NullMeasurableSet {ω | t * q ^ m₁ < Y i₀ ω ∧ Y i₁ ω ≤ t * q ^ m₂} P :=
    (hY₀m.nullMeasurableSet_preimage measurableSet_Ioi).inter
      (hY₁m.nullMeasurableSet_preimage measurableSet_Iic)
  have hsplit : P.real {ω | Y i₀ ω ≤ t * q ^ m₁ ∧ Y i₁ ω ≤ t * q ^ m₂} =
      P.real {ω | Y i₁ ω ≤ t * q ^ m₂} -
        P.real {ω | t * q ^ m₁ < Y i₀ ω ∧ Y i₁ ω ≤ t * q ^ m₂} := by
    have hdisj : Disjoint {ω | Y i₀ ω ≤ t * q ^ m₁ ∧ Y i₁ ω ≤ t * q ^ m₂}
        {ω | t * q ^ m₁ < Y i₀ ω ∧ Y i₁ ω ≤ t * q ^ m₂} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact h2.1.not_ge h1.1
    have hu : {ω | Y i₁ ω ≤ t * q ^ m₂} =
        {ω | Y i₀ ω ≤ t * q ^ m₁ ∧ Y i₁ ω ≤ t * q ^ m₂} ∪
          {ω | t * q ^ m₁ < Y i₀ ω ∧ Y i₁ ω ≤ t * q ^ m₂} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        by_cases h0 : Y i₀ ω ≤ t * q ^ m₁
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨not_le.mp h0, h⟩
      · rintro (h | h) <;> exact h.2
    have hunion := measureReal_union₀ hm2 hdisj.aedisjoint
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← hu] at hunion
    linarith
  have hmax := hY.qUniformJointOrder_cdf_max hq0 hq1 ht (by omega) m₂
  have hR_meas : MeasurableSet {x : Fin ν → ℝ | t * q ^ m₁ < x i₀ ∧ x i₁ ≤ t * q ^ m₂} :=
    ((measurable_pi_apply i₀) measurableSet_Ioi).inter
      ((measurable_pi_apply i₁) measurableSet_Iic)
  have hchar : ∀ S : {S : Finset ℕ // S.card = ν},
      (t * q ^ m₁ < t * q ^ (finsetToDescFun S i₀) ∧
          t * q ^ (finsetToDescFun S i₁) ≤ t * q ^ m₂) ↔
        S.1 ⊆ Finset.Ico m₂ m₁ := by
    intro S
    rw [(grid_strictAnti_biv hq0 hq1 ht).lt_iff_gt,
      (grid_strictAnti_biv hq0 hq1 ht).le_iff_ge]
    constructor
    · rintro ⟨hlt0, hge1⟩ x hxS
      rw [← image_finsetToDescFun S] at hxS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxS
      have hj0 : i₀ ≤ j := Fin.le_def.mpr (Nat.zero_le j.1)
      have hj1 : j ≤ i₁ := Fin.le_def.mpr (by dsimp [i₁]; omega)
      exact Finset.mem_Ico.mpr
        ⟨hge1.trans ((strictAnti_finsetToDescFun S).antitone hj1),
         lt_of_le_of_lt ((strictAnti_finsetToDescFun S).antitone hj0) hlt0⟩
    · intro hsub
      have hm0_mem : finsetToDescFun S i₀ ∈ S.1 := by
        rw [← image_finsetToDescFun S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hm1_mem : finsetToDescFun S i₁ ∈ S.1 := by
        rw [← image_finsetToDescFun S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨(Finset.mem_Ico.mp (hsub hm0_mem)).2, (Finset.mem_Ico.mp (hsub hm1_mem)).1⟩
  have htsum_sub : (∑' S : {S : Finset ℕ // S.card = ν},
        if t * q ^ m₁ < t * q ^ (finsetToDescFun S i₀) ∧
            t * q ^ (finsetToDescFun S i₁) ≤ t * q ^ m₂ then
          q ^ (∑ x ∈ S.1, x) else 0) =
      ∑ A ∈ (Finset.Ico m₂ m₁).powersetCard ν, q ^ (∑ x ∈ A, x) := by
    let emb : ↥((Finset.Ico m₂ m₁).powersetCard ν) ↪ {S : Finset ℕ // S.card = ν} :=
      ⟨fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
       fun _ _ h ↦ Subtype.ext (congrArg (fun S : {S : Finset ℕ // S.card = ν} ↦ S.1) h)⟩
    let T : Finset {S : Finset ℕ // S.card = ν} :=
      ((Finset.Ico m₂ m₁).powersetCard ν).attach.map emb
    rw [tsum_eq_sum (s := T)]
    · rw [Finset.sum_map]
      have hterm : ∀ A ∈ ((Finset.Ico m₂ m₁).powersetCard ν).attach,
          (if t * q ^ m₁ < t * q ^ (finsetToDescFun (emb A) i₀)
              ∧ t * q ^ (finsetToDescFun (emb A) i₁) ≤ t * q ^ m₂
            then q ^ (∑ x ∈ (emb A).1, x) else 0) = q ^ (∑ x ∈ A.1, x) := fun A _ ↦ by
        have hcond : t * q ^ m₁ < t * q ^ (finsetToDescFun (emb A) i₀) ∧
            t * q ^ (finsetToDescFun (emb A) i₁) ≤ t * q ^ m₂ :=
          (hchar (emb A)).mpr (Finset.mem_powersetCard.mp A.2).1
        rw [ite_eq_left hcond]; rfl
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_attach ((Finset.Ico m₂ m₁).powersetCard ν) (fun A ↦ q ^ (∑ x ∈ A, x))
    · intro S hST
      by_cases hcond : t * q ^ m₁ < t * q ^ (finsetToDescFun S i₀) ∧
          t * q ^ (finsetToDescFun S i₁) ≤ t * q ^ m₂
      · exfalso; apply hST
        have hmem : S.1 ∈ (Finset.Ico m₂ m₁).powersetCard ν :=
          Finset.mem_powersetCard.mpr ⟨(hchar S).mp hcond, S.2⟩
        exact Finset.mem_map.mpr ⟨⟨S.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · simp [hcond]
  rw [hsplit, hmax, hY.qUniformJointOrder_measureReal_eq_tsum hq0 hq1 ht hR_meas]
  dsimp only
  trans (qUniformMaxCDF t ν (t * q ^ m₂) -
      QAnalogue.qFactorial q ν * (1 - q) ^ ν / q ^ ν.choose 2 *
        ∑ A ∈ (Finset.Ico m₂ m₁).powersetCard ν, q ^ (∑ x ∈ A, x))
  · congr 2
    convert htsum_sub
  rw [finset_Ico_sum_powersetCard_qPow ν m₂ m₁ hm, qUniformMaxCDF_def, qUniformMinMaxCDF_def]
  have hz_ne : t * q ^ m₂ ≠ 0 := (mul_pos ht (pow_pos hq0 m₂)).ne'
  have hprod_eq := prod_one_sub_qPow_eq_qBinom hq0 hz_ne ν (m₁ - m₂)
  have hprod_simp :
      (∏ i : Fin ν, (1 - (t * q ^ m₂ * q ^ (m₁ - m₂)) / (q ^ (i : ℕ) * (t * q ^ m₂)))) =
      ∏ i : Fin ν, (1 - (t * q ^ m₁) / (q ^ (i : ℕ) * (t * q ^ m₂))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_assoc t (q ^ m₂) (q ^ (m₁ - m₂)), ← pow_add, Nat.add_sub_cancel' hm]
  rw [hprod_simp] at hprod_eq
  have hq_ne : q ^ (ν.choose 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  have ht_ne : t ^ ν ≠ 0 := pow_ne_zero _ ht.ne'
  rw [← hprod_eq, mul_pow (t : ℝ) (q ^ m₂) ν, ← pow_mul q m₂ ν, mul_comm m₂ ν]
  field_simp [hq_ne, ht_ne]

private lemma qUniformMinMaxQDensity_nonneg_of_le {q t y z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hz_pos : 0 < z) {ν : ℕ} (hν : 2 ≤ ν) (hle : y ≤ q ^ (ν - 1) * z) :
    0 ≤ qUniformMinMaxQDensity q t ν y z := by
  rw [qUniformMinMaxQDensity_def]
  have hq1_pos : 0 < q ^ (1 - (ν : ℤ)) := zpow_pos hq0 _
  have hqi1 : 0 ≤ QAnalogue.qInt q ν := (qInt_pos hq0.le (by omega : 0 < ν)).le
  have hqi2 : 0 ≤ QAnalogue.qInt q (ν - 1) := (qInt_pos hq0.le (by omega : 0 < ν - 1)).le
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ ?_)
  have hi : (i : ℕ) + 1 ≤ ν - 1 := by omega
  have hq_le : q ^ (ν - 1) ≤ q ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one hq0.le hq1.le hi
  have hy_le : y ≤ q ^ ((i : ℕ) + 1) * z :=
    hle.trans (mul_le_mul_of_nonneg_right hq_le hz_pos.le)
  exact sub_nonneg.mpr ((div_le_one (mul_pos (pow_pos hq0 _) hz_pos)).mpr hy_le)

/-- Bivariate extreme marginal $q$-continuity from `qUniformJointOrderClosedQDensity`: matches
`qUniformMinMaxSupportQDensity` (`Vamvakari.tex` Theorem 3.6). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_isMultivariateQContinuousOn_minMax
    {q t : ℝ} {ν : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hν : 2 ≤ ν) :
    IsMultivariateQContinuousOn q t P ![Y ⟨0, by omega⟩, Y ⟨ν - 1, by omega⟩]
      (qUniformMinMaxSupportQDensity q t ν) := by
  let i₀ : Fin ν := ⟨0, by omega⟩
  let i₁ : Fin ν := ⟨ν - 1, by omega⟩
  have hXm : AEMeasurable (fun ω i ↦ ![Y i₀, Y i₁] i ω) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact (measurable_pi_apply i₀).comp_aemeasurable hY.1
    · exact (measurable_pi_apply i₁).comp_aemeasurable hY.1
  have hsupp : (P.map fun ω i ↦ ![Y i₀, Y i₁] i ω)
      (Set.range fun n : Fin 2 → ℕ ↦ fun i ↦ t * q ^ (n i))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hXm (Set.countable_range _).measurableSet.compl]
    refine measure_mono_null ?_ (ae_iff.mp (hY.qUniformJointOrder_ae_range hq0 hq1 ht))
    rintro ω hω ⟨S, hS⟩
    apply hω
    refine ⟨![finsetToDescFun S i₀, finsetToDescFun S i₁], funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hS]
  have hsupp_ord : ∀ᵐ ω ∂P, Y i₀ ω ≤ q ^ (ν - 1) * Y i₁ ω := by
    filter_upwards [hY.qUniformJointOrder_ae_range hq0 hq1 ht] with ω ⟨S, hS⟩
    rw [hS i₀, hS i₁]
    have hdiff : finsetToDescFun S i₁ + (ν - 1) ≤ finsetToDescFun S i₀ := by
      have hmono : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < ν),
          finsetToDescFun S ⟨b, hb⟩ + (b - a) ≤
            finsetToDescFun S ⟨a, Nat.lt_of_le_of_lt hab hb⟩ := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hm1 : finsetToDescFun S ⟨m + 1, hb⟩ < finsetToDescFun S ⟨m, by omega⟩ :=
            strictAnti_finsetToDescFun S (Fin.lt_def.mpr (Nat.lt_succ_self m))
          have := ih (by omega)
          omega
      simpa using hmono 0 (ν - 1) (Nat.zero_le _) (by omega)
    have hpow : t * q ^ (finsetToDescFun S i₀) ≤ t * q ^ (finsetToDescFun S i₁ + (ν - 1)) :=
      (grid_strictAnti_biv hq0 hq1 ht).antitone hdiff
    rwa [pow_add, mul_comm (q ^ _), mul_left_comm] at hpow
  refine isMultivariateQContinuousOn_pair_of_cdf_grid hq0 hq1 ht (gap := ν - 1) (by omega)
    (F := qUniformMinMaxCDF q t ν)
    hXm hsupp hsupp_ord (fun n₁ n₂ ↦ ?_) (fun n₁ n₂ hnot ↦ ?_) (fun n₁ n₂ hm ↦ ?_)
    (fun n₁ n₂ hgap ↦ ?_)
  · by_cases hle : t * q ^ n₁ ≤ q ^ (ν - 1) * (t * q ^ n₂)
    · simp only [qUniformMinMaxSupportQDensity, Matrix.cons_val_zero, Matrix.cons_val_one, hle,
        ite_true]
      exact qUniformMinMaxQDensity_nonneg_of_le hq0 hq1 ht
        (mul_pos ht (pow_pos hq0 _)) hν hle
    · simp only [qUniformMinMaxSupportQDensity, Matrix.cons_val_zero, Matrix.cons_val_one, hle,
        ite_false, le_rfl]
  · have hle_false : ¬ (t * q ^ n₁ ≤ q ^ (ν - 1) * (t * q ^ n₂)) := by
      rw [show q ^ (ν - 1) * (t * q ^ n₂) = t * q ^ (n₂ + (ν - 1)) by rw [pow_add]; ring]
      exact fun h ↦ hnot ((grid_strictAnti_biv hq0 hq1 ht).le_iff_ge.mp h)
    simp [qUniformMinMaxSupportQDensity, hle_false]
  · exact hY.qUniformJointOrder_cdf_minMax hq0 hq1 ht hν hm
  · have hle_true : t * q ^ n₁ ≤ q ^ (ν - 1) * (t * q ^ n₂) := by
      rw [show q ^ (ν - 1) * (t * q ^ n₂) = t * q ^ (n₂ + (ν - 1)) by rw [pow_add]; ring]
      exact (grid_strictAnti_biv hq0 hq1 ht).antitone hgap
    simp only [qUniformMinMaxSupportQDensity, Matrix.cons_val_zero, Matrix.cons_val_one, hle_true,
      ite_true]
    exact qDeriv_qUniformMinMaxCDF hq0 hq1.ne ht.ne'
      (mul_pos ht (pow_pos hq0 n₁)).ne' (mul_pos ht (pow_pos hq0 n₂)).ne' hν

/-- Discrepancy at $\nu = 1$ for Theorem 3.6 (`Vamvakari.tex` line 744): no pair of random
variables `(Y₁, Y₂)` on a probability space can satisfy `IsMultivariateQContinuousOn` with
`qUniformMinMaxSupportQDensity q t 1`, because `qUniformMinMaxSupportQDensity q t 1` vanishes
identically (total Fermat mass `0 ≠ 1`). -/
theorem qUniformMinMaxSupportQDensity_one_impossible {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Fin 2 → Ω → ℝ) :
    ¬ IsMultivariateQContinuousOn q t P Y (qUniformMinMaxSupportQDensity q t 1) := by
  intro hY
  have h1 := hY.lintegral_eq_one hq0 hq1 ht
  have h0 : ∀ x : Fin 2 → ℝ, qUniformMinMaxSupportQDensity q t 1 x = 0 := fun x ↦ by
    simp [qUniformMinMaxSupportQDensity_def]
  simp [h0] at h1

/-- Bivariate $(k, r)$-th marginal CDF from `qUniformJointOrderClosedQDensity`: matches
`qUniformKRCDF` on all grid pairs `m₂ ≤ m₁` (`Vamvakari.tex` Theorem 3.8). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_cdf_kr {q t : ℝ} {ν k r : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (hk1 : 1 ≤ k) (hkr : k < r) (hrν : r ≤ ν) {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) :
    P.real {ω | Y ⟨k - 1, by omega⟩ ω ≤ t * q ^ m₁ ∧ Y ⟨r - 1, by omega⟩ ω ≤ t * q ^ m₂} =
      qUniformKRCDF q t ν k r (t * q ^ m₁) (t * q ^ m₂) := by
  classical
  let ik : Fin ν := ⟨k - 1, by omega⟩
  let ir : Fin ν := ⟨r - 1, by omega⟩
  have hR_meas : MeasurableSet {x : Fin ν → ℝ | x ik ≤ t * q ^ m₁ ∧ x ir ≤ t * q ^ m₂} :=
    ((measurable_pi_apply ik) measurableSet_Iic).inter
      ((measurable_pi_apply ir) measurableSet_Iic)
  rw [hY.qUniformJointOrder_measureReal_eq_tsum hq0 hq1 ht hR_meas]
  have hchar_idx : ∀ (p : ℕ) (_hp1 : 1 ≤ p) (hpν : p ≤ ν) (m : ℕ)
      (S : {S : Finset ℕ // S.card = ν}),
      t * q ^ (finsetToDescFun S ⟨p - 1, by omega⟩) ≤ t * q ^ m ↔
        p ≤ (S.1 \ Finset.range m).card := by
    intro p hp1 hpν m S
    rw [(grid_strictAnti_biv hq0 hq1 ht).le_iff_ge]
    let pidx : Fin ν := ⟨p - 1, by omega⟩
    let hi_set : Finset (Fin ν) := Finset.univ.filter fun j : Fin ν ↦ j.1 < p
    have hhi_card : hi_set.card = p := by
      have hmap : hi_set.image Fin.val = Finset.range p := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, hi_set]
        exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ hj, fun ha ↦ ⟨⟨a, by omega⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective hi_set Fin.val_injective, hmap, Finset.card_range]
    have himg_eq : hi_set.image (finsetToDescFun S) =
        S.1.filter fun x ↦ finsetToDescFun S pidx ≤ x := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hi_set]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← image_finsetToDescFun S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · exact (strictAnti_finsetToDescFun S).antitone (Fin.le_def.mpr (by dsimp [pidx]; omega))
      · rintro ⟨hxS, hxge⟩
        rw [← image_finsetToDescFun S] at hxS
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxS
        refine ⟨j, ?_, rfl⟩
        by_contra hnot
        exact absurd hxge (not_le.mpr
          (strictAnti_finsetToDescFun S (Fin.lt_def.mpr (by dsimp [pidx]; omega))))
    constructor
    · intro hm_le
      have hsub : hi_set.image (finsetToDescFun S) ⊆ S.1 \ Finset.range m := by
        rw [himg_eq]; intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_sdiff.mpr ⟨hx.1, Finset.mem_range.not.mpr (not_lt.mpr (hm_le.trans hx.2))⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (strictAnti_finsetToDescFun S).injective,
        hhi_card] at hcard
    · intro hk_card
      by_contra hlt
      have hlt' : finsetToDescFun S pidx < m := not_le.mp hlt
      have hsub : S.1 \ Finset.range m ⊆ hi_set.image (finsetToDescFun S) := by
        rw [himg_eq]; intro x hx; rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hx
        exact Finset.mem_filter.mpr ⟨hx.1, (hlt'.trans_le hx.2).le⟩
      have hmem_idx : finsetToDescFun S pidx ∈ hi_set.image (finsetToDescFun S) :=
        Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [pidx]; omega⟩)
      have hnot_sdiff : finsetToDescFun S pidx ∉ S.1 \ Finset.range m := by
        simp [Finset.mem_sdiff, Finset.mem_range, hlt']
      have hssub : S.1 \ Finset.range m ⊂ hi_set.image (finsetToDescFun S) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnot_sdiff (heq ▸ hmem_idx)⟩
      have hlt_c := Finset.card_lt_card hssub
      rw [Finset.card_image_of_injective _ (strictAnti_finsetToDescFun S).injective,
        hhi_card] at hlt_c
      omega
  have htsum_split :
      (∑' S : {S : Finset ℕ // S.card = ν},
          if t * q ^ (finsetToDescFun S ik) ≤ t * q ^ m₁ ∧
              t * q ^ (finsetToDescFun S ir) ≤ t * q ^ m₂ then
            q ^ (∑ x ∈ S.1, x) else 0) =
        ∑ j ∈ Finset.Icc r ν, ∑ s ∈ Finset.Icc k j,
          (q ^ (s * m₁) *
              ((∑ A ∈ (Finset.range m₂).powersetCard (ν - j), q ^ (∑ a ∈ A, a)) *
                (∑ B ∈ (Finset.Ico m₂ m₁).powersetCard (j - s), q ^ (∑ b ∈ B, b)))) *
            ∑' C : {T : Finset ℕ // T.card = s}, q ^ (∑ c ∈ C.1, c) := by
    have hcongr : (∑' S : {S : Finset ℕ // S.card = ν},
          if t * q ^ (finsetToDescFun S ik) ≤ t * q ^ m₁ ∧
              t * q ^ (finsetToDescFun S ir) ≤ t * q ^ m₂ then
            q ^ (∑ x ∈ S.1, x) else 0) =
        ∑' S : {S : Finset ℕ // S.card = ν},
          ∑ p ∈ (Finset.Icc r ν).sigma (fun j ↦ Finset.Icc k j),
            if (S.1 \ Finset.range m₂).card = p.1 ∧ (S.1 \ Finset.range m₁).card = p.2 then
              q ^ (∑ x ∈ S.1, x) else 0 := by
      refine tsum_congr fun S ↦ ?_
      dsimp only [ik, ir]
      simp only [hchar_idx k hk1 (by omega) m₁ S, hchar_idx r (by omega) hrν m₂ S]
      have hs_le_j : (S.1 \ Finset.range m₁).card ≤ (S.1 \ Finset.range m₂).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.range_mono hm))
      have hj_le_ν : (S.1 \ Finset.range m₂).card ≤ ν :=
        (Finset.card_le_card Finset.sdiff_subset).trans S.2.le
      by_cases hcond : k ≤ (S.1 \ Finset.range m₁).card ∧ r ≤ (S.1 \ Finset.range m₂).card
      · simp only [hcond]
        let p₀ : Σ _j : ℕ, ℕ := ⟨(S.1 \ Finset.range m₂).card, (S.1 \ Finset.range m₁).card⟩
        have hp₀ : p₀ ∈ (Finset.Icc r ν).sigma (fun j ↦ Finset.Icc k j) :=
          Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.2, hj_le_ν⟩,
            Finset.mem_Icc.mpr ⟨hcond.1, hs_le_j⟩⟩
        rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by
            simp only [ite_eq_right_iff]
            rintro ⟨h1, h2⟩; exact absurd (Sigma.ext h1.symm (heq_of_eq h2.symm) : p = p₀) hp)
          (fun hnot ↦ absurd hp₀ hnot)]
        simp [p₀]
      · simp only [hcond, ite_false]
        symm
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp' := Finset.mem_sigma.mp hp
        have h1 := (Finset.mem_Icc.mp hp'.1).1
        have h2 := (Finset.mem_Icc.mp hp'.2).1
        simp only [ite_eq_right_iff]
        rintro ⟨he1, he2⟩
        exact absurd ⟨he2 ▸ h2, he1 ▸ h1⟩ hcond
    have hsumm_p : ∀ p ∈ (Finset.Icc r ν).sigma (fun j ↦ Finset.Icc k j),
        Summable fun S : {S : Finset ℕ // S.card = ν} ↦
          if (S.1 \ Finset.range m₂).card = p.1 ∧ (S.1 \ Finset.range m₁).card = p.2 then
            q ^ (∑ x ∈ S.1, x) else 0 := fun p _ ↦
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun S ↦ by
          by_cases hS :
              (S.1 \ Finset.range m₂).card = p.1 ∧ (S.1 \ Finset.range m₁).card = p.2
          · simp [hS]
          · simp [hS, pow_nonneg hq0.le])
        (summable_finset_card_pow_sum hq0 hq1 ν)
    rw [hcongr, Summable.tsum_finsetSum hsumm_p, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have hjν : j ≤ ν := (Finset.mem_Icc.mp hj).2
    have hsj : s ≤ j := (Finset.mem_Icc.mp hs).2
    let e : {S : {S : Finset ℕ // S.card = ν} //
          (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s} ≃
        ((Finset.range m₂).powersetCard (ν - j) × (Finset.Ico m₂ m₁).powersetCard (j - s) ×
          {T : Finset ℕ // T.card = s}) :=
      { toFun := fun ⟨S, hS⟩ ↦
          (⟨S.1 ∩ Finset.range m₂, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by
            have := Finset.card_sdiff_add_card_inter S.1 (Finset.range m₂)
            rw [hS.1, S.2] at this; omega⟩⟩,
           ⟨S.1 ∩ Finset.Ico m₂ m₁, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by
            have hpart : S.1 \ Finset.range m₂ =
                (S.1 ∩ Finset.Ico m₂ m₁) ∪ (S.1 \ Finset.range m₁) := by
              ext x
              by_cases hx : x ∈ S.1 <;>
                simp [hx, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
                  Finset.mem_Ico, Finset.mem_range]
              omega
            have hdisj : Disjoint (S.1 ∩ Finset.Ico m₂ m₁) (S.1 \ Finset.range m₁) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rw [Finset.mem_inter, Finset.mem_Ico] at hx1
              rw [Finset.mem_sdiff, Finset.mem_range] at hx2
              exact hx2.2 hx1.2.2
            have hc := congrArg Finset.card hpart
            rw [Finset.card_union_of_disjoint hdisj, hS.1, hS.2] at hc
            omega⟩⟩,
           ⟨(S.1 \ Finset.range m₁).image (· - m₁), by
            rw [Finset.card_image_of_injOn, hS.2]
            intro a ha b hb hab
            dsimp only at hab
            have ha' : m₁ ≤ a := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp ha).2)
            have hb' : m₁ ≤ b := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hb).2)
            omega⟩)
        invFun := fun ⟨A, B, C⟩ ↦
          ⟨⟨A.1 ∪ B.1 ∪ C.1.image (· + m₁), by
            have hdisjAB : Disjoint A.1 B.1 := by
              rw [Finset.disjoint_left]; intro x hxA hxB
              have hx1 := Finset.mem_range.mp ((Finset.mem_powersetCard.mp A.2).1 hxA)
              have hx2 := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp B.2).1 hxB)
              omega
            have hdisjABC : Disjoint (A.1 ∪ B.1) (C.1.image (· + m₁)) := by
              rw [Finset.disjoint_left]; intro x hxAB hxC
              obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hxC
              rcases Finset.mem_union.mp hxAB with hxA | hxB
              · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp A.2).1 hxA); omega
              · have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp B.2).1 hxB); omega
            rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB,
              (Finset.mem_powersetCard.mp A.2).2, (Finset.mem_powersetCard.mp B.2).2,
              Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h), C.2]
            omega⟩, by
            have hs1 : (A.1 ∪ B.1 ∪ C.1.image (· + m₁)) \ Finset.range m₂ =
                B.1 ∪ C.1.image (· + m₁) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_range,
                not_lt]
              constructor
              · rintro ⟨((hxA | hxB) | ⟨c, hc, rfl⟩), hxm⟩
                · exact absurd (Finset.mem_range.mp ((Finset.mem_powersetCard.mp A.2).1 hxA))
                    (not_lt.mpr hxm)
                · exact Or.inl hxB
                · exact Or.inr ⟨c, hc, rfl⟩
              · rintro (hxB | ⟨c, hc, rfl⟩)
                · exact ⟨Or.inl (Or.inr hxB),
                    (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp B.2).1 hxB)).1⟩
                · exact ⟨Or.inr ⟨c, hc, rfl⟩, by omega⟩
            have hs2 : (A.1 ∪ B.1 ∪ C.1.image (· + m₁)) \ Finset.range m₁ =
                C.1.image (· + m₁) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_range,
                not_lt]
              constructor
              · rintro ⟨((hxA | hxB) | ⟨c, hc, rfl⟩), hxm⟩
                · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp A.2).1 hxA); omega
                · have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp B.2).1 hxB); omega
                · exact ⟨c, hc, rfl⟩
              · rintro ⟨c, hc, rfl⟩
                exact ⟨Or.inr ⟨c, hc, rfl⟩, Nat.le_add_left m₁ c⟩
            have hdisjBC : Disjoint B.1 (C.1.image (· + m₁)) := by
              rw [Finset.disjoint_left]; intro x hxB hxC
              obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hxC
              have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp B.2).1 hxB); omega
            rw [hs1, hs2, Finset.card_union_of_disjoint hdisjBC,
              (Finset.mem_powersetCard.mp B.2).2,
              Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h), C.2]
            exact ⟨by omega, rfl⟩⟩
        left_inv := fun ⟨⟨S, _⟩, _⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp; ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Ico, Finset.mem_range,
            Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨_, ⟨⟨c, ⟨hxS, hcm⟩, rfl⟩, rfl⟩⟩)
            · exact hxS
            · exact hxS
            · rwa [Nat.sub_add_cancel (not_lt.mp hcm)]
          · intro hxS
            by_cases h2 : x < m₂
            · exact Or.inl (Or.inl ⟨hxS, h2⟩)
            · by_cases h1 : x < m₁
              · exact Or.inl (Or.inr ⟨hxS, ⟨not_lt.mp h2, h1⟩⟩)
              · exact Or.inr ⟨x - m₁, ⟨x, ⟨hxS, h1⟩, rfl⟩, Nat.sub_add_cancel (not_lt.mp h1)⟩
        right_inv := fun ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩ ↦ by
          apply Prod.ext
          · apply Subtype.ext; dsimp; ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨((hxA | hxB) | ⟨c, _, rfl⟩), hxm⟩
              · exact hxA
              · have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hB).1 hxB); omega
              · omega
            · intro hxA
              exact ⟨Or.inl (Or.inl hxA),
                Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hxA)⟩
          · apply Prod.ext
            · apply Subtype.ext; dsimp; ext x
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
              constructor
              · rintro ⟨((hxA | hxB) | ⟨c, _, rfl⟩), ⟨hx2, hx1⟩⟩
                · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hxA); omega
                · exact hxB
                · omega
              · intro hxB
                exact ⟨Or.inl (Or.inr hxB),
                  Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hB).1 hxB)⟩
            · apply Subtype.ext; dsimp; ext x
              simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, Finset.mem_range,
                not_lt]
              constructor
              · rintro ⟨y, ⟨((hyA | hyB) | ⟨c, hc, hyc⟩), hym⟩, hyy⟩
                · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hyA); omega
                · have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hB).1 hyB); omega
                · rw [← hyy, ← hyc, Nat.add_sub_cancel]
                  exact hc
              · intro hxC
                exact ⟨x + m₁, ⟨Or.inr ⟨x, hxC, rfl⟩, Nat.le_add_left m₁ x⟩,
                  Nat.add_sub_cancel x m₁⟩ }
    have hsum_sub : (∑' S : {S : Finset ℕ // S.card = ν},
          if (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s then
            q ^ (∑ x ∈ S.1, x) else 0) =
        ∑' S : {S : {S : Finset ℕ // S.card = ν} //
            (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s},
          q ^ (∑ x ∈ S.1.1, x) := by
      symm
      let eqv : {S : {S : Finset ℕ // S.card = ν} //
            (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s} ≃
          ↑{S : {S : Finset ℕ // S.card = ν} |
            (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s} :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      change (∑' S : {S : {S : Finset ℕ // S.card = ν} //
            (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s},
          q ^ (∑ x ∈ (eqv S).1.1, x)) = _
      rw [eqv.tsum_eq
        (fun c : ↑{S : {S : Finset ℕ // S.card = ν} |
            (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s} ↦
          q ^ (∑ x ∈ c.1.1, x)),
        tsum_subtype
          {S : {S : Finset ℕ // S.card = ν} |
            (S.1 \ Finset.range m₂).card = j ∧ (S.1 \ Finset.range m₁).card = s}
          (fun S ↦ q ^ (∑ x ∈ S.1, x))]
      refine tsum_congr fun S ↦ ?_
      simp [Set.indicator_apply]
    rw [hsum_sub, ← e.symm.tsum_eq]
    have hpow_eq : ∀ p : (Finset.range m₂).powersetCard (ν - j) ×
          (Finset.Ico m₂ m₁).powersetCard (j - s) × {T : Finset ℕ // T.card = s},
        q ^ (∑ x ∈ (e.symm p).1.1, x) =
          (q ^ (s * m₁) * (q ^ (∑ a ∈ p.1.1, a) * q ^ (∑ b ∈ p.2.1.1, b))) *
            q ^ (∑ c ∈ p.2.2.1, c) := by
      rintro ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩
      change q ^ (∑ x ∈ A ∪ B ∪ C.image (· + m₁), x) = _
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hxA)
        have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hB).1 hxB); omega
      have hdisjABC : Disjoint (A ∪ B) (C.image (· + m₁)) := by
        rw [Finset.disjoint_left]; intro x hxAB hxC
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hxC
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hxA); omega
        · have := Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hB).1 hxB); omega
      rw [Finset.sum_union hdisjABC, Finset.sum_union hdisjAB,
        Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h),
        Finset.sum_add_distrib, Finset.sum_const, hC, smul_eq_mul, pow_add, pow_add]
      dsimp only
      ring
    simp_rw [hpow_eq]
    let α : (Finset.range m₂).powersetCard (ν - j) ×
        (Finset.Ico m₂ m₁).powersetCard (j - s) → ℝ :=
      fun q_p ↦ q ^ (s * m₁) * (q ^ (∑ a ∈ q_p.1.1, a) * q ^ (∑ b ∈ q_p.2.1, b))
    have hsumm_AB : Summable α := Summable.of_finite
    have hsumm_C : Summable fun C : {T : Finset ℕ // T.card = s} ↦ q ^ (∑ c ∈ C.1, c) :=
      summable_finset_card_pow_sum hq0 hq1 s
    have hprod := tsum_mul_tsum_of_summable_norm (hsumm_AB.norm) (hsumm_C.norm)
    rw [← (Equiv.prodAssoc _ _ _).tsum_eq]
    change (∑' p : ((Finset.range m₂).powersetCard (ν - j) ×
          (Finset.Ico m₂ m₁).powersetCard (j - s)) × {T : Finset ℕ // T.card = s},
        α p.1 * q ^ (∑ c ∈ p.2.1, c)) = _
    rw [← hprod, tsum_fintype, Fintype.sum_prod_type]
    congr 1
    simp only [α, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort ((Finset.range m₂).powersetCard (ν - j))
      (fun A ↦ q ^ (∑ a ∈ A, a) *
        ∑ B : ↥((Finset.Ico m₂ m₁).powersetCard (j - s)), q ^ (∑ b ∈ B.1, b))]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    exact Finset.sum_coe_sort _ (fun B ↦ q ^ (∑ b ∈ B, b))
  dsimp only
  trans (QAnalogue.qFactorial q ν * (1 - q) ^ ν / q ^ ν.choose 2 *
      ∑ j ∈ Finset.Icc r ν, ∑ s ∈ Finset.Icc k j,
        (q ^ (s * m₁) *
            ((∑ A ∈ (Finset.range m₂).powersetCard (ν - j), q ^ (∑ a ∈ A, a)) *
              (∑ B ∈ (Finset.Ico m₂ m₁).powersetCard (j - s), q ^ (∑ b ∈ B, b)))) *
          ∑' C : {T : Finset ℕ // T.card = s}, q ^ (∑ c ∈ C.1, c))
  · congr 1
    convert htsum_split
  rw [Finset.mul_sum, qUniformKRCDF_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hjν : j ≤ ν := (Finset.mem_Icc.mp hj).2
  have hsj : s ≤ j := (Finset.mem_Icc.mp hs).2
  rw [tsum_finset_card_pow_sum hq0 hq1 s, sum_range_powersetCard_qPow (ν - j) m₂,
    finset_Ico_sum_powersetCard_qPow (j - s) m₂ m₁ hm]
  have h1q : (1 - q) ^ ν = (1 - q) ^ s * (1 - q) ^ (j - s) * (1 - q) ^ (ν - j) := by
    rw [← pow_add, ← pow_add, show s + (j - s) + (ν - j) = ν by omega]
  have hch_tot : ν.choose 2 =
      s.choose 2 + (j - s).choose 2 + (ν - j).choose 2 +
        (s * (j - s + (ν - j)) + (j - s) * (ν - j)) := by
    have hs1 : ν = s + (j - s + (ν - j)) := by omega
    conv_lhs => rw [hs1, choose_two_add_eq', choose_two_add_eq']
    omega
  have hfac_prod : QAnalogue.qMultinom q [s, j - s, ν - j] *
      (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (j - s) *
        QAnalogue.qFactorial q (ν - j)) = QAnalogue.qFactorial q ν := by
    have hmul := QAnalogue.qMultinom_mul_prod_qFactorial q [s, j - s, ν - j]
    have hsum : ([s, j - s, ν - j] : List ℕ).sum = ν := by simp; omega
    rw [hsum] at hmul
    simpa [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hmul
  have hminv := qMultinom_inv_three hq0.ne' s (j - s) (ν - j)
  have hprod_z := prod_one_sub_qPow_eq_qBinom hq0 ht.ne' (ν - j) m₂
  have hz_ne : (t * q ^ m₂) ≠ 0 := (mul_pos ht (pow_pos hq0 m₂)).ne'
  have hprod_y := prod_one_sub_qPow_eq_qBinom hq0 hz_ne (j - s) (m₁ - m₂)
  have hprod_y_simp : (∏ i : Fin (j - s),
        (1 - ((t * q ^ m₂) * q ^ (m₁ - m₂)) / (q ^ (i : ℕ) * (t * q ^ m₂)))) =
      ∏ i : Fin (j - s), (1 - (t * q ^ m₁) / (q ^ (i : ℕ) * (t * q ^ m₂))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_assoc t (q ^ m₂) (q ^ (m₁ - m₂)), ← pow_add, Nat.add_sub_cancel' hm]
  rw [hprod_y_simp] at hprod_y
  have hfac_s_ne : QAnalogue.qFactorial q s ≠ 0 := (qFactorial_pos hq0.le s).ne'
  have hfac_js_ne : QAnalogue.qFactorial q (j - s) ≠ 0 := (qFactorial_pos hq0.le (j - s)).ne'
  have hfac_nj_ne : QAnalogue.qFactorial q (ν - j) ≠ 0 := (qFactorial_pos hq0.le (ν - j)).ne'
  have h1q_s_ne : (1 - q) ^ s ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hq1.ne')
  have hq_ne : q ^ (ν.choose 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hts_ne : t ^ s ≠ 0 := pow_ne_zero _ ht.ne'
  have htjs_ne : t ^ (j - s) ≠ 0 := pow_ne_zero _ ht.ne'
  rw [← hprod_y, ← hprod_z, hminv, mul_pow, ← pow_mul q m₁ s, mul_pow,
    ← pow_mul q m₂ (j - s), mul_comm m₁ s, mul_comm m₂ (j - s), h1q, ← hfac_prod, hch_tot,
    pow_add, pow_add, pow_add, pow_add]
  field_simp [hfac_s_ne, hfac_js_ne, hfac_nj_ne, h1q_s_ne, hq_ne, hts_ne, htjs_ne,
    pow_ne_zero (s.choose 2) hq0.ne', pow_ne_zero ((j - s).choose 2) hq0.ne',
    pow_ne_zero ((ν - j).choose 2) hq0.ne',
    pow_ne_zero (s * (j - s + (ν - j)) + (j - s) * (ν - j)) hq0.ne']

private lemma qUniformKRQDensity_nonneg_grid {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    {ν k r : ℕ} (n₁ n₂ : ℕ) (hle : t * q ^ n₁ ≤ q ^ (r - k) * (t * q ^ n₂)) :
    0 ≤ qUniformKRQDensity q t ν k r (t * q ^ n₁) (t * q ^ n₂) := by
  rw [qUniformKRQDensity_def]
  have hfac1 : 0 ≤ QAnalogue.qFactorial q ν := (qFactorial_pos hq0.le ν).le
  have hfac2 : 0 ≤ QAnalogue.qFactorial q (k - 1) := (qFactorial_pos hq0.le (k - 1)).le
  have hfac3 : 0 ≤ QAnalogue.qFactorial q (r - k - 1) := (qFactorial_pos hq0.le (r - k - 1)).le
  have hfac4 : 0 ≤ QAnalogue.qFactorial q (ν - r) := (qFactorial_pos hq0.le (ν - r)).le
  have hqz : 0 ≤ q ^ (-((r : ℤ) * (ν - r)) - (k : ℤ) * (r - k)) := (zpow_pos hq0 _).le
  have hy_nn : 0 ≤ t * q ^ n₁ := mul_nonneg ht.le (pow_nonneg hq0.le _)
  have hz_pos : 0 < t * q ^ n₂ := mul_pos ht (pow_pos hq0 _)
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ ?_))
    (prod_one_sub_grid_nonneg hq0 hq1 ht (ν - r) n₂)
  have hi : (i : ℕ) + 1 ≤ r - k := by omega
  have hq_le : q ^ (r - k) ≤ q ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one hq0.le hq1.le hi
  have hy_le : t * q ^ n₁ ≤ q ^ ((i : ℕ) + 1) * (t * q ^ n₂) :=
    hle.trans (mul_le_mul_of_nonneg_right hq_le hz_pos.le)
  exact sub_nonneg.mpr ((div_le_one (mul_pos (pow_pos hq0 _) hz_pos)).mpr hy_le)

/-- Bivariate $(k, r)$-th marginal $q$-continuity from `qUniformJointOrderClosedQDensity`: matches
`qUniformKRSupportQDensity` (`Vamvakari.tex` Theorem 3.8). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_isMultivariateQContinuousOn_kr
    {q t : ℝ} {ν k r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hk1 : 1 ≤ k) (hkr : k < r) (hrν : r ≤ ν) :
    IsMultivariateQContinuousOn q t P ![Y ⟨k - 1, by omega⟩, Y ⟨r - 1, by omega⟩]
      (qUniformKRSupportQDensity q t ν k r) := by
  let ik : Fin ν := ⟨k - 1, by omega⟩
  let ir : Fin ν := ⟨r - 1, by omega⟩
  have hXm : AEMeasurable (fun ω i ↦ ![Y ik, Y ir] i ω) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact (measurable_pi_apply ik).comp_aemeasurable hY.1
    · exact (measurable_pi_apply ir).comp_aemeasurable hY.1
  have hsupp : (P.map fun ω i ↦ ![Y ik, Y ir] i ω)
      (Set.range fun n : Fin 2 → ℕ ↦ fun i ↦ t * q ^ (n i))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hXm (Set.countable_range _).measurableSet.compl]
    refine measure_mono_null ?_ (ae_iff.mp (hY.qUniformJointOrder_ae_range hq0 hq1 ht))
    rintro ω hω ⟨S, hS⟩
    apply hω
    refine ⟨![finsetToDescFun S ik, finsetToDescFun S ir], funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hS]
  have hsupp_ord : ∀ᵐ ω ∂P, Y ik ω ≤ q ^ (r - k) * Y ir ω := by
    filter_upwards [hY.qUniformJointOrder_ae_range hq0 hq1 ht] with ω ⟨S, hS⟩
    rw [hS ik, hS ir]
    have hdiff : finsetToDescFun S ir + (r - k) ≤ finsetToDescFun S ik := by
      have hmono : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < ν),
          finsetToDescFun S ⟨b, hb⟩ + (b - a) ≤
            finsetToDescFun S ⟨a, Nat.lt_of_le_of_lt hab hb⟩ := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hm1 : finsetToDescFun S ⟨m + 1, hb⟩ < finsetToDescFun S ⟨m, by omega⟩ :=
            strictAnti_finsetToDescFun S (Fin.lt_def.mpr (Nat.lt_succ_self m))
          have := ih (by omega)
          omega
      have hsub : (r - 1) - (k - 1) = r - k := by omega
      simpa [hsub] using hmono (k - 1) (r - 1) (by omega) (by omega)
    have hpow : t * q ^ (finsetToDescFun S ik) ≤ t * q ^ (finsetToDescFun S ir + (r - k)) :=
      (grid_strictAnti_biv hq0 hq1 ht).antitone hdiff
    rwa [pow_add, mul_comm (q ^ _), mul_left_comm] at hpow
  refine isMultivariateQContinuousOn_pair_of_cdf_grid hq0 hq1 ht (gap := r - k) (by omega)
    (F := qUniformKRCDF q t ν k r)
    hXm hsupp hsupp_ord (fun n₁ n₂ ↦ ?_) (fun n₁ n₂ hnot ↦ ?_) (fun n₁ n₂ hm ↦ ?_)
    (fun n₁ n₂ hgap ↦ ?_)
  · by_cases hle : t * q ^ n₁ ≤ q ^ (r - k) * (t * q ^ n₂)
    · simp only [qUniformKRSupportQDensity, Matrix.cons_val_zero, Matrix.cons_val_one, hle,
        ite_true]
      exact qUniformKRQDensity_nonneg_grid hq0 hq1 ht n₁ n₂ hle
    · simp only [qUniformKRSupportQDensity, Matrix.cons_val_zero, Matrix.cons_val_one, hle,
        ite_false, le_rfl]
  · have hle_false : ¬ (t * q ^ n₁ ≤ q ^ (r - k) * (t * q ^ n₂)) := by
      rw [show q ^ (r - k) * (t * q ^ n₂) = t * q ^ (n₂ + (r - k)) by rw [pow_add]; ring]
      exact fun h ↦ hnot ((grid_strictAnti_biv hq0 hq1 ht).le_iff_ge.mp h)
    simp [qUniformKRSupportQDensity, hle_false]
  · exact hY.qUniformJointOrder_cdf_kr hq0 hq1 ht hk1 hkr hrν hm
  · have hle_true : t * q ^ n₁ ≤ q ^ (r - k) * (t * q ^ n₂) := by
      rw [show q ^ (r - k) * (t * q ^ n₂) = t * q ^ (n₂ + (r - k)) by rw [pow_add]; ring]
      exact (grid_strictAnti_biv hq0 hq1 ht).antitone hgap
    simp only [qUniformKRSupportQDensity, Matrix.cons_val_zero, Matrix.cons_val_one, hle_true,
      ite_true]
    exact qDeriv_qUniformKRCDF hq0 hq1.ne ht.ne'
      (mul_pos ht (pow_pos hq0 n₁)).ne' (mul_pos ht (pow_pos hq0 n₂)).ne' hk1 hkr hrν

end BivariateOrderLaws

end Papers.arxiv_2311_12634
