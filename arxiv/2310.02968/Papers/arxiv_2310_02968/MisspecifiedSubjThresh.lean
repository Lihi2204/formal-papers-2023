module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v1), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.Misspecified

/-!
# Subject-Specific Double-Thresholding Rates under Misspecification (Theorem S.3)

Sharp two-sided Sobolev-ball frequentist MSE convergence rates for the subject-specific
double-thresholding estimator `doubleThreshEstF` under misspecified threshold smoothness
$\beta \neq \alpha$ or $\tilde\beta \neq \tilde\alpha$ in `arXiv:2310.02968v1`, covering both
`β = α` with arbitrary `βtilde > 0` and `βtilde = αtilde` with arbitrary `β > 0` across the
population-dominated and subject-dominated regimes, under standard Lean axioms.

## Source correspondence
From `proofs_v5.tex`:
- Theorem S.3 (`proofs_v5.tex:778-794`, Section S.10):
  `misspecified_doubleThreshEstF_rate_of_beta_eq_alpha` and
  `misspecified_doubleThreshEstF_rate_of_betaTilde_eq_alphaTilde`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

private lemma doubleThreshEstF_mse_twoSided_of_le {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (hαtilde : 0 < αtilde)
    (htlam : IsPolyDecay M.tlam αtilde d₁ d₂)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) :
    let D_min : ℝ := min d₁ (1 / 2)
    let D_max : ℝ := max 1 d₂ * (1 + (2 * αtilde)⁻¹)
    let gStar : L2Unit := (R * ((k₂ + 1 : ℝ) ^ (-α))) • M.ψ k₂
    D_min * ((k₁ : ℝ) / (n : ℝ) + ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) +
        (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))) +
        R ^ 2 * ((k₂ + 1 : ℝ) ^ (-2 * α)) ≤
      ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 2 ∂P ∧
    ∀ g ∈ M.ψ.sobolevEllipsoid α R,
      ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P ≤
        (k₁ : ℝ) / (n : ℝ) + 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) +
          2 * (((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) +
          ((k₂ + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := by
  intro D_min D_max gStar
  obtain ⟨hd₁_pos, _, htlam_b⟩ := (isPolyDecay_iff _ _ _ _).mp htlam
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hm1_le_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hk₁_le_r : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk₁₂
  have hsub_cast : ((k₂ - k₁ : ℕ) : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub hk₁₂
  have hinv_ge : ((n * m : ℕ) : ℝ)⁻¹ ≤ ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ := by
    rw [hN_cast]
    exact inv_anti₀ (mul_pos hn_pos hm1_pos) (mul_le_mul_of_nonneg_left hm1_le_m hn_pos.le)
  have hinv_le : ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * ((n * m : ℕ) : ℝ)⁻¹ := by
    have hm1_inv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
      rw [show 2 * (m : ℝ)⁻¹ = 2 / (m : ℝ) by ring, inv_eq_one_div,
        div_le_div_iff₀ hm1_pos hm_pos, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    calc ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ = (n : ℝ)⁻¹ * ((m - 1 : ℕ) : ℝ)⁻¹ := mul_inv _ _
      _ ≤ (n : ℝ)⁻¹ * (2 * (m : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hm1_inv (by positivity)
      _ = 2 * ((n * m : ℕ) : ℝ)⁻¹ := by rw [hN_cast, mul_inv]; ring
  have hmid_bounds :
      (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) +
          ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.Ico k₁ k₂,
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) ∧
      (∑ k ∈ Finset.Ico k₁ k₂,
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) ≤
        2 * (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) +
          2 * (((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, hsub_cast]
    have hcoeff_ge1 : (1 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ)⁻¹ := by linarith [inv_nonneg.mpr hm1_pos.le]
    have hcoeff_le2 : 1 + ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
      have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
      linarith [inv_le_one_of_one_le₀ hm1_ge1]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg
    refine ⟨?_, ?_⟩
    · have h1 := le_mul_of_one_le_right hsum_nn hcoeff_ge1
      have h2 : ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) ≤
          ((k₂ : ℝ) - (k₁ : ℝ)) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_ge (by linarith)
      linarith only [h1, h2]
    · have h1 : (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ≤
          2 * (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcoeff_le2 hsum_nn
      have h2 : ((k₂ : ℝ) - (k₁ : ℝ)) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤
          2 * (((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) := by
        rw [div_eq_mul_inv]
        calc ((k₂ : ℝ) - (k₁ : ℝ)) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
            ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * (2 * ((n * m : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (by linarith)
          _ = 2 * (((k₂ : ℝ) - (k₁ : ℝ)) * ((n * m : ℕ) : ℝ)⁻¹) := by ring
      linarith only [h1, h2]
  have htlam_sum_k1 : (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) +
      (∑' k : ℕ, (M.tlam (k + k₂) : ℝ)) = ∑' k : ℕ, (M.tlam (k + k₁) : ℝ) := by
    have hsplit : (∑' k : ℕ, (M.tlam k : ℝ)) =
        (∑ k ∈ Finset.range k₁, (M.tlam k : ℝ)) + (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) +
          ∑' k : ℕ, (M.tlam (k + k₂) : ℝ) := by
      rw [← M.summable_tlam.sum_add_tsum_nat_add k₂,
        ← Finset.sum_range_add_sum_Ico (fun k ↦ (M.tlam k : ℝ)) hk₁₂]
    linarith only [hsplit, M.summable_tlam.sum_add_tsum_nat_add k₁]
  have htlam_tail_lo : d₁ * ((2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))) ≤
      ∑' k : ℕ, (M.tlam (k + k₁) : ℝ) := by
    have hsum_rpow : Summable (fun k : ℕ ↦ ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde)))) := by
      have h1 := (summable_nat_add_iff k₁).mpr
        (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde))
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1
    have hpt : ∀ k : ℕ, d₁ * ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde))) ≤
        (M.tlam (k + k₁) : ℝ) := fun k ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
        show -1 - 2 * αtilde = -(1 + 2 * αtilde) by ring] using (htlam_b (k + k₁)).1
    have htsum_rpow := Real.le_tsum_nat_add_rpow_neg (by linarith : 1 < 1 + 2 * αtilde) k₁
    rw [show (1 + 2 * αtilde - 1 : ℝ) = 2 * αtilde by ring,
      show (1 - (1 + 2 * αtilde) : ℝ) = -2 * αtilde by ring] at htsum_rpow
    calc d₁ * ((2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)))
        ≤ d₁ * (∑' k : ℕ, ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde)))) := by gcongr
      _ = ∑' k : ℕ, d₁ * ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde))) := tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, (M.tlam (k + k₁) : ℝ) :=
          (hsum_rpow.mul_left d₁).tsum_le_tsum hpt ((summable_nat_add_iff k₁).mpr M.summable_tlam)
  have htlam_tail_hi : (∑' k : ℕ, (M.tlam (k + k₁) : ℝ)) ≤
      D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) := by
    let D : ℝ := max 1 d₂
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 d₂)
    have hsum_rpow : Summable (fun k : ℕ ↦ ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde)))) := by
      have h1 := (summable_nat_add_iff k₁).mpr
        (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde))
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1
    have hpt : ∀ k : ℕ, (M.tlam (k + k₁) : ℝ) ≤
        D * ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde))) := fun k ↦ by
      have h1 := (htlam_b (k + k₁)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (by positivity))
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
        show -1 - 2 * αtilde = -(1 + 2 * αtilde) by ring] using h1
    have htsum_rpow := Real.tsum_nat_add_rpow_neg_le (by linarith : 1 < 1 + 2 * αtilde) k₁
    rw [show (1 + 2 * αtilde - 1 : ℝ) = 2 * αtilde by ring,
      show (1 - (1 + 2 * αtilde) : ℝ) = -2 * αtilde by ring] at htsum_rpow
    calc (∑' k : ℕ, (M.tlam (k + k₁) : ℝ))
        ≤ ∑' k : ℕ, D * ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde))) :=
          ((summable_nat_add_iff k₁).mpr M.summable_tlam).tsum_le_tsum hpt
            (hsum_rpow.mul_left D)
      _ = D * (∑' k : ℕ, ((k + k₁ + 1 : ℝ) ^ (-(1 + 2 * αtilde)))) := tsum_mul_left
      _ ≤ D * ((1 + (2 * αtilde)⁻¹) * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))) :=
          mul_le_mul_of_nonneg_left htsum_rpow hD_pos.le
      _ = D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) := by dsimp [D_max, D]; ring
  refine ⟨?_, fun g hg ↦ ?_⟩
  · have hgStar_mem : gStar ∈ M.ψ.sobolevEllipsoid α R := single_mode_sobolev_mem hR k₂
    rw [(doubleThreshEstF_mse M hm hn hk₁₂ gStar).2]
    have htail_split : (∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ))) =
        (∑' k : ℕ, ⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2) + ∑' k : ℕ, (M.tlam (k + k₂) : ℝ) :=
      (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar_mem k₂).1.tsum_add
        ((summable_nat_add_iff k₂).mpr M.summable_tlam)
    have hbias_ge : R ^ 2 * ((k₂ + 1 : ℝ) ^ (-2 * α)) ≤ ∑' k : ℕ, ⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 := by
      have h0 := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar_mem k₂).1.le_tsum
        0 fun _ _ ↦ sq_nonneg _
      have hk₂_bnd : (k₂ : ℝ) ≤ (k₂ + 1 : ℝ) * (1 : ℝ) ^ (1 / (1 + 2 * α)) := by
        rw [Real.one_rpow, mul_one]; linarith
      rw [zero_add, (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR (M := (k₂ + 1 : ℝ))
        (by positivity) le_rfl hα hk₂_bnd).1] at h0
      exact h0
    have hD_le1 : D_min ≤ 1 := (min_le_right d₁ (1 / 2)).trans (by norm_num)
    have hD_led : D_min ≤ d₁ := min_le_left d₁ (1 / 2)
    have h1 : D_min * ((k₁ : ℝ) / (n : ℝ)) ≤ (k₁ : ℝ) / (n : ℝ) :=
      mul_le_of_le_one_left (by positivity) hD_le1
    have h2 : D_min * (((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) ≤
        ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) :=
      mul_le_of_le_one_left (div_nonneg (by linarith) (by positivity)) hD_le1
    have h3 : D_min * ((2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))) ≤
        ∑' k : ℕ, (M.tlam (k + k₁) : ℝ) :=
      (mul_le_mul_of_nonneg_right hD_led (by positivity)).trans htlam_tail_lo
    have h4 : D_min * (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) ≤
        ∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ) :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg) hD_le1
    have h5 : D_min * (∑' k : ℕ, (M.tlam (k + k₂) : ℝ)) ≤ ∑' k : ℕ, (M.tlam (k + k₂) : ℝ) :=
      mul_le_of_le_one_left (tsum_nonneg fun _ ↦ (M.tlam _).coe_nonneg) hD_le1
    rw [htail_split, mul_add, mul_add]
    linarith only [hmid_bounds.1, htlam_sum_k1, hbias_ge, h1, h2, h3, h4, h5]
  · rw [(doubleThreshEstF_mse M hm hn hk₁₂ g).2]
    have htail_split : (∑' k : ℕ, (⟪M.ψ (k + k₂), g⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ))) =
        (∑' k : ℕ, ⟪M.ψ (k + k₂), g⟫_ℝ ^ 2) + ∑' k : ℕ, (M.tlam (k + k₂) : ℝ) :=
      (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hg k₂).1.tsum_add
        ((summable_nat_add_iff k₂).mpr M.summable_tlam)
    have hbias_le := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hg k₂).2
    have ht1_le : 2 * (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) +
        ∑' k : ℕ, (M.tlam (k + k₂) : ℝ) ≤ 2 * (∑' k : ℕ, (M.tlam (k + k₁) : ℝ)) := by
      have ht2_nn : 0 ≤ ∑' k : ℕ, (M.tlam (k + k₂) : ℝ) :=
        tsum_nonneg fun _ ↦ (M.tlam _).coe_nonneg
      linarith only [htlam_sum_k1, ht2_nn]
    rw [htail_split]
    linarith only [hmid_bounds.2, ht1_le, htlam_tail_hi, hbias_le]

/-- Two-sided Sobolev-ball frequentist MSE convergence rate for the subject-specific
double-thresholding estimator `doubleThreshEstF` when `β = α` and `βtilde > 0`
(Theorem S.3(a), Section S.10, `proofs_v5.tex:780-785`). -/
theorem misspecified_doubleThreshEstF_rate_of_beta_eq_alpha
    {α βtilde R a₁ a₂ b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβtilde : 0 < βtilde) (hR : 0 < R)
    (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂)
    (hαtilde : 0 < αtilde) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 2 ≤ n →
      ∀ {k₁ k₂ : ℕ},
        a₁ * (n : ℝ) ^ (1 / (1 + 2 * βtilde)) ≤ (k₁ : ℝ) →
        (k₁ : ℝ) ≤ a₂ * (n : ℝ) ^ (1 / (1 + 2 * βtilde)) →
        b₁ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤ (k₂ : ℝ) →
        (k₂ : ℝ) ≤ b₂ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) →
        C₁ * ((n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
            ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P) ∧
        (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
            ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P) ≤
          C₂ * ((n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
            ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  by_cases hd₁ : 0 < d₁
  · have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁ ha₂
    have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁ hb₂
    let D_min : ℝ := min d₁ (1 / 2)
    have hDmin_pos : 0 < D_min := lt_min hd₁ (by norm_num)
    let D_max : ℝ := max 1 d₂ * (1 + (2 * αtilde)⁻¹)
    have hDmax_pos : 0 < D_max := by dsimp [D_max]; positivity
    let c_lo_t : ℝ := D_min * min a₁ ((2 * αtilde)⁻¹ * (a₂ + 1) ^ (-2 * αtilde))
    let c_lo_N : ℝ := D_min * b₁
    have hclot_pos : 0 < c_lo_t := by positivity
    have hcloN_pos : 0 < c_lo_N := by positivity
    let C₁ : ℝ := min (c_lo_t / 2) (c_lo_N / 2)
    let C₂ : ℝ := a₂ + 2 * D_max * a₁ ^ (-2 * αtilde) + 2 * b₂ * max a₂ 1 +
      b₁ ^ (-2 * α) * R ^ 2 + 1
    have hC₁_pos : 0 < C₁ := lt_min (half_pos hclot_pos) (half_pos hcloN_pos)
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    refine ⟨C₁, hC₁_pos, C₂, hC₂_pos,
      fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn {k₁ k₂} hk₁_lo hk₁_hi hk₂_lo _hk₂_hi ↦ ?_⟩
    have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
      simpa only [hαt, hd₁_eq, hd₂_eq] using M.htlam
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn1 hm1
    have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
    let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * βtilde))
    let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))
    have hX₁ : 1 ≤ X₁ := Real.one_le_rpow hn1_r (by positivity)
    let k₂' : ℕ := max k₁ k₂
    have hk₁₂' : k₁ ≤ k₂' := le_max_left k₁ k₂
    have hmse_eq : ∀ g : L2Unit,
        (∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P) =
        (∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P) := by
      intro g; congr 1; funext ω; congr 1; congr 1
      dsimp only [k₂']
      rcases le_or_gt k₁ k₂ with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h.le, doubleThreshEstF_def, doubleThreshEstF_def,
          Finset.Ico_eq_empty (not_lt.mpr h.le), Finset.Ico_self]
    simp_rw [hmse_eq]
    obtain ⟨hlo_raw, hup_raw⟩ := doubleThreshEstF_mse_twoSided_of_le hm hn1 M hα hR.le hαtilde
      htlam hk₁₂'
    have hk₂'_lo : b₁ * max (k₁ : ℝ) X₂ ≤ (k₂' : ℝ) :=
      hk₂_lo.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
    let R_sum : ℝ := (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) +
      ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
    have hup_pt : ∀ g ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P ≤
          C₂ * R_sum := by
      intro g hg
      have h0 := hup_raw g hg
      have hX_inv : (X₁ + X₂) * ((n * m : ℕ) : ℝ)⁻¹ ≤ R_sum := by
        rw [add_mul]
        have hm_inv1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1_r
        have h1 : X₁ * ((n * m : ℕ) : ℝ)⁻¹ ≤
            (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) := by
          calc X₁ * ((n * m : ℕ) : ℝ)⁻¹ = (X₁ * (n : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
                rw [hN_cast, mul_inv]; ring
            _ ≤ (X₁ * (n : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hm_inv1 (by positivity)
            _ = (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) := by
                rw [mul_one]; dsimp [X₁]; exact rpow_one_div_mul_inv_gen hn_pos hβtilde
            _ ≤ (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) :=
                Real.rpow_le_rpow_of_exponent_le hn1_r
                  (div_le_div_of_nonneg_right (by linarith [min_le_left βtilde αtilde])
                    (by positivity))
        have h2 : X₂ * ((n * m : ℕ) : ℝ)⁻¹ = ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
          dsimp [X₂]; exact rpow_one_div_mul_inv_gen hN_pos hα
        linarith only [h1, h2]
      have hk1_n : (k₁ : ℝ) / (n : ℝ) ≤
          a₂ * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) := by
        calc (k₁ : ℝ) / (n : ℝ) ≤ (a₂ * X₁) * (n : ℝ)⁻¹ := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hk₁_hi (by positivity)
          _ = a₂ * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) := by
              dsimp [X₁]; rw [mul_assoc, rpow_one_div_mul_inv_gen hn_pos hβtilde]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_r
                (div_le_div_of_nonneg_right (by linarith [min_le_left βtilde αtilde])
                  (by positivity))) (ha₁.trans_le ha₂).le
      have hk1_tail : (k₁ + 1 : ℝ) ^ (-2 * αtilde) ≤
          a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) := by
        have hk1_ge : a₁ * X₁ ≤ (k₁ + 1 : ℝ) := by linarith only [hk₁_lo]
        calc (k₁ + 1 : ℝ) ^ (-2 * αtilde) ≤ (a₁ * X₁) ^ (-2 * αtilde) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hk1_ge (by linarith)
          _ = a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde)) := by
              rw [Real.mul_rpow ha₁.le (by positivity)]
              dsimp [X₁]; rw [rpow_one_div_rpow_neg_two_gen hn_pos hβtilde]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_r
                (div_le_div_of_nonneg_right (by linarith [min_le_right βtilde αtilde])
                  (by positivity))) (by positivity)
      have hmid_le : ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) ≤ (b₂ * max a₂ 1) * R_sum := by
        rcases le_or_gt k₁ k₂ with h | h
        · rw [show k₂' = k₂ from max_eq_right h]
          have hmax_le : max (k₁ : ℝ) X₂ ≤ max a₂ 1 * (X₁ + X₂) := max_le
            (hk₁_hi.trans (mul_le_mul (le_max_left a₂ 1) (le_add_of_nonneg_right (by positivity))
              (by positivity) (by positivity)))
            (by calc X₂ = 1 * X₂ := (one_mul X₂).symm
              _ ≤ max a₂ 1 * (X₁ + X₂) := mul_le_mul (le_max_right a₂ 1)
                    (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity))
          calc ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)
              ≤ (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg k₁ : (0 : ℝ) ≤ k₁)])
                  (by positivity)
            _ ≤ (b₂ * max (k₁ : ℝ) X₂) * ((n * m : ℕ) : ℝ)⁻¹ := by gcongr
            _ ≤ (b₂ * (max a₂ 1 * (X₁ + X₂))) * ((n * m : ℕ) : ℝ)⁻¹ := by gcongr
            _ = (b₂ * max a₂ 1) * ((X₁ + X₂) * ((n * m : ℕ) : ℝ)⁻¹) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hX_inv (by positivity)
        · rw [show k₂' = k₁ from max_eq_left h.le, sub_self, zero_div]; positivity
      have hk2_tail : ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2 ≤
          (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
        have hk2_ge : b₁ * X₂ ≤ (k₂' + 1 : ℝ) := by
          have := (mul_le_mul_of_nonneg_left (le_max_right (k₁ : ℝ) X₂) hb₁.le).trans hk₂'_lo
          linarith only [this]
        have hpow : (k₂' + 1 : ℝ) ^ (-2 * α) ≤
            b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
          calc (k₂' + 1 : ℝ) ^ (-2 * α) ≤ (b₁ * X₂) ^ (-2 * α) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hk2_ge (by linarith)
            _ = b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
                rw [Real.mul_rpow hb₁.le (by positivity)]
                dsimp [X₂]; rw [rpow_one_div_rpow_neg_two_gen hN_pos hα]
        calc ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2
            ≤ (b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) * R ^ 2 :=
              mul_le_mul_of_nonneg_right hpow (sq_nonneg R)
          _ = (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by ring
      have hn_pow_nn : 0 ≤ (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) := by positivity
      have hN_pow_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by positivity
      have hR_nn : 0 ≤ R_sum := add_nonneg hn_pow_nn hN_pow_nn
      have hb1 : (k₁ : ℝ) / (n : ℝ) ≤ a₂ * R_sum :=
        hk1_n.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN_pow_nn) ha₂_pos.le)
      have hb2 : 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) ≤
          (2 * D_max * a₁ ^ (-2 * αtilde)) * R_sum := by
        calc 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))
            ≤ 2 * D_max * (a₁ ^ (-2 * αtilde) *
                (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde))) :=
              mul_le_mul_of_nonneg_left hk1_tail (by positivity)
          _ ≤ (2 * D_max * a₁ ^ (-2 * αtilde)) * R_sum := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN_pow_nn) (by positivity)
      have hb3 : 2 * (((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) ≤
        (2 * b₂ * max a₂ 1) * R_sum := by
        calc 2 * (((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ))
            ≤ 2 * ((b₂ * max a₂ 1) * R_sum) := mul_le_mul_of_nonneg_left hmid_le (by norm_num)
          _ = (2 * b₂ * max a₂ 1) * R_sum := by ring
      have hb4 : ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2 ≤ (b₁ ^ (-2 * α) * R ^ 2) * R_sum :=
        hk2_tail.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pow_nn) (by positivity))
      dsimp only [C₂]; rw [add_mul, add_mul, add_mul, add_mul]
      linarith only [h0, hb1, hb2, hb3, hb4, hR_nn]
    let S_var : ℝ := D_min * ((k₁ : ℝ) / (n : ℝ) + ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) +
      (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)))
    have hS_var_nn : 0 ≤ S_var := by
      have hsub_nn : 0 ≤ (k₂' : ℝ) - (k₁ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk₁₂')
      dsimp only [S_var]; positivity
    have hlo_t : c_lo_t * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) ≤ S_var := by
      have hmid_nn : 0 ≤ ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk₁₂')) (by positivity)
      rcases le_or_gt βtilde αtilde with hba | hab
      · rw [min_eq_left hba]
        have hk1_div : a₁ * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) ≤ (k₁ : ℝ) / (n : ℝ) := by
          calc a₁ * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) = (a₁ * X₁) * (n : ℝ)⁻¹ := by
                dsimp [X₁]; rw [mul_assoc, rpow_one_div_mul_inv_gen hn_pos hβtilde]
            _ ≤ (k₁ : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hk₁_lo (by positivity)
            _ = (k₁ : ℝ) / (n : ℝ) := (div_eq_mul_inv _ _).symm
        calc c_lo_t * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde))
            ≤ (D_min * a₁) * (n : ℝ) ^ (-(2 * βtilde) / (1 + 2 * βtilde)) := by
              gcongr; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hDmin_pos.le
          _ ≤ D_min * ((k₁ : ℝ) / (n : ℝ)) := by rw [mul_assoc]; gcongr
          _ ≤ S_var := mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤
                (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) by positivity]) hDmin_pos.le
      · rw [min_eq_right hab.le]
        have hk1_le : (k₁ + 1 : ℝ) ≤ (a₂ + 1) * X₁ := by linarith only [hk₁_hi, hX₁]
        have hk1_pow : (a₂ + 1) ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde)) ≤
            (k₁ + 1 : ℝ) ^ (-2 * αtilde) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hk1_le (by linarith : -2 * αtilde ≤
            0)
          rwa [Real.mul_rpow (by positivity) (by positivity),
            rpow_one_div_rpow_neg_two_gen hn_pos hβtilde] at h1
        calc c_lo_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde))
            ≤ (D_min * ((2 * αtilde)⁻¹ * (a₂ + 1) ^ (-2 * αtilde))) *
                (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * βtilde)) := by
              gcongr; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hDmin_pos.le
          _ ≤ D_min * ((2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))) := by
              rw [mul_assoc, mul_assoc]; gcongr
          _ ≤ S_var := mul_le_mul_of_nonneg_left
              (by linarith [show (0 : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) by positivity]) hDmin_pos.le
    have hlo_N : c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ S_var := by
      have hk1_ge : (k₁ : ℝ) / ((n * m : ℕ) : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ hn_pos (by exact_mod_cast Nat.le_mul_of_pos_right n hm1)) (Nat.cast_nonneg k₁)
      have hsum_k2 : (k₂' : ℝ) / ((n * m : ℕ) : ℝ) ≤
          (k₁ : ℝ) / (n : ℝ) + ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) := by
        have hid : (k₂' : ℝ) / ((n * m : ℕ) : ℝ) =
            (k₁ : ℝ) / ((n * m : ℕ) : ℝ) + ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) := by
          rw [← add_div, add_sub_cancel]
        linarith only [hid, hk1_ge]
      have hk2_lo' : b₁ * X₂ ≤ (k₂' : ℝ) :=
        (mul_le_mul_of_nonneg_left (le_max_right (k₁ : ℝ) X₂) hb₁.le).trans hk₂'_lo
      have htail_nn : (0 : ℝ) ≤ (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) := by positivity
      calc c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
          = D_min * ((b₁ * X₂) * ((n * m : ℕ) : ℝ)⁻¹) := by
            dsimp only [c_lo_N, X₂]; rw [mul_assoc, mul_assoc, rpow_one_div_mul_inv_gen hN_pos hα]
        _ ≤ D_min * ((k₂' : ℝ) / ((n * m : ℕ) : ℝ)) := by rw [div_eq_mul_inv]; gcongr
        _ ≤ S_var := mul_le_mul_of_nonneg_left (by linarith only [hsum_k2, htail_nn]) hDmin_pos.le
    let gStar : L2Unit := (R * ((k₂' + 1 : ℝ) ^ (-α))) • M.ψ k₂'
    have hLB : C₁ * R_sum ≤ ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
      have h1 : C₁ * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) ≤
          (1 / 2 : ℝ) * S_var := by
        calc C₁ * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde))
            ≤ (c_lo_t / 2) * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (1 / 2 : ℝ) * (c_lo_t * (n : ℝ) ^ (-(2 * min βtilde αtilde) / (1 + 2 * βtilde))) := by
              ring
          _ ≤ (1 / 2 : ℝ) * S_var := mul_le_mul_of_nonneg_left hlo_t (by norm_num)
      have h2 : C₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ (1 / 2 : ℝ) * S_var := by
        calc C₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
            ≤ (c_lo_N / 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (1 / 2 : ℝ) * (c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by ring
          _ ≤ (1 / 2 : ℝ) * S_var := mul_le_mul_of_nonneg_left hlo_N (by norm_num)
      have hbias_nn : (0 : ℝ) ≤ R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) := by positivity
      have hlo_raw' : S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) ≤
          ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n gStar ω) -
            M.subjOneFunc gStar ω‖ ^ 2 ∂P := hlo_raw
      dsimp only [R_sum]; rw [mul_add]; linarith only [h1, h2, hbias_nn, hlo_raw']
    exact ⟨le_iSup_sobolevEllipsoid_of_exists hup_pt (single_mode_sobolev_mem hR.le k₂') hLB,
      iSup_sobolevEllipsoid_le_of_forall (mul_nonneg hC₂_pos.le (by positivity)) hup_pt⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun M _ hd₁_eq _ _ _ _ _ _ _ _ ↦ ?_⟩
    exact absurd (hd₁_eq ▸ ((isPolyDecay_iff _ _ _ _).mp M.htlam).1) hd₁

/-- Two-sided Sobolev-ball frequentist MSE convergence rate for the subject-specific
double-thresholding estimator `doubleThreshEstF` when `βtilde = αtilde` and `β > 0`, across both
population-dominated (`n ^ (1 / (1 + 2 * αtilde)) ≤ (n * m) ^ (1 / (1 + 2 * β))`) and
subject-dominated (`(n * m) ^ (1 / (1 + 2 * β)) < n ^ (1 / (1 + 2 * αtilde))`) regimes
(Theorem S.3(b), Section S.10, `proofs_v5.tex:786-793`). -/
theorem misspecified_doubleThreshEstF_rate_of_betaTilde_eq_alphaTilde
    {α β R a₁ a₂ b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R)
    (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂)
    (hαtilde : 0 < αtilde) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 2 ≤ n →
      ∀ {k₁ k₂ : ℕ},
        a₁ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ (k₁ : ℝ) →
        (k₁ : ℝ) ≤ a₂ * (n : ℝ) ^ (1 / (1 + 2 * αtilde)) →
        b₁ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) ≤ (k₂ : ℝ) →
        (k₂ : ℝ) ≤ b₂ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) →
        (let rate : ℝ :=
          if (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) then
            (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
              ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))
          else (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * αtilde))
        C₁ * rate ≤
          (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
            ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P) ∧
        (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
            ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P) ≤
          C₂ * rate) := by
  by_cases hd₁ : 0 < d₁
  · have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁ ha₂
    have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁ hb₂
    let D_min : ℝ := min d₁ (1 / 2)
    have hDmin_pos : 0 < D_min := lt_min hd₁ (by norm_num)
    let D_max : ℝ := max 1 d₂ * (1 + (2 * αtilde)⁻¹)
    have hDmax_pos : 0 < D_max := by dsimp [D_max]; positivity
    let M_1 : ℝ := max 1 b₂ * max 1 a₂
    let c_lo_t : ℝ := D_min * a₁
    let c_lo_N : ℝ := min (D_min * b₁) (R ^ 2 * (M_1 + 1) ^ (-2 * α))
    have hclot_pos : 0 < c_lo_t := by positivity
    have hcloN_pos : 0 < c_lo_N := by positivity
    let C₁ : ℝ := min (c_lo_t / 2) (c_lo_N / 2)
    let C₂ : ℝ := a₂ + 2 * D_max * a₁ ^ (-2 * αtilde) + 2 * b₂ * max a₂ 1 +
      b₁ ^ (-2 * α) * R ^ 2 + a₁ ^ (-2 * α) * R ^ 2 + 1
    have hC₁_pos : 0 < C₁ := lt_min (half_pos hclot_pos) (half_pos hcloN_pos)
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    refine ⟨C₁, hC₁_pos, C₂, hC₂_pos,
      fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn {k₁ k₂} hk₁_lo hk₁_hi hk₂_lo hk₂_hi ↦ ?_⟩
    have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
      simpa only [hαt, hd₁_eq, hd₂_eq] using M.htlam
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn1 hm1
    have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
    let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * αtilde))
    let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))
    let k₂' : ℕ := max k₁ k₂
    have hk₁₂' : k₁ ≤ k₂' := le_max_left k₁ k₂
    have hmse_eq : ∀ g : L2Unit,
        (∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P) =
        (∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P) := by
      intro g; congr 1; funext ω; congr 1; congr 1
      dsimp only [k₂']
      rcases le_or_gt k₁ k₂ with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h.le, doubleThreshEstF_def, doubleThreshEstF_def,
          Finset.Ico_eq_empty (not_lt.mpr h.le), Finset.Ico_self]
    simp_rw [hmse_eq]
    obtain ⟨hlo_raw, hup_raw⟩ := doubleThreshEstF_mse_twoSided_of_le hm hn1 M hα hR.le hαtilde
      htlam hk₁₂'
    have hk₂'_lo : b₁ * max (k₁ : ℝ) X₂ ≤ (k₂' : ℝ) :=
      hk₂_lo.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
    have hk₂'_hi : (k₂' : ℝ) ≤ max 1 b₂ * max (k₁ : ℝ) X₂ := by
      rcases le_or_gt k₁ k₂ with h | h
      · rw [show k₂' = k₂ from max_eq_right h]
        exact hk₂_hi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 b₂) (by positivity))
      · rw [show k₂' = k₁ from max_eq_left h.le]
        exact (le_max_left (k₁ : ℝ) X₂).trans
          (le_mul_of_one_le_left (by positivity) (le_max_left 1 b₂))
    have hk1_div_up : (k₁ : ℝ) / (n : ℝ) ≤ a₂ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
      calc (k₁ : ℝ) / (n : ℝ) ≤ (a₂ * X₁) * (n : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hk₁_hi (by positivity)
        _ = a₂ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
            dsimp [X₁]; rw [mul_assoc, rpow_one_div_mul_inv_gen hn_pos hαtilde]
    have hk1_tail_up : (k₁ + 1 : ℝ) ^ (-2 * αtilde) ≤
        a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
      have hk1_ge : a₁ * X₁ ≤ (k₁ + 1 : ℝ) := by linarith only [hk₁_lo]
      calc (k₁ + 1 : ℝ) ^ (-2 * αtilde) ≤ (a₁ * X₁) ^ (-2 * αtilde) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hk1_ge (by linarith)
        _ = a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
            rw [Real.mul_rpow ha₁.le (by positivity)]
            dsimp [X₁]; rw [rpow_one_div_rpow_neg_two_gen hn_pos hαtilde]
    have hk1_div_lo : a₁ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ (k₁ : ℝ) / (n : ℝ) := by
      calc a₁ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) = (a₁ * X₁) * (n : ℝ)⁻¹ := by
            dsimp [X₁]; rw [mul_assoc, rpow_one_div_mul_inv_gen hn_pos hαtilde]
        _ ≤ (k₁ : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hk₁_lo (by positivity)
        _ = (k₁ : ℝ) / (n : ℝ) := (div_eq_mul_inv _ _).symm
    let S_var : ℝ := D_min * ((k₁ : ℝ) / (n : ℝ) + ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) +
      (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)))
    have hS_var_nn : 0 ≤ S_var := by
      have hsub_nn : 0 ≤ (k₂' : ℝ) - (k₁ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk₁₂')
      dsimp only [S_var]; positivity
    have hlo_t : c_lo_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ S_var := by
      have hmid_nn : 0 ≤ ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk₁₂')) (by positivity)
      have htail_nn : (0 : ℝ) ≤ (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) := by positivity
      calc c_lo_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
        D_min * ((k₁ : ℝ) / (n : ℝ)) := by
            dsimp only [c_lo_t]; rw [mul_assoc]; gcongr
        _ ≤ S_var := mul_le_mul_of_nonneg_left (by linarith only [hmid_nn, htail_nn]) hDmin_pos.le
    by_cases hreg : X₁ ≤ X₂
    · simp only [X₁, X₂] at hreg; simp only [hreg, ↓reduceIte]
      let R_sum : ℝ := (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) +
        ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))
      have hup_pt : ∀ g ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P ≤
            C₂ * R_sum := by
        intro g hg
        have h0 := hup_raw g hg
        have hm_inv1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1_r
        have hX_inv : (X₁ + X₂) * ((n * m : ℕ) : ℝ)⁻¹ ≤ R_sum := by
          rw [add_mul]
          have h1 : X₁ * ((n * m : ℕ) : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
            calc X₁ * ((n * m : ℕ) : ℝ)⁻¹ = (X₁ * (n : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
                  rw [hN_cast, mul_inv]; ring
              _ ≤ (X₁ * (n : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hm_inv1 (by positivity)
              _ = (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
                  rw [mul_one]; dsimp [X₁]; exact rpow_one_div_mul_inv_gen hn_pos hαtilde
          have h2 : X₂ * ((n * m : ℕ) : ℝ)⁻¹ ≤
              ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by
            rw [show X₂ * ((n * m : ℕ) : ℝ)⁻¹ = ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) from
              rpow_one_div_mul_inv_gen hN_pos hβ]
            refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
            exact div_le_div_of_nonneg_right (by linarith [min_le_left β α]) (by positivity)
          linarith only [h1, h2]
        have hmid_le : ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) ≤ (b₂ * max a₂ 1) * R_sum := by
          rcases le_or_gt k₁ k₂ with h | h
          · rw [show k₂' = k₂ from max_eq_right h]
            have hmax_le : max (k₁ : ℝ) X₂ ≤ max a₂ 1 * (X₁ + X₂) := max_le
              (hk₁_hi.trans (mul_le_mul (le_max_left a₂ 1) (le_add_of_nonneg_right (by positivity))
                (by positivity) (by positivity)))
              (by calc X₂ = 1 * X₂ := (one_mul X₂).symm
                _ ≤ max a₂ 1 * (X₁ + X₂) := mul_le_mul (le_max_right a₂ 1)
                      (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity))
            calc ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)
                ≤ (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg k₁ : (0 : ℝ) ≤
                    k₁)])
                    (by positivity)
              _ ≤ (b₂ * max (k₁ : ℝ) X₂) * ((n * m : ℕ) : ℝ)⁻¹ := by gcongr
              _ ≤ (b₂ * (max a₂ 1 * (X₁ + X₂))) * ((n * m : ℕ) : ℝ)⁻¹ := by gcongr
              _ = (b₂ * max a₂ 1) * ((X₁ + X₂) * ((n * m : ℕ) : ℝ)⁻¹) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hX_inv (by positivity)
          · rw [show k₂' = k₁ from max_eq_left h.le, sub_self, zero_div]; positivity
        have hk2_tail : ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2 ≤
            (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by
          have hk2_ge : b₁ * X₂ ≤ (k₂' + 1 : ℝ) := by
            have := (mul_le_mul_of_nonneg_left (le_max_right (k₁ : ℝ) X₂) hb₁.le).trans hk₂'_lo
            linarith only [this]
          have hpow : (k₂' + 1 : ℝ) ^ (-2 * α) ≤
              b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by
            calc (k₂' + 1 : ℝ) ^ (-2 * α) ≤ (b₁ * X₂) ^ (-2 * α) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hk2_ge (by linarith)
              _ = b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) := by
                  rw [Real.mul_rpow hb₁.le (by positivity)]
                  dsimp [X₂]; rw [rpow_one_div_rpow_neg_two_gen hN_pos hβ]
              _ ≤ b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by
                  gcongr; exact min_le_right β α
          calc ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2
              ≤ (b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) * R ^ 2 :=
                mul_le_mul_of_nonneg_right hpow (sq_nonneg R)
            _ = (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by
                ring
        have hn_pow_nn : 0 ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by positivity
        have hN_pow_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by positivity
        have hR_nn : 0 ≤ R_sum := add_nonneg hn_pow_nn hN_pow_nn
        have hb1 : (k₁ : ℝ) / (n : ℝ) ≤ a₂ * R_sum :=
          hk1_div_up.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN_pow_nn) ha₂_pos.le)
        have hb2 : 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) ≤
            (2 * D_max * a₁ ^ (-2 * αtilde)) * R_sum := by
          calc 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))
              ≤ 2 * D_max * (a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
                mul_le_mul_of_nonneg_left hk1_tail_up (by positivity)
            _ ≤ (2 * D_max * a₁ ^ (-2 * αtilde)) * R_sum := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN_pow_nn) (by positivity)
        have hb3 : 2 * (((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) ≤
            (2 * b₂ * max a₂ 1) * R_sum := by
          calc 2 * (((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ))
              ≤ 2 * ((b₂ * max a₂ 1) * R_sum) := mul_le_mul_of_nonneg_left hmid_le (by norm_num)
            _ = (2 * b₂ * max a₂ 1) * R_sum := by ring
        have hb4 : ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2 ≤ (b₁ ^ (-2 * α) * R ^ 2) * R_sum :=
          hk2_tail.trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pow_nn) (by positivity))
        dsimp only [C₂]; rw [add_mul, add_mul, add_mul, add_mul, add_mul]
        linarith only [h0, hb1, hb2, hb3, hb4,
          show (0 : ℝ) ≤ (a₁ ^ (-2 * α) * R ^ 2 + 1) * R_sum by positivity]
      let gStar : L2Unit := (R * ((k₂' + 1 : ℝ) ^ (-α))) • M.ψ k₂'
      have hlo_N : c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) ≤
          S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) := by
        rcases le_or_gt β α with hβα | hαβ
        · rw [min_eq_left hβα]
          have hk1_ge : (k₁ : ℝ) / ((n * m : ℕ) : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ hn_pos (by exact_mod_cast Nat.le_mul_of_pos_right n hm1))
              (Nat.cast_nonneg k₁)
          have hsum_k2 : (k₂' : ℝ) / ((n * m : ℕ) : ℝ) ≤
              (k₁ : ℝ) / (n : ℝ) + ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) := by
            have hid : (k₂' : ℝ) / ((n * m : ℕ) : ℝ) =
                (k₁ : ℝ) / ((n * m : ℕ) : ℝ) + ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) := by
              rw [← add_div, add_sub_cancel]
            linarith only [hid, hk1_ge]
          have hk2_lo' : b₁ * X₂ ≤ (k₂' : ℝ) :=
            (mul_le_mul_of_nonneg_left (le_max_right (k₁ : ℝ) X₂) hb₁.le).trans hk₂'_lo
          have htail_nn : (0 : ℝ) ≤ (2 * αtilde)⁻¹ * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) := by positivity
          calc c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))
              ≤ (D_min * b₁) * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) := by
                gcongr; exact min_le_left _ _
            _ = D_min * ((b₁ * X₂) * ((n * m : ℕ) : ℝ)⁻¹) := by
                dsimp only [X₂]; rw [mul_assoc, mul_assoc, rpow_one_div_mul_inv_gen hN_pos hβ]
            _ ≤ D_min * ((k₂' : ℝ) / ((n * m : ℕ) : ℝ)) := by rw [div_eq_mul_inv]; gcongr
            _ ≤ S_var := mul_le_mul_of_nonneg_left (by linarith only [hsum_k2, htail_nn])
                  hDmin_pos.le
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right hαβ.le]
          have hmax_le : max (k₁ : ℝ) X₂ ≤ max 1 a₂ * X₂ := max_le
            (hk₁_hi.trans ((mul_le_mul_of_nonneg_left hreg ha₂_pos.le).trans
              (mul_le_mul_of_nonneg_right (le_max_right 1 a₂) (by positivity))))
            (le_mul_of_one_le_left (by positivity) (le_max_left 1 a₂))
          have hk2'_ub : (k₂' : ℝ) ≤ M_1 * X₂ := by
            calc (k₂' : ℝ) ≤ max 1 b₂ * max (k₁ : ℝ) X₂ := hk₂'_hi
              _ ≤ max 1 b₂ * (max 1 a₂ * X₂) := by gcongr
              _ = M_1 * X₂ := by dsimp only [M_1]; ring
          have hinner_ge := (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le
            (by positivity : 0 < M_1) hN1 hβ hk2'_ub).2
          rw [(single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le
            (by positivity : 0 < M_1) hN1 hβ hk2'_ub).1] at hinner_ge
          calc c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β))
              ≤ (R ^ 2 * (M_1 + 1) ^ (-2 * α)) *
                  ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) := by
                gcongr; exact min_le_right _ _
            _ ≤ R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) := by simpa only [mul_assoc] using hinner_ge
            _ ≤ _ := le_add_of_nonneg_left hS_var_nn
      have hLB : C₁ * R_sum ≤ ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
        have h1 : C₁ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
            (1 / 2 : ℝ) * (S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α))) := by
          calc C₁ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))
              ≤ (c_lo_t / 2) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = (1 / 2 : ℝ) * (c_lo_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) := by ring
            _ ≤ (1 / 2 : ℝ) * S_var := mul_le_mul_of_nonneg_left hlo_t (by norm_num)
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
              (by norm_num)
        have h2 : C₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) ≤
            (1 / 2 : ℝ) * (S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α))) := by
          calc C₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))
              ≤ (c_lo_N / 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = (1 / 2 : ℝ) * (c_lo_N * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) := by
                ring
            _ ≤ (1 / 2 : ℝ) * (S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α))) :=
                mul_le_mul_of_nonneg_left hlo_N (by norm_num)
        have hlo_raw' : S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) ≤
            ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P := hlo_raw
        dsimp only [R_sum]; rw [mul_add]; linarith only [h1, h2, hlo_raw']
      exact ⟨le_iSup_sobolevEllipsoid_of_exists hup_pt (single_mode_sobolev_mem hR.le k₂') hLB,
        iSup_sobolevEllipsoid_le_of_forall (mul_nonneg hC₂_pos.le (by positivity)) hup_pt⟩
    · simp only [X₁, X₂] at hreg; simp only [hreg, ↓reduceIte]; push Not at hreg
      let R_min : ℝ := (n : ℝ) ^ (-(2 * min α αtilde) / (1 + 2 * αtilde))
      have hup_pt : ∀ g ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n g ω) - M.subjOneFunc g ω‖ ^ 2 ∂P ≤
            C₂ * R_min := by
        intro g hg
        have h0 := hup_raw g hg
        have hm_inv1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1_r
        have hnt_le : (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ R_min :=
          Real.rpow_le_rpow_of_exponent_le hn1_r
            (div_le_div_of_nonneg_right (by linarith [min_le_right α αtilde]) (by positivity))
        have hn_min_le : (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde)) ≤ R_min := by
          refine Real.rpow_le_rpow_of_exponent_le hn1_r ?_
          exact div_le_div_of_nonneg_right (by linarith [min_le_left α αtilde]) (by positivity)
        have hmid_le : ((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ) ≤ (b₂ * max a₂ 1) * R_min := by
          rcases le_or_gt k₁ k₂ with h | h
          · rw [show k₂' = k₂ from max_eq_right h]
            have hmax_le : max (k₁ : ℝ) X₂ ≤ max a₂ 1 * X₁ := max_le
              (hk₁_hi.trans (mul_le_mul_of_nonneg_right (le_max_left a₂ 1) (by positivity)))
              (hreg.le.trans (le_mul_of_one_le_left (by positivity) (le_max_right a₂ 1)))
            have hX1_inv : X₁ * ((n * m : ℕ) : ℝ)⁻¹ ≤ R_min := by
              calc X₁ * ((n * m : ℕ) : ℝ)⁻¹ = (X₁ * (n : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
                    rw [hN_cast, mul_inv]; ring
                _ ≤ (X₁ * (n : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hm_inv1 (by positivity)
                _ = (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
                    rw [mul_one]; dsimp [X₁]; exact rpow_one_div_mul_inv_gen hn_pos hαtilde
                _ ≤ R_min := hnt_le
            calc ((k₂ : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)
                ≤ (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg k₁ : (0 : ℝ) ≤
                    k₁)])
                    (by positivity)
              _ ≤ (b₂ * max (k₁ : ℝ) X₂) * ((n * m : ℕ) : ℝ)⁻¹ := by gcongr
              _ ≤ (b₂ * (max a₂ 1 * X₁)) * ((n * m : ℕ) : ℝ)⁻¹ := by gcongr
              _ = (b₂ * max a₂ 1) * (X₁ * ((n * m : ℕ) : ℝ)⁻¹) := by ring
              _ ≤ (b₂ * max a₂ 1) * R_min := mul_le_mul_of_nonneg_left hX1_inv (by positivity)
          · rw [show k₂' = k₁ from max_eq_left h.le, sub_self, zero_div]; positivity
        have hk2_tail : ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2 ≤ (a₁ ^ (-2 * α) * R ^ 2) * R_min := by
          have hk2_ge : a₁ * X₁ ≤ (k₂' + 1 : ℝ) := by
            have : (k₁ : ℝ) ≤ (k₂' : ℝ) := Nat.cast_le.mpr hk₁₂'
            linarith only [hk₁_lo, this]
          have hpow : (k₂' + 1 : ℝ) ^ (-2 * α) ≤ a₁ ^ (-2 * α) * R_min := by
            calc (k₂' + 1 : ℝ) ^ (-2 * α) ≤ (a₁ * X₁) ^ (-2 * α) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hk2_ge (by linarith)
              _ = a₁ ^ (-2 * α) * (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde)) := by
                  rw [Real.mul_rpow ha₁.le (by positivity)]
                  dsimp [X₁]; rw [rpow_one_div_rpow_neg_two_gen hn_pos hαtilde]
              _ ≤ a₁ ^ (-2 * α) * R_min := mul_le_mul_of_nonneg_left hn_min_le (by positivity)
          calc ((k₂' + 1 : ℝ) ^ (-2 * α)) * R ^ 2 ≤ (a₁ ^ (-2 * α) * R_min) * R ^ 2 :=
                mul_le_mul_of_nonneg_right hpow (sq_nonneg R)
            _ = (a₁ ^ (-2 * α) * R ^ 2) * R_min := by ring
        have hR_nn : 0 ≤ R_min := by positivity
        have hb1 : (k₁ : ℝ) / (n : ℝ) ≤ a₂ * R_min :=
          hk1_div_up.trans (mul_le_mul_of_nonneg_left hnt_le ha₂_pos.le)
        have hb2 : 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde)) ≤
            (2 * D_max * a₁ ^ (-2 * αtilde)) * R_min := by
          calc 2 * D_max * ((k₁ + 1 : ℝ) ^ (-2 * αtilde))
              ≤ 2 * D_max * (a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
                mul_le_mul_of_nonneg_left hk1_tail_up (by positivity)
            _ ≤ (2 * D_max * a₁ ^ (-2 * αtilde)) * R_min := by
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hnt_le (by positivity)
        have hb3 : 2 * (((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ)) ≤
            (2 * b₂ * max a₂ 1) * R_min := by
          calc 2 * (((k₂' : ℝ) - (k₁ : ℝ)) / ((n * m : ℕ) : ℝ))
              ≤ 2 * ((b₂ * max a₂ 1) * R_min) := mul_le_mul_of_nonneg_left hmid_le (by norm_num)
            _ = (2 * b₂ * max a₂ 1) * R_min := by ring
        dsimp only [C₂]; rw [add_mul, add_mul, add_mul, add_mul, add_mul]
        linarith only [h0, hb1, hb2, hb3, hk2_tail,
          show (0 : ℝ) ≤ (b₁ ^ (-2 * α) * R ^ 2) * R_min by positivity, hR_nn]
      let gStar : L2Unit := (R * ((k₂' + 1 : ℝ) ^ (-α))) • M.ψ k₂'
      have hLB : C₁ * R_min ≤ ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 2 ∂P := by
        have hlo_raw' : S_var + R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) ≤
            ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂' (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P := hlo_raw
        rcases le_or_gt αtilde α with hat_le | ha_lt
        · rw [show R_min = (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) by
            dsimp [R_min]; rw [min_eq_right hat_le]]
          have hC1_le : C₁ ≤ c_lo_t := (min_le_left _ _).trans (half_le_self hclot_pos.le)
          have hbias_nn : (0 : ℝ) ≤ R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) := by positivity
          calc C₁ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))
              ≤ c_lo_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
                mul_le_mul_of_nonneg_right hC1_le (by positivity)
            _ ≤ S_var := hlo_t
            _ ≤ _ := by linarith only [hlo_raw', hbias_nn]
        · rw [show R_min = (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde)) by
            dsimp [R_min]; rw [min_eq_left ha_lt.le]]
          have hmax_le : max (k₁ : ℝ) X₂ ≤ max 1 a₂ * X₁ := max_le
            (hk₁_hi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 a₂) (by positivity)))
            (hreg.le.trans (le_mul_of_one_le_left (by positivity) (le_max_left 1 a₂)))
          have hk2'_ub : (k₂' : ℝ) ≤ M_1 * X₁ := by
            calc (k₂' : ℝ) ≤ max 1 b₂ * max (k₁ : ℝ) X₂ := hk₂'_hi
              _ ≤ max 1 b₂ * (max 1 a₂ * X₁) := by gcongr
              _ = M_1 * X₁ := by dsimp only [M_1]; ring
          have hinner_ge := (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le
            (by positivity : 0 < M_1) hn1_r hαtilde hk2'_ub).2
          rw [(single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le
            (by positivity : 0 < M_1) hn1_r hαtilde hk2'_ub).1] at hinner_ge
          have hC1_le : C₁ ≤ R ^ 2 * (M_1 + 1) ^ (-2 * α) :=
            (min_le_right _ _).trans ((half_le_self hcloN_pos.le).trans (min_le_right _ _))
          calc C₁ * (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde))
              ≤ (R ^ 2 * (M_1 + 1) ^ (-2 * α)) * (n : ℝ) ^ (-(2 * α) / (1 + 2 * αtilde)) :=
                mul_le_mul_of_nonneg_right hC1_le (by positivity)
            _ ≤ R ^ 2 * ((k₂' + 1 : ℝ) ^ (-2 * α)) := by simpa only [mul_assoc] using hinner_ge
            _ ≤ _ := by linarith only [hlo_raw', hS_var_nn]
      exact ⟨le_iSup_sobolevEllipsoid_of_exists hup_pt (single_mode_sobolev_mem hR.le k₂') hLB,
        iSup_sobolevEllipsoid_le_of_forall (mul_nonneg hC₂_pos.le (by positivity)) hup_pt⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun M _ hd₁_eq _ _ _ _ _ _ _ _ ↦ ?_⟩
    exact absurd (hd₁_eq ▸ ((isPolyDecay_iff _ _ _ _).mp M.htlam).1) hd₁

end Papers.arxiv_2310_02968
