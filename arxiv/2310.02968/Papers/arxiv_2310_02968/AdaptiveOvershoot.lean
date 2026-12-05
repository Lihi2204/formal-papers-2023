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


public import Papers.arxiv_2310_02968.AdaptiveOracle
import PaperLib.Probability.Concentration.GaussianLinearForm

/-!
# Exponential Overshoot Tail Bounds for Lepskii Thresholds (Lemma S.2)

Exponential overshoot probability bounds for the data-driven Lepskii thresholds `adaptThreshF1`,
`adaptThreshF2`, and `adaptThreshG` above their oracle counterparts (Lemma S.2 and its population
counterpart) in `arXiv:2310.02968v1` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 3. Exponential overshoot bounds for Lepskii thresholds (Lemma S.2) -/

private def chiSqRate (δ C_γ : ℝ) : ℝ := δ ^ 2 / (4 * (C_γ ^ 2 + δ * C_γ))

private lemma chiSqRate_pos {δ C_γ : ℝ} (hδ : 0 < δ) (hC_γ : 0 < C_γ) :
    0 < chiSqRate δ C_γ := by
  dsimp [chiSqRate]
  positivity

private def expDecayConst (c_exp : ℝ) : ℝ := min (c_exp / 2) (1 - Real.exp (-c_exp))

private lemma expDecayConst_pos {c_exp : ℝ} (hc_exp : 0 < c_exp) :
    0 < expDecayConst c_exp := by
  have : 0 < 1 - Real.exp (-c_exp) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -c_exp < 0)]
  dsimp [expDecayConst]
  positivity

private lemma sum_Ico_le_tsum_nat_add {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑ k ∈ Finset.Ico k₁ k₂, f k) ≤ ∑' k : ℕ, f (k + k₁) := by
  have h1 : (∑ k ∈ Finset.range k₂, f k) ≤ ∑' k : ℕ, f k :=
    hf.sum_le_tsum (Finset.range k₂) (fun k _ ↦ hf0 k)
  rw [← Finset.sum_range_add_sum_Ico f hk, ← hf.sum_add_tsum_nat_add k₁] at h1
  linarith

private lemma exp_geom_sum_le {c : ℝ} (hc : 0 < c) {k₀ K : ℕ} :
    (∑ ℓ ∈ Finset.Ico k₀ (K + 1), Real.exp (-c * (ℓ : ℝ))) ≤
      (1 - Real.exp (-c))⁻¹ * Real.exp (-c * (k₀ : ℝ)) := by
  have hr_nonneg : 0 ≤ Real.exp (-c) := Real.exp_nonneg _
  have hr_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - Real.exp (-c) := by linarith
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ j : ℕ,
      Real.exp (-c * ((k₀ + j : ℕ) : ℝ)) = Real.exp (-c * (k₀ : ℝ)) * (Real.exp (-c)) ^ j := by
    intro j
    push_cast
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : (∑ j ∈ Finset.range (K + 1 - k₀), (Real.exp (-c)) ^ j) ≤ (1 - Real.exp (-c))⁻¹ := by
    rw [geom_sum_eq hr_lt1.ne]
    have hnum : (Real.exp (-c)) ^ (K + 1 - k₀) - 1 ≤ 0 := by
      have : (Real.exp (-c)) ^ (K + 1 - k₀) ≤ 1 := pow_le_one₀ hr_nonneg hr_lt1.le
      linarith
    have hden : Real.exp (-c) - 1 < 0 := by linarith
    calc ((Real.exp (-c)) ^ (K + 1 - k₀) - 1) / (Real.exp (-c) - 1)
        = (1 - (Real.exp (-c)) ^ (K + 1 - k₀)) / (1 - Real.exp (-c)) := by
          rw [div_eq_div_iff hden.ne h1r_pos.ne']
          ring
      _ ≤ (1 - 0) / (1 - Real.exp (-c)) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg (K + 1 - k₀)]) h1r_pos.le
      _ = (1 - Real.exp (-c))⁻¹ := by rw [sub_zero, one_div]
  calc Real.exp (-c * (k₀ : ℝ)) * (∑ j ∈ Finset.range (K + 1 - k₀), (Real.exp (-c)) ^ j)
      ≤ Real.exp (-c * (k₀ : ℝ)) * (1 - Real.exp (-c))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_nonneg _)
    _ = (1 - Real.exp (-c))⁻¹ * Real.exp (-c * (k₀ : ℝ)) := by ring

private lemma tlam_add_inv_le_of_rpow_le {m n K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) {αtilde d₂ C_lo : ℝ} (hαt : M.αtilde = αtilde)
    (hd₂ : M.d₂ = d₂) (hn : 1 ≤ n) (hαtilde : 0 < αtilde) (hC_lo : 0 < C_lo)
    (hK : C_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (K : ℝ)) :
    ∀ i : ℕ, K ≤ i →
      (M.tlam i : ℝ) + (n : ℝ)⁻¹ ≤
        (max 1 d₂ * C_lo ^ (-1 - 2 * αtilde) + 1) * (n : ℝ)⁻¹ := by
  intro i hi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK
  have htlam_b := ((isPolyDecay_iff _ _ _ _).mp M.htlam).2.2 i
  rw [hαt, hd₂] at htlam_b
  have hK_le_i : (K : ℝ) ≤ (i + 1 : ℝ) := by
    have : K ≤ i + 1 := by omega
    exact_mod_cast this
  have hrp1 : (i + 1 : ℝ) ^ (-1 - 2 * αtilde) ≤ (K : ℝ) ^ (-1 - 2 * αtilde) :=
    Real.rpow_le_rpow_of_nonpos hK_pos hK_le_i (by linarith)
  have hrp2 : (K : ℝ) ^ (-1 - 2 * αtilde) ≤
      (C_lo * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ^ (-1 - 2 * αtilde) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hK (by linarith)
  have h12at : 1 + 2 * αtilde ≠ 0 := by linarith
  have hn_pow : ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ^ (-1 - 2 * αtilde) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_neg_one]
    congr 1
    field_simp [h12at]
    ring
  have htlam_le : (M.tlam i : ℝ) ≤ (max 1 d₂ * C_lo ^ (-1 - 2 * αtilde)) * (n : ℝ)⁻¹ := by
    calc (M.tlam i : ℝ) ≤ d₂ * ((i + 1 : ℝ) ^ (-1 - 2 * αtilde)) := htlam_b.2
      _ ≤ max 1 d₂ * ((i + 1 : ℝ) ^ (-1 - 2 * αtilde)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (by positivity)
      _ ≤ max 1 d₂ * (C_lo ^ (-1 - 2 * αtilde) * (n : ℝ)⁻¹) := by
          have h3 := hrp1.trans hrp2
          rw [Real.mul_rpow hC_lo.le (by positivity), hn_pow] at h3
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (max 1 d₂ * C_lo ^ (-1 - 2 * αtilde)) * (n : ℝ)⁻¹ := by ring
  linarith

private lemma union_exp_rpow_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k_star k N : ℕ} (hk_gt : k_star < k)
    {c_exp : ℝ} (hc_exp : 0 < c_exp) {F : ℕ → Set Ω} {E : Set Ω}
    (hsub : E ⊆ ⋃ ℓ ∈ Finset.Ico k (N + 1), F ℓ)
    (hterm : ∀ ℓ ∈ Finset.Ico k (N + 1), P.real (F ℓ) ≤ Real.exp (-c_exp * (ℓ : ℝ))) :
    (P.real E) ^ (1 / 2 : ℝ) ≤
      (expDecayConst c_exp)⁻¹ * Real.exp (-expDecayConst c_exp * (k_star : ℝ)) := by
  let A_pref : ℝ := (1 - Real.exp (-c_exp))⁻¹
  have hA_pref : 1 ≤ A_pref := by
    have hr1 : 0 < 1 - Real.exp (-c_exp) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -c_exp < 0)]
    have hr2 : 1 - Real.exp (-c_exp) ≤ 1 := by linarith [Real.exp_nonneg (-c_exp)]
    exact (one_le_inv₀ hr1).mpr hr2
  let c : ℝ := expDecayConst c_exp
  have hc_pos : 0 < c := expDecayConst_pos hc_exp
  have hbiUnion : P.real (⋃ ℓ ∈ Finset.Ico k (N + 1), F ℓ) ≤
      ∑ ℓ ∈ Finset.Ico k (N + 1), P.real (F ℓ) := by
    calc P.real (⋃ ℓ ∈ Finset.Ico k (N + 1), F ℓ)
        = (P (⋃ ℓ ∈ Finset.Ico k (N + 1), F ℓ)).toReal := rfl
      _ ≤ (∑ ℓ ∈ Finset.Ico k (N + 1), P (F ℓ)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
            (measure_biUnion_finset_le _ _)
      _ = ∑ ℓ ∈ Finset.Ico k (N + 1), P.real (F ℓ) :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _
  have hp_le : P.real E ≤ A_pref * Real.exp (-c_exp * (k_star : ℝ)) := by
    calc P.real E
        ≤ P.real (⋃ ℓ ∈ Finset.Ico k (N + 1), F ℓ) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ ℓ ∈ Finset.Ico k (N + 1), P.real (F ℓ) := hbiUnion
      _ ≤ ∑ ℓ ∈ Finset.Ico k (N + 1), Real.exp (-c_exp * (ℓ : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ A_pref * Real.exp (-c_exp * (k : ℝ)) := exp_geom_sum_le hc_exp
      _ ≤ A_pref * Real.exp (-c_exp * (k_star : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hks_le : (k_star : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_gt.le
          nlinarith
  have hrpow1 : (P.real E) ^ (1 / 2 : ℝ) ≤
      (A_pref * Real.exp (-c_exp * (k_star : ℝ))) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow measureReal_nonneg hp_le (by norm_num)
  have hrpow2 : (A_pref * Real.exp (-c_exp * (k_star : ℝ))) ^ (1 / 2 : ℝ) =
      A_pref ^ (1 / 2 : ℝ) * Real.exp (-(c_exp / 2) * (k_star : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  have hA_half : A_pref ^ (1 / 2 : ℝ) ≤ A_pref := by
    calc A_pref ^ (1 / 2 : ℝ) ≤ A_pref ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA_pref (by norm_num)
      _ = A_pref := Real.rpow_one A_pref
  have hA_cinv : A_pref ≤ c⁻¹ := by
    dsimp only [A_pref, c, expDecayConst]
    exact inv_anti₀ hc_pos (min_le_right _ _)
  have hexp_le : Real.exp (-(c_exp / 2) * (k_star : ℝ)) ≤ Real.exp (-c * (k_star : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hc1 : c ≤ c_exp / 2 := min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) k_star]
  calc (P.real E) ^ (1 / 2 : ℝ)
      ≤ A_pref ^ (1 / 2 : ℝ) * Real.exp (-(c_exp / 2) * (k_star : ℝ)) := hrpow1.trans_eq hrpow2
    _ ≤ c⁻¹ * Real.exp (-c * (k_star : ℝ)) :=
        mul_le_mul (hA_half.trans hA_cinv) hexp_le (Real.exp_nonneg _) (by positivity)

private lemma overshoot_union_rpow_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P) {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {n k_star k N : ℕ} (hn : 1 ≤ n) (hk_gt : k_star < k)
    {C_γ c_t : ℝ} (hC_γ : 0 < C_γ) (hc_t : 0 < c_t)
    (hγ_le : ∀ i : ℕ, k - 1 ≤ i → γ i ≤ C_γ * (n : ℝ)⁻¹)
    {E : Set Ω}
    (hsub : E ⊆ ⋃ ℓ ∈ Finset.Ico k (N + 1),
      {ω | ∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * (Z i ω ^ 2 - 1) > c_t * ((ℓ : ℝ) / (n : ℝ))}) :
    (P.real E) ^ (1 / 2 : ℝ) ≤
      (expDecayConst (chiSqRate c_t C_γ))⁻¹ *
        Real.exp (-expDecayConst (chiSqRate c_t C_γ) * (k_star : ℝ)) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c_exp : ℝ := chiSqRate c_t C_γ
  have hc_exp : 0 < c_exp := chiSqRate_pos hc_t hC_γ
  refine union_exp_rpow_half_le hk_gt hc_exp hsub fun ℓ hℓ ↦ ?_
  rcases Finset.mem_Ico.mp hℓ with ⟨hk_le_ℓ, _⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail := measureReal_sum_Ico_mul_gaussianReal_sq_sub_one_gt_le hind hZ hγ
    (show k - 1 < ℓ by omega) (show 0 < C_γ * (n : ℝ)⁻¹ by positivity)
    (fun i hi ↦ hγ_le i (Finset.mem_Ico.mp hi).1) (show 0 < c_t * ((ℓ : ℝ) / (n : ℝ)) by positivity)
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hcard_le : ((ℓ - (k - 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hden1 : 0 < 4 * (((ℓ - (k - 1) : ℕ) : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2 +
      c_t * ((ℓ : ℝ) / (n : ℝ)) * (C_γ * (n : ℝ)⁻¹)) := by positivity
  have hden2 : 4 * (((ℓ - (k - 1) : ℕ) : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2 +
      c_t * ((ℓ : ℝ) / (n : ℝ)) * (C_γ * (n : ℝ)⁻¹)) ≤
      4 * (C_γ ^ 2 + c_t * C_γ) * ((ℓ : ℝ) / (n : ℝ) ^ 2) := by
    have h1 : ((ℓ - (k - 1) : ℕ) : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2 ≤
        C_γ ^ 2 * ((ℓ : ℝ) / (n : ℝ) ^ 2) := by
      calc ((ℓ - (k - 1) : ℕ) : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2
          ≤ (ℓ : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_γ ^ 2 * ((ℓ : ℝ) / (n : ℝ) ^ 2) := by rw [div_eq_mul_inv]; ring
    have h2 : c_t * ((ℓ : ℝ) / (n : ℝ)) * (C_γ * (n : ℝ)⁻¹) =
        c_t * C_γ * ((ℓ : ℝ) / (n : ℝ) ^ 2) := by rw [div_eq_mul_inv]; ring
    nlinarith
  have hquot_eq : -(c_t * ((ℓ : ℝ) / (n : ℝ))) ^ 2 /
      (4 * (C_γ ^ 2 + c_t * C_γ) * ((ℓ : ℝ) / (n : ℝ) ^ 2)) = -c_exp * (ℓ : ℝ) := by
    dsimp only [c_exp, chiSqRate]
    field_simp [hn_pos.ne', hℓ_pos.ne', (by positivity : C_γ ^ 2 + c_t * C_γ ≠ 0)]
  have hpos_le : (c_t * ((ℓ : ℝ) / (n : ℝ))) ^ 2 /
      (4 * (C_γ ^ 2 + c_t * C_γ) * ((ℓ : ℝ) / (n : ℝ) ^ 2)) ≤
      (c_t * ((ℓ : ℝ) / (n : ℝ))) ^ 2 /
        (4 * (((ℓ - (k - 1) : ℕ) : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2 +
          c_t * ((ℓ : ℝ) / (n : ℝ)) * (C_γ * (n : ℝ)⁻¹))) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden2
  have hneg_div : -(c_t * ((ℓ : ℝ) / (n : ℝ))) ^ 2 /
      (4 * (((ℓ - (k - 1) : ℕ) : ℝ) * (C_γ * (n : ℝ)⁻¹) ^ 2 +
        c_t * ((ℓ : ℝ) / (n : ℝ)) * (C_γ * (n : ℝ)⁻¹))) ≤
      -(c_t * ((ℓ : ℝ) / (n : ℝ))) ^ 2 /
        (4 * (C_γ ^ 2 + c_t * C_γ) * ((ℓ : ℝ) / (n : ℝ) ^ 2)) := by
    simpa only [neg_div] using neg_le_neg hpos_le
  exact hneg_div.trans_eq hquot_eq

private lemma gaussian_union_rpow_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ k : ℕ, HasLaw (Z k) (gaussianReal 0 1) P)
    {μ v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k)
    {m n k_star k N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hk_gt : k_star < k)
    {C_γ δ₀ : ℝ} (hC_γ : 0 < C_γ) (hδ₀ : 0 < δ₀)
    (hμ_sq : ∀ ℓ ∈ Finset.Ico k (N + 1),
      (∑ i ∈ Finset.Ico (k - 1) ℓ, μ i ^ 2) ≤ (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))
    (hv_le : ∀ i : ℕ, k - 1 ≤ i → v i ≤ C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ))
    {E : Set Ω}
    (hsub : E ⊆ ⋃ ℓ ∈ Finset.Ico k (N + 1),
      {ω | ∑ i ∈ Finset.Ico (k - 1) ℓ, (2 * μ i * √(v i)) * Z i ω >
        δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))}) :
    let c_exp : ℝ := δ₀ ^ 2 / (16 * C_γ)
    (P.real E) ^ (1 / 2 : ℝ) ≤
      (expDecayConst c_exp)⁻¹ * Real.exp (-expDecayConst c_exp * (k_star : ℝ)) := by
  dsimp only
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let c_exp : ℝ := δ₀ ^ 2 / (16 * C_γ)
  have hc_exp : 0 < c_exp := by positivity
  refine union_exp_rpow_half_le hk_gt hc_exp hsub fun ℓ hℓ ↦ ?_
  rcases Finset.mem_Ico.mp hℓ with ⟨hk_le_ℓ, _⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let s : Finset ℕ := Finset.Ico (k - 1) ℓ
  let a : ℕ → ℝ := fun i ↦ 2 * μ i * √(v i)
  let V : ℝ := 8 * C_γ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) ^ 2
  have hV_pos : 0 < V := by positivity
  let Vnn : ℝ≥0 := ⟨V, hV_pos.le⟩
  have hvar_sum : ∑ i ∈ s, (a i) ^ 2 * ((1 : ℝ≥0) : ℝ) ≤ V := by
    have hrew : ∑ i ∈ s, (a i) ^ 2 * ((1 : ℝ≥0) : ℝ) =
        4 * ∑ i ∈ s, μ i ^ 2 * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a]
      rw [mul_one, mul_pow, mul_pow, Real.sq_sqrt (hv i)]
      ring
    have hstep1 : 4 * ∑ i ∈ s, μ i ^ 2 * v i ≤
        4 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ)) * ∑ i ∈ s, μ i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_ge : k - 1 ≤ i := (Finset.mem_Ico.mp hi).1
      calc 4 * (μ i ^ 2 * v i)
          ≤ 4 * (μ i ^ 2 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hv_le i hi_ge) (sq_nonneg _)) (by norm_num)
        _ = 4 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ)) * μ i ^ 2 := by ring
    have hstep2 : 4 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ)) * ∑ i ∈ s, μ i ^ 2 ≤
        4 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ)) * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (hμ_sq ℓ hℓ) (by positivity)
    have hm1_inv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [inv_eq_one_div, show 2 * (m : ℝ)⁻¹ = 2 / (m : ℝ) by ring, div_le_div_iff₀ hm1_pos hm_pos]
      linarith
    have hstep3 : 4 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ)) * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) ≤
        V := by
      have hLHS : 4 * (C_γ * (n : ℝ)⁻¹ / ((m - 1 : ℕ) : ℝ)) * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) =
          (4 * C_γ * (ℓ : ℝ) * (n : ℝ)⁻¹ ^ 2 * (m : ℝ)⁻¹) * ((m - 1 : ℕ) : ℝ)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      have hRHS : V = (4 * C_γ * (ℓ : ℝ) * (n : ℝ)⁻¹ ^ 2 * (m : ℝ)⁻¹) * (2 * (m : ℝ)⁻¹) := by
        dsimp [V]
        rw [div_eq_mul_inv, mul_pow, mul_inv]
        ring
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_left hm1_inv (by positivity)
    exact hrew.trans_le (hstep1.trans (hstep2.trans hstep3))
  have hsg₀ := hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal hind hZ a s
  have hproxy_coe :
      ((∑ i ∈ s, NNReal.mk (a i ^ 2) (sq_nonneg _) * (1 : ℝ≥0) : ℝ≥0) : ℝ) ≤ (Vnn : ℝ) := by
    have h1 : ((∑ i ∈ s, NNReal.mk (a i ^ 2) (sq_nonneg _) * (1 : ℝ≥0) : ℝ≥0) : ℝ) =
        ∑ i ∈ s, a i ^ 2 * ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [NNReal.coe_mul, NNReal.coe_mk]
    rw [h1]
    exact hvar_sum
  have hsg : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, a i * Z i ω) Vnn P :=
    ⟨hsg₀.integrable_exp_mul, fun u ↦ (hsg₀.mgf_le u).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hproxy_coe (sq_nonneg u))
        (by norm_num)))⟩
  let t : ℝ := δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))
  have ht_nn : 0 ≤ t := by positivity
  have hmono : P.real {ω | ∑ i ∈ s, a i * Z i ω > t} ≤ P.real {ω | t ≤ ∑ i ∈ s, a i * Z i ω} :=
    measureReal_mono (fun ω (hω : ∑ i ∈ s, a i * Z i ω > t) ↦ le_of_lt hω) (measure_ne_top P _)
  have hbound := hsg.measure_ge_le ht_nn
  have hexp_eq : -t ^ 2 / (2 * (Vnn : ℝ)) = -c_exp * (ℓ : ℝ) := by
    have hVnn : (Vnn : ℝ) = V := rfl
    rw [hVnn]
    dsimp only [t, V, c_exp]
    field_simp [hn_pos.ne', hm_pos.ne', hℓ_pos.ne', hC_γ.ne']
    ring
  exact (hmono.trans hbound).trans_eq (congrArg Real.exp hexp_eq)

private lemma hasLaw_stdGaussian_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal μ (NNReal.mk v hv.le)) P) :
    HasLaw (fun ω ↦ (X ω - μ) / √v) (gaussianReal 0 1) P := by
  have hsub := gaussianReal_sub_const hX μ
  have hmul := gaussianReal_const_mul hsub (√v)⁻¹
  have hvar : NNReal.mk (((√v)⁻¹) ^ 2) (sq_nonneg _) * NNReal.mk v hv.le = 1 := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  have hlaw : HasLaw (fun ω ↦ (√v)⁻¹ * (X ω - μ)) (gaussianReal 0 1) P := by
    simpa only [sub_self, mul_zero, hvar] using hmul
  refine hlaw.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [div_eq_inv_mul]

private lemma adaptThreshF2_eq_imp_exists {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (τ₂ : ℝ) (Y : Fin m → ℕ → ℝ) {k₂ : ℕ} (hk₂_gt : 1 < k₂)
    (heq : adaptThreshF2 M.ψ n τ₂ Y = k₂) :
    k₂ ≤ Nat.sqrt (n * m) ∧
    ∃ ℓ ∈ Finset.Ico k₂ (Nat.sqrt (n * m) + 1),
      τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) <
        ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (otherSubjMean Y i) ^ 2 := by
  obtain ⟨_, hk₂_leM, _, hk₂_min⟩ := adaptThreshF2_spec hm hn M.ψ τ₂ Y
  rw [heq] at hk₂_leM hk₂_min
  refine ⟨hk₂_leM, ?_⟩
  by_contra hall
  push Not at hall
  have hle := hk₂_min (k₂ - 1) (by omega) (by omega) fun ℓ hlt hℓM ↦ by
    rw [norm_doubleThreshEstF_one_sub_sq M.ψ (by omega) (by omega)]
    exact hall ℓ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  omega

private lemma adaptThreshF1_eq_imp_exists {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hn : 1 ≤ n)
    (τ₁ : ℝ) (Y : Fin m → ℕ → ℝ) {k₁ : ℕ} (hk₁_gt : 1 < k₁)
    (heq : adaptThreshF1 M.ψ n τ₁ Y = k₁) :
    k₁ ≤ Nat.sqrt n ∧
    ∃ ℓ ∈ Finset.Ico k₁ (Nat.sqrt n + 1),
      τ₁ * (ℓ : ℝ) / (n : ℝ) <
        ∑ i ∈ Finset.Ico (k₁ - 1) ℓ, (subjOneObs Y i - otherSubjMean Y i) ^ 2 := by
  obtain ⟨_, hk₁_leM, _, hk₁_min⟩ := adaptThreshF1_spec hn M.ψ τ₁ Y
  rw [heq] at hk₁_leM hk₁_min
  refine ⟨hk₁_leM, ?_⟩
  by_contra hall
  push Not at hall
  have hle := hk₁_min (k₁ - 1) (by omega) (by omega) fun ℓ hlt hℓM ↦ by
    rw [norm_doubleThreshEstF_left_sub_sq M.ψ (by omega) hℓM]
    exact hall ℓ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  omega

private lemma adaptThreshG_eq_imp_exists {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (τ : ℝ) (Y : Fin m → ℕ → ℝ) {k : ℕ} (hk_gt : 1 < k)
    (heq : adaptThreshG M.ψ n τ Y = k) :
    k ≤ Nat.sqrt (n * m) ∧
    ∃ ℓ ∈ Finset.Ico k (Nat.sqrt (n * m) + 1),
      τ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) <
        ∑ i ∈ Finset.Ico (k - 1) ℓ, (allSubjMean Y i) ^ 2 := by
  obtain ⟨_, hk_leM, _, hk_min⟩ := adaptThreshG_spec hm hn M.ψ τ Y
  rw [heq] at hk_leM hk_min
  refine ⟨hk_leM, ?_⟩
  by_contra hall
  push Not at hall
  have hle := hk_min (k - 1) (by omega) (by omega) fun ℓ hlt hℓM ↦ by
    rw [norm_threshEstG_sub_sq M.ψ (by omega)]
    exact hall ℓ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  omega

/-- Overshoot tail bound for `adaptThreshF2` (`\hat{k}_2 > k_2^*`) in Lemma S.2. -/
private lemma overshoot_adaptThreshF2 {α R αtilde d₁ d₂ τ₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hτ₂ : 6 < τ₂) :
    ∃ c > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∀ k₂ : ℕ, oracleThreshF2 M n gStar < k₂ →
          (P.real {ω | adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω) = k₂}) ^ (1 / 2 : ℝ) ≤
            c⁻¹ * Real.exp (-c * (oracleThreshF2 M n gStar : ℝ)) := by
  obtain ⟨C₂_lo, hC₂_lo, _, _, hk₂_bnds⟩ := oracleThreshF2_bounds hα hR hαtilde hd₁
  let δ₀ : ℝ := (τ₂ - 4) / 2
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  let c_t : ℝ := δ₀ / 2
  have hc_t : 0 < c_t := by dsimp [c_t]; positivity
  let C_γ : ℝ := max 1 d₂ * C₂_lo ^ (-1 - 2 * αtilde) + 1
  have hC_γ : 0 < C_γ := by positivity
  let c₁ : ℝ := expDecayConst (chiSqRate c_t C_γ)
  have hc₁ : 0 < c₁ := expDecayConst_pos (chiSqRate_pos hc_t hC_γ)
  let c₂ : ℝ := expDecayConst (δ₀ ^ 2 / (16 * C_γ))
  have hc₂ : 0 < c₂ := expDecayConst_pos (by positivity)
  let c : ℝ := min (c₁ / 2) (c₂ / 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar k₂ hk₂_gt ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := M.isProbabilityMeasure
  let k₂_star : ℕ := oracleThreshF2 M n gStar
  obtain ⟨hk₂s_ge1, hk₂s_bias, _⟩ := oracleThreshF2_spec M (by omega) hn gStar
  have hk₂s_lo : C₂_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (k₂_star : ℝ) := by
    have h1 := (hk₂_bnds M hαt hd₁_eq hd₂_eq (by omega) hn gStar hgStar).1
    have hn_le_N : (n : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right n (by omega)
    have hrp := Real.rpow_le_rpow (by positivity) hn_le_N (by positivity : 0 ≤ 1 / (1 + 2 * αtilde))
    exact (mul_le_mul_of_nonneg_left hrp hC₂_lo.le).trans h1
  let N₂ : ℕ := Nat.sqrt (n * m)
  by_cases hk₂_leN : k₂ ≤ N₂
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let μ : ℕ → ℝ := fun i ↦ ⟪gStar, M.ψ i⟫_ℝ
    let γ : ℕ → ℝ := fun i ↦ (M.tlam i : ℝ) + (n : ℝ)⁻¹
    let v : ℕ → ℝ := fun i ↦ γ i / ((m - 1 : ℕ) : ℝ)
    have hv_pos : ∀ i : ℕ, 0 < v i := fun _ ↦ by dsimp [v, γ]; positivity
    let Z : ℕ → Ω → ℝ := fun i ω ↦ (otherSubjMean (M.obsMatrix n gStar ω) i - μ i) / √(v i)
    have hZ_law : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
      have hraw := otherSubjMean_hasLaw M hm hn gStar i
      have hvar_eq : M.obsVar n i / ((m - 1 : ℕ) : ℝ≥0) = NNReal.mk (v i) (hv_pos i).le := by
        ext
        rw [NNReal.coe_div, NNReal.coe_natCast, M.coe_obsVar]
        dsimp [v, γ]
      rw [hvar_eq] at hraw
      exact hasLaw_stdGaussian_of_gaussianReal (hv_pos i) hraw
    have hZ_ind : iIndepFun Z P :=
      (otherSubjMean_iIndepFun M n gStar).comp (fun i x ↦ (x - μ i) / √(v i)) fun _ ↦ by fun_prop
    have hμ_sum : ∀ ℓ ∈ Finset.Ico k₂ (N₂ + 1),
        (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, μ i ^ 2) ≤ (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
      intro ℓ hℓ_mem
      rcases Finset.mem_Ico.mp hℓ_mem with ⟨hk₂_le_ℓ, _⟩
      have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
        simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
          M.ψ.summable_inner_mul_inner gStar gStar
      have h1 := sum_Ico_le_tsum_nat_add hg_sum (fun _ ↦ sq_nonneg _)
        (show k₂ - 1 ≤ ℓ by omega)
      have h2 : (∑' k : ℕ, ⟪M.ψ (k + (k₂ - 1)), gStar⟫_ℝ ^ 2) ≤
          oracleBiasF M gStar (k₂ - 1) := by
        have hs1 := (summable_nat_add_iff (k₂ - 1)).mpr hg_sum
        have hs2 : Summable (fun k : ℕ ↦ (M.tlam (k + (k₂ - 1)) : ℝ)) :=
          (summable_nat_add_iff _).mpr M.summable_tlam
        rw [oracleBiasF_def, hs1.tsum_add hs2]
        exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ (M.tlam _).coe_nonneg)
      have hpt_eq : (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, μ i ^ 2) =
          ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, ⟪M.ψ i, gStar⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; rw [real_inner_comm]
      rw [hpt_eq]
      have hks_le_ℓ : (k₂_star : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      exact h1.trans (h2.trans ((oracleBiasF_antitone M gStar (by omega)).trans
        (hk₂s_bias.trans hks_le_ℓ)))
    let E : Set Ω := {ω | adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω) = k₂}
    let E₁ : Set Ω := ⋃ ℓ ∈ Finset.Ico k₂ (N₂ + 1),
      {ω | ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, γ i * (Z i ω ^ 2 - 1) > c_t * ((ℓ : ℝ) / (n : ℝ))}
    let E₂ : Set Ω := ⋃ ℓ ∈ Finset.Ico k₂ (N₂ + 1),
      {ω | ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (2 * μ i * √(v i)) * Z i ω >
        δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))}
    have hsub : E ⊆ E₁ ∪ E₂ := by
      intro ω hω
      simp only [E, E₁, E₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
      obtain ⟨_, ℓ, hℓ_mem, hℓ_gt⟩ := adaptThreshF2_eq_imp_exists M (by omega) hn τ₂ _
        (by omega : 1 < k₂) hω
      rcases Finset.mem_Ico.mp hℓ_mem with ⟨hk₂_le_ℓ, _⟩
      have htlam_sum : (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (M.tlam i : ℝ)) ≤
          (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
        have h1 := sum_Ico_le_tsum_nat_add M.summable_tlam
          (fun k ↦ (M.tlam k).coe_nonneg) (show k₂ - 1 ≤ ℓ by omega)
        have h2 : (∑' k : ℕ, (M.tlam (k + (k₂ - 1)) : ℝ)) ≤ oracleBiasF M gStar (k₂ - 1) := by
          have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ (k + (k₂ - 1)), gStar⟫_ℝ ^ 2) := by
            refine (summable_nat_add_iff (f := fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) (k₂ - 1)).mpr ?_
            simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
              M.ψ.summable_inner_mul_inner gStar gStar
          have hs2 : Summable (fun k : ℕ ↦ (M.tlam (k + (k₂ - 1)) : ℝ)) :=
            (summable_nat_add_iff _).mpr M.summable_tlam
          rw [oracleBiasF_def, hg_sum.tsum_add hs2]
          exact le_add_of_nonneg_left (tsum_nonneg fun _ ↦ sq_nonneg _)
        have hks_le_ℓ : (k₂_star : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
        exact h1.trans (h2.trans ((oracleBiasF_antitone M gStar (by omega)).trans
          (hk₂s_bias.trans hks_le_ℓ)))
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hv_sum : (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i) ≤
          3 * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) := by
        have hcard : ((ℓ - (k₂ - 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        have hsum_v : (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i) =
            ((m - 1 : ℕ) : ℝ)⁻¹ *
              ((∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (M.tlam i : ℝ)) +
                ((ℓ - (k₂ - 1) : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
          simp_rw [v, γ, div_eq_inv_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Nat.card_Ico, nsmul_eq_mul]
        have hratio : ((m : ℝ) + 1) / ((m - 1 : ℕ) : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hm1_pos, hm1_cast]
          linarith
        calc (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i)
            = ((m - 1 : ℕ) : ℝ)⁻¹ *
                ((∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (M.tlam i : ℝ)) +
                  ((ℓ - (k₂ - 1) : ℕ) : ℝ) * (n : ℝ)⁻¹) := hsum_v
          _ ≤ ((m - 1 : ℕ) : ℝ)⁻¹ *
                ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) + (ℓ : ℝ) * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (add_le_add htlam_sum (mul_le_mul_of_nonneg_right hcard (by positivity)))
                (by positivity)
          _ = (((m : ℝ) + 1) / ((m - 1 : ℕ) : ℝ)) * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) := by
              field_simp [hn_pos.ne', hm_pos.ne', hm1_pos.ne']
              ring
          _ ≤ 3 * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
      have hexpand : (∑ i ∈ Finset.Ico (k₂ - 1) ℓ,
          (otherSubjMean (M.obsMatrix n gStar ω) i) ^ 2) =
          (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, μ i ^ 2) +
            (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i) +
            (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i * (Z i ω ^ 2 - 1)) +
            (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (2 * μ i * √(v i)) * Z i ω) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hobs_eq : otherSubjMean (M.obsMatrix n gStar ω) i = μ i + √(v i) * Z i ω := by
          dsimp [Z]
          rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hv_pos i)), add_sub_cancel]
        rw [hobs_eq]
        have hvsq : (√(v i) * Z i ω) ^ 2 = v i * Z i ω ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hv_pos i).le]
        linarith [show (μ i + √(v i) * Z i ω) ^ 2 =
          μ i ^ 2 + (√(v i) * Z i ω) ^ 2 + (2 * μ i * √(v i)) * Z i ω by ring]
      have hsum_gt : 2 * δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) <
          (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i * (Z i ω ^ 2 - 1)) +
            (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, (2 * μ i * √(v i)) * Z i ω) := by
        have hτ_eq : τ₂ * (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) =
            4 * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) + 2 * δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) := by
          dsimp only [δ₀]; ring
        linarith [hℓ_gt, hμ_sum ℓ hℓ_mem, hv_sum]
      by_cases hA : δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) <
          ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i * (Z i ω ^ 2 - 1)
      · left
        refine ⟨ℓ, hℓ_mem, ?_⟩
        have hv_eq : (∑ i ∈ Finset.Ico (k₂ - 1) ℓ, v i * (Z i ω ^ 2 - 1)) =
            ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, γ i * (Z i ω ^ 2 - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [v, γ]
          ring
        rw [hv_eq] at hA
        have hhalf_le : (1 / 2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hm_pos, hm1_cast]
          linarith
        have hct_le : c_t * ((ℓ : ℝ) / (n : ℝ)) ≤
            ((m - 1 : ℕ) : ℝ) * (δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))) := by
          have h1 : c_t * ((ℓ : ℝ) / (n : ℝ)) =
              (1 / 2 : ℝ) * (δ₀ * ((ℓ : ℝ) / (n : ℝ))) := by
            dsimp only [c_t]; ring
          have h2 : ((m - 1 : ℕ) : ℝ) * (δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))) =
              (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * (δ₀ * ((ℓ : ℝ) / (n : ℝ))) := by
            field_simp [hn_pos.ne', hm_pos.ne']
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right hhalf_le (by positivity)
        have hlt : ((m - 1 : ℕ) : ℝ) * (δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ)))) <
            ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, γ i * (Z i ω ^ 2 - 1) := by
          calc ((m - 1 : ℕ) : ℝ) * (δ₀ * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))))
              < ((m - 1 : ℕ) : ℝ) *
                  (((m - 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, γ i * (Z i ω ^ 2 - 1)) :=
                mul_lt_mul_of_pos_left hA hm1_pos
            _ = ∑ i ∈ Finset.Ico (k₂ - 1) ℓ, γ i * (Z i ω ^ 2 - 1) := by
                rw [← mul_assoc, mul_inv_cancel₀ hm1_pos.ne', one_mul]
        exact hct_le.trans_lt hlt
      · right
        refine ⟨ℓ, hℓ_mem, ?_⟩
        linarith
    have hγ_le : ∀ i : ℕ, k₂ - 1 ≤ i → γ i ≤ C_γ * (n : ℝ)⁻¹ := fun i hi ↦
      tlam_add_inv_le_of_rpow_le M hαt hd₂_eq hn hαtilde hC₂_lo hk₂s_lo i (by omega)
    have hE₁ : (P.real E₁) ^ (1 / 2 : ℝ) ≤ c₁⁻¹ * Real.exp (-c₁ * (k₂_star : ℝ)) :=
      overshoot_union_rpow_half_le (γ := γ) hZ_ind hZ_law (fun _ ↦ by dsimp [γ]; positivity)
        hn hk₂_gt hC_γ hc_t hγ_le (Set.Subset.refl E₁)
    have hE₂ : (P.real E₂) ^ (1 / 2 : ℝ) ≤ c₂⁻¹ * Real.exp (-c₂ * (k₂_star : ℝ)) :=
      gaussian_union_rpow_half_le hZ_ind hZ_law (fun i ↦ (hv_pos i).le)
        hm hn hk₂_gt hC_γ hδ₀ hμ_sum
        (fun i hi ↦ div_le_div_of_nonneg_right (hγ_le i hi) hm1_pos.le) (Set.Subset.refl E₂)
    have hP_le : P.real E ≤ P.real E₁ + P.real E₂ :=
      (measureReal_mono hsub).trans (measureReal_union_le E₁ E₂)
    have hsqrt_le : (P.real E) ^ (1 / 2 : ℝ) ≤
        (P.real E₁) ^ (1 / 2 : ℝ) + (P.real E₂) ^ (1 / 2 : ℝ) := by
      simp only [← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_sqrt hP_le).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      nlinarith [Real.sq_sqrt (measureReal_nonneg (μ := P) (s := E₁)),
        Real.sq_sqrt (measureReal_nonneg (μ := P) (s := E₂)),
        Real.sqrt_nonneg (P.real E₁), Real.sqrt_nonneg (P.real E₂)]
    have hc1_le : c₁⁻¹ ≤ (1 / 2 : ℝ) * c⁻¹ := by
      have h2c : 2 * c ≤ c₁ := by have := min_le_left (c₁ / 2) (c₂ / 2); dsimp [c]; linarith
      calc c₁⁻¹ ≤ (2 * c)⁻¹ := inv_anti₀ (by positivity) h2c
        _ = (1 / 2 : ℝ) * c⁻¹ := by rw [mul_inv]; ring
    have hc2_le : c₂⁻¹ ≤ (1 / 2 : ℝ) * c⁻¹ := by
      have h2c : 2 * c ≤ c₂ := by have := min_le_right (c₁ / 2) (c₂ / 2); dsimp [c]; linarith
      calc c₂⁻¹ ≤ (2 * c)⁻¹ := inv_anti₀ (by positivity) h2c
        _ = (1 / 2 : ℝ) * c⁻¹ := by rw [mul_inv]; ring
    have hexp1_le : Real.exp (-c₁ * (k₂_star : ℝ)) ≤ Real.exp (-c * (k₂_star : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le1 : c ≤ c₁ := (min_le_left (c₁ / 2) (c₂ / 2)).trans (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) k₂_star]
    have hexp2_le : Real.exp (-c₂ * (k₂_star : ℝ)) ≤ Real.exp (-c * (k₂_star : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le2 : c ≤ c₂ := (min_le_right (c₁ / 2) (c₂ / 2)).trans (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) k₂_star]
    calc (P.real E) ^ (1 / 2 : ℝ)
        ≤ (P.real E₁) ^ (1 / 2 : ℝ) + (P.real E₂) ^ (1 / 2 : ℝ) := hsqrt_le
      _ ≤ c₁⁻¹ * Real.exp (-c₁ * (k₂_star : ℝ)) + c₂⁻¹ * Real.exp (-c₂ * (k₂_star : ℝ)) :=
          add_le_add hE₁ hE₂
      _ ≤ ((1 / 2 : ℝ) * c⁻¹) * Real.exp (-c * (k₂_star : ℝ)) +
            ((1 / 2 : ℝ) * c⁻¹) * Real.exp (-c * (k₂_star : ℝ)) :=
          add_le_add
            (mul_le_mul hc1_le hexp1_le (Real.exp_nonneg _) (by positivity))
            (mul_le_mul hc2_le hexp2_le (Real.exp_nonneg _) (by positivity))
      _ = c⁻¹ * Real.exp (-c * (k₂_star : ℝ)) := by ring
  · have hemp : {ω | adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω) = k₂} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hω
      have hle := (adaptThreshF2_spec (by omega : 1 ≤ m) hn M.ψ τ₂ (M.obsMatrix n gStar ω)).2.1
      omega
    rw [hemp, measureReal_empty, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (by positivity) (Real.exp_nonneg _)

private lemma overshoot_adaptThreshF1 {α R αtilde d₁ d₂ τ₁ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hτ₁ : 4 < τ₁) :
    ∃ c > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∀ k₁ : ℕ, oracleThreshF1 M n gStar < k₁ →
          (P.real {ω | adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω) = k₁}) ^ (1 / 2 : ℝ) ≤
            c⁻¹ * Real.exp (-c * (oracleThreshF1 M n gStar : ℝ)) := by
  obtain ⟨C₁_lo, hC₁_lo, _, _, _, _, hk₁_bnds⟩ := oracleThreshF1_bounds hα hR hαtilde hd₁
  let δ : ℝ := (τ₁ - 4) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_γ : ℝ := max 1 d₂ * C₁_lo ^ (-1 - 2 * αtilde) + 1
  have hC_γ : 0 < C_γ := by positivity
  refine ⟨expDecayConst (chiSqRate δ C_γ), expDecayConst_pos (chiSqRate_pos hδ hC_γ),
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar k₁ hk₁_gt ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := M.isProbabilityMeasure
  let k₁_star : ℕ := oracleThreshF1 M n gStar
  obtain ⟨hk₁s_ge1, _, _, _⟩ := oracleThreshF1_spec M hm hn gStar
  have hk₁s_lo : C₁_lo * ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤ (k₁_star : ℝ) :=
    (hk₁_bnds M hαt hd₁_eq hd₂_eq hm hn gStar hgStar).1
  let N₁ : ℕ := Nat.sqrt n
  by_cases hk₁_leN : k₁ ≤ N₁
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      exact_mod_cast this
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith
    let v : ℕ → ℝ := fun i ↦ ((M.tlam i : ℝ) + (n : ℝ)⁻¹) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹)
    have hv_pos : ∀ i : ℕ, 0 < v i := fun _ ↦ by dsimp [v]; positivity
    let Z : ℕ → Ω → ℝ := fun i ω ↦
      (subjOneObs (M.obsMatrix n gStar ω) i - otherSubjMean (M.obsMatrix n gStar ω) i) / √(v i)
    have hZ_law : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
      have hraw := subjOneObs_sub_otherSubjMean_hasLaw M hm hn gStar i
      have hvar_eq : M.obsVar n i * (1 + ((m - 1 : ℕ) : ℝ≥0)⁻¹) =
          NNReal.mk (v i) (hv_pos i).le := by
        ext
        rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast,
          M.coe_obsVar]
        dsimp [v]
      rw [hvar_eq] at hraw
      have hstd := hasLaw_stdGaussian_of_gaussianReal (hv_pos i) hraw
      refine hstd.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [Z]
    have hZ_ind : iIndepFun Z P :=
      (subjOneObs_sub_otherSubjMean_iIndepFun M n gStar).comp
        (fun i x ↦ x / √(v i)) fun _ ↦ by fun_prop
    let γ : ℕ → ℝ := fun i ↦ (M.tlam i : ℝ) + (n : ℝ)⁻¹
    have hsub : {ω | adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω) = k₁} ⊆
        ⋃ ℓ ∈ Finset.Ico k₁ (N₁ + 1),
          {ω | ∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i * (Z i ω ^ 2 - 1) > δ * ((ℓ : ℝ) / (n : ℝ))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      obtain ⟨_, ℓ, hℓ_mem, hℓ_gt⟩ := adaptThreshF1_eq_imp_exists M hn τ₁ _
        (by omega : 1 < k₁) hω
      refine ⟨ℓ, hℓ_mem, ?_⟩
      rcases Finset.mem_Ico.mp hℓ_mem with ⟨hk₁_le_ℓ, _⟩
      have htlam_sum : (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, (M.tlam i : ℝ)) ≤ (ℓ : ℝ) / (n : ℝ) := by
        have h1 := sum_Ico_le_tsum_nat_add M.summable_tlam
          (fun k ↦ (M.tlam k).coe_nonneg) (show k₁ - 1 ≤ ℓ by omega)
        have hdrop : (∑' k : ℕ, (M.tlam (k + (k₁ - 1)) : ℝ)) ≤
            ∑' k : ℕ, (M.tlam (k + k₁_star) : ℝ) := by
          have hs := M.summable_tlam
          have hs1 := hs.sum_add_tsum_nat_add (k₁ - 1)
          have hs2 := hs.sum_add_tsum_nat_add k₁_star
          rw [← Finset.sum_range_add_sum_Ico _ (show k₁_star ≤ k₁ - 1 by omega)] at hs1
          have hnonneg : 0 ≤ ∑ j ∈ Finset.Ico k₁_star (k₁ - 1), (M.tlam j : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg
          linarith
        have hks_le_ℓ : (k₁_star : ℝ) / (n : ℝ) ≤ (ℓ : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
        exact h1.trans (hdrop.trans ((oracleThreshF1_tail_tlam_le M hm hn gStar).trans hks_le_ℓ))
      have hmean_sum : (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i) ≤ 2 * ((ℓ : ℝ) / (n : ℝ)) := by
        have hcard : ((ℓ - (k₁ - 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        calc (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i)
            = (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, (M.tlam i : ℝ)) +
                ((ℓ - (k₁ - 1) : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
              simp [γ, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (ℓ : ℝ) / (n : ℝ) + (ℓ : ℝ) * (n : ℝ)⁻¹ :=
              add_le_add htlam_sum (mul_le_mul_of_nonneg_right hcard (by positivity))
          _ = 2 * ((ℓ : ℝ) / (n : ℝ)) := by rw [div_eq_mul_inv]; ring
      have hv_le : ∀ i : ℕ, v i ≤ 2 * γ i := fun i ↦ by
        dsimp [v, γ]
        have hinv1 : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1_ge1
        nlinarith [show (0 : ℝ) ≤ (M.tlam i : ℝ) + (n : ℝ)⁻¹ by positivity]
      have hsq_sum : (∑ i ∈ Finset.Ico (k₁ - 1) ℓ,
          (subjOneObs (M.obsMatrix n gStar ω) i - otherSubjMean (M.obsMatrix n gStar ω) i) ^ 2) ≤
          2 * (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i * Z i ω ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hobs_eq : subjOneObs (M.obsMatrix n gStar ω) i -
            otherSubjMean (M.obsMatrix n gStar ω) i = √(v i) * Z i ω := by
          dsimp [Z]
          rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hv_pos i))]
        rw [hobs_eq, mul_pow, Real.sq_sqrt (hv_pos i).le]
        calc v i * Z i ω ^ 2 ≤ (2 * γ i) * Z i ω ^ 2 :=
              mul_le_mul_of_nonneg_right (hv_le i) (sq_nonneg _)
          _ = 2 * (γ i * Z i ω ^ 2) := by ring
      have hcenter : (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i * (Z i ω ^ 2 - 1)) =
          (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i * Z i ω ^ 2) -
            (∑ i ∈ Finset.Ico (k₁ - 1) ℓ, γ i) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [mul_div_assoc] at hℓ_gt
      dsimp only [δ]
      linarith
    exact overshoot_union_rpow_half_le (γ := γ) hZ_ind hZ_law (fun _ ↦ by dsimp [γ]; positivity)
      hn hk₁_gt hC_γ hδ
      (fun i hi ↦ tlam_add_inv_le_of_rpow_le M hαt hd₂_eq hn hαtilde hC₁_lo hk₁s_lo i (by omega))
      hsub
  · have hemp : {ω | adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω) = k₁} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hω
      have hle := (adaptThreshF1_spec hn M.ψ τ₁ (M.obsMatrix n gStar ω)).2.1
      omega
    rw [hemp, measureReal_empty, Real.zero_rpow (by norm_num)]
    have hc_pos := expDecayConst_pos (chiSqRate_pos hδ hC_γ)
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.exp_nonneg _)

/-- Lemma S.2 (`\label{lem:thresholdf}`, `proofs_v5.tex:942-947`): exponential overshoot tail
probabilities for the data-driven Lepskii thresholds `adaptThreshF1` ($\hat{k}_1^{(1)}$) and
`adaptThreshF2` ($\hat{k}_2$) above the oracle thresholds $k_1^*$ and $k_2^*$ when
$\tau_1 > 4$ and $\tau_2 > 6$ for all $m \ge 2$ and $n \ge 1$. -/
theorem lemma_S2_thresholdf_overshoot {α R αtilde d₁ d₂ τ₁ τ₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hτ₁ : 4 < τ₁) (hτ₂ : 6 < τ₂) :
    ∃ c > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        (∀ k₁ : ℕ, oracleThreshF1 M n gStar < k₁ →
          (P.real {ω | adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω) = k₁}) ^ (1 / 2 : ℝ) ≤
            c⁻¹ * Real.exp (-c * (oracleThreshF1 M n gStar : ℝ))) ∧
        (∀ k₂ : ℕ, oracleThreshF2 M n gStar < k₂ →
          (P.real {ω | adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω) = k₂}) ^ (1 / 2 : ℝ) ≤
            c⁻¹ * Real.exp (-c * (oracleThreshF2 M n gStar : ℝ))) := by
  obtain ⟨c₁, hc₁, hb₁⟩ := overshoot_adaptThreshF1 (d₁ := d₁) (d₂ := d₂) hα hR hαtilde hd₁ hτ₁
  obtain ⟨c₂, hc₂, hb₂⟩ := overshoot_adaptThreshF2 (d₁ := d₁) (d₂ := d₂) hα hR hαtilde hd₁ hτ₂
  let c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, hc, fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar ↦ ⟨?_, ?_⟩⟩
  · intro k₁ hk₁
    have hc₁_inv : c₁⁻¹ ≤ c⁻¹ := inv_anti₀ hc (min_le_left c₁ c₂)
    have hexp₁ : Real.exp (-c₁ * (oracleThreshF1 M n gStar : ℝ)) ≤
        Real.exp (-c * (oracleThreshF1 M n gStar : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have := min_le_left c₁ c₂
      have hk_nn : (0 : ℝ) ≤ (oracleThreshF1 M n gStar : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (hb₁ M hαt hd₁_eq hd₂_eq hm hn gStar hgStar k₁ hk₁).trans
      (mul_le_mul hc₁_inv hexp₁ (Real.exp_nonneg _) (by positivity))
  · intro k₂ hk₂
    have hc₂_inv : c₂⁻¹ ≤ c⁻¹ := inv_anti₀ hc (min_le_right c₁ c₂)
    have hexp₂ : Real.exp (-c₂ * (oracleThreshF2 M n gStar : ℝ)) ≤
        Real.exp (-c * (oracleThreshF2 M n gStar : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have := min_le_right c₁ c₂
      have hk_nn : (0 : ℝ) ≤ (oracleThreshF2 M n gStar : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (hb₂ M hαt hd₁_eq hd₂_eq hm hn gStar hgStar k₂ hk₂).trans
      (mul_le_mul hc₂_inv hexp₂ (Real.exp_nonneg _) (by positivity))

/-- Population counterpart of Lemma S.2: exponential overshoot tail probability for the
population Lepskii threshold `adaptThreshG` ($\hat{k} > K^*$) when $\tau > 6$, $1 \le m$, and
$1 \le n$. -/
theorem lemma_S2_thresholdg_overshoot {α R αtilde d₁ d₂ τ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hτ : 6 < τ) :
    ∃ c > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∀ k : ℕ, oracleThreshG M n gStar < k →
          (P.real {ω | adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω) = k}) ^ (1 / 2 : ℝ) ≤
            c⁻¹ * Real.exp (-c * (oracleThreshG M n gStar : ℝ)) := by
  obtain ⟨C_lo, hC_lo, _, _, hKG_spec⟩ := oracleThreshG_spec (d₁ := d₁) (d₂ := d₂) hα hR hαtilde hd₁
  let δ : ℝ := (τ - 6) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_γ : ℝ := max 1 d₂ * C_lo ^ (-1 - 2 * αtilde) + 1
  have hC_γ : 0 < C_γ := by positivity
  refine ⟨expDecayConst (chiSqRate δ C_γ), expDecayConst_pos (chiSqRate_pos hδ hC_γ),
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn gStar hgStar k hk_gt ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := M.isProbabilityMeasure
  let K_star : ℕ := oracleThreshG M n gStar
  obtain ⟨_, hKs_bias, hKs_tlam, hKs_lo, _⟩ := hKG_spec M hαt hd₁_eq hd₂_eq hm hn gStar hgStar
  let N₂ : ℕ := Nat.sqrt (n * m)
  by_cases hk_leN : k ≤ N₂
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let μ : ℕ → ℝ := fun i ↦ ⟪gStar, M.ψ i⟫_ℝ
    let v : ℕ → ℝ := fun i ↦ ((M.tlam i : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)
    have hv_pos : ∀ i : ℕ, 0 < v i := fun _ ↦ by dsimp [v]; positivity
    let Z : ℕ → Ω → ℝ := fun i ω ↦ (allSubjMean (M.obsMatrix n gStar ω) i - μ i) / √(v i)
    have hZ_law : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦ by
      have hraw := allSubjMean_hasLaw M hm hn gStar i
      have hvar_eq : M.obsVar n i / (m : ℝ≥0) = NNReal.mk (v i) (hv_pos i).le := by
        ext
        push_cast
        simp [v, M.coe_obsVar]
      rw [hvar_eq] at hraw
      exact hasLaw_stdGaussian_of_gaussianReal (hv_pos i) hraw
    have hZ_ind : iIndepFun Z P :=
      (allSubjMean_iIndepFun M n gStar).comp (fun i x ↦ (x - μ i) / √(v i)) fun _ ↦ by fun_prop
    let γ : ℕ → ℝ := fun i ↦ (M.tlam i : ℝ) + (n : ℝ)⁻¹
    have hsub : {ω | adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω) = k} ⊆
        ⋃ ℓ ∈ Finset.Ico k (N₂ + 1),
          {ω | ∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * (Z i ω ^ 2 - 1) > δ * ((ℓ : ℝ) / (n : ℝ))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      obtain ⟨_, ℓ, hℓ_mem, hℓ_gt⟩ := adaptThreshG_eq_imp_exists M hm hn τ _
        (by omega : 1 < k) hω
      refine ⟨ℓ, hℓ_mem, ?_⟩
      rcases Finset.mem_Ico.mp hℓ_mem with ⟨hk_le_ℓ, _⟩
      have hμ_sum : (∑ i ∈ Finset.Ico (k - 1) ℓ, μ i ^ 2) ≤ (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) := by
        have hg_sum : Summable (fun j : ℕ ↦ ⟪M.ψ j, gStar⟫_ℝ ^ 2) := by
          simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
            M.ψ.summable_inner_mul_inner gStar gStar
        have h1 := sum_Ico_le_tsum_nat_add hg_sum (fun _ ↦ sq_nonneg _)
          (show k - 1 ≤ ℓ by omega)
        have hpt_eq : (∑ i ∈ Finset.Ico (k - 1) ℓ, μ i ^ 2) =
            ∑ i ∈ Finset.Ico (k - 1) ℓ, ⟪M.ψ i, gStar⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; rw [real_inner_comm]
        rw [hpt_eq]
        have hks_le_ℓ : (K_star : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ (ℓ : ℝ) / ((n : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
        rw [← oracleBiasG_def] at h1
        exact h1.trans ((oracleBiasG_antitone M gStar (by omega)).trans (hKs_bias.trans hks_le_ℓ))
      have htlam_sum : (∑ i ∈ Finset.Ico (k - 1) ℓ, (M.tlam i : ℝ)) ≤ (ℓ : ℝ) / (n : ℝ) := by
        have h1 := sum_Ico_le_tsum_nat_add M.summable_tlam
          (fun j ↦ (M.tlam j).coe_nonneg) (show k - 1 ≤ ℓ by omega)
        have hdrop : (∑' j : ℕ, (M.tlam (j + (k - 1)) : ℝ)) ≤
            ∑' j : ℕ, (M.tlam (j + K_star) : ℝ) := by
          have hs := M.summable_tlam
          have hs1 := hs.sum_add_tsum_nat_add (k - 1)
          have hs2 := hs.sum_add_tsum_nat_add K_star
          rw [← Finset.sum_range_add_sum_Ico _ (show K_star ≤ k - 1 by omega)] at hs1
          have hnonneg : 0 ≤ ∑ j ∈ Finset.Ico K_star (k - 1), (M.tlam j : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ (M.tlam _).coe_nonneg
          linarith
        have hks_le_ℓ : (K_star : ℝ) / (n : ℝ) ≤ (ℓ : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
        exact h1.trans (hdrop.trans (hKs_tlam.trans hks_le_ℓ))
      have hmean_sum : (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i) ≤ 2 * ((ℓ : ℝ) / (n : ℝ)) := by
        have hcard : ((ℓ - (k - 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        calc (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i)
            = (∑ i ∈ Finset.Ico (k - 1) ℓ, (M.tlam i : ℝ)) +
                ((ℓ - (k - 1) : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
              simp [γ, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (ℓ : ℝ) / (n : ℝ) + (ℓ : ℝ) * (n : ℝ)⁻¹ :=
              add_le_add htlam_sum (mul_le_mul_of_nonneg_right hcard (by positivity))
          _ = 2 * ((ℓ : ℝ) / (n : ℝ)) := by rw [div_eq_mul_inv]; ring
      have hsq_sum : (∑ i ∈ Finset.Ico (k - 1) ℓ, (allSubjMean (M.obsMatrix n gStar ω) i) ^ 2) ≤
          2 * (∑ i ∈ Finset.Ico (k - 1) ℓ, μ i ^ 2) +
            2 * (∑ i ∈ Finset.Ico (k - 1) ℓ, v i * Z i ω ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hobs_eq : allSubjMean (M.obsMatrix n gStar ω) i = μ i + √(v i) * Z i ω := by
          dsimp [Z]
          rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hv_pos i)), add_sub_cancel]
        rw [hobs_eq]
        have h2sq : (μ i + √(v i) * Z i ω) ^ 2 ≤ 2 * μ i ^ 2 + 2 * (√(v i) * Z i ω) ^ 2 := by
          nlinarith [sq_nonneg (μ i - √(v i) * Z i ω)]
        have hvsq : (√(v i) * Z i ω) ^ 2 = v i * Z i ω ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hv_pos i).le]
        linarith
      have hv_eq : ∀ i : ℕ, v i * Z i ω ^ 2 = (m : ℝ)⁻¹ * (γ i * Z i ω ^ 2) := fun i ↦ by
        dsimp [v, γ]
        ring
      have hγZ_gt : ((τ - 2) / 2) * ((ℓ : ℝ) / (n : ℝ)) <
          ∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * Z i ω ^ 2 := by
        have h1 : (τ - 2) * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) <
            2 * ((m : ℝ)⁻¹ * (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * Z i ω ^ 2)) := by
          simp_rw [hv_eq, ← Finset.mul_sum] at hsq_sum
          rw [mul_div_assoc] at hℓ_gt
          nlinarith [hℓ_gt, hsq_sum, hμ_sum]
        have h2 : (τ - 2) * ((ℓ : ℝ) / ((n : ℝ) * (m : ℝ))) =
            (2 * (m : ℝ)⁻¹) * (((τ - 2) / 2) * ((ℓ : ℝ) / (n : ℝ))) := by
          field_simp [hn_pos.ne', hm_pos.ne']
        have h3 : 2 * ((m : ℝ)⁻¹ * (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * Z i ω ^ 2)) =
            (2 * (m : ℝ)⁻¹) * (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * Z i ω ^ 2) := by ring
        rw [h2, h3] at h1
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have hcenter : (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * (Z i ω ^ 2 - 1)) =
          (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i * Z i ω ^ 2) -
            (∑ i ∈ Finset.Ico (k - 1) ℓ, γ i) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      dsimp only [δ]
      linarith
    exact overshoot_union_rpow_half_le (γ := γ) hZ_ind hZ_law (fun _ ↦ by dsimp [γ]; positivity)
      hn hk_gt hC_γ hδ
      (fun i hi ↦ tlam_add_inv_le_of_rpow_le M hαt hd₂_eq hn hαtilde hC_lo hKs_lo i (by omega))
      hsub
  · have hemp : {ω | adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω) = k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hω
      have hle := (adaptThreshG_spec hm hn M.ψ τ (M.obsMatrix n gStar ω)).2.1
      omega
    rw [hemp, measureReal_empty, Real.zero_rpow (by norm_num)]
    have hc_pos := expDecayConst_pos (chiSqRate_pos hδ hC_γ)
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.exp_nonneg _)


end Papers.arxiv_2310_02968
