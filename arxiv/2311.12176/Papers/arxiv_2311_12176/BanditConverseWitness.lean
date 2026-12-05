module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BanditConverseTail

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Non-Vacuity Witness for Theorem 4 (`BanditConverseWitness`)

Verifies covertness, expected stopping-time asymptotics, stopping-time concentration
`TauConcentratesP2`, and Theorem 4 hypothesis satisfaction for `witnessPolicy`, together with the
unconditional Theorem 4 non-vacuity witness `thm_main_result4_nonvacuity` on `gaussianTable3`.

## Main declarations

* `Papers.«arxiv-2311.12176».witnessPolicy_covertnessP2`: covertness `(218)` for `witnessPolicy`.
* `Papers.«arxiv-2311.12176».witnessPolicy_expectedStopTime_bounds`: finite `𝔼[τ]` with
  `(1 - s) * τ₀(δ) ≤ 𝔼[τ] ≤ (1 + s) * τ₀(δ)`.
* `Papers.«arxiv-2311.12176».witnessPolicy_stopTime_lower_tail`: polynomial lower tail
  `|log δ|^β * ℙ(τ ≤ (1 - s) * τ₀(δ)) → 0`.
* `Papers.«arxiv-2311.12176».witnessPolicy_tauConcentratesP2`: `TauConcentratesP2` `(436)`.
* `Papers.«arxiv-2311.12176».exists_banditControlPolicy_thm4_hypotheses`: non-vacuity for general
  `(V, q)` under Theorem 4's hypotheses.
* `Papers.«arxiv-2311.12176».thm_main_result4_nonvacuity`: unconditional non-vacuity witness for
  `thm_main_result4` on `gaussianTable3` for all `η > 0` and `0 < κ < 1`.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section WitnessTauAndCovertness

private lemma tendsto_exp_neg_mul_rpow {c : ℝ} (hc : 0 < c) (β : ℝ) :
    Tendsto (fun L : ℝ ↦ L ^ β * Real.exp (-c * L)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil (max 0 β)))).comp
    ((tendsto_id (α := ℝ)).const_mul_atTop hc)
  have h0 : Tendsto (fun L : ℝ ↦ L ^ β * Real.exp (-c * L)) atTop (𝓝 0) := by
    let n : ℕ := Nat.ceil (max 0 β)
    have hβn : β ≤ (n : ℝ) := (le_max_right 0 β).trans (Nat.le_ceil _)
    refine squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ by positivity)
      ((eventually_ge_atTop (1 : ℝ)).mono fun L hL1 ↦ ?_)
      (by simpa [Function.comp_apply, mul_pow] using h1.div_const (c ^ n))
    refine mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hL1 hβn).trans_eq (Real.rpow_natCast L n))
      (Real.exp_pos _).le |>.trans_eq ?_
    change L ^ n * Real.exp (-c * L) = c ^ n * L ^ n * Real.exp (-(c * L)) / c ^ n
    rw [neg_mul]; field_simp [hc.ne']
  exact h0

private lemma tsum_exp_neg_mul_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑' j : ℕ, Real.exp (-a * ((N + j : ℕ) : ℝ))) ≤
      Real.exp (-a * (N : ℝ)) / (1 - Real.exp (-a)) := by
  have hsumm : Summable fun j : ℕ ↦ Real.exp (-a * ((N + j : ℕ) : ℝ)) := by
    refine (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left (Real.exp (-a * (N : ℝ))) |>.congr
      fun j ↦ ?_
    rw [Nat.cast_add, mul_add, Real.exp_add, mul_comm (-a) (j : ℝ), Real.exp_nat_mul]
  have hsum : (∑' j : ℕ, Real.exp (-a * ((N + j : ℕ) : ℝ))) =
      Real.exp (-a * (N : ℝ)) * (1 - Real.exp (-a))⁻¹ := by
    calc (∑' j : ℕ, Real.exp (-a * ((N + j : ℕ) : ℝ)))
        = ∑' j : ℕ, Real.exp (-a * (N : ℝ)) * (Real.exp (-a)) ^ j := by
            refine tsum_congr fun j ↦ ?_
            rw [Nat.cast_add, mul_add, Real.exp_add, mul_comm (-a) (j : ℝ), Real.exp_nat_mul]
      _ = Real.exp (-a * (N : ℝ)) * ∑' j : ℕ, (Real.exp (-a)) ^ j := tsum_mul_left
      _ = Real.exp (-a * (N : ℝ)) * (1 - Real.exp (-a))⁻¹ := by
            rw [tsum_geometric_of_lt_one (Real.exp_nonneg _)
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))]
  exact (hsum.trans (div_eq_mul_inv _ _).symm).le

lemma witnessPolicy_tauSup_upper {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α s κ : ℝ} (hc : 0 < c_α) (hs0 : 0 < s) (hs1 : s < 1) (hκ : 0 < κ) :
    let g_V := gaussianAltValue V (witnessUnifWeights K)
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (tauSup (witnessPolicy hK c_α δ) V q κ : ℝ) ≤
        (1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V)) + 1 := by
  intro g_V
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  obtain ⟨c_tail, hc_tail, hev_tail⟩ := witnessPolicy_tail_bound hK V hbest q hc hs0 hs1
  have hexp_lim : Tendsto (fun δ : ℝ ↦
      2 * (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) *
        ((1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V))))) (𝓝[>] 0) (𝓝 0) := by
    have hlim_L : Tendsto (fun L : ℝ ↦
        2 * (K : ℝ) * Real.exp (-(c_tail * (1 + s) / g_V) * L)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
        (neg_lt_zero.mpr (by positivity : 0 < c_tail * (1 + s) / g_V))).mpr tendsto_id)).const_mul
        (2 * (K : ℝ))
    refine (hlim_L.comp tendsto_abs_log_nhdsGT_zero'').congr'
      ((witnessAlpha_eventually_eq hc).and (tendsto_abs_log_nhdsGT_zero''.eventually
        (eventually_gt_atTop (0 : ℝ))) |>.mono fun δ ⟨hα, hL⟩ ↦ ?_)
    simp only [Function.comp_apply, hα]; congr 2; field_simp [hc.ne', hL.ne', hg_V.ne']
  filter_upwards [hev_tail, hexp_lim.eventually (Iio_mem_nhds hκ),
    Ioo_mem_nhdsGT zero_lt_one] with δ htail hlt_κ hδ01
  let τ0 : ℝ := (1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V))
  let a : ℕ := Nat.ceil τ0
  have ha_ge : τ0 ≤ (a : ℝ) := Nat.le_ceil τ0
  have hprob_lt : (trajLaw (witnessPolicy hK c_α δ) V.armLaw q).real
      {ω | (a : WithTop ℕ) < (witnessPolicy hK c_α δ).stopTime ω} < κ := by
    refine (htail a ha_ge).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans_lt hlt_κ
    have hα_nn : 0 ≤ (witnessAlpha c_α δ : ℝ) := (witnessAlpha c_α δ).2
    nlinarith [mul_nonneg hc_tail.le hα_nn]
  have htau_le : tauSup (witnessPolicy hK c_α δ) V q κ ≤ a := by
    rw [tauSup_def]; exact Nat.sInf_le hprob_lt
  exact (Nat.cast_le.mpr htau_le).trans (Nat.ceil_lt_add_one (by positivity)).le

lemma witnessPolicy_covertnessP2 {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    let g_V := gaussianAltValue V (witnessUnifWeights K)
    let χ_V := (chiSqDiv (nonNullMix (witnessUnifWeights K) q) (q 0)).toReal
    let c_α := 2 * η * g_V / (χ_V + 1)
    covertnessP2 (witnessPolicy hK c_α) V q η κ := by
  intro g_V χ_V c_α
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  have hχ_nn : 0 ≤ χ_V := ENNReal.toReal_nonneg
  have hc_α : 0 < c_α := by dsimp [c_α]; positivity
  have hc_mul : c_α * (χ_V + 1) / (2 * g_V) = η := by
    dsimp [c_α]
    field_simp [hg_V.ne', (by positivity : 0 < χ_V + 1).ne']
  have hcov_s : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Filter.limsup (fun δ : ℝ ↦
        klDiv (zLaw (witnessPolicy hK c_α δ) V.armLaw q
          (tauSup (witnessPolicy hK c_α δ) V q κ))
          (nullProdZ (q 0) (tauSup (witnessPolicy hK c_α δ) V q κ))) (𝓝[>] 0) ≤
        ENNReal.ofReal ((1 + s) * (1 + s) * (χ_V / (χ_V + 1)) * η + s) := by
    intro s ⟨hs0, hs12⟩
    have hα_half_lim : Tendsto (fun δ : ℝ ↦ (1 - (witnessAlpha c_α δ : ℝ))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hα0 : Tendsto (fun δ : ℝ ↦ (witnessAlpha c_α δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun L : ℝ ↦ c_α / L) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        exact (h1.comp tendsto_abs_log_nhdsGT_zero'').congr'
          ((witnessAlpha_eventually_eq hc_α).mono fun δ h ↦ by simp [h])
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hα0).inv₀ (by norm_num)
    have hinv_le : ∀ᶠ δ : ℝ in 𝓝[>] 0, (1 - (witnessAlpha c_α δ : ℝ))⁻¹ ≤ 1 + s :=
      hα_half_lim.eventually (Iic_mem_nhds (by linarith))
    have htau_ub := witnessPolicy_tauSup_upper hK V hbest q hc_α hs0 (by linarith) hκ
    have hrem_zero : Tendsto (fun δ : ℝ ↦
        (c_α ^ 2 * χ_V / 2) * (1 + s) / |Real.log δ| ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun L : ℝ ↦ ((c_α ^ 2 * χ_V / 2) * (1 + s)) / L ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact hpow.comp tendsto_abs_log_nhdsGT_zero''
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, witnessAlpha_eventually_eq hc_α,
      hinv_le, htau_ub, hrem_zero.eventually (Iic_mem_nhds hs0)] with
      δ hδ01 hα_eq h1α htau hrem
    have hL_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
    refine (witnessPolicy_klDiv_zLaw_le hK V q hχ c_α δ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1α_pos : 0 < 1 - (witnessAlpha c_α δ : ℝ) :=
      sub_pos.mpr ((witnessAlpha_le_half c_α δ).trans_lt (by norm_num))
    have hC_le : ((witnessAlpha c_α δ : ℝ) ^ 2 / (2 * (1 - (witnessAlpha c_α δ : ℝ)))) * χ_V ≤
        (1 + s) * (c_α ^ 2 * χ_V / (2 * |Real.log δ| ^ 2)) := by
      have hα_sq : (witnessAlpha c_α δ : ℝ) ^ 2 = c_α ^ 2 / |Real.log δ| ^ 2 := by
        rw [hα_eq, div_pow]
      have hrearr : (c_α ^ 2 / |Real.log δ| ^ 2) / (2 * (1 - (witnessAlpha c_α δ : ℝ))) * χ_V =
          (1 - (witnessAlpha c_α δ : ℝ))⁻¹ * (c_α ^ 2 * χ_V / (2 * |Real.log δ| ^ 2)) := by
        field_simp [h1α_pos.ne']
      calc ((witnessAlpha c_α δ : ℝ) ^ 2 / (2 * (1 - (witnessAlpha c_α δ : ℝ)))) * χ_V
          = (c_α ^ 2 / |Real.log δ| ^ 2) / (2 * (1 - (witnessAlpha c_α δ : ℝ))) * χ_V := by
              rw [hα_sq]
        _ = (1 - (witnessAlpha c_α δ : ℝ))⁻¹ * (c_α ^ 2 * χ_V / (2 * |Real.log δ| ^ 2)) := hrearr
        _ ≤ (1 + s) * (c_α ^ 2 * χ_V / (2 * |Real.log δ| ^ 2)) :=
              mul_le_mul_of_nonneg_right h1α (by positivity)
    have hN_nn : 0 ≤ (tauSup (witnessPolicy hK c_α δ) V q κ : ℝ) := Nat.cast_nonneg _
    have hC_nn : 0 ≤ (witnessAlpha c_α δ : ℝ) ^ 2 / (2 * (1 - (witnessAlpha c_α δ : ℝ))) * χ_V :=
      by positivity
    refine (mul_le_mul htau hC_le hC_nn (by positivity)).trans ?_
    have hmul_eq :
        ((1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V)) + 1) *
          ((1 + s) * (c_α ^ 2 * χ_V / (2 * |Real.log δ| ^ 2))) =
        (1 + s) * (1 + s) * (χ_V / (χ_V + 1)) * η +
          (c_α ^ 2 * χ_V / 2) * (1 + s) / |Real.log δ| ^ 2 := by
      rw [← hc_mul]
      dsimp only [g_V]
      have hg0 : gaussianAltValue V (witnessUnifWeights K) ≠ 0 := hg_V.ne'
      field_simp [hc_α.ne', hL_pos.ne', hg0, (by positivity : 0 < χ_V + 1).ne']
    rw [hmul_eq]; linarith
  have hcont : ContinuousAt (fun s : ℝ ↦
      ENNReal.ofReal ((1 + s) * (1 + s) * (χ_V / (χ_V + 1)) * η + s)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((((((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)).mul
        continuous_const).mul continuous_const).add continuous_id).continuousAt)
  have hlim_rhs : Filter.limsup (fun δ : ℝ ↦
      klDiv (zLaw (witnessPolicy hK c_α δ) V.armLaw q
        (tauSup (witnessPolicy hK c_α δ) V q κ))
        (nullProdZ (q 0) (tauSup (witnessPolicy hK c_α δ) V q κ))) (𝓝[>] 0) ≤
      ENNReal.ofReal ((χ_V / (χ_V + 1)) * η) := by
    have hlim : Tendsto (fun s : ℝ ↦
        ENNReal.ofReal ((1 + s) * (1 + s) * (χ_V / (χ_V + 1)) * η + s)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((χ_V / (χ_V + 1)) * η))) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      hcov_s)
  refine hlim_rhs.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).mpr (by linarith))

end WitnessTauAndCovertness

section WitnessConcentrationAndNonvacuity

private lemma neg_log_le_bandThresholdInv {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : -Real.log δ ≤ bandThresholdInv K δ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have haK : (K : ℝ) ≤ bandThresholdInv K δ := le_bandThresholdInv K hδ0
  have hlow : Real.exp (-bandThresholdInv K δ) ≤ δ := by
    calc Real.exp (-bandThresholdInv K δ)
        ≤ bandThresholdFun K (bandThresholdInv K δ) := by
          rw [bandThresholdFun_def]
          simpa using mul_le_mul (Real.exp_le_exp.mpr (by linarith))
            (one_le_pow₀ ((one_le_div hKpos).mpr haK)) zero_le_one (Real.exp_pos _).le
      _ = δ := bandThresholdFun_bandThresholdInv hK hδ0 hδ1
  linarith [(Real.le_log_iff_exp_le hδ0).mpr hlow]

private lemma add_sq_le_one_add_mul_sq {θ a b : ℝ} (hθ : 0 < θ) :
    (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + θ⁻¹) * b ^ 2 := by
  have hmul : θ * (a + b) ^ 2 ≤ θ * ((1 + θ) * a ^ 2 + (1 + θ⁻¹) * b ^ 2) := by
    have heq : θ * ((1 + θ) * a ^ 2 + (1 + θ⁻¹) * b ^ 2) - θ * (a + b) ^ 2 =
        (θ * a - b) ^ 2 := by field_simp [hθ.ne']; ring
    linarith [sq_nonneg (θ * a - b)]
  exact le_of_mul_le_mul_left hmul hθ

private lemma witness_lower_tail_good_event_false {K : ℕ} {𝒵 : Type*}
    (hK : 1 ≤ K) (V V₀ : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (hV₀ : V₀ ∈ altBandits V) {c_α s δ L τ0 C_V₀ B_dev : ℝ} (hc : 0 < c_α) (hs0 : 0 < s)
    (hs1 : s < 1) (hL0 : 0 < L)
    (hτ0_eq : τ0 = L ^ 2 / (c_α * gaussianAltValue V (witnessUnifWeights K)))
    (hL_eq : L = -Real.log δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα_eq : (witnessAlpha c_α δ : ℝ) = c_α / L)
    (hCV₀ : C_V₀ = ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), (V.mean x - V₀.mean x) ^ 2 / 2)
    (hV₀_sq : ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (witnessUnifWeights K x : ℝ) * (V.mean x - V₀.mean x) ^ 2 / 2 <
        (1 + s / 8) * gaussianAltValue V (witnessUnifWeights K))
    (hrem_lt : (1 + s / 8) * C_V₀ + (1 + (s / 8)⁻¹) * (K : ℝ) * B_dev < (s / 2) * L)
    (hKdev_lt : (K : ℝ) * B_dev < L) {T : ℕ} (hT_le : (T : ℝ) ≤ (1 - s) * τ0)
    (ω : ℕ → StepCoord K ℝ 𝒵)
    (hstop : (witnessPolicy hK c_α δ).stopTime ω ≤ (T : WithTop ℕ))
    (hcnt_ub : ∀ x ≠ (0 : Fin (K + 1)), (armCount x (T + 1) ω : ℝ) ≤
      1 + (1 + s / 8) * ((witnessAlpha c_α δ : ℝ) * (witnessUnifWeights K x : ℝ)) * (T : ℝ))
    (hdev_bd : ∀ x ≠ (0 : Fin (K + 1)), ∀ r < T, 1 ≤ armCount x (r + 1) ω →
      (armCount x (r + 1) ω : ℝ) / 2 * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2 ≤ B_dev)
    (hB_nn : 0 ≤ B_dev) : False := by
  let w := witnessUnifWeights K
  let g_V := gaussianAltValue V w
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  let s' : ℝ := s / 8
  have hs'0 : 0 < s' := by positivity
  let π := witnessPolicy hK c_α δ
  have htop : π.stopIdx ω ≠ ⊤ := fun h ↦ by
    change π.stopIdx ω + 1 ≤ (T : WithTop ℕ) at hstop
    rw [h] at hstop; simp at hstop
  lift π.stopIdx ω to ℕ using htop with r hr
  obtain ⟨k, hkr, hk⟩ := (π.stopIdx_le_iff (n := r) (ω := ω)).mp hr.symm.le
  have hrk : r ≤ k := WithTop.coe_le_coe.mp
    (hr ▸ (by rw [π.stopIdx_def]; exact sInf_le ⟨k, hk, rfl⟩))
  have hrule : π.stopRule r (aliceHist r ω) = true := (le_antisymm hkr hrk) ▸ hk
  have hr_lt_T : r < T := by
    change π.stopIdx ω + 1 ≤ (T : WithTop ℕ) at hstop
    rw [← hr] at hstop
    have hst : ((r + 1 : ℕ) : WithTop ℕ) ≤ (T : WithTop ℕ) := by
      simpa using hstop
    exact Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hst)
  let Vhat : GaussianBandit K := empBandit r (aliceHist r ω)
  let Tvec : Fin (K + 1) → ℝ≥0 := fun x ↦ (armCount x (r + 1) ω : ℝ≥0)
  have hthr_lt : banditStopThreshold K δ (activePulls (r + 1) ω) < contAltValue Vhat Tvec := by
    dsimp only [π] at hrule
    rw [witnessPolicy_stopRule, decide_eq_true_eq, empActivePulls_aliceHist] at hrule
    simpa [empPulls_aliceHist, Vhat, Tvec] using hrule
  have hL_lt : L < contAltValue Vhat Tvec :=
    (hL_eq ▸ (neg_log_le_bandThresholdInv hK hδ0 hδ1).trans
      (bandThresholdInv_le_banditStopThreshold K δ _)).trans_lt hthr_lt
  have hex_best : ∃ z : Fin (K + 1), UniqueBestArm Vhat z := by
    by_contra hnot_b
    rw [contAltValue_eq_zero_of_not_uniqueBestArm hnot_b] at hL_lt
    exact absurd hL_lt (not_lt_of_ge hL0.le)
  obtain ⟨z, hz⟩ := hex_best
  have hcnt_le : ∀ x ≠ (0 : Fin (K + 1)),
      (armCount x (r + 1) ω : ℝ) ≤
        1 + (1 + s') * ((witnessAlpha c_α δ : ℝ) * (w x : ℝ)) * (T : ℝ) := fun x hx0 ↦ by
    have h1 : armCount x (r + 1) ω ≤ armCount x (T + 1) ω := by
      rw [armCount_def, armCount_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ Nat.zero_le _
    exact (Nat.cast_le.mpr h1).trans (hcnt_ub x hx0)
  have hdev_arm : ∀ x ≠ (0 : Fin (K + 1)),
      (armCount x (r + 1) ω : ℝ) / 2 * (Vhat.mean x - V.mean x) ^ 2 ≤ B_dev := by
    intro x hx0
    by_cases hm0 : armCount x (r + 1) ω = 0
    · simp only [hm0, Nat.cast_zero, zero_div, zero_mul]; exact hB_nn
    · rw [empBandit_mean, witness_empMean_aliceHist_of_ne_zero hx0]
      exact hdev_bd x hx0 r hr_lt_T (Nat.pos_of_ne_zero hm0)
  have hdev_sum : ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) / 2 * (Vhat.mean x - V.mean x) ^ 2 ≤ (K : ℝ) * B_dev :=
    (Finset.sum_le_sum fun x hx ↦ hdev_arm x (Finset.mem_erase.mp hx).1).trans_eq (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul])
  have hbdd : BddBelow ((fun U : GaussianBandit K ↦
      ∑ x ∈ Finset.univ.erase 0, (Tvec x : ℝ) * (klDiv (Vhat.armLaw x) (U.armLaw x)).toReal) ''
        altBandits Vhat) := ⟨0, by
    rintro _ ⟨U, _, rfl⟩
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (Tvec x).coe_nonneg ENNReal.toReal_nonneg⟩
  by_cases hzx₁ : z = x₁
  · subst hzx₁
    have hValt_hat : V₀ ∈ altBandits Vhat := by
      rw [altBandits_def, Set.mem_ofPred_eq, bestArmSet_eq_singleton_of_uniqueBestArm hz,
        ← bestArmSet_eq_singleton_of_uniqueBestArm hbest]
      exact hV₀
    have hkl_sum : contAltValue Vhat Tvec ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) * (Vhat.mean x - V₀.mean x) ^ 2 / 2 := by
      rw [contAltValue_eq_gaussianAltValue_of_uniqueBestArm hz, gaussianAltValue_def]
      refine (csInf_le hbdd ⟨V₀, hValt_hat, rfl⟩).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
        toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one,
        NNReal.coe_natCast, mul_div_assoc]
    let S₁ : ℝ := ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (armCount x (r + 1) ω : ℝ) * (V.mean x - V₀.mean x) ^ 2 / 2
    let S₂ : ℝ := ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (armCount x (r + 1) ω : ℝ) / 2 * (Vhat.mean x - V.mean x) ^ 2
    have hsplit_sum : contAltValue Vhat Tvec ≤ (1 + s') * S₁ + (1 + s'⁻¹) * S₂ := by
      refine hkl_sum.trans ?_
      dsimp only [S₁, S₂]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hsq := add_sq_le_one_add_mul_sq hs'0 (a := V.mean x - V₀.mean x)
        (b := Vhat.mean x - V.mean x)
      rw [show (V.mean x - V₀.mean x) + (Vhat.mean x - V.mean x) = Vhat.mean x - V₀.mean x by
        ring] at hsq
      have hc_nn : 0 ≤ (armCount x (r + 1) ω : ℝ) / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hc_nn
      linarith
    have hfirst : S₁ ≤ C_V₀ + (1 + s') * (witnessAlpha c_α δ : ℝ) * (T : ℝ) * ((1 + s') * g_V) := by
      have hterm : S₁ ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
            (1 + (1 + s') * ((witnessAlpha c_α δ : ℝ) * (w x : ℝ)) * (T : ℝ)) *
              ((V.mean x - V₀.mean x) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hcnt_le x (Finset.mem_erase.mp hx).1) (by positivity)
      have hexp : ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
            (1 + (1 + s') * ((witnessAlpha c_α δ : ℝ) * (w x : ℝ)) * (T : ℝ)) *
              ((V.mean x - V₀.mean x) ^ 2 / 2) =
          C_V₀ + (1 + s') * (witnessAlpha c_α δ : ℝ) * (T : ℝ) *
            ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
              (w x : ℝ) * (V.mean x - V₀.mean x) ^ 2 / 2 := by
        rw [hCV₀, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      exact hterm.trans (hexp ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_left hV₀_sq.le
        (by positivity)))
    have hαT_le : (witnessAlpha c_α δ : ℝ) * (T : ℝ) ≤ (1 - s) * L / g_V := by
      rw [hα_eq]
      calc (c_α / L) * (T : ℝ) ≤ (c_α / L) * ((1 - s) * τ0) :=
            mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ = (1 - s) * L / g_V := by
            rw [hτ0_eq]
            dsimp only [g_V, w]
            have hg0 : gaussianAltValue V (witnessUnifWeights K) ≠ 0 := hg_V.ne'
            field_simp [hc.ne', hL0.ne', hg0]
    have hcub_le : (1 + s') ^ 3 ≤ 1 + s / 2 := by
      have heq : (1 + s / 2) - (1 + s') ^ 3 = s * (64 - 24 * s - s ^ 2) / 512 := by
        dsimp [s']; ring
      have hpos : 0 ≤ 64 - 24 * s - s ^ 2 := by nlinarith
      linarith [div_nonneg (mul_nonneg hs0.le hpos) (by norm_num : (0 : ℝ) ≤ 512)]
    have hprod_le : (1 + s') ^ 3 * (1 - s) ≤ 1 - s / 2 := by
      have h1 : (1 + s') ^ 3 * (1 - s) ≤ (1 + s / 2) * (1 - s) :=
        mul_le_mul_of_nonneg_right hcub_le (by linarith)
      nlinarith [sq_nonneg s]
    have hfirst' : (1 + s') * S₁ ≤ (1 + s') * C_V₀ + (1 - s / 2) * L := by
      have hstep1 : (1 + s') * ((1 + s') * (witnessAlpha c_α δ : ℝ) * (T : ℝ) * ((1 + s') * g_V)) ≤
          (1 + s') ^ 3 * (1 - s) * L := by
        have heq : (1 + s') * ((1 + s') * (witnessAlpha c_α δ : ℝ) * (T : ℝ) * ((1 + s') * g_V)) =
            (1 + s') ^ 3 * g_V * ((witnessAlpha c_α δ : ℝ) * (T : ℝ)) := by ring
        rw [heq]
        refine (mul_le_mul_of_nonneg_left hαT_le (by positivity)).trans_eq ?_
        field_simp [hg_V.ne']
      have hstep2 := (mul_le_mul_of_nonneg_left hfirst (by positivity)).trans
        ((mul_add _ _ _).le.trans (add_le_add le_rfl hstep1))
      exact hstep2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hprod_le hL0.le))
    have hsecond : (1 + s'⁻¹) * S₂ ≤ (1 + s'⁻¹) * (K : ℝ) * B_dev :=
      (mul_le_mul_of_nonneg_left hdev_sum (by positivity)).trans_eq (by ring)
    have hcomb : contAltValue Vhat Tvec ≤
        (1 + s') * C_V₀ + (1 - s / 2) * L + (1 + s'⁻¹) * (K : ℝ) * B_dev :=
      hsplit_sum.trans (add_le_add hfirst' hsecond)
    dsimp only [s'] at hcomb
    linarith [hcomb, hrem_lt, hL_lt]
  · have hValt_V : V ∈ altBandits Vhat := by
      rw [altBandits_def, Set.mem_ofPred_eq, bestArmSet_eq_singleton_of_uniqueBestArm hz,
        bestArmSet_eq_singleton_of_uniqueBestArm hbest, Set.disjoint_singleton]
      exact hzx₁
    have hkl_sum : contAltValue Vhat Tvec ≤ ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (armCount x (r + 1) ω : ℝ) / 2 * (Vhat.mean x - V.mean x) ^ 2 := by
      rw [contAltValue_eq_gaussianAltValue_of_uniqueBestArm hz, gaussianAltValue_def]
      refine (csInf_le hbdd ⟨V, hValt_V, rfl⟩).trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
        toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one,
        NNReal.coe_natCast]
      ring
    linarith [hkl_sum, hdev_sum, hKdev_lt, hL_lt]

lemma witnessPolicy_stopTime_lower_tail {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α s : ℝ} (hc : 0 < c_α) (hs0 : 0 < s) (hs1 : s < 1) (β : ℝ) :
    let g_V := gaussianAltValue V (witnessUnifWeights K)
    Tendsto (fun δ : ℝ ↦
      |Real.log δ| ^ β *
        (trajLaw (witnessPolicy hK c_α δ) V.armLaw q).real
          {ω | (witnessPolicy hK c_α δ).stopTime ω ≤
            (Nat.floor ((1 - s) * (|Real.log δ| ^ 2 / (c_α * g_V))) : WithTop ℕ)})
      (𝓝[>] 0) (𝓝 0) := by
  intro g_V
  let w := witnessUnifWeights K
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  have hne_alt : (altBandits V).Nonempty := by
    rcases eq_or_ne x₁ 0 with rfl | hx₁
    · let x₂ : Fin (K + 1) := ⟨1, by omega⟩
      have hx₂ : x₂ ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [x₂])
      exact ⟨⟨fun y ↦ if y = x₂ then 1 else V.mean y, by simp [hx₂.symm, V.mean_zero]⟩,
        (mem_altBandits_iff_of_uniqueBestArm hbest).mpr ⟨x₂, hx₂, by simp [hx₂.symm, V.mean_zero]⟩⟩
    · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V.mean y, by simp [hx₁.symm, V.mean_zero]⟩,
        (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
          ⟨0, hx₁.symm, by simp [hx₁.symm, V.mean_zero]⟩⟩
  let s' : ℝ := s / 8
  have hs'0 : 0 < s' := by positivity
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hV₀_lt⟩ := exists_lt_of_csInf_lt (hne_alt.image _)
    (by rw [← gaussianAltValue_def]; exact lt_mul_of_one_lt_left hg_V (by linarith : 1 < 1 + s'))
  have hV₀_sq : ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (w x : ℝ) * (V.mean x - V₀.mean x) ^ 2 / 2 < (1 + s') * g_V := by
    refine lt_of_eq_of_lt ?_ hV₀_lt
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def,
      toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero, NNReal.coe_one, mul_one, mul_div_assoc]
  let C_V₀ : ℝ := ∑ x ∈ Finset.univ.erase (0 : Fin (K + 1)), (V.mean x - V₀.mean x) ^ 2 / 2
  have hCV₀_nn : 0 ≤ C_V₀ := Finset.sum_nonneg fun x _ ↦ by positivity
  let β₁ : ℝ := max 1 β
  have hβ₁_1 : 1 ≤ β₁ := le_max_left 1 β
  have hβ_le : β ≤ β₁ := le_max_right 1 β
  let c_arm : ℝ := (s' ^ 2 / (2 * (1 + 2 * s' / 3))) * ((1 - s) / (2 * (K : ℝ) * g_V))
  have hc_arm : 0 < c_arm := by positivity
  let A_const : ℝ := 2 * max 0 (Real.log (1 / (c_α * g_V) + 1))
  let maj : ℝ → ℝ := fun δ ↦
    |Real.log δ| ^ β *
      ((K : ℝ) * Real.exp (-c_arm * |Real.log δ|) + (K : ℝ) * |Real.log δ| ^ (-(β₁ + 1)))
  have hmaj_lim : Tendsto maj (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ ↦ (K : ℝ) * (L ^ β * Real.exp (-c_arm * L))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_rpow hc_arm β).const_mul (K : ℝ)
    have h2 : Tendsto (fun L : ℝ ↦ (K : ℝ) * L ^ (β - (β₁ + 1))) atTop (𝓝 0) := by
      have hneg : 0 < -(β - (β₁ + 1)) := by linarith
      simpa using (tendsto_rpow_neg_atTop hneg).const_mul (K : ℝ)
    have hsum : Tendsto (fun L : ℝ ↦
        (K : ℝ) * (L ^ β * Real.exp (-c_arm * L)) + (K : ℝ) * L ^ (β - (β₁ + 1)))
        atTop (𝓝 0) := by
      simpa using h1.add h2
    refine (hsum.comp tendsto_abs_log_nhdsGT_zero'').congr'
      ((tendsto_abs_log_nhdsGT_zero''.eventually (eventually_gt_atTop (0 : ℝ))).mono
        fun δ hL ↦ ?_)
    simp only [Function.comp_apply, maj]
    rw [Real.rpow_sub hL, Real.rpow_neg hL.le, div_eq_mul_inv]
    ring
  have hBdev_lim : Tendsto (fun δ : ℝ ↦
      ((1 + s') * C_V₀ + (1 + s'⁻¹) * (K : ℝ) *
        max 0 (A_const + (β₁ + 5) * Real.log |Real.log δ|)) / |Real.log δ|)
      (𝓝[>] 0) (𝓝 0) := by
    have hlog_div : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
      refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦
          div_nonneg (Real.log_nonneg hL) (by linarith))
        ((eventually_ge_atTop (1 : ℝ)).mono fun L hL ↦ ?_)
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 : ℝ) |>.trans
          (by simp))
      have hL0 : 0 < L := by linarith
      have hlog_le : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL0 (1 / 2 : ℝ))
        rw [Real.log_rpow hL0] at h1
        linarith
      refine (div_le_div_of_nonneg_right hlog_le hL0.le).trans_eq ?_
      calc 2 * L ^ (1 / 2 : ℝ) / L
          = 2 * (L ^ (1 / 2 : ℝ) / L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * L ^ ((1 / 2 : ℝ) - 1) := by rw [← Real.rpow_sub hL0]
        _ = 2 * L ^ (-(1 / 2 : ℝ)) := by norm_num
    have hL_inv : Tendsto (fun L : ℝ ↦
        ((1 + s') * C_V₀ + (1 + s'⁻¹) * (K : ℝ) * max 0 A_const) / L +
        ((1 + s'⁻¹) * (K : ℝ) * (β₁ + 5)) * (Real.log L / L)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
        (hlog_div.const_mul ((1 + s'⁻¹) * (K : ℝ) * (β₁ + 5)))
    refine squeeze_zero' ((tendsto_abs_log_nhdsGT_zero''.eventually
        (eventually_ge_atTop (1 : ℝ))).mono fun δ hL1 ↦ by positivity)
      ((tendsto_abs_log_nhdsGT_zero''.eventually (eventually_ge_atTop (1 : ℝ))).mono
        fun δ hL1 ↦ ?_) (hL_inv.comp tendsto_abs_log_nhdsGT_zero'')
    have hL0 : 0 < |Real.log δ| := by linarith
    have hmax_le : max 0 (A_const + (β₁ + 5) * Real.log |Real.log δ|) ≤
        max 0 A_const + (β₁ + 5) * Real.log |Real.log δ| :=
      max_le (add_nonneg (le_max_left 0 A_const) (mul_nonneg (by positivity) (Real.log_nonneg hL1)))
        (add_le_add (le_max_right 0 A_const) le_rfl)
    simp only [Function.comp_apply]
    refine (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax_le
      (by positivity))) hL0.le).trans_eq ?_
    ring
  have htau_atTop : Tendsto (fun δ : ℝ ↦ (1 - s) * (|Real.log δ| ^ 2 / (c_α * g_V)))
      (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun L : ℝ ↦ ((1 - s) / (c_α * g_V)) * L ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
    exact (h1.comp tendsto_abs_log_nhdsGT_zero'').congr fun δ ↦ by simp; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg) ?_ hmaj_lim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, witnessAlpha_eventually_eq hc,
    tendsto_abs_log_nhdsGT_zero''.eventually (eventually_ge_atTop (1 : ℝ)),
    htau_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    hBdev_lim.eventually (Iio_mem_nhds (by positivity : 0 < s / 2))] with
    δ hδ01 hα_eq hL1 hτ2 hBsmall
  let L : ℝ := |Real.log δ|
  have hL0 : 0 < L := by linarith
  have hL_eq : L = -Real.log δ := abs_of_neg (Real.log_neg hδ01.1 hδ01.2)
  let τ0 : ℝ := L ^ 2 / (c_α * g_V)
  let T : ℕ := Nat.floor ((1 - s) * τ0)
  have hT_ge_half : (1 - s) * τ0 / 2 ≤ (T : ℝ) := by
    have hfloor := Nat.sub_one_lt_floor ((1 - s) * τ0)
    change (1 - s) * τ0 - 1 < (T : ℝ) at hfloor
    linarith [show (2 : ℝ) ≤ (1 - s) * τ0 from hτ2]
  have hT_le : (T : ℝ) ≤ (1 - s) * τ0 := Nat.floor_le (by positivity)
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (T : ℝ) := by linarith [show (2 : ℝ) ≤ (1 - s) * τ0 from hτ2]
    exact_mod_cast this
  let δ' : ℝ := L ^ (-(β₁ + 1))
  have hδ' : 0 < δ' := Real.rpow_pos_of_pos hL0 _
  let B_dev : ℝ := max 0 (-Real.log δ' + Real.log ((T : ℝ) * ((T : ℝ) + 1)))
  have hBdev_le : B_dev ≤ max 0 (A_const + (β₁ + 5) * Real.log L) := by
    refine max_le_max le_rfl ?_
    have hneg_log : -Real.log δ' = (β₁ + 1) * Real.log L := by
      dsimp [δ']; rw [Real.log_rpow hL0]; ring
    have hT_ub : (T : ℝ) ≤ (1 / (c_α * g_V)) * L ^ 2 := by
      refine hT_le.trans ?_
      exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans_eq (by dsimp [τ0]; ring)
    have hT1_ub : (T : ℝ) + 1 ≤ (1 / (c_α * g_V) + 1) * L ^ 2 := by
      have h1L2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
      nlinarith
    have hprod_ub : (T : ℝ) * ((T : ℝ) + 1) ≤ (1 / (c_α * g_V) + 1) ^ 2 * L ^ 4 := by
      have hT_ub' : (T : ℝ) ≤ (1 / (c_α * g_V) + 1) * L ^ 2 := by
        nlinarith [sq_nonneg L]
      exact (mul_le_mul hT_ub' hT1_ub (by positivity) (by positivity)).trans_eq (by ring)
    have hlog_T : Real.log ((T : ℝ) * ((T : ℝ) + 1)) ≤ A_const + 4 * Real.log L := by
      calc Real.log ((T : ℝ) * ((T : ℝ) + 1))
          ≤ Real.log ((1 / (c_α * g_V) + 1) ^ 2 * L ^ 4) :=
            Real.log_le_log (by positivity) hprod_ub
        _ = 2 * Real.log (1 / (c_α * g_V) + 1) + 4 * Real.log L := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
        _ ≤ A_const + 4 * Real.log L := by
            dsimp [A_const]; linarith [le_max_right (0 : ℝ) (Real.log (1 / (c_α * g_V) + 1))]
    linarith
  have hrem_lt : (1 + s') * C_V₀ + (1 + s'⁻¹) * (K : ℝ) * B_dev < (s / 2) * L := by
    have h1 : ((1 + s') * C_V₀ + (1 + s'⁻¹) * (K : ℝ) * B_dev) / L ≤
        ((1 + s') * C_V₀ + (1 + s'⁻¹) * (K : ℝ) *
          max 0 (A_const + (β₁ + 5) * Real.log L)) / L :=
      div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdev_le
        (by positivity))) hL0.le
    exact (div_lt_iff₀ hL0).mp (h1.trans_lt hBsmall)
  have hKdev_lt : (K : ℝ) * B_dev < L := by
    have hB_nn : 0 ≤ B_dev := le_max_left 0 _
    have h1 : (K : ℝ) * B_dev ≤ (1 + s'⁻¹) * (K : ℝ) * B_dev :=
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg K) hB_nn)
        (by linarith [inv_pos.mpr hs'0])).trans_eq (mul_assoc _ _ _).symm
    have h2 : (1 + s'⁻¹) * (K : ℝ) * B_dev ≤ (1 + s') * C_V₀ + (1 + s'⁻¹) * (K : ℝ) * B_dev :=
      le_add_of_nonneg_left (by positivity)
    have h3 : (s / 2) * L < L := by nlinarith
    exact (h1.trans h2).trans_lt (hrem_lt.trans h3)
  let π := witnessPolicy hK c_α δ
  let μ := trajLaw π V.armLaw q
  let E_cnt : Set (ℕ → StepCoord K ℝ 𝒵) :=
    ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      {ω | 1 + (1 + s') * ((witnessAlpha c_α δ : ℝ) * (w x : ℝ)) * (T : ℝ) <
        (armCount x (T + 1) ω : ℝ)}
  let E_dev : Set (ℕ → StepCoord K ℝ 𝒵) :=
    ⋃ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      {ω | ∃ r < T, 1 ≤ armCount x (r + 1) ω ∧
        -Real.log δ' + Real.log ((T : ℝ) * ((T : ℝ) + 1)) ≤
          (armCount x (r + 1) ω : ℝ) / 2 * (trajEmpMean x (r + 1) ω - V.mean x) ^ 2}
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopTime ω ≤ (T : WithTop ℕ)} ⊆ E_cnt ∪ E_dev := by
    intro ω hstop; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_or, not_exists,
      not_and, E_cnt, E_dev] at hnot
    exact witness_lower_tail_good_event_false hK V V₀ hbest hV₀ hc hs0 hs1 hL0 rfl hL_eq hδ01.1
      hδ01.2.le hα_eq rfl hV₀_sq hrem_lt hKdev_lt hT_le ω hstop
      (fun x hx0 ↦ not_lt.mp (hnot.1 x (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)))
      (fun x hx0 r hrT hm1 ↦ (not_le.mp (hnot.2 x (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)
        r hrT hm1)).le.trans (le_max_right 0 _))
      (le_max_left 0 _)
  have hP_cnt : μ.real E_cnt ≤ (K : ℝ) * Real.exp (-c_arm * L) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x hx ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
    have hx0 := (Finset.mem_erase.mp hx).1
    refine (witness_armCount_upper_freedman hK V q hc hs'0 δ T hT1 x hx0).trans
      (Real.exp_le_exp.mpr ?_)
    have hw_x : (w x : ℝ) = (K : ℝ)⁻¹ := by simp [w, witnessUnifWeights_apply, hx0]
    have hlow : (1 - s) / (2 * (K : ℝ) * g_V) * L ≤
        (witnessAlpha c_α δ : ℝ) * (w x : ℝ) * (T : ℝ) := by
      rw [hα_eq, hw_x]
      have h1 : (c_α / L) * (K : ℝ)⁻¹ * ((1 - s) * τ0 / 2) ≤
          (c_α / L) * (K : ℝ)⁻¹ * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_ge_half (by positivity)
      exact (le_of_eq (by dsimp [τ0]; field_simp [hc.ne', hL0.ne', hg_V.ne'])).trans h1
    have hmul := mul_le_mul_of_nonneg_left hlow
      (by positivity : 0 ≤ s' ^ 2 / (2 * (1 + 2 * s' / 3)))
    have heq1 : (s' ^ 2 / (2 * (1 + 2 * s' / 3))) * ((1 - s) / (2 * (K : ℝ) * g_V) * L) =
        c_arm * L := by dsimp [c_arm]; ring
    rw [heq1] at hmul
    linarith [show -(s' ^ 2 / (2 * (1 + 2 * s' / 3))) *
        ((witnessAlpha c_α δ : ℝ) * (w x : ℝ)) * (T : ℝ) =
        -(s' ^ 2 / (2 * (1 + 2 * s' / 3)) * ((witnessAlpha c_α δ : ℝ) * (w x : ℝ) * (T : ℝ))) by
      ring]
  have hP_dev : μ.real E_dev ≤ (K : ℝ) * δ' := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x _ ↦
      witness_anytime_dev_le V q π x T hδ').trans_eq (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]))
  exact mul_le_mul_of_nonneg_left
    ((measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hP_cnt hP_dev)))
    (Real.rpow_nonneg (abs_nonneg _) _)

lemma witnessPolicy_expectedStopTime_bounds {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α : ℝ} (hc : 0 < c_α) :
    let g_V := gaussianAltValue V (witnessUnifWeights K)
    (∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫⁻ ω, stopTimeENNReal (witnessPolicy hK c_α δ) ω ∂trajLaw (witnessPolicy hK c_α δ)
        V.armLaw q) ≠ ∞) ∧
    ∀ s : ℝ, 0 < s → s < 1 → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (1 - s) * (|Real.log δ| ^ 2 / (c_α * g_V)) ≤
        expectedStopTime (witnessPolicy hK c_α δ) V.armLaw q ∧
      expectedStopTime (witnessPolicy hK c_α δ) V.armLaw q ≤
        (1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V)) := by
  intro g_V
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  have hub_ev : ∀ s : ℝ, 0 < s → s < 1 → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫⁻ ω, stopTimeENNReal (witnessPolicy hK c_α δ) ω ∂trajLaw (witnessPolicy hK c_α δ)
        V.armLaw q) ≠ ∞ ∧
      expectedStopTime (witnessPolicy hK c_α δ) V.armLaw q ≤
        (1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V)) := by
    intro s hs0 hs1
    let s₀ : ℝ := s / 2
    have hs₀0 : 0 < s₀ := by positivity
    have hs₀1 : s₀ < 1 := by dsimp [s₀]; linarith
    obtain ⟨c_tail, hc_tail, hev_tail⟩ := witnessPolicy_tail_bound hK V hbest q hc hs₀0 hs₀1
    have hrate_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        0 < c_tail * (witnessAlpha c_α δ : ℝ) ∧
        2 * (K : ℝ) * (Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) *
          ↑(Nat.ceil ((1 + s₀) * (|Real.log δ| ^ 2 / (c_α * g_V))))) /
            (1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ)))) ≤
          (s / 4) * (|Real.log δ| ^ 2 / (c_α * g_V)) := by
      have hexp_lim : Tendsto (fun δ : ℝ ↦
          2 * (K : ℝ) * Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
            ((c_tail * c_α / |Real.log δ|) * (|Real.log δ| ^ 2 / (c_α * g_V))))
          (𝓝[>] 0) (𝓝 0) := by
        let c₁ : ℝ := c_tail * (1 + s₀) / g_V
        have hc₁ : 0 < c₁ := by positivity
        have hlim : Tendsto (fun L : ℝ ↦
            (2 * (K : ℝ) * g_V / c_tail) * (L ^ (-1 : ℝ) * Real.exp (-c₁ * L))) atTop (𝓝 0) := by
          simpa using (tendsto_exp_neg_mul_rpow hc₁ (-1)).const_mul (2 * (K : ℝ) * g_V / c_tail)
        refine (hlim.comp tendsto_abs_log_nhdsGT_zero'').congr'
          ((tendsto_abs_log_nhdsGT_zero''.eventually (eventually_gt_atTop (0 : ℝ))).mono
            fun δ hL ↦ ?_)
        simp only [Function.comp_apply, Real.rpow_neg_one]
        dsimp [c₁]
        field_simp [hc_tail.ne', hc.ne', hg_V.ne', hL.ne']
      have halpha_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < c_tail * (witnessAlpha c_α δ : ℝ) ∧
          1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ)) ≥
            c_tail * (witnessAlpha c_α δ : ℝ) / 2 := by
        have hα0 : Tendsto (fun δ : ℝ ↦ c_tail * (witnessAlpha c_α δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun L : ℝ ↦ c_tail * (c_α / L)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul c_tail
          exact (h1.comp tendsto_abs_log_nhdsGT_zero'').congr'
            ((witnessAlpha_eventually_eq hc).mono fun δ h ↦ by simp [h])
        filter_upwards [hα0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with δ hlt
        have hpos : 0 < c_tail * (witnessAlpha c_α δ : ℝ) := mul_pos hc_tail (witnessAlpha_pos hc δ)
        have hexp : Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ)) ≤
            1 - c_tail * (witnessAlpha c_α δ : ℝ) / 2 := by
          have h2 : 1 / (1 + c_tail * (witnessAlpha c_α δ : ℝ)) ≤
              1 - c_tail * (witnessAlpha c_α δ : ℝ) / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg (c_tail * (witnessAlpha c_α δ : ℝ))]
          have hadd := Real.add_one_le_exp (c_tail * (witnessAlpha c_α δ : ℝ))
          calc Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ))
              = Real.exp (-(c_tail * (witnessAlpha c_α δ : ℝ))) := by ring_nf
            _ = (Real.exp (c_tail * (witnessAlpha c_α δ : ℝ)))⁻¹ := Real.exp_neg _
            _ ≤ (1 + c_tail * (witnessAlpha c_α δ : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) (by linarith)
            _ = 1 / (1 + c_tail * (witnessAlpha c_α δ : ℝ)) := (one_div _).symm
            _ ≤ 1 - c_tail * (witnessAlpha c_α δ : ℝ) / 2 := h2
        exact ⟨hpos, by linarith⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, witnessAlpha_eventually_eq hc, halpha_pos,
        hexp_lim.eventually (Iic_mem_nhds (by positivity : 0 < s / 8))] with
        δ hδ01 hα_eq ⟨ha_pos, h1ea⟩ hexp_le
      have hL_pos : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ01.1 hδ01.2).ne
      refine ⟨ha_pos, ?_⟩
      let N : ℕ := Nat.ceil ((1 + s₀) * (|Real.log δ| ^ 2 / (c_α * g_V)))
      have hN_ge : (1 + s₀) * (|Real.log δ| ^ 2 / (c_α * g_V)) ≤ (N : ℝ) := Nat.le_ceil _
      have ha_eq : c_tail * (witnessAlpha c_α δ : ℝ) = c_tail * c_α / |Real.log δ| := by
        rw [hα_eq]; ring
      have hexp_N : Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)) ≤
          Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) := by
        refine Real.exp_le_exp.mpr ?_
        calc -c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)
            = -(c_tail * (witnessAlpha c_α δ : ℝ)) * (N : ℝ) := by ring
          _ ≤ -(c_tail * (witnessAlpha c_α δ : ℝ)) *
                ((1 + s₀) * (|Real.log δ| ^ 2 / (c_α * g_V))) :=
              mul_le_mul_of_nonpos_left hN_ge (neg_nonpos.mpr ha_pos.le)
          _ = -(c_tail * (1 + s₀) / g_V) * |Real.log δ| := by
              rw [hα_eq]; field_simp [hc.ne', hL_pos.ne', hg_V.ne']
      have h1 : 2 * (K : ℝ) * (Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)) /
            (1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ)))) ≤
          2 * (2 * (K : ℝ) * Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
            (c_tail * c_α / |Real.log δ|)) := by
        have hden : c_tail * c_α / |Real.log δ| / 2 ≤
            1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ)) := by
          rw [← ha_eq]; exact h1ea
        calc 2 * (K : ℝ) * (Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)) /
              (1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ))))
            ≤ 2 * (K : ℝ) * (Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
                (c_tail * c_α / |Real.log δ| / 2)) := by
              gcongr
          _ = 2 * (2 * (K : ℝ) * Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
                (c_tail * c_α / |Real.log δ|)) := by ring
      have h2 : 2 * (2 * (K : ℝ) * Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
            (c_tail * c_α / |Real.log δ|)) ≤ (s / 4) * (|Real.log δ| ^ 2 / (c_α * g_V)) := by
        have h3 := mul_le_mul_of_nonneg_right hexp_le
          (by positivity : 0 ≤ |Real.log δ| ^ 2 / (c_α * g_V))
        have heq_l : 2 * ↑K * Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
              (c_tail * c_α / |Real.log δ| * (|Real.log δ| ^ 2 / (c_α * g_V))) *
              (|Real.log δ| ^ 2 / (c_α * g_V)) =
            2 * ↑K * Real.exp (-(c_tail * (1 + s₀) / g_V) * |Real.log δ|) /
              (c_tail * c_α / |Real.log δ|) := by
          field_simp [hc_tail.ne', hc.ne', hg_V.ne', hL_pos.ne']
        rw [heq_l] at h3
        linarith
      exact h1.trans h2
    have hhead_le : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ((Nat.ceil ((1 + s₀) * (|Real.log δ| ^ 2 / (c_α * g_V))) : ℝ)) +
          (s / 4) * (|Real.log δ| ^ 2 / (c_α * g_V)) ≤
        (1 + s) * (|Real.log δ| ^ 2 / (c_α * g_V)) := by
      have h1_lim : Tendsto (fun δ : ℝ ↦ (1 : ℝ) / (|Real.log δ| ^ 2 / (c_α * g_V)))
          (𝓝[>] 0) (𝓝 0) := by
        have hpow : Tendsto (fun L : ℝ ↦ (c_α * g_V) / L ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        exact (hpow.comp tendsto_abs_log_nhdsGT_zero'').congr'
          ((tendsto_abs_log_nhdsGT_zero''.eventually (eventually_gt_atTop (0 : ℝ))).mono
            fun δ hL ↦ by simp only [Function.comp_apply]; field_simp [hL.ne'])
      filter_upwards [h1_lim.eventually (Iic_mem_nhds (by positivity : 0 < s / 4)),
        tendsto_abs_log_nhdsGT_zero''.eventually (eventually_gt_atTop (0 : ℝ))] with δ h1d hL
      have htau_pos : 0 < |Real.log δ| ^ 2 / (c_α * g_V) := by positivity
      have h1le : 1 ≤ (s / 4) * (|Real.log δ| ^ 2 / (c_α * g_V)) := by
        have := mul_le_mul_of_nonneg_right h1d htau_pos.le
        rwa [div_mul_cancel₀ _ htau_pos.ne'] at this
      have hceil := Nat.ceil_lt_add_one
        (by positivity : 0 ≤ (1 + s₀) * (|Real.log δ| ^ 2 / (c_α * g_V)))
      dsimp [s₀] at hceil ⊢; linarith
    filter_upwards [hev_tail, hrate_pos, hhead_le] with δ htail ⟨ha_pos, htail_geo⟩ hhead
    let π := witnessPolicy hK c_α δ
    let μ := trajLaw π V.armLaw q
    let τ0 : ℝ := |Real.log δ| ^ 2 / (c_α * g_V)
    let N : ℕ := Nat.ceil ((1 + s₀) * τ0)
    let f_ub : ℕ → ℝ := fun r ↦
      if r < N then 1 else 2 * (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (r : ℝ))
    have hsumm_ub : Summable f_ub := by
      rw [← summable_nat_add_iff N]
      refine ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos))).mul_left
          (2 * (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)))).congr fun j ↦ ?_
      have hnot : ¬ (j + N < N) := by omega
      simp only [f_ub, hnot, ↓reduceIte, Nat.cast_add]
      rw [show -c_tail * (witnessAlpha c_α δ : ℝ) * ((j : ℝ) + (N : ℝ)) =
          -c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ) +
            (j : ℝ) * (-(c_tail * (witnessAlpha c_α δ : ℝ))) by ring,
        Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    have hprob_le : ∀ r : ℕ, μ {ω | (r : WithTop ℕ) ≤ π.stopIdx ω} ≤ ENNReal.ofReal (f_ub r) := by
      intro r
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change μ.real {ω | (r : WithTop ℕ) ≤ π.stopIdx ω} ≤ f_ub r
      by_cases hrN : r < N
      · simp only [f_ub, hrN, ↓reduceIte]; exact measureReal_le_one
      · simp only [f_ub, hrN, ↓reduceIte]
        have hr_ge : (1 + s₀) * τ0 ≤ (r : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp hrN))
        simpa [Policy.stopTime_gt_iff] using htail r hr_ge
    have hlint_le : (∫⁻ ω, stopTimeENNReal π ω ∂μ) ≤
        ENNReal.ofReal (∑' r : ℕ, f_ub r) := by
      rw [lintegral_stopTimeENNReal_eq_tsum]
      exact (tsum_le_tsum hprob_le).trans_eq
        ((ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by
          dsimp [f_ub]; split_ifs <;> positivity) hsumm_ub).symm)
    have hfinδ : (∫⁻ ω, stopTimeENNReal π ω ∂μ) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le
    refine ⟨hfinδ, ?_⟩
    rw [expectedStopTime_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans ?_
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun r ↦ by dsimp [f_ub]; split_ifs <;> positivity),
      ← hsumm_ub.sum_add_tsum_nat_add N]
    have hhead_sum : ∑ r ∈ Finset.range N, f_ub r = (N : ℝ) := by
      rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_range.mp hr) hnot]
      simp
    have htail_sum : (∑' j : ℕ, f_ub (j + N)) ≤
        2 * (K : ℝ) * (Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)) /
          (1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ)))) := by
      have hcongr : (∑' j : ℕ, f_ub (j + N)) =
          2 * (K : ℝ) * ∑' j : ℕ, Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) *
            ((N + j : ℕ) : ℝ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hnot : ¬ (j + N < N) := by omega
        dsimp [f_ub]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Nat.add_comm j N]
      have hts : (∑' j : ℕ, Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * ((N + j : ℕ) : ℝ))) ≤
          Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) * (N : ℝ)) /
            (1 - Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ))) := by
        simpa only [← neg_mul] using tsum_exp_neg_mul_le ha_pos N
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left hts (by positivity)
    rw [hhead_sum]
    exact (add_le_add le_rfl (htail_sum.trans htail_geo)).trans hhead
  have hfin_ev := (hub_ev (1 / 2) (by norm_num) (by norm_num)).mono fun _ h ↦ h.1
  refine ⟨hfin_ev, fun s hs0 hs1 ↦ ?_⟩
  let s₀ : ℝ := s / 2
  have hlow := witnessPolicy_stopTime_lower_tail hK V hbest q hc
    (by positivity : 0 < s₀) (by dsimp [s₀]; linarith) (0 : ℝ)
  simp only [Real.rpow_zero, one_mul] at hlow
  have hlb_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (1 - s) * (|Real.log δ| ^ 2 / (c_α * g_V)) ≤
        expectedStopTime (witnessPolicy hK c_α δ) V.armLaw q := by
    filter_upwards [hfin_ev, hlow.eventually (Iic_mem_nhds (by positivity : 0 < s / 3))] with
      δ hfinδ hple
    let π := witnessPolicy hK c_α δ
    let μ := trajLaw π V.armLaw q
    let τ0 : ℝ := |Real.log δ| ^ 2 / (c_α * g_V)
    let n : ℕ := Nat.floor ((1 - s₀) * τ0)
    have hmeas : Measurable (stopTimeENNReal π (𝒵 := 𝒵)) := by
      rw [show (stopTimeENNReal π (𝒵 := 𝒵)) = fun ω ↦ ∑' r : ℕ,
          ({ω' : ℕ → StepCoord K ℝ 𝒵 | (r : WithTop ℕ) ≤ π.stopIdx ω'}).indicator 1 ω from
        funext fun ω ↦ by
          rw [stopTimeENNReal_eq_tsum]; exact tsum_congr fun r ↦ by split_ifs <;> simp_all]
      exact Measurable.tsum fun r ↦ measurable_const.indicator (measurableSet_le_stopIdx π r)
    have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 | (n : WithTop ℕ) < π.stopTime ω} ⊆
        {ω | ((n + 1 : ℕ) : ℝ≥0∞) ≤ stopTimeENNReal π ω} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢; rw [stopTimeENNReal_def]
      cases hst : π.stopTime ω with
      | top => simp
      | coe m =>
        rw [hst] at hω
        exact Nat.cast_le.mpr
          (Nat.succ_le_of_lt (Nat.cast_lt.mp (show (n : WithTop ℕ) < m from hω)))
    have hmark := ENNReal.toReal_mono hfinδ ((mul_le_mul_of_nonneg_left (measure_mono hsub)
      bot_le).trans (mul_meas_ge_le_lintegral₀ hmeas.aemeasurable ((n + 1 : ℕ) : ℝ≥0∞)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← expectedStopTime_def] at hmark
    have hms : MeasurableSet {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopTime ω ≤ (n : WithTop ℕ)} := by
      rw [show {ω : ℕ → StepCoord K ℝ 𝒵 | π.stopTime ω ≤ (n : WithTop ℕ)} =
          {ω | (n : WithTop ℕ) ≤ π.stopIdx ω}ᶜ from by ext ω; simp [← Policy.stopTime_gt_iff]]
      exact (measurableSet_le_stopIdx π n).compl
    have hgt : μ.real {ω | (n : WithTop ℕ) < π.stopTime ω} =
        1 - μ.real {ω | π.stopTime ω ≤ (n : WithTop ℕ)} := by
      rw [show {ω : ℕ → StepCoord K ℝ 𝒵 | (n : WithTop ℕ) < π.stopTime ω} =
          {ω | π.stopTime ω ≤ (n : WithTop ℕ)}ᶜ from by ext ω; simp [not_le],
        probReal_compl_eq_one_sub hms]
    have hprob_ge : 1 - s / 3 ≤ μ.real {ω | (n : WithTop ℕ) < π.stopTime ω} := by
      linarith
    have hn_gt : (1 - s₀) * τ0 < ((n + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hprod_ge : 1 - s ≤ (1 - s₀) * (1 - s / 3) := by
      dsimp [s₀]; nlinarith [sq_nonneg s]
    have h1 : (1 - s) * τ0 ≤ (1 - s₀) * τ0 * (1 - s / 3) := by
      calc (1 - s) * τ0 ≤ ((1 - s₀) * (1 - s / 3)) * τ0 :=
            mul_le_mul_of_nonneg_right hprod_ge (by positivity)
        _ = (1 - s₀) * τ0 * (1 - s / 3) := by ring
    have h2 : (1 - s₀) * τ0 * (1 - s / 3) ≤
        ((n + 1 : ℕ) : ℝ) * μ.real {ω | (n : WithTop ℕ) < π.stopTime ω} :=
      mul_le_mul hn_gt.le hprob_ge (by linarith) (by positivity)
    exact h1.trans (h2.trans hmark)
  filter_upwards [hub_ev s hs0 hs1, hlb_ev] with δ ⟨_, hub⟩ hlb
  exact ⟨hlb, hub⟩

lemma witnessPolicy_tauConcentratesP2 {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    {c_α : ℝ} (hc : 0 < c_α) :
    TauConcentratesP2 (witnessPolicy hK c_α) V q := by
  rw [TauConcentratesP2_def]
  obtain ⟨hfin_ev, hbounds⟩ := witnessPolicy_expectedStopTime_bounds hK V hbest q hc
  refine ⟨hfin_ev, fun ε hε ↦ ?_⟩
  let g_V := gaussianAltValue V (witnessUnifWeights K)
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  let s : ℝ := min (ε / 4) (1 / 4)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs_le_ε : s ≤ ε / 4 := min_le_left _ _
  have hs_le_q : s ≤ 1 / 4 := min_le_right _ _
  have hlow := witnessPolicy_stopTime_lower_tail hK V hbest q hc hs0 hs1 0
  simp only [Real.rpow_zero, one_mul] at hlow
  obtain ⟨c_tail, hc_tail, hev_tail⟩ :=
    witnessPolicy_tail_bound hK V hbest q hc (by positivity : 0 < s / 2) (by linarith)
  have hup_lim : Tendsto (fun δ : ℝ ↦
      2 * (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) *
        ((1 + s / 2) * (|Real.log δ| ^ 2 / (c_α * g_V))))) (𝓝[>] 0) (𝓝 0) := by
    have hL : Tendsto (fun L : ℝ ↦
        2 * (K : ℝ) * Real.exp (-(c_tail * (1 + s / 2) / g_V) * L)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
        (neg_lt_zero.mpr (by positivity : 0 < c_tail * (1 + s / 2) / g_V))).mpr
        tendsto_id)).const_mul (2 * (K : ℝ))
    refine (hL.comp tendsto_abs_log_nhdsGT_zero'').congr'
      ((witnessAlpha_eventually_eq hc).and (tendsto_abs_log_nhdsGT_zero''.eventually
        (eventually_gt_atTop (0 : ℝ))) |>.mono fun δ ⟨hα, hLpos⟩ ↦ ?_)
    simp only [Function.comp_apply, hα]; congr 2; field_simp [hc.ne', hLpos.ne', hg_V.ne']
  have htau_atTop : Tendsto (fun δ : ℝ ↦ (s / 2) * (|Real.log δ| ^ 2 / (c_α * g_V)))
      (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun L : ℝ ↦ ((s / 2) / (c_α * g_V)) * L ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
    exact (h1.comp tendsto_abs_log_nhdsGT_zero'').congr fun δ ↦ by simp; ring
  have hsum_lim : Tendsto (fun δ : ℝ ↦
      (trajLaw (witnessPolicy hK c_α δ) V.armLaw q).real
        {ω | (witnessPolicy hK c_α δ).stopTime ω ≤
          (Nat.floor ((1 - s) * (|Real.log δ| ^ 2 / (c_α * g_V))) : WithTop ℕ)} +
      2 * (K : ℝ) * Real.exp (-c_tail * (witnessAlpha c_α δ : ℝ) *
        ((1 + s / 2) * (|Real.log δ| ^ 2 / (c_α * g_V))))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hlow.add hup_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards [hbounds s hs0 hs1, hev_tail, htau_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with δ ⟨hElb, hEub⟩ htail htau_big
  let π := witnessPolicy hK c_α δ
  let μ := trajLaw π V.armLaw q
  let τ0 : ℝ := |Real.log δ| ^ 2 / (c_α * g_V)
  let t : ℕ := Nat.floor ((1 + s) * τ0)
  let m : ℕ := Nat.floor ((1 - s) * τ0)
  have ht_ge : (1 + s / 2) * τ0 ≤ (t : ℝ) := by
    have hfloor := Nat.sub_one_lt_floor ((1 + s) * τ0)
    change (1 + s) * τ0 - 1 < (t : ℝ) at hfloor
    linarith [show (1 : ℝ) ≤ (s / 2) * τ0 from htau_big]
  have ht_le : (t : ℝ) ≤ (1 + s) * τ0 := Nat.floor_le (by positivity)
  have hsub : {ω : ℕ → StepCoord K ℝ 𝒵 |
        ε * expectedStopTime π V.armLaw q ≤
          |stopTimeReal π ω - expectedStopTime π V.armLaw q| ∨ π.stopTime ω = ⊤} ⊆
      {ω | π.stopTime ω ≤ (m : WithTop ℕ)} ∪ {ω | (t : WithTop ℕ) < π.stopTime ω} := by
    intro ω hbad; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hnot
    have hstop_ne : π.stopTime ω ≠ ⊤ := fun h ↦ by
      rw [h] at hnot; exact absurd hnot.2 (by simp)
    lift π.stopTime ω to ℕ using hstop_ne with n hn
    have hreal : stopTimeReal π ω = (n : ℝ) := by
      rw [stopTimeReal_def, stopTimeENNReal_def, ← hn, ENNReal.toReal_natCast]
    have hn_gt : (1 - s) * τ0 < (n : ℝ) := by
      have hm_lt : m < n := WithTop.coe_lt_coe.mp hnot.1
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_lt
      push_cast at hm1
      exact (Nat.lt_floor_add_one _).trans_le hm1
    have hn_le : (n : ℝ) ≤ (1 + s) * τ0 :=
      (Nat.cast_le.mpr (WithTop.coe_le_coe.mp hnot.2)).trans ht_le
    have hE_pos : 0 ≤ expectedStopTime π V.armLaw q := by
      rw [expectedStopTime_def]; exact ENNReal.toReal_nonneg
    have hτ0_nn : 0 ≤ τ0 := by positivity
    have hup : (n : ℝ) - expectedStopTime π V.armLaw q < ε * expectedStopTime π V.armLaw q := by
      have h1 : 1 + s < (1 + ε) * (1 - s) := by
        have h12 : (2 + ε) * s < ε := by
          by_cases hε1 : ε ≤ 1
          · calc (2 + ε) * s ≤ (2 + 1) * (ε / 4) := by gcongr
              _ < ε := by linarith
          · have hεgt : 1 < ε := lt_of_not_ge hε1
            calc (2 + ε) * s ≤ (2 + ε) * (1 / 4) := by gcongr
              _ < ε := by linarith
        linarith [show (1 + ε) * (1 - s) - (1 + s) = ε - (2 + ε) * s by ring]
      have hE_ge_τ : 0 < τ0 := by
        have : 1 ≤ (s / 2) * τ0 := htau_big
        nlinarith
      have h2 : (1 + s) * τ0 < (1 + ε) * ((1 - s) * τ0) := by
        calc (1 + s) * τ0 < ((1 + ε) * (1 - s)) * τ0 := mul_lt_mul_of_pos_right h1 hE_ge_τ
          _ = (1 + ε) * ((1 - s) * τ0) := by ring
      have h3 : (1 + ε) * ((1 - s) * τ0) ≤ (1 + ε) * expectedStopTime π V.armLaw q :=
        mul_le_mul_of_nonneg_left hElb (by positivity)
      linarith
    have hlo : expectedStopTime π V.armLaw q - (n : ℝ) < ε * expectedStopTime π V.armLaw q := by
      by_cases hε1 : 1 ≤ ε
      · have hn_pos : 0 < (n : ℝ) := lt_of_le_of_lt (mul_nonneg (by linarith) hτ0_nn) hn_gt
        have hmul : 1 * expectedStopTime π V.armLaw q ≤ ε * expectedStopTime π V.armLaw q :=
          mul_le_mul_of_nonneg_right hε1 hE_pos
        linarith
      · have hεlt : ε < 1 := lt_of_not_ge hε1
        have h1 : (1 - ε) * (1 + s) < 1 - s := by
          have h12 : (2 - ε) * s < ε := by
            calc (2 - ε) * s
                ≤ 2 * (ε / 4) := mul_le_mul (by linarith) hs_le_ε hs0.le (by positivity)
              _ < ε := by linarith
          linarith [show (1 - s) - (1 - ε) * (1 + s) = ε - (2 - ε) * s by ring]
        have hE_ge_τ : 0 < τ0 := by
          have : 1 ≤ (s / 2) * τ0 := htau_big
          nlinarith
        have h2 : (1 - ε) * ((1 + s) * τ0) < (1 - s) * τ0 := by
          calc (1 - ε) * ((1 + s) * τ0) = ((1 - ε) * (1 + s)) * τ0 := by ring
            _ < (1 - s) * τ0 := mul_lt_mul_of_pos_right h1 hE_ge_τ
        have h3 : (1 - ε) * expectedStopTime π V.armLaw q ≤ (1 - ε) * ((1 + s) * τ0) :=
          mul_le_mul_of_nonneg_left hEub (by linarith)
        linarith
    rcases hbad with hle | htop
    · rw [hreal] at hle; exact absurd (hle.trans_lt (abs_lt.mpr ⟨by linarith, hup⟩)) (lt_irrefl _)
    · exact WithTop.coe_ne_top (hn.trans htop)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (htail t ht_ge).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hcα_nn : 0 ≤ c_tail * (witnessAlpha c_α δ : ℝ) :=
    mul_nonneg hc_tail.le (witnessAlpha_pos hc δ).le
  nlinarith

/-- For any unit-variance Gaussian bandit `V` with a unique best arm and finite active-arm
`χ²`-divergences, there exists a bandit control policy satisfying all hypotheses of Theorem 4
(`AdmPolicyP2`, `UniformlyPacP2`, `IsBanditControlPolicy`, `TauConcentratesP2`) for every `η > 0`
and `κ > 0`. -/
theorem exists_banditControlPolicy_thm4_hypotheses {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) (V : GaussianBandit K) {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V x₁)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (π : ℝ → Policy K ℝ (Fin (K + 1))) (P : ℝ → GaussianBandit K → Measure (Fin (K + 1))),
      (∀ δ V', IsProbabilityMeasure (P δ V')) ∧
      AdmPolicyP2 V q η κ π ∧ UniformlyPacP2 π V q ∧ IsBanditControlPolicy π P ∧
      TauConcentratesP2 π V q := by
  let g_V := gaussianAltValue V (witnessUnifWeights K)
  let χ_V := (chiSqDiv (nonNullMix (witnessUnifWeights K) q) (q 0)).toReal
  let c_α := 2 * η * g_V / (χ_V + 1)
  have hg_V : 0 < g_V := gaussianAltValue_pos hK hbest
    fun x hx ↦ NNReal.coe_pos.mpr (witnessUnifWeights_pos hK hx)
  have hc_α : 0 < c_α := by dsimp [c_α]; positivity
  refine ⟨witnessPolicy hK c_α, fun δ _ ↦ witnessArmDist K c_α δ,
    fun δ _ ↦ isProbabilityMeasure_witnessArmDist hK c_α δ,
    ⟨fun _ hδ ↦ witnessPolicy_errProbP2_le hK V hbest q hc_α hδ,
      witnessPolicy_covertnessP2 hK V hbest q hχ hη hκ⟩,
    (UniformlyPacP2_def _ _ _).mpr fun V' _ ⟨_, hx'⟩ _ hδ ↦
      witnessPolicy_errProbP2_le hK V' hx' q hc_α hδ,
    witnessPolicy_isBanditControlPolicy hK hc_α,
    witnessPolicy_tauConcentratesP2 hK V hbest q hc_α⟩

/-- Explicit unconditional non-vacuity witness for `thm_main_result4`: on `gaussianTable3` with
`q = gaussianTable3.armLaw`, `0 < p2OptValue`, all hypotheses of Theorem 4 (`AdmPolicyP2`,
`UniformlyPacP2`, `IsBanditControlPolicy`, `TauConcentratesP2`) are jointly inhabited for every
`η > 0` and `0 < κ < 1`, and Theorem 4 applies to establish `exponentP2 ≤ √(2η) * p2OptValue`. -/
theorem thm_main_result4_nonvacuity {η κ : ℝ} (hη : 0 < η) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    0 < p2OptValue gaussianTable3 gaussianTable3.armLaw ∧
    ∃ (π : ℝ → Policy 2 ℝ (Fin 3)) (P : ℝ → GaussianBandit 2 → Measure (Fin 3)),
      (∀ δ V', IsProbabilityMeasure (P δ V')) ∧
      AdmPolicyP2 gaussianTable3 gaussianTable3.armLaw η κ π ∧
      UniformlyPacP2 π gaussianTable3 gaussianTable3.armLaw ∧
      IsBanditControlPolicy π P ∧
      TauConcentratesP2 π gaussianTable3 gaussianTable3.armLaw ∧
      exponentP2 π gaussianTable3 gaussianTable3.armLaw κ ≤
        ((Real.sqrt (2 * η) * p2OptValue gaussianTable3 gaussianTable3.armLaw : ℝ) : EReal) := by
  have hK : 1 ≤ (2 : ℕ) := by omega
  have hbest : UniqueBestArm gaussianTable3 (1 : Fin 3) := fun x hx ↦ by
    fin_cases x <;> [simp; exact absurd rfl hx; (simp; norm_num)]
  have hχ : ∀ x ≠ 0,
      chiSqDiv (gaussianTable3.armLaw x) (gaussianTable3.armLaw 0) ≠ ∞ := fun x _ ↦ by
    rw [GaussianBandit.armLaw_def, GaussianBandit.armLaw_def, gaussianTable3.mean_zero]
    exact chiSqDiv_gaussianReal_one_ne_top _
  have hno : ¬ ∃ w : Fin 3 → ℝ≥0, IsNonNullWeights w ∧
      nonNullMix w gaussianTable3.armLaw = gaussianTable3.armLaw 0 := by
    rintro ⟨w, hw, heq⟩
    apply gaussianTable3_no_mixture_eq
    refine ⟨![w 1, w 2], ?_, ?_⟩
    · rw [Fin.sum_univ_two]; have h1 := hw.2
      rw [Fin.sum_univ_three, hw.1, zero_add] at h1; simpa using h1
    · rw [nonNullMix_def, Fin.sum_univ_three, hw.1, zero_smul, zero_add] at heq; simpa using heq
  obtain ⟨π, P, hP, hAdm, hPac, hCtrl, hConc⟩ :=
    exists_banditControlPolicy_thm4_hypotheses hK gaussianTable3 hbest gaussianTable3.armLaw hχ
      hη hκ0
  let _ : ∀ δ V', IsProbabilityMeasure (P δ V') := hP
  exact ⟨p2OptValue_pos hK gaussianTable3 hbest gaussianTable3.armLaw hχ hno,
    π, P, hP, hAdm, hPac, hCtrl, hConc,
    thm_main_result4 hK gaussianTable3 hbest gaussianTable3.armLaw hχ hno hη.le hκ0 hκ1
      hAdm hPac hCtrl hConc⟩

end WitnessConcentrationAndNonvacuity

end Papers.arxiv_2311_12176
