module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Yaru Fu, Hong Wang,
   Guanghua Yang, Shaodan Ma, "Spectral-Efficiency and Energy-Efficiency of Variable-Length
   XP-HARQ", arXiv:2310.10964 (v1), https://arxiv.org/abs/2310.10964. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2310_10964.AsymptoticOutage
public import Papers.arxiv_2310_10964.ErgodicCapacity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Energy Efficiency Upper Bounds, Power Allocation, and Benchmarks for VL-XP-HARQ

Equal-power energy efficiency (EE) upper bounds, unconditional Rayleigh-fading rate-per-joule
bounds and low-power attainability, Dinkelbach transform and successive convex approximation (SCA)
power allocation for EE maximization, and $K = 2, 3$ benchmarks (`arXiv:2310.10964v1`).

## Main Declarations
* `energyEfficiency_pOut_const_power_le_ergodicCapacity_div`,
  `energyEfficiency_pOut_const_power_eq_ergodicCapacity_div_iff`,
  `energyEfficiency_pOut_const_power_le_channelGain_bound`,
  `energyEfficiency_pOut_const_power_lt_inv_mul_log_two`,
  `exists_vl_xp_harq_tendsto_ee_bound`: equal-power EE bounds and low-power attainability.
* `eeDinkelbachObj`, `eeDinkelbachParam`, `eeDinkelbachObj_self_eq_zero`,
  `nonneg_eeDinkelbachObj_iff`, `asympOutageProb_update_power_of_le`,
  `asympOutageProb_update_power_of_lt`, `hasDerivAt_asympOutageProb_update_power`,
  `deriv_asympOutageProb_update_power_of_lt`, `antitoneOn_asympOutageProb_update_power`,
  `convexOn_asympOutageProb_update_power`, `eeCoordFeasibleSet`, `convex_eeCoordFeasibleSet`,
  `eeCoordFeasibleSet_nonempty`, `convexOn_expectedEnergy_asympOutageProb`: Dinkelbach EE
  transform, coordinate power derivatives, monotonicity, convexity, and feasibility.
* `eeScaRewardSurrogate`, `eeScaRewardSurrogate_self`, `eeScaRewardSurrogate_le_expectedReward`,
  `concaveOn_eeScaRewardSurrogate`, `eeScaSubproblemObj`, `eeScaSubproblemObj_self`,
  `eeScaSubproblemObj_le_eeDinkelbachObj`, `concaveOn_eeScaSubproblemObj`: Taylor SCA reward
  surrogate and inner subproblem objective, tightness, minorization, and concavity on $(0, \infty)$.
* `outageVol_pos_of_pos`, `asympOutageProb_pos_of_pos`, `benchmarkSymbols2`, `benchmarkBits2`,
  `benchmarkPower`, `benchmarkSymbols3`, `benchmarkBits3`, `benchmark_twoRound_joint_nonvacuity`,
  `benchmark_threeRound_joint_nonvacuity`: outage-volume positivity and $K = 2, 3$ benchmarks.

## Source Correspondence
* Section IV & IV-A: `\eqref{eqn:EE}`, `\eqref{eqn:EEsame}`, `\eqref{bound:EE}` (plus Section VI).
* Section IV-B: `\eqref{MAX_EE}`, `\eqref{EE_MAX_FUN1}`, `\eqref{eta_n_R}`, `\eqref{EE_MAX_FUN2}`,
  `\eqref{app_G}`.
* Section V: $K = 2$ ($\mathbf{N}_2 = (100, 200)$) and $K = 3$ ($\mathbf{N}_3 = (100, 200, 250)$).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_10964

/-! ### Section IV.A: Equal-Power Energy Efficiency Upper Bounds and Low-Power Attainability -/

private theorem energyEfficiency_const_power_le_ergodicCapacity_div {b N p_out : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hP : 0 < P_const)
    (hSE : spectralEfficiency b N p_out K ≤ ergodicCapacity P_const σ_sq) :
    energyEfficiency b N (fun _ ↦ P_const) p_out K ≤ ergodicCapacity P_const σ_sq / P_const := by
  rw [energyEfficiency_const_power]; exact div_le_div_of_nonneg_right hSE hP.le
private theorem energyEfficiency_const_power_eq_ergodicCapacity_div_iff {b N p_out : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hP : 0 < P_const) :
    energyEfficiency b N (fun _ ↦ P_const) p_out K = ergodicCapacity P_const σ_sq / P_const ↔
      spectralEfficiency b N p_out K = ergodicCapacity P_const σ_sq := by
  rw [energyEfficiency_const_power, div_left_inj₀ hP.ne']
private theorem energyEfficiency_const_power_le_channelGain_bound {b N p_out : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hP : 0 < P_const) (hσ : 0 < σ_sq)
    (hSE : spectralEfficiency b N p_out K ≤ ergodicCapacity P_const σ_sq) :
    energyEfficiency b N (fun _ ↦ P_const) p_out K ≤
      (∫ g, g ∂(expMeasure 1)) / (σ_sq * Real.log 2) := by
  have hmean : ∫ g, g ∂(expMeasure 1) = 1 := by
    simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one]
  rw [hmean]; exact (energyEfficiency_const_power_le_ergodicCapacity_div hP hSE).trans
    (ergodicCapacity_div_lt_inv_mul_log_two hP hσ).le
private theorem energyEfficiency_const_power_lt_inv_mul_log_two {b N p_out : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hP : 0 < P_const) (hσ : 0 < σ_sq)
    (hSE : spectralEfficiency b N p_out K ≤ ergodicCapacity P_const σ_sq) :
    energyEfficiency b N (fun _ ↦ P_const) p_out K < 1 / (σ_sq * Real.log 2) :=
  (energyEfficiency_const_power_le_ergodicCapacity_div hP hSE).trans_lt
    (ergodicCapacity_div_lt_inv_mul_log_two hP hσ)
/-- Unconditional Rayleigh-fading equal-power EE bound
$\eta_K \le \bar{C}(P_{\mathrm{const}}) / P_{\mathrm{const}}$ on `pOut`. -/
theorem energyEfficiency_pOut_const_power_le_ergodicCapacity_div {b N : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hN : ∀ l < K, 0 ≤ N l) (hP : 0 < P_const) (hσ : 0 < σ_sq) :
    energyEfficiency b N (fun _ ↦ P_const) (pOut b N (fun _ ↦ P_const) σ_sq) K ≤
      ergodicCapacity P_const σ_sq / P_const :=
  energyEfficiency_const_power_le_ergodicCapacity_div hP
    (spectralEfficiency_pOut_le_ergodicCapacity hN hP.le hσ)
/-- Equality holds in the equal-power EE upper bound on `pOut` iff $\mathcal{T}_K = \bar{C}(P)$. -/
theorem energyEfficiency_pOut_const_power_eq_ergodicCapacity_div_iff {b N : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hP : 0 < P_const) :
    energyEfficiency b N (fun _ ↦ P_const) (pOut b N (fun _ ↦ P_const) σ_sq) K =
        ergodicCapacity P_const σ_sq / P_const ↔
      spectralEfficiency b N (pOut b N (fun _ ↦ P_const) σ_sq) K = ergodicCapacity P_const σ_sq :=
  energyEfficiency_const_power_eq_ergodicCapacity_div_iff hP
/-- Unconditional Rayleigh-fading equal-power EE bound
$\eta_K \le \mathbb{E}\{|h_1|^2\} / (\sigma^2 \ln 2)$ on `pOut`. -/
theorem energyEfficiency_pOut_const_power_le_channelGain_bound {b N : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hN : ∀ l < K, 0 ≤ N l) (hP : 0 < P_const) (hσ : 0 < σ_sq) :
    energyEfficiency b N (fun _ ↦ P_const) (pOut b N (fun _ ↦ P_const) σ_sq) K ≤
      (∫ g, g ∂(expMeasure 1)) / (σ_sq * Real.log 2) :=
  energyEfficiency_const_power_le_channelGain_bound hP hσ
    (spectralEfficiency_pOut_le_ergodicCapacity hN hP.le hσ)
/-- Unconditional strict Rayleigh-fading equal-power EE bound $\eta_K < 1 / (\sigma^2 \ln 2)$ on
`pOut` for non-negative blocklengths, $0 < P_{\mathrm{const}}$, and $0 < \sigma^2$. -/
theorem energyEfficiency_pOut_const_power_lt_inv_mul_log_two {b N : ℕ → ℝ}
    {P_const σ_sq : ℝ} {K : ℕ} (hN : ∀ l < K, 0 ≤ N l) (hP : 0 < P_const) (hσ : 0 < σ_sq) :
    energyEfficiency b N (fun _ ↦ P_const) (pOut b N (fun _ ↦ P_const) σ_sq) K <
      1 / (σ_sq * Real.log 2) :=
  energyEfficiency_const_power_lt_inv_mul_log_two hP hσ
    (spectralEfficiency_pOut_le_ergodicCapacity hN hP.le hσ)
/-- Asymptotic attainability of $1 / (\sigma^2 \ln 2)$ via multi-packet VL-XP-HARQ as
$P_{\mathrm{seq}} \to 0^+$ and $K_{\mathrm{seq}} \to \infty$ for any bounded variable blocklength
sequence `0 < N_min ≤ N k ≤ N_max` and any $0 < \sigma^2$. -/
theorem exists_vl_xp_harq_tendsto_ee_bound {N : ℕ → ℝ} {N_min N_max σ_sq : ℝ}
    (hN_pos : 0 < N_min) (hN : ∀ k, N_min ≤ N k ∧ N k ≤ N_max) (hσ : 0 < σ_sq) :
    ∃ (b_seq : ℕ → ℕ → ℝ) (K_seq : ℕ → ℕ) (P_seq : ℕ → ℝ),
      (∀ n k, 0 < b_seq n k) ∧ (∀ n, 0 < P_seq n) ∧ Tendsto P_seq atTop (𝓝 0) ∧
      Tendsto K_seq atTop atTop ∧ Tendsto (fun n ↦ accumBits (b_seq n) (K_seq n)) atTop atTop ∧
      Tendsto (fun n ↦ pOut (b_seq n) N (fun _ ↦ P_seq n) σ_sq (K_seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ energyEfficiency (b_seq n) N (fun _ ↦ P_seq n)
        (pOut (b_seq n) N (fun _ ↦ P_seq n) σ_sq) (K_seq n))
        atTop (𝓝 (1 / (σ_sq * Real.log 2))) := by
  let P_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hP_pos : ∀ n, 0 < P_seq n := fun n ↦ div_pos one_pos (by positivity)
  have hP_zero : Tendsto P_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hP_nhdsGT : Tendsto P_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hP_zero, Filter.Eventually.of_forall hP_pos⟩
  have hU_lim : Tendsto (fun n ↦ ergodicCapacity (P_seq n) σ_sq / P_seq n)
      atTop (𝓝 (1 / (σ_sq * Real.log 2))) :=
    (tendsto_ergodicCapacity_div_nhdsGT_zero hσ).comp hP_nhdsGT
  have hex : ∀ n : ℕ, ∃ (b : ℕ → ℝ) (K : ℕ),
      (∀ k, 0 < b k) ∧ n ≤ K ∧ (n : ℝ) ≤ accumBits b K ∧
      pOut b N (fun _ ↦ P_seq n) σ_sq K ≤ P_seq n ∧
      |energyEfficiency b N (fun _ ↦ P_seq n)
        (pOut b N (fun _ ↦ P_seq n) σ_sq) K -
        ergodicCapacity (P_seq n) σ_sq / P_seq n| ≤ P_seq n := fun n ↦ by
    obtain ⟨b_raw, _M_raw, K_raw, b_min, _b_max, hb_min_pos, hb_raw, _, _, hK_raw, _, hacc_raw,
      hp_raw, _, _, hse_raw⟩ :=
      exists_vl_xp_harq_tendsto_ergodicCapacity hN_pos hN (hP_pos n) hσ
    have hee_raw : Tendsto (fun m ↦ energyEfficiency (b_raw m) N (fun _ ↦ P_seq n)
        (pOut (b_raw m) N (fun _ ↦ P_seq n) σ_sq) (K_raw m))
        atTop (𝓝 (ergodicCapacity (P_seq n) σ_sq / P_seq n)) := by
      simpa only [energyEfficiency_const_power] using hse_raw.div_const (P_seq n)
    have hev := (hK_raw.eventually_ge_atTop n).and <|
      (hacc_raw.eventually_ge_atTop (n : ℝ)).and <|
      (hp_raw.eventually (ge_mem_nhds (hP_pos n))).and
        ((tendsto_iff_norm_sub_tendsto_zero.mp hee_raw).eventually (ge_mem_nhds (hP_pos n)))
    obtain ⟨m, hmK, hmAcc, hmP, hmEE⟩ := hev.exists
    exact ⟨b_raw m, K_raw m, fun k ↦ hb_min_pos.trans_le (hb_raw m k).1, hmK, hmAcc, hmP,
      by simpa [Real.norm_eq_abs] using hmEE⟩
  choose b_seq K_seq hb_pos hK_ge hacc_ge hp_le hee_dist using hex
  refine ⟨b_seq, K_seq, P_seq, hb_pos, hP_pos, hP_zero, tendsto_atTop_mono hK_ge tendsto_id,
    tendsto_atTop_mono hacc_ge tendsto_natCast_atTop_atTop,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP_zero
      (fun _ ↦ pOut_nonneg _ _ _ _ _) hp_le, ?_⟩
  have hdiff_zero : Tendsto (fun n ↦ energyEfficiency (b_seq n) N (fun _ ↦ P_seq n)
      (pOut (b_seq n) N (fun _ ↦ P_seq n) σ_sq) (K_seq n) -
      ergodicCapacity (P_seq n) σ_sq / P_seq n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using hee_dist n) hP_zero
  simpa only [add_sub_cancel, add_zero] using hU_lim.add hdiff_zero

/-! ### Section IV.B: EE Maximization via Dinkelbach Transform and SCA Power Allocation -/

/-- Dinkelbach subtraction-form objective $\bar{\mathcal{R}}(\mathbf{P}) - \beta
\bar{\mathcal{E}}(\mathbf{P})$ for EE maximization. -/
def eeDinkelbachObj (b N P : ℕ → ℝ) (σ_sq β : ℝ) (K : ℕ) : ℝ :=
  expectedReward b (asympOutageProb b N P σ_sq) K -
    β * expectedEnergy N P (asympOutageProb b N P σ_sq) K
/-- Definitional expansion of `eeDinkelbachObj`. -/
theorem eeDinkelbachObj_def (b N P : ℕ → ℝ) (σ_sq β : ℝ) (K : ℕ) :
    eeDinkelbachObj b N P σ_sq β K = expectedReward b (asympOutageProb b N P σ_sq) K -
      β * expectedEnergy N P (asympOutageProb b N P σ_sq) K := by rfl
/-- Dinkelbach outer-loop multiplier $\beta = \bar{\mathcal{R}}(\mathbf{P}) /
\bar{\mathcal{E}}(\mathbf{P})$ for EE maximization. -/
def eeDinkelbachParam (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) : ℝ :=
  expectedReward b (asympOutageProb b N P σ_sq) K /
    expectedEnergy N P (asympOutageProb b N P σ_sq) K
/-- Definitional expansion of `eeDinkelbachParam`. -/
theorem eeDinkelbachParam_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    eeDinkelbachParam b N P σ_sq K = expectedReward b (asympOutageProb b N P σ_sq) K /
      expectedEnergy N P (asympOutageProb b N P σ_sq) K := by rfl
/-- At `β = eeDinkelbachParam b N P σ_sq K`, `eeDinkelbachObj` vanishes when energy is nonzero. -/
theorem eeDinkelbachObj_self_eq_zero {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hE : expectedEnergy N P (asympOutageProb b N P σ_sq) K ≠ 0) :
    eeDinkelbachObj b N P σ_sq (eeDinkelbachParam b N P σ_sq K) K = 0 := by
  rw [eeDinkelbachObj_def, eeDinkelbachParam_def, div_mul_cancel₀ _ hE, sub_self]
/-- Dinkelbach fractional-programming equivalence for EE maximization. -/
theorem nonneg_eeDinkelbachObj_iff {b N P : ℕ → ℝ} {σ_sq β : ℝ} {K : ℕ}
    (hE : 0 < expectedEnergy N P (asympOutageProb b N P σ_sq) K) :
    0 ≤ eeDinkelbachObj b N P σ_sq β K ↔ β ≤ eeDinkelbachParam b N P σ_sq K := by
  rw [eeDinkelbachObj_def, eeDinkelbachParam_def, sub_nonneg, le_div_iff₀ hE]
/-- For `k ≤ r`, updating `P r` leaves `asympOutageProb` at round `k` unchanged. -/
theorem asympOutageProb_update_power_of_le (b N P : ℕ → ℝ) (σ_sq : ℝ)
    {k r : ℕ} (hkr : k ≤ r) (Pr : ℝ) :
    asympOutageProb b N (Function.update P r Pr) σ_sq k = asympOutageProb b N P σ_sq k := by
  rw [asympOutageProb_def, asympOutageProb_def]; congr 1; refine Finset.prod_congr rfl fun l hl ↦ ?_
  rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Finset.mem_range.mp hl) hkr))]
/-- For `r < k` and `P r ≠ 0`, `asympOutageProb` at round `k` scales inversely with `Pr`. -/
theorem asympOutageProb_update_power_of_lt (b N P : ℕ → ℝ) (σ_sq : ℝ)
    {k r : ℕ} (hrk : r < k) (hPr : P r ≠ 0) (Pr : ℝ) :
    asympOutageProb b N (Function.update P r Pr) σ_sq k =
      (asympOutageProb b N P σ_sq k * P r) * Pr⁻¹ := by
  have hr_mem : r ∈ Finset.range k := Finset.mem_range.mpr hrk
  rw [asympOutageProb_def, asympOutageProb_def, ← Finset.mul_prod_erase (Finset.range k) _ hr_mem,
    ← Finset.mul_prod_erase (Finset.range k) _ hr_mem, Function.update_self]
  have herase : ∏ l ∈ (Finset.range k).erase r, (σ_sq / Function.update P r Pr l) =
      ∏ l ∈ (Finset.range k).erase r, (σ_sq / P l) :=
    Finset.prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [herase]; have hcancel : (σ_sq / P r) * P r = σ_sq := div_mul_cancel₀ σ_sq hPr
  calc (σ_sq / Pr * ∏ l ∈ (Finset.range k).erase r, (σ_sq / P l)) * outageVol b N k
      = (((σ_sq / P r) * P r) * ∏ l ∈ (Finset.range k).erase r, (σ_sq / P l)) *
          outageVol b N k * Pr⁻¹ := by rw [hcancel, div_eq_mul_inv]; ring
    _ = ((σ_sq / P r * ∏ l ∈ (Finset.range k).erase r, (σ_sq / P l)) *
          outageVol b N k * P r) * Pr⁻¹ := by ring
/-- Exact partial derivative of `Pr ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k` at
`P r > 0`: zero when `k ≤ r`, and `-asympOutageProb b N P σ_sq k / P r` when `r < k`. -/
theorem hasDerivAt_asympOutageProb_update_power (b N : ℕ → ℝ) {P : ℕ → ℝ} (σ_sq : ℝ)
    (k r : ℕ) (hPr : 0 < P r) :
    HasDerivAt (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k)
      (if k ≤ r then 0 else -(asympOutageProb b N P σ_sq k / P r)) (P r) := by
  by_cases hkr : k ≤ r
  · rw [ite_eq_left hkr]
    have hfun : (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) =
        fun _ ↦ asympOutageProb b N P σ_sq k :=
      funext (asympOutageProb_update_power_of_le b N P σ_sq hkr)
    rw [hfun]; exact hasDerivAt_const (P r) _
  · rw [ite_eq_right hkr]; have hrk : r < k := Nat.lt_of_not_ge hkr
    have hfun : (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) =
        fun Pr ↦ (asympOutageProb b N P σ_sq k * P r) * Pr⁻¹ :=
      funext (asympOutageProb_update_power_of_lt b N P σ_sq hrk hPr.ne')
    rw [hfun]
    convert (hasDerivAt_inv hPr.ne').const_mul (asympOutageProb b N P σ_sq k * P r) using 1
    field_simp [hPr.ne']
/-- Closed-form `deriv` of `Pr ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k` for `r < k`.
-/
theorem deriv_asympOutageProb_update_power_of_lt (b N : ℕ → ℝ) {P : ℕ → ℝ} (σ_sq : ℝ)
    {k r : ℕ} (hrk : r < k) (hPr : 0 < P r) :
    deriv (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) (P r) =
      -(asympOutageProb b N P σ_sq k / P r) := by
  have hd := hasDerivAt_asympOutageProb_update_power b N σ_sq k r hPr
  rw [ite_eq_right (not_le.mpr hrk)] at hd; exact hd.deriv
private theorem convexOn_inv_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ioi] at hx hy; simp only [smul_eq_mul]
  have hcomb_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simp [hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  rw [inv_le_iff_one_le_mul₀' hcomb_pos]
  have halg : (a * x + b * y) * (a * x⁻¹ + b * y⁻¹) - 1 = a * b * (x - y) ^ 2 / (x * y) := by
    rw [show (1 : ℝ) = (a + b) ^ 2 by rw [hab, one_pow]]; field_simp [hx.ne', hy.ne']; ring
  linarith [div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))) (mul_pos hx hy).le]
private theorem antitoneOn_inv_Ioi : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi (0 : ℝ)) :=
  fun _ hx _ _ hxy ↦ inv_anti₀ hx hxy
/-- `Pr ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k` is antitone on `(0, ∞)`. -/
theorem antitoneOn_asympOutageProb_update_power (b N : ℕ → ℝ) {P : ℕ → ℝ} {σ_sq : ℝ}
    (k r : ℕ) (hP : ∀ l < k, 0 < P l) (hσ : 0 < σ_sq) :
    AntitoneOn (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) (Set.Ioi 0) := by
  rcases le_or_gt k r with hkr | hrk
  · intro x _ y _ _; dsimp only; rw [asympOutageProb_update_power_of_le b N P σ_sq hkr x,
      asympOutageProb_update_power_of_le b N P σ_sq hkr y]
  · intro x hx y hy hxy; dsimp only
    rw [asympOutageProb_update_power_of_lt b N P σ_sq hrk (hP r hrk).ne' x,
      asympOutageProb_update_power_of_lt b N P σ_sq hrk (hP r hrk).ne' y]
    exact mul_le_mul_of_nonneg_left (antitoneOn_inv_Ioi hx hy hxy)
      (mul_nonneg (asympOutageProb_nonneg fun l hl ↦ (div_pos hσ (hP l hl)).le) (hP r hrk).le)
/-- `Pr ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k` is convex on `(0, ∞)`. -/
theorem convexOn_asympOutageProb_update_power (b N : ℕ → ℝ) {P : ℕ → ℝ} {σ_sq : ℝ}
    (k r : ℕ) (hP : ∀ l < k, 0 < P l) (hσ : 0 < σ_sq) :
    ConvexOn ℝ (Set.Ioi 0) (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) := by
  rcases le_or_gt k r with hkr | hrk
  · have h_eq : (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) =
        fun _ ↦ asympOutageProb b N P σ_sq k :=
      funext (asympOutageProb_update_power_of_le b N P σ_sq hkr)
    rw [h_eq]; exact convexOn_const _ (convex_Ioi 0)
  · have h_eq : (fun Pr : ℝ ↦ asympOutageProb b N (Function.update P r Pr) σ_sq k) =
        fun Pr : ℝ ↦ (asympOutageProb b N P σ_sq k * P r) • Pr⁻¹ := by
      ext Pr; rw [smul_eq_mul, asympOutageProb_update_power_of_lt b N P σ_sq hrk (hP r hrk).ne' Pr]
    rw [h_eq]; exact convexOn_inv_Ioi.smul
      (mul_nonneg (asympOutageProb_nonneg fun l hl ↦ (div_pos hσ (hP l hl)).le) (hP r hrk).le)
/-- Coordinate feasible set $\{P_r > 0 \mid \bar{p}_{\mathrm{out}, K}(\mathbf{P}_r) \le
\varepsilon\}$ for EE SCA power allocation. -/
def eeCoordFeasibleSet (b N P : ℕ → ℝ) (σ_sq ε : ℝ) (K r : ℕ) : Set ℝ :=
  {Pr ∈ Set.Ioi 0 | asympOutageProb b N (Function.update P r Pr) σ_sq K ≤ ε}
/-- Definitional expansion of `eeCoordFeasibleSet`. -/
theorem eeCoordFeasibleSet_def (b N P : ℕ → ℝ) (σ_sq ε : ℝ) (K r : ℕ) :
    eeCoordFeasibleSet b N P σ_sq ε K r =
      {Pr ∈ Set.Ioi 0 | asympOutageProb b N (Function.update P r Pr) σ_sq K ≤ ε} := by rfl
/-- Convexity of `eeCoordFeasibleSet` when `0 < P l` (`l < K`) and `0 < σ_sq`. -/
theorem convex_eeCoordFeasibleSet (b N : ℕ → ℝ) {P : ℕ → ℝ} {σ_sq : ℝ} (ε : ℝ) (K r : ℕ)
    (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) : Convex ℝ (eeCoordFeasibleSet b N P σ_sq ε K r) :=
  (convexOn_asympOutageProb_update_power b N K r hP hσ).convex_le ε
/-- Non-emptiness of `eeCoordFeasibleSet` for any active round `r < K` and `0 < ε`. -/
theorem eeCoordFeasibleSet_nonempty (b N : ℕ → ℝ) {P : ℕ → ℝ} {σ_sq ε : ℝ} {K r : ℕ}
    (hrK : r < K) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) (hε : 0 < ε) :
    (eeCoordFeasibleSet b N P σ_sq ε K r).Nonempty := by
  let C := asympOutageProb b N P σ_sq K * P r
  have hC : 0 ≤ C := mul_nonneg
    (asympOutageProb_nonneg fun l hl ↦ (div_pos hσ (hP l hl)).le) (hP r hrK).le
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨(C + 1) / ε, div_pos hC1 hε, ?_⟩
  rw [asympOutageProb_update_power_of_lt b N P σ_sq hrK (hP r hrK).ne', inv_div]
  change C * (ε / (C + 1)) ≤ ε
  exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (div_pos hε hC1).le).trans_eq
    (by field_simp [hC1.ne'])
private theorem convexOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ}
    (hD : Convex ℝ D) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hD
  | insert j t hj ih =>
    have h1 := hf j (Finset.mem_insert_self j t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1; ext x; exact Finset.sum_insert hj
private theorem concaveOn_affine {D : Set ℝ} (hD : Convex ℝ D) (c₁ c₀ : ℝ) :
    ConcaveOn ℝ D (fun x : ℝ ↦ c₁ * x + c₀) := by
  refine ⟨hD, fun x _ y _ a b _ _ hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h : a * (c₁ * x + c₀) + b * (c₁ * y + c₀) = c₁ * (a * x + b * y) + (a + b) * c₀ := by ring
  rw [hab, one_mul] at h; linarith
/-- Convexity of asymptotic expected cycle energy $\bar{\mathcal{E}}(\mathbf{P}_r)$ on `(0, ∞)`. -/
theorem convexOn_expectedEnergy_asympOutageProb (b : ℕ → ℝ) {N P : ℕ → ℝ} {σ_sq : ℝ}
    (K r : ℕ) (hN : ∀ l < K, 0 ≤ N l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) :
    ConvexOn ℝ (Set.Ioi 0) (fun Pr : ℝ ↦ expectedEnergy N (Function.update P r Pr)
      (asympOutageProb b N (Function.update P r Pr) σ_sq) K) := by
  have hfun : (fun Pr : ℝ ↦ expectedEnergy N (Function.update P r Pr)
      (asympOutageProb b N (Function.update P r Pr) σ_sq) K) =
      fun Pr : ℝ ↦ ∑ k ∈ Finset.range K, N k * Function.update P r Pr k *
        asympOutageProb b N (Function.update P r Pr) σ_sq k :=
    funext fun _ ↦ expectedEnergy_def _ _ _ K
  rw [hfun]; refine convexOn_finset_sum (Finset.range K) (convex_Ioi 0) fun k hk ↦ ?_
  have hkK : k < K := Finset.mem_range.mp hk
  rcases lt_trichotomy k r with hkr | hkeq | hrk
  · have h_eq : (fun Pr : ℝ ↦ N k * Function.update P r Pr k *
        asympOutageProb b N (Function.update P r Pr) σ_sq k) =
        fun _ ↦ N k * P k * asympOutageProb b N P σ_sq k := by
      ext Pr
      rw [Function.update_of_ne hkr.ne, asympOutageProb_update_power_of_le b N P σ_sq hkr.le]
    rw [h_eq]; exact convexOn_const _ (convex_Ioi 0)
  · subst hkeq
    have h_eq : (fun Pr : ℝ ↦ N k * Function.update P k Pr k *
        asympOutageProb b N (Function.update P k Pr) σ_sq k) =
        fun Pr : ℝ ↦ (N k * asympOutageProb b N P σ_sq k) • Pr := by
      ext Pr
      rw [Function.update_self, asympOutageProb_update_power_of_le b N P σ_sq le_rfl, smul_eq_mul]
      ring
    rw [h_eq]; exact (convexOn_id (convex_Ioi 0)).smul (mul_nonneg (hN k hkK)
      (asympOutageProb_nonneg fun l hl ↦ (div_pos hσ (hP l (hl.trans hkK))).le))
  · have h_eq : (fun Pr : ℝ ↦ N k * Function.update P r Pr k *
        asympOutageProb b N (Function.update P r Pr) σ_sq k) =
        fun Pr : ℝ ↦ (N k * P k) • asympOutageProb b N (Function.update P r Pr) σ_sq k := by
      ext Pr; rw [Function.update_of_ne hrk.ne', smul_eq_mul]
    rw [h_eq]; exact (convexOn_asympOutageProb_update_power b N k r
      (fun l hl ↦ hP l (hl.trans hkK)) hσ).smul (mul_nonneg (hN k hkK) (hP k hkK).le)
/-- First-order Taylor SCA reward surrogate $\breve{\mathcal{R}}(\mathbf{P}_r^{(n+1)})$. -/
def eeScaRewardSurrogate (b N P_cur : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) (Pr : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (min (r + 1) K),
    b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) -
  (∑ k ∈ Finset.range K, b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq K) +
  (∑ k ∈ Finset.Ico (r + 1) K, b k * (asympOutageProb b N P_cur σ_sq k +
    deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) *
      (Pr - P_cur r)))
/-- Definitional expansion of `eeScaRewardSurrogate`. -/
theorem eeScaRewardSurrogate_def (b N P_cur : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) (Pr : ℝ) :
    eeScaRewardSurrogate b N P_cur σ_sq K r Pr =
      (∑ k ∈ Finset.range (min (r + 1) K),
        b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) -
      (∑ k ∈ Finset.range K, b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq K) +
      (∑ k ∈ Finset.Ico (r + 1) K, b k * (asympOutageProb b N P_cur σ_sq k +
        deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) *
          (Pr - P_cur r))) := by rfl
/-- Tightness of `eeScaRewardSurrogate` at the expansion point `Pr = P_cur r`. -/
theorem eeScaRewardSurrogate_self (b N P_cur : ℕ → ℝ) (σ_sq : ℝ) (K r : ℕ) :
    eeScaRewardSurrogate b N P_cur σ_sq K r (P_cur r) =
      expectedReward b (asympOutageProb b N P_cur σ_sq) K := by
  rw [eeScaRewardSurrogate_def, Function.update_eq_self]; simp only [sub_self, mul_zero, add_zero]
  rcases le_or_gt (r + 1) K with hrK | hKr
  · rw [min_eq_left hrK, sub_add_eq_add_sub, Finset.sum_range_add_sum_Ico _ hrK,
      expectedReward_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [min_eq_right hKr.le, Finset.Ico_eq_empty (not_lt.mpr hKr.le), Finset.sum_empty,
      add_zero, expectedReward_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Global minorization property of `eeScaRewardSurrogate` on `(0, ∞)`. -/
theorem eeScaRewardSurrogate_le_expectedReward {b N P_cur : ℕ → ℝ} {σ_sq : ℝ} {K r : ℕ}
    (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P_cur l) (hσ : 0 < σ_sq)
    {Pr : ℝ} (hPr : 0 < Pr) :
    eeScaRewardSurrogate b N P_cur σ_sq K r Pr ≤
      expectedReward b (asympOutageProb b N (Function.update P_cur r Pr) σ_sq) K := by
  rw [eeScaRewardSurrogate_def, expectedReward_def]
  have hrhs : (∑ k ∈ Finset.range K,
      b k * (asympOutageProb b N (Function.update P_cur r Pr) σ_sq k -
        asympOutageProb b N (Function.update P_cur r Pr) σ_sq K)) =
      (∑ k ∈ Finset.range K, b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) -
      (∑ k ∈ Finset.range K, b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq K) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]; rcases le_or_gt (r + 1) K with hrK | hKr
  · rw [min_eq_left hrK, sub_add_eq_add_sub, ← Finset.sum_range_add_sum_Ico
      (fun k ↦ b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) hrK]
    have hsum_le : (∑ k ∈ Finset.Ico (r + 1) K, b k * (asympOutageProb b N P_cur σ_sq k +
          deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) *
            (Pr - P_cur r))) ≤ ∑ k ∈ Finset.Ico (r + 1) K,
          b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k :=
      Finset.sum_le_sum fun k hk ↦ by
        obtain ⟨hr1k, hkK⟩ := Finset.mem_Ico.mp hk; have hrk : r < k := Nat.lt_of_succ_le hr1k
        have hPr0 : 0 < P_cur r := hP r (hrk.trans hkK)
        rw [deriv_asympOutageProb_update_power_of_lt b N σ_sq hrk hPr0,
          asympOutageProb_update_power_of_lt b N P_cur σ_sq hrk hPr0.ne' Pr]
        refine mul_le_mul_of_nonneg_left ?_ (hb k hkK)
        have hp_nn : 0 ≤ asympOutageProb b N P_cur σ_sq k :=
          asympOutageProb_nonneg fun l hl ↦ (div_pos hσ (hP l (hl.trans hkK))).le
        have hdiff : (asympOutageProb b N P_cur σ_sq k * P_cur r) * Pr⁻¹ -
            (asympOutageProb b N P_cur σ_sq k +
              -(asympOutageProb b N P_cur σ_sq k / P_cur r) * (Pr - P_cur r)) =
            asympOutageProb b N P_cur σ_sq k * (Pr - P_cur r) ^ 2 / (Pr * P_cur r) := by
          field_simp [hPr.ne', hPr0.ne']; ring
        linarith [div_nonneg (mul_nonneg hp_nn (sq_nonneg (Pr - P_cur r))) (mul_pos hPr hPr0).le]
    linarith
  · rw [min_eq_right hKr.le, Finset.Ico_eq_empty (not_lt.mpr hKr.le), Finset.sum_empty, add_zero]
/-- Concavity of `eeScaRewardSurrogate` on `(0, ∞)` when `0 ≤ b l`, `0 < P_cur l`, and `0 < σ_sq`.
-/
theorem concaveOn_eeScaRewardSurrogate {b N P_cur : ℕ → ℝ} {σ_sq : ℝ} (K r : ℕ)
    (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P_cur l) (hσ : 0 < σ_sq) :
    ConcaveOn ℝ (Set.Ioi 0) (eeScaRewardSurrogate b N P_cur σ_sq K r) := by
  have h1 : ConcaveOn ℝ (Set.Ioi 0) (fun Pr : ℝ ↦ ∑ k ∈ Finset.range (min (r + 1) K),
      b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) := by
    have h_eq : (fun Pr : ℝ ↦ ∑ k ∈ Finset.range (min (r + 1) K),
        b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) =
        fun _ ↦ ∑ k ∈ Finset.range (min (r + 1) K), b k * asympOutageProb b N P_cur σ_sq k := by
      ext Pr; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr := Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.mem_range.mp hk) (min_le_left _ _))
      rw [asympOutageProb_update_power_of_le b N P_cur σ_sq hkr Pr]
    rw [h_eq]; exact concaveOn_const _ (convex_Ioi 0)
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun Pr : ℝ ↦ ∑ k ∈ Finset.range K,
      b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq K) := by
    have hfactor : (fun Pr : ℝ ↦ ∑ k ∈ Finset.range K,
        b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq K) =
        fun Pr : ℝ ↦ (accumBits b K) • asympOutageProb b N (Function.update P_cur r Pr) σ_sq K := by
      ext Pr; rw [accumBits_def, smul_eq_mul, Finset.sum_mul]
    rw [hfactor]
    exact (convexOn_asympOutageProb_update_power b N K r hP hσ).smul (accumBits_nonneg hb)
  have h3 : ConcaveOn ℝ (Set.Ioi 0) (fun Pr : ℝ ↦ ∑ k ∈ Finset.Ico (r + 1) K,
      b k * (asympOutageProb b N P_cur σ_sq k +
        deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) *
          (Pr - P_cur r))) := by
    let c₁ := ∑ k ∈ Finset.Ico (r + 1) K,
      b k * deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r)
    let c₀ := ∑ k ∈ Finset.Ico (r + 1) K, b k * (asympOutageProb b N P_cur σ_sq k -
      deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) * P_cur r)
    have h_aff : (fun Pr : ℝ ↦ ∑ k ∈ Finset.Ico (r + 1) K, b k * (asympOutageProb b N P_cur σ_sq k +
        deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) *
          (Pr - P_cur r))) = fun Pr : ℝ ↦ c₁ * Pr + c₀ := by
      ext Pr; dsimp only [c₁, c₀]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h_aff]; exact concaveOn_affine (convex_Ioi 0) c₁ c₀
  have hfun : eeScaRewardSurrogate b N P_cur σ_sq K r = fun Pr ↦
      (∑ k ∈ Finset.range (min (r + 1) K),
        b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq k) -
      (∑ k ∈ Finset.range K, b k * asympOutageProb b N (Function.update P_cur r Pr) σ_sq K) +
      (∑ k ∈ Finset.Ico (r + 1) K, b k * (asympOutageProb b N P_cur σ_sq k +
        deriv (fun x ↦ asympOutageProb b N (Function.update P_cur r x) σ_sq k) (P_cur r) *
          (Pr - P_cur r))) := funext (eeScaRewardSurrogate_def b N P_cur σ_sq K r)
  rw [hfun]; exact (h1.sub h2).add h3
/-- SCA inner-loop subproblem objective $\breve{\mathcal{R}}(\mathbf{P}_r^{(n+1)}) - \beta
\bar{\mathcal{E}}(\mathbf{P}_r^{(n+1)})$ for EE maximization. -/
def eeScaSubproblemObj (b N P_cur : ℕ → ℝ) (σ_sq β : ℝ) (K r : ℕ) (Pr : ℝ) : ℝ :=
  eeScaRewardSurrogate b N P_cur σ_sq K r Pr -
    β * expectedEnergy N (Function.update P_cur r Pr)
      (asympOutageProb b N (Function.update P_cur r Pr) σ_sq) K
/-- Definitional expansion of `eeScaSubproblemObj`. -/
theorem eeScaSubproblemObj_def (b N P_cur : ℕ → ℝ) (σ_sq β : ℝ) (K r : ℕ) (Pr : ℝ) :
    eeScaSubproblemObj b N P_cur σ_sq β K r Pr =
      eeScaRewardSurrogate b N P_cur σ_sq K r Pr -
        β * expectedEnergy N (Function.update P_cur r Pr)
          (asympOutageProb b N (Function.update P_cur r Pr) σ_sq) K := by rfl
/-- Tightness of `eeScaSubproblemObj` at `Pr = P_cur r` against `eeDinkelbachObj`. -/
theorem eeScaSubproblemObj_self (b N P_cur : ℕ → ℝ) (σ_sq β : ℝ) (K r : ℕ) :
    eeScaSubproblemObj b N P_cur σ_sq β K r (P_cur r) = eeDinkelbachObj b N P_cur σ_sq β K := by
  rw [eeScaSubproblemObj_def, eeScaRewardSurrogate_self, Function.update_eq_self,
    eeDinkelbachObj_def]
/-- Global minorization property of `eeScaSubproblemObj` on `(0, ∞)`. -/
theorem eeScaSubproblemObj_le_eeDinkelbachObj {b N P_cur : ℕ → ℝ} {σ_sq β : ℝ} {K r : ℕ}
    (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P_cur l) (hσ : 0 < σ_sq)
    {Pr : ℝ} (hPr : 0 < Pr) :
    eeScaSubproblemObj b N P_cur σ_sq β K r Pr ≤
      eeDinkelbachObj b N (Function.update P_cur r Pr) σ_sq β K := by
  rw [eeScaSubproblemObj_def, eeDinkelbachObj_def]
  exact sub_le_sub_right (eeScaRewardSurrogate_le_expectedReward hb hP hσ hPr) _
/-- Concavity of `eeScaSubproblemObj` on `(0, ∞)` when `0 ≤ β`. -/
theorem concaveOn_eeScaSubproblemObj {b N P_cur : ℕ → ℝ} {σ_sq β : ℝ} (K r : ℕ)
    (hb : ∀ l < K, 0 ≤ b l) (hN : ∀ l < K, 0 ≤ N l) (hP : ∀ l < K, 0 < P_cur l)
    (hσ : 0 < σ_sq) (hβ : 0 ≤ β) :
    ConcaveOn ℝ (Set.Ioi 0) (eeScaSubproblemObj b N P_cur σ_sq β K r) := by
  have hfun : eeScaSubproblemObj b N P_cur σ_sq β K r = fun Pr ↦
      eeScaRewardSurrogate b N P_cur σ_sq K r Pr -
        β • expectedEnergy N (Function.update P_cur r Pr)
          (asympOutageProb b N (Function.update P_cur r Pr) σ_sq) K :=
    funext fun _ ↦ by rw [eeScaSubproblemObj_def, smul_eq_mul]
  rw [hfun]; exact (concaveOn_eeScaRewardSurrogate K r hb hP hσ).sub
    ((convexOn_expectedEnergy_asympOutageProb b K r hN hP hσ).smul hβ)

/-! ### Section V: Concrete VL-XP-HARQ Benchmarks and Intended-Domain Joint Non-Vacuity -/

/-- Strict positivity of `outageVol b N K` for any `K` with `0 < N l` and `0 < b l` (`l < K`). -/
theorem outageVol_pos_of_pos {b N : ℕ → ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 < b l) : 0 < outageVol b N K := by
  rcases eq_zero_or_pos K with rfl | hK
  · rw [outageVol_zero]; exact zero_lt_one
  · let S : ℝ := ∑ l ∈ Finset.range K, N l
    have hS : 0 < S := Finset.sum_pos (fun l hl ↦ hN l (Finset.mem_range.mp hl))
      (Finset.nonempty_range_iff.mpr hK.ne')
    have hb0 : 0 < b 0 := hb 0 hK; let δ : ℝ := (2 : ℝ) ^ (b 0 / (2 * S)) - 1
    have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hb0 (by linarith)))
    have hlogδ : Real.logb 2 (1 + δ) = b 0 / (2 * S) := by
      rw [show 1 + δ = (2 : ℝ) ^ (b 0 / (2 * S)) by dsimp [δ]; ring,
        Real.logb_rpow (by norm_num) (by norm_num)]
    let B : Set (Fin K → ℝ) := Set.pi Set.univ (fun _ : Fin K ↦ Set.Ioo 0 δ)
    have hsub : B ⊆ snrOutageSet b N K := fun x hx ↦ by
      rw [mem_snrOutageSet_iff]; refine ⟨fun l ↦ (hx l trivial).1, fun m ↦ ?_⟩
      have hsum_le : (∑ l : Fin K, if (l : ℕ) ≤ (m : ℕ) then N l * Real.logb 2 (1 + x l) else 0) ≤
            S * Real.logb 2 (1 + δ) := by
        refine (Finset.sum_le_sum fun l _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range])
        obtain ⟨hx0, hxδ⟩ := hx l trivial; have hNl : 0 ≤ N l := (hN l l.isLt).le
        split_ifs
        · exact mul_le_mul_of_nonneg_left
            (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) hNl
        · exact mul_nonneg hNl (Real.logb_nonneg (by norm_num) (by linarith))
      have hSb0 : S * Real.logb 2 (1 + δ) = b 0 / 2 := by rw [hlogδ]; field_simp [hS.ne']
      have hb0_le : b 0 ≤ accumBits b ((m : ℕ) + 1) := by
        simpa only [accumBits_one] using accumBits_le_accumBits (Nat.succ_pos (m : ℕ))
          fun l hl ↦ (hb l ((Nat.le_of_lt_succ hl).trans_lt m.isLt)).le
      linarith
    have hB_pos : 0 < volume B := by
      rw [volume_pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Ioo, sub_zero]
      rw [← ENNReal.ofReal_pow hδ.le K]; exact ENNReal.ofReal_pos.mpr (pow_pos hδ K)
    rw [outageVol_def]
    exact ENNReal.toReal_pos (hB_pos.trans_le (measure_mono hsub)).ne'
      (snrOutageSet_volume_lt_top hN fun l hl ↦ (hb l hl).le).ne
/-- Strict positivity of `asympOutageProb b N P σ_sq K` for positive parameters. -/
theorem asympOutageProb_pos_of_pos {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 < b l)
    (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) : 0 < asympOutageProb b N P σ_sq K := by
  rw [asympOutageProb_def]
  exact mul_pos (Finset.prod_pos fun l hl ↦ div_pos hσ (hP l (Finset.mem_range.mp hl)))
    (outageVol_pos_of_pos hN hb)
/-- Two-round (`K = 2`) benchmark blocklengths $\mathbf{N}_2 = (100, 200)$ symbols. -/
def benchmarkSymbols2 : ℕ → ℝ | 0 => 100 | 1 => 200 | _ => 200
/-- Two-round (`K = 2`) benchmark bit allocation $\mathbf{b}_2 = (100, 200)$ bits. -/
def benchmarkBits2 : ℕ → ℝ | 0 => 100 | 1 => 200 | _ => 200
/-- Equal transmit power allocation $P_k = 10$ ($\bar{\gamma} = 10\text{ dB}$ at $\sigma^2 = 1$). -/
def benchmarkPower : ℕ → ℝ := fun _ ↦ 10
/-- Three-round (`K = 3`) benchmark blocklengths $\mathbf{N}_3 = (100, 200, 250)$ symbols. -/
def benchmarkSymbols3 : ℕ → ℝ | 0 => 100 | 1 => 200 | 2 => 250 | _ => 250
/-- Three-round (`K = 3`) benchmark bit allocation $\mathbf{b}_3 = (100, 200, 200)$ bits. -/
def benchmarkBits3 : ℕ → ℝ | 0 => 100 | 1 => 200 | 2 => 200 | _ => 200
/-- Joint intended-domain non-vacuity on the two-round VL-XP-HARQ benchmark ($K = 2$). -/
theorem benchmark_twoRound_joint_nonvacuity :
    (∀ l < 2, 0 < benchmarkSymbols2 l) ∧
    (∀ i < 2, ∀ j < 2, i ≠ j → benchmarkSymbols2 i ≠ benchmarkSymbols2 j) ∧
    (∀ l < 2, 0 < benchmarkBits2 l) ∧ (∀ l < 2, 0 < benchmarkPower l) ∧
    0 < outageVol benchmarkBits2 benchmarkSymbols2 2 ∧
    0 < asympOutageProb benchmarkBits2 benchmarkSymbols2 benchmarkPower 1 2 ∧
    Tendsto (fun σ_sq : ℝ ↦ pOut benchmarkBits2 benchmarkSymbols2 benchmarkPower σ_sq 2 /
        asympOutageProb benchmarkBits2 benchmarkSymbols2 benchmarkPower σ_sq 2) (𝓝[>] 0) (𝓝 1) ∧
    0 < expectedTime benchmarkSymbols2 (pOut benchmarkBits2 benchmarkSymbols2 benchmarkPower 1) 2 ∧
    0 < expectedEnergy benchmarkSymbols2 benchmarkPower
      (pOut benchmarkBits2 benchmarkSymbols2 benchmarkPower 1) 2 ∧
    energyEfficiency benchmarkBits2 benchmarkSymbols2 benchmarkPower
      (pOut benchmarkBits2 benchmarkSymbols2 benchmarkPower 1) 2 < 1 / Real.log 2 ∧
    (∀ r < 2, (eeCoordFeasibleSet benchmarkBits2 benchmarkSymbols2
      benchmarkPower 1 0.01 2 r).Nonempty) ∧
    (∀ ⦃β : ℝ⦄, 0 ≤ β → ∀ r < 2, ConcaveOn ℝ (Set.Ioi 0)
      (eeScaSubproblemObj benchmarkBits2 benchmarkSymbols2 benchmarkPower 1 β 2 r)) := by
  have hN : ∀ l < 2, 0 < benchmarkSymbols2 l := fun l hl ↦ by
    interval_cases l <;> norm_num [benchmarkSymbols2]
  have hdist : ∀ i < 2, ∀ j < 2, i ≠ j → benchmarkSymbols2 i ≠ benchmarkSymbols2 j :=
    fun i hi j hj _ ↦ by
      interval_cases i <;> interval_cases j <;> first | contradiction | norm_num [benchmarkSymbols2]
  have hb : ∀ l < 2, 0 < benchmarkBits2 l := fun l hl ↦ by
    interval_cases l <;> norm_num [benchmarkBits2]
  have hP : ∀ l < 2, 0 < benchmarkPower l := fun _ _ ↦ by norm_num [benchmarkPower]
  have hvol := outageVol_pos_of_pos hN hb
  refine ⟨hN, hdist, hb, hP, hvol, asympOutageProb_pos_of_pos hN hb hP zero_lt_one,
    tendsto_pOut_div_asympOutageProb (by norm_num) hN (fun l hl ↦ (hb l hl).le) hP
      (hb 0 (by norm_num)),
    expectedTime_pos (by norm_num) (by norm_num [benchmarkSymbols2]) (by simp)
      (fun k hk ↦ (hN k hk).le) (fun k _ ↦ pOut_nonneg _ _ _ _ k),
    expectedEnergy_pos (by norm_num) (by norm_num [benchmarkSymbols2])
      (by norm_num [benchmarkPower]) (by simp) (fun k hk ↦ (hN k hk).le)
      (fun k hk ↦ (hP k hk).le) (fun k _ ↦ pOut_nonneg _ _ _ _ k),
    ?_, fun _ hr ↦ eeCoordFeasibleSet_nonempty _ _ hr hP zero_lt_one (by norm_num),
    fun _ hβ r _ ↦ concaveOn_eeScaSubproblemObj 2 r (fun l hl ↦ (hb l hl).le)
      (fun l hl ↦ (hN l hl).le) hP zero_lt_one hβ⟩
  rw [show benchmarkPower = fun _ ↦ (10 : ℝ) from rfl]
  simpa only [one_mul] using energyEfficiency_pOut_const_power_lt_inv_mul_log_two
    (fun l hl ↦ (hN l hl).le) (by norm_num) zero_lt_one
/-- Joint intended-domain non-vacuity on the three-round VL-XP-HARQ benchmark ($K = 3$). -/
theorem benchmark_threeRound_joint_nonvacuity :
    (∀ l < 3, 0 < benchmarkSymbols3 l) ∧
    (∀ i < 3, ∀ j < 3, i ≠ j → benchmarkSymbols3 i ≠ benchmarkSymbols3 j) ∧
    (∀ l < 3, 0 < benchmarkBits3 l) ∧ (∀ l < 3, 0 < benchmarkPower l) ∧
    0 < outageVol benchmarkBits3 benchmarkSymbols3 3 ∧
    0 < asympOutageProb benchmarkBits3 benchmarkSymbols3 benchmarkPower 1 3 ∧
    Tendsto (fun σ_sq : ℝ ↦ pOut benchmarkBits3 benchmarkSymbols3 benchmarkPower σ_sq 3 /
        asympOutageProb benchmarkBits3 benchmarkSymbols3 benchmarkPower σ_sq 3) (𝓝[>] 0) (𝓝 1) ∧
    0 < expectedTime benchmarkSymbols3 (pOut benchmarkBits3 benchmarkSymbols3 benchmarkPower 1) 3 ∧
    0 < expectedEnergy benchmarkSymbols3 benchmarkPower
      (pOut benchmarkBits3 benchmarkSymbols3 benchmarkPower 1) 3 ∧
    energyEfficiency benchmarkBits3 benchmarkSymbols3 benchmarkPower
      (pOut benchmarkBits3 benchmarkSymbols3 benchmarkPower 1) 3 < 1 / Real.log 2 ∧
    (∀ r < 3, (eeCoordFeasibleSet benchmarkBits3 benchmarkSymbols3
      benchmarkPower 1 0.01 3 r).Nonempty) ∧
    (∀ ⦃β : ℝ⦄, 0 ≤ β → ∀ r < 3, ConcaveOn ℝ (Set.Ioi 0)
      (eeScaSubproblemObj benchmarkBits3 benchmarkSymbols3 benchmarkPower 1 β 3 r)) := by
  have hN : ∀ l < 3, 0 < benchmarkSymbols3 l := fun l hl ↦ by
    interval_cases l <;> norm_num [benchmarkSymbols3]
  have hdist : ∀ i < 3, ∀ j < 3, i ≠ j → benchmarkSymbols3 i ≠ benchmarkSymbols3 j :=
    fun i hi j hj _ ↦ by
      interval_cases i <;> interval_cases j <;> first | contradiction | norm_num [benchmarkSymbols3]
  have hb : ∀ l < 3, 0 < benchmarkBits3 l := fun l hl ↦ by
    interval_cases l <;> norm_num [benchmarkBits3]
  have hP : ∀ l < 3, 0 < benchmarkPower l := fun _ _ ↦ by norm_num [benchmarkPower]
  have hvol := outageVol_pos_of_pos hN hb
  refine ⟨hN, hdist, hb, hP, hvol, asympOutageProb_pos_of_pos hN hb hP zero_lt_one,
    tendsto_pOut_div_asympOutageProb (by norm_num) hN (fun l hl ↦ (hb l hl).le) hP
      (hb 0 (by norm_num)),
    expectedTime_pos (by norm_num) (by norm_num [benchmarkSymbols3]) (by simp)
      (fun k hk ↦ (hN k hk).le) (fun k _ ↦ pOut_nonneg _ _ _ _ k),
    expectedEnergy_pos (by norm_num) (by norm_num [benchmarkSymbols3])
      (by norm_num [benchmarkPower]) (by simp) (fun k hk ↦ (hN k hk).le)
      (fun k hk ↦ (hP k hk).le) (fun k _ ↦ pOut_nonneg _ _ _ _ k),
    ?_, fun _ hr ↦ eeCoordFeasibleSet_nonempty _ _ hr hP zero_lt_one (by norm_num),
    fun _ hβ r _ ↦ concaveOn_eeScaSubproblemObj 3 r (fun l hl ↦ (hb l hl).le)
      (fun l hl ↦ (hN l hl).le) hP zero_lt_one hβ⟩
  rw [show benchmarkPower = fun _ ↦ (10 : ℝ) from rfl]
  simpa only [one_mul] using energyEfficiency_pOut_const_power_lt_inv_mul_log_two
    (fun l hl ↦ (hN l hl).le) (by norm_num) zero_lt_one
end Papers.arxiv_2310_10964
