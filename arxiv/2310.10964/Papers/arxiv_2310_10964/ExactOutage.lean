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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2310_10964.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exact Single-Round and Two-Round Outage Probability Analysis for VL-XP-HARQ

This module formalizes the exact closed-form outage probability analysis for $K = 1$ and $K = 2$
HARQ transmission rounds, the two-round conditional SNR threshold and exact integral decomposition,
the generalized upper incomplete Fox's $H_{1,1}^{1,1}$ representation, the exact Mellin–Barnes
infinite residue series expansion, and the two-term residue truncation error bounds for
variable-length cross-packet HARQ (VL-XP-HARQ) from `arXiv:2310.10964v1`.

## Main Declarations

* `roundMutualInfo_lt_iff`, `le_roundMutualInfo_iff`, `roundMutualInfo_le_iff`,
  `roundMutualInfo_roundSNR_lt_iff`, `pOut_one_closed_form`: single-round SNR and channel-gain
  threshold equivalences and exact closed-form outage probability
  $p_{\mathrm{out}, 1} = 1 - \exp(-(2^{b_1/N_1} - 1)\sigma^2/P_1)$.
* `twoRoundGammaTh`, `twoRoundGammaTh_def`, `measurable_twoRoundGammaTh`,
  `continuousOn_twoRoundGammaTh`, `twoRoundOutage_iff_lt_twoRoundGammaTh`,
  `twoRoundGammaTh_eq_left`, `twoRoundGammaTh_eq_right`, `twoRoundGammaTh_nonneg`,
  `twoRoundGammaTh_neg_of_gt`: conditional SNR threshold $\gamma_{\mathrm{th}}(\gamma_2)$,
  piecewise regime formulas, and sign properties.
* `twoRoundOutagePhi`, `twoRoundOutagePhi_def`, `twoRoundOutagePhi_nonneg`,
  `pOut_two_eq_integral_expMeasure`, `pOut_two_eq_decomp`: conditional expectation representation
  of $p_{\mathrm{out}, 2}$ against `expMeasure (σ_sq / P 1)` and exact decomposition into
  single-round exponential terms and the auxiliary integral $\varphi(b_1, b_2, N_1, N_2)$.
* `upperIncompleteFoxH11`, `upperIncompleteFoxH11_def`, `upperIncompleteFoxH11_eq_integral`,
  `upperIncompleteFoxH11_zero_left`, `upperIncompleteFoxH11_nonneg`,
  `integrableOn_upperIncompleteFoxH11`, `upperIncompleteFoxH11_sub_eq_setIntegral_Ioc`,
  `twoRoundOutagePhi_eq_upperIncompleteFoxH11`, `pOut_two_closed_form_foxH`: generalized upper
  incomplete Fox's $H_{1,1}^{1,1}$ specialization and closed-form two-round outage probability.
* `hasSum_upperIncompleteFoxH11_residues`, `upperIncompleteFoxH11_eq_tsum_residues`,
  `hasSum_twoRoundOutagePhi_residues`, `twoRoundOutagePhi_eq_tsum_residues`,
  `upperIncompleteFoxH11_series_approx_nonneg`, `upperIncompleteFoxH11_series_approx_le`: exact
  convergent Mellin–Barnes infinite residue series over $s = -n$ ($n \in \mathbb{N}$) and two-term
  ($s = 0, -1$) truncation sandwich bounds.

## Source Correspondence

* Section III-B (`\label{sec:max_se}`): Theorem 1 (`\label{THEOREM ACCK2}`, Eqs.
  `\eqref{eqn:out_k_1_exa}`, `\eqref{outage_k2}`).
* Appendix B (`\label{acc_k2}`): `\subsubsection{Outage Probability for $K=1$}` and
  `\subsubsection{Outage Probability for $K=2$}` (Eqs. `\eqref{eqn_ext_2}`,
  `\eqref{eqn:outage_k2}`, `\eqref{eqn:outage_phi}`).
* Appendix C (`\label{asy}`): Subsection C-A (Eqs. `\eqref{eqn:phi_res}`,
  `\eqref{eqn:varphi_asy_res}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2310_10964

@[local fun_prop]
private theorem measurable_logb (b : ℝ) : Measurable (Real.logb b) := by
  change Measurable fun x ↦ Real.log x / Real.log b; fun_prop

/-! ### Single-Round Exact Outage Probability ($K = 1$) -/

/-- Strict threshold equivalence `roundMutualInfo N_k γ_k < b_k ↔ γ_k < 2 ^ (b_k / N_k) - 1`. -/
theorem roundMutualInfo_lt_iff {N_k γ_k b_k : ℝ} (hN : 0 < N_k) (hγ : -1 < γ_k) :
    roundMutualInfo N_k γ_k < b_k ↔ γ_k < (2 : ℝ) ^ (b_k / N_k) - 1 := by
  have h1γ : 0 < 1 + γ_k := by linarith
  rw [roundMutualInfo_def, ← lt_div_iff₀' hN, lt_sub_iff_add_lt']; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) h1γ]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  · rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := b_k / N_k)]
    exact Real.logb_lt_logb (by norm_num) h1γ h

/-- Lower threshold equivalence `b_k ≤ roundMutualInfo N_k γ_k ↔ 2 ^ (b_k / N_k) - 1 ≤ γ_k`. -/
theorem le_roundMutualInfo_iff {N_k γ_k b_k : ℝ} (hN : 0 < N_k) (hγ : -1 < γ_k) :
    b_k ≤ roundMutualInfo N_k γ_k ↔ (2 : ℝ) ^ (b_k / N_k) - 1 ≤ γ_k := by
  rw [← not_lt, roundMutualInfo_lt_iff hN hγ, not_lt]

/-- Non-strict threshold equivalence `roundMutualInfo N_k γ_k ≤ b_k ↔ γ_k ≤ 2 ^ (b_k / N_k) - 1`. -/
theorem roundMutualInfo_le_iff {N_k γ_k b_k : ℝ} (hN : 0 < N_k) (hγ : -1 < γ_k) :
    roundMutualInfo N_k γ_k ≤ b_k ↔ γ_k ≤ (2 : ℝ) ^ (b_k / N_k) - 1 := by
  have h1γ : 0 < 1 + γ_k := by linarith
  rw [roundMutualInfo_def, ← le_div_iff₀' hN, le_sub_iff_add_le']; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) h1γ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  · rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := b_k / N_k)]
    exact (lt_or_eq_of_le h).elim (fun hlt ↦ (Real.logb_lt_logb (by norm_num) h1γ hlt).le)
      (fun heq ↦ by rw [heq])

/-- Channel-gain outage threshold equivalence for `0 < N_k, P_k, σ_sq` and `0 ≤ g_k`. -/
theorem roundMutualInfo_roundSNR_lt_iff {N_k P_k σ_sq g_k b_k : ℝ}
    (hN : 0 < N_k) (hP : 0 < P_k) (hσ : 0 < σ_sq) (hg : 0 ≤ g_k) :
    roundMutualInfo N_k (roundSNR P_k σ_sq g_k) < b_k ↔
      g_k < (σ_sq / P_k) * ((2 : ℝ) ^ (b_k / N_k) - 1) := by
  have hγ : -1 < roundSNR P_k σ_sq g_k := by linarith [roundSNR_nonneg hP.le hσ.le hg]
  rw [roundMutualInfo_lt_iff hN hγ, roundSNR_def, div_lt_iff₀ hσ, ← lt_div_iff₀ hP]; ring_nf

private theorem measureReal_Ico_zero_expMeasure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).real (Ico 0 t) = 1 - Real.exp (-(r * t)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  have hae2 : ∀ᵐ x ∂expMeasure r, x ≠ t := by
    rw [ae_iff, show {x : ℝ | ¬x ≠ t} = {t} by ext x; simp]; exact measure_singleton t
  have hae : (Ico 0 t : Set ℝ) =ᵐ[expMeasure r] Iic t := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r, hae2] with x hx0 hxt
    exact ⟨fun (h : x ∈ Ico 0 t) ↦ h.2.le, fun (h : x ∈ Iic t) ↦ ⟨hx0.le, lt_of_le_of_ne h hxt⟩⟩
  rw [measureReal_def, measure_congr hae, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq hr t, ite_eq_left ht]

private theorem measureReal_Icc_zero_expMeasure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).real (Icc 0 t) = 1 - Real.exp (-(r * t)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hae : (Icc 0 t : Set ℝ) =ᵐ[expMeasure r] Iic t := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx0
    exact ⟨fun (h : x ∈ Icc 0 t) ↦ h.2, fun (h : x ∈ Iic t) ↦ ⟨hx0.le, h⟩⟩
  rw [measureReal_def, measure_congr hae, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq hr t, ite_eq_left ht]

private theorem measureReal_Ioc_expMeasure {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    (expMeasure r).real (Ioc a b) = Real.exp (-(r * a)) - Real.exp (-(r * b)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hsum := measureReal_union (Ioc_disjoint_Ioi_same (a := a) (b := b))
    measurableSet_Ioi (μ := expMeasure r)
  rw [Ioc_union_Ioi_eq_Ioi hab, TauCeti.Probability.measureReal_Ioi_expMeasure hr a,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr b,
    ite_eq_left ha, ite_eq_left (ha.trans hab)] at hsum; linarith

/-- Exact closed-form single-round (`k = 1`) outage probability:
`pOut b N P σ_sq 1 = 1 - exp (- ((2 ^ (b 0 / N 0) - 1) * σ_sq / P 0))`. -/
theorem pOut_one_closed_form {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hP0 : 0 < P 0) (hσ : 0 < σ_sq) (hb0 : 0 ≤ b 0) :
    pOut b N P σ_sq 1 = 1 - Real.exp (- ((2 : ℝ) ^ (b 0 / N 0) - 1) * σ_sq / P 0) := by
  rw [pOut_one_eq]
  let t : ℝ := (σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg hσ.le hP0.le)
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hb0 hN0.le)))
  have hset :
      {x : ℝ | 0 ≤ x ∧ roundMutualInfo (N 0) (roundSNR (P 0) σ_sq x) < b 0} = Ico 0 t := by
    ext x; simp only [mem_ofPred_eq, mem_Ico]
    exact and_congr_right fun hx ↦ roundMutualInfo_roundSNR_lt_iff hN0 hP0 hσ hx
  rw [hset, measureReal_Ico_zero_expMeasure zero_lt_one ht]; congr 2; dsimp [t]; ring

/-! ### Two-Round Conditional SNR Threshold and Exact Outage Decomposition ($K = 2$) -/

/-- Conditional first-round SNR threshold $\gamma_{\mathrm{th}}(\gamma_2)$ given $\gamma_2$. -/
def twoRoundGammaTh (b₁ b₂ N₁ N₂ γ₂ : ℝ) : ℝ :=
  min ((2 : ℝ) ^ (b₁ / N₁) - 1) ((2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁) - 1)

/-- Unfolding lemma for `twoRoundGammaTh`. -/
theorem twoRoundGammaTh_def (b₁ b₂ N₁ N₂ γ₂ : ℝ) :
    twoRoundGammaTh b₁ b₂ N₁ N₂ γ₂ =
      min ((2 : ℝ) ^ (b₁ / N₁) - 1)
        ((2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁) - 1) := by rfl

/-- Measurability of the conditional SNR threshold `twoRoundGammaTh b₁ b₂ N₁ N₂`. -/
@[fun_prop]
theorem measurable_twoRoundGammaTh (b₁ b₂ N₁ N₂ : ℝ) :
    Measurable (twoRoundGammaTh b₁ b₂ N₁ N₂) := by unfold twoRoundGammaTh; fun_prop

/-- Continuity of `twoRoundGammaTh b₁ b₂ N₁ N₂` on `(-1, ∞)`. -/
theorem continuousOn_twoRoundGammaTh (b₁ b₂ N₁ N₂ : ℝ) :
    ContinuousOn (twoRoundGammaTh b₁ b₂ N₁ N₂) (Ioi (-1)) := by
  unfold twoRoundGammaTh; simp_rw [← Real.log_div_log]
  refine ContinuousOn.inf continuousOn_const (ContinuousOn.sub ?_ continuousOn_const)
  refine ContinuousOn.rpow continuousOn_const ?_ (fun _ _ ↦ Or.inl (by norm_num))
  refine ContinuousOn.div_const (ContinuousOn.sub continuousOn_const ?_) N₁
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.div_const ?_ _)
  exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x (hx : -1 < x) ↦ by linarith

/-- Two-round SNR outage condition in terms of `twoRoundGammaTh` for `0 < N₁` and `-1 < γ₁`. -/
theorem twoRoundOutage_iff_lt_twoRoundGammaTh {b₁ b₂ N₁ N₂ γ₁ γ₂ : ℝ}
    (hN₁ : 0 < N₁) (hγ₁ : -1 < γ₁) :
    (roundMutualInfo N₁ γ₁ < b₁ ∧ roundMutualInfo N₁ γ₁ + roundMutualInfo N₂ γ₂ < b₁ + b₂) ↔
      γ₁ < twoRoundGammaTh b₁ b₂ N₁ N₂ γ₂ := by
  rw [twoRoundGammaTh_def, lt_min_iff, roundMutualInfo_lt_iff hN₁ hγ₁]; refine and_congr_right' ?_
  rw [← lt_sub_iff_add_lt, roundMutualInfo_lt_iff hN₁ hγ₁, roundMutualInfo_def]

/-- On `(-1, 2 ^ (b₂ / N₂) - 1]`, `twoRoundGammaTh` equals `2 ^ (b₁ / N₁) - 1` for `0 < N₁, N₂`. -/
theorem twoRoundGammaTh_eq_left {b₁ b₂ N₁ N₂ γ₂ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hγ₂ : -1 < γ₂) (hle : γ₂ ≤ (2 : ℝ) ^ (b₂ / N₂) - 1) :
    twoRoundGammaTh b₁ b₂ N₁ N₂ γ₂ = (2 : ℝ) ^ (b₁ / N₁) - 1 := by
  rw [twoRoundGammaTh_def, min_eq_left_iff]
  have hlog : N₂ * Real.logb 2 (1 + γ₂) ≤ b₂ := by
    rw [← roundMutualInfo_def]; exact (roundMutualInfo_le_iff hN₂ hγ₂).mpr hle
  linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (div_le_div_of_nonneg_right (by linarith : b₁ ≤ b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) hN₁.le)]

/-- For `2 ^ (b₂ / N₂) - 1 ≤ γ₂`, `twoRoundGammaTh` equals its second branch when `0 < N₁, N₂`. -/
theorem twoRoundGammaTh_eq_right {b₁ b₂ N₁ N₂ γ₂ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hle : (2 : ℝ) ^ (b₂ / N₂) - 1 ≤ γ₂) :
    twoRoundGammaTh b₁ b₂ N₁ N₂ γ₂ =
      (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁) - 1 := by
  have hγ₂ : -1 < γ₂ := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (b₂ / N₂)]
  rw [twoRoundGammaTh_def, min_eq_right_iff]
  have hlog : b₂ ≤ N₂ * Real.logb 2 (1 + γ₂) := by
    rw [← roundMutualInfo_def]; exact (le_roundMutualInfo_iff hN₂ hγ₂).mpr hle
  linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (div_le_div_of_nonneg_right (by linarith : b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂) ≤ b₁) hN₁.le)]

/-- Non-negativity of `twoRoundGammaTh` on `(-1, 2 ^ ((b₁ + b₂) / N₂) - 1]` for `0 ≤ b₁`. -/
theorem twoRoundGammaTh_nonneg {b₁ b₂ N₁ N₂ γ₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hγ₂ : -1 < γ₂)
    (hle : γ₂ ≤ (2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1) :
    0 ≤ twoRoundGammaTh b₁ b₂ N₁ N₂ γ₂ := by
  rw [twoRoundGammaTh_def, le_min_iff]
  have hlog : N₂ * Real.logb 2 (1 + γ₂) ≤ b₁ + b₂ := by
    rw [← roundMutualInfo_def]; exact (roundMutualInfo_le_iff hN₂ hγ₂).mpr hle
  exact ⟨sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hb₁ hN₁.le)),
    sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) hN₁.le))⟩

/-- Strict negativity of `twoRoundGammaTh` for `2 ^ ((b₁ + b₂) / N₂) - 1 < γ₂` and `0 < N₁, N₂`. -/
theorem twoRoundGammaTh_neg_of_gt {b₁ b₂ N₁ N₂ γ₂ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hgt : (2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1 < γ₂) :
    twoRoundGammaTh b₁ b₂ N₁ N₂ γ₂ < 0 := by
  have hγ₂ : -1 < γ₂ := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((b₁ + b₂) / N₂)]
  rw [twoRoundGammaTh_def, min_lt_iff]; right
  have hlog : b₁ + b₂ < N₂ * Real.logb 2 (1 + γ₂) := by
    rw [← roundMutualInfo_def, ← not_le]; intro hle
    linarith [(roundMutualInfo_le_iff hN₂ hγ₂).mp hle]
  exact sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by linarith) hN₁))

/-- Auxiliary integral $\varphi(b_1, b_2, N_1, N_2)$ in the two-round exact outage decomposition. -/
def twoRoundOutagePhi (b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ) : ℝ :=
  (σ_sq / P₂) * Real.exp (σ_sq / P₁) *
    ∫ γ₂ in Ioc ((2 : ℝ) ^ (b₂ / N₂) - 1) ((2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1),
      Real.exp (- (σ_sq / P₁) * (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁)) *
        Real.exp (- (σ_sq / P₂) * γ₂)

/-- Unfolding lemma for `twoRoundOutagePhi`. -/
theorem twoRoundOutagePhi_def (b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ) :
    twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq =
      (σ_sq / P₂) * Real.exp (σ_sq / P₁) *
        ∫ γ₂ in Ioc ((2 : ℝ) ^ (b₂ / N₂) - 1) ((2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1),
          Real.exp (- (σ_sq / P₁) * (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁)) *
            Real.exp (- (σ_sq / P₂) * γ₂) := by rfl

/-- Non-negativity of `twoRoundOutagePhi` for non-negative noise variance and second-round power. -/
theorem twoRoundOutagePhi_nonneg {b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ} (hP₂ : 0 ≤ P₂) (hσ : 0 ≤ σ_sq) :
    0 ≤ twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq := by
  rw [twoRoundOutagePhi_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hσ hP₂) (Real.exp_nonneg _))
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg (Real.exp_nonneg _)
      (Real.exp_nonneg _))

/-- Exact two-round conditional expectation representation of `pOut b N P σ_sq 2` against the
second-round SNR law `expMeasure (σ_sq / P 1)`. -/
theorem pOut_two_eq_integral_expMeasure {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hP0 : 0 < P 0) (hP1 : 0 < P 1) (hσ : 0 < σ_sq)
    (hb0 : 0 ≤ b 0) :
    pOut b N P σ_sq 2 =
      ∫ γ₂, (Icc 0 ((2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1)).indicator
        (fun y ↦ 1 - Real.exp (- ((σ_sq / P 0) * twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) y))) γ₂
        ∂(expMeasure (σ_sq / P 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let A₁₂ : ℝ := (2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1
  let F : ℝ → ℝ := (Icc 0 A₁₂).indicator
    (fun y ↦ 1 - Real.exp (- ((σ_sq / P 0) * twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) y)))
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      roundMutualInfo (N 0) (roundSNR (P 0) σ_sq p.1) < b 0 ∧
      roundMutualInfo (N 0) (roundSNR (P 0) σ_sq p.1) +
        roundMutualInfo (N 1) (roundSNR (P 1) σ_sq p.2) < b 0 + b 1}
  have hmeasS : MeasurableSet S := by
    dsimp only [S]
    refine (measurableSet_le (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))
      measurable_fst).inter
      ((measurableSet_le (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))
        measurable_snd).inter
        (MeasurableSet.inter
          (measurableSet_lt ?_ (measurable_const : Measurable fun _ : ℝ × ℝ ↦ b 0))
          (measurableSet_lt ?_ (measurable_const : Measurable fun _ : ℝ × ℝ ↦ b 0 + b 1)))) <;>
      fun_prop
  have hF_meas : Measurable F := Measurable.indicator (by fun_prop) measurableSet_Icc
  have hF_nonneg : ∀ y : ℝ, 0 ≤ F y := fun y ↦ by
    dsimp only [F]; by_cases hy : y ∈ Icc 0 A₁₂
    · rw [indicator_of_mem hy]
      have hprod : 0 ≤ (σ_sq / P 0) * twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) y :=
        mul_nonneg (div_nonneg hσ.le hP0.le)
          (twoRoundGammaTh_nonneg hb0 hN0 hN1 (by linarith [hy.1]) hy.2)
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hprod)]
    · rw [indicator_of_notMem hy]
  have hF_le_one : ∀ y : ℝ, F y ≤ 1 := fun y ↦ by
    dsimp only [F]; by_cases hy : y ∈ Icc 0 A₁₂
    · rw [indicator_of_mem hy]
      linarith [Real.exp_pos (- ((σ_sq / P 0) * twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) y))]
    · rw [indicator_of_notMem hy]; exact zero_le_one
  have hslice : ∀ g₂ : ℝ,
      (expMeasure 1) ((fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹' S) =
        ENNReal.ofReal (F (roundSNR (P 1) σ_sq g₂)) := fun g₂ ↦ by
    let γ₂ := roundSNR (P 1) σ_sq g₂
    have hg₂_iff : 0 ≤ g₂ ↔ 0 ≤ γ₂ := (roundSNR_nonneg_iff hP1 hσ).symm
    by_cases hγ : γ₂ ∈ Icc 0 A₁₂
    · have hg₂ : 0 ≤ g₂ := hg₂_iff.mpr hγ.1
      let T : ℝ := (σ_sq / P 0) * twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) γ₂
      have hT : 0 ≤ T := mul_nonneg (div_nonneg hσ.le hP0.le)
        (twoRoundGammaTh_nonneg hb0 hN0 hN1 (by linarith [hγ.1]) hγ.2)
      have hpre : (fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹' S = Ico 0 T := by
        ext g₁; simp only [S, mem_preimage, mem_ofPred_eq, mem_Ico]
        refine and_congr_right fun hg₁ ↦ ?_
        rw [and_iff_right hg₂]
        have hγ₁ : -1 < roundSNR (P 0) σ_sq g₁ := by linarith [roundSNR_nonneg hP0.le hσ.le hg₁]
        rw [twoRoundOutage_iff_lt_twoRoundGammaTh hN0 hγ₁]
        dsimp only [T, γ₂]; rw [roundSNR_def, div_lt_iff₀ hσ, ← lt_div_iff₀ hP0]; ring_nf
      rw [hpre]
      have hreal := measureReal_Ico_zero_expMeasure zero_lt_one hT
      rw [measureReal_def, one_mul] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Ico 0 T)), hreal]
      dsimp only [F, γ₂, T]; rw [indicator_of_mem hγ]
    · have hpre : (fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹' S = ∅ := by
        ext g₁
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hg₁ hg₂
        have hγ_gt : A₁₂ < γ₂ := not_le.mp fun hle ↦ hγ ⟨hg₂_iff.mp hg₂, hle⟩
        have hth_neg := twoRoundGammaTh_neg_of_gt (b₁ := b 0) hN0 hN1 hγ_gt
        have hγ₁_nn : 0 ≤ roundSNR (P 0) σ_sq g₁ := roundSNR_nonneg hP0.le hσ.le hg₁
        have hiff := twoRoundOutage_iff_lt_twoRoundGammaTh (b₁ := b 0) (b₂ := b 1)
          (N₂ := N 1) (γ₂ := γ₂) hN0 (by linarith)
        intro h1 h2; linarith [hiff.mp ⟨h1, h2⟩]
      rw [hpre, measure_empty]; dsimp only [F, γ₂]; rw [indicator_of_notMem hγ, ENNReal.ofReal_zero]
  have hmeas_snr : Measurable (roundSNR (P 1) σ_sq) := measurable_roundSNR (P 1) σ_sq
  have hint_g : Integrable (fun g₂ : ℝ ↦ F (roundSNR (P 1) σ_sq g₂)) (expMeasure 1) :=
    Integrable.of_bound (hF_meas.comp hmeas_snr).aestronglyMeasurable 1
      (ae_of_all _ fun g₂ ↦ by rw [Real.norm_of_nonneg (hF_nonneg _)]; exact hF_le_one _)
  rw [pOut_two_eq, measureReal_def, Measure.prod_apply_symm hmeasS]
  simp_rw [hslice]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ ↦ hF_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hF_nonneg _),
    ← expMeasure_map_roundSNR hP1 hσ,
    integral_map hmeas_snr.aemeasurable hF_meas.aestronglyMeasurable]

/-- Exact two-round outage decomposition into single-round exponential terms and the auxiliary
integral `twoRoundOutagePhi`. -/
theorem pOut_two_eq_decomp {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hP0 : 0 < P 0) (hP1 : 0 < P 1) (hσ : 0 < σ_sq)
    (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1) :
    pOut b N P σ_sq 2 =
      Real.exp (- ((2 : ℝ) ^ (b 1 / N 1) - 1) * σ_sq / P 1) -
        Real.exp (- ((2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1) * σ_sq / P 1) +
        (1 - Real.exp (- ((2 : ℝ) ^ (b 0 / N 0) - 1) * σ_sq / P 0)) *
          (1 - Real.exp (- ((2 : ℝ) ^ (b 1 / N 1) - 1) * σ_sq / P 1)) -
        twoRoundOutagePhi (b 0) (b 1) (N 0) (N 1) (P 0) (P 1) σ_sq := by
  let r₂ : ℝ := σ_sq / P 1
  have hr₂ : 0 < r₂ := div_pos hσ hP1
  have _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  let A₁ : ℝ := (2 : ℝ) ^ (b 0 / N 0) - 1
  let A₂ : ℝ := (2 : ℝ) ^ (b 1 / N 1) - 1
  let A₁₂ : ℝ := (2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1
  have hA₂ : 0 ≤ A₂ := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hb1 hN1.le))
  have hA₂_le : A₂ ≤ A₁₂ := by
    dsimp [A₂, A₁₂]
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (div_le_div_of_nonneg_right (by linarith : b 1 ≤ b 0 + b 1) hN1.le)]
  let g : ℝ → ℝ := fun y ↦
    1 - Real.exp (- ((σ_sq / P 0) * twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) y))
  let h : ℝ → ℝ := fun y ↦ Real.exp (σ_sq / P 0) *
    Real.exp (- (σ_sq / P 0) * (2 : ℝ) ^ ((b 0 + b 1 - N 1 * Real.logb 2 (1 + y)) / N 0))
  have hsplit : ∀ y : ℝ,
      (Icc 0 A₁₂).indicator g y =
        (Icc 0 A₂).indicator (fun _ ↦ 1 - Real.exp (- ((σ_sq / P 0) * A₁))) y +
          (Ioc A₂ A₁₂).indicator (fun _ ↦ (1 : ℝ)) y - (Ioc A₂ A₁₂).indicator h y := fun y ↦ by
    by_cases hy1 : y ∈ Icc 0 A₂
    · have hy12 : y ∈ Icc 0 A₁₂ := ⟨hy1.1, hy1.2.trans hA₂_le⟩
      have hy2 : y ∉ Ioc A₂ A₁₂ := fun hmem ↦ not_lt_of_ge hy1.2 hmem.1
      rw [indicator_of_mem hy12, indicator_of_mem hy1, indicator_of_notMem hy2,
        indicator_of_notMem hy2, add_zero, sub_zero]
      dsimp [g, A₁]; rw [twoRoundGammaTh_eq_left hN0 hN1 (by linarith [hy1.1]) hy1.2]
    · by_cases hy2 : y ∈ Ioc A₂ A₁₂
      · have hy12 : y ∈ Icc 0 A₁₂ := ⟨hA₂.trans hy2.1.le, hy2.2⟩
        rw [indicator_of_mem hy12, indicator_of_notMem hy1, indicator_of_mem hy2,
          indicator_of_mem hy2, zero_add]
        dsimp [g, h]; rw [twoRoundGammaTh_eq_right hN0 hN1 hy2.1.le, ← Real.exp_add]; congr 2; ring
      · have hy12 : y ∉ Icc 0 A₁₂ := fun hmem ↦
          (le_or_gt y A₂).elim (fun hle ↦ hy1 ⟨hmem.1, hle⟩) (fun hgt ↦ hy2 ⟨hgt, hmem.2⟩)
        rw [indicator_of_notMem hy12, indicator_of_notMem hy1, indicator_of_notMem hy2,
          indicator_of_notMem hy2]; ring
  have hint1 : Integrable ((Icc 0 A₂).indicator
      (fun _ : ℝ ↦ 1 - Real.exp (- ((σ_sq / P 0) * A₁)))) (expMeasure r₂) :=
    (integrable_const _).indicator measurableSet_Icc
  have hint2 : Integrable ((Ioc A₂ A₁₂).indicator (fun _ : ℝ ↦ (1 : ℝ))) (expMeasure r₂) :=
    (integrable_const _).indicator measurableSet_Ioc
  have hh_meas : Measurable h := by dsimp [h]; fun_prop
  have hh_nonneg : ∀ y : ℝ, 0 ≤ h y := fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hint3 : Integrable ((Ioc A₂ A₁₂).indicator h) (expMeasure r₂) := by
    refine Integrable.of_bound (hh_meas.indicator measurableSet_Ioc).aestronglyMeasurable
      (Real.exp (σ_sq / P 0)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun z _ ↦ hh_nonneg z) y)]
    by_cases hy : y ∈ Ioc A₂ A₁₂
    · rw [indicator_of_mem hy]; dsimp [h]
      refine mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      nlinarith [div_nonneg hσ.le hP0.le,
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          ((b 0 + b 1 - N 1 * Real.logb 2 (1 + y)) / N 0)]
    · rw [indicator_of_notMem hy]; exact Real.exp_nonneg _
  rw [pOut_two_eq_integral_expMeasure hN0 hN1 hP0 hP1 hσ hb0]
  change (∫ γ₂, (Icc 0 A₁₂).indicator g γ₂ ∂expMeasure r₂) = _
  simp_rw [hsplit]
  have hsub_int := integral_sub (hint1.add hint2) hint3
  simp only [Pi.add_apply] at hsub_int
  rw [hsub_int, integral_add hint1 hint2]
  have hI1 : ∫ y, (Icc 0 A₂).indicator (fun _ ↦ 1 - Real.exp (- ((σ_sq / P 0) * A₁))) y
      ∂(expMeasure r₂) =
      (1 - Real.exp (- ((2 : ℝ) ^ (b 0 / N 0) - 1) * σ_sq / P 0)) *
        (1 - Real.exp (- ((2 : ℝ) ^ (b 1 / N 1) - 1) * σ_sq / P 1)) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      measureReal_Icc_zero_expMeasure hr₂ hA₂]; dsimp [A₁, A₂, r₂]; ring_nf
  have hI2 : ∫ y, (Ioc A₂ A₁₂).indicator (fun _ ↦ (1 : ℝ)) y ∂(expMeasure r₂) =
      Real.exp (- ((2 : ℝ) ^ (b 1 / N 1) - 1) * σ_sq / P 1) -
        Real.exp (- ((2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1) * σ_sq / P 1) := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_Ioc_expMeasure hr₂ hA₂ hA₂_le]; dsimp [A₂, A₁₂, r₂]; ring_nf
  have hI3 : ∫ y, (Ioc A₂ A₁₂).indicator h y ∂(expMeasure r₂) =
      twoRoundOutagePhi (b 0) (b 1) (N 0) (N 1) (P 0) (P 1) σ_sq := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr₂]
    have hsub : Ioc A₂ A₁₂ ⊆ Ioi (0 : ℝ) := fun y hy ↦ hA₂.trans_lt hy.1
    have hind : ∀ y : ℝ,
        (r₂ * Real.exp (-(r₂ * y))) • (Ioc A₂ A₁₂).indicator h y =
          (Ioc A₂ A₁₂).indicator (fun y ↦ r₂ * Real.exp (-(r₂ * y)) * h y) y := fun y ↦ by
      rw [smul_eq_mul]
      exact (indicator_mul_right (Ioc A₂ A₁₂) (fun y ↦ r₂ * Real.exp (-(r₂ * y))) h).symm
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
      twoRoundOutagePhi_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by dsimp [h, r₂]; ring_nf
  rw [hI1, hI2, hI3]; ring

/-! ### Generalized Upper Incomplete Fox's $H_{1,1}^{1,1}$ Function and Mellin–Barnes Series -/

/-- The generalized upper incomplete Fox's $H$ function specialization
$$H_{1,1}^{1,1}\left(z \;\middle|\; \begin{matrix} (0, -\alpha, B) \\ (0, 1, 0) \end{matrix}\right)
  = \int_{\max(B, 0)}^\infty \exp(-z t^{-\alpha}) \exp(-t) \, dt.$$ -/
def upperIncompleteFoxH11 (z α B : ℝ) : ℝ :=
  ∫ t in Ioi (max B 0), Real.exp (- z * t ^ (-α)) * Real.exp (-t)

/-- Unfolding lemma for `upperIncompleteFoxH11`. -/
theorem upperIncompleteFoxH11_def (z α B : ℝ) :
    upperIncompleteFoxH11 z α B =
      ∫ t in Ioi (max B 0), Real.exp (- z * t ^ (-α)) * Real.exp (-t) := by rfl

/-- For `0 ≤ B`, `upperIncompleteFoxH11 z α B` is the tail integral over `(B, ∞)`. -/
theorem upperIncompleteFoxH11_eq_integral {z α B : ℝ} (hB : 0 ≤ B) :
    upperIncompleteFoxH11 z α B = ∫ t in Ioi B, Real.exp (- z * t ^ (-α)) * Real.exp (-t) := by
  rw [upperIncompleteFoxH11_def, max_eq_left hB]

/-- At `z = 0` and `0 ≤ B`, `upperIncompleteFoxH11 0 α B` reduces to `exp (-B)`. -/
@[simp]
theorem upperIncompleteFoxH11_zero_left (α : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    upperIncompleteFoxH11 0 α B = Real.exp (-B) := by
  have h1 := Real.upperIncompleteGamma_one_left hB
  rw [Real.upperIncompleteGamma_def] at h1
  rw [upperIncompleteFoxH11_def, ← h1]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp

/-- Non-negativity of `upperIncompleteFoxH11 z α B` for all real arguments. -/
theorem upperIncompleteFoxH11_nonneg (z α B : ℝ) : 0 ≤ upperIncompleteFoxH11 z α B := by
  rw [upperIncompleteFoxH11_def]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- Integrability of `t ↦ exp (-z * t ^ (-α)) * exp (-t)` on `(B, ∞)` for `0 ≤ z` and `0 ≤ B`. -/
theorem integrableOn_upperIncompleteFoxH11 {z α B : ℝ} (hz : 0 ≤ z) (hB : 0 ≤ B) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (- z * t ^ (-α)) * Real.exp (-t)) (Ioi B) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi B) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos zero_lt_one hB).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hmeas : Measurable (fun t : ℝ ↦ Real.exp (- z * t ^ (-α)) * Real.exp (-t)) := by fun_prop
  refine hexp.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : B < t)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  refine mul_le_of_le_one_left (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  nlinarith [Real.rpow_nonneg (hB.trans ht.le) (-α)]

/-- Interval-difference identity expressing `upperIncompleteFoxH11 z α B₁ -
upperIncompleteFoxH11 z α B₂` as the integral over `(B₁, B₂]` for `0 ≤ z` and `0 ≤ B₁ ≤ B₂`. -/
theorem upperIncompleteFoxH11_sub_eq_setIntegral_Ioc {z α B₁ B₂ : ℝ}
    (hz : 0 ≤ z) (hB₁ : 0 ≤ B₁) (hB₁₂ : B₁ ≤ B₂) :
    upperIncompleteFoxH11 z α B₁ - upperIncompleteFoxH11 z α B₂ =
      ∫ t in Ioc B₁ B₂, Real.exp (- z * t ^ (-α)) * Real.exp (-t) := by
  rw [upperIncompleteFoxH11_eq_integral hB₁, upperIncompleteFoxH11_eq_integral (hB₁.trans hB₁₂)]
  have hint := integrableOn_upperIncompleteFoxH11 (α := α) hz hB₁
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hB₁₂))
  rw [Ioc_union_Ioi_eq_Ioi hB₁₂] at hu; linarith

/-- Exact representation of `twoRoundOutagePhi` in terms of `upperIncompleteFoxH11`. -/
theorem twoRoundOutagePhi_eq_upperIncompleteFoxH11 {b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ}
    (hN₂ : 0 < N₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ_sq) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq =
      Real.exp (σ_sq / P₁ + σ_sq / P₂) *
        (upperIncompleteFoxH11
            ((2 : ℝ) ^ ((b₁ + b₂) / N₁) * (σ_sq / P₁) * (σ_sq / P₂) ^ (N₂ / N₁))
            (N₂ / N₁) ((σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂)) -
          upperIncompleteFoxH11
            ((2 : ℝ) ^ ((b₁ + b₂) / N₁) * (σ_sq / P₁) * (σ_sq / P₂) ^ (N₂ / N₁))
            (N₂ / N₁) ((σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂))) := by
  let c : ℝ := σ_sq / P₂; have hc : 0 < c := div_pos hσ hP₂
  let α : ℝ := N₂ / N₁; let z : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₁) * (σ_sq / P₁) * c ^ α
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (div_nonneg hσ.le hP₁.le)) (Real.rpow_nonneg hc.le _)
  let A₂ : ℝ := (2 : ℝ) ^ (b₂ / N₂) - 1; let A₁₂ : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1
  have hA₂ : 0 ≤ A₂ := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hb₂ hN₂.le))
  have hA₂_le : A₂ ≤ A₁₂ := by
    dsimp [A₂, A₁₂]; linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (div_le_div_of_nonneg_right (by linarith : b₂ ≤ b₁ + b₂) hN₂.le)]
  let B₁ : ℝ := c * (2 : ℝ) ^ (b₂ / N₂); let B₂ : ℝ := c * (2 : ℝ) ^ ((b₁ + b₂) / N₂)
  have hB₁ : 0 < B₁ := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hB₁₂ : B₁ ≤ B₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by linarith : b₂ ≤ b₁ + b₂) hN₂.le)) hc.le
  rw [upperIncompleteFoxH11_sub_eq_setIntegral_Ioc hz hB₁.le hB₁₂,
    ← intervalIntegral.integral_of_le hB₁₂, twoRoundOutagePhi_def,
    ← intervalIntegral.integral_of_le hA₂_le]
  let K : ℝ → ℝ := fun t ↦ Real.exp (- z * t ^ (-α)) * Real.exp (-t)
  have hcomp := intervalIntegral.integral_comp_mul_add (f := K) hc.ne' (a := A₂) (b := A₁₂) c
  rw [show c * A₂ + c = B₁ by dsimp [A₂, B₁]; ring,
    show c * A₁₂ + c = B₂ by dsimp [A₁₂, B₂]; ring, smul_eq_mul] at hcomp
  have hcomp' : ∫ x in B₁..B₂, K x = c * ∫ x in A₂..A₁₂, K (c * x + c) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  change c * Real.exp (σ_sq / P₁) * (∫ γ₂ in A₂..A₁₂,
      Real.exp (- (σ_sq / P₁) * (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁)) *
        Real.exp (- c * γ₂)) = Real.exp (σ_sq / P₁ + c) * ∫ x in B₁..B₂, K x
  rw [hcomp', Real.exp_add, show (Real.exp (σ_sq / P₁) * Real.exp c) *
      (c * ∫ x in A₂..A₁₂, K (c * x + c)) =
    c * Real.exp (σ_sq / P₁) * ∫ x in A₂..A₁₂, Real.exp c * K (c * x + c) by
      rw [intervalIntegral.integral_const_mul]; ring]
  congr 1; refine intervalIntegral.integral_congr fun γ₂ hγ₂ ↦ ?_
  rw [uIcc_of_le hA₂_le] at hγ₂; have hγ₂_pos : 0 < 1 + γ₂ := by linarith [hA₂.trans hγ₂.1]
  dsimp only [K]; rw [show c * γ₂ + c = c * (1 + γ₂) by ring]
  have hexp_t : Real.exp (-(c * (1 + γ₂))) * Real.exp c = Real.exp (-c * γ₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow : (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁) =
      (2 : ℝ) ^ ((b₁ + b₂) / N₁) * (1 + γ₂) ^ (-α) := by
    rw [show (b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁ =
      (b₁ + b₂) / N₁ + (-α) * Real.logb 2 (1 + γ₂) by dsimp [α]; ring,
      Real.rpow_add (by norm_num), mul_comm (-α),
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hγ₂_pos]
  have hzt : z * (c * (1 + γ₂)) ^ (-α) =
      (σ_sq / P₁) * (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁) := by
    rw [hrpow, Real.mul_rpow hc.le hγ₂_pos.le]; dsimp [z]
    have hcc : c ^ α * c ^ (-α) = 1 := by rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    linear_combination (σ_sq / P₁) * ((2 : ℝ) ^ ((b₁ + b₂) / N₁) * (1 + γ₂) ^ (-α)) * hcc
  rw [show -z * (c * (1 + γ₂)) ^ (-α) =
    -(σ_sq / P₁) * (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + γ₂)) / N₁) by linarith [hzt],
    ← hexp_t]; ring

/-- Exact closed-form two-round (`k = 2`) outage probability in terms of `upperIncompleteFoxH11`. -/
theorem pOut_two_closed_form_foxH {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hP0 : 0 < P 0) (hP1 : 0 < P 1) (hσ : 0 < σ_sq)
    (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1) :
    pOut b N P σ_sq 2 =
      Real.exp (- ((2 : ℝ) ^ (b 1 / N 1) - 1) * σ_sq / P 1) -
        Real.exp (- ((2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1) * σ_sq / P 1) +
        (1 - Real.exp (- ((2 : ℝ) ^ (b 0 / N 0) - 1) * σ_sq / P 0)) *
          (1 - Real.exp (- ((2 : ℝ) ^ (b 1 / N 1) - 1) * σ_sq / P 1)) -
        Real.exp (σ_sq / P 0 + σ_sq / P 1) * upperIncompleteFoxH11
          ((2 : ℝ) ^ ((b 0 + b 1) / N 0) * (σ_sq / P 0) * (σ_sq / P 1) ^ (N 1 / N 0))
          (N 1 / N 0) ((σ_sq / P 1) * (2 : ℝ) ^ (b 1 / N 1)) +
        Real.exp (σ_sq / P 0 + σ_sq / P 1) * upperIncompleteFoxH11
          ((2 : ℝ) ^ ((b 0 + b 1) / N 0) * (σ_sq / P 0) * (σ_sq / P 1) ^ (N 1 / N 0))
          (N 1 / N 0) ((σ_sq / P 1) * (2 : ℝ) ^ ((b 0 + b 1) / N 1)) := by
  rw [pOut_two_eq_decomp hN0 hN1 hP0 hP1 hσ hb0 hb1,
    twoRoundOutagePhi_eq_upperIncompleteFoxH11 hN1 hP0 hP1 hσ hb0 hb1]; ring

private theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- Exact Mellin–Barnes infinite residue series for `upperIncompleteFoxH11 z α B` over the poles
`s = -n` (`n : ℕ`) of `Γ(s)` when `0 ≤ α` and `0 < B`:
$$\sum_{n=0}^\infty \frac{(-z)^n}{n!} \Gamma(1 - n\alpha, B) = H_{1,1}^{1,1}(z \mid \alpha, B).$$ -/
theorem hasSum_upperIncompleteFoxH11_residues {z α B : ℝ} (hα : 0 ≤ α) (hB : 0 < B) :
    HasSum (fun n : ℕ ↦
      ((-z) ^ n / (n.factorial : ℝ)) * Real.upperIncompleteGamma (1 - (n : ℝ) * α) B)
      (upperIncompleteFoxH11 z α B) := by
  let μ : Measure ℝ := volume.restrict (Ioi B)
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ((-z) ^ n / (n.factorial : ℝ)) * (t ^ (1 - (n : ℝ) * α - 1) * Real.exp (-t))
  let f : ℝ → ℝ := fun t ↦ Real.exp (-z * t ^ (-α)) * Real.exp (-t)
  let bound : ℕ → ℝ → ℝ := fun n t ↦ ((|z| * B ^ (-α)) ^ n / (n.factorial : ℝ)) * Real.exp (-t)
  have hF_eq : ∀ (n : ℕ) {t : ℝ}, 0 < t →
      F n t = ((-z * t ^ (-α)) ^ n / (n.factorial : ℝ)) * Real.exp (-t) := fun n {t} ht0 ↦ by
    dsimp [F]; rw [show 1 - (n : ℝ) * α - 1 = (-α) * (n : ℝ) by ring,
      Real.rpow_mul ht0.le, Real.rpow_natCast, mul_pow (-z) (t ^ (-α)) n]; ring
  have hbound_sum : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ bound n t) (Real.exp (|z| * B ^ (-α)) * Real.exp (-t)) :=
    fun t ↦ (hasSum_pow_div_factorial_exp (|z| * B ^ (-α))).mul_right (Real.exp (-t))
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (|z| * B ^ (-α)) * Real.exp (-t)) μ :=
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos zero_lt_one hB.le).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi).const_mul (Real.exp (|z| * B ^ (-α)))
  have hdom : HasSum (fun n : ℕ ↦ ∫ t, F n t ∂μ) (∫ t, f t ∂μ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bound
      (fun n ↦ (by dsimp [F]; fun_prop : Measurable (F n)).aestronglyMeasurable) ?_
      (ae_of_all _ fun t ↦ (hbound_sum t).summable) ?_ ?_
    · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : B < t)
      have ht0 : 0 < t := hB.trans ht
      have hrpow_le : t ^ (-α) ≤ B ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hB ht.le (neg_nonpos.mpr hα)
      have hrpow_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht0.le (-α)
      rw [hF_eq n ht0, norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg hrpow_nn, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Real.exp_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg z) hrpow_nn)
        (mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg z)) n
    · simp_rw [(hbound_sum _).tsum_eq]; exact hexp_int
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : B < t)
      simp_rw [hF_eq _ (hB.trans ht)]
      exact (hasSum_pow_div_factorial_exp (-z * t ^ (-α))).mul_right (Real.exp (-t))
  convert hdom using 1
  · ext n; dsimp [μ, F]; rw [integral_const_mul, ← Real.upperIncompleteGamma_eq_integral hB.le]
  · rw [upperIncompleteFoxH11_eq_integral hB.le]

/-- Infinite series (`tsum`) identity for `upperIncompleteFoxH11 z α B` when `0 ≤ α` and `0 < B`. -/
theorem upperIncompleteFoxH11_eq_tsum_residues {z α B : ℝ} (hα : 0 ≤ α) (hB : 0 < B) :
    upperIncompleteFoxH11 z α B =
      ∑' n : ℕ, ((-z) ^ n / (n.factorial : ℝ)) * Real.upperIncompleteGamma (1 - (n : ℝ) * α) B :=
  (hasSum_upperIncompleteFoxH11_residues hα hB).tsum_eq.symm

/-- Exact Mellin–Barnes infinite residue series for `twoRoundOutagePhi` over all poles `s = -n`. -/
theorem hasSum_twoRoundOutagePhi_residues {b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ_sq)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    HasSum (fun n : ℕ ↦ Real.exp (σ_sq / P₁ + σ_sq / P₂) *
      (((-((2 : ℝ) ^ ((b₁ + b₂) / N₁) * (σ_sq / P₁) * (σ_sq / P₂) ^ (N₂ / N₁))) ^ n /
          (n.factorial : ℝ)) *
        (Real.upperIncompleteGamma (1 - (n : ℝ) * (N₂ / N₁)) ((σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂)) -
          Real.upperIncompleteGamma (1 - (n : ℝ) * (N₂ / N₁))
            ((σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂)))))
      (twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq) := by
  have hα : 0 ≤ N₂ / N₁ := div_nonneg hN₂.le hN₁.le
  have hc : 0 < σ_sq / P₂ := div_pos hσ hP₂
  have hB₁ : 0 < (σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂) :=
    mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hB₂ : 0 < (σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂) :=
    mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  let z : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₁) * (σ_sq / P₁) * (σ_sq / P₂) ^ (N₂ / N₁)
  rw [twoRoundOutagePhi_eq_upperIncompleteFoxH11 hN₂ hP₁ hP₂ hσ hb₁ hb₂]
  convert ((hasSum_upperIncompleteFoxH11_residues (z := z) hα hB₁).sub
    (hasSum_upperIncompleteFoxH11_residues (z := z) hα hB₂)).mul_left
      (Real.exp (σ_sq / P₁ + σ_sq / P₂)) using 1
  ext n; dsimp [z]; ring

/-- Infinite series (`tsum`) expansion of `twoRoundOutagePhi` over the poles `s = -n` (`n : ℕ`). -/
theorem twoRoundOutagePhi_eq_tsum_residues {b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σ_sq)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq =
      ∑' n : ℕ, Real.exp (σ_sq / P₁ + σ_sq / P₂) *
        (((-((2 : ℝ) ^ ((b₁ + b₂) / N₁) * (σ_sq / P₁) * (σ_sq / P₂) ^ (N₂ / N₁))) ^ n /
            (n.factorial : ℝ)) *
          (Real.upperIncompleteGamma (1 - (n : ℝ) * (N₂ / N₁)) ((σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂)) -
            Real.upperIncompleteGamma (1 - (n : ℝ) * (N₂ / N₁))
              ((σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂)))) :=
  (hasSum_twoRoundOutagePhi_residues hN₁ hN₂ hP₁ hP₂ hσ hb₁ hb₂).tsum_eq.symm

private theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (x - (1 - Real.exp (-x))) x := fun x ↦ by
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg' x).exp
    convert (((hasDerivAt_id' x).const_sub 1).add hd2).sub hd3 using 1; ring
  have hmono : MonotoneOn (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; linarith [Real.add_one_le_exp (-x)]
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at hle; linarith

/-- Two-term Mellin–Barnes residue approximation ($s = 0, -1$) lower bound for
`upperIncompleteFoxH11`: for `0 ≤ z` and `0 < B`,
`upperIncompleteGamma 1 B - z * upperIncompleteGamma (1 - α) B ≤ upperIncompleteFoxH11 z α B`. -/
theorem upperIncompleteFoxH11_series_approx_nonneg {z α B : ℝ} (hz : 0 ≤ z) (hB : 0 < B) :
    0 ≤ upperIncompleteFoxH11 z α B -
      (Real.upperIncompleteGamma 1 B - z * Real.upperIncompleteGamma (1 - α) B) := by
  have hint0 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hB
  have hint1 := (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1 - α) hB).const_mul z
  rw [sub_nonneg, upperIncompleteFoxH11_eq_integral hB.le,
    Real.upperIncompleteGamma_eq_integral hB.le, Real.upperIncompleteGamma_eq_integral hB.le,
    ← integral_const_mul, ← integral_sub hint0 hint1]
  refine setIntegral_mono_on (hint0.sub hint1)
    (integrableOn_upperIncompleteFoxH11 hz hB.le) measurableSet_Ioi fun t _ ↦ ?_
  rw [show t ^ ((1 : ℝ) - 1) = 1 by simp, one_mul, show t ^ (1 - α - 1) = t ^ (-α) by ring_nf]
  linarith [mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (- z * t ^ (-α))) (Real.exp_nonneg (-t))]

/-- Two-term Mellin–Barnes residue approximation ($s = 0, -1$) upper error bound for
`upperIncompleteFoxH11` in terms of the $s = -2$ residue term: for `0 ≤ z` and `0 < B`,
`upperIncompleteFoxH11 z α B - (upperIncompleteGamma 1 B - z * upperIncompleteGamma (1 - α) B) ≤`
`(z ^ 2 / 2) * upperIncompleteGamma (1 - 2 * α) B`. -/
theorem upperIncompleteFoxH11_series_approx_le {z α B : ℝ} (hz : 0 ≤ z) (hB : 0 < B) :
    upperIncompleteFoxH11 z α B -
        (Real.upperIncompleteGamma 1 B - z * Real.upperIncompleteGamma (1 - α) B) ≤
      (z ^ 2 / 2) * Real.upperIncompleteGamma (1 - 2 * α) B := by
  have hint0 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hB
  have hint1 := (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1 - α) hB).const_mul z
  have hint2 := (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1 - 2 * α) hB).const_mul (z ^ 2 / 2)
  have hsub := integral_sub hint0 hint1
  have hadd := integral_add (hint0.sub hint1) hint2; simp only [Pi.sub_apply] at hadd
  have hmono : ∫ t in Ioi B, Real.exp (- z * t ^ (-α)) * Real.exp (-t) ≤
      ∫ t in Ioi B, ((t ^ ((1 : ℝ) - 1) * Real.exp (-t) - z * (t ^ (1 - α - 1) * Real.exp (-t))) +
        (z ^ 2 / 2) * (t ^ (1 - 2 * α - 1) * Real.exp (-t))) := by
    refine setIntegral_mono_on (integrableOn_upperIncompleteFoxH11 hz hB.le)
      ((hint0.sub hint1).add hint2) measurableSet_Ioi fun t (ht : B < t) ↦ ?_
    have ht0 : 0 < t := hB.trans ht
    have h3 : t ^ (1 - 2 * α - 1) = (t ^ (-α)) ^ 2 := by
      rw [show 1 - 2 * α - 1 = (-α) * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul ht0.le, Real.rpow_natCast]
    rw [show t ^ ((1 : ℝ) - 1) = 1 by simp, one_mul,
      show t ^ (1 - α - 1) = t ^ (-α) by ring_nf, h3, neg_mul]
    have hmul := mul_le_mul_of_nonneg_right
      (exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hz (Real.rpow_nonneg ht0.le (-α))))
      (Real.exp_nonneg (-t))
    linarith [show (z * t ^ (-α)) ^ 2 / 2 * Real.exp (-t) =
      z ^ 2 / 2 * ((t ^ (-α)) ^ 2 * Real.exp (-t)) by ring]
  rw [hadd, hsub, integral_const_mul, integral_const_mul,
    ← Real.upperIncompleteGamma_eq_integral hB.le, ← Real.upperIncompleteGamma_eq_integral hB.le,
    ← Real.upperIncompleteGamma_eq_integral hB.le,
    ← upperIncompleteFoxH11_eq_integral hB.le] at hmono
  linarith

end Papers.arxiv_2310_10964
