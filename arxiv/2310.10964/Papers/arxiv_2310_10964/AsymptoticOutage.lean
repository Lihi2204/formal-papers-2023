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

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2310_10964.ExactOutage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-SNR Asymptotic Outage Probability Analysis for VL-XP-HARQ

High-SNR asymptotic outage analysis across $K = 1$, $K = 2$, and $K \ge 1$ (`arXiv:2310.10964v1`).

## Main Declarations
* Single-round ($K = 1$): `pOut_one_le_asympOutageProb_one`, `asympOutageProb_one_sub_pOut_one_le`,
  `abs_pOut_one_sub_asympOutageProb_one_le`, `tendsto_pOut_one_div_asympOutageProb_one`.
* Two-round ($K = 2$): `upperIncompleteGamma_one_sub_div_eq`,
  `tendsto_upperIncompleteGamma_one_sub_div_of_lt`,
  `tendsto_upperIncompleteGamma_one_sub_div_of_gt`, `asympOutageTwoClosed`,
  `outageVol_two_eq_intervalIntegral`, `outageVol_two`, `asympOutageProb_two`,
  `twoRoundOutagePhiAsymp`, `tendsto_twoRoundOutagePhi_sub_asymp_div_sq`.
* General $K \ge 1$: `outageJacobianMatrix`, `det_outageJacobianMatrix`, `hbarCoeff`, `hbar`,
  `hbarClosedForm`, `hbar_eq_hbarClosedForm`, `outageVol_eq_inv_prod_mul_hbar`,
  `asympOutageProb_eq_prod_mul_hbarClosedForm`, `volume_outageEvent_eq_asympOutageProb`,
  `pOut_le_asympOutageProb`, `asympOutageProb_mul_exp_le_pOut`, `tendsto_pOut_div_asympOutageProb`,
  `tendsto_pOut_div_hbarClosedForm`.

## Source Correspondence
* Section III-B (`\label{sec:max_se}`): Theorem 2 (`\label{THEOREM ASY}`, `\eqref{eqn:k_1_asy}`,
  `\eqref{eqn:asy_2}`, `\eqref{eqn:outage_asy_mul1}`, `\eqref{eqn:out_h_def}`).
* Appendix C (`\label{asy}`): `\eqref{eqn:asy_incom_gamma}`, `\eqref{eqn:varphi_asy_fin}`,
  `\eqref{eqn:jacobi}`, `\eqref{eqn:outage_asy_mul}`, `\eqref{eqn:h_proof}`–`\eqref{eqn:h_proof1}`.
* Appendix D (`\label{outage_convex_proof}`): `\eqref{f_z}`, `\eqref{eqn:p_out_tilde}`,
  `\eqref{out_convex4}`.

## Formalization Notes
* In Theorem 2 (`\eqref{eqn:out_h_def}`, line 857 of `variable_length_HARQ.tex`,
  `arXiv:2310.10964v1`), the leading product is printed as $\prod_{i=0}^{K-k} N_{K-k}$ rather than
  $\prod_{i=0}^{K-k} N_{K-i}$ as derived in `\eqref{eqn:h_k}`–`\eqref{eqn:h_proof1}`; see
  `hbarPrintedClosedForm_sub_hbar`, `hbarPrintedClosedForm_two_ne_hbar`, and
  `hbarPrintedClosedForm_three_ne_hbar`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2310_10964

/-! ### Single-Round High-SNR Asymptotic Outage ($K = 1$) -/

private theorem exp_neg_le_one_sub_add_sq_div_two' {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (x - (1 - Real.exp (-x))) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    convert (((hasDerivAt_id' x).const_sub 1).add h2).sub
      (by simpa using (hasDerivAt_neg' x).exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t))
        (-Real.exp (-x)) x) using 1; ring
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; linarith [Real.add_one_le_exp (-x)])
    (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at hle; linarith
private theorem neg_mul_div_eq (a s p : ℝ) : -a * s / p = -((s / p) * a) := by ring

/-- Exact upper bound `pOut b N P σ_sq 1 ≤ asympOutageProb b N P σ_sq 1` for a single round. -/
theorem pOut_one_le_asympOutageProb_one {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hP0 : 0 < P 0) (hσ : 0 < σ_sq) (hb0 : 0 ≤ b 0) :
    pOut b N P σ_sq 1 ≤ asympOutageProb b N P σ_sq 1 := by
  rw [pOut_one_closed_form hN0 hP0 hσ hb0, asympOutageProb_one σ_sq hN0 hb0, neg_mul_div_eq]
  linarith [Real.add_one_le_exp (-((σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1)))]
/-- Quadratic Taylor remainder bound between exact and asymptotic single-round outage. -/
theorem asympOutageProb_one_sub_pOut_one_le {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hP0 : 0 < P 0) (hσ : 0 < σ_sq) (hb0 : 0 ≤ b 0) :
    asympOutageProb b N P σ_sq 1 - pOut b N P σ_sq 1 ≤
      ((σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1)) ^ 2 / 2 := by
  have hu : 0 ≤ (σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1) := mul_nonneg (div_nonneg hσ.le hP0.le)
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hb0 hN0.le)))
  rw [pOut_one_closed_form hN0 hP0 hσ hb0, asympOutageProb_one σ_sq hN0 hb0, neg_mul_div_eq]
  linarith [exp_neg_le_one_sub_add_sq_div_two' hu]
/-- Absolute error bound between exact and asymptotic single-round outage probabilities. -/
theorem abs_pOut_one_sub_asympOutageProb_one_le {b N P : ℕ → ℝ} {σ_sq : ℝ}
    (hN0 : 0 < N 0) (hP0 : 0 < P 0) (hσ : 0 < σ_sq) (hb0 : 0 ≤ b 0) :
    |pOut b N P σ_sq 1 - asympOutageProb b N P σ_sq 1| ≤
      ((σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1)) ^ 2 / 2 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pOut_one_le_asympOutageProb_one hN0 hP0 hσ hb0))]
  exact asympOutageProb_one_sub_pOut_one_le hN0 hP0 hσ hb0
/-- Single-round high-SNR asymptotic ratio limit `pOut / asympOutageProb → 1` as `σ_sq → 0⁺`. -/
theorem tendsto_pOut_one_div_asympOutageProb_one {b N P : ℕ → ℝ}
    (hN0 : 0 < N 0) (hP0 : 0 < P 0) (hb0 : 0 < b 0) :
    Tendsto (fun σ_sq : ℝ ↦ pOut b N P σ_sq 1 / asympOutageProb b N P σ_sq 1) (𝓝[>] 0) (𝓝 1) := by
  let c : ℝ := ((2 : ℝ) ^ (b 0 / N 0) - 1) / P 0
  have hc : 0 < c := div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hb0 hN0))) hP0
  have hasymp : ∀ σ_sq : ℝ, asympOutageProb b N P σ_sq 1 = c * σ_sq := fun σ_sq ↦ by
    rw [asympOutageProb_one σ_sq hN0 hb0.le]; dsimp [c]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (((by fun_prop : Continuous fun σ_sq : ℝ ↦ 1 - c * σ_sq / 2).tendsto' 0 1 (by ring)).mono_left
      nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with σ_sq (hσ : 0 < σ_sq)
  · have hdiff := asympOutageProb_one_sub_pOut_one_le (P := P) hN0 hP0 hσ hb0.le
    rw [show (σ_sq / P 0) * ((2 : ℝ) ^ (b 0 / N 0) - 1) = c * σ_sq by dsimp [c]; ring] at hdiff
    rw [le_div_iff₀ (by rw [hasymp]; exact mul_pos hc hσ), hasymp]; nlinarith [hasymp σ_sq]
  · exact (div_le_one (by rw [hasymp]; exact mul_pos hc hσ)).mpr
      (pOut_one_le_asympOutageProb_one hN0 hP0 hσ hb0.le)

/-! ### Two-Round High-SNR Asymptotic Outage ($K = 2$) -/

/-- Exact integration-by-parts decomposition of $\Gamma(1 - N_2 / N_1, x)$ for `0 < x`. -/
theorem upperIncompleteGamma_one_sub_div_eq {N₁ N₂ x : ℝ} (hN₁ : N₁ ≠ 0) (hne : N₁ ≠ N₂)
    (hx : 0 < x) : Real.upperIncompleteGamma (1 - N₂ / N₁) x =
      (N₁ / (N₂ - N₁)) * x ^ (1 - N₂ / N₁) * Real.exp (-x) -
        (N₁ / (N₂ - N₁)) * Real.upperIncompleteGamma (2 - N₂ / N₁) x := by
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (1 - N₂ / N₁) hx
  rw [show 1 - N₂ / N₁ + 1 = 2 - N₂ / N₁ by ring] at hrec
  have h1 : (1 - N₂ / N₁) * (N₁ / (N₂ - N₁)) = -1 := by
    field_simp [hN₁, sub_ne_zero.mpr hne.symm]; ring
  have hmul := congrArg (fun t : ℝ ↦ (N₁ / (N₂ - N₁)) * t) hrec
  rw [mul_add, ← mul_assoc, mul_comm (N₁ / (N₂ - N₁)) (1 - N₂ / N₁), h1] at hmul; linarith
private theorem tendsto_exp_neg_nhdsGT :
    Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) :=
  ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).tendsto' 0 1 (by simp)).mono_left
    nhdsWithin_le_nhds
private theorem tendsto_rpow_mul_upperIncompleteGamma_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun x : ℝ ↦ x ^ (α - 1) * Real.upperIncompleteGamma (2 - α) x) (𝓝[>] 0) (𝓝 0) := by
  let p : ℝ := max (1 / 2) ((3 - α) / 2)
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp1 : 0 < 1 - p := sub_pos.mpr (max_lt (by norm_num) (by linarith))
  have h2p : 2 - α - p ≤ 0 :=
    sub_nonpos.mpr ((by linarith : 2 - α ≤ (3 - α) / 2).trans (le_max_right _ _))
  have hup : Tendsto (fun x : ℝ ↦ x ^ (1 - p) * Real.Gamma p) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_rpow_const hp1.le).tendsto' 0 0
      (Real.zero_rpow hp1.ne')).mul_const (Real.Gamma p)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  · exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.upperIncompleteGamma_nonneg _ _)
  · have hbound : Real.upperIncompleteGamma (2 - α) x ≤
        x ^ (2 - α - p) * Real.upperIncompleteGamma p x := by
      rw [Real.upperIncompleteGamma_eq_integral hx.le,
        Real.upperIncompleteGamma_eq_integral hx.le, ← integral_const_mul]
      refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hx)
        ((Real.integrableOn_rpow_mul_exp_neg_Ioi hx).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := hx.trans ht
      rw [show t ^ (2 - α - 1) = t ^ (2 - α - p) * t ^ (p - 1) by
        rw [← Real.rpow_add ht0]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hx ht.le h2p) (Real.rpow_nonneg ht0.le _)) (Real.exp_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left
      (Real.upperIncompleteGamma_le_gamma hp0 x) (Real.rpow_nonneg hx.le _)))
      (Real.rpow_nonneg hx.le _)).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hx]; congr 2; ring

/-- Small-argument asymptotic of $\Gamma(1 - N_2 / N_1, x)$ as $x \to 0^+$ when $0 < N_1 < N_2$. -/
theorem tendsto_upperIncompleteGamma_one_sub_div_of_lt {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂) :
    Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma (1 - N₂ / N₁) x /
      ((N₁ / (N₂ - N₁)) * x ^ (1 - N₂ / N₁))) (𝓝[>] 0) (𝓝 1) := by
  have hcoeff : N₁ / (N₂ - N₁) ≠ 0 := div_ne_zero hN₁.ne' (sub_ne_zero.mpr hlt.ne')
  have hsub : Tendsto (fun x : ℝ ↦ Real.exp (-x) -
      x ^ (N₂ / N₁ - 1) * Real.upperIncompleteGamma (2 - N₂ / N₁) x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using tendsto_exp_neg_nhdsGT.sub
      (tendsto_rpow_mul_upperIncompleteGamma_zero ((one_lt_div hN₁).mpr hlt))
  refine hsub.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [upperIncompleteGamma_one_sub_div_eq hN₁.ne' hlt.ne hx]
  have hinv : (x ^ (1 - N₂ / N₁))⁻¹ = x ^ (N₂ / N₁ - 1) := by
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  rw [sub_div, mul_div_cancel_left₀ _ (mul_ne_zero hcoeff (Real.rpow_pos_of_pos hx _).ne'),
    mul_div_mul_left _ _ hcoeff, div_eq_mul_inv (Real.upperIncompleteGamma _ _), hinv, mul_comm]
/-- Asymptotic of $\Gamma(1 - N_2 / N_1, x) - \Gamma(1 - N_2 / N_1)$ for $0 < N_2 < N_1$. -/
theorem tendsto_upperIncompleteGamma_one_sub_div_of_gt {N₁ N₂ : ℝ} (hN₂ : 0 < N₂) (hgt : N₂ < N₁) :
    Tendsto (fun x : ℝ ↦ (Real.upperIncompleteGamma (1 - N₂ / N₁) x - Real.Gamma (1 - N₂ / N₁)) /
      ((N₁ / (N₂ - N₁)) * x ^ (1 - N₂ / N₁))) (𝓝[>] 0) (𝓝 1) := by
  have hN₁ : 0 < N₁ := hN₂.trans hgt; let s : ℝ := 1 - N₂ / N₁
  have hs : 0 < s := sub_pos.mpr ((div_lt_one hN₁).mpr hgt)
  have hcoeff : N₁ / (N₂ - N₁) = -s⁻¹ := by
    dsimp [s]; have hsne : 1 - N₂ / N₁ ≠ 0 := hs.ne'
    field_simp [hN₁.ne', sub_ne_zero.mpr hgt.ne, hsne]; ring
  have hint0 (x : ℝ) : ∫ t in (0 : ℝ)..x, t ^ (s - 1) = x ^ s / s := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  have hlim : Tendsto (fun x ↦ s * TauCeti.lowerIncompleteGamma s x / x ^ s) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_exp_neg_nhdsGT tendsto_const_nhds
      ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    · rw [le_div_iff₀ (Real.rpow_pos_of_pos hx s), TauCeti.lowerIncompleteGamma_eq_integral hx.le]
      have hmono := intervalIntegral.integral_mono_on (f := fun t : ℝ ↦ Real.exp (-x) * t ^ (s - 1))
        (g := fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) hx.le
        ((intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith)).const_mul _)
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x) fun t ht ↦ by
          rw [mul_comm (Real.exp (-x))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2))
            (Real.rpow_nonneg ht.1 _)
      rw [intervalIntegral.integral_const_mul, hint0 x] at hmono
      have hsimp : s * (Real.exp (-x) * (x ^ s / s)) = Real.exp (-x) * x ^ s := by
        field_simp [hs.ne']
      linarith [mul_le_mul_of_nonneg_left hmono hs.le]
    · rw [div_le_one (Real.rpow_pos_of_pos hx s), TauCeti.lowerIncompleteGamma_eq_integral hx.le]
      have hmono := (intervalIntegral.integral_mono_on hx.le
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x)
        (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith)) fun t ht ↦
          mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))).trans_eq (hint0 x)
      have hsimp : s * (x ^ s / s) = x ^ s := by field_simp [hs.ne']
      linarith [mul_le_mul_of_nonneg_left hmono hs.le]
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [show 1 - N₂ / N₁ = s from rfl, Real.upperIncompleteGamma_eq_gamma_sub hs x,
    sub_sub_cancel_left, hcoeff]; field_simp [hs.ne', (Real.rpow_pos_of_pos hx s).ne']

/-- Closed-form two-round high-SNR asymptotic outage probability expression for `N₁ ≠ N₂`. -/
def asympOutageTwoClosed (b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ) : ℝ :=
  (σ_sq ^ 2 / (P₁ * P₂)) * ((N₂ / (N₂ - N₁)) *
    ((2 : ℝ) ^ (b₁ / N₁ + b₂ / N₂) - (2 : ℝ) ^ ((b₁ + b₂) / N₂)) - (2 : ℝ) ^ (b₁ / N₁) + 1)
/-- Unfolding lemma for `asympOutageTwoClosed`. -/
theorem asympOutageTwoClosed_def (b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ) :
    asympOutageTwoClosed b₁ b₂ N₁ N₂ P₁ P₂ σ_sq = (σ_sq ^ 2 / (P₁ * P₂)) * ((N₂ / (N₂ - N₁)) *
      ((2 : ℝ) ^ (b₁ / N₁ + b₂ / N₂) - (2 : ℝ) ^ ((b₁ + b₂) / N₂)) -
      (2 : ℝ) ^ (b₁ / N₁) + 1) := rfl
private theorem twoRound_thresh_bounds {b₁ b₂ N₂ : ℝ} (hN₂ : 0 < N₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    0 ≤ (2 : ℝ) ^ (b₂ / N₂) - 1 ∧ (2 : ℝ) ^ (b₂ / N₂) - 1 ≤ (2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1 :=
  ⟨sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hb₂ hN₂.le)),
    sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by linarith) hN₂.le)) 1⟩
private theorem continuousOn_one_add_rpow (α : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ ↦ (1 + x) ^ α) (uIcc a b) :=
  ContinuousOn.rpow_const ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn) fun x hx ↦
    Or.inl (by rw [uIcc_of_le hab] at hx; linarith [ha.trans hx.1])
private theorem twoRound_rpow_eq {b₁ b₂ N₁ N₂ x : ℝ} (hx : 0 < 1 + x) :
    (2 : ℝ) ^ ((b₁ + b₂ - N₂ * Real.logb 2 (1 + x)) / N₁) =
      (2 : ℝ) ^ ((b₁ + b₂) / N₁) * (1 + x) ^ (-(N₂ / N₁)) := by
  rw [show (b₁ + b₂ - N₂ * Real.logb 2 (1 + x)) / N₁ =
      (b₁ + b₂) / N₁ + (-(N₂ / N₁)) * Real.logb 2 (1 + x) by ring,
    Real.rpow_add (by norm_num), mul_comm (-(N₂ / N₁)), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- Exact 1D interval-integral formula for the two-round outage volume `outageVol b N 2`. -/
theorem outageVol_two_eq_intervalIntegral {b N : ℕ → ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1) :
    outageVol b N 2 = ∫ x₂ in (0 : ℝ)..((2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1),
      twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) x₂ := by
  let A₁₂ : ℝ := (2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1
  obtain ⟨h0, hle⟩ := twoRound_thresh_bounds hN1 hb0 hb1; have hA₁₂ : 0 ≤ A₁₂ := h0.trans hle
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ roundMutualInfo (N 0) p.1 < b 0 ∧
    roundMutualInfo (N 0) p.1 + roundMutualInfo (N 1) p.2 < b 0 + b 1}
  have hb2 : accumBits b 2 = b 0 + b 1 := by rw [accumBits_succ, accumBits_one]
  have hset : snrOutageSet b N 2 = MeasurableEquiv.finTwoArrow ⁻¹' S₂ := by
    ext x; simp only [mem_snrOutageSet_iff, mem_preimage, MeasurableEquiv.finTwoArrow_apply,
      mem_ofPred_eq, S₂, Fin.forall_fin_two, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, le_refl,
      ite_true, zero_add, Nat.zero_le, accumBits_one, hb2, roundMutualInfo_def, and_assoc]; simp
  let mC (c : ℝ) : Measurable fun _ : ℝ × ℝ ↦ c := measurable_const
  have hmeasS₂ : MeasurableSet S₂ := (measurableSet_lt (mC 0) measurable_fst).inter
    ((measurableSet_lt (mC 0) measurable_snd).inter ((measurableSet_lt (by fun_prop)
      (mC (b 0))).inter (measurableSet_lt (by fun_prop) (mC (b 0 + b 1)))))
  let f : ℝ → ℝ := (Ioc 0 A₁₂).indicator (twoRoundGammaTh (b 0) (b 1) (N 0) (N 1))
  have hf_nn (x₂ : ℝ) : 0 ≤ f x₂ := by
    dsimp [f]; by_cases hx₂ : x₂ ∈ Ioc 0 A₁₂
    · rw [indicator_of_mem hx₂]
      exact twoRoundGammaTh_nonneg hb0 hN0 hN1 (by linarith [hx₂.1]) hx₂.2
    · rw [indicator_of_notMem hx₂]
  have hslice : ∀ x₂ : ℝ, volume ((fun x₁ : ℝ ↦ (x₁, x₂)) ⁻¹' S₂) = ENNReal.ofReal (f x₂) := by
    intro x₂; by_cases hx₂ : x₂ ∈ Ioc 0 A₁₂
    · have hpre : (fun x₁ : ℝ ↦ (x₁, x₂)) ⁻¹' S₂ =
          Ioo 0 (twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) x₂) := by
        ext x₁; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_Ioo]
        exact and_congr_right fun _ ↦ (and_iff_right hx₂.1).trans
          (twoRoundOutage_iff_lt_twoRoundGammaTh hN0 (by linarith))
      rw [hpre, Real.volume_Ioo, sub_zero]; dsimp [f]; rw [indicator_of_mem hx₂]
    · have hpre : (fun x₁ : ℝ ↦ (x₁, x₂)) ⁻¹' S₂ = ∅ := by
        ext x₁; simp only [S₂, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx₁ hx₂_pos h1 h2
        have hlt := (twoRoundOutage_iff_lt_twoRoundGammaTh (b₁ := b 0) (b₂ := b 1) (N₂ := N 1)
          (γ₁ := x₁) (γ₂ := x₂) hN0 (by linarith)).mp ⟨h1, h2⟩
        linarith [twoRoundGammaTh_neg_of_gt (b₁ := b 0) hN0 hN1
          (not_le.mp fun hle ↦ hx₂ ⟨hx₂_pos, hle⟩)]
      rw [hpre, measure_empty]; dsimp [f]; rw [indicator_of_notMem hx₂, ENNReal.ofReal_zero]
  have hf_int : Integrable f volume := (integrable_indicator_iff measurableSet_Ioc).mpr
    (IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_twoRoundGammaTh (b 0) (b 1) (N 0) (N 1)).aestronglyMeasurable
      ((2 : ℝ) ^ (b 0 / N 0) - 1) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₂ hx₂
        rw [Real.norm_of_nonneg (twoRoundGammaTh_nonneg hb0 hN0 hN1 (by linarith [hx₂.1]) hx₂.2),
          twoRoundGammaTh_def]; exact min_le_left _ _))
  rw [outageVol_def, hset,
    (volume_preserving_finTwoArrow (α := ℝ)).measure_preimage hmeasS₂.nullMeasurableSet]
  change (Measure.prod volume volume S₂).toReal = _; rw [Measure.prod_apply_symm hmeasS₂]
  simp_rw [hslice]; rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hA₁₂]
private theorem integral_pow_one_add_rpow {b₁ b₂ N₁ N₂ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hne : N₁ ≠ N₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ∫ x in ((2 : ℝ) ^ (b₂ / N₂) - 1)..((2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1),
        (2 : ℝ) ^ ((b₁ + b₂) / N₁) * (1 + x) ^ (-(N₂ / N₁)) =
      (N₁ / (N₁ - N₂)) * ((2 : ℝ) ^ ((b₁ + b₂) / N₂) - (2 : ℝ) ^ (b₁ / N₁ + b₂ / N₂)) := by
  let A₂ : ℝ := (2 : ℝ) ^ (b₂ / N₂) - 1; let A₁₂ : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1
  obtain ⟨hA₂, hA₂_le⟩ := twoRound_thresh_bounds hN₂ hb₁ hb₂
  let C : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₁); let p : ℝ := 1 - N₂ / N₁
  have hp_ne : p ≠ 0 := fun hp0 ↦ hne.symm
    ((div_eq_one_iff_eq hN₁.ne').mp (by dsimp [p] at hp0; linarith))
  have hderiv : ∀ x ∈ uIcc A₂ A₁₂,
      HasDerivAt (fun u : ℝ ↦ (C / p) * (1 + u) ^ p) (C * (1 + x) ^ (-(N₂ / N₁))) x := fun x hx ↦ by
    rw [uIcc_of_le hA₂_le] at hx
    convert (((hasDerivAt_id' x).const_add 1).rpow_const (p := p)
      (Or.inl (by linarith [hA₂.trans hx.1]))).const_mul (C / p) using 1
    rw [show p - 1 = -(N₂ / N₁) by dsimp [p]; ring]; field_simp [hp_ne]
  have hpow : ∀ u : ℝ, C * (1 + ((2 : ℝ) ^ (u / N₂) - 1)) ^ p =
      (2 : ℝ) ^ ((b₁ + b₂ - u) / N₁ + u / N₂) := fun u ↦ by
    dsimp [C, p]; rw [show 1 + ((2 : ℝ) ^ (u / N₂) - 1) = (2 : ℝ) ^ (u / N₂) by ring,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; field_simp [hN₁.ne', hN₂.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_one_add_rpow _ hA₂ hA₂_le).const_mul C).intervalIntegrable,
    div_mul_eq_mul_div, div_mul_eq_mul_div, hpow (b₁ + b₂), hpow b₂,
    show b₁ + b₂ - (b₁ + b₂) = 0 by ring, zero_div, zero_add, show b₁ + b₂ - b₂ = b₁ by ring]
  dsimp [p]; field_simp [hN₁.ne', sub_ne_zero.mpr hne]

/-- Closed-form evaluation of `outageVol b N 2` for distinct positive blocklengths `N 0 ≠ N 1`. -/
theorem outageVol_two {b N : ℕ → ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hne : N 0 ≠ N 1) (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1) :
    outageVol b N 2 = (N 1 / (N 1 - N 0)) * ((2 : ℝ) ^ (b 0 / N 0 + b 1 / N 1) -
      (2 : ℝ) ^ ((b 0 + b 1) / N 1)) - (2 : ℝ) ^ (b 0 / N 0) + 1 := by
  rw [outageVol_two_eq_intervalIntegral hN0 hN1 hb0 hb1]
  let A₁ : ℝ := (2 : ℝ) ^ (b 0 / N 0) - 1; let A₂ : ℝ := (2 : ℝ) ^ (b 1 / N 1) - 1
  let A₁₂ : ℝ := (2 : ℝ) ^ ((b 0 + b 1) / N 1) - 1
  obtain ⟨hA₂, hA₂_le⟩ := twoRound_thresh_bounds hN1 hb0 hb1
  have hcont : ContinuousOn (twoRoundGammaTh (b 0) (b 1) (N 0) (N 1)) (Icc 0 A₁₂) :=
    (continuousOn_twoRoundGammaTh (b 0) (b 1) (N 0) (N 1)).mono fun x hx ↦ by
      change (-1 : ℝ) < x; linarith [hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.mono (by rw [uIcc_of_le hA₂]; exact Icc_subset_Icc_right hA₂_le)).intervalIntegrable
    (hcont.mono (by rw [uIcc_of_le hA₂_le]; exact Icc_subset_Icc_left hA₂)).intervalIntegrable]
  have hI1 : ∫ x₂ in (0 : ℝ)..A₂, twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) x₂ = A₂ * A₁ := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ A₁) fun x₂ hx₂ ↦ by
      rw [uIcc_of_le hA₂] at hx₂
      exact twoRoundGammaTh_eq_left hN0 hN1 (by linarith [hx₂.1]) hx₂.2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hI2 : ∫ x₂ in A₂..A₁₂, twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) x₂ =
      (N 0 / (N 0 - N 1)) * ((2 : ℝ) ^ ((b 0 + b 1) / N 1) - (2 : ℝ) ^ (b 0 / N 0 + b 1 / N 1)) -
        (A₁₂ - A₂) := by
    have hcongr : ∀ x ∈ uIcc A₂ A₁₂, twoRoundGammaTh (b 0) (b 1) (N 0) (N 1) x =
        (2 : ℝ) ^ ((b 0 + b 1) / N 0) * (1 + x) ^ (-(N 1 / N 0)) - 1 := fun x hx ↦ by
      rw [uIcc_of_le hA₂_le] at hx
      rw [twoRoundGammaTh_eq_right hN0 hN1 hx.1, twoRound_rpow_eq (by linarith [hA₂.trans hx.1])]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      ((continuousOn_one_add_rpow _ hA₂ hA₂_le).const_mul _).intervalIntegrable
      intervalIntegrable_const, integral_pow_one_add_rpow hN0 hN1 hne hb0 hb1,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hI1, hI2]; dsimp [A₁, A₂, A₁₂]; rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  generalize (2 : ℝ) ^ (b 0 / N 0) = E₁, (2 : ℝ) ^ (b 1 / N 1) = E₂,
    (2 : ℝ) ^ ((b 0 + b 1) / N 1) = E₁₂
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
/-- Closed-form two-round high-SNR asymptotic outage probability for distinct blocklengths. -/
theorem asympOutageProb_two {b N P : ℕ → ℝ} (σ_sq : ℝ)
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hne : N 0 ≠ N 1) (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1) :
    asympOutageProb b N P σ_sq 2 =
      asympOutageTwoClosed (b 0) (b 1) (N 0) (N 1) (P 0) (P 1) σ_sq := by
  rw [asympOutageProb_def, Finset.prod_range_succ, Finset.prod_range_one,
    outageVol_two hN0 hN1 hne hb0 hb1, asympOutageTwoClosed_def]; ring
/-- High-SNR asymptotic approximation of the two-round auxiliary integral $\varphi$. -/
def twoRoundOutagePhiAsymp (b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ) : ℝ :=
  Real.exp (σ_sq / P₁ + σ_sq / P₂) * (Real.exp (-(σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂)) -
    Real.exp (-(σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂))) + (N₁ / (N₁ - N₂)) *
    Real.exp (σ_sq / P₁ + σ_sq / P₂) * (σ_sq ^ 2 / (P₁ * P₂)) * (2 : ℝ) ^ (b₂ / N₂) *
    ((2 : ℝ) ^ (b₁ / N₁) - (2 : ℝ) ^ (b₁ / N₂))
/-- Unfolding lemma for `twoRoundOutagePhiAsymp`. -/
theorem twoRoundOutagePhiAsymp_def (b₁ b₂ N₁ N₂ P₁ P₂ σ_sq : ℝ) :
    twoRoundOutagePhiAsymp b₁ b₂ N₁ N₂ P₁ P₂ σ_sq = Real.exp (σ_sq / P₁ + σ_sq / P₂) *
      (Real.exp (-(σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂)) -
        Real.exp (-(σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂))) + (N₁ / (N₁ - N₂)) *
      Real.exp (σ_sq / P₁ + σ_sq / P₂) * (σ_sq ^ 2 / (P₁ * P₂)) * (2 : ℝ) ^ (b₂ / N₂) *
      ((2 : ℝ) ^ (b₁ / N₁) - (2 : ℝ) ^ (b₁ / N₂)) := rfl
/-- High-SNR $o(\sigma^4)$ accuracy of `twoRoundOutagePhiAsymp` as `σ_sq → 0⁺`. -/
theorem tendsto_twoRoundOutagePhi_sub_asymp_div_sq {b₁ b₂ N₁ N₂ P₁ P₂ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hne : N₁ ≠ N₂)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Tendsto (fun σ_sq : ℝ ↦ (twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq -
      twoRoundOutagePhiAsymp b₁ b₂ N₁ N₂ P₁ P₂ σ_sq) / σ_sq ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let A₂ : ℝ := (2 : ℝ) ^ (b₂ / N₂) - 1; let A₁₂ : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₂) - 1
  obtain ⟨hA₂, hA₂_le⟩ := twoRound_thresh_bounds hN₂ hb₁ hb₂
  let C : ℝ := (2 : ℝ) ^ ((b₁ + b₂) / N₁); let α : ℝ := N₂ / N₁
  have hpow_cont := continuousOn_one_add_rpow (-α) hA₂ hA₂_le
  let J : ℝ := ∫ x in A₂..A₁₂, C * (1 + x) ^ (-α)
  have hJ_val : J = (N₁ / (N₁ - N₂)) * (2 : ℝ) ^ (b₂ / N₂) *
      ((2 : ℝ) ^ (b₁ / N₂) - (2 : ℝ) ^ (b₁ / N₁)) := by
    dsimp [J, C, α]; rw [integral_pow_one_add_rpow hN₁ hN₂ hne hb₁ hb₂,
      show (b₁ + b₂) / N₂ = b₂ / N₂ + b₁ / N₂ by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) (b₁ / N₁) (b₂ / N₂),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) (b₂ / N₂) (b₁ / N₂)]; ring
  let M : ℝ := C ^ 2 / (2 * P₁ ^ 2 * P₂) + C * A₁₂ / (P₁ * P₂ ^ 2)
  let bound : ℝ → ℝ := fun σ_sq ↦ Real.exp (σ_sq / P₁) * ((A₁₂ - A₂) * M * σ_sq) +
    |J| / (P₁ * P₂) * Real.exp (σ_sq / P₁) * (Real.exp (σ_sq / P₂) - 1)
  refine squeeze_zero_norm' ?_ (((by dsimp [bound]; fun_prop : Continuous bound).tendsto' 0 0
    (by dsimp [bound]; simp)).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with σ_sq (hσ : 0 < σ_sq)
  have hexp_int : (σ_sq / P₂) * ∫ x in A₂..A₁₂, Real.exp (-(σ_sq / P₂) * x) =
      Real.exp (σ_sq / P₂) * (Real.exp (-(σ_sq / P₂) * (2 : ℝ) ^ (b₂ / N₂)) -
        Real.exp (-(σ_sq / P₂) * (2 : ℝ) ^ ((b₁ + b₂) / N₂))) := by
    have hd : ∀ x ∈ uIcc A₂ A₁₂, HasDerivAt
        (fun u : ℝ ↦ -(P₂ / σ_sq) * Real.exp (-(σ_sq / P₂) * u))
        (Real.exp (-(σ_sq / P₂) * x)) x := fun x _ ↦ by
      convert (((hasDerivAt_id' x).const_mul (-(σ_sq / P₂))).exp).const_mul (-(P₂ / σ_sq)) using 1
      field_simp [hP₂.ne', hσ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(σ_sq / P₂) * x)).intervalIntegrable _ _)]
    have he (u : ℝ) : Real.exp (σ_sq / P₂) * Real.exp (-(σ_sq / P₂) * u) =
        Real.exp (-(σ_sq / P₂) * (u - 1)) := by rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub (Real.exp (σ_sq / P₂)), he, he]; dsimp [A₂, A₁₂]; field_simp [hP₂.ne', hσ.ne']; ring
  let g_ex (x : ℝ) := Real.exp (-(σ_sq / P₁) * (C * (1 + x) ^ (-α))) * Real.exp (-(σ_sq / P₂) * x)
  let g_ap (x : ℝ) := Real.exp (-(σ_sq / P₂) * x) - (σ_sq / P₁) * (C * (1 + x) ^ (-α))
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-(σ_sq / P₂) * x)) volume A₂ A₁₂ :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(σ_sq / P₂) * x)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (σ_sq / P₁) * (C * (1 + x) ^ (-α))) volume A₂ A₁₂ :=
    ((hpow_cont.const_mul C).const_mul (σ_sq / P₁)).intervalIntegrable
  have hg_ex_int : IntervalIntegrable g_ex volume A₂ A₁₂ :=
    ((Real.continuous_exp.comp_continuousOn ((hpow_cont.const_mul C).const_mul (-(σ_sq / P₁)))).mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-(σ_sq / P₂) * x)).continuousOn).intervalIntegrable
  have hphi_eq : twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq =
      (σ_sq / P₂) * Real.exp (σ_sq / P₁) * ∫ x in A₂..A₁₂, g_ex x := by
    rw [twoRoundOutagePhi_def, ← intervalIntegral.integral_of_le hA₂_le]; congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hA₂_le] at hx; dsimp [g_ex, C, α]
    rw [twoRound_rpow_eq (by linarith [hA₂.trans hx.1])]
  let phiMid : ℝ := (σ_sq / P₂) * Real.exp (σ_sq / P₁) * ∫ x in A₂..A₁₂, g_ap x
  have hmid_diff : phiMid - twoRoundOutagePhiAsymp b₁ b₂ N₁ N₂ P₁ P₂ σ_sq =
      J * (σ_sq ^ 2 / (P₁ * P₂)) * Real.exp (σ_sq / P₁) * (Real.exp (σ_sq / P₂) - 1) := by
    dsimp [phiMid, g_ap]; rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, mul_sub,
      show (σ_sq / P₂) * Real.exp (σ_sq / P₁) * ∫ x in A₂..A₁₂, Real.exp (-(σ_sq / P₂) * x) =
        Real.exp (σ_sq / P₁) * ((σ_sq / P₂) * ∫ x in A₂..A₁₂, Real.exp (-(σ_sq / P₂) * x)) by ring,
      hexp_int, ← mul_assoc, ← Real.exp_add, twoRoundOutagePhiAsymp_def]
    change _ - (σ_sq / P₂) * Real.exp (σ_sq / P₁) * ((σ_sq / P₁) * J) - _ = _
    rw [Real.exp_add, hJ_val]; ring
  have hdiff_split : (twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq -
      twoRoundOutagePhiAsymp b₁ b₂ N₁ N₂ P₁ P₂ σ_sq) / σ_sq ^ 2 =
      Real.exp (σ_sq / P₁) * ((1 / (P₂ * σ_sq)) * ∫ x in A₂..A₁₂, (g_ex x - g_ap x)) +
        J / (P₁ * P₂) * Real.exp (σ_sq / P₁) * (Real.exp (σ_sq / P₂) - 1) := by
    rw [← sub_add_sub_cancel (twoRoundOutagePhi b₁ b₂ N₁ N₂ P₁ P₂ σ_sq) phiMid,
      add_div, hmid_diff, hphi_eq]
    dsimp [phiMid]; rw [← mul_sub, ← intervalIntegral.integral_sub hg_ex_int (hint1.sub hint2)]
    congr 1
    · generalize (∫ x in A₂..A₁₂, (g_ex x - g_ap x)) = I_diff; field_simp [hσ.ne', hP₂.ne']
    · field_simp [hσ.ne', hP₁.ne', hP₂.ne']
  rw [hdiff_split, Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (one_div_pos.mpr (mul_pos hP₂ hσ))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hint_bound : |∫ x in A₂..A₁₂, (g_ex x - g_ap x)| ≤
        ((C ^ 2 / (2 * P₁ ^ 2) + C * A₁₂ / (P₁ * P₂)) * σ_sq ^ 2) * (A₁₂ - A₂) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hA₂_le).trans
        ((intervalIntegral.integral_mono_on hA₂_le ((hg_ex_int.sub (hint1.sub hint2)).abs)
          intervalIntegrable_const fun x hx ↦ ?_).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))
      have hx0 : 0 ≤ x := hA₂.trans hx.1; have hC_nn : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
      have hpow_le : (1 + x) ^ (-α) ≤ 1 := by
        simpa [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by linarith : (1 : ℝ) ≤ 1 + x) (neg_nonpos.mpr (div_nonneg hN₂.le hN₁.le))
      let u : ℝ := (σ_sq / P₁) * (C * (1 + x) ^ (-α)); let v : ℝ := (σ_sq / P₂) * x
      have hu : 0 ≤ u := mul_nonneg (div_nonneg hσ.le hP₁.le)
        (mul_nonneg hC_nn (Real.rpow_nonneg (by linarith) _))
      have hv : 0 ≤ v := mul_nonneg (div_nonneg hσ.le hP₂.le) hx0
      have hu_le : u ≤ (σ_sq / P₁) * C :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC_nn hpow_le) (div_nonneg hσ.le hP₁.le)
      have hv_le : v ≤ (σ_sq / P₂) * A₁₂ :=
        mul_le_mul_of_nonneg_left hx.2 (div_nonneg hσ.le hP₂.le)
      have hdecomp : g_ex x - g_ap x = (Real.exp (-u) - (1 - u)) * Real.exp (-v) +
          u * (1 - Real.exp (-v)) := by dsimp [g_ex, g_ap, u, v]; ring_nf
      have ht1 : 0 ≤ Real.exp (-u) - (1 - u) := by linarith [Real.add_one_le_exp (-u)]
      have ht2 : 0 ≤ 1 - Real.exp (-v) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)]
      rw [abs_of_nonneg (hdecomp ▸ add_nonneg (mul_nonneg ht1 (Real.exp_nonneg _))
        (mul_nonneg hu ht2)), hdecomp]
      have h1 : (Real.exp (-u) - (1 - u)) * Real.exp (-v) ≤ ((σ_sq / P₁) * C) ^ 2 / 2 :=
        (mul_le_of_le_one_right ht1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))).trans
          ((by linarith [exp_neg_le_one_sub_add_sq_div_two' hu] :
            Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2).trans
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hu_le 2) (by norm_num)))
      have h2 : u * (1 - Real.exp (-v)) ≤ ((σ_sq / P₁) * C) * ((σ_sq / P₂) * A₁₂) :=
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-v)]) hu).trans
          (mul_le_mul hu_le hv_le hv (mul_nonneg (div_nonneg hσ.le hP₁.le) hC_nn))
      linarith [show ((σ_sq / P₁) * C) ^ 2 / 2 + ((σ_sq / P₁) * C) * ((σ_sq / P₂) * A₁₂) =
        (C ^ 2 / (2 * P₁ ^ 2) + C * A₁₂ / (P₁ * P₂)) * σ_sq ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left hint_bound (one_div_nonneg.mpr (mul_pos hP₂ hσ).le)).trans_eq
      (by dsimp [M]; field_simp [hP₁.ne', hP₂.ne', hσ.ne'])
  · rw [abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos hP₁ hP₂), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg hσ.le hP₂.le)))]

/-! ### General-$K$ Jacobian Matrix and Recursive Sequence $\hbar_{K, k}(x)$ -/

/-- Lower-triangular Jacobian matrix $\mathbf{J}$ of $x_k = \prod_{l=1}^k (1 + \gamma_l)^{N_l}$. -/
def outageJacobianMatrix (N : ℕ → ℝ) (x₀ : ℝ) {K : ℕ} (x : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i = j then (x i) ^ (1 / N i - 1) /
      (N i * (if _h : (i : ℕ) = 0 then x₀ else x ⟨(i : ℕ) - 1, by omega⟩) ^ (1 / N i))
    else if (j : ℕ) + 1 = (i : ℕ) then -((x i) ^ (1 / N i) / (N i * (x j) ^ (1 / N i + 1))) else 0
/-- Closed-form determinant of the lower-triangular Jacobian matrix `outageJacobianMatrix`. -/
theorem det_outageJacobianMatrix (N : ℕ → ℝ) (x₀ : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    (outageJacobianMatrix N x₀ x).det = ∏ k : Fin K, (x k) ^ (1 / N k - 1) /
      (N k * (if _h : (k : ℕ) = 0 then x₀ else x ⟨(k : ℕ) - 1, by omega⟩) ^ (1 / N k)) := by
  have hlt : (outageJacobianMatrix N x₀ x).IsLowerTriangular := fun i j hij ↦ by
    change (if i = j then _ else if (j : ℕ) + 1 = (i : ℕ) then _ else 0) = 0
    have h1 : i ≠ j := ne_of_lt hij
    have h2 : ¬((j : ℕ) + 1 = (i : ℕ)) := by have : (i : ℕ) < (j : ℕ) := hij; omega
    simp [h1, h2]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  exact Finset.prod_congr rfl fun k _ ↦ by change (if k = k then _ else _) = _; simp

/-- Auxiliary backward recursion for the coefficients $c_{k, i}$ indexed by `d = K - k`. -/
def hbarCoeffAux (b N : ℕ → ℝ) (K : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => N (K - 1) * (2 : ℝ) ^ (accumBits b K / N (K - 1))
  | 0, _ + 1 => 0
  | d + 1, 0 =>
      let k := K - (d + 1)
      (-1 : ℝ) ^ (d + 1) * (∏ i ∈ Finset.range (d + 2), N (K - 1 - i)) *
          (2 : ℝ) ^ (accumBits b k / N (k - 1)) + ∑ j ∈ Finset.range (d + 1),
        hbarCoeffAux b N K d j * (N (k + j) * N (k - 1) / (N (k + j) - N (k - 1))) *
          (2 : ℝ) ^ (accumBits b k / N (k - 1) - accumBits b k / N (k + j))
  | d + 1, j + 1 =>
      let k := K - (d + 1);
      -(N (k + j) * N (k - 1) / (N (k + j) - N (k - 1))) * hbarCoeffAux b N K d j
/-- Recursive coefficient $c_{k, i}$ appearing in the general-$K$ high-SNR outage expansion. -/
def hbarCoeff (b N : ℕ → ℝ) (K k i : ℕ) : ℝ := hbarCoeffAux b N K (K - k) i
/-- Unfolding lemma for `hbarCoeff`. -/
theorem hbarCoeff_def (b N : ℕ → ℝ) (K k i : ℕ) :
    hbarCoeff b N K k i = hbarCoeffAux b N K (K - k) i := rfl
/-- Terminal value `hbarCoeff b N K K 0 = N (K - 1) * 2 ^ (accumBits b K / N (K - 1))`. -/
@[simp] theorem hbarCoeff_self_zero (b N : ℕ → ℝ) (K : ℕ) :
    hbarCoeff b N K K 0 = N (K - 1) * (2 : ℝ) ^ (accumBits b K / N (K - 1)) := by
  simp [hbarCoeff, hbarCoeffAux]
/-- Stepwise recurrence for `hbarCoeff b N K k (j + 1)` when `k < K`. -/
theorem hbarCoeff_of_lt_succ (b N : ℕ → ℝ) {K k : ℕ} (hk : k < K) (j : ℕ) :
    hbarCoeff b N K k (j + 1) =
      -(N (k + j) * N (k - 1) / (N (k + j) - N (k - 1))) * hbarCoeff b N K (k + 1) j := by
  rw [hbarCoeff, hbarCoeff, show K - k = (K - (k + 1)) + 1 by omega, hbarCoeffAux,
    show K - ((K - (k + 1)) + 1) = k by omega]
/-- Base-term recurrence for `hbarCoeff b N K k 0` when `k < K`. -/
theorem hbarCoeff_of_lt_zero (b N : ℕ → ℝ) {K k : ℕ} (hk : k < K) :
    hbarCoeff b N K k 0 = (-1 : ℝ) ^ (K - k) * (∏ i ∈ Finset.range (K - k + 1), N (K - 1 - i)) *
        (2 : ℝ) ^ (accumBits b k / N (k - 1)) + ∑ j ∈ Finset.range (K - k),
      hbarCoeff b N K (k + 1) j * (N (k + j) * N (k - 1) / (N (k + j) - N (k - 1))) *
        (2 : ℝ) ^ (accumBits b k / N (k - 1) - accumBits b k / N (k + j)) := by
  have hd : K - k = (K - (k + 1)) + 1 := by omega
  rw [hbarCoeff, hd, hbarCoeffAux, show K - ((K - (k + 1)) + 1) = k by omega,
    show K - (k + 1) + 2 = K - k + 1 by omega, ← hd]; rfl

/-- Auxiliary backward-recursion definition of $\hbar_{K, k}(x)$ indexed by `d = K - k`. -/
def hbarAux (b N : ℕ → ℝ) (K : ℕ) : ℕ → ℝ → ℝ
  | 0, x => N (K - 1) * ((2 : ℝ) ^ (accumBits b K / N (K - 1)) - x ^ (1 / N (K - 1)))
  | d + 1, x =>
      let k := K - (d + 1);
      ∫ u in x..((2 : ℝ) ^ (accumBits b k)), u ^ (1 / N (k - 1) - 1 / N k - 1) * hbarAux b N K d u
/-- Recursive integral sequence $\hbar_{K, k}(x)$ for general-$K$ high-SNR outage analysis. -/
def hbar (b N : ℕ → ℝ) (K k : ℕ) (x : ℝ) : ℝ := hbarAux b N K (K - k) x
/-- Unfolding lemma for `hbar`. -/
theorem hbar_def (b N : ℕ → ℝ) (K k : ℕ) (x : ℝ) : hbar b N K k x = hbarAux b N K (K - k) x := rfl
/-- Terminal value of `hbar b N K K x` at the final round `k = K`. -/
@[simp] theorem hbar_self (b N : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    hbar b N K K x = N (K - 1) * ((2 : ℝ) ^ (accumBits b K / N (K - 1)) - x ^ (1 / N (K - 1))) := by
  simp [hbar, hbarAux]
/-- Integral recurrence for `hbar b N K k x` when `k < K`. -/
theorem hbar_of_lt (b N : ℕ → ℝ) {K k : ℕ} (hk : k < K) (x : ℝ) :
    hbar b N K k x = ∫ u in x..((2 : ℝ) ^ (accumBits b k)),
      u ^ (1 / N (k - 1) - 1 / N k - 1) * hbar b N K (k + 1) u := by
  dsimp only [hbar]
  rw [show K - k = (K - (k + 1)) + 1 by omega, hbarAux, show K - ((K - (k + 1)) + 1) = k by omega]
private def hbarClosedFormAux (b N : ℕ → ℝ) (K d : ℕ) (x : ℝ) : ℝ :=
  let k := K - d
  (-1 : ℝ) ^ (d + 1) * (∏ i ∈ Finset.range (d + 1), N (K - 1 - i)) * x ^ (1 / N (k - 1)) +
    ∑ i ∈ Finset.range (d + 1), hbarCoeffAux b N K d i * x ^ (1 / N (k - 1) - 1 / N (k + i - 1))
/-- Repaired closed-form expansion of $\hbar_{K, k}(x)$ with factor $\prod_{i=0}^{K-k} N_{K-i}$. -/
def hbarClosedForm (b N : ℕ → ℝ) (K k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (K - k + 1) * (∏ i ∈ Finset.range (K - k + 1), N (K - 1 - i)) * x ^ (1 / N (k - 1)) +
    ∑ i ∈ Finset.range (K - k + 1), hbarCoeff b N K k i * x ^ (1 / N (k - 1) - 1 / N (k + i - 1))
/-- Unfolding lemma for `hbarClosedForm`. -/
theorem hbarClosedForm_def (b N : ℕ → ℝ) (K k : ℕ) (x : ℝ) :
    hbarClosedForm b N K k x = (-1 : ℝ) ^ (K - k + 1) *
      (∏ i ∈ Finset.range (K - k + 1), N (K - 1 - i)) * x ^ (1 / N (k - 1)) +
      ∑ i ∈ Finset.range (K - k + 1),
        hbarCoeff b N K k i * x ^ (1 / N (k - 1) - 1 / N (k + i - 1)) := rfl
private theorem integral_rpow_of_pos {p a B : ℝ} (hp : p ≠ 0) (ha : 0 < a) (hB : 0 < B) :
    ∫ u in a..B, u ^ (p - 1) = (B ^ p - a ^ p) / p := by
  have h0 : (0 : ℝ) ∉ uIcc a B := fun h ↦ by have := lt_min ha hB; rw [uIcc] at h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by intro h; apply hp; linarith, h0⟩), sub_add_cancel]
private theorem intervalIntegrable_rpow_of_pos (r : ℝ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume a B :=
  (ContinuousOn.rpow_const ((by fun_prop : Continuous fun u : ℝ ↦ u).continuousOn) fun u hu ↦
    Or.inl (by have := lt_min ha hB; rw [uIcc] at hu; linarith [hu.1])).intervalIntegrable
private theorem hbarAux_eq_hbarClosedFormAux (b N : ℕ → ℝ) (K : ℕ) (hN : ∀ j < K, 0 < N j)
    (hdist : ∀ j < K, ∀ l < K, j ≠ l → N j ≠ N l) :
    ∀ d < K, ∀ x : ℝ, 0 < x → hbarAux b N K d x = hbarClosedFormAux b N K d x
  | 0, _, x, _ => by simp [hbarAux, hbarClosedFormAux, hbarCoeffAux]; ring
  | d + 1, hd, x, hx => by
      let k := K - (d + 1); let B : ℝ := (2 : ℝ) ^ (accumBits b k)
      have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _; have hKd : K - d = k + 1 := by omega
      have hKl : K - 1 - (d + 1) = k - 1 := (by omega); have hNk : 0 < N (k - 1) := hN _ (by omega)
      have hpj_ne : ∀ j ∈ Finset.range (d + 1), (1 / N (k - 1) - 1 / N (k + j) : ℝ) ≠ 0 := by
        intro j hj h0; rw [Finset.mem_range] at hj
        have h2 := congrArg (·⁻¹) (sub_eq_zero.mp h0); simp only [one_div, inv_inv] at h2
        exact hdist (k - 1) (by omega) (k + j) (by omega) (by omega) h2
      let C₀ : ℝ := (-1 : ℝ) ^ (d + 1) * (∏ i ∈ Finset.range (d + 1), N (K - 1 - i))
      have hcongr : ∫ u in x..B, u ^ (1 / N (k - 1) - 1 / N k - 1) * hbarAux b N K d u =
          ∫ u in x..B, (C₀ * u ^ (1 / N (k - 1) - 1) + ∑ j ∈ Finset.range (d + 1),
            hbarCoeffAux b N K d j * u ^ ((1 / N (k - 1) - 1 / N (k + j)) - 1)) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu_pos : 0 < u := by have := lt_min hx hB; rw [uIcc] at hu; linarith [hu.1]
        rw [hbarAux_eq_hbarClosedFormAux b N K hN hdist d (by omega) u hu_pos]
        dsimp [hbarClosedFormAux, C₀]; rw [hKd, Nat.add_sub_cancel, mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_comm (u ^ _), mul_assoc, ← Real.rpow_add hu_pos]; congr 2; ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show k + 1 + j - 1 = k + j by omega, mul_left_comm (u ^ _), ← Real.rpow_add hu_pos]
          congr 2; ring
      have hint_j : ∀ j ∈ Finset.range (d + 1), IntervalIntegrable
          (fun u : ℝ ↦ hbarCoeffAux b N K d j * u ^ ((1 / N (k - 1) - 1 / N (k + j)) - 1))
          volume x B := fun j _ ↦ (intervalIntegrable_rpow_of_pos _ hx hB).const_mul _
      have hint_sum : IntervalIntegrable (fun u : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
          hbarCoeffAux b N K d j * u ^ ((1 / N (k - 1) - 1 / N (k + j)) - 1)) volume x B := by
        convert IntervalIntegrable.sum (Finset.range (d + 1)) hint_j using 1; ext u; simp
      change ∫ u in x..B, u ^ (1 / N (k - 1) - 1 / N k - 1) * hbarAux b N K d u = _
      rw [hcongr, intervalIntegral.integral_add
          ((intervalIntegrable_rpow_of_pos _ hx hB).const_mul C₀) hint_sum,
        intervalIntegral.integral_const_mul, integral_rpow_of_pos (one_div_ne_zero hNk.ne') hx hB,
        intervalIntegral.integral_finsetSum hint_j]
      have hB_pow (r : ℝ) : B ^ r = (2 : ℝ) ^ (accumBits b k * r) := by
        dsimp [B]; rw [← Real.rpow_mul (by norm_num)]
      have hfirst : C₀ * ((B ^ (1 / N (k - 1)) - x ^ (1 / N (k - 1))) / (1 / N (k - 1))) =
          (-1 : ℝ) ^ (d + 1) * (∏ i ∈ Finset.range (d + 2), N (K - 1 - i)) *
            (2 : ℝ) ^ (accumBits b k / N (k - 1)) + (-1 : ℝ) ^ (d + 2) *
            (∏ i ∈ Finset.range (d + 2), N (K - 1 - i)) * x ^ (1 / N (k - 1)) := by
        rw [hB_pow, mul_one_div, div_div_eq_mul_div, div_one, Finset.prod_range_succ _ (d + 1),
          hKl]; dsimp [C₀]; ring
      have hterm_j : ∀ j ∈ Finset.range (d + 1),
          (∫ u in x..B, hbarCoeffAux b N K d j * u ^ ((1 / N (k - 1) - 1 / N (k + j)) - 1)) =
            hbarCoeffAux b N K d j * (N (k + j) * N (k - 1) / (N (k + j) - N (k - 1))) *
              (2 : ℝ) ^ (accumBits b k / N (k - 1) - accumBits b k / N (k + j)) +
            hbarCoeffAux b N K (d + 1) (j + 1) *
              x ^ (1 / N (k - 1) - 1 / N (k + (j + 1) - 1)) := fun j hj ↦ by
        rw [intervalIntegral.integral_const_mul, integral_rpow_of_pos (hpj_ne j hj) hx hB,
          Finset.mem_range] at *; have hNj : 0 < N (k + j) := hN (k + j) (by omega)
        have hne := sub_ne_zero.mpr (hdist (k + j) (by omega) (k - 1) (by omega) (by omega))
        have hinv : (1 / N (k - 1) - 1 / N (k + j))⁻¹ =
            N (k + j) * N (k - 1) / (N (k + j) - N (k - 1)) := by field_simp [hNk.ne', hNj.ne', hne]
        rw [hB_pow, show accumBits b k * (1 / N (k - 1) - 1 / N (k + j)) =
            accumBits b k / N (k - 1) - accumBits b k / N (k + j) by ring,
          div_eq_mul_inv, hinv, show k + (j + 1) - 1 = k + j by omega]; dsimp [hbarCoeffAux]
        change _ = _ + (-(N (k + j) * N (k - 1) / (N (k + j) - N (k - 1))) *
          hbarCoeffAux b N K d j) * x ^ (1 / N (k - 1) - 1 / N (k + j)); ring
      rw [Finset.sum_congr rfl hterm_j, Finset.sum_add_distrib, hfirst]; dsimp [hbarClosedFormAux]
      change _ = (-1 : ℝ) ^ (d + 2) * (∏ i ∈ Finset.range (d + 2), N (K - 1 - i)) *
          x ^ (1 / N (k - 1)) + ∑ i ∈ Finset.range (d + 2),
          hbarCoeffAux b N K (d + 1) i * x ^ (1 / N (k - 1) - 1 / N (k + i - 1))
      rw [Finset.sum_range_succ' _ (d + 1), show k + 0 - 1 = k - 1 by omega, sub_self,
        Real.rpow_zero, mul_one]; dsimp [hbarCoeffAux]; ring
/-- Closed-form identity `hbar b N K k x = hbarClosedForm b N K k x` ($1 \le k \le K$, $x > 0$). -/
theorem hbar_eq_hbarClosedForm (b N : ℕ → ℝ) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hN : ∀ j < K, 0 < N j) (hdist : ∀ j < K, ∀ l < K, j ≠ l → N j ≠ N l) {x : ℝ} (hx : 0 < x) :
    hbar b N K k x = hbarClosedForm b N K k x := by
  rw [hbar, hbarAux_eq_hbarClosedFormAux b N K hN hdist (K - k) (by omega) x hx, hbarClosedFormAux,
    show K - (K - k) = k by omega, hbarClosedForm]; rfl

/-! ### General-$K$ Fubini Bridge Between `outageVol` and $\hbar_{K, 1}(1)$ -/

private def tailSnrOutageSet (b N : ℕ → ℝ) (K d : ℕ) (x : ℝ) : Set (Fin (d + 1) → ℝ) :=
  let k := K - d
  {γ | (∀ j : Fin (d + 1), 0 < γ j) ∧ ∀ m : Fin (d + 1), Real.logb 2 x + (∑ j : Fin (d + 1),
    if (j : ℕ) ≤ (m : ℕ) then N (k - 1 + j) * Real.logb 2 (1 + γ j) else 0) < accumBits b (k + m)}
private theorem measurableSet_tailSnrOutageSet (b N : ℕ → ℝ) (K d : ℕ) (x : ℝ) :
    MeasurableSet (tailSnrOutageSet b N K d x) := by
  have hlog : Measurable (Real.logb 2) := by
    change Measurable fun t : ℝ ↦ Real.log t / Real.log 2; fun_prop
  simp only [tailSnrOutageSet, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (measurable_pi_apply j))
    (MeasurableSet.iInter fun m ↦ measurableSet_lt (measurable_const.add
      (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)) measurable_const)
  by_cases hjm : (j : ℕ) ≤ (m : ℕ)
  · simp only [ite_eq_left hjm]
    exact measurable_const.mul (hlog.comp (measurable_const.add (measurable_pi_apply j)))
  · simp only [ite_eq_right hjm]; exact measurable_const
private theorem continuousOn_hbarAux (b N : ℕ → ℝ) (K : ℕ) :
    ∀ d < K, ContinuousOn (hbarAux b N K d) (Ioi 0)
  | 0, _ => (continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
      fun u (hu : 0 < u) ↦ Or.inl hu.ne')).const_mul _
  | d + 1, hd => by
      let k := K - (d + 1); let B : ℝ := (2 : ℝ) ^ (accumBits b k)
      have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
      let g : ℝ → ℝ := fun u ↦ u ^ (1 / N (k - 1) - 1 / N k - 1) * hbarAux b N K d u
      have hg : ContinuousOn g (Ioi 0) :=
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : 0 < u) ↦ Or.inl hu.ne').mul
          (continuousOn_hbarAux b N K d (by omega))
      intro x (hx : 0 < x); exact (intervalIntegral.integral_hasDerivAt_left
        (hg.mono fun u hu ↦ lt_of_lt_of_le (lt_min hx hB)
          (by rw [uIcc] at hu; exact hu.1)).intervalIntegrable
        (hg.stronglyMeasurableAtFilter isOpen_Ioi x hx)
        (hg.continuousAt (isOpen_Ioi.mem_nhds hx))).continuousAt.continuousWithinAt
private theorem hbarAux_nonneg (b N : ℕ → ℝ) (K : ℕ)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) :
    ∀ d < K, ∀ x : ℝ, 0 < x → x ≤ (2 : ℝ) ^ (accumBits b (K - d)) → 0 ≤ hbarAux b N K d x
  | 0, _, x, hx, hle => by
      have hNK : 0 < N (K - 1) := hN (K - 1) (by omega); rw [hbarAux, Nat.sub_zero] at *
      have h1 := Real.rpow_le_rpow hx.le hle (one_div_nonneg.mpr hNK.le)
      rw [← Real.rpow_mul (by norm_num), mul_one_div] at h1
      exact mul_nonneg hNK.le (sub_nonneg.mpr h1)
  | d + 1, _, x, hx, hle => by
      let k : ℕ := K - (d + 1); have hKd : K - d = k + 1 := by omega
      change 0 ≤ ∫ u in x..((2 : ℝ) ^ (accumBits b k)),
        u ^ (1 / N (k - 1) - 1 / N k - 1) * hbarAux b N K d u
      exact intervalIntegral.integral_nonneg hle fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (hx.trans_le hu.1).le _)
          (hbarAux_nonneg b N K hN hb d (by omega) u (hx.trans_le hu.1) (hu.2.trans (by
            rw [hKd]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (accumBits_le_accumBits (by omega) fun l hl ↦ hb l (by omega)))))
private theorem piFinSuccAbove_symm_zero_apply {d : ℕ} (γ₀ : ℝ) (y : Fin (d + 1) → ℝ)
    (i : Fin (d + 2)) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm (γ₀, y)) i =
      Fin.cons (α := fun _ : Fin (d + 2) ↦ ℝ) γ₀ y i := by
  change Fin.insertNth (α := fun _ : Fin (d + 2) ↦ ℝ) 0 γ₀ y i =
    Fin.cons (α := fun _ : Fin (d + 2) ↦ ℝ) γ₀ y i; rw [Fin.insertNth_zero]; rfl
private theorem logb_add_mul_logb_lt_iff {x γ M A : ℝ}
    (hx : 0 < x) (h1γ : 0 < 1 + γ) (hM : 0 < M) :
    Real.logb 2 x + M * Real.logb 2 (1 + γ) < A ↔ γ < ((2 : ℝ) ^ A / x) ^ (1 / M) - 1 := by
  have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) _; have hdiv := div_pos h2A hx
  have hiff1 : Real.logb 2 x + M * Real.logb 2 (1 + γ) < A ↔
      Real.logb 2 (1 + γ) < (A - Real.logb 2 x) / M := by
    rw [lt_div_iff₀' hM]; constructor <;> intro h <;> linarith
  have hlog_eq : (A - Real.logb 2 x) / M = Real.logb 2 (((2 : ℝ) ^ A / x) ^ (1 / M)) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hdiv, Real.logb_div h2A.ne' hx.ne',
      Real.logb_rpow (by norm_num) (by norm_num)]; ring
  rw [hiff1, hlog_eq, lt_sub_iff_add_lt']
  exact Real.logb_lt_logb_iff (by norm_num) h1γ (Real.rpow_pos_of_pos hdiv _)
private theorem mul_one_add_rpow_le {x B M γ : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hM : 0 < M) (h1γ : 0 ≤ 1 + γ) (hγ : γ ≤ (B / x) ^ (1 / M) - 1) :
    x * (1 + γ) ^ M ≤ B := by
  have hpow := Real.rpow_le_rpow h1γ (by linarith : 1 + γ ≤ (B / x) ^ (1 / M)) hM.le
  rw [← Real.rpow_mul (div_pos hB hx).le, one_div_mul_cancel hM.ne', Real.rpow_one] at hpow
  exact (le_div_iff₀' hx).mp hpow
private theorem tailSnrOutageSet_volume_eq (b N : ℕ → ℝ) (K : ℕ)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) :
    ∀ d < K, ∀ x : ℝ, 0 < x → x ≤ (2 : ℝ) ^ (accumBits b (K - d)) →
      volume (tailSnrOutageSet b N K d x) =
        ENNReal.ofReal ((∏ i ∈ Finset.range (d + 1), (N (K - 1 - i))⁻¹) *
          x ^ (-(1 / N (K - d - 1))) * hbarAux b N K d x)
  | 0, _, x, hx, _ => by
      have hNK : 0 < N (K - 1) := hN (K - 1) (by omega)
      have hset : tailSnrOutageSet b N K 0 x = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
          Ioo 0 (((2 : ℝ) ^ (accumBits b K) / x) ^ (1 / N (K - 1)) - 1) := by
        ext γ; change ((∀ j : Fin 1, 0 < γ j) ∧ ∀ m : Fin 1, Real.logb 2 x + (∑ j : Fin 1,
          if (j : ℕ) ≤ (m : ℕ) then N (K - 0 - 1 + j) * Real.logb 2 (1 + γ j) else 0) <
          accumBits b (K - 0 + m)) ↔
          γ 0 ∈ Ioo 0 (((2 : ℝ) ^ (accumBits b K) / x) ^ (1 / N (K - 1)) - 1)
        simp only [Nat.sub_zero, Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
          Fin.val_zero, le_refl, ite_true, Finset.sum_singleton, add_zero, mem_Ioo]
        exact and_congr_right fun hγ ↦ logb_add_mul_logb_lt_iff hx (by linarith) hNK
      have hvol_pre : volume (tailSnrOutageSet b N K 0 x) =
          volume (Ioo (0 : ℝ) (((2 : ℝ) ^ (accumBits b K) / x) ^ (1 / N (K - 1)) - 1)) := by
        rw [hset]; exact (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
          measurableSet_Ioo.nullMeasurableSet
      rw [hvol_pre, Real.volume_Ioo, sub_zero]; congr 1
      rw [Finset.range_one, Finset.prod_singleton, Nat.sub_zero, hbarAux, Nat.sub_zero,
        Real.div_rpow (Real.rpow_nonneg (by norm_num) _) hx.le, ← Real.rpow_mul (by norm_num),
        Real.rpow_neg hx.le]; field_simp [hNK.ne', (Real.rpow_pos_of_pos hx _).ne']
  | d + 1, hd, x, hx, hle => by
      let k : ℕ := K - (d + 1); have hKd : K - d = k + 1 := by omega
      have hKl : K - 1 - (d + 1) = k - 1 := (by omega); have hNk : 0 < N (k - 1) := hN _ (by omega)
      let B := (2 : ℝ) ^ (accumBits b k); have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
      have hB_le : B ≤ (2 : ℝ) ^ (accumBits b (K - d)) := by
        dsimp [B]; rw [hKd]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (accumBits_le_accumBits (by omega) fun l hl ↦ hb l (by omega))
      let T : ℝ := (B / x) ^ (1 / N (k - 1)) - 1
      have hT_nn : 0 ≤ T := by
        dsimp [T]; linarith [Real.one_le_rpow ((one_le_div hx).mpr hle) (one_div_nonneg.mpr hNk.le)]
      let u_of : ℝ → ℝ := fun γ₀ ↦ x * (1 + γ₀) ^ (N (k - 1))
      let S_prod : Set (ℝ × (Fin (d + 1) → ℝ)) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).symm ⁻¹'
          tailSnrOutageSet b N K (d + 1) x
      have hmeas_Sp : MeasurableSet S_prod :=
        (measurableSet_tailSnrOutageSet b N K (d + 1) x).preimage (MeasurableEquiv.measurable _)
      have hvol_eq : volume (tailSnrOutageSet b N K (d + 1) x) =
          (volume.prod (volume : Measure (Fin (d + 1) → ℝ))) S_prod := by
        rw [show tailSnrOutageSet b N K (d + 1) x =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0) ⁻¹' S_prod
          by ext; simp [S_prod] ]
        exact (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) 0).measure_preimage
          hmeas_Sp.nullMeasurableSet
      let P_tail : ℝ := ∏ i ∈ Finset.range (d + 1), (N (K - 1 - i))⁻¹
      let g_γ : ℝ → ℝ := fun γ₀ ↦ P_tail * (u_of γ₀) ^ (-(1 / N k)) * hbarAux b N K d (u_of γ₀)
      let f : ℝ → ℝ := (Ioo 0 T).indicator g_γ
      have hu_in : ∀ γ₀ ∈ Ioo 0 T, 0 < u_of γ₀ ∧ u_of γ₀ ≤ (2 : ℝ) ^ (accumBits b (K - d)) :=
        fun γ₀ hγ₀ ↦ ⟨mul_pos hx (Real.rpow_pos_of_pos (by linarith [hγ₀.1]) _),
          (mul_one_add_rpow_le hx hB hNk (by linarith [hγ₀.1]) hγ₀.2.le).trans hB_le⟩
      have hslice : ∀ γ₀ : ℝ,
          volume ((fun y : Fin (d + 1) → ℝ ↦ (γ₀, y)) ⁻¹' S_prod) = ENNReal.ofReal (f γ₀) := by
        intro γ₀; have hsum_zero : ∀ y : Fin (d + 1) → ℝ, (∑ j : Fin (d + 2), if (j : ℕ) ≤ 0 then
            N (k - 1 + j) * Real.logb 2 (1 + Fin.cons (α := fun _ ↦ ℝ) γ₀ y j) else 0) =
            N (k - 1) * Real.logb 2 (1 + γ₀) := fun y ↦ by rw [Fin.sum_univ_succ]; simp
        have hsum_succ : ∀ (y : Fin (d + 1) → ℝ) (m : Fin (d + 1)),
            (∑ j : Fin (d + 2), if (j : ℕ) ≤ (m : ℕ) + 1 then
              N (k - 1 + j) * Real.logb 2 (1 + Fin.cons (α := fun _ ↦ ℝ) γ₀ y j) else 0) =
              N (k - 1) * Real.logb 2 (1 + γ₀) + ∑ j : Fin (d + 1), if (j : ℕ) ≤ (m : ℕ) then
                N (k + j) * Real.logb 2 (1 + y j) else 0 := fun y m ↦ by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
            Nat.zero_le, ite_true, add_zero, Fin.val_succ, Nat.succ_le_succ_iff]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjm : (j : ℕ) ≤ (m : ℕ)
          · simp only [ite_eq_left hjm, show k - 1 + ((j : ℕ) + 1) = k + (j : ℕ) by omega]
          · simp only [ite_eq_right hjm]
        by_cases hγ₀ : γ₀ ∈ Ioo 0 T
        · have hpre : (fun y : Fin (d + 1) → ℝ ↦ (γ₀, y)) ⁻¹' S_prod =
              tailSnrOutageSet b N K d (u_of γ₀) := by
            ext y; simp only [S_prod, tailSnrOutageSet, mem_preimage, mem_ofPred_eq,
              piFinSuccAbove_symm_zero_apply]
            have hlog_u : Real.logb 2 (u_of γ₀) =
                Real.logb 2 x + N (k - 1) * Real.logb 2 (1 + γ₀) := by
              dsimp [u_of]; rw [Real.logb_mul hx.ne' (Real.rpow_pos_of_pos (by linarith [hγ₀.1])
                _).ne', Real.logb_rpow_eq_mul_logb_of_pos (by linarith [hγ₀.1])]
            have hm0 : Real.logb 2 x + N (k - 1) * Real.logb 2 (1 + γ₀) < accumBits b k :=
              (logb_add_mul_logb_lt_iff hx (by linarith [hγ₀.1]) hNk).mpr hγ₀.2
            refine and_congr (by rw [Fin.forall_fin_succ]; simp [hγ₀.1]) ?_
            rw [Fin.forall_fin_succ]; simp only [show K - (d + 1) = k from rfl, hKd,
              Nat.add_sub_cancel, Fin.val_zero, add_zero, hsum_zero y, hm0, true_and, Fin.val_succ]
            exact forall_congr' fun m ↦ by
              rw [hsum_succ y m, ← add_assoc, ← hlog_u,
                show k + ((m : ℕ) + 1) = k + 1 + (m : ℕ) by omega]
          rw [hpre, tailSnrOutageSet_volume_eq b N K hN hb d (by omega) (u_of γ₀)
            (hu_in γ₀ hγ₀).1 (hu_in γ₀ hγ₀).2]
          dsimp [f, g_γ, P_tail]; rw [indicator_of_mem hγ₀, hKd, Nat.add_sub_cancel]
        · have hpre : (fun y : Fin (d + 1) → ℝ ↦ (γ₀, y)) ⁻¹' S_prod = ∅ := by
            ext y; simp only [S_prod, tailSnrOutageSet, mem_preimage, mem_ofPred_eq,
              piFinSuccAbove_symm_zero_apply, mem_empty_iff_false, iff_false, not_and]
            intro hpos hineq; have hγ₀_pos : 0 < γ₀ := by simpa using hpos 0
            have hm0 := hineq 0
            rw [show K - (d + 1) = k from rfl, Fin.val_zero, add_zero, hsum_zero y] at hm0
            exact hγ₀ ⟨hγ₀_pos, (logb_add_mul_logb_lt_iff hx (by linarith) hNk).mp hm0⟩
          rw [hpre, measure_empty]; dsimp [f]; rw [indicator_of_notMem hγ₀, ENNReal.ofReal_zero]
      have hu_cont : ContinuousOn u_of (Icc 0 T) := ContinuousOn.const_mul (ContinuousOn.rpow_const
        ((by fun_prop : Continuous fun γ₀ : ℝ ↦ 1 + γ₀).continuousOn)
        fun γ₀ hγ₀ ↦ Or.inl (by linarith [hγ₀.1])) x
      have hu_maps : MapsTo u_of (Icc 0 T) (Ioi 0) := fun γ₀ hγ₀ ↦
        mul_pos hx (Real.rpow_pos_of_pos (by linarith [hγ₀.1]) _)
      have hg_cont : ContinuousOn g_γ (Icc 0 T) :=
        (ContinuousOn.const_mul (ContinuousOn.rpow_const hu_cont fun γ₀ hγ₀ ↦
          Or.inl (hu_maps hγ₀).ne') P_tail).mul
          ((continuousOn_hbarAux b N K d (by omega)).comp hu_cont hu_maps)
      have hf_nn (γ₀ : ℝ) : 0 ≤ f γ₀ := by
        dsimp [f, g_γ]; by_cases hγ₀ : γ₀ ∈ Ioo 0 T
        · rw [indicator_of_mem hγ₀]
          exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i hi ↦ inv_nonneg.mpr
            (hN (K - 1 - i) (by rw [Finset.mem_range] at hi; omega)).le)
            (Real.rpow_nonneg (hu_in γ₀ hγ₀).1.le _))
            (hbarAux_nonneg b N K hN hb d (by omega) (u_of γ₀) (hu_in γ₀ hγ₀).1 (hu_in γ₀ hγ₀).2)
        · rw [indicator_of_notMem hγ₀]
      have hf_int : Integrable f volume := (integrable_indicator_iff measurableSet_Ioo).mpr
        (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      rw [hvol_eq, Measure.prod_apply hmeas_Sp]; simp_rw [hslice]
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]; congr 1
      rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hT_nn]
      let φ : ℝ → ℝ := fun u ↦ (u / x) ^ (1 / N (k - 1)) - 1
      let φ' : ℝ → ℝ := fun u ↦ (N (k - 1))⁻¹ * x ^ (-(1 / N (k - 1))) * u ^ (1 / N (k - 1) - 1)
      have hφ_deriv : ∀ u ∈ uIcc x B, HasDerivAt φ (φ' u) u := fun u hu ↦ by
        rw [uIcc_of_le hle] at hu; have hu_pos : 0 < u := hx.trans_le hu.1
        convert (((hasDerivAt_id' u).div_const x).rpow_const (p := 1 / N (k - 1))
          (Or.inl (div_pos hu_pos hx).ne')).sub_const 1 using 1
        dsimp [φ']; rw [one_div, Real.div_rpow hu_pos.le hx.le, Real.rpow_sub hx, Real.rpow_one,
          Real.rpow_neg hx.le]; field_simp [hNk.ne', hx.ne', (Real.rpow_pos_of_pos hx _).ne']
      have hφ'_cont : ContinuousOn φ' (uIcc x B) := by
        rw [uIcc_of_le hle]; exact ContinuousOn.const_mul (ContinuousOn.rpow_const
          ((by fun_prop : Continuous fun u : ℝ ↦ u).continuousOn)
          fun u (hu : u ∈ Icc x B) ↦ Or.inl (hx.trans_le hu.1).ne') _
      have hφ_maps : φ '' [[x, B]] ⊆ Icc 0 T := by
        rintro _ ⟨u, hu, rfl⟩; rw [uIcc_of_le hle] at hu; dsimp [φ, T]
        exact ⟨sub_nonneg.mpr (Real.one_le_rpow ((one_le_div hx).mpr hu.1)
          (one_div_nonneg.mpr hNk.le)), sub_le_sub_right (Real.rpow_le_rpow
            (div_pos (hx.trans_le hu.1) hx).le (div_le_div_of_nonneg_right hu.2 hx.le)
            (one_div_nonneg.mpr hNk.le)) 1⟩
      have hsubst :=
        intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont (hg_cont.mono hφ_maps)
      rw [show φ x = 0 by dsimp [φ]; rw [div_self hx.ne', Real.one_rpow, sub_self] ] at hsubst
      rw [← hsubst, Finset.prod_range_succ _ (d + 1), hKl]
      change ∫ u in x..B, g_γ (φ u) * φ' u = (P_tail * (N (k - 1))⁻¹) * x ^ (-(1 / N (k - 1))) *
        ∫ u in x..B, u ^ (1 / N (k - 1) - 1 / N k - 1) * hbarAux b N K d u
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hle] at hu; have hu_pos : 0 < u := hx.trans_le hu.1
      have hu_eq : u_of (φ u) = u := by
        dsimp [u_of, φ]; rw [show 1 + ((u / x) ^ (1 / N (k - 1)) - 1) = (u / x) ^ (1 / N (k - 1))
          by ring, ← Real.rpow_mul (div_pos hu_pos hx).le, one_div_mul_cancel hNk.ne',
          Real.rpow_one, mul_div_cancel₀ u hx.ne']
      dsimp [g_γ, φ']; rw [hu_eq]; have hpow : u ^ (-(1 / N k)) * u ^ (1 / N (k - 1) - 1) =
          u ^ (1 / N (k - 1) - 1 / N k - 1) := by rw [← Real.rpow_add hu_pos]; congr 1; ring
      linear_combination P_tail * (N (k - 1))⁻¹ * x ^ (-(1 / N (k - 1))) *
        hbarAux b N K d u * hpow

/-- General-$K$ Fubini/substitution bridge expressing `outageVol b N K` via `hbar b N K 1 1`. -/
theorem outageVol_eq_inv_prod_mul_hbar {b N : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) :
    outageVol b N K = (∏ l ∈ Finset.range K, (N l)⁻¹) * hbar b N K 1 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (accumBits b (d + 1 - d)) := by
    rw [Nat.add_sub_cancel_left, accumBits_one]
    exact Real.one_le_rpow (by norm_num) (hb 0 d.succ_pos)
  have hset : snrOutageSet b N (d + 1) = tailSnrOutageSet b N (d + 1) d 1 := by
    ext γ; simp only [mem_snrOutageSet_iff, tailSnrOutageSet, Nat.add_sub_cancel_left,
      Real.logb_one, zero_add, Nat.sub_self, mem_ofPred_eq]
    exact and_congr_right fun _ ↦ forall_congr' fun m ↦ by rw [show 1 + (m : ℕ) = m + 1 by omega]
  rw [outageVol_def, hset,
    tailSnrOutageSet_volume_eq b N (d + 1) hN hb d (Nat.lt_succ_self d) 1 zero_lt_one h1le,
    Finset.prod_range_reflect (fun l ↦ (N l)⁻¹) (d + 1), Real.one_rpow, mul_one,
    ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg fun l hl ↦
      inv_nonneg.mpr (hN l (Finset.mem_range.mp hl)).le)
      (hbarAux_nonneg b N (d + 1) hN hb d (Nat.lt_succ_self d) 1 zero_lt_one h1le)),
    hbar_def, Nat.add_sub_cancel]
/-- Multiplicative form `hbar b N K 1 1 = (∏ l ∈ Finset.range K, N l) * outageVol b N K`. -/
theorem hbar_eq_prod_mul_outageVol {b N : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) :
    hbar b N K 1 1 = (∏ l ∈ Finset.range K, N l) * outageVol b N K := by
  rw [outageVol_eq_inv_prod_mul_hbar hK hN hb, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun l hl ↦ mul_inv_cancel₀ (hN l (Finset.mem_range.mp hl)).ne', one_mul]
/-- Single-round consistency `hbar b N 1 1 1 = N 0 * outageVol b N 1`. -/
theorem hbar_one_eq_mul_outageVol_one {b N : ℕ → ℝ} (hN0 : 0 < N 0) (hb0 : 0 ≤ b 0) :
    hbar b N 1 1 1 = N 0 * outageVol b N 1 := by
  rw [hbar_self, accumBits_one, Real.one_rpow, outageVol_one hN0 hb0]
/-- Two-round consistency `hbar b N 2 1 1 = N 0 * N 1 * outageVol b N 2`. -/
theorem hbar_two_eq_mul_outageVol_two {b N : ℕ → ℝ}
    (hN0 : 0 < N 0) (hN1 : 0 < N 1) (hb0 : 0 ≤ b 0) (hb1 : 0 ≤ b 1) :
    hbar b N 2 1 1 = N 0 * N 1 * outageVol b N 2 := by
  have hN : ∀ l < 2, 0 < N l := fun l hl ↦ by interval_cases l <;> assumption
  have hb : ∀ l < 2, 0 ≤ b l := fun l hl ↦ by interval_cases l <;> assumption
  rw [hbar_eq_prod_mul_outageVol (by decide) hN hb, Finset.prod_range_succ, Finset.prod_range_one]
/-- General-$K$ asymptotic outage probability expressed via $\hbar_{K, 1}(1)$. -/
theorem asympOutageProb_eq_prod_mul_hbar {b N P : ℕ → ℝ} (σ_sq : ℝ) {K : ℕ}
    (hK : 1 ≤ K) (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) :
    asympOutageProb b N P σ_sq K =
      (∏ l ∈ Finset.range K, σ_sq / (N l * P l)) * hbar b N K 1 1 := by
  rw [asympOutageProb_def, outageVol_eq_inv_prod_mul_hbar hK hN hb, ← mul_assoc,
    ← Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun l _ ↦ by ring
/-- General-$K$ asymptotic outage probability expressed via `hbarClosedForm b N K 1 1`. -/
theorem asympOutageProb_eq_prod_mul_hbarClosedForm {b N P : ℕ → ℝ} (σ_sq : ℝ) {K : ℕ}
    (hK : 1 ≤ K) (hN : ∀ l < K, 0 < N l)
    (hdist : ∀ j < K, ∀ l < K, j ≠ l → N j ≠ N l) (hb : ∀ l < K, 0 ≤ b l) :
    asympOutageProb b N P σ_sq K =
      (∏ l ∈ Finset.range K, σ_sq / (N l * P l)) * hbarClosedForm b N K 1 1 := by
  rw [asympOutageProb_eq_prod_mul_hbar σ_sq hK hN hb,
    hbar_eq_hbarClosedForm b N le_rfl hK hN hdist zero_lt_one]

/-! ### General-$K$ High-SNR Sandwich Bounds and Asymptotic Ratio Limits -/

/-- Upper bound `g l < (σ_sq / P l) * (2 ^ (accumBits b K / N l) - 1)` on `outageEvent`. -/
theorem outageEvent_gain_lt {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq)
    {g : Fin K → ℝ} (hg : g ∈ outageEvent b N P σ_sq K) (l : Fin K) :
    g l < (σ_sq / P l) * ((2 : ℝ) ^ (accumBits b K / N l) - 1) := by
  rw [mem_outageEvent_iff] at hg
  rw [← roundMutualInfo_roundSNR_lt_iff (hN l l.isLt) (hP l l.isLt) hσ (hg.1 l)]
  have hsingle : roundMutualInfo (N l) (roundSNR (P l) σ_sq (g l)) ≤
      ∑ i : Fin K, if (i : ℕ) ≤ (l : ℕ) then
        roundMutualInfo (N i) (roundSNR (P i) σ_sq (g i)) else 0 := by
    simpa using Finset.single_le_sum (f := fun i : Fin K ↦
      if (i : ℕ) ≤ (l : ℕ) then roundMutualInfo (N i) (roundSNR (P i) σ_sq (g i)) else 0)
      (fun i _ ↦ by
        split_ifs
        exacts [roundMutualInfo_nonneg (hN i i.isLt).le
          (roundSNR_nonneg (hP i i.isLt).le hσ.le (hg.1 i)), le_rfl]) (Finset.mem_univ l)
  exact hsingle.trans_lt ((hg.2 l).trans_le (accumBits_le_accumBits (Nat.succ_le_of_lt l.isLt) hb))
private theorem map_volume_pi_mul_left {K : ℕ} (c : Fin K → ℝ) (hc : ∀ l : Fin K, 0 < c l) :
    (volume : Measure (Fin K → ℝ)).map (fun g l ↦ c l * g l) =
      ENNReal.ofReal (∏ l : Fin K, (c l)⁻¹) • (volume : Measure (Fin K → ℝ)) := by
  let P_c : ℝ := ∏ l : Fin K, c l; let P_inv : ℝ := ∏ l : Fin K, (c l)⁻¹
  have hmul_one : ENNReal.ofReal P_inv * ENNReal.ofReal P_c = 1 := by
    rw [← ENNReal.ofReal_mul (Finset.prod_pos fun l _ ↦ inv_pos.mpr (hc l)).le,
      ← Finset.prod_mul_distrib]; simp [inv_mul_cancel₀ (hc _).ne']
  have hΨ_meas : Measurable (fun (g : Fin K → ℝ) (l : Fin K) ↦ c l * g l) := by fun_prop
  have h_eq : ENNReal.ofReal P_c • (volume : Measure (Fin K → ℝ)).map (fun g l ↦ c l * g l) =
      (volume : Measure (Fin K → ℝ)) := by
    rw [volume_pi]
    refine (Measure.pi_eq (μ := fun _ : Fin K ↦ (volume : Measure ℝ)) fun s hs ↦ ?_).symm
    have hpre : (fun (g : Fin K → ℝ) (l : Fin K) ↦ c l * g l) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun l : Fin K ↦ (c l * ·) ⁻¹' s l) := by ext g; simp
    rw [smul_apply, Measure.map_apply hΨ_meas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
      smul_eq_mul]
    have hprod : (∏ i : Fin K, volume ((c i * ·) ⁻¹' s i)) =
        ENNReal.ofReal P_inv * ∏ i : Fin K, volume (s i) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ inv_nonneg.mpr (hc l).le),
        ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← Measure.map_apply (measurable_const_mul (c l)) (hs l),
        Real.map_volume_mul_left (hc l).ne', smul_apply, smul_eq_mul,
        abs_of_pos (inv_pos.mpr (hc l))]
    rw [hprod, ← mul_assoc, mul_comm (ENNReal.ofReal P_c), hmul_one, one_mul]
  rw [← one_smul ℝ≥0∞ ((volume : Measure (Fin K → ℝ)).map _), ← hmul_one, mul_smul, h_eq]
/-- The Lebesgue volume of `outageEvent b N P σ_sq K` equals `asympOutageProb b N P σ_sq K`. -/
theorem volume_outageEvent_eq_asympOutageProb {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) :
    (volume (outageEvent b N P σ_sq K)).toReal = asympOutageProb b N P σ_sq K := by
  let c (l : Fin K) : ℝ := P l / σ_sq; have hc (l : Fin K) : 0 < c l := div_pos (hP l l.isLt) hσ
  let Ψ (g : Fin K → ℝ) (l : Fin K) : ℝ := c l * g l; have hΨ_meas : Measurable Ψ := by fun_prop
  have hsub1 : Ψ ⁻¹' snrOutageSet b N K ⊆ outageEvent b N P σ_sq K := fun g hg ↦ by
    rw [mem_preimage, mem_snrOutageSet_iff] at hg; rw [mem_outageEvent_iff]
    refine ⟨fun l ↦ nonneg_of_mul_nonneg_right (hg.1 l).le (hc l), fun m ↦ ?_⟩
    convert hg.2 m using 2 with l; rw [roundMutualInfo_def, roundSNR_eq_const_mul]
  have hsub2 : outageEvent b N P σ_sq K ⊆
      Ψ ⁻¹' snrOutageSet b N K ∪ ⋃ l : Fin K, {g : Fin K → ℝ | g l = 0} := fun g hg ↦ by
    rw [mem_outageEvent_iff] at hg; by_cases hpos : ∀ l : Fin K, 0 < g l
    · left; rw [mem_preimage, mem_snrOutageSet_iff]
      refine ⟨fun l ↦ mul_pos (hc l) (hpos l), fun m ↦ ?_⟩
      convert hg.2 m using 2 with l; rw [roundMutualInfo_def, roundSNR_eq_const_mul]
    · right; push Not at hpos; obtain ⟨l, hl⟩ := hpos
      exact mem_iUnion.mpr ⟨l, le_antisymm hl (hg.1 l)⟩
  have hvol_eq : volume (outageEvent b N P σ_sq K) = volume (Ψ ⁻¹' snrOutageSet b N K) :=
    le_antisymm (((measure_mono hsub2).trans (measure_union_le _ _)).trans_eq (by
      rw [measure_iUnion_null (fun l ↦ by rw [volume_pi]; exact Measure.pi_hyperplane _ l 0),
        add_zero])) (measure_mono hsub1)
  rw [hvol_eq, (Measure.map_apply hΨ_meas (measurableSet_snrOutageSet b N K)).symm,
    map_volume_pi_mul_left c hc, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun l _ ↦ inv_nonneg.mpr (hc l).le),
    asympOutageProb_def, outageVol_def]
  congr 1; rw [← Fin.prod_univ_eq_prod_range (fun l ↦ σ_sq / P l)]
  exact Finset.prod_congr rfl fun l _ ↦ inv_div (P l) σ_sq
private theorem volume_outageEvent_lt_top {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) :
    volume (outageEvent b N P σ_sq K) < ⊤ := by
  have hsub : outageEvent b N P σ_sq K ⊆ Set.pi Set.univ
      (fun l : Fin K ↦ Ico 0 ((σ_sq / P l) * ((2 : ℝ) ^ (accumBits b K / N l) - 1))) :=
    fun g hg l _ ↦
      ⟨(mem_outageEvent_iff b N P σ_sq K g).mp hg |>.1 l, outageEvent_gain_lt hN hb hP hσ hg l⟩
  exact (measure_mono hsub).trans_lt (by
    rw [volume_pi_pi]; exact ENNReal.prod_lt_top fun l _ ↦ by simp [Real.volume_Ico])
private theorem integrableOn_prod_exp_neg_outageEvent {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) :
    IntegrableOn (fun g : Fin K → ℝ ↦ ∏ l : Fin K, Real.exp (-g l))
      (outageEvent b N P σ_sq K) := by
  refine IntegrableOn.of_bound (volume_outageEvent_lt_top hN hb hP hσ)
    (Finset.measurable_prod Finset.univ fun l _ ↦
      (measurable_pi_apply l).neg.exp).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_outageEvent b N P σ_sq K)] with g hg
  rw [mem_outageEvent_iff] at hg; rw [← Real.exp_sum, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun l _ ↦ neg_nonpos.mpr (hg.1 l))
/-- General-$K$ upper bound: `pOut b N P σ_sq K ≤ asympOutageProb b N P σ_sq K`. -/
theorem pOut_le_asympOutageProb {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) :
    pOut b N P σ_sq K ≤ asympOutageProb b N P σ_sq K := by
  have hvol_int : (volume (outageEvent b N P σ_sq K)).toReal =
      ∫ _ in outageEvent b N P σ_sq K, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [pOut_eq_setIntegral_exp, ← volume_outageEvent_eq_asympOutageProb hP hσ, hvol_int]
  refine setIntegral_mono_on (integrableOn_prod_exp_neg_outageEvent hN hb hP hσ)
    (integrableOn_const (volume_outageEvent_lt_top hN hb hP hσ).ne)
    (measurableSet_outageEvent b N P σ_sq K) fun g hg ↦ ?_
  rw [mem_outageEvent_iff] at hg; rw [← Real.exp_sum]
  exact Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun l _ ↦ neg_nonpos.mpr (hg.1 l))
/-- General-$K$ lower sandwich bound on `pOut b N P σ_sq K` via `asympOutageProb b N P σ_sq K`. -/
theorem asympOutageProb_mul_exp_le_pOut {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ}
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P l) (hσ : 0 < σ_sq) :
    Real.exp (-∑ l ∈ Finset.range K, (σ_sq / P l) * ((2 : ℝ) ^ (accumBits b K / N l) - 1)) *
        asympOutageProb b N P σ_sq K ≤ pOut b N P σ_sq K := by
  let C := Real.exp (-∑ l ∈ Finset.range K, (σ_sq / P l) * ((2 : ℝ) ^ (accumBits b K / N l) - 1))
  have hvol_int : C * (volume (outageEvent b N P σ_sq K)).toReal =
      ∫ _ in outageEvent b N P σ_sq K, C := by
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  rw [pOut_eq_setIntegral_exp, ← volume_outageEvent_eq_asympOutageProb hP hσ, hvol_int]
  refine setIntegral_mono_on (integrableOn_const (volume_outageEvent_lt_top hN hb hP hσ).ne)
    (integrableOn_prod_exp_neg_outageEvent hN hb hP hσ)
    (measurableSet_outageEvent b N P σ_sq K) fun g hg ↦ ?_
  dsimp [C]; rw [← Real.exp_sum, Real.exp_le_exp,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ (σ_sq / P l) * ((2 : ℝ) ^ (accumBits b K / N l) - 1)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun l _ ↦ neg_le_neg (outageEvent_gain_lt hN hb hP hσ hg l).le
/-- General-$K$ high-SNR asymptotic ratio limit `pOut / asympOutageProb → 1` as `σ_sq → 0⁺`. -/
theorem tendsto_pOut_div_asympOutageProb {b N P : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hN : ∀ l < K, 0 < N l) (hb : ∀ l < K, 0 ≤ b l)
    (hP : ∀ l < K, 0 < P l) (hb0 : 0 < b 0) :
    Tendsto (fun σ_sq : ℝ ↦ pOut b N P σ_sq K / asympOutageProb b N P σ_sq K) (𝓝[>] 0) (𝓝 1) := by
  have hvol : 0 < outageVol b N K := outageVol_pos_of_b_zero_pos hK hN hb hb0
  let L : ℝ → ℝ := fun σ_sq ↦
    Real.exp (-∑ l ∈ Finset.range K, (σ_sq / P l) * ((2 : ℝ) ^ (accumBits b K / N l) - 1))
  have hpos : ∀ {σ_sq : ℝ}, 0 < σ_sq → 0 < asympOutageProb b N P σ_sq K := fun hσ ↦ by
    rw [asympOutageProb_def]
    exact mul_pos (Finset.prod_pos fun l hl ↦ div_pos hσ (hP l (Finset.mem_range.mp hl))) hvol
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (((by dsimp [L]; fun_prop : Continuous L).tendsto' 0 1 (by dsimp [L]; simp)).mono_left
      nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with σ_sq (hσ : 0 < σ_sq)
  · rw [le_div_iff₀ (hpos hσ)]; exact asympOutageProb_mul_exp_le_pOut hN hb hP hσ
  · exact (div_le_one (hpos hσ)).mpr (pOut_le_asympOutageProb hN hb hP hσ)
/-- High-SNR asymptotic ratio limit against `(∏ l, σ_sq / (N l * P l)) * hbarClosedForm`. -/
theorem tendsto_pOut_div_hbarClosedForm {b N P : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hN : ∀ l < K, 0 < N l) (hdist : ∀ j < K, ∀ l < K, j ≠ l → N j ≠ N l)
    (hb : ∀ l < K, 0 ≤ b l) (hP : ∀ l < K, 0 < P l) (hb0 : 0 < b 0) :
    Tendsto (fun σ_sq : ℝ ↦
      pOut b N P σ_sq K / ((∏ l ∈ Finset.range K, σ_sq / (N l * P l)) * hbarClosedForm b N K 1 1))
      (𝓝[>] 0) (𝓝 1) := (tendsto_pOut_div_asympOutageProb hK hN hb hP hb0).congr fun σ_sq ↦ by
    rw [asympOutageProb_eq_prod_mul_hbarClosedForm σ_sq hK hN hdist hb]

/-! ### Source Discrepancy Analysis for the Printed Product Subscript -/

/-- Literal printed closed form for $\hbar_{K, k}(x)$ using $\prod_{i=0}^{K-k} N_{K-k}$ (encoding
1-based $N_{K-k}$ as 0-based `N (K - k - 1)` for $1 \le k < K$). -/
def hbarPrintedClosedForm (b N : ℕ → ℝ) (K k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (K - k + 1) * (∏ _i ∈ Finset.range (K - k + 1), N (K - k - 1)) * x ^ (1 / N (k - 1)) +
    ∑ i ∈ Finset.range (K - k + 1), hbarCoeff b N K k i * x ^ (1 / N (k - 1) - 1 / N (k + i - 1))
/-- Discrepancy between `hbarPrintedClosedForm` and `hbar` for $1 \le k < K$ and $x > 0$. -/
theorem hbarPrintedClosedForm_sub_hbar (b N : ℕ → ℝ) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K)
    (hN : ∀ j < K, 0 < N j) (hdist : ∀ j < K, ∀ l < K, j ≠ l → N j ≠ N l) {x : ℝ} (hx : 0 < x) :
    hbarPrintedClosedForm b N K k x - hbar b N K k x = (-1 : ℝ) ^ (K - k + 1) *
      (N (K - k - 1) ^ (K - k + 1) - ∏ i ∈ Finset.range (K - k + 1), N (K - 1 - i)) *
      x ^ (1 / N (k - 1)) := by
  rw [hbar_eq_hbarClosedForm b N hk1 hkK.le hN hdist hx, hbarPrintedClosedForm, hbarClosedForm,
    Finset.prod_const, Finset.card_range]; ring
/-- Two-round discrepancy witness `-10000` on $(N_1, N_2) = (100, 200)$ at $x = 1$. -/
theorem hbarPrintedClosedForm_two_ne_hbar (b : ℕ → ℝ) :
    let N : ℕ → ℝ := fun i ↦ if i = 0 then 100 else 200
    hbarPrintedClosedForm b N 2 1 1 - hbar b N 2 1 1 = -10000 ∧
      hbarPrintedClosedForm b N 2 1 1 ≠ hbar b N 2 1 1 := by
  intro N; have hN : ∀ j < 2, 0 < N j := fun j _ ↦ by dsimp [N]; split_ifs <;> norm_num
  have hdist : ∀ j < 2, ∀ l < 2, j ≠ l → N j ≠ N l := fun j hj l hl _ ↦ by
    interval_cases j <;> interval_cases l <;> first | contradiction | (dsimp [N]; norm_num)
  have hsub := hbarPrintedClosedForm_sub_hbar b N le_rfl (by decide) hN hdist zero_lt_one
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hsub; dsimp [N] at hsub; norm_num at hsub
  exact ⟨hsub, sub_ne_zero.mp (by linarith)⟩
/-- Three-round discrepancy witness `-3000000` on $(N_1, N_2, N_3) = (100, 200, 250)$ at $x = 1$. -/
theorem hbarPrintedClosedForm_three_ne_hbar (b : ℕ → ℝ) :
    let N : ℕ → ℝ := fun i ↦ if i = 0 then 100 else if i = 1 then 200 else 250
    hbarPrintedClosedForm b N 3 1 1 - hbar b N 3 1 1 = -3000000 ∧
      hbarPrintedClosedForm b N 3 1 1 ≠ hbar b N 3 1 1 := by
  intro N; have hN : ∀ j < 3, 0 < N j := fun j _ ↦ by dsimp [N]; split_ifs <;> norm_num
  have hdist : ∀ j < 3, ∀ l < 3, j ≠ l → N j ≠ N l := fun j hj l hl _ ↦ by
    interval_cases j <;> interval_cases l <;> first | contradiction | (dsimp [N]; norm_num)
  have hsub := hbarPrintedClosedForm_sub_hbar b N le_rfl (by decide) hN hdist zero_lt_one
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsub
  dsimp [N] at hsub; norm_num at hsub; exact ⟨hsub, sub_ne_zero.mp (by linarith)⟩

end Papers.arxiv_2310_10964
