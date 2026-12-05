module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dyadic Block Asymptotics, Regular Grids, and Wavelet Kernel Lipschitz Bounds

This module provides the deterministic infrastructure for Lemma 1 of Seck and Mamane (2023):
dyadic block endpoints `dyadicBlock lam k = ⌊λ^k⌋`, `ResolutionH4` growth and summability
consequences, regular grid approximations `gridPoint` on `(0, 1)ᵈ`, and uniform measurability,
boundedness, and Lipschitz bounds for `tensorKernelZ` and `kernelSqIntegral`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2303_05627

/-! ### 1. Dyadic Block Sequence and `ResolutionH4` Asymptotics -/

/-- Dyadic block endpoint `n_k = ⌊λ^k⌋` for `λ > 1`. -/
def dyadicBlock (lam : ℝ) (k : ℕ) : ℕ := Nat.floor (lam ^ k)

/-- Definitional unfolding of `dyadicBlock`. -/
theorem dyadicBlock_def (lam : ℝ) (k : ℕ) : dyadicBlock lam k = Nat.floor (lam ^ k) := (rfl)

/-- Pointwise evaluation of `dyadicBlock`. -/
@[simp] theorem dyadicBlock_apply (lam : ℝ) (k : ℕ) :
    dyadicBlock lam k = Nat.floor (lam ^ k) := (rfl)

/-- Positivity of `dyadicBlock lam k` when `1 ≤ lam`. -/
theorem dyadicBlock_pos {lam : ℝ} (hlam : 1 ≤ lam) (k : ℕ) : 0 < dyadicBlock lam k := by
  rw [dyadicBlock_apply]
  exact Nat.floor_pos.mpr (one_le_pow₀ hlam)

/-- Monotonicity of `dyadicBlock lam` in `k` when `1 ≤ lam`. -/
theorem dyadicBlock_mono {lam : ℝ} (hlam : 1 ≤ lam) : Monotone (dyadicBlock lam) :=
  fun _ _ h ↦ Nat.floor_mono (pow_le_pow_right₀ hlam h)

/-- Divergence `dyadicBlock lam k → ∞` as `k → ∞` for `1 < lam`. -/
theorem tendsto_dyadicBlock_atTop {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (dyadicBlock lam) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hlam)) (N : ℝ)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dyadicBlock_apply]; exact Nat.le_floor (hK k hk)

/-- Eventual block ratio bound `(n_k : ℝ) / (n_{k-1} : ℝ) ≤ lam * (1 + δ)` for `1 < lam` and
`0 < δ`. -/
theorem eventually_dyadicBlock_div_le {lam δ : ℝ} (hlam : 1 < lam) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      (dyadicBlock lam k : ℝ) / (dyadicBlock lam (k - 1) : ℝ) ≤ lam * (1 + δ) := by
  have h1 : Tendsto (fun k : ℕ ↦ lam ^ (k - 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hlam).comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b + 1, fun k hk ↦ by omega⟩)
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp h1) (1 + δ⁻¹)
  refine eventually_atTop.mpr ⟨max K 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hpow : 1 + δ⁻¹ ≤ lam ^ (k - 1) := hK k ((le_max_left K 1).trans hk)
  have hfl_pos : (0 : ℝ) < dyadicBlock lam (k - 1) :=
    Nat.cast_pos.mpr (dyadicBlock_pos hlam.le (k - 1))
  have hfl_gt : lam ^ (k - 1) - 1 < (dyadicBlock lam (k - 1) : ℝ) := by
    rw [dyadicBlock_apply]; exact Nat.sub_one_lt_floor _
  have hfl_ge : lam ^ (k - 1) ≤ (dyadicBlock lam (k - 1) : ℝ) * (1 + δ) := by
    have hmul : (1 + δ)⁻¹ * lam ^ (k - 1) ≤ lam ^ (k - 1) - 1 := by
      have hpos1 : (0 : ℝ) < 1 + δ := by linarith
      rw [← sub_nonneg, show lam ^ (k - 1) - 1 - (1 + δ)⁻¹ * lam ^ (k - 1) =
          (δ / (1 + δ)) * lam ^ (k - 1) - 1 from by field_simp; ring]
      have hdiv : 1 ≤ (δ / (1 + δ)) * lam ^ (k - 1) := by
        calc (1 : ℝ) = (δ / (1 + δ)) * (1 + δ⁻¹) := by field_simp; ring
          _ ≤ (δ / (1 + δ)) * lam ^ (k - 1) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
    have hinv : (1 + δ)⁻¹ * lam ^ (k - 1) ≤ (dyadicBlock lam (k - 1) : ℝ) := hmul.trans hfl_gt.le
    calc lam ^ (k - 1) = ((1 + δ)⁻¹ * lam ^ (k - 1)) * (1 + δ) := by field_simp
      _ ≤ (dyadicBlock lam (k - 1) : ℝ) * (1 + δ) :=
          mul_le_mul_of_nonneg_right hinv (by linarith)
  have hnum_le : (dyadicBlock lam k : ℝ) ≤ lam ^ k := by
    rw [dyadicBlock_apply]; exact Nat.floor_le (by positivity)
  have hlamk : lam ^ k = lam * lam ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [div_le_iff₀ hfl_pos]
  calc (dyadicBlock lam k : ℝ) ≤ lam * lam ^ (k - 1) := hlamk ▸ hnum_le
    _ ≤ lam * ((dyadicBlock lam (k - 1) : ℝ) * (1 + δ)) :=
        mul_le_mul_of_nonneg_left hfl_ge (by positivity)
    _ = lam * (1 + δ) * (dyadicBlock lam (k - 1) : ℝ) := by ring

/-- Lifting an eventual property on dyadic block intervals `Icc n_{k-1} n_k` to `atTop`. -/
theorem eventually_of_eventually_dyadicBlock {lam : ℝ} (hlam : 1 < lam) {P : ℕ → Prop}
    (hP : ∀ᶠ k : ℕ in atTop,
      ∀ n ∈ Finset.Icc (dyadicBlock lam (k - 1)) (dyadicBlock lam k), P n) :
    ∀ᶠ n : ℕ in atTop, P n := by
  rw [eventually_atTop] at hP ⊢
  obtain ⟨K, hK⟩ := hP
  refine ⟨dyadicBlock lam K, fun n hn ↦ ?_⟩
  have hex : ∃ k : ℕ, K ≤ k ∧ n ≤ dyadicBlock lam k := by
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tendsto_dyadicBlock_atTop hlam)) n
    exact ⟨max K M, le_max_left _ _, hM (max K M) (le_max_right _ _)⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : K ≤ k ∧ n ≤ dyadicBlock lam k := Nat.find_spec hex
  have hk_lo : dyadicBlock lam (k - 1) ≤ n := by
    rcases eq_or_lt_of_le hk_spec.1 with hK_eq | hlt
    · rw [← hK_eq]; exact (dyadicBlock_mono hlam.le (Nat.sub_le _ 1)).trans hn
    · have hmin : ¬ (K ≤ k - 1 ∧ n ≤ dyadicBlock lam (k - 1)) :=
        Nat.find_min hex (by omega)
      have hnot : ¬ (n ≤ dyadicBlock lam (k - 1)) := fun h ↦ hmin ⟨by omega, h⟩
      exact le_of_lt (not_le.mp hnot)
  exact hK k hk_spec.1 n (Finset.mem_Icc.mpr ⟨hk_lo, hk_spec.2⟩)

/-- Divergence of `j (dyadicBlock lam (k - 1))` to `∞` as `k → ∞`. -/
theorem ResolutionH4.tendsto_j_dyadicBlock_pred {d : ℕ} {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (fun k : ℕ ↦ j (dyadicBlock lam (k - 1))) atTop atTop := by
  obtain ⟨_, hj_top, _, _⟩ := (ResolutionH4_def d j).mp hj
  exact hj_top.comp ((tendsto_dyadicBlock_atTop hlam).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ hk ↦ by omega⟩))

/-- Eventual upper bound `j (n_k) * 2^{d j(n_k)} / n_k ≤ δ` for any `δ > 0` under
`ResolutionH4 d j`. -/
theorem ResolutionH4.eventually_j_mul_two_pow_div_le {d : ℕ} {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {lam δ : ℝ} (hlam : 1 < lam) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ (d * j (dyadicBlock lam k)) /
        (dyadicBlock lam k : ℝ) ≤ δ := by
  obtain ⟨_, _, hj_ratio, _⟩ := (ResolutionH4_def d j).mp hj
  have hev := (tendsto_dyadicBlock_atTop hlam).eventually
    (hj_ratio.eventually (eventually_ge_atTop δ⁻¹))
  filter_upwards [hev, eventually_ge_atTop 1] with k hk _
  have hn_pos : (0 : ℝ) < (dyadicBlock lam k : ℝ) :=
    Nat.cast_pos.mpr (dyadicBlock_pos hlam.le k)
  rw [div_le_iff₀ hn_pos]
  by_cases hj0 : j (dyadicBlock lam k) = 0
  · simp only [hj0, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg hδ.le hn_pos.le
  · have hj_pos : (0 : ℝ) < (j (dyadicBlock lam k) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    have hpow_le : (2 : ℝ) ^ (d * j (dyadicBlock lam k)) ≤
        (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ d))
    have hmul : (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) ≤
        δ * (dyadicBlock lam k : ℝ) := by
      have hden_pos : (0 : ℝ) <
          (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) := by
        positivity
      have hk' := (le_div_iff₀ hden_pos).mp hk
      calc (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k))
          = δ * (δ⁻¹ * ((j (dyadicBlock lam k) : ℝ) *
              (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)))) := by field_simp
        _ ≤ δ * (dyadicBlock lam k : ℝ) := mul_le_mul_of_nonneg_left hk' hδ.le
    exact (mul_le_mul_of_nonneg_left hpow_le hj_pos.le).trans hmul

private lemma ResolutionH4.eventually_j_dyadicBlock_le_mul {d : ℕ} {j : ℕ → ℕ}
    (hj : ResolutionH4 d j) {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ k : ℕ in atTop, (j (dyadicBlock lam k) : ℝ) ≤
      (Real.log lam / Real.log 2) * (k : ℝ) := by
  obtain ⟨_, hj_top, hj_ratio, _⟩ := (ResolutionH4_def d j).mp hj
  have h_ev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ j n ∧
      (1 : ℝ) ≤ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)) :=
    (hj_top.eventually (eventually_ge_atTop 1)).and
      (hj_ratio.eventually (eventually_ge_atTop 1))
  have h_ev_k := (tendsto_dyadicBlock_atTop hlam).eventually h_ev_n
  filter_upwards [h_ev_k, eventually_ge_atTop 1] with k hk _
  obtain ⟨hj1, hrat⟩ := hk
  have h2_le_n : (2 : ℝ) ^ (j (dyadicBlock lam k)) ≤ (dyadicBlock lam k : ℝ) := by
    have hj_pos : (0 : ℝ) < (j (dyadicBlock lam k) : ℝ) := by exact_mod_cast hj1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) := by positivity
    have hmul : (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) ≤
        (dyadicBlock lam k : ℝ) := (one_le_div (by positivity)).mp hrat
    have hj_le1 : (1 : ℝ) ≤ (j (dyadicBlock lam k) : ℝ) := by exact_mod_cast hj1
    have h2_le_pow : (2 : ℝ) ^ (j (dyadicBlock lam k)) ≤
        (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
    calc (2 : ℝ) ^ (j (dyadicBlock lam k))
        ≤ 1 * (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) := by simpa using h2_le_pow
      _ ≤ (j (dyadicBlock lam k) : ℝ) * (2 : ℝ) ^ ((d + 1) * j (dyadicBlock lam k)) :=
          mul_le_mul_of_nonneg_right hj_le1 hpow_pos.le
      _ ≤ (dyadicBlock lam k : ℝ) := hmul
  have hle_lam : (2 : ℝ) ^ (j (dyadicBlock lam k)) ≤ lam ^ k :=
    h2_le_n.trans (by rw [dyadicBlock_apply]; exact Nat.floor_le (by positivity))
  have hlog := Real.log_le_log (by positivity) hle_lam
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (j (dyadicBlock lam k) : ℝ)
      = ((j (dyadicBlock lam k) : ℝ) * Real.log 2) / Real.log 2 := by field_simp
    _ ≤ ((k : ℝ) * Real.log lam) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2.le
    _ = (Real.log lam / Real.log 2) * (k : ℝ) := by ring

private lemma ResolutionH4.eventually_mul_log_le_j_dyadicBlock {d : ℕ} {j : ℕ → ℕ}
    (hj : ResolutionH4 d j) {lam : ℝ} (hlam : 1 < lam) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M * Real.log (k : ℝ) ≤ (j (dyadicBlock lam (k - 1)) : ℝ) := by
  obtain ⟨_, _, _, hj_log⟩ := (ResolutionH4_def d j).mp hj
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam
  have h_tend : Tendsto (fun k : ℕ ↦ dyadicBlock lam (k - 1)) atTop atTop :=
    (tendsto_dyadicBlock_atTop hlam).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ hk ↦ by omega⟩)
  have h_ev_j := h_tend.eventually (hj_log.eventually (eventually_ge_atTop (2 * max M 1)))
  have h_ev_big : ∀ᶠ k : ℕ in atTop,
      ((Real.log lam / 2)⁻¹) ^ 2 ≤ (k : ℝ) ∧
      (4 : ℝ) ≤ lam ^ (k - 1) ∧
      (k : ℝ) * (Real.log lam / 2) ≤ (k - 1 : ℝ) * Real.log lam - Real.log 2 := by
    have hk_inf : ∀ᶠ k : ℕ in atTop,
        max (((Real.log lam / 2)⁻¹) ^ 2)
          ((2 * Real.log lam + 2 * Real.log 2) / Real.log lam) ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    have hlam_inf : ∀ᶠ k : ℕ in atTop, (4 : ℝ) ≤ lam ^ (k - 1) :=
      ((tendsto_pow_atTop_atTop_of_one_lt hlam).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ hk ↦ by omega⟩)).eventually
          (eventually_ge_atTop 4)
    filter_upwards [hk_inf, hlam_inf] with k hk1 hk2
    have h2 : ((Real.log lam / 2)⁻¹) ^ 2 ≤ (k : ℝ) := (le_max_left _ _).trans hk1
    have h4 : (2 * Real.log lam + 2 * Real.log 2) / Real.log lam ≤ (k : ℝ) :=
      (le_max_right _ _).trans hk1
    refine ⟨h2, hk2, ?_⟩
    have h4m : 2 * Real.log lam + 2 * Real.log 2 ≤ (k : ℝ) * Real.log lam :=
      (div_le_iff₀ hlog_lam).mp h4
    linarith
  filter_upwards [h_ev_j, h_ev_big, eventually_ge_atTop 2] with k hjk hbig hk2
  obtain ⟨hsq_k, _, hlin_k⟩ := hbig
  have hnk_ge : (1 / 2 : ℝ) * lam ^ (k - 1) ≤ (dyadicBlock lam (k - 1) : ℝ) := by
    have hfl : lam ^ (k - 1) - 1 < (dyadicBlock lam (k - 1) : ℝ) := by
      rw [dyadicBlock_apply]; exact Nat.sub_one_lt_floor _
    linarith
  have hlog_n : (k : ℝ) * (Real.log lam / 2) ≤ Real.log (dyadicBlock lam (k - 1) : ℝ) := by
    have hpos_half : 0 < (1 / 2 : ℝ) * lam ^ (k - 1) := by positivity
    have hle := Real.log_le_log hpos_half hnk_ge
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow,
      Nat.cast_sub (by omega), Nat.cast_one] at hle
    linarith
  have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hhalf_logk : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
      Real.log (Real.log (dyadicBlock lam (k - 1) : ℝ)) := by
    have hpos_ka : 0 < (k : ℝ) * (Real.log lam / 2) := by positivity
    have h1 := Real.log_le_log hpos_ka hlog_n
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 : -(1 / 2 : ℝ) * Real.log (k : ℝ) ≤ Real.log (Real.log lam / 2) := by
      have h3 := Real.log_le_log (by positivity) hsq_k
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_inv] at h3
      linarith
    linarith
  have hloglog_pos : 0 < Real.log (Real.log (dyadicBlock lam (k - 1) : ℝ)) :=
    lt_of_lt_of_le (by positivity) hhalf_logk
  have hj_ge : 2 * max M 1 * Real.log (Real.log (dyadicBlock lam (k - 1) : ℝ)) ≤
      (j (dyadicBlock lam (k - 1)) : ℝ) := (le_div_iff₀ hloglog_pos).mp hjk
  calc M * Real.log (k : ℝ)
      ≤ max M 1 * Real.log (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_k_pos.le
    _ = 2 * max M 1 * ((1 / 2 : ℝ) * Real.log (k : ℝ)) := by ring
    _ ≤ 2 * max M 1 * Real.log (Real.log (dyadicBlock lam (k - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf_logk (by positivity)
    _ ≤ (j (dyadicBlock lam (k - 1)) : ℝ) := hj_ge

/-- Summability of `((j (n_k) : ℝ) + 1) * 2^{-c j(n_{k-1})}` for any `c > 0` under
`ResolutionH4 d j` and `1 < lam`. -/
theorem ResolutionH4.summable_j_mul_two_pow_neg {d : ℕ} {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {lam c : ℝ} (hlam : 1 < lam) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((j (dyadicBlock lam k) : ℝ) + 1) *
      (2 : ℝ) ^ (-c * (j (dyadicBlock lam (k - 1)) : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := 3 / (c * Real.log 2)
  have h1 := hj.eventually_j_dyadicBlock_le_mul hlam
  have h2 := hj.eventually_mul_log_le_j_dyadicBlock hlam M
  obtain ⟨K, hK⟩ := (eventually_atTop.mp (h1.and (h2.and (eventually_ge_atTop 2))))
  let C₀ : ℝ := Real.log lam / Real.log 2 + 1
  have hC₀_nn : 0 ≤ C₀ := by have := Real.log_nonneg hlam.le; positivity
  have h_tail : Summable (fun m : ℕ ↦ ((j (dyadicBlock lam (m + K)) : ℝ) + 1) *
      (2 : ℝ) ^ (-c * (j (dyadicBlock lam ((m + K) - 1)) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective K) |>.mul_left C₀)
    obtain ⟨hm1, hm2, hm3⟩ := hK (m + K) (Nat.le_add_left K m)
    have hk_pos : (0 : ℝ) < ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + K)
    have hk_ge1 : (1 : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + K)
    have hnum : (j (dyadicBlock lam (m + K)) : ℝ) + 1 ≤ C₀ * ((m + K : ℕ) : ℝ) := by
      dsimp only [C₀]; nlinarith
    have hexp_le : (2 : ℝ) ^ (-c * (j (dyadicBlock lam ((m + K) - 1)) : ℝ)) ≤
        (((m + K : ℕ) : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_def_of_pos zero_lt_two,
        show (((m + K : ℕ) : ℝ) ^ 3)⁻¹ = Real.exp (-3 * Real.log ((m + K : ℕ) : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hk_pos.le,
            Real.rpow_def_of_pos hk_pos]; ring]
      refine Real.exp_le_exp.mpr ?_
      have hmul : 3 * Real.log ((m + K : ℕ) : ℝ) =
          c * Real.log 2 * (M * Real.log ((m + K : ℕ) : ℝ)) := by
        dsimp only [M]; field_simp
      have hmul2 : c * Real.log 2 * (M * Real.log ((m + K : ℕ) : ℝ)) ≤
          c * Real.log 2 * (j (dyadicBlock lam ((m + K) - 1)) : ℝ) :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      linarith
    calc ((j (dyadicBlock lam (m + K)) : ℝ) + 1) *
          (2 : ℝ) ^ (-c * (j (dyadicBlock lam ((m + K) - 1)) : ℝ))
        ≤ (C₀ * ((m + K : ℕ) : ℝ)) * (((m + K : ℕ) : ℝ) ^ 3)⁻¹ :=
          mul_le_mul hnum hexp_le (by positivity) (mul_nonneg hC₀_nn hk_pos.le)
      _ = C₀ * (((m + K : ℕ) : ℝ) ^ 2)⁻¹ := by
          have hne : ((m + K : ℕ) : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
  exact (summable_nat_add_iff K).mp h_tail

/-! ### 2. Regular Spatial Grid on `(0, 1)^d` -/

/-- Center point `((p_m + 1/2) / M)_{m}` of a regular `M`-grid cell in `(0, 1)^d`. -/
def gridPoint {d : ℕ} (M : ℕ) (p : Fin d → Fin M) : Fin d → ℝ :=
  fun coord ↦ ((p coord : ℝ) + 1 / 2) / (M : ℝ)

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def {d : ℕ} (M : ℕ) (p : Fin d → Fin M) :
    gridPoint M p = fun coord ↦ ((p coord : ℝ) + 1 / 2) / (M : ℝ) := (rfl)

/-- Pointwise evaluation of `gridPoint`. -/
@[simp] theorem gridPoint_apply {d : ℕ} (M : ℕ) (p : Fin d → Fin M) (coord : Fin d) :
    gridPoint M p coord = ((p coord : ℝ) + 1 / 2) / (M : ℝ) := (rfl)

/-- Every `gridPoint M p` belongs to `unitOpenCube d` when `0 < M`. -/
theorem gridPoint_mem_unitOpenCube {d M : ℕ} (hM : 0 < M) (p : Fin d → Fin M) :
    gridPoint M p ∈ unitOpenCube d := by
  rw [mem_unitOpenCube]; intro coord; rw [gridPoint_apply]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hp_lt : ((p coord : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (p coord).isLt
  refine ⟨div_pos (by positivity) hM_pos, (div_lt_one hM_pos).mpr (by linarith)⟩

/-- Every `u ∈ unitOpenCube d` lies within `1 / (2 M)` (in `ℓ^∞`) of some `gridPoint M p`. -/
theorem exists_gridPoint_dist_le {d M : ℕ} (hM : 0 < M) {u : Fin d → ℝ}
    (hu : u ∈ unitOpenCube d) :
    ∃ p : Fin d → Fin M, ∀ coord : Fin d, |u coord - gridPoint M p coord| ≤ 1 / (2 * (M : ℝ)) := by
  rw [mem_unitOpenCube] at hu
  let idx : Fin d → Fin M := fun coord ↦
    ⟨min (Nat.floor ((M : ℝ) * u coord)) (M - 1), by omega⟩
  refine ⟨idx, fun coord ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMu_pos : 0 ≤ (M : ℝ) * u coord := mul_nonneg hM_pos.le (hu coord).1.le
  have hMu_lt : (M : ℝ) * u coord < (M : ℝ) :=
    (mul_lt_iff_lt_one_right hM_pos).mpr (hu coord).2
  have hfl_lt : Nat.floor ((M : ℝ) * u coord) < M := (Nat.floor_lt hMu_pos).mpr hMu_lt
  have hidx_eq : (idx coord : ℕ) = Nat.floor ((M : ℝ) * u coord) := min_eq_left (by omega)
  have hlo : ((idx coord : ℕ) : ℝ) ≤ (M : ℝ) * u coord := by
    rw [hidx_eq]; exact Nat.floor_le hMu_pos
  have hhi : (M : ℝ) * u coord < ((idx coord : ℕ) : ℝ) + 1 := by
    rw [hidx_eq]; exact Nat.lt_floor_add_one _
  rw [gridPoint_apply,
    show u coord - ((idx coord : ℝ) + 1 / 2) / (M : ℝ) =
      ((M : ℝ) * u coord - ((idx coord : ℝ) + 1 / 2)) / (M : ℝ) by field_simp,
    abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos,
    show 1 / (2 * (M : ℝ)) * (M : ℝ) = 1 / 2 by field_simp]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Tensor-Kernel Measurability, Envelopes, and Lipschitz Regularity -/

/-- Measurability of `x ↦ tensorKernelZ d φ x y` under `WaveletH1 φ B`. -/
theorem measurable_tensorKernelZ_fst {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (y : Fin d → ℝ) : Measurable (fun x : Fin d → ℝ ↦ tensorKernelZ d φ x y) := by
  simp_rw [tensorKernelZ_def]
  exact Finset.measurable_prod _ fun m _ ↦
    (measurable_waveletKernelZ_fst h1.continuous.measurable h1.support (y m)).comp
      (measurable_pi_apply m)

/-- Measurability of `s ↦ tensorKernelZ d φ (2^{j₀} s) (2^{j₀} u)` under `WaveletH1 φ B`. -/
theorem measurable_rescaled_tensorKernelZ {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (j₀ : ℕ) (u : Fin d → ℝ) :
    Measurable (fun s : Fin d → ℝ ↦
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) :=
  (measurable_tensorKernelZ_fst h1 _).comp
    (measurable_pi_iff.mpr fun m ↦ measurable_const.mul (measurable_pi_apply m))

/-- Uniform envelope bound `|tensorKernelZ d φ x y| ≤ M_K ^ d` from `WaveletH2 φ Φ`. -/
theorem abs_tensorKernelZ_le {d : ℕ} {φ Φ : ℝ → ℝ} (h2 : WaveletH2 φ Φ) {M_K : ℝ}
    (hMK : ∀ z : ℝ, Φ z ≤ M_K) (x y : Fin d → ℝ) : |tensorKernelZ d φ x y| ≤ M_K ^ d := by
  obtain ⟨_, _, _, hdom, _⟩ := (WaveletH2_def φ Φ).mp h2
  rw [tensorKernelZ_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦
    (hdom (x m) (y m)).trans (hMK _)).trans_eq (by simp)

private lemma abs_prod_sub_prod_le {α : Type*} (s : Finset α) (f g : α → ℝ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ0 : 0 ≤ δ) (hf : ∀ a ∈ s, |f a| ≤ M) (hg : ∀ a ∈ s, |g a| ≤ M)
    (hfg : ∀ a ∈ s, |f a - g a| ≤ δ) :
    |∏ a ∈ s, f a - ∏ a ∈ s, g a| ≤ (s.card : ℝ) * M ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ b ∈ s, |f b| ≤ M := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hg_s : ∀ b ∈ s, |g b| ≤ M := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hfg_s : ∀ b ∈ s, |f b - g b| ≤ δ := fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)
    have hprod_f : |∏ b ∈ s, f b| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hf_s).trans_eq (by simp)
    have hsplit : ∏ b ∈ insert a s, f b - ∏ b ∈ insert a s, g b =
        (f a - g a) * (∏ b ∈ s, f b) + g a * (∏ b ∈ s, f b - ∏ b ∈ s, g b) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring
    have hfa := hfg a (Finset.mem_insert_self a s)
    have hga := hg a (Finset.mem_insert_self a s)
    have hih := ih hf_s hg_s hfg_s
    rw [Finset.card_insert_of_notMem ha, hsplit]
    calc |(f a - g a) * (∏ b ∈ s, f b) + g a * (∏ b ∈ s, f b - ∏ b ∈ s, g b)|
        ≤ |(f a - g a) * (∏ b ∈ s, f b)| + |g a * (∏ b ∈ s, f b - ∏ b ∈ s, g b)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ b ∈ s, f b| + |g a| * |∏ b ∈ s, f b - ∏ b ∈ s, g b| := by
          rw [abs_mul, abs_mul]
      _ ≤ δ * M ^ s.card + M * ((s.card : ℝ) * M ^ (s.card - 1) * δ) :=
          add_le_add (mul_le_mul hfa hprod_f (abs_nonneg _) hδ0)
            (mul_le_mul hga hih (abs_nonneg _) hM)
      _ = ((s.card + 1 : ℕ) : ℝ) * M ^ ((s.card + 1) - 1) * δ := by
          rcases Nat.eq_zero_or_pos s.card with hc | hc
          · simp [hc]
          · have hpow : M * M ^ (s.card - 1) = M ^ s.card := by
              conv_rhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
            rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            calc δ * M ^ s.card + M * ((s.card : ℝ) * M ^ (s.card - 1) * δ)
                = δ * M ^ s.card + (s.card : ℝ) * (M * M ^ (s.card - 1)) * δ := by ring
              _ = ((s.card : ℝ) + 1) * M ^ s.card * δ := by rw [hpow]; ring

/-- Uniform Lipschitz continuity of `w ↦ tensorKernelZ d φ x w` in `ℓ^∞` norm under
`WaveletH1 φ B`. -/
theorem abs_tensorKernelZ_sub_le {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B) :
    ∃ L_K : ℝ, 0 ≤ L_K ∧ ∀ x w₁ w₂ : Fin d → ℝ,
      |tensorKernelZ d φ x w₁ - tensorKernelZ d φ x w₂| ≤ L_K * ‖w₁ - w₂‖ := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_K, _, hMK_nn, _, hΦM, _⟩, hdom, _⟩ := (WaveletH2_def φ Φ).mp h2
  obtain ⟨K₁, hK₁⟩ := waveletKernelZ_lipschitz_snd h1
  let L_K : ℝ := (d : ℝ) * M_K ^ (d - 1) * (K₁ : ℝ)
  refine ⟨L_K, by positivity, fun x w₁ w₂ ↦ ?_⟩
  rw [tensorKernelZ_apply, tensorKernelZ_apply]
  have hbd (w : Fin d → ℝ) (m : Fin d) : |waveletKernelZ φ (x m) (w m)| ≤ M_K :=
    (hdom (x m) (w m)).trans (hΦM _)
  have hdiff (m : Fin d) :
      |waveletKernelZ φ (x m) (w₁ m) - waveletKernelZ φ (x m) (w₂ m)| ≤
        (K₁ : ℝ) * ‖w₁ - w₂‖ := by
    have hd := hK₁ (x m) |>.dist_le_mul (w₁ m) (w₂ m)
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hpi : |w₁ m - w₂ m| ≤ ‖w₁ - w₂‖ := by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (w₁ - w₂) m
    exact hd.trans (mul_le_mul_of_nonneg_left hpi K₁.coe_nonneg)
  refine (abs_prod_sub_prod_le Finset.univ _ _ hMK_nn (by positivity) (fun m _ ↦ hbd w₁ m)
    (fun m _ ↦ hbd w₂ m) (fun m _ ↦ hdiff m)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin]; ring

private lemma integrable_waveletKernelZ_sq {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (y : ℝ) :
    Integrable (fun x : ℝ ↦ (waveletKernelZ φ x y) ^ 2) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_K, _, hMK_nn, _, hΦM, _⟩, hdom, _⟩ := (WaveletH2_def φ Φ).mp h2
  let S : Set ℝ := Set.Icc (y - (B : ℝ)) (y + (B : ℝ))
  have hS_lt : volume S < ⊤ := isCompact_Icc.measure_lt_top
  have hzero : ∀ x ∉ S, (waveletKernelZ φ x y) ^ 2 = 0 := by
    intro x hx
    have hgt : (B : ℝ) < |x - y| := by
      simp only [S, Set.mem_Icc, not_and, not_le] at hx
      rcases lt_or_ge x (y - (B : ℝ)) with hlt | hle
      · rw [abs_of_neg (by linarith)]; linarith
      · have := hx hle; rw [abs_of_pos (by linarith)]; linarith
    rw [waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt, zero_pow two_ne_zero]
  have hmeas : Measurable (fun x : ℝ ↦ (waveletKernelZ φ x y) ^ 2) :=
    (continuous_waveletKernelZ_fst h1.continuous h1.support y).measurable.pow_const 2
  have hon : IntegrableOn (fun x : ℝ ↦ (waveletKernelZ φ x y) ^ 2) S :=
    (integrableOn_const (C := M_K ^ 2) (hs := hS_lt.ne)).mono' hmeas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hdom x y).trans (hΦM _)) 2)
  have hind : S.indicator (fun x : ℝ ↦ (waveletKernelZ φ x y) ^ 2) =
      fun x : ℝ ↦ (waveletKernelZ φ x y) ^ 2 := by
    ext x; by_cases hx : x ∈ S <;> simp [hx, hzero]
  rw [← hind]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hon

/-- Uniform Lipschitz-type bound on `u ↦ kernelSqIntegral d φ j₀ u` under coordinatewise
rescaled distance `|(2 : ℝ)^j₀ * u m - (2 : ℝ)^j₀ * v m| ≤ δ ≤ 1`. -/
theorem abs_kernelSqIntegral_sub_le {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (d : ℕ) :
    ∃ L_sq : ℝ, 0 ≤ L_sq ∧ ∀ (j₀ : ℕ) (u v : Fin d → ℝ) {δ : ℝ},
      0 ≤ δ → δ ≤ 1 → (∀ m : Fin d, |(2 : ℝ) ^ j₀ * u m - (2 : ℝ) ^ j₀ * v m| ≤ δ) →
        |kernelSqIntegral d φ j₀ u - kernelSqIntegral d φ j₀ v| ≤ L_sq * δ := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M_K, _, hMK_nn, _, hΦM, _⟩, hdom, _⟩ := (WaveletH2_def φ Φ).mp h2
  obtain ⟨K₁, hK₁⟩ := waveletKernelZ_lipschitz_snd h1
  let M_1D : ℝ := 2 * ((B : ℝ) + 1) * M_K ^ 2
  let L_1D : ℝ := 4 * ((B : ℝ) + 1) * M_K * (K₁ : ℝ)
  let L_sq : ℝ := (d : ℝ) * M_1D ^ (d - 1) * L_1D
  refine ⟨L_sq, by positivity, fun j₀ u v δ hδ0 hδ1 huv ↦ ?_⟩
  have h1D_bd (y : ℝ) : |∫ x : ℝ, (waveletKernelZ φ x y) ^ 2| ≤ M_1D := by
    let S₀ : Set ℝ := Set.Icc (y - (B : ℝ)) (y + (B : ℝ))
    have hS₀_lt : volume S₀ < ⊤ := isCompact_Icc.measure_lt_top
    have hvol : (volume S₀).toReal = 2 * (B : ℝ) := by
      dsimp only [S₀]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hzero : ∀ x ∉ S₀, (waveletKernelZ φ x y) ^ 2 = 0 := fun x hx ↦ by
      have hgt : (B : ℝ) < |x - y| := by
        simp only [S₀, Set.mem_Icc, not_and, not_le] at hx
        rcases lt_or_ge x (y - (B : ℝ)) with hlt | hle
        · rw [abs_of_neg (by linarith)]; linarith
        · have := hx hle; rw [abs_of_pos (by linarith)]; linarith
      rw [waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt, zero_pow two_ne_zero]
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hle : ∫ x in S₀, (waveletKernelZ φ x y) ^ 2 ≤ ∫ _x in S₀, M_K ^ 2 := by
      refine setIntegral_mono_on (integrable_waveletKernelZ_sq h1 y).integrableOn
        (integrableOn_const (C := M_K ^ 2) (hs := hS₀_lt.ne)) measurableSet_Icc fun x _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hdom x y).trans (hΦM _)) 2
    refine hle.trans ?_
    simp only [setIntegral_const, smul_eq_mul, Measure.real, hvol]
    nlinarith [sq_nonneg M_K]
  have h1D_diff (y₁ y₂ : ℝ) (hy : |y₁ - y₂| ≤ δ) :
      |(∫ x : ℝ, (waveletKernelZ φ x y₁) ^ 2) - (∫ x : ℝ, (waveletKernelZ φ x y₂) ^ 2)| ≤
        L_1D * δ := by
    let S : Set ℝ := Set.Icc (y₁ - (B : ℝ) - 1) (y₁ + (B : ℝ) + 1)
    have hS_lt : volume S < ⊤ := isCompact_Icc.measure_lt_top
    have hvol : (volume S).toReal = 2 * ((B : ℝ) + 1) := by
      dsimp only [S]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hzero : ∀ x ∉ S, (waveletKernelZ φ x y₁) ^ 2 - (waveletKernelZ φ x y₂) ^ 2 = 0 := by
      intro x hx
      simp only [S, Set.mem_Icc, not_and, not_le] at hx
      have hgt1 : (B : ℝ) + 1 < |x - y₁| := by
        rcases lt_or_ge x (y₁ - (B : ℝ) - 1) with hlt | hle
        · rw [abs_of_neg (by linarith)]; linarith
        · have := hx hle; rw [abs_of_pos (by linarith)]; linarith
      have hgt2 : (B : ℝ) < |x - y₂| := by
        have htri : |x - y₁| ≤ |x - y₂| + |y₂ - y₁| := by
          simpa [sub_add_sub_cancel] using abs_add_le (x - y₂) (y₂ - y₁)
        rw [abs_sub_comm y₂ y₁] at htri
        linarith [hy.trans hδ1]
      rw [waveletKernelZ_eq_zero_of_abs_sub_gt h1.support (by linarith),
        waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt2]
      norm_num
    rw [← integral_sub (integrable_waveletKernelZ_sq h1 y₁) (integrable_waveletKernelZ_sq h1 y₂),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hdiff_int : IntegrableOn
        (fun x : ℝ ↦ (waveletKernelZ φ x y₁) ^ 2 - (waveletKernelZ φ x y₂) ^ 2) S :=
      ((integrable_waveletKernelZ_sq h1 y₁).sub
        (integrable_waveletKernelZ_sq h1 y₂)).integrableOn
    calc |∫ x in S, (waveletKernelZ φ x y₁) ^ 2 - (waveletKernelZ φ x y₂) ^ 2|
        ≤ ∫ x in S, |(waveletKernelZ φ x y₁) ^ 2 - (waveletKernelZ φ x y₂) ^ 2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x in S, 2 * M_K * ((K₁ : ℝ) * δ) := by
          refine setIntegral_mono_on hdiff_int.abs
            (integrableOn_const (C := 2 * M_K * ((K₁ : ℝ) * δ)) (hs := hS_lt.ne))
            measurableSet_Icc fun x _ ↦ ?_
          have hsub_le : |waveletKernelZ φ x y₁ - waveletKernelZ φ x y₂| ≤ (K₁ : ℝ) * δ := by
            have hd := (hK₁ x).dist_le_mul y₁ y₂
            rw [Real.dist_eq, Real.dist_eq] at hd
            exact hd.trans (mul_le_mul_of_nonneg_left hy K₁.coe_nonneg)
          have hadd_le : |waveletKernelZ φ x y₁ + waveletKernelZ φ x y₂| ≤ 2 * M_K :=
            (abs_add_le _ _).trans (by
              linarith [(hdom x y₁).trans (hΦM _), (hdom x y₂).trans (hΦM _)])
          calc |(waveletKernelZ φ x y₁) ^ 2 - (waveletKernelZ φ x y₂) ^ 2|
              = |waveletKernelZ φ x y₁ + waveletKernelZ φ x y₂| *
                  |waveletKernelZ φ x y₁ - waveletKernelZ φ x y₂| := by
                rw [← abs_mul]; congr 1; ring
            _ ≤ (2 * M_K) * ((K₁ : ℝ) * δ) :=
                mul_le_mul hadd_le hsub_le (abs_nonneg _) (by positivity)
      _ = L_1D * δ := by
          simp only [setIntegral_const, smul_eq_mul, Measure.real, hvol]
          dsimp only [L_1D]; ring
  rw [kernelSqIntegral_eq_prod, kernelSqIntegral_eq_prod]
  refine (abs_prod_sub_prod_le Finset.univ _ _ (M := M_1D) (δ := L_1D * δ)
    (by positivity) (by positivity)
    (fun m _ ↦ h1D_bd _) (fun m _ ↦ h1D_bd _) (fun m _ ↦ h1D_diff _ _ (huv m))).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin]; dsimp only [L_sq]; ring

/-- Square-root reciprocal perturbation bound `√b * |1 / √a - 1 / √b| ≤ |a - b| / (2 * D₁)` for
`0 < D₁ ≤ a, b`. -/
theorem sqrt_mul_abs_inv_sqrt_sub_le {D₁ a b : ℝ} (hD₁ : 0 < D₁) (ha : D₁ ≤ a) (hb : D₁ ≤ b) :
    Real.sqrt b * |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ |a - b| / (2 * D₁) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hD₁ ha
  have hb_pos : 0 < b := lt_of_lt_of_le hD₁ hb
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsd_pos : 0 < Real.sqrt D₁ := Real.sqrt_pos.mpr hD₁
  have hsa_ge : Real.sqrt D₁ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsb_ge : Real.sqrt D₁ ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have heq : Real.sqrt b * (1 / Real.sqrt a - 1 / Real.sqrt b) =
      (b - a) / (Real.sqrt a * (Real.sqrt b + Real.sqrt a)) := by
    have hsq : Real.sqrt b ^ 2 - Real.sqrt a ^ 2 = b - a := by
      rw [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
    have hsum_pos : 0 < Real.sqrt b + Real.sqrt a := by positivity
    calc Real.sqrt b * (1 / Real.sqrt a - 1 / Real.sqrt b)
        = (Real.sqrt b - Real.sqrt a) / Real.sqrt a := by
          field_simp [hsa_pos.ne', hsb_pos.ne']
      _ = ((Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a)) /
            (Real.sqrt a * (Real.sqrt b + Real.sqrt a)) := by
          field_simp [hsa_pos.ne', hsum_pos.ne']
      _ = (b - a) / (Real.sqrt a * (Real.sqrt b + Real.sqrt a)) := by
          congr 1; linarith
  have hden_ge : 2 * D₁ ≤ Real.sqrt a * (Real.sqrt b + Real.sqrt a) := by
    calc 2 * D₁ = Real.sqrt D₁ * (Real.sqrt D₁ + Real.sqrt D₁) := by
          calc 2 * D₁ = 2 * Real.sqrt D₁ ^ 2 := by rw [Real.sq_sqrt hD₁.le]
            _ = Real.sqrt D₁ * (Real.sqrt D₁ + Real.sqrt D₁) := by ring
      _ ≤ Real.sqrt a * (Real.sqrt b + Real.sqrt a) :=
          mul_le_mul hsa_ge (add_le_add hsb_ge hsa_ge) (by positivity) hsa_pos.le
  rw [show Real.sqrt b * |1 / Real.sqrt a - 1 / Real.sqrt b| =
      |Real.sqrt b * (1 / Real.sqrt a - 1 / Real.sqrt b)| by
    rw [abs_mul, abs_of_pos hsb_pos]]
  rw [heq, abs_div,
    abs_of_pos (show 0 < Real.sqrt a * (Real.sqrt b + Real.sqrt a) by positivity), abs_sub_comm b a]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge

end Papers.arxiv_2303_05627
