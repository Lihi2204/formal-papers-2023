module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v1),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.Construction
public import Papers.arxiv_2307_07679.RiemannLog

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scaling-Parameter Convergence and Residual Coordinate Asymptotics

Formalizes the core scaling-sequence convergence and coordinate asymptotics for Proposition
`bar-alpha-lemma` in Section 3.4 of Klusowski and Siegel (`arXiv:2307.07679v1`):
1. `alphaSeq_tendsto_one`: convergence `α_n → 1` via double-sum sandwiching against the
   Möbius iteration `recFuncPhi β φ`.
2. `r_coeff_asymptotics`: uniform residual coordinate asymptotics
   `<r_n, e_k> = -q_n (1 + ∫_{k/n}^1 φ(z)/z dz + o_k(1))`.
3. `kappa_eq_zero_of_tendsto_one`, `tendsto_mul_nat_of_isLittleO_inv`,
   `isLittleO_inv_of_tendsto_mul_nat`: harmonic-drift elimination showing `κ = 0` when
   `u_n → 1` and `n (u_{n+1} / u_n - 1) → κ`, and little-o equivalence at `O(n⁻¹)`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `alphaSeq_tendsto_one`
* `r_coeff_asymptotics`
* `kappa_eq_zero_of_tendsto_one`, `tendsto_mul_nat_of_isLittleO_inv`,
  `isLittleO_inv_of_tendsto_mul_nat`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v1`):
* `bar-alpha-lemma` (lines 699–879).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Topology
open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Double-Sum Limits and `α_n → 1` -/

private lemma tendsto_rhs_div_qParam_prev {β : ℝ} (hβ : β < 1 / 2) :
    Tendsto
      (fun n : ℕ ↦ -(qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) / qParam β (n - 1))
      atTop (𝓝 (β / (1 - 2 * β))) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  let S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hp_pos
  have hnum := (tendsto_of_sub_isBigO_neg (by linarith) (rhs_condition_h_asymptotics hβ)).neg
  have hq := tendsto_of_sub_isBigO_neg (by linarith) (qParam_sub_leading_isBigO hβ)
  have hprev : Tendsto (fun n : ℕ ↦ qParam β (n - 1) / qParam β n) atTop (𝓝 1) := by
    simpa using ((qParam_prev_div_sub_one_isBigO hβ).trans_tendsto
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hcomb := hnum.div (hq.mul hprev) (mul_ne_zero hS_pos.ne' one_ne_zero)
  have hlim : -(-β / S) / (S * 1) = β / (1 - 2 * β) := by
    rw [← Real.sq_sqrt hp_pos.le]; dsimp [S]; field_simp [hS_pos.ne']
  rw [← hlim]
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply]
  field_simp [qParam_ne_zero hβ (by omega : 1 ≤ n),
    qParam_ne_zero hβ (by omega : 1 ≤ n - 1),
    (Real.rpow_pos_of_pos hn_pos (β - 1)).ne']

private lemma tendsto_xi_riemann_sum {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    (C₀ : ℝ) {K : ℕ} (hK2 : 2 ≤ K) {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop (𝓝 1)) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          (C₀ * (∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (n : ℝ))) +
            ∑ k ∈ Finset.Icc K (n - 1), ξ k * φ ((k : ℝ) / (n : ℝ))))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, φ x)) := by
  obtain ⟨M₀, hM₀, _, _, hb₀, _, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  suffices hdiff : Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          (C₀ * (∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (n : ℝ))) +
            ∑ k ∈ Finset.Icc K (n - 1), ξ k * φ ((k : ℝ) / (n : ℝ))) -
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), φ ((k : ℝ) / (n : ℝ)))
      atTop (𝓝 0) by
    simpa using hdiff.add (tendsto_riemann_sum_Icc_sub_one hφ_smooth.continuousOn)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hξ (ε / (M₀ + 1)) (by positivity)
  set K₂ : ℕ := max K K₁
  refine ⟨max (K₂ + 1) (Nat.ceil ((K₂ : ℝ) / δ) + 2), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    have : 2 ≤ n := le_trans (by omega) ((le_max_left _ _).trans hn); positivity
  have hK₂_lt : (K₂ : ℝ) < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ.1).mp (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn))
  have hsmall_zero : ∀ k : ℕ, k ≤ K₂ → φ ((k : ℝ) / (n : ℝ)) = 0 := fun k hk ↦
    hφ_zero _ ⟨by positivity, (div_le_iff₀ hn_pos).mpr
      (by
        have hk' : (k : ℝ) ≤ K₂ := by exact_mod_cast hk
        linarith [mul_comm (n : ℝ) δ])⟩
  have hsum1 : ∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (n : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      hsmall_zero k (by have := (Finset.mem_Icc.mp hk).2; have := le_max_left K K₁; omega)
  have hu : Finset.Icc 1 (n - 1) = Finset.Icc 1 (K - 1) ∪ Finset.Icc K (n - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]
    have : K < n := lt_of_le_of_lt (le_max_left K K₁) ((le_max_left _ _).trans hn)
    omega
  have hd : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (n - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  rw [Real.dist_eq, sub_zero, hu, Finset.sum_union hd, hsum1, mul_zero, zero_add, zero_add,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  have hterm : ∀ k ∈ Finset.Icc K (n - 1),
      |ξ k * φ ((k : ℝ) / (n : ℝ)) - φ ((k : ℝ) / (n : ℝ))| ≤ (ε / (M₀ + 1)) * M₀ := by
    intro k hk
    rcases le_or_gt k K₂ with hk₂ | hk₂
    · rw [hsmall_zero k hk₂, mul_zero, sub_self, abs_zero]; positivity
    · rw [← sub_one_mul, abs_mul]
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr
          (by have := (Finset.mem_Icc.mp hk).2; exact_mod_cast (by omega : k ≤ n))⟩
      have hξk := hK₁ k ((le_max_right K K₁).trans hk₂.le)
      rw [Real.dist_eq] at hξk
      exact mul_le_mul hξk.le (hb₀ _ hk_mem) (abs_nonneg _) (by positivity)
  have hsum_le : |∑ k ∈ Finset.Icc K (n - 1),
      (ξ k * φ ((k : ℝ) / (n : ℝ)) - φ ((k : ℝ) / (n : ℝ)))| ≤
      (n : ℝ) * ((ε / (M₀ + 1)) * M₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 + 1 - K ≤ n))
      (by positivity)
  calc (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc K (n - 1), _|
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((ε / (M₀ + 1)) * M₀)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (ε / (M₀ + 1)) * M₀ := by field_simp [hn_pos.ne']
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith

private lemma tendsto_unweighted_double_sum {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) (K : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
              (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, φ x * ∫ z in x..1, φ z / z)) := by
  have hδ₀ : 0 < δ := hδ.1
  obtain ⟨M₀, hM₀, _, _, hb₀, _, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨Mψ, hMψ, _, _, hlipJ, hJ_cont⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨C₀, hC₀, hest⟩ := phi_integral_estimates hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩
  obtain ⟨_, _, _, _, _, _, hcontψ⟩ := phi_div_id_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  suffices hdiff : Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          (∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
              (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
        (1 / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            φ ((k : ℝ) / (n : ℝ)) * ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)
      atTop (𝓝 0) by
    simpa using hdiff.add (tendsto_riemann_sum_Icc_sub_one (hφ_smooth.continuousOn.mul hJ_cont))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C₂ : ℝ := M₀ * (C₀ + Mψ) / δ + 1
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨max 2 (max (Nat.ceil ((K : ℝ) / δ) + 2) (Nat.ceil (C₂ / ε) + 2)), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_K : (K : ℝ) < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ₀).mp
      (lt_of_ceil_add_two_le ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hn_eps : C₂ / ε < (n : ℝ) :=
    lt_of_ceil_add_two_le ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [Real.dist_eq, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (one_div_pos.mpr hn_pos)]
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      |(∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
          (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
        φ ((k : ℝ) / (n : ℝ)) * ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z| ≤
      (M₀ * (C₀ + Mψ) / δ) * (n : ℝ)⁻¹ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases le_or_gt ((k : ℝ) / (n : ℝ)) δ with hkδ | hkδ
    · have hz : φ ((k : ℝ) / (n : ℝ)) = 0 := hφ_zero _ ⟨by positivity, hkδ⟩
      have hs0 : (∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
          (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by rw [hz]; ring
      rw [hs0, hz, zero_mul, sub_self, abs_zero]; positivity
    · have hk_gt_δn : (n : ℝ) * δ < (k : ℝ) := by
        have := (lt_div_iff₀ hn_pos).mp hkδ; linarith [mul_comm δ (n : ℝ)]
      have hk_gt_K : K < k := by exact_mod_cast (hn_K.trans hk_gt_δn)
      have hfactor : (∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
          (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) =
          φ ((k : ℝ) / (n : ℝ)) *
            ∑ j ∈ Finset.Icc (k + 1) (n - 1), (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) := by
        rw [max_eq_left (by omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))⟩
      have hkp1_mem : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ k)⟩
      have hsplit : (∫ z in ((k : ℝ) / (n : ℝ))..((k : ℝ) / ((k + 1 : ℕ) : ℝ)), φ z / z) +
          (∫ z in ((k : ℝ) / ((k + 1 : ℕ) : ℝ))..1, φ z / z) =
          ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z :=
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_continuousOn_Icc hcontψ hk_mem hkp1_mem)
          (intervalIntegrable_of_continuousOn_Icc hcontψ hkp1_mem ⟨zero_le_one, le_rfl⟩)
      have htail : |∫ z in ((k : ℝ) / ((k + 1 : ℕ) : ℝ))..1, φ z / z| ≤ Mψ * (k : ℝ)⁻¹ := by
        have hl := hlipJ _ hkp1_mem 1 ⟨zero_le_one, le_rfl⟩
        simp only [intervalIntegral.integral_same, sub_zero] at hl
        refine hl.trans (mul_le_mul_of_nonneg_left ?_ hMψ)
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [heq, abs_of_pos (by positivity), inv_eq_one_div]
        exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.le_succ k)
      have hest_k := hest hk.1 (Nat.le_succ k) (by omega : k + 1 ≤ n)
      have hinner_err :
          |(∑ j ∈ Finset.Icc (k + 1) (n - 1), (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
            ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z| ≤ (C₀ + Mψ) * (k : ℝ)⁻¹ := by
        set S_sub : ℝ :=
          ∑ j ∈ Finset.Icc (k + 1) (n - 1), (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))
        rw [← hsplit, show S_sub -
              ((∫ z in ((k : ℝ) / (n : ℝ))..((k : ℝ) / ((k + 1 : ℕ) : ℝ)), φ z / z) +
                ∫ z in ((k : ℝ) / ((k + 1 : ℕ) : ℝ))..1, φ z / z) =
            (S_sub - ∫ z in ((k : ℝ) / (n : ℝ))..((k : ℝ) / ((k + 1 : ℕ) : ℝ)), φ z / z) +
              (-(∫ z in ((k : ℝ) / ((k + 1 : ℕ) : ℝ))..1, φ z / z)) by ring]
        have htri := abs_add_le
          (S_sub - ∫ z in ((k : ℝ) / (n : ℝ))..((k : ℝ) / ((k + 1 : ℕ) : ℝ)), φ z / z)
          (-(∫ z in ((k : ℝ) / ((k + 1 : ℕ) : ℝ))..1, φ z / z))
        rw [abs_neg] at htri; linarith
      have hkinv : (k : ℝ)⁻¹ ≤ ((n : ℝ) * δ)⁻¹ := inv_anti₀ (mul_pos hn_pos hδ₀) hk_gt_δn.le
      rw [hfactor, ← mul_sub, abs_mul]
      calc |φ ((k : ℝ) / (n : ℝ))| * _ ≤ M₀ * ((C₀ + Mψ) * (k : ℝ)⁻¹) :=
            mul_le_mul (hb₀ _ hk_mem) hinner_err (abs_nonneg _) hM₀
        _ ≤ M₀ * ((C₀ + Mψ) * ((n : ℝ) * δ)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkinv (by positivity)) hM₀
        _ = (M₀ * (C₀ + Mψ) / δ) * (n : ℝ)⁻¹ := by rw [mul_inv]; ring
  have hsum_le :
      |∑ k ∈ Finset.Icc 1 (n - 1),
        ((∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
            (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
          φ ((k : ℝ) / (n : ℝ)) * ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)| ≤
      (n : ℝ) * ((M₀ * (C₀ + Mψ) / δ) * (n : ℝ)⁻¹) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 + 1 - 1 ≤ n))
      (by positivity)
  calc (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 (n - 1),
          ((∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
              (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
            φ ((k : ℝ) / (n : ℝ)) * ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)|
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((M₀ * (C₀ + Mψ) / δ) * (n : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (M₀ * (C₀ + Mψ) / δ) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ < C₂ / (n : ℝ) := div_lt_div_of_pos_right (by dsimp [C₂]; linarith) hn_pos
    _ < ε := (div_lt_iff₀ hn_pos).mpr (by have := (div_lt_iff₀ hε).mp hn_eps; linarith)

private def doubleSumW (φ : ℝ → ℝ) (K : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.Icc 1 (n - 1),
      ∑ j ∈ Finset.Icc (max (k + 1) K) (n - 1),
        (w j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))

private lemma doubleSumW_mono {φ : ℝ → ℝ} (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    (K : ℕ) {J₀ : ℕ} {w₁ w₂ : ℕ → ℝ} (hw : ∀ j ≥ J₀, w₁ j ≤ w₂ j)
    {n : ℕ} (hn : max 2 (Nat.ceil ((J₀ : ℝ) / δ) + 2) ≤ n) :
    doubleSumW φ K w₁ n ≤ doubleSumW φ K w₂ n := by
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hJ_lt : (J₀ : ℝ) < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ.1).mp (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn))
  dsimp only [doubleSumW]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
  rw [Finset.mem_Icc] at hk
  rcases le_or_gt ((k : ℝ) / (n : ℝ)) δ with hkδ | hkδ
  · simp [hφ_zero _ ⟨by positivity, hkδ⟩]
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hk_gt : (n : ℝ) * δ < (k : ℝ) := by have := (lt_div_iff₀ hn_pos).mp hkδ; linarith
    have hkJ : J₀ < k := by exact_mod_cast (hJ_lt.trans hk_gt)
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hprod_nn :
        0 ≤ (1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity)
        (hφ_nonneg _
          ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : k ≤ n))⟩))
        (hφ_nonneg _
          ⟨by positivity, (div_le_one hj_pos).mpr (by exact_mod_cast (by omega : k ≤ j))⟩)
    calc (w₁ j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))
        = w₁ j * ((1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) := by ring
      _ ≤ w₂ j * ((1 / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ))) :=
          mul_le_mul_of_nonneg_right (hw j (by omega)) hprod_nn
      _ = (w₂ j / (j : ℝ)) * φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (j : ℝ)) := by ring

private lemma doubleSumW_const (φ : ℝ → ℝ) (K : ℕ) (c : ℝ) (n : ℕ) :
    doubleSumW φ K (fun _ ↦ c) n = c * doubleSumW φ K (fun _ ↦ 1) n := by
  dsimp only [doubleSumW]
  rw [mul_left_comm c (1 / (n : ℝ))]
  refine congrArg ((1 / (n : ℝ)) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma doubleSumW_zero (φ : ℝ → ℝ) (K n : ℕ) : doubleSumW φ K (fun _ ↦ 0) n = 0 := by
  simp [doubleSumW]

private def EventuallyGe (u : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ α' < α, ∀ᶠ n in atTop, α' ≤ u n

private def EventuallyLe (u : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ α' > α, ∀ᶠ n in atTop, u n ≤ α'

/-- Convergence of the scaling parameters `alphaSeq β φ K n → 1` under the `φ` normalization. -/
theorem alphaSeq_tendsto_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β))
    {K : ℕ} (hK2 : 2 ≤ K) (hα_nonneg : ∀ n ≥ K, 0 ≤ alphaSeq β φ K n)
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1)) :
    Tendsto (alphaSeq β φ K) atTop (𝓝 1) := by
  have ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨_, hB_pos⟩ := exists_phi_ne_zero_and_integral_pos hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_eq1
  obtain ⟨_, _, hJ_nonneg, _, _, _⟩ := upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  set A : ℝ := β / (1 - 2 * β)
  have hA_pos : 0 < A := div_pos hβ₀ (by linarith)
  set B : ℝ := ∫ x in (0 : ℝ)..1, φ x
  set C : ℝ := ∫ x in (0 : ℝ)..1, φ x * ∫ z in x..1, φ z / z
  have hC_nonneg : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    mul_nonneg (hφ_nonneg x hx) (hJ_nonneg x hx)
  set C₀ : ℝ := (K : ℝ) ^ (-1 / 2 + β) / (qParam β (K - 1) * Real.sqrt ((K - 1 : ℕ) : ℝ))
  let N_seq : ℕ → ℝ := fun n ↦
    -(qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) / qParam β (n - 1)
  let L₁ : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) *
      (C₀ * (∑ k ∈ Finset.Icc 1 (K - 1), φ ((k : ℝ) / (n : ℝ))) +
        ∑ k ∈ Finset.Icc K (n - 1), xiSeq β φ K k * φ ((k : ℝ) / (n : ℝ)))
  let U : ℕ → ℝ := doubleSumW φ K (fun _ ↦ 1)
  let S_α : ℕ → ℝ := doubleSumW φ K (alphaSeq β φ K)
  have hN_lim : Tendsto N_seq atTop (𝓝 A) := tendsto_rhs_div_qParam_prev hβ₁
  have hL₁_lim : Tendsto L₁ atTop (𝓝 B) := tendsto_xi_riemann_sum hφ_smooth hδ hφ_zero C₀ hK2 hξ
  have hU_lim : Tendsto U atTop (𝓝 C) :=
    tendsto_unweighted_double_sum hφ_smooth hφ_nonneg hδ hφ_zero K
  have hD_id : ∀ n ≥ K, -⟪rSeq β φ K (n - 1), hVec φ 1 n⟫_ℝ / qParam β (n - 1) = S_α n + L₁ n := by
    intro n hn
    rw [inner_rSeq_hVec_formula hβ₁ φ 1 hK2 hn]
    have hq_ne : qParam β (n - 1) ≠ 0 := qParam_ne_zero hβ₁ (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := by have : 2 ≤ n := hK2.trans hn; positivity
    dsimp only [S_α, doubleSumW, L₁, C₀]
    field_simp [hq_ne, hn_ne]
    ring
  have hS_nonneg : ∀ n ≥ max K (max 2 (Nat.ceil ((K : ℝ) / δ) + 2)), 0 ≤ S_α n := fun n hn ↦ by
    have hm := doubleSumW_mono hφ_nonneg hδ hφ_zero K hα_nonneg ((le_max_right _ _).trans hn)
    rwa [doubleSumW_zero] at hm
  have hU_nonneg : ∀ n ≥ max 2 (Nat.ceil ((0 : ℕ) / δ) + 2), 0 ≤ U n := fun n hn ↦ by
    have hm := doubleSumW_mono hφ_nonneg hδ hφ_zero K (J₀ := 0) (fun _ _ ↦ zero_le_one) hn
    rwa [doubleSumW_zero] at hm
  set K_base : ℕ := max (max K (max 2 (Nat.ceil ((K : ℝ) / δ) + 2)))
    (max 2 (Nat.ceil ((0 : ℕ) / δ) + 2))
  have hα_ratio :
      ∀ᶠ n in atTop, alphaSeq β φ K n = N_seq n / (S_α n + L₁ n) ∧ 0 ≤ N_seq n := by
    filter_upwards [eventually_ge_atTop K_base,
      (tendsto_order.mp hL₁_lim).1 (B / 2) (by linarith)]
      with n hn hL_gt
    have hnK : K ≤ n := le_trans (le_max_left _ _) ((le_max_left _ _).trans hn)
    have hpos : 0 < S_α n + L₁ n := by
      linarith [hS_nonneg n ((le_max_left _ _).trans hn)]
    have hinner_ne : ⟪rSeq β φ K (n - 1), hVec φ 1 n⟫_ℝ ≠ 0 := fun h0 ↦ by
      have hd := hD_id n hnK; rw [h0, neg_zero, zero_div] at hd; linarith
    have hrat : alphaSeq β φ K n = N_seq n / (S_α n + L₁ n) := by
      rw [alphaSeq_def, ← hD_id n hnK]; dsimp only [N_seq]
      field_simp [qParam_ne_zero hβ₁ (by omega : 1 ≤ n - 1), hinner_ne]
    have hαn := hα_nonneg n hnK
    rw [hrat] at hαn
    exact ⟨hrat, ((div_nonneg_iff.mp hαn).resolve_right fun h ↦ by linarith [h.2]).1⟩
  have hF_form : ∀ α : ℝ, recFuncPhi β φ α = A / (B + C * α) := fun α ↦
    recFuncPhi_eq_mobius hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ α
  have hstep_ge_to_le : ∀ {α : ℝ}, 0 ≤ α → EventuallyGe (alphaSeq β φ K) α →
      EventuallyLe (alphaSeq β φ K) (recFuncPhi β φ α) := by
    intro α hα hge β' hβ'
    rw [hF_form α] at hβ'
    have hden_pos : 0 < B + C * α := by nlinarith
    have hβ'_pos : 0 < β' := lt_trans (div_pos hA_pos hden_pos) hβ'
    have hgap : 0 < B + C * α - A / β' := by
      have h1 := (div_lt_iff₀ hden_pos).mp hβ'
      exact sub_pos.mpr ((div_lt_iff₀ hβ'_pos).mpr (by linarith))
    set η : ℝ := (B + C * α - A / β') / (C + 2)
    have hη_pos : 0 < η := by positivity
    set c : ℝ := max 0 (α - η)
    have hc_nonneg : 0 ≤ c := le_max_left _ _
    have hc_ev : ∀ᶠ j in atTop, c ≤ alphaSeq β φ K j := by
      rcases le_or_gt α η with hαη | hαη
      · rw [show c = 0 from max_eq_left (by linarith)]
        filter_upwards [eventually_ge_atTop K] with j hj using hα_nonneg j hj
      · rw [show c = α - η from max_eq_right (by linarith)]
        exact hge (α - η) (by linarith)
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hc_ev
    have hlim_low : Tendsto (fun n ↦ N_seq n / (c * U n + L₁ n)) atTop (𝓝 (A / (c * C + B))) :=
      hN_lim.div ((hU_lim.const_mul c).add hL₁_lim) (by nlinarith)
    have hlt_β' : A / (c * C + B) < β' := by
      rw [div_lt_iff₀ (by nlinarith : 0 < c * C + B)]
      have hC_sub : C * (α - c) ≤ C * η :=
        mul_le_mul_of_nonneg_left
          (by dsimp [c]; linarith [le_max_right (0 : ℝ) (α - η)]) hC_nonneg
      have hη_mul : (C + 1) * η < B + C * α - A / β' := by
        dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      have := (div_lt_iff₀ hβ'_pos).mp (by linarith : A / β' < c * C + B)
      linarith
    filter_upwards [hα_ratio,
      eventually_ge_atTop (max K_base (max 2 (Nat.ceil ((J₀ : ℝ) / δ) + 2))),
      (tendsto_order.mp hL₁_lim).1 (B / 2) (by linarith),
      (tendsto_order.mp hlim_low).2 β' hlt_β']
      with n ⟨hrat, hN_nn⟩ hnJ hL_gt hlim_n
    have hcmp : c * U n ≤ S_α n := by
      have hm := doubleSumW_mono hφ_nonneg hδ hφ_zero K hJ₀ ((le_max_right _ _).trans hnJ)
      rwa [doubleSumW_const] at hm
    have hUn_nn := hU_nonneg n (le_trans (le_max_right _ _) ((le_max_left _ _).trans hnJ))
    rw [hrat]
    exact (div_le_div_of_nonneg_left hN_nn (by nlinarith) (by linarith)).trans hlim_n.le
  have hstep_le_to_ge : ∀ {α : ℝ}, 0 ≤ α → EventuallyLe (alphaSeq β φ K) α →
      EventuallyGe (alphaSeq β φ K) (recFuncPhi β φ α) := by
    intro α hα hle β' hβ'
    rw [hF_form α] at hβ'
    rcases le_or_gt β' 0 with hβ'0 | hβ'0
    · filter_upwards [eventually_ge_atTop K] with n hn using by linarith [hα_nonneg n hn]
    · have hden_pos : 0 < B + C * α := by nlinarith
      have hgap : 0 < A / β' - (B + C * α) := by
        have h1 := (lt_div_iff₀ hden_pos).mp hβ'
        exact sub_pos.mpr ((lt_div_iff₀ hβ'0).mpr (by linarith))
      set η : ℝ := (A / β' - (B + C * α)) / (C + 2)
      have hη_pos : 0 < η := by positivity
      set c : ℝ := α + η
      obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hle c (by dsimp [c]; linarith))
      have hlim_high :
          Tendsto (fun n ↦ N_seq n / (c * U n + L₁ n)) atTop (𝓝 (A / (c * C + B))) :=
        hN_lim.div ((hU_lim.const_mul c).add hL₁_lim) (by dsimp [c]; nlinarith)
      have hgt_β' : β' < A / (c * C + B) := by
        rw [lt_div_iff₀ (by dsimp [c]; nlinarith : 0 < c * C + B)]
        have hη_mul : C * η < A / β' - (B + C * α) := by
          dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
        have := (lt_div_iff₀ hβ'0).mp (by dsimp [c]; linarith : c * C + B < A / β')
        linarith
      filter_upwards [hα_ratio,
        eventually_ge_atTop (max K_base (max 2 (Nat.ceil ((J₀ : ℝ) / δ) + 2))),
        (tendsto_order.mp hL₁_lim).1 (B / 2) (by linarith),
        (tendsto_order.mp hlim_high).1 β' hgt_β']
        with n ⟨hrat, hN_nn⟩ hnJ hL_gt hlim_n
      have hcmp : S_α n ≤ c * U n := by
        have hm := doubleSumW_mono hφ_nonneg hδ hφ_zero K hJ₀ ((le_max_right _ _).trans hnJ)
        rwa [doubleSumW_const] at hm
      have hSn_nn := hS_nonneg n (le_trans (le_max_left _ _) ((le_max_left _ _).trans hnJ))
      rw [hrat]
      exact hlim_n.le.trans (div_le_div_of_nonneg_left hN_nn (by linarith) (by linarith))
  have hF_nonneg : ∀ α ≥ 0, 0 ≤ recFuncPhi β φ α := fun α hα ↦ by
    rw [hF_form α]; exact div_nonneg hA_pos.le (by nlinarith)
  have hiter_nonneg : ∀ n : ℕ, 0 ≤ (recFuncPhi β φ)^[n] 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact hF_nonneg _ ih
  have hsandwich : ∀ m : ℕ,
      EventuallyGe (alphaSeq β φ K) ((recFuncPhi β φ)^[2 * m] 0) ∧
      EventuallyLe (alphaSeq β φ K) ((recFuncPhi β φ)^[2 * m + 1] 0) := fun m ↦ by
    induction m with
    | zero =>
      have hge0 : EventuallyGe (alphaSeq β φ K) 0 := fun α' hα' ↦ by
        filter_upwards [eventually_ge_atTop K] with n hn using by linarith [hα_nonneg n hn]
      exact ⟨by simpa using hge0, by simpa using hstep_ge_to_le le_rfl hge0⟩
    | succ m ih =>
      have hge_next : EventuallyGe (alphaSeq β φ K) ((recFuncPhi β φ)^[2 * (m + 1)] 0) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        exact hstep_le_to_ge (hiter_nonneg (2 * m + 1)) ih.2
      exact ⟨hge_next, by
        rw [Function.iterate_succ_apply']
        exact hstep_ge_to_le (hiter_nonneg (2 * (m + 1))) hge_next⟩
  have hrec := recursive_function_lemma hβ₀ hβ₁ hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ hφ_eq1
  rw [Metric.tendsto_atTop] at hrec ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hrec (ε / 2) (by positivity)
  set m : ℕ := M₀ + 1
  have hm_even := hM₀ (2 * m) (by omega)
  have hm_odd := hM₀ (2 * m + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at hm_even hm_odd
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((hsandwich m).1 (1 - ε / 2) (by linarith [hm_even.1])).and
      ((hsandwich m).2 (1 + ε / 2) (by linarith [hm_odd.2])))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  obtain ⟨hl, hr⟩ := hN₁ n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Uniform Residual Coordinate Asymptotics -/

/-- Uniform coordinate asymptotics for `rSeq`:
`|⟪r_n, e_k⟫ + q_n (1 + ∫_{k/n}^1 φ(z)/z dz)| ≤ ε * q_n` for `n ≥ k ≥ K₁`. -/
theorem r_coeff_asymptotics {β : ℝ} (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    {K : ℕ} (hK2 : 2 ≤ K) (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1))
    (hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1)) :
    ∀ ε > 0, ∃ K₁ ≥ K, ∀ k ≥ K₁, ∀ n ≥ k,
      |⟪rSeq β φ K n, stdBasis k⟫_ℝ -
        (-qParam β n) * (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)| ≤
          ε * qParam β n := by
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨C₁, hC₁, hest⟩ := sum_Icc_succ_n_sub_integral_le hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨Mψ, hMψ, _, hubJ, _, _⟩ := upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  set M_sum : ℝ := Mψ + C₁ + 1
  have hM_sum_pos : 0 < M_sum := by positivity
  intro ε hε
  obtain ⟨Nξ, hNξ⟩ := Metric.tendsto_atTop.mp hξ (ε / 3) (by positivity)
  obtain ⟨Nα, hNα⟩ := Metric.tendsto_atTop.mp hα (ε / (3 * M_sum)) (by positivity)
  set K₁ : ℕ := max (max K Nξ) (max Nα (Nat.ceil (3 * (C₁ + 1) / ε) + 2))
  refine ⟨K₁, le_trans (le_max_left _ _) (le_max_left _ _), fun k hk n hkn ↦ ?_⟩
  have hk_ge_K : K ≤ k := le_trans (le_max_left _ _) ((le_max_left _ _).trans hk)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hqn_pos : 0 < qParam β n := qParam_pos hβ₁ (by omega : 1 ≤ n)
  rw [components_of_r_large hβ₁ φ hK2 hk_ge_K hkn]
  have hsum_h :
      ∑ j ∈ Finset.Icc (k + 1) n, ⟪hVec φ (alphaSeq β φ K j) j, stdBasis k⟫_ℝ =
      ∑ j ∈ Finset.Icc (k + 1) n, (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [inner_hVec_stdBasis, ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) h]
  have hsum_split :
      ∑ j ∈ Finset.Icc (k + 1) n, (alphaSeq β φ K j / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) =
      (∑ j ∈ Finset.Icc (k + 1) n,
        ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
      ∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_h, hsum_split, show -qParam β n *
        (xiSeq β φ K k +
          ((∑ j ∈ Finset.Icc (k + 1) n,
              ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
            ∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)))) -
        (-qParam β n) * (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z) =
      (-qParam β n) *
        ((xiSeq β φ K k - 1) +
          (∑ j ∈ Finset.Icc (k + 1) n,
            ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) +
          ((∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
            ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)) by ring]
  rw [abs_mul, abs_neg, abs_of_pos hqn_pos, mul_comm _ (qParam β n)]
  refine mul_le_mul_of_nonneg_left ?_ hqn_pos.le
  have ht1 : |xiSeq β φ K k - 1| ≤ ε / 3 := by
    have h := hNξ k (le_trans (le_max_right _ _) ((le_max_left _ _).trans hk))
    rw [Real.dist_eq] at h; exact h.le
  have ht3 : |(∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
      ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z| ≤ ε / 3 := by
    refine (hest hk1 hkn).trans ?_
    have hgt := lt_of_ceil_add_two_le (le_trans (le_max_right _ _) ((le_max_right _ _).trans hk))
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hk_pos (by norm_num)]
    have := (div_lt_iff₀ hε).mp hgt; linarith
  have hsum_unw_le :
      (∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) ≤ M_sum := by
    have he := (abs_le.mp (hest hk1 hkn)).2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ_le :=
      hubJ ((k : ℝ) / (n : ℝ)) ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hkn)⟩
    have hkinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk1)
    dsimp [M_sum]; nlinarith
  have ht2 : |∑ j ∈ Finset.Icc (k + 1) n,
      ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))| ≤ ε / 3 := by
    calc _ ≤ ∑ j ∈ Finset.Icc (k + 1) n,
              (ε / (3 * M_sum)) * ((1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [Finset.mem_Icc] at hj
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
          have hφ_nn := hφ_nonneg ((k : ℝ) / (j : ℝ))
            ⟨by positivity, (div_le_one hj_pos).mpr (by exact_mod_cast (by omega : k ≤ j))⟩
          have hαj := hNα j (le_trans
            (le_trans (le_max_left _ _) ((le_max_right _ _).trans hk)) (by omega))
          rw [Real.dist_eq] at hαj
          rw [show ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) =
              (alphaSeq β φ K j - 1) * ((1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) by ring,
            abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hφ_nn)]
          exact mul_le_mul_of_nonneg_right hαj.le (mul_nonneg (by positivity) hφ_nn)
      _ = (ε / (3 * M_sum)) *
            ∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / (3 * M_sum)) * M_sum := mul_le_mul_of_nonneg_left hsum_unw_le (by positivity)
      _ = ε / 3 := by field_simp [hM_sum_pos.ne']
  have htri1 := abs_add_le
    ((xiSeq β φ K k - 1) +
      ∑ j ∈ Finset.Icc (k + 1) n,
        ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)))
    ((∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
      ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)
  have htri2 := abs_add_le (xiSeq β φ K k - 1)
    (∑ j ∈ Finset.Icc (k + 1) n,
      ((alphaSeq β φ K j - 1) / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)))
  linarith

/-! ### 3. Ratio-Limit and Harmonic Drift Lemmas -/

private lemma prod_Ico_ge_one_add_sum {n₀ : ℕ} {c : ℝ} (hc : 0 ≤ c) {r : ℕ → ℝ}
    (hr : ∀ k ≥ n₀, 1 + c / (k : ℝ) ≤ r k) (m : ℕ) :
    1 + c * (∑ k ∈ Finset.Ico n₀ (n₀ + m), 1 / (k : ℝ)) ≤
      ∏ k ∈ Finset.Ico n₀ (n₀ + m), r k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n₀ + (m + 1) = (n₀ + m) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right n₀ m),
      Finset.prod_Ico_succ_top (Nat.le_add_right n₀ m)]
    set S : ℝ := ∑ k ∈ Finset.Ico n₀ (n₀ + m), 1 / (k : ℝ)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
    have h1 : 1 + c * (S + 1 / ((n₀ + m : ℕ) : ℝ)) ≤
        (1 + c * S) * (1 + c / ((n₀ + m : ℕ) : ℝ)) := by
      have hterm : 0 ≤ (c * S) * (c / ((n₀ + m : ℕ) : ℝ)) := by positivity
      linarith [show (1 + c * S) * (1 + c / ((n₀ + m : ℕ) : ℝ)) =
        1 + c * (S + 1 / ((n₀ + m : ℕ) : ℝ)) + (c * S) * (c / ((n₀ + m : ℕ) : ℝ)) by ring]
    exact h1.trans (mul_le_mul ih (hr (n₀ + m) (Nat.le_add_right n₀ m))
      (by positivity) (le_trans (by positivity) ih))

private lemma prod_Ico_ratio_telescope {u : ℕ → ℝ} {n₀ : ℕ} (hu : ∀ k ≥ n₀, u k ≠ 0) (m : ℕ) :
    (∏ k ∈ Finset.Ico n₀ (n₀ + m), (u (k + 1) / u k)) = u (n₀ + m) / u n₀ := by
  induction m with
  | zero => simp [div_self (hu n₀ le_rfl)]
  | succ m ih =>
    rw [show n₀ + (m + 1) = (n₀ + m) + 1 by omega,
      Finset.prod_Ico_succ_top (Nat.le_add_right n₀ m), ih]
    field_simp [hu n₀ le_rfl, hu (n₀ + m) (Nat.le_add_right n₀ m)]

private lemma harmonic_Ico_dyadic_ge {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (d : ℕ) :
    (d : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico n₀ (2 ^ d * n₀), 1 / (k : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    set M : ℕ := 2 ^ d * n₀
    have hM_ge : n₀ ≤ M := Nat.le_mul_of_pos_left n₀ (by positivity)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hu : Finset.Ico n₀ (2 * M) = Finset.Ico n₀ M ∪ Finset.Ico M (2 * M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ico n₀ M) (Finset.Ico M (2 * M)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    have hblock : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico M (2 * M), 1 / (k : ℝ) := by
      calc (1 / 2 : ℝ) = (M : ℝ) * (1 / ((2 * M : ℕ) : ℝ)) := by
              push_cast; field_simp [hM_pos.ne']
        _ = ∑ _k ∈ Finset.Ico M (2 * M), (1 / ((2 * M : ℕ) : ℝ)) := by
              simp [Nat.card_Ico, show 2 * M - M = M by omega]
        _ ≤ ∑ k ∈ Finset.Ico M (2 * M), 1 / (k : ℝ) :=
              Finset.sum_le_sum fun k hk ↦ one_div_le_one_div_of_le
                (by rw [Finset.mem_Ico] at hk; exact_mod_cast (by omega : 0 < k))
                (by rw [Finset.mem_Ico] at hk; exact_mod_cast hk.2.le)
    rw [show 2 ^ (d + 1) * n₀ = 2 * M by dsimp [M]; ring, hu, Finset.sum_union hd,
      Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add ih hblock

private lemma no_pos_harmonic_drift {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) {c : ℝ}
    (hc : 0 < c)
    (hdrift : Tendsto (fun n : ℕ ↦ (n : ℝ) * (v (n + 1) / v n - 1)) atTop (𝓝 c)) :
    False := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hv (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdrift (c / 2) (by positivity)
  set n₀ : ℕ := max (max N₁ N₂) 1
  have hv_bounds : ∀ k ≥ n₀, 1 / 2 ≤ v k ∧ v k ≤ 3 / 2 := fun k hk ↦ by
    have h := hN₁ k (le_trans (le_max_left _ _) ((le_max_left _ _).trans hk))
    rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
  have hr_lb : ∀ k ≥ n₀, 1 + (c / 2) / (k : ℝ) ≤ v (k + 1) / v k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by
      have : 1 ≤ n₀ := le_max_right _ _
      exact_mod_cast (by omega : 0 < k)
    have h := hN₂ k (le_trans (le_max_right _ _) ((le_max_left _ _).trans hk))
    rw [Real.dist_eq, abs_lt] at h
    have := (div_le_iff₀ hk_pos).mpr
      (by linarith : c / 2 ≤ (v (k + 1) / v k - 1) * (k : ℝ))
    linarith
  set d : ℕ := Nat.ceil (16 / c) + 2
  set M : ℕ := 2 ^ d * n₀
  have hM_ge : n₀ ≤ M := Nat.le_mul_of_pos_left n₀ (by positivity)
  have hprod_lb := prod_Ico_ge_one_add_sum (c := c / 2) (by positivity) hr_lb (M - n₀)
  rw [prod_Ico_ratio_telescope (fun k hk ↦ by linarith [(hv_bounds k hk).1]) (M - n₀),
    Nat.add_sub_of_le hM_ge] at hprod_lb
  have hharm := harmonic_Ico_dyadic_ge (n₀ := n₀) (le_max_right _ _) d
  have hcd : 16 < (d : ℝ) * c := (div_lt_iff₀ hc).mp (lt_of_ceil_add_two_le le_rfl)
  have h2 := mul_le_mul_of_nonneg_left hharm (show 0 ≤ c / 2 by positivity)
  have hub : v M / v n₀ ≤ 3 :=
    (div_le_iff₀ (by linarith [(hv_bounds n₀ le_rfl).1])).mpr
      (by linarith [(hv_bounds M hM_ge).2, (hv_bounds n₀ le_rfl).1])
  linarith

/-- Harmonic-drift elimination: if `u n → 1` and `n * (u (n + 1) / u n - 1) → κ`, then `κ = 0`. -/
theorem kappa_eq_zero_of_tendsto_one {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) {κ : ℝ}
    (hdrift : Tendsto (fun n : ℕ ↦ (n : ℝ) * (u (n + 1) / u n - 1)) atTop (𝓝 κ)) :
    κ = 0 := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · exfalso
    have hinv : Tendsto (fun n ↦ (u n)⁻¹) atTop (𝓝 1) := by simpa using hu.inv₀ one_ne_zero
    have hurat : Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 1) := by
      simpa [Pi.div_def, Function.comp_def] using
        Filter.Tendsto.div (hu.comp (tendsto_add_atTop_nat 1)) hu one_ne_zero
    have hinv_drift :
        Tendsto (fun n : ℕ ↦ (n : ℝ) * ((u (n + 1))⁻¹ / (u n)⁻¹ - 1)) atTop (𝓝 (-κ)) := by
      have hcomb := Filter.Tendsto.div hdrift.neg hurat one_ne_zero
      rw [div_one] at hcomb
      refine hcomb.congr' ?_
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu (1 / 2) (by norm_num)
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hu0 : u n ≠ 0 := by have h := hN₀ n hn; rw [Real.dist_eq, abs_lt] at h; linarith
      have hu1 : u (n + 1) ≠ 0 := by
        have h := hN₀ (n + 1) (by omega); rw [Real.dist_eq, abs_lt] at h; linarith
      dsimp only [Pi.div_apply, Pi.neg_apply]
      field_simp [hu0, hu1]; ring
    exact no_pos_harmonic_drift hinv (by linarith) hinv_drift
  · rfl
  · exact absurd hpos fun hp ↦ no_pos_harmonic_drift hu hp hdrift

/-- Limit `n * g n → c` from `g n - c / n = o(n⁻¹)`. -/
theorem tendsto_mul_nat_of_isLittleO_inv {g : ℕ → ℝ} {c : ℝ}
    (ho : (fun n : ℕ ↦ g n - c / (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (isLittleO_iff.mp ho (half_pos hε))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by have : 1 ≤ n := (le_max_right _ _).trans hn; positivity
  have hb := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hn_pos] at hb
  rw [Real.dist_eq, show (n : ℝ) * g n - c = (n : ℝ) * (g n - c / (n : ℝ)) by
    field_simp [hn_pos.ne'], abs_mul, abs_of_pos hn_pos]
  have hmul := mul_le_mul_of_nonneg_left hb hn_pos.le
  have hcancel : (n : ℝ) * (ε / 2 * (n : ℝ)⁻¹) = ε / 2 := by field_simp [hn_pos.ne']
  linarith

/-- Little-o estimate `g = o(n⁻¹)` from `n * g n → 0`. -/
theorem isLittleO_inv_of_tendsto_mul_nat {g : ℕ → ℝ}
    (ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 0)) :
    g =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht ε hε
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_pos : (0 : ℝ) < n := by have : 1 ≤ n := (le_max_right _ _).trans hn; positivity
  have hb := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hn_pos] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hn_pos]
  exact ((le_div_iff₀' hn_pos).mpr hb.le).trans_eq (div_eq_mul_inv ε (n : ℝ))

end Papers.arxiv_2307_07679

end
