module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.AlphaLimit

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ratio Asymptotics for `alphaSeq` and Proposition `bar-alpha-lemma`

Formalizes the ratio asymptotics `\eqref{alpha-asymptotics-equation}` (`α_{n+1} / α_n = 1 + o(n⁻¹)`)
and packages the complete Proposition `bar-alpha-lemma` from Section 3.4 of Klusowski and Siegel
(`arXiv:2307.07679v3`):
1. `inner_rSeq_hVec_self`: exact formula `<r_{n-1}, h_n> = q_n - γ_n n^{-1 + 2β}` under
   `stepConditions` at `n - 1` and `n`.
2. `alphaSeq_ratio_asymptotics`: `α_{n+1} / α_n - 1 = o(n⁻¹)` via the inductive `R_n` ratio
   identity, second-order smoothness expansion of `φ`, `r_coeff_asymptotics`, and harmonic-drift
   elimination (`kappa_eq_zero_of_tendsto_one`).
3. `bar_alpha_lemma`: full three-part statement combining `α_n → 1`, `α_{n+1} / α_n - 1 = o(n⁻¹)`,
   and uniform residual coordinate asymptotics `r_coeff_asymptotics`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `inner_rSeq_hVec_self`
* `alphaSeq_ratio_asymptotics`
* `bar_alpha_lemma`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `bar-alpha-lemma` (lines 699–718) and proof of `\eqref{alpha-asymptotics-equation}`
  (lines 813–879).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Topology
open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Exact Inner Product `<r_{n-1}, h_n>` and Ratio Limits -/

/-- Exact value of `<r_{n-1}, h_n>` from `stepConditions` at steps `n - 1` and `n`. -/
theorem inner_rSeq_hVec_self {β : ℝ} {φ : ℝ → ℝ} {K n : ℕ} (hK : 2 ≤ K) (hn : K + 1 ≤ n)
    (hcond_prev : stepConditions β φ K (n - 1)) (hcond_n : stepConditions β φ K n) :
    ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ =
      qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrprev_norm : ‖rSeq β φ K (n - 1)‖ = (n : ℝ) ^ (-1 / 2 + β) := by
    have h1 := (stepConditions_iff.mp hcond_prev).1
    rwa [show n - 1 + 1 = n by omega] at h1
  have hrprev_sq : ⟪rSeq β φ K (n - 1), rSeq β φ K (n - 1)⟫_ℝ = (n : ℝ) ^ (-1 + 2 * β) := by
    rw [real_inner_self_eq_norm_sq, hrprev_norm, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  have hd_inner := (stepConditions_iff.mp hcond_n).2.1
  rw [dSeq_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hrprev_sq,
    components_of_r_gt β φ (by omega) (by omega) (by omega), mul_zero, add_zero] at hd_inner
  linarith

private lemma tendsto_rhsH_div_rpow {β : ℝ} (hβ : β < 1 / 2) :
    Tendsto
      (fun n : ℕ ↦ (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) / (n : ℝ) ^ (β - 1))
      atTop (𝓝 (-β / Real.sqrt (1 - 2 * β))) :=
  tendsto_of_sub_isBigO_neg (by linarith) (rhs_condition_h_asymptotics hβ)

private lemma eventually_rhsH_neg {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) :
    ∀ᶠ n in atTop, qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β) < 0 := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  have hneg : -β / Real.sqrt (1 - 2 * β) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hβ₀) (Real.sqrt_pos.mpr hp_pos)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp (tendsto_rhsH_div_rpow hβ₁)).2 0 hneg] with n hn hdiv
  have hn_pos : (0 : ℝ) < n := by positivity
  by_contra! hnn
  exact (div_nonneg hnn (Real.rpow_pos_of_pos hn_pos (β - 1)).le).not_gt hdiv

private lemma tendsto_rhsH_ratio_mul_nat {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          ((qParam β (n + 1) - gammaParam β (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 + 2 * β)) /
            (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) - 1))
      atTop (𝓝 (β - 1)) := by
  refine tendsto_mul_nat_of_isLittleO_inv ?_
  simpa [sub_sub] using rhs_condition_h_ratio_asymptotics hβ₀ hβ₁

private lemma tendsto_qParam_ratio_mul_nat {β : ℝ} (hβ : β < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (qParam β n / qParam β (n - 1) - 1)) atTop (𝓝 (β - 1)) := by
  refine tendsto_mul_nat_of_isLittleO_inv ?_
  have hq := (quotient_asymptotics hβ).2
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (isLittleO_iff.mp hq (half_pos hε))
  filter_upwards [eventually_ge_atTop (max M₀ 2),
    eventually_gt_atTop (Nat.ceil (2 * (|β - 1| + 1) / ε) + 2)] with n hn hε_n
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hm := hM₀ (n + 1) (by have := (le_max_left _ _).trans hn; omega)
  rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hnp1_pos] at hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos hn_pos]
  have hdiff :
      qParam β n / qParam β (n - 1) - 1 - (β - 1) / (n : ℝ) =
        (qParam β n / qParam β (n - 1) - (1 + (β - 1) / ((n + 1 : ℕ) : ℝ))) -
          (β - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
    ring
  have h1 :
      |qParam β n / qParam β (n - 1) - (1 + (β - 1) / ((n + 1 : ℕ) : ℝ))| ≤
        (ε / 2) * (n : ℝ)⁻¹ :=
    hm.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ hn_pos (by exact_mod_cast Nat.le_succ n)) (by positivity))
  have h2 : |(β - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤ (ε / 2) * (n : ℝ)⁻¹ := by
    rw [abs_div, abs_of_pos (mul_pos hn_pos hnp1_pos)]
    have hgt : 2 * (|β - 1| + 1) / ε < (n : ℝ) := lt_of_ceil_add_two_le hε_n.le
    have hmul : 2 * |β - 1| ≤ ε * ((n + 1 : ℕ) : ℝ) := by
      have hgt' := (div_lt_iff₀ hε).mp hgt
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith [abs_nonneg (β - 1)]
    rw [show |β - 1| / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      (|β - 1| / ((n + 1 : ℕ) : ℝ)) * (n : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hnp1_pos).mpr (by linarith)) (by positivity)
  rw [hdiff]
  linarith [abs_sub (qParam β n / qParam β (n - 1) - (1 + (β - 1) / ((n + 1 : ℕ) : ℝ)))
    ((β - 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))]

private lemma tendsto_qParam_div_rhsH {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) :
    Tendsto
      (fun n : ℕ ↦ qParam β n / (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)))
      atTop (𝓝 (-(1 - 2 * β) / β)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  let S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hp_pos
  have hq := tendsto_of_sub_isBigO_neg (by linarith) (qParam_sub_leading_isBigO hβ₁)
  have hr := tendsto_rhsH_div_rpow hβ₁
  have hden_ne : -β / S ≠ 0 := div_ne_zero (neg_ne_zero.mpr hβ₀.ne') hS_pos.ne'
  have hcomb := hq.div hr hden_ne
  have hlim : S / (-β / S) = -(1 - 2 * β) / β := by
    rw [← Real.sq_sqrt hp_pos.le]
    dsimp [S]
    field_simp [hβ₀.ne', hS_pos.ne']
  rw [← hlim]
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  dsimp only [Pi.div_apply]
  field_simp [(Real.rpow_pos_of_pos hn_pos (β - 1)).ne']

private lemma tendsto_rhsH_div_qParam_prev {β : ℝ} (hβ₁ : β < 1 / 2) :
    Tendsto
      (fun n : ℕ ↦ -(qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) / qParam β (n - 1))
      atTop (𝓝 (β / (1 - 2 * β))) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  let S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hp_pos
  have hnum := (tendsto_rhsH_div_rpow hβ₁).neg
  have hq := tendsto_of_sub_isBigO_neg (by linarith) (qParam_sub_leading_isBigO hβ₁)
  have hprev : Tendsto (fun n : ℕ ↦ qParam β (n - 1) / qParam β n) atTop (𝓝 1) := by
    simpa using ((qParam_prev_div_sub_one_isBigO hβ₁).trans_tendsto
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hcomb := hnum.div (hq.mul hprev) (mul_ne_zero hS_pos.ne' one_ne_zero)
  have hlim : -(-β / S) / (S * 1) = β / (1 - 2 * β) := by
    rw [← Real.sq_sqrt hp_pos.le]
    dsimp [S]
    field_simp [hS_pos.ne']
  rw [← hlim]
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply]
  field_simp [qParam_ne_zero hβ₁ (by omega : 1 ≤ n),
    qParam_ne_zero hβ₁ (by omega : 1 ≤ n - 1),
    (Real.rpow_pos_of_pos hn_pos (β - 1)).ne']

private lemma tendsto_of_mul_nat_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (f n - 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (f n - 1)) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using hf.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (f n - 1)) / (n : ℝ) + 1) atTop (𝓝 1) := by
    simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  field_simp [hn_pos.ne']
  ring

private lemma tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  push_cast
  field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]
  ring

/-! ### 2. Error-Term Inner Product Limit -/

private lemma div_nat_mem_Icc {k n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (k : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by exact_mod_cast hk)⟩

private lemma nat_div_succ_sub_le {k n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    |(k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have heq :
      (k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ) =
        -((k : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
    push_cast
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity),
    div_le_div_iff₀ (mul_pos hn_pos hnp1_pos) hn_pos]
  have hle : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  nlinarith

private lemma tendsto_mul_nat_inner_hVec_add_xi {β : ℝ} {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1)) {K : ℕ}
    (hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1))
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) *
          ⟪hVec φ (alphaSeq β φ K n) n + xiSeq β φ K n • stdBasis n,
            hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ)
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, φ x * φ x) + φ 1)) := by
  obtain ⟨M₀, hM₀, M₁, hM₁, hb₀, _, hlip⟩ := phi_bounds_and_lipschitz hφ_smooth
  have hα_succ : Tendsto (fun n : ℕ ↦ alphaSeq β φ K (n + 1)) atTop (𝓝 1) :=
    hα.comp (tendsto_add_atTop_nat 1)
  have hriem_sq :
      Tendsto
        (fun n : ℕ ↦
          (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n - 1), φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ)))
        atTop (𝓝 (∫ x in (0 : ℝ)..1, φ x * φ x)) :=
    tendsto_riemann_sum_Icc_sub_one (hφ_smooth.continuousOn.mul hφ_smooth.continuousOn)
  have hriem_shift :
      Tendsto
        (fun n : ℕ ↦
          (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n - 1),
              φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (∫ x in (0 : ℝ)..1, φ x * φ x)) := by
    suffices hdiff : Tendsto
        (fun n : ℕ ↦
          (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n - 1),
              φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) -
          (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n - 1),
              φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ)))
        atTop (𝓝 0) by
      simpa using hdiff.add hriem_sq
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 2 (Nat.ceil ((M₀ * M₁ + 1) / ε) + 2), fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.dist_eq, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (one_div_pos.mpr hn_pos)]
    have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
        |φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) -
          φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ))| ≤ M₀ * M₁ / (n : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_mem1 := div_nat_mem_Icc (by omega : 1 ≤ n) (by omega : k ≤ n)
      have hk_mem2 := div_nat_mem_Icc (by omega : 1 ≤ n + 1) (by omega : k ≤ n + 1)
      have hdx := nat_div_succ_sub_le (k := k) (n := n) (by omega) (by omega)
      rw [← mul_sub, abs_mul]
      calc |φ ((k : ℝ) / (n : ℝ))| *
              |φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ))|
          ≤ M₀ * (M₁ * |(k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ)|) :=
            mul_le_mul (hb₀ _ hk_mem1) (hlip _ hk_mem1 _ hk_mem2) (abs_nonneg _) hM₀
        _ ≤ M₀ * (M₁ * (1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdx hM₁) hM₀
        _ = M₀ * M₁ / (n : ℝ) := by ring
    have hsum_le :
        |∑ k ∈ Finset.Icc 1 (n - 1),
          (φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) -
            φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / (n : ℝ)))| ≤
        (n : ℝ) * (M₀ * M₁ / (n : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 + 1 - 1 ≤ n))
        (by positivity)
    have hgt := (div_lt_iff₀ hε).mp (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn))
    calc (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 (n - 1), _|
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * (M₀ * M₁ / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M₀ * M₁ / (n : ℝ) := by field_simp [hn_pos.ne']
      _ < ε := (div_lt_iff₀ hn_pos).mpr (by linarith)
  have hphi_end : Tendsto (fun n : ℕ ↦ φ ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (φ 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (Nat.ceil ((M₁ + 1) / ε) + 2), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmem := div_nat_mem_Icc (k := n) (n := n + 1) (by omega) (Nat.le_succ n)
    have h1x : |1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ)| = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [show (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) by
            push_cast; field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]; ring,
        abs_of_pos (by positivity)]
    have hgt := (div_lt_iff₀ hε).mp (lt_of_ceil_add_two_le ((le_max_right _ _).trans hn))
    have hmul : M₁ < ε * ((n + 1 : ℕ) : ℝ) := calc
      M₁ < (n : ℝ) * ε := by linarith
      _ ≤ ((n + 1 : ℕ) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hε.le
      _ = ε * ((n + 1 : ℕ) : ℝ) := by ring
    rw [Real.dist_eq]
    calc |φ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ 1|
        = |φ 1 - φ ((n : ℝ) / ((n + 1 : ℕ) : ℝ))| := abs_sub_comm _ _
      _ ≤ M₁ * |1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ)| := hlip _ hmem _ ⟨zero_le_one, le_rfl⟩
      _ = M₁ / ((n + 1 : ℕ) : ℝ) := by rw [h1x]; ring
      _ < ε := (div_lt_iff₀ hnp1_pos).mpr hmul
  have hterm1 :
      Tendsto
        (fun n : ℕ ↦
          alphaSeq β φ K n * alphaSeq β φ K (n + 1) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ((1 / (n : ℝ)) *
              ∑ k ∈ Finset.Icc 1 (n - 1),
                φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ))))
        atTop (𝓝 (∫ x in (0 : ℝ)..1, φ x * φ x)) := by
    simpa [one_mul] using (((hα.mul hα_succ).mul tendsto_nat_div_succ).mul hriem_shift)
  have hterm2 :
      Tendsto
        (fun n : ℕ ↦
          xiSeq β φ K n * alphaSeq β φ K (n + 1) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            φ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (φ 1)) := by
    simpa [one_mul] using (((hξ.mul hα_succ).mul tendsto_nat_div_succ).mul hphi_end)
  refine (hterm1.add hterm2).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hfirst :
      ⟪hVec φ (alphaSeq β φ K n) n, hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ =
        (alphaSeq β φ K n * alphaSeq β φ K (n + 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            φ ((k : ℝ) / (n : ℝ)) * φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [hVec_def, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_hVec_stdBasis,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩) h]
    ring
  have hsecond :
      ⟪xiSeq β φ K n • stdBasis n, hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ =
        xiSeq β φ K n * (alphaSeq β φ K (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          φ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_hVec_stdBasis,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h]
    ring
  rw [inner_add_left, hfirst, hsecond, mul_add]
  field_simp [hn_pos.ne', hnp1_pos.ne']

/-! ### 3. Derivative Approximation and Limit of `S₂ n / (-q_{n-1})` -/

private lemma derivWithin_eq_zero_of_eqOn_Icc {φ : ℝ → ℝ} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) {x : ℝ} (hx : x ∈ Ioo 0 δ) :
    derivWithin φ (Icc 0 1) x = 0 := by
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hδ.2.le⟩
  have hsub : Ioo 0 δ ⊆ Icc (0 : ℝ) 1 := fun y hy ↦ ⟨hy.1.le, hy.2.le.trans hδ.2.le⟩
  have hev : φ =ᶠ[𝓝[Icc 0 1] x] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx))
      fun y hy ↦ hφ_zero y ⟨hy.1.le, hy.2.le⟩
  have hd : HasDerivWithinAt φ 0 (Icc 0 1) x :=
    (hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)).congr_of_eventuallyEq hev
      (hφ_zero x ⟨hx.1.le, hx.2.le⟩)
  exact hd.derivWithin (uniqueDiffOn_Icc_zero_one x hx_mem)

private lemma phi_sub_linear_bound {φ : ℝ → ℝ} (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1)) :
    ∃ M₂ ≥ 0, ∀ ⦃k n : ℕ⦄, 2 ≤ n → k ∈ Finset.Icc 1 (n - 1) →
      |φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ)) -
          derivWithin φ (Icc 0 1) ((k : ℝ) / (n : ℝ)) *
            ((k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ))| ≤ M₂ / (n : ℝ) ^ 2 := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc 0 1)
  have hφ₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ₁ (Icc 0 1) :=
    hφ_smooth.derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  have hφ_diff : DifferentiableOn ℝ φ (Icc 0 1) := hφ_smooth.differentiableOn (by simp)
  obtain ⟨_, _, M₂, hM₂, _, _, hlip₁⟩ := phi_bounds_and_lipschitz hφ₁_smooth
  refine ⟨M₂, hM₂, fun k n hn2 hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  have hn_pos : (0 : ℝ) < n := by positivity
  set a : ℝ := (k : ℝ) / ((n + 1 : ℕ) : ℝ)
  set b : ℝ := (k : ℝ) / (n : ℝ)
  have ha_mem := div_nat_mem_Icc (by omega : 1 ≤ n + 1) (by omega : k ≤ n + 1)
  have hb_mem := div_nat_mem_Icc (by omega : 1 ≤ n) (by omega : k ≤ n)
  have hab : a ≤ b :=
    div_le_div_of_nonneg_left (by positivity) hn_pos (by exact_mod_cast Nat.le_succ n)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha_mem.1 hb_mem.2
  have hba_le : b - a ≤ 1 / (n : ℝ) := by
    have h := nat_div_succ_sub_le (k := k) (n := n) (by omega) (by omega)
    rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h
  let g : ℝ → ℝ := fun t ↦ φ t - φ₁ b * t
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt g (φ₁ t - φ₁ b) (Icc a b) t := fun t ht ↦ by
    have hdφ : HasDerivWithinAt φ (φ₁ t) (Icc a b) t :=
      (hφ_diff t (hsub ht)).hasDerivWithinAt.mono hsub
    have hdlin : HasDerivWithinAt (fun u ↦ φ₁ b * u) (φ₁ b) (Icc a b) t := by
      simpa using ((hasDerivWithinAt_id t (Icc a b)).const_mul (φ₁ b))
    exact hdφ.sub hdlin
  have hbound : ∀ t ∈ Icc a b, ‖φ₁ t - φ₁ b‖ ≤ M₂ / (n : ℝ) := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have htb : |t - b| ≤ 1 / (n : ℝ) := by
      rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1]
    calc |φ₁ t - φ₁ b| ≤ M₂ * |t - b| := hlip₁ b hb_mem t (hsub ht)
      _ ≤ M₂ * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left htb hM₂
      _ = M₂ / (n : ℝ) := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b)
    ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show g a - g b = φ a - φ b - φ₁ b * (a - b) by dsimp [g]; ring,
    ← abs_neg (a - b), neg_sub, abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
  calc |φ a - φ b - φ₁ b * (a - b)| ≤ (M₂ / (n : ℝ)) * (b - a) := hmv
    _ ≤ (M₂ / (n : ℝ)) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hba_le (by positivity)
    _ = M₂ / (n : ℝ) ^ 2 := by ring

private lemma tendsto_S2_div_neg_qParam {β : ℝ} (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    {K : ℕ} (hK2 : 2 ≤ K) (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1))
    (hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1)) :
    Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (n - 1),
          ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ *
            (φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ)))) / (-qParam β (n - 1)))
      atTop
      (𝓝 (-∫ x in (0 : ℝ)..1,
        (x * derivWithin φ (Icc 0 1) x) * (1 + ∫ z in x..1, φ z / z))) := by
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc 0 1)
  have hφ₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ₁ (Icc 0 1) :=
    hφ_smooth.derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  obtain ⟨_, _, M₁, hM₁, _, hb₁, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨M₂, hM₂, hlin_err⟩ := phi_sub_linear_bound hφ_smooth
  obtain ⟨Mψ, hMψ, hJ_nn, hJ_ub, hlipJ, hJ_cont⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hrcoeff := r_coeff_asymptotics hβ₁ hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ hK2 hξ hα
  let g : ℝ → ℝ := fun x ↦ (x * φ₁ x) * (1 + ∫ z in x..1, φ z / z)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuousOn_id.mul hφ₁_smooth.continuousOn).mul (continuousOn_const.add hJ_cont)
  have hriem :
      Tendsto (fun n : ℕ ↦ -((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))))
        atTop (𝓝 (-∫ x in (0 : ℝ)..1, g x)) := by
    simpa using (tendsto_nat_div_succ.neg).mul (tendsto_riemann_sum_Icc_sub_one hg_cont)
  rw [Metric.tendsto_atTop] at hriem ⊢
  intro ε hε
  set ε₁ : ℝ := min 1 (ε / (4 * (M₁ + 1)))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨K₁, _, hK₁⟩ := hrcoeff ε₁ hε₁_pos
  obtain ⟨N_R, hN_R⟩ := hriem (ε / 4) (by positivity)
  set C_err : ℝ := (Mψ + 2) * M₂ + M₁ * Mψ + 1
  refine ⟨max (max 2 N_R)
      (max (Nat.ceil ((K₁ : ℝ) / δ) + 2) (Nat.ceil (4 * C_err / ε) + 2)),
    fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq_pos : 0 < qParam β (n - 1) := qParam_pos hβ₁ (by omega)
  have hK₁_lt : (K₁ : ℝ) < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ.1).mp
      (lt_of_ceil_add_two_le ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hC_gt : 4 * C_err / ε < (n : ℝ) :=
    lt_of_ceil_add_two_le ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hmain :
      |-((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))) -
        (-∫ x in (0 : ℝ)..1, g x)| < ε / 4 := by
    have h := hN_R n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    rwa [Real.dist_eq] at h
  have hrewrite :
      -((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z) *
            (φ₁ ((k : ℝ) / (n : ℝ)) * ((k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    push_cast
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rw [Finset.sum_div]
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      |⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ *
          (φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ))) / (-qParam β (n - 1)) -
        (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z) *
          (φ₁ ((k : ℝ) / (n : ℝ)) * ((k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ)))| ≤
      ((Mψ + 2) * M₂) / (n : ℝ) ^ 2 + (ε₁ + Mψ / (n : ℝ)) * M₁ / (n : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases lt_or_ge k K₁ with hkK₁ | hkK₁
    · have hk_lt_δ : (k : ℝ) / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr (by
        have : (k : ℝ) ≤ K₁ := by exact_mod_cast hkK₁.le
        linarith [mul_comm (n : ℝ) δ])
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_gt_0 : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
      have ha_le_δ : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ δ :=
        (div_le_div_of_nonneg_left (by positivity) hn_pos
          (by exact_mod_cast Nat.le_succ n)).trans hk_lt_δ.le
      have hφ₁_z : φ₁ ((k : ℝ) / (n : ℝ)) = 0 :=
        derivWithin_eq_zero_of_eqOn_Icc hδ hφ_zero ⟨hk_gt_0, hk_lt_δ⟩
      rw [hφ_zero _ ⟨by positivity, ha_le_δ⟩, hφ_zero _ ⟨by positivity, hk_lt_δ.le⟩, hφ₁_z]
      simp only [sub_self, mul_zero, zero_div, zero_mul, abs_zero]
      positivity
    · have hk_mem := div_nat_mem_Icc (by omega : 1 ≤ n) (by omega : k ≤ n)
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        rw [cast_sub_one_real (by omega)]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
      have hkm1_mem := div_nat_mem_Icc (by omega : 1 ≤ n - 1) hk.2
      have hr_est := hK₁ k hkK₁ (n - 1) hk.2
      have hr_div :
          |⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ / (-qParam β (n - 1)) -
              (1 + ∫ z in ((k : ℝ) / ((n - 1 : ℕ) : ℝ))..1, φ z / z)| ≤ ε₁ := by
        rw [show ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ / (-qParam β (n - 1)) -
              (1 + ∫ z in ((k : ℝ) / ((n - 1 : ℕ) : ℝ))..1, φ z / z) =
            (⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ -
              (-qParam β (n - 1)) * (1 + ∫ z in ((k : ℝ) / ((n - 1 : ℕ) : ℝ))..1, φ z / z)) /
              (-qParam β (n - 1)) by field_simp [hq_pos.ne']; ring,
          abs_div, abs_neg, abs_of_pos hq_pos]
        exact (div_le_iff₀ hq_pos).mpr hr_est
      have hJ_shift :
          |(∫ z in ((k : ℝ) / ((n - 1 : ℕ) : ℝ))..1, φ z / z) -
              (∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)| ≤ Mψ / (n : ℝ) := by
        refine (hlipJ _ hkm1_mem _ hk_mem).trans ?_
        have heq :
            (k : ℝ) / (n : ℝ) - (k : ℝ) / ((n - 1 : ℕ) : ℝ) =
              -((k : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
          field_simp [hn_pos.ne', hnm1_pos.ne']; rw [cast_sub_one_real (by omega)]; ring
        have hle1 : |(k : ℝ) / (n : ℝ) - (k : ℝ) / ((n - 1 : ℕ) : ℝ)| ≤ 1 / (n : ℝ) := by
          rw [heq, abs_neg, abs_of_nonneg (by positivity),
            div_le_div_iff₀ (mul_pos hn_pos hnm1_pos) hn_pos]
          have hknm1 : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk.2
          nlinarith
        calc Mψ * |(k : ℝ) / (n : ℝ) - (k : ℝ) / ((n - 1 : ℕ) : ℝ)|
            ≤ Mψ * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hle1 hMψ
          _ = Mψ / (n : ℝ) := by ring
      set r_val : ℝ := ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ / (-qParam β (n - 1))
      set j₁ : ℝ := ∫ z in ((k : ℝ) / ((n - 1 : ℕ) : ℝ))..1, φ z / z
      set j_val : ℝ := 1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z
      have hr_diff : |r_val - j_val| ≤ ε₁ + Mψ / (n : ℝ) := calc
        |r_val - j_val|
            = |(r_val - (1 + j₁)) + (j₁ - (j_val - 1))| := by congr 1; dsimp [j_val]; ring
        _ ≤ |r_val - (1 + j₁)| + |j₁ - (j_val - 1)| := abs_add_le _ _
        _ ≤ ε₁ + Mψ / (n : ℝ) := add_le_add hr_div (by simpa [j_val] using hJ_shift)
      have hr_ub : |r_val| ≤ Mψ + 2 := by
        have hε₁_le : ε₁ ≤ 1 := min_le_left _ _
        have hJ_abs : |1 + j₁| ≤ Mψ + 1 := by
          rw [abs_of_nonneg (by linarith [hJ_nn _ hkm1_mem])]
          linarith [hJ_ub _ hkm1_mem]
        calc |r_val| = |(r_val - (1 + j₁)) + (1 + j₁)| := by congr 1; ring
          _ ≤ |r_val - (1 + j₁)| + |1 + j₁| := abs_add_le _ _
          _ ≤ 1 + (Mψ + 1) := add_le_add (hr_div.trans hε₁_le) hJ_abs
          _ = Mψ + 2 := by ring
      have hdx_le := nat_div_succ_sub_le (k := k) (n := n) (by omega) (by omega)
      set d_phi : ℝ := φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ))
      set d_lin : ℝ := φ₁ ((k : ℝ) / (n : ℝ)) * ((k : ℝ) / ((n + 1 : ℕ) : ℝ) - (k : ℝ) / (n : ℝ))
      rw [show ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ * d_phi / (-qParam β (n - 1)) - j_val * d_lin =
          r_val * (d_phi - d_lin) + (r_val - j_val) * d_lin by dsimp [r_val]; ring]
      have ha1 : |r_val * (d_phi - d_lin)| ≤ ((Mψ + 2) * M₂) / (n : ℝ) ^ 2 := by
        rw [abs_mul]
        calc |r_val| * |d_phi - d_lin|
            ≤ (Mψ + 2) * (M₂ / (n : ℝ) ^ 2) :=
              mul_le_mul hr_ub (hlin_err hn2 (Finset.mem_Icc.mpr hk)) (abs_nonneg _) (by positivity)
          _ = ((Mψ + 2) * M₂) / (n : ℝ) ^ 2 := by ring
      have ha2 : |(r_val - j_val) * d_lin| ≤ (ε₁ + Mψ / (n : ℝ)) * M₁ / (n : ℝ) := by
        rw [abs_mul]
        have hd_lin : |d_lin| ≤ M₁ * (1 / (n : ℝ)) := by
          dsimp [d_lin]; rw [abs_mul]
          exact mul_le_mul (hb₁ _ hk_mem) hdx_le (abs_nonneg _) hM₁
        calc |r_val - j_val| * |d_lin|
            ≤ (ε₁ + Mψ / (n : ℝ)) * (M₁ * (1 / (n : ℝ))) :=
              mul_le_mul hr_diff hd_lin (abs_nonneg _) (by positivity)
          _ = (ε₁ + Mψ / (n : ℝ)) * M₁ / (n : ℝ) := by ring
      exact (abs_add_le _ _).trans (add_le_add ha1 ha2)
  have hsum_err :
      |∑ k ∈ Finset.Icc 1 (n - 1),
          ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ *
            (φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ))) / (-qParam β (n - 1)) -
        (-((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))))| <
        3 * (ε / 4) := by
    rw [hrewrite, ← Finset.sum_sub_distrib]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h1
    have hcard : ((n - 1 + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : n - 1 + 1 - 1 ≤ n)
    have h2 :
        ((n - 1 + 1 - 1 : ℕ) : ℝ) *
            (((Mψ + 2) * M₂) / (n : ℝ) ^ 2 + (ε₁ + Mψ / (n : ℝ)) * M₁ / (n : ℝ)) ≤
          (Mψ + 2) * M₂ / (n : ℝ) + M₁ * ε₁ + M₁ * Mψ / (n : ℝ) := by
      calc _ ≤ (n : ℝ) *
              (((Mψ + 2) * M₂) / (n : ℝ) ^ 2 + (ε₁ + Mψ / (n : ℝ)) * M₁ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (Mψ + 2) * M₂ / (n : ℝ) + M₁ * ε₁ + M₁ * Mψ / (n : ℝ) := by
            field_simp [hn_pos.ne']
            ring
    have hε₁_bound : M₁ * ε₁ ≤ ε / 4 := by
      have hle : ε₁ ≤ ε / (4 * (M₁ + 1)) := min_le_right _ _
      calc M₁ * ε₁ ≤ M₁ * (ε / (4 * (M₁ + 1))) := mul_le_mul_of_nonneg_left hle hM₁
        _ ≤ ε / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hn_bound : (Mψ + 2) * M₂ / (n : ℝ) + M₁ * Mψ / (n : ℝ) < ε / 2 := by
      have hmul : 4 * C_err < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hC_gt
      have hpos_en : 0 < ε * (n : ℝ) := mul_pos hε hn_pos
      have heq : (Mψ + 2) * M₂ / (n : ℝ) + M₁ * Mψ / (n : ℝ) =
          ((Mψ + 2) * M₂ + M₁ * Mψ) / (n : ℝ) := by ring
      rw [heq, div_lt_iff₀ hn_pos]
      dsimp [C_err] at hmul
      linarith
    linarith
  rw [Real.dist_eq]
  set S_lhs : ℝ := ∑ k ∈ Finset.Icc 1 (n - 1),
    ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ *
      (φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ))) / (-qParam β (n - 1))
  set R_mid : ℝ := -((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
    ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ)))
  set I_rhs : ℝ := -∫ x in (0 : ℝ)..1, g x
  change |S_lhs - I_rhs| < ε
  calc |S_lhs - I_rhs|
      = |(S_lhs - R_mid) + (R_mid - I_rhs)| := by congr 1; ring
    _ ≤ |S_lhs - R_mid| + |R_mid - I_rhs| := abs_add_le _ _
    _ < 3 * (ε / 4) + ε / 4 := add_lt_add hsum_err hmain
    _ = ε := by ring

/-! ### 4. Ratio Asymptotics `\eqref{alpha-asymptotics-equation}` and `bar-alpha-lemma` -/

/-- Consecutive scaling ratio asymptotics `\eqref{alpha-asymptotics-equation}`:
`α_{n+1} / α_n - 1 = o(n⁻¹)`. -/
theorem alphaSeq_ratio_asymptotics {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β))
    {K : ℕ} (hK2 : 2 ≤ K) (hcond : ∀ n ≥ K, stepConditions β φ K n)
    (hα_nonneg : ∀ n ≥ K, 0 ≤ alphaSeq β φ K n)
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1)) :
    (fun n : ℕ ↦ alphaSeq β φ K (n + 1) / alphaSeq β φ K n - 1) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1) :=
    alphaSeq_tendsto_one hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_vanish hφ_eq1 hK2 hα_nonneg hξ
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  let L : ℕ → ℝ := fun n ↦
    ⟪rSeq β φ K n, hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ /
      ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ
  let Q : ℕ → ℝ := fun n ↦ qParam β n / qParam β (n - 1)
  let E : ℕ → ℝ := fun n ↦
    qParam β n *
        ⟪hVec φ (alphaSeq β φ K n) n + xiSeq β φ K n • stdBasis n,
          hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ /
      ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ
  let R : ℕ → ℝ := fun n ↦
    ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ /
      ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ
  let S₁ : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc 1 (n - 1), ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ * φ ((k : ℝ) / (n : ℝ))
  let S₂ : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc 1 (n - 1),
      ⟪rSeq β φ K (n - 1), stdBasis k⟫_ℝ *
        (φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) - φ ((k : ℝ) / (n : ℝ)))
  let D : ℕ → ℝ := fun n ↦ 1 + S₂ n / S₁ n
  have hL_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (L n - 1)) atTop (𝓝 (β - 1)) := by
    refine (tendsto_rhsH_ratio_mul_nat hβ₀ hβ₁).congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with n hn
    dsimp only [L]
    have h1 := inner_rSeq_hVec_self hK2 hn (hcond (n - 1) (by omega)) (hcond n (by omega))
    have h2 := inner_rSeq_hVec_self hK2 (by omega : K + 1 ≤ n + 1) (hcond n (by omega))
      (hcond (n + 1) (by omega))
    rw [Nat.add_sub_cancel] at h2
    rw [h1, h2]
  have hQ_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Q n - 1)) atTop (𝓝 (β - 1)) :=
    tendsto_qParam_ratio_mul_nat hβ₁
  have hQ_lim : Tendsto Q atTop (𝓝 1) := tendsto_of_mul_nat_tendsto hQ_mul
  set c₁ : ℝ := (-(1 - 2 * β) / β) * ((∫ x in (0 : ℝ)..1, φ x * φ x) + φ 1)
  have hE_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * E n) atTop (𝓝 c₁) := by
    have hcomb := (tendsto_qParam_div_rhsH hβ₀ hβ₁).mul
      (tendsto_mul_nat_inner_hVec_add_xi hφ_smooth hα hξ)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with n hn
    dsimp only [E, Pi.mul_apply]
    rw [inner_rSeq_hVec_self hK2 hn (hcond (n - 1) (by omega)) (hcond n (by omega))]
    ring
  have hR_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (R n - 1)) atTop (𝓝 c₁) := by
    have hlim : ((β - 1) - (β - 1) + c₁) / 1 = c₁ := by ring
    have hcomb := ((hL_mul.sub hQ_mul).add hE_mul).div hQ_lim one_ne_zero
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1), eventually_rhsH_neg hβ₀ hβ₁] with n hn hrhs
    have hqn : qParam β n ≠ 0 := qParam_ne_zero hβ₁ (by omega)
    have hqm1 : qParam β (n - 1) ≠ 0 := qParam_ne_zero hβ₁ (by omega)
    have hQ_ne : Q n ≠ 0 := div_ne_zero hqn hqm1
    have hinner_eq := inner_rSeq_hVec_self hK2 hn (hcond (n - 1) (by omega)) (hcond n (by omega))
    have hden_ne : ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ ≠ 0 := by
      rw [hinner_eq]; exact hrhs.ne
    have hstep := rSeq_step_qRatio hβ₁ φ hK2 (by omega : K ≤ n)
    have hL_id : L n = Q n * R n - E n := by
      dsimp only [L, Q, R, E]
      rw [hstep, sub_sub, ← smul_smul, ← smul_add, inner_sub_left, inner_smul_left,
        inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      field_simp [hden_ne]
    dsimp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply]
    have hR_id : R n = (L n + E n) / Q n := by
      rw [hL_id]; field_simp [hQ_ne]; ring
    rw [hR_id]
    field_simp [hQ_ne]
    ring
  have hR_lim : Tendsto R atTop (𝓝 1) := tendsto_of_mul_nat_tendsto hR_mul
  set A : ℝ := β / (1 - 2 * β)
  have hA_pos : 0 < A := div_pos hβ₀ (by linarith)
  have hS₁_lim :
      Tendsto (fun n : ℕ ↦ S₁ n / (-qParam β (n - 1) * (n : ℝ))) atTop (𝓝 A) := by
    have hcomb := (tendsto_rhsH_div_qParam_prev hβ₁).div hα one_ne_zero
    rw [div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1),
      (tendsto_order.mp hα).1 (1 / 2) (by norm_num)] with n hn hα_gt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hqm1 : qParam β (n - 1) ≠ 0 := qParam_ne_zero hβ₁ (by omega)
    have hα_ne : alphaSeq β φ K n ≠ 0 := by linarith
    have hinner_S₁ :
        ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ =
          (alphaSeq β φ K n / (n : ℝ)) * S₁ n := by
      rw [hVec_def, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right]
      ring
    have hrhs := inner_rSeq_hVec_self hK2 hn (hcond (n - 1) (by omega)) (hcond n (by omega))
    rw [hinner_S₁] at hrhs
    have hS₁_eq :
        S₁ n = (n : ℝ) * (qParam β n - gammaParam β n * (n : ℝ) ^ (-1 + 2 * β)) /
          alphaSeq β φ K n := by
      rw [← hrhs]; field_simp [hn_pos.ne', hα_ne]
    dsimp only [Pi.div_apply]
    rw [hS₁_eq]
    field_simp [hqm1, hn_pos.ne', hα_ne]
  set c₂ : ℝ :=
    -∫ x in (0 : ℝ)..1, (x * derivWithin φ (Icc 0 1) x) * (1 + ∫ z in x..1, φ z / z)
  have hS₂_lim : Tendsto (fun n : ℕ ↦ S₂ n / (-qParam β (n - 1))) atTop (𝓝 c₂) :=
    tendsto_S2_div_neg_qParam hβ₁ hφ_smooth hφ_nonneg hδ hφ_zero hK2 hξ hα
  have hD_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (D n - 1)) atTop (𝓝 (c₂ / A)) := by
    have hcomb := hS₂_lim.div hS₁_lim hA_pos.ne'
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_order.mp hS₁_lim).1 (A / 2) (by linarith)] with n hn2 hS₁_gt
    have hn_pos : (0 : ℝ) < n := by positivity
    have hqm1_pos : 0 < qParam β (n - 1) := qParam_pos hβ₁ (by omega)
    have hS₁_ne : S₁ n ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hS₁_gt; linarith
    dsimp only [D, Pi.div_apply]
    rw [add_sub_cancel_left]
    field_simp [hqm1_pos.ne', hn_pos.ne', hS₁_ne]
  have hD_lim : Tendsto D atTop (𝓝 1) := tendsto_of_mul_nat_tendsto hD_mul
  set κ : ℝ := c₁ + 1 - c₂ / A
  have hdrift :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (alphaSeq β φ K (n + 1) / alphaSeq β φ K n - 1))
        atTop (𝓝 κ) := by
    have hcomb := ((hR_mul.add hR_lim).sub hD_mul).div hD_lim one_ne_zero
    rw [div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1),
      (tendsto_order.mp hα).1 (1 / 2) (by norm_num),
      (tendsto_order.mp hS₁_lim).1 (A / 2) (by linarith),
      (tendsto_order.mp hD_lim).1 (1 / 2) (by norm_num)]
      with n hn hα_gt hS₁_gt hD_gt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hqm1_pos : 0 < qParam β (n - 1) := qParam_pos hβ₁ (by omega)
    have hS₁_ne : S₁ n ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hS₁_gt; linarith
    have hD_ne : D n ≠ 0 := by linarith
    have hα_ne : alphaSeq β φ K n ≠ 0 := by linarith
    have hinner_n :
        ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K n) n⟫_ℝ =
          (alphaSeq β φ K n / (n : ℝ)) * S₁ n := by
      rw [hVec_def, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right]
      ring
    have hinner_np1 :
        ⟪rSeq β φ K (n - 1), hVec φ (alphaSeq β φ K (n + 1)) (n + 1)⟫_ℝ =
          (alphaSeq β φ K (n + 1) / ((n + 1 : ℕ) : ℝ)) * (S₁ n + S₂ n) := by
      rw [hVec_def, Nat.add_sub_cancel, inner_sum,
        show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1),
        show n - 1 + 1 = n by omega, inner_smul_right,
        components_of_r_gt β φ (by omega) (by omega) (by omega), mul_zero, add_zero]
      have hsplit :
          ∑ k ∈ Finset.Icc 1 (n - 1),
              ⟪rSeq β φ K (n - 1),
                ((alphaSeq β φ K (n + 1) / ((n + 1 : ℕ) : ℝ)) *
                  φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) • stdBasis k⟫_ℝ =
            (alphaSeq β φ K (n + 1) / ((n + 1 : ℕ) : ℝ)) * (S₁ n + S₂ n) := by
        dsimp only [S₁, S₂]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_right]
        ring
      exact hsplit
    have hR_prod :
        R n =
          (alphaSeq β φ K (n + 1) / alphaSeq β φ K n) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * D n := by
      dsimp only [R, D]
      rw [hinner_np1, hinner_n]
      field_simp [hn_pos.ne', hnp1_pos.ne', hS₁_ne, hα_ne]
    have hα_ratio :
        alphaSeq β φ K (n + 1) / alphaSeq β φ K n =
          R n * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) / D n := by
      rw [hR_prod]
      field_simp [hn_pos.ne', hnp1_pos.ne', hD_ne]
    dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply]
    rw [hα_ratio]
    push_cast
    field_simp [hn_pos.ne', hD_ne]
    ring
  have hκ0 : κ = 0 := kappa_eq_zero_of_tendsto_one hα hdrift
  rw [hκ0] at hdrift
  exact isLittleO_inv_of_tendsto_mul_nat hdrift

/-- Complete Proposition `bar-alpha-lemma` (`α_n → 1`, `α_{n+1} / α_n - 1 = o(n⁻¹)`, and uniform
residual coordinate asymptotics `<r_n, e_k> = -q_n (1 + ∫_{k/n}^1 φ(z)/z dz + o_k(1))`). -/
theorem bar_alpha_lemma {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β))
    {K : ℕ} (hK2 : 2 ≤ K) (hcond : ∀ n ≥ K, stepConditions β φ K n)
    (hα_nonneg : ∀ n ≥ K, 0 ≤ alphaSeq β φ K n)
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1)) :
    Tendsto (alphaSeq β φ K) atTop (𝓝 1) ∧
    ((fun n : ℕ ↦ alphaSeq β φ K (n + 1) / alphaSeq β φ K n - 1) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ))) ∧
    (∀ ε > 0, ∃ K₁ ≥ K, ∀ k ≥ K₁, ∀ n ≥ k,
      |⟪rSeq β φ K n, stdBasis k⟫_ℝ -
        (-qParam β n) * (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)| ≤
          ε * qParam β n) := by
  have hα := alphaSeq_tendsto_one hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_vanish hφ_eq1 hK2 hα_nonneg hξ
  exact ⟨hα,
    alphaSeq_ratio_asymptotics hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_vanish hφ_eq1 hK2 hcond hα_nonneg hξ,
    r_coeff_asymptotics hβ₁ hφ_smooth hφ_nonneg hφ_vanish hK2 hξ hα⟩

end Papers.arxiv_2307_07679

end
