module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.Preliminaries
public import Papers.arxiv_2309_02672.CoordinateSampling
public import Papers.arxiv_2309_02672.TwiceSampling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Formalization Notes and Sharp Repairs for Twice Sampling

Formalization of three repairable source discrepancies in `arXiv:2309.02672v2`
(`main4-twiceSP.tex` and `appen2-ts.tex`) under standard Lean axioms:

1. **Theorem 5.3 & Appendix F (`main4-twiceSP.tex:62-66`, `appen2-ts.tex:125-187`)**:
   `c_inf ^ 2 / (2 * σ ^ 2) = τ / d₀` holds only for `p = 2`; at `p = 1` the bound tends to
   `0 ≠ α * q ^ 2 * τ`, `d₀ ^ (2 / p - 1) * coordSamplingBound → α * q ^ 2 * τ` repairs
   `p ∈ (0, 2]`, and at `d₀ = 1` the small-`q` `v = 2` term scales with `exp (2 * τ) - 1`.
2. **Corollary 5.5 & Appendix H (`main4-twiceSP.tex:126-131`, `appen2-ts.tex:327-370`)**:
   for `0 < q₁ ≤ 1`, `0 < q₂ < 1`, `τ > 0`, `0 < d₀`, `twiceSamplingAsympBound` is strictly
   below the finite-`d₀` bound; `p = 1` tends to `0`, while `p = 2` converges as `d₀ → ∞`.
3. **Appendix G Eq. (36) (`appen2-ts.tex:271-278`)**: at `α = 3`, `q₁ = 1/20`, `N(0, 1)`, `N(3, 1)`,
   Eq. (36) is `39691 / 40000 + (627 / 80000) * exp 9 - (9 / 80000) * exp 27 < 0`, whereas
   `1 ≤ H_3(P₀ ‖ (1 - q₁) P₀ + q₁ P₁) < ⊤`. Theorem 5.4 holds without Eq. (36).
-/

public section
noncomputable section

namespace Papers.arxiv_2309_02672

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Filter Set

/-! ### Section 1: Erratum 1 — Theorem 5.3 and Appendix F -/

/-- Under `c_inf(d₀) = c_p * d₀ ^ (-1 / p)` (`d₀ > 0`, `p ≠ 0`, `c_p ≥ 0`),
`d₀ * c_inf(d₀) ^ p = c_p ^ p`. -/
theorem mul_rpow_neg_one_div_pow_eq {d₀ p c_p : ℝ} (hd₀ : 0 < d₀) (hp : p ≠ 0)
    (hc_p : 0 ≤ c_p) : d₀ * (c_p * d₀ ^ (-1 / p)) ^ p = c_p ^ p := by
  rw [Real.mul_rpow hc_p (Real.rpow_nonneg hd₀.le _), ← Real.rpow_mul hd₀.le,
    show (-1 / p) * p = -1 by field_simp [hp], Real.rpow_neg_one]
  field_simp [hd₀.ne']

private theorem rpow_mul_coordSamplingBound_eq_tau (α : ℕ) (q : ℝ) {σ c_p p d₀ : ℝ}
    (hσ : σ ≠ 0) (hd₀ : 0 < d₀) :
    d₀ ^ (2 / p - 1) * coordSamplingBound α d₀ q σ (c_p * d₀ ^ (-1 / p)) =
      coordSamplingTauBound α q (c_p ^ 2 / (2 * σ ^ 2)) (d₀ ^ (2 / p)) := by
  rw [coordSamplingBound_def, subsampledGaussianMoment_def, coordSamplingTauBound_def]
  have hd₀_pow : d₀ ^ (2 / p - 1) * d₀ = d₀ ^ (2 / p) := by
    nth_rw 2 [← Real.rpow_one d₀]; rw [← Real.rpow_add hd₀, sub_add_cancel]
  have hc_sq : (c_p * d₀ ^ (-1 / p)) ^ 2 = c_p ^ 2 / d₀ ^ (2 / p) := by
    rw [mul_pow, ← Real.rpow_natCast (d₀ ^ (-1 / p)) 2, ← Real.rpow_mul hd₀.le,
      show (-1 / p) * (2 : ℕ) = -(2 / p) by push_cast; ring,
      Real.rpow_neg hd₀.le, ← div_eq_mul_inv]
  rw [← mul_assoc, ← mul_div_assoc, hd₀_pow]; congr 2; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 2; rw [hc_sq]; field_simp [hσ]

/-- **Sharp repair of Theorem 5.3 for general `p > 0`**: with `c_inf(d₀) = c_p * d₀ ^ (-1 / p)`
and `τ = c_p ^ 2 / (2 * σ ^ 2)`, `d₀ ^ (2 / p - 1) * coordSamplingBound ... → α * q ^ 2 * τ`. -/
theorem tendsto_coordSamplingBound_general_p_mul_rpow {α : ℕ} (hα : 2 ≤ α) (q : ℝ)
    {σ c_p p : ℝ} (hσ : σ ≠ 0) (hp : 0 < p) :
    Tendsto
      (fun d₀ : ℝ ↦ d₀ ^ (2 / p - 1) * coordSamplingBound α d₀ q σ (c_p * d₀ ^ (-1 / p)))
      atTop (nhds ((α : ℝ) * q ^ 2 * (c_p ^ 2 / (2 * σ ^ 2)))) := by
  refine ((tendsto_coordSamplingTauBound_atTop hα q (c_p ^ 2 / (2 * σ ^ 2))).comp
    (tendsto_rpow_atTop (div_pos zero_lt_two hp))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₀ hd₀
  exact (rpow_mul_coordSamplingBound_eq_tau α q hσ hd₀).symm

/-- **Sharp repair of Theorem 5.3 at `p = 2`**: `coordSamplingBound α d₀ q σ (c_p / √d₀)`
converges to `α * q ^ 2 * (c_p ^ 2 / (2 * σ ^ 2))`. -/
theorem tendsto_coordSamplingBound_p_eq_two {α : ℕ} (hα : 2 ≤ α) (q : ℝ)
    {σ c_p : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun d₀ : ℝ ↦ coordSamplingBound α d₀ q σ (c_p / Real.sqrt d₀))
      atTop (nhds ((α : ℝ) * q ^ 2 * (c_p ^ 2 / (2 * σ ^ 2)))) := by
  refine (tendsto_coordSamplingBound_general_p_mul_rpow hα q hσ zero_lt_two).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₀ hd₀
  rw [show (2 / (2 : ℝ) - 1) = 0 by norm_num, Real.rpow_zero, one_mul, neg_div,
    Real.rpow_neg hd₀.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- **Sharp repair of Theorem 5.3 for `0 < p < 2`**: `coordSamplingBound` converges to `0`. -/
theorem tendsto_coordSamplingBound_zero_of_p_lt_two {α : ℕ} (hα : 2 ≤ α) (q : ℝ)
    {σ c_p p : ℝ} (hσ : σ ≠ 0) (hp0 : 0 < p) (hp2 : p < 2) :
    Tendsto (fun d₀ : ℝ ↦ coordSamplingBound α d₀ q σ (c_p * d₀ ^ (-1 / p)))
      atTop (nhds 0) := by
  have hprod := (tendsto_rpow_neg_atTop (sub_pos.mpr ((one_lt_div hp0).mpr hp2))).mul
    (tendsto_coordSamplingBound_general_p_mul_rpow hα q hσ (c_p := c_p) hp0)
  rw [zero_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₀ hd₀
  rw [← mul_assoc, ← Real.rpow_add hd₀, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Erratum 1 disproof at `p = 1`**: for `α ≥ 2`, `q ≠ 0`, `σ ≠ 0`, `c_p ≠ 0`, taking `p = 1`
(`c_inf = c_p / d₀`) yields `coordSamplingBound α d₀ q σ (c_p / d₀) → 0 ≠ α q² τ`. -/
theorem thm5_3_not_tendsto_of_p_eq_one {α : ℕ} (hα : 2 ≤ α)
    {q σ c_p : ℝ} (hq : q ≠ 0) (hσ : σ ≠ 0) (hc_p : c_p ≠ 0) :
    let τ := c_p ^ 2 / (2 * σ ^ 2)
    Tendsto (fun d₀ : ℝ ↦ coordSamplingBound α d₀ q σ (c_p / d₀)) atTop (nhds 0) ∧
    ¬ Tendsto (fun d₀ : ℝ ↦ coordSamplingBound α d₀ q σ (c_p / d₀))
        atTop (nhds ((α : ℝ) * q ^ 2 * τ)) := by
  intro τ
  have hzero : Tendsto (fun d₀ : ℝ ↦ coordSamplingBound α d₀ q σ (c_p / d₀)) atTop (nhds 0) := by
    refine (tendsto_coordSamplingBound_zero_of_p_lt_two hα q hσ (c_p := c_p) zero_lt_one
      one_lt_two).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₀ hd₀
    rw [show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨hzero, fun hlim ↦ mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (pow_ne_zero 2 hq)) (div_ne_zero (pow_ne_zero 2 hc_p) (by positivity))
    (tendsto_nhds_unique hlim hzero)⟩

/-- **Concrete `p = 1` counterexample to Theorem 5.3**: at `α = 2`, `p = 1`, `q = 1 / 2`,
`σ = 1`, `c_p = 1`, Theorem 5.2 holds for all `d₀ ≥ 1` while the bound converges to `0 ≠ 1 / 4`. -/
theorem thm5_3_counterexample :
    (∀ d₀ : ℕ, 0 < d₀ → (d₀ : ℝ) * (1 / (d₀ : ℝ)) ^ (1 : ℝ) = (1 : ℝ) ^ (1 : ℝ)) ∧
    (∀ d d₀ : ℕ, 0 < d₀ → d₀ ≤ d →
      ∀ s ∈ lpLinfSensitivitySet (d := d) 1 1 (1 / (d₀ : ℝ)),
        coordSamplingLoss 2 (1 / 2) 1 s ≤ coordSamplingBound 2 d₀ (1 / 2) 1 (1 / (d₀ : ℝ))) ∧
    Tendsto (fun d₀ : ℝ ↦ coordSamplingBound 2 d₀ (1 / 2) 1 (1 / d₀)) atTop (nhds 0) ∧
    ¬ Tendsto (fun d₀ : ℝ ↦ coordSamplingBound 2 d₀ (1 / 2) 1 (1 / d₀))
        atTop (nhds ((2 : ℝ) * (1 / 2 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) := by
  refine ⟨fun d₀ hd₀ ↦ by simp [(Nat.cast_pos.mpr hd₀).ne'], fun d d₀ hd₀ _ s hs ↦ ?_,
    thm5_3_not_tendsto_of_p_eq_one le_rfl (by norm_num) one_ne_zero one_ne_zero⟩
  have hd₀' : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀
  exact coordSamplingLoss_le_coordSamplingBound le_rfl (by norm_num) (by norm_num)
    zero_lt_one (by norm_num) (one_div_pos.mpr hd₀') zero_lt_one (by simp [hd₀'.ne']) hs

/-- As `τ → ∞`, `(exp (2 * τ) - 1) / (exp τ - 1) → ∞` (`appen2-ts.tex:169-173`). -/
theorem tendsto_exp_two_mul_sub_one_div :
    Tendsto (fun τ : ℝ ↦ (Real.exp (2 * τ) - 1) / (Real.exp τ - 1)) atTop atTop := by
  refine (Real.tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hsub : Real.exp τ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hτ).ne'
  rw [show Real.exp (2 * τ) - 1 = (Real.exp τ - 1) * (Real.exp τ + 1) by
      rw [show (2 * τ : ℝ) = τ + τ by ring, Real.exp_add]; ring,
    mul_div_cancel_left₀ _ hsub]

private theorem not_exists_exp_two_mul_le {a : ℝ} (ha : 0 < a) :
    ¬ ∃ C : ℝ, ∀ τ > 0, a * (Real.exp (2 * τ) - 1) ≤ C * (Real.exp τ - 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨τ, hgt, hτ⟩ := ((tendsto_exp_two_mul_sub_one_div.eventually_gt_atTop (C / a)).and
    (eventually_gt_atTop 0)).exists
  linarith [hC τ hτ, (div_lt_div_iff₀ ha (sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ))).mp hgt]

/-- **Refutation of the small-`q` `exp τ - 1` scaling (`d₀ = 1`)**: for `α ≥ 2`, neither
`(α / 2) * (exp (2 * τ) - 1)` nor `coordSamplingTauBound α q τ 1` in the small-`q` regime is
bounded by `C * (exp τ - 1)` (resp. `C * α * q ^ 2 * (exp τ - 1)`). -/
theorem not_small_q_exp_tau_sub_one_bound {α : ℕ} (hα : 2 ≤ α) :
    (¬ ∃ C : ℝ, ∀ τ > 0, ((α : ℝ) / 2) * (Real.exp (2 * τ) - 1) ≤ C * (Real.exp τ - 1)) ∧
    (¬ ∃ C : ℝ, ∀ τ > 0, ∀ q ∈ Set.Ioc (0 : ℝ) 1,
      q < 1 / (2 * (α : ℝ) * Real.exp ((α : ℝ) * τ)) →
      q ^ (1 / 6 : ℝ) ≤ 1 / ((α : ℝ) * Real.exp ((α : ℝ) * τ)) →
      coordSamplingTauBound α q τ 1 ≤ C * ((α : ℝ) * q ^ 2 * (Real.exp τ - 1))) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨not_exists_exp_two_mul_le (half_pos hα_pos), ?_⟩
  rintro ⟨C, hC⟩; apply not_exists_exp_two_mul_le (half_pos hα_pos)
  refine ⟨C * (α : ℝ), fun τ hτ ↦ ?_⟩
  have hq_rpow : Tendsto (fun q : ℝ ↦ q ^ (1 / 6 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 := (continuousAt_id (x := (0 : ℝ))).rpow_const (p := 1 / 6) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (tendsto_coordSamplingTauBound_one_div_sq_zero hα τ) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one),
    nhdsWithin_le_nhds (eventually_lt_nhds (by positivity :
      (0 : ℝ) < 1 / (2 * (α : ℝ) * Real.exp ((α : ℝ) * τ)))),
    (hq_rpow.eventually (eventually_lt_nhds (by positivity :
      (0 : ℝ) < 1 / ((α : ℝ) * Real.exp ((α : ℝ) * τ))))).mono fun _ h ↦ h.le]
    with q hq0 hq1 hs1 hs2
  rw [div_le_iff₀ (sq_pos_of_pos (Set.mem_Ioi.mp hq0))]
  exact (hC τ hτ q ⟨hq0, hq1⟩ hs1 hs2).trans_eq (by ring)

/-! ### Section 2: Erratum 2 — Corollary 5.5 and Appendix H -/

/-- **Strict finite-`d₀` Jensen gap**: for `2 ≤ v`, `0 < q₂ < 1`, `0 < τ`, and finite `0 < d₀`,
`v * q₂ ^ 2 * τ < coordSamplingTauBound v q₂ τ d₀`. -/
theorem v_mul_sq_mul_tau_lt_coordSamplingTauBound {v : ℕ} (hv : 2 ≤ v)
    {q₂ τ d₀ : ℝ} (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1) (hτ : 0 < τ) (hd₀ : 0 < d₀) :
    (v : ℝ) * q₂ ^ 2 * τ < coordSamplingTauBound v q₂ τ d₀ := by
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < v))
  let p : ℕ → ℝ := fun k ↦ (Nat.choose v k : ℝ) * (1 - q₂) ^ (v - k) * q₂ ^ k
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) - 1) * τ / d₀
  let u₀ : ℝ := (v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ / d₀
  have hp_sum : ∑ k ∈ Finset.range (v + 1), p k = 1 := by
    have h := add_pow q₂ (1 - q₂) v; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by dsimp [p]; ring).trans h.symm
  have hpx_sum : ∑ k ∈ Finset.range (v + 1), p k * x k = u₀ := by
    have hr : Finset.range (v + 1) = insert 0 (insert 1 (Finset.Icc 2 v)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ∑ k ∈ Finset.Icc 2 v, p k * x k = (∑ k ∈ Finset.Icc 2 v, (Nat.choose v k : ℝ) *
        (1 - q₂) ^ (v - k) * q₂ ^ k * ((k : ℝ) * ((k : ℝ) - 1))) * (τ / d₀) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [p, x]; ring
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [x, Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add, Nat.cast_one, sub_self]
    rw [h2, sum_binomial_falling_two hv q₂]; dsimp [u₀]; ring
  have h1q : 0 < 1 - q₂ := sub_pos.mpr hq₂1
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hle : ∀ k ∈ Finset.range (v + 1), p k * (1 + (x k - u₀)) ≤ p k * Real.exp (x k - u₀) :=
    fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x k - u₀)])
      (by dsimp [p]; positivity)
  have hlt0 : p 0 * (1 + (x 0 - u₀)) < p 0 * Real.exp (x 0 - u₀) := by
    have hx0 : x 0 = 0 := by simp [x]
    exact mul_lt_mul_of_pos_left
      (by linarith [Real.add_one_lt_exp (by linarith : x 0 - u₀ ≠ 0)]) (by simp [p, pow_pos h1q v])
  have hsum_lt := Finset.sum_lt_sum hle ⟨0, Finset.mem_range.mpr (Nat.succ_pos v), hlt0⟩
  have hlhs : ∑ k ∈ Finset.range (v + 1), p k * (1 + (x k - u₀)) = 1 := by
    rw [Finset.sum_congr rfl fun k _ ↦ show p k * (1 + (x k - u₀)) = p k + p k * x k - u₀ * p k
        by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp_sum, hpx_sum]; ring
  let M : ℝ := (1 - q₂) ^ v + ∑ k ∈ Finset.Icc 1 v, (Nat.choose v k : ℝ) * (1 - q₂) ^ (v - k) *
    q₂ ^ k * Real.exp ((k : ℝ) * ((k : ℝ) - 1) * τ / d₀)
  have hrhs : ∑ k ∈ Finset.range (v + 1), p k * Real.exp (x k - u₀) = M / Real.exp u₀ := by
    have hr1 : Finset.range (v + 1) = insert 0 (Finset.Icc 1 v) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Finset.sum_congr rfl fun k _ ↦ show p k * Real.exp (x k - u₀) =
          (p k * Real.exp (x k)) / Real.exp u₀ by rw [Real.exp_sub]; ring,
      ← Finset.sum_div, hr1, Finset.sum_insert (by simp),
      show p 0 * Real.exp (x 0) = (1 - q₂) ^ v by simp [p, x]]
  rw [hlhs, hrhs, one_lt_div (Real.exp_pos u₀)] at hsum_lt
  have hlog := Real.log_lt_log (Real.exp_pos u₀) hsum_lt
  rw [Real.log_exp] at hlog; rw [coordSamplingTauBound_def]
  exact (show (d₀ / ((v : ℝ) - 1)) * u₀ = (v : ℝ) * q₂ ^ 2 * τ by
    dsimp [u₀]; field_simp [hv1_pos.ne', hd₀.ne']) ▸
      mul_lt_mul_of_pos_left hlog (div_pos hd₀ hv1_pos)

/-- **Strict finite-`d₀` inequality for Corollary 5.5**: for `2 ≤ α`, `0 < q₁ ≤ 1`,
`0 < q₂ < 1`, `0 < τ`, and `0 < d₀`, `twiceSamplingAsympBound < twiceSamplingBound`. -/
theorem twiceSamplingAsympBound_lt_finite {α : ℕ} (hα : 2 ≤ α)
    {q₁ q₂ τ d₀ : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1) (hτ : 0 < τ) (hd₀ : 0 < d₀) :
    twiceSamplingAsympBound α q₁ q₂ τ <
      twiceSamplingBound α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀) := by
  rw [twiceSamplingAsympBound_eq_twiceSamplingBound, twiceSamplingBound_def, twiceSamplingBound_def]
  have hα1_pos : (0 : ℝ) < (α : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < α))
  have hm_pos := twiceSamplingMoment_pos_of_one_le (Nat.le_trans (by decide) hα) hq₁0.le hq₁1
    (fun v ↦ (v : ℝ) * q₂ ^ 2 * τ)
  have hm_lt : twiceSamplingMoment α q₁ (fun v ↦ (v : ℝ) * q₂ ^ 2 * τ) <
      twiceSamplingMoment α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀) := by
    rw [twiceSamplingMoment_eq_regrouped hα, twiceSamplingMoment_eq_regrouped hα,
      add_lt_add_iff_left]
    refine Finset.sum_lt_sum (fun v hv ↦ ?_) ⟨α, Finset.mem_Icc.mpr ⟨hα, le_rfl⟩, ?_⟩
    · have hv' := (Finset.mem_Icc.mp hv).1
      have hv1 : (0 : ℝ) ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ v))
      have h1q₁ : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (v_mul_sq_mul_tau_lt_coordSamplingTauBound hv' hq₂0 hq₂1 hτ hd₀).le hv1)) (by positivity)
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
        (v_mul_sq_mul_tau_lt_coordSamplingTauBound hα hq₂0 hq₂1 hτ hd₀) hα1_pos))
        (by simpa using pow_pos hq₁0 α)
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hm_pos hm_lt) (inv_pos.mpr hα1_pos)

private theorem coordSamplingBound_div_sqrt_eq_tau (v : ℕ) (q₂ : ℝ) {σ c_p d₀ : ℝ}
    (hσ : σ ≠ 0) (hd₀ : 0 < d₀) :
    coordSamplingBound v d₀ q₂ σ (c_p / Real.sqrt d₀) =
      coordSamplingTauBound v q₂ (c_p ^ 2 / (2 * σ ^ 2)) d₀ := by
  have h := rpow_mul_coordSamplingBound_eq_tau v q₂ hσ (c_p := c_p) (p := 2) hd₀
  rwa [show (2 / (2 : ℝ) - 1) = 0 by norm_num, show (2 / (2 : ℝ)) = 1 by norm_num,
    Real.rpow_zero, Real.rpow_one, one_mul, neg_div, Real.rpow_neg hd₀.le, ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv] at h

/-- **Refutation of finite-`d₀` equality in Corollary 5.5 (`main4-twiceSP.tex:128-129`,
`appen2-ts.tex:331-334`)**: for finite `d₀ > 0`, `twiceSamplingAsympBound` differs from both
finite-`d₀` twice-sampling bounds. -/
theorem cor5_5_not_eq_for_finite_d0 {α : ℕ} (hα : 2 ≤ α)
    {q₁ q₂ σ c_p d₀ : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1) (hσ : σ ≠ 0) (hc_p : c_p ≠ 0) (hd₀ : 0 < d₀) :
    let τ := c_p ^ 2 / (2 * σ ^ 2)
    twiceSamplingBound α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀) ≠
      twiceSamplingAsympBound α q₁ q₂ τ ∧
    twiceSamplingCoordBound α d₀ q₁ q₂ σ (c_p / Real.sqrt d₀) ≠
      twiceSamplingAsympBound α q₁ q₂ τ := by
  intro τ
  have hlt := twiceSamplingAsympBound_lt_finite hα hq₁0 hq₁1 hq₂0 hq₂1
    (div_pos (sq_pos_of_ne_zero hc_p) (mul_pos two_pos (sq_pos_of_ne_zero hσ))) hd₀
  refine ⟨hlt.ne', ?_⟩; rw [twiceSamplingCoordBound_def]
  exact (show twiceSamplingBound α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ (c_p / Real.sqrt d₀)) =
    twiceSamplingBound α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀) by
      congr 1; ext v; exact coordSamplingBound_div_sqrt_eq_tau v q₂ hσ hd₀) ▸ hlt.ne'

/-- **Erratum 2 disproof at `p = 1`**: at `p = 1` (`c_inf = c_p / d₀`), `twiceSamplingBound`
converges to `0`, whereas `0 < twiceSamplingAsympBound α q₁ q₂ τ`. -/
theorem cor5_5_not_tendsto_of_p_eq_one {α : ℕ} (hα : 2 ≤ α)
    {q₁ q₂ σ c_p : ℝ} (hq₁0 : 0 < q₁) (hq₁1 : q₁ ≤ 1) (hq₂ : q₂ ≠ 0)
    (hσ : σ ≠ 0) (hc_p : c_p ≠ 0) :
    let τ := c_p ^ 2 / (2 * σ ^ 2)
    Tendsto
        (fun d₀ : ℝ ↦ twiceSamplingBound α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ (c_p / d₀)))
        atTop (nhds 0) ∧
    ¬ Tendsto
        (fun d₀ : ℝ ↦ twiceSamplingBound α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ (c_p / d₀)))
        atTop (nhds (twiceSamplingAsympBound α q₁ q₂ τ)) := by
  intro τ
  have hterm : ∀ v ∈ Finset.Icc 2 α,
      Tendsto (fun d₀ : ℝ ↦ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (Real.exp (((v : ℝ) - 1) * coordSamplingBound v d₀ q₂ σ (c_p / d₀)) - 1))
        atTop (nhds 0) := fun v hv ↦ by
    have hzero := (thm5_3_not_tendsto_of_p_eq_one (Finset.mem_Icc.mp hv).1 hq₂ hσ hc_p).1
    simpa using (((Real.continuous_exp.tendsto 0).comp
      (by simpa using hzero.const_mul ((v : ℝ) - 1))).sub_const 1).const_mul _
  have hsum : Tendsto (fun d₀ : ℝ ↦ ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (Real.exp (((v : ℝ) - 1) * coordSamplingBound v d₀ q₂ σ (c_p / d₀)) - 1))
      atTop (nhds 0) := by simpa using tendsto_finsetSum (Finset.Icc 2 α) hterm
  have hmoment : Tendsto (fun d₀ : ℝ ↦
      twiceSamplingMoment α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ (c_p / d₀)))
      atTop (nhds 1) := by
    simpa [← twiceSamplingMoment_eq_one_add hα q₁ _] using
      (tendsto_const_nhds (x := (1 : ℝ))).add hsum
  have hbound_zero : Tendsto
      (fun d₀ : ℝ ↦ twiceSamplingBound α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ (c_p / d₀)))
      atTop (nhds 0) := by
    simpa [twiceSamplingBound_def, Real.log_one] using
      (hmoment.log one_ne_zero).const_mul (((α : ℝ) - 1)⁻¹)
  refine ⟨hbound_zero, fun hlim ↦ ?_⟩
  have hτ_pos : 0 < τ := div_pos (sq_pos_of_ne_zero hc_p) (mul_pos two_pos (sq_pos_of_ne_zero hσ))
  have h1q₁ : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁1
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα1_pos : (0 : ℝ) < (α : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < α))
  have hmoment_gt : 1 < twiceSamplingAsympMoment α q₁ q₂ τ := by
    rw [twiceSamplingAsympMoment_eq_one_add hα]
    have hnonneg : ∀ v ∈ Finset.Icc 2 α, 0 ≤ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ) - 1) := fun v hv ↦ by
      have hv' := (Finset.mem_Icc.mp hv).1
      have hv1 : (0 : ℝ) ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ v))
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    have hα_term : 0 < (Nat.choose α α : ℝ) * (1 - q₁) ^ (α - α) * q₁ ^ α *
        (Real.exp ((α : ℝ) * ((α : ℝ) - 1) * q₂ ^ 2 * τ) - 1) := by
      simpa using mul_pos (pow_pos hq₁0 α) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
        (mul_pos (mul_pos (mul_pos hα_pos hα1_pos) (sq_pos_of_ne_zero hq₂)) hτ_pos)))
    linarith [Finset.single_le_sum hnonneg (Finset.mem_Icc.mpr ⟨hα, le_rfl⟩)]
  exact (show 0 < twiceSamplingAsympBound α q₁ q₂ τ by
    rw [twiceSamplingAsympBound_def]; exact mul_pos (inv_pos.mpr hα1_pos)
      (Real.log_pos hmoment_gt)).ne' (tendsto_nhds_unique hlim hbound_zero)

/-- **Sharp asymptotic repair of Corollary 5.5 for `p = 2`**: with `c_inf(d₀) = c_p / √d₀`,
`twiceSamplingCoordBound → twiceSamplingAsympBound`, and for every `η > 0`, both finite-`d₀`
bounds eventually lie at most `twiceSamplingAsympBound + η`. -/
theorem cor5_5_asymptotic_repair_p_eq_two {α : ℕ} (hα : 2 ≤ α)
    {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (q₂ : ℝ)
    {σ c_p η : ℝ} (hσ : σ ≠ 0) (hη : 0 < η) :
    let τ := c_p ^ 2 / (2 * σ ^ 2)
    Tendsto (fun d₀ : ℝ ↦ twiceSamplingCoordBound α d₀ q₁ q₂ σ (c_p / Real.sqrt d₀))
      atTop (nhds (twiceSamplingAsympBound α q₁ q₂ τ)) ∧
    (∀ᶠ d₀ : ℝ in atTop,
      twiceSamplingBound α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀) ≤
        twiceSamplingAsympBound α q₁ q₂ τ + η) ∧
    (∀ᶠ d₀ : ℝ in atTop,
      twiceSamplingCoordBound α d₀ q₁ q₂ σ (c_p / Real.sqrt d₀) ≤
        twiceSamplingAsympBound α q₁ q₂ τ + η) := by
  intro τ
  have hlim_tau := tendsto_twiceSampling_coordSamplingTauBound_atTop hα hq₁0 hq₁1 q₂
    (by positivity : 0 ≤ τ)
  have hlim_coord : Tendsto
      (fun d₀ : ℝ ↦ twiceSamplingCoordBound α d₀ q₁ q₂ σ (c_p / Real.sqrt d₀))
      atTop (nhds (twiceSamplingAsympBound α q₁ q₂ τ)) := by
    refine hlim_tau.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₀ hd₀
    rw [twiceSamplingCoordBound_def]; congr 1; ext v
    exact (coordSamplingBound_div_sqrt_eq_tau v q₂ hσ hd₀).symm
  exact ⟨hlim_coord,
    (hlim_tau.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hη))).mono fun _ h ↦ h.le,
    (hlim_coord.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hη))).mono fun _ h ↦ h.le⟩

/-! ### Section 3: Erratum 3 — Appendix G Reverse Hellinger Split -/

private theorem gaussianPDFReal_shifted_mul_ratio_pow_err (κ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (s : ℝ) (m : ℕ) (o : ℝ) :
    gaussianPDFReal κ v o * (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m =
      Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ))) *
        gaussianPDFReal (κ + (m : ℝ) * s) v o := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hratio : gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o =
      Real.exp (-(o - (κ + s)) ^ 2 / (2 * (v : ℝ)) - (-(o - κ) ^ 2 / (2 * (v : ℝ)))) := by
    simp only [gaussianPDFReal]; rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  rw [hratio, ← Real.exp_nat_mul]; simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2; field_simp [hv_pos.ne']; ring

private theorem integrable_gaussianPDFReal_mul_ratio_pow (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (m : ℕ) : Integrable (fun o : ℝ ↦
      gaussianPDFReal κ v o * (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m) := by
  simp_rw [gaussianPDFReal_shifted_mul_ratio_pow_err κ hv s m]
  exact (integrable_gaussianPDFReal _ _).const_mul _

private theorem integral_gaussianPDFReal_mul_ratio_pow (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (m : ℕ) :
    ∫ o : ℝ, gaussianPDFReal κ v o *
        (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m =
      Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ))) := by
  simp_rw [gaussianPDFReal_shifted_mul_ratio_pow_err κ hv s m]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

private theorem gaussianPDFReal_mul_two_sub_eq (κ s : ℝ) (v : ℝ≥0) (m : ℕ) :
    (fun o : ℝ ↦ gaussianPDFReal κ v o *
      (2 - gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m) =
      fun o : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (2 : ℝ) ^ (m - j)) *
          (gaussianPDFReal κ v o * (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ j) := by
  ext o; rw [show 2 - gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o =
      -(gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) + 2 by ring, add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring

private theorem integral_gaussianPDFReal_mul_two_sub_ratio_pow (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (m : ℕ) :
    ∫ o : ℝ,
        gaussianPDFReal κ v o * (2 - gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * (2 : ℝ) ^ (m - j) *
        Real.exp ((j : ℝ) * ((j : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ))) := by
  rw [gaussianPDFReal_mul_two_sub_eq, integral_finsetSum _
      fun j _ ↦ (integrable_gaussianPDFReal_mul_ratio_pow κ s hv j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, integral_gaussianPDFReal_mul_ratio_pow κ s hv j]

private theorem integral_mul_add_mul_cube {g f : ℝ → ℝ} (a b : ℝ)
    (hf : ∀ v ∈ Finset.range 4, Integrable (fun o ↦ g o * (f o) ^ v)) :
    ∫ o : ℝ, g o * (a + b * f o) ^ 3 = ∑ v ∈ Finset.range 4,
      (Nat.choose 3 v : ℝ) * a ^ (3 - v) * b ^ v * ∫ o : ℝ, g o * (f o) ^ v := by
  have hpt : (fun o ↦ g o * (a + b * f o) ^ 3) = fun o ↦ ∑ v ∈ Finset.range 4,
      ((Nat.choose 3 v : ℝ) * a ^ (3 - v) * b ^ v) * (g o * (f o) ^ v) := by
    ext o; rw [add_comm a _, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow]; ring
  rw [hpt, integral_finsetSum _ fun v hv ↦ (hf v hv).const_mul _]
  exact Finset.sum_congr rfl fun v _ ↦ integral_const_mul _ _

/-- **Closed-form evaluation of the Appendix G Eq. (36) RHS (`appen2-ts.tex:275-278`)**:
at `α = 3`, `q₁ = 1 / 20`, `μ₀ = N(0, 1)`, `μ₁ = N(3, 1)`, both forms evaluate to
`39691 / 40000 + (627 / 80000) * Real.exp 9 - (9 / 80000) * Real.exp 27`. -/
theorem appen2_ts_reverse_split_rhs_eq :
    let rhs_int : ℝ :=
      (1 / 20 : ℝ) * (∫ o : ℝ, gaussianPDFReal 3 1 o *
          (1 - 1 / 20 + (1 / 20) * (gaussianPDFReal 0 1 o / gaussianPDFReal 3 1 o)) ^ 3) +
        (1 - 1 / 20 : ℝ) * (∫ o : ℝ, gaussianPDFReal 0 1 o *
          (1 - 1 / 20 + (1 / 20) * (2 - gaussianPDFReal 3 1 o / gaussianPDFReal 0 1 o)) ^ 3)
    let rhs_sum : ℝ := ∑ v ∈ Finset.range 4,
      (Nat.choose 3 v : ℝ) * (1 - 1 / 20) ^ (3 - v) * (1 / 20) ^ v *
        ((1 / 20) * (∫ o : ℝ, gaussianPDFReal 3 1 o *
            (gaussianPDFReal 0 1 o / gaussianPDFReal 3 1 o) ^ v) +
          (1 - 1 / 20) * (∫ o : ℝ, gaussianPDFReal 0 1 o *
            (2 - gaussianPDFReal 3 1 o / gaussianPDFReal 0 1 o) ^ v))
    let val : ℝ := 39691 / 40000 + (627 / 80000) * Real.exp 9 - (9 / 80000) * Real.exp 27
    rhs_int = rhs_sum ∧ rhs_sum = val := by
  intro rhs_int rhs_sum val
  have hint1 := integral_mul_add_mul_cube (1 - 1 / 20 : ℝ) (1 / 20) fun v _ ↦ by
    simpa using integrable_gaussianPDFReal_mul_ratio_pow 3 (-3) one_ne_zero v
  have hint2 := integral_mul_add_mul_cube (1 - 1 / 20 : ℝ) (1 / 20) fun v _ ↦ by
    have hi : Integrable (fun o : ℝ ↦ gaussianPDFReal 0 1 o *
        (2 - gaussianPDFReal (0 + 3) 1 o / gaussianPDFReal 0 1 o) ^ v) := by
      rw [gaussianPDFReal_mul_two_sub_eq]
      exact integrable_finsetSum _
        fun j _ ↦ (integrable_gaussianPDFReal_mul_ratio_pow 0 3 one_ne_zero j).const_mul _
    simpa using hi
  refine ⟨?_, ?_⟩
  · dsimp [rhs_int, rhs_sum]
    rw [hint1, hint2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  · dsimp [rhs_sum, val]
    simp_rw [show ∀ v : ℕ, (∫ o : ℝ, gaussianPDFReal 3 1 o *
          (gaussianPDFReal 0 1 o / gaussianPDFReal 3 1 o) ^ v) =
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * (-3 : ℝ) ^ 2 / 2) from fun v ↦ by
        simpa using integral_gaussianPDFReal_mul_ratio_pow 3 (-3) one_ne_zero v,
      show ∀ v : ℕ, (∫ o : ℝ, gaussianPDFReal 0 1 o *
          (2 - gaussianPDFReal 3 1 o / gaussianPDFReal 0 1 o) ^ v) =
        ∑ j ∈ Finset.range (v + 1), (Nat.choose v j : ℝ) * (-1 : ℝ) ^ j * (2 : ℝ) ^ (v - j) *
          Real.exp ((j : ℝ) * ((j : ℝ) - 1) * (3 : ℝ) ^ 2 / 2) from fun v ↦ by
        simpa using integral_gaussianPDFReal_mul_two_sub_ratio_pow 0 3 one_ne_zero v]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring

/-- **Strict negativity of the Appendix G Eq. (36) counterexample value**:
`39691 / 40000 + (627 / 80000) * Real.exp 9 - (9 / 80000) * Real.exp 27 < 0`. -/
theorem appen2_ts_reverse_split_rhs_neg :
    39691 / 40000 + (627 / 80000 : ℝ) * Real.exp 9 - (9 / 80000 : ℝ) * Real.exp 27 < 0 := by
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))] :
      (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ))) (Real.exp_pos (1 / 6 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hle := pow_le_pow_left₀ (Real.exp_pos (1 / 6 : ℝ)).le hexp16 6
    rw [← Real.exp_nat_mul] at hle; norm_num at hle; exact hle.trans (by norm_num)
  have hexp9 : Real.exp 9 ≤ (3 : ℝ) ^ 9 := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 9
  have hexp27 : (2 : ℝ) ^ 27 ≤ Real.exp 27 := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) hexp_ge 27
  linarith

/-- **Refutation of Appendix G Equation (36) (`appen2-ts.tex:271-278`)**: at `α = 3`, `q₁ = 1/20`,
`P₀ = N(0, 1)`, `P₁ = N(3, 1)`, `Q = (1 - 1/20) P₀ + (1/20) P₁`, `1 ≤ H_3(P₀ ‖ Q) < ⊤` whereas
the Appendix G split evaluates to `rhs < 0`. -/
theorem appen2_ts_reverse_split_false :
    let P₀ : Measure ℝ := gaussianReal 0 1
    let P₁ : Measure ℝ := gaussianReal 3 1
    let Q : Measure ℝ := ENNReal.ofReal (1 - 1 / 20) • P₀ + ENNReal.ofReal (1 / 20) • P₁
    let rhs : ℝ :=
      (1 / 20 : ℝ) * (∫ o : ℝ, gaussianPDFReal 3 1 o *
          (1 - 1 / 20 + (1 / 20) * (gaussianPDFReal 0 1 o / gaussianPDFReal 3 1 o)) ^ 3) +
        (1 - 1 / 20 : ℝ) * (∫ o : ℝ, gaussianPDFReal 0 1 o *
          (1 - 1 / 20 + (1 / 20) * (2 - gaussianPDFReal 3 1 o / gaussianPDFReal 0 1 o)) ^ 3)
    1 ≤ InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q ∧
    InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q ≠ ⊤ ∧
    InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q ≠ ENNReal.ofReal rhs ∧
    ¬ ((InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q).toReal ≤ rhs) := by
  intro P₀ P₁ Q rhs
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩; simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h_ge_one : 1 ≤ InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q :=
    InformationTheory.one_le_hellingerIntegral (μ := P₀) (ν := Q) (by norm_num : (1 : ℝ) < 3)
  let c : ℝ≥0∞ := ENNReal.ofReal (1 - 1 / 20)
  have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_smul_le : c • P₀ ≤ Q := fun _ ↦ le_self_add
  have hP₀Q : P₀ ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦
    (mul_eq_zero.mp (le_antisymm (hQs ▸ hc_smul_le s) zero_le)).resolve_left hc_ne0
  have h_rn_le : P₀.rnDeriv Q ≤ᵐ[Q] fun _ ↦ c⁻¹ := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hc_smul_le,
      Measure.rnDeriv_smul_left_of_ne_top P₀ Q hc_ne_top] with x hx1 hx2
    simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
    have hmul := mul_le_mul_of_nonneg_left (hx2 ▸ hx1) (zero_le : 0 ≤ c⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_ne_top, one_mul, mul_one] at hmul
  have h_ne_top : InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q ≠ ⊤ := by
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac (by norm_num : (1 : ℝ) < 3) hP₀Q]
    have h_int_le : ∫⁻ x, P₀.rnDeriv Q x ^ (3 : ℝ) ∂Q ≤ ∫⁻ _ : ℝ, (c⁻¹) ^ (3 : ℝ) ∂Q :=
      lintegral_mono_ae (h_rn_le.mono fun _ hx ↦ ENNReal.rpow_le_rpow hx (by norm_num))
    rw [lintegral_const, measure_univ, mul_one] at h_int_le
    exact (h_int_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.inv_ne_top.mpr hc_ne0))).ne
  have hrhs_neg : rhs < 0 := by
    have heq := appen2_ts_reverse_split_rhs_eq
    change rhs = _ ∧ _ at heq; rw [heq.1, heq.2]; exact appen2_ts_reverse_split_rhs_neg
  refine ⟨h_ge_one, h_ne_top, ?_, ?_⟩
  · rw [ENNReal.ofReal_of_nonpos hrhs_neg.le]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one h_ge_one)
  · have h1 : (1 : ℝ) ≤ (InformationTheory.hellingerIntegral (3 : ℝ) P₀ Q).toReal := by
      simpa using ENNReal.toReal_mono h_ne_top h_ge_one
    linarith

end Papers.arxiv_2309_02672
