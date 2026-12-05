module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2305_05565.DegreeRemarks
import Papers.arxiv_2305_05565.GeomAlgBounds
import Papers.arxiv_2305_05565.MaxDegree

/-!
# Coupled `BlockGreedy` Progress Schedules (Sparse & Threshold Regimes)

Coupled non-overshooting progress schedules `(K, f)` for `BlockGreedy` (`arXiv:2305.05565v1`,
Section 5, and Appendices B–C), proved under standard Lean axioms:

- **Coupled dynamics**: `coupledRem m step t` and `coupledTarget m step t` enforce
  `(∑ s ∈ Finset.range t, coupledTarget m step s) + coupledRem m step t = m` identically without
  overshoot.
- **Bucket descent (`coupledRem_of_bucket_le`)**: chains `\label{lemma:one_step_beta}` across
  geometric buckets `[β^{-(k+1)} M, β^{-k} M]` down to `⌈M / E⌉₊`.
- **Sparse/threshold schedule (`exists_blockGreedy_schedule_le_log`)**: whenever `m p ≤ D log n`,
  yields `1 ≤ K n`, `K n ~ m / 𝔼[d_max]`, `K n ≤ C_ub n^δ log n`, `m - F_K ≤ K`, and
  `n^{-ε} ≤ Bin(m - F_t, p).real (Set.Ici (f_t))`.

## Main declarations

- `Papers.arxiv_2305_05565.coupledRem`, `Papers.arxiv_2305_05565.coupledTarget`,
  `Papers.arxiv_2305_05565.sum_coupledTarget_add_coupledRem`,
  `Papers.arxiv_2305_05565.sub_sum_coupledTarget`
- `Papers.arxiv_2305_05565.coupledRem_of_bucket_le`,
  `Papers.arxiv_2305_05565.sum_ceil_geom_le`,
  `Papers.arxiv_2305_05565.bucket_idx_bounds`
- `Papers.arxiv_2305_05565.exists_blockGreedy_schedule_le_log`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Coupled Progress Sequences and Geometric Bucket Descent -/

section CoupledSchedules

/-- Coupled remaining uncovered-row target count `R_t` under target-step rule `step`. -/
def coupledRem (m : ℕ) (step : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => coupledRem m step t - min (coupledRem m step t) (step (coupledRem m step t))

/-- Coupled target reduction `f_t = min R_t (step R_t)` enforcing `∑_{s < t} f_s + R_t = m`. -/
def coupledTarget (m : ℕ) (step : ℕ → ℕ) (t : ℕ) : ℕ :=
  min (coupledRem m step t) (step (coupledRem m step t))

@[simp]
theorem coupledRem_zero (m : ℕ) (step : ℕ → ℕ) : coupledRem m step 0 = m := by rfl

theorem coupledRem_succ (m : ℕ) (step : ℕ → ℕ) (t : ℕ) :
    coupledRem m step (t + 1) = coupledRem m step t - coupledTarget m step t := by rfl

theorem coupledTarget_def (m : ℕ) (step : ℕ → ℕ) (t : ℕ) :
    coupledTarget m step t = min (coupledRem m step t) (step (coupledRem m step t)) := by rfl

/-- Stepwise cap `coupledTarget m step t ≤ coupledRem m step t`. -/
theorem coupledTarget_le_coupledRem (m : ℕ) (step : ℕ → ℕ) (t : ℕ) :
    coupledTarget m step t ≤ coupledRem m step t := min_le_left _ _

/-- Non-increasing property of `coupledRem m step`. -/
theorem coupledRem_antitone (m : ℕ) (step : ℕ → ℕ) : Antitone (coupledRem m step) :=
  antitone_nat_of_succ_le fun _ ↦ Nat.sub_le _ _

/-- Upper bound `coupledRem m step t ≤ m`. -/
theorem coupledRem_le (m : ℕ) (step : ℕ → ℕ) (t : ℕ) : coupledRem m step t ≤ m :=
  coupledRem_antitone m step (Nat.zero_le t)

/-- Exact conservation `(∑ s ∈ Finset.range t, coupledTarget m step s) + coupledRem m step t = m`.
-/
theorem sum_coupledTarget_add_coupledRem (m : ℕ) (step : ℕ → ℕ) (t : ℕ) :
    (∑ s ∈ Finset.range t, coupledTarget m step s) + coupledRem m step t = m := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, coupledRem_succ]
      have hle := coupledTarget_le_coupledRem m step t
      omega

/-- Deficit identity `m - ∑ s ∈ Finset.range t, coupledTarget m step s = coupledRem m step t`. -/
theorem sub_sum_coupledTarget (m : ℕ) (step : ℕ → ℕ) (t : ℕ) :
    m - ∑ s ∈ Finset.range t, coupledTarget m step s = coupledRem m step t := by
  have h := sum_coupledTarget_add_coupledRem m step t; omega

private lemma one_le_log_of_ge_sixteen_s {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_pos_of_ge_sixteen_s {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen_s hn)

private lemma two_lt_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 2 < Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp2 : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) (by linarith))

private lemma le_of_pos_binomial_real_singleton {r s : ℕ} {p : unitInterval}
    (h : 0 < Bin(r, p).real {s}) : s ≤ r := by
  by_contra hlt; push Not at hlt
  rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hlt] at h; simp at h

private lemma binomial_real_Ici_zero (r : ℕ) (p : unitInterval) :
    Bin(r, p).real (Set.Ici 0) = 1 := by
  rw [show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ from by ext k; simp, probReal_univ]

private lemma eventually_log_le_rpow_sched {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) ≤ (n : ℝ) ^ η := by
  let θ : ℝ := η / 2
  have hθ : 0 < θ := half_pos hη
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrpow.eventually_ge_atTop (A / θ)] with n hn1 hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ θ / θ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos θ)
    rw [Real.log_rpow hn_pos] at h1; rw [le_div_iff₀ hθ, mul_comm]; linarith
  have hsq : (n : ℝ) ^ θ * (n : ℝ) ^ θ = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp [θ]; ring
  calc A * Real.log (n : ℝ) ≤ A * ((n : ℝ) ^ θ / θ) := mul_le_mul_of_nonneg_left hlog hA.le
    _ = (A / θ) * (n : ℝ) ^ θ := by ring
    _ ≤ (n : ℝ) ^ θ * (n : ℝ) ^ θ := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (n : ℝ) ^ η := hsq

private lemma eventually_log_sq_le_rpow_sched {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ η := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_le_rpow_sched hA (half_pos hη),
    eventually_log_le_rpow_sched one_pos (half_pos hη)] with n hn1 h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hmul : (A * Real.log (n : ℝ)) * (1 * Real.log (n : ℝ)) ≤
      (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [← Real.rpow_add hn_pos, add_halves] at hmul
  linarith [show (A * Real.log (n : ℝ)) * (1 * Real.log (n : ℝ)) =
    A * (Real.log (n : ℝ)) ^ 2 by ring]

private lemma sum_Ico_coupledTarget_eq_sub (m : ℕ) (step : ℕ → ℕ) (t d : ℕ) :
    (∑ s ∈ Finset.Ico t (t + d), (coupledTarget m step s : ℝ)) =
      (coupledRem m step t : ℝ) - (coupledRem m step (t + d) : ℝ) := by
  have h1 := congrArg (Nat.cast (R := ℝ)) (sum_coupledTarget_add_coupledRem m step t)
  have h2 := congrArg (Nat.cast (R := ℝ)) (sum_coupledTarget_add_coupledRem m step (t + d))
  push_cast at h1 h2
  rw [← Finset.sum_range_add_sum_Ico (f := fun s ↦ (coupledTarget m step s : ℝ))
    (Nat.le_add_right t d)] at h2
  linarith

private lemma coupledRem_one_step_beta_le {m : ℕ} {step : ℕ → ℕ} {k t B : ℕ} {M α β τ E : ℝ}
    (hα : 1 < α) (hαβ : α < β) (hτ : 0 < τ) (hE : 0 < E)
    (hstep : ∀ r, B < r → β ^ (-(k + 1 : ℤ)) * M < (r : ℝ) → (r : ℝ) ≤ β ^ (-(k : ℤ)) * M →
      (α / β) ^ k * τ * E ≤ (min r (step r) : ℝ))
    (ht : coupledRem m step t ≤ B ∨ (coupledRem m step t : ℝ) ≤ β ^ (-(k : ℤ)) * M) :
    let t_k := ⌈((β - 1) / (β * τ)) * (M / E) * α ^ (-(k : ℤ))⌉₊
    coupledRem m step (t + t_k) ≤ B ∨
      (coupledRem m step (t + t_k) : ℝ) ≤ β ^ (-(k + 1 : ℤ)) * M := by
  intro t_k
  rcases ht with hB | hM
  · exact Or.inl ((coupledRem_antitone m step (Nat.le_add_right t t_k)).trans hB)
  · by_contra hcontra
    push Not at hcontra
    obtain ⟨hB_lt, hM_lt⟩ := hcontra
    have hα_pos : 0 < α := lt_trans zero_lt_one hα
    have hβ_pos : 0 < β := lt_trans hα_pos hαβ
    have hterm_lb : ∀ s ∈ Finset.Ico t (t + t_k),
        (α / β) ^ k * τ * E ≤ (coupledTarget m step s : ℝ) := fun s hs ↦ by
      rw [Finset.mem_Ico] at hs
      have hB_s : B < coupledRem m step s :=
        lt_of_lt_of_le hB_lt (coupledRem_antitone m step hs.2.le)
      have hM_s_lb : β ^ (-(k + 1 : ℤ)) * M < (coupledRem m step s : ℝ) :=
        lt_of_lt_of_le hM_lt (Nat.cast_le.mpr (coupledRem_antitone m step hs.2.le))
      have hM_s_ub : (coupledRem m step s : ℝ) ≤ β ^ (-(k : ℤ)) * M :=
        (Nat.cast_le.mpr (coupledRem_antitone m step hs.1)).trans hM
      rw [coupledTarget_def, Nat.cast_min]
      exact hstep (coupledRem m step s) hB_s hM_s_lb hM_s_ub
    have hsum_lb : (t_k : ℝ) * ((α / β) ^ k * τ * E) ≤
        (coupledRem m step t : ℝ) - (coupledRem m step (t + t_k) : ℝ) := by
      calc (t_k : ℝ) * ((α / β) ^ k * τ * E)
          = ∑ _s ∈ Finset.Ico t (t + t_k), ((α / β) ^ k * τ * E) := by simp [Nat.card_Ico]
        _ ≤ ∑ s ∈ Finset.Ico t (t + t_k), (coupledTarget m step s : ℝ) := Finset.sum_le_sum hterm_lb
        _ = (coupledRem m step t : ℝ) - (coupledRem m step (t + t_k) : ℝ) :=
            sum_Ico_coupledTarget_eq_sub m step t t_k
    have hceil : ((β - 1) / (β * τ)) * (M / E) * α ^ (-(k : ℤ)) ≤ (t_k : ℝ) := Nat.le_ceil _
    have hcoef_nn : 0 ≤ (α / β) ^ k * τ * E := by positivity
    have hprod : ((β - 1) / (β * τ)) * (M / E) * α ^ (-(k : ℤ)) * ((α / β) ^ k * τ * E) =
        (β ^ (-(k : ℤ)) - β ^ (-(k + 1 : ℤ))) * M := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg,
        show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        div_pow, pow_succ β k]
      field_simp [hα_pos.ne', hβ_pos.ne', hτ.ne', hE.ne']
    have hdrop : (β ^ (-(k : ℤ)) - β ^ (-(k + 1 : ℤ))) * M ≤
        (coupledRem m step t : ℝ) - (coupledRem m step (t + t_k) : ℝ) :=
      (hprod ▸ mul_le_mul_of_nonneg_right hceil hcoef_nn).trans hsum_lb
    linarith

private lemma coupledRem_multi_step_beta_le {m : ℕ} {step : ℕ → ℕ} {t₀ B : ℕ} {M α β τ E : ℝ}
    (hα : 1 < α) (hαβ : α < β) (hτ : 0 < τ) (hE : 0 < E)
    (ht₀ : coupledRem m step t₀ ≤ B ∨ (coupledRem m step t₀ : ℝ) ≤ M) :
    ∀ j : ℕ,
      (∀ k < j, ∀ r, B < r → β ^ (-(k + 1 : ℤ)) * M < (r : ℝ) → (r : ℝ) ≤ β ^ (-(k : ℤ)) * M →
        (α / β) ^ k * τ * E ≤ (min r (step r) : ℝ)) →
      let T := ∑ k ∈ Finset.range j, ⌈((β - 1) / (β * τ)) * (M / E) * α ^ (-(k : ℤ))⌉₊
      coupledRem m step (t₀ + T) ≤ B ∨ (coupledRem m step (t₀ + T) : ℝ) ≤ β ^ (-(j : ℤ)) * M
  | 0, _ => by simpa using ht₀
  | j + 1, hstep => by
      have ih := coupledRem_multi_step_beta_le hα hαβ hτ hE ht₀ j
        fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
      dsimp only at ih ⊢
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      exact coupledRem_one_step_beta_le hα hαβ hτ hE (hstep j (Nat.lt_succ_self j)) ih

/-- Multi-bucket geometric descent (`\label{lemma:one_step_beta}` iterated): starting from
`coupledRem m step t₀ ≤ M_nat` (or already `≤ B`), after
`T = ∑ k < ⌊log E / log β⌋₊ + 1, ⌈((β - 1) / (β * τ)) * (M_nat / E) * α^{-k}⌉₊` steps,
`coupledRem m step (t₀ + T) ≤ B` provided `(M_nat : ℝ) / E ≤ B` and `step r` drops each bucket. -/
theorem coupledRem_of_bucket_le {m : ℕ} {step : ℕ → ℕ} {t₀ M_nat B : ℕ}
    {α β τ E : ℝ} (hα : 1 < α) (hαβ : α < β) (hτ : 0 < τ) (hE1 : 1 ≤ E)
    (hME_le_B : (M_nat : ℝ) / E ≤ (B : ℝ))
    (ht₀ : coupledRem m step t₀ ≤ B ∨ (coupledRem m step t₀ : ℝ) ≤ (M_nat : ℝ))
    (hstep : ∀ r, B < r → (r : ℝ) ≤ (M_nat : ℝ) →
      let k := ⌊Real.log ((M_nat : ℝ) / (r : ℝ)) / Real.log β⌋₊
      β ^ (-(k + 1 : ℤ)) * (M_nat : ℝ) < (r : ℝ) ∧
        (r : ℝ) ≤ β ^ (-(k : ℤ)) * (M_nat : ℝ) →
      (α / β) ^ k * τ * E ≤ (min r (step r) : ℝ)) :
    let j := ⌊Real.log E / Real.log β⌋₊ + 1
    let T := ∑ k ∈ Finset.range j, ⌈((β - 1) / (β * τ)) * ((M_nat : ℝ) / E) * α ^ (-(k : ℤ))⌉₊
    coupledRem m step (t₀ + T) ≤ B := by
  intro j T
  have hβ1 : 1 < β := hα.trans hαβ
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ1
  have hmulti := coupledRem_multi_step_beta_le hα hαβ hτ (zero_lt_one.trans_le hE1) ht₀ j
    fun k _ r hBr hrlb hrub ↦ by
      dsimp only at hstep
      have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg _
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hBr)
      rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
      · exfalso; rw [← hM0, mul_zero] at hrub; linarith
      have hk_eq : k = ⌊Real.log ((M_nat : ℝ) / (r : ℝ)) / Real.log β⌋₊ := by
        symm; rw [Nat.floor_eq_iff (div_nonneg (Real.log_nonneg ((one_le_div hr_pos).mpr
          (hrub.trans (mul_le_of_le_one_left hM_pos.le
            (zpow_le_one_of_nonpos₀ hβ1.le (by omega)))))) hlogβ_pos.le)]
        have hk_le_div : (k : ℝ) ≤ Real.log ((M_nat : ℝ) / (r : ℝ)) / Real.log β := by
          rw [le_div_iff₀ hlogβ_pos]
          calc (k : ℝ) * Real.log β
              = Real.log (β ^ k) := (Real.log_pow β k).symm
            _ ≤ Real.log ((M_nat : ℝ) / (r : ℝ)) := Real.log_le_log (pow_pos hβ_pos k)
                ((le_div_iff₀ hr_pos).mpr (by
                  have := mul_le_mul_of_nonneg_right hrub (pow_nonneg hβ_pos.le k)
                  rw [mul_assoc, mul_comm (M_nat : ℝ), ← mul_assoc, zpow_neg, zpow_natCast,
                    inv_mul_cancel₀ (pow_pos hβ_pos k).ne', one_mul] at this
                  rwa [mul_comm]))
        have hdiv_lt : Real.log ((M_nat : ℝ) / (r : ℝ)) / Real.log β < (k : ℝ) + 1 := by
          rw [div_lt_iff₀ hlogβ_pos]
          calc Real.log ((M_nat : ℝ) / (r : ℝ))
              < Real.log (β ^ (k + 1)) := Real.log_lt_log (div_pos hM_pos hr_pos)
                ((div_lt_iff₀ hr_pos).mpr (by
                  have := mul_lt_mul_of_pos_right hrlb (pow_pos hβ_pos (k + 1))
                  rw [mul_assoc, mul_comm (M_nat : ℝ), ← mul_assoc,
                    show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
                    zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hβ_pos (k + 1)).ne',
                    one_mul] at this
                  rwa [mul_comm]))
            _ = ((k + 1 : ℕ) : ℝ) * Real.log β := Real.log_pow β (k + 1)
            _ = ((k : ℝ) + 1) * Real.log β := by push_cast; ring
        exact ⟨hk_le_div, hdiv_lt⟩
      have hrub_M : (r : ℝ) ≤ (M_nat : ℝ) := hrub.trans (mul_le_of_le_one_left
        (Nat.cast_nonneg M_nat) (zpow_le_one_of_nonpos₀ hβ1.le (by omega)))
      have hrlb' : β ^ (-(⌊Real.log ((M_nat : ℝ) / (r : ℝ)) / Real.log β⌋₊ + 1 : ℤ)) *
          (M_nat : ℝ) < (r : ℝ) := hk_eq ▸ hrlb
      have hrub' : (r : ℝ) ≤ β ^ (-(⌊Real.log ((M_nat : ℝ) / (r : ℝ)) / Real.log β⌋₊ : ℤ)) *
          (M_nat : ℝ) := hk_eq ▸ hrub
      rw [hk_eq]
      exact hstep r hBr hrub_M ⟨hrlb', hrub'⟩
  rcases hmulti with hB | hM_rem
  · exact hB
  · have hE_lt_pow : E < β ^ j := by
      have h1 : Real.log E / Real.log β < (j : ℝ) := by
        dsimp [j]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : Real.log E < (j : ℝ) * Real.log β := (div_lt_iff₀ hlogβ_pos).mp h1
      rw [← Real.log_pow] at h2
      exact (Real.log_lt_log_iff (zero_lt_one.trans_le hE1) (pow_pos hβ_pos j)).mp h2
    have hpow_M : β ^ (-(j : ℤ)) * (M_nat : ℝ) ≤ (B : ℝ) := by
      rw [zpow_neg, zpow_natCast, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg M_nat) (zero_lt_one.trans_le hE1)
        hE_lt_pow.le).trans hME_le_B
    exact_mod_cast hM_rem.trans hpow_M

/-- Upper bound on a geometric sum of ceilings: `∑ k < N, ⌈A α^{-k}⌉₊ ≤ N + A α / (α - 1)`
for `0 ≤ A` and `1 < α`. -/
theorem sum_ceil_geom_le {N : ℕ} {A α : ℝ} (hA : 0 ≤ A) (hα : 1 < α) :
    (∑ k ∈ Finset.range N, (⌈A * α ^ (-(k : ℤ))⌉₊ : ℝ)) ≤ (N : ℝ) + A * (α / (α - 1)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsum1 : (∑ k ∈ Finset.range N, (⌈A * α ^ (-(k : ℤ))⌉₊ : ℝ)) ≤
      ∑ k ∈ Finset.range N, (A * (α⁻¹) ^ k + 1) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum1
  have hgeom : (∑ k ∈ Finset.range N, (α⁻¹) ^ k) ≤ α / (α - 1) := by
    have hne : α⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hα).ne
    rw [geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hnum : 1 - (α⁻¹) ^ N ≤ 1 := by
      have : 0 ≤ (α⁻¹) ^ N := pow_nonneg (inv_nonneg.mpr hα_pos.le) N
      linarith
    have hden_pos : 0 < 1 - α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
    calc (1 - (α⁻¹) ^ N) / (1 - α⁻¹)
        ≤ 1 / (1 - α⁻¹) := div_le_div_of_nonneg_right hnum hden_pos.le
      _ = α / (α - 1) := by field_simp [hα_pos.ne', (sub_pos.mpr hα).ne']
  linarith [mul_le_mul_of_nonneg_left hgeom hA]

/-- Bucket-index inequalities for `k = ⌊log (M / r) / log β⌋₊`: when `M / E < r ≤ M` and
`1 < β`, `0 < E`, `0 < r`, we have `β^k ≤ E` and `β^{-(k+1)} M < r ≤ β^{-k} M`. -/
theorem bucket_idx_bounds {M r : ℕ} {β E : ℝ} (hβ : 1 < β) (hE : 0 < E)
    (hr_pos : 0 < r) (hr_le : r ≤ M) (hME_lt : (M : ℝ) / E < (r : ℝ)) :
    let k : ℕ := ⌊Real.log ((M : ℝ) / (r : ℝ)) / Real.log β⌋₊
    β ^ k ≤ E ∧ β ^ (-(k + 1 : ℤ)) * (M : ℝ) < (r : ℝ) ∧
      (r : ℝ) ≤ β ^ (-(k : ℤ)) * (M : ℝ) := by
  intro k
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hr_pos_r (Nat.cast_le.mpr hr_le)
  have h1_le : 1 ≤ (M : ℝ) / (r : ℝ) := (one_le_div hr_pos_r).mpr (Nat.cast_le.mpr hr_le)
  have hdiv_nn : 0 ≤ Real.log ((M : ℝ) / (r : ℝ)) / Real.log β :=
    div_nonneg (Real.log_nonneg h1_le) hlogβ_pos.le
  have hk_le : (k : ℝ) ≤ Real.log ((M : ℝ) / (r : ℝ)) / Real.log β := Nat.floor_le hdiv_nn
  have h_lt_k1 : Real.log ((M : ℝ) / (r : ℝ)) / Real.log β < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_le : β ^ k ≤ (M : ℝ) / (r : ℝ) := by
    have hlog := (le_div_iff₀ hlogβ_pos).mp hk_le
    rw [← Real.log_pow] at hlog
    exact (Real.log_le_log_iff (pow_pos hβ_pos k) (div_pos hM_pos_r hr_pos_r)).mp hlog
  have hlt_pow : (M : ℝ) / (r : ℝ) < β ^ (k + 1) := by
    have hlog := (div_lt_iff₀ hlogβ_pos).mp h_lt_k1
    rw [← Nat.cast_add_one, ← Real.log_pow] at hlog
    exact (Real.log_lt_log_iff (div_pos hM_pos_r hr_pos_r) (pow_pos hβ_pos (k + 1))).mp hlog
  have hMr_lt_E : (M : ℝ) / (r : ℝ) < E :=
    (div_lt_iff₀ hr_pos_r).mpr (by linarith [(div_lt_iff₀ hE).mp hME_lt])
  have hβk_le_E : β ^ k ≤ E := hpow_le.trans hMr_lt_E.le
  have hlb : β ^ (-(k + 1 : ℤ)) * (M : ℝ) < (r : ℝ) := by
    rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_mul_eq_div, div_lt_iff₀ (pow_pos hβ_pos (k + 1))]
    linarith [(div_lt_iff₀ hr_pos_r).mp hlt_pow]
  have hub : (r : ℝ) ≤ β ^ (-(k : ℤ)) * (M : ℝ) := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (pow_pos hβ_pos k)]
    linarith [(le_div_iff₀ hr_pos_r).mp hpow_le]
  exact ⟨hβk_le_E, hlb, hub⟩

end CoupledSchedules

/-! ### Section 2: Sparse/Threshold Schedule (`m * p ≤ D * log n`) -/

section SparseThresholdSchedule

/-- Repaired sparse/threshold schedule (`\label{lemma:find_one_col_lb}`, Case `(i)`): assuming
`IsBernoulliHSRegime m p δ` and `m * p ≤ D * log n`, for any `ε > 0` there exist `K, f` and
constants `C₁, C₂, C_ub > 0` such that eventually `1 ≤ K n`,
`C₁ * (m n / 𝔼[d_max]) ≤ K n ≤ C₂ * (m n / 𝔼[d_max])`, `K n ≤ C_ub * n ^ δ * log n`,
`m n - ∑_{t < K n} f n t ≤ K n`, and `n ^ (-ε) ≤ Bin(m n - ∑_{s < t} f n s, p n).real [f n t, ∞)`.
-/
theorem exists_blockGreedy_schedule_le_log {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ D ε : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hD_pos : 0 < D)
    (hD : ∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ))
    (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (C₁ C₂ C_ub : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C_ub ∧ ∀ᶠ n : ℕ in atTop,
        1 ≤ K n ∧
        C₁ * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ (K n : ℝ) ∧
        (K n : ℝ) ≤ C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n)) ∧
        (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) ∧
        m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n ∧
        ∀ t < K n,
          (n : ℝ) ^ (-ε) ≤ Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t)) := by
  obtain ⟨M₀, _, α, hα, β, hαβ, τ_min, hτmin, τ_max, _, τ, hτ_mem, hgeom⟩ :=
    eventually_binomial_real_geom_alg_ge h hD_pos hD hε
  obtain ⟨c, hc, _, _, hm_bd⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hβ1 : 1 < β := hα.trans hαβ
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ1
  let M₁ : ℝ := max M₀ 2
  let C_E : ℝ := 1 + D * (Real.exp 1 - 1)
  have hCE_pos : 0 < C_E := by
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    dsimp [C_E]; positivity
  let E : ℕ → ℝ := fun n ↦ expectedDMax (m n) n (p n)
  let B : ℕ → ℕ := fun n ↦ ⌈(m n : ℝ) / E n⌉₊
  let j : ℕ → ℕ := fun n ↦ ⌊Real.log (E n) / Real.log β⌋₊ + 1
  let T : ℕ → ℕ := fun n ↦
    ∑ k ∈ Finset.range (j n), ⌈((β - 1) / (β * τ_min)) * ((m n : ℝ) / E n) * α ^ (-(k : ℤ))⌉₊
  let step : ℕ → ℕ → ℕ := fun n r ↦
    if M₁ ≤ E n then
      if r ≤ B n then 0
      else ⌈(α / β) ^ ⌊Real.log ((m n : ℝ) / (r : ℝ)) / Real.log β⌋₊ * τ n * E n⌉₊
    else 0
  let K : ℕ → ℕ := fun n ↦ if M₁ ≤ E n then max (T n) (B n) else m n
  let f : ℕ → ℕ → ℕ := fun n t ↦ coupledTarget (m n) (step n) t
  let C₁ : ℝ := 1 / 2
  let C_geom : ℝ := 1 + ((β - 1) / (β * τ_min)) * (α / (α - 1))
  let C₂ : ℝ := max M₁ (max C_geom 2)
  let C_ub : ℝ := 2 * C₂ * D
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le two_pos (le_max_right M₀ 2)
  have hC₁_pos : 0 < C₁ := by norm_num [C₁]
  have hC₂_pos : 0 < C₂ := hM₁_pos.trans_le (le_max_left _ _)
  have hCub_pos : 0 < C_ub := by dsimp [C_ub]; positivity
  refine ⟨K, f, C₁, C₂, C_ub, hC₁_pos, hC₂_pos, hCub_pos, ?_⟩
  let A_sq : ℝ := ((1 / Real.log β + 1) * C_E) / c
  have hA_sq_pos : 0 < A_sq := by positivity
  filter_upwards [eventually_ge_atTop 16, hm_bd, (isBernoulliHSRegime_def m p δ ▸ h).2.2,
    h.eventually_m_pos, h.eventually_p_pos, hD, one_half_le_expectedDMax h, hgeom,
    eventually_log_le_rpow_sched hCE_pos one_pos,
    eventually_log_sq_le_rpow_sched hA_sq_pos hc] with
    n hn hmn hpn hm_pos hp_pos hDn hE_half hgeom_n hCE_le_n hsq_le
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_s hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_s hn
  have hm_pos_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm_pos
  have hE_pos : 0 < E n := lt_of_lt_of_le (by norm_num) hE_half
  have hE_le_m : E n ≤ (m n : ℝ) := expectedDMax_le_m (m n) n (p n)
  have hpow_le_one : (n : ℝ) ^ (-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
  have hm_le_ub : (m n : ℝ) ≤ D * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
    have h1 : (m n : ℝ) * (1 / (n : ℝ) ^ δ) ≤ D * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hpn.1 hm_pos_r.le).trans hDn
    rw [mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos δ)] at h1
    linarith
  have hmE_ub : (m n : ℝ) / E n ≤ 2 * D * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
    have h2m : (m n : ℝ) / E n ≤ 2 * (m n : ℝ) :=
      (div_le_div_of_nonneg_left hm_pos_r.le (by norm_num) hE_half).trans_eq (by ring)
    nlinarith
  by_cases hM₁_le : M₁ ≤ E n
  · have hE1 : 1 ≤ E n := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_right M₀ 2).trans hM₁_le)
    have hE_le_CE : E n ≤ C_E * Real.log (n : ℝ) := by
      have hmgf := expectedDMax_le_log_add_mul_div (m n) hn1 (p n) one_pos
      rw [div_one] at hmgf
      have hexp1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc E n ≤ Real.log (n : ℝ) + D * Real.log (n : ℝ) * (Real.exp 1 - 1) := by
            linarith [mul_le_mul_of_nonneg_right hDn hexp1]
        _ = C_E * Real.log (n : ℝ) := by dsimp [C_E]; ring
    have hj_le_mE : (j n : ℝ) ≤ (m n : ℝ) / E n := by
      have hlogE_le_n : Real.log (E n) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hE_pos (hE_le_CE.trans (by simpa using hCE_le_n))
      have hj_le : (j n : ℝ) ≤ (1 / Real.log β + 1) * Real.log (n : ℝ) := by
        dsimp [j]
        have hfl : (⌊Real.log (E n) / Real.log β⌋₊ : ℝ) ≤ Real.log (n : ℝ) / Real.log β :=
          (Nat.floor_le (div_nonneg (Real.log_nonneg hE1) hlogβ_pos.le)).trans
            (div_le_div_of_nonneg_right hlogE_le_n hlogβ_pos.le)
        push_cast
        linarith [show Real.log (n : ℝ) / Real.log β = (1 / Real.log β) * Real.log (n : ℝ) by ring]
      have hprod : (j n : ℝ) * E n ≤ (m n : ℝ) := by
        calc (j n : ℝ) * E n
            ≤ ((1 / Real.log β + 1) * Real.log (n : ℝ)) * (C_E * Real.log (n : ℝ)) :=
              mul_le_mul hj_le hE_le_CE hE_pos.le (by positivity)
          _ = c * (A_sq * (Real.log (n : ℝ)) ^ 2) := by
              dsimp [A_sq]; field_simp [hc.ne']
          _ ≤ c * (n : ℝ) ^ c := mul_le_mul_of_nonneg_left hsq_le hc.le
          _ ≤ (m n : ℝ) := hmn.1
      exact (le_div_iff₀ hE_pos).mpr hprod
    have h1_le_mE : 1 ≤ (m n : ℝ) / E n := (one_le_div hE_pos).mpr hE_le_m
    have hB_ge1 : 1 ≤ B n := Nat.ceil_pos.mpr (by positivity)
    have hB_ge_mE : (m n : ℝ) / E n ≤ (B n : ℝ) := Nat.le_ceil _
    have hB_le : (B n : ℝ) ≤ 2 * ((m n : ℝ) / E n) := by
      have h1 := (Nat.ceil_lt_add_one (div_nonneg hm_pos_r.le hE_pos.le)).le
      change (B n : ℝ) ≤ (m n : ℝ) / E n + 1 at h1
      linarith
    have hT_le : (T n : ℝ) ≤ C_geom * ((m n : ℝ) / E n) := by
      have hgeom_sum := sum_ceil_geom_le (N := j n)
        (A := ((β - 1) / (β * τ_min)) * ((m n : ℝ) / E n)) (α := α)
        (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)) hα
      dsimp [T] at hgeom_sum ⊢
      calc (T n : ℝ)
          = ∑ k ∈ Finset.range (j n),
              (⌈((β - 1) / (β * τ_min)) * ((m n : ℝ) / E n) * α ^ (-(k : ℤ))⌉₊ : ℝ) := by
            simp [T, Nat.cast_sum]
        _ ≤ (j n : ℝ) + ((β - 1) / (β * τ_min)) * ((m n : ℝ) / E n) * (α / (α - 1)) :=
            hgeom_sum
        _ ≤ (m n : ℝ) / E n + ((β - 1) / (β * τ_min)) * (α / (α - 1)) * ((m n : ℝ) / E n) := by
            linarith
        _ = C_geom * ((m n : ℝ) / E n) := by dsimp [C_geom]; ring
    have hK_eq : K n = max (T n) (B n) := by dsimp [K]; simp only [hM₁_le, ↓reduceIte]
    have hK_ge1 : 1 ≤ K n := hK_eq ▸ hB_ge1.trans (le_max_right _ _)
    have hK_lb : C₁ * ((m n : ℝ) / E n) ≤ (K n : ℝ) := by
      have hmE_le_K : (m n : ℝ) / E n ≤ (K n : ℝ) :=
        hB_ge_mE.trans (by rw [hK_eq]; exact_mod_cast le_max_right (T n) (B n))
      linarith [show C₁ * ((m n : ℝ) / E n) ≤ (m n : ℝ) / E n from
        mul_le_of_le_one_left (by positivity) (by norm_num [C₁])]
    have hK_ub : (K n : ℝ) ≤ C₂ * ((m n : ℝ) / E n) := by
      rw [hK_eq, Nat.cast_max]
      refine max_le (hT_le.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))
        (hB_le.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)))
    have hK_rpow : (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) :=
      hK_ub.trans ((mul_le_mul_of_nonneg_left hmE_ub hC₂_pos.le).trans_eq (by dsimp [C_ub]; ring))
    have hM₀_le : M₀ ≤ E n := (le_max_left M₀ 2).trans hM₁_le
    have hrem_T : coupledRem (m n) (step n) (0 + T n) ≤ B n := by
      refine coupledRem_of_bucket_le hα hαβ hτmin hE1 hB_ge_mE (Or.inr (by simp))
        fun r hBr hr_le ⟨hrlb, hrub⟩ ↦ ?_
      have hME_lt : (m n : ℝ) / E n < (r : ℝ) := hB_ge_mE.trans_lt (Nat.cast_lt.mpr hBr)
      have hβk := (bucket_idx_bounds hβ1 hE_pos (Nat.zero_lt_of_lt hBr)
        (Nat.cast_le.mp hr_le) hME_lt).1
      have hbin := hgeom_n hM₀_le ⌊Real.log ((m n : ℝ) / (r : ℝ)) / Real.log β⌋₊ r
        hβk hrlb.le hrub
      have hstep_eq : step n r =
          ⌈(α / β) ^ ⌊Real.log ((m n : ℝ) / (r : ℝ)) / Real.log β⌋₊ * τ n * E n⌉₊ := by
        dsimp [step]; simp only [hM₁_le, ↓reduceIte, not_le.mpr hBr]
      rw [← hstep_eq] at hbin
      have hstep_le : step n r ≤ r :=
        le_of_pos_binomial_real_singleton (lt_of_lt_of_le (by positivity) hbin)
      rw [min_eq_right (Nat.cast_le.mpr hstep_le), hstep_eq]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hτ_mem n).1 (by positivity)) hE_pos.le).trans (Nat.le_ceil _)
    have hrem_K : m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n := by
      rw [sub_sum_coupledTarget]
      have hTK : T n ≤ K n := by rw [hK_eq]; exact le_max_left _ _
      have hBK : B n ≤ K n := by rw [hK_eq]; exact le_max_right _ _
      exact ((coupledRem_antitone (m n) (step n) hTK).trans (by simpa using hrem_T)).trans hBK
    refine ⟨hK_ge1, hK_lb, hK_ub, hK_rpow, hrem_K, fun t _ ↦ ?_⟩
    rw [sub_sum_coupledTarget]
    dsimp [f]; rw [coupledTarget_def]
    set r := coupledRem (m n) (step n) t
    by_cases hrB : r ≤ B n
    · have hstep0 : step n r = 0 := by dsimp [step]; simp only [hM₁_le, ↓reduceIte, hrB]
      rw [hstep0, min_zero, binomial_real_Ici_zero]
      exact hpow_le_one
    · have hBr : B n < r := not_le.mp hrB
      have hr_le : r ≤ m n := coupledRem_le (m n) (step n) t
      have hME_lt : (m n : ℝ) / E n < (r : ℝ) := hB_ge_mE.trans_lt (Nat.cast_lt.mpr hBr)
      obtain ⟨hβk, hrlb, hrub⟩ :=
        bucket_idx_bounds hβ1 hE_pos (Nat.zero_lt_of_lt hBr) hr_le hME_lt
      have hbin := hgeom_n hM₀_le ⌊Real.log ((m n : ℝ) / (r : ℝ)) / Real.log β⌋₊ r
        hβk hrlb.le hrub
      have hstep_eq : step n r =
          ⌈(α / β) ^ ⌊Real.log ((m n : ℝ) / (r : ℝ)) / Real.log β⌋₊ * τ n * E n⌉₊ := by
        dsimp [step]; simp only [hM₁_le, ↓reduceIte, hrB]
      rw [← hstep_eq] at hbin
      have hstep_le : step n r ≤ r :=
        le_of_pos_binomial_real_singleton (lt_of_lt_of_le (by positivity) hbin)
      rw [min_eq_right hstep_le]
      exact hbin.trans (measureReal_mono
        (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_Ici.mpr le_rfl)
        (measure_ne_top _ _))
  · push Not at hM₁_le
    have hK_eq : K n = m n := by dsimp [K]; simp only [not_le.mpr hM₁_le, ↓reduceIte]
    have hK_ge1 : 1 ≤ K n := hK_eq ▸ hm_pos
    have hK_lb : C₁ * ((m n : ℝ) / E n) ≤ (K n : ℝ) := by
      rw [hK_eq]
      have hdiv_le : (1 / 2 : ℝ) * ((m n : ℝ) / E n) ≤ (m n : ℝ) := by
        have h := div_le_div_of_nonneg_left hm_pos_r.le (by norm_num) hE_half
        linarith [show (1 / 2 : ℝ) * ((m n : ℝ) / (1 / 2 : ℝ)) = (m n : ℝ) by ring]
      exact hdiv_le
    have hK_ub : (K n : ℝ) ≤ C₂ * ((m n : ℝ) / E n) := by
      rw [hK_eq]
      have h1 : (m n : ℝ) ≤ M₁ * ((m n : ℝ) / E n) :=
        ((le_mul_iff_one_le_right hm_pos_r).mpr
          ((one_le_div hE_pos).mpr hM₁_le.le)).trans_eq (by ring)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hK_rpow : (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
      rw [hK_eq]
      have h1 : D ≤ C_ub := by
        have h2le : 2 ≤ C₂ := (le_max_right _ _).trans (le_max_right _ _)
        dsimp [C_ub]; nlinarith
      exact hm_le_ub.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
          (zero_le_one.trans hlog1))
    have hstep0 : ∀ r, step n r = 0 := fun r ↦ by
      dsimp [step]; simp only [not_le.mpr hM₁_le, ↓reduceIte]
    have hf0 : ∀ t, f n t = 0 := fun t ↦ by dsimp [f]; rw [coupledTarget_def, hstep0, min_zero]
    have hrem_K : m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n := by
      simp [hf0, hK_eq]
    refine ⟨hK_ge1, hK_lb, hK_ub, hK_rpow, hrem_K, fun t _ ↦ ?_⟩
    simp only [hf0, Finset.sum_const_zero, Nat.sub_zero, binomial_real_Ici_zero]
    exact hpow_le_one

end SparseThresholdSchedule

end Papers.arxiv_2305_05565
