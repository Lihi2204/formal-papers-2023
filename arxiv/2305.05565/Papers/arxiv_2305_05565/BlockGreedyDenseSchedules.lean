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
import Papers.arxiv_2305_05565.BlockGreedyCore
import Papers.arxiv_2305_05565.BlockGreedySchedules
import Papers.arxiv_2305_05565.DegreeRemarks
import Papers.arxiv_2305_05565.GeomAlgBounds
import Papers.arxiv_2305_05565.MaxDegree

/-!
# Dense and Unified Unconditional `BlockGreedy` Schedules

Repaired two-phase dense schedule (`exists_blockGreedy_schedule_of_gt_two_log_cond`,
`exists_blockGreedy_schedule_gt_two_log`) and unified regime-switching schedule
(`exists_blockGreedy_schedule_unified`) for `BlockGreedy` (`arXiv:2305.05565v1`, Section 5, and
Appendix C), proved under standard Lean axioms:

- **Pointwise & dense schedules**: whenever `2 log n < m p`, Phase 1 takes binomial floor-median
  steps `⌊r p⌋₊` down to `B₁ = ⌈log n / p⌉₊` in `T₁ = ⌈(2 / p) log (m p / log n)⌉₊` steps, and
  Phase 2 either stops immediately (when `B₁ < Q`) or runs clamped geometric bucket descent from
  `B₁` down to `⌈B₁ / E_mid⌉₊` (when `Q ≤ B₁`), yielding `K n ~ (1 / p) log (m p / log n)` and
  `K n ≤ C_ub n^δ log n`.
- **Unconditional unified schedule**: combines clamped sparse/threshold and dense schedules across
  every `IsBernoulliHSRegime m p δ` without regime-convergence hypotheses.

## Main declarations

- `Papers.arxiv_2305_05565.exists_blockGreedy_schedule_of_gt_two_log_cond`,
  `Papers.arxiv_2305_05565.exists_blockGreedy_schedule_gt_two_log`,
  `Papers.arxiv_2305_05565.exists_blockGreedy_schedule_unified`

## Source correspondence

- `arXiv:2305.05565v1`, Section 5 (`\label{lemma:find_one_col_lb}`, `main.tex:610-650`) and
  Appendix C (`appendix.tex:595-604`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Dense Phase-1 Floor Descent and Probability Clamping -/

section Helpers

private lemma one_le_log_of_ge_sixteen_d {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_pos_of_ge_sixteen_d {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen_d hn)

private lemma two_lt_log_of_ge_sixteen_d {n : ℕ} (hn : 16 ≤ n) : 2 < Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp2 : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) (by linarith))

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_lt2)

private lemma two_le_rpow_half {n : ℕ} (hn : 16 ≤ n) : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h4 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (by norm_num : (2 : ℝ) ≤ 4).trans
    (h4.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)))

private lemma le_of_pos_binomial_real_singleton_d {r s : ℕ} {p : unitInterval}
    (h : 0 < Bin(r, p).real {s}) : s ≤ r := by
  by_contra hlt; push Not at hlt
  rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hlt] at h; simp at h

private lemma binomial_real_Ici_zero_d (r : ℕ) (p : unitInterval) :
    Bin(r, p).real (Set.Ici 0) = 1 := by
  rw [show (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ from by ext k; simp, probReal_univ]

private lemma eventually_log_le_rpow_d {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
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

private lemma eventually_log_sq_le_rpow_d {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, A * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ η := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_le_rpow_d hA (half_pos hη),
    eventually_log_le_rpow_d one_pos (half_pos hη)] with n hn1 h1 h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hmul : (A * Real.log (n : ℝ)) * (1 * Real.log (n : ℝ)) ≤
      (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [← Real.rpow_add hn_pos, add_halves] at hmul
  linarith [show (A * Real.log (n : ℝ)) * (1 * Real.log (n : ℝ)) =
    A * (Real.log (n : ℝ)) ^ 2 by ring]

private noncomputable def pClampSched (c : ℝ) (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else min (1 / 2) (Real.log (n : ℝ) / (n : ℝ) ^ c), by
    split_ifs with hn
    · constructor <;> norm_num
    · have h16 := one_le_log_of_ge_sixteen_d (not_lt.mp hn)
      exact ⟨le_min (by norm_num) (div_nonneg (by linarith) (by positivity)),
        (min_le_left _ _).trans (by norm_num)⟩⟩

private lemma pClampSched_le_log_div {c : ℝ} {n : ℕ} (hn : 16 ≤ n) :
    (pClampSched c n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) ^ c := by
  change (if n < 16 then _ else min (1 / 2) _) ≤ _
  rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le.mpr hlt)]
  exact min_le_right _ _

private lemma inv_sqrt_le_pClampSched {c : ℝ} (hc12 : c ≤ 1 / 2) {n : ℕ} (hn : 16 ≤ n) :
    1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ (pClampSched c n : ℝ) ∧ (pClampSched c n : ℝ) ≤ 1 / 2 := by
  change 1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ (if n < 16 then _ else min (1 / 2) _) ∧
    (if n < 16 then _ else min (1 / 2) _) ≤ 1 / 2
  rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hn (not_le.mpr hlt)]
  refine ⟨le_min (one_div_le_one_div_of_le (by norm_num) (two_le_rpow_half hn)) ?_, min_le_left _ _⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hc_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos (by positivity) c
  calc 1 / (n : ℝ) ^ (1 / 2 : ℝ)
      ≤ 1 / (n : ℝ) ^ c :=
        one_div_le_one_div_of_le hc_pos (Real.rpow_le_rpow_of_exponent_le hn1 hc12)
    _ ≤ Real.log (n : ℝ) / (n : ℝ) ^ c :=
        div_le_div_of_nonneg_right (one_le_log_of_ge_sixteen_d hn) hc_pos.le

private lemma coupledRem_phase1_le {m B₁ n : ℕ} {p : unitInterval} {step : ℕ → ℕ}
    (hn : 16 ≤ n) (hp_pos : 0 < (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hB₁ : Real.log (n : ℝ) / (p : ℝ) ≤ (B₁ : ℝ))
    (hstep : ∀ r, B₁ < r → step r = ⌊(r : ℝ) * (p : ℝ)⌋₊) :
    ∀ t : ℕ, coupledRem m step t ≤ B₁ ∨
      (coupledRem m step t : ℝ) ≤ (m : ℝ) * (1 - (p : ℝ) / 2) ^ t
  | 0 => Or.inr (by simp)
  | t + 1 => by
      rcases coupledRem_phase1_le hn hp_pos hp_half hB₁ hstep t with hB | hR
      · exact Or.inl ((coupledRem_antitone m step (Nat.le_succ t)).trans hB)
      · by_cases hrB : coupledRem m step t ≤ B₁
        · exact Or.inl ((coupledRem_antitone m step (Nat.le_succ t)).trans hrB)
        · right
          have hBr : B₁ < coupledRem m step t := not_le.mp hrB
          set r := coupledRem m step t
          have hlog2 : 2 < Real.log (n : ℝ) := two_lt_log_of_ge_sixteen_d hn
          have h2_lt_rp : 2 < (r : ℝ) * (p : ℝ) := by
            have h1 := hB₁.trans_lt (Nat.cast_lt.mpr hBr)
            exact hlog2.trans ((div_lt_iff₀ hp_pos).mp h1)
          have hfl_ge : (r : ℝ) * (p : ℝ) / 2 ≤ (⌊(r : ℝ) * (p : ℝ)⌋₊ : ℝ) := by
            linarith [Nat.lt_floor_add_one ((r : ℝ) * (p : ℝ))]
          have hfl_le : ⌊(r : ℝ) * (p : ℝ)⌋₊ ≤ r := Nat.floor_le_of_le (by nlinarith)
          have hr1_eq : (coupledRem m step (t + 1) : ℝ) = (r : ℝ) - (⌊(r : ℝ) * (p : ℝ)⌋₊ : ℝ) := by
            rw [coupledRem_succ, coupledTarget_def, hstep r hBr, min_eq_right hfl_le,
              Nat.cast_sub hfl_le]
          rw [hr1_eq, pow_succ]
          have h1p_nn : 0 ≤ 1 - (p : ℝ) / 2 := by linarith
          calc (r : ℝ) - (⌊(r : ℝ) * (p : ℝ)⌋₊ : ℝ)
              ≤ (1 - (p : ℝ) / 2) * (r : ℝ) := by linarith
            _ ≤ (1 - (p : ℝ) / 2) * ((m : ℝ) * (1 - (p : ℝ) / 2) ^ t) :=
                mul_le_mul_of_nonneg_left hR h1p_nn
            _ = (m : ℝ) * ((1 - (p : ℝ) / 2) ^ t * (1 - (p : ℝ) / 2)) := by ring

private lemma coupledRem_phase1_hit {m B₁ n : ℕ} {p : unitInterval} {step : ℕ → ℕ}
    (hn : 16 ≤ n) (hp_pos : 0 < (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hmp : Real.log (n : ℝ) < (m : ℝ) * (p : ℝ))
    (hB₁ : Real.log (n : ℝ) / (p : ℝ) ≤ (B₁ : ℝ))
    (hstep : ∀ r, B₁ < r → step r = ⌊(r : ℝ) * (p : ℝ)⌋₊) :
    let T₁ := ⌈(2 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))⌉₊
    coupledRem m step T₁ ≤ B₁ := by
  intro T₁
  rcases coupledRem_phase1_le hn hp_pos hp_half hB₁ hstep T₁ with hB | hR
  · exact hB
  · have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_d hn
    have hm_pos : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left (hlog_pos.trans hmp) hp_pos.le
    have hT₁_ge : (2 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) ≤ (T₁ : ℝ) :=
      Nat.le_ceil _
    have h1p_exp : (1 - (p : ℝ) / 2) ^ T₁ ≤ Real.exp (-((p : ℝ) / 2) * (T₁ : ℝ)) := by
      calc (1 - (p : ℝ) / 2) ^ T₁
          ≤ (Real.exp (-(p : ℝ) / 2)) ^ T₁ :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p : ℝ) / 2)]) T₁
        _ = Real.exp ((T₁ : ℝ) * (-(p : ℝ) / 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((p : ℝ) / 2) * (T₁ : ℝ)) := by congr 1; ring
    have hexp_arg : -((p : ℝ) / 2) * (T₁ : ℝ) ≤
        -Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hT₁_ge (div_nonneg hp_pos.le zero_le_two)
      have hid : ((p : ℝ) / 2) *
          ((2 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) =
          Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) := by
        field_simp [hp_pos.ne']
      linarith
    have hR_le : (coupledRem m step T₁ : ℝ) ≤ (B₁ : ℝ) := by
      calc (coupledRem m step T₁ : ℝ) ≤ (m : ℝ) * (1 - (p : ℝ) / 2) ^ T₁ := hR
        _ ≤ (m : ℝ) * Real.exp (-((p : ℝ) / 2) * (T₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left h1p_exp (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * Real.exp (-Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (Nat.cast_nonneg m)
        _ = Real.log (n : ℝ) / (p : ℝ) := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hlog_pos)]
            field_simp [hp_pos.ne', hlog_pos.ne', hm_pos.ne']
        _ ≤ (B₁ : ℝ) := hB₁
    exact_mod_cast hR_le

end Helpers

/-! ### Section 2: Dense Two-Phase and Unified Schedules -/

private noncomputable def denseQ (c₀ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (c₀ / 2)⌉₊

private noncomputable def denseB₁ (p : ℕ → unitInterval) (n : ℕ) : ℕ :=
  ⌈Real.log (n : ℝ) / (p n : ℝ)⌉₊

private def denseMidCond (m : ℕ → ℕ) (p : ℕ → unitInterval) (c₀ : ℝ) (n : ℕ) : Prop :=
  2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) ∧ denseQ c₀ n ≤ denseB₁ p n

private noncomputable def denseMidM (m : ℕ → ℕ) (p : ℕ → unitInterval) (c₀ : ℝ) (n : ℕ) : ℕ :=
  by classical exact if denseMidCond m p c₀ n then denseB₁ p n else denseQ c₀ n

private noncomputable def denseMidP (m : ℕ → ℕ) (p : ℕ → unitInterval) (c₀ : ℝ) (n : ℕ) :
    unitInterval :=
  by classical exact if denseMidCond m p c₀ n then p n else pClampSched (c₀ / 2) n

private lemma isBernoulliHSRegime_denseMid {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ c C : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hc : 0 < c) (hC : 0 < C)
    (hm_bd : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ c ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ C * (n : ℝ) ^ C) :
    let c₀ := min c (1 / 2)
    IsBernoulliHSRegime (denseMidM m p c₀) (denseMidP m p c₀) (max δ (1 / 2)) := by
  classical
  intro c₀
  have hc₀_pos : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀_le12 : c₀ ≤ 1 / 2 := min_le_right _ _
  have hδ'_mem : max δ (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le h.δ_pos (le_max_left _ _), max_lt h.δ_lt_one (by norm_num)⟩
  rw [isBernoulliHSRegime_def]
  refine ⟨⟨c₀ / 2, by positivity, max C 2, by positivity, ?_⟩, hδ'_mem, ?_⟩
  · filter_upwards [eventually_ge_atTop 16, hm_bd, (isBernoulliHSRegime_def m p δ ▸ h).2.2,
      h.eventually_m_pos, h.eventually_p_pos] with n hn hmn hpn hm_pos hp_pos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hQ_lb : (c₀ / 2) * (n : ℝ) ^ (c₀ / 2) ≤ (denseQ c₀ n : ℝ) :=
      (mul_le_of_le_one_left (by positivity) (by linarith)).trans (Nat.le_ceil _)
    have hQ_ub : (denseQ c₀ n : ℝ) ≤ max C 2 * (n : ℝ) ^ (max C 2) := by
      have h1 : (denseQ c₀ n : ℝ) ≤ (n : ℝ) ^ (c₀ / 2) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (n : ℝ) ^ (c₀ / 2) ≤ (n : ℝ) ^ (max C 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [le_max_right C 2])
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (max C 2) := Real.one_le_rpow hn1 (by positivity)
      have h4 : (denseQ c₀ n : ℝ) ≤ 2 * (n : ℝ) ^ (max C 2) := by linarith
      exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right C 2) (by positivity))
    by_cases hcnd : denseMidCond m p c₀ n
    · simp only [denseMidM, hcnd, ↓reduceIte]
      refine ⟨hQ_lb.trans (Nat.cast_le.mpr hcnd.2), ?_⟩
      have hB₁_le_m : (denseB₁ p n : ℝ) ≤ (m n : ℝ) := by
        have hlog_div : Real.log (n : ℝ) / (p n : ℝ) < (m n : ℝ) / 2 :=
          (div_lt_iff₀ hp_pos).mpr (by linarith [hcnd.1])
        have hm2 : (2 : ℝ) ≤ (m n : ℝ) := by
          have h1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_d hn
          have h2m : (m n : ℝ) * (p n : ℝ) ≤ (m n : ℝ) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpn.2 (Nat.cast_nonneg _)
          linarith [hcnd.1]
        have h1 := (Nat.ceil_lt_add_one (div_nonneg (log_pos_of_ge_sixteen_d hn).le hp_pos.le)).le
        change (denseB₁ p n : ℝ) ≤ Real.log (n : ℝ) / (p n : ℝ) + 1 at h1
        linarith
      exact hB₁_le_m.trans (hmn.2.trans (mul_le_mul (le_max_left C 2)
        (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left C 2)) (by positivity) (by positivity)))
    · simp only [denseMidM, hcnd, ↓reduceIte]
      exact ⟨hQ_lb, hQ_ub⟩
  · filter_upwards [eventually_ge_atTop 16, (isBernoulliHSRegime_def m p δ ▸ h).2.2] with n hn hpn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    by_cases hcnd : denseMidCond m p c₀ n
    · simp only [denseMidP, hcnd, ↓reduceIte]
      exact ⟨(one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left δ (1 / 2)))).trans hpn.1, hpn.2⟩
    · simp only [denseMidP, hcnd, ↓reduceIte]
      have hcl := inv_sqrt_le_pClampSched (by linarith : c₀ / 2 ≤ 1 / 2) hn
      exact ⟨(one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right δ (1 / 2)))).trans hcl.1, hcl.2⟩

private lemma eventually_mul_denseMid_le {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ c : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hc : 0 < c) :
    let c₀ := min c (1 / 2)
    ∀ᶠ n : ℕ in atTop,
      (denseMidM m p c₀ n : ℝ) * (denseMidP m p c₀ n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  classical
  intro c₀
  filter_upwards [eventually_ge_atTop 16, (isBernoulliHSRegime_def m p δ ▸ h).2.2,
    h.eventually_p_pos] with n hn hpn hp_pos
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_d hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hcnd : denseMidCond m p c₀ n
  · simp only [denseMidM, denseMidP, hcnd, ↓reduceIte]
    have h1 := (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hlog1) hp_pos.le)).le
    change (denseB₁ p n : ℝ) ≤ Real.log (n : ℝ) / (p n : ℝ) + 1 at h1
    calc (denseB₁ p n : ℝ) * (p n : ℝ)
        ≤ (Real.log (n : ℝ) / (p n : ℝ) + 1) * (p n : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hp_pos.le
      _ = Real.log (n : ℝ) + (p n : ℝ) := by field_simp [hp_pos.ne']
      _ ≤ 2 * Real.log (n : ℝ) := by linarith [hpn.2]
  · simp only [denseMidM, denseMidP, hcnd, ↓reduceIte]
    have hQ_le : (denseQ c₀ n : ℝ) ≤ 2 * (n : ℝ) ^ (c₀ / 2) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (c₀ / 2))).le
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c₀ / 2) := Real.one_le_rpow hn1 (by positivity)
      change (denseQ c₀ n : ℝ) ≤ (n : ℝ) ^ (c₀ / 2) + 1 at h1; linarith
    calc (denseQ c₀ n : ℝ) * (pClampSched (c₀ / 2) n : ℝ)
        ≤ (2 * (n : ℝ) ^ (c₀ / 2)) * (Real.log (n : ℝ) / (n : ℝ) ^ (c₀ / 2)) :=
          mul_le_mul hQ_le (pClampSched_le_log_div hn) (unitInterval.nonneg _) (by positivity)
      _ = 2 * Real.log (n : ℝ) := by
          field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) (c₀ / 2)).ne']

private noncomputable def denseStep (Q B₁ B₂ : ℕ) (p : unitInterval) (α β τ E_mid : ℝ)
    (r : ℕ) : ℕ :=
  if Q ≤ B₁ then
    if r ≤ B₂ then 0
    else if r ≤ B₁ then ⌈(α / β) ^ ⌊Real.log ((B₁ : ℝ) / (r : ℝ)) / Real.log β⌋₊ * τ * E_mid⌉₊
    else ⌊(r : ℝ) * (p : ℝ)⌋₊
  else
    if r ≤ B₁ then 0 else ⌊(r : ℝ) * (p : ℝ)⌋₊

private lemma dense_caseA_spec
    {m n Q B₁ B₂ T₁ j₂ T₂ K : ℕ} {p pMid : unitInterval} {mMid : ℕ}
    {δ ε c₀ C α β τ_min τ M₀ E_mid C_geom C₂_caseA C₁ C₂ C_ub : ℝ}
    {step : ℕ → ℕ}
    (hn : 16 ≤ n) (hnM : Real.exp M₀ ≤ (n : ℝ)) (hp_pos : 0 < (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hα : 1 < α) (hαβ : α < β) (hτmin : 0 < τ_min) (hτ_mem : τ_min ≤ τ)
    (hC₂_pos : 0 < C₂) (hC₂A_le : C₂_caseA ≤ C₂)
    (hC₂A_eq : C₂_caseA = 3 + max C_geom 4 / Real.log 2)
    (hC_geom_eq : C_geom = 1 + 2 * (((β - 1) / (β * τ_min)) * (α / (α - 1))))
    (hCub_eq : C_ub = C₂ * (|Real.log C| + C))
    (hmMid : mMid = B₁) (hpMid : pMid = p) (hEmid_eq : E_mid = expectedDMax B₁ n p)
    (hQB : Q ≤ B₁) (hQ_ge : (n : ℝ) ^ (c₀ / 2) ≤ (Q : ℝ))
    (hB₂_eq : B₂ = ⌈(B₁ : ℝ) / E_mid⌉₊)
    (hj₂_eq : j₂ = ⌊Real.log E_mid / Real.log β⌋₊ + 1)
    (hT₂_eq : T₂ = ∑ k ∈ Finset.range j₂,
      ⌈((β - 1) / (β * τ_min)) * ((B₁ : ℝ) / E_mid) * α ^ (-(k : ℤ))⌉₊)
    (hK_eq : K = T₁ + max T₂ B₂)
    (hstep_zero : ∀ r ≤ B₂, step r = 0)
    (hstep_buck : ∀ r, B₂ < r → r ≤ B₁ →
      step r = ⌈(α / β) ^ ⌊Real.log ((B₁ : ℝ) / (r : ℝ)) / Real.log β⌋₊ * τ * E_mid⌉₊)
    (hCE_le_n : (1 + 2 * (Real.exp 1 - 1)) * Real.log (n : ℝ) ≤ (n : ℝ))
    (hsq2_le : 2 * (1 / Real.log β + 1) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (c₀ / 2))
    (hlogR_gt : Real.log 2 < Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)))
    (hT₁_ge1 : 1 ≤ T₁)
    (hT₁_lb : C₁ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ≤ (T₁ : ℝ))
    (hT₁_ub : (T₁ : ℝ) ≤ 3 * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))))
    (hB₁_ge_div : Real.log (n : ℝ) / (p : ℝ) ≤ (B₁ : ℝ))
    (hB₁_le_2div : (B₁ : ℝ) ≤ 2 * Real.log (n : ℝ) / (p : ℝ))
    (hlogR_rpow : Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) ≤
      (|Real.log C| + C) * Real.log (n : ℝ))
    (hinv_p_rpow : 1 / (p : ℝ) ≤ (n : ℝ) ^ δ)
    (hrem_T₁ : coupledRem m step T₁ ≤ B₁)
    (hprob_phase1 : ∀ r, B₁ < r → (n : ℝ) ^ (-ε) ≤ Bin(r, p).real (Set.Ici (min r (step r))))
    (hpow_le_one : (n : ℝ) ^ (-ε) ≤ 1)
    (hgeom_n : M₀ ≤ expectedDMax mMid n pMid → ∀ k r : ℕ, (β : ℝ) ^ k ≤ expectedDMax mMid n pMid →
      β ^ (-(k + 1 : ℤ)) * (mMid : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ β ^ (-(k : ℤ)) * (mMid : ℝ) →
      (n : ℝ) ^ (-ε) ≤ Bin(r, pMid).real {⌈(α / β) ^ k * τ * expectedDMax mMid n pMid⌉₊}) :
    1 ≤ K ∧
    C₁ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ≤ (K : ℝ) ∧
    (K : ℝ) ≤ C₂ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ∧
    (K : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) ∧
    m - ∑ t ∈ Finset.range K, coupledTarget m step t ≤ K ∧
    ∀ t < K,
      (n : ℝ) ^ (-ε) ≤ Bin(m - ∑ s ∈ Finset.range t, coupledTarget m step s, p).real
        (Set.Ici (coupledTarget m step t)) := by
  have hn1 : 1 ≤ n := by omega
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_d hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_d hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hβ1 : 1 < β := hα.trans hαβ
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ1
  have hE_ge_log : Real.log (n : ℝ) ≤ E_mid := by
    rw [hEmid_eq]
    exact ((div_le_iff₀ hp_pos).mp hB₁_ge_div).trans (mul_le_expectedDMax B₁ hn1 p)
  have hM₀_le : M₀ ≤ expectedDMax mMid n pMid := by
    rw [hmMid, hpMid, ← hEmid_eq]
    exact ((Real.log_exp M₀).symm.le.trans (Real.log_le_log (Real.exp_pos M₀) hnM)).trans
      hE_ge_log
  have hE1 : 1 ≤ E_mid := hlog1.trans hE_ge_log
  have hE_pos : 0 < E_mid := zero_lt_one.trans_le hE1
  have hE_le_CE : E_mid ≤ (1 + 2 * (Real.exp 1 - 1)) * Real.log (n : ℝ) := by
    have hmgf := expectedDMax_le_log_add_mul_div B₁ hn1 p one_pos
    rw [div_one, ← hEmid_eq] at hmgf
    have hB₁p : (B₁ : ℝ) * (p : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hB₁_le_2div hp_pos.le).trans_eq (by field_simp [hp_pos.ne'])
    have hexp1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hB₁p hexp1
    linarith
  have hB₁_div_E : (B₁ : ℝ) / E_mid ≤ 2 / (p : ℝ) := by
    calc (B₁ : ℝ) / E_mid
        ≤ (2 * Real.log (n : ℝ) / (p : ℝ)) / Real.log (n : ℝ) :=
          div_le_div₀ (by positivity) hB₁_le_2div hlog_pos hE_ge_log
      _ = 2 / (p : ℝ) := by field_simp [hlog_pos.ne', hp_pos.ne']
  have hB₂_le_4div : (B₂ : ℝ) ≤ 4 / (p : ℝ) := by
    have h1 : (B₂ : ℝ) ≤ (B₁ : ℝ) / E_mid + 1 := by
      rw [hB₂_eq]; exact (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg B₁) hE_pos.le)).le
    have hp_inv : (2 : ℝ) ≤ 1 / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
    have hrew : 4 / (p : ℝ) = 2 / (p : ℝ) + 2 * (1 / (p : ℝ)) := by ring
    linarith
  have hj₂_le : (j₂ : ℝ) ≤ 1 / (p : ℝ) := by
    have hlogE_le_n : Real.log E_mid ≤ Real.log (n : ℝ) :=
      Real.log_le_log hE_pos (hE_le_CE.trans hCE_le_n)
    have hj₂_log : (j₂ : ℝ) ≤ (1 / Real.log β + 1) * Real.log (n : ℝ) := by
      rw [hj₂_eq]
      have hfl : (⌊Real.log E_mid / Real.log β⌋₊ : ℝ) ≤ Real.log (n : ℝ) / Real.log β :=
        (Nat.floor_le (div_nonneg (Real.log_nonneg hE1) hlogβ_pos.le)).trans
          (div_le_div_of_nonneg_right hlogE_le_n hlogβ_pos.le)
      push_cast
      linarith [show Real.log (n : ℝ) / Real.log β = (1 / Real.log β) * Real.log (n : ℝ) by ring]
    have hQ_le : (n : ℝ) ^ (c₀ / 2) ≤ 2 * Real.log (n : ℝ) / (p : ℝ) :=
      hQ_ge.trans ((Nat.cast_le.mpr hQB).trans hB₁_le_2div)
    have hprod : 2 * Real.log (n : ℝ) * (j₂ : ℝ) ≤ 2 * Real.log (n : ℝ) * (1 / (p : ℝ)) := by
      calc 2 * Real.log (n : ℝ) * (j₂ : ℝ)
          ≤ 2 * Real.log (n : ℝ) * ((1 / Real.log β + 1) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hj₂_log (by positivity)
        _ = 2 * (1 / Real.log β + 1) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ (c₀ / 2) := hsq2_le
        _ ≤ 2 * Real.log (n : ℝ) / (p : ℝ) := hQ_le
        _ = 2 * Real.log (n : ℝ) * (1 / (p : ℝ)) := by ring
    exact le_of_mul_le_mul_left hprod (by positivity)
  have hT₂_le : (T₂ : ℝ) ≤ C_geom * (1 / (p : ℝ)) := by
    have hgeom_sum := sum_ceil_geom_le (N := j₂)
      (A := ((β - 1) / (β * τ_min)) * ((B₁ : ℝ) / E_mid)) (α := α)
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)) hα
    have hfac_le : ((β - 1) / (β * τ_min)) * ((B₁ : ℝ) / E_mid) * (α / (α - 1)) ≤
        2 * (((β - 1) / (β * τ_min)) * (α / (α - 1))) * (1 / (p : ℝ)) := by
      have hcoef : 0 ≤ ((β - 1) / (β * τ_min)) * (α / (α - 1)) :=
        mul_nonneg (div_nonneg (by linarith) (by positivity))
          (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
      calc ((β - 1) / (β * τ_min)) * ((B₁ : ℝ) / E_mid) * (α / (α - 1))
          = (((β - 1) / (β * τ_min)) * (α / (α - 1))) * ((B₁ : ℝ) / E_mid) := by ring
        _ ≤ (((β - 1) / (β * τ_min)) * (α / (α - 1))) * (2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hB₁_div_E hcoef
        _ = 2 * (((β - 1) / (β * τ_min)) * (α / (α - 1))) * (1 / (p : ℝ)) := by ring
    have h1 : (T₂ : ℝ) ≤ (j₂ : ℝ) +
        ((β - 1) / (β * τ_min)) * ((B₁ : ℝ) / E_mid) * (α / (α - 1)) := by
      rw [hT₂_eq, Nat.cast_sum]; exact hgeom_sum
    have h2 : C_geom * (1 / (p : ℝ)) =
        1 / (p : ℝ) + 2 * (((β - 1) / (β * τ_min)) * (α / (α - 1))) * (1 / (p : ℝ)) := by
      rw [hC_geom_eq]; ring
    linarith
  have hmax_le : ((max T₂ B₂ : ℕ) : ℝ) ≤ max C_geom 4 * (1 / (p : ℝ)) := by
    rw [Nat.cast_max]
    exact max_le (hT₂_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (hB₂_le_4div.trans ((by ring : 4 / (p : ℝ) = 4 * (1 / (p : ℝ))).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  have hinv_p_le : 1 / (p : ℝ) ≤ (1 / Real.log 2) *
      ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]; exact hlogR_gt.le
    calc 1 / (p : ℝ) = (1 / (p : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (1 / (p : ℝ)) *
            ((1 / Real.log 2) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / Real.log 2) *
            ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by ring
  have hK_ge1 : 1 ≤ K := hK_eq ▸ hT₁_ge1.trans (Nat.le_add_right _ _)
  have hK_lb : C₁ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ≤ (K : ℝ) :=
    hT₁_lb.trans (Nat.cast_le.mpr (hK_eq ▸ Nat.le_add_right _ _))
  have hK_ub :
      (K : ℝ) ≤ C₂ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by
    have hmax_log : ((max T₂ B₂ : ℕ) : ℝ) ≤ (max C_geom 4 / Real.log 2) *
        ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) :=
      hmax_le.trans ((mul_le_mul_of_nonneg_left hinv_p_le
        (le_trans (by norm_num) (le_max_right C_geom 4))).trans_eq (by ring))
    rw [hK_eq, Nat.cast_add]
    calc (T₁ : ℝ) + ((max T₂ B₂ : ℕ) : ℝ)
        ≤ C₂_caseA * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by
          rw [hC₂A_eq]; linarith
      _ ≤ C₂ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hC₂A_le
            (mul_nonneg (by positivity) (hlog2_pos.le.trans hlogR_gt.le))
  have hK_rpow : (K : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
    have h1 : (1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) ≤
        (n : ℝ) ^ δ * ((|Real.log C| + C) * Real.log (n : ℝ)) :=
      mul_le_mul hinv_p_rpow hlogR_rpow (hlog2_pos.le.trans hlogR_gt.le) (by positivity)
    exact hK_ub.trans ((mul_le_mul_of_nonneg_left h1 hC₂_pos.le).trans_eq (by rw [hCub_eq]; ring))
  have hB₂_m : (B₁ : ℝ) / E_mid ≤ (B₂ : ℝ) := by rw [hB₂_eq]; exact Nat.le_ceil _
  have hrem_T₁T₂ : coupledRem m step (T₁ + T₂) ≤ B₂ := by
    rw [hT₂_eq, hj₂_eq]
    refine coupledRem_of_bucket_le hα hαβ hτmin hE1 (hEmid_eq ▸ hB₂_m)
      (Or.inr (Nat.cast_le.mpr hrem_T₁)) fun r hBr hr_le ⟨hrlb, hrub⟩ ↦ ?_
    have hME_lt : (B₁ : ℝ) / E_mid < (r : ℝ) := hB₂_m.trans_lt (Nat.cast_lt.mpr hBr)
    have hβk := (bucket_idx_bounds hβ1 hE_pos (Nat.zero_lt_of_lt hBr)
      (Nat.cast_le.mp hr_le) hME_lt).1
    set k := ⌊Real.log ((B₁ : ℝ) / (r : ℝ)) / Real.log β⌋₊
    have hbin : (n : ℝ) ^ (-ε) ≤ Bin(r, p).real {⌈(α / β) ^ k * τ * E_mid⌉₊} := by
      have hraw : (n : ℝ) ^ (-ε) ≤ Bin(r, pMid).real {⌈(α / β) ^ k * τ * E_mid⌉₊} := by
        rw [hEmid_eq, ← hpMid, ← hmMid]
        exact hgeom_n hM₀_le k r (by rw [hmMid, hpMid, ← hEmid_eq]; exact hβk)
          (hmMid.symm ▸ hrlb.le) (hmMid.symm ▸ hrub)
      rwa [hpMid] at hraw
    have hstep_eq : step r = ⌈(α / β) ^ k * τ * E_mid⌉₊ := hstep_buck r hBr (Nat.cast_le.mp hr_le)
    rw [← hstep_eq] at hbin
    have hstep_le : step r ≤ r :=
      le_of_pos_binomial_real_singleton_d (lt_of_lt_of_le (by positivity) hbin)
    rw [min_eq_right (Nat.cast_le.mpr hstep_le), hstep_eq]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ_mem (by positivity)) hE_pos.le).trans (Nat.le_ceil _)
  have hrem_K : m - ∑ t ∈ Finset.range K, coupledTarget m step t ≤ K := by
    rw [sub_sum_coupledTarget]
    have hTK : T₁ + T₂ ≤ K := by rw [hK_eq]; exact Nat.add_le_add_left (le_max_left _ _) _
    have hBK : B₂ ≤ K := by rw [hK_eq]; exact (le_max_right T₂ B₂).trans (Nat.le_add_left _ _)
    exact ((coupledRem_antitone m step hTK).trans hrem_T₁T₂).trans hBK
  refine ⟨hK_ge1, hK_lb, hK_ub, hK_rpow, hrem_K, fun t _ ↦ ?_⟩
  rw [sub_sum_coupledTarget, coupledTarget_def]
  set r := coupledRem m step t
  by_cases hrB₂ : r ≤ B₂
  · rw [hstep_zero r hrB₂, min_zero, binomial_real_Ici_zero_d]; exact hpow_le_one
  · by_cases hrB₁ : r ≤ B₁
    · have hB₂r : B₂ < r := not_le.mp hrB₂
      have hME_lt : (B₁ : ℝ) / E_mid < (r : ℝ) := hB₂_m.trans_lt (Nat.cast_lt.mpr hB₂r)
      obtain ⟨hβk, hrlb, hrub⟩ :=
        bucket_idx_bounds hβ1 hE_pos (Nat.zero_lt_of_lt hB₂r) hrB₁ hME_lt
      set k := ⌊Real.log ((B₁ : ℝ) / (r : ℝ)) / Real.log β⌋₊
      have hbin : (n : ℝ) ^ (-ε) ≤ Bin(r, p).real {⌈(α / β) ^ k * τ * E_mid⌉₊} := by
        have hraw : (n : ℝ) ^ (-ε) ≤ Bin(r, pMid).real {⌈(α / β) ^ k * τ * E_mid⌉₊} := by
          rw [hEmid_eq, ← hpMid, ← hmMid]
          exact hgeom_n hM₀_le k r (by rw [hmMid, hpMid, ← hEmid_eq]; exact hβk)
            (hmMid.symm ▸ hrlb.le) (hmMid.symm ▸ hrub)
        rwa [hpMid] at hraw
      have hstep_eq : step r = ⌈(α / β) ^ k * τ * E_mid⌉₊ := hstep_buck r hB₂r hrB₁
      rw [← hstep_eq] at hbin
      have hstep_le : step r ≤ r :=
        le_of_pos_binomial_real_singleton_d (lt_of_lt_of_le (by positivity) hbin)
      rw [min_eq_right hstep_le]
      exact hbin.trans (measureReal_mono
        (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_Ici.mpr le_rfl)
        (measure_ne_top _ _))
    · exact hprob_phase1 r (not_le.mp hrB₁)

private lemma dense_caseB_spec
    {m n Q B₁ T₁ K : ℕ} {p : unitInterval}
    {δ ε c c₀ C C₁ C₂_caseB C₂ C_ub : ℝ} {step : ℕ → ℕ}
    (hn : 16 ≤ n) (hc : 0 < c) (hc₀_pos : 0 < c₀) (hc₀_le_c : c₀ ≤ c)
    (hp_pos : 0 < (p : ℝ)) (hC₂_pos : 0 < C₂)
    (hC₂B_eq : C₂_caseB = max 3 (8 / c₀)) (hC₂B_le : C₂_caseB ≤ C₂)
    (hCub_eq : C_ub = C₂ * (|Real.log C| + C))
    (hmn : c * (n : ℝ) ^ c ≤ (m : ℝ) ∧ (m : ℝ) ≤ C * (n : ℝ) ^ C)
    (hBQ : B₁ < Q) (hQ_le : (Q : ℝ) ≤ (n : ℝ) ^ (c₀ / 2) + 1)
    (hK_eq : K = max T₁ B₁) (hstep_zero : ∀ r ≤ B₁, step r = 0)
    (hlog_c4 : (2 / c) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (c₀ / 4))
    (hlogR_gt : Real.log 2 < Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)))
    (hT₁_ge1 : 1 ≤ T₁)
    (hT₁_lb : C₁ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ≤ (T₁ : ℝ))
    (hT₁_ub : (T₁ : ℝ) ≤ 3 * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))))
    (hB₁_ge_div : Real.log (n : ℝ) / (p : ℝ) ≤ (B₁ : ℝ))
    (hB₁_le_2div : (B₁ : ℝ) ≤ 2 * Real.log (n : ℝ) / (p : ℝ))
    (hlogR_rpow : Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) ≤
      (|Real.log C| + C) * Real.log (n : ℝ))
    (hinv_p_rpow : 1 / (p : ℝ) ≤ (n : ℝ) ^ δ)
    (hrem_T₁ : coupledRem m step T₁ ≤ B₁)
    (hprob_phase1 : ∀ r, B₁ < r → (n : ℝ) ^ (-ε) ≤ Bin(r, p).real (Set.Ici (min r (step r))))
    (hpow_le_one : (n : ℝ) ^ (-ε) ≤ 1) :
    1 ≤ K ∧
    C₁ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ≤ (K : ℝ) ∧
    (K : ℝ) ≤ C₂ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ∧
    (K : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) ∧
    m - ∑ t ∈ Finset.range K, coupledTarget m step t ≤ K ∧
    ∀ t < K,
      (n : ℝ) ^ (-ε) ≤ Bin(m - ∑ s ∈ Finset.range t, coupledTarget m step s, p).real
        (Set.Ici (coupledTarget m step t)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_d hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_d hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_ge1 : 1 ≤ K := hK_eq ▸ hT₁_ge1.trans (le_max_left _ _)
  have hK_lb : C₁ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) ≤ (K : ℝ) :=
    hT₁_lb.trans (Nat.cast_le.mpr (hK_eq ▸ le_max_left _ _))
  have hB₁_lt_2rpow : (B₁ : ℝ) < 2 * (n : ℝ) ^ (c₀ / 2) := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c₀ / 2) := Real.one_le_rpow hn1_r (by positivity)
    exact (Nat.cast_lt.mpr hBQ).trans_le (by linarith)
  have hinv_p_lt : 1 / (p : ℝ) < 2 * (n : ℝ) ^ (c₀ / 2) := by
    have h1 : 1 / (p : ℝ) ≤ (B₁ : ℝ) :=
      (div_le_div_of_nonneg_right hlog1 hp_pos.le).trans hB₁_ge_div
    exact h1.trans_lt hB₁_lt_2rpow
  have hp_gt : 1 / (2 * (n : ℝ) ^ (c₀ / 2)) < (p : ℝ) := by
    simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hp_pos) hinv_p_lt
  have hR_ge_rpow : (n : ℝ) ^ (c₀ / 4) ≤ (m : ℝ) * (p : ℝ) / Real.log (n : ℝ) := by
    have hm_ge : c * (n : ℝ) ^ c₀ ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1_r hc₀_le_c) hc.le).trans
        hmn.1
    have hsq_c₀ : (n : ℝ) ^ (c₀ / 2) * (n : ℝ) ^ (c₀ / 2) = (n : ℝ) ^ c₀ := by
      rw [← Real.rpow_add hn_pos, add_halves]
    have hsq_c₄ : (n : ℝ) ^ (c₀ / 4) * (n : ℝ) ^ (c₀ / 4) = (n : ℝ) ^ (c₀ / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hlog_le : Real.log (n : ℝ) ≤ (c / 2) * (n : ℝ) ^ (c₀ / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_c4 (half_pos hc).le
      have h2 : (c / 2) * ((2 / c) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp [hc.ne']
      linarith
    have hmp_ge : (c / 2) * (n : ℝ) ^ (c₀ / 2) ≤ (m : ℝ) * (p : ℝ) := by
      calc (c / 2) * (n : ℝ) ^ (c₀ / 2)
          = (c * (n : ℝ) ^ c₀) * (1 / (2 * (n : ℝ) ^ (c₀ / 2))) := by
            rw [← hsq_c₀]; field_simp [(Real.rpow_pos_of_pos hn_pos (c₀ / 2)).ne']
        _ ≤ (m : ℝ) * (p : ℝ) := mul_le_mul hm_ge hp_gt.le (by positivity) (by positivity)
    rw [le_div_iff₀ hlog_pos]
    calc (n : ℝ) ^ (c₀ / 4) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ (c₀ / 4) * ((c / 2) * (n : ℝ) ^ (c₀ / 4)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (c / 2) * (n : ℝ) ^ (c₀ / 2) := by rw [← hsq_c₄]; ring
      _ ≤ (m : ℝ) * (p : ℝ) := hmp_ge
  have hlog_le_R :
      Real.log (n : ℝ) ≤ (4 / c₀) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos (c₀ / 4)) hR_ge_rpow
    rw [Real.log_rpow hn_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / c₀)
    have hid : (4 / c₀) * ((c₀ / 4) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hc₀_pos.ne']
    linarith
  have hB₁_ub : (B₁ : ℝ) ≤
      (8 / c₀) * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by
    calc (B₁ : ℝ) ≤ (2 * (1 / (p : ℝ))) * Real.log (n : ℝ) := by
          linarith [show 2 * Real.log (n : ℝ) / (p : ℝ) =
            2 * (1 / (p : ℝ)) * Real.log (n : ℝ) by ring]
      _ ≤ (2 * (1 / (p : ℝ))) *
            ((4 / c₀) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_le_R (by positivity)
      _ = (8 / c₀) * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by ring
  have hK_ub :
      (K : ℝ) ≤ C₂ * ((1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ))) := by
    rw [hK_eq, Nat.cast_max]
    have hlog_nn : 0 ≤ (1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) :=
      mul_nonneg (by positivity) (hlog2_pos.le.trans hlogR_gt.le)
    have h3 : (3 : ℝ) ≤ C₂ := (le_max_left 3 (8 / c₀)).trans (hC₂B_eq ▸ hC₂B_le)
    have h8 : 8 / c₀ ≤ C₂ := (le_max_right 3 (8 / c₀)).trans (hC₂B_eq ▸ hC₂B_le)
    exact max_le (hT₁_ub.trans (mul_le_mul_of_nonneg_right h3 hlog_nn))
      (hB₁_ub.trans (mul_le_mul_of_nonneg_right h8 hlog_nn))
  have hK_rpow : (K : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
    have hlogR_nn : 0 ≤ Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) :=
      hlog2_pos.le.trans hlogR_gt.le
    have h1 : (1 / (p : ℝ)) * Real.log ((m : ℝ) * (p : ℝ) / Real.log (n : ℝ)) ≤
        (n : ℝ) ^ δ * ((|Real.log C| + C) * Real.log (n : ℝ)) :=
      mul_le_mul hinv_p_rpow hlogR_rpow hlogR_nn (Real.rpow_nonneg hn_pos.le δ)
    exact hK_ub.trans ((mul_le_mul_of_nonneg_left h1 hC₂_pos.le).trans_eq (by rw [hCub_eq]; ring))
  have hrem_K : m - ∑ t ∈ Finset.range K, coupledTarget m step t ≤ K := by
    rw [sub_sum_coupledTarget]
    have hTK : T₁ ≤ K := by rw [hK_eq]; exact le_max_left _ _
    have hBK : B₁ ≤ K := by rw [hK_eq]; exact le_max_right _ _
    exact ((coupledRem_antitone m step hTK).trans hrem_T₁).trans hBK
  refine ⟨hK_ge1, hK_lb, hK_ub, hK_rpow, hrem_K, fun t _ ↦ ?_⟩
  rw [sub_sum_coupledTarget, coupledTarget_def]
  set r := coupledRem m step t
  by_cases hrB₁ : r ≤ B₁
  · rw [hstep_zero r hrB₁, min_zero, binomial_real_Ici_zero_d]; exact hpow_le_one
  · exact hprob_phase1 r (not_le.mp hrB₁)


/-! ### Section 2: Dense Two-Phase and Unified Schedules -/

section DenseAndUnifiedSchedules

/-- Pointwise dense schedule conditioned on `2 * log n < m n * p n`: yields both the dense
regime schedule (`exists_blockGreedy_schedule_gt_two_log`) and the dense branch of
`exists_blockGreedy_schedule_unified`. -/
theorem exists_blockGreedy_schedule_of_gt_two_log_cond {m : ℕ → ℕ} {p : ℕ → unitInterval}
    {δ ε : ℝ} (h : IsBernoulliHSRegime m p δ) (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (C₁ C₂ C_ub : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C_ub ∧ ∀ᶠ n : ℕ in atTop,
        2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) →
          1 ≤ K n ∧
          C₁ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
            (K n : ℝ) ∧
          (K n : ℝ) ≤
            C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ∧
          (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) ∧
          m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n ∧
          ∀ t < K n,
            (n : ℝ) ^ (-ε) ≤
              Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t)) := by
  classical
  obtain ⟨c, hc, C, hC, hm_bd⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  let c₀ : ℝ := min c (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀_le_c : c₀ ≤ c := min_le_left _ _
  have hreg_mid := isBernoulliHSRegime_denseMid h hc hC hm_bd
  have hmp_mid := eventually_mul_denseMid_le h hc
  obtain ⟨M₀, _, α, hα, β, hαβ, τ_min, hτmin, _, _, τ, hτ_mem, hgeom⟩ :=
    eventually_binomial_real_geom_alg_ge hreg_mid two_pos hmp_mid hε
  have hβ1 : 1 < β := hα.trans hαβ
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ1
  let C_E : ℝ := 1 + 2 * (Real.exp 1 - 1)
  have hCE_pos : 0 < C_E := by
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    dsimp [C_E]; positivity
  let E_mid : ℕ → ℝ := fun n ↦ expectedDMax (denseMidM m p c₀ n) n (denseMidP m p c₀ n)
  let T₁ : ℕ → ℕ := fun n ↦
    ⌈(2 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))⌉₊
  let B₂ : ℕ → ℕ := fun n ↦ ⌈(denseB₁ p n : ℝ) / E_mid n⌉₊
  let j₂ : ℕ → ℕ := fun n ↦ ⌊Real.log (E_mid n) / Real.log β⌋₊ + 1
  let T₂ : ℕ → ℕ := fun n ↦
    ∑ k ∈ Finset.range (j₂ n),
      ⌈((β - 1) / (β * τ_min)) * ((denseB₁ p n : ℝ) / E_mid n) * α ^ (-(k : ℤ))⌉₊
  let step : ℕ → ℕ → ℕ := fun n r ↦
    denseStep (denseQ c₀ n) (denseB₁ p n) (B₂ n) (p n) α β (τ n) (E_mid n) r
  let K : ℕ → ℕ := fun n ↦
    if denseQ c₀ n ≤ denseB₁ p n then T₁ n + max (T₂ n) (B₂ n) else max (T₁ n) (denseB₁ p n)
  let f : ℕ → ℕ → ℕ := fun n t ↦ coupledTarget (m n) (step n) t
  let C_geom : ℝ := 1 + 2 * (((β - 1) / (β * τ_min)) * (α / (α - 1)))
  let C₂_caseA : ℝ := 3 + max C_geom 4 / Real.log 2
  let C₂_caseB : ℝ := max 3 (8 / c₀)
  let C₁ : ℝ := 2
  let C₂ : ℝ := max C₂_caseA C₂_caseB
  let C_ub : ℝ := C₂ * (|Real.log C| + C)
  have hC₁_pos : 0 < C₁ := by norm_num [C₁]
  have hC₂B_pos : 0 < C₂_caseB := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC₂_pos : 0 < C₂ := hC₂B_pos.trans_le (le_max_right _ _)
  have hCub_pos : 0 < C_ub := mul_pos hC₂_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hC)
  refine ⟨K, f, C₁, C₂, C_ub, hC₁_pos, hC₂_pos, hCub_pos, ?_⟩
  let A_sq2 : ℝ := 2 * (1 / Real.log β + 1)
  have hA_sq2_pos : 0 < A_sq2 := by positivity
  have hrpow_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (⌈Real.exp M₀⌉₊ + 1), hm_bd,
    (isBernoulliHSRegime_def m p δ ▸ h).2.2, h.eventually_m_pos, h.eventually_p_pos,
    hgeom, hrpow_half.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_log_le_rpow_d hCE_pos one_pos,
    eventually_log_sq_le_rpow_d hA_sq2_pos (by positivity : 0 < c₀ / 2),
    eventually_log_le_rpow_d (div_pos two_pos hc) (by positivity : 0 < c₀ / 4)] with
    n hn hnM hmn hpn hm_pos hp_pos hgeom_n hne_half hCE_le_n hsq2_le hlog_c4
  intro h2log
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_d hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen_d hn
  have hpow_le_one : (n : ℝ) ^ (-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1_r (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR_gt2 : 2 < (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) := (lt_div_iff₀ hlog_pos).mpr h2log
  have hlogR_gt : Real.log 2 < Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) :=
    Real.log_lt_log two_pos hR_gt2
  have hT₁_lb : C₁ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
      (T₁ n : ℝ) :=
    (by ring : 2 * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) =
      (2 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))).symm ▸ Nat.le_ceil _
  have hT₁_ge1 : 1 ≤ T₁ n := by
    have hp_inv : 2 ≤ 1 / (p n : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith [hpn.2])
    have hmul : 1 < (1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) :=
      (by linarith [half_lt_log_two] : 1 < 2 * Real.log 2).trans_le
        (mul_le_mul hp_inv hlogR_gt.le hlog2_pos.le (by positivity))
    have h4 : (2 : ℝ) < (2 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) := by
      linarith [show (2 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) =
        2 * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) by ring]
    exact Nat.ceil_pos.mpr (by linarith)
  have hT₁_ub : (T₁ n : ℝ) ≤
      3 * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) := by
    have hp_inv : 2 ≤ 1 / (p n : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith [hpn.2])
    have hmul : 1 < (1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) :=
      (by linarith [half_lt_log_two] : 1 < 2 * Real.log 2).trans_le
        (mul_le_mul hp_inv hlogR_gt.le hlog2_pos.le (by positivity))
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 2 / (p n : ℝ))
      (hlog2_pos.le.trans hlogR_gt.le))).le
    change (T₁ n : ℝ) ≤
      (2 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) + 1 at h1
    linarith [show (2 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) =
      2 * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) by ring]
  have hB₁_ge_div : Real.log (n : ℝ) / (p n : ℝ) ≤ (denseB₁ p n : ℝ) := Nat.le_ceil _
  have hB₁_le_2div : (denseB₁ p n : ℝ) ≤ 2 * Real.log (n : ℝ) / (p n : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hlog_pos.le hp_pos.le)).le
    have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / (p n : ℝ) :=
      (one_le_div hp_pos).mpr (by linarith [hpn.2])
    change (denseB₁ p n : ℝ) ≤ Real.log (n : ℝ) / (p n : ℝ) + 1 at h1
    linarith [show 2 * Real.log (n : ℝ) / (p n : ℝ) = 2 * (Real.log (n : ℝ) / (p n : ℝ)) by ring]
  have hlogR_rpow : Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ≤
      (|Real.log C| + C) * Real.log (n : ℝ) := by
    have hR_le : (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ≤ C * (n : ℝ) ^ C := by
      have hm_le_C : (m n : ℝ) * (p n : ℝ) ≤ C * (n : ℝ) ^ C :=
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (hpn.2.trans (by norm_num))).trans hmn.2
      exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) hp_pos.le) hlog1).trans hm_le_C
    have hlog_C := Real.log_le_log (by positivity) hR_le
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos C).ne', Real.log_rpow hn_pos] at hlog_C
    have habs : Real.log C ≤ |Real.log C| * Real.log (n : ℝ) :=
      (le_abs_self (Real.log C)).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
    linarith
  have hinv_p_rpow : 1 / (p n : ℝ) ≤ (n : ℝ) ^ δ := by
    simpa using one_div_le_one_div_of_le (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)) hpn.1
  have hphase1_step : ∀ r, denseB₁ p n < r → step n r = ⌊(r : ℝ) * (p n : ℝ)⌋₊ := fun r hrB ↦ by
    dsimp [step, denseStep]
    by_cases hQB : denseQ c₀ n ≤ denseB₁ p n
    · simp only [hQB, ↓reduceIte]
      have hB₂_le_B₁ : B₂ n ≤ denseB₁ p n := by
        have hcond : denseMidCond m p c₀ n := ⟨h2log, hQB⟩
        have hEmid : E_mid n = expectedDMax (denseB₁ p n) n (p n) := by
          dsimp [E_mid, denseMidM, denseMidP]; simp only [hcond, ↓reduceIte]
        have h1_le_E : 1 ≤ E_mid n := by
          rw [hEmid]
          exact hlog1.trans (((div_le_iff₀ hp_pos).mp hB₁_ge_div).trans
            (mul_le_expectedDMax (denseB₁ p n) hn1 (p n)))
        exact Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) h1_le_E)
      simp only [show ¬ r ≤ B₂ n by omega, not_le.mpr hrB, ↓reduceIte]
    · simp only [hQB, not_le.mpr hrB, ↓reduceIte]
  have hrem_T₁ : coupledRem (m n) (step n) (T₁ n) ≤ denseB₁ p n :=
    coupledRem_phase1_hit hn hp_pos hpn.2 (by linarith) hB₁_ge_div hphase1_step
  have hprob_phase1 : ∀ r, denseB₁ p n < r →
      (n : ℝ) ^ (-ε) ≤ Bin(r, p n).real (Set.Ici (min r (step n r))) := fun r hrB ↦ by
    rw [hphase1_step r hrB]
    have hfl_le : ⌊(r : ℝ) * (p n : ℝ)⌋₊ ≤ r := Nat.floor_le_of_le (by nlinarith [hpn.2])
    rw [min_eq_right hfl_le]
    exact hne_half.trans (one_half_le_binomial_real_Ici_floor r (p n))
  by_cases hQB : denseQ c₀ n ≤ denseB₁ p n
  · have hcond : denseMidCond m p c₀ n := ⟨h2log, hQB⟩
    have hmMid : denseMidM m p c₀ n = denseB₁ p n := by
      dsimp [denseMidM]; simp only [hcond, ↓reduceIte]
    have hpMid : denseMidP m p c₀ n = p n := by
      dsimp [denseMidP]; simp only [hcond, ↓reduceIte]
    have hnM' : Real.exp M₀ ≤ (n : ℝ) := by
      have h1 : Real.exp M₀ ≤ (⌈Real.exp M₀⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp M₀⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnM
      linarith
    exact dense_caseA_spec (B₂ := B₂ n) (j₂ := j₂ n) (T₂ := T₂ n) (K := K n)
      (E_mid := E_mid n) (step := step n)
      hn hnM' hp_pos hpn.2 hα hαβ hτmin (hτ_mem n).1 hC₂_pos
      (le_max_left _ _) rfl rfl rfl hmMid hpMid
      (by dsimp [E_mid]; rw [hmMid, hpMid])
      hQB (Nat.le_ceil _) rfl rfl rfl (by dsimp [K]; simp only [hQB, ↓reduceIte])
      (fun r hr ↦ by dsimp [step, denseStep]; simp only [hQB, hr, ↓reduceIte])
      (fun r hBr hr ↦ by
        dsimp [step, denseStep]; simp only [hQB, not_le.mpr hBr, hr, ↓reduceIte])
      (by simpa using hCE_le_n) hsq2_le hlogR_gt hT₁_ge1 hT₁_lb hT₁_ub hB₁_ge_div hB₁_le_2div
      hlogR_rpow hinv_p_rpow hrem_T₁ hprob_phase1 hpow_le_one hgeom_n
  · have hBQ : denseB₁ p n < denseQ c₀ n := not_le.mp hQB
    exact dense_caseB_spec hn hc hc₀_pos hc₀_le_c hp_pos hC₂_pos rfl (le_max_right _ _) rfl
      hmn hBQ (Nat.ceil_lt_add_one (by positivity)).le
      (by dsimp [K]; simp only [hQB, ↓reduceIte])
      (fun r hr ↦ by dsimp [step, denseStep]; simp only [hQB, hr, ↓reduceIte])
      hlog_c4 hlogR_gt hT₁_ge1 hT₁_lb hT₁_ub hB₁_ge_div hB₁_le_2div hlogR_rpow hinv_p_rpow
      hrem_T₁ hprob_phase1 hpow_le_one

/-- Repaired dense schedule (`\label{lemma:find_one_col_lb}`, Case `(ii)`/`(iii)`): assuming
`IsBernoulliHSRegime m p δ` and `m * p / log n → ∞`, for any `ε > 0` there exist `K, f` and
constants `C₁, C₂, C_ub > 0` such that eventually `1 ≤ K n`,
`C₁ * ((1 / p n) * log (m n * p n / log n)) ≤ K n ≤ C₂ * ((1 / p n) * log (m n * p n / log n))`,
`K n ≤ C_ub * n ^ δ * log n`, `m n - ∑_{t < K n} f n t ≤ K n`, and
`n ^ (-ε) ≤ Bin(m n - ∑_{s < t} f n s, p n).real [f n t, ∞)`. -/
theorem exists_blockGreedy_schedule_gt_two_log {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ ε : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (C₁ C₂ C_ub : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C_ub ∧ ∀ᶠ n : ℕ in atTop,
        1 ≤ K n ∧
        C₁ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤ (K n : ℝ) ∧
        (K n : ℝ) ≤
          C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ∧
        (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) ∧
        m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n ∧
        ∀ t < K n,
          (n : ℝ) ^ (-ε) ≤ Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t)) := by
  obtain ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, hCub, hev⟩ :=
    exists_blockGreedy_schedule_of_gt_two_log_cond h hε
  refine ⟨K, f, C₁, C₂, C_ub, hC₁, hC₂, hCub, ?_⟩
  filter_upwards [eventually_ge_atTop 16, hdense.eventually_gt_atTop 2, hev] with n hn hgt hcond
  exact hcond ((lt_div_iff₀ (log_pos_of_ge_sixteen_d hn)).mp hgt)

/-- Unconditional unified schedule (`\label{lemma:find_one_col_lb}` across all regimes): for any
`IsBernoulliHSRegime m p δ` and `ε > 0`, there exist `K, f` and constants `C₁, C₂, C_ub > 0`
such that eventually `1 ≤ K n`, `K n ≤ C_ub * n ^ δ * log n`, `m n - ∑_{t < K n} f n t ≤ K n`,
`n^{-ε} ≤ Bin(m n - ∑_{s < t} f n s, p n).real [f n t, ∞)` for all `t < K n`, with
`C₁ * (m n / 𝔼[d_max]) ≤ K n ≤ C₂ * (m n / 𝔼[d_max])` when `m n * p n ≤ 2 * log n` and
`C₁ * ((1 / p n) * log (m n * p n / log n)) ≤ K n ≤ C₂ * ((1 / p n) * log (m n * p n / log n))`
when `2 * log n < m n * p n`. -/
theorem exists_blockGreedy_schedule_unified {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ ε : ℝ}
    (h : IsBernoulliHSRegime m p δ) (hε : 0 < ε) :
    ∃ (K : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (C₁ C₂ C_ub : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C_ub ∧ ∀ᶠ n : ℕ in atTop,
        1 ≤ K n ∧
        (K n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) ∧
        m n - ∑ t ∈ Finset.range (K n), f n t ≤ K n ∧
        (∀ t < K n,
          (n : ℝ) ^ (-ε) ≤
            Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t))) ∧
        ((m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ) →
          C₁ * ((m n : ℝ) / expectedDMax (m n) n (p n)) ≤ (K n : ℝ) ∧
          (K n : ℝ) ≤ C₂ * ((m n : ℝ) / expectedDMax (m n) n (p n))) ∧
        (2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) →
          C₁ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
            (K n : ℝ) ∧
          (K n : ℝ) ≤
            C₂ * ((1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))) := by
  classical
  obtain ⟨c, hc, C, hC, hm_bd⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  let c₀ : ℝ := min c (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc (by norm_num)
  let δ' : ℝ := max δ (1 / 2)
  have hδ'_mem : δ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le h.δ_pos (le_max_left _ _), max_lt h.δ_lt_one (by norm_num)⟩
  let condLe : ℕ → Prop := fun n ↦ (m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ)
  let mLe : ℕ → ℕ := fun n ↦ if condLe n then m n else ⌈(n : ℝ) ^ (c₀ / 2)⌉₊
  let pLe : ℕ → unitInterval := fun n ↦ if condLe n then p n else pClampSched (c₀ / 2) n
  have hreg_le : IsBernoulliHSRegime mLe pLe δ' := by
    rw [isBernoulliHSRegime_def]
    refine ⟨⟨c₀ / 2, by positivity, max C 2, by positivity, ?_⟩, hδ'_mem, ?_⟩
    · filter_upwards [eventually_ge_atTop 16, hm_bd] with n hn hmn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      by_cases hcnd : condLe n
      · simp only [mLe, hcnd, ↓reduceIte]
        have h1 : (c₀ / 2) * (n : ℝ) ^ (c₀ / 2) ≤ c * (n : ℝ) ^ c :=
          mul_le_mul (by linarith [min_le_left c (1 / 2)])
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [min_le_left c (1 / 2)]))
            (by positivity) hc.le
        have h2 : C * (n : ℝ) ^ C ≤ max C 2 * (n : ℝ) ^ (max C 2) :=
          mul_le_mul (le_max_left C 2)
            (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left C 2)) (by positivity) (by positivity)
        exact ⟨h1.trans hmn.1, hmn.2.trans h2⟩
      · simp only [mLe, hcnd, ↓reduceIte]
        have h1 : (c₀ / 2) * (n : ℝ) ^ (c₀ / 2) ≤ (⌈(n : ℝ) ^ (c₀ / 2)⌉₊ : ℝ) :=
          (mul_le_of_le_one_left (by positivity) (by linarith [min_le_right c (1 / 2)])).trans
            (Nat.le_ceil _)
        have h2 : (⌈(n : ℝ) ^ (c₀ / 2)⌉₊ : ℝ) ≤ max C 2 * (n : ℝ) ^ (max C 2) := by
          have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (c₀ / 2))).le
          have h4 : (n : ℝ) ^ (c₀ / 2) ≤ (n : ℝ) ^ (max C 2) :=
            Real.rpow_le_rpow_of_exponent_le hn1
              (by linarith [min_le_right c (1 / 2), le_max_right C 2])
          have h5 : (1 : ℝ) ≤ (n : ℝ) ^ (max C 2) := Real.one_le_rpow hn1 (by positivity)
          have h6 : (⌈(n : ℝ) ^ (c₀ / 2)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (max C 2) := by linarith
          exact h6.trans (mul_le_mul_of_nonneg_right (le_max_right C 2) (by positivity))
        exact ⟨h1, h2⟩
    · filter_upwards [eventually_ge_atTop 16, (isBernoulliHSRegime_def m p δ ▸ h).2.2] with n hn hpn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      by_cases hcnd : condLe n
      · simp only [pLe, hcnd, ↓reduceIte]
        exact ⟨(one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left δ (1 / 2)))).trans hpn.1, hpn.2⟩
      · simp only [pLe, hcnd, ↓reduceIte]
        have hcl :=
          inv_sqrt_le_pClampSched (by linarith [min_le_right c (1 / 2)] : c₀ / 2 ≤ 1 / 2) hn
        exact ⟨(one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right δ (1 / 2)))).trans hcl.1, hcl.2⟩
  have hmp_le : ∀ᶠ n : ℕ in atTop, (mLe n : ℝ) * (pLe n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    by_cases hcnd : condLe n
    · simp only [mLe, pLe, hcnd, ↓reduceIte]; exact hcnd
    · simp only [mLe, pLe, hcnd, ↓reduceIte]
      have hQ_le : (⌈(n : ℝ) ^ (c₀ / 2)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (c₀ / 2) := by
        have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (c₀ / 2))).le
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c₀ / 2) := Real.one_le_rpow hn1 (by positivity)
        linarith
      calc (⌈(n : ℝ) ^ (c₀ / 2)⌉₊ : ℝ) * (pClampSched (c₀ / 2) n : ℝ)
          ≤ (2 * (n : ℝ) ^ (c₀ / 2)) * (Real.log (n : ℝ) / (n : ℝ) ^ (c₀ / 2)) :=
            mul_le_mul hQ_le (pClampSched_le_log_div hn) (unitInterval.nonneg _) (by positivity)
        _ = 2 * Real.log (n : ℝ) := by
            field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) (c₀ / 2)).ne']
  obtain ⟨K_le, f_le, C₁_le, C₂_le, _, hC₁le_pos, hC₂le_pos, _, hsched_le⟩ :=
    exists_blockGreedy_schedule_le_log hreg_le two_pos hmp_le hε
  obtain ⟨K_gt, f_gt, C₁_gt, C₂_gt, C_ub_gt, hC₁gt_pos, hC₂gt_pos, hCub_gt_pos, hsched_gt⟩ :=
    exists_blockGreedy_schedule_of_gt_two_log_cond h hε
  let K : ℕ → ℕ := fun n ↦ if condLe n then K_le n else K_gt n
  let f : ℕ → ℕ → ℕ := fun n t ↦ if condLe n then f_le n t else f_gt n t
  let C₁ : ℝ := min C₁_le C₁_gt
  let C₂ : ℝ := max C₂_le C₂_gt
  let C_ub : ℝ := max (4 * C₂_le) C_ub_gt
  refine ⟨K, f, C₁, C₂, C_ub, lt_min hC₁le_pos hC₁gt_pos, hC₂le_pos.trans_le (le_max_left _ _),
    hCub_gt_pos.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 16, (isBernoulliHSRegime_def m p δ ▸ h).2.2,
    h.eventually_m_pos, h.eventually_p_pos, one_half_le_expectedDMax h, hsched_le, hsched_gt] with
    n hn hpn hm_pos hp_pos hE_half hle_n hgt_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_ge_sixteen_d hn
  by_cases hcnd : condLe n
  · have hmLe : mLe n = m n := by dsimp [mLe]; simp only [hcnd, ↓reduceIte]
    have hpLe : pLe n = p n := by dsimp [pLe]; simp only [hcnd, ↓reduceIte]
    have hK_eq : K n = K_le n := by dsimp [K]; simp only [hcnd, ↓reduceIte]
    have hf_eq : f n = f_le n := by ext t; dsimp [f]; simp only [hcnd, ↓reduceIte]
    rw [hmLe, hpLe] at hle_n
    obtain ⟨h1, hlb, hub, _, hrem, hprob⟩ := hle_n
    rw [hK_eq, hf_eq]
    have hmE_nn : 0 ≤ (m n : ℝ) / expectedDMax (m n) n (p n) :=
      div_nonneg (Nat.cast_nonneg _) (expectedDMax_nonneg _ _ _)
    have hm_ub : (m n : ℝ) ≤ 2 * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
      have h1' : (m n : ℝ) * (1 / (n : ℝ) ^ δ) ≤ 2 * Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hpn.1 (Nat.cast_nonneg _)).trans hcnd
      rw [mul_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos δ)] at h1'
      linarith
    have hK_rpow : (K_le n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
      have hmE_le :
          (m n : ℝ) / expectedDMax (m n) n (p n) ≤ 4 * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
        have h2m : (m n : ℝ) / expectedDMax (m n) n (p n) ≤ 2 * (m n : ℝ) :=
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hE_half).trans_eq (by ring)
        linarith
      calc (K_le n : ℝ) ≤ C₂_le * ((m n : ℝ) / expectedDMax (m n) n (p n)) := hub
        _ ≤ C₂_le * (4 * (n : ℝ) ^ δ * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmE_le hC₂le_pos.le
        _ = (4 * C₂_le) * (n : ℝ) ^ δ * Real.log (n : ℝ) := by ring
        _ ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (by positivity)) hlog_pos.le
    refine ⟨h1, hK_rpow, hrem, hprob, fun _ ↦ ⟨?_, ?_⟩, fun hgt ↦ absurd hgt (not_lt.mpr hcnd)⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left C₁_le C₁_gt) hmE_nn).trans hlb
    · exact hub.trans (mul_le_mul_of_nonneg_right (le_max_left C₂_le C₂_gt) hmE_nn)
  · have h2log : 2 * Real.log (n : ℝ) < (m n : ℝ) * (p n : ℝ) := not_le.mp hcnd
    have hK_eq : K n = K_gt n := by dsimp [K]; simp only [hcnd, ↓reduceIte]
    have hf_eq : f n = f_gt n := by ext t; dsimp [f]; simp only [hcnd, ↓reduceIte]
    obtain ⟨h1, hlb, hub, hrpow, hrem, hprob⟩ := hgt_n h2log
    rw [hK_eq, hf_eq]
    have hR_le : (1 / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) ≥ 0 := by
      have hR2 : 2 < (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) := (lt_div_iff₀ hlog_pos).mpr h2log
      exact mul_nonneg (by positivity) (Real.log_pos (one_lt_two.trans hR2)).le
    have hrpow_ub : (K_gt n : ℝ) ≤ C_ub * (n : ℝ) ^ δ * Real.log (n : ℝ) :=
      hrpow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) hlog_pos.le)
    refine ⟨h1, hrpow_ub, hrem, hprob, fun hle ↦ absurd h2log (not_lt.mpr hle), fun _ ↦ ⟨?_, ?_⟩⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_right C₁_le C₁_gt) hR_le).trans hlb
    · exact hub.trans (mul_le_mul_of_nonneg_right (le_max_right C₂_le C₂_gt) hR_le)

end DenseAndUnifiedSchedules

end Papers.arxiv_2305_05565
