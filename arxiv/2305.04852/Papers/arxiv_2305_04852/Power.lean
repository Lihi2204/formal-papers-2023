module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.TubeConcentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multivariate Power and Regret Upper Bounds for Isotonic Subgroup Selection

This module formalizes the multivariate high-probability and expected regret upper bounds
(Theorem 10) and optimal subsample-size specialization `m₀ = min n ⌈n λ^2 / σ^2⌉₊` (Corollary 11)
for `issSelectionSet` under `d = 1 ∨ OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)`
from Section 3.2 and Appendix A.2 of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».ordConnected_superLevelSet_inter_support`:
  order-connectedness of `superLevelSet τ P.regFun ∩ P.marginal.support` when `P.regFun` is
  monotone and `P.marginal.support` is order-connected.
* `Papers.«arxiv-2305.04852».thm_powerBound`,
  `Papers.«arxiv-2305.04852».thm_powerBound_of_ordConnected_support`:
  multivariate high-probability and expected regret upper bounds (Theorem 10).
* `Papers.«arxiv-2305.04852».cor_powerBound`,
  `Papers.«arxiv-2305.04852».cor_powerBound_of_ordConnected_support`:
  optimal subsample-size expected regret upper bounds (Corollary 11).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-- Whenever `P.regFun` is monotone and `P.marginal.support` is order-connected, the active
superlevel-support intersection `superLevelSet τ P.regFun ∩ P.marginal.support` is
order-connected. -/
lemma ordConnected_superLevelSet_inter_support {d : ℕ} (τ : ℝ) {P : CovariateResponseLaw d}
    (hmono : Monotone P.regFun) (hsupp : OrdConnected P.marginal.support) :
    OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support) :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨mem_superLevelSet_iff.mpr
    ((mem_superLevelSet_iff.mp hx.1).trans (hmono hz.1)), hsupp.out hx.2 hy.2 hz⟩⟩

private noncomputable def powerBoundB (d : ℕ) (θ : ℝ) : ℝ :=
  512 * (2 : ℝ) ^ d * θ * Real.log (16 * (9 : ℝ) ^ d * θ)

private lemma powerBoundB_ge {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 < θ) :
    1 ≤ Real.log (16 * (9 : ℝ) ^ d * θ) ∧ 1024 ≤ powerBoundB d θ := by
  have h9 : (9 : ℝ) ≤ (9 : ℝ) ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hd
  have he : Real.exp 1 ≤ 16 * (9 : ℝ) ^ d * θ := by
    calc Real.exp 1 ≤ 144 := Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 16 * 9 * 1 := by ring
      _ ≤ 16 * (9 : ℝ) ^ d * θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h9 (by norm_num)) hθ.le zero_le_one (by positivity)
  have hlog : 1 ≤ Real.log (16 * (9 : ℝ) ^ d * θ) :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
  have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by simpa using pow_le_pow_right₀ one_le_two hd
  refine ⟨hlog, ?_⟩
  change 1024 ≤ 512 * (2 : ℝ) ^ d * θ * Real.log (16 * (9 : ℝ) ^ d * θ)
  calc (1024 : ℝ) = 512 * 2 * 1 * 1 := by norm_num
    _ ≤ 512 * (2 : ℝ) ^ d * θ * Real.log (16 * (9 : ℝ) ^ d * θ) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2d (by norm_num)) hθ.le zero_le_one
          (by positivity)) hlog zero_le_one (by positivity)

private lemma powerBound_radius_arith {d n m : ℕ} (hd : 1 ≤ d) {σ γ lam θ α δ r : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm1 : 1 ≤ m) (hm : m ≤ n)
    (hr_eq : r = (powerBoundB d θ) ^ (1 / (d : ℝ)) *
      ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
          logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
        (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ))))
    (hr_le1 : r ≤ 1) :
    0 < r ∧ powerBoundB d θ * logPlus ((m : ℝ) / δ) ≤ (m : ℝ) * r ^ d ∧ 2 ≤ m ∧ 2 ≤ n ∧
      2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
        (2 * Real.log (2 * (m : ℝ) / (δ / 2)) +
          (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
          3 * Real.log (Real.log (2 * (n : ℝ)))) ≤
        (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hm)
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨hlog_K₀_ge1, hB_ge⟩ := powerBoundB_ge hd hθ
  let B_circ : ℝ := powerBoundB d θ
  have hB_pos : 0 < B_circ := by dsimp [B_circ]; linarith
  let C_circ : ℝ := B_circ ^ (1 / (d : ℝ))
  have hC_circ_ge1 : 1 ≤ C_circ := Real.one_le_rpow (by dsimp [B_circ]; linarith) (by positivity)
  have hC_circ_pos : 0 < C_circ := zero_lt_one.trans_le hC_circ_ge1
  let A₁ : ℝ := σ ^ 2 / ((n : ℝ) * lam ^ 2)
  let U₁ : ℝ := (m : ℝ) * logPlus (n : ℝ) / min α δ
  let L₁ : ℝ := logPlus U₁
  let L₂ : ℝ := logPlus ((m : ℝ) / δ)
  let p₁ : ℝ := 1 / (2 * γ + (d : ℝ))
  let p₂ : ℝ := 1 / (d : ℝ)
  have hr_def : r = C_circ * ((A₁ * L₁) ^ p₁ + (L₂ / (m : ℝ)) ^ p₂) := hr_eq
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact mul_pos hC_circ_pos (add_pos
      (Real.rpow_pos_of_pos (mul_pos (by dsimp [A₁]; positivity) (logPlus_pos _)) _)
      (Real.rpow_pos_of_pos (div_pos (logPlus_pos _) hm_pos) _))
  have hrpow_d : ∀ {x : ℝ}, 0 ≤ x → (x ^ p₂) ^ d = x := fun {x} hx ↦ by
    dsimp [p₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hmr_ge : B_circ * L₂ ≤ (m : ℝ) * r ^ d := by
    have hterm_le : C_circ * (L₂ / (m : ℝ)) ^ p₂ ≤ r := by
      rw [hr_def]
      have h1 : 0 ≤ (A₁ * L₁) ^ p₁ :=
        Real.rpow_nonneg (mul_nonneg (by dsimp [A₁]; positivity) (logPlus_pos _).le) _
      exact (le_add_of_nonneg_of_le (mul_nonneg hC_circ_pos.le h1) le_rfl).trans_eq (by ring)
    have hpow := pow_le_pow_left₀
      (mul_nonneg hC_circ_pos.le (Real.rpow_nonneg (div_nonneg (logPlus_pos _).le hm_pos.le) _))
      hterm_le d
    rw [mul_pow, hrpow_d hB_pos.le, hrpow_d (div_nonneg (logPlus_pos _).le hm_pos.le)] at hpow
    calc B_circ * L₂ = (m : ℝ) * (B_circ * (L₂ / (m : ℝ))) := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) * r ^ d := mul_le_mul_of_nonneg_left hpow hm_pos.le
  have hrd_le1 : r ^ d ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
  have hm_ge_B : B_circ ≤ (m : ℝ) := by
    have h1 : B_circ ≤ B_circ * L₂ := le_mul_of_one_le_right hB_pos.le (one_le_logPlus _)
    have h2 : (m : ℝ) * r ^ d ≤ (m : ℝ) := mul_le_of_le_one_right hm_pos.le hrd_le1
    linarith
  have hm2 : 2 ≤ m := by
    exact_mod_cast (by dsimp [B_circ] at hm_ge_B; linarith : (2 : ℝ) ≤ (m : ℝ))
  have hn2 : 2 ≤ n := hm2.trans hm
  refine ⟨hr_pos, hmr_ge, hm2, hn2, ?_⟩
  have hexp_pos : 0 < 2 * γ + (d : ℝ) := by linarith
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hterm1_le : C_circ * (A₁ * L₁) ^ p₁ ≤ r := by
    rw [hr_def]
    have h2 : 0 ≤ (L₂ / (m : ℝ)) ^ p₂ :=
      Real.rpow_nonneg (div_nonneg (logPlus_pos _).le hm_pos.le) _
    nlinarith
  have hrpow_g := Real.rpow_le_rpow
    (mul_nonneg hC_circ_pos.le (Real.rpow_nonneg (mul_nonneg hA₁_pos.le (logPlus_pos _).le) _))
    hterm1_le hexp_pos.le
  rw [Real.mul_rpow hC_circ_pos.le
      (Real.rpow_nonneg (mul_nonneg hA₁_pos.le (logPlus_pos _).le) _),
    ← Real.rpow_mul (mul_nonneg hA₁_pos.le (logPlus_pos _).le),
    show p₁ * (2 * γ + (d : ℝ)) = 1 from one_div_mul_cancel hexp_pos.ne', Real.rpow_one,
    Real.rpow_add hr_pos (2 * γ) (d : ℝ), Real.rpow_natCast] at hrpow_g
  have hB_le_Cc : B_circ ≤ C_circ ^ (2 * γ + (d : ℝ)) := by
    have hBd : C_circ ^ (d : ℝ) = B_circ := by
      rw [Real.rpow_natCast]; exact hrpow_d hB_pos.le
    exact hBd.symm.le.trans (Real.rpow_le_rpow_of_exponent_le hC_circ_ge1 (by linarith))
  have hBAL : B_circ * (A₁ * L₁) ≤ r ^ (2 * γ) * r ^ d :=
    (mul_le_mul_of_nonneg_right hB_le_Cc (mul_nonneg hA₁_pos.le (logPlus_pos _).le)).trans hrpow_g
  have hrg_pos : 0 < r ^ (2 * γ) := Real.rpow_pos_of_pos hr_pos _
  have hcnt_50 : 50 * (σ ^ 2 / (lam ^ 2 * r ^ (2 * γ))) * L₁ ≤
      (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ) := by
    have hfac : 0 ≤ (n : ℝ) / (2 * (2 : ℝ) ^ d * θ * r ^ (2 * γ)) := by positivity
    have hm_b := mul_le_mul_of_nonneg_left hBAL hfac
    have hLHS : (n : ℝ) / (2 * (2 : ℝ) ^ d * θ * r ^ (2 * γ)) * (B_circ * (A₁ * L₁)) =
        (B_circ / (2 * (2 : ℝ) ^ d * θ)) * (σ ^ 2 / (lam ^ 2 * r ^ (2 * γ))) * L₁ := by
      dsimp [A₁]; field_simp [hn_pos.ne', hlam.ne', hθ_pos.ne', hrg_pos.ne']
    have hRHS : (n : ℝ) / (2 * (2 : ℝ) ^ d * θ * r ^ (2 * γ)) *
        (r ^ (2 * γ) * r ^ d) = (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ) := by
      field_simp [hθ_pos.ne', hrg_pos.ne']
    rw [hLHS, hRHS] at hm_b
    have hB_div : (50 : ℝ) ≤ B_circ / (2 * (2 : ℝ) ^ d * θ) := by
      rw [le_div_iff₀ (by positivity)]
      change 50 * (2 * (2 : ℝ) ^ d * θ) ≤ 512 * (2 : ℝ) ^ d * θ * Real.log (16 * (9 : ℝ) ^ d * θ)
      calc 50 * (2 * (2 : ℝ) ^ d * θ) = 100 * ((2 : ℝ) ^ d * θ) := by ring
        _ ≤ 512 * ((2 : ℝ) ^ d * θ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (512 * ((2 : ℝ) ^ d * θ)) * Real.log (16 * (9 : ℝ) ^ d * θ) :=
            le_mul_of_one_le_right (by positivity) hlog_K₀_ge1
        _ = 512 * (2 : ℝ) ^ d * θ * Real.log (16 * (9 : ℝ) ^ d * θ) := by ring
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB_div (by positivity)) (logPlus_pos _).le).trans hm_b
  have hmin_pos : 0 < min α δ := lt_min hα.1 hδ.1
  have hU₁_pos : 0 < U₁ := div_pos (mul_pos hm_pos (logPlus_pos _)) hmin_pos
  have hl_1 : Real.log (2 * (m : ℝ) / (δ / 2)) ≤ 4 * L₁ := by
    have hle : 2 * (m : ℝ) / (δ / 2) ≤ 4 * U₁ := by
      rw [show 2 * (m : ℝ) / (δ / 2) = 4 * ((m : ℝ) / δ) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_div_of_nonneg_left hm_pos.le hmin_pos (min_le_right α δ)).trans
        (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hm_pos.le (one_le_logPlus _)) hmin_pos.le)
    exact (Real.log_le_log (div_pos (by positivity) (by linarith [hδ.1])) hle).trans
      (log_mul_le_mul_logPlus (by norm_num) hU₁_pos)
  have hl_2 : Real.log ((5.2 : ℝ) * (m : ℝ) / α) ≤ (5.2 : ℝ) * L₁ := by
    have hle : (5.2 : ℝ) * (m : ℝ) / α ≤ (5.2 : ℝ) * U₁ := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (div_le_div_of_nonneg_left hm_pos.le hmin_pos (min_le_left α δ)).trans
        (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hm_pos.le (one_le_logPlus _)) hmin_pos.le)
    exact (Real.log_le_log (div_pos (by positivity) hα.1) hle).trans
      (log_mul_le_mul_logPlus (by norm_num) hU₁_pos)
  have hl_3 : Real.log (Real.log (2 * (n : ℝ))) ≤ 2 * L₁ := by
    have hl2n_pos : 0 < Real.log (2 * (n : ℝ)) :=
      Real.log_pos (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2])
    have hl2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * U₁ := by
      have h1 : Real.log (2 * (n : ℝ)) ≤ 2 * logPlus (n : ℝ) :=
        log_mul_le_mul_logPlus one_le_two hn_pos
      have h2 : logPlus (n : ℝ) ≤ U₁ := by
        dsimp [U₁]
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hmin_lt1 : min α δ ≤ 1 := (min_le_left α δ).trans hα.2.le
        exact (le_mul_of_one_le_left (logPlus_pos _).le hm1_r).trans
          ((div_one _).symm.le.trans
            (div_le_div_of_nonneg_left (mul_nonneg hm_pos.le (logPlus_pos _).le)
              hmin_pos hmin_lt1))
      linarith
    exact (Real.log_le_log hl2n_pos hl2n_le).trans (log_mul_le_mul_logPlus one_le_two hU₁_pos)
  have hS_le : 2 * Real.log (2 * (m : ℝ) / (δ / 2)) +
      (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
      3 * Real.log (Real.log (2 * (n : ℝ))) ≤ 25 * L₁ := by
    have hL₁_pos : 0 < L₁ := logPlus_pos U₁
    linarith
  calc 2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
        (2 * Real.log (2 * (m : ℝ) / (δ / 2)) +
          (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
          3 * Real.log (Real.log (2 * (n : ℝ))))
      ≤ 2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) * (25 * L₁) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = 50 * (σ ^ 2 / (lam ^ 2 * r ^ (2 * γ))) * L₁ := by ring
    _ ≤ (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ) := hcnt_50

private lemma exists_good_covariates_powerBound {d n m q : ℕ} (hd : 1 ≤ d)
    {τ σ γ lam θ δ r : ℝ} (hlam : 0 < lam) (hθ : 1 < θ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hr_mem : r ∈ Set.Ioc (0 : ℝ) 1)
    (hm1 : 1 ≤ m) (hm : m ≤ n)
    (hmr_ge : powerBoundB d θ * logPlus ((m : ℝ) / δ) ≤ (m : ℝ) * r ^ d)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ ∩ classReg d τ γ lam θ)
    (hconn : d = 1 ∨ OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support))
    {S₀ S₁ : Fin q → Set (Fin d → ℝ)}
    (hq_le : q ≤ ⌊(9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1))⌋₊)
    (hballs : ∀ j : Fin q,
      ∃ z₀ ∈ superLevelSet τ P.regFun ∩ P.marginal.support,
      ∃ z₁ ∈ superLevelSet τ P.regFun ∩ P.marginal.support,
        S₀ j = Metric.closedBall z₀ r ∧ S₁ j = Metric.closedBall z₁ r ∧
          z₀ + (3 * r) • (fun _ ↦ (1 : ℝ)) ≤ z₁)
    (hS₀_le_S₁ : ∀ j : Fin q, ∀ x₀ ∈ S₀ j, ∀ x₁ ∈ S₁ j, x₀ ≤ x₁)
    (hS₀_sup : ∀ j : Fin q, S₀ j ⊆ superLevelSet (τ + lam * r ^ γ) P.regFun)
    (hmass : ∀ j : Fin q, θ⁻¹ * r ^ d ≤ min (P.marginal.real (S₀ j)) (P.marginal.real (S₁ j))) :
    ∃ Ω₀ : Set (Fin n → (Fin d → ℝ)),
      MeasurableSet Ω₀ ∧ (Measure.pi fun _ : Fin n ↦ P.marginal).real Ω₀ᶜ ≤ δ / 2 ∧
      ∀ X ∈ Ω₀,
        (∀ i : Fin n, X i ∈ P.marginal.support) ∧
        (∀ j : Fin q, ∃ i : Fin m, X (Fin.castLE hm i) ∈ S₁ j) ∧
        ∀ x_pt : Fin d → ℝ, x_pt ∈ P.marginal.support →
          (∃ j : Fin q, ∃ y₁ ∈ S₁ j, y₁ ≤ x_pt) →
          ∃ r_pt : ℝ,
            (∀ i ∈ lowerBallIndices x_pt r_pt X, τ + lam * r ^ γ ≤ P.regFun (X i)) ∧
            (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ) ≤
              ((lowerBallIndices x_pt r_pt X).card : ℝ) := by
  classical
  obtain ⟨hP_mon, hP_reg⟩ := hP
  obtain ⟨hprob, hmono, _⟩ := mem_classMon_iff.mp hP_mon
  obtain ⟨_, hreg_vol, _⟩ := mem_classReg_iff.mp hP_reg
  have : IsProbabilityMeasure P.marginal := ((isJointProbLaw_def P).mp hprob).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hm)
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hr_pos : 0 < r := hr_mem.1
  have hr_le1 : r ≤ 1 := hr_mem.2
  obtain ⟨hlog_K₀_ge1, hB_ge⟩ := powerBoundB_ge hd hθ
  have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by simpa using pow_le_pow_right₀ one_le_two hd
  let K₀ : ℝ := 16 * (9 : ℝ) ^ d * θ
  let B_circ : ℝ := powerBoundB d θ
  let L₂ : ℝ := logPlus ((m : ℝ) / δ)
  have hB_pos : 0 < B_circ := by dsimp [B_circ]; linarith
  have hrd_inv_le_m : (r ^ d)⁻¹ ≤ (m : ℝ) :=
    (inv_le_iff_one_le_mul₀ (pow_pos hr_pos d)).mpr
      (by
        have h1 : B_circ ≤ B_circ * L₂ := le_mul_of_one_le_right hB_pos.le (one_le_logPlus _)
        dsimp [B_circ, L₂] at h1 hmr_ge ⊢; linarith)
  have hr_neg_le_m : r ^ (-((d : ℝ) - 1)) ≤ (m : ℝ) := by
    rw [show -((d : ℝ) - 1) = 1 + -(d : ℝ) by ring, Real.rpow_add hr_pos, Real.rpow_one,
      Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    exact (mul_le_mul hr_le1 hrd_inv_le_m (inv_nonneg.mpr (pow_nonneg hr_pos.le d))
      zero_le_one).trans_eq (one_mul _)
  have hlog_K₀_bound : ∀ {c : ℝ}, 0 < c → c ≤ K₀ * ((m : ℝ) / δ) →
      Real.log c ≤ 2 * Real.log K₀ * L₂ := fun {c} hc hcle ↦ by
    have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
    have hmd_pos : 0 < (m : ℝ) / δ := div_pos hm_pos hδ.1
    calc Real.log c ≤ Real.log (K₀ * ((m : ℝ) / δ)) := Real.log_le_log hc hcle
      _ = Real.log K₀ + Real.log ((m : ℝ) / δ) := Real.log_mul hK₀_pos.ne' hmd_pos.ne'
      _ ≤ Real.log K₀ + L₂ := add_le_add_right (le_logPlus_of_pos hmd_pos) _
      _ ≤ 2 * Real.log K₀ * L₂ := by nlinarith [one_le_logPlus ((m : ℝ) / δ), hlog_K₀_ge1]
  choose z₀_fn hz₀_K z₁_fn _ hS₀_eq hS₁_eq hz_gap using hballs
  have hS₀_meas : ∀ j : Fin q, MeasurableSet (S₀ j) :=
    fun j ↦ hS₀_eq j ▸ Metric.isClosed_closedBall.measurableSet
  have hS₁_meas : ∀ j : Fin q, MeasurableSet (S₁ j) :=
    fun j ↦ hS₁_eq j ▸ Metric.isClosed_closedBall.measurableSet
  let μX : Measure (Fin n → (Fin d → ℝ)) := Measure.pi fun _ : Fin n ↦ P.marginal
  let Ω_supp : Set (Fin n → (Fin d → ℝ)) := Set.pi Set.univ fun _ : Fin n ↦ P.marginal.support
  have hΩ_supp_meas : MeasurableSet Ω_supp :=
    MeasurableSet.univ_pi fun _ ↦ Measure.isClosed_support.measurableSet
  have hΩ_supp_bad : μX.real Ω_suppᶜ = 0 := by
    have h1 : P.marginal P.marginal.support = 1 :=
      (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp
        P.marginal.measure_compl_support
    have hpi : μX Ω_supp = 1 := by rw [Measure.pi_pi]; simp [h1]
    rw [Measure.real, (prob_compl_eq_zero_iff hΩ_supp_meas).mpr hpi, ENNReal.toReal_zero]
  let E_S_bad : Set (Fin n → (Fin d → ℝ)) := ⋃ j : Fin q,
    ({X | r ^ d / (2 * θ) ≤
        (∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) (X i)) / (n : ℝ)}ᶜ ∪
      {X | r ^ d / (2 * θ) ≤
        (∑ i : Fin m, (S₁ j).indicator 1 (X (Fin.castLE hm i))) / (m : ℝ)}ᶜ)
  have hES_meas : MeasurableSet E_S_bad := MeasurableSet.iUnion fun j ↦
    (measurableSet_le measurable_const ((Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator (hS₀_meas j)).comp
        (measurable_pi_apply i)).div_const _)).compl.union
    (measurableSet_le measurable_const ((Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator (hS₁_meas j)).comp
        (measurable_pi_apply (Fin.castLE hm i))).div_const _)).compl
  have hK_prod_nn : 0 ≤ θ * Real.log K₀ * L₂ :=
    mul_nonneg (mul_nonneg hθ_pos.le (zero_le_one.trans hlog_K₀_ge1)) (logPlus_pos _).le
  have hES_bad : μX.real E_S_bad ≤ δ / 4 := by
    have hmr_chern : 8 * θ * Real.log (4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / (δ / 2)) ≤
        (m : ℝ) * r ^ d := by
      have hc_pos : 0 < 4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / (δ / 2) :=
        div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hr_pos _)) (by linarith [hδ.1])
      have hc_le : 4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / (δ / 2) ≤
          K₀ * ((m : ℝ) / δ) := by
        rw [show 4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / (δ / 2) =
          8 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / δ by ring,
          show K₀ * ((m : ℝ) / δ) = (16 * (9 : ℝ) ^ d * θ * (m : ℝ)) / δ by dsimp [K₀]; ring]
        refine div_le_div_of_nonneg_right ?_ hδ.1.le
        calc 8 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1))
            ≤ 8 * (9 : ℝ) ^ d * θ * (m : ℝ) := mul_le_mul_of_nonneg_left hr_neg_le_m (by positivity)
          _ ≤ 16 * (9 : ℝ) ^ d * θ * (m : ℝ) := by
              rw [mul_assoc 8, mul_assoc 8, mul_assoc 16, mul_assoc 16]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hl := hlog_K₀_bound hc_pos hc_le
      have hB_def : B_circ = 512 * (2 : ℝ) ^ d * θ * Real.log K₀ := rfl
      have h1 : 8 * θ * Real.log (4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / (δ / 2)) ≤
          16 * (θ * Real.log K₀ * L₂) := by
        calc 8 * θ * Real.log (4 * (9 : ℝ) ^ d * θ * r ^ (-((d : ℝ) - 1)) / (δ / 2))
            ≤ 8 * θ * (2 * Real.log K₀ * L₂) := mul_le_mul_of_nonneg_left hl (by positivity)
          _ = 16 * (θ * Real.log K₀ * L₂) := by ring
      have h2 : 16 * (θ * Real.log K₀ * L₂) ≤ B_circ * L₂ := by
        rw [hB_def, show 512 * (2 : ℝ) ^ d * θ * Real.log K₀ * L₂ =
          (512 * (2 : ℝ) ^ d) * (θ * Real.log K₀ * L₂) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith [h2d_ge2]) hK_prod_nn
      exact h1.trans (h2.trans hmr_ge)
    have hch := lemma_chernoff_for_power_bound (δ := δ / 2)
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hr_mem hθ hm1 hm ⟨hP_mon, hP_reg⟩
      hq_le hS₀_meas hS₁_meas hmass hmr_chern
    have hpre_eq : (⋃ j : Fin q,
        ({𝒟 : Sample d n | r ^ d / (2 * θ) ≤
            (∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) ((𝒟 i).1)) / (n : ℝ)}ᶜ ∪
          {𝒟 : Sample d n | r ^ d / (2 * θ) ≤
            (∑ i : Fin m,
              (S₁ j).indicator 1 ((𝒟 (Fin.castLE hm i)).1)) / (m : ℝ)}ᶜ)) =
        sampleCovariates ⁻¹' E_S_bad := by
      ext 𝒟; simp only [Set.mem_preimage, sampleCovariates_def, E_S_bad, Set.mem_iUnion,
        Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [hpre_eq, sampleMeasure_real_preimage_sampleCovariates hprob hES_meas] at hch
    linarith
  have hS₁_hit : ∀ {X : Fin n → (Fin d → ℝ)}, X ∈ E_S_badᶜ →
      ∀ j : Fin q, ∃ i : Fin m, X (Fin.castLE hm i) ∈ S₁ j := fun {X} hX j ↦ by
    have hle : r ^ d / (2 * θ) ≤
        (∑ i : Fin m, (S₁ j).indicator 1 (X (Fin.castLE hm i))) / (m : ℝ) :=
      Set.notMem_compl_iff.mp fun hc ↦ hX (Set.mem_iUnion.mpr ⟨j, Or.inr hc⟩)
    have hpos_sum : 0 < ∑ i : Fin m, (S₁ j).indicator (1 : (Fin d → ℝ) → ℝ)
        (X (Fin.castLE hm i)) :=
      (div_pos_iff_of_pos_right hm_pos).mp (lt_of_lt_of_le (by positivity) hle)
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
    exact ⟨i, by by_contra hni; exact hi_ne (Set.indicator_of_notMem hni _)⟩
  rcases hconn with hd1 | hK_ord
  · refine ⟨Ω_supp ∩ E_S_badᶜ, hΩ_supp_meas.inter hES_meas.compl, ?_, ?_⟩
    · rw [Set.compl_inter, compl_compl]
      exact (measureReal_union_le _ _).trans (by linarith [hδ.1])
    · rintro X ⟨hX_supp, hX_ES⟩
      refine ⟨fun i ↦ hX_supp i (Set.mem_univ i), hS₁_hit hX_ES,
        fun x_pt _ ⟨j, y₁, hy₁_S₁, hy₁_le⟩ ↦ ?_⟩
      let c₀ : Fin d := ⟨0, hd⟩
      have hc_uniq : ∀ c : Fin d, c = c₀ := fun c ↦ Fin.ext (by omega)
      let r_pt : ℝ := x_pt c₀ - (z₀_fn j c₀ - r)
      refine ⟨r_pt, fun i hi ↦ ?_, ?_⟩
      · obtain ⟨hi_le, hi_norm⟩ := mem_lowerBallIndices_iff.mp hi
        have hi_c₀ : |X i c₀ - x_pt c₀| ≤ r_pt := (norm_le_pi_norm (X i - x_pt) c₀).trans hi_norm
        rw [abs_of_nonpos (by linarith [hi_le c₀])] at hi_c₀
        let y_lo : Fin d → ℝ := fun _ ↦ z₀_fn j c₀ - r
        have hy_S₀ : y_lo ∈ S₀ j := by
          rw [hS₀_eq j, ← supClosedBall_def, mem_supClosedBall_iff hr_pos.le]
          intro c; rw [hc_uniq c]; simp [y_lo, abs_of_pos hr_pos]
        exact (mem_superLevelSet_iff.mp (hS₀_sup j hy_S₀)).trans
          (hmono fun c ↦ by rw [hc_uniq c]; dsimp [y_lo]; linarith)
      · have hj : r ^ d / (2 * θ) ≤
            (∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) (X i)) / (n : ℝ) :=
          Set.notMem_compl_iff.mp fun hm_u ↦ hX_ES (Set.mem_iUnion.mpr ⟨j, Or.inl hm_u⟩)
        have hsum_le : ∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) (X i) ≤
            ((lowerBallIndices x_pt r_pt X).card : ℝ) := by
          rw [sum_indicator_one_eq_card_filter]
          refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
          have hiS : X i ∈ S₀ j := (Finset.mem_filter.mp hi).2
          have hle_x : X i ≤ x_pt := (hS₀_le_S₁ j (X i) hiS y₁ hy₁_S₁).trans hy₁_le
          refine mem_lowerBallIndices_iff.mpr ⟨hle_x, ?_⟩
          have hr_pt_nn : 0 ≤ r_pt := by
            have hz_S₀ : z₀_fn j ∈ S₀ j := by
              rw [hS₀_eq j]; exact Metric.mem_closedBall_self hr_pos.le
            have hz_le : z₀_fn j ≤ x_pt := (hS₀_le_S₁ j _ hz_S₀ y₁ hy₁_S₁).trans hy₁_le
            dsimp [r_pt]; linarith [hz_le c₀]
          refine (pi_norm_le_iff_of_nonneg hr_pt_nn).mpr fun c ↦ ?_
          rw [hc_uniq c, Pi.sub_apply, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hle_x c₀])]
          rw [hS₀_eq j, ← supClosedBall_def, mem_supClosedBall_iff hr_pos.le] at hiS
          dsimp [r_pt]; linarith [(abs_le.mp (hiS c₀)).1]
        have hcnt_ge : (n : ℝ) * (r ^ d / (2 * θ)) ≤
            ∑ i : Fin n, (S₀ j).indicator (1 : (Fin d → ℝ) → ℝ) (X i) := by
          have hm_ineq := (le_div_iff₀ hn_pos).mp hj
          linarith
        calc (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ)
            ≤ (n : ℝ) * (r ^ d / (2 * θ)) := by
              rw [show (n : ℝ) * (r ^ d / (2 * θ)) = (n : ℝ) * r ^ d / (2 * θ) by ring]
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              calc 2 * θ = 1 * (2 * θ) := (one_mul _).symm
                _ ≤ (2 : ℝ) ^ d * (2 * θ) :=
                    mul_le_mul_of_nonneg_right (one_le_two.trans h2d_ge2) (by positivity)
                _ = 2 * (2 : ℝ) ^ d * θ := by ring
          _ ≤ ((lowerBallIndices x_pt r_pt X).card : ℝ) := hcnt_ge.trans hsum_le
  · have hr_half : r / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hr_half2 : r / 2 ∈ Set.Ioc (0 : ℝ) 2 := ⟨hr_half.1, by linarith⟩
    obtain ⟨U_net, hU_K, hU_card, hU_cov⟩ :=
      exists_finset_cover_superLevelSet_inter_support hθ hP_reg hr_half2
    let E_U_bad : Set (Fin n → (Fin d → ℝ)) := ⋃ u ∈ U_net,
      {X | (∑ i ∈ (Finset.univ : Finset (Fin n)),
          (Metric.closedBall u (r / 2)).indicator (1 : (Fin d → ℝ) → ℝ) (X i)) <
        (n : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 2}
    have hEU_meas : MeasurableSet E_U_bad := U_net.measurableSet_biUnion fun u _ ↦
      measurableSet_lt (Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp
          (measurable_pi_apply i)) measurable_const
    have hEU_bad : μX.real E_U_bad ≤ δ / 4 := by
      have hU_real : (U_net.card : ℝ) ≤ 4 ^ d * θ * (m : ℝ) := by
        have h1 : (U_net.card : ℝ) ≤ (2 / (r / 2)) ^ d * θ :=
          (Nat.cast_le.mpr hU_card).trans (Nat.floor_le (by positivity))
        have h2 : (2 / (r / 2)) ^ d * θ = 4 ^ d * θ * (r ^ d)⁻¹ := by
          rw [show 2 / (r / 2) = 4 * r⁻¹ by field_simp [hr_pos.ne']; ring,
            mul_pow, inv_pow]; ring
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hrd_inv_le_m (by positivity))
      let Q_U : ℝ := 4 ^ d * θ * (m : ℝ)
      have hQU_pos : 0 < Q_U := by dsimp [Q_U]; positivity
      have hexp_u : ∀ u ∈ U_net,
          μX.real {X | (∑ i ∈ (Finset.univ : Finset (Fin n)),
            (Metric.closedBall u (r / 2)).indicator (1 : (Fin d → ℝ) → ℝ) (X i)) <
              (n : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 2} ≤
          Real.exp (-(m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ)) := fun u hu ↦ by
        have h := pi_marginal_count_lt_half_le_exp hprob (Finset.univ : Finset (Fin n))
          Metric.isClosed_closedBall.measurableSet (hreg_vol u (hU_K hu) (r / 2) hr_half).1
        simp only [Finset.card_univ, Fintype.card_fin] at h
        refine h.trans (Real.exp_le_exp.mpr ?_)
        have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
        have hmul := mul_le_mul_of_nonneg_right hmn_r
          (by positivity : 0 ≤ θ⁻¹ * (r / 2) ^ d)
        calc -(n : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 8
            ≤ -(m : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 8 :=
              div_le_div_of_nonneg_right
                (by rw [neg_mul, neg_mul]; exact neg_le_neg hmul) (by norm_num)
          _ = -(m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ) := by
              rw [div_pow]; field_simp [hθ_pos.ne']
      have hexp_le : Real.exp (-(m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ)) ≤
          δ / (4 * Q_U) := by
        have hc_le : 4 * Q_U / δ ≤ K₀ * ((m : ℝ) / δ) := by
          dsimp [Q_U, K₀]
          rw [show 4 * (4 ^ d * θ * (m : ℝ)) / δ = (4 * 4 ^ d * θ) * ((m : ℝ) / δ) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hm_pos.le hδ.1.le)
          have h49 : (4 : ℝ) ^ d ≤ (9 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left h49 (by norm_num)).trans
              (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) (by positivity)))
            hθ_pos.le
        have hl := hlog_K₀_bound (div_pos (by positivity) hδ.1) hc_le
        have hlog_le : Real.log (4 * Q_U / δ) ≤
            (m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ) := by
          rw [le_div_iff₀ (by positivity)]
          have hB_def : B_circ = 512 * (2 : ℝ) ^ d * θ * Real.log K₀ := rfl
          calc Real.log (4 * Q_U / δ) * (8 * (2 : ℝ) ^ d * θ)
              ≤ (2 * Real.log K₀ * L₂) * (8 * (2 : ℝ) ^ d * θ) :=
                mul_le_mul_of_nonneg_right hl (by positivity)
            _ = 16 * ((2 : ℝ) ^ d * (θ * Real.log K₀ * L₂)) := by ring
            _ ≤ 512 * ((2 : ℝ) ^ d * (θ * Real.log K₀ * L₂)) :=
                mul_le_mul_of_nonneg_right (by norm_num)
                  (mul_nonneg (by positivity) hK_prod_nn)
            _ = B_circ * L₂ := by rw [hB_def]; ring
            _ ≤ (m : ℝ) * r ^ d := hmr_ge
        calc Real.exp (-(m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ))
            ≤ Real.exp (-Real.log (4 * Q_U / δ)) :=
              Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; exact neg_le_neg hlog_le)
          _ = δ / (4 * Q_U) := by
              rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1), inv_div]
      calc μX.real E_U_bad
          ≤ ∑ u ∈ U_net, μX.real {X | (∑ i ∈ (Finset.univ : Finset (Fin n)),
              (Metric.closedBall u (r / 2)).indicator 1 (X i)) <
                (n : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 2} :=
            measureReal_biUnion_finset_le U_net _
        _ ≤ ∑ _u ∈ U_net, Real.exp (-(m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ)) :=
            Finset.sum_le_sum hexp_u
        _ = (U_net.card : ℝ) * Real.exp (-(m : ℝ) * r ^ d / (8 * (2 : ℝ) ^ d * θ)) := by simp
        _ ≤ Q_U * (δ / (4 * Q_U)) := mul_le_mul hU_real hexp_le (Real.exp_nonneg _) (by positivity)
        _ = δ / 4 := by field_simp [hQU_pos.ne']
    refine ⟨(Ω_supp ∩ E_S_badᶜ) ∩ E_U_badᶜ,
      (hΩ_supp_meas.inter hES_meas.compl).inter hEU_meas.compl, ?_, ?_⟩
    · rw [Set.compl_inter, Set.compl_inter, compl_compl, compl_compl]
      have hu1 := measureReal_union_le (μ := μX) (Ω_suppᶜ ∪ E_S_bad) E_U_bad
      have hu2 := measureReal_union_le (μ := μX) Ω_suppᶜ E_S_bad
      linarith [hΩ_supp_bad, hES_bad, hEU_bad]
    · rintro X ⟨⟨hX_supp, hX_ES⟩, hX_EU⟩
      refine ⟨fun i ↦ hX_supp i (Set.mem_univ i), hS₁_hit hX_ES,
        fun x_pt hx_supp ⟨j, y₁, hy₁_S₁, hy₁_le⟩ ↦ ?_⟩
      have hx_ge_z₀ : ∀ c : Fin d, z₀_fn j c + 2 * r ≤ x_pt c := fun c ↦ by
        rw [hS₁_eq j, ← supClosedBall_def, mem_supClosedBall_iff hr_pos.le] at hy₁_S₁
        have h1 := (abs_le.mp (hy₁_S₁ c)).1
        have h2 := hz_gap j c
        have h3 := hy₁_le c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h2
        linarith
      have hz₀_sup : τ + lam * r ^ γ ≤ P.regFun (z₀_fn j) :=
        mem_superLevelSet_iff.mp (hS₀_sup j (by
          rw [hS₀_eq j]; exact Metric.mem_closedBall_self hr_pos.le))
      refine ⟨2 * r, fun i hi ↦ ?_, ?_⟩
      · obtain ⟨_, hi_norm⟩ := mem_lowerBallIndices_iff.mp hi
        refine hz₀_sup.trans (hmono fun c ↦ ?_)
        have hic := abs_le.mp ((norm_le_pi_norm (X i - x_pt) c).trans hi_norm)
        simp only [Pi.sub_apply] at hic
        linarith [hx_ge_z₀ c]
      · have hpos_inc : 0 < lam * r ^ γ := mul_pos hlam (Real.rpow_pos_of_pos hr_pos γ)
        have hx_K : x_pt ∈ superLevelSet τ P.regFun ∩ P.marginal.support :=
          ⟨mem_superLevelSet_iff.mpr ((by linarith : τ ≤ τ + lam * r ^ γ).trans
            (hz₀_sup.trans (hmono fun c ↦ by linarith [hx_ge_z₀ c]))), hx_supp⟩
        let w_pt : Fin d → ℝ := fun c ↦ x_pt c - r
        have hw_K : w_pt ∈ superLevelSet τ P.regFun ∩ P.marginal.support :=
          hK_ord.out (hz₀_K j) hx_K ⟨fun c ↦ by dsimp [w_pt]; linarith [hx_ge_z₀ c],
            fun c ↦ by dsimp [w_pt]; linarith⟩
        obtain ⟨u_pt, hu_U, hwu_ball⟩ := Set.mem_iUnion₂.mp (hU_cov hw_K)
        have hwu_norm : ‖w_pt - u_pt‖ ≤ r / 2 := Metric.mem_closedBall.mp hwu_ball
        have hu_cnt : (n : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 2 ≤
            ∑ i ∈ (Finset.univ : Finset (Fin n)),
              (Metric.closedBall u_pt (r / 2)).indicator (1 : (Fin d → ℝ) → ℝ) (X i) := by
          by_contra hlt; push Not at hlt
          exact hX_EU (Set.mem_biUnion hu_U hlt)
        have hsum_le : ∑ i : Fin n,
            (Metric.closedBall u_pt (r / 2)).indicator (1 : (Fin d → ℝ) → ℝ) (X i) ≤
            ((lowerBallIndices x_pt (2 * r) X).card : ℝ) := by
          rw [sum_indicator_one_eq_card_filter]
          refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
          have hi_u : ‖X i - u_pt‖ ≤ r / 2 := Metric.mem_closedBall.mp (Finset.mem_filter.mp hi).2
          have hi_w : ‖X i - w_pt‖ ≤ r := by
            calc ‖X i - w_pt‖ = ‖(X i - u_pt) - (w_pt - u_pt)‖ := by abel_nf
              _ ≤ ‖X i - u_pt‖ + ‖w_pt - u_pt‖ := norm_sub_le _ _
              _ ≤ r / 2 + r / 2 := add_le_add hi_u hwu_norm
              _ = r := by ring
          refine mem_lowerBallIndices_iff.mpr ⟨fun c ↦ ?_, ?_⟩
          · have hc := abs_le.mp ((norm_le_pi_norm (X i - w_pt) c).trans hi_w)
            simp only [Pi.sub_apply, w_pt] at hc; linarith
          · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c ↦ ?_
            have hc := abs_le.mp ((norm_le_pi_norm (X i - w_pt) c).trans hi_w)
            simp only [Pi.sub_apply, w_pt] at hc
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith, by linarith⟩
        calc (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ)
            = (n : ℝ) * (θ⁻¹ * (r / 2) ^ d) / 2 := by
              rw [div_pow]; field_simp [hθ_pos.ne']
          _ ≤ ((lowerBallIndices x_pt (2 * r) X).card : ℝ) := hu_cnt.trans hsum_le

private lemma pHat_le_div_of_lowerBall_mean {d n m : ℕ} {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hm1 : 1 ≤ m) (hm : m ≤ n) (hn2 : 2 ≤ n)
    (X : Fin n → (Fin d → ℝ)) (y : Fin n → ℝ) (x₀ : Fin d → ℝ) (r₀ : ℝ)
    (hN_pos : 0 < ((lowerBallIndices x₀ r₀ X).card : ℝ))
    (hy_mean : τ + σ * Real.sqrt
        (((2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
            3 * Real.log (Real.log (2 * (n : ℝ)))) /
          ((lowerBallIndices x₀ r₀ X).card : ℝ)) ≤
      (∑ i ∈ lowerBallIndices x₀ r₀ X, y i) / ((lowerBallIndices x₀ r₀ X).card : ℝ)) :
    pHat x₀ σ τ (fun i ↦ (X i, y i)) ≤ α / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let 𝒟_y : Sample d n := fun i ↦ (X i, y i)
  have hcov_y : sampleCovariates 𝒟_y = X := sampleCovariates_mk X y
  let B_s : Finset (Fin n) := lowerBallIndices x₀ r₀ X
  let N_s : ℕ := B_s.card
  have hNs_real_pos : 0 < (N_s : ℝ) := hN_pos
  have hNs1 : 1 ≤ N_s := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hNs_real_pos.ne')
  have hNs_le_n : N_s ≤ n := (Finset.card_le_univ B_s).trans_eq (Fintype.card_fin n)
  let w : ℝ := (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
    3 * Real.log (Real.log (2 * (n : ℝ)))
  have hw_nn : 0 ≤ w := (lil_hoeffding_weight_pos hm1 hm hα).le
  have hwn : Real.sqrt (w / (N_s : ℝ)) * (N_s : ℝ) = Real.sqrt (w * (N_s : ℝ)) := by
    calc Real.sqrt (w / (N_s : ℝ)) * (N_s : ℝ)
        = Real.sqrt (w / (N_s : ℝ)) * Real.sqrt ((N_s : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hNs_real_pos.le]
      _ = Real.sqrt (w / (N_s : ℝ) * (N_s : ℝ) ^ 2) :=
          (Real.sqrt_mul (div_nonneg hw_nn hNs_real_pos.le) _).symm
      _ = Real.sqrt (w * (N_s : ℝ)) := by
          rw [sq, ← mul_assoc, div_mul_cancel₀ _ hNs_real_pos.ne']
  have hms_ge : Real.sqrt (w * (N_s : ℝ)) ≤ martingaleSum x₀ σ τ 𝒟_y N_s := by
    have hm_ineq : (τ + σ * Real.sqrt (w / (N_s : ℝ))) * (N_s : ℝ) ≤ ∑ i ∈ B_s, y i :=
      (le_div_iff₀ hNs_real_pos).mp hy_mean
    have hsum_eq : martingaleSum x₀ σ τ 𝒟_y N_s = (∑ i ∈ B_s, y i - (N_s : ℝ) * τ) / σ := by
      dsimp only [N_s, B_s]; rw [← hcov_y, martingaleSum_lowerBallIndices, hcov_y]
      simp only [𝒟_y, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, le_div_iff₀ hσ]
    calc Real.sqrt (w * (N_s : ℝ)) * σ
        = σ * (Real.sqrt (w / (N_s : ℝ)) * (N_s : ℝ)) := by rw [hwn]; ring
      _ ≤ ∑ i ∈ B_s, y i - (N_s : ℝ) * τ := by linarith
  have hlil_le : issLILBoundary (α / (m : ℝ)) N_s ≤ Real.sqrt (w * (N_s : ℝ)) := by
    rw [issLILBoundary_def, div_div_eq_mul_div]
    have hl2n_gt1 : 1 < Real.log (2 * (n : ℝ)) := by
      have he4 : Real.exp 1 < 2 * (n : ℝ) :=
        Real.exp_one_lt_d9.trans_le
          ((by norm_num : (2.7182818286 : ℝ) ≤ 4).trans
            (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]))
      exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) he4)
    have hll_pos : 0 < Real.log (Real.log (2 * (n : ℝ))) := Real.log_pos hl2n_gt1
    have hll_mono : Real.log (Real.log (2 * (N_s : ℝ))) ≤
        Real.log (Real.log (2 * (n : ℝ))) := by
      have hl2Ns_pos : 0 < Real.log (2 * (N_s : ℝ)) :=
        Real.log_pos (by linarith [show (1 : ℝ) ≤ (N_s : ℝ) by exact_mod_cast hNs1])
      exact Real.log_le_log hl2Ns_pos (Real.log_le_log (by positivity)
        (by linarith [show (N_s : ℝ) ≤ n by exact_mod_cast hNs_le_n]))
    let arg : ℝ := (N_s : ℝ) *
      (Real.log (Real.log (2 * (N_s : ℝ))) + (0.72 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α))
    rcases le_or_gt arg 0 with harg_np | harg_pos
    · rw [Real.sqrt_eq_zero_of_nonpos harg_np, mul_zero]; exact Real.sqrt_nonneg _
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7),
        ← Real.sqrt_mul (by positivity) arg]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (N_s : ℝ) * Real.log (Real.log (2 * (N_s : ℝ))) ≤
          (N_s : ℝ) * Real.log (Real.log (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hll_mono hNs_real_pos.le
      have h2 : 0 ≤ (N_s : ℝ) * Real.log (Real.log (2 * (n : ℝ))) :=
        mul_nonneg hNs_real_pos.le hll_pos.le
      dsimp [arg, w]
      linarith
  have hNs_lc : N_s ≤ lowerCount x₀ (sampleCovariates 𝒟_y) := by
    rw [hcov_y, lowerCount_def]
    exact Finset.card_le_card fun _ hi ↦
      mem_lowerIndices_iff.mpr (mem_lowerBallIndices_iff.mp hi).1
  have hαm_pos : 0 < α / (m : ℝ) := div_pos hα.1 hm_pos
  have hαm_le1 : α / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (hα.2.le.trans (by exact_mod_cast hm1))
  exact (pHat_le_pHatTerm hNs1 hNs_lc).trans
    ((pHatTerm_le_iff_issLILBoundary_le hNs1 hαm_pos hαm_le1).mpr (hlil_le.trans hms_ge))

private lemma powerBound_tail {d n m : ℕ} (hd : 1 ≤ d) {σ γ lam θ α δ : ℝ} (τ : ℝ)
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm1 : 1 ≤ m) (hm : m ≤ n) {P : CovariateResponseLaw d}
    (hP : P ∈ classMon d σ ∩ classReg d τ γ lam θ)
    (hconn : d = 1 ∨ OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)) :
    let C_circ : ℝ := (powerBoundB d θ) ^ (1 / (d : ℝ))
    let C₀ : ℝ := 3 ^ (3 * d + 1) * (1 + Real.sqrt d) ^ (d + 1) * θ ^ 2 * C_circ
    (P.sampleMeasure n).real {𝒟 : Sample d n |
      min 1 (C₀ *
        ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
            logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
          (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ)))) <
        P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)} ≤ δ := by
  classical
  intro C_circ C₀
  have hprob : IsJointProbLaw P := (mem_classMon_iff.mp hP.1).1
  have : IsProbabilityMeasure P.marginal := ((isJointProbLaw_def P).mp hprob).1
  have : IsProbabilityMeasure (P.sampleMeasure n) := hprob.isProbabilityMeasure_sampleMeasure n
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  let C_geom : ℝ := 3 ^ (3 * d + 1) * (1 + Real.sqrt d) ^ (d + 1) * θ ^ 2
  have hC_geom_ge1 : 1 ≤ C_geom :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith [Real.sqrt_nonneg (d : ℝ)])))
      (one_le_pow₀ hθ.le)
  let r : ℝ := C_circ *
    ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
        logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
      (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ)))
  let Z_reg : Sample d n → ℝ := fun 𝒟 ↦
    P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)
  have hCr_eq : C₀ *
      ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
          logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
        (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ))) = C_geom * r := by
    dsimp [C₀, C_geom, r]; ring
  change (P.sampleMeasure n).real {𝒟 : Sample d n |
    min 1 (C₀ *
      ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
          logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
        (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ)))) < Z_reg 𝒟} ≤ δ
  rw [hCr_eq]
  rcases lt_or_ge 1 r with hr_gt1 | hr_le1
  · have hemp : {𝒟 : Sample d n | min 1 (C_geom * r) < Z_reg 𝒟} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun 𝒟 h𝒟 ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at h𝒟
      rw [min_eq_left (one_le_mul_of_one_le_of_one_le hC_geom_ge1 hr_gt1.le)] at h𝒟
      exact h𝒟.not_ge ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [hemp, measureReal_empty]; exact hδ.1.le
  · obtain ⟨hr_pos, hmr_ge, _, hn2, hhoeff_base⟩ :=
      powerBound_radius_arith hd hσ hγ hlam hθ hα hδ hm1 hm rfl hr_le1
    have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr_pos, hr_le1⟩
    obtain ⟨q, S₀, S₁, T, hq_le, hballs, hS₀_le_S₁, hS₀_sup, hmass, _, _, hT_dom, hT_bound⟩ :=
      lemma_geomLemmaForPowerBound hd hlam hθ hP hr_mem
    obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_bad, hΩ₀_spec⟩ :=
      exists_good_covariates_powerBound hd hlam hθ hδ hr_mem hm1 hm hmr_ge hP hconn
        hq_le hballs hS₀_le_S₁ hS₀_sup hmass
    obtain ⟨hZ_meas, _⟩ := measurable_regret_of_isBorelSelectionRule
      (isBorelSelectionRule_issSelectionSet σ τ α hm) hprob
      (measurableSet_superLevelSet_regFun P τ)
    let E_tail : Set (Sample d n) := {𝒟 : Sample d n | min 1 (C_geom * r) < Z_reg 𝒟}
    have hE_tail_meas : MeasurableSet E_tail := measurableSet_lt measurable_const hZ_meas
    refine (sampleMeasure_real_le_of_good_covariates hprob hE_tail_meas hΩ₀_meas
      (c₁ := δ / 2) (c₂ := δ / 2) (by linarith [hδ.1]) hΩ₀_bad ?_).trans_eq (by ring)
    intro X hX
    obtain ⟨hX_supp, hX_S₁, hX_ball⟩ := hΩ₀_spec X hX
    choose i_j hi_j using hX_S₁
    let X_sub : Fin m → (Fin d → ℝ) := fun u ↦ X (Fin.castLE hm u)
    let I₁ : Finset (Fin m) :=
      Finset.univ.filter fun u : Fin m ↦ ∃ j : Fin q, X_sub (i_j j) ≤ X_sub u
    have hI₁_G : IsGUpper (inducedWeightedDAG X_sub) I₁ := by
      rw [isGUpper_iff]; intro u hu v hvu
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hu).2
      rw [inducedWeightedDAG_ancestors] at hvu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        j, hj.trans (le_of_mem_ancestors_inducedDAG hvu)⟩
    have hI₁_F : IsGUpper (inducedWeightedDAG X_sub).unitSubgraph I₁ :=
      hI₁_G.mono_edges (WeightedDigraph.unitSubgraph_edges_subset _)
    let l : ℕ := I₁.card
    have hlm : l ≤ m := (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin m)
    let eI : Fin l ≃ ↑I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
    let x_s : Fin l → (Fin d → ℝ) := fun s ↦ X_sub (eI s).1
    have hx_s_ball : ∀ s : Fin l, ∃ r_pt : ℝ,
        (∀ i ∈ lowerBallIndices (x_s s) r_pt X, τ + lam * r ^ γ ≤ P.regFun (X i)) ∧
        (n : ℝ) * r ^ d / (2 * (2 : ℝ) ^ d * θ) ≤
          ((lowerBallIndices (x_s s) r_pt X).card : ℝ) := fun s ↦ by
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (eI s).2).2
      exact hX_ball (x_s s) (hX_supp _) ⟨j, X_sub (i_j j), hi_j j, hj⟩
    choose r_s hr_s_rad hr_s_cnt using hx_s_ball
    have hcard_hoeff : ∀ s : Fin l,
        2 * σ ^ 2 / (lam ^ 2 * r ^ (2 * γ)) *
          (2 * Real.log (2 * (m : ℝ) / (δ / 2)) +
            (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
            3 * Real.log (Real.log (2 * (n : ℝ)))) ≤
          ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ) :=
      fun s ↦ hhoeff_base.trans (hr_s_cnt s)
    let w : ℝ := (2.0808 : ℝ) * Real.log ((5.2 : ℝ) * (m : ℝ) / α) +
      3 * Real.log (Real.log (2 * (n : ℝ)))
    let E_H_bad : Set (Sample d n) := ⋃ s : Fin l,
      {𝒟 : Sample d n |
        τ + σ * Real.sqrt (w / ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)) ≤
          (∑ i ∈ lowerBallIndices (x_s s) (r_s s) X, (𝒟 i).2) /
            ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)}ᶜ
    have hEH_le : (P.condSampleMeasure X).real E_H_bad ≤ δ / 2 :=
      (lemma_hoeffding_for_power_bound (δ := δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
        hσ hlam hα hr_mem hm1 hm hlm hP X x_s r_s hr_s_rad hcard_hoeff).trans
        (by linarith [hδ.1])
    have : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
      fun i ↦ hprob.isProbabilityMeasure_cond (X i)
    have hEH_meas : MeasurableSet E_H_bad := MeasurableSet.iUnion fun s ↦
      (measurableSet_le measurable_const ((Finset.measurable_fun_sum _ fun i _ ↦
        measurable_snd.comp (measurable_pi_apply i)).div_const _)).compl
    rw [P.condSampleMeasure_real_apply X hE_tail_meas]
    rw [P.condSampleMeasure_real_apply X hEH_meas] at hEH_le
    refine (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _)).trans hEH_le
    by_contra hy_not
    let 𝒟_y : Sample d n := fun i ↦ (X i, y i)
    have hp_le : ∀ u ∈ I₁, pHat (X_sub u) σ τ 𝒟_y ≤ α / (m : ℝ) := by
      intro u hu
      let s : Fin l := eI.symm ⟨u, hu⟩
      have hxs_eq : x_s s = X_sub u := by simp [x_s, s]
      rw [← hxs_eq]
      have hNs_pos : 0 < ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ) :=
        lt_of_lt_of_le (by positivity) (hr_s_cnt s)
      have hy_good : τ + σ * Real.sqrt (w / ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ)) ≤
          (∑ i ∈ lowerBallIndices (x_s s) (r_s s) X, y i) /
            ((lowerBallIndices (x_s s) (r_s s) X).card : ℝ) := by
        by_contra hlt
        exact hy_not (Set.mem_iUnion.mpr ⟨s, Set.mem_compl hlt⟩)
      exact pHat_le_div_of_lowerBall_mean hσ hα hm1 hm hn2 X y (x_s s) (r_s s) hNs_pos hy_good
    have hdag_F : IsDAG (inducedWeightedDAG X_sub).unitSubgraph :=
      ((isPolyforest_def _).mp (isPolyforest_inducedPolyforest X_sub)).1.mono_edges
        ((unitSubgraph_inducedWeightedDAG_edges X_sub).trans
          (inducedPolyforest_edges X_sub).symm).le
    have hI₁_rISS : I₁ ⊆ rISS α (inducedWeightedDAG X_sub)
        (fun u : Fin m ↦ pHat (X_sub u) σ τ 𝒟_y) :=
      subset_rISS_of_isGUpper_le_div hα.1.le hdag_F hI₁_F hp_le
    have hT_sel : T ⊆ issSelectionSet σ τ α hm 𝒟_y := fun x hxT ↦ by
      obtain ⟨j, hj_dom⟩ := hT_dom x hxT
      have hij_I₁ : i_j j ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, le_rfl⟩
      exact mem_issSelectionSet_iff.mpr ⟨i_j j, hI₁_rISS hij_I₁, hj_dom _ (hi_j j)⟩
    have hdiff_sub : superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟_y ⊆
        superLevelSet τ P.regFun \ T :=
      fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, fun hxT ↦ hx2 (hT_sel hxT)⟩
    have hZ_le_Cg : Z_reg 𝒟_y ≤ C_geom * r :=
      (measureReal_mono hdiff_sub (measure_ne_top P.marginal _)).trans hT_bound
    have hZ_le_1 : Z_reg 𝒟_y ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact (le_min hZ_le_1 hZ_le_Cg).not_gt hy

/-- Multivariate high-probability and expected regret upper bounds for `issSelectionSet` over
`classMon d σ ∩ classReg d τ γ lam θ` (Theorem 10) when `d = 1` or
`OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)`: there exists `C ≥ 1` depending only
on `(d, θ)` bounding both the `(1 - δ)`-quantile and the expectation of the regret. -/
theorem thm_powerBound {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 < θ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {σ γ lam α : ℝ} (τ : ℝ) {n m : ℕ},
        0 < σ → 0 < γ → 0 < lam → α ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ m → (hm : m ≤ n) →
        ∀ {P : CovariateResponseLaw d}, P ∈ classMon d σ ∩ classReg d τ γ lam θ →
          (d = 1 ∨ OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)) →
          (∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
            (P.sampleMeasure n).real {𝒟 : Sample d n |
              min 1 (C *
                ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                    logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
                  (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ)))) <
                P.marginal.real
                  (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)} ≤ δ) ∧
          ∫ 𝒟, P.marginal.real
              (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)
              ∂(P.sampleMeasure n) ≤
            min 1 (C *
              ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                  logPlus ((m : ℝ) * logPlus (n : ℝ) / α)) ^ (1 / (2 * γ + (d : ℝ))) +
                (logPlus (m : ℝ) / (m : ℝ)) ^ (1 / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let p₂ : ℝ := 1 / (d : ℝ)
  have hp₂_mem : p₂ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos one_pos hd_pos, (div_le_one hd_pos).mpr (by exact_mod_cast hd)⟩
  let C_circ : ℝ := (powerBoundB d θ) ^ p₂
  let C₀ : ℝ := 3 ^ (3 * d + 1) * (1 + Real.sqrt d) ^ (d + 1) * θ ^ 2 * C_circ
  let C : ℝ := (3 : ℝ) ^ p₂ * C₀
  have hC₀_ge1 : 1 ≤ C₀ := by
    have h9 : (9 : ℝ) ≤ (9 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hd
    have he : Real.exp 1 ≤ 16 * (9 : ℝ) ^ d * θ :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 144)).trans (by nlinarith)
    have hl : 1 ≤ Real.log (16 * (9 : ℝ) ^ d * θ) :=
      (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by simpa using pow_le_pow_right₀ one_le_two hd
    have hB : 1 ≤ powerBoundB d θ := by
      dsimp [powerBoundB]; nlinarith [mul_le_mul h2 hθ.le zero_le_one (by positivity)]
    have hCc : 1 ≤ C_circ := Real.one_le_rpow hB hp₂_mem.1.le
    have h3 : (1 : ℝ) ≤ 3 ^ (3 * d + 1) := one_le_pow₀ (by norm_num)
    have hsq : (1 : ℝ) ≤ (1 + Real.sqrt d) ^ (d + 1) :=
      one_le_pow₀ (by linarith [Real.sqrt_nonneg (d : ℝ)])
    have hθ2 : (1 : ℝ) ≤ θ ^ 2 := one_le_pow₀ hθ.le
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hsq) hθ2) hCc
  have h3p : 1 ≤ (3 : ℝ) ^ p₂ := Real.one_le_rpow (by norm_num) hp₂_mem.1.le
  refine ⟨C, one_le_mul_of_one_le_of_one_le h3p hC₀_ge1,
    fun {σ γ lam α} τ {n m} hσ hγ hlam hα hm1 hm {P} hP hconn ↦ ?_⟩
  have hprob : IsJointProbLaw P := (mem_classMon_iff.mp hP.1).1
  let _ := (isJointProbLaw_def P).mp hprob |>.1
  let _ := hprob.isProbabilityMeasure_sampleMeasure n
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hm)
  let p₁ : ℝ := 1 / (2 * γ + (d : ℝ))
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hp₁_mem : p₁ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos one_pos (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hp₁_le_p₂ : p₁ ≤ p₂ := one_div_le_one_div_of_le hd_pos (by linarith)
  let Z_reg : Sample d n → ℝ := fun 𝒟 ↦
    P.marginal.real (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)
  obtain ⟨hZ_meas, hZ_int⟩ := measurable_regret_of_isBorelSelectionRule
    (isBorelSelectionRule_issSelectionSet σ τ α hm) hprob
    (measurableSet_superLevelSet_regFun P τ)
  refine ⟨fun {δ} hδ ↦ ?_, ?_⟩
  · have hsub : {𝒟 : Sample d n |
        min 1 (C *
          ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
              logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ p₁ +
            (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ p₂)) < Z_reg 𝒟} ⊆
        {𝒟 : Sample d n |
          min 1 (C₀ *
            ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ p₁ +
              (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ p₂)) < Z_reg 𝒟} := fun 𝒟 h𝒟 ↦ by
      dsimp only [Set.mem_ofPred_eq] at h𝒟 ⊢
      have hterm_nn : 0 ≤ (σ ^ 2 / ((n : ℝ) * lam ^ 2) *
            logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ p₁ +
          (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ p₂ :=
        add_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (logPlus_pos _).le) _)
          (Real.rpow_nonneg (div_nonneg (logPlus_pos _).le hm_pos.le) _)
      have hC_ge_C₀ : C₀ ≤ C := le_mul_of_one_le_left (zero_le_one.trans hC₀_ge1) h3p
      exact lt_of_le_of_lt (min_le_min_left 1 (mul_le_mul_of_nonneg_right hC_ge_C₀ hterm_nn)) h𝒟
    exact (measureReal_mono hsub (measure_ne_top (P.sampleMeasure n) _)).trans
      (powerBound_tail hd τ hσ hγ hlam hθ hα hδ hm1 hm hP hconn)
  · have hm1_r : (1 : ℝ) ≤ (m : ℝ) * logPlus (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm1) (one_le_logPlus _)
    have hC₁ : C₀ * 3 ^ p₁ ≤ C := by
      dsimp [C]; rw [mul_comm _ C₀]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₁_le_p₂) (zero_le_one.trans hC₀_ge1)
    have hC₂ : C₀ * 2 ^ p₂ ≤ C := by
      dsimp [C]; rw [mul_comm _ C₀]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow zero_le_two (by norm_num) hp₂_mem.1.le) (zero_le_one.trans hC₀_ge1)
    have hexp := integral_le_min_one_of_tail_rpow hZ_meas hZ_int
      (fun _ ↦ ⟨measureReal_nonneg,
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
      (C₀ := C₀) (C := C) (A₁ := σ ^ 2 / ((n : ℝ) * lam ^ 2)) (A₂ := (1 / (m : ℝ)) ^ p₂)
      (M₁ := (m : ℝ) * logPlus (n : ℝ)) (M₂ := (m : ℝ)) (p₁ := p₁) (p₂ := p₂)
      (zero_le_one.trans hC₀_ge1) (by positivity) (by positivity) hm1_r hα hp₁_mem hp₂_mem
      hC₁ hC₂ fun δ hδ ↦ by
        convert powerBound_tail hd τ hσ hγ hlam hθ hα hδ hm1 hm hP hconn using 3
        ext 𝒟
        rw [← Real.mul_rpow (by positivity) (logPlus_pos _).le, one_div_mul_eq_div]
    simpa only [← Real.mul_rpow (by positivity : 0 ≤ 1 / (m : ℝ)) (logPlus_pos (m : ℝ)).le,
      one_div_mul_eq_div] using hexp

/-- Specialization of `thm_powerBound` when `P.marginal.support` is order-connected (e.g. a box or
full `ℝ^d`). -/
theorem thm_powerBound_of_ordConnected_support {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 < θ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {σ γ lam α : ℝ} (τ : ℝ) {n m : ℕ},
        0 < σ → 0 < γ → 0 < lam → α ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ m → (hm : m ≤ n) →
        ∀ {P : CovariateResponseLaw d}, P ∈ classMon d σ ∩ classReg d τ γ lam θ →
          OrdConnected P.marginal.support →
          (∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
            (P.sampleMeasure n).real {𝒟 : Sample d n |
              min 1 (C *
                ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                    logPlus ((m : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + (d : ℝ))) +
                  (logPlus ((m : ℝ) / δ) / (m : ℝ)) ^ (1 / (d : ℝ)))) <
                P.marginal.real
                  (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)} ≤ δ) ∧
          ∫ 𝒟, P.marginal.real
              (superLevelSet τ P.regFun \ issSelectionSet σ τ α hm 𝒟)
              ∂(P.sampleMeasure n) ≤
            min 1 (C *
              ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                  logPlus ((m : ℝ) * logPlus (n : ℝ) / α)) ^ (1 / (2 * γ + (d : ℝ))) +
                (logPlus (m : ℝ) / (m : ℝ)) ^ (1 / (d : ℝ)))) := by
  obtain ⟨C, hC1, hC⟩ := thm_powerBound hd hθ
  exact ⟨C, hC1, fun {σ γ lam α} τ {n m} hσ hγ hlam hα hm1 hm {P} hP hsupp ↦
    hC τ hσ hγ hlam hα hm1 hm hP
      (Or.inr (ordConnected_superLevelSet_inter_support τ (mem_classMon_iff.mp hP.1).2.1 hsupp))⟩

/-- Optimal subsample-size expected regret bound (Corollary 11) with
`m₀ = min n ⌈n lam ^ 2 / σ ^ 2⌉₊` when `d = 1` or
`OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)`. -/
theorem cor_powerBound {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 < θ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {σ γ lam α : ℝ} (τ : ℝ) {n : ℕ},
        0 < σ → 0 < γ → 0 < lam → α ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ n →
        ∀ {P : CovariateResponseLaw d}, P ∈ classMon d σ ∩ classReg d τ γ lam θ →
          (d = 1 ∨ OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)) →
          ∫ 𝒟, P.marginal.real
              (superLevelSet τ P.regFun \
                issSelectionSet σ τ α (Nat.min_le_left n ⌈(n : ℝ) * lam ^ 2 / σ ^ 2⌉₊) 𝒟)
              ∂(P.sampleMeasure n) ≤
            min 1 (4 * C *
              ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                  logPlus ((n : ℝ) * lam ^ 2 * logPlus (n : ℝ) / (σ ^ 2 * α))) ^
                (1 / (2 * γ + (d : ℝ))) +
                (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (d : ℝ)))) := by
  obtain ⟨C, hC1, hC⟩ := thm_powerBound hd hθ
  refine ⟨C, hC1, fun {σ γ lam α} τ {n} hσ hγ hlam hα hn {P} hP hconn ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let R : ℝ := (n : ℝ) * lam ^ 2 / σ ^ 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let m₀ : ℕ := min n ⌈R⌉₊
  have hm₀1 : 1 ≤ m₀ := le_min hn (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hR_pos).ne')
  have hm₀_le : m₀ ≤ n := Nat.min_le_left n ⌈R⌉₊
  have hexp_m₀ := (hC τ hσ hγ hlam hα hm₀1 hm₀_le hP hconn).2
  refine hexp_m₀.trans ?_
  let p₁ : ℝ := 1 / (2 * γ + (d : ℝ))
  let p₂ : ℝ := 1 / (d : ℝ)
  have hp₁_pos : 0 < p₁ := div_pos one_pos (by linarith)
  have hp₁_le1 : p₁ ≤ 1 := (div_le_one (by linarith)).mpr
    (by linarith [Nat.one_le_cast (α := ℝ).mpr hd])
  have hp₂_pos : 0 < p₂ := div_pos one_pos hd_pos
  have hp₂_le1 : p₂ ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
  have hp₁_le_p₂ : p₁ ≤ p₂ := one_div_le_one_div_of_le hd_pos (by linarith)
  let A : ℝ := σ ^ 2 / ((n : ℝ) * lam ^ 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hAR : A * R = 1 := by dsimp [A, R]; field_simp [hn_pos.ne', hlam.ne', hσ.ne']
  let X_arg : ℝ := (n : ℝ) * lam ^ 2 * logPlus (n : ℝ) / (σ ^ 2 * α)
  have hX_eq : X_arg = R * logPlus (n : ℝ) / α := by dsimp [X_arg, R]; ring
  let L : ℝ := logPlus X_arg
  have hL_ge1 : 1 ≤ L := one_le_logPlus _
  have hAL_nn : 0 ≤ A * L := mul_nonneg hA_pos.le (logPlus_pos _).le
  let U₁ : ℝ := (A * L) ^ p₁
  let U₂ : ℝ := (logPlus (n : ℝ) / (n : ℝ)) ^ p₂
  have hU₁_nn : 0 ≤ U₁ := Real.rpow_nonneg hAL_nn _
  have hU₂_nn : 0 ≤ U₂ := Real.rpow_nonneg (div_nonneg (logPlus_pos _).le hn_pos.le) _
  rcases lt_or_ge 1 (A * L) with hAL_gt1 | hAL_le1
  · have hU₁_ge1 : 1 ≤ U₁ := Real.one_le_rpow hAL_gt1.le hp₁_pos.le
    rw [min_eq_left (by nlinarith : 1 ≤ 4 * C * (U₁ + U₂))]
    exact min_le_left _ _
  · refine min_le_min_left 1 ?_
    rcases le_or_gt (n : ℝ) R with hnR | hRn
    · have hm₀_eq : m₀ = n :=
        min_eq_left (Nat.cast_le (α := ℝ).mp (hnR.trans (Nat.le_ceil R)))
      rw [hm₀_eq]
      have harg_le : (n : ℝ) * logPlus (n : ℝ) / α ≤ X_arg := by
        rw [hX_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnR (logPlus_pos _).le) hα.1.le
      have hT₁_le : (A * logPlus ((n : ℝ) * logPlus (n : ℝ) / α)) ^ p₁ ≤ U₁ :=
        Real.rpow_le_rpow (mul_nonneg hA_pos.le (logPlus_pos _).le)
          (mul_le_mul_of_nonneg_left (monotone_logPlus harg_le) hA_pos.le) hp₁_pos.le
      nlinarith
    · have hm₀_eq : m₀ = ⌈R⌉₊ := min_eq_right (Nat.ceil_le.mpr hRn.le)
      have hR_ge1 : 1 ≤ R := by
        have hm := mul_le_mul_of_nonneg_left hAL_le1 hR_pos.le
        rw [← mul_assoc, mul_comm R A, hAR, one_mul, mul_one] at hm
        linarith
      have hm₀_ge_R : R ≤ (m₀ : ℝ) := by rw [hm₀_eq]; exact Nat.le_ceil R
      have hm₀_le_2R : (m₀ : ℝ) ≤ 2 * R := by
        rw [hm₀_eq]
        linarith [(Nat.ceil_lt_add_one hR_pos.le).le]
      have hlogPlus_2 : ∀ {x : ℝ}, 0 < x → logPlus (2 * x) ≤ 2 * logPlus x := fun {x} hx ↦ by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
        calc logPlus (2 * x) ≤ logPlus 2 + logPlus x := logPlus_mul_le_add two_pos hx
          _ = 1 + logPlus x := by rw [logPlus_of_le_exp_one h2e]
          _ ≤ 2 * logPlus x := by linarith [one_le_logPlus x]
      have hX_pos : 0 < X_arg := hX_eq.symm ▸ div_pos (mul_pos hR_pos (logPlus_pos _)) hα.1
      have hT₁_le : (A * logPlus ((m₀ : ℝ) * logPlus (n : ℝ) / α)) ^ p₁ ≤ 2 * U₁ := by
        have harg : (m₀ : ℝ) * logPlus (n : ℝ) / α ≤ 2 * X_arg := by
          rw [hX_eq, show 2 * (R * logPlus (n : ℝ) / α) = (2 * R) * logPlus (n : ℝ) / α by ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hm₀_le_2R (logPlus_pos _).le) hα.1.le
        have hl : logPlus ((m₀ : ℝ) * logPlus (n : ℝ) / α) ≤ 2 * L :=
          (monotone_logPlus harg).trans (hlogPlus_2 hX_pos)
        calc (A * logPlus ((m₀ : ℝ) * logPlus (n : ℝ) / α)) ^ p₁
            ≤ (2 * (A * L)) ^ p₁ :=
              Real.rpow_le_rpow (mul_nonneg hA_pos.le (logPlus_pos _).le)
                ((mul_le_mul_of_nonneg_left hl hA_pos.le).trans_eq (by ring)) hp₁_pos.le
          _ = 2 ^ p₁ * U₁ := Real.mul_rpow zero_le_two hAL_nn
          _ ≤ 2 * U₁ := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two hp₁_le1).trans_eq (Real.rpow_one 2))
              hU₁_nn
      have hT₂_le : (logPlus (m₀ : ℝ) / (m₀ : ℝ)) ^ p₂ ≤ 2 * U₁ := by
        have hm₀_le_2X : (m₀ : ℝ) ≤ 2 * X_arg := by
          rw [hX_eq]
          have hRX : R ≤ R * logPlus (n : ℝ) / α :=
            (le_mul_of_one_le_right hR_pos.le (one_le_logPlus _)).trans
              ((div_one _).symm.le.trans
                (div_le_div_of_nonneg_left (mul_nonneg hR_pos.le (logPlus_pos _).le) hα.1 hα.2.le))
          linarith
        have hl : logPlus (m₀ : ℝ) ≤ 2 * L := (monotone_logPlus hm₀_le_2X).trans (hlogPlus_2 hX_pos)
        have hdiv : logPlus (m₀ : ℝ) / (m₀ : ℝ) ≤ 2 * (A * L) := by
          calc logPlus (m₀ : ℝ) / (m₀ : ℝ)
              ≤ (2 * L) / R := (div_le_div_of_nonneg_left (logPlus_pos _).le hR_pos hm₀_ge_R).trans
                (div_le_div_of_nonneg_right hl hR_pos.le)
            _ = 2 * (A * L) := by
                have hA_inv : R⁻¹ = A := inv_eq_of_mul_eq_one_right (mul_comm A R ▸ hAR)
                rw [div_eq_mul_inv, hA_inv]; ring
        have hp_flip : (A * L) ^ p₂ ≤ U₁ :=
          Real.rpow_le_rpow_of_exponent_ge (mul_pos hA_pos (logPlus_pos _)) hAL_le1 hp₁_le_p₂
        have hm₀_nn : (0 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀1.trans' (Nat.zero_le 1)
        calc (logPlus (m₀ : ℝ) / (m₀ : ℝ)) ^ p₂
            ≤ (2 * (A * L)) ^ p₂ :=
              Real.rpow_le_rpow (div_nonneg (logPlus_pos _).le hm₀_nn) hdiv hp₂_pos.le
          _ = 2 ^ p₂ * (A * L) ^ p₂ := Real.mul_rpow zero_le_two hAL_nn
          _ ≤ 2 * U₁ := mul_le_mul
              ((Real.rpow_le_rpow_of_exponent_le one_le_two hp₂_le1).trans_eq (Real.rpow_one 2))
              hp_flip (Real.rpow_nonneg hAL_nn _) zero_le_two
      nlinarith

/-- Specialization of `cor_powerBound` when `P.marginal.support` is order-connected. -/
theorem cor_powerBound_of_ordConnected_support {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 1 < θ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {σ γ lam α : ℝ} (τ : ℝ) {n : ℕ},
        0 < σ → 0 < γ → 0 < lam → α ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ n →
        ∀ {P : CovariateResponseLaw d}, P ∈ classMon d σ ∩ classReg d τ γ lam θ →
          OrdConnected P.marginal.support →
          ∫ 𝒟, P.marginal.real
              (superLevelSet τ P.regFun \
                issSelectionSet σ τ α (Nat.min_le_left n ⌈(n : ℝ) * lam ^ 2 / σ ^ 2⌉₊) 𝒟)
              ∂(P.sampleMeasure n) ≤
            min 1 (4 * C *
              ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                  logPlus ((n : ℝ) * lam ^ 2 * logPlus (n : ℝ) / (σ ^ 2 * α))) ^
                (1 / (2 * γ + (d : ℝ))) +
                (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (d : ℝ)))) := by
  obtain ⟨C, hC1, hC⟩ := cor_powerBound hd hθ
  exact ⟨C, hC1, fun {σ γ lam α} τ {n} hσ hγ hlam hα hn {P} hP hsupp ↦
    hC τ hσ hγ hlam hα hn hP
      (Or.inr (ordConnected_superLevelSet_inter_support τ (mem_classMon_iff.mp hP.1).2.1 hsupp))⟩
end

end Papers.arxiv_2305_04852
