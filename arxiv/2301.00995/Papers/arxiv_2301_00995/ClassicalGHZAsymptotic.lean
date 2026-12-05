module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.ClassicalGHZ
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 (Asymptotic): Theorem 6.1 and Fan-in-2 Circuit Depth Corollary

This module proves the asymptotic form of Theorem 6.1 (`thm_classical_LB_with_GHZ`) and its
fan-in-2 classical circuit corollary (`cor_classical_circuit_LB_with_GHZ`) from the explicit bound
`thm_classical_LB_with_GHZ_explicit` in `ClassicalGHZ.lean`.
-/

namespace Papers.arxiv_2301_00995

private theorem ghz_err1_le {n p d : ℕ} {α c₁ ε : ℝ}
    (hα0 : 0 < α) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hnpos : (0 : ℝ) < n) (hlog_pos : 0 < Real.log (n : ℝ)) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hp : Nat.Prime p) (hpc1 : c₁ * (n : ℝ) ^ α ≤ (p : ℝ))
    (hd : (d : ℝ) ≤ ε * Real.log (n : ℝ)) :
    (1 + 8 * (d : ℝ)) / (p : ℝ) ≤
      ((1 + 8 * ε) / (c₁ * (α / 2) ^ 2)) / Real.log (n : ℝ) := by
  have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) ^ α / (α / 2) ^ 2 := by
    have h1 := real_log_le_rpow_div hnpos (by positivity : 0 < α / 2)
    have h2 : Real.log (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (α / 2) / (α / 2)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le h1 2
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (α / 2)) 2, ← Real.rpow_mul hnpos.le] at h2
    have hexp : α / 2 * ((2 : ℕ) : ℝ) = α := by push_cast; ring
    rwa [hexp] at h2
  have hnum : 1 + 8 * (d : ℝ) ≤ (1 + 8 * ε) * Real.log (n : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [div_le_div_iff₀ hp_pos hlog_pos]
  have hmul : (1 + 8 * (d : ℝ)) * Real.log (n : ℝ) ≤ (1 + 8 * ε) * Real.log (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hnum hlog_pos.le
    linarith
  have hmul2 : (1 + 8 * ε) * Real.log (n : ℝ) ^ 2 ≤
      (1 + 8 * ε) * ((n : ℝ) ^ α / (α / 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  have hrhs : (1 + 8 * ε) * ((n : ℝ) ^ α / (α / 2) ^ 2) =
      ((1 + 8 * ε) / (c₁ * (α / 2) ^ 2)) * (c₁ * (n : ℝ) ^ α) := by
    field_simp [ne_of_gt hc₁, ne_of_gt hα0]
  have hmul3 : ((1 + 8 * ε) / (c₁ * (α / 2) ^ 2)) * (c₁ * (n : ℝ) ^ α) ≤
      ((1 + 8 * ε) / (c₁ * (α / 2) ^ 2)) * (p : ℝ) :=
    mul_le_mul_of_nonneg_left hpc1 (by positivity)
  linarith only [hmul, hmul2, hrhs, hmul3]

private theorem ghz_err2_le {n p N_0 N_F k : ℕ} {α c₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 3) (hc₂_pos : 0 < c₂)
    (hnpos : (0 : ℝ) < n) (hn1 : (1 : ℝ) ≤ n) (hlog_pos : 0 < Real.log (n : ℝ))
    (hp : Nat.Prime p) (hpc2 : (p : ℝ) ≤ c₂ * (n : ℝ) ^ α)
    (hk_ge : (2 : ℝ) ≤ (k : ℝ) * α)
    (hn3a : 16 ≤ (n : ℝ) ^ (3 * α))
    (hN_diff : (n : ℝ) ^ (3 * α) - 1 ≤ ((N_0 - N_F : ℕ) : ℝ))
    (hN_gap : N_F + 2 ≤ N_0) :
    Real.sqrt p * Real.exp (-(((N_0 - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      (Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k) / Real.log (n : ℝ) := by
  have hsub_ge : (n : ℝ) ^ (3 * α) / 8 ≤ (((N_0 - N_F) / 2 - 1 : ℕ) : ℝ) := by
    have hdiv_ge : (((N_0 - N_F) : ℕ) : ℝ) - 1 ≤ 2 * (((N_0 - N_F) / 2 : ℕ) : ℝ) := by
      have h := Nat.div_add_mod (N_0 - N_F) 2
      have hmod : (N_0 - N_F) % 2 ≤ 1 := by omega
      have hR : (2 : ℝ) * (((N_0 - N_F) / 2 : ℕ) : ℝ) + (((N_0 - N_F) % 2 : ℕ) : ℝ) =
          ((N_0 - N_F : ℕ) : ℝ) := by exact_mod_cast h
      have hmodR : (((N_0 - N_F) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
      linarith only [hR, hmodR]
    have h1le : 1 ≤ (N_0 - N_F) / 2 := by omega
    rw [Nat.cast_sub h1le, Nat.cast_one]
    linarith only [hn3a, hN_diff, hdiv_ge]
  set y : ℝ := (n : ℝ) ^ α / (8 * c₂ ^ 2)
  have hy_pos : 0 < y := by positivity
  have hexp_arg : y ≤ (((N_0 - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
    have hp2 : (p : ℝ) ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ (2 * α) := by
      have h1 : (p : ℝ) ^ 2 ≤ (c₂ * (n : ℝ) ^ α) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hpc2 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hnpos.le] at h1
      have hexp : α * ((2 : ℕ) : ℝ) = 2 * α := by push_cast; ring
      rwa [hexp] at h1
    have hsplit : (n : ℝ) ^ (3 * α) = (n : ℝ) ^ α * (n : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := hp.pos; positivity
    rw [le_div_iff₀ hp2_pos]
    calc y * (p : ℝ) ^ 2
        ≤ y * (c₂ ^ 2 * (n : ℝ) ^ (2 * α)) := mul_le_mul_of_nonneg_left hp2 hy_pos.le
      _ = (n : ℝ) ^ (3 * α) / 8 := by
          simp only [y, hsplit]; field_simp [ne_of_gt hc₂_pos]
      _ ≤ _ := hsub_ge
  have hexp_bd : Real.exp (-(((N_0 - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k / (n : ℝ) ^ 2 := by
    have h1 : Real.exp (-(((N_0 - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤ Real.exp (-y) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]; linarith only [hexp_arg]
    refine h1.trans ((real_exp_neg_le_factorial_div_pow hy_pos k).trans ?_)
    have hyk : y ^ k = (n : ℝ) ^ ((k : ℝ) * α) / (8 * c₂ ^ 2) ^ k := by
      simp only [y, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul hnpos.le]
      ring_nf
    rw [hyk, div_div_eq_mul_div]
    have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((k : ℝ) * α) := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast hk_ge)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn2_le
  have hsqrt_le : Real.sqrt p ≤ Real.sqrt c₂ * (n : ℝ) := by
    have hp_le_n2 : (p : ℝ) ≤ c₂ * (n : ℝ) ^ 2 := by
      have hna : (n : ℝ) ^ α ≤ (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (n : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith only [hα1])
      exact hpc2.trans (mul_le_mul_of_nonneg_left hna hc₂_pos.le)
    calc Real.sqrt p ≤ Real.sqrt (c₂ * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hp_le_n2
      _ = Real.sqrt c₂ * Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_mul hc₂_pos.le _
      _ = Real.sqrt c₂ * (n : ℝ) := by rw [Real.sqrt_sq hnpos.le]
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  calc Real.sqrt p * Real.exp (-(((N_0 - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2)
      ≤ (Real.sqrt c₂ * (n : ℝ)) * ((Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k / (n : ℝ) ^ 2) :=
        mul_le_mul hsqrt_le hexp_bd (Real.exp_pos _).le (by positivity)
    _ = (Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k) / (n : ℝ) := by
        field_simp [ne_of_gt hnpos]
    _ ≤ (Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le_n

private theorem ghz_err3_le {n ℓ N_F : ℕ} {δ α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 3) (hnpos : (0 : ℝ) < n) (hn1 : (1 : ℝ) ≤ n)
    (hlog_pos : 0 < Real.log (n : ℝ)) (hn3a : 16 ≤ (n : ℝ) ^ (3 * α))
    (hδ_le : 1 ≤ (n : ℝ) ^ (3 * α - δ))
    (hℓ : (ℓ : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ δ)
    (hNF_ge : 2 * (n : ℝ) ^ (3 * α) - 1 ≤ (N_F : ℝ))
    (hNF_ev : 2 / (Real.log 2 * (3 * α / 2)) ≤ (n : ℝ) ^ (3 * α / 2)) :
    (2 : ℝ) ^ (ℓ - N_F) / (2 : ℝ) ^ n ≤ 1 / Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnd_le : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (3 * α) := by
    have hsplit : (n : ℝ) ^ (3 * α) = (n : ℝ) ^ δ * (n : ℝ) ^ (3 * α - δ) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    rw [hsplit]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hnpos.le _) hδ_le
  have hsub_R : ((ℓ - N_F : ℕ) : ℝ) - (n : ℝ) ≤ -((n : ℝ) ^ (3 * α) / 2) := by
    by_cases hle : N_F ≤ ℓ
    · rw [Nat.cast_sub hle]
      linarith only [hℓ, hnd_le, hNF_ge, hn3a]
    · have hzero : ℓ - N_F = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
      rw [hzero, Nat.cast_zero]
      have h3a_le_n : (n : ℝ) ^ (3 * α) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hα1])
      linarith only [h3a_le_n]
  have hpow_eq : (2 : ℝ) ^ (ℓ - N_F) / (2 : ℝ) ^ n =
      Real.exp ((((ℓ - N_F : ℕ) : ℝ) - (n : ℝ)) * Real.log 2) := by
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hpow_eq]
  have hexp1 : Real.exp ((((ℓ - N_F : ℕ) : ℝ) - (n : ℝ)) * Real.log 2) ≤
      Real.exp (-((n : ℝ) ^ (3 * α) / 2 * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hsub_R hlog2.le
    linarith only [this]
  refine hexp1.trans ((real_exp_neg_le_inv (by positivity)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) hlog_pos, one_mul, one_mul]
  have hlog_bd := real_log_le_rpow_div hnpos (by positivity : 0 < 3 * α / 2)
  have hsplit : (n : ℝ) ^ (3 * α) = (n : ℝ) ^ (3 * α / 2) * (n : ℝ) ^ (3 * α / 2) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have hpos : 0 < (n : ℝ) ^ (3 * α / 2) := Real.rpow_pos_of_pos hnpos _
  have hmul : 2 / (3 * α / 2) ≤ (n : ℝ) ^ (3 * α / 2) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hNF_ev hlog2.le
    rwa [show 2 / (Real.log 2 * (3 * α / 2)) * Real.log 2 = 2 / (3 * α / 2) by
      field_simp [ne_of_gt hlog2, ne_of_gt hα0]] at this
  rw [hsplit]
  have hstep := mul_le_mul_of_nonneg_left hmul hpos.le
  calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (3 * α / 2) / (3 * α / 2) := hlog_bd
    _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (3 * α / 2) * (2 / (3 * α / 2))) := by ring
    _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (3 * α / 2) * ((n : ℝ) ^ (3 * α / 2) * Real.log 2)) := by
        linarith only [hstep]
    _ = (n : ℝ) ^ (3 * α / 2) * (n : ℝ) ^ (3 * α / 2) / 2 * Real.log 2 := by ring

private theorem ghz_err4_le {n d sMin : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 3) (hnpos : (0 : ℝ) < n) (hn1 : (1 : ℝ) ≤ n)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hsMin_ge : 2 * (n : ℝ) ^ (1 - (1 - 3 * α) / 2) ≤ (sMin : ℝ))
    (h2pow_ge : (n : ℝ) ^ (-((1 - 3 * α) / 8)) ≤ (2 : ℝ)⁻¹ ^ (4 * d))
    (hT0_ev : 4 / (3 * α / 2) ≤ (n : ℝ) ^ (3 * α / 2)) :
    Real.exp (-(sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) ≤ 1 / Real.log (n : ℝ) := by
  set gap : ℝ := 1 - 3 * α
  have harg : (1 / 4 : ℝ) * (n : ℝ) ^ (3 * α) ≤ (sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8 := by
    have h1 : 2 * (n : ℝ) ^ (1 - 5 * gap / 8) ≤ (sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) := by
      have hsplit : (n : ℝ) ^ (1 - 5 * gap / 8) =
          (n : ℝ) ^ (1 - gap / 2) * (n : ℝ) ^ (-(gap / 8)) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul hsMin_ge h2pow_ge (Real.rpow_nonneg hnpos.le _) (by positivity)
    have h2 : (n : ℝ) ^ (3 * α) ≤ (n : ℝ) ^ (1 - 5 * gap / 8) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by simp only [gap]; linarith only [hα1])
    linarith only [h1, h2]
  have hexp1 : Real.exp (-(sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) ≤
      Real.exp (-((1 / 4 : ℝ) * (n : ℝ) ^ (3 * α))) := by
    apply Real.exp_le_exp.mpr
    linarith only [harg]
  refine hexp1.trans ((real_exp_neg_le_inv (by positivity)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) hlog_pos, one_mul, one_mul]
  have hlog_bd := real_log_le_rpow_div hnpos (by positivity : 0 < 3 * α / 2)
  have hsplit : (n : ℝ) ^ (3 * α) = (n : ℝ) ^ (3 * α / 2) * (n : ℝ) ^ (3 * α / 2) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have hpos : 0 < (n : ℝ) ^ (3 * α / 2) := Real.rpow_pos_of_pos hnpos _
  rw [hsplit]
  have hstep := mul_le_mul_of_nonneg_left hT0_ev hpos.le
  calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (3 * α / 2) / (3 * α / 2) := hlog_bd
    _ = (1 / 4 : ℝ) * ((n : ℝ) ^ (3 * α / 2) * (4 / (3 * α / 2))) := by ring
    _ ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ (3 * α / 2) * (n : ℝ) ^ (3 * α / 2)) := by
        linarith only [hstep]

public section

open Cslib.Probability.PMF

/-- Theorem 6.1 (`thm:classical_LB_with_GHZ`): For all `δ < 1` and `α ∈ (max(0, δ/3), 1/3)` and
constants `0 < c₁ ≤ c₂`, there exist `ε > 0`, `C > 0`, and `N₀ : ℕ` such that for all `n ≥ N₀`,
every prime `p` with `c₁ * n ^ α ≤ p ≤ c₂ * n ^ α`, every `ℓ ≤ n + n ^ δ`, and every `d`-local
function `f : {0, 1}^ℓ → {0, 1}^{n + 1}` with `d ≤ ε * log n`,
`TVD(f(U), (X, majmod_p(X) ⊕ parity(X))) ≥ 1/2 - C / log n`. -/
theorem thm_classical_LB_with_GHZ {δ α c₁ c₂ : ℝ}
    (_hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (n : ℝ) ^ α ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (n : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ δ →
      ∀ d : ℕ, (d : ℝ) ≤ ε * Real.log (n : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (n + 1) → Bool, IsLocalFunction d f →
        (1 / 2 : ℝ) - C / Real.log (n : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist (majmodParity p)) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set gap : ℝ := 1 - 3 * α
  have hgap : 0 < gap := by linarith only [hα1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε : ℝ := gap / (32 * Real.log 2)
  have hε : 0 < ε := by positivity
  have h4ε : 4 * ε * Real.log 2 = gap / 8 := by
    simp only [ε]; field_simp; ring
  have hδβ : 0 < 3 * α - δ := by linarith only [hδα]
  let k : ℕ := Nat.ceil (2 / α)
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) * α := by
    have h := Nat.le_ceil (2 / α)
    have hmul := mul_le_mul_of_nonneg_right h hα0.le
    rwa [div_mul_cancel₀ 2 (ne_of_gt hα0)] at hmul
  set Kexp : ℝ := Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k
  set C : ℝ := 2 + (1 + 8 * ε) / (c₁ * (α / 2) ^ 2) + Kexp
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (4 ≤ n) ∧
      (3 ≤ c₁ * (n : ℝ) ^ α) ∧
      (4 * ε / (α / 2) < c₁ * (n : ℝ) ^ (α / 2)) ∧
      (16 ≤ (n : ℝ) ^ (3 * α)) ∧
      (1 ≤ (n : ℝ) ^ (3 * α - δ)) ∧
      (4 * ε / (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ)) ∧
      (32 * (ε / (gap / 8)) ^ 2 ≤ (n : ℝ) ^ (gap / 4)) ∧
      (2 ≤ (n : ℝ) ^ (1 - gap / 2)) ∧
      (3 ≤ 2 * (n : ℝ) ^ (3 * gap / 8)) ∧
      (2 / (Real.log 2 * (3 * α / 2)) ≤ (n : ℝ) ^ (3 * α / 2)) ∧
      (4 / (3 * α / 2) ≤ (n : ℝ) ^ (3 * α / 2)) := by
    filter_upwards
      [Filter.eventually_ge_atTop 4,
       eventually_rpow_ge hα0 (3 / c₁),
       eventually_rpow_ge (by positivity : 0 < α / 2) (4 * ε / (α / 2) / c₁ + 1),
       eventually_rpow_ge (by positivity : 0 < 3 * α) 16,
       eventually_rpow_ge hδβ 1,
       eventually_rpow_ge (by norm_num : (0 : ℝ) < 1 / 2) (4 * ε / (1 / 2)),
       eventually_rpow_ge (by positivity : 0 < gap / 4) (32 * (ε / (gap / 8)) ^ 2),
       eventually_rpow_ge (by linarith only [hα0] : 0 < 1 - gap / 2) 2,
       eventually_rpow_ge (by positivity : 0 < 3 * gap / 8) (3 / 2),
       eventually_rpow_ge (by positivity : 0 < 3 * α / 2) (2 / (Real.log 2 * (3 * α / 2))),
       eventually_rpow_ge (by positivity : 0 < 3 * α / 2) (4 / (3 * α / 2))]
      with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8, by linarith only [h9], h10, h11⟩
    · have := mul_le_mul_of_nonneg_left h2 hc₁.le
      rwa [mul_div_cancel₀ 3 (ne_of_gt hc₁)] at this
    · have := mul_le_mul_of_nonneg_left h3 hc₁.le
      have heq : c₁ * (4 * ε / (α / 2) / c₁ + 1) = 4 * ε / (α / 2) + c₁ := by
        field_simp [ne_of_gt hc₁]
      linarith only [this, heq, hc₁]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨ε, hε, C, hC, N₀, fun n hn p hp hpc1 hpc2 ℓ hℓ d hd f hf => ?_⟩
  obtain ⟨hn4, hp3, hdp_ev, hn3a, hδ_le, h4d_n, hd2_ev, hsmin2, hN0_ev, hNF_ev, hT0_ev⟩ := hN₀ n hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith only [h1, h4]
    exact (Real.le_log_iff_exp_le hnpos).mpr h2
  have hp_ge3 : 3 ≤ p := by
    have : (3 : ℝ) ≤ (p : ℝ) := hp3.trans hpc1
    exact_mod_cast this
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hdp : 4 * d < p := by
    have hlog_bd : Real.log (n : ℝ) ≤ (n : ℝ) ^ (α / 2) / (α / 2) :=
      real_log_le_rpow_div hnpos (by positivity)
    have h1 : 4 * (d : ℝ) ≤ (4 * ε / (α / 2)) * (n : ℝ) ^ (α / 2) := by
      calc 4 * (d : ℝ) ≤ 4 * (ε * Real.log (n : ℝ)) := by linarith only [hd]
        _ ≤ 4 * (ε * ((n : ℝ) ^ (α / 2) / (α / 2))) := by gcongr
        _ = (4 * ε / (α / 2)) * (n : ℝ) ^ (α / 2) := by ring
    have h2 : (4 * ε / (α / 2)) * (n : ℝ) ^ (α / 2) < c₁ * (n : ℝ) ^ α := by
      have hsplit : (n : ℝ) ^ α = (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hdp_ev (Real.rpow_pos_of_pos hnpos _)
    have hlt : (4 * d : ℝ) < (p : ℝ) := by linarith only [h1, h2, hpc1]
    exact_mod_cast (show ((4 * d : ℕ) : ℝ) < (p : ℝ) by push_cast; exact hlt)
  let N_F : ℕ := Nat.floor (2 * (n : ℝ) ^ (3 * α))
  let N_0 : ℕ := Nat.floor (3 * (n : ℝ) ^ (3 * α))
  have hNF_ge : 2 * (n : ℝ) ^ (3 * α) - 1 ≤ (N_F : ℝ) := by
    linarith only [Nat.sub_one_lt_floor (2 * (n : ℝ) ^ (3 * α))]
  have hNF_le : (N_F : ℝ) ≤ 2 * (n : ℝ) ^ (3 * α) := Nat.floor_le (by positivity)
  have hN0_ge : 3 * (n : ℝ) ^ (3 * α) - 1 ≤ (N_0 : ℝ) := by
    linarith only [Nat.sub_one_lt_floor (3 * (n : ℝ) ^ (3 * α))]
  have hN0_le : (N_0 : ℝ) ≤ 3 * (n : ℝ) ^ (3 * α) := Nat.floor_le (by positivity)
  have hNF_le_N0 : N_F ≤ N_0 :=
    Nat.floor_mono (by linarith only [Real.rpow_pos_of_pos hnpos (3 * α)])
  have hN_diff : (n : ℝ) ^ (3 * α) - 1 ≤ ((N_0 - N_F : ℕ) : ℝ) := by
    rw [Nat.cast_sub hNF_le_N0]; linarith only [hNF_le, hN0_ge]
  have hN_gap : N_F + 2 ≤ N_0 := by
    have h2 : (2 : ℝ) ≤ ((N_0 - N_F : ℕ) : ℝ) := by linarith only [hn3a, hN_diff]
    have h2' : 2 ≤ N_0 - N_F := by exact_mod_cast h2
    omega
  have h2pow_ge : (n : ℝ) ^ (-(gap / 8)) ≤ (2 : ℝ)⁻¹ ^ (4 * d) := by
    rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) (4 * d),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    have h4d_log : ((4 * d : ℕ) : ℝ) * Real.log 2 ≤ (gap / 8) * Real.log (n : ℝ) := by
      push_cast
      calc 4 * (d : ℝ) * Real.log 2
          ≤ 4 * (ε * Real.log (n : ℝ)) * Real.log 2 := by gcongr
        _ = (4 * ε * Real.log 2) * Real.log (n : ℝ) := by ring
        _ = (gap / 8) * Real.log (n : ℝ) := by rw [h4ε]
    linarith only [h4d_log]
  have hs_bound : ∀ s : ℕ, 3 * n ≤ 4 * d + 16 * d ^ 2 * s →
      4 * (n : ℝ) ^ (1 - gap / 2) ≤ (s : ℝ) := by
    intro s hs
    have h4d_le_n : 4 * (d : ℝ) ≤ (n : ℝ) := by
      have hlog1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
        real_log_le_rpow_div hnpos (by norm_num)
      have hsplit : (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hnpos]; norm_num
      have hpos : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hnpos.le _
      have h1 : 4 * (d : ℝ) ≤ (4 * ε / (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc 4 * (d : ℝ) ≤ 4 * (ε * Real.log (n : ℝ)) := by linarith only [hd]
          _ ≤ 4 * (ε * ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))) := by gcongr
          _ = (4 * ε / (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
      have hstep := mul_le_mul_of_nonneg_right h4d_n hpos
      linarith only [h1, hstep, hsplit]
    have hsR : 2 * (n : ℝ) ≤ 16 * (d : ℝ) ^ 2 * (s : ℝ) := by
      have hs' : 3 * (n : ℝ) ≤ 4 * (d : ℝ) + 16 * (d : ℝ) ^ 2 * (s : ℝ) := by exact_mod_cast hs
      linarith only [hs', h4d_le_n]
    have h16d2 : 16 * (d : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (gap / 2) := by
      have hlogg : Real.log (n : ℝ) ≤ (n : ℝ) ^ (gap / 8) / (gap / 8) :=
        real_log_le_rpow_div hnpos (by positivity)
      have hd_le : (d : ℝ) ≤ (ε / (gap / 8)) * (n : ℝ) ^ (gap / 8) := by
        calc (d : ℝ) ≤ ε * Real.log (n : ℝ) := hd
          _ ≤ ε * ((n : ℝ) ^ (gap / 8) / (gap / 8)) := by gcongr
          _ = (ε / (gap / 8)) * (n : ℝ) ^ (gap / 8) := by ring
      have hsq : (d : ℝ) ^ 2 ≤ (ε / (gap / 8)) ^ 2 * (n : ℝ) ^ (gap / 4) := by
        have h1 : (d : ℝ) ^ 2 ≤ ((ε / (gap / 8)) * (n : ℝ) ^ (gap / 8)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (gap / 8)) 2, ← Real.rpow_mul hnpos.le] at h1
        have hexp : gap / 8 * ((2 : ℕ) : ℝ) = gap / 4 := by push_cast; ring
        rwa [hexp] at h1
      have hsplit : (n : ℝ) ^ (gap / 2) = (n : ℝ) ^ (gap / 4) * (n : ℝ) ^ (gap / 4) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      have hpos : 0 ≤ (n : ℝ) ^ (gap / 4) := Real.rpow_nonneg hnpos.le _
      rw [hsplit]
      have hstep1 : 16 * (d : ℝ) ^ 2 ≤
          (1 / 2 : ℝ) * (32 * (ε / (gap / 8)) ^ 2) * (n : ℝ) ^ (gap / 4) := by
        have := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16)
        linarith only [this]
      exact hstep1.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd2_ev hpos) (by norm_num))
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - gap / 2) * (n : ℝ) ^ (gap / 2) := by
      rw [← Real.rpow_add hnpos]; ring_nf; exact (Real.rpow_one _).symm
    have hpos : 0 < (n : ℝ) ^ (gap / 2) := Real.rpow_pos_of_pos hnpos _
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hmul_le : 16 * (d : ℝ) ^ 2 * (s : ℝ) ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (gap / 2)) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right h16d2 hs_nn
    have hcomb : (4 * (n : ℝ) ^ (1 - gap / 2)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (gap / 2)) ≤
        (s : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (gap / 2)) := by
      have h2n : 2 * (n : ℝ) =
        (4 * (n : ℝ) ^ (1 - gap / 2)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (gap / 2)) := by
        conv_lhs => rw [hsplit]
        ring
      linarith only [hsR, hmul_le, h2n]
    exact le_of_mul_le_mul_right hcomb (by positivity)
  let sMin : ℕ := Nat.floor (4 * (n : ℝ) ^ (1 - gap / 2))
  have hsMin_le : ∀ s : ℕ, 3 * n ≤ 4 * d + 16 * d ^ 2 * s → sMin ≤ s := fun s hs =>
    Nat.floor_le_of_le (hs_bound s hs)
  have hsMin_ge : 2 * (n : ℝ) ^ (1 - gap / 2) ≤ (sMin : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (4 * (n : ℝ) ^ (1 - gap / 2))
    linarith only [h1, hsmin2]
  have hNF_s : ∀ s : ℕ, 3 * n ≤ 4 * d + 16 * d ^ 2 * s →
      N_F ≤ s ∧ (N_0 : ℝ) ≤ (1 / 2 : ℝ) * (s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) := by
    intro s hs
    have hs4 := hs_bound s hs
    have hprod : 2 * (n : ℝ) ^ (1 - 5 * gap / 8) ≤ (1 / 2 : ℝ) * (s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) := by
      have hsplit : (n : ℝ) ^ (1 - 5 * gap / 8) =
          (n : ℝ) ^ (1 - gap / 2) * (n : ℝ) ^ (-(gap / 8)) := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have h1 : 2 * (n : ℝ) ^ (1 - gap / 2) ≤ (1 / 2 : ℝ) * (s : ℝ) := by linarith only [hs4]
      exact mul_le_mul h1 h2pow_ge (Real.rpow_nonneg hnpos.le _) (by positivity)
    have hN0_rhs : 3 * (n : ℝ) ^ (3 * α) ≤ 2 * (n : ℝ) ^ (1 - 5 * gap / 8) := by
      have hsplit : (n : ℝ) ^ (1 - 5 * gap / 8) =
          (n : ℝ) ^ (3 * α) * (n : ℝ) ^ (3 * gap / 8) := by
        rw [← Real.rpow_add hnpos]; congr 1; simp only [gap]; ring
      rw [hsplit]
      have hmul := mul_le_mul_of_nonneg_left hN0_ev (Real.rpow_nonneg hnpos.le (3 * α))
      linarith only [hmul]
    have hN0_le_rhs : (N_0 : ℝ) ≤ (1 / 2 : ℝ) * (s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) := by
      linarith only [hN0_le, hN0_rhs, hprod]
    refine ⟨?_, hN0_le_rhs⟩
    have h2le1 : (2 : ℝ)⁻¹ ^ (4 * d) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hNFs : (N_F : ℝ) ≤ (s : ℝ) := by
      have hNF0 : (N_F : ℝ) ≤ (N_0 : ℝ) := by exact_mod_cast hNF_le_N0
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hhalf_le : (1 / 2 : ℝ) * (s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) ≤ (1 / 2 : ℝ) * (s : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left h2le1 (by positivity : (0 : ℝ) ≤
          (1 / 2 : ℝ) * (s : ℝ))
      linarith only [hNF0, hN0_le_rhs, hhalf_le, hs_nn]
    exact_mod_cast hNFs
  have hexpl := thm_classical_LB_with_GHZ_explicit hp hodd hdp hN_gap f hf hNF_s sMin hsMin_le
  have herr1 := ghz_err1_le hα0 hc₁ hε hnpos hlog_pos hlog_ge1 hp hpc1 hd
  have herr2 := ghz_err2_le hα0 hα1 hc₂_pos hnpos hn1 hlog_pos hp hpc2 hk_ge hn3a hN_diff hN_gap
  have herr3 := ghz_err3_le hα0 hα1 hnpos hn1 hlog_pos hn3a hδ_le hℓ hNF_ge hNF_ev
  have herr4 := ghz_err4_le hα0 hα1 hnpos hn1 hlog_pos hsMin_ge h2pow_ge hT0_ev
  have hCsplit : C / Real.log (n : ℝ) =
      1 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) +
        ((1 + 8 * ε) / (c₁ * (α / 2) ^ 2)) / Real.log (n : ℝ) + Kexp / Real.log (n : ℝ) := by
    simp only [C]; ring
  linarith only [hexpl, herr1, herr2, herr3, herr4, hCsplit]

/-- Fan-in-2 classical circuit depth lower bound corollary of Theorem 6.1:
any classical circuit of fan-in at most `2`, input length `ℓ ≤ n + n ^ δ`, and depth
`D ≤ c_d * log (log n)` (for sufficiently small `c_d > 0`, or even `2 ^ D ≤ ε * log n`) has TVD
at least `1 / 2 - C / log n` from `(X, majmod_p(X) ⊕ parity(X))`. -/
theorem cor_classical_circuit_LB_with_GHZ {δ α c₁ c₂ : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (n : ℝ) ^ α ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (n : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ δ →
      ∀ (σ : Cslib.Circuits.Signature) (c : Cslib.Circuits.Circuit σ ℓ (n + 1))
        (I : Cslib.Circuits.Interpretation σ Bool),
        c.FanInAtMost 2 → ((2 ^ c.depth : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) →
        (1 / 2 : ℝ) - C / Real.log (n : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map (c.eval I))
            (targetDist (majmodParity p)) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_classical_LB_with_GHZ hδ hα0 hδα hα1 hc₁ hc₂
  exact ⟨ε, hε, C, hC, N₀, fun n hn p hp h1 h2 ℓ hℓ σ c I hfan hdepth =>
    hmain n hn p hp h1 h2 ℓ hℓ (2 ^ c.depth) hdepth (c.eval I)
      (isLocalFunction_of_circuit_fanInTwo c I hfan)⟩

end

end Papers.arxiv_2301_00995
