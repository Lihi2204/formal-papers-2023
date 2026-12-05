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

public import Papers.arxiv_2301_00995.ClassicalTreeBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 (continued): Asymptotic classical lower bound for `pmmajmod_p` (Theorem 8.1)

This module instantiates `thm_classical_LB_tree_explicit` to prove the asymptotic classical
hardness theorems of Section 8 of `arXiv:2301.00995`:
* `thm_classical_LB_tree`: Theorem 8.1 for even `N = 2 m` (`pmmajmod p`).
* `thm_classical_LB_tree_odd`: Theorem 8.1 for odd `N = 2 m + 1` (`pmmajmodOdd p`).
* `thm_classical_LB_tree_any`: unified Theorem 8.1 for EVERY `N : ℕ` (`pmmajmodAny p N`).
* `cor_classical_circuit_LB_tree`: `Ω(log log N)` depth lower bound for fan-in-2 classical
  circuits.
-/

namespace Papers.arxiv_2301_00995

public section

open Cslib.Probability.PMF (uniformOfFintype)

private theorem eventually_rpow_ge_tree {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, B ≤ (n : ℝ) ^ a := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact ht.eventually (Filter.eventually_ge_atTop B)

private theorem parity_eq_intParity_hammingWeight {m : ℕ} (x : Fin m → Bool) :
    parity x = intParity (hammingWeight x : ℤ) := rfl

private theorem pmmajmod_cast {p m₁ m₂ : ℕ} (h : m₁ = m₂) (z : Fin (2 * m₂) → Bool) :
    pmmajmod p (m := m₁) (fun i => z ⟨i.1, by omega⟩) = pmmajmod p (m := m₂) z := by
  subst h; rfl

private theorem pmmajmodOdd_cast {p m₁ m₂ : ℕ} (h : m₁ = m₂) (z : Fin (2 * m₂ + 1) → Bool) :
    pmmajmodOdd p (m := m₁) (fun i => z ⟨i.1, by omega⟩) = pmmajmodOdd p (m := m₂) z := by
  subst h; rfl

private theorem isLocalFunction_mono {ℓ m d₁ d₂ : ℕ} {f : (Fin ℓ → Bool) → Fin m → Bool}
    (hf : IsLocalFunction d₁ f) (hd : d₁ ≤ d₂) : IsLocalFunction d₂ f :=
  fun j => (hf j).trans hd

private theorem tree_err1_le {N p d' : ℕ} {α c₁ ε : ℝ}
    (hα0 : 0 < α) (hc₁ : 0 < c₁) (hε : 0 < ε) (hNpos : (0 : ℝ) < N)
    (hlog_pos : 0 < Real.log (N : ℝ)) (hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ))
    (hp : Nat.Prime p) (hpc1 : c₁ * (N : ℝ) ^ α ≤ (p : ℝ))
    (hd'_sq : (d' : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ)) :
    (1 + 2 * (96 * (d' : ℝ) ^ 2)) / (p : ℝ) ≤
      ((1 + 192 * ε) / (c₁ * (α / 2) ^ 2)) / Real.log (N : ℝ) := by
  have hlog_sq : Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ α / (α / 2) ^ 2 := by
    have h1 := real_log_le_rpow_div hNpos (by positivity : 0 < α / 2)
    have h2 := pow_le_pow_left₀ hlog_pos.le h1 2
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (α / 2)) 2, ← Real.rpow_mul hNpos.le] at h2
    have hexp : α / 2 * ((2 : ℕ) : ℝ) = α := by norm_num
    rwa [hexp] at h2
  have hnum : 1 + 2 * (96 * (d' : ℝ) ^ 2) ≤ (1 + 192 * ε) * Real.log (N : ℝ) := by
    linarith only [hlog_ge1, hd'_sq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [div_le_div_iff₀ hp_pos hlog_pos]
  have hmul1 : (1 + 2 * (96 * (d' : ℝ) ^ 2)) * Real.log (N : ℝ) ≤
      (1 + 192 * ε) * Real.log (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hnum hlog_pos.le
    linarith only [this]
  have hmul2 : (1 + 192 * ε) * Real.log (N : ℝ) ^ 2 ≤
      (1 + 192 * ε) * ((N : ℝ) ^ α / (α / 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  have hrhs : (1 + 192 * ε) * ((N : ℝ) ^ α / (α / 2) ^ 2) =
      ((1 + 192 * ε) / (c₁ * (α / 2) ^ 2)) * (c₁ * (N : ℝ) ^ α) := by
    field_simp [ne_of_gt hc₁, ne_of_gt hα0]
  have hmul3 : ((1 + 192 * ε) / (c₁ * (α / 2) ^ 2)) * (c₁ * (N : ℝ) ^ α) ≤
      ((1 + 192 * ε) / (c₁ * (α / 2) ^ 2)) * (p : ℝ) :=
    mul_le_mul_of_nonneg_left hpc1 (by positivity)
  linarith only [hmul1, hmul2, hrhs, hmul3]

private theorem tree_err2_le {N p k N_F N_M : ℕ} {α c₂ : ℝ}
    (hα1 : α < 1 / 3) (hc₂_pos : 0 < c₂) (hNpos : (0 : ℝ) < N)
    (hN1 : (1 : ℝ) ≤ N) (hlog_pos : 0 < Real.log (N : ℝ))
    (hp : Nat.Prime p) (hpc2 : (p : ℝ) ≤ c₂ * (N : ℝ) ^ α)
    (hk_ge : 2 ≤ (k : ℝ) * α) (hN3a : 16 ≤ (N : ℝ) ^ (3 * α))
    (hN_diff : (N : ℝ) ^ (3 * α) - 1 ≤ ((N_M - N_F : ℕ) : ℝ))
    (h1_le_half : 1 ≤ (N_M - N_F) / 2) :
    Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      (Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k) / Real.log (N : ℝ) := by
  have hsub_ge : (N : ℝ) ^ (3 * α) / 8 ≤ (((N_M - N_F) / 2 - 1 : ℕ) : ℝ) := by
    have hdiv_ge : (((N_M - N_F) : ℕ) : ℝ) - 1 ≤ 2 * (((N_M - N_F) / 2 : ℕ) : ℝ) := by
      have h := Nat.div_add_mod (N_M - N_F) 2
      have hmod : (N_M - N_F) % 2 ≤ 1 := by omega
      have hR : (2 : ℝ) * (((N_M - N_F) / 2 : ℕ) : ℝ) + (((N_M - N_F) % 2 : ℕ) : ℝ) =
          ((N_M - N_F : ℕ) : ℝ) := by exact_mod_cast h
      have hmodR : (((N_M - N_F) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
      linarith only [hR, hmodR]
    rw [Nat.cast_sub h1_le_half, Nat.cast_one]
    linarith only [hdiv_ge, hN_diff, hN3a]
  set y : ℝ := (N : ℝ) ^ α / (8 * c₂ ^ 2)
  have hy_pos : 0 < y := by positivity
  have hexp_arg : y ≤ (((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
    have hp2 : (p : ℝ) ^ 2 ≤ c₂ ^ 2 * (N : ℝ) ^ (2 * α) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hpc2 2
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hNpos.le] at h1
      have hexp : α * ((2 : ℕ) : ℝ) = 2 * α := by norm_num; ring
      rwa [hexp] at h1
    have hsplit : (N : ℝ) ^ (3 * α) = (N : ℝ) ^ α * (N : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.pos; positivity
    rw [le_div_iff₀ hp2_pos]
    calc y * (p : ℝ) ^ 2
        ≤ y * (c₂ ^ 2 * (N : ℝ) ^ (2 * α)) := mul_le_mul_of_nonneg_left hp2 hy_pos.le
      _ = (N : ℝ) ^ (3 * α) / 8 := by simp only [y, hsplit]; field_simp [ne_of_gt hc₂_pos]
      _ ≤ _ := hsub_ge
  have hexp_bd : Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k / (N : ℝ) ^ 2 := by
    have h1 : Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤ Real.exp (-y) := by
      apply Real.exp_le_exp.mpr; rw [neg_div]; linarith only [hexp_arg]
    refine h1.trans ((real_exp_neg_le_factorial_div_pow hy_pos k).trans ?_)
    have hyk : y ^ k = (N : ℝ) ^ ((k : ℝ) * α) / (8 * c₂ ^ 2) ^ k := by
      simp only [y, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) k, ← Real.rpow_mul hNpos.le]
      ring_nf
    rw [hyk, div_div_eq_mul_div]
    have hN2_le : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((k : ℝ) * α) := by
      rw [← Real.rpow_natCast (N : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hk_ge)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN2_le
  have hsqrt_le : Real.sqrt p ≤ Real.sqrt c₂ * (N : ℝ) := by
    have hp_le_N2 : (p : ℝ) ≤ c₂ * (N : ℝ) ^ 2 := by
      have hNa : (N : ℝ) ^ α ≤ (N : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (N : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith only [hα1])
      exact hpc2.trans (mul_le_mul_of_nonneg_left hNa hc₂_pos.le)
    calc Real.sqrt p ≤ Real.sqrt (c₂ * (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hp_le_N2
      _ = Real.sqrt c₂ * Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_mul hc₂_pos.le _
      _ = Real.sqrt c₂ * (N : ℝ) := by rw [Real.sqrt_sq hNpos.le]
  have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hNpos).trans (by linarith only)
  calc Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2)
      ≤ (Real.sqrt c₂ * (N : ℝ)) *
          ((Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k / (N : ℝ) ^ 2) :=
        mul_le_mul hsqrt_le hexp_bd (Real.exp_pos _).le (by positivity)
    _ = (Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k) / (N : ℝ) := by
        field_simp [ne_of_gt hNpos]
    _ ≤ (Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le_N

private theorem tree_err3_le {N ℓ N_F : ℕ} {δ α : ℝ}
    (hα0 : 0 < α) (hNpos : (0 : ℝ) < N) (hlog_pos : 0 < Real.log (N : ℝ))
    (hN3a : 16 ≤ (N : ℝ) ^ (3 * α)) (hδ_le : 1 ≤ (N : ℝ) ^ (3 * α - δ))
    (hℓ : (ℓ : ℝ) ≤ (N : ℝ) + (N : ℝ) ^ δ)
    (hNF_ge : 2 * (N : ℝ) ^ (3 * α) - 1 ≤ (N_F : ℝ))
    (hNF_ev : 2 / (Real.log 2 * (3 * α / 2)) ≤ (N : ℝ) ^ (3 * α / 2)) :
    (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ N * (2 : ℝ) ^ N_F) ≤ 1 / Real.log (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNd_le : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (3 * α) := by
    have hsplit : (N : ℝ) ^ (3 * α) = (N : ℝ) ^ δ * (N : ℝ) ^ (3 * α - δ) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [hsplit]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) hδ_le
  have hexp_val : (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ N * (2 : ℝ) ^ N_F) =
      Real.exp (((ℓ : ℝ) - (N : ℝ) - (N_F : ℝ)) * Real.log 2) := by
    rw [← pow_add, ← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_natCast (2 : ℝ) (N + N_F),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_add]
    congr 1; ring
  rw [hexp_val]
  have hsub_R : (ℓ : ℝ) - (N : ℝ) - (N_F : ℝ) ≤ -((N : ℝ) ^ (3 * α) / 2) := by
    linarith only [hℓ, hNd_le, hNF_ge, hN3a]
  have hexp1 : Real.exp (((ℓ : ℝ) - (N : ℝ) - (N_F : ℝ)) * Real.log 2) ≤
      Real.exp (-((N : ℝ) ^ (3 * α) / 2 * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hsub_R hlog2.le
    linarith only [this]
  refine hexp1.trans ((real_exp_neg_le_inv (by positivity)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) hlog_pos, one_mul, one_mul]
  have hlog_bd := real_log_le_rpow_div hNpos (by positivity : 0 < 3 * α / 2)
  have hsplit : (N : ℝ) ^ (3 * α) = (N : ℝ) ^ (3 * α / 2) * (N : ℝ) ^ (3 * α / 2) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hpos : 0 < (N : ℝ) ^ (3 * α / 2) := Real.rpow_pos_of_pos hNpos _
  have hmul : 2 / (3 * α / 2) ≤ (N : ℝ) ^ (3 * α / 2) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hNF_ev hlog2.le
    rwa [show 2 / (Real.log 2 * (3 * α / 2)) * Real.log 2 = 2 / (3 * α / 2) by
      field_simp [ne_of_gt hlog2, ne_of_gt hα0]] at this
  rw [hsplit]
  have hstep := mul_le_mul_of_nonneg_left hmul hpos.le
  calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 * α / 2) / (3 * α / 2) := hlog_bd
    _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (3 * α / 2) * (2 / (3 * α / 2))) := by ring
    _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (3 * α / 2) * ((N : ℝ) ^ (3 * α / 2) * Real.log 2)) := by
        linarith only [hstep]
    _ = (N : ℝ) ^ (3 * α / 2) * (N : ℝ) ^ (3 * α / 2) / 2 * Real.log 2 := by ring

private theorem tree_err4_le {N m d' : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 3) (hNpos : (0 : ℝ) < N) (hN1 : (1 : ℝ) ≤ N)
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hprod_ge : 4 * (N : ℝ) ^ (1 - 5 * (1 - 3 * α) / 8) ≤
      ((m / (194 * d' ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹)
    (hTM_ev : 4 / (3 * α / 2) ≤ (N : ℝ) ^ (3 * α / 2)) :
    Real.exp (-(((m / (194 * d' ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹) / 8) ≤
      1 / Real.log (N : ℝ) := by
  have harg : (1 / 4 : ℝ) * (N : ℝ) ^ (3 * α) ≤
      (((m / (194 * d' ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹) / 8 := by
    have h2 : (N : ℝ) ^ (3 * α) ≤ (N : ℝ) ^ (1 - 5 * (1 - 3 * α) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hα1])
    have hnn : 0 ≤ (N : ℝ) ^ (3 * α) := Real.rpow_nonneg hNpos.le _
    linarith only [hprod_ge, h2, hnn]
  have hexp1 : Real.exp (-(((m / (194 * d' ^ 3) : ℕ) : ℝ) *
      ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹) / 8) ≤ Real.exp (-((1 / 4 : ℝ) * (N : ℝ) ^ (3 * α))) := by
    apply Real.exp_le_exp.mpr; linarith only [harg]
  refine hexp1.trans ((real_exp_neg_le_inv (by positivity)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) hlog_pos, one_mul, one_mul]
  have hlog_bd := real_log_le_rpow_div hNpos (by positivity : 0 < 3 * α / 2)
  have hsplit : (N : ℝ) ^ (3 * α) = (N : ℝ) ^ (3 * α / 2) * (N : ℝ) ^ (3 * α / 2) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hpos : 0 < (N : ℝ) ^ (3 * α / 2) := Real.rpow_pos_of_pos hNpos _
  rw [hsplit]
  have hstep := mul_le_mul_of_nonneg_left hTM_ev hpos.le
  calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 * α / 2) / (3 * α / 2) := hlog_bd
    _ = (1 / 4 : ℝ) * ((N : ℝ) ^ (3 * α / 2) * (4 / (3 * α / 2))) := by ring
    _ ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (3 * α / 2) * (N : ℝ) ^ (3 * α / 2)) := by
        linarith only [hstep]

/-- Unified asymptotic Theorem 8.1 for `N = 2 * m + extra` (`extra ≤ 1`). -/
private theorem thm_classical_LB_tree_aux {δ α c₁ c₂ : ℝ}
    (_hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ (m extra : ℕ), extra ≤ 1 → N₀ ≤ 2 * m + extra →
      ∀ p : ℕ, Nat.Prime p →
        c₁ * ((2 * m + extra : ℕ) : ℝ) ^ α ≤ (p : ℝ) →
        (p : ℝ) ≤ c₂ * ((2 * m + extra : ℕ) : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ ((2 * m + extra : ℕ) : ℝ) + ((2 * m + extra : ℕ) : ℝ) ^ δ →
      ∀ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log ((2 * m + extra : ℕ) : ℝ) →
      ∀ (f : (Fin ℓ → Bool) → Fin (2 * m + extra + 1) → Bool),
        IsLocalFunction d f →
      ∀ (h : (Fin (2 * m + extra) → Bool) → Bool)
        (extraAdd : (Fin (2 * m + extra + 1) → Bool) → ℤ),
        (∀ z : Fin (2 * m + extra) → Bool, ∀ b : Bool,
          h z = xor (mmMod p (pmmajmodSum (ForestDecomposition.outVert (Fin.snoc z b))
                (ForestDecomposition.outEdge (Fin.snoc z b)) + extraAdd (Fin.snoc z b)))
              (intParity ((hammingWeight (ForestDecomposition.outVert (Fin.snoc z b)) : ℤ) +
                extraAdd (Fin.snoc z b)))) →
        (∀ (z₁ z₂ : Fin (2 * m + extra + 1) → Bool),
          (∀ o : Fin (2 * m + extra + 1), 2 * m ≤ o.1 → z₁ o = z₂ o) →
          extraAdd z₁ = extraAdd z₂) →
      (1 / 2 : ℝ) - C / Real.log ((2 * m + extra : ℕ) : ℝ) ≤
        tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set gap : ℝ := 1 - 3 * α
  have hgap : 0 < gap := by simp only [gap]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε : ℝ := gap / (768 * Real.log 2)
  have hε : 0 < ε := by positivity
  have h96ε : 96 * ε * Real.log 2 = gap / 8 := by
    simp only [ε]; field_simp [ne_of_gt hlog2]; ring
  have hδβ : 0 < 3 * α - δ := by linarith
  let k : ℕ := Nat.ceil (2 / α)
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) * α := by
    have h := Nat.le_ceil (2 / α)
    have hmul := mul_le_mul_of_nonneg_right h hα0.le
    rwa [div_mul_cancel₀ 2 (ne_of_gt hα0)] at hmul
  set Kexp : ℝ := Real.sqrt c₂ * (Nat.factorial k : ℝ) * (8 * c₂ ^ 2) ^ k
  set C : ℝ := 2 + (1 + 192 * ε) / (c₁ * (α / 2) ^ 2) + Kexp
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (max 10 (Nat.ceil (Real.exp (1 / ε)) + 1) ≤ N) ∧
      (3 ≤ c₁ * (N : ℝ) ^ α) ∧
      (96 * ε / (α / 2) < c₁ * (N : ℝ) ^ (α / 2)) ∧
      (16 ≤ (N : ℝ) ^ (3 * α)) ∧
      (1 ≤ (N : ℝ) ^ (3 * α - δ)) ∧
      (24 * ε / (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)) ∧
      (3104 * (ε / (gap / 8)) ^ 2 ≤ (N : ℝ) ^ (gap / 4)) ∧
      (2 ≤ (N : ℝ) ^ (1 - gap / 2)) ∧
      (3 ≤ 2 * (N : ℝ) ^ (3 * gap / 8)) ∧
      (2 / (Real.log 2 * (3 * α / 2)) ≤ (N : ℝ) ^ (3 * α / 2)) ∧
      (4 / (3 * α / 2) ≤ (N : ℝ) ^ (3 * α / 2)) := by
    filter_upwards
      [Filter.eventually_ge_atTop (max 10 (Nat.ceil (Real.exp (1 / ε)) + 1)),
       eventually_rpow_ge_tree hα0 (3 / c₁),
       eventually_rpow_ge_tree (by positivity : 0 < α / 2) (96 * ε / (α / 2) / c₁ + 1),
       eventually_rpow_ge_tree (by positivity : 0 < 3 * α) 16,
       eventually_rpow_ge_tree hδβ 1,
       eventually_rpow_ge_tree (by norm_num : (0 : ℝ) < 1 / 2) (24 * ε / (1 / 2)),
       eventually_rpow_ge_tree (by positivity : 0 < gap / 4) (3104 * (ε / (gap / 8)) ^ 2),
       eventually_rpow_ge_tree (by linarith : 0 < 1 - gap / 2) 2,
       eventually_rpow_ge_tree (by positivity : 0 < 3 * gap / 8) (3 / 2),
       eventually_rpow_ge_tree (by positivity : 0 < 3 * α / 2) (2 / (Real.log 2 * (3 * α / 2))),
       eventually_rpow_ge_tree (by positivity : 0 < 3 * α / 2) (4 / (3 * α / 2))]
      with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8, by linarith, h10, h11⟩
    · have := mul_le_mul_of_nonneg_left h2 hc₁.le
      rwa [mul_div_cancel₀ 3 (ne_of_gt hc₁)] at this
    · have := mul_le_mul_of_nonneg_left h3 hc₁.le
      have heq : c₁ * (96 * ε / (α / 2) / c₁ + 1) = 96 * ε / (α / 2) + c₁ := by
        field_simp [ne_of_gt hc₁]
      linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨ε, hε, C, hC, N₀, ?_⟩
  intro m extra hextra
  set N : ℕ := 2 * m + extra
  intro hN p hp hpc1 hpc2 ℓ hℓ d hd f hf h extraAdd hh hextra_wire
  obtain ⟨hN_big, hp3, hdp_ev, hN3a, hδ_le, hdm_ev, hd3_ev, hsmin2, hNM_ev, hNF_ev, hTM_ev⟩ :=
    hN₀ N hN
  have hN10 : 10 ≤ N := le_trans (le_max_left _ _) hN_big
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    exact (Real.le_log_iff_exp_le hNpos).mpr h2
  have hεlog_ge1 : 1 ≤ ε * Real.log (N : ℝ) := by
    have hceil : Real.exp (1 / ε) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Real.exp (1 / ε)) ≤ N :=
        le_trans (by omega) (le_trans (le_max_right _ _) hN_big)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlog_ge : 1 / ε ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hNpos).mpr hceil
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hε.le
    rwa [mul_one_div_cancel (ne_of_gt hε)] at hmul
  -- Bump d to d' = max d 1 so 1 ≤ d' and (d')^2 ≤ ε * log N
  let d' : ℕ := max d 1
  have hd'_ge1 : 1 ≤ d' := le_max_right d 1
  have hf' : IsLocalFunction d' f := fun j => (hf j).trans (le_max_left d 1)
  have hd'_sq : (d' : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ) := by
    rcases le_or_gt d 1 with hd1 | hd1
    · have : d' = 1 := max_eq_right hd1
      rw [this, Nat.cast_one, one_pow]; exact hεlog_ge1
    · have : d' = d := max_eq_left (by omega)
      rw [this]; exact hd
  have hp_ge3 : 3 ≤ p := by
    have : (3 : ℝ) ≤ (p : ℝ) := hp3.trans hpc1
    exact_mod_cast this
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h'
    · omega
    · exact h'
  -- 96 * d'^2 < p
  have hdp : 96 * d' ^ 2 < p := by
    have hlog_bd : Real.log (N : ℝ) ≤ (N : ℝ) ^ (α / 2) / (α / 2) :=
      real_log_le_rpow_div hNpos (by positivity)
    have h1 : 96 * (d' : ℝ) ^ 2 ≤ (96 * ε / (α / 2)) * (N : ℝ) ^ (α / 2) := by
      calc 96 * (d' : ℝ) ^ 2 ≤ 96 * (ε * Real.log (N : ℝ)) := by linarith
        _ ≤ 96 * (ε * ((N : ℝ) ^ (α / 2) / (α / 2))) := by gcongr
        _ = (96 * ε / (α / 2)) * (N : ℝ) ^ (α / 2) := by ring
    have h2 : (96 * ε / (α / 2)) * (N : ℝ) ^ (α / 2) < c₁ * (N : ℝ) ^ α := by
      have hsplit : (N : ℝ) ^ α = (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hdp_ev (Real.rpow_pos_of_pos hNpos _)
    have hlt : (96 * (d' : ℝ) ^ 2) < (p : ℝ) := by linarith
    exact_mod_cast (show ((96 * d' ^ 2 : ℕ) : ℝ) < (p : ℝ) by push_cast; exact hlt)
  -- 4 * d' * (extra + 1) ≤ m
  have hdm : 4 * d' * (extra + 1) ≤ m := by
    have hd'_le_sq : (d' : ℝ) ≤ (d' : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
      nlinarith
    have hlog1 : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      real_log_le_rpow_div hNpos (by norm_num)
    have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hpos : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
    have h24d : 24 * (d' : ℝ) ≤ (N : ℝ) := by
      have h1 : 24 * (d' : ℝ) ≤ (24 * ε / (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc 24 * (d' : ℝ) ≤ 24 * (d' : ℝ) ^ 2 := by linarith
          _ ≤ 24 * (ε * Real.log (N : ℝ)) := by linarith
          _ ≤ 24 * (ε * ((N : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ))) := by gcongr
          _ = (24 * ε / (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      exact h1.trans (by (conv_rhs => rw [hsplit]); exact mul_le_mul_of_nonneg_right hdm_ev hpos)
    have h24d_nat : 24 * d' ≤ N := by exact_mod_cast h24d
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hextra with rfl | rfl <;> omega
  -- Choose N_F and N_M
  let N_F : ℕ := Nat.floor (2 * (N : ℝ) ^ (3 * α))
  let N_M : ℕ := Nat.floor (3 * (N : ℝ) ^ (3 * α))
  have hNF_ge : 2 * (N : ℝ) ^ (3 * α) - 1 ≤ (N_F : ℝ) := by
    linarith [Nat.sub_one_lt_floor (2 * (N : ℝ) ^ (3 * α))]
  have hNF_le : (N_F : ℝ) ≤ 2 * (N : ℝ) ^ (3 * α) := Nat.floor_le (by positivity)
  have hNM_ge : 3 * (N : ℝ) ^ (3 * α) - 1 ≤ (N_M : ℝ) := by
    linarith [Nat.sub_one_lt_floor (3 * (N : ℝ) ^ (3 * α))]
  have hNM_le : (N_M : ℝ) ≤ 3 * (N : ℝ) ^ (3 * α) := Nat.floor_le (by positivity)
  have hNF_le_NM : N_F ≤ N_M :=
    Nat.floor_mono (by linarith [Real.rpow_pos_of_pos hNpos (3 * α)])
  have hN_diff : (N : ℝ) ^ (3 * α) - 1 ≤ ((N_M - N_F : ℕ) : ℝ) := by
    rw [Nat.cast_sub hNF_le_NM]; linarith
  have hN_gap : N_F + 2 ≤ N_M := by
    have h2 : (2 : ℝ) ≤ ((N_M - N_F : ℕ) : ℝ) := by linarith
    have h2' : 2 ≤ N_M - N_F := by exact_mod_cast h2
    omega
  have hNF_lt_NM : N_F < N_M := by omega
  have h1_le_half : 1 ≤ (N_M - N_F) / 2 := by omega
  -- Lower bound 2^(-(96 d'^2)) ≥ N^(-gap / 8)
  have h2pow_ge : (N : ℝ) ^ (-(gap / 8)) ≤ ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ) (96 * d' ^ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg,
      Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    have hlog_le : ((96 * d' ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (gap / 8) * Real.log (N : ℝ) := by
      push_cast
      calc 96 * (d' : ℝ) ^ 2 * Real.log 2
          ≤ 96 * (ε * Real.log (N : ℝ)) * Real.log 2 := by gcongr
        _ = (96 * ε * Real.log 2) * Real.log (N : ℝ) := by ring
        _ = (gap / 8) * Real.log (N : ℝ) := by rw [h96ε]
    linarith
  -- Lower bound m / (194 * d'^3) ≥ 4 * N^(1 - gap / 2)
  have hs_ge : 4 * (N : ℝ) ^ (1 - gap / 2) ≤ ((m / (194 * d' ^ 3) : ℕ) : ℝ) := by
    have h194 : 194 * (d' : ℝ) ^ 3 ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (gap / 2) := by
      have hd3_le_d4 : (d' : ℝ) ^ 3 ≤ ((d' : ℝ) ^ 2) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge1
        have h2 : (d' : ℝ) ^ 3 ≤ (d' : ℝ) ^ 3 * (d' : ℝ) :=
          le_mul_of_one_le_right (by positivity) h1
        linarith [show (d' : ℝ) ^ 3 * (d' : ℝ) = ((d' : ℝ) ^ 2) ^ 2 by ring]
      have hlogg : Real.log (N : ℝ) ≤ (N : ℝ) ^ (gap / 8) / (gap / 8) :=
        real_log_le_rpow_div hNpos (by positivity)
      have hsq : (d' : ℝ) ^ 2 ≤ (ε / (gap / 8)) * (N : ℝ) ^ (gap / 8) := by
        calc (d' : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ) := hd'_sq
          _ ≤ ε * ((N : ℝ) ^ (gap / 8) / (gap / 8)) := by gcongr
          _ = (ε / (gap / 8)) * (N : ℝ) ^ (gap / 8) := by ring
      have hd4 : ((d' : ℝ) ^ 2) ^ 2 ≤ (ε / (gap / 8)) ^ 2 * (N : ℝ) ^ (gap / 4) := by
        have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d' : ℝ) ^ 2) hsq 2
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (gap / 8)) 2,
          ← Real.rpow_mul hNpos.le] at h1
        have hexp : gap / 8 * ((2 : ℕ) : ℝ) = gap / 4 := by norm_num; ring
        rwa [hexp] at h1
      have hsplit : (N : ℝ) ^ (gap / 2) = (N : ℝ) ^ (gap / 4) * (N : ℝ) ^ (gap / 4) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have hpos : 0 ≤ (N : ℝ) ^ (gap / 4) := Real.rpow_nonneg hNpos.le _
      rw [hsplit]
      have hstep1 : 194 * (d' : ℝ) ^ 3 ≤
          (1 / 16 : ℝ) * (3104 * (ε / (gap / 8)) ^ 2) * (N : ℝ) ^ (gap / 4) := by
        have := mul_le_mul_of_nonneg_left (hd3_le_d4.trans hd4) (by norm_num : (0 : ℝ) ≤ 194)
        linarith
      exact hstep1.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd3_ev hpos) (by norm_num))
    have hm_ge : (N : ℝ) / 3 ≤ (m : ℝ) := by
      have hm_nat : N ≤ 3 * m := by omega
      have hm_R : (N : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm_nat
      linarith
    have hdiv_ge : 5 * (N : ℝ) ^ (1 - gap / 2) ≤ (m : ℝ) / (194 * (d' : ℝ) ^ 3) := by
      have hden_pos : (0 : ℝ) < 194 * (d' : ℝ) ^ 3 := by positivity
      rw [le_div_iff₀ hden_pos]
      have hsplit : (N : ℝ) = (N : ℝ) ^ (1 - gap / 2) * (N : ℝ) ^ (gap / 2) := by
        rw [← Real.rpow_add hNpos]; ring_nf; exact (Real.rpow_one _).symm
      calc 5 * (N : ℝ) ^ (1 - gap / 2) * (194 * (d' : ℝ) ^ 3)
          ≤ 5 * (N : ℝ) ^ (1 - gap / 2) * ((1 / 16 : ℝ) * (N : ℝ) ^ (gap / 2)) :=
            mul_le_mul_of_nonneg_left h194 (by positivity)
        _ = (5 / 16 : ℝ) * (N : ℝ) := by (conv_rhs => rw [hsplit]); ring
        _ ≤ (N : ℝ) / 3 := by linarith
        _ ≤ (m : ℝ) := hm_ge
    have hfloor_ge : (m : ℝ) / (194 * (d' : ℝ) ^ 3) - 1 ≤ ((m / (194 * d' ^ 3) : ℕ) : ℝ) := by
      have hden_pos : 0 < 194 * d' ^ 3 := by positivity
      have hmod := Nat.div_add_mod m (194 * d' ^ 3)
      have hlt : m % (194 * d' ^ 3) < 194 * d' ^ 3 := Nat.mod_lt m hden_pos
      have h1 : (m : ℝ) < (((m / (194 * d' ^ 3) : ℕ) : ℝ) + 1) * (194 * (d' : ℝ) ^ 3) := by
        have hnat : m < (m / (194 * d' ^ 3) + 1) * (194 * d' ^ 3) := by
          rw [add_mul, one_mul, mul_comm (m / (194 * d' ^ 3))]
          omega
        exact_mod_cast hnat
      have hdenR : (0 : ℝ) < 194 * (d' : ℝ) ^ 3 := by positivity
      have h2 := (div_lt_iff₀ hdenR).mpr h1
      linarith
    linarith
  -- Product lower bound: (m / (194 d'^3)) * 2^{-(96 d'^2)} ≥ 4 * N^(1 - 5 gap / 8)
  have hprod_ge : 4 * (N : ℝ) ^ (1 - 5 * gap / 8) ≤
      ((m / (194 * d' ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹ := by
    have hsplit : (N : ℝ) ^ (1 - 5 * gap / 8) =
        (N : ℝ) ^ (1 - gap / 2) * (N : ℝ) ^ (-(gap / 8)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul hs_ge h2pow_ge (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hNM_half : (N_M : ℝ) ≤ (1 / 2 : ℝ) *
      (((m / (194 * d' ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹) := by
    have hsplit : (N : ℝ) ^ (1 - 5 * gap / 8) =
        (N : ℝ) ^ (3 * α) * (N : ℝ) ^ (3 * gap / 8) := by
      rw [← Real.rpow_add hNpos]; congr 1; simp only [gap]; ring
    have h3 : 3 * (N : ℝ) ^ (3 * α) ≤ 2 * (N : ℝ) ^ (1 - 5 * gap / 8) := by
      rw [hsplit]
      have hpos : 0 ≤ (N : ℝ) ^ (3 * α) := Real.rpow_nonneg hNpos.le _
      have := mul_le_mul_of_nonneg_left hNM_ev hpos
      linarith
    linarith
  have hNM_le_s : N_M ≤ m / (194 * d' ^ 3) := by
    have h2le1 : ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hs_nn : (0 : ℝ) ≤ ((m / (194 * d' ^ 3) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((m / (194 * d' ^ 3) : ℕ) : ℝ) * ((2 : ℝ) ^ (96 * d' ^ 2))⁻¹ ≤
        ((m / (194 * d' ^ 3) : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left h2le1 hs_nn
    have hR : (N_M : ℝ) ≤ ((m / (194 * d' ^ 3) : ℕ) : ℝ) := by linarith
    exact_mod_cast hR
  -- Apply explicit theorem
  have hexpl := thm_classical_LB_tree_explicit f h extraAdd hh hextra_wire hf' hd'_ge1 hdm hp hodd
    hdp hNF_lt_NM hNM_le_s hNM_half h1_le_half
  have herr1 := tree_err1_le hα0 hc₁ hε hNpos hlog_pos hlog_ge1 hp hpc1 hd'_sq
  have herr2 : Real.sqrt p * Real.exp (-(((N_M - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      Kexp / Real.log (N : ℝ) :=
    tree_err2_le hα1 hc₂_pos hNpos hN1 hlog_pos hp hpc2 hk_ge hN3a hN_diff h1_le_half
  have herr3 := tree_err3_le hα0 hNpos hlog_pos hN3a hδ_le hℓ hNF_ge hNF_ev
  have herr4 := tree_err4_le hα0 hα1 hNpos hN1 hlog_pos hprod_ge hTM_ev
  -- Combine all 4 error bounds
  have hCsplit : C / Real.log (N : ℝ) =
      1 / Real.log (N : ℝ) + 1 / Real.log (N : ℝ) +
        ((1 + 192 * ε) / (c₁ * (α / 2) ^ 2)) / Real.log (N : ℝ) + Kexp / Real.log (N : ℝ) := by
    simp only [C]; ring
  linarith only [hexpl, herr1, herr2, herr3, herr4, hCsplit]

/-- Theorem 8.1 (`thm:classical_LB_tree`, even `N = 2 m`):
for every `δ < 1`, `α ∈ (δ/3, 1/3)`, and prime `p = Θ(N^α)`, there exist `ε, C > 0` and `N₀`
such that for all even `N = 2 m ≥ N₀`, every `d`-local function
`f : {0, 1}^ℓ → {0, 1}^{N + 1}` with `ℓ ≤ N + N^δ` and `d ≤ (ε log N)^{1/2}` has TVD at least
`1/2 - C / log N` from `(Z, pmmajmod_p(Z))`. -/
theorem thm_classical_LB_tree {δ α c₁ c₂ : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ 2 * m → ∀ p : ℕ, Nat.Prime p →
      c₁ * ((2 * m : ℕ) : ℝ) ^ α ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * ((2 * m : ℕ) : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ ((2 * m : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ) ^ δ →
      ∀ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log ((2 * m : ℕ) : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (2 * m + 1) → Bool, IsLocalFunction d f →
        (1 / 2 : ℝ) - C / Real.log ((2 * m : ℕ) : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
            (targetDist (pmmajmod p (m := m))) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_classical_LB_tree_aux hδ hα0 hδα hα1 hc₁ hc₂
  refine ⟨ε, hε, C, hC, N₀, fun m hm p hp h1 h2 ℓ hℓ d hd f hf => ?_⟩
  refine hmain m 0 (by omega) (by simpa using hm) p hp (by simpa using h1) (by simpa using h2)
    ℓ (by simpa using hℓ) d (by simpa using hd) f hf (pmmajmod p (m := m)) (fun _ => 0)
    (fun z b => ?_) (fun _ _ _ => rfl)
  simp only [pmmajmod_eq, add_zero]
  have hv : ForestDecomposition.outVert (m := m) (extra := 0) (Fin.snoc z b) =
      splitVertexBits z := by
    funext v
    simp only [ForestDecomposition.outVert_eq, treeVertexWire_eq, splitVertexBits_eq]
    have hlt : m + v.1 < 2 * m := by omega
    simp [Fin.snoc, hlt]
  have he : ForestDecomposition.outEdge (m := m) (extra := 0) (Fin.snoc z b) =
      splitEdgeBits z := by
    funext v
    simp only [ForestDecomposition.outEdge_eq, treeEdgeWire_eq, splitEdgeBits_eq]
    have hlt : v.1 < 2 * m := by omega
    simp [Fin.snoc, hlt]
  rw [hv, he, parity_eq_intParity_hammingWeight]

/-- Theorem 8.1 odd-`N` counterpart (`N = 2 m + 1`, `pmmajmodOdd p`). -/
theorem thm_classical_LB_tree_odd {δ α c₁ c₂ : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ 2 * m + 1 → ∀ p : ℕ, Nat.Prime p →
      c₁ * ((2 * m + 1 : ℕ) : ℝ) ^ α ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * ((2 * m + 1 : ℕ) : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) + ((2 * m + 1 : ℕ) : ℝ) ^ δ →
      ∀ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log ((2 * m + 1 : ℕ) : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (2 * m + 2) → Bool, IsLocalFunction d f →
        (1 / 2 : ℝ) - C / Real.log ((2 * m + 1 : ℕ) : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
            (targetDist (pmmajmodOdd p (m := m))) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_classical_LB_tree_aux hδ hα0 hδα hα1 hc₁ hc₂
  refine ⟨ε, hε, C, hC, N₀, fun m hm p hp h1 h2 ℓ hℓ d hd f hf => ?_⟩
  refine hmain m 1 (by omega) hm p hp h1 h2 ℓ hℓ d hd f hf
    (pmmajmodOdd p (m := m)) (fun w => ((w ⟨2 * m, by omega⟩).toNat : ℤ))
    (fun z b => ?_) (fun z₁ z₂ hagree => by congr 2; exact hagree ⟨2 * m, by omega⟩ (le_refl _))
  have hv : ForestDecomposition.outVert (m := m) (extra := 1) (Fin.snoc z b) =
      splitVertexBits (fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) := by
    funext v
    simp only [ForestDecomposition.outVert_eq, treeVertexWire_eq, splitVertexBits_eq]
    have hlt : m + v.1 < 2 * m + 1 := by omega
    simp [Fin.snoc, hlt]
  have he : ForestDecomposition.outEdge (m := m) (extra := 1) (Fin.snoc z b) =
      splitEdgeBits (fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) := by
    funext v
    simp only [ForestDecomposition.outEdge_eq, treeEdgeWire_eq, splitEdgeBits_eq]
    have hlt : v.1 < 2 * m + 1 := by omega
    simp [Fin.snoc, hlt]
  have hex : (Fin.snoc (α := fun _ => Bool) z b) ⟨2 * m, by omega⟩ = z ⟨2 * m, by omega⟩ := by
    have hlt : 2 * m < 2 * m + 1 := by omega
    simp [Fin.snoc, hlt]
  simp only [pmmajmodOdd_eq, hv, he, hex]
  congr 1
  rw [parity_eq_intParity_hammingWeight]
  simp only [intParity_eq]
  cases hx : z ⟨2 * m, by omega⟩
  · simp
  · simp only [Bool.toNat_true, Nat.cast_one, Bool.xor_true]
    have hmod : ((hammingWeight (splitVertexBits fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) : ℤ) %
        2 = 0) ∨
        ((hammingWeight (splitVertexBits fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) : ℤ) %
          2 = 1) := by omega
    rcases hmod with h0 | h1
    · simp [Int.add_emod, h0]
    · simp [Int.add_emod, h1]

/-- Unified Theorem 8.1 for EVERY `N : ℕ` (both even and odd) using `pmmajmodAny p N`. -/
theorem thm_classical_LB_tree_any {δ α c₁ c₂ : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (N : ℝ) ^ α ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (N : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (N : ℝ) + (N : ℝ) ^ δ →
      ∀ d : ℕ, (d : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ) →
      ∀ f : (Fin ℓ → Bool) → Fin (N + 1) → Bool, IsLocalFunction d f →
        (1 / 2 : ℝ) - C / Real.log (N : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map f)
            (targetDist (pmmajmodAny p N)) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_classical_LB_tree_aux hδ hα0 hδα hα1 hc₁ hc₂
  refine ⟨ε, hε, C, hC, N₀, fun N hN p hp h1 h2 ℓ hℓ d hd f hf => ?_⟩
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hpm : pmmajmodAny p (2 * m) = pmmajmod p (m := m) := by
      cases m with
      | zero =>
        funext z
        simp [pmmajmodAny_zero, pmmajmod_eq, pmmajmodSum_eq, mmMod_eq, parity_eq,
          hammingWeight_eq, intParity_eq, hp.ne_zero]
      | succ m =>
        funext z
        have hev : (2 * (m + 1)) % 2 = 0 := by omega
        change (if h : (2 * (m + 1)) % 2 = 0 then
          pmmajmod p (m := (2 * (m + 1)) / 2) (fun i => z ⟨i.1, by omega⟩) else _) = _
        simp only [hev, ↓reduceDIte]
        exact pmmajmod_cast (by omega) z
    rw [hpm]
    exact hmain m 0 (by omega) (by simpa using hN) p hp (by simpa using h1) (by simpa using h2)
      ℓ (by simpa using hℓ) d (by simpa using hd) f hf (pmmajmod p (m := m)) (fun _ => 0)
      (fun z b => by
        simp only [pmmajmod_eq, add_zero]
        have hv : ForestDecomposition.outVert (m := m) (extra := 0) (Fin.snoc z b) =
            splitVertexBits z := by
          funext v
          simp only [ForestDecomposition.outVert_eq, treeVertexWire_eq, splitVertexBits_eq]
          have hlt : m + v.1 < 2 * m := by omega
          simp [Fin.snoc, hlt]
        have he : ForestDecomposition.outEdge (m := m) (extra := 0) (Fin.snoc z b) =
            splitEdgeBits z := by
          funext v; simp only [ForestDecomposition.outEdge_eq, treeEdgeWire_eq, splitEdgeBits_eq]
          have hlt : v.1 < 2 * m := by omega
          simp [Fin.snoc, hlt]
        rw [hv, he]; rfl)
      (fun _ _ _ => rfl)
  · have hpm : pmmajmodAny p (2 * m + 1) = pmmajmodOdd p (m := m) := by
      funext z
      have hoddN : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [pmmajmodAny_succ, hoddN, ↓reduceDIte]
      exact pmmajmodOdd_cast (by omega) z
    rw [hpm]
    exact hmain m 1 (by omega) hN p hp h1 h2 ℓ hℓ d hd f hf
      (pmmajmodOdd p (m := m)) (fun w => ((w ⟨2 * m, by omega⟩).toNat : ℤ))
      (fun z b => by
        have hv : ForestDecomposition.outVert (m := m) (extra := 1) (Fin.snoc z b) =
            splitVertexBits (fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) := by
          funext v
          simp only [ForestDecomposition.outVert_eq, treeVertexWire_eq, splitVertexBits_eq]
          have hlt : m + v.1 < 2 * m + 1 := by omega
          simp [Fin.snoc, hlt]
        have he : ForestDecomposition.outEdge (m := m) (extra := 1) (Fin.snoc z b) =
            splitEdgeBits (fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) := by
          funext v; simp only [ForestDecomposition.outEdge_eq, treeEdgeWire_eq, splitEdgeBits_eq]
          have hlt : v.1 < 2 * m + 1 := by omega
          simp [Fin.snoc, hlt]
        have hex : (Fin.snoc (α := fun _ => Bool) z b) ⟨2 * m, by omega⟩ =
            z ⟨2 * m, by omega⟩ := by
          have hlt : 2 * m < 2 * m + 1 := by omega
          simp [Fin.snoc, hlt]
        simp only [pmmajmodOdd_eq, hv, he, hex]
        congr 1
        simp only [parity_eq, intParity_eq]
        cases hx : z ⟨2 * m, by omega⟩
        · simp
        · simp only [Bool.toNat_true, Nat.cast_one, Bool.xor_true]
          have hmod : ((hammingWeight
              (splitVertexBits fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) : ℤ) % 2 = 0) ∨
              ((hammingWeight
                (splitVertexBits fun i : Fin (2 * m) => z ⟨i.1, by omega⟩) : ℤ) % 2 = 1) := by
            omega
          rcases hmod with h0 | h1
          · simp [Int.add_emod, h0]
          · simp [Int.add_emod, h1])
      (fun z₁ z₂ hagree => by congr 2; exact hagree ⟨2 * m, by omega⟩ (le_refl _))

/-- Fan-in-2 classical circuit depth lower bound corollary of Theorem 8.1 (`Ω(log log N)` depth):
any classical circuit of fan-in at most `2`, input length `ℓ ≤ N + N ^ δ`, and depth `D` with
`(2 ^ D)^2 ≤ ε * log N` (equivalently `D ≤ (1/2) log₂(ε log N)`) has TVD at least
`1 / 2 - C / log N` from `(Z, pmmajmodAny p N Z)`. -/
theorem cor_classical_circuit_LB_tree {δ α c₁ c₂ : ℝ}
    (hδ : δ < 1) (hα0 : 0 < α) (hδα : δ / 3 < α) (hα1 : α < 1 / 3)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, Nat.Prime p →
      c₁ * (N : ℝ) ^ α ≤ (p : ℝ) → (p : ℝ) ≤ c₂ * (N : ℝ) ^ α →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (N : ℝ) + (N : ℝ) ^ δ →
      ∀ (σ : Cslib.Circuits.Signature) (c : Cslib.Circuits.Circuit σ ℓ (N + 1))
        (I : Cslib.Circuits.Interpretation σ Bool),
        c.FanInAtMost 2 → (((2 ^ c.depth : ℕ) : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ)) →
        (1 / 2 : ℝ) - C / Real.log (N : ℝ) ≤
          tvd ((uniformOfFintype (Fin ℓ → Bool)).map (c.eval I))
            (targetDist (pmmajmodAny p N)) := by
  obtain ⟨ε, hε, C, hC, N₀, hmain⟩ := thm_classical_LB_tree_any hδ hα0 hδα hα1 hc₁ hc₂
  exact ⟨ε, hε, C, hC, N₀, fun N hN p hp h1 h2 ℓ hℓ σ c I hfan hdepth =>
    hmain N hN p hp h1 h2 ℓ hℓ (2 ^ c.depth) hdepth (c.eval I)
      (isLocalFunction_of_circuit_fanInTwo c I hfan)⟩

end

end Papers.arxiv_2301_00995
