module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs
public import Papers.arxiv_2311_06849.AsymptoticTriple
public import Papers.arxiv_2311_06849.RemainderEstimates

import Papers.arxiv_2311_06849.Preliminaries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Boundary-Layer Interior Residual Estimates

This module establishes the uniform interior exponential bounds on the fourth-order differential
operator applied to the truncated left and right boundary-layer expansions,
$L_\varepsilon(\tilde{u}_M^{BL})(x)$ and $L_\varepsilon(\hat{u}_M^{BL})(x)$ for $x \in (0, 1)$,
by regrouping the Cauchy-product boundary-layer recurrences into Taylor remainders and absorbing
the polynomial-exponential moments via Proposition 2 (`prop_MXO_ineq2`).

## Main declarations

- `leftLayer_residual_bound`: uniform exponential bound on
  $|L_\varepsilon(\tilde{u}_M^{BL})(x)|$ for $x \in (0, 1)$.
- `rightLayer_residual_bound`: uniform exponential bound on
  $|L_\varepsilon(\hat{u}_M^{BL})(x)|$ for $x \in (0, 1)$.

## Source correspondence

- Supports Section 3.3 (`\label{thm:main}`) of Constantinou and Xenophontos.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter Metric Set

public section

/-! ### Section 1: Summation Regrouping and Factorial Helpers -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ← ih, hIcc, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_sub_swap {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → ℕ → α)
    (hf0 : ∀ k, f k 0 = 0) :
    ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 j, f k (j - k) =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N - m), f k m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc_top : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hIcc_top, Finset.sum_insert (by simp), ih]
    have htop_lhs : ∑ k ∈ Finset.Icc 1 (N + 1), f k (N + 1 - k) =
        ∑ k ∈ Finset.Icc 1 N, f k (N + 1 - k) := by
      rw [hIcc_top, Finset.sum_insert (by simp), Nat.sub_self, hf0, zero_add]
    have htop_rhs : ∑ m ∈ Finset.Icc 1 (N + 1), ∑ k ∈ Finset.Icc 1 (N + 1 - m), f k m =
        ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N + 1 - m), f k m := by
      rw [hIcc_top, Finset.sum_insert (by simp), Nat.sub_self]
      simp
    rw [htop_lhs, htop_rhs]
    have hrhs_split :
        ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N + 1 - m), f k m =
          (∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N - m), f k m) +
            ∑ m ∈ Finset.Icc 1 N, f (N + 1 - m) m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hIcc_m : Finset.Icc 1 (N + 1 - m) = insert (N + 1 - m) (Finset.Icc 1 (N - m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_m, Finset.sum_insert (by simp; omega), add_comm]
    rw [hrhs_split]
    have hbij : ∑ k ∈ Finset.Icc 1 N, f k (N + 1 - k) =
        ∑ m ∈ Finset.Icc 1 N, f (N + 1 - m) m := by
      refine Finset.sum_bij (fun k _ ↦ N + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨N + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [show N + 1 - (N + 1 - k) = k by omega]
    rw [hbij, add_comm]

private lemma sum_Icc_sub_two_swap {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → ℕ → α)
    (hf0 : ∀ k, f k 0 = 0) :
    ∑ j ∈ Finset.Icc 2 (N + 1), ∑ k ∈ Finset.Icc 0 (j - 2), f k (j - 2 - k) =
      ∑ m ∈ Finset.Icc 1 (N + 1), ∑ k ∈ Finset.range (N - m), f k m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc_top : Finset.Icc 2 (N + 2) = insert (N + 2) (Finset.Icc 2 (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_top, Finset.sum_insert (by simp), ih]
    have htop_lhs : ∑ k ∈ Finset.Icc 0 (N + 2 - 2), f k (N + 2 - 2 - k) =
        ∑ k ∈ Finset.range N, f k (N - k) := by
      rw [show N + 2 - 2 = N by omega]
      have hIcc0 : Finset.Icc 0 N = Finset.range (N + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hIcc0, Finset.sum_range_succ, Nat.sub_self, hf0, add_zero]
    have hm_top : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrhs_split :
        ∑ m ∈ Finset.Icc 1 (N + 2), ∑ k ∈ Finset.range (N + 1 - m), f k m =
          (∑ m ∈ Finset.Icc 1 (N + 1), ∑ k ∈ Finset.range (N - m), f k m) +
            ∑ m ∈ Finset.Icc 1 N, f (N - m) m := by
      rw [hm_top, Finset.sum_insert (by simp), show N + 1 - (N + 2) = 0 by omega,
        Finset.range_zero, Finset.sum_empty, zero_add]
      have hIcc1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Nat.sub_self, show N - (N + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty,
        zero_add, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      rw [show N + 1 - m = (N - m) + 1 by omega, Finset.sum_range_succ]
    rw [htop_lhs, hrhs_split]
    have hbij : ∑ k ∈ Finset.range N, f k (N - k) = ∑ m ∈ Finset.Icc 1 N, f (N - m) m := by
      refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨N - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_range] at hk
        rw [show N - (N - k) = k by omega]
    rw [hbij, add_comm]

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private lemma complex_ofReal_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp

private lemma add_one_cube_mul_exp_neg_le (M : ℕ) :
    ((M : ℝ) + 1) ^ 3 * Real.exp (-(M : ℝ)) ≤
      216 * Real.exp (1 / 2) * Real.exp (-(M : ℝ) / 2) := by
  have hexp : ((M : ℝ) + 1) / 6 ≤ Real.exp (((M : ℝ) + 1) / 6) := by
    linarith [Real.add_one_le_exp (((M : ℝ) + 1) / 6)]
  have h1 : (M : ℝ) + 1 ≤ 6 * Real.exp (((M : ℝ) + 1) / 6) := by linarith
  have h3 : ((M : ℝ) + 1) ^ 3 ≤ (6 * Real.exp (((M : ℝ) + 1) / 6)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have hpow : (6 * Real.exp (((M : ℝ) + 1) / 6)) ^ 3 = 216 * Real.exp (((M : ℝ) + 1) / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  calc ((M : ℝ) + 1) ^ 3 * Real.exp (-(M : ℝ))
      ≤ (216 * Real.exp (((M : ℝ) + 1) / 2)) * Real.exp (-(M : ℝ)) := by
        rw [← hpow]; gcongr
    _ = 216 * (Real.exp (((M : ℝ) + 1) / 2) * Real.exp (-(M : ℝ))) := by ring
    _ = 216 * (Real.exp (1 / 2) * Real.exp (-(M : ℝ) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ = 216 * Real.exp (1 / 2) * Real.exp (-(M : ℝ) / 2) := by ring

private lemma nat_div_sub_factorial_le {N M : ℕ} (hN : N ≤ M + 1) :
    (N.factorial : ℝ) / ((N - 1).factorial : ℝ) ≤ (M : ℝ) + 1 := by
  rcases N with _ | n
  · simp
  · rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    field_simp [hpos.ne']
    exact_mod_cast hN

private lemma nat_succ_div_sub_factorial_le {N M : ℕ} (hN : N ≤ M) :
    ((N + 1).factorial : ℝ) / ((N - 1).factorial : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
  rcases N with _ | n
  · simp only [Nat.zero_add, Nat.zero_sub, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      div_one]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  · rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    field_simp [hpos.ne']
    have h1 : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : n + 1 ≤ M + 1)
    have h2 : (n : ℝ) + 2 ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : n + 2 ≤ M + 1)
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]

private lemma deriv_scaled_monomial (c : ℝ) (k : ℕ) (hk : 1 ≤ k) (z : ℂ) :
    deriv (fun w : ℂ ↦ ((c / (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k) z =
      ((c / ((k - 1).factorial : ℝ) : ℝ) : ℂ) * z ^ (k - 1) := by
  have hd : HasDerivAt (fun w : ℂ ↦ ((c / (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k)
      (((c / (k.factorial : ℝ) : ℝ) : ℂ) * ((k : ℂ) * z ^ (k - 1))) z :=
    (hasDerivAt_pow k z).const_mul _
  rw [hd.deriv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, Nat.factorial_succ]
  push_cast
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  field_simp [hm, hm1]

private lemma exp_neg_half_mul_le_quarter {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    Real.exp (-(κ / 2) * t) ≤ Real.exp (-κ * t / 4) :=
  Real.exp_le_exp.mpr (by nlinarith)

private lemma layer_tail_sum_le {B σ ε : ℝ} {M : ℕ} (hB : 0 ≤ B)
    (hσ_M : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε)) {g : ℕ → ℝ}
    (hg : ∀ m ∈ Finset.Icc 1 (M + 1),
      |g m| ≤ B * ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ))) :
    |∑ m ∈ Finset.Icc 1 (M + 1), g m| ≤ 216 * Real.exp (1 / 2) * B * Real.exp (-σ / ε) := by
  have hcard : ((Finset.Icc 1 (M + 1)).card : ℝ) = (M : ℝ) + 1 := by
    rw [Nat.card_Icc]; push_cast; ring
  have hcube := add_one_cube_mul_exp_neg_le M
  calc |∑ m ∈ Finset.Icc 1 (M + 1), g m|
      ≤ ∑ m ∈ Finset.Icc 1 (M + 1), |g m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 (M + 1), B * ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) :=
        Finset.sum_le_sum hg
    _ = B * (((M : ℝ) + 1) ^ 3 * Real.exp (-(M : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ B * (216 * Real.exp (1 / 2) * Real.exp (-(M : ℝ) / 2)) := by gcongr
    _ ≤ B * (216 * Real.exp (1 / 2) * Real.exp (-σ / ε)) := by gcongr
    _ = 216 * Real.exp (1 / 2) * B * Real.exp (-σ / ε) := by ring

private lemma layer_prod_pow_split (a γstar γab κ ε Mr : ℝ) (m N : ℕ) :
    (a ^ 2 * ε * Real.exp 1 * γstar * (Mr + 1)) ^ (m - 1) *
      (4 * γab * ε * (Mr + 1) / (Real.exp 1 * κ)) ^ N =
      ((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (Mr + 1) ^ (m - 1)) *
        (ε ^ (m - 1) * ε ^ N) * γab ^ N *
        (4 * (Mr + 1) / (Real.exp 1 * κ)) ^ N := by
  have hp1 : (a ^ 2 * ε * Real.exp 1 * γstar * (Mr + 1)) ^ (m - 1) =
      ε ^ (m - 1) * (a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (Mr + 1) ^ (m - 1) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  have hfrac : 4 * γab * ε * (Mr + 1) / (Real.exp 1 * κ) =
      (γab * ε) * (4 * (Mr + 1) / (Real.exp 1 * κ)) := by ring
  have hp2 : (4 * γab * ε * (Mr + 1) / (Real.exp 1 * κ)) ^ N =
      γab ^ N * ε ^ N * (4 * (Mr + 1) / (Real.exp 1 * κ)) ^ N := by
    rw [hfrac, mul_pow, mul_pow]
  rw [hp1, hp2]; ring

private lemma layer_factor_m_le {a γstar γab κ ε : ℝ} {M m N : ℕ}
    (ha : 1 < a) (hγstar : 1 < γstar) (hγab : 0 < γab) (hκ : 0 < κ) (hε : 0 < ε)
    (hm1 : 1 ≤ m) (hm2 : m ≤ M + 1)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2 : 4 * γab * ε * ((M : ℝ) + 1) / (Real.exp 1 * κ) ≤ 1 / Real.exp 1) :
    ((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
        (ε ^ (m - 1) * ε ^ N) * γab ^ N * (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N ≤
      (1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hm_le : (m : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hm2
  have hpow_m : (m : ℝ) ^ (m - 1) ≤ ((M : ℝ) + 1) ^ (m - 1) :=
    pow_le_pow_left₀ (by positivity) hm_le (m - 1)
  have hr1 : (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (m - 1) ≤
      (1 / Real.exp 1) ^ (m - 1) := pow_le_pow_left₀ (by positivity) hM_cond1 (m - 1)
  have hr2 : (4 * γab * ε * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N ≤ (1 / Real.exp 1) ^ N :=
    pow_le_pow_left₀ (by positivity) hM_cond2 N
  have _ := hm1
  calc ((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
        (ε ^ (m - 1) * ε ^ N) * γab ^ N * (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N
      ≤ ((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * ((M : ℝ) + 1) ^ (m - 1)) *
          (ε ^ (m - 1) * ε ^ N) * γab ^ N * (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N := by
        gcongr
    _ = (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (m - 1) *
          (4 * γab * ε * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N := by
        rw [← layer_prod_pow_split]
    _ ≤ (1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N := by gcongr

/-! ### Section 2: Unified Operator Identity and Individual Term Bounds -/

private lemma layer_op_identity {α β v : ℝ → ℝ} {Cα γα : ℝ}
    (hα : IsAnalyticBoundOnI α Cα γα) (hv_cd : ContDiff ℝ ⊤ v)
    {W : ℕ → ℂ → ℂ} (hW0 : ∀ z : ℂ, W 0 z = 0)
    {s x₀ ε : ℝ} (hs2 : s ^ 2 = 1) (hε : 0 < ε) (M : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hv_der : ∀ n : ℕ, iteratedDeriv n v x =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (s / ε) ^ n * (iteratedDeriv n (W j) (((s * (x - x₀)) / ε : ℝ) : ℂ)).re)
    (hW1 : ∀ z : ℂ, iteratedDeriv 4 (W 1) z - (α x₀ : ℂ) * iteratedDeriv 2 (W 1) z = 0)
    (hWj : ∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
      iteratedDeriv 4 (W j) z - (α x₀ : ℂ) * iteratedDeriv 2 (W j) z =
        ∑ k ∈ Finset.Icc 1 j,
          ((s ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) : ℝ) : ℂ) *
            z ^ k * iteratedDeriv 2 (W (j - k)) z +
        ∑ k ∈ Finset.Icc 1 j,
          ((s ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ /
            ((k - 1).factorial : ℝ)) : ℝ) : ℂ) * z ^ (k - 1) * deriv (W (j - k)) z -
        ∑ k ∈ Finset.Icc 0 (j - 2),
          ((s ^ k * (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) : ℝ) : ℂ) *
            z ^ k * W (j - 2 - k) z) :
    let y := s * (x - x₀)
    let ytilde := y / ε
    FourthOrderOp ε α β v x =
      (∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (1 / ε) ^ 2 *
        (iteratedDeriv 2 (W m) (ytilde : ℂ)).re *
          (∑ k ∈ Finset.range (M + 2 - m), s ^ k *
            (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x)) +
      s * (∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (1 / ε) *
        (iteratedDeriv 1 (W m) (ytilde : ℂ)).re *
          (∑ l ∈ Finset.range (M + 1 - m), s ^ l *
            (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
            derivWithin α (Icc (0 : ℝ) 1) x)) +
      (∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (W m (ytilde : ℂ)).re *
        (β x - ∑ k ∈ Finset.range (M - m), s ^ k *
          (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k)) := by
  intro y ytilde
  have hnb : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hα_at : HasDerivAt α (derivWithin α (Icc (0 : ℝ) 1) x) x :=
    ((hα.contDiffOn.differentiableOn (by simp) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt hnb
  have hv1_diff : DifferentiableAt ℝ (iteratedDeriv 1 v) x :=
    hv_cd.differentiable_iteratedDeriv 1 (by simp) x
  have hv'_at : HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := by
    have h2 : iteratedDeriv 2 v x = deriv (iteratedDeriv 1 v) x :=
      congrFun iteratedDeriv_succ x
    have h1 : iteratedDeriv 1 v = deriv v := iteratedDeriv_one
    rw [h2, ← h1]
    exact hv1_diff.hasDerivAt
  have hop_eq : FourthOrderOp ε α β v x =
      ε ^ 2 * iteratedDeriv 4 v x -
        (derivWithin α (Icc (0 : ℝ) 1) x * iteratedDeriv 1 v x + α x * iteratedDeriv 2 v x) +
        β x * iteratedDeriv 0 v x := by
    rw [fourthOrderOp_def, (hα_at.fun_mul hv'_at).deriv, ← iteratedDeriv_one,
      iteratedDeriv_zero]
  have hs4 : (s / ε) ^ 4 = (1 / ε) ^ 4 := by
    rw [div_pow, div_pow, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, one_pow, one_pow]
  have hs2' : (s / ε) ^ 2 = (1 / ε) ^ 2 := by rw [div_pow, div_pow, hs2, one_pow]
  have hs1 : (s / ε) ^ 1 = s * (1 / ε) := by rw [pow_one, div_eq_mul_one_div]
  have hs0 : (s / ε) ^ 0 = 1 := pow_zero _
  have hv4_eq : ε ^ 2 * iteratedDeriv 4 v x =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (1 / ε) ^ 2 * (iteratedDeriv 4 (W j) (ytilde : ℂ)).re := by
    rw [hv_der 4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ytilde, y]
    rw [hs4]; field_simp [hε.ne']
  have hv2_eq : α x * iteratedDeriv 2 v x =
      α x * ∑ m ∈ Finset.Icc 1 (M + 1),
        ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re := by
    rw [hv_der 2]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [ytilde, y]; rw [hs2']
  have hv1_eq : derivWithin α (Icc (0 : ℝ) 1) x * iteratedDeriv 1 v x =
      s * derivWithin α (Icc (0 : ℝ) 1) x * ∑ m ∈ Finset.Icc 1 (M + 1),
        ε ^ m * (1 / ε) * (iteratedDeriv 1 (W m) (ytilde : ℂ)).re := by
    rw [hv_der 1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [ytilde, y]; rw [hs1]; ring
  have hv0_eq : β x * iteratedDeriv 0 v x =
      β x * ∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (W m (ytilde : ℂ)).re := by
    rw [hv_der 0]
    simp only [hs0, mul_one, iteratedDeriv_zero]
    rfl
  let cA : ℕ → ℝ := fun k ↦
    s ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ))
  let cA' : ℕ → ℝ := fun k ↦
    s ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / ((k - 1).factorial : ℝ))
  let cB : ℕ → ℝ := fun k ↦
    s ^ k * (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ))
  have hW0_d2 : iteratedDeriv 2 (W 0) (ytilde : ℂ) = 0 := by
    have hfun : W 0 = fun _ ↦ 0 := funext hW0
    rw [hfun]; simp
  have hW0_d1 : deriv (W 0) (ytilde : ℂ) = 0 := by
    have hfun : W 0 = fun _ ↦ 0 := funext hW0
    rw [hfun]; simp
  let termA : ℕ → ℕ → ℝ := fun k m ↦
    ε ^ m * (1 / ε) ^ 2 * (cA k * y ^ k) * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re
  let termB : ℕ → ℕ → ℝ := fun k m ↦
    ε ^ m * (1 / ε) * (cA' k * y ^ (k - 1)) * (deriv (W m) (ytilde : ℂ)).re
  let termC : ℕ → ℕ → ℝ := fun k m ↦
    ε ^ m * (cB k * y ^ k) * (W m (ytilde : ℂ)).re
  have hy_eq : y = ε * ytilde := by dsimp [ytilde]; field_simp [hε.ne']
  have hA_pow : ∀ k m : ℕ, 1 ≤ k →
      ε ^ (m + k) * (1 / ε) ^ 2 * (cA k * ytilde ^ k) = ε ^ m * (1 / ε) ^ 2 * (cA k * y ^ k) :=
    fun k m _ ↦ by
      rw [hy_eq, mul_pow, pow_add]; ring
  have hB_pow : ∀ k m : ℕ, 1 ≤ k →
      ε ^ (m + k) * (1 / ε) ^ 2 * (cA' k * ytilde ^ (k - 1)) =
        ε ^ m * (1 / ε) * (cA' k * y ^ (k - 1)) := fun k m hk ↦ by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, hy_eq, mul_pow, pow_add, pow_add, pow_one]
    field_simp [hε.ne']
  have hC_pow : ∀ k m : ℕ,
      ε ^ (m + 2 + k) * (1 / ε) ^ 2 * (cB k * ytilde ^ k) = ε ^ m * (cB k * y ^ k) :=
    fun k m ↦ by
      rw [hy_eq, mul_pow, pow_add, pow_add]
      field_simp [hε.ne']
  have hdiff_sum :
      ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (1 / ε) ^ 2 *
        ((iteratedDeriv 4 (W j) (ytilde : ℂ)).re -
          α x₀ * (iteratedDeriv 2 (W j) (ytilde : ℂ)).re) =
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 (M + 1 - m), termA k m) +
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 (M + 1 - m), termB k m) -
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.range (M - m), termC k m) := by
    have hIcc1 : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hj1 : (iteratedDeriv 4 (W 1) (ytilde : ℂ)).re -
        α x₀ * (iteratedDeriv 2 (W 1) (ytilde : ℂ)).re = 0 := by
      have := congrArg Complex.re (hW1 (ytilde : ℂ))
      simpa [Complex.sub_re, complex_ofReal_mul_re] using this
    conv_lhs => rw [hIcc1, Finset.sum_insert (by simp), hj1, mul_zero, zero_add]
    have hterm2 : ∀ j ∈ Finset.Icc 2 (M + 1),
        ε ^ j * (1 / ε) ^ 2 * ((iteratedDeriv 4 (W j) (ytilde : ℂ)).re -
          α x₀ * (iteratedDeriv 2 (W j) (ytilde : ℂ)).re) =
        (∑ k ∈ Finset.Icc 1 j,
          ε ^ j * (1 / ε) ^ 2 * (cA k * ytilde ^ k) *
            (iteratedDeriv 2 (W (j - k)) (ytilde : ℂ)).re) +
        (∑ k ∈ Finset.Icc 1 j,
          ε ^ j * (1 / ε) ^ 2 * (cA' k * ytilde ^ (k - 1)) *
            (deriv (W (j - k)) (ytilde : ℂ)).re) -
        (∑ k ∈ Finset.Icc 0 (j - 2),
          ε ^ j * (1 / ε) ^ 2 * (cB k * ytilde ^ k) *
            (W (j - 2 - k) (ytilde : ℂ)).re) := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hre := congrArg Complex.re (hWj j hj2 (ytilde : ℂ))
      rw [Complex.sub_re, complex_ofReal_mul_re] at hre
      rw [hre, Complex.sub_re, Complex.add_re, complex_re_sum, complex_re_sum, complex_re_sum,
        mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcast : ((cA k * ytilde ^ k : ℝ) : ℂ) =
              ((s ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ /
                (k.factorial : ℝ)) : ℝ) : ℂ) * (ytilde : ℂ) ^ k := by
            dsimp only [cA]; rw [Complex.ofReal_mul, Complex.ofReal_pow]
          rw [← hcast, complex_ofReal_mul_re]; ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcast : ((cA' k * ytilde ^ (k - 1) : ℝ) : ℂ) =
              ((s ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ /
                ((k - 1).factorial : ℝ)) : ℝ) : ℂ) * (ytilde : ℂ) ^ (k - 1) := by
            dsimp only [cA']; rw [Complex.ofReal_mul, Complex.ofReal_pow]
          rw [← hcast, complex_ofReal_mul_re]; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcast : ((cB k * ytilde ^ k : ℝ) : ℂ) =
            ((s ^ k * (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ /
              (k.factorial : ℝ)) : ℝ) : ℂ) * (ytilde : ℂ) ^ k := by
          dsimp only [cB]; rw [Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← hcast, complex_ofReal_mul_re]; ring
    rw [Finset.sum_congr rfl hterm2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA_eq : ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 1 j,
        ε ^ j * (1 / ε) ^ 2 * (cA k * ytilde ^ k) *
          (iteratedDeriv 2 (W (j - k)) (ytilde : ℂ)).re =
        ∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 (M + 1 - m), termA k m := by
      have hshift : ∀ j ∈ Finset.Icc 2 (M + 1), ∀ k ∈ Finset.Icc 1 j,
          ε ^ j * (1 / ε) ^ 2 * (cA k * ytilde ^ k) *
            (iteratedDeriv 2 (W (j - k)) (ytilde : ℂ)).re = termA k (j - k) := by
        intro j hj k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hjk : k ≤ j := (Finset.mem_Icc.mp hk).2
        dsimp [termA]
        rw [← hA_pow k (j - k) hk1, show (j - k) + k = j by omega]
      have hcong : ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 1 j,
          ε ^ j * (1 / ε) ^ 2 * (cA k * ytilde ^ k) *
            (iteratedDeriv 2 (W (j - k)) (ytilde : ℂ)).re =
          ∑ j ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 j, termA k (j - k) := by
        rw [hIcc1, Finset.sum_insert (by simp)]
        have h1 : ∑ k ∈ Finset.Icc 1 1, termA k (1 - k) = 0 := by
          simp [termA, hW0_d2]
        rw [h1, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl (hshift j hj)
      rw [hcong]
      exact sum_Icc_sub_swap (M + 1) termA fun k ↦ by simp [termA, hW0_d2]
    have hB_eq : ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 1 j,
        ε ^ j * (1 / ε) ^ 2 * (cA' k * ytilde ^ (k - 1)) *
          (deriv (W (j - k)) (ytilde : ℂ)).re =
        ∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 (M + 1 - m), termB k m := by
      have hshift : ∀ j ∈ Finset.Icc 2 (M + 1), ∀ k ∈ Finset.Icc 1 j,
          ε ^ j * (1 / ε) ^ 2 * (cA' k * ytilde ^ (k - 1)) *
            (deriv (W (j - k)) (ytilde : ℂ)).re = termB k (j - k) := by
        intro j hj k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hjk : k ≤ j := (Finset.mem_Icc.mp hk).2
        dsimp [termB]
        rw [← hB_pow k (j - k) hk1, show (j - k) + k = j by omega]
      have hcong : ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 1 j,
          ε ^ j * (1 / ε) ^ 2 * (cA' k * ytilde ^ (k - 1)) *
            (deriv (W (j - k)) (ytilde : ℂ)).re =
          ∑ j ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 j, termB k (j - k) := by
        rw [hIcc1, Finset.sum_insert (by simp)]
        have h1 : ∑ k ∈ Finset.Icc 1 1, termB k (1 - k) = 0 := by
          simp [termB, hW0_d1]
        rw [h1, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl (hshift j hj)
      rw [hcong]
      exact sum_Icc_sub_swap (M + 1) termB fun k ↦ by simp [termB, hW0_d1]
    have hC_eq : ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 0 (j - 2),
        ε ^ j * (1 / ε) ^ 2 * (cB k * ytilde ^ k) *
          (W (j - 2 - k) (ytilde : ℂ)).re =
        ∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.range (M - m), termC k m := by
      have hcong : ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 0 (j - 2),
          ε ^ j * (1 / ε) ^ 2 * (cB k * ytilde ^ k) *
            (W (j - 2 - k) (ytilde : ℂ)).re =
          ∑ j ∈ Finset.Icc 2 (M + 1), ∑ k ∈ Finset.Icc 0 (j - 2), termC k (j - 2 - k) := by
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : k ≤ j - 2 := (Finset.mem_Icc.mp hk).2
        dsimp [termC]
        rw [← hC_pow k (j - 2 - k), show (j - 2 - k) + 2 + k = j by omega]
      rw [hcong]
      exact sum_Icc_sub_two_swap M termC fun k ↦ by simp [termC, hW0]
    rw [hA_eq, hB_eq, hC_eq]
  have hS1 : (∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 (M + 1 - m), termA k m) +
      (α x₀ * ∑ m ∈ Finset.Icc 1 (M + 1),
        ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re - α x *
        ∑ m ∈ Finset.Icc 1 (M + 1),
          ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re) =
      ∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (1 / ε) ^ 2 *
        (iteratedDeriv 2 (W m) (ytilde : ℂ)).re *
          (∑ k ∈ Finset.range (M + 2 - m), cA k * y ^ k - α x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ M + 1 := (Finset.mem_Icc.mp hm).2
    have hsplit : ∑ k ∈ Finset.range (M + 2 - m), cA k * y ^ k =
        cA 0 * y ^ 0 + ∑ k ∈ Finset.Icc 1 (M + 1 - m), cA k * y ^ k := by
      rw [show M + 2 - m = (M + 1 - m) + 1 by omega, Finset.sum_range_succ',
        sum_Icc_one_eq_sum_range]
      ring
    have hcA0 : cA 0 * y ^ 0 = α x₀ := by simp [cA]
    have hsumA : ∑ k ∈ Finset.Icc 1 (M + 1 - m), termA k m =
        ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re *
          ∑ k ∈ Finset.Icc 1 (M + 1 - m), cA k * y ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [termA]; ring
    rw [hsplit, hcA0, hsumA]; ring
  have hS2 : (∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.Icc 1 (M + 1 - m), termB k m) -
      s * derivWithin α (Icc (0 : ℝ) 1) x * ∑ m ∈ Finset.Icc 1 (M + 1),
        ε ^ m * (1 / ε) * (iteratedDeriv 1 (W m) (ytilde : ℂ)).re =
      s * ∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (1 / ε) *
        (iteratedDeriv 1 (W m) (ytilde : ℂ)).re *
          (∑ l ∈ Finset.range (M + 1 - m), s ^ l *
            (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
            derivWithin α (Icc (0 : ℝ) 1) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsumB : ∑ k ∈ Finset.Icc 1 (M + 1 - m), termB k m =
        s * (ε ^ m * (1 / ε) * (iteratedDeriv 1 (W m) (ytilde : ℂ)).re *
          ∑ l ∈ Finset.range (M + 1 - m), s ^ l *
            (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) *
              y ^ l) := by
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [termB, cA']
      rw [iteratedDeriv_one, pow_succ']
      ring
    rw [hsumB]; ring
  have hS3 : β x * ∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (W m (ytilde : ℂ)).re -
      ∑ m ∈ Finset.Icc 1 (M + 1), ∑ k ∈ Finset.range (M - m), termC k m =
      ∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (W m (ytilde : ℂ)).re *
        (β x - ∑ k ∈ Finset.range (M - m), cB k * y ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsumC : ∑ k ∈ Finset.range (M - m), termC k m =
        ε ^ m * (W m (ytilde : ℂ)).re * ∑ k ∈ Finset.range (M - m), cB k * y ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [termC]; ring
    rw [hsumC]; ring
  have hadd_eq : (∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (1 / ε) ^ 2 *
      ((iteratedDeriv 4 (W j) (ytilde : ℂ)).re -
        α x₀ * (iteratedDeriv 2 (W j) (ytilde : ℂ)).re)) +
      α x₀ * ∑ m ∈ Finset.Icc 1 (M + 1),
        ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (1 / ε) ^ 2 * (iteratedDeriv 4 (W j) (ytilde : ℂ)).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hop_eq, hv4_eq, hv2_eq, hv1_eq, hv0_eq]
  linarith [hadd_eq, hdiff_sum, hS1, hS2, hS3]

private lemma layer_S1_bound {α : ℝ → ℝ} {Cα γα γβ a γstar Cbl Kbl κ ε σ : ℝ} {M : ℕ}
    (ha : 1 < a) (hγstar : 1 < γstar) (hCα : 0 < Cα) (hγα : 0 < γα)
    (hCbl : 0 < Cbl) (hKbl : 0 < Kbl) (hκ : 0 < κ) (hε : 0 < ε)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2 : 4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κ) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε))
    {W : ℕ → ℂ → ℂ} {s x₀ x y : ℝ} (hy : 0 < y)
    (hW_bd : ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv 2 (W j) (x : ℂ)‖ ≤
        Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κ / 2) * x))
    (htay : ∀ N : ℕ, |∑ k ∈ Finset.range N, s ^ k *
        (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x| ≤
      Cα * γα ^ N * ((N.factorial : ℝ) / ((N - 1).factorial : ℝ)) * y ^ N) :
    let ytilde := y / ε
    |∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (1 / ε) ^ 2 *
        (iteratedDeriv 2 (W m) (ytilde : ℂ)).re *
          (∑ k ∈ Finset.range (M + 2 - m), s ^ k *
            (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x)| ≤
      216 * Real.exp (1 / 2) * Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα *
        (4 * max γα γβ / (Real.exp 1 * κ)) * Real.exp (-σ / ε) := by
  intro ytilde
  have hy_tilde : 0 < ytilde := div_pos hy hε
  have hγab_pos : 0 < max γα γβ := lt_of_lt_of_le hγα (le_max_left _ _)
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hterm : ∀ m ∈ Finset.Icc 1 (M + 1),
      |ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re *
        (∑ k ∈ Finset.range (M + 2 - m), s ^ k *
          (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x)| ≤
      (Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα *
        (4 * max γα γβ / (Real.exp 1 * κ))) * ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ M + 1 := (Finset.mem_Icc.mp hm).2
    let N : ℕ := M + 2 - m
    let N' : ℕ := M + 1 - m
    have hN_le : N ≤ M + 1 := by omega
    have hN_eq : N = N' + 1 := by omega
    have hW_m : |(iteratedDeriv 2 (W m) (ytilde : ℂ)).re| ≤
        Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) ^ m * (m : ℝ) ^ (m - 1) *
          Real.exp (-κ * ytilde / 4) :=
      ((Complex.abs_re_le_norm _).trans (hW_bd m hm1 ytilde hy_tilde.le)).trans
        (mul_le_mul_of_nonneg_left (exp_neg_half_mul_le_quarter hκ hy_tilde) (by positivity))
    have hT_m : |∑ k ∈ Finset.range N, s ^ k *
          (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x| ≤
        Cα * (max γα γβ) ^ N * ((M : ℝ) + 1) * (ε * ytilde) ^ N := by
      refine (htay N).trans ?_
      rw [show y = ε * ytilde by dsimp [ytilde]; field_simp [hε.ne']]
      have hγα_le : γα ^ N ≤ (max γα γβ) ^ N := pow_le_pow_left₀ hγα.le (le_max_left _ _) N
      have hfac := nat_div_sub_factorial_le hN_le
      gcongr
    have hmxo : ytilde ^ N * Real.exp (-κ * ytilde / 4) ≤
        (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N :=
      (prop_MXO_ineq2 hκ hy_tilde N).trans (pow_le_pow_left₀ (by positivity)
        (by gcongr; exact_mod_cast hN_le) N)
    have heps_eq : ε ^ m * (1 / ε) ^ 2 * ε ^ N = ε ^ (m - 1) * ε ^ N' := by
      rw [show ε ^ m = ε ^ (m - 1) * ε by rw [← pow_succ, Nat.sub_add_cancel hm1],
        show ε ^ N = ε * ε ^ N' by rw [hN_eq, pow_succ']]
      field_simp [hε.ne']
    have ha_split : (a ^ 2 * Real.exp 1 * γstar) ^ m =
        (a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have hfac_m := layer_factor_m_le (N := N') ha hγstar hγab_pos hκ hε hm1 hm2 hM_cond1 hM_cond2
    have hexp_M : (1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N' = Real.exp (-(M : ℝ)) := by
      rw [← pow_add, show (m - 1) + N' = M by omega,
        div_pow, one_pow, ← Real.exp_nat_mul, mul_one, one_div, Real.exp_neg]
    calc |ε ^ m * (1 / ε) ^ 2 * (iteratedDeriv 2 (W m) (ytilde : ℂ)).re *
            (∑ k ∈ Finset.range N, s ^ k *
              (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x)|
        = ε ^ m * (1 / ε) ^ 2 * |(iteratedDeriv 2 (W m) (ytilde : ℂ)).re| *
            |∑ k ∈ Finset.range N, s ^ k *
              (iteratedDerivWithin k α (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k - α x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ε ^ m * (1 / ε) ^ 2 *
            (Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) ^ m * (m : ℝ) ^ (m - 1) *
              Real.exp (-κ * ytilde / 4)) *
            (Cα * (max γα γβ) ^ N * ((M : ℝ) + 1) * (ε * ytilde) ^ N) := by gcongr
      _ = Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα * ((M : ℝ) + 1) *
            ((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
            (ε ^ m * (1 / ε) ^ 2 * ε ^ N) * (max γα γβ) ^ N *
            (ytilde ^ N * Real.exp (-κ * ytilde / 4)) := by
          rw [ha_split, mul_pow ε ytilde N]; ring
      _ ≤ Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα * ((M : ℝ) + 1) *
            ((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
            (ε ^ (m - 1) * ε ^ N') * (max γα γβ) ^ N *
            (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N := by
          rw [heps_eq]; gcongr
      _ = Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα *
            (4 * max γα γβ / (Real.exp 1 * κ)) * ((M : ℝ) + 1) ^ 2 *
            (((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
              (ε ^ (m - 1) * ε ^ N') * (max γα γβ) ^ N' *
              (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N') := by
          rw [hN_eq, pow_succ (max γα γβ), pow_succ (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ))]
          ring
      _ ≤ (Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα *
            (4 * max γα γβ / (Real.exp 1 * κ))) * ((M : ℝ) + 1) ^ 2 *
            ((1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N') := by gcongr
      _ = (Cbl * Kbl ^ 2 * (a ^ 2 * Real.exp 1 * γstar) * Cα *
            (4 * max γα γβ / (Real.exp 1 * κ))) * ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) := by
          rw [hexp_M]
  exact (layer_tail_sum_le (by positivity) hσ_M hterm).trans_eq (by ring)

private lemma layer_S2_bound {α : ℝ → ℝ} {Cα γα γβ a γstar Cbl Kbl κ ε σ : ℝ} {M : ℕ}
    (ha : 1 < a) (hγstar : 1 < γstar) (hCα : 0 < Cα) (hγα : 0 < γα)
    (hCbl : 0 < Cbl) (hKbl : 0 < Kbl) (hκ : 0 < κ) (hε : 0 < ε)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2 : 4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κ) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε))
    {W : ℕ → ℂ → ℂ} {s x₀ x y : ℝ} (hs2 : s ^ 2 = 1) (hy : 0 < y)
    (hW_bd : ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv 1 (W j) (x : ℂ)‖ ≤
        Cbl * Kbl ^ 1 * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κ / 2) * x))
    (htay : ∀ N : ℕ, |∑ l ∈ Finset.range N, s ^ l *
        (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
        derivWithin α (Icc (0 : ℝ) 1) x| ≤
      Cα * γα ^ (N + 1) * (((N + 1).factorial : ℝ) / ((N - 1).factorial : ℝ)) * y ^ N) :
    let ytilde := y / ε
    |s * ∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (1 / ε) *
        (iteratedDeriv 1 (W m) (ytilde : ℂ)).re *
          (∑ l ∈ Finset.range (M + 1 - m), s ^ l *
            (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
            derivWithin α (Icc (0 : ℝ) 1) x)| ≤
      216 * Real.exp (1 / 2) * Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) * Cα *
        max γα γβ * Real.exp (-σ / ε) := by
  intro ytilde
  have hs_abs : |s| = 1 :=
    (sq_eq_one_iff.mp (by rw [sq_abs, hs2])).resolve_right (by linarith [abs_nonneg s])
  have hy_tilde : 0 < ytilde := div_pos hy hε
  have hγab_pos : 0 < max γα γβ := lt_of_lt_of_le hγα (le_max_left _ _)
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hterm : ∀ m ∈ Finset.Icc 1 (M + 1),
      |ε ^ m * (1 / ε) * (iteratedDeriv 1 (W m) (ytilde : ℂ)).re *
        (∑ l ∈ Finset.range (M + 1 - m), s ^ l *
          (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
          derivWithin α (Icc (0 : ℝ) 1) x)| ≤
      (Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) * Cα * max γα γβ) *
        ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ M + 1 := (Finset.mem_Icc.mp hm).2
    let N : ℕ := M + 1 - m
    have hN_le : N ≤ M := by omega
    have hW_m : |(iteratedDeriv 1 (W m) (ytilde : ℂ)).re| ≤
        Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) ^ m * (m : ℝ) ^ (m - 1) *
          Real.exp (-κ * ytilde / 4) := by
      have h0 := (Complex.abs_re_le_norm _).trans (hW_bd m hm1 ytilde hy_tilde.le)
      rw [pow_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (exp_neg_half_mul_le_quarter hκ hy_tilde)
        (by positivity))
    have hT_m : |∑ l ∈ Finset.range N, s ^ l *
          (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
          derivWithin α (Icc (0 : ℝ) 1) x| ≤
        Cα * max γα γβ * (max γα γβ) ^ N * ((M : ℝ) + 1) ^ 2 * (ε * ytilde) ^ N := by
      refine (htay N).trans ?_
      rw [show y = ε * ytilde by dsimp [ytilde]; field_simp [hε.ne'], pow_succ']
      have hγα_le1 : γα ≤ max γα γβ := le_max_left _ _
      have hγα_leN : γα ^ N ≤ (max γα γβ) ^ N := pow_le_pow_left₀ hγα.le hγα_le1 N
      have hfac := nat_succ_div_sub_factorial_le hN_le
      calc Cα * (γα * γα ^ N) * (((N + 1).factorial : ℝ) / ((N - 1).factorial : ℝ)) *
            (ε * ytilde) ^ N
          ≤ Cα * (max γα γβ * (max γα γβ) ^ N) * ((M : ℝ) + 1) ^ 2 * (ε * ytilde) ^ N := by gcongr
        _ = _ := by ring
    have hmxo : ytilde ^ N * Real.exp (-κ * ytilde / 4) ≤
        (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N :=
      (prop_MXO_ineq2 hκ hy_tilde N).trans (pow_le_pow_left₀ (by positivity)
        (by gcongr; exact_mod_cast (by omega : N ≤ M + 1)) N)
    have heps_eq : ε ^ m * (1 / ε) * ε ^ N = ε ^ (m - 1) * ε ^ N := by
      rw [show ε ^ m = ε ^ (m - 1) * ε by rw [← pow_succ, Nat.sub_add_cancel hm1]]
      field_simp [hε.ne']
    have ha_split : (a ^ 2 * Real.exp 1 * γstar) ^ m =
        (a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have hfac_m := layer_factor_m_le (N := N) ha hγstar hγab_pos hκ hε hm1 hm2 hM_cond1 hM_cond2
    have hexp_M : (1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N = Real.exp (-(M : ℝ)) := by
      rw [← pow_add, show (m - 1) + N = M by omega,
        div_pow, one_pow, ← Real.exp_nat_mul, mul_one, one_div, Real.exp_neg]
    calc |ε ^ m * (1 / ε) * (iteratedDeriv 1 (W m) (ytilde : ℂ)).re *
            (∑ l ∈ Finset.range N, s ^ l *
              (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
              derivWithin α (Icc (0 : ℝ) 1) x)|
        = ε ^ m * (1 / ε) * |(iteratedDeriv 1 (W m) (ytilde : ℂ)).re| *
            |∑ l ∈ Finset.range N, s ^ l *
              (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) x₀ / (l.factorial : ℝ)) * y ^ l -
              derivWithin α (Icc (0 : ℝ) 1) x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ε ^ m * (1 / ε) *
            (Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) ^ m * (m : ℝ) ^ (m - 1) *
              Real.exp (-κ * ytilde / 4)) *
            (Cα * max γα γβ * (max γα γβ) ^ N * ((M : ℝ) + 1) ^ 2 * (ε * ytilde) ^ N) := by
          gcongr
      _ = (Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) * Cα * max γα γβ) * ((M : ℝ) + 1) ^ 2 *
            (((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
              (ε ^ m * (1 / ε) * ε ^ N) * (max γα γβ) ^ N *
              (ytilde ^ N * Real.exp (-κ * ytilde / 4))) := by
          rw [ha_split, mul_pow ε ytilde N]; ring
      _ ≤ (Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) * Cα * max γα γβ) * ((M : ℝ) + 1) ^ 2 *
            (((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
              (ε ^ (m - 1) * ε ^ N) * (max γα γβ) ^ N *
              (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N) := by
          rw [heps_eq]; gcongr
      _ ≤ (Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) * Cα * max γα γβ) * ((M : ℝ) + 1) ^ 2 *
            ((1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N) := by gcongr
      _ = (Cbl * Kbl * (a ^ 2 * Real.exp 1 * γstar) * Cα * max γα γβ) *
            ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) := by rw [hexp_M]
  rw [abs_mul, hs_abs, one_mul]
  exact (layer_tail_sum_le (by positivity) hσ_M hterm).trans_eq (by ring)

private lemma layer_S3_bound {β : ℝ → ℝ} {Cβ γα γβ a γstar Cbl κ ε σ : ℝ} {M : ℕ}
    (ha : 1 < a) (hγstar : 1 < γstar) (hCβ : 0 < Cβ) (hγα : 0 < γα) (hγβ : 0 < γβ)
    (hCbl : 0 < Cbl) (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM_ge : 1 ≤ M)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2 : 4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κ) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε))
    {W : ℕ → ℂ → ℂ} {s x₀ x y : ℝ} (hy : 0 < y)
    (hW_bd : ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv 0 (W j) (x : ℂ)‖ ≤
        Cbl * (1 : ℝ) ^ 0 * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κ / 2) * x))
    (htay : ∀ N : ℕ, |β x - ∑ k ∈ Finset.range N, s ^ k *
        (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k| ≤
      Cβ * γβ ^ N * ((N.factorial : ℝ) / ((N - 1).factorial : ℝ)) * y ^ N) :
    let ytilde := y / ε
    |∑ m ∈ Finset.Icc 1 (M + 1), ε ^ m * (W m (ytilde : ℂ)).re *
        (β x - ∑ k ∈ Finset.range (M - m), s ^ k *
          (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k)| ≤
      216 * Real.exp (1 / 2) * Real.exp 1 * Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ *
        Real.exp (-σ / ε) := by
  intro ytilde
  have hy_tilde : 0 < ytilde := div_pos hy hε
  have hγab_pos : 0 < max γα γβ := lt_of_lt_of_le hγα (le_max_left _ _)
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have h1_div_e_le : 1 / Real.exp 1 ≤ 1 :=
    div_le_one (Real.exp_pos 1) |>.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hterm : ∀ m ∈ Finset.Icc 1 (M + 1),
      |ε ^ m * (W m (ytilde : ℂ)).re *
        (β x - ∑ k ∈ Finset.range (M - m), s ^ k *
          (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k)| ≤
      (Real.exp 1 * Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ) *
        ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ M + 1 := (Finset.mem_Icc.mp hm).2
    let N : ℕ := M - m
    have hN_le : N ≤ M + 1 := by omega
    have hW_m : |(W m (ytilde : ℂ)).re| ≤
        Cbl * (a ^ 2 * Real.exp 1 * γstar) ^ m * (m : ℝ) ^ (m - 1) *
          Real.exp (-κ * ytilde / 4) := by
      have h0 := (Complex.abs_re_le_norm _).trans (hW_bd m hm1 ytilde hy_tilde.le)
      simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (exp_neg_half_mul_le_quarter hκ hy_tilde)
        (by positivity))
    have hT_m : |β x - ∑ k ∈ Finset.range N, s ^ k *
          (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k| ≤
        Cβ * (max γα γβ) ^ N * ((M : ℝ) + 1) * (ε * ytilde) ^ N := by
      refine (htay N).trans ?_
      rw [show y = ε * ytilde by dsimp [ytilde]; field_simp [hε.ne']]
      have hγβ_le : γβ ^ N ≤ (max γα γβ) ^ N := pow_le_pow_left₀ hγβ.le (le_max_right _ _) N
      have hfac := nat_div_sub_factorial_le hN_le
      gcongr
    have hmxo : ytilde ^ N * Real.exp (-κ * ytilde / 4) ≤
        (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N :=
      (prop_MXO_ineq2 hκ hy_tilde N).trans (pow_le_pow_left₀ (by positivity)
        (by gcongr; exact_mod_cast hN_le) N)
    have heps_le : ε ^ m * ε ^ N ≤ ε ^ (m - 1) * ε ^ N := by
      rw [show ε ^ m = ε ^ (m - 1) * ε by rw [← pow_succ, Nat.sub_add_cancel hm1]]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hε1) (by positivity)
    have ha_split : (a ^ 2 * Real.exp 1 * γstar) ^ m =
        (a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have hfac_m := layer_factor_m_le (N := N) ha hγstar hγab_pos hκ hε hm1 hm2 hM_cond1 hM_cond2
    have hexp_M : (1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N ≤
        Real.exp 1 * Real.exp (-(M : ℝ)) := by
      rw [← pow_add]
      have hpow_le : (1 / Real.exp 1) ^ ((m - 1) + N) ≤ (1 / Real.exp 1) ^ (M - 1) :=
        pow_le_pow_of_le_one (by positivity) h1_div_e_le (by omega)
      refine hpow_le.trans_eq ?_
      rw [show Real.exp (-(M : ℝ)) = (1 / Real.exp 1) ^ M by
          rw [div_pow, one_pow, ← Real.exp_nat_mul, mul_one, one_div, Real.exp_neg]]
      conv_rhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      field_simp [(Real.exp_pos 1).ne']
    calc |ε ^ m * (W m (ytilde : ℂ)).re *
            (β x - ∑ k ∈ Finset.range N, s ^ k *
              (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k)|
        = ε ^ m * |(W m (ytilde : ℂ)).re| *
            |β x - ∑ k ∈ Finset.range N, s ^ k *
              (iteratedDerivWithin k β (Icc (0 : ℝ) 1) x₀ / (k.factorial : ℝ)) * y ^ k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ε ^ m *
            (Cbl * (a ^ 2 * Real.exp 1 * γstar) ^ m * (m : ℝ) ^ (m - 1) *
              Real.exp (-κ * ytilde / 4)) *
            (Cβ * (max γα γβ) ^ N * ((M : ℝ) + 1) * (ε * ytilde) ^ N) := by gcongr
      _ = Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ * ((M : ℝ) + 1) *
            (((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
              (ε ^ m * ε ^ N) * (max γα γβ) ^ N * (ytilde ^ N * Real.exp (-κ * ytilde / 4))) := by
          rw [ha_split, mul_pow ε ytilde N]; ring
      _ ≤ Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ * ((M : ℝ) + 1) *
            (((a ^ 2 * Real.exp 1 * γstar) ^ (m - 1) * (m : ℝ) ^ (m - 1)) *
              (ε ^ (m - 1) * ε ^ N) * (max γα γβ) ^ N *
              (4 * ((M : ℝ) + 1) / (Real.exp 1 * κ)) ^ N) := by gcongr
      _ ≤ Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ * ((M : ℝ) + 1) *
            ((1 / Real.exp 1) ^ (m - 1) * (1 / Real.exp 1) ^ N) := by gcongr
      _ ≤ Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ * ((M : ℝ) + 1) *
            (Real.exp 1 * Real.exp (-(M : ℝ))) := by gcongr
      _ ≤ (Real.exp 1 * Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ) *
            ((M : ℝ) + 1) ^ 2 * Real.exp (-(M : ℝ)) := by
          have hsq : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
          nlinarith [show 0 ≤ Real.exp 1 * Cbl * (a ^ 2 * Real.exp 1 * γstar) * Cβ *
            Real.exp (-(M : ℝ)) by positivity]
  exact (layer_tail_sum_le (by positivity) hσ_M hterm).trans_eq (by ring)

/-! ### Section 3: Left and Right Boundary-Layer Residual Theorems -/

/-- Uniform interior exponential bound on $|L_\varepsilon(\tilde{u}_M^{BL})(x)|$
for $x \in (0, 1)$. -/
theorem leftLayer_residual_bound {α β f : ℝ → ℝ} {Cα γα Cβ γβ a γstar Cbl_L Kbl_L : ℝ}
    {U : ℕ → ℝ → ℝ} {Utilde Uhat : ℕ → ℂ → ℂ} {ε σ : ℝ} {M : ℕ}
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (ha : 1 < a) (hγstar : 1 < γstar) (hCbl : 0 < Cbl_L) (hKbl : 0 < Kbl_L)
    (hα0 : 0 < α 0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM_ge : 1 ≤ M)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2 :
      4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * Real.sqrt (α 0)) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε))
    (htriple : IsAsymptoticTriple α β f U Utilde Uhat)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0)
    (hUt_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Utilde j) (x : ℂ)‖ ≤
        Cbl_L * Kbl_L ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(Real.sqrt (α 0) / 2) * x))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |FourthOrderOp ε α β (leftLayerExpansion Utilde M ε) x| ≤
      216 * Real.exp (1 / 2) * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) *
        (Kbl_L ^ 2 * Cα * (4 * max γα γβ / (Real.exp 1 * Real.sqrt (α 0))) +
          Kbl_L * Cα * max γα γβ + Real.exp 1 * Cβ) * Real.exp (-σ / ε) := by
  have htr := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  rcases htr with ⟨_, hUt_diff, _, _, _, _, hUt0, _, hUt1, hUtj, _⟩
  have hv_cd : ContDiff ℝ ⊤ (leftLayerExpansion Utilde M ε) :=
    leftLayerExpansion_contDiff hUt_diff M ε
  have hv_der : ∀ n : ℕ, iteratedDeriv n (leftLayerExpansion Utilde M ε) x =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * ((1 : ℝ) / ε) ^ n *
          (iteratedDeriv n (Utilde j) ((((1 : ℝ) * (x - 0)) / ε : ℝ) : ℂ)).re := fun n ↦ by
    simpa [sub_zero, one_mul] using
      leftLayerExpansion_iteratedDeriv hUt_diff hUt0 hreal M ε n x
  have hWj : ∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
      iteratedDeriv 4 (Utilde j) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde j) z =
        ∑ k ∈ Finset.Icc 1 j,
          (((1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 0 /
            (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k * iteratedDeriv 2 (Utilde (j - k)) z +
        ∑ k ∈ Finset.Icc 1 j,
          (((1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 0 /
            ((k - 1).factorial : ℝ)) : ℝ) : ℂ) * z ^ (k - 1) * deriv (Utilde (j - k)) z -
        ∑ k ∈ Finset.Icc 0 (j - 2),
          (((1 : ℝ) ^ k * (iteratedDerivWithin k β (Icc (0 : ℝ) 1) 0 /
            (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k * Utilde (j - 2 - k) z := by
    intro j hj z
    rw [hUtj j hj z, leftLayerRHS_def]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [leftTaylorAlpha_def]; simp only [one_pow, one_mul]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [show leftTaylorAlpha α k = fun w : ℂ ↦
            ((iteratedDerivWithin k α (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k from
          funext fun w ↦ leftTaylorAlpha_def α k w]
        rw [deriv_scaled_monomial _ k (Finset.mem_Icc.mp hk).1 z]
        simp only [one_pow, one_mul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [leftTaylorBeta_def]; simp only [one_pow, one_mul]
  have hid := layer_op_identity hα hv_cd hUt0 (s := 1) (x₀ := 0) (by norm_num) hε M hx hv_der
    hUt1 hWj
  simp only [sub_zero, one_mul] at hid
  have hκ_pos : 0 < Real.sqrt (α 0) := Real.sqrt_pos.mpr hα0
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hα'_cd : ContDiffOn ℝ ⊤ (derivWithin α (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hα.contDiffOn.derivWithin hs le_top
  have htay_α : ∀ N : ℕ, |∑ k ∈ Finset.range N, (1 : ℝ) ^ k *
      (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ)) * x ^ k - α x| ≤
      Cα * γα ^ N * ((N.factorial : ℝ) / ((N - 1).factorial : ℝ)) * x ^ N := fun N ↦ by
    rw [abs_sub_comm]
    have hrem := taylor_remainder_Icc_left_of_bound hα.contDiffOn (hα.bound N) hx_icc
    refine le_trans ?_ (hrem.trans_eq (by ring))
    exact le_of_eq (congrArg abs (congrArg (α x - ·)
      (Finset.sum_congr rfl fun k _ ↦ by simp)))
  have htay_α' : ∀ N : ℕ, |∑ l ∈ Finset.range N, (1 : ℝ) ^ l *
      (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) 0 / (l.factorial : ℝ)) * x ^ l -
      derivWithin α (Icc (0 : ℝ) 1) x| ≤
      Cα * γα ^ (N + 1) * (((N + 1).factorial : ℝ) / ((N - 1).factorial : ℝ)) * x ^ N := by
    intro N
    rw [abs_sub_comm]
    have hbd_N : supNormI (iteratedDerivWithin N (derivWithin α (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)) ≤
        Cα * γα ^ (N + 1) * ((N + 1).factorial : ℝ) := by
      rw [← iteratedDerivWithin_succ']
      exact hα.bound (N + 1)
    have hrem := taylor_remainder_Icc_left_of_bound hα'_cd hbd_N hx_icc
    refine le_trans ?_ (hrem.trans_eq (by ring))
    refine le_of_eq (congrArg abs (congrArg (derivWithin α (Icc (0 : ℝ) 1) x - ·) ?_))
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← iteratedDerivWithin_succ']; simp
  have htay_β : ∀ N : ℕ, |β x - ∑ k ∈ Finset.range N, (1 : ℝ) ^ k *
      (iteratedDerivWithin k β (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ)) * x ^ k| ≤
      Cβ * γβ ^ N * ((N.factorial : ℝ) / ((N - 1).factorial : ℝ)) * x ^ N := fun N ↦ by
    have hrem := taylor_remainder_Icc_left_of_bound hβ.contDiffOn (hβ.bound N) hx_icc
    refine le_trans ?_ (hrem.trans_eq (by ring))
    exact le_of_eq (congrArg abs (congrArg (β x - ·)
      (Finset.sum_congr rfl fun k _ ↦ by simp)))
  have hS1 := layer_S1_bound ha hγstar hCα hγα hCbl hKbl hκ_pos hε hM_cond1 hM_cond2
    hσ_M (W := Utilde) (s := 1) (x₀ := 0) (x := x) (y := x) hx.1
    (fun j hj t ht ↦ hUt_der_bd j hj 2 t ht) htay_α
  have hS2 := layer_S2_bound ha hγstar hCα hγα hCbl hKbl hκ_pos hε hM_cond1 hM_cond2
    hσ_M (W := Utilde) (s := 1) (x₀ := 0) (x := x) (y := x) (by norm_num) hx.1
    (fun j hj t ht ↦ hUt_der_bd j hj 1 t ht) htay_α'
  have hS3 := layer_S3_bound ha hγstar hCβ hγα hγβ hCbl hκ_pos hε hε1 hM_ge hM_cond1 hM_cond2
    hσ_M (W := Utilde) (s := 1) (x₀ := 0) (x := x) (y := x) hx.1
    (fun j hj t ht ↦ hUt_der_bd j hj 0 t ht) htay_β
  simp only [one_mul] at hS2
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add hS1 hS2) hS3).trans_eq ?_
  ring

/-- Uniform interior exponential bound on $|L_\varepsilon(\hat{u}_M^{BL})(x)|$
for $x \in (0, 1)$. -/
theorem rightLayer_residual_bound {α β f : ℝ → ℝ} {Cα γα Cβ γβ a γstar Cbl_R Kbl_R : ℝ}
    {U : ℕ → ℝ → ℝ} {Utilde Uhat : ℕ → ℂ → ℂ} {ε σ : ℝ} {M : ℕ}
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (ha : 1 < a) (hγstar : 1 < γstar) (hCbl : 0 < Cbl_R) (hKbl : 0 < Kbl_R)
    (hα1 : 0 < α 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM_ge : 1 ≤ M)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2 :
      4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * Real.sqrt (α 1)) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε))
    (htriple : IsAsymptoticTriple α β f U Utilde Uhat)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Uhat j (x : ℂ)).im = 0)
    (hUh_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Uhat j) (x : ℂ)‖ ≤
        Cbl_R * Kbl_R ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(Real.sqrt (α 1) / 2) * x))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |FourthOrderOp ε α β (rightLayerExpansion Uhat M ε) x| ≤
      216 * Real.exp (1 / 2) * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) *
        (Kbl_R ^ 2 * Cα * (4 * max γα γβ / (Real.exp 1 * Real.sqrt (α 1))) +
          Kbl_R * Cα * max γα γβ + Real.exp 1 * Cβ) * Real.exp (-σ / ε) := by
  have htr := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  rcases htr with ⟨_, _, hUh_diff, _, _, _, _, hUh0, _, _, hUh1, hUhj, _⟩
  have hv_cd : ContDiff ℝ ⊤ (rightLayerExpansion Uhat M ε) :=
    rightLayerExpansion_contDiff hUh_diff M ε
  have hv_der : ∀ n : ℕ, iteratedDeriv n (rightLayerExpansion Uhat M ε) x =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * ((-1 : ℝ) / ε) ^ n *
          (iteratedDeriv n (Uhat j) ((((-1 : ℝ) * (x - 1)) / ε : ℝ) : ℂ)).re := fun n ↦ by
    simpa [show (-1 : ℝ) * (x - 1) = 1 - x by ring] using
      rightLayerExpansion_iteratedDeriv hUh_diff hUh0 hreal M ε n x
  have hWj : ∀ j : ℕ, 2 ≤ j → ∀ z : ℂ,
      iteratedDeriv 4 (Uhat j) z - (α 1 : ℂ) * iteratedDeriv 2 (Uhat j) z =
        ∑ k ∈ Finset.Icc 1 j,
          (((-1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 /
            (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k * iteratedDeriv 2 (Uhat (j - k)) z +
        ∑ k ∈ Finset.Icc 1 j,
          (((-1 : ℝ) ^ k * (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 /
            ((k - 1).factorial : ℝ)) : ℝ) : ℂ) * z ^ (k - 1) * deriv (Uhat (j - k)) z -
        ∑ k ∈ Finset.Icc 0 (j - 2),
          (((-1 : ℝ) ^ k * (iteratedDerivWithin k β (Icc (0 : ℝ) 1) 1 /
            (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k * Uhat (j - 2 - k) z := by
    intro j hj z
    rw [hUhj j hj z, rightLayerRHS_def]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [rightTaylorAlpha_def]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [show rightTaylorAlpha α k = fun w : ℂ ↦
            ((((-1 : ℝ) ^ k * iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1) /
              (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k from
          funext fun w ↦ by rw [rightTaylorAlpha_def, mul_div_assoc]]
        rw [deriv_scaled_monomial _ k (Finset.mem_Icc.mp hk).1 z]
        push_cast; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rightTaylorBeta_def]
  have hid := layer_op_identity hα hv_cd hUh0 (s := -1) (x₀ := 1) (by norm_num) hε M hx hv_der
    hUh1 hWj
  simp only [show (-1 : ℝ) * (x - 1) = 1 - x by ring] at hid
  have hκ_pos : 0 < Real.sqrt (α 1) := Real.sqrt_pos.mpr hα1
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hα'_cd : ContDiffOn ℝ ⊤ (derivWithin α (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hα.contDiffOn.derivWithin hs le_top
  have htay_α : ∀ N : ℕ, |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k *
      (iteratedDerivWithin k α (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ)) * (1 - x) ^ k - α x| ≤
      Cα * γα ^ N * ((N.factorial : ℝ) / ((N - 1).factorial : ℝ)) * (1 - x) ^ N := fun N ↦ by
    rw [abs_sub_comm]
    have hrem := taylor_remainder_Icc_right_of_bound hα.contDiffOn (hα.bound N) hx_icc
    refine le_trans ?_ (hrem.trans_eq (by ring))
    exact le_of_eq (congrArg abs (congrArg (α x - ·)
      (Finset.sum_congr rfl fun k _ ↦ by ring)))
  have htay_α' : ∀ N : ℕ, |∑ l ∈ Finset.range N, (-1 : ℝ) ^ l *
      (iteratedDerivWithin (l + 1) α (Icc (0 : ℝ) 1) 1 / (l.factorial : ℝ)) * (1 - x) ^ l -
      derivWithin α (Icc (0 : ℝ) 1) x| ≤
      Cα * γα ^ (N + 1) * (((N + 1).factorial : ℝ) / ((N - 1).factorial : ℝ)) * (1 - x) ^ N := by
    intro N
    rw [abs_sub_comm]
    have hbd_N : supNormI (iteratedDerivWithin N (derivWithin α (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)) ≤
        Cα * γα ^ (N + 1) * ((N + 1).factorial : ℝ) := by
      rw [← iteratedDerivWithin_succ']
      exact hα.bound (N + 1)
    have hrem := taylor_remainder_Icc_right_of_bound hα'_cd hbd_N hx_icc
    refine le_trans ?_ (hrem.trans_eq (by ring))
    refine le_of_eq (congrArg abs (congrArg (derivWithin α (Icc (0 : ℝ) 1) x - ·) ?_))
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← iteratedDerivWithin_succ']
  have htay_β : ∀ N : ℕ, |β x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k *
      (iteratedDerivWithin k β (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ)) * (1 - x) ^ k| ≤
      Cβ * γβ ^ N * ((N.factorial : ℝ) / ((N - 1).factorial : ℝ)) * (1 - x) ^ N := fun N ↦ by
    have hrem := taylor_remainder_Icc_right_of_bound hβ.contDiffOn (hβ.bound N) hx_icc
    refine le_trans ?_ (hrem.trans_eq (by ring))
    exact le_of_eq (congrArg abs (congrArg (β x - ·)
      (Finset.sum_congr rfl fun k _ ↦ by ring)))
  have hy_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hS1 := layer_S1_bound ha hγstar hCα hγα hCbl hKbl hκ_pos hε hM_cond1 hM_cond2
    hσ_M (W := Uhat) (s := -1) (x₀ := 1) (x := x) (y := 1 - x) hy_pos
    (fun j hj t ht ↦ hUh_der_bd j hj 2 t ht) htay_α
  have hS2 := layer_S2_bound ha hγstar hCα hγα hCbl hKbl hκ_pos hε hM_cond1 hM_cond2
    hσ_M (W := Uhat) (s := -1) (x₀ := 1) (x := x) (y := 1 - x) (by norm_num) hy_pos
    (fun j hj t ht ↦ hUh_der_bd j hj 1 t ht) htay_α'
  have hS3 := layer_S3_bound ha hγstar hCβ hγα hγβ hCbl hκ_pos hε hε1 hM_ge hM_cond1 hM_cond2
    hσ_M (W := Uhat) (s := -1) (x₀ := 1) (x := x) (y := 1 - x) hy_pos
    (fun j hj t ht ↦ hUh_der_bd j hj 0 t ht) htay_β
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add hS1 hS2) hS3).trans_eq ?_
  ring

end

end Papers.arxiv_2311_06849
