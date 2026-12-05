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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville

/-!
# Preliminary Analytic Estimates and Interval Derivative Helpers

This module proves the algebraic, factorial, Cauchy-estimate, and interval derivative
comparison lemmas used throughout the derivative-estimate induction.

## Main declarations

- `prop_MXO_ineq1_corrected`, `prop_MXO_ineq2`: binomial-type and polynomial-exponential bounds
  (`Proposition 2`).
- `pow_div_factorial_le_exp`, `stirling_boundary_bound`, `inv_factorial_sub_le_left`,
  `inv_factorial_sub_le_right`: Stirling-type and shifted factorial inequalities.
- `lem_V`: Cauchy derivative estimate on circles of radius $(n+1)/\sqrt{\alpha_0}$ (`Lemma 4`).
- `le_of_Ioo_of_continuousOn`, `iteratedDeriv_eqOn_Ioo_and_abs_le`,
  `supNormI_iteratedDeriv_le_within`, `supNormI_iteratedDerivWithin_le_of_analytic`: interval
  derivative comparison helpers on $[0, 1]$.

## Source correspondence

- `prop_MXO_ineq1_corrected`, `prop_MXO_ineq2`: Section 3.1 (`\label{prop:MXO}`).
- `lem_V`: Section 3.1 (`\label{lem:V}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter Metric Set

public section

/-! ### Proposition 2 and factorial helpers -/

/-- Corrected binomial-type bound from Proposition 2 (`\label{prop:MXO}`), replacing the factor
$2^l$ in the source by $4^l = 2^{2l}$ and setting $\gamma = 4 \max\{1, C_1^2\}$. -/
theorem prop_MXO_ineq1_corrected {C₁ ρtilde : ℝ} (hC₁ : 0 < C₁) (hρ : 0 ≤ ρtilde) (l : ℕ) :
    let γ := 4 * max 1 (C₁ ^ 2)
    (C₁ * l + ρtilde) ^ (2 * l) ≤
        (4 : ℝ) ^ l * (C₁ * l) ^ (2 * l) + (4 : ℝ) ^ l * ρtilde ^ (2 * l) ∧
      (4 : ℝ) ^ l * (C₁ * l) ^ (2 * l) + (4 : ℝ) ^ l * ρtilde ^ (2 * l) ≤
        γ ^ l * ((l : ℝ) ^ (2 * l) + ρtilde ^ (2 * l)) := by
  intro γ
  have ha : 0 ≤ C₁ * l := mul_nonneg hC₁.le (Nat.cast_nonneg l)
  have hmax_le : C₁ * l + ρtilde ≤ 2 * max (C₁ * l) ρtilde := by
    linarith [le_max_left (C₁ * l) ρtilde, le_max_right (C₁ * l) ρtilde]
  have hpow1 : (C₁ * l + ρtilde) ^ (2 * l) ≤ (2 * max (C₁ * l) ρtilde) ^ (2 * l) :=
    pow_le_pow_left₀ (add_nonneg ha hρ) hmax_le (2 * l)
  have h2l : (2 : ℝ) ^ (2 * l) = (4 : ℝ) ^ l := by rw [pow_mul]; norm_num
  have hmax_pow : (max (C₁ * l) ρtilde) ^ (2 * l) ≤ (C₁ * l) ^ (2 * l) + ρtilde ^ (2 * l) := by
    rcases le_total (C₁ * l) ρtilde with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg ha _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hρ _)
  refine ⟨?_, ?_⟩
  · calc (C₁ * l + ρtilde) ^ (2 * l)
        ≤ (2 * max (C₁ * l) ρtilde) ^ (2 * l) := hpow1
      _ = (4 : ℝ) ^ l * (max (C₁ * l) ρtilde) ^ (2 * l) := by rw [mul_pow, h2l]
      _ ≤ (4 : ℝ) ^ l * ((C₁ * l) ^ (2 * l) + ρtilde ^ (2 * l)) :=
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
      _ = (4 : ℝ) ^ l * (C₁ * l) ^ (2 * l) + (4 : ℝ) ^ l * ρtilde ^ (2 * l) := by ring
  · have hm1 : (1 : ℝ) ≤ max 1 (C₁ ^ 2) := le_max_left _ _
    have hm2 : C₁ ^ 2 ≤ max 1 (C₁ ^ 2) := le_max_right _ _
    have h4_le : (4 : ℝ) ^ l ≤ γ ^ l := by
      refine pow_le_pow_left₀ (by positivity) ?_ l; dsimp [γ]; nlinarith
    have h4C_le : (4 : ℝ) ^ l * (C₁ ^ 2) ^ l ≤ γ ^ l := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ l; dsimp [γ]; nlinarith
    have hCl2l : (C₁ * l) ^ (2 * l) = (C₁ ^ 2) ^ l * (l : ℝ) ^ (2 * l) := by rw [mul_pow, pow_mul]
    calc (4 : ℝ) ^ l * (C₁ * l) ^ (2 * l) + (4 : ℝ) ^ l * ρtilde ^ (2 * l)
        = ((4 : ℝ) ^ l * (C₁ ^ 2) ^ l) * (l : ℝ) ^ (2 * l) + (4 : ℝ) ^ l * ρtilde ^ (2 * l) := by
          rw [hCl2l]; ring
      _ ≤ γ ^ l * (l : ℝ) ^ (2 * l) + γ ^ l * ρtilde ^ (2 * l) := by gcongr
      _ = γ ^ l * ((l : ℝ) ^ (2 * l) + ρtilde ^ (2 * l)) := by ring

/-- Second estimate of Proposition 2 (`\label{prop:MXO}`):
$\rho^n e^{-d \rho / 4} \le (4 n / (e d))^n$ for $d, \rho > 0$ and $n \in \mathbb{N}$. -/
theorem prop_MXO_ineq2 {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (n : ℕ) :
    ρ ^ n * Real.exp (-d * ρ / 4) ≤ (4 * (n : ℝ) / (Real.exp 1 * d)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_div, pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set x : ℝ := d * ρ / (4 * (n : ℝ))
    have hx : 0 < x := by positivity
    have hexp1 : x * Real.exp 1 ≤ Real.exp x := by
      have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
      rw [Real.exp_sub] at h1
      exact (le_div_iff₀ (Real.exp_pos 1)).mp h1
    have hpow : (x * Real.exp 1) ^ n ≤ Real.exp (d * ρ / 4) := by
      calc (x * Real.exp 1) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by positivity) hexp1 n
        _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
        _ = Real.exp (d * ρ / 4) := by congr 1; dsimp [x]; field_simp [hn'.ne']
    set B : ℝ := 4 * (n : ℝ) / (Real.exp 1 * d)
    have hB : 0 < B := by positivity
    have hxB : x * Real.exp 1 * B = ρ := by
      dsimp [x, B]; field_simp [hn'.ne', hd.ne', (Real.exp_pos 1).ne']
    calc ρ ^ n * Real.exp (-d * ρ / 4)
        = ((x * Real.exp 1) ^ n * Real.exp (-d * ρ / 4)) * B ^ n := by
          rw [← hxB, mul_pow]; ring
      _ ≤ (Real.exp (d * ρ / 4) * Real.exp (-d * ρ / 4)) * B ^ n := by gcongr
      _ = B ^ n := by
          rw [← Real.exp_add]; have : d * ρ / 4 + -d * ρ / 4 = 0 := by ring
          rw [this, Real.exp_zero, one_mul]

/-- Stirling-type bound $m^m / m! \le e^m$ for all $m \in \mathbb{N}$. -/
theorem pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hm (m + 1))
  exact Finset.single_le_sum
    (fun i _ ↦ div_nonneg (pow_nonneg hm i) (Nat.cast_nonneg i.factorial))
    (Finset.mem_range.mpr (Nat.lt_succ_self m))

/-- Boundary factorial bound $j^{2(j-1)} / (j-1)! \le e^{j-1} j^{j-1}$ for $j \ge 1$. -/
theorem stirling_boundary_bound {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) ^ (2 * (j - 1)) / ((j - 1).factorial : ℝ) ≤
      Real.exp ((j : ℝ) - 1) * (j : ℝ) ^ (j - 1) := by
  have hmain : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp ((k : ℝ) - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
      have hstep : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
          push_cast; field_simp [hm'.ne']; ring
        rw [h1]; exact Real.add_one_le_exp (1 / (m : ℝ))
      have hpow : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        calc (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hstep m
          _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp 1 := by congr 1; field_simp [hm'.ne']
      have hfac : ((m + 1 - 1).factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        simp only [Nat.add_sub_cancel]
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.pos_iff_ne_zero.mp (Nat.succ_le_iff.mp hm))
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow_split : ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 1) =
          (m : ℝ) * (m : ℝ) ^ (m - 1) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m := by
        simp only [Nat.add_sub_cancel]
        have hm_pow : (m : ℝ) * (m : ℝ) ^ (m - 1) = (m : ℝ) ^ m := by
          rw [← pow_succ' (m : ℝ) (m - 1), Nat.sub_add_cancel hm]
        rw [hm_pow, div_pow]; field_simp [hm'.ne']
      rw [hpow_split, hfac]
      have hdiv : (m : ℝ) * (m : ℝ) ^ (m - 1) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m /
          ((m : ℝ) * ((m - 1).factorial : ℝ)) =
          ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m := by
        field_simp [hm'.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))).ne']
      rw [hdiv]
      calc ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m
          ≤ Real.exp ((m : ℝ) - 1) * Real.exp 1 := by gcongr
        _ = Real.exp (((m + 1 : ℕ) : ℝ) - 1) := by rw [← Real.exp_add]; push_cast; ring_nf
  have h2 : 2 * (j - 1) = (j - 1) + (j - 1) := by omega
  rw [h2, pow_add, mul_div_assoc, mul_comm (Real.exp ((j : ℝ) - 1))]
  exact mul_le_mul_of_nonneg_left (hmain j hj) (pow_nonneg (Nat.cast_nonneg j) _)

private lemma factorial_add_le_mul_pow (a m : ℕ) :
    ((a + m).factorial : ℝ) ≤ (a.factorial : ℝ) * ((a + m : ℕ) : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : ((a + m : ℕ) : ℝ) ≤ ((a + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (a + m)
    have hpow : ((a + m : ℕ) : ℝ) ^ m ≤ ((a + (m + 1) : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
    have hfac : ((a + (m + 1)).factorial : ℝ) =
        ((a + m).factorial : ℝ) * ((a + (m + 1) : ℕ) : ℝ) := by
      rw [← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    calc ((a + m).factorial : ℝ) * ((a + (m + 1) : ℕ) : ℝ)
        ≤ ((a.factorial : ℝ) * ((a + m : ℕ) : ℝ) ^ m) * ((a + (m + 1) : ℕ) : ℝ) := by gcongr
      _ ≤ ((a.factorial : ℝ) * ((a + (m + 1) : ℕ) : ℝ) ^ m) * ((a + (m + 1) : ℕ) : ℝ) := by
          gcongr
      _ = (a.factorial : ℝ) * (((a + (m + 1) : ℕ) : ℝ) ^ m * ((a + (m + 1) : ℕ) : ℝ)) := by
          ring

/-- Shifted inverse factorial inequality for the left-layer derivative product:
$1 / (j - k)! \le (j - 1)^{k - 1} / (j - 1)!$ for $2 \le j$ and $1 \le k \le j - 1$. -/
theorem inv_factorial_sub_le_left {j k : ℕ} (hj : 2 ≤ j) (hk1 : 1 ≤ k) (hk2 : k ≤ j - 1) :
    1 / ((j - k).factorial : ℝ) ≤
      ((j - 1 : ℕ) : ℝ) ^ (k - 1) / ((j - 1).factorial : ℝ) := by
  have heq : (j - k) + (k - 1) = j - 1 := by omega
  have hfac := factorial_add_le_mul_pow (j - k) (k - 1)
  rw [heq] at hfac
  have hp1 : (0 : ℝ) < ((j - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp2 : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have _ := hj
  rw [div_le_div_iff₀ hp1 hp2]; linarith

private lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- Shifted inverse factorial inequality covering the boundary $k = j$ and $j = 1$ cases:
$1 / (j - k)! \le (\max(j - 1, 1))^{k - 1} / (j - 1)!$ for $1 \le j$ and $1 \le k \le j$. -/
theorem inv_factorial_sub_le_left_full {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hk2 : k ≤ j) :
    1 / ((j - k).factorial : ℝ) ≤
      ((max (j - 1) 1 : ℕ) : ℝ) ^ (k - 1) / ((j - 1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
      one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    rcases eq_or_lt_of_le hj with rfl | hj2
    · simp
    · have hm : 1 ≤ k - 1 := by omega
      have hle : max (k - 1) 1 = k - 1 := max_eq_left hm
      rw [hle]
      exact_mod_cast factorial_le_pow_self (k - 1)
  · have hj2 : 2 ≤ j := by omega
    have hle := inv_factorial_sub_le_left hj2 hk1 (by omega : k ≤ j - 1)
    refine hle.trans ?_
    gcongr
    exact_mod_cast le_max_left (j - 1) 1

/-- Shifted inverse factorial inequality for the right-layer zeroth-order product:
$1 / (j - 2 - k)! \le (j - 1)^{k + 1} / (j - 1)!$ for $2 \le j$ and $k \le j - 2$. -/
theorem inv_factorial_sub_le_right {j k : ℕ} (hj : 2 ≤ j) (hk : k ≤ j - 2) :
    1 / ((j - 2 - k).factorial : ℝ) ≤
      ((j - 1 : ℕ) : ℝ) ^ (k + 1) / ((j - 1).factorial : ℝ) := by
  have heq : (j - 2 - k) + (k + 1) = j - 1 := by omega
  have hfac := factorial_add_le_mul_pow (j - 2 - k) (k + 1)
  rw [heq] at hfac
  have hp1 : (0 : ℝ) < ((j - 2 - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp2 : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have _ := hj
  rw [div_le_div_iff₀ hp1 hp2]; linarith

/-! ### Lemma 4: Cauchy derivative estimate on circles -/

/-- General Cauchy derivative estimate for an entire function $V$ with exponential-polynomial
decay and arbitrary nonnegative offset $q_j \ge 0$ on circles of radius
$(n + 1)/\sqrt{\alpha_0}$. -/
theorem lem_V_of_nonneg {j : ℕ} (hj : 1 ≤ j) {C γV α₀ qⱼ : ℝ}
    (hα₀ : 0 < α₀) (_hC : 0 ≤ C) (_hγV : 0 ≤ γV) (hqⱼ : 0 ≤ qⱼ)
    {V : ℂ → ℂ} (hV : Differentiable ℂ V)
    (hbound : ∀ z : ℂ, ‖V z‖ ≤
      C * γV ^ j / ((j - 1).factorial : ℝ) *
        (qⱼ + ‖z‖) ^ (2 * (j - 1)) *
        Real.exp (-((Real.sqrt α₀ : ℂ) * z).re))
    (n : ℕ) (z : ℂ) :
    ‖iteratedDeriv n V z‖ ≤
      C * ((Real.sqrt α₀) ^ n * (n.factorial : ℝ) * Real.exp (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ n) *
        (γV ^ j / ((j - 1).factorial : ℝ)) *
        Real.exp (-((Real.sqrt α₀ : ℂ) * z).re) *
        (qⱼ + (n + 1 : ℝ) / Real.sqrt α₀ + ‖z‖) ^ (2 * (j - 1)) := by
  have _ := hj
  have hs : 0 < Real.sqrt α₀ := Real.sqrt_pos.mpr hα₀
  set R : ℝ := (n + 1 : ℝ) / Real.sqrt α₀
  have hR : 0 < R := by positivity
  set M : ℝ :=
    C * γV ^ j / ((j - 1).factorial : ℝ) *
      (qⱼ + R + ‖z‖) ^ (2 * (j - 1)) *
      (Real.exp (-((Real.sqrt α₀ : ℂ) * z).re) * Real.exp (n + 1))
  have hsphere : ∀ ζ ∈ Metric.sphere z R, ‖V ζ‖ ≤ M := by
    intro ζ hζ
    have hdist : ‖ζ - z‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hζ
    have hnorm_ζ : ‖ζ‖ ≤ R + ‖z‖ := by
      calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
        _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
        _ = R + ‖z‖ := by rw [hdist]
    have hpoly : (qⱼ + ‖ζ‖) ^ (2 * (j - 1)) ≤ (qⱼ + R + ‖z‖) ^ (2 * (j - 1)) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _; linarith
    have hre_diff : -((Real.sqrt α₀ : ℂ) * ζ).re =
        -((Real.sqrt α₀ : ℂ) * z).re + -((Real.sqrt α₀ : ℂ) * (ζ - z)).re := by
      have h1 : (Real.sqrt α₀ : ℂ) * ζ =
          (Real.sqrt α₀ : ℂ) * z + (Real.sqrt α₀ : ℂ) * (ζ - z) := by ring
      rw [h1, Complex.add_re]; ring
    have hre_bound : -((Real.sqrt α₀ : ℂ) * (ζ - z)).re ≤ n + 1 := by
      have hre_le : |((Real.sqrt α₀ : ℂ) * (ζ - z)).re| ≤ ‖(Real.sqrt α₀ : ℂ) * (ζ - z)‖ :=
        Complex.abs_re_le_norm _
      have hnorm_prod : ‖(Real.sqrt α₀ : ℂ) * (ζ - z)‖ = n + 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, hdist]
        dsimp [R]; field_simp [hs.ne']
      linarith [neg_abs_le ((Real.sqrt α₀ : ℂ) * (ζ - z)).re]
    have hexp : Real.exp (-((Real.sqrt α₀ : ℂ) * ζ).re) ≤
        Real.exp (-((Real.sqrt α₀ : ℂ) * z).re) * Real.exp (n + 1) := by
      rw [hre_diff, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_bound) (Real.exp_nonneg _)
    have hpref : 0 ≤ C * γV ^ j / ((j - 1).factorial : ℝ) := by positivity
    calc ‖V ζ‖
        ≤ C * γV ^ j / ((j - 1).factorial : ℝ) *
            (qⱼ + ‖ζ‖) ^ (2 * (j - 1)) * Real.exp (-((Real.sqrt α₀ : ℂ) * ζ).re) := hbound ζ
      _ ≤ C * γV ^ j / ((j - 1).factorial : ℝ) *
            (qⱼ + R + ‖z‖) ^ (2 * (j - 1)) *
            (Real.exp (-((Real.sqrt α₀ : ℂ) * z).re) * Real.exp (n + 1)) := by gcongr
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n hR hV.diffContOnCl hsphere
  have hRn : R ^ n = ((n + 1 : ℕ) : ℝ) ^ n / (Real.sqrt α₀) ^ n := by
    dsimp [R]; rw [div_pow]; push_cast; rfl
  calc ‖iteratedDeriv n V z‖
      ≤ (n.factorial : ℝ) * M / R ^ n := hcauchy
    _ = C * ((Real.sqrt α₀) ^ n * (n.factorial : ℝ) * Real.exp (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ n) *
        (γV ^ j / ((j - 1).factorial : ℝ)) *
        Real.exp (-((Real.sqrt α₀ : ℂ) * z).re) *
        (qⱼ + R + ‖z‖) ^ (2 * (j - 1)) := by
        dsimp [M]; rw [hRn]
        field_simp [hs.ne', (Nat.cast_pos.mpr (Nat.succ_pos n)).ne',
          (Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))).ne']

/-- Lemma 4 (`\label{lem:V}`): Cauchy derivative estimate for an entire function $V$ with
exponential-polynomial decay on circles of radius $(n + 1)/\sqrt{\alpha_0}$. -/
theorem lem_V {j : ℕ} (hj : 1 ≤ j) {C γV α₀ : ℝ} (hα₀ : 0 < α₀) (hC : 0 ≤ C) (hγV : 0 ≤ γV)
    {V : ℂ → ℂ} (hV : Differentiable ℂ V)
    (hbound : ∀ z : ℂ, ‖V z‖ ≤
      C * γV ^ j / ((j - 1).factorial : ℝ) *
        (4 * (j : ℝ) / Real.sqrt α₀ + ‖z‖) ^ (2 * (j - 1)) *
        Real.exp (-((Real.sqrt α₀ : ℂ) * z).re))
    (n : ℕ) (z : ℂ) :
    ‖iteratedDeriv n V z‖ ≤
      C * ((Real.sqrt α₀) ^ n * (n.factorial : ℝ) * Real.exp (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ n) *
        (γV ^ j / ((j - 1).factorial : ℝ)) *
        Real.exp (-((Real.sqrt α₀ : ℂ) * z).re) *
        (4 * (j : ℝ) / Real.sqrt α₀ + (n + 1 : ℝ) / Real.sqrt α₀ + ‖z‖) ^ (2 * (j - 1)) :=
  lem_V_of_nonneg hj hα₀ hC hγV (by positivity) hV hbound n z

/-! ### Interval Derivative Helpers on $[0, 1]$ -/

/-- Extending a pointwise upper bound from $(0, 1)$ to $[0, 1]$ by continuity. -/
theorem le_of_Ioo_of_continuousOn {g : ℝ → ℝ} {M : ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (h : ∀ x ∈ Ioo (0 : ℝ) 1, g x ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ M := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hx)
    refine le_of_tendsto ((hg 0 hx).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)) ?_
    exact eventually_mem_nhdsWithin.mono fun y hy ↦ h y hy
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hx)
      refine le_of_tendsto ((hg 1 hx).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)) ?_
      exact eventually_mem_nhdsWithin.mono fun y hy ↦ h y hy
    · exact h x ⟨hx0, hx1⟩

/-- Equality of `iteratedDeriv` and `iteratedDerivWithin ... (Icc 0 1)` on $(0, 1)$, and
pointwise norm dominance on $[0, 1]$. -/
theorem iteratedDeriv_eqOn_Ioo_and_abs_le {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Icc (0 : ℝ) 1)) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDerivWithin n f (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDeriv n f x| ≤ |iteratedDerivWithin n f (Icc (0 : ℝ) 1) x| := by
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  induction n with
  | zero => refine ⟨fun x _ ↦ by simp, fun x _ ↦ by simp⟩
  | succ n ih =>
    rcases ih with ⟨ih_open, _⟩
    have hcont_within : ContinuousOn (iteratedDerivWithin n f s) s :=
      hf.continuousOn_iteratedDerivWithin (by simp) hs
    have hopen_eq : EqOn (iteratedDeriv (n + 1) f) (iteratedDerivWithin (n + 1) f s)
        (Ioo (0 : ℝ) 1) := by
      intro x hx
      rw [iteratedDeriv_succ, iteratedDerivWithin_succ,
        Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) ih_open),
        derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    refine ⟨hopen_eq, fun x hx ↦ ?_⟩
    by_cases hx_open : x ∈ Ioo (0 : ℝ) 1
    · rw [hopen_eq hx_open]
    · by_cases hdiff : DifferentiableAt ℝ (iteratedDeriv n f) x
      · let t := insert x (Ioo (0 : ℝ) 1)
        have ht_u : UniqueDiffOn ℝ t := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · have : t = Ico (0 : ℝ) 1 := by
              ext y; simp only [t, mem_insert_iff, mem_Ioo, mem_Ico]
              exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ zero_lt_one⟩)
                (fun h ↦ ⟨h.1.le, h.2⟩),
                fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm (fun h0 ↦ ⟨h0, h.2⟩)⟩
            rw [this]; exact uniqueDiffOn_Ico (0 : ℝ) 1
          · have hx1 : x = 1 := le_antisymm hx.2 (not_lt.mp fun h ↦ hx_open ⟨hx0, h⟩)
            subst hx1
            have : t = Ioc (0 : ℝ) 1 := by
              ext y; simp only [t, mem_insert_iff, mem_Ioo, mem_Ioc]
              exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ zero_lt_one, h1.le⟩)
                (fun h ↦ ⟨h.1, h.2.le⟩),
                fun h ↦ (eq_or_lt_of_le h.2).elim Or.inl (fun h1 ↦ Or.inr ⟨h.1, h1⟩)⟩
            rw [this]; exact uniqueDiffOn_Ioc (0 : ℝ) 1
        have hx_cl : x ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
        have : NeBot (𝓝[Ioo (0 : ℝ) 1] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
        have heq_x : iteratedDeriv n f x = iteratedDerivWithin n f s x :=
          tendsto_nhds_unique hdiff.continuousAt.continuousWithinAt
            (((hcont_within x hx).mono Ioo_subset_Icc_self).congr'
              (eventuallyEq_nhdsWithin_of_eqOn ih_open).symm)
        have heq_t : EqOn (iteratedDeriv n f) (iteratedDerivWithin n f s) t := by
          intro y hy; rcases mem_insert_iff.mp hy with rfl | hyo
          · exact heq_x
          · exact ih_open hyo
        have hderiv1 : HasDerivWithinAt (iteratedDerivWithin n f s)
            (deriv (iteratedDeriv n f) x) t x :=
          (hdiff.hasDerivAt.hasDerivWithinAt).congr heq_t.symm heq_x.symm
        have hdiff_w : DifferentiableWithinAt ℝ (iteratedDerivWithin n f s) s x :=
          hf.differentiableOn_iteratedDerivWithin (by simp) hs x hx
        have hderiv2 : HasDerivWithinAt (iteratedDerivWithin n f s)
            (iteratedDerivWithin (n + 1) f s x) t x := by
          rw [iteratedDerivWithin_succ]
          exact hdiff_w.hasDerivWithinAt.mono (insert_subset hx Ioo_subset_Icc_self)
        have heq_d : deriv (iteratedDeriv n f) x = iteratedDerivWithin (n + 1) f s x :=
          (ht_u x (mem_insert x _)).eq_deriv t hderiv1 hderiv2
        rw [iteratedDeriv_succ, heq_d]
      · rw [iteratedDeriv_succ, deriv_zero_of_not_differentiableAt hdiff, abs_zero]
        exact abs_nonneg _

/-- Dominance of `supNormI (iteratedDeriv n f)` by `supNormI (iteratedDerivWithin n f (Icc 0 1))`.
-/
theorem supNormI_iteratedDeriv_le_within {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Icc (0 : ℝ) 1)) (n : ℕ) :
    supNormI (iteratedDeriv n f) ≤ supNormI (iteratedDerivWithin n f (Icc (0 : ℝ) 1)) := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcont : ContinuousOn (iteratedDerivWithin n f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn_iteratedDerivWithin (by simp) hs
  apply supNormI_le (supNormI_nonneg _)
  intro x hx
  exact le_trans ((iteratedDeriv_eqOn_Ioo_and_abs_le hf n).2 x hx) (abs_le_supNormI hcont hx)

/-- Derivative growth bound on `iteratedDerivWithin n f (Icc 0 1)` from `IsAnalyticBoundOnI`. -/
theorem supNormI_iteratedDerivWithin_le_of_analytic {f : ℝ → ℝ} {C γ : ℝ}
    (_hC : 0 ≤ C) (_hγ : 0 ≤ γ) (hf : IsAnalyticBoundOnI f C γ) (n : ℕ) :
    supNormI (iteratedDerivWithin n f (Icc (0 : ℝ) 1)) ≤ C * γ ^ n * (n.factorial : ℝ) :=
  hf.bound n

end

end Papers.arxiv_2311_06849
