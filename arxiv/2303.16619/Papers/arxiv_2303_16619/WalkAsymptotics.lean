module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Elyassaf Loyfer, "An
   Elementary Proof of the First LP Bound on the Rate of Binary Codes", arXiv:2303.16619 (v1),
   https://arxiv.org/abs/2303.16619. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import Papers.arxiv_2303_16619.CubeWalks

/-!
# Proposition 2: Asymptotic $m$-th Root of Cube Walk Counts $P_{r, m, j}$

This module formalizes Proposition 2 (`\label{prop:num_walks}`, Section 4, lines 347–389) of
Linial and Loyfer, *"An Elementary Proof of the First LP Bound on the Rate of Binary Codes"*
(`arXiv:2303.16619v1`):

For integer sequences $r_n, m_n, j_n$ such that:
- $m_n$ is a slowly growing function of $n$, $\omega(1) \le m_n \le o(n)$ ($m_n \to \infty$ and
  $m_n / n \to 0$),
- $|j_n| = o(m_n)$ ($j_n / m_n \to 0$) and $m_n \equiv j_n \pmod 2$ (`Even ((m n : ℤ) - j n)`
  eventually),

the $m_n$-th root of the number $P_{r_n, m_n, j_n}$ of length-$m_n$ walks on the Hamming cube
$\mathbb{F}_2^n$ from a given vertex in level $r_n$ to level $r_n + j_n$ satisfies:
1. **Multiplicative ratio limit (`tendsto_levelWalkCount_rpow_div`, line 388)**:
   when $r_n$ stays uniformly in the interior (`c₁ * n ≤ r n ≤ c₂ * n` eventually for some
   $0 < c_1 \le c_2 < 1$),
   $$\frac{(P_{r_n, m_n, j_n})^{1 / m_n}}{2 \sqrt{r_n (n - r_n)}} \to 1
     \quad \text{as } n \to \infty.$$
2. **Uniform and additive $o(n)$ asymptotics (`prop_num_walks_uniform`,
   `tendsto_sup_levelWalkCount_error`, and `prop_num_walks`, Proposition 2 display line 356)**:
   uniformly over all $0 \le r \le n$ (and hence for every integer sequence with $0 \le r_n \le n$
   eventually, in particular whenever $r_n = \Theta(n)$),
   $$\frac{(P_{r_n, m_n, j_n})^{1 / m_n} - 2 \sqrt{r_n (n - r_n)}}{n} \to 0
     \quad \text{as } n \to \infty.$$
-/

@[expose] public section

namespace Papers.arxiv_2303_16619

open Finset Filter
open scoped BigOperators Topology

/-! ### Non-Asymptotic Logarithmic Sandwich for $(P_{r, m, j})^{1/m}$ (display lines 382–386) -/

private lemma log_levelWalkCount_sandwich {n m u v : ℕ} {r j : ℤ}
    (hm : 0 < m) (hmr : (m : ℤ) < r) (hrmn : r + (m : ℤ) < (n : ℤ))
    (huv : u + v = m) (hj : (u : ℤ) - (v : ℤ) = j) :
    0 < levelWalkCount n r m j ∧
    ((Real.log (m.choose v : ℝ)) / (m : ℝ) - Real.log 2) +
        ((u : ℝ) / (m : ℝ)) * Real.log (1 - (m : ℝ) / ((n : ℝ) - (r : ℝ))) +
        ((v : ℝ) / (m : ℝ)) * Real.log (1 - (m : ℝ) / (r : ℝ)) +
        ((j : ℝ) / (2 * (m : ℝ))) * Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ)) ≤
      (Real.log (levelWalkCount n r m j)) / (m : ℝ) -
        Real.log (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) ∧
    (Real.log (levelWalkCount n r m j)) / (m : ℝ) -
        Real.log (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) ≤
      ((Real.log (m.choose v : ℝ)) / (m : ℝ) - Real.log 2) +
        ((u : ℝ) / (m : ℝ)) * Real.log (1 + (m : ℝ) / ((n : ℝ) - (r : ℝ))) +
        ((v : ℝ) / (m : ℝ)) * Real.log (1 + (m : ℝ) / (r : ℝ)) +
        ((j : ℝ) / (2 * (m : ℝ))) * Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrm_pos : (0 : ℝ) < (r : ℝ) - (m : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < r - (m : ℤ))
  have hnrm_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) - (m : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - r - (m : ℤ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by linarith
  have hrm_add_pos : (0 : ℝ) < (r : ℝ) + (m : ℝ) := by linarith
  have hnrm_add_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + (m : ℝ) := by linarith
  have hvm : v ≤ m := by omega
  have hchoose_pos : (0 : ℝ) < (m.choose v : ℝ) := by exact_mod_cast Nat.choose_pos hvm
  obtain ⟨hlow, hhigh⟩ := levelWalkCount_sandwich hmr.le hrmn.le huv hj
  have hlow_pos :
      0 < (m.choose v : ℝ) * ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ u * ((r : ℝ) - (m : ℝ)) ^ v :=
    mul_pos (mul_pos hchoose_pos (pow_pos hnrm_pos u)) (pow_pos hrm_pos v)
  have hP_pos : 0 < levelWalkCount n r m j := hlow_pos.trans_le hlow
  have huv_real : (u : ℝ) + (v : ℝ) = (m : ℝ) := by exact_mod_cast huv
  have hj_real : (u : ℝ) - (v : ℝ) = (j : ℝ) := by exact_mod_cast hj
  have hu_div : (u : ℝ) / (m : ℝ) - 1 / 2 = (j : ℝ) / (2 * (m : ℝ)) := by
    have h2u : 2 * (u : ℝ) - (m : ℝ) = (j : ℝ) := by linarith
    rw [div_sub_div _ _ hm_pos.ne' two_ne_zero, ← h2u]
    ring
  have hv_div : (v : ℝ) / (m : ℝ) - 1 / 2 = -((j : ℝ) / (2 * (m : ℝ))) := by
    have h2v : (j : ℝ) = (m : ℝ) - 2 * (v : ℝ) := by linarith
    rw [div_sub_div _ _ hm_pos.ne' two_ne_zero, h2v]
    ring
  have hlog_target :
      Real.log (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) =
        Real.log 2 + (Real.log ((n : ℝ) - (r : ℝ)) + Real.log (r : ℝ)) / 2 := by
    rw [Real.log_mul two_ne_zero (Real.sqrt_pos.mpr (mul_pos hr_pos hnr_pos)).ne',
      Real.log_sqrt (mul_pos hr_pos hnr_pos).le, Real.log_mul hr_pos.ne' hnr_pos.ne',
      add_comm (Real.log (r : ℝ))]
  have hlog_low :
      (Real.log ((m.choose v : ℝ) * ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ u *
          ((r : ℝ) - (m : ℝ)) ^ v)) / (m : ℝ) -
        Real.log (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) =
      ((Real.log (m.choose v : ℝ)) / (m : ℝ) - Real.log 2) +
        ((u : ℝ) / (m : ℝ)) * Real.log (1 - (m : ℝ) / ((n : ℝ) - (r : ℝ))) +
        ((v : ℝ) / (m : ℝ)) * Real.log (1 - (m : ℝ) / (r : ℝ)) +
        ((j : ℝ) / (2 * (m : ℝ))) * Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ)) := by
    have h1 : (n : ℝ) - (r : ℝ) - (m : ℝ) =
        ((n : ℝ) - (r : ℝ)) * (1 - (m : ℝ) / ((n : ℝ) - (r : ℝ))) := by
      field_simp [hnr_pos.ne']
    have h2 : (r : ℝ) - (m : ℝ) = (r : ℝ) * (1 - (m : ℝ) / (r : ℝ)) := by
      field_simp [hr_pos.ne']
    have h1_pos : 0 < 1 - (m : ℝ) / ((n : ℝ) - (r : ℝ)) := by
      rw [sub_pos, div_lt_one hnr_pos]; linarith
    have h2_pos : 0 < 1 - (m : ℝ) / (r : ℝ) := by
      rw [sub_pos, div_lt_one hr_pos]; linarith
    rw [Real.log_mul (mul_pos hchoose_pos (pow_pos hnrm_pos u)).ne' (pow_pos hrm_pos v).ne',
      Real.log_mul hchoose_pos.ne' (pow_pos hnrm_pos u).ne',
      Real.log_pow, Real.log_pow, h1, h2,
      Real.log_mul hnr_pos.ne' h1_pos.ne', Real.log_mul hr_pos.ne' h2_pos.ne',
      hlog_target, Real.log_div hnr_pos.ne' hr_pos.ne']
    have hsplit :
        (Real.log (m.choose v : ℝ) +
            (u : ℝ) * (Real.log ((n : ℝ) - (r : ℝ)) +
              Real.log (1 - (m : ℝ) / ((n : ℝ) - (r : ℝ)))) +
            (v : ℝ) * (Real.log (r : ℝ) + Real.log (1 - (m : ℝ) / (r : ℝ)))) / (m : ℝ) -
          (Real.log 2 + (Real.log ((n : ℝ) - (r : ℝ)) + Real.log (r : ℝ)) / 2) =
        ((Real.log (m.choose v : ℝ)) / (m : ℝ) - Real.log 2) +
          ((u : ℝ) / (m : ℝ)) * Real.log (1 - (m : ℝ) / ((n : ℝ) - (r : ℝ))) +
          ((v : ℝ) / (m : ℝ)) * Real.log (1 - (m : ℝ) / (r : ℝ)) +
          (((u : ℝ) / (m : ℝ) - 1 / 2) * Real.log ((n : ℝ) - (r : ℝ)) +
            ((v : ℝ) / (m : ℝ) - 1 / 2) * Real.log (r : ℝ)) := by
      ring
    rw [hsplit, hu_div, hv_div]
    ring
  have hlog_high :
      (Real.log ((m.choose v : ℝ) * ((n : ℝ) - (r : ℝ) + (m : ℝ)) ^ u *
          ((r : ℝ) + (m : ℝ)) ^ v)) / (m : ℝ) -
        Real.log (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) =
      ((Real.log (m.choose v : ℝ)) / (m : ℝ) - Real.log 2) +
        ((u : ℝ) / (m : ℝ)) * Real.log (1 + (m : ℝ) / ((n : ℝ) - (r : ℝ))) +
        ((v : ℝ) / (m : ℝ)) * Real.log (1 + (m : ℝ) / (r : ℝ)) +
        ((j : ℝ) / (2 * (m : ℝ))) * Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ)) := by
    have h1 : (n : ℝ) - (r : ℝ) + (m : ℝ) =
        ((n : ℝ) - (r : ℝ)) * (1 + (m : ℝ) / ((n : ℝ) - (r : ℝ))) := by
      field_simp [hnr_pos.ne']
    have h2 : (r : ℝ) + (m : ℝ) = (r : ℝ) * (1 + (m : ℝ) / (r : ℝ)) := by
      field_simp [hr_pos.ne']
    have h1_pos : 0 < 1 + (m : ℝ) / ((n : ℝ) - (r : ℝ)) := by positivity
    have h2_pos : 0 < 1 + (m : ℝ) / (r : ℝ) := by positivity
    rw [Real.log_mul (mul_pos hchoose_pos (pow_pos hnrm_add_pos u)).ne'
        (pow_pos hrm_add_pos v).ne',
      Real.log_mul hchoose_pos.ne' (pow_pos hnrm_add_pos u).ne',
      Real.log_pow, Real.log_pow, h1, h2,
      Real.log_mul hnr_pos.ne' h1_pos.ne', Real.log_mul hr_pos.ne' h2_pos.ne',
      hlog_target, Real.log_div hnr_pos.ne' hr_pos.ne']
    have hsplit :
        (Real.log (m.choose v : ℝ) +
            (u : ℝ) * (Real.log ((n : ℝ) - (r : ℝ)) +
              Real.log (1 + (m : ℝ) / ((n : ℝ) - (r : ℝ)))) +
            (v : ℝ) * (Real.log (r : ℝ) + Real.log (1 + (m : ℝ) / (r : ℝ)))) / (m : ℝ) -
          (Real.log 2 + (Real.log ((n : ℝ) - (r : ℝ)) + Real.log (r : ℝ)) / 2) =
        ((Real.log (m.choose v : ℝ)) / (m : ℝ) - Real.log 2) +
          ((u : ℝ) / (m : ℝ)) * Real.log (1 + (m : ℝ) / ((n : ℝ) - (r : ℝ))) +
          ((v : ℝ) / (m : ℝ)) * Real.log (1 + (m : ℝ) / (r : ℝ)) +
          (((u : ℝ) / (m : ℝ) - 1 / 2) * Real.log ((n : ℝ) - (r : ℝ)) +
            ((v : ℝ) / (m : ℝ) - 1 / 2) * Real.log (r : ℝ)) := by
      ring
    rw [hsplit, hu_div, hv_div]
    ring
  refine ⟨hP_pos, ?_, ?_⟩
  · rw [← hlog_low]
    gcongr
  · rw [← hlog_high]
    gcongr

private lemma log_choose_div_sandwich {m v : ℕ} (hm : 0 < m) (hvm : v ≤ m) :
    Real.binEntropy ((v : ℝ) / (m : ℝ)) - Real.log ((m : ℝ) + 1) / (m : ℝ) ≤
        (Real.log (m.choose v : ℝ)) / (m : ℝ) ∧
      (Real.log (m.choose v : ℝ)) / (m : ℝ) ≤ Real.binEntropy ((v : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hchoose_pos : (0 : ℝ) < (m.choose v : ℝ) := by exact_mod_cast Nat.choose_pos hvm
  have hlow := Real.exp_mul_binEntropy_div_le_choose hm hvm
  have hhigh := Real.choose_le_exp_mul_binEntropy hm hvm
  refine ⟨?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity) hlow
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    rw [le_div_iff₀ hm_pos]
    linarith [div_mul_cancel₀ (Real.log ((m : ℝ) + 1)) hm_pos.ne']
  · have hlog := Real.log_le_log hchoose_pos hhigh
    rw [Real.log_exp] at hlog
    rwa [div_le_iff₀ hm_pos, mul_comm]

private lemma tendsto_log_succ_div_atTop :
    Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / (m : ℝ)) atTop (nhds 0) := by
  have hlog_rpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by
      simp [Real.rpow_one]
  have hnat_succ : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1)) atTop (nhds 0) :=
    (hlog_rpow.comp hnat_succ).congr fun m ↦ by simp [Function.comp_apply, Real.rpow_one]
  have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]

private lemma upDown_asymptotics {j : ℕ → ℤ} {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hj_zero : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (m n : ℝ)) atTop (nhds 0))
    (hparity : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - j n)) :
    ∃ u v : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, u n + v n = m n ∧ (u n : ℤ) - (v n : ℤ) = j n ∧ v n ≤ m n) ∧
      Tendsto (fun n : ℕ ↦ (v n : ℝ) / (m n : ℝ)) atTop (nhds (1 / 2)) ∧
      Tendsto (fun n : ℕ ↦ (u n : ℝ) / (m n : ℝ)) atTop (nhds (1 / 2)) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((m n).choose (v n) : ℝ)) / (m n : ℝ) - Real.log 2)
        atTop (nhds 0) := by
  let v : ℕ → ℕ := fun n ↦ (((m n : ℤ) - j n) / 2).toNat
  let u : ℕ → ℕ := fun n ↦ m n - v n
  have hev_m1 : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hj_abs_zero : Tendsto (fun n : ℕ ↦ |(j n : ℝ) / (m n : ℝ)|) atTop (nhds 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hj_zero
    rw [abs_zero] at h
    exact h
  have hev_jlt : ∀ᶠ n : ℕ in atTop, |(j n : ℝ) / (m n : ℝ)| < 1 :=
    hj_abs_zero.eventually (gt_mem_nhds zero_lt_one)
  have hev_uv : ∀ᶠ n : ℕ in atTop,
      u n + v n = m n ∧ (u n : ℤ) - (v n : ℤ) = j n ∧ v n ≤ m n := by
    filter_upwards [hev_m1, hev_jlt, hparity] with n hm1 hjlt hpar
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by positivity
    rw [abs_div, abs_of_pos hm_pos, div_lt_one hm_pos, abs_lt] at hjlt
    have hj_low : -(m n : ℤ) ≤ j n := by exact_mod_cast hjlt.1.le
    have hj_high : j n ≤ (m n : ℤ) := by exact_mod_cast hjlt.2.le
    obtain ⟨k, hk⟩ := hpar
    have hk_eq : ((m n : ℤ) - j n) / 2 = k := by omega
    have hk_nn : 0 ≤ k := by omega
    have hk_le : k ≤ (m n : ℤ) := by omega
    have hv_eq : (v n : ℤ) = k := by
      dsimp [v]
      rw [hk_eq, Int.toNat_of_nonneg hk_nn]
    have hvm : v n ≤ m n := by exact_mod_cast (hv_eq.trans_le hk_le)
    have huv : u n + v n = m n := Nat.sub_add_cancel hvm
    have huj : (u n : ℤ) - (v n : ℤ) = j n := by
      have : (u n : ℤ) = (m n : ℤ) - (v n : ℤ) := Nat.cast_sub hvm
      omega
    exact ⟨huv, huj, hvm⟩
  have hv_lim : Tendsto (fun n : ℕ ↦ (v n : ℝ) / (m n : ℝ)) atTop (nhds (1 / 2)) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ 1 / 2 - (j n : ℝ) / (m n : ℝ) / 2) atTop
          (nhds (1 / 2 - 0 / 2)) :=
      tendsto_const_nhds.sub (hj_zero.div_const 2)
    rw [zero_div, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev_m1, hev_uv] with n hm1 ⟨huv, huj, _⟩
    have hm_pos : (m n : ℝ) ≠ 0 := by positivity
    have huv_r : (u n : ℝ) + (v n : ℝ) = (m n : ℝ) := by exact_mod_cast huv
    have huj_r : (u n : ℝ) - (v n : ℝ) = (j n : ℝ) := by exact_mod_cast huj
    have h2v : 2 * (v n : ℝ) = (m n : ℝ) - (j n : ℝ) := by linarith
    calc 1 / 2 - (j n : ℝ) / (m n : ℝ) / 2
        = ((m n : ℝ) - (j n : ℝ)) / (2 * (m n : ℝ)) := by field_simp [hm_pos]
      _ = (2 * (v n : ℝ)) / (2 * (m n : ℝ)) := by rw [← h2v]
      _ = (v n : ℝ) / (m n : ℝ) := by field_simp [hm_pos]
  have hu_lim : Tendsto (fun n : ℕ ↦ (u n : ℝ) / (m n : ℝ)) atTop (nhds (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (v n : ℝ) / (m n : ℝ)) atTop (nhds (1 - 1 / 2)) :=
      tendsto_const_nhds.sub hv_lim
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [hev_m1, hev_uv] with n hm1 ⟨huv, _, _⟩
    have hm_pos : (m n : ℝ) ≠ 0 := by positivity
    have huv_r : (u n : ℝ) + (v n : ℝ) = (m n : ℝ) := by exact_mod_cast huv
    calc 1 - (v n : ℝ) / (m n : ℝ)
        = ((m n : ℝ) - (v n : ℝ)) / (m n : ℝ) := by field_simp [hm_pos]
      _ = (u n : ℝ) / (m n : ℝ) := by congr 1; linarith
  have hchoose_lim :
      Tendsto (fun n : ℕ ↦ (Real.log ((m n).choose (v n) : ℝ)) / (m n : ℝ) - Real.log 2)
        atTop (nhds 0) := by
    have hent :
        Tendsto (fun n : ℕ ↦ Real.binEntropy ((v n : ℝ) / (m n : ℝ))) atTop
          (nhds (Real.log 2)) := by
      have h := (Real.binEntropy_continuous.tendsto (1 / 2)).comp hv_lim
      rwa [one_div, Real.binEntropy_two_inv] at h
    have hlog_m : Tendsto (fun n : ℕ ↦ Real.log ((m n : ℝ) + 1) / (m n : ℝ)) atTop (nhds 0) :=
      tendsto_log_succ_div_atTop.comp hm_top
    have hlow_lim :
        Tendsto
          (fun n : ℕ ↦
            Real.binEntropy ((v n : ℝ) / (m n : ℝ)) -
              Real.log ((m n : ℝ) + 1) / (m n : ℝ) - Real.log 2)
          atTop (nhds 0) := by
      simpa using (hent.sub hlog_m).sub (tendsto_const_nhds (x := Real.log 2))
    have hhigh_lim :
        Tendsto (fun n : ℕ ↦ Real.binEntropy ((v n : ℝ) / (m n : ℝ)) - Real.log 2)
          atTop (nhds 0) := by
      simpa using hent.sub (tendsto_const_nhds (x := Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
    · filter_upwards [hev_m1, hev_uv] with n hm1 ⟨_, _, hvm⟩
      linarith [(log_choose_div_sandwich hm1 hvm).1]
    · filter_upwards [hev_m1, hev_uv] with n hm1 ⟨_, _, hvm⟩
      linarith [(log_choose_div_sandwich hm1 hvm).2]
  exact ⟨u, v, hev_uv, hv_lim, hu_lim, hchoose_lim⟩

private lemma boundary_walk_root_le {n m u v : ℕ} {r j : ℤ} {η : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hr0 : 0 ≤ r) (hrn : r ≤ (n : ℤ))
    (huv : u + v = m) (huj : (u : ℤ) - (v : ℤ) = j)
    (hmn : (m : ℝ) / (n : ℝ) < η)
    (hu4 : (1 / 4 : ℝ) ≤ (u : ℝ) / (m : ℝ)) (hv4 : (1 / 4 : ℝ) ≤ (v : ℝ) / (m : ℝ))
    (hbd : (r : ℝ) < η * (n : ℝ) ∨ (n : ℝ) - (r : ℝ) < η * (n : ℝ)) :
    (levelWalkCount n r m j) ^ (1 / (m : ℝ)) / (n : ℝ) ≤ 2 * (2 * η) ^ (1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2η_pos : 0 < 2 * η := by linarith
  have h2η_le1 : 2 * η ≤ 1 := by linarith
  have hP_nn : 0 ≤ levelWalkCount n r m j := by
    rw [levelWalkCount_def]
    exact levelWalkRec_nonneg m hr0 hrn _
  have hP_le := levelWalkCount_le_of_mem_Icc hr0 hrn huv huj
  have hvm : v ≤ m := by omega
  have hchoose_le : (m.choose v : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : m.choose v ≤ 2 ^ m := by
      calc m.choose v ≤ ∑ k ∈ Finset.range (m + 1), m.choose k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hvm))
        _ = 2 ^ m := Nat.sum_range_choose m
    exact_mod_cast hnat
  let a : ℝ := min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ)) / (n : ℝ)
  let b : ℝ := min (n : ℝ) ((r : ℝ) + (m : ℝ)) / (n : ℝ)
  have hmin1_nn : 0 ≤ min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ)) := by
    refine le_min hn_pos.le ?_
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmin2_nn : 0 ≤ min (n : ℝ) ((r : ℝ) + (m : ℝ)) := by
    refine le_min hn_pos.le ?_
    have : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha_nn : 0 ≤ a := div_nonneg hmin1_nn hn_pos.le
  have hb_nn : 0 ≤ b := div_nonneg hmin2_nn hn_pos.le
  have ha_le1 : a ≤ 1 := (div_le_one hn_pos).mpr (min_le_left _ _)
  have hb_le1 : b ≤ 1 := (div_le_one hn_pos).mpr (min_le_left _ _)
  have hP_div : levelWalkCount n r m j / (n : ℝ) ^ m ≤ (2 : ℝ) ^ m * a ^ u * b ^ v := by
    have h1 : levelWalkCount n r m j ≤
        (2 : ℝ) ^ m * (min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ))) ^ u *
          (min (n : ℝ) ((r : ℝ) + (m : ℝ))) ^ v := by
      refine hP_le.trans ?_
      gcongr
    have hnm : (n : ℝ) ^ m = (n : ℝ) ^ u * (n : ℝ) ^ v := by rw [← pow_add, huv]
    rw [div_le_iff₀ (pow_pos hn_pos m)]
    refine h1.trans_eq ?_
    simp only [a, b, div_pow, hnm]
    field_simp [hn_pos.ne']
  have hm4_le_u : (m : ℝ) / 4 ≤ (u : ℝ) := by
    rw [le_div_iff₀ hm_pos] at hu4; linarith
  have hm4_le_v : (m : ℝ) / 4 ≤ (v : ℝ) := by
    rw [le_div_iff₀ hm_pos] at hv4; linarith
  have hab_le : a ^ u * b ^ v ≤ (2 * η) ^ ((m : ℝ) / 4) := by
    rcases hbd with hlt | hlt
    · have hb_le : b ≤ 2 * η := by
        calc b ≤ ((r : ℝ) + (m : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
          _ = (r : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ) := add_div _ _ _
          _ ≤ η + η := by
              have hr_div : (r : ℝ) / (n : ℝ) < η := (div_lt_iff₀ hn_pos).mpr hlt
              linarith
          _ = 2 * η := by ring
      calc a ^ u * b ^ v ≤ 1 * (2 * η) ^ v :=
            mul_le_mul (pow_le_one₀ ha_nn ha_le1) (pow_le_pow_left₀ hb_nn hb_le v)
              (pow_nonneg hb_nn v) zero_le_one
        _ = (2 * η) ^ (v : ℝ) := by rw [one_mul, Real.rpow_natCast]
        _ ≤ (2 * η) ^ ((m : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge h2η_pos h2η_le1 hm4_le_v
    · have ha_le : a ≤ 2 * η := by
        calc a ≤ ((n : ℝ) - (r : ℝ) + (m : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
          _ = ((n : ℝ) - (r : ℝ)) / (n : ℝ) + (m : ℝ) / (n : ℝ) := add_div _ _ _
          _ ≤ η + η := by
              have hnr_div : ((n : ℝ) - (r : ℝ)) / (n : ℝ) < η := (div_lt_iff₀ hn_pos).mpr hlt
              linarith
          _ = 2 * η := by ring
      calc a ^ u * b ^ v ≤ (2 * η) ^ u * 1 :=
            mul_le_mul (pow_le_pow_left₀ ha_nn ha_le u) (pow_le_one₀ hb_nn hb_le1)
              (pow_nonneg hb_nn v) (pow_nonneg h2η_pos.le u)
        _ = (2 * η) ^ (u : ℝ) := by rw [mul_one, Real.rpow_natCast]
        _ ≤ (2 * η) ^ ((m : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge h2η_pos h2η_le1 hm4_le_u
  have hP_rpow_ub :
      levelWalkCount n r m j ≤ (2 * (2 * η) ^ (1 / 4 : ℝ) * (n : ℝ)) ^ (m : ℝ) := by
    have h1 : levelWalkCount n r m j / (n : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 * η) ^ ((m : ℝ) / 4) := by
      calc levelWalkCount n r m j / (n : ℝ) ^ m
          ≤ (2 : ℝ) ^ m * (a ^ u * b ^ v) := by linarith
        _ ≤ (2 : ℝ) ^ m * (2 * η) ^ ((m : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hab_le (by positivity)
    rw [div_le_iff₀ (pow_pos hn_pos m)] at h1
    refine h1.trans_eq ?_
    symm
    rw [Real.mul_rpow (by positivity) hn_pos.le,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg h2η_pos.le _),
      ← Real.rpow_mul h2η_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    rw [show (1 / 4 : ℝ) * (m : ℝ) = (m : ℝ) / 4 by ring]
  have hroot := Real.rpow_le_rpow hP_nn hP_rpow_ub (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hroot
  rwa [div_le_iff₀ hn_pos]

/-! ### Asymptotic $m$-th Root Theorems -/

/-- **Proposition 2 — Ratio Form (`\label{prop:num_walks}`, lines 347–389)**:
For integer sequences $r_n, m_n, j_n$ such that:
- $r_n = \Theta(n)$ (`c₁ * n ≤ r n ≤ c₂ * n` eventually for some $0 < c_1 \le c_2 < 1$),
- $\omega(1) \le m_n \le o(n)$ ($m_n \to \infty$ and $m_n / n \to 0$),
- $|j_n| = o(m_n)$ ($j_n / m_n \to 0$) and $m_n \equiv j_n \pmod 2$ (`Even ((m n : ℤ) - j n)`
  eventually),
the $m_n$-th root of the walk count $P_{r_n, m_n, j_n}$ satisfies
$$\frac{(P_{r_n, m_n, j_n})^{1 / m_n}}{2 \sqrt{r_n (n - r_n)}} \to 1
  \quad \text{as } n \to \infty.$$ -/
theorem tendsto_levelWalkCount_rpow_div {r j : ℕ → ℤ} {m : ℕ → ℕ} {c₁ c₂ : ℝ}
    (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < 1)
    (hr : ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ c₂ * (n : ℝ))
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hj_zero : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (m n : ℝ)) atTop (nhds 0))
    (hparity : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - j n)) :
    Tendsto
      (fun n : ℕ ↦
        (levelWalkCount n (r n) (m n) (j n)) ^ (1 / (m n : ℝ)) /
          (2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ)))))
      atTop (nhds 1) := by
  have hev_m1 : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hj_abs_zero : Tendsto (fun n : ℕ ↦ |(j n : ℝ) / (m n : ℝ)|) atTop (nhds 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hj_zero
    rw [abs_zero] at h
    exact h
  obtain ⟨u, v, hev_uv, hv_lim, hu_lim, hchoose_lim⟩ := upDown_asymptotics hm_top hj_zero hparity
  have hmr_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (r n : ℝ)) atTop (nhds 0) := by
    have hub : Tendsto (fun n : ℕ ↦ (1 / c₁) * ((m n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using hm_zero.const_mul (1 / c₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [hr, eventually_ge_atTop 1] with n ⟨hr1, _⟩ hn1
      have hr_pos : (0 : ℝ) < (r n : ℝ) := lt_of_lt_of_le (by positivity) hr1
      positivity
    · filter_upwards [hr, eventually_ge_atTop 1] with n ⟨hr1, _⟩ hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [one_div_mul_eq_div, div_div, mul_comm (n : ℝ) c₁]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr1
  have hmnr_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) - (r n : ℝ))) atTop (nhds 0) := by
    have hc2_pos : 0 < 1 - c₂ := sub_pos.mpr hc2
    have hub : Tendsto (fun n : ℕ ↦ (1 / (1 - c₂)) * ((m n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using hm_zero.const_mul (1 / (1 - c₂))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [hr, eventually_ge_atTop 1] with n ⟨_, hr2⟩ hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnr : (1 - c₂) * (n : ℝ) ≤ (n : ℝ) - (r n : ℝ) := by linarith
      have hnr_pos : (0 : ℝ) < (n : ℝ) - (r n : ℝ) := lt_of_lt_of_le (by positivity) hnr
      positivity
    · filter_upwards [hr, eventually_ge_atTop 1] with n ⟨_, hr2⟩ hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnr : (1 - c₂) * (n : ℝ) ≤ (n : ℝ) - (r n : ℝ) := by linarith
      rw [one_div_mul_eq_div, div_div, mul_comm (n : ℝ) (1 - c₂)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnr
  have hlog_one : Tendsto Real.log (nhds 1) (nhds 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto
  have hlog_mnr_sub :
      Tendsto (fun n : ℕ ↦ Real.log (1 - (m n : ℝ) / ((n : ℝ) - (r n : ℝ)))) atTop (nhds 0) :=
    hlog_one.comp (by simpa using tendsto_const_nhds.sub hmnr_zero)
  have hlog_mnr_add :
      Tendsto (fun n : ℕ ↦ Real.log (1 + (m n : ℝ) / ((n : ℝ) - (r n : ℝ)))) atTop (nhds 0) :=
    hlog_one.comp (by simpa using tendsto_const_nhds.add hmnr_zero)
  have hlog_mr_sub :
      Tendsto (fun n : ℕ ↦ Real.log (1 - (m n : ℝ) / (r n : ℝ))) atTop (nhds 0) :=
    hlog_one.comp (by simpa using tendsto_const_nhds.sub hmr_zero)
  have hlog_mr_add :
      Tendsto (fun n : ℕ ↦ Real.log (1 + (m n : ℝ) / (r n : ℝ))) atTop (nhds 0) :=
    hlog_one.comp (by simpa using tendsto_const_nhds.add hmr_zero)
  have hj_log_lim :
      Tendsto
        (fun n : ℕ ↦
          ((j n : ℝ) / (2 * (m n : ℝ))) * Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ)))
        atTop (nhds 0) := by
    let M : ℝ := max |Real.log ((1 - c₂) / c₂)| |Real.log ((1 - c₁) / c₁)|
    have habs_j : Tendsto (fun n : ℕ ↦ |(j n : ℝ) / (m n : ℝ)| * M) atTop (nhds 0) := by
      simpa using hj_abs_zero.mul_const M
    have hneg_j : Tendsto (fun n : ℕ ↦ -(|(j n : ℝ) / (m n : ℝ)| * M)) atTop (nhds 0) := by
      simpa using habs_j.neg
    have hbound :
        ∀ᶠ n : ℕ in atTop,
          |((j n : ℝ) / (2 * (m n : ℝ))) * Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ))| ≤
            |(j n : ℝ) / (m n : ℝ)| * M := by
      filter_upwards [hr, eventually_ge_atTop 1] with n ⟨hr1, hr2⟩ hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hc2_pos : 0 < c₂ := hc1.trans_le hc12
      have h1c2_pos : 0 < 1 - c₂ := sub_pos.mpr hc2
      have h1c1_pos : 0 < 1 - c₁ := by linarith
      have hr_pos : (0 : ℝ) < (r n : ℝ) := lt_of_lt_of_le (by positivity) hr1
      have hnr : (1 - c₂) * (n : ℝ) ≤ (n : ℝ) - (r n : ℝ) := by linarith
      have hnr_pos : (0 : ℝ) < (n : ℝ) - (r n : ℝ) := lt_of_lt_of_le (by positivity) hnr
      have hratio_low : (1 - c₂) / c₂ ≤ ((n : ℝ) - (r n : ℝ)) / (r n : ℝ) := by
        rw [div_le_div_iff₀ hc2_pos hr_pos]
        calc (1 - c₂) * (r n : ℝ) ≤ (1 - c₂) * (c₂ * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hr2 h1c2_pos.le
          _ = ((1 - c₂) * (n : ℝ)) * c₂ := by ring
          _ ≤ ((n : ℝ) - (r n : ℝ)) * c₂ := mul_le_mul_of_nonneg_right hnr hc2_pos.le
      have hratio_high : ((n : ℝ) - (r n : ℝ)) / (r n : ℝ) ≤ (1 - c₁) / c₁ := by
        rw [div_le_div_iff₀ hr_pos hc1]
        have hnr1 : (n : ℝ) - (r n : ℝ) ≤ (1 - c₁) * (n : ℝ) := by linarith
        calc ((n : ℝ) - (r n : ℝ)) * c₁ ≤ ((1 - c₁) * (n : ℝ)) * c₁ :=
              mul_le_mul_of_nonneg_right hnr1 hc1.le
          _ = (1 - c₁) * (c₁ * (n : ℝ)) := by ring
          _ ≤ (1 - c₁) * (r n : ℝ) := mul_le_mul_of_nonneg_left hr1 h1c1_pos.le
      have hlog_low :
          Real.log ((1 - c₂) / c₂) ≤ Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ)) :=
        Real.log_le_log (div_pos h1c2_pos hc2_pos) hratio_low
      have hlog_high :
          Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ)) ≤ Real.log ((1 - c₁) / c₁) :=
        Real.log_le_log (div_pos hnr_pos hr_pos) hratio_high
      have habs_log : |Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ))| ≤ M := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have : -|Real.log ((1 - c₂) / c₂)| ≤ Real.log ((1 - c₂) / c₂) := neg_abs_le _
          linarith [le_max_left |Real.log ((1 - c₂) / c₂)| |Real.log ((1 - c₁) / c₁)|]
        · have : Real.log ((1 - c₁) / c₁) ≤ |Real.log ((1 - c₁) / c₁)| := le_abs_self _
          linarith [le_max_right |Real.log ((1 - c₂) / c₂)| |Real.log ((1 - c₁) / c₁)|]
      rw [abs_mul, show (j n : ℝ) / (2 * (m n : ℝ)) = ((j n : ℝ) / (m n : ℝ)) / 2 by ring,
        abs_div, show |(2 : ℝ)| = 2 by norm_num]
      calc |(j n : ℝ) / (m n : ℝ)| / 2 * |Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ))|
          ≤ |(j n : ℝ) / (m n : ℝ)| * |Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ))| :=
            mul_le_mul_of_nonneg_right (half_le_self (abs_nonneg _)) (abs_nonneg _)
        _ ≤ |(j n : ℝ) / (m n : ℝ)| * M :=
            mul_le_mul_of_nonneg_left habs_log (abs_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_j habs_j
      (hbound.mono fun _ h ↦ (abs_le.mp h).1) (hbound.mono fun _ h ↦ (abs_le.mp h).2)
  have hlow_full :
      Tendsto
        (fun n : ℕ ↦
          ((Real.log ((m n).choose (v n) : ℝ)) / (m n : ℝ) - Real.log 2) +
            ((u n : ℝ) / (m n : ℝ)) * Real.log (1 - (m n : ℝ) / ((n : ℝ) - (r n : ℝ))) +
            ((v n : ℝ) / (m n : ℝ)) * Real.log (1 - (m n : ℝ) / (r n : ℝ)) +
            ((j n : ℝ) / (2 * (m n : ℝ))) * Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ)))
        atTop (nhds 0) := by
    simpa using ((hchoose_lim.add (hu_lim.mul hlog_mnr_sub)).add (hv_lim.mul hlog_mr_sub)).add
      hj_log_lim
  have hhigh_full :
      Tendsto
        (fun n : ℕ ↦
          ((Real.log ((m n).choose (v n) : ℝ)) / (m n : ℝ) - Real.log 2) +
            ((u n : ℝ) / (m n : ℝ)) * Real.log (1 + (m n : ℝ) / ((n : ℝ) - (r n : ℝ))) +
            ((v n : ℝ) / (m n : ℝ)) * Real.log (1 + (m n : ℝ) / (r n : ℝ)) +
            ((j n : ℝ) / (2 * (m n : ℝ))) * Real.log (((n : ℝ) - (r n : ℝ)) / (r n : ℝ)))
        atTop (nhds 0) := by
    simpa using ((hchoose_lim.add (hu_lim.mul hlog_mnr_add)).add (hv_lim.mul hlog_mr_add)).add
      hj_log_lim
  have hev_mr_lt : ∀ᶠ n : ℕ in atTop, (m n : ℤ) < r n ∧ r n + (m n : ℤ) < (n : ℤ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (r n : ℝ) < 1 :=
      hmr_zero.eventually (gt_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / ((n : ℝ) - (r n : ℝ)) < 1 :=
      hmnr_zero.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hr, eventually_ge_atTop 1, h1, h2] with n ⟨hr1, hr2⟩ hn1 hmr1 hmnr1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr_pos : (0 : ℝ) < (r n : ℝ) := lt_of_lt_of_le (by positivity) hr1
    have hnr : (1 - c₂) * (n : ℝ) ≤ (n : ℝ) - (r n : ℝ) := by linarith
    have h1c2_pos : 0 < 1 - c₂ := sub_pos.mpr hc2
    have hnr_pos : (0 : ℝ) < (n : ℝ) - (r n : ℝ) := lt_of_lt_of_le (by positivity) hnr
    rw [div_lt_one hr_pos] at hmr1
    rw [div_lt_one hnr_pos] at hmnr1
    refine ⟨by exact_mod_cast hmr1, ?_⟩
    have : (r n : ℝ) + (m n : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hlog_diff_lim :
      Tendsto
        (fun n : ℕ ↦
          (Real.log (levelWalkCount n (r n) (m n) (j n))) / (m n : ℝ) -
            Real.log (2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ)))))
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_full hhigh_full ?_ ?_
    · filter_upwards [hev_m1, hev_uv, hev_mr_lt] with n hm1 ⟨huv, huj, _⟩ ⟨hmr, hrmn⟩
      exact (log_levelWalkCount_sandwich hm1 hmr hrmn huv huj).2.1
    · filter_upwards [hev_m1, hev_uv, hev_mr_lt] with n hm1 ⟨huv, huj, _⟩ ⟨hmr, hrmn⟩
      exact (log_levelWalkCount_sandwich hm1 hmr hrmn huv huj).2.2
  have hexp_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.exp ((Real.log (levelWalkCount n (r n) (m n) (j n))) / (m n : ℝ) -
            Real.log (2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))))))
        atTop (nhds 1) := by
    have h := ((Real.continuous_exp.tendsto 0).comp hlog_diff_lim).congr fun _ ↦ rfl
    rwa [Real.exp_zero] at h
  refine hexp_lim.congr' ?_
  filter_upwards [hev_m1, hev_uv, hev_mr_lt] with n hm1 ⟨huv, huj, _⟩ ⟨hmr, hrmn⟩
  have hP_pos := (log_levelWalkCount_sandwich hm1 hmr hrmn huv huj).1
  have hr_pos : (0 : ℝ) < (r n : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < r n)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r n : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - r n)
  have htarget_pos : 0 < 2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ))) := by positivity
  rw [Real.exp_sub, Real.exp_log htarget_pos,
    show Real.log (levelWalkCount n (r n) (m n) (j n)) / (m n : ℝ) =
      Real.log (levelWalkCount n (r n) (m n) (j n)) * (1 / (m n : ℝ)) by ring,
    ← Real.rpow_def_of_pos hP_pos]

/-- **Proposition 2 — Uniform Version**:
For integer sequences $\omega(1) \le m_n \le o(n)$, $|j_n| = o(m_n)$, and $m_n \equiv j_n \pmod 2$,
the additive $o(n)$ error in Proposition 2 holds uniformly over all levels $0 \le r \le n$:
for every $\varepsilon > 0$, eventually for all $n$ and every $0 \le r \le n$,
$$\left|\frac{(P_{r, m_n, j_n})^{1 / m_n} - 2 \sqrt{r (n - r)}}{n}\right| < \varepsilon.$$ -/
theorem prop_num_walks_uniform {j : ℕ → ℤ} {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hj_zero : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (m n : ℝ)) atTop (nhds 0))
    (hparity : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - j n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, 0 ≤ r → r ≤ (n : ℤ) →
      |((levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) -
        2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) / (n : ℝ)| < ε := by
  have hev_m1 : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  have hj_abs_zero : Tendsto (fun n : ℕ ↦ |(j n : ℝ) / (m n : ℝ)|) atTop (nhds 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).comp hj_zero
    rw [abs_zero] at h
    exact h
  obtain ⟨u, v, hev_uv, hv_lim, hu_lim, hchoose_lim⟩ := upDown_asymptotics hm_top hj_zero hparity
  have hev_u4 : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) ≤ (u n : ℝ) / (m n : ℝ) :=
    (hu_lim.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hev_v4 : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) ≤ (v n : ℝ) / (m n : ℝ) :=
    (hv_lim.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  intro ε hε
  let η : ℝ := min (1 / 4) ((ε / 4) ^ 4 / 2)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have h2η_pos : 0 < 2 * η := by linarith
  have h2η_le1 : 2 * η ≤ 1 := by linarith
  have h2η_le_eps : 2 * η ≤ (ε / 4) ^ 4 := by
    have : η ≤ (ε / 4) ^ 4 / 2 := min_le_right _ _
    linarith
  have hpow_eps : 2 * (2 * η) ^ (1 / 4 : ℝ) ≤ ε / 2 := by
    have h1 : (2 * η) ^ (1 / 4 : ℝ) ≤ ((ε / 4) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow h2η_pos.le h2η_le_eps (by norm_num)
    have h2 : ((ε / 4) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = ε / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hsqrt_eps : 2 * Real.sqrt η ≤ ε / 2 := by
    have h1 : Real.sqrt η ≤ (2 * η) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc η ^ (1 / 2 : ℝ) ≤ (2 * η) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hη.le (by linarith) (by norm_num)
        _ ≤ (2 * η) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h2η_pos h2η_le1 (by norm_num)
    linarith
  have hexp_cont := Metric.tendsto_nhds_nhds.mp (Real.continuous_exp.tendsto 0) ε hε
  obtain ⟨δ, hδ, hδ_exp⟩ := hexp_cont
  let q : ℕ → ℝ := fun n ↦ (m n : ℝ) / (η * (n : ℝ))
  have hq_zero : Tendsto q atTop (nhds 0) := by
    have h := hm_zero.const_mul (1 / η)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [q, one_div_mul_eq_div, div_div, mul_comm (n : ℝ) η]
  have hlog_one : Tendsto Real.log (nhds 1) (nhds 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto
  have hlog_sub_q : Tendsto (fun n : ℕ ↦ Real.log (1 - q n)) atTop (nhds 0) :=
    hlog_one.comp (by simpa using tendsto_const_nhds.sub hq_zero)
  have hlog_add_q : Tendsto (fun n : ℕ ↦ Real.log (1 + q n)) atTop (nhds 0) :=
    hlog_one.comp (by simpa using tendsto_const_nhds.add hq_zero)
  let M : ℝ := Real.log ((1 - η) / η)
  have hjM_zero : Tendsto (fun n : ℕ ↦ |(j n : ℝ) / (m n : ℝ)| * M) atTop (nhds 0) := by
    simpa using hj_abs_zero.mul_const M
  let loSeq : ℕ → ℝ := fun n ↦
    (Real.log ((m n).choose (v n) : ℝ) / (m n : ℝ) - Real.log 2) +
      Real.log (1 - q n) - |(j n : ℝ) / (m n : ℝ)| * M
  let hiSeq : ℕ → ℝ := fun n ↦
    (Real.log ((m n).choose (v n) : ℝ) / (m n : ℝ) - Real.log 2) +
      Real.log (1 + q n) + |(j n : ℝ) / (m n : ℝ)| * M
  have hlo_zero : Tendsto loSeq atTop (nhds 0) := by
    simpa [loSeq] using (hchoose_lim.add hlog_sub_q).sub hjM_zero
  have hhi_zero : Tendsto hiSeq atTop (nhds 0) := by
    simpa [hiSeq] using (hchoose_lim.add hlog_add_q).add hjM_zero
  have hev_lo : ∀ᶠ n : ℕ in atTop, -δ < loSeq n :=
    hlo_zero.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ))
  have hev_hi : ∀ᶠ n : ℕ in atTop, hiSeq n < δ :=
    hhi_zero.eventually (gt_mem_nhds hδ)
  have hev_mn : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n : ℝ) < η / 2 :=
    hm_zero.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [eventually_ge_atTop 1, hev_m1, hev_uv, hev_u4, hev_v4,
    hev_mn, hev_lo, hev_hi] with n hn1 hm1 ⟨huv, huj, _⟩ hu4 hv4 hmn hlo hhi r hr0 hrn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by positivity
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hnr_nn : (0 : ℝ) ≤ (n : ℝ) - (r : ℝ) := by linarith
  by_cases hbd : (r : ℝ) < η * (n : ℝ) ∨ (n : ℝ) - (r : ℝ) < η * (n : ℝ)
  · have hA_nn : 0 ≤ (levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) / (n : ℝ) := by
      have hP_nn : 0 ≤ levelWalkCount n r (m n) (j n) := by
        rw [levelWalkCount_def]
        exact levelWalkRec_nonneg (m n) hr0 hrn _
      exact div_nonneg (Real.rpow_nonneg hP_nn _) hn_pos.le
    have hA_le : (levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) / (n : ℝ) ≤ ε / 2 :=
      (boundary_walk_root_le hn1 hm1 hη hη4 hr0 hrn huv huj (by linarith) hu4 hv4 hbd).trans
        hpow_eps
    have hB_nn : 0 ≤ 2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) / (n : ℝ) := by positivity
    have hB_le : 2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) / (n : ℝ) ≤ ε / 2 := by
      have hprod : (r : ℝ) * ((n : ℝ) - (r : ℝ)) ≤ η * (n : ℝ) ^ 2 := by
        rcases hbd with hlt | hlt
        · calc (r : ℝ) * ((n : ℝ) - (r : ℝ)) ≤ (η * (n : ℝ)) * (n : ℝ) :=
                mul_le_mul hlt.le (by linarith) hnr_nn (by positivity)
            _ = η * (n : ℝ) ^ 2 := by ring
        · calc (r : ℝ) * ((n : ℝ) - (r : ℝ)) ≤ (n : ℝ) * (η * (n : ℝ)) :=
                mul_le_mul hr_le hlt.le hnr_nn hn_pos.le
            _ = η * (n : ℝ) ^ 2 := by ring
      have hsq := Real.sqrt_le_sqrt hprod
      rw [Real.sqrt_mul hη.le, Real.sqrt_sq hn_pos.le] at hsq
      have hdiv : 2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) / (n : ℝ) ≤
          2 * Real.sqrt η := by
        rw [div_le_iff₀ hn_pos]
        linarith
      exact hdiv.trans hsqrt_eps
    have hsplit :
        ((levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) -
            2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) / (n : ℝ) =
          (levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) / (n : ℝ) -
            2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) / (n : ℝ) :=
      sub_div _ _ _
    rw [hsplit]
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) (half_lt_self hε)
  · push Not at hbd
    obtain ⟨hr_low, hnr_low⟩ := hbd
    have hm_lt : (m n : ℝ) < (η / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmn
    have hmr : (m n : ℤ) < r := by
      have : (m n : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast this
    have hrmn : r + (m n : ℤ) < (n : ℤ) := by
      have : (r : ℝ) + (m n : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨hP_pos, hsand_low, hsand_high⟩ := log_levelWalkCount_sandwich hm1 hmr hrmn huv huj
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_low
    have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := lt_of_lt_of_le (by positivity) hnr_low
    have hq_lt : q n < 1 / 2 := by
      dsimp only [q]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h1q_pos : 0 < 1 - q n := by linarith
    have hmr_le_q : (m n : ℝ) / (r : ℝ) ≤ q n :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hr_low
    have hmnr_le_q : (m n : ℝ) / ((n : ℝ) - (r : ℝ)) ≤ q n :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hnr_low
    have huv_one : (u n : ℝ) / (m n : ℝ) + (v n : ℝ) / (m n : ℝ) = 1 := by
      have huv_r : (u n : ℝ) + (v n : ℝ) = (m n : ℝ) := by exact_mod_cast huv
      rw [← add_div, huv_r, div_self hm_pos.ne']
    have hlog_sub_low :
        Real.log (1 - q n) ≤
          ((u n : ℝ) / (m n : ℝ)) * Real.log (1 - (m n : ℝ) / ((n : ℝ) - (r : ℝ))) +
            ((v n : ℝ) / (m n : ℝ)) * Real.log (1 - (m n : ℝ) / (r : ℝ)) := by
      have h1 : Real.log (1 - q n) ≤ Real.log (1 - (m n : ℝ) / ((n : ℝ) - (r : ℝ))) :=
        Real.log_le_log h1q_pos (by linarith)
      have h2 : Real.log (1 - q n) ≤ Real.log (1 - (m n : ℝ) / (r : ℝ)) :=
        Real.log_le_log h1q_pos (by linarith)
      calc Real.log (1 - q n)
          = ((u n : ℝ) / (m n : ℝ)) * Real.log (1 - q n) +
              ((v n : ℝ) / (m n : ℝ)) * Real.log (1 - q n) := by
            rw [← add_mul, huv_one, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hlog_add_high :
        ((u n : ℝ) / (m n : ℝ)) * Real.log (1 + (m n : ℝ) / ((n : ℝ) - (r : ℝ))) +
            ((v n : ℝ) / (m n : ℝ)) * Real.log (1 + (m n : ℝ) / (r : ℝ)) ≤
          Real.log (1 + q n) := by
      have h1 : Real.log (1 + (m n : ℝ) / ((n : ℝ) - (r : ℝ))) ≤ Real.log (1 + q n) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (1 + (m n : ℝ) / (r : ℝ)) ≤ Real.log (1 + q n) :=
        Real.log_le_log (by positivity) (by linarith)
      calc ((u n : ℝ) / (m n : ℝ)) * Real.log (1 + (m n : ℝ) / ((n : ℝ) - (r : ℝ))) +
            ((v n : ℝ) / (m n : ℝ)) * Real.log (1 + (m n : ℝ) / (r : ℝ))
          ≤ ((u n : ℝ) / (m n : ℝ)) * Real.log (1 + q n) +
              ((v n : ℝ) / (m n : ℝ)) * Real.log (1 + q n) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = Real.log (1 + q n) := by rw [← add_mul, huv_one, one_mul]
    have h1η_pos : 0 < 1 - η := by linarith
    have habs_log_ratio : |Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ))| ≤ M := by
      have hratio_low : η / (1 - η) ≤ ((n : ℝ) - (r : ℝ)) / (r : ℝ) := by
        rw [div_le_div_iff₀ h1η_pos hr_pos]
        have hr_hi : (r : ℝ) ≤ (1 - η) * (n : ℝ) := by linarith
        calc η * (r : ℝ) ≤ η * ((1 - η) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hr_hi hη.le
          _ = (η * (n : ℝ)) * (1 - η) := by ring
          _ ≤ ((n : ℝ) - (r : ℝ)) * (1 - η) := mul_le_mul_of_nonneg_right hnr_low h1η_pos.le
      have hratio_high : ((n : ℝ) - (r : ℝ)) / (r : ℝ) ≤ (1 - η) / η := by
        rw [div_le_div_iff₀ hr_pos hη]
        have hnr_hi : (n : ℝ) - (r : ℝ) ≤ (1 - η) * (n : ℝ) := by linarith
        calc ((n : ℝ) - (r : ℝ)) * η ≤ ((1 - η) * (n : ℝ)) * η :=
              mul_le_mul_of_nonneg_right hnr_hi hη.le
          _ = (1 - η) * (η * (n : ℝ)) := by ring
          _ ≤ (1 - η) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_low h1η_pos.le
      have hlog_neg : Real.log (η / (1 - η)) = -M := by
        dsimp only [M]
        rw [Real.log_div hη.ne' h1η_pos.ne', Real.log_div h1η_pos.ne' hη.ne']
        ring
      rw [abs_le]
      exact ⟨hlog_neg ▸ Real.log_le_log (div_pos hη h1η_pos) hratio_low,
        Real.log_le_log (div_pos hnr_pos hr_pos) hratio_high⟩
    have hj_term_abs :
        |((j n : ℝ) / (2 * (m n : ℝ))) * Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ))| ≤
          |(j n : ℝ) / (m n : ℝ)| * M := by
      rw [abs_mul, show (j n : ℝ) / (2 * (m n : ℝ)) = ((j n : ℝ) / (m n : ℝ)) / 2 by ring,
        abs_div, show |(2 : ℝ)| = 2 by norm_num]
      calc |(j n : ℝ) / (m n : ℝ)| / 2 * |Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ))|
          ≤ |(j n : ℝ) / (m n : ℝ)| * |Real.log (((n : ℝ) - (r : ℝ)) / (r : ℝ))| :=
            mul_le_mul_of_nonneg_right (half_le_self (abs_nonneg _)) (abs_nonneg _)
        _ ≤ |(j n : ℝ) / (m n : ℝ)| * M :=
            mul_le_mul_of_nonneg_left habs_log_ratio (abs_nonneg _)
    let D : ℝ := (Real.log (levelWalkCount n r (m n) (j n))) / (m n : ℝ) -
      Real.log (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))))
    have hD_abs : |D| < δ := by
      have hj_lo := (abs_le.mp hj_term_abs).1
      have hj_hi := (abs_le.mp hj_term_abs).2
      have hD_lo : loSeq n ≤ D := by dsimp only [loSeq, D]; linarith
      have hD_hi : D ≤ hiSeq n := by dsimp only [hiSeq, D]; linarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hexp_lt : |Real.exp D - 1| < ε := by
      have h := hδ_exp (by simpa [Real.dist_eq] using hD_abs)
      simpa [Real.dist_eq, Real.exp_zero] using h
    have htarget_pos : 0 < 2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) := by positivity
    have hexp_eq :
        Real.exp D =
          (levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) /
            (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) := by
      dsimp only [D]
      rw [Real.exp_sub, Real.exp_log htarget_pos,
        show Real.log (levelWalkCount n r (m n) (j n)) / (m n : ℝ) =
          Real.log (levelWalkCount n r (m n) (j n)) * (1 / (m n : ℝ)) by ring,
        ← Real.rpow_def_of_pos hP_pos]
    have htarget_le : 2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have hsq : 4 * ((r : ℝ) * ((n : ℝ) - (r : ℝ))) ≤ (n : ℝ) ^ 2 := by
        have : 0 ≤ ((n : ℝ) - 2 * (r : ℝ)) ^ 2 := sq_nonneg _
        linarith
      have hle := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq hn_pos.le] at hle
      exact hle
    have hfac :
        ((levelWalkCount n r (m n) (j n)) ^ (1 / (m n : ℝ)) -
            2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ)))) / (n : ℝ) =
          (Real.exp D - 1) *
            (2 * Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ))) / (n : ℝ)) := by
      rw [hexp_eq]
      field_simp [htarget_pos.ne', hn_pos.ne']
    rw [hfac, abs_mul, abs_of_pos (div_pos htarget_pos hn_pos)]
    exact (mul_le_of_le_one_right (abs_nonneg _) htarget_le).trans_lt hexp_lt

/-- **Proposition 2 — Supremum Error Form**:
The maximum over all levels $0 \le k \le n$ of the normalized error in Proposition 2 converges to
$0$ as $n \to \infty$. -/
theorem tendsto_sup_levelWalkCount_error {j : ℕ → ℤ} {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hj_zero : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (m n : ℝ)) atTop (nhds 0))
    (hparity : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - j n)) :
    Tendsto
      (fun n : ℕ ↦
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
          |((levelWalkCount n (k : ℤ) (m n) (j n)) ^ (1 / (m n : ℝ)) -
            2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) / (n : ℝ)|)
      atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [prop_num_walks_uniform hm_top hm_zero hj_zero hparity ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · refine (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa only [Int.cast_natCast] using hn (k : ℤ) (Int.natCast_nonneg k) (by exact_mod_cast hk_le)
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun k : ℕ ↦
        |((levelWalkCount n (k : ℤ) (m n) (j n)) ^ (1 / (m n : ℝ)) -
          2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) / (n : ℝ)|)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

/-- **Proposition 2**:
For every integer sequence $r_n$ eventually satisfying $0 \le r_n \le n$ (in particular whenever
$r_n = \Theta(n)$), together with $\omega(1) \le m_n \le o(n)$, $|j_n| = o(m_n)$, and
$m_n \equiv j_n \pmod 2$,
$$(P_{r_n, m_n, j_n})^{1 / m_n} = 2 \sqrt{r_n (n - r_n)} \pm o(n),$$
i.e.,
$$\frac{(P_{r_n, m_n, j_n})^{1 / m_n} - 2 \sqrt{r_n (n - r_n)}}{n} \to 0
  \quad \text{as } n \to \infty.$$ -/
theorem prop_num_walks {r j : ℕ → ℤ} {m : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ r n ∧ r n ≤ (n : ℤ))
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hj_zero : Tendsto (fun n : ℕ ↦ (j n : ℝ) / (m n : ℝ)) atTop (nhds 0))
    (hparity : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - j n)) :
    Tendsto
      (fun n : ℕ ↦
        ((levelWalkCount n (r n) (m n) (j n)) ^ (1 / (m n : ℝ)) -
          2 * Real.sqrt ((r n : ℝ) * ((n : ℝ) - (r n : ℝ)))) / (n : ℝ))
      atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hr, prop_num_walks_uniform hm_top hm_zero hj_zero hparity ε hε] with
    n ⟨hr0, hrn⟩ h
  rw [Real.dist_eq, sub_zero]
  exact h (r n) hr0 hrn

end Papers.arxiv_2303_16619
