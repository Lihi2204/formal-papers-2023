module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
public import Papers.arxiv_2310_16657.TwoBarrierReflection

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic


/-!
# Local Binomial Second-Difference and Grid Bounds

This module provides local Gaussian approximations for binomial second differences
`Δ2Choose m z` and discrete grid tail bounds supporting the bridge asymptotic limit
`Papers.arxiv_2310_16657.tendsto_mul_prob_eventC1` for equation `(3.1)` of
Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited
edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.single_term_secondDiff_sub_gaussian_le`: local Gaussian
  approximation for a single weighted second difference `(m : ℝ) * Δ2Choose m z * (1 / 2) ^ m`.
- `Papers.arxiv_2310_16657.sum_exp_sixteenth_grid_le`: Gaussian lattice sum bound.
- `Papers.arxiv_2310_16657.fifthIterSqrt`: five-fold iterated integer square root.
- `Papers.arxiv_2310_16657.card_near_pairs_le`: cardinality bound on near-grid index pairs.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equation `(3.1)` (lines 387–392): local binomial and grid
  estimates.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Second-difference identities and local Gaussian bounds -/

section LocalBinomialBounds

/-- Algebraic identity relating `Δ2Choose m k` to `m.choose k` for `2 ≤ k ≤ m`. -/
lemma delta2Choose_nat_eq {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    (Δ2Choose m (k : ℤ) : ℝ) * (((m - k + 1 : ℕ) : ℝ) * ((m - k + 2 : ℕ) : ℝ)) =
      (m.choose k : ℝ) * (((m : ℝ) - 2 * (k : ℝ) + 2) ^ 2 - ((m : ℝ) + 2)) := by
  have ht1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have ht2 : ((k : ℤ) - 2).toNat = k - 2 := by omega
  rw [Δ2Choose_def, intChoose_of_nonneg m (by omega), intChoose_of_nonneg m (by omega),
    intChoose_of_nonneg m (by omega), Int.toNat_natCast, ht1, ht2]
  have hn1 : m.choose k * k = m.choose (k - 1) * (m - k + 1) := by
    have h := Nat.choose_succ_right_eq m (k - 1)
    rw [show k - 1 + 1 = k by omega, show m - (k - 1) = m - k + 1 by omega] at h; exact h
  have hn2 : m.choose (k - 1) * (k - 1) = m.choose (k - 2) * (m - k + 2) := by
    have h := Nat.choose_succ_right_eq m (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, show m - (k - 2) = m - k + 2 by omega] at h; exact h
  have hc1 : (m.choose k : ℝ) * (k : ℝ) = (m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hn1
  have hc2 : (m.choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) =
      (m.choose (k - 2) : ℝ) * ((m - k + 2 : ℕ) : ℝ) := by
    exact_mod_cast hn2
  have hmk1 : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkm]; push_cast; ring
  have hmk2 : ((m - k + 2 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hkm]; push_cast; ring
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hmk1] at hc1 ⊢; rw [hmk2] at hc2 ⊢; rw [hk1_cast] at hc2; push_cast
  linear_combination
    2 * ((m : ℝ) - (k : ℝ) + 2) * hc1 - ((m : ℝ) - (k : ℝ) + 1) * hc2 - ((k : ℝ) - 1) * hc1

/-- Support and crude magnitude bound for `Δ2Choose m z` outside `[2, m]`. -/
lemma delta2Choose_outside_bound {m : ℕ} {z : ℤ} (hz_out : z < 2 ∨ (m : ℤ) < z) :
    (z < 0 ∨ (m : ℤ) + 2 < z → Δ2Choose m z = 0) ∧
      |(Δ2Choose m z : ℝ)| ≤ (m : ℝ) + 2 := by
  have hzero : z < 0 ∨ (m : ℤ) + 2 < z → Δ2Choose m z = 0 := by
    intro h; rw [Δ2Choose_def]
    rcases h with hz | hz
    · rw [intChoose_of_neg m hz, intChoose_of_neg m (by omega), intChoose_of_neg m (by omega)]; ring
    · rw [intChoose_of_gt m (by omega), intChoose_of_gt m (by omega), intChoose_of_gt m (by omega)]
      ring
  refine ⟨hzero, ?_⟩
  by_cases hz0 : z < 0 ∨ (m : ℤ) + 2 < z
  · rw [hzero hz0, Int.cast_zero, abs_zero]; positivity
  · push Not at hz0; obtain ⟨hz_lo, hz_hi⟩ := hz0
    have hcases : z = 0 ∨ z = 1 ∨ z = (m : ℤ) + 1 ∨ z = (m : ℤ) + 2 := by
      rcases hz_out with h1 | h2 <;> omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [Δ2Choose_def, intChoose_of_nonneg m le_rfl, intChoose_of_neg m (by omega),
        intChoose_of_neg m (by omega)]
      simp only [Int.toNat_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero, sub_zero, add_zero,
        Int.cast_one, abs_one]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · rw [Δ2Choose_def, intChoose_of_nonneg m (by omega), intChoose_of_nonneg m (by omega),
        intChoose_of_neg m (by omega)]
      have h1 : (1 : ℤ).toNat = 1 := rfl
      have h0 : ((1 : ℤ) - 1).toNat = 0 := rfl
      rw [h1, h0, Nat.choose_one_right, Nat.choose_zero_right]
      push_cast; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    · by_cases hm0 : m = 0
      · subst hm0
        rw [Δ2Choose_def, intChoose_def, intChoose_def, intChoose_def]
        norm_num
      · rw [Δ2Choose_def, intChoose_of_gt m (by omega), intChoose_of_nonneg m (by omega),
          intChoose_of_nonneg m (by omega), show (((m : ℤ) + 1) - 1).toNat = m by omega,
          show (((m : ℤ) + 1) - 2).toNat = m - 1 by omega, Nat.choose_self]
        have hch_le : (m.choose (m - 1) : ℝ) ≤ (m : ℝ) := by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hch_nn : (0 : ℝ) ≤ (m.choose (m - 1) : ℝ) := Nat.cast_nonneg _
        push_cast; rw [abs_le]; constructor <;> linarith
    · rw [Δ2Choose_def, intChoose_of_gt m (by omega), intChoose_of_gt m (by omega),
        intChoose_of_nonneg m (by omega), show (((m : ℤ) + 2) - 2).toNat = m by omega,
        Nat.choose_self]
      push_cast; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma abs_choose_half_pow_sub_gaussian_le {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    |(m.choose k : ℝ) * (1 / 2 : ℝ) ^ m -
        (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) *
          Real.exp (-2 * ((k : ℝ) - (m : ℝ) / 2) ^ 2 / (m : ℝ))| ≤
      40000 / (m : ℝ) := by
  have hbin := ProbabilityTheory.abs_binomial_real_singleton_sub_gaussian_le hm (q := fairProb)
    (by norm_num [coe_fairProb]) (by norm_num [coe_fairProb]) k
  rw [binomial_real_singleton, coe_fairProb] at hbin
  have hhalf : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m - k) = (1 / 2 : ℝ) ^ m := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk]
  have hvar : (m : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) = (m : ℝ) / 4 := by ring
  have hsq : Real.sqrt (2 * Real.pi * ((m : ℝ) / 4)) = Real.sqrt (2 * Real.pi * (m : ℝ)) / 2 := by
    rw [show 2 * Real.pi * ((m : ℝ) / 4) = (2 * Real.pi * (m : ℝ)) * (1 / 4) by ring,
      Real.sqrt_mul (by positivity),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
    ring
  have h1 : 1 / Real.sqrt (2 * Real.pi * ((m : ℝ) / 4)) =
      2 / Real.sqrt (2 * Real.pi * (m : ℝ)) := by
    rw [hsq]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (m : ℝ))).ne']
  have h2 : -((k : ℝ) - (m : ℝ) * (1 / 2 : ℝ)) ^ 2 / (2 * ((m : ℝ) / 4)) =
      -2 * ((k : ℝ) - (m : ℝ) / 2) ^ 2 / (m : ℝ) := by ring
  rw [mul_assoc, hhalf, hvar, h1, h2] at hbin
  linarith [show 10000 / ((m : ℝ) / 4) = 40000 / (m : ℝ) by ring]

private lemma exp_add_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u + Real.exp (-u) ≤ 2 * Real.exp (u ^ 2 / 2) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · norm_num
  let g : ℝ → ℝ := fun s ↦ (1 + s) * Real.exp (-s) - (1 - s) * Real.exp s
  let g' : ℝ → ℝ := fun s ↦ s * (Real.exp s - Real.exp (-s))
  have hdg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    dsimp only [g, g']
    have h1 := ((hasDerivAt_id s).const_add 1).fun_mul (hasDerivAt_id s).fun_neg.exp
    have h2 :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_mul (hasDerivAt_id s).exp
    convert h1.fun_sub h2 using 1
    · simp
    · simp; ring
  let f : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2 / 2) * (Real.exp s + Real.exp (-s))
  let f' : ℝ → ℝ := fun s ↦ -Real.exp (-s ^ 2 / 2) * g s
  have hdf : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    dsimp only [f, f', g]
    have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-s) s := by
      convert ((hasDerivAt_pow 2 s).fun_neg.div_const 2) using 1
      norm_num; ring
    convert harg.exp.fun_mul ((hasDerivAt_id s).exp.fun_add (hasDerivAt_id s).fun_neg.exp) using 1
    · dsimp only [id]
    · dsimp only [id]; ring
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun s _ ↦ (hdf s).continuousAt.continuousWithinAt) (fun s _ ↦ hdf s)
  obtain ⟨d, hd, hgd⟩ := exists_hasDerivAt_eq_slope g g' hc.1
    (fun s _ ↦ (hdg s).continuousAt.continuousWithinAt) (fun s _ ↦ hdg s)
  have hgd_nn : 0 ≤ g' d := mul_nonneg hd.1.le
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hd.1])))
  have hgc_nn : 0 ≤ g c := by
    rw [eq_div_iff (sub_ne_zero.mpr hc.1.ne')] at hgd
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
    nlinarith [hc.1]
  have hfc_np : f' c ≤ 0 := by dsimp only [f']; nlinarith [Real.exp_pos (-c ^ 2 / 2)]
  have hfu : f u ≤ f 0 := by rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hfc; nlinarith
  simp only [f, neg_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, one_mul] at hfu
  calc Real.exp u + Real.exp (-u)
      = Real.exp (u ^ 2 / 2) * (Real.exp (-u ^ 2 / 2) * (Real.exp u + Real.exp (-u))) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (u ^ 2 / 2) * (1 + 1) := by gcongr
    _ = 2 * Real.exp (u ^ 2 / 2) := by ring

/-- Hoeffding/Chernoff upper bound on central-to-tail binomial probabilities. -/
lemma choose_half_pow_le_exp {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m / 2) :
    (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m ≤
      Real.exp (-2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkm : k ≤ m := by omega
  set t : ℝ := ((m : ℝ) - 2 * (k : ℝ)) / (m : ℝ)
  have ht_nn : 0 ≤ t := div_nonneg (by
    have : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ m)
    linarith) hm_pos.le
  have hbin_le :
      (m.choose k : ℝ) * Real.exp (-t * (k : ℝ)) * Real.exp (t * ((m - k : ℕ) : ℝ)) ≤
        (Real.exp (-t) + Real.exp t) ^ m := by
    rw [show (m.choose k : ℝ) * Real.exp (-t * (k : ℝ)) * Real.exp (t * ((m - k : ℕ) : ℝ)) =
        Real.exp (-t) ^ k * Real.exp t ^ (m - k) * (m.choose k : ℝ) by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf, add_pow]
    exact Finset.single_le_sum (f := fun j ↦ Real.exp (-t) ^ j * Real.exp t ^ (m - j) *
      (m.choose j : ℝ)) (fun j _ ↦ by positivity) (mem_range.mpr (by omega : k < m + 1))
  have hpow_le :
      (Real.exp (-t) + Real.exp t) ^ m ≤ (2 : ℝ) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
    calc (Real.exp (-t) + Real.exp t) ^ m = (Real.exp t + Real.exp (-t)) ^ m := by rw [add_comm]
      _ ≤ (2 * Real.exp (t ^ 2 / 2)) ^ m :=
          pow_le_pow_left₀ (by positivity) (exp_add_exp_neg_le ht_nn) m
      _ = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hexp_prod : Real.exp (-t * (k : ℝ)) * Real.exp (t * ((m - k : ℕ) : ℝ)) =
      Real.exp (((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ)) := by
    rw [← Real.exp_add, Nat.cast_sub hkm]; congr 1; dsimp only [t]; field_simp [hm_pos.ne']; ring
  have hrhs_eq :
      Real.exp ((m : ℝ) * t ^ 2 / 2) * Real.exp (-((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ)) =
        Real.exp (-2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; field_simp [hm_pos.ne']; ring
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : (m.choose k : ℝ) * Real.exp (((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ)) ≤
      (2 : ℝ) ^ m * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
    rw [← hexp_prod, ← mul_assoc]; exact hbin_le.trans hpow_le
  have h2 : (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m *
      Real.exp (((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ)) ≤ Real.exp ((m : ℝ) * t ^ 2 / 2) := by
    rw [one_div, inv_pow, mul_comm (m.choose k : ℝ), mul_assoc, inv_mul_le_iff₀ h2m]; exact h1
  calc (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m
      = ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ m *
          Real.exp (((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ))) *
          Real.exp (-((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp ((m : ℝ) * t ^ 2 / 2) *
          Real.exp (-((m : ℝ) - 2 * (k : ℝ)) ^ 2 / (m : ℝ)) := by gcongr
    _ = Real.exp (-2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) := hrhs_eq

private lemma abs_exp_neg_sub_exp_neg_le (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-min a b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show -a + -(b - a) = -b by ring] at hmul
    nlinarith [Real.exp_pos (-a)]
  · rw [min_eq_right hba, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hba), neg_sub]
    have h1 : 1 - (a - b) ≤ Real.exp (-(a - b)) := by linarith [Real.add_one_le_exp (-(a - b))]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-b)).le
    rw [← Real.exp_add, show -b + -(a - b) = -a by ring] at hmul
    nlinarith [Real.exp_pos (-b)]

/-- Elementary bound `(y ^ 2 + 2) * exp (-y ^ 2 / 4) ≤ 8 * exp (-y ^ 2 / 8)`. -/
lemma quad_exp_quarter_le (y : ℝ) :
    (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) ≤ 8 * Real.exp (-y ^ 2 / 8) := by
  have h1 : y ^ 2 / 8 + 1 ≤ Real.exp (y ^ 2 / 8) := Real.add_one_le_exp (y ^ 2 / 8)
  have h2 : y ^ 2 + 2 ≤ 8 * Real.exp (y ^ 2 / 8) := by linarith [Real.exp_pos (y ^ 2 / 8)]
  calc (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4)
      ≤ (8 * Real.exp (y ^ 2 / 8)) * Real.exp (-y ^ 2 / 4) := by gcongr
    _ = 8 * (Real.exp (y ^ 2 / 8) * Real.exp (-y ^ 2 / 4)) := by ring
    _ = 8 * Real.exp (-y ^ 2 / 8) := by rw [← Real.exp_add]; ring_nf

/-- Elementary bound `(y ^ 2 + 2) ^ 2 * exp (-y ^ 2 / 8) ≤ 1024 * exp (-y ^ 2 / 16)`. -/
lemma poly_exp_eighth_le (y : ℝ) :
    (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 8) ≤ 1024 * Real.exp (-y ^ 2 / 16) := by
  have h1 : y ^ 2 / 32 + 1 ≤ Real.exp (y ^ 2 / 32) := Real.add_one_le_exp (y ^ 2 / 32)
  have h2 : y ^ 2 + 2 ≤ 32 * Real.exp (y ^ 2 / 32) := by linarith [Real.exp_pos (y ^ 2 / 32)]
  calc (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 8)
      ≤ (32 * Real.exp (y ^ 2 / 32)) ^ 2 * Real.exp (-y ^ 2 / 8) := by gcongr
    _ = 1024 * ((Real.exp (y ^ 2 / 32) * Real.exp (y ^ 2 / 32)) * Real.exp (-y ^ 2 / 8)) := by
          ring
    _ = 1024 * Real.exp (-y ^ 2 / 16) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; congr 1; ring

private lemma geom_sum_exp_le {u : ℝ} (hu0 : 0 < u) (N : ℕ) :
    ∑ d ∈ Finset.range N, Real.exp (-u * ((d : ℝ) + 1)) ≤ 4 / u := by
  by_cases hu1 : u ≤ 1
  · set q : ℝ := Real.exp (-u)
    have hq0 : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 1 - u / 2 := by
      have he : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      rw [show q = (Real.exp u)⁻¹ by dsimp only [q]; rw [← Real.exp_neg]]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by nlinarith)
    have hgeom : Summable fun d : ℕ ↦ q ^ d := summable_geometric_of_lt_one hq0.le (by linarith)
    have hinv : (1 - q)⁻¹ ≤ 2 / u :=
      inv_le_of_inv_le₀ (by positivity) (by rw [inv_div]; linarith)
    calc ∑ d ∈ Finset.range N, Real.exp (-u * ((d : ℝ) + 1))
        ≤ ∑ d ∈ Finset.range N, q ^ d := by
          refine sum_le_sum fun d _ ↦ ?_
          dsimp only [q]; rw [← Real.exp_nat_mul, Real.exp_le_exp]
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
      _ ≤ (1 - q)⁻¹ := (hgeom.sum_le_tsum (range N) (fun _ _ ↦ by positivity)).trans_eq
          (tsum_geometric_of_lt_one hq0.le (by linarith))
      _ ≤ 2 / u := hinv
      _ ≤ 4 / u := by gcongr; norm_num
  · push Not at hu1
    set q : ℝ := Real.exp (-1)
    have hq0 : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hq_le : q ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      dsimp only [q]; rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_div]; linarith)
    have hgeom : Summable fun d : ℕ ↦ q ^ d := summable_geometric_of_lt_one hq0.le hq_lt1
    have hinv : (1 - q)⁻¹ ≤ 2 :=
      inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hexp_u : Real.exp (-u) ≤ 1 / u := by
      have he : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      rw [Real.exp_neg, one_div]; exact inv_anti₀ hu0 he
    calc ∑ d ∈ Finset.range N, Real.exp (-u * ((d : ℝ) + 1))
        ≤ ∑ d ∈ Finset.range N, Real.exp (-u) * q ^ d := by
          refine sum_le_sum fun d _ ↦ ?_
          dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
      _ = Real.exp (-u) * ∑ d ∈ Finset.range N, q ^ d := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (-u) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((hgeom.sum_le_tsum (range N) (fun _ _ ↦ by positivity)).trans_eq
              (tsum_geometric_of_lt_one hq0.le hq_lt1)) (Real.exp_pos _).le
      _ ≤ (1 / u) * 2 := by gcongr
      _ ≤ 4 / u := by rw [one_div_mul_eq_div]; gcongr; norm_num

private lemma sum_inv_succ_le_log (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (1 / ((j : ℝ) + 1)) ≤ 1 + Real.log ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / (((N + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (((N + 1 : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1) := by
      have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div hpos2.ne' hpos1.ne', Real.le_log_iff_exp_le (div_pos hpos2 hpos1)]
      have hexp : Real.exp (1 / (((N + 1 : ℕ) : ℝ) + 1)) ≤
          (1 - 1 / (((N + 1 : ℕ) : ℝ) + 1))⁻¹ := by
        have h1 : 1 - 1 / (((N + 1 : ℕ) : ℝ) + 1) ≤
            Real.exp (-(1 / (((N + 1 : ℕ) : ℝ) + 1))) := by
          linarith [Real.add_one_le_exp (-(1 / (((N + 1 : ℕ) : ℝ) + 1)))]
        have hden : 0 < 1 - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
          rw [sub_pos, div_lt_one hpos2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
        rw [Real.exp_neg] at h1
        have h2 := inv_anti₀ hden h1
        rwa [inv_inv] at h2
      refine hexp.trans ?_
      have hden : 0 < 1 - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
        rw [sub_pos, div_lt_one hpos2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [inv_le_comm₀ hden (div_pos hpos2 hpos1), inv_div]
      push_cast; field_simp [hpos1.ne', hpos2.ne']; linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith

/-- Elementary bound `Real.log x ≤ 4 * √(√x)` for `1 ≤ x`. -/
lemma log_le_four_fourth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set t : ℝ := Real.sqrt (Real.sqrt x)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx)
  have ht_pow : t ^ 4 = x := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by dsimp only [t]; rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      _ = x := Real.sq_sqrt (by linarith)
  have hlog_t : Real.log t ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t)]
  rw [← ht_pow, Real.log_pow]; push_cast; linarith

end LocalBinomialBounds

/-! ### Asymptotic limit `(3.1)` for strict interior random walk bridges -/

section BridgeLimit

private lemma prob_central_sub_gaussian_le {m k : ℕ} {y : ℝ} (hm : 16 ≤ m) (hkm : k ≤ m)
    (hy_nn : 0 ≤ y) (hmk_eq : (m : ℝ) - 2 * (k : ℝ) + 2 = y * Real.sqrt (m : ℝ)) :
    |(m.choose k : ℝ) * (1 / 2 : ℝ) ^ m -
        (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) * Real.exp (-y ^ 2 / 2)| ≤
      40000 / (m : ℝ) + 8 * (y + 1) / (m : ℝ) * Real.exp (-y ^ 2 / 4) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  set P₁ : ℝ := (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m
  set P₂ : ℝ := (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) * Real.exp (-y ^ 2 / 2)
  set G₀ : ℝ := (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) *
    Real.exp (-2 * ((k : ℝ) - (m : ℝ) / 2) ^ 2 / (m : ℝ))
  have hbin := abs_choose_half_pow_sub_gaussian_le (by omega) hkm
  have harg_eq : -2 * ((k : ℝ) - (m : ℝ) / 2) ^ 2 / (m : ℝ) =
      -((y * Real.sqrt (m : ℝ) - 2) ^ 2 / (2 * (m : ℝ))) := by
    have : (k : ℝ) - (m : ℝ) / 2 = -(y * Real.sqrt (m : ℝ) - 2) / 2 := by linarith only [hmk_eq]
    rw [this]; ring
  set a : ℝ := (y * Real.sqrt (m : ℝ) - 2) ^ 2 / (2 * (m : ℝ))
  set b₀ : ℝ := y ^ 2 / 2
  have ha_nn : 0 ≤ a := by positivity
  have hb₀_nn : 0 ≤ b₀ := by positivity
  have ha_ge : y ^ 2 / 4 - 4 / (m : ℝ) ≤ a := by
    dsimp only [a]
    rw [div_sub_div _ _ (by norm_num) hm_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_ineq : 0 ≤ (y * Real.sqrt (m : ℝ) - 4) ^ 2 := sq_nonneg _
    have h1 : (y * Real.sqrt (m : ℝ) - 4) ^ 2 =
        y ^ 2 * (Real.sqrt (m : ℝ) ^ 2) - 8 * y * Real.sqrt (m : ℝ) + 16 := by ring
    rw [hs_sq] at h1
    have h2 : (y * Real.sqrt (m : ℝ) - 2) ^ 2 =
        y ^ 2 * (Real.sqrt (m : ℝ) ^ 2) - 4 * y * Real.sqrt (m : ℝ) + 4 := by ring
    rw [hs_sq] at h2
    have h3 : y ^ 2 * (m : ℝ) - 16 ≤ 2 * (y ^ 2 * (m : ℝ) - 4 * y * Real.sqrt (m : ℝ) + 4) := by
      linarith only [hsq_ineq, h1]
    nlinarith only [h2, h3, hm_pos]
  have h4m_pos : 0 ≤ 4 / (m : ℝ) := by positivity
  have hmin_ge : y ^ 2 / 4 - 4 / (m : ℝ) ≤ min a b₀ :=
    le_min ha_ge (by dsimp only [b₀]; linarith only [sq_nonneg y, h4m_pos])
  have hexp_min : Real.exp (-min a b₀) ≤ 2 * Real.exp (-y ^ 2 / 4) := by
    calc Real.exp (-min a b₀) ≤ Real.exp (-(y ^ 2 / 4 - 4 / (m : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith only [hmin_ge])
      _ = Real.exp (4 / (m : ℝ)) * Real.exp (-y ^ 2 / 4) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ 2 * Real.exp (-y ^ 2 / 4) := by
          gcongr
          have h4m : 4 / (m : ℝ) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith only [hm16]
          have he0 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
            have h0 := Real.add_one_le_exp (-(1 / 4 : ℝ))
            rw [Real.exp_neg] at h0; linarith only [h0]
          have hinv : Real.exp (1 / 4 : ℝ) ≤ 2 := by
            have h1 := mul_le_mul_of_nonneg_left he0 (Real.exp_pos (1 / 4 : ℝ)).le
            rw [mul_inv_cancel₀ (Real.exp_pos (1 / 4 : ℝ)).ne'] at h1
            linarith only [h1]
          exact (Real.exp_le_exp.mpr h4m).trans (by linarith only [hinv])
  have hab_diff : |a - b₀| ≤ 2 * (y + 1) / Real.sqrt (m : ℝ) := by
    have hid : a - b₀ = (4 - 4 * y * Real.sqrt (m : ℝ)) / (2 * (m : ℝ)) := by
      dsimp only [a, b₀]; field_simp [hm_pos.ne']
      have h1 : (y * Real.sqrt (m : ℝ) - 2) ^ 2 =
          y ^ 2 * (Real.sqrt (m : ℝ) ^ 2) - 4 * y * Real.sqrt (m : ℝ) + 4 := by ring
      rw [hs_sq] at h1; linarith only [h1]
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ)), div_le_iff₀ (by positivity)]
    have habs4 : |4 - 4 * y * Real.sqrt (m : ℝ)| ≤ 4 * (y + 1) * Real.sqrt (m : ℝ) := by
      have hs1 : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hm16])
      rw [abs_le]; constructor <;> nlinarith only [hy_nn, hs1]
    calc |4 - 4 * y * Real.sqrt (m : ℝ)|
        ≤ 4 * (y + 1) * Real.sqrt (m : ℝ) := habs4
      _ = (2 * (y + 1) / Real.sqrt (m : ℝ)) * (2 * (m : ℝ)) := by
          field_simp [hs_pos.ne']; rw [hs_sq]; ring
  have hG₀_sub : |G₀ - P₂| ≤ 8 * (y + 1) / (m : ℝ) * Real.exp (-y ^ 2 / 4) := by
    have hcoef_le : 2 / Real.sqrt (2 * Real.pi * (m : ℝ)) ≤ 2 / Real.sqrt (m : ℝ) := by
      have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hsq_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) := by
        calc Real.sqrt (m : ℝ) = Real.sqrt 1 * Real.sqrt (m : ℝ) := by simp
          _ ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) := by gcongr
          _ = Real.sqrt (2 * Real.pi * (m : ℝ)) := (Real.sqrt_mul (by positivity) _).symm
      gcongr
    have hP₂ : P₂ = (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) * Real.exp (-b₀) := by
      dsimp only [P₂, b₀]; congr 2; ring
    have hG₀ : G₀ = (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) * Real.exp (-a) := by
      dsimp only [G₀, a]; rw [harg_eq]
    rw [hG₀, hP₂, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / Real.sqrt (2 * Real.pi * (m : ℝ)))]
    calc (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) * |Real.exp (-a) - Real.exp (-b₀)|
        ≤ (2 / Real.sqrt (m : ℝ)) * (|a - b₀| * Real.exp (-min a b₀)) := by
          gcongr; exact abs_exp_neg_sub_exp_neg_le a b₀
      _ ≤ (2 / Real.sqrt (m : ℝ)) *
            ((2 * (y + 1) / Real.sqrt (m : ℝ)) * (2 * Real.exp (-y ^ 2 / 4))) := by
          gcongr
      _ = 8 * (y + 1) / (m : ℝ) * Real.exp (-y ^ 2 / 4) := by
          field_simp [hs_pos.ne']; rw [hs_sq]; ring
  have htri := abs_sub_le P₁ G₀ P₂
  dsimp only [P₁, G₀] at htri hbin hG₀_sub
  linarith only [htri, hbin, hG₀_sub]

/-- Local Gaussian approximation for a single weighted binomial second difference. -/
lemma single_term_secondDiff_sub_gaussian_le {m r j : ℕ} (hm : 16 ≤ m) (hr : r ≤ m / 2)
    (hz2 : (2 : ℤ) ≤ (r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ)) :
    let b : ℕ := m - 2 * r + 2
    let x : ℝ := (b : ℝ) / Real.sqrt (m : ℝ)
    let y : ℝ := (2 * (j : ℝ) + 1) * x
    let z : ℤ := (r : ℤ) - (j : ℤ) * (b : ℤ)
    |(m : ℝ) * (Δ2Choose m z : ℝ) * (1 / 2 : ℝ) ^ m -
        (4 / Real.sqrt (2 * Real.pi)) * (((y ^ 2 - 1) * Real.exp (-y ^ 2 / 2)) *
          (2 / Real.sqrt (m : ℝ)))| ≤
      2000 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 8) / (m : ℝ) +
        160000 * (y ^ 2 + 2) / (m : ℝ) := by
  intro b x y z
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_ge4 : 4 ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hm)
  have hs_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  set k : ℕ := z.toNat
  have hk2 : 2 ≤ k := by dsimp only [k, z, b]; omega
  have hkr : k ≤ r := by
    have : 0 ≤ (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ) := by positivity
    have hz0 : (0 : ℤ) ≤ (r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ) := by omega
    have hzk : (k : ℤ) = (r : ℤ) - (j : ℤ) * ((m - 2 * r + 2 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg hz0
    omega
  have hkm : k ≤ m := by omega
  have hz_eq : z = (k : ℤ) := by dsimp only [k]; omega
  have hb_cast : (b : ℝ) = (m : ℝ) - 2 * (r : ℝ) + 2 := by
    dsimp only [b]; rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * r ≤ m), Nat.cast_mul]
    push_cast; ring
  have hk_cast : (k : ℝ) = (r : ℝ) - (j : ℝ) * (b : ℝ) := by
    have : (k : ℤ) = (r : ℤ) - (j : ℤ) * (b : ℤ) := by dsimp only [k, z]; omega
    exact_mod_cast this
  have hmk_eq : (m : ℝ) - 2 * (k : ℝ) + 2 = y * Real.sqrt (m : ℝ) := by
    dsimp only [y, x]
    rw [mul_assoc, div_mul_cancel₀ _ hs_pos.ne', hk_cast, hb_cast]; ring
  have hy_nn : 0 ≤ y := by dsimp only [y, x]; positivity
  set D : ℝ := ((m - k + 1 : ℕ) : ℝ) * ((m - k + 2 : ℕ) : ℝ)
  have hD_ge : (m : ℝ) ^ 2 / 4 ≤ D := by
    have h1 : (m : ℝ) / 2 ≤ ((m - k + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * ((m - k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m ≤ 2 * (m - k + 1))
      linarith
    have h2 : (m : ℝ) / 2 ≤ ((m - k + 2 : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * ((m - k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m ≤ 2 * (m - k + 2))
      linarith
    dsimp only [D]; nlinarith
  have hD_pos : 0 < D := by positivity
  set P₁ : ℝ := (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m
  set Q₁ : ℝ := (m : ℝ) * (y ^ 2 * (m : ℝ) - ((m : ℝ) + 2)) / D
  set P₂ : ℝ := (2 / Real.sqrt (2 * Real.pi * (m : ℝ))) * Real.exp (-y ^ 2 / 2)
  set Q₂ : ℝ := 4 * (y ^ 2 - 1)
  have hLHS : (m : ℝ) * (Δ2Choose m z : ℝ) * (1 / 2 : ℝ) ^ m = P₁ * Q₁ := by
    have hd2 := delta2Choose_nat_eq (m := m) (k := k) hk2 hkm
    rw [hz_eq]
    have hd2' : (Δ2Choose m (k : ℤ) : ℝ) =
        (m.choose k : ℝ) * (y ^ 2 * (m : ℝ) - ((m : ℝ) + 2)) / D := by
      rw [eq_div_iff hD_pos.ne', hd2, hmk_eq, mul_pow, hs_sq]
    rw [hd2']; dsimp only [P₁, Q₁]; ring
  have hRHS : (4 / Real.sqrt (2 * Real.pi)) * (((y ^ 2 - 1) * Real.exp (-y ^ 2 / 2)) *
      (2 / Real.sqrt (m : ℝ))) = P₂ * Q₂ := by
    have hsq2 : Real.sqrt (2 * Real.pi * (m : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by positivity) (m : ℝ)
    dsimp only [P₂, Q₂]; rw [hsq2]; ring
  have hQ₁_abs : |Q₁| ≤ 4 * (y ^ 2 + 2) := by
    dsimp only [Q₁]
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, abs_mul, abs_of_pos hm_pos]
    have hnum : |y ^ 2 * (m : ℝ) - ((m : ℝ) + 2)| ≤ (y ^ 2 + 2) * (m : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith only [sq_nonneg y, hm_pos, hm16]
    calc (m : ℝ) * |y ^ 2 * (m : ℝ) - ((m : ℝ) + 2)|
        ≤ (m : ℝ) * ((y ^ 2 + 2) * (m : ℝ)) := mul_le_mul_of_nonneg_left hnum hm_pos.le
      _ = 4 * (y ^ 2 + 2) * ((m : ℝ) ^ 2 / 4) := by ring
      _ ≤ 4 * (y ^ 2 + 2) * D := mul_le_mul_of_nonneg_left hD_ge (by positivity)
  have hQ₁_sub_Q₂ : |Q₁ - Q₂| ≤ 40 * (y ^ 2 + 2) ^ 2 / Real.sqrt (m : ℝ) := by
    have hD_expand : 4 * D - (m : ℝ) ^ 2 =
        (2 * y * Real.sqrt (m : ℝ) + 2) * (m : ℝ) +
          y * Real.sqrt (m : ℝ) * (y * Real.sqrt (m : ℝ) + 2) := by
      have h1 : 2 * ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) + y * Real.sqrt (m : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hkm]; push_cast; linarith only [hmk_eq]
      have h2 : 2 * ((m - k + 2 : ℕ) : ℝ) = (m : ℝ) + y * Real.sqrt (m : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub hkm]; push_cast; linarith only [hmk_eq]
      calc 4 * D - (m : ℝ) ^ 2
          = (2 * ((m - k + 1 : ℕ) : ℝ)) * (2 * ((m - k + 2 : ℕ) : ℝ)) - (m : ℝ) ^ 2 := by
            dsimp only [D]; ring
        _ = ((m : ℝ) + y * Real.sqrt (m : ℝ)) *
              ((m : ℝ) + y * Real.sqrt (m : ℝ) + 2) - (m : ℝ) ^ 2 := by
            rw [h1, h2]
        _ = _ := by ring
    have hD_diff_abs : |4 * D - (m : ℝ) ^ 2| ≤ 8 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [hD_expand, abs_of_nonneg (by positivity)]
      have hy1 : y ≤ y ^ 2 + 2 := by nlinarith only [sq_nonneg (y - 1)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have ht1 : 2 * y * (m : ℝ) * Real.sqrt (m : ℝ) ≤
          2 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by gcongr
      have ht2 : 2 * (m : ℝ) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
        nlinarith only [hs_ge4, hm_pos]
      have ht3 : y ^ 2 * (m : ℝ) ≤ (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by
        have : y ^ 2 * (m : ℝ) ≤ (y ^ 2 + 2) * (m : ℝ) := by nlinarith only [hm_pos]
        have hpos1 : 0 ≤ (y ^ 2 + 2) * (m : ℝ) := by positivity
        nlinarith only [this, hs_ge4, hpos1]
      have ht4 : 2 * y * Real.sqrt (m : ℝ) ≤
          2 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by
        have : 2 * y * Real.sqrt (m : ℝ) ≤ 2 * (y ^ 2 + 2) * Real.sqrt (m : ℝ) := by gcongr
        have hpos2 : 0 ≤ 2 * (y ^ 2 + 2) * Real.sqrt (m : ℝ) := by positivity
        nlinarith only [this, hm1, hpos2]
      have hposA : 0 ≤ (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
      have hposB : 0 ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
      calc (2 * y * Real.sqrt (m : ℝ) + 2) * (m : ℝ) +
            y * Real.sqrt (m : ℝ) * (y * Real.sqrt (m : ℝ) + 2)
          = 2 * y * (m : ℝ) * Real.sqrt (m : ℝ) + 2 * (m : ℝ) +
              y ^ 2 * (Real.sqrt (m : ℝ) ^ 2) + 2 * y * Real.sqrt (m : ℝ) := by ring
        _ = 2 * y * (m : ℝ) * Real.sqrt (m : ℝ) + 2 * (m : ℝ) +
              y ^ 2 * (m : ℝ) + 2 * y * Real.sqrt (m : ℝ) := by rw [hs_sq]
        _ ≤ 2 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) +
              2 * (m : ℝ) * Real.sqrt (m : ℝ) +
              (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) +
              2 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by linarith only [ht1, ht2, ht3, ht4]
        _ = 5 * ((y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ)) +
              2 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ ≤ 8 * ((y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ)) := by
              have hquad : 2 ≤ y ^ 2 + 2 := by linarith only [sq_nonneg y]
              nlinarith only [hposA, hposB, hquad]
        _ = 8 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ) := by ring
    have hdiff_id : Q₁ - Q₂ =
        (((m : ℝ) ^ 2 - 4 * D) * (y ^ 2 - 1) - 2 * (m : ℝ)) / D := by
      dsimp only [Q₁, Q₂]; rw [div_sub' hD_pos.ne']; congr 1; ring
    rw [hdiff_id, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have htri := abs_sub (((m : ℝ) ^ 2 - 4 * D) * (y ^ 2 - 1)) (2 * (m : ℝ))
    rw [abs_mul, abs_sub_comm ((m : ℝ) ^ 2) (4 * D),
      abs_of_pos (by positivity : 0 < 2 * (m : ℝ))] at htri
    have hy_sub1 : |y ^ 2 - 1| ≤ y ^ 2 + 2 := by
      rw [abs_le]; constructor <;> nlinarith only [sq_nonneg y]
    have hsq_ge1 : 1 ≤ (y ^ 2 + 2) ^ 2 := by nlinarith only [sq_nonneg y]
    calc |((m : ℝ) ^ 2 - 4 * D) * (y ^ 2 - 1) - 2 * (m : ℝ)|
        ≤ |4 * D - (m : ℝ) ^ 2| * |y ^ 2 - 1| + 2 * (m : ℝ) := htri
      _ ≤ (8 * (y ^ 2 + 2) * (m : ℝ) * Real.sqrt (m : ℝ)) * (y ^ 2 + 2) +
            2 * (y ^ 2 + 2) ^ 2 * (m : ℝ) := by
          gcongr
          nlinarith only [hsq_ge1, hm_pos]
      _ = 8 * ((y ^ 2 + 2) ^ 2 * (m : ℝ) * Real.sqrt (m : ℝ)) +
            2 * ((y ^ 2 + 2) ^ 2 * (m : ℝ)) := by ring
      _ ≤ 10 * (y ^ 2 + 2) ^ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
          have hs1 : 1 ≤ Real.sqrt (m : ℝ) := by linarith only [hs_ge4]
          have hposM : 0 ≤ (y ^ 2 + 2) ^ 2 * (m : ℝ) := by positivity
          have h1 : 2 * ((y ^ 2 + 2) ^ 2 * (m : ℝ)) ≤
              2 * ((y ^ 2 + 2) ^ 2 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
            nlinarith only [hs1, hposM]
          have hposC : 0 ≤ (y ^ 2 + 2) ^ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
          linarith only [h1, hposC,
            show 10 * (y ^ 2 + 2) ^ 2 * (m : ℝ) * Real.sqrt (m : ℝ) =
              10 * ((y ^ 2 + 2) ^ 2 * (m : ℝ) * Real.sqrt (m : ℝ)) by ring]
      _ = (40 * (y ^ 2 + 2) ^ 2 / Real.sqrt (m : ℝ)) * ((m : ℝ) ^ 2 / 4) := by
          field_simp [hs_pos.ne']; rw [hs_sq]; ring
      _ ≤ (40 * (y ^ 2 + 2) ^ 2 / Real.sqrt (m : ℝ)) * D := by gcongr
  have hP₂_le : P₂ ≤ 2 / Real.sqrt (m : ℝ) * Real.exp (-y ^ 2 / 2) := by
    have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hsq_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) := by
      calc Real.sqrt (m : ℝ) = Real.sqrt 1 * Real.sqrt (m : ℝ) := by simp
        _ ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) := by gcongr
        _ = Real.sqrt (2 * Real.pi * (m : ℝ)) := (Real.sqrt_mul (by positivity) _).symm
    dsimp only [P₂]; gcongr
  have hP₁_sub_P₂ : |P₁ - P₂| ≤
      40000 / (m : ℝ) + 8 * (y + 1) / (m : ℝ) * Real.exp (-y ^ 2 / 4) :=
    prob_central_sub_gaussian_le hm hkm hy_nn hmk_eq
  have hsplit : P₁ * Q₁ - P₂ * Q₂ = (P₁ - P₂) * Q₁ + P₂ * (Q₁ - Q₂) := by ring
  rw [hLHS, hRHS, hsplit]
  have hP₂_nn : 0 ≤ P₂ := by dsimp only [P₂]; positivity
  calc |(P₁ - P₂) * Q₁ + P₂ * (Q₁ - Q₂)|
      ≤ |(P₁ - P₂) * Q₁| + |P₂ * (Q₁ - Q₂)| := abs_add_le _ _
    _ = |P₁ - P₂| * |Q₁| + P₂ * |Q₁ - Q₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hP₂_nn]
    _ ≤ (40000 / (m : ℝ) + 8 * (y + 1) / (m : ℝ) * Real.exp (-y ^ 2 / 4)) * (4 * (y ^ 2 + 2)) +
          (2 / Real.sqrt (m : ℝ) * Real.exp (-y ^ 2 / 2)) *
            (40 * (y ^ 2 + 2) ^ 2 / Real.sqrt (m : ℝ)) := by
        gcongr
    _ = 160000 * (y ^ 2 + 2) / (m : ℝ) +
          (32 * (y + 1) * (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) +
            80 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 2)) / (m : ℝ) := by
        field_simp [hs_pos.ne']; rw [hs_sq]; ring
    _ ≤ 2000 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 8) / (m : ℝ) +
          160000 * (y ^ 2 + 2) / (m : ℝ) := by
        have hq := quad_exp_quarter_le y
        have hexp_le : Real.exp (-y ^ 2 / 2) ≤ Real.exp (-y ^ 2 / 4) :=
          Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg y])
        have hy1 : y + 1 ≤ y ^ 2 + 2 := by nlinarith only [sq_nonneg (y - 1)]
        have hnum_le : 32 * (y + 1) * (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) +
            80 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 2) ≤
            2000 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 8) := by
          calc 32 * (y + 1) * (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) +
                80 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 2)
              ≤ 32 * (y ^ 2 + 2) * (y ^ 2 + 2) * Real.exp (-y ^ 2 / 4) +
                  80 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 4) := by gcongr
            _ = 112 * (y ^ 2 + 2) * ((y ^ 2 + 2) * Real.exp (-y ^ 2 / 4)) := by ring
            _ ≤ 112 * (y ^ 2 + 2) * (8 * Real.exp (-y ^ 2 / 8)) := by gcongr
            _ ≤ 2000 * (y ^ 2 + 2) ^ 2 * Real.exp (-y ^ 2 / 8) := by
                have hq1 : 1 ≤ y ^ 2 + 2 := by nlinarith only [sq_nonneg y]
                have hposE : 0 ≤ (y ^ 2 + 2) * Real.exp (-y ^ 2 / 8) := by positivity
                nlinarith only [hq1, hposE]
        linarith only [div_le_div_of_nonneg_right hnum_le hm_pos.le]

/-- Upper bound for the discrete Gaussian grid sum over `(r, j)`. -/
lemma sum_exp_sixteenth_grid_le {m : ℕ} (hm : 16 ≤ m) :
    ∑ r ∈ Finset.Iic (m / 2), ∑ j ∈ Finset.range (m + 2),
      Real.exp (-((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 16) ≤
      144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_ge4 : 4 ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hm)
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (m + 2),
      (∑ r ∈ Finset.Iic (m / 2),
        Real.exp (-((2 * (j : ℝ) + 1) *
          (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 16)) ≤
      144 * Real.sqrt (m : ℝ) * (1 / ((j : ℝ) + 1)) := by
    intro j _
    set u : ℝ := (2 * (j : ℝ) + 1) / (2 * Real.sqrt (m : ℝ))
    have hu0 : 0 < u := by positivity
    have hterm : ∀ r ∈ Finset.Iic (m / 2),
        Real.exp (-((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 16) ≤
          Real.exp 1 * Real.exp (-u * (((m / 2 - r : ℕ) : ℝ) + 1)) := by
      intro r hr
      have hr_le : r ≤ m / 2 := mem_Iic.mp hr
      set d : ℕ := m / 2 - r
      have h2d : 2 * (d + 1) ≤ m - 2 * r + 2 := by
        have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
        dsimp only [d]; omega
      have hy_ge : u * ((d : ℝ) + 1) ≤
          ((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) / 4 := by
        have hx_ge : 2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ) ≤
            ((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ) := by
          gcongr; exact_mod_cast h2d
        calc u * ((d : ℝ) + 1)
            = ((2 * (j : ℝ) + 1) * (2 * ((d : ℝ) + 1) / Real.sqrt (m : ℝ))) / 4 := by
              dsimp only [u]; ring
          _ ≤ ((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) / 4 := by
              gcongr
      set w₀ : ℝ := ((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) / 4
      have hsq_ge : u * ((d : ℝ) + 1) - 1 ≤ w₀ ^ 2 := by
        have h1 : w₀ - 1 ≤ w₀ ^ 2 := by nlinarith [sq_nonneg (w₀ - 1 / 2)]
        linarith
      rw [← Real.exp_add, Real.exp_le_exp]
      have hid : -((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 16 =
          -w₀ ^ 2 := by dsimp only [w₀]; ring
      linarith
    have hbij : ∑ r ∈ Finset.Iic (m / 2), Real.exp (-u * (((m / 2 - r : ℕ) : ℝ) + 1)) =
        ∑ d ∈ Finset.range (m / 2 + 1), Real.exp (-u * ((d : ℝ) + 1)) := by
      refine sum_bij (fun r _ ↦ m / 2 - r)
        (fun r hr ↦ mem_range.mpr (by have := mem_Iic.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h ↦ by have := mem_Iic.mp hr₁; have := mem_Iic.mp hr₂; omega)
        (fun d hd ↦ ⟨m / 2 - d, mem_Iic.mpr (by omega), by have := mem_range.mp hd; omega⟩)
        (fun _ _ ↦ rfl)
    calc ∑ r ∈ Finset.Iic (m / 2),
          Real.exp (-((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 16)
        ≤ ∑ r ∈ Finset.Iic (m / 2), Real.exp 1 * Real.exp (-u * (((m / 2 - r : ℕ) : ℝ) + 1)) :=
          sum_le_sum hterm
      _ = Real.exp 1 * ∑ d ∈ Finset.range (m / 2 + 1), Real.exp (-u * ((d : ℝ) + 1)) := by
          rw [← Finset.mul_sum, hbij]
      _ ≤ 4 * (4 / u) := by
          have he_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
            linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          have he1 : Real.exp 1 ≤ 4 := by
            have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
              exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
            calc Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
                  rw [sq, ← Real.exp_add]; norm_num
              _ ≤ 2 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
              _ = 4 := by norm_num
          gcongr; exact geom_sum_exp_le hu0 _
      _ = 32 * Real.sqrt (m : ℝ) / (2 * (j : ℝ) + 1) := by
          dsimp only [u]; field_simp [hs_pos.ne']; ring
      _ ≤ 144 * Real.sqrt (m : ℝ) * (1 / ((j : ℝ) + 1)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
  calc ∑ j ∈ Finset.range (m + 2), ∑ r ∈ Finset.Iic (m / 2),
        Real.exp (-((2 * (j : ℝ) + 1) * (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ))) ^ 2 / 16)
      ≤ ∑ j ∈ Finset.range (m + 2), 144 * Real.sqrt (m : ℝ) * (1 / ((j : ℝ) + 1)) :=
        sum_le_sum hinner
    _ = 144 * Real.sqrt (m : ℝ) * ∑ j ∈ Finset.range (m + 2), (1 / ((j : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ 144 * Real.sqrt (m : ℝ) * (1 + Real.log ((m : ℝ) + 2)) := by
        gcongr
        convert sum_inv_succ_le_log (m + 1) using 2; push_cast; ring_nf

/-- Five-fold iterated integer square root `⌊m^{1/32}⌋`. -/
def fifthIterSqrt (m : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))))

/-- Lower power bound `(fifthIterSqrt m) ^ 32 ≤ m`. -/
lemma fifthIterSqrt_pow32_le (m : ℕ) : (fifthIterSqrt m) ^ 32 ≤ m := by
  dsimp only [fifthIterSqrt]
  have h1 := Nat.sqrt_le (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))))
  have h2 := Nat.sqrt_le (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))
  have h3 := Nat.sqrt_le (Nat.sqrt (Nat.sqrt m))
  have h4 := Nat.sqrt_le (Nat.sqrt m)
  have h5 := Nat.sqrt_le m
  set w := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))))
  have hw2 : w ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) := by simpa [sq] using h1
  have hw4 : w ^ 4 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt m)) := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))) ^ 2 := Nat.pow_le_pow_left hw2 2
      _ ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt m)) := by simpa [sq] using h2
  have hw8 : w ^ 8 ≤ Nat.sqrt (Nat.sqrt m) := by
    calc w ^ 8 = (w ^ 4) ^ 2 := by ring
      _ ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) ^ 2 := Nat.pow_le_pow_left hw4 2
      _ ≤ Nat.sqrt (Nat.sqrt m) := by simpa [sq] using h3
  have hw16 : w ^ 16 ≤ Nat.sqrt m := by
    calc w ^ 16 = (w ^ 8) ^ 2 := by ring
      _ ≤ (Nat.sqrt (Nat.sqrt m)) ^ 2 := Nat.pow_le_pow_left hw8 2
      _ ≤ Nat.sqrt m := by simpa [sq] using h4
  calc w ^ 32 = (w ^ 16) ^ 2 := by ring
    _ ≤ (Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left hw16 2
    _ ≤ m := by simpa [sq] using h5

/-- Upper power bound `m < (fifthIterSqrt m + 1) ^ 32`. -/
lemma lt_fifthIterSqrt_add_one_pow32 (m : ℕ) : m < (fifthIterSqrt m + 1) ^ 32 := by
  dsimp only [fifthIterSqrt]
  set s4 := Nat.sqrt m
  set s3 := Nat.sqrt s4
  set s2 := Nat.sqrt s3
  set s1 := Nat.sqrt s2
  set w := Nat.sqrt s1
  have h5 : m < (s4 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
  have h4 : s4 + 1 ≤ (s3 + 1) ^ 2 := by have := Nat.lt_succ_sqrt s4; nlinarith
  have h3 : s3 + 1 ≤ (s2 + 1) ^ 2 := by have := Nat.lt_succ_sqrt s3; nlinarith
  have h2 : s2 + 1 ≤ (s1 + 1) ^ 2 := by have := Nat.lt_succ_sqrt s2; nlinarith
  have h1 : s1 + 1 ≤ (w + 1) ^ 2 := by have := Nat.lt_succ_sqrt s1; nlinarith
  calc m < (s4 + 1) ^ 2 := h5
    _ ≤ ((s3 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h4 2
    _ = (s3 + 1) ^ 4 := by ring
    _ ≤ ((s2 + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h3 4
    _ = (s2 + 1) ^ 8 := by ring
    _ ≤ ((s1 + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left h2 8
    _ = (s1 + 1) ^ 16 := by ring
    _ ≤ ((w + 1) ^ 2) ^ 16 := Nat.pow_le_pow_left h1 16
    _ = (w + 1) ^ 32 := by ring

/-- `fifthIterSqrt m → ∞` as `m → ∞`. -/
lemma tendsto_fifthIterSqrt :
    Filter.Tendsto fifthIterSqrt Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b + 1) ^ 32, fun m hm ↦ ?_⟩
  have hlt := lt_fifthIterSqrt_add_one_pow32 m
  by_contra hlt_b
  push Not at hlt_b
  have hpow : (fifthIterSqrt m + 1) ^ 32 ≤ (b + 1) ^ 32 :=
    Nat.pow_le_pow_left (by omega) 32
  omega

/-- Cardinality bound `≤ 4 * (w + 1) ^ 26` on near-grid index pairs `(r, j)`. -/
lemma card_near_pairs_le (m : ℕ) :
    let w := fifthIterSqrt m
    let P := (Finset.Iic (m / 2)) ×ˢ (Finset.range (m + 2))
    (P.filter (fun p : ℕ × ℕ ↦ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17)).card ≤
      4 * (w + 1) ^ 26 := by
  intro w P
  set S := P.filter (fun p : ℕ × ℕ ↦ (2 * p.2 + 1) * (m - 2 * p.1 + 2) ≤ w ^ 17)
  set S₁ := S.filter (fun p : ℕ × ℕ ↦ w ^ 8 ≤ m - 2 * p.1 + 2)
  set S₂ := S.filter (fun p : ℕ × ℕ ↦ ¬(w ^ 8 ≤ m - 2 * p.1 + 2))
  have hunion : S = S₁ ∪ S₂ := (Finset.filter_union_filter_not_eq _ S).symm
  have hpow_succ : ∀ k ≥ 1, w ^ k + 1 ≤ (w + 1) ^ k := fun k hk ↦ by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, pow_succ]
    have h1 : w ^ k' ≤ (w + 1) ^ k' := Nat.pow_le_pow_left (Nat.le_add_right w 1) k'
    have h2 : 1 ≤ (w + 1) ^ k' := Nat.one_le_pow k' (w + 1) (Nat.succ_pos w)
    nlinarith only [h1, h2]
  have hS₁ : S₁.card ≤ 2 * (w + 1) ^ 26 := by
    have hsub : S₁ ⊆
        (Finset.Icc (m / 2 - w ^ 17) (m / 2)) ×ˢ (Finset.range (w ^ 9 + 1)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hb_ge⟩
      rcases mem_filter.mp hpS with ⟨hpP, hprod⟩
      rcases mem_product.mp hpP with ⟨hr, _⟩
      have hr_le : p.1 ≤ m / 2 := mem_Iic.mp hr
      have hb_le : m - 2 * p.1 + 2 ≤ w ^ 17 := by
        calc m - 2 * p.1 + 2 = 1 * (m - 2 * p.1 + 2) := (one_mul _).symm
          _ ≤ (2 * p.2 + 1) * (m - 2 * p.1 + 2) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ w ^ 17 := hprod
      have hr_lo : m / 2 - w ^ 17 ≤ p.1 := by
        have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
        omega
      have hj_le : p.2 ≤ w ^ 9 := by
        by_contra hj_gt
        push Not at hj_gt
        have hmul1 : (w ^ 9 + 1) * w ^ 8 ≤ (2 * p.2 + 1) * (m - 2 * p.1 + 2) :=
          Nat.mul_le_mul (by omega) hb_ge
        have hpow_gt : w ^ 17 < (w ^ 9 + 1) * w ^ 8 := by
          have : w ^ 17 = w ^ 9 * w ^ 8 := by ring
          by_cases hw0 : w = 0
          · rw [hw0] at hb_le; simp at hb_le
          · have : 0 < w ^ 8 := Nat.pow_pos (Nat.pos_of_ne_zero hw0)
            nlinarith
        omega
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hr_lo, hr_le⟩, mem_range.mpr (by omega)⟩
    calc S₁.card ≤ ((Finset.Icc (m / 2 - w ^ 17) (m / 2)) ×ˢ (Finset.range (w ^ 9 + 1))).card :=
          card_le_card hsub
      _ = (Finset.Icc (m / 2 - w ^ 17) (m / 2)).card * (Finset.range (w ^ 9 + 1)).card :=
          card_product _ _
      _ ≤ (w ^ 17 + 1) * (w ^ 9 + 1) := by
          rw [Nat.card_Icc, Finset.card_range]
          exact Nat.mul_le_mul (by omega) le_rfl
      _ ≤ (w + 1) ^ 17 * (w + 1) ^ 9 :=
          Nat.mul_le_mul (hpow_succ 17 (by decide)) (hpow_succ 9 (by decide))
      _ ≤ 2 * (w + 1) ^ 26 := by
          have : (w + 1) ^ 17 * (w + 1) ^ 9 = (w + 1) ^ 26 := by ring
          omega
  have hS₂ : S₂.card ≤ 2 * (w + 1) ^ 26 := by
    have hsub : S₂ ⊆
        (Finset.Icc (m / 2 - w ^ 8) (m / 2)) ×ˢ (Finset.range (w ^ 17 + 1)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, _⟩
      rcases mem_filter.mp hpS with ⟨hpP, hprod⟩
      rcases mem_product.mp hpP with ⟨hr, _⟩
      have hr_le : p.1 ≤ m / 2 := mem_Iic.mp hr
      have hr_lo : m / 2 - w ^ 8 ≤ p.1 := by
        have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
        omega
      have hj_le : p.2 ≤ w ^ 17 := by
        have : 2 * p.2 + 1 ≤ (2 * p.2 + 1) * (m - 2 * p.1 + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hr_lo, hr_le⟩, mem_range.mpr (by omega)⟩
    calc S₂.card ≤ ((Finset.Icc (m / 2 - w ^ 8) (m / 2)) ×ˢ (Finset.range (w ^ 17 + 1))).card :=
          card_le_card hsub
      _ = (Finset.Icc (m / 2 - w ^ 8) (m / 2)).card * (Finset.range (w ^ 17 + 1)).card :=
          card_product _ _
      _ ≤ (w ^ 8 + 1) * (w ^ 17 + 1) := by
          rw [Nat.card_Icc, Finset.card_range]
          exact Nat.mul_le_mul (by omega) le_rfl
      _ ≤ (w + 1) ^ 8 * (w + 1) ^ 17 :=
          Nat.mul_le_mul (hpow_succ 8 (by decide)) (hpow_succ 17 (by decide))
      _ ≤ 2 * (w + 1) ^ 26 := by
          have h1 : (w + 1) ^ 8 * (w + 1) ^ 17 = (w + 1) ^ 25 := by ring
          have h2 : (w + 1) ^ 25 ≤ (w + 1) ^ 26 :=
            Nat.pow_le_pow_right (by omega) (by decide)
          omega
  calc S.card = (S₁ ∪ S₂).card := by rw [hunion]
    _ ≤ S₁.card + S₂.card := card_union_le _ _
    _ ≤ 4 * (w + 1) ^ 26 := by omega

end BridgeLimit

end Papers.arxiv_2310_16657
