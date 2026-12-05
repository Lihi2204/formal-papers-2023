module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Subpolynomial Growth and Logarithmic Bounds

Shared asymptotic and non-asymptotic logarithmic utilities for Theorems 1 and 2 and Corollary 1 of
`arxiv-2304.14184` (`main.tex:378-428`): the $f(n) = o(\log n / \log \log n)$ predicate
`IsSublogRatio`, the general subpolynomial absorption bound `eventually_subpoly_of_isSublogRatio`,
monotonicity of $x / \log x$ on $[e, \infty)$, and explicit `Nat.clog` upper bounds.

## Main definitions

* `Papers.arxiv_2304_14184.IsSublogRatio`: $f(n) = o(\log n / \log \log n)$.

## Main results

* `Papers.arxiv_2304_14184.eventually_subpoly_of_isSublogRatio`: absorbs expressions of the form
  $(A (f(n) + 1)^p (\log n)^p)^{B f(n) + C}$ into $n^\varepsilon$ for every $\varepsilon > 0$.
* `Papers.arxiv_2304_14184.div_log_mono`: $x / \log x \le y / \log y$ for $e \le x \le y$.
* `Papers.arxiv_2304_14184.clog_clog_le_seven_log_log`, `clog_max_clog_le_seven_log_log`,
  `clog_add_two_le_four_log`: explicit `Nat.clog` bounds for $n \ge 16$.
-/

public section

namespace Papers.arxiv_2304_14184

/-- The asymptotic growth condition $f(n) = o(\log n / \log \log n)$ (`main.tex:382, 423`),
formalized as `f(n) * log(log n) / log n → 0` as `n → ∞`. -/
def IsSublogRatio (f : ℕ → ℕ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
    Filter.atTop (nhds 0)

/-- Characterization of `IsSublogRatio`. -/
theorem isSublogRatio_iff {f : ℕ → ℕ} :
    IsSublogRatio f ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        Filter.atTop (nhds 0) :=
  Iff.rfl

/-- `Real.exp 1 < 3`. -/
theorem exp_one_lt_three : Real.exp 1 < 3 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- For `16 ≤ n`, `2 ≤ Real.log n`. -/
theorem log_ge_two_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : (2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : Real.exp 2 < (16 : ℝ) := by
    have h := exp_one_lt_three
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h2 : Real.exp 2 ≤ (n : ℝ) := le_trans (le_of_lt h1) (by exact_mod_cast hn)
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) h2

/-- For `16 ≤ n`, `1 ≤ Real.log (Real.log n)`. -/
theorem one_le_log_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
  have h1 : Real.exp 1 < Real.log (16 : ℝ) := by
    have h4 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]; norm_num
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 1 ≤ Real.log (n : ℝ) :=
    le_trans (le_of_lt h1) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (Real.exp_pos 1) h2

private theorem tendsto_log_div_id :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ 2 / Real.sqrt x) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := by linarith
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn (le_of_lt hxpos))]
    have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (le_of_lt hxpos)]; ring
    have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
      le_trans (Real.log_le_sub_one_of_pos hsq_pos) (by linarith)
    calc Real.log x / x
        = 2 * Real.log (Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
            rw [hlog_sq, Real.mul_self_sqrt (le_of_lt hxpos)]
      _ ≤ 2 * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by gcongr
      _ = 2 / Real.sqrt x := by field_simp [ne_of_gt hsq_pos]
  · have hsqrt : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      have h1 : Real.sqrt (max 0 b ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      rw [Real.sqrt_sq (le_max_left 0 b)] at h1
      exact le_trans (le_max_right 0 b) h1
    have h0 : (2 : ℝ) * 0 = 0 := mul_zero 2
    simpa only [div_eq_mul_inv, Function.comp_apply, h0] using
      (tendsto_inv_atTop_zero.comp hsqrt).const_mul (2 : ℝ)

private theorem tendsto_log_log_div_log :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_log_div_id.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Key subpolynomial growth bound: if $f(n) = o(\log n / \log \log n)$, then for any constants
`A ≥ 1`, `B ≥ 0`, `C ≥ 0`, `p : ℕ`, and `ε > 0`, eventually
`(A * (f n + 1) ^ p * (log n) ^ p) ^ (B * f n + C) ≤ n ^ ε`. -/
theorem eventually_subpoly_of_isSublogRatio {f : ℕ → ℕ} (hf : IsSublogRatio f)
    {A B C ε : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (p : ℕ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n ≥ N₀,
      (A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p) ^ (B * (f n : ℝ) + C) ≤
        (n : ℝ) ^ ε := by
  set M : ℝ := Real.log A + 2 * (p : ℝ) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ Real.log A := Real.log_nonneg hA
    positivity
  have hcomb : Filter.Tendsto
      (fun n : ℕ ↦ M * (B * ((f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 : M * (B * (0 : ℝ) + C * (0 : ℝ)) = 0 := by ring
    rw [← h0]
    exact Filter.Tendsto.const_mul M
      ((hf.const_mul B).add (tendsto_log_log_div_log.const_mul C))
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
      (f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < 1 / 2 :=
    (tendsto_order.mp hf).2 (1 / 2) (by norm_num)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      M * (B * ((f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
        C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) < ε :=
    (tendsto_order.mp hcomb).2 ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev2
  refine ⟨max 16 (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn16
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hf_le_log : (f n : ℝ) + 1 ≤ Real.log (n : ℝ) := by
    have hlt := hN₁ n hn1
    rw [div_lt_iff₀ hlogn_pos] at hlt
    have hfn_le : (f n : ℝ) ≤ (f n : ℝ) * Real.log (Real.log (n : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hll_ge1
    linarith
  have hbase_pos : 0 < A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p := by positivity
  have hbase_le : A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p ≤
      A * (Real.log (n : ℝ)) ^ (2 * p) := by
    have hpow : ((f n : ℝ) + 1) ^ p ≤ (Real.log (n : ℝ)) ^ p :=
      pow_le_pow_left₀ (by positivity) hf_le_log p
    calc A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p
        ≤ A * (Real.log (n : ℝ)) ^ p * (Real.log (n : ℝ)) ^ p := by gcongr
      _ = A * (Real.log (n : ℝ)) ^ (2 * p) := by rw [mul_assoc, ← pow_add, two_mul]
  have hlog_base : Real.log (A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p) ≤
      M * Real.log (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log hbase_pos hbase_le
    have hmul_rhs : Real.log (A * (Real.log (n : ℝ)) ^ (2 * p)) =
        Real.log A + ((2 * p : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    rw [hmul_rhs] at h1
    have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA
    have h2 : Real.log A ≤ Real.log A * Real.log (Real.log (n : ℝ)) :=
      le_mul_of_one_le_right hlogA_nn hll_ge1
    have hcast : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
    rw [hcast] at h1
    nlinarith
  have hexp_le : (B * (f n : ℝ) + C) *
      Real.log (A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p) ≤ ε * Real.log (n : ℝ) := by
    have hlt2 := hN₂ n hn2
    have hmul_pos : 0 ≤ B * (f n : ℝ) + C := by positivity
    have hstep1 : (B * (f n : ℝ) + C) *
        Real.log (A * ((f n : ℝ) + 1) ^ p * (Real.log (n : ℝ)) ^ p) ≤
        (B * (f n : ℝ) + C) * (M * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog_base hmul_pos
    have hstep2 : (B * (f n : ℝ) + C) * (M * Real.log (Real.log (n : ℝ))) =
        (M * (B * ((f n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          C * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) * Real.log (n : ℝ) := by
      field_simp [ne_of_gt hlogn_pos]
    rw [hstep2] at hstep1
    exact hstep1.trans (le_of_lt (mul_lt_mul_of_pos_right hlt2 hlogn_pos))
  rw [Real.rpow_def_of_pos hbase_pos, Real.rpow_def_of_pos hn_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Monotonicity of `t / log t` on `[e, ∞)`. -/
theorem div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t / Real.log t) (Set.Ici (Real.exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
    · refine ContinuousOn.div continuousOn_id
        (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht))
        fun t ht ↦ ?_
      have h1 : (1 : ℝ) ≤ Real.log t := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht
      linarith
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
      have hlog_pos : 0 < Real.log t := by
        have h1 : (1 : ℝ) < Real.log t := by
          rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ht
        linarith
      exact (differentiableAt_id.div (Real.differentiableAt_log (ne_of_gt ht_pos))
        (ne_of_gt hlog_pos)).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
      have hlog_ge : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_of_lt ht)
      have hhd : HasDerivAt (fun s : ℝ ↦ s / Real.log s)
          ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
        (hasDerivAt_id t).div (Real.hasDerivAt_log (ne_of_gt ht_pos)) (by linarith)
      rw [hhd.deriv, one_mul, mul_inv_cancel₀ (ne_of_gt ht_pos)]
      exact div_nonneg (by linarith) (sq_nonneg _)
  exact hmono hx (le_trans hx hxy) hxy

/-- For `2 ≤ m`, `Nat.clog 2 m ≤ 2 * Real.log m + 1`. -/
theorem clog_le_two_log_add_one {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) + 1 := by
  have hpos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 m - 1) < m := by
    by_contra hle
    push Not at hle
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    omega
  have hpow_r : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hpow_lt
  have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (m : ℝ) := by
    have := Real.log_lt_log (by positivity) hpow_r
    rwa [Real.log_pow] at this
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcast : ((Nat.clog 2 m : ℕ) : ℝ) = ((Nat.clog 2 m - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]; ring
  rw [hcast]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 m - 1)]

/-- For `16 ≤ n` and `m < n ^ 2`, `Nat.clog 2 (Nat.clog 2 (m + 1) + 1) ≤ 7 * log (log n)`. -/
theorem clog_clog_le_seven_log_log {n : ℕ} (hn : 16 ≤ n) {m : ℕ} (hm : m < n ^ 2) :
    (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) ≤ 7 * Real.log (Real.log (n : ℝ)) := by
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := one_le_log_log_of_sixteen_le hn
  have hinner : Nat.clog 2 (m + 1) + 1 ≤ Nat.clog 2 (n ^ 2) + 1 :=
    Nat.add_le_add_right (Nat.clog_mono_right 2 hm) 1
  have hmono : Nat.clog 2 (Nat.clog 2 (m + 1) + 1) ≤ Nat.clog 2 (Nat.clog 2 (n ^ 2) + 1) :=
    Nat.clog_mono_right 2 hinner
  have hge2 : 2 ≤ Nat.clog 2 (n ^ 2) + 1 := by
    have : 1 ≤ Nat.clog 2 (n ^ 2) := Nat.clog_pos (by norm_num) (by nlinarith)
    omega
  have h1 : (Nat.clog 2 (Nat.clog 2 (n ^ 2) + 1) : ℝ) ≤
      2 * Real.log ((Nat.clog 2 (n ^ 2) + 1 : ℕ) : ℝ) + 1 := clog_le_two_log_add_one hge2
  have h2 : (Nat.clog 2 (n ^ 2) : ℝ) ≤ 2 * Real.log ((n ^ 2 : ℕ) : ℝ) + 1 :=
    clog_le_two_log_add_one (by nlinarith)
  have hlogn2 : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  rw [hlogn2] at h2
  have harg : ((Nat.clog 2 (n ^ 2) + 1 : ℕ) : ℝ) ≤ 7 * Real.log (n : ℝ) := by
    push_cast; linarith
  have hlog_arg : Real.log ((Nat.clog 2 (n ^ 2) + 1 : ℕ) : ℝ) ≤
      Real.log 7 + Real.log (Real.log (n : ℝ)) := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.clog 2 (n ^ 2) + 1)) harg
    rwa [Real.log_mul (by norm_num) (by linarith)] at this
  have hlog7 : Real.log (7 : ℝ) ≤ 2 := by
    have h7 : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log (7 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h7
      _ = 2 := Real.log_exp 2
  have hmono_r : (Nat.clog 2 (Nat.clog 2 (m + 1) + 1) : ℝ) ≤
      (Nat.clog 2 (Nat.clog 2 (n ^ 2) + 1) : ℝ) := by exact_mod_cast hmono
  nlinarith

/-- For `16 ≤ n`, `Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) ≤ 7 * log (log n)`. -/
theorem clog_max_clog_le_seven_log_log {n : ℕ} (hn : 16 ≤ n) :
    (Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) : ℝ) ≤ 7 * Real.log (Real.log (n : ℝ)) := by
  have hle : max 1 (Nat.clog 2 (n + 1)) ≤ Nat.clog 2 (n ^ 2) + 1 := by
    have h1 : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n ^ 2) :=
      Nat.clog_mono_right 2 (by nlinarith)
    omega
  have hn2_ge1 : 1 ≤ n ^ 2 := by nlinarith
  have hmono : Nat.clog 2 (max 1 (Nat.clog 2 (n + 1))) ≤
      Nat.clog 2 (Nat.clog 2 ((n ^ 2 - 1) + 1) + 1) := by
    have heq : (n ^ 2 - 1) + 1 = n ^ 2 := by omega
    rw [heq]
    exact Nat.clog_mono_right 2 hle
  exact le_trans (by exact_mod_cast hmono)
    (clog_clog_le_seven_log_log hn (by omega : n ^ 2 - 1 < n ^ 2))

/-- For `16 ≤ n`, `Nat.clog 2 (n + 2) + 1 ≤ 4 * Real.log n`. -/
theorem clog_add_two_le_four_log {n : ℕ} (hn : 16 ≤ n) :
    ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_two_of_sixteen_le hn
  have h1 : (Nat.clog 2 (n + 2) : ℝ) ≤ 2 * Real.log ((n + 2 : ℕ) : ℝ) + 1 :=
    clog_le_two_log_add_one (by omega)
  have h2n : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + 2 ≤ 2 * n := by omega
    exact_mod_cast this
  have h3 : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) h2n
    rwa [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at this
  have hlog2 : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  push_cast
  linarith

end Papers.arxiv_2304_14184
