module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Radionova, Alexander Okhotin,
   "Sweeping Permutation Automata", arXiv:2309.08723, https://arxiv.org/abs/2309.08723, DOI:
   https://doi.org/10.4204/EPTCS.388.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08723.Optimization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sweeping Permutation Automata: Logarithmic Asymptotics of `F(n)`

Formalizes Theorem 4 (`F_n_asymptotics_theorem`, `main.tex:718-720`) of Maria Radionova and
Alexander Okhotin, *Sweeping Permutation Automata* (`arXiv:2309.08723`):
`F(n) = n^(n/2 - ((1 + ln 2) / 2) * (n / ln n) * (1 + o(1)))`.

## Main results

* `factorial_kOpt_le_F`: lower bound `(kOpt n)! ≤ F(n)` for `n ≥ 2`.
* `F_le_factorial_kOpt_mul_exp`: upper bound `F(n) ≤ (kOpt n)! * exp (2 * √(lOpt n))` for `n ≥ 4`.
* `tendsto_log_F_asymptotic`: `((n / 2) * log n - log (F n)) / n → (1 + log 2) / 2` as `n → ∞`.
* `F_n_asymptotics_theorem`: Theorem 4 (`main.tex:718-720`) — there exists `ε : ℕ → ℝ` with
  `ε n → 0` such that `F n = n ^ (n / 2 - ((1 + log 2) / 2) * (n / log n) * (1 + ε n))` for all
  `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2309_08723

open Filter
open scoped Topology

/-! ### Factorial sandwich for `F(n)` -/

/-- Two-sided integer bounds `n < 2 * kOpt n ≤ n + 2`, derived from `kOpt_eq_floor`. -/
private theorem kOpt_two_mul_bounds (n : ℕ) : n < 2 * kOpt n ∧ 2 * kOpt n ≤ n + 2 := by
  have hfl := kOpt_eq_floor n
  have hleR : (kOpt n : ℝ) ≤ ((n : ℝ) + 2) / 2 := by
    rw [hfl]
    exact Nat.floor_le (by positivity)
  have hltR : ((n : ℝ) + 2) / 2 < (kOpt n : ℝ) + 1 := by
    rw [hfl]
    exact Nat.lt_floor_add_one _
  have hle : 2 * kOpt n ≤ n + 2 := by
    have : (2 * kOpt n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlt : n < 2 * kOpt n := by
    have : (n : ℝ) < (2 * kOpt n : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hlt, hle⟩

/-- Lower bound `(kOpt n)! ≤ F(n)` for all `n ≥ 2`, obtained by evaluating
`G(kOpt n, lOpt n, 0)`. -/
theorem factorial_kOpt_le_F {n : ℕ} (hn : 2 ≤ n) : (kOpt n).factorial ≤ F n := by
  have hsum := kOpt_add_lOpt (n := n) (by omega)
  have hlt := lOpt_lt_kOpt (n := n) (by omega)
  have hkB := kOpt_two_mul_bounds n
  have hv : IsValidTriple n (kOpt n) (lOpt n) 0 :=
    isValidTriple_iff.mpr ⟨hsum, by omega, Nat.zero_le _, by omega⟩
  have hmul := G_mul_factorials (k := kOpt n) (l := lOpt n) (m := 0) (by omega)
    (Nat.zero_le _) (by omega)
  have hdiff_le : kOpt n - 1 - lOpt n ≤ 1 := by omega
  have hdiff_fac : (kOpt n - 1 - lOpt n).factorial = 1 := by
    interval_cases (kOpt n - 1 - lOpt n) <;> rfl
  rw [Nat.factorial_zero, Nat.sub_zero, mul_one, hdiff_fac, mul_one] at hmul
  have hG : G (kOpt n) (lOpt n) 0 = (kOpt n).factorial :=
    Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (lOpt n)) hmul
  rw [← hG]
  exact G_le_F hv

/-- Upper bound `F(n) ≤ (kOpt n)! * exp (2 * √(lOpt n))` for all `n ≥ 4`. -/
theorem F_le_factorial_kOpt_mul_exp {n : ℕ} (hn : 4 ≤ n) :
    (F n : ℝ) ≤ ((kOpt n).factorial : ℝ) * Real.exp (2 * Real.sqrt (lOpt n : ℝ)) := by
  obtain ⟨m, hm_le, hm_eq⟩ := exists_m_opt_eq_F hn
  rw [← hm_eq]
  set k := kOpt n
  set l := lOpt n
  have hlt : l < k := lOpt_lt_kOpt (n := n) (by omega)
  have hmul := G_mul_factorials (k := k) (l := l) (m := m) (by omega) hm_le (by omega)
  have hfac_le : m.factorial ≤ (k - 1 - (l - m)).factorial :=
    Nat.factorial_le (by omega)
  have hchoose_le : l.factorial ≤ l ^ m * (l - m).factorial := by
    have h1 : l.choose m * m.factorial * (l - m).factorial = l.factorial :=
      Nat.choose_mul_factorial_mul_factorial hm_le
    have h2 : l.choose m * m.factorial = l.descFactorial m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h3 : l.descFactorial m ≤ l ^ m := Nat.descFactorial_le_pow l m
    rw [← h1, h2]
    exact Nat.mul_le_mul_right _ h3
  have hnat : G k l m * (m.factorial * m.factorial) ≤ k.factorial * l ^ m := by
    have hstep : G k l m * (m.factorial * m.factorial) * (l - m).factorial ≤
        (k.factorial * l ^ m) * (l - m).factorial := by
      calc
        G k l m * (m.factorial * m.factorial) * (l - m).factorial
          = G k l m * m.factorial * (l - m).factorial * m.factorial := by ring
        _ ≤ G k l m * m.factorial * (l - m).factorial * (k - 1 - (l - m)).factorial :=
            Nat.mul_le_mul_left _ hfac_le
        _ = k.factorial * l.factorial := hmul
        _ ≤ k.factorial * (l ^ m * (l - m).factorial) := Nat.mul_le_mul_left _ hchoose_le
        _ = (k.factorial * l ^ m) * (l - m).factorial := by ring
    exact Nat.le_of_mul_le_mul_right hstep (Nat.factorial_pos _)
  have hreal : (G k l m : ℝ) * ((m.factorial : ℝ) ^ 2) ≤
      (k.factorial : ℝ) * (l : ℝ) ^ m := by
    have hcast : ((G k l m * (m.factorial * m.factorial) : ℕ) : ℝ) ≤
        ((k.factorial * l ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [show (m.factorial : ℝ) * (m.factorial : ℝ) = (m.factorial : ℝ) ^ 2 by ring]
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdiv : (G k l m : ℝ) ≤
      (k.factorial : ℝ) * ((Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ)) ^ 2 := by
    have hsq : ((Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ)) ^ 2 =
        (l : ℝ) ^ m / (m.factorial : ℝ) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg l)]
    rw [hsq, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hmfac_pos 2)).mpr hreal
  have hexp_le : (Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ) ≤ Real.exp (Real.sqrt (l : ℝ)) :=
    Real.pow_div_factorial_le_exp (Real.sqrt (l : ℝ)) (Real.sqrt_nonneg _) m
  have hexp_sq : ((Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ)) ^ 2 ≤
      Real.exp (2 * Real.sqrt (l : ℝ)) := by
    have hnn : 0 ≤ (Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ) := by positivity
    calc
      ((Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ)) ^ 2
        ≤ (Real.exp (Real.sqrt (l : ℝ))) ^ 2 := by nlinarith
      _ = Real.exp (Real.sqrt (l : ℝ)) * Real.exp (Real.sqrt (l : ℝ)) := sq _
      _ = Real.exp (Real.sqrt (l : ℝ) + Real.sqrt (l : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp (2 * Real.sqrt (l : ℝ)) := by ring_nf
  calc
    (G k l m : ℝ) ≤ (k.factorial : ℝ) * ((Real.sqrt (l : ℝ)) ^ m / (m.factorial : ℝ)) ^ 2 := hdiv
    _ ≤ (k.factorial : ℝ) * Real.exp (2 * Real.sqrt (l : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_sq (Nat.cast_nonneg _)

/-! ### Explicit two-sided Stirling bounds on `log (m!)` -/

/-- Explicit lower bound `m * log m - m ≤ log (m!)` for `m ≥ 1`. -/
private theorem log_factorial_lower {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (m.factorial : ℝ) := by
  have hst := Stirling.le_log_factorial_stirling (by omega : m ≠ 0)
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
  linarith

/-- Explicit upper bound `log (m!) ≤ m * log m - m + log m / 2 + 1` for `m ≥ 1`. -/
private theorem log_factorial_upper {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (m : ℝ) / 2 + 1 := by
  have hform := Stirling.log_stirlingSeq_formula m
  have hant : Real.log (Stirling.stirlingSeq m) ≤ Real.log (Stirling.stirlingSeq 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (ne_of_gt (Real.exp_pos 1))
      (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), Real.log_exp, Real.log_sqrt (by norm_num)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hm_pos)
  have hlogdiv : Real.log ((m : ℝ) / Real.exp 1) = Real.log (m : ℝ) - 1 := by
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  rw [hform, h1, hlog2m, hlogdiv] at hant
  linarith

/-! ### Logarithmic limit and Theorem 4 (`main.tex:718-720`) -/

/-- Logarithmic limit form of Theorem 4 (`main.tex:718-720`):
`((n / 2) * log n - log (F n)) / n → (1 + log 2) / 2` as `n → ∞`. -/
theorem tendsto_log_F_asymptotic :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2 * Real.log (n : ℝ) - Real.log (F n : ℝ)) / (n : ℝ))
      atTop (𝓝 ((1 + Real.log 2) / 2)) := by
  let c : ℝ := (1 + Real.log 2) / 2
  let lo : ℕ → ℝ := fun n ↦
    c - (2 * Real.log (n : ℝ) + 4 + 2 * Real.sqrt (n : ℝ)) / (n : ℝ)
  let hi : ℕ → ℝ := fun n ↦ c + 1 / (n : ℝ)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsqrt_div : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    have hrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    field_simp
    linarith [hsq]
  have hlo_tendsto : Tendsto lo atTop (𝓝 c) := by
    have hterm : Tendsto (fun n : ℕ ↦
        2 * (Real.log (n : ℝ) / (n : ℝ)) + 4 * ((1 : ℝ) / (n : ℝ)) +
          2 * (Real.sqrt (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have h := ((hlog_div.const_mul 2).add (hinv.const_mul 4)).add (hsqrt_div.const_mul 2)
      simpa only [mul_zero, add_zero] using h
    have hsub := tendsto_const_nhds (x := c) |>.sub hterm
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp only [lo]
    field_simp
  have hhi_tendsto : Tendsto hi atTop (𝓝 c) := by
    have h := tendsto_const_nhds (x := c) |>.add hinv
    simpa only [add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto hhi_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkB := kOpt_two_mul_bounds n
    have hsum := kOpt_add_lOpt (n := n) (by omega)
    have hk_pos : 1 ≤ kOpt n := by omega
    have hk_ge : (n : ℝ) / 2 ≤ (kOpt n : ℝ) := by
      have hcast : (n : ℝ) ≤ 2 * (kOpt n : ℝ) := by exact_mod_cast (le_of_lt hkB.1)
      linarith
    have hk_le : (kOpt n : ℝ) ≤ (n : ℝ) / 2 + 1 := by
      have hcast : 2 * (kOpt n : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hkB.2
      linarith
    have hl_le : (lOpt n : ℝ) ≤ (n : ℝ) := by
      have h : lOpt n ≤ n := by omega
      exact_mod_cast h
    have hF_pos : (0 : ℝ) < (F n : ℝ) := by exact_mod_cast F_pos (by omega)
    have hlogF_le : Real.log (F n : ℝ) ≤
        Real.log ((kOpt n).factorial : ℝ) + 2 * Real.sqrt (lOpt n : ℝ) := by
      have h1 := Real.log_le_log hF_pos (F_le_factorial_kOpt_mul_exp hn)
      have hfac_ne : ((kOpt n).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (Nat.factorial_pos (kOpt n)))
      rw [Real.log_mul hfac_ne (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
      exact h1
    have hst_up := log_factorial_upper hk_pos
    have hlogk_le : Real.log (kOpt n : ℝ) ≤ Real.log (n : ℝ) - Real.log 2 + 2 / (n : ℝ) := by
      have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := by linarith
      have hk_posR : (0 : ℝ) < (kOpt n : ℝ) := by linarith
      have hratio_pos : (0 : ℝ) < (kOpt n : ℝ) / ((n : ℝ) / 2) := div_pos hk_posR hhalf_pos
      have h1 : Real.log (kOpt n : ℝ) - Real.log ((n : ℝ) / 2) =
          Real.log ((kOpt n : ℝ) / ((n : ℝ) / 2)) :=
        (Real.log_div (ne_of_gt hk_posR) (ne_of_gt hhalf_pos)).symm
      have h2 : Real.log ((kOpt n : ℝ) / ((n : ℝ) / 2)) ≤ (kOpt n : ℝ) / ((n : ℝ) / 2) - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have h3 : (kOpt n : ℝ) / ((n : ℝ) / 2) - 1 ≤ 2 / (n : ℝ) := by
        rw [div_sub_one (ne_of_gt hhalf_pos)]
        have hnum : (kOpt n : ℝ) - (n : ℝ) / 2 ≤ 1 := by linarith
        have hdiv_le : ((kOpt n : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) ≤ 1 / ((n : ℝ) / 2) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hhalf_pos)
        have heq : (1 : ℝ) / ((n : ℝ) / 2) = 2 / (n : ℝ) := by field_simp
        linarith
      have hloghalf : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 :=
        Real.log_div (ne_of_gt hn_pos) (by norm_num)
      linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogk_le_logn : Real.log (kOpt n : ℝ) ≤ Real.log (n : ℝ) := by
      have hk_le_n : (kOpt n : ℝ) ≤ (n : ℝ) := by
        have : kOpt n ≤ n := by omega
        exact_mod_cast this
      exact Real.log_le_log (by linarith) hk_le_n
    have hprod_le : (kOpt n : ℝ) * Real.log (kOpt n : ℝ) ≤
        ((n : ℝ) / 2 + 1) * (Real.log (n : ℝ) - Real.log 2 + 2 / (n : ℝ)) := by
      have hnn1 : 0 ≤ Real.log (kOpt n : ℝ) := Real.log_nonneg (by exact_mod_cast hk_pos)
      have hnn2 : 0 ≤ (n : ℝ) / 2 + 1 := by linarith
      calc
        (kOpt n : ℝ) * Real.log (kOpt n : ℝ)
          ≤ ((n : ℝ) / 2 + 1) * Real.log (kOpt n : ℝ) :=
            mul_le_mul_of_nonneg_right hk_le hnn1
        _ ≤ ((n : ℝ) / 2 + 1) * (Real.log (n : ℝ) - Real.log 2 + 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogk_le hnn2
    have h2divn : 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hndiv : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    have hrt_le : Real.sqrt (lOpt n : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hl_le
    have hmain : Real.log (F n : ℝ) ≤
        (n : ℝ) / 2 * Real.log (n : ℝ) - c * (n : ℝ) +
          (2 * Real.log (n : ℝ) + 4 + 2 * Real.sqrt (n : ℝ)) := by
      dsimp only [c]
      nlinarith
    dsimp only [lo]
    rw [sub_le_iff_le_add, ← add_div]
    have hgoal : c * (n : ℝ) ≤
        ((n : ℝ) / 2 * Real.log (n : ℝ) - Real.log (F n : ℝ)) +
          (2 * Real.log (n : ℝ) + 4 + 2 * Real.sqrt (n : ℝ)) := by linarith
    have := (le_div_iff₀ hn_pos).mpr hgoal
    linarith
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkB := kOpt_two_mul_bounds n
    have hk_pos : 1 ≤ kOpt n := by omega
    have hk_ge : (n : ℝ) / 2 ≤ (kOpt n : ℝ) := by
      have hcast : (n : ℝ) ≤ 2 * (kOpt n : ℝ) := by exact_mod_cast (le_of_lt hkB.1)
      linarith
    have hk_le : (kOpt n : ℝ) ≤ (n : ℝ) / 2 + 1 := by
      have hcast : 2 * (kOpt n : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hkB.2
      linarith
    have hfac_pos : (0 : ℝ) < ((kOpt n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (kOpt n)
    have hlogF_ge : Real.log ((kOpt n).factorial : ℝ) ≤ Real.log (F n : ℝ) :=
      Real.log_le_log hfac_pos (by exact_mod_cast factorial_kOpt_le_F (by omega))
    have hst_lo := log_factorial_lower hk_pos
    have hhalf_ge1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hloghalf_nn : 0 ≤ Real.log ((n : ℝ) / 2) := Real.log_nonneg hhalf_ge1
    have hlogk_ge : Real.log ((n : ℝ) / 2) ≤ Real.log (kOpt n : ℝ) :=
      Real.log_le_log (by linarith) hk_ge
    have hloghalf : Real.log ((n : ℝ) / 2) = Real.log (n : ℝ) - Real.log 2 :=
      Real.log_div (ne_of_gt hn_pos) (by norm_num)
    have hprod_ge : ((n : ℝ) / 2) * (Real.log (n : ℝ) - Real.log 2) ≤
        (kOpt n : ℝ) * Real.log (kOpt n : ℝ) := by
      rw [← hloghalf]
      calc
        ((n : ℝ) / 2) * Real.log ((n : ℝ) / 2)
          ≤ (kOpt n : ℝ) * Real.log ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hk_ge hloghalf_nn
        _ ≤ (kOpt n : ℝ) * Real.log (kOpt n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogk_ge (by linarith)
    have hmain : (n : ℝ) / 2 * Real.log (n : ℝ) - Real.log (F n : ℝ) ≤ c * (n : ℝ) + 1 := by
      dsimp only [c]
      linarith
    dsimp only [hi]
    have hsplit : (c * (n : ℝ) + 1) / (n : ℝ) = c + 1 / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    linarith [div_le_div_of_nonneg_right hmain (le_of_lt hn_pos)]

/-- Theorem 4 (`F_n_asymptotics_theorem`, `main.tex:718-720`):
`F(n) = n^(n/2 - ((1 + ln 2) / 2) * (n / ln n) * (1 + o(1)))`. -/
theorem F_n_asymptotics_theorem :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 ≤ n →
        (F n : ℝ) =
          (n : ℝ) ^ ((n : ℝ) / 2 -
            (1 + Real.log 2) / 2 * ((n : ℝ) / Real.log (n : ℝ)) * (1 + ε n)) := by
  let c : ℝ := (1 + Real.log 2) / 2
  have hc_pos : 0 < c := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [c]
    linarith
  let ε : ℕ → ℝ := fun n ↦
    (((n : ℝ) / 2 * Real.log (n : ℝ) - Real.log (F n : ℝ)) / (n : ℝ)) / c - 1
  refine ⟨ε, ?_, ?_⟩
  · have hdiv : Tendsto
        (fun n : ℕ ↦ ((n : ℝ) / 2 * Real.log (n : ℝ) - Real.log (F n : ℝ)) / (n : ℝ) / c)
        atTop (𝓝 (c / c)) := tendsto_log_F_asymptotic.div_const c
    have hsub := hdiv.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    simpa only [ε, div_self hc_ne, sub_self] using hsub
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hF_pos : (0 : ℝ) < (F n : ℝ) := by exact_mod_cast F_pos (by omega)
    rw [Real.rpow_def_of_pos hn_pos]
    have hexp : Real.log (n : ℝ) *
        ((n : ℝ) / 2 - c * ((n : ℝ) / Real.log (n : ℝ)) * (1 + ε n)) =
        Real.log (F n : ℝ) := by
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
      dsimp only [ε]
      field_simp
      ring
    rw [hexp, Real.exp_log hF_pos]

end Papers.arxiv_2309_08723
