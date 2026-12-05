module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Efficiency of the
   Multisection Method", arXiv:2303.03314, https://arxiv.org/abs/2303.03314v1, DOI:
   https://doi.org/10.1016/j.jcmds.2024.100106. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.RootFinding.Multisection.BisectionRatio

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Bound Convergence, Cheng--Lu Counterexample, and Finite Precision (`arXiv:2303.03314`)

This module formalizes all results in Section 6 (*Appendix*) of J. S. C. Prentice, *Efficiency
of the Multisection Method* (`arXiv:2303.03314v1`, lines 316–373):

1. Linear convergence $B_{i+1} \le \frac{1}{2} B_i$ of the bisection upper error bound
   $B_i = (b - a) / 2^i$ (`NumericalAnalysis.multisectionBound a b 2 i`), together with
   prescribed tolerance achievement $B_i \le \varepsilon$ and root-error bounds $|p_i - p| \le B_i$.
2. Exact nonvanishing $(b - a) / 2^z > 0$ over $\mathbb{R}$ contrasted with IEEE-754 binary64
   finite-precision behavior at $z = 1024$: $(2 - 2^{-52}) \cdot 2^{1023} < 2^{1024}$ (exponent
   overflow of $2^{1024}$), $(b - a) / 2^{1024} < 2^{-1022}$ when $b - a < 4$ (below the minimum
   positive binary64 normal), and exact floating-point midpoint collapse (`FloatingPoint.rnBinade`)
   once the bracket width falls below a half-ULP of its left endpoint.
3. Instantiation of the Cheng--Lu (1985) counterexample on the concrete function
   `chengLuFn x = x - chengLuRoot` over $[0, 1]$ (spiking error ratios $> 2^{2n+1}$, subsequent
   drops $< 1/2$, failure of eventual monotonicity of error ratios and errors, and failure of
   quotient-linear convergence), contrasted with its linearly convergent upper bound $1 / 2^i$, the
   15-digit root verification $|p - 0.564468413605939| < 5 \cdot 10^{-16}$, the concrete binary64
   midpoint-collapse witness at $k = 54$, and the positive constant-ratio $1/2$ witness
   $f(x) = x - 1/3$ over $[0, 1]$.

## Main declarations

* Error-bound convergence: `Papers.arxiv_2303_03314.bisection_error_bound_convergence`,
  `Papers.arxiv_2303_03314.bisectionBound_pos_real`.
* IEEE-754 binary64 finite-precision analysis: `Papers.arxiv_2303_03314.binary64MaxNormal`,
  `Papers.arxiv_2303_03314.binary64MaxNormal_def`,
  `Papers.arxiv_2303_03314.binary64MinPosNormal`,
  `Papers.arxiv_2303_03314.binary64MinPosNormal_def`,
  `Papers.arxiv_2303_03314.isBinaryFloat_binary64MaxNormal`,
  `Papers.arxiv_2303_03314.binary64MaxNormal_lt_two_pow_1024`,
  `Papers.arxiv_2303_03314.bisectionBound_1024_lt_binary64MinPosNormal`,
  `Papers.arxiv_2303_03314.bisection_midpoint_collapses_binary64`,
  `Papers.arxiv_2303_03314.bisection_unit_midpoint_collapses_after_54`.
* Cheng--Lu concrete instantiation & linear contrast: `Papers.arxiv_2303_03314.chengLuFn`,
  `Papers.arxiv_2303_03314.chengLuFn_def`, `Papers.arxiv_2303_03314.chengLuFn_apply`,
  `Papers.arxiv_2303_03314.chengLuFn_continuousOn`,
  `Papers.arxiv_2303_03314.chengLuFn_sign`,
  `Papers.arxiv_2303_03314.chengLuFn_unique_root`,
  `Papers.arxiv_2303_03314.chengLuFn_bracket_eq`,
  `Papers.arxiv_2303_03314.chengLuFn_midpoint_eq`,
  `Papers.arxiv_2303_03314.chengLuFn_midpoint_ne`,
  `Papers.arxiv_2303_03314.chengLuFn_error_ratio_gt`,
  `Papers.arxiv_2303_03314.chengLuFn_error_ratio_succ_sq_lt`,
  `Papers.arxiv_2303_03314.chengLuFn_not_eventually_antitone_ratio`,
  `Papers.arxiv_2303_03314.chengLuFn_not_eventually_antitone_error`,
  `Papers.arxiv_2303_03314.chengLuFn_not_quotient_linear`,
  `Papers.arxiv_2303_03314.chengLuFn_error_bound_linear`,
  `Papers.arxiv_2303_03314.chengLuRoot_digits_15`,
  `Papers.arxiv_2303_03314.chengLuFn_midpoint_collapses_at_54`,
  `Papers.arxiv_2303_03314.subOneThird_linear_convergence_witness`.

## Source correspondence

All references are to `N_Section_efficiency_arXiv.tex`
(`arXiv:2303.03314v1`), Section 6 (*Appendix*):

* Lines 324–342 (root error bound $0 \le |p_i - p| \le B_i = (b - a) / 2^i$, recurrence
  $B_{i+1} \le \frac{1}{2} B_i$, $B_i \to 0$, and arbitrary accuracy $B_i \le \varepsilon$):
  `Papers.arxiv_2303_03314.bisection_error_bound_convergence`.
* Lines 343–349 & 367–370 (strict positivity over $\mathbb{R}$ vs binary64 exponent overflow
  at $z = 1024$, sub-normal bound threshold, and finite-precision midpoint collapse):
  `Papers.arxiv_2303_03314.bisectionBound_pos_real`,
  `Papers.arxiv_2303_03314.binary64MaxNormal`,
  `Papers.arxiv_2303_03314.binary64MinPosNormal`,
  `Papers.arxiv_2303_03314.isBinaryFloat_binary64MaxNormal`,
  `Papers.arxiv_2303_03314.binary64MaxNormal_lt_two_pow_1024`,
  `Papers.arxiv_2303_03314.bisectionBound_1024_lt_binary64MinPosNormal`,
  `Papers.arxiv_2303_03314.bisection_midpoint_collapses_binary64`,
  `Papers.arxiv_2303_03314.bisection_unit_midpoint_collapses_after_54`,
  `Papers.arxiv_2303_03314.chengLuFn_midpoint_collapses_at_54`.
* Lines 318–323 & 351–360 (Cheng--Lu counterexample and 15-digit root
  $p \approx 0.564468413605939$):
  `Papers.arxiv_2303_03314.chengLuFn`,
  `Papers.arxiv_2303_03314.chengLuFn_error_ratio_gt`,
  `Papers.arxiv_2303_03314.chengLuFn_error_ratio_succ_sq_lt`,
  `Papers.arxiv_2303_03314.chengLuFn_not_eventually_antitone_ratio`,
  `Papers.arxiv_2303_03314.chengLuFn_not_eventually_antitone_error`,
  `Papers.arxiv_2303_03314.chengLuFn_not_quotient_linear`,
  `Papers.arxiv_2303_03314.chengLuFn_error_bound_linear`,
  `Papers.arxiv_2303_03314.chengLuRoot_digits_15`.
* Lines 362–366 (contrast between linear convergence in error bound vs quotient linear convergence):
  `Papers.arxiv_2303_03314.chengLuFn_error_bound_linear`,
  `Papers.arxiv_2303_03314.subOneThird_linear_convergence_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_03314

open Filter Topology PaperLib

/-! ### Error-bound linear convergence and arbitrary accuracy -/

/-- Bisection error-bound convergence summary: for any continuous `f` on `[a, b]` with `a < b` and
`f a * f b ≤ 0`, setting `B i := NumericalAnalysis.multisectionBound a b 2 i = (b - a) / 2 ^ i`
gives `B 0 = b - a`, `B (i + 1) ≤ (1 / 2) * B i`, constant ratio `B (i + 1) / B i = 1 / 2`,
`B i → 0`, and a fixed root `p ∈ [a, b]` (the nested-interval limit of the bisection brackets)
such that `|p_i - p| ≤ B i / 2` and `|p_i - p| ≤ B i` for all `i`, `p_i → p`, and for any `0 < ε`
there exists `i` with `B j ≤ ε` and `|p_j - p| ≤ ε` for all `j ≥ i`. -/
theorem bisection_error_bound_convergence {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a < b) (hsign : f a * f b ≤ 0) :
    NumericalAnalysis.multisectionBound a b 2 0 = b - a ∧
      (∀ i : ℕ,
        NumericalAnalysis.multisectionBound a b 2 (i + 1) ≤
          (1 / 2 : ℝ) * NumericalAnalysis.multisectionBound a b 2 i) ∧
      (∀ i : ℕ,
        NumericalAnalysis.multisectionBound a b 2 (i + 1) /
          NumericalAnalysis.multisectionBound a b 2 i = 1 / 2) ∧
      Tendsto (NumericalAnalysis.multisectionBound a b 2) atTop (𝓝 0) ∧
      ∃ p ∈ Set.Icc a b, f p = 0 ∧
        (∀ i : ℕ,
          |NumericalAnalysis.multisectionMidpoint f 2 a b i - p| ≤
            NumericalAnalysis.multisectionBound a b 2 i / 2 ∧
          |NumericalAnalysis.multisectionMidpoint f 2 a b i - p| ≤
            NumericalAnalysis.multisectionBound a b 2 i) ∧
        Tendsto (NumericalAnalysis.multisectionMidpoint f 2 a b) atTop (𝓝 p) ∧
        (∀ ε : ℝ, 0 < ε → ∃ i : ℕ,
          NumericalAnalysis.multisectionBound a b 2 i ≤ ε ∧
            ∀ j ≥ i,
              NumericalAnalysis.multisectionBound a b 2 j ≤ ε ∧
              |NumericalAnalysis.multisectionMidpoint f 2 a b j - p| ≤ ε) := by
  obtain ⟨p, hp_mem, hp_root, hp_bound, hp_tend⟩ :=
    NumericalAnalysis.exists_root_forall_abs_multisectionMidpoint_sub_le_multisectionBound
      (N := 2) hf hab.le le_rfl hsign
  refine ⟨NumericalAnalysis.multisectionBound_zero a b 2,
    NumericalAnalysis.multisectionBound_succ_le_half a b,
    fun i ↦
      (NumericalAnalysis.multisectionBound_succ_div hab (by norm_num) i).trans (by norm_num),
    NumericalAnalysis.tendsto_multisectionBound_zero a b le_rfl,
    p, hp_mem, hp_root, hp_bound, hp_tend, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi⟩ := NumericalAnalysis.exists_multisectionBound_le hab hε le_rfl
  refine ⟨i, hi, fun j hij ↦ ?_⟩
  have hB_mono :
      NumericalAnalysis.multisectionBound a b 2 j ≤
        NumericalAnalysis.multisectionBound a b 2 i := by
    rw [NumericalAnalysis.multisectionBound_def, NumericalAnalysis.multisectionBound_def]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
      (pow_le_pow_right₀ one_le_two hij)
  have hB_le : NumericalAnalysis.multisectionBound a b 2 j ≤ ε := hB_mono.trans hi
  exact ⟨hB_le, (hp_bound j).2.trans hB_le⟩

/-- Exact real nonvanishing of the bisection error bound: when `a < b`,
`(b - a) / 2 ^ z > 0` for every `z : ℕ` over `ℝ`. -/
theorem bisectionBound_pos_real {a b : ℝ} (hab : a < b) (z : ℕ) :
    0 < NumericalAnalysis.multisectionBound a b 2 z :=
  NumericalAnalysis.multisectionBound_pos hab (by norm_num) z

/-! ### IEEE-754 binary64 finite-precision thresholds (`z = 1024`) and midpoint collapse -/

/-- Largest finite normal number `(2 - 2 ^ (-52)) * 2 ^ 1023` in IEEE-754 binary64 (`p = 53`,
maximum binary exponent `1023`). -/
noncomputable def binary64MaxNormal : ℝ :=
  (2 - (2 : ℝ) ^ (-(52 : ℤ))) * (2 : ℝ) ^ (1023 : ℤ)

/-- Definitional unfolding of `binary64MaxNormal`. -/
theorem binary64MaxNormal_def :
    binary64MaxNormal = (2 - (2 : ℝ) ^ (-(52 : ℤ))) * (2 : ℝ) ^ (1023 : ℤ) := by
  rfl

/-- Smallest positive normal number `2 ^ (-1022)` in IEEE-754 binary64. -/
noncomputable def binary64MinPosNormal : ℝ :=
  (2 : ℝ) ^ (-(1022 : ℤ))

/-- Definitional unfolding of `binary64MinPosNormal`. -/
theorem binary64MinPosNormal_def :
    binary64MinPosNormal = (2 : ℝ) ^ (-(1022 : ℤ)) := by
  rfl

/-- `binary64MaxNormal` belongs to the precision-53 binary floating-point grid
(`FloatingPoint.IsBinaryFloat 53`). -/
theorem isBinaryFloat_binary64MaxNormal : FloatingPoint.IsBinaryFloat 53 binary64MaxNormal := by
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨1023, ((2 : ℤ) ^ (53 : ℕ) - 1), ?_, ?_, ?_⟩
  · have hpow : (2 : ℕ) ^ (52 : ℕ) + 1 ≤ (2 : ℕ) ^ (53 : ℕ) := by norm_num
    have hle : ((2 : ℕ) ^ (52 : ℕ) : ℤ) ≤ ((2 : ℕ) ^ (53 : ℕ) : ℤ) - 1 := by omega
    have hnat : (((2 : ℤ) ^ (53 : ℕ) - 1)).natAbs = 2 ^ 53 - 1 := by omega
    rw [hnat]
    omega
  · have hnat : (((2 : ℤ) ^ (53 : ℕ) - 1)).natAbs = 2 ^ 53 - 1 := by omega
    rw [hnat]
    omega
  · have hm : ((((2 : ℤ) ^ (53 : ℕ) - 1 : ℤ) : ℝ)) = (2 : ℝ) ^ (53 : ℕ) - 1 := by
      push_cast
      ring
    have hexp : (1023 : ℤ) + 1 - ((53 : ℕ) : ℤ) = (-(52 : ℤ)) + (1023 : ℤ) := by ring
    have hmul2 : (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (-(52 : ℤ)) = 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      norm_num
    have hcoeff : 2 - (2 : ℝ) ^ (-(52 : ℤ)) =
        ((2 : ℝ) ^ (53 : ℕ) - 1) * (2 : ℝ) ^ (-(52 : ℤ)) := by
      calc 2 - (2 : ℝ) ^ (-(52 : ℤ))
        _ = (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (-(52 : ℤ)) - 1 * (2 : ℝ) ^ (-(52 : ℤ)) := by
            rw [hmul2, one_mul]
        _ = ((2 : ℝ) ^ (53 : ℕ) - 1) * (2 : ℝ) ^ (-(52 : ℤ)) := (sub_mul _ _ _).symm
    rw [binary64MaxNormal_def, hm, hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← mul_assoc]
    exact congrArg (· * (2 : ℝ) ^ (1023 : ℤ)) hcoeff

/-- Threshold binary64 exponent overflow at `z = 1024`: `2 ^ 1023 ≤ binary64MaxNormal < 2 ^ 1024`.
In IEEE-754 binary64 arithmetic, `2 ^ 1024` overflows to `+∞`, making `(b - a) / 2 ^ 1024 = 0`. -/
theorem binary64MaxNormal_lt_two_pow_1024 :
    (2 : ℝ) ^ (1023 : ℤ) ≤ binary64MaxNormal ∧ binary64MaxNormal < (2 : ℝ) ^ (1024 : ℤ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1023 : ℤ) := by positivity
  have hlt2 : 2 - (2 : ℝ) ^ (-(52 : ℤ)) < 2 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(52 : ℤ)) := by positivity
    linarith
  have hge1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-(52 : ℤ)) := by norm_num
  have hpow1024 : (2 : ℝ) ^ (1024 : ℤ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
    rw [show (1024 : ℤ) = (1 : ℤ) + (1023 : ℤ) by ring, zpow_add₀ (by norm_num), zpow_one]
  refine ⟨?_, ?_⟩
  · rw [binary64MaxNormal_def]
    simpa using mul_le_mul_of_nonneg_right hge1 hpos.le
  · rw [binary64MaxNormal_def, hpow1024]
    exact mul_lt_mul_of_pos_right hlt2 hpos

/-- At iteration `z = 1024`, any initial interval of width `b - a < 4` yields exact real bound
`(b - a) / 2 ^ 1024 < 2 ^ (-1022) = binary64MinPosNormal`. -/
theorem bisectionBound_1024_lt_binary64MinPosNormal (a b : ℝ) (hba : b - a < 4) {z : ℕ}
    (hz : (z : ℤ) = 1024) :
    NumericalAnalysis.multisectionBound a b 2 z < (2 : ℝ) ^ (-(1022 : ℤ)) ∧
      (2 : ℝ) ^ (-(1022 : ℤ)) = binary64MinPosNormal := by
  refine ⟨?_, binary64MinPosNormal_def.symm⟩
  rw [NumericalAnalysis.multisectionBound_def, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ z := by positivity
  rw [div_lt_iff₀ hpos, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hz]
  rw [show (-1022 : ℤ) + (1024 : ℤ) = (2 : ℤ) by norm_num]
  simpa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num] using hba

/-- Finite-precision midpoint collapse under IEEE-754 round-to-nearest-even
(`FloatingPoint.rnBinade`): for any binary precision-`53` left endpoint
`a_k ∈ [2 ^ e, 2 ^ (e + 1))`, once the bracket width `b_k - a_k` is nonnegative and strictly below
`2 ^ (e - 52)`, rounding the midpoint `(a_k + b_k) / 2` collapses back to `a_k`. -/
theorem bisection_midpoint_collapses_binary64 {f : ℝ → ℝ} {a b : ℝ} {k : ℕ} {e : ℤ}
    (ha_float : FloatingPoint.IsBinaryFloat 53 (NumericalAnalysis.multisectionBracket f 2 a b k).1)
    (hlo : (2 : ℝ) ^ e ≤ (NumericalAnalysis.multisectionBracket f 2 a b k).1)
    (hhi : (NumericalAnalysis.multisectionBracket f 2 a b k).1 < (2 : ℝ) ^ (e + 1))
    (hlen_nn : 0 ≤ (NumericalAnalysis.multisectionBracket f 2 a b k).2 -
      (NumericalAnalysis.multisectionBracket f 2 a b k).1)
    (hlen_lt : (NumericalAnalysis.multisectionBracket f 2 a b k).2 -
      (NumericalAnalysis.multisectionBracket f 2 a b k).1 < (2 : ℝ) ^ (e - 52)) :
    FloatingPoint.rnBinade 53 (NumericalAnalysis.multisectionMidpoint f 2 a b k) =
      (NumericalAnalysis.multisectionBracket f 2 a b k).1 := by
  set ak := (NumericalAnalysis.multisectionBracket f 2 a b k).1
  set bk := (NumericalAnalysis.multisectionBracket f 2 a b k).2
  have hmid_eq : NumericalAnalysis.multisectionMidpoint f 2 a b k = ak + (bk - ak) / 2 := by
    rw [NumericalAnalysis.multisectionMidpoint_apply]
    ring
  have hhalf_lt : (bk - ak) / 2 < (2 : ℝ) ^ (e - (53 : ℤ)) := by
    have hpow : (2 : ℝ) ^ (e - (53 : ℤ)) = (2 : ℝ) ^ (e - 52) / 2 := by
      rw [show e - (53 : ℤ) = (e - 52) + (-1 : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num [div_eq_mul_inv]
    rw [hpow]
    linarith
  rw [hmid_eq]
  exact FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp
    (by omega : 1 ≤ 53) e ha_float hlo hhi (div_nonneg hlen_nn zero_le_two) hhalf_lt

/-- Specialization of binary64 midpoint collapse on a unit interval (`b - a ≤ 1`) once `54 ≤ k`
and the left endpoint lies in `[1/2, 1)`: rounded midpoints collapse to `a_k`. -/
theorem bisection_unit_midpoint_collapses_after_54 {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hunit : b - a ≤ 1) {k : ℕ} (hk : 54 ≤ k)
    (ha_float : FloatingPoint.IsBinaryFloat 53 (NumericalAnalysis.multisectionBracket f 2 a b k).1)
    (hlo : (1 / 2 : ℝ) ≤ (NumericalAnalysis.multisectionBracket f 2 a b k).1)
    (hhi : (NumericalAnalysis.multisectionBracket f 2 a b k).1 < 1) :
    FloatingPoint.rnBinade 53 (NumericalAnalysis.multisectionMidpoint f 2 a b k) =
      (NumericalAnalysis.multisectionBracket f 2 a b k).1 := by
  have hlen := NumericalAnalysis.multisectionBracket_length f (by norm_num : 0 < 2) a b k
  have hinv_lt : (b - a) / (2 : ℝ) ^ k < (2 : ℝ) ^ (-1 - (52 : ℤ)) := by
    have hdiv : (b - a) / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hunit (by positivity)
    have hpow54 : 1 / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-(54 : ℤ)) := by
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    have h54_lt_53 : (2 : ℝ) ^ (-(54 : ℤ)) < (2 : ℝ) ^ (-1 - (52 : ℤ)) :=
      zpow_lt_zpow_right₀ one_lt_two (by omega)
    exact (hdiv.trans hpow54).trans_lt h54_lt_53
  have hlen_nn : 0 ≤ (NumericalAnalysis.multisectionBracket f 2 a b k).2 -
      (NumericalAnalysis.multisectionBracket f 2 a b k).1 := by
    rw [hlen]
    exact div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hlo' : (2 : ℝ) ^ (-1 : ℤ) ≤ (NumericalAnalysis.multisectionBracket f 2 a b k).1 := by
    norm_num; exact hlo
  have hhi' : (NumericalAnalysis.multisectionBracket f 2 a b k).1 < (2 : ℝ) ^ ((-1 : ℤ) + 1) := by
    norm_num; exact hhi
  exact bisection_midpoint_collapses_binary64 ha_float hlo' hhi' hlen_nn (hlen.symm ▸ hinv_lt)

/-! ### Cheng--Lu concrete instantiation, 15-digit check, and linear-convergence contrast -/

/-- Concrete Cheng--Lu test function $f(x) = x - p$ where
$p = \sum_{k=1}^{\infty} 2^{-k^2}$ (`NumericalAnalysis.chengLuRoot`). -/
noncomputable def chengLuFn (x : ℝ) : ℝ :=
  x - NumericalAnalysis.chengLuRoot

/-- Definitional unfolding of `chengLuFn`. -/
theorem chengLuFn_def : chengLuFn = fun x ↦ x - NumericalAnalysis.chengLuRoot := by
  rfl

/-- Pointwise evaluation of `chengLuFn`. -/
@[simp, grind =]
theorem chengLuFn_apply (x : ℝ) : chengLuFn x = x - NumericalAnalysis.chengLuRoot := by
  rfl

/-- Continuity of `chengLuFn` on `[0, 1]`. -/
theorem chengLuFn_continuousOn : ContinuousOn chengLuFn (Set.Icc (0 : ℝ) 1) := by
  have hcont : Continuous chengLuFn := continuous_id.sub continuous_const
  exact hcont.continuousOn

/-- Strict sign change of `chengLuFn` at the endpoints of `[0, 1]`. -/
theorem chengLuFn_sign : chengLuFn 0 * chengLuFn 1 < 0 := by
  have hmem := NumericalAnalysis.chengLuRoot_mem_Ioo
  rw [chengLuFn_apply, chengLuFn_apply, zero_sub]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmem.1) (sub_pos.mpr hmem.2)

/-- Uniqueness of `NumericalAnalysis.chengLuRoot` as a zero of `chengLuFn` on `[0, 1]`. -/
theorem chengLuFn_unique_root :
    ∀ q ∈ Set.Icc (0 : ℝ) 1, chengLuFn q = 0 → q = NumericalAnalysis.chengLuRoot := by
  intro q _ hq
  rw [chengLuFn_apply] at hq
  linarith

/-- Exact bisection brackets of `chengLuFn` on `[0, 1]`. -/
theorem chengLuFn_bracket_eq (i : ℕ) :
    NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 i =
      (NumericalAnalysis.chengLuTrunc i,
        NumericalAnalysis.chengLuTrunc i + (2 : ℝ) ^ (-(i : ℤ))) :=
  NumericalAnalysis.multisectionBracket_chengLu_eq
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root i

/-- Exact bisection midpoints of `chengLuFn` on `[0, 1]`. -/
theorem chengLuFn_midpoint_eq (i : ℕ) :
    NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 i =
      NumericalAnalysis.chengLuTrunc i + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
  NumericalAnalysis.multisectionMidpoint_chengLu_eq
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root i

/-- Nonvanishing of every midpoint residual `p_i - chengLuRoot` for `chengLuFn`. -/
theorem chengLuFn_midpoint_ne (i : ℕ) :
    NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 i ≠ NumericalAnalysis.chengLuRoot :=
  NumericalAnalysis.multisectionMidpoint_chengLu_ne
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root i

/-- Exponential ratio spikes `> 2 ^ (2 * n + 1)` at `i = (n + 1) ^ 2 - 1` (`n ≥ 1`) for
`chengLuFn`. -/
theorem chengLuFn_error_ratio_gt {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * n + 1) <
      |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 ((n + 1) ^ 2) -
          NumericalAnalysis.chengLuRoot| /
        |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 ((n + 1) ^ 2 - 1) -
          NumericalAnalysis.chengLuRoot| :=
  NumericalAnalysis.chengLu_error_ratio_gt
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root hn

/-- Ratio drops `< 1 / 2` at `i = (n + 1) ^ 2` for `chengLuFn`. -/
theorem chengLuFn_error_ratio_succ_sq_lt (n : ℕ) :
    |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 ((n + 1) ^ 2 + 1) -
        NumericalAnalysis.chengLuRoot| /
      |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 ((n + 1) ^ 2) -
        NumericalAnalysis.chengLuRoot| < 1 / 2 :=
  NumericalAnalysis.chengLu_error_ratio_succ_sq_lt
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root n

/-- Concrete failure of eventual ratio monotonicity for `chengLuFn`. -/
theorem chengLuFn_not_eventually_antitone_ratio :
    ¬ ∃ n : ℕ, AntitoneOn
      (fun i : ℕ ↦
        |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 (i + 1) -
            NumericalAnalysis.chengLuRoot| /
          |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 i -
            NumericalAnalysis.chengLuRoot|)
      (Set.Ici n) :=
  NumericalAnalysis.chengLu_not_eventually_antitone_ratio
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root

/-- Concrete failure of eventual error monotonicity for `chengLuFn`. -/
theorem chengLuFn_not_eventually_antitone_error :
    ¬ ∃ n : ℕ, AntitoneOn
      (fun i : ℕ ↦
        |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 i -
          NumericalAnalysis.chengLuRoot|)
      (Set.Ici n) :=
  NumericalAnalysis.chengLu_not_eventually_antitone_error
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root

/-- Concrete failure of quotient-linear convergence for `chengLuFn`. -/
theorem chengLuFn_not_quotient_linear :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ i ≥ N,
      |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 (i + 1) -
          NumericalAnalysis.chengLuRoot| ≤
        C * |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 i -
          NumericalAnalysis.chengLuRoot| :=
  NumericalAnalysis.chengLu_not_quotient_linear
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root

/-- Contrast on `chengLuFn`: even though the actual ratio fails linear convergence, its error
upper bound `B_i = 1 / 2^i` converges linearly (`B_{i+1} = B_i / 2 → 0`) and bounds every
`|p_i - p|`. -/
theorem chengLuFn_error_bound_linear (i : ℕ) :
    NumericalAnalysis.multisectionBound 0 1 2 (i + 1) ≤
        (1 / 2 : ℝ) * NumericalAnalysis.multisectionBound 0 1 2 i ∧
      |NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 i -
          NumericalAnalysis.chengLuRoot| ≤
        NumericalAnalysis.multisectionBound 0 1 2 i ∧
      Tendsto (NumericalAnalysis.multisectionBound 0 1 2) atTop (𝓝 0) := by
  obtain ⟨_, hstep, _, hlim, p, hp_mem, hp_root, hp_bound, _, _⟩ :=
    bisection_error_bound_convergence chengLuFn_continuousOn zero_lt_one chengLuFn_sign.le
  rw [chengLuFn_unique_root p hp_mem hp_root] at hp_bound
  exact ⟨hstep i, (hp_bound i).2, hlim⟩

/-- Exact 15-decimal rounding verification for the paper's printed value `p = 0.564468413605939`:
`|chengLuRoot - 564468413605939 / 10 ^ 15| < 5 / 10 ^ 16`. -/
theorem chengLuRoot_digits_15 :
    |NumericalAnalysis.chengLuRoot - (564468413605939 : ℝ) / 10 ^ 15| <
      5 / (10 : ℝ) ^ 16 := by
  have hmid48 := chengLuFn_midpoint_eq 48
  have hsqrt48 : Nat.sqrt 48 = 6 := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
    · exact Nat.le_sqrt.mpr (by norm_num)
  have htrunc48 : NumericalAnalysis.chengLuTrunc 48 =
      (2 : ℝ) ^ (-(1 : ℤ)) + (2 : ℝ) ^ (-(4 : ℤ)) + (2 : ℝ) ^ (-(9 : ℤ)) +
      (2 : ℝ) ^ (-(16 : ℤ)) + (2 : ℝ) ^ (-(25 : ℤ)) + (2 : ℝ) ^ (-(36 : ℤ)) := by
    rw [NumericalAnalysis.chengLuTrunc_def, hsqrt48]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      NumericalAnalysis.chengLuTerm_def]
    norm_num
  have hmid_val : NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 48 =
      (2 : ℝ) ^ (-(1 : ℤ)) + (2 : ℝ) ^ (-(4 : ℤ)) + (2 : ℝ) ^ (-(9 : ℤ)) +
      (2 : ℝ) ^ (-(16 : ℤ)) + (2 : ℝ) ^ (-(25 : ℤ)) + (2 : ℝ) ^ (-(36 : ℤ)) +
      (2 : ℝ) ^ (-(49 : ℤ)) := by
    rw [hmid48, htrunc48]
    norm_num
  have hbound := NumericalAnalysis.abs_multisectionMidpoint_chengLu_sq_pred_lt
    chengLuFn_continuousOn chengLuFn_sign chengLuFn_unique_root 6
  have hidx48 : ((6 + 1 : ℕ) ^ 2 - 1 : ℕ) = 48 := by norm_num
  rw [hidx48, hmid_val] at hbound
  rw [abs_le] at hbound
  rw [abs_lt]
  norm_num at hbound ⊢
  constructor <;> linarith

/-- Concrete non-vacuity witness for binary64 midpoint collapse on `chengLuFn` at iteration
`k = 54`: the left endpoint `chengLuTrunc 54 = ∑_{j=1}^7 2^{-j^2}` is an exact IEEE-754
binary64 floating-point number in `[1 / 2, 1)`, so round-to-nearest-even collapses the `54`-th
bisection midpoint back to the left endpoint. -/
theorem chengLuFn_midpoint_collapses_at_54 :
    FloatingPoint.IsBinaryFloat 53
        (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 ∧
      (1 / 2 : ℝ) ≤ (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 ∧
      (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 < 1 ∧
      FloatingPoint.rnBinade 53 (NumericalAnalysis.multisectionMidpoint chengLuFn 2 0 1 54) =
        (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 := by
  have hbr : (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 =
      NumericalAnalysis.chengLuTrunc 54 :=
    congrArg Prod.fst (chengLuFn_bracket_eq 54)
  have hsqrt54 : Nat.sqrt 54 = 7 := by
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
    · exact Nat.le_sqrt.mpr (by norm_num)
  have htrunc54 : NumericalAnalysis.chengLuTrunc 54 =
      (2 : ℝ) ^ (-(1 : ℤ)) + (2 : ℝ) ^ (-(4 : ℤ)) + (2 : ℝ) ^ (-(9 : ℤ)) +
      (2 : ℝ) ^ (-(16 : ℤ)) + (2 : ℝ) ^ (-(25 : ℤ)) + (2 : ℝ) ^ (-(36 : ℤ)) +
      (2 : ℝ) ^ (-(49 : ℤ)) := by
    rw [NumericalAnalysis.chengLuTrunc_def, hsqrt54]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      NumericalAnalysis.chengLuTerm_def]
    norm_num
  have ha_float : FloatingPoint.IsBinaryFloat 53
      (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 := by
    rw [hbr, htrunc54, FloatingPoint.isBinaryFloat_iff]
    refine Or.inr ⟨(-1 : ℤ),
      ((2 : ℤ) ^ 52 + 2 ^ 49 + 2 ^ 44 + 2 ^ 37 + 2 ^ 28 + 2 ^ 17 + 2 ^ 4), ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
  have hlo : (1 / 2 : ℝ) ≤ (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 := by
    rw [hbr, htrunc54]
    norm_num
  have hhi : (NumericalAnalysis.multisectionBracket chengLuFn 2 0 1 54).1 < 1 := by
    rw [hbr, htrunc54]
    norm_num
  exact ⟨ha_float, hlo, hhi,
    bisection_unit_midpoint_collapses_after_54 zero_le_one (by norm_num) (by norm_num)
      ha_float hlo hhi⟩

/-- Positive constant-ratio linear-convergence witness from `BisectionRatio`: on
$f(x) = x - 1/3$ over $[0, 1]$, consecutive bisection errors decrease with exact constant ratio
`1 / 2` at every step `i`. -/
theorem subOneThird_linear_convergence_witness (i : ℕ) :
    |NumericalAnalysis.multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i - 1 / 3| =
        1 / (6 * (2 : ℝ) ^ i) ∧
      |NumericalAnalysis.multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 (i + 1) - 1 / 3| /
        |NumericalAnalysis.multisectionMidpoint (fun x : ℝ ↦ x - 1 / 3) 2 0 1 i - 1 / 3| =
        1 / 2 :=
  ⟨NumericalAnalysis.bisection_sub_one_third_error_eq i,
    NumericalAnalysis.bisection_sub_one_third_ratio_eq i⟩

end Papers.arxiv_2303_03314
