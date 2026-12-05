module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum forgery attacks against OTR structures based on Simon's algorithm",
   arXiv:2310.02924, https://arxiv.org/abs/2310.02924, DOI:
   https://doi.org/10.1142/s021773232350092x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance Analysis and Attack Comparisons (Section 5)

This module formalizes Section 5 (Eq. (25), Table 1, and Table 2) of Liu–Wang–Li
(`arXiv:2310.02924`):

* **Success probability bound `shiSuccessProb n c = 1 - 2^n * (0.6454)^(c * n)`** (Eq. (25)):
  * Exact logarithm rewrite `1 - 2^(-n * (-c * log₂(0.6454) - 1))` (`shiSuccessProb_eq_rpow`).
  * Verified numerical bracket `0.6317 < -log₂(0.6454) < 0.6318` (`neg_logb_two_06454_bounds`).
  * Lower bound `1 - 2^(-n) ≤ shiSuccessProb n c` for all `c ≥ 4` and `n : ℕ`
    (`one_sub_two_pow_neg_le_shiSuccessProb`).
  * Asymptotic convergence `shiSuccessProb n c → 1` as `n → ∞` for `c ≥ 2`
    (`tendsto_shiSuccessProb_one`).
* **Two-stage Attack 2 combined bound** (`one_sub_two_mul_le_shiSuccessProb_sq` and
  `one_sub_two_pow_neg_le_shiSuccessProb_sq`): two independent Simon calls succeed jointly with
  probability at least `(shiSuccessProb n c)^2 ≥ 1 - 2 * 2^n * (0.6454)^(c*n) ≥ 1 - 2^(-n)` for
  `c ≥ 4` and `n ≥ 2`.
* **Table 1 & Table 2 comparisons**: strict superiority of Attack 1 over Zheng's classical attacks
  1 and 2 (`zhengAttack1Prob_lt_shiSuccessProb`, `zhengAttack2Prob_lt_shiSuccessProb`), strict
  superiority of Attack 2 over Christoph's related-key selective forgery
  (`christophAttackProb_lt_shiSuccessProb`, `christophAttackProb_lt_shiSuccessProb_sq`), and
  asymptotic query-complexity comparisons `O(n)` vs. `O(n²)` (`attackQueryCount_isBigO_id`,
  `attackQueryCount_isLittleO_sq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_02924

open Filter Asymptotics

/-! ### Success probability formula (Eq. (25)) -/

/-- The approximate-Simon success probability lower bound `1 - 2^n * (0.6454)^(c * n)` used in
Section 5 (Eq. (25), Tables 1–2) of `arXiv:2310.02924` (following Shi et al. 2019). -/
@[expose] noncomputable def shiSuccessProb (n c : ℕ) : ℝ :=
  1 - (2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n)

/-- Equation (25), line 2 of `arXiv:2310.02924`:
`1 - 2^n * (0.6454)^(c * n) = 1 - 2^(-n * (-c * log₂(0.6454) - 1))`. -/
theorem shiSuccessProb_eq_rpow (n c : ℕ) :
    shiSuccessProb n c =
      1 - (2 : ℝ) ^ (-(n : ℝ) * (-(c : ℝ) * Real.logb 2 (0.6454 : ℝ) - 1)) := by
  unfold shiSuccessProb
  congr 1
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hbase : (2 : ℝ) ^ Real.logb 2 (0.6454 : ℝ) = (0.6454 : ℝ) :=
    Real.rpow_logb h2pos (by norm_num) (by norm_num)
  have hexp : -(n : ℝ) * (-(c : ℝ) * Real.logb 2 (0.6454 : ℝ) - 1) =
      (n : ℝ) + ((c * n : ℕ) : ℝ) * Real.logb 2 (0.6454 : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add h2pos, Real.rpow_natCast, mul_comm ((c * n : ℕ) : ℝ),
    Real.rpow_mul h2pos.le, hbase, Real.rpow_natCast]

/-- Elementary log bracket `u - u^2 / 2 ≤ log (1 + u) ≤ u` for `0 ≤ u` via Mathlib's `log`
bounds, used to verify `-log₂(0.6454) ≈ 0.6317` cleanly. -/
private theorem log_5000_div_3227_bounds :
    (0.43787 : ℝ) < Real.log ((5000 : ℝ) / 3227) ∧
      Real.log ((5000 : ℝ) / 3227) < (0.43790 : ℝ) := by
  have hlo : Real.exp (0.43787 : ℝ) < (5000 : ℝ) / 3227 := by
    have hbd := Real.exp_bound (x := (0.43787 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 6, (0.43787 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(0.43787 : ℝ)| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ))) <
        (5000 : ℝ) / 3227 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_le.mp hbd).2]
  have hhi : (5000 : ℝ) / 3227 < Real.exp (0.43790 : ℝ) := by
    have hbd := Real.exp_bound (x := (0.43790 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hsum : (5000 : ℝ) / 3227 <
        (∑ m ∈ Finset.range 6, (0.43790 : ℝ) ^ m / (m.factorial : ℝ)) -
        |(0.43790 : ℝ)| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ))) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_le.mp hbd).1]
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr hlo,
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hhi⟩

/-- Equation (25), line 3 of `arXiv:2310.02924`: the numerical approximation
`-log₂(0.6454) ≈ 0.6317`, certified as `0.6317 < -log₂(0.6454) < 0.6318`. -/
theorem neg_logb_two_06454_bounds :
    (0.6317 : ℝ) < -Real.logb 2 (0.6454 : ℝ) ∧ -Real.logb 2 (0.6454 : ℝ) < (0.6318 : ℝ) := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hinv : -Real.logb 2 (0.6454 : ℝ) = Real.log ((5000 : ℝ) / 3227) / Real.log 2 := by
    rw [Real.logb, ← neg_div, ← Real.log_inv]
    congr 2
    norm_num
  obtain ⟨hlo, hhi⟩ := log_5000_div_3227_bounds
  rw [hinv]
  constructor
  · rw [lt_div_iff₀ hlog2_pos]
    nlinarith
  · rw [div_lt_iff₀ hlog2_pos]
    nlinarith

/-- Equation (25), line 4 of `arXiv:2310.02924`: for every `c ≥ 4` and every block length `n : ℕ`,
`1 - 2^(-n) ≤ 1 - 2^n * (0.6454)^(c * n)`. -/
theorem one_sub_two_pow_neg_le_shiSuccessProb {c : ℕ} (hc : 4 ≤ c) (n : ℕ) :
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ shiSuccessProb n c := by
  unfold shiSuccessProb
  have hstep : (2 : ℝ) * (0.6454 : ℝ) ^ c ≤ (1 / 2 : ℝ) := by
    have hpow : (0.6454 : ℝ) ^ c ≤ (0.6454 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    have h4 : (2 : ℝ) * (0.6454 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) := by norm_num
    linarith
  have hbound : (2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_mul, ← mul_pow]
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [← hhalf]
    exact pow_le_pow_left₀ (by positivity) hstep n
  linarith

/-- Asymptotic convergence (`main.tex` line 345): for `c ≥ 2` (and in particular `c ≥ 4`),
`shiSuccessProb n c → 1` as `n → ∞`. -/
theorem tendsto_shiSuccessProb_one {c : ℕ} (hc : 2 ≤ c) :
    Tendsto (fun n => shiSuccessProb n c) atTop (nhds 1) := by
  have hbase : (2 : ℝ) * (0.6454 : ℝ) ^ c < 1 := by
    have hpow : (0.6454 : ℝ) ^ c ≤ (0.6454 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    have h2 : (2 : ℝ) * (0.6454 : ℝ) ^ 2 < 1 := by norm_num
    linarith
  have hzero : Tendsto (fun n : ℕ => ((2 : ℝ) * (0.6454 : ℝ) ^ c) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase
  have hEq : (fun n : ℕ => shiSuccessProb n c) =
      fun n : ℕ => 1 - ((2 : ℝ) * (0.6454 : ℝ) ^ c) ^ n := by
    funext n
    unfold shiSuccessProb
    rw [pow_mul, ← mul_pow]
  rw [hEq]
  simpa using tendsto_const_nhds.sub hzero

/-! ### Two-stage Attack 2 combined success probability -/

/-- Union-bound lower estimate for two independent executions of Simon's algorithm (as in Attack 2
on Prøst-OTR-Even-Mansour): `(1 - ε)^2 ≥ 1 - 2 ε`. -/
theorem one_sub_two_mul_le_shiSuccessProb_sq (n c : ℕ) :
    1 - 2 * ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n)) ≤ (shiSuccessProb n c) ^ 2 := by
  unfold shiSuccessProb
  nlinarith [sq_nonneg ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n))]

/-- For `c ≥ 4` and `n ≥ 2`, even the joint two-stage success probability `(shiSuccessProb n c)^2`
of Attack 2 satisfies `1 - 2^(-n) ≤ (shiSuccessProb n c)^2`. -/
theorem one_sub_two_pow_neg_le_shiSuccessProb_sq {c n : ℕ} (hc : 4 ≤ c) (hn : 2 ≤ n) :
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ (shiSuccessProb n c) ^ 2 := by
  refine le_trans ?_ (one_sub_two_mul_le_shiSuccessProb_sq n c)
  have hpow : (0.6454 : ℝ) ^ c ≤ (0.6454 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  have hr : (4 : ℝ) * (0.6454 : ℝ) ^ c ≤ (0.7 : ℝ) := by
    have h4 : (4 : ℝ) * (0.6454 : ℝ) ^ 4 ≤ (0.7 : ℝ) := by norm_num
    linarith
  have hrpow : ((4 : ℝ) * (0.6454 : ℝ) ^ c) ^ n ≤ (0.7 : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hr n).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have hprod : 2 * ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    have hrew : (2 : ℝ) ^ n * (2 * ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n))) =
        2 * ((4 : ℝ) * (0.6454 : ℝ) ^ c) ^ n := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      rw [mul_pow, h4, pow_mul]
      ring
    have hle1 : (2 : ℝ) ^ n * (2 * ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n))) ≤ 1 := by
      rw [hrew]
      nlinarith
    have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    calc 2 * ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n))
        = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (2 * ((2 : ℝ) ^ n * (0.6454 : ℝ) ^ (c * n)))) := by
          field_simp [h2ne]
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * 1 := by
          exact mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ := mul_one _
  linarith

/-! ### Tables 1 and 2: Classical vs. Quantum Attack Comparisons -/

/-- Success probability `r² · 2^(-n)` of Zheng's classical attack 1 on OTR (`main.tex` line 325
and Table 1). -/
noncomputable def zhengAttack1Prob (n r : ℕ) : ℝ :=
  (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℤ))

/-- Success probability `s² (s + 1) · 2^(r - n)` of Zheng's classical attack 2 on OTR (`main.tex`
line 325 and Table 1). -/
noncomputable def zhengAttack2Prob (n r s : ℕ) : ℝ :=
  (s : ℝ) ^ 2 * ((s : ℝ) + 1) * (2 : ℝ) ^ ((r : ℤ) - (n : ℤ))

/-- Success probability `2^(-n/2)` of Christoph et al.'s classical related-key selective forgery
attack on Prøst-OTR-Even-Mansour (`main.tex` line 368 and Table 2). -/
noncomputable def christophAttackProb (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ) / 2)

/-- Table 1 comparison (Attack 1 vs. Zheng's attack 1): for `c ≥ 4` and `r² + 1 < 2^n`, Attack 1
strictly exceeds Zheng's attack 1 in success probability. -/
theorem zhengAttack1Prob_lt_shiSuccessProb {n c r : ℕ} (hc : 4 ≤ c)
    (hr : (r : ℝ) ^ 2 + 1 < (2 : ℝ) ^ n) :
    zhengAttack1Prob n r < shiSuccessProb n c := by
  refine lt_of_lt_of_le ?_ (one_sub_two_pow_neg_le_shiSuccessProb hc n)
  unfold zhengAttack1Prob
  rw [zpow_neg, zpow_natCast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : ((r : ℝ) ^ 2 + 1) * ((2 : ℝ) ^ n)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hpos, one_mul]
    exact hr
  linarith

/-- Table 1 comparison (Attack 1 vs. Zheng's attack 2): for `c ≥ 4` and
`s² (s + 1) 2^r + 1 < 2^n`, Attack 1 strictly exceeds Zheng's attack 2 in success probability. -/
theorem zhengAttack2Prob_lt_shiSuccessProb {n c r s : ℕ} (hc : 4 ≤ c)
    (hbound : (s : ℝ) ^ 2 * ((s : ℝ) + 1) * (2 : ℝ) ^ r + 1 < (2 : ℝ) ^ n) :
    zhengAttack2Prob n r s < shiSuccessProb n c := by
  refine lt_of_lt_of_le ?_ (one_sub_two_pow_neg_le_shiSuccessProb hc n)
  unfold zhengAttack2Prob
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hzpow : (2 : ℝ) ^ ((r : ℤ) - (n : ℤ)) = (2 : ℝ) ^ r * ((2 : ℝ) ^ n)⁻¹ := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [hzpow, zpow_neg, zpow_natCast]
  have hdiv : ((s : ℝ) ^ 2 * ((s : ℝ) + 1) * (2 : ℝ) ^ r + 1) * ((2 : ℝ) ^ n)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hpos, one_mul]
    exact hbound
  linarith

/-- Table 2 comparison (Attack 2 vs. Christoph's attack): for `c ≥ 4` and `n ≥ 2`, the single-stage
Simon bound `shiSuccessProb n c` strictly exceeds Christoph's `2^(-n/2)`. -/
theorem christophAttackProb_lt_shiSuccessProb {n c : ℕ} (hc : 4 ≤ c) (hn : 2 ≤ n) :
    christophAttackProb n < shiSuccessProb n c := by
  refine lt_of_lt_of_le ?_ (one_sub_two_pow_neg_le_shiSuccessProb hc n)
  unfold christophAttackProb
  have hhalf : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hneg : (2 : ℝ) ^ (-(n : ℤ)) ≤ (1 / 4 : ℝ) := by
    rw [zpow_neg, zpow_natCast]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this ⊢
      exact this
    have : ((2 : ℝ) ^ n)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
    linarith
  have h2inv : (2 : ℝ) ^ (-(1 : ℝ)) = (1 / 2 : ℝ) := by
    rw [Real.rpow_neg_one]; norm_num
  linarith

/-- Strengthened Table 2 comparison: for `c ≥ 4` and `n ≥ 2`, even the two-stage combined success
probability `(shiSuccessProb n c)^2` of Attack 2 strictly exceeds Christoph's `2^(-n/2)`. -/
theorem christophAttackProb_lt_shiSuccessProb_sq {n c : ℕ} (hc : 4 ≤ c) (hn : 2 ≤ n) :
    christophAttackProb n < (shiSuccessProb n c) ^ 2 := by
  refine lt_of_lt_of_le ?_ (one_sub_two_pow_neg_le_shiSuccessProb_sq hc hn)
  unfold christophAttackProb
  have hhalf : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (1 / 2 : ℝ) := by
    have hle : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2inv : (2 : ℝ) ^ (-(1 : ℝ)) = (1 / 2 : ℝ) := by
      rw [Real.rpow_neg_one]; norm_num
    linarith
  have hneg : (2 : ℝ) ^ (-(n : ℤ)) ≤ (1 / 4 : ℝ) := by
    rw [zpow_neg, zpow_natCast]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      norm_num at this ⊢
      exact this
    have : ((2 : ℝ) ^ n)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
    linarith
  linarith

/-- Quantum query complexity of Attack 1 / Attack 2 (`c * n` value queries) is `O(n)` (`main.tex`
Section 5, Tables 1–2). -/
theorem attackQueryCount_isBigO_id (c : ℕ) :
    (fun n : ℕ => ((c * n : ℕ) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(c : ℝ), Filter.Eventually.of_forall fun n => ?_⟩
  simp only [Nat.cast_mul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  exact le_rfl

/-- Quantum query complexity `c * n` is asymptotically strictly smaller (`o(n²)`) than Zheng's
classical `O(n²)` query complexity (`main.tex` Table 1). -/
theorem attackQueryCount_isLittleO_sq (c : ℕ) :
    (fun n : ℕ => ((c * n : ℕ) : ℝ)) =o[atTop] (fun n : ℕ => ((n : ℝ) ^ 2)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Filter.eventually_gt_atTop ⌈(c : ℝ) / ε⌉₊] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
    exact_mod_cast this
  have hgt : (c : ℝ) / ε < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
  have hmul : (c : ℝ) ≤ ε * (n : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hgt
    linarith
  simp only [Nat.cast_mul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, sq]
  nlinarith

end Papers.arxiv_2310_02924
