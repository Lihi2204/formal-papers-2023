module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with the Dym-Luks Ball and Cell Game (almost) Sixty Years Later",
   arXiv:2301.05633, https://arxiv.org/abs/2301.05633. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_05633.PureDeathProcess
public import Papers.arxiv_2301_05633.Transition
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Round Capture Asymptotics and Bonferroni Bounds for the Dym–Luks Game

Formalizes `a(r) = r ((n - 1) / n) ^ (r - 1)`, pure-death PGF derivatives at `x = 1`, factorial
moments, Bonferroni bounds, `O(β ^ r)` transition asymptotics, and summability limits under
standard Lean axioms.

## Main declarations
* `dymLuksApproxRate`, `dymLuksApproxRate_two_le_one`, `dymLuksApproxRate_two_gt_one`,
  `tendsto_dymLuksApproxRate_atTop`, `eventually_dymLuksApproxRate_mem_Ioc`: rate & limits.
* `deriv_pureDeathPGF_dymLuksApproxRate_one`, `pureDeathPGF_variance_deriv_dymLuksApproxRate_one`.
* `dymLuksSecondFactorial`, `sum_mul_dymLuksProbReal`, `sum_choose_two_dymLuksProbReal`,
  `one_sub_dymLuksProbReal_zero_le` .. `dymLuksProbReal_le_secondFactorial_of_two_le`.
* `exists_isBigO_dymLuksSecondFactorial` .. `summable_inv_one_sub_sub_inv_approxRate`.

## Source correspondence
Formalizes `arXiv:2301.05633v1` `main.tex` lines 222–237 (`P_{r, r - i}(n)` asymptotics with
`0 < β₁, β₂, β₃ < 1` and `a(r)`) and lines 249–258 (`F'_r(1)` and variance).
-/
public section
noncomputable section
namespace Papers.arxiv_2301_05633
open scoped BigOperators Topology
open Filter Asymptotics

/-! ### Section 1: Asymptotic single-ball capture rate `a(r) = r ((n - 1) / n) ^ (r - 1)` -/

/-- Asymptotic single-ball capture rate `a(r) = r ((n - 1) / n) ^ (r - 1)`. -/
def dymLuksApproxRate (n r : ℕ) : ℝ := (r : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (r - 1)
theorem dymLuksApproxRate_def (n : ℕ) : dymLuksApproxRate n =
    fun (r : ℕ) ↦ (r : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (r - 1) := by rfl
theorem dymLuksApproxRate_apply (n r : ℕ) :
    dymLuksApproxRate n r = (r : ℝ) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (r - 1) := by rfl
@[simp] theorem dymLuksApproxRate_zero (n : ℕ) : dymLuksApproxRate n 0 = 0 := by
  rw [dymLuksApproxRate_apply, Nat.cast_zero, zero_mul]
@[simp] theorem dymLuksApproxRate_one_balls {n : ℕ} : dymLuksApproxRate n 1 = 1 := by
  rw [dymLuksApproxRate_apply, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]

/-- Real-subtraction form of `dymLuksApproxRate n r` valid whenever `n ≥ 1`. -/
theorem dymLuksApproxRate_eq_of_one_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    dymLuksApproxRate n r = (r : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ (r - 1) := by
  rw [dymLuksApproxRate_apply, Nat.cast_sub hn, Nat.cast_one]

/-- Positivity of `dymLuksApproxRate n r` for `n ≥ 2` cells and `r ≥ 1` balls. -/
theorem dymLuksApproxRate_pos {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) : 0 < dymLuksApproxRate n r := by
  rw [dymLuksApproxRate_eq_of_one_le (by omega) r]; exact mul_pos (by exact_mod_cast hr)
    (pow_pos (div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))) (by positivity)) _)

private lemma nat_le_two_pow_pred {r : ℕ} (hr : 1 ≤ r) : r ≤ 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    simp only [Nat.add_sub_cancel] at ih ⊢; omega

/-- For `n = 2` cells, `dymLuksApproxRate 2 r ≤ 1` holds for all `r : ℕ`. -/
theorem dymLuksApproxRate_two_le_one (r : ℕ) : dymLuksApproxRate 2 r ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [dymLuksApproxRate_zero]; norm_num
  · rw [dymLuksApproxRate_eq_of_one_le (by omega) r,
      show (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos (by norm_num) _)).mpr (by exact_mod_cast nat_le_two_pow_pred hr)

/-- Counterexample showing `dymLuksApproxRate n 2 > 1` for every `n ≥ 3`. -/
theorem dymLuksApproxRate_two_gt_one {n : ℕ} (hn : 3 ≤ n) : 1 < dymLuksApproxRate n 2 := by
  rw [dymLuksApproxRate_eq_of_one_le (by omega) 2]; have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [pow_one]; rw [← mul_div_assoc, one_lt_div (by linarith)]; linarith

private lemma tendsto_nat_succ_mul_pow_atTop {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) atTop (𝓝 0) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * q ^ k) atTop (𝓝 0) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
  simpa using (hmul.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).congr fun k ↦ by ring

/-- For every fixed `n ≥ 2`, `dymLuksApproxRate n r` converges to `0` as `r → ∞`. -/
theorem tendsto_dymLuksApproxRate_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (dymLuksApproxRate n) atTop (𝓝 0) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp ((tendsto_nat_succ_mul_pow_atTop
    (div_nonneg (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith : ((n : ℝ) - 1) / (n : ℝ) < 1)).congr fun k ↦ by
      rw [dymLuksApproxRate_eq_of_one_le (by omega) (k + 1), Nat.add_sub_cancel])

/-- For every `n ≥ 2`, `dymLuksApproxRate n r` eventually lies in `(0, 1]`. -/
theorem eventually_dymLuksApproxRate_mem_Ioc {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ r in atTop, 0 < dymLuksApproxRate n r ∧ dymLuksApproxRate n r ≤ 1 :=
  (Filter.eventually_ge_atTop 1).and ((tendsto_dymLuksApproxRate_atTop hn).eventually
    (Iio_mem_nhds zero_lt_one)) |>.mono fun _ ⟨hr, hrl⟩ ↦ ⟨dymLuksApproxRate_pos hn hr, hrl.le⟩

/-! ### Section 2: Specialization of `pureDeathPGF` derivatives at `x = 1` -/

private lemma one_div_dymLuksApproxRate {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    1 / dymLuksApproxRate n j = (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) := by
  rw [dymLuksApproxRate_eq_of_one_le (by omega) j, one_div, mul_inv, ← inv_pow, inv_div]

/-- First derivative of `pureDeathPGF (dymLuksApproxRate n) r` at `x = 1`. -/
theorem deriv_pureDeathPGF_dymLuksApproxRate_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    deriv (pureDeathPGF (dymLuksApproxRate n) r) 1 =
      ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) := by
  rw [deriv_pureDeathPGF_one fun j hj ↦ (dymLuksApproxRate_pos hn (Finset.mem_Icc.mp hj).1).ne']
  exact Finset.sum_congr rfl fun j _ ↦ one_div_dymLuksApproxRate hn j

/-- Second-derivative variance identity for `pureDeathPGF (dymLuksApproxRate n) r` at `x = 1`. -/
theorem pureDeathPGF_variance_deriv_dymLuksApproxRate_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    iteratedDeriv 2 (pureDeathPGF (dymLuksApproxRate n) r) 1 +
        deriv (pureDeathPGF (dymLuksApproxRate n) r) 1 -
        (deriv (pureDeathPGF (dymLuksApproxRate n) r) 1) ^ 2 =
      (∑ j ∈ Finset.Icc 1 r, ((j : ℝ)⁻¹) ^ 2 * ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * j - 2)) -
        ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) := by
  rw [pureDeathPGF_variance_deriv_one fun j hj ↦
    (dymLuksApproxRate_pos hn (Finset.mem_Icc.mp hj).1).ne']
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    (Finset.sum_congr rfl fun j _ ↦ one_div_dymLuksApproxRate hn j)
  rw [one_div, ← inv_pow, ← one_div, one_div_dymLuksApproxRate hn j, mul_pow, ← pow_mul,
    show (j - 1) * 2 = 2 * j - 2 by have := (Finset.mem_Icc.mp hj).1; omega]

/-! ### Section 3: Factorial moments and Bonferroni bounds for single-round captures -/

/-- Exact second factorial moment `𝔼[T(T - 1) / 2]` of single-round captures `T`. -/
def dymLuksSecondFactorial (n r : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) ^ (r - 2)) / (n : ℝ) ^ r

theorem dymLuksSecondFactorial_def (n r : ℕ) : dymLuksSecondFactorial n r = (n.choose 2 : ℝ) *
    (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) ^ (r - 2)) / (n : ℝ) ^ r := by rfl

@[simp] theorem dymLuksSecondFactorial_apply (n r : ℕ) : dymLuksSecondFactorial n r =
    (n.choose 2 : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) ^ (r - 2)) /
      (n : ℝ) ^ r := by rfl

/-- Nonnegativity of `dymLuksSecondFactorial n r`. -/
theorem dymLuksSecondFactorial_nonneg (n r : ℕ) : 0 ≤ dymLuksSecondFactorial n r := by
  rw [dymLuksSecondFactorial_apply]; positivity

private lemma sum_choose_captureCount (n r k : ℕ) :
    ∑ t ∈ Finset.range (r + 1), t.choose k * captureCount n r t =
      n.choose k * (r.choose k * k.factorial * (n - k) ^ (r - k)) := by
  classical
  have hfib : ∀ t ∈ Finset.range (r + 1), t.choose k * captureCount n r t =
      ∑ ω ∈ Finset.univ.filter fun ω : Fin r → Fin n ↦ capturedCount ω = t,
        (capturedCount ω).choose k := fun t _ ↦ by
    rw [captureCount_apply, Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart : ∑ t ∈ Finset.range (r + 1), t.choose k * captureCount n r t =
      ∑ ω : Fin r → Fin n, (capturedCount ω).choose k := by
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_biUnion, show (Finset.range (r + 1)).biUnion
        (fun t ↦ Finset.univ.filter fun ω : Fin r → Fin n ↦ capturedCount ω = t) = Finset.univ by
      ext ω; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact ⟨capturedCount ω, Nat.lt_succ_of_le (capturedCount_le ω), rfl⟩]
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ω h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hinner : ∀ ω : Fin r → Fin n, (capturedCount ω).choose k = ∑ S ∈ Finset.powersetCard k
      (Finset.univ : Finset (Fin n)), if S ⊆ singletonCells ω then 1 else 0 := fun ω ↦ by
    rw [← card_singletonCells, ← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1; ext S; simp [Finset.mem_powersetCard, and_comm]
  rw [hpart]; simp_rw [hinner]; rw [Finset.sum_comm]
  have houter : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (∑ ω : Fin r → Fin n, if S ⊆ singletonCells ω then 1 else 0) =
        r.choose k * k.factorial * (n - k) ^ (r - k) := fun S hS ↦ by
    rw [← Finset.card_filter, card_filter_singletonCells_superset,
      (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Exact first moment `∑_{t=0}^r t P_{r, r - t}(n) = a(r)` for `n ≥ 1`. -/
theorem sum_mul_dymLuksProbReal {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ t ∈ Finset.range (r + 1), (t : ℝ) * dymLuksProbReal n r t) = dymLuksApproxRate n r := by
  simp_rw [dymLuksProbReal_eq_captureCount_div, ← mul_div_assoc, ← Finset.sum_div]
  have h1 := congrArg (Nat.cast (R := ℝ)) (sum_choose_captureCount n r 1)
  simp only [Nat.choose_one_right, Nat.factorial_one, mul_one] at h1
  push_cast at h1; rw [h1, dymLuksApproxRate_apply]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [show (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) by
      conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one], div_pow]
    field_simp [show (n : ℝ) ≠ 0 by positivity]

/-- Exact second factorial moment `∑_{t=0}^r \binom{t}{2} P_{r, r - t}(n)` for `n ≥ 1`. -/
theorem sum_choose_two_dymLuksProbReal {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ t ∈ Finset.range (r + 1), (t.choose 2 : ℝ) * dymLuksProbReal n r t) =
      dymLuksSecondFactorial n r := by
  simp_rw [dymLuksProbReal_eq_captureCount_div, ← mul_div_assoc, ← Finset.sum_div]
  have h2 := sum_choose_captureCount n r 2
  have hmul := Nat.descFactorial_eq_factorial_mul_choose r 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one] at hmul
  rw [show r.choose 2 * (2 : ℕ).factorial = r * (r - 1) by linarith] at h2
  have hcast := congrArg (Nat.cast (R := ℝ)) h2; push_cast at hcast
  rw [hcast, dymLuksSecondFactorial_apply]; field_simp [pow_ne_zero r (by positivity : (n : ℝ) ≠ 0)]

/-- Upper Bonferroni bound `1 - P_{r, r}(n) ≤ a(r)` for `n ≥ 1`. -/
theorem one_sub_dymLuksProbReal_zero_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    1 - dymLuksProbReal n r 0 ≤ dymLuksApproxRate n r := by
  rw [← sum_dymLuksProbReal hn r, ← sum_mul_dymLuksProbReal hn r, Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_right]
  exact Finset.sum_le_sum fun k _ ↦ by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ _)
      (dymLuksProbReal_nonneg n r (k + 1))

/-- Lower Bonferroni bound `a(r) - (1 - P_{r, r}(n)) ≤ B_2(n, r)` for `n ≥ 1`. -/
theorem dymLuksApproxRate_sub_one_sub_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    dymLuksApproxRate n r - (1 - dymLuksProbReal n r 0) ≤ dymLuksSecondFactorial n r := by
  rw [← sum_mul_dymLuksProbReal hn r, ← sum_dymLuksProbReal hn r,
    ← sum_choose_two_dymLuksProbReal hn r, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, show Nat.choose 0 2 = 0 by decide,
    add_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : k ≤ (k + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by cases k <;> nlinarith)
  have hcast : (k : ℝ) ≤ ((k + 1).choose 2 : ℝ) := by exact_mod_cast hk
  rw [← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (dymLuksProbReal_nonneg n r (k + 1))

/-- Upper bound `P_{r, r - 1}(n) ≤ a(r)` for `n ≥ 1`. -/
theorem dymLuksProbReal_one_le_approxRate {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    dymLuksProbReal n r 1 ≤ dymLuksApproxRate n r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [dymLuksProbReal_eq_zero_of_lt (by omega), dymLuksApproxRate_zero]
  · rw [← sum_mul_dymLuksProbReal hn r]; simpa using Finset.single_le_sum
      (fun t _ ↦ mul_nonneg (Nat.cast_nonneg t) (dymLuksProbReal_nonneg n r t))
      (Finset.mem_range.mpr (by omega : 1 < r + 1))

/-- Lower bound `a(r) - P_{r, r - 1}(n) ≤ 2 B_2(n, r)` for `n ≥ 1`. -/
theorem dymLuksApproxRate_sub_probReal_one_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    dymLuksApproxRate n r - dymLuksProbReal n r 1 ≤ 2 * dymLuksSecondFactorial n r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [dymLuksApproxRate_zero, dymLuksProbReal_eq_zero_of_lt (by omega), sub_zero]
    exact mul_nonneg two_pos.le (dymLuksSecondFactorial_nonneg n 0)
  · rw [← sum_mul_dymLuksProbReal hn r, ← sum_choose_two_dymLuksProbReal hn r, Finset.mul_sum,
      show dymLuksProbReal n r 1 = ∑ t ∈ Finset.range (r + 1),
        if t = 1 then dymLuksProbReal n r t else 0 by
        simp [Finset.mem_range.mpr (by omega : 1 < r + 1)], ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rcases Nat.lt_trichotomy t 1 with ht0 | rfl | ht2
    · obtain rfl : t = 0 := by omega
      simp
    · simp
    · rw [ite_eq_right_iff.mpr (by omega), sub_zero]
      have hmul : t ≤ 2 * t.choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
        exact Nat.le_mul_of_pos_right t (by omega)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast hmul : (t : ℝ) ≤ 2 * (t.choose 2 : ℝ)) (dymLuksProbReal_nonneg n r t)

/-- Tail capture bound `∑_{t=2}^r P_{r, r - t}(n) ≤ B_2(n, r)` for `n ≥ 1`. -/
theorem sum_Icc_two_dymLuksProbReal_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ t ∈ Finset.Icc 2 r, dymLuksProbReal n r t) ≤ dymLuksSecondFactorial n r := by
  rw [← sum_choose_two_dymLuksProbReal hn r]
  refine (Finset.sum_le_sum fun t ht ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
    fun t _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (dymLuksProbReal_nonneg n r t))
  have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
  have hch : 1 ≤ t.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
    exact (by norm_num : 1 * 2 = 2 * 1).trans_le (Nat.mul_le_mul ht2 (by omega))
  simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hch : (1 : ℝ) ≤ _)
    (dymLuksProbReal_nonneg n r t)

/-- Individual multi-capture bound `P_{r, r - i}(n) ≤ B_2(n, r)` for `i ≥ 2` and `n ≥ 1`. -/
theorem dymLuksProbReal_le_secondFactorial_of_two_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {i : ℕ} (hi : 2 ≤ i) : dymLuksProbReal n r i ≤ dymLuksSecondFactorial n r := by
  by_cases hir : i ≤ r
  · exact (Finset.single_le_sum (fun t _ ↦ dymLuksProbReal_nonneg n r t)
      (Finset.mem_Icc.mpr ⟨hi, hir⟩)).trans (sum_Icc_two_dymLuksProbReal_le hn r)
  · rw [dymLuksProbReal_eq_zero_of_lt (by omega)]; exact dymLuksSecondFactorial_nonneg n r

/-! ### Section 4: Transition probability asymptotics and downstream summability limits -/

private lemma dymLuksSecondFactorial_eq_approxRate_mul {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksSecondFactorial n r = dymLuksApproxRate n r *
      ((1 / 2 : ℝ) * ((r - 1 : ℕ) : ℝ) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (r - 2)) := by
  rcases r with _ | _ | r
  · simp [dymLuksSecondFactorial_apply]
  · simp [dymLuksSecondFactorial_apply]
  · rw [dymLuksSecondFactorial_apply, dymLuksApproxRate_eq_of_one_le (by omega) (r + 1 + 1),
      Nat.add_sub_cancel, show r + 1 + 1 - 2 = r by omega]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [← Nat.choose_two_right] at h2
    have hcast := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    rw [show (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 by linarith, Nat.cast_sub hn,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, div_pow, div_pow, pow_succ (n : ℝ) (r + 1),
      pow_succ ((n : ℝ) - 1) r]; field_simp [show (n : ℝ) ≠ 0 by linarith,
        show (n : ℝ) - 1 ≠ 0 by linarith]

private lemma dymLuksSecondFactorial_div_approxRate {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    dymLuksSecondFactorial n r / dymLuksApproxRate n r =
      (1 / 2 : ℝ) * ((r - 1 : ℕ) : ℝ) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (r - 2) := by
  rw [dymLuksSecondFactorial_eq_approxRate_mul hn r,
    mul_div_cancel_left₀ _ (dymLuksApproxRate_pos hn hr).ne']

private lemma tendsto_nat_pred_mul_pow_atTop {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun r : ℕ ↦ ((r - 1 : ℕ) : ℝ) * q ^ (r - 2)) atTop (𝓝 0) :=
  (Filter.tendsto_add_atTop_iff_nat 2).mp
    ((tendsto_nat_succ_mul_pow_atTop hq0 hq1).congr fun _ ↦ by simp)

/-- Exponential `Big-O` bound `B_2(n, r) = O(a(r) β ^ r)` for some `0 < β < 1` (`n ≥ 2`). -/
theorem exists_isBigO_dymLuksSecondFactorial {n : ℕ} (hn : 2 ≤ n) : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
    dymLuksSecondFactorial n =O[atTop] (fun r ↦ dymLuksApproxRate n r * β ^ r) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 1); let β : ℝ := (1 + ρ) / 2
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
  have hρ1 : ρ < 1 := by dsimp [ρ]; rw [div_lt_one (by linarith)]; linarith
  have hβ0 : 0 < β := by dsimp [β]; linarith
  refine ⟨β, hβ0, by dsimp [β]; linarith, IsBigO.of_bound 1 ?_⟩
  have htend : Tendsto (fun r : ℕ ↦
      dymLuksSecondFactorial n r / (dymLuksApproxRate n r * β ^ r)) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := 1 / (2 * β ^ 2))).mul (tendsto_nat_pred_mul_pow_atTop
      (div_nonneg hρ0 hβ0.le) (by rw [div_lt_one hβ0]; dsimp [β]; linarith))
    rw [mul_zero] at hlim
    refine hlim.congr' (Filter.eventually_ge_atTop 2 |>.mono fun r hr ↦ ?_)
    have ha := (dymLuksApproxRate_pos hn (by omega : 1 ≤ r)).ne'
    dsimp only; rw [dymLuksSecondFactorial_eq_approxRate_mul hn r, show β ^ r = β ^ 2 * β ^ (r - 2)
      by conv_lhs => rw [show r = 2 + (r - 2) by omega, pow_add], div_pow (a := ρ), div_pow]
    dsimp [ρ]; field_simp [ha, hβ0.ne']
  filter_upwards [Filter.eventually_ge_atTop 1,
    htend.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with r hr hbd
  have hden := mul_pos (dymLuksApproxRate_pos hn hr) (pow_pos hβ0 r)
  simpa only [Real.norm_eq_abs, abs_of_pos hden, one_mul] using
    ((div_lt_one hden).mp (by rwa [abs_div, abs_of_pos hden] at hbd)).le

private lemma exists_isBigO_relErr {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hle : ∀ r, 1 ≤ r → f r ≤ dymLuksApproxRate n r)
    (hbd : ∀ r, 1 ≤ r → dymLuksApproxRate n r - f r ≤ k * dymLuksSecondFactorial n r) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ err : ℕ → ℝ, err =O[atTop] (fun r ↦ β ^ r) ∧
      ∀ r : ℕ, 1 ≤ r → f r = dymLuksApproxRate n r * (1 + err r) := by
  obtain ⟨β, hβ0, hβ1, hbig⟩ := exists_isBigO_dymLuksSecondFactorial hn
  let err : ℕ → ℝ := fun r ↦ (f r - dymLuksApproxRate n r) / dymLuksApproxRate n r
  obtain ⟨C, hC⟩ := isBigO_iff.mp hbig
  refine ⟨β, hβ0, hβ1, err, isBigO_iff.mpr ⟨k * max C 0, ?_⟩, fun r hr ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1, hC] with r hr hCr
    have ha := dymLuksApproxRate_pos hn hr
    rw [show ‖dymLuksApproxRate n r * β ^ r‖ = dymLuksApproxRate n r * ‖β ^ r‖ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos ha]] at hCr
    have hCr' := hCr.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg ha.le (norm_nonneg _)))
    have herr : ‖err r‖ ≤ k * ‖dymLuksSecondFactorial n r‖ / dymLuksApproxRate n r := by
      dsimp [err]; simp only [abs_div, abs_of_pos ha, abs_of_nonpos (sub_nonpos.mpr (hle r hr)),
        neg_sub, abs_of_nonneg (dymLuksSecondFactorial_nonneg n r)]
      exact div_le_div_of_nonneg_right (hbd r hr) ha.le
    calc ‖err r‖ ≤ k * (max C 0 * (dymLuksApproxRate n r * ‖β ^ r‖)) / dymLuksApproxRate n r :=
          herr.trans (by gcongr)
      _ = (k * max C 0) * ‖β ^ r‖ := by field_simp [ha.ne']
  · dsimp [err]; rw [mul_add, mul_one, mul_div_cancel₀ _ (dymLuksApproxRate_pos hn hr).ne']; ring

/-- Exponentially accurate approximation `P_{r, r}(n) = 1 - a(r) (1 + O(β₁ ^ r))` (`0 < β₁ < 1`). -/
theorem exists_isBigO_dymLuksProbReal_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ < 1 ∧ ∃ err : ℕ → ℝ, err =O[atTop] (fun r ↦ β₁ ^ r) ∧
      ∀ r : ℕ, 1 ≤ r → dymLuksProbReal n r 0 = 1 - dymLuksApproxRate n r * (1 + err r) := by
  obtain ⟨β₁, hβ0, hβ1, err, herr, heq⟩ := exists_isBigO_relErr hn
    (fun r ↦ 1 - dymLuksProbReal n r 0) 1 zero_le_one
    (fun r _ ↦ one_sub_dymLuksProbReal_zero_le (by omega) r)
    (fun r _ ↦ by simpa using dymLuksApproxRate_sub_one_sub_le (by omega : 1 ≤ n) r)
  exact ⟨β₁, hβ0, hβ1, err, herr, fun r hr ↦ by linarith [heq r hr]⟩

/-- Exponentially accurate approximation `P_{r, r - 1}(n) = a(r) (1 + O(β₂ ^ r))` (`0 < β₂ < 1`). -/
theorem exists_isBigO_dymLuksProbReal_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ β₂ : ℝ, 0 < β₂ ∧ β₂ < 1 ∧ ∃ err : ℕ → ℝ, err =O[atTop] (fun r ↦ β₂ ^ r) ∧
      ∀ r : ℕ, 1 ≤ r → dymLuksProbReal n r 1 = dymLuksApproxRate n r * (1 + err r) :=
  exists_isBigO_relErr hn (fun r ↦ dymLuksProbReal n r 1) 2 (by norm_num)
    (fun r _ ↦ dymLuksProbReal_one_le_approxRate (by omega) r)
    (fun r _ ↦ dymLuksApproxRate_sub_probReal_one_le (by omega) r)

/-- Exponentially small `Big-O` bound `O(a(r) β₃ ^ r)` for multi-ball captures `i ≥ 2`. -/
theorem exists_isBigO_dymLuksProbReal_ge_two {n : ℕ} (hn : 2 ≤ n) : ∃ β₃ : ℝ, 0 < β₃ ∧ β₃ < 1 ∧
    (fun r ↦ ∑ i ∈ Finset.Icc 2 r, dymLuksProbReal n r i) =O[atTop]
      (fun r ↦ dymLuksApproxRate n r * β₃ ^ r) ∧ ∀ i : ℕ, 2 ≤ i →
        (fun r ↦ dymLuksProbReal n r i) =O[atTop] (fun r ↦ dymLuksApproxRate n r * β₃ ^ r) := by
  obtain ⟨β₃, hβ0, hβ1, hbig⟩ := exists_isBigO_dymLuksSecondFactorial hn
  refine ⟨β₃, hβ0, hβ1, (IsBigO.of_bound' (Eventually.of_forall fun r ↦ ?_)).trans hbig,
    fun i hi ↦ (IsBigO.of_bound' (Eventually.of_forall fun r ↦ ?_)).trans hbig⟩
  · simp only [Real.norm_eq_abs, abs_of_nonneg (dymLuksSecondFactorial_nonneg n r),
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ dymLuksProbReal_nonneg n r i)]
    exact sum_Icc_two_dymLuksProbReal_le (by omega) r
  · simp only [Real.norm_eq_abs, abs_of_nonneg (dymLuksProbReal_nonneg n r i),
      abs_of_nonneg (dymLuksSecondFactorial_nonneg n r)]
    exact dymLuksProbReal_le_secondFactorial_of_two_le (by omega) r hi

/-- The ratio `B_2(n, r) / a(r)` tends to `0` as `r → ∞` for `n ≥ 2`. -/
theorem tendsto_dymLuksSecondFactorial_div_approxRate {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r ↦ dymLuksSecondFactorial n r / dymLuksApproxRate n r) atTop (𝓝 0) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 1)
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_nat_pred_mul_pow_atTop
    (div_nonneg (by linarith) (by linarith) : 0 ≤ ρ)
    (by dsimp [ρ]; rw [div_lt_one (by linarith)]; linarith : ρ < 1))
  rw [mul_zero] at hlim
  exact hlim.congr' (Filter.eventually_ge_atTop 1 |>.mono fun r hr ↦ by
    dsimp only; rw [dymLuksSecondFactorial_div_approxRate hn hr]; ring)

private lemma tendsto_div_approxRate_of_bounds {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) (k : ℝ)
    (hle : ∀ r, f r ≤ dymLuksApproxRate n r)
    (hbd : ∀ r, dymLuksApproxRate n r - f r ≤ k * dymLuksSecondFactorial n r) :
    Tendsto (fun r ↦ f r / dymLuksApproxRate n r) atTop (𝓝 1) := by
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := k)).mul (tendsto_dymLuksSecondFactorial_div_approxRate hn))
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Filter.eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_)
    (Filter.eventually_ge_atTop 1 |>.mono fun r hr ↦
      (div_le_one (dymLuksApproxRate_pos hn hr)).mpr (hle r))
  have ha := dymLuksApproxRate_pos hn hr
  rw [show 1 - k * (dymLuksSecondFactorial n r / dymLuksApproxRate n r) =
    (dymLuksApproxRate n r - k * dymLuksSecondFactorial n r) / dymLuksApproxRate n r by
    field_simp [ha.ne'], div_le_div_iff_of_pos_right ha]; linarith [hbd r]

/-- The ratio `(1 - P_{r, r}(n)) / a(r)` tends to `1` as `r → ∞` for `n ≥ 2`. -/
theorem tendsto_one_sub_dymLuksProbReal_div_approxRate {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r ↦ (1 - dymLuksProbReal n r 0) / dymLuksApproxRate n r) atTop (𝓝 1) :=
  tendsto_div_approxRate_of_bounds hn _ 1 (fun r ↦ one_sub_dymLuksProbReal_zero_le (by omega) r)
    (fun r ↦ by simpa using dymLuksApproxRate_sub_one_sub_le (by omega : 1 ≤ n) r)

/-- The conditional single-capture ratio `P_{r, r - 1}(n) / (1 - P_{r, r}(n))` tends to `1`. -/
theorem tendsto_dymLuksProbReal_one_div_one_sub {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r ↦ dymLuksProbReal n r 1 / (1 - dymLuksProbReal n r 0)) atTop (𝓝 1) := by
  have hnum := tendsto_div_approxRate_of_bounds hn (fun r ↦ dymLuksProbReal n r 1) 2
    (fun r ↦ dymLuksProbReal_one_le_approxRate (by omega) r)
    (fun r ↦ dymLuksApproxRate_sub_probReal_one_le (by omega) r)
  have hquot := hnum.div (tendsto_one_sub_dymLuksProbReal_div_approxRate hn) one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' (Filter.eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_)
  have ha := (dymLuksApproxRate_pos hn hr).ne'
  have hq := sub_ne_zero.mpr (dymLuksProbReal_zero_lt_one hn hr).ne'
  dsimp only [Pi.div_apply]; field_simp [ha, hq]

private lemma dymLuksSecondFactorial_two_of_ge_two {r : ℕ} (hr : 2 ≤ r) :
    dymLuksSecondFactorial 2 (r + 1) = 0 := by
  rw [dymLuksSecondFactorial_apply, show (2 - 2 : ℕ) = 0 by norm_num, Nat.cast_zero,
    zero_pow (by omega : r + 1 - 2 ≠ 0)]; simp

private lemma summable_n3_geom_mul {n : ℕ} (hn3 : 2 < n) (k : ℕ) (C : ℝ) : Summable fun r : ℕ ↦
    C * ((r : ℝ) ^ k * ((n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) ^ r) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  let q : ℝ := (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (sq_pos_of_pos (by linarith))]; nlinarith
  exact (summable_pow_mul_geometric_of_norm_lt_one k
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)).mul_left C

private lemma dymLuksSecondFactorial_div_approxRate_succ_eq {n r : ℕ} (hn3 : 2 < n) (hr : 1 ≤ r) :
    dymLuksSecondFactorial n (r + 1) / dymLuksApproxRate n (r + 1) = (1 / 2 : ℝ) * (r : ℝ) *
      (((n : ℝ) - 2) ^ r / ((n : ℝ) - 1) ^ r) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [dymLuksSecondFactorial_div_approxRate (by omega) (by omega), Nat.add_sub_cancel,
    show k + 1 + 1 - 2 = k by omega, div_pow, pow_succ ((n : ℝ) - 2) k,
    pow_succ ((n : ℝ) - 1) k]
  field_simp [show (n : ℝ) - 2 ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]

/-- Summability of `B_2(n, r + 1) / a(r + 1) ^ 2` over `r : ℕ` for `n ≥ 2`. -/
theorem summable_dymLuksSecondFactorial_div_sq {n : ℕ} (hn : 2 ≤ n) :
    Summable fun r : ℕ ↦ dymLuksSecondFactorial n (r + 1) / (dymLuksApproxRate n (r + 1)) ^ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr; rw [dymLuksSecondFactorial_two_of_ge_two hr, zero_div]
  · have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    let C : ℝ := ((n : ℝ) - 1) / (2 * ((n : ℝ) - 2))
    refine Summable.of_nonneg_of_le
      (fun r ↦ div_nonneg (dymLuksSecondFactorial_nonneg n (r + 1)) (sq_nonneg _))
      (fun r ↦ ?_) (by simpa using summable_n3_geom_mul hn3 0 C)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [zero_add, dymLuksSecondFactorial_apply, Nat.cast_one, Nat.sub_self, Nat.cast_zero,
        mul_zero, zero_mul, zero_div, pow_zero, mul_one]
      exact div_nonneg (by linarith) (by linarith)
    · rw [sq, ← div_div, dymLuksSecondFactorial_div_approxRate_succ_eq hn3 hr,
        dymLuksApproxRate_eq_of_one_le (by omega) (r + 1), Nat.add_sub_cancel,
        show (1 / 2 : ℝ) * (r : ℝ) * (((n : ℝ) - 2) ^ r / ((n : ℝ) - 1) ^ r) *
          (((n : ℝ) - 1) / ((n : ℝ) - 2)) / (((r + 1 : ℕ) : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ r) =
          ((r : ℝ) / ((r : ℝ) + 1)) * (C * ((n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) ^ r) by
        push_cast; dsimp [C]; rw [div_pow, div_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
        field_simp [show (n : ℝ) - 2 ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
          show (n : ℝ) ≠ 0 by linarith]]
      exact mul_le_of_le_one_left (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (pow_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) r))
        ((div_le_one (by positivity)).mpr (by linarith))

/-- Summability of `(B_2(n, r + 1) / a(r + 1)) * (n / (n - 1)) ^ (r + 1)` over `r : ℕ`. -/
theorem summable_dymLuksSecondFactorial_mul_pow_div {n : ℕ} (hn : 2 ≤ n) :
    Summable fun r : ℕ ↦ (dymLuksSecondFactorial n (r + 1) / dymLuksApproxRate n (r + 1)) *
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    rw [dymLuksSecondFactorial_two_of_ge_two hr, zero_div, zero_mul]
  · have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    let C : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 2))
    refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (div_nonneg
        (dymLuksSecondFactorial_nonneg n (r + 1)) (dymLuksApproxRate_pos hn (by omega)).le)
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) _))
      (fun r ↦ ?_) (summable_n3_geom_mul hn3 1 C)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [dymLuksSecondFactorial_apply]
    · rw [dymLuksSecondFactorial_div_approxRate_succ_eq hn3 hr, pow_succ ((n : ℝ) / _)]
      dsimp [C]; rw [div_pow, div_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul, pow_one]
      field_simp [show (n : ℝ) - 2 ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
        show (n : ℝ) ≠ 0 by linarith]; ring_nf; rfl

/-- Summability of `1 / (1 - P_{r+1, r+1}(n)) - 1 / a(r + 1)` over `r : ℕ` for `n ≥ 2`. -/
theorem summable_inv_one_sub_sub_inv_approxRate {n : ℕ} (hn : 2 ≤ n) : Summable fun r : ℕ ↦
    1 / (1 - dymLuksProbReal n (r + 1) 0) - 1 / dymLuksApproxRate n (r + 1) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_dymLuksSecondFactorial_div_sq hn).mul_left 2) ?_
  filter_upwards [((tendsto_one_sub_dymLuksProbReal_div_approxRate hn).comp
    (Filter.tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with r hr
  have ha := dymLuksApproxRate_pos hn (by omega : 1 ≤ r + 1)
  have hq := sub_pos.mpr (dymLuksProbReal_zero_lt_one hn (by omega : 1 ≤ r + 1))
  dsimp only [Function.comp_apply] at hr; rw [lt_div_iff₀ ha] at hr
  have hden : (dymLuksApproxRate n (r + 1)) ^ 2 / 2 ≤
      (1 - dymLuksProbReal n (r + 1) 0) * dymLuksApproxRate n (r + 1) := by nlinarith [ha.le]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq
    (one_sub_dymLuksProbReal_zero_le (by omega) (r + 1)))),
    div_sub_div _ _ hq.ne' ha.ne', one_mul, mul_one]
  exact (div_le_div_of_nonneg_right (dymLuksApproxRate_sub_one_sub_le (by omega) (r + 1))
    (mul_pos hq ha).le).trans ((div_le_div_of_nonneg_left (dymLuksSecondFactorial_nonneg n (r + 1))
      (by positivity) hden).trans_eq (by field_simp [ha.ne']))

end Papers.arxiv_2301_05633
