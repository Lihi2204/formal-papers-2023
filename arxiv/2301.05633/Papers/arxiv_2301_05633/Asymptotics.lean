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

public import PaperLib.Analysis.SpecificLimits.StolzCesaro
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_05633.ErrorBounds
public import Papers.arxiv_2301_05633.TransitionAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-`r` Asymptotics for the Mean and Variance of the Dym–Luks Game Duration

Formalizes the second raw moment recurrence, convergence of the Dym–Luks expectation error
`E_n(r)` and the `O(1)` asymptotic expansion `M_n(r) = ∑_{j=1}^r j⁻¹ (n/(n-1))^{j-1} + O(1)`,
divergence `M_n^{approx}(r) → +∞` and ratio `M_n(r) / M_n^{approx}(r) → 1`, and the
Stolz–Cesàro variance ratio theorem `Var_n(r) / Var_n^{approx}(r) → 1` for every fixed `n ≥ 2`
under standard Lean axioms.

## Main declarations

* `dymLuksSecondMoment`, `dymLuksSecondMoment_mul_one_sub`,
  `dymLuksSecondMoment_sub_pred_mul_one_sub`: second raw moment `𝔼[X_{n, r}^2]` via
  `(x d/dx)^2 F_{r, n}(1)` and its linear step recurrences (`n ≥ 2`).
* `dymLuksVariance_eq_secondMoment_sub_sq`: identity `Var_n(r) = 𝔼[X_{n, r}^2] - M_n(r)^2`.
* `summable_dymLuksError_sub_succ`, `exists_tendsto_dymLuksError`, `dymLuksError_isBigO_one`,
  `dymLuksMean_eq_approx_add_isBigO`: summability of `E_n(r + 1) - E_n(r)`, existence of
  `lim_{r → ∞} E_n(r)`, and the `O(1)` asymptotic expectation theorem.
* `tendsto_dymLuksMeanApprox_atTop`, `tendsto_dymLuksMean_div_approx`: divergence of the
  approximating expectation and asymptotic ratio `M_n(r) / M_n^{approx}(r) → 1`.
* `dymLuksSecondMoment_le_sum_mul_inv_one_sub`, `tendsto_dymLuksVariance_step_div`,
  `tendsto_dymLuksVariance_div_approx`: variance-increment limit and Stolz–Cesàro ratio
  `Var_n(r) / Var_n^{approx}(r) → 1` (`n ≥ 2`).

## Source correspondence

* `arXiv:2301.05633v1`, `main.tex` lines 91–95 (Dym–Luks `O(1)` expectation asymptotic as
  `r → ∞`) and lines 331–337 (ratio convergence `M_n(r) / M_n^{approx}(r) → 1` and
  `Var_n(r) / Var_n^{approx}(r) → 1`).
-/

public section

namespace Papers.arxiv_2301_05633

open scoped BigOperators Topology
open Filter Asymptotics

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (r + 1), f j = (∑ j ∈ Finset.Icc 1 r, f j) + f (r + 1) := by
  rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
    add_comm]

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.range (r + 1), f t = f 0 + ∑ t ∈ Finset.Icc 1 r, f t := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, add_assoc, ← sum_Icc_one_succ]

private lemma sum_Icc_split_left {M : Type*} [AddCommMonoid M] {a r : ℕ} (h : a ≤ r)
    (f : ℕ → M) : ∑ t ∈ Finset.Icc a r, f t = f a + ∑ t ∈ Finset.Icc (a + 1) r, f t := by
  rw [show Finset.Icc a r = insert a (Finset.Icc (a + 1) r) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

/-! ### Section 1: Second raw moment recurrence (`n ≥ 2`) -/

/-- Second raw moment `𝔼[X_{n, r}^2] = (x d/dx)^2 F_{r, n}(x) |_{x = 1}` of the duration. -/
noncomputable def dymLuksSecondMoment (n r : ℕ) : ℝ := eulerDeriv 2 (dymLuksPGF n r) 1

/-- Explicit definition of `dymLuksSecondMoment`. -/
theorem dymLuksSecondMoment_def :
    dymLuksSecondMoment = fun n r ↦ eulerDeriv 2 (dymLuksPGF n r) 1 := by rfl

/-- Explicit evaluation formula for `dymLuksSecondMoment`. -/
theorem dymLuksSecondMoment_apply (n r : ℕ) :
    dymLuksSecondMoment n r = eulerDeriv 2 (dymLuksPGF n r) 1 := by rfl

/-- At `r = 0` balls, the second raw moment vanishes. -/
@[simp] theorem dymLuksSecondMoment_zero (n : ℕ) : dymLuksSecondMoment n 0 = 0 := by
  have h1 : eulerDeriv 1 (dymLuksPGF n 0) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x; have h0 : dymLuksPGF n 0 = fun _ : ℝ ↦ (1 : ℝ) := funext (dymLuksPGF_zero n)
    rw [eulerDeriv_one_apply, h0, deriv_const, mul_zero]
  rw [dymLuksSecondMoment_apply, eulerDeriv_succ_apply, h1, deriv_const, mul_zero]

/-- Nonnegativity of the second raw moment `dymLuksSecondMoment n r` for `n ≥ 2`. -/
theorem dymLuksSecondMoment_nonneg {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    0 ≤ dymLuksSecondMoment n r := by
  rw [dymLuksSecondMoment_apply, eulerDeriv_dymLuksPGF_one_eq_tsum hn r 2]
  exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (durationRoundProbReal_nonneg n r k)

/-- Variance identity `Var_n(r) = 𝔼[X_{n, r}^2] - M_n(r)^2` for `n ≥ 2`. -/
theorem dymLuksVariance_eq_secondMoment_sub_sq {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksVariance n hn r = dymLuksSecondMoment n r - (dymLuksMean n r) ^ 2 := by
  rw [dymLuksVariance_apply, variance_dymLuksDurationMeasure_eq_eulerDeriv hn r,
    dymLuksSecondMoment_apply]

/-- Cleared-denominator recurrence for `dymLuksSecondMoment n r` when `n ≥ 2` and `r ≥ 1`. -/
theorem dymLuksSecondMoment_mul_one_sub {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    (1 - dymLuksProbReal n r 0) * dymLuksSecondMoment n r =
      2 * dymLuksMean n r - 1 +
        ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksSecondMoment n (r - t) := by
  have hS : ∀ m : ℕ, HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * durationRoundProbReal n m k)
      (dymLuksSecondMoment n m) := fun m ↦ by
    rw [dymLuksSecondMoment_apply, eulerDeriv_dymLuksPGF_one_eq_tsum hn m 2]
    exact (summable_pow_mul_durationRoundProbReal hn m 2).hasSum
  have hM : ∀ m : ℕ, HasSum (fun k : ℕ ↦ (k : ℝ) * durationRoundProbReal n m k)
      (dymLuksMean n m) := fun m ↦ by
    rw [dymLuksMean_eq_eulerDeriv_one hn m, eulerDeriv_dymLuksPGF_one_eq_tsum hn m 1]
    simpa only [pow_one] using (summable_pow_mul_durationRoundProbReal hn m 1).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr (hS r)
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, sub_zero] at hshift
  have hterm : ∀ t ∈ Finset.range (r + 1),
      HasSum (fun k : ℕ ↦ dymLuksProbReal n r t *
          (((k + 1 : ℕ) : ℝ) ^ 2 * durationRoundProbReal n (r - t) k))
        (dymLuksProbReal n r t *
          (dymLuksSecondMoment n (r - t) + 2 * dymLuksMean n (r - t) + 1)) := fun t _ ↦
    ((((hS (r - t)).add ((hM (r - t)).mul_left 2)).add
      (hasSum_durationRoundProbReal hn (r - t))).congr_fun fun k ↦ by
        push_cast; ring).mul_left (dymLuksProbReal n r t)
  have hsum_range := hasSum_sum hterm
  have hfun_eq : (fun k : ℕ ↦ ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t *
      (((k + 1 : ℕ) : ℝ) ^ 2 * durationRoundProbReal n (r - t) k)) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * durationRoundProbReal n r (k + 1) := by
    ext k; rw [durationRoundProbReal_pos_succ hr k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hfun_eq] at hsum_range
  have heq := hshift.unique hsum_range
  have htot := sum_dymLuksProbReal (by omega : 1 ≤ n) r
  have hm_rec := dymLuksMean_mul_one_sub n hr
    (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn hr)).ne'
  have hm_range : ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t * dymLuksMean n (r - t) =
      dymLuksMean n r - 1 := by rw [sum_range_succ_eq_zero_add_Icc, Nat.sub_zero]; linarith
  have hs_range : ∑ t ∈ Finset.range (r + 1),
      dymLuksProbReal n r t * dymLuksSecondMoment n (r - t) =
      dymLuksProbReal n r 0 * dymLuksSecondMoment n r +
        ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksSecondMoment n (r - t) := by
    rw [sum_range_succ_eq_zero_add_Icc, Nat.sub_zero]
  have hsplit : ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t *
      (dymLuksSecondMoment n (r - t) + 2 * dymLuksMean n (r - t) + 1) =
      (∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t * dymLuksSecondMoment n (r - t)) +
        2 * (∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t * dymLuksMean n (r - t)) +
        ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplit, hs_range, hm_range, htot] at heq; linarith

/-- One-step difference identity for `dymLuksSecondMoment n r` when `n ≥ 2` and `r ≥ 1`. -/
theorem dymLuksSecondMoment_sub_pred_mul_one_sub {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    (1 - dymLuksProbReal n r 0) *
        (dymLuksSecondMoment n r - dymLuksSecondMoment n (r - 1)) =
      2 * dymLuksMean n r - 1 - ∑ t ∈ Finset.Icc 2 r,
        dymLuksProbReal n r t *
          (dymLuksSecondMoment n (r - 1) - dymLuksSecondMoment n (r - t)) := by
  have htot := sum_dymLuksProbReal (by omega : 1 ≤ n) r
  rw [sum_range_succ_eq_zero_add_Icc] at htot
  have hdiff : ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksSecondMoment n (r - t) -
      (∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t) * dymLuksSecondMoment n (r - 1) =
    -∑ t ∈ Finset.Icc 2 r, dymLuksProbReal n r t *
      (dymLuksSecondMoment n (r - 1) - dymLuksSecondMoment n (r - t)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      sum_Icc_split_left hr, sub_self, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mul_sub, dymLuksSecondMoment_mul_one_sub hn hr,
    show 1 - dymLuksProbReal n r 0 = ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t by linarith]
  linarith

/-! ### Section 2: Convergence of `dymLuksError n` and the `O(1)` asymptotic theorem -/

private lemma inv_one_sub_sub_inv_approxRate_nonneg {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    0 ≤ 1 / (1 - dymLuksProbReal n (j + 1) 0) - 1 / dymLuksApproxRate n (j + 1) :=
  sub_nonneg.mpr (one_div_le_one_div_of_le
    (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn (by omega)))
    (one_sub_dymLuksProbReal_zero_le (by omega) (j + 1)))

private lemma inv_approxRate_eq {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    1 / dymLuksApproxRate n j = (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) := by
  rw [dymLuksApproxRate_eq_of_one_le (by omega) j, one_div, mul_inv, ← inv_pow, inv_div]

private lemma dymLuksMeanApprox_le_mul_pow {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMeanApprox n r ≤ (n : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) ^ r := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hρ_gt : 1 < ρ := by dsimp [ρ]; rw [one_lt_div (by linarith)]; linarith
  have hbound : ∀ m : ℕ, dymLuksMeanApprox n m ≤ ((n : ℝ) - 1) * (ρ ^ m - 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [dymLuksMeanApprox_succ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hterm : ((m + 1 : ℕ) : ℝ)⁻¹ * ρ ^ m ≤ ρ ^ m := mul_le_of_le_one_left
        (pow_nonneg (by positivity) m)
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1)))
      have hid : ((n : ℝ) - 1) * (ρ ^ m - 1) + ρ ^ m = ((n : ℝ) - 1) * (ρ ^ (m + 1) - 1) := by
        dsimp [ρ]; rw [pow_succ]; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]; ring
      linarith
  calc dymLuksMeanApprox n r ≤ ((n : ℝ) - 1) * (ρ ^ r - 1) := hbound r
    _ ≤ (n : ℝ) * ρ ^ r := by nlinarith [show 1 ≤ ρ ^ r from one_le_pow₀ hρ_gt.le]

private lemma exists_dymLuksMean_le_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ r : ℕ, dymLuksMean n r ≤ C₁ * ((n : ℝ) / ((n : ℝ) - 1)) ^ r := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hρ_gt : 1 < ρ := by dsimp [ρ]; rw [one_lt_div (by linarith)]; linarith
  let S₀ : ℝ := ∑' j : ℕ,
    (1 / (1 - dymLuksProbReal n (j + 1) 0) - 1 / dymLuksApproxRate n (j + 1))
  refine ⟨S₀ + (n : ℝ), add_nonneg (tsum_nonneg (inv_one_sub_sub_inv_approxRate_nonneg hn))
    (Nat.cast_nonneg n), fun r ↦ ?_⟩
  have hdiff_eq : ∑ k ∈ Finset.Icc 1 r,
      (1 / (1 - dymLuksProbReal n k 0) - 1 / dymLuksApproxRate n k) =
      ∑ j ∈ Finset.range r,
        (1 / (1 - dymLuksProbReal n (j + 1) 0) - 1 / dymLuksApproxRate n (j + 1)) := by
    induction r with | zero => simp | succ r ih => rw [sum_Icc_one_succ, Finset.sum_range_succ, ih]
  have hdiff_le : ∑ k ∈ Finset.Icc 1 r,
      (1 / (1 - dymLuksProbReal n k 0) - 1 / dymLuksApproxRate n k) ≤ S₀ := by
    rw [hdiff_eq]
    exact (summable_inv_one_sub_sub_inv_approxRate hn).sum_le_tsum (Finset.range r)
      fun j _ ↦ inv_one_sub_sub_inv_approxRate_nonneg hn j
  have hsum_eq : ∑ k ∈ Finset.Icc 1 r, 1 / (1 - dymLuksProbReal n k 0) =
      (∑ k ∈ Finset.Icc 1 r, (1 / (1 - dymLuksProbReal n k 0) - 1 / dymLuksApproxRate n k)) +
        dymLuksMeanApprox n r := by
    rw [dymLuksMeanApprox_eq_of_two_le hn r, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by have h := inv_approxRate_eq hn k; linarith
  have hle1 := (dymLuksMean_le_sum_inv_one_sub hn r).trans_eq hsum_eq
  calc dymLuksMean n r ≤ S₀ + dymLuksMeanApprox n r := by linarith
    _ ≤ S₀ * ρ ^ r + (n : ℝ) * ρ ^ r := add_le_add (le_mul_of_one_le_right
          (tsum_nonneg (inv_one_sub_sub_inv_approxRate_nonneg hn)) (one_le_pow₀ hρ_gt.le))
          (dymLuksMeanApprox_le_mul_pow hn r)
    _ = (S₀ + (n : ℝ)) * ρ ^ r := by ring

private lemma abs_sum_tail_sub_le {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hf_nn : ∀ m : ℕ, 0 ≤ f m) (hf_le : ∀ m : ℕ, f m ≤ C * B ^ m)
    (r : ℕ) :
    |∑ t ∈ Finset.Icc 2 (r + 1), dymLuksProbReal n (r + 1) t * (f r - f (r + 1 - t))| ≤
      2 * C * dymLuksSecondFactorial n (r + 1) * B ^ (r + 1) := by
  calc |∑ t ∈ Finset.Icc 2 (r + 1), dymLuksProbReal n (r + 1) t * (f r - f (r + 1 - t))|
      ≤ ∑ t ∈ Finset.Icc 2 (r + 1), dymLuksProbReal n (r + 1) t * (2 * C * B ^ (r + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (dymLuksProbReal_nonneg n (r + 1) t)]
        refine mul_le_mul_of_nonneg_left ?_ (dymLuksProbReal_nonneg n (r + 1) t)
        have h1 := (hf_le r).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB (by omega : r ≤ r + 1)) hC)
        have h2 := (hf_le (r + 1 - t)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB (Nat.sub_le (r + 1) t)) hC)
        rw [← abs_of_nonneg (hf_nn r)] at h1
        rw [← abs_of_nonneg (hf_nn (r + 1 - t))] at h2
        exact (abs_sub _ _).trans (by linarith)
    _ = (∑ t ∈ Finset.Icc 2 (r + 1), dymLuksProbReal n (r + 1) t) * (2 * C * B ^ (r + 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * C * dymLuksSecondFactorial n (r + 1) * B ^ (r + 1) := by
        have hle := mul_le_mul_of_nonneg_right (sum_Icc_two_dymLuksProbReal_le hn (r + 1))
          (mul_nonneg (mul_nonneg two_pos.le hC) (pow_nonneg (by linarith) (r + 1)))
        linarith

private lemma dymLuksError_sub_succ_eq {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksError n (r + 1) - dymLuksError n r =
      (1 / (1 - dymLuksProbReal n (r + 1) 0) - 1 / dymLuksApproxRate n (r + 1)) -
        (1 / (1 - dymLuksProbReal n (r + 1) 0)) * ∑ t ∈ Finset.Icc 2 (r + 1),
          dymLuksProbReal n (r + 1) t * (dymLuksMean n r - dymLuksMean n (r + 1 - t)) := by
  have hden : 1 - dymLuksProbReal n (r + 1) 0 ≠ 0 :=
    (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn (by omega))).ne'
  have hmean := dymLuksMean_sub_pred_mul_one_sub hn (by omega : 1 ≤ r + 1)
  rw [Nat.add_sub_cancel] at hmean
  have hmean_div : dymLuksMean n (r + 1) - dymLuksMean n r =
      1 / (1 - dymLuksProbReal n (r + 1) 0) -
        (1 / (1 - dymLuksProbReal n (r + 1) 0)) * ∑ t ∈ Finset.Icc 2 (r + 1),
          dymLuksProbReal n (r + 1) t * (dymLuksMean n r - dymLuksMean n (r + 1 - t)) := by
    rw [eq_sub_iff_add_eq]; apply mul_left_cancel₀ hden; field_simp [hden]; linarith
  have happrox : dymLuksMeanApprox n (r + 1) - dymLuksMeanApprox n r =
      1 / dymLuksApproxRate n (r + 1) := by
    rw [dymLuksMeanApprox_succ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      inv_approxRate_eq hn (r + 1), Nat.add_sub_cancel]; ring
  simp only [dymLuksError_apply]; linarith

/-- Summability of the consecutive differences `E_n(r + 1) - E_n(r)` for `n ≥ 2`. -/
theorem summable_dymLuksError_sub_succ {n : ℕ} (hn : 2 ≤ n) :
    Summable fun r : ℕ ↦ dymLuksError n (r + 1) - dymLuksError n r := by
  obtain ⟨C₁, hC₁, hM⟩ := exists_dymLuksMean_le_mul_pow hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_ge : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  let tail : ℕ → ℝ := fun r ↦ (1 / (1 - dymLuksProbReal n (r + 1) 0)) *
    ∑ t ∈ Finset.Icc 2 (r + 1), dymLuksProbReal n (r + 1) t *
      (dymLuksMean n r - dymLuksMean n (r + 1 - t))
  have htail_summ : Summable tail := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_dymLuksSecondFactorial_mul_pow_div hn).mul_left (4 * C₁)) ?_
    filter_upwards [((tendsto_one_sub_dymLuksProbReal_div_approxRate hn).comp
      (Filter.tendsto_add_atTop_nat 1)).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with r hr
    have ha := dymLuksApproxRate_pos hn (by omega : 1 ≤ r + 1)
    have hq := sub_pos.mpr (dymLuksProbReal_zero_lt_one hn (by omega : 1 ≤ r + 1))
    dsimp only [Function.comp_apply] at hr; rw [lt_div_iff₀ ha] at hr
    have hinv_le : 1 / (1 - dymLuksProbReal n (r + 1) 0) ≤ 2 / dymLuksApproxRate n (r + 1) := by
      rw [div_le_div_iff₀ hq ha]; linarith
    rw [Real.norm_eq_abs]; dsimp only [tail]
    rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hq.le)]
    calc (1 / (1 - dymLuksProbReal n (r + 1) 0)) *
            |∑ t ∈ Finset.Icc 2 (r + 1), dymLuksProbReal n (r + 1) t *
              (dymLuksMean n r - dymLuksMean n (r + 1 - t))|
        ≤ (2 / dymLuksApproxRate n (r + 1)) * (2 * C₁ * dymLuksSecondFactorial n (r + 1) *
            ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1)) := mul_le_mul hinv_le
          (abs_sum_tail_sub_le (by omega) hC₁ hρ_ge (dymLuksMean_nonneg hn) hM r)
          (abs_nonneg _) (by positivity)
      _ = 4 * C₁ * ((dymLuksSecondFactorial n (r + 1) / dymLuksApproxRate n (r + 1)) *
            ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1)) := by ring
  exact ((summable_inv_one_sub_sub_inv_approxRate hn).sub htail_summ).congr fun r ↦
    (dymLuksError_sub_succ_eq hn r).symm

/-- Existence of the limiting Dym–Luks expectation error `lim_{r → ∞} E_n(r)` for `n ≥ 2`. -/
theorem exists_tendsto_dymLuksError {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : ℝ, Tendsto (dymLuksError n) atTop (𝓝 L) :=
  ⟨∑' k : ℕ, (dymLuksError n (k + 1) - dymLuksError n k),
    (summable_dymLuksError_sub_succ hn).hasSum.tendsto_sum_nat.congr fun r ↦ by
      rw [Finset.sum_range_sub (dymLuksError n) r, dymLuksError_zero, sub_zero]⟩

/-- Boundedness `E_n(r) = O(1)` as `r → ∞` for every fixed `n ≥ 2`. -/
theorem dymLuksError_isBigO_one {n : ℕ} (hn : 2 ≤ n) :
    dymLuksError n =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨_, hL⟩ := exists_tendsto_dymLuksError hn
  exact hL.isBigO_one (F := ℝ)

/-- Dym–Luks `O(1)` asymptotic expectation theorem:
`M_n(r) = ∑_{j = 1}^r j⁻¹ (n / (n - 1))^{j - 1} + O(1)` as `r → ∞` for `n ≥ 2`. -/
theorem dymLuksMean_eq_approx_add_isBigO {n : ℕ} (hn : 2 ≤ n) :
    ∃ err : ℕ → ℝ, err =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ r : ℕ, dymLuksMean n r = dymLuksMeanApprox n r + err r :=
  ⟨dymLuksError n, dymLuksError_isBigO_one hn, fun r ↦ by rw [dymLuksError_apply]; ring⟩

/-- Divergence `M_n^{approx}(r) → +∞` as `r → ∞` for every fixed `n ≥ 2`. -/
theorem tendsto_dymLuksMeanApprox_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (dymLuksMeanApprox n) atTop atTop := by
  have ha_gt : Tendsto (fun k : ℕ ↦ dymLuksApproxRate n (k + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_dymLuksApproxRate_atTop hn).comp (Filter.tendsto_add_atTop_nat 1),
        Eventually.of_forall fun k ↦ dymLuksApproxRate_pos hn (by omega)⟩
  have hsucc : Tendsto (fun k : ℕ ↦ dymLuksMeanApprox n (k + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_inv_nhdsGT_zero.comp ha_gt)
    dsimp only [Function.comp_apply]
    rw [dymLuksMeanApprox_succ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      ← one_div, inv_approxRate_eq hn (k + 1), Nat.add_sub_cancel]
    linarith [dymLuksMeanApprox_nonneg n k]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Asymptotic expectation ratio `M_n(r) / M_n^{approx}(r) → 1` as `r → ∞` for `n ≥ 2`. -/
theorem tendsto_dymLuksMean_div_approx {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r ↦ dymLuksMean n r / dymLuksMeanApprox n r) atTop (𝓝 1) := by
  obtain ⟨_, hL⟩ := exists_tendsto_dymLuksError hn
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
    (hL.div_atTop (tendsto_dymLuksMeanApprox_atTop hn))
  rw [add_zero] at h1
  refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  rw [dymLuksError_apply, one_add_div (dymLuksMeanApprox_pos hn hr).ne']; ring

/-! ### Section 3: Variance-ratio asymptotic theorem (`n ≥ 2`) -/

/-- Coarse upper bound `𝔼[X_{n, k}^2] ≤ ∑_{j = 1}^k 2 M_n(j) / (1 - P_{j, j}(n))` (`n ≥ 2`). -/
theorem dymLuksSecondMoment_le_sum_mul_inv_one_sub {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    dymLuksSecondMoment n k ≤
      ∑ j ∈ Finset.Icc 1 k, 2 * dymLuksMean n j / (1 - dymLuksProbReal n j 0) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · let T : ℕ → ℝ := fun m ↦
      ∑ j ∈ Finset.Icc 1 m, 2 * dymLuksMean n j / (1 - dymLuksProbReal n j 0)
    have hT_nn : ∀ j ∈ Finset.Icc 1 k,
        0 ≤ 2 * dymLuksMean n j / (1 - dymLuksProbReal n j 0) := fun j hj ↦
      div_nonneg (mul_nonneg two_pos.le (dymLuksMean_nonneg hn j))
        (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn (Finset.mem_Icc.mp hj).1)).le
    have hden : 0 < 1 - dymLuksProbReal n k 0 := sub_pos.mpr (dymLuksProbReal_zero_lt_one hn hk)
    have hrec := dymLuksSecondMoment_mul_one_sub hn hk
    have htot := sum_dymLuksProbReal (by omega : 1 ≤ n) k
    rw [sum_range_succ_eq_zero_add_Icc] at htot
    have hsum_le : ∑ t ∈ Finset.Icc 1 k,
        dymLuksProbReal n k t * dymLuksSecondMoment n (k - t) ≤
        (1 - dymLuksProbReal n k 0) * T (k - 1) := by
      rw [show 1 - dymLuksProbReal n k 0 = ∑ t ∈ Finset.Icc 1 k, dymLuksProbReal n k t by
        linarith, Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      exact mul_le_mul_of_nonneg_left ((ih (k - t) (by omega)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun j hj _ ↦ hT_nn j (Finset.Icc_subset_Icc_right (by omega) hj)))
        (dymLuksProbReal_nonneg n k t)
    have hmul : (1 - dymLuksProbReal n k 0) * dymLuksSecondMoment n k ≤
        (1 - dymLuksProbReal n k 0) *
          (2 * dymLuksMean n k / (1 - dymLuksProbReal n k 0) + T (k - 1)) := by
      rw [mul_add, mul_div_cancel₀ _ hden.ne']; linarith
    refine (le_of_mul_le_mul_left hmul hden).trans_eq ?_
    dsimp [T]; rw [show k = (k - 1) + 1 by omega, sum_Icc_one_succ, Nat.sub_add_cancel hk, add_comm]

private lemma exists_dymLuksSecondMoment_le_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ r : ℕ, dymLuksSecondMoment n r ≤ C₃ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * r) := by
  obtain ⟨C₁, hC₁, hM⟩ := exists_dymLuksMean_le_mul_pow hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hρ_gt : 1 < ρ := by dsimp [ρ]; rw [one_lt_div (by linarith)]; linarith
  have hρ2_gt : 1 < ρ ^ 2 := one_lt_pow₀ hρ_gt (by decide)
  let M₀ : ℝ := ∑' j : ℕ,
    (1 / (1 - dymLuksProbReal n (j + 1) 0) - 1 / dymLuksApproxRate n (j + 1))
  have hM₀_nn : 0 ≤ M₀ := tsum_nonneg (inv_one_sub_sub_inv_approxRate_nonneg hn)
  let C₂ : ℝ := 2 * C₁ * (M₀ + 1)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  refine ⟨C₂ * (ρ ^ 2 / (ρ ^ 2 - 1)),
    mul_nonneg hC₂_nn (div_nonneg (sq_nonneg ρ) (sub_pos.mpr hρ2_gt).le), fun r ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.Icc 1 r,
      2 * dymLuksMean n j / (1 - dymLuksProbReal n j 0) ≤ C₂ * (ρ ^ 2) ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hdiff_le : 1 / (1 - dymLuksProbReal n j 0) - 1 / dymLuksApproxRate n j ≤ M₀ := by
      rw [show j = (j - 1) + 1 by omega]
      exact (summable_inv_one_sub_sub_inv_approxRate hn).le_tsum (j - 1) fun m _ ↦
        inv_one_sub_sub_inv_approxRate_nonneg hn m
    have hinv_a : 1 / dymLuksApproxRate n j ≤ ρ ^ j := by
      rw [inv_approxRate_eq hn j]
      calc (j : ℝ)⁻¹ * ρ ^ (j - 1) ≤ 1 * ρ ^ (j - 1) := mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ (by exact_mod_cast hj1)) (pow_nonneg (by positivity) _)
        _ ≤ ρ ^ j := by rw [one_mul]; exact pow_le_pow_right₀ hρ_gt.le (Nat.sub_le j 1)
    have hinv_p : 1 / (1 - dymLuksProbReal n j 0) ≤ (M₀ + 1) * ρ ^ j := by
      have h1 : 1 / (1 - dymLuksProbReal n j 0) ≤ M₀ + ρ ^ j := by linarith
      exact h1.trans (by nlinarith [show 1 ≤ ρ ^ j from one_le_pow₀ hρ_gt.le])
    rw [div_eq_mul_one_div]
    calc 2 * dymLuksMean n j * (1 / (1 - dymLuksProbReal n j 0))
        ≤ 2 * (C₁ * ρ ^ j) * ((M₀ + 1) * ρ ^ j) := mul_le_mul
          (mul_le_mul_of_nonneg_left (hM j) two_pos.le) hinv_p
          (div_nonneg zero_le_one (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn hj1)).le)
          (by positivity)
      _ = C₂ * (ρ ^ 2) ^ j := by dsimp [C₂]; rw [← pow_mul, mul_comm 2 j, pow_mul]; ring
  have hgeom : ∑ j ∈ Finset.Icc 1 r, (ρ ^ 2) ^ j ≤ (ρ ^ 2 / (ρ ^ 2 - 1)) * ρ ^ (2 * r) := by
    have heq : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (ρ ^ 2) ^ j =
        (ρ ^ 2 / (ρ ^ 2 - 1)) * (ρ ^ (2 * m) - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_Icc_one_succ, ih, pow_succ (ρ ^ 2) m, ← pow_mul,
          show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
        field_simp [(sub_pos.mpr hρ2_gt).ne']; ring
    rw [heq r]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sq_nonneg ρ) (sub_pos.mpr hρ2_gt).le)
  calc dymLuksSecondMoment n r
      ≤ ∑ j ∈ Finset.Icc 1 r, 2 * dymLuksMean n j / (1 - dymLuksProbReal n j 0) :=
        dymLuksSecondMoment_le_sum_mul_inv_one_sub hn r
    _ ≤ ∑ j ∈ Finset.Icc 1 r, C₂ * (ρ ^ 2) ^ j := Finset.sum_le_sum hterm
    _ = C₂ * ∑ j ∈ Finset.Icc 1 r, (ρ ^ 2) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ C₂ * ((ρ ^ 2 / (ρ ^ 2 - 1)) * ρ ^ (2 * r)) := mul_le_mul_of_nonneg_left hgeom hC₂_nn
    _ = C₂ * (ρ ^ 2 / (ρ ^ 2 - 1)) * ρ ^ (2 * r) := by ring

private lemma dymLuksVariance_step_mul_one_sub {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    (1 - dymLuksProbReal n (r + 1) 0) *
        (dymLuksVariance n hn (r + 1) - dymLuksVariance n hn r) =
      (dymLuksMean n (r + 1) - dymLuksMean n r) - 1 +
        (∑ t ∈ Finset.Icc 2 (r + 1),
            dymLuksProbReal n (r + 1) t * (dymLuksMean n r - dymLuksMean n (r + 1 - t))) *
          (dymLuksMean n (r + 1) + dymLuksMean n r) -
        ∑ t ∈ Finset.Icc 2 (r + 1),
          dymLuksProbReal n (r + 1) t *
            (dymLuksSecondMoment n r - dymLuksSecondMoment n (r + 1 - t)) := by
  have hm := dymLuksMean_sub_pred_mul_one_sub hn (by omega : 1 ≤ r + 1)
  have hs := dymLuksSecondMoment_sub_pred_mul_one_sub hn (by omega : 1 ≤ r + 1)
  rw [Nat.add_sub_cancel] at hm hs
  rw [dymLuksVariance_eq_secondMoment_sub_sq hn (r + 1),
    dymLuksVariance_eq_secondMoment_sub_sq hn r]
  linear_combination hs - (dymLuksMean n (r + 1) + dymLuksMean n r) * hm

private lemma approxRate_mul_secondFactorial_mul_pow_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    dymLuksApproxRate n (k + 2) * dymLuksSecondFactorial n (k + 2) *
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (k + 2)) =
      ((n : ℝ) ^ 2 / (2 * ((n : ℝ) - 1) ^ 2)) *
        (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ k) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [← Nat.choose_two_right] at h2
  have hcast := congrArg (Nat.cast (R := ℝ)) h2
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have hk2 : k + 2 - 2 = k := by omega
  rw [dymLuksApproxRate_eq_of_one_le (by omega) (k + 2), dymLuksSecondFactorial_apply, hch,
    Nat.cast_sub (by omega : 2 ≤ n), hk1, hk2]
  have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast2, hcast1, div_pow, div_pow, div_pow]
  have hpow_n : (n : ℝ) ^ (k + 2) = (n : ℝ) ^ (k + 1) * (n : ℝ) := pow_succ _ _
  have hpow_m : ((n : ℝ) - 1) ^ (2 * (k + 2)) =
      ((n : ℝ) - 1) ^ (k + 1) * ((n : ℝ) - 1) ^ k * ((n : ℝ) - 1) ^ 3 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_n2 : (n : ℝ) ^ (2 * (k + 2)) =
      (n : ℝ) ^ (k + 1) * (n : ℝ) ^ (k + 1) * (n : ℝ) ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hpow_n, hpow_m, hpow_n2]
  have hNk : (n : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hn0
  have hMk1 : ((n : ℝ) - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ hn1
  have hMk : ((n : ℝ) - 1) ^ k ≠ 0 := pow_ne_zero _ hn1
  field_simp [hn0, hn1, hNk, hMk1, hMk]; ring

private lemma tendsto_cubic_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) * q ^ k) atTop (𝓝 0) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hpow : ∀ m : ℕ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * q ^ k) atTop (𝓝 0) := fun m ↦
    (summable_pow_mul_geometric_of_norm_lt_one m hnorm).tendsto_atTop_zero
  have h0 : Tendsto (fun k : ℕ ↦ (q ^ k : ℝ)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h1 := ((hpow 3).add ((hpow 2).const_mul 5)).add (((hpow 1).const_mul 8).add (h0.const_mul 4))
  simp only [mul_zero, add_zero] at h1
  refine h1.congr fun k ↦ ?_
  ring

private lemma tendsto_approxRate_mul_secondFactorial_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r : ℕ ↦ dymLuksApproxRate n (r + 1) * dymLuksSecondFactorial n (r + 1) *
        ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (r + 1))) atTop (𝓝 0) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hq1 : ((n : ℝ) - 2) / ((n : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hpoly := (tendsto_cubic_mul_pow hq0 hq1).const_mul ((n : ℝ) ^ 2 / (2 * ((n : ℝ) - 1) ^ 2))
  rw [mul_zero] at hpoly
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp
    (hpoly.congr fun k ↦ (approxRate_mul_secondFactorial_mul_pow_eq hn k).symm)

/-- Convergence of the normalized variance increments
`(Var_n(r + 1) - Var_n(r)) / (1 / a(r + 1)^2) → 1` as `r → ∞` for `n ≥ 2`. -/
theorem tendsto_dymLuksVariance_step_div {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r : ℕ ↦ (dymLuksVariance n hn (r + 1) - dymLuksVariance n hn r) /
        (1 / (dymLuksApproxRate n (r + 1)) ^ 2)) atTop (𝓝 1) := by
  obtain ⟨C₁, hC₁, hM⟩ := exists_dymLuksMean_le_mul_pow hn
  obtain ⟨C₃, hC₃, hS⟩ := exists_dymLuksSecondMoment_le_mul_pow hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_ge : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  let a : ℕ → ℝ := fun r ↦ dymLuksApproxRate n (r + 1)
  let p : ℕ → ℝ := fun r ↦ 1 - dymLuksProbReal n (r + 1) 0
  let ε₁ : ℕ → ℝ := fun r ↦ ∑ t ∈ Finset.Icc 2 (r + 1),
    dymLuksProbReal n (r + 1) t * (dymLuksMean n r - dymLuksMean n (r + 1 - t))
  let ε₂ : ℕ → ℝ := fun r ↦ ∑ t ∈ Finset.Icc 2 (r + 1),
    dymLuksProbReal n (r + 1) t * (dymLuksSecondMoment n r - dymLuksSecondMoment n (r + 1 - t))
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    (tendsto_dymLuksApproxRate_atTop hn).comp (Filter.tendsto_add_atTop_nat 1)
  have hq_lim : Tendsto (fun r ↦ a r / p r) atTop (𝓝 1) := by
    have hp := ((tendsto_one_sub_dymLuksProbReal_div_approxRate hn).comp
      (Filter.tendsto_add_atTop_nat 1)).inv₀ one_ne_zero
    rw [inv_one] at hp
    exact hp.congr fun r ↦ by dsimp only [Function.comp_apply, a, p]; rw [inv_div]
  have hB₂_lim : Tendsto (fun r ↦ dymLuksSecondFactorial n (r + 1) *
      ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1)) atTop (𝓝 0) := by
    have hmul := ha_lim.mul (summable_dymLuksSecondFactorial_mul_pow_div hn).tendsto_atTop_zero
    rw [mul_zero] at hmul
    exact hmul.congr fun r ↦ by
      dsimp only [a]; rw [← mul_assoc, mul_div_cancel₀ _ (dymLuksApproxRate_pos hn (by omega)).ne']
  have hε₁_lim : Tendsto ε₁ atTop (𝓝 0) :=
    squeeze_zero_norm (fun r ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc] using
        abs_sum_tail_sub_le (by omega) hC₁ hρ_ge (dymLuksMean_nonneg hn) hM r)
      (by simpa only [mul_zero, mul_assoc] using hB₂_lim.const_mul (2 * C₁))
  have haB₂_lim := tendsto_approxRate_mul_secondFactorial_mul_pow hn
  have hterm1_lim : Tendsto
      (fun r ↦ a r * ε₁ r * (dymLuksMean n (r + 1) + dymLuksMean n r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r ↦ ?_)
      (by simpa only [mul_zero] using haB₂_lim.const_mul (4 * C₁ ^ 2))
    have ha_pos := dymLuksApproxRate_pos hn (by omega : 1 ≤ r + 1)
    have hmean_sum : |dymLuksMean n (r + 1) + dymLuksMean n r| ≤
        2 * C₁ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1) := by
      rw [abs_of_nonneg (add_nonneg (dymLuksMean_nonneg hn (r + 1)) (dymLuksMean_nonneg hn r))]
      have hm1 := hM (r + 1)
      have hm2 := (hM r).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hρ_ge (by omega : r ≤ r + 1)) hC₁)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha_pos]
    calc a r * |ε₁ r| * |dymLuksMean n (r + 1) + dymLuksMean n r|
        ≤ a r * (2 * C₁ * dymLuksSecondFactorial n (r + 1) *
            ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1)) *
            (2 * C₁ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (r + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_sum_tail_sub_le (by omega) hC₁ hρ_ge
            (dymLuksMean_nonneg hn) hM r) ha_pos.le) hmean_sum (abs_nonneg _)
            (mul_nonneg ha_pos.le (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₁)
              (dymLuksSecondFactorial_nonneg n (r + 1))) (pow_nonneg (by linarith) (r + 1))))
      _ = 4 * C₁ ^ 2 * (a r * dymLuksSecondFactorial n (r + 1) *
            ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (r + 1))) := by rw [two_mul, pow_add]; ring
  have hterm2_lim : Tendsto (fun r ↦ a r * ε₂ r) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r ↦ ?_)
      (by simpa only [mul_zero] using haB₂_lim.const_mul (2 * C₃))
    have ha_pos := dymLuksApproxRate_pos hn (by omega : 1 ≤ r + 1)
    have hε₂ := abs_sum_tail_sub_le (by omega : 1 ≤ n)
      (B := ((n : ℝ) / ((n : ℝ) - 1)) ^ 2) hC₃ (one_le_pow₀ hρ_ge)
      (dymLuksSecondMoment_nonneg hn)
      (fun m ↦ (hS m).trans_eq (by rw [mul_comm 2 m, pow_mul, ← pow_mul, mul_comm m 2, pow_mul])) r
    rw [← pow_mul] at hε₂
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos]
    calc a r * |ε₂ r| ≤ a r * (2 * C₃ * dymLuksSecondFactorial n (r + 1) *
            ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (r + 1))) := mul_le_mul_of_nonneg_left hε₂ ha_pos.le
      _ = 2 * C₃ * (a r * dymLuksSecondFactorial n (r + 1) *
            ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * (r + 1))) := by ring
  have hcomb : Tendsto (fun r ↦ (a r / p r) ^ 2 * (1 - ε₁ r) - a r * (a r / p r) +
      (a r / p r) * (a r * ε₁ r * (dymLuksMean n (r + 1) + dymLuksMean n r)) -
      (a r / p r) * (a r * ε₂ r)) atTop (𝓝 1) := by
    simpa only [one_pow, sub_zero, one_mul, zero_mul, add_zero] using
      (((((hq_lim.pow 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hε₁_lim)).sub
        (ha_lim.mul hq_lim)).add (hq_lim.mul hterm1_lim)).sub (hq_lim.mul hterm2_lim))
  refine hcomb.congr fun r ↦ ?_
  have hp_ne : p r ≠ 0 := (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn (by omega : 1 ≤ r + 1))).ne'
  have hm := dymLuksMean_sub_pred_mul_one_sub hn (by omega : 1 ≤ r + 1)
  rw [Nat.add_sub_cancel] at hm
  have hv := dymLuksVariance_step_mul_one_sub hn r
  change p r * (dymLuksVariance n hn (r + 1) - dymLuksVariance n hn r) =
    (dymLuksMean n (r + 1) - dymLuksMean n r) - 1 +
      ε₁ r * (dymLuksMean n (r + 1) + dymLuksMean n r) - ε₂ r at hv
  change p r * (dymLuksMean n (r + 1) - dymLuksMean n r) = 1 - ε₁ r at hm
  have hstep : p r ^ 2 * (dymLuksVariance n hn (r + 1) - dymLuksVariance n hn r) =
      1 - ε₁ r - p r + p r * ε₁ r * (dymLuksMean n (r + 1) + dymLuksMean n r) -
        p r * ε₂ r := by linear_combination p r * hv + hm
  rw [one_div, div_inv_eq_mul]; dsimp only [a]; field_simp [hp_ne]
  linear_combination -a r ^ 2 * hstep

/-- **Dym–Luks variance ratio asymptotic theorem**: for every fixed `n ≥ 2`,
`Var_n(r) / Var_n^{approx}(r) → 1` as `r → ∞`. -/
theorem tendsto_dymLuksVariance_div_approx {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r ↦ dymLuksVariance n hn r / dymLuksVarianceApprox n r) atTop (𝓝 1) := by
  let b : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 r, 1 / (dymLuksApproxRate n j) ^ 2
  have hb_succ : ∀ r : ℕ, b (r + 1) - b r = 1 / (dymLuksApproxRate n (r + 1)) ^ 2 := fun r ↦ by
    dsimp only [b]; rw [sum_Icc_one_succ]; ring
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun r ↦ by
    have hpos := div_pos one_pos (sq_pos_of_pos (dymLuksApproxRate_pos hn (by omega : 1 ≤ r + 1)))
    linarith [hb_succ r]
  have hb_top : Tendsto b atTop atTop := by
    have ha2 : Tendsto (fun r : ℕ ↦ (dymLuksApproxRate n (r + 1)) ^ 2) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((tendsto_dymLuksApproxRate_atTop hn).comp
            (Filter.tendsto_add_atTop_nat 1)).pow 2,
          Eventually.of_forall fun r ↦ sq_pos_of_pos (dymLuksApproxRate_pos hn (by omega))⟩
    have hinv : Tendsto (fun r : ℕ ↦ 1 / (dymLuksApproxRate n (r + 1)) ^ 2) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp ha2).congr fun r ↦ (one_div _).symm
    have hsucc : Tendsto (fun r : ℕ ↦ b (r + 1)) atTop atTop :=
      tendsto_atTop_mono (fun r ↦ by
        have hb_nn : 0 ≤ b r := Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith [hb_succ r]) hinv
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc
  have hv_lim : Tendsto (fun r ↦ (b r)⁻¹ * dymLuksVariance n hn r) atTop (𝓝 1) :=
    tendsto_stolz_cesaro_atTop hb_mono hb_top ((tendsto_dymLuksVariance_step_div hn).congr
      fun r ↦ by rw [hb_succ, smul_eq_mul, inv_mul_eq_div])
  have hm_lim : Tendsto (fun r ↦ (b r)⁻¹ * dymLuksMeanApprox n r) atTop (𝓝 0) := by
    refine tendsto_stolz_cesaro_atTop hb_mono hb_top ?_
    refine ((tendsto_dymLuksApproxRate_atTop hn).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun r ↦ ?_
    have ha_ne : dymLuksApproxRate n (r + 1) ≠ 0 := (dymLuksApproxRate_pos hn (by omega)).ne'
    have hdiff : dymLuksMeanApprox n (r + 1) - dymLuksMeanApprox n r =
        1 / dymLuksApproxRate n (r + 1) := by
      rw [dymLuksMeanApprox_succ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        inv_approxRate_eq hn (r + 1), Nat.add_sub_cancel]; ring
    dsimp only [Function.comp_apply]; rw [hb_succ, hdiff, smul_eq_mul]; field_simp [ha_ne]
  have hva_eq : ∀ r : ℕ, dymLuksVarianceApprox n r = b r - dymLuksMeanApprox n r := fun r ↦ by
    rw [dymLuksVarianceApprox_eq_of_two_le hn r, dymLuksMeanApprox_eq_of_two_le hn r]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hinv := inv_approxRate_eq hn j
    rw [← one_div_pow, hinv, mul_pow, ← pow_mul, show (j - 1) * 2 = 2 * j - 2 by omega]
  have hb_pos : ∀ {r : ℕ}, 1 ≤ r → 0 < b r := fun {r} hr ↦ by
    have hb1 : b 1 = 1 := by simp [b]
    exact (hb1 ▸ zero_lt_one).trans_le (hb_mono.monotone hr)
  have hva_lim : Tendsto (fun r ↦ (b r)⁻¹ * dymLuksVarianceApprox n r) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hm_lim
    rw [sub_zero] at hsub
    refine hsub.congr' ((Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    dsimp only; rw [hva_eq r, mul_sub, inv_mul_cancel₀ (hb_pos hr).ne']
  have hdiv := hv_lim.div hva_lim one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ((Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_)
  dsimp only [Pi.div_apply]; rw [mul_div_mul_left _ _ (inv_ne_zero (hb_pos hr).ne')]

end Papers.arxiv_2301_05633
