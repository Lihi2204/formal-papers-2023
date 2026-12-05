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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2301_05633.GeneratingFunction
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Moments of the Duration in the Dym–Luks Ball and Cell Game

This module formalizes the moment theory and closed-form expected durations of the Dym–Luks ball
and cell game from Shalosh B. Ekhad and Doron Zeilberger, *Experimenting with the Dym-Luks Ball
and Cell Game (almost) Sixty Years Later* (`arXiv:2301.05633v1`), Section "Moments".

All results are proved under standard Lean axioms.

## Main definitions and results

* `hasSum_durationRoundProbReal_mul_pow_of_lt`, `exists_gt_one_hasSum_durationRoundProbReal`,
  `exists_geometric_bound_durationRoundProbReal`, `hasSum_durationRoundProbReal`: super-unit
  radius of convergence, geometric tail decay, and almost-sure termination for `n ≥ 2`.
* `dymLuksDurationPMF`, `dymLuksDurationMeasure`, `dymLuksFirstVisitZero`, `dymLuksDuration`,
  `dymLuksChainLaw_map_dymLuksDuration`: canonical discrete `PMF ℕ` and `Measure ℕ` of the game
  duration, identified with the pushforward law of the Markov chain hitting time of `0`.
* `eulerDeriv`, `eulerDeriv_dymLuksPGF_one_eq_moment`: the iterated operator
  `(x d/dx)^m` applied to `dymLuksPGF n r` at `x = 1` recovers the `m`-th raw moment of the
  duration.
* `dymLuksMean`, `dymLuksMean_eq_deriv_dymLuksPGF_one`, `dymLuksMean_eq_moment`,
  `dymLuksCentralMoment`, `dymLuksVariance`, `dymLuksScaledCentralMoment`: expectation recurrence,
  equality with `F'_{r, n}(1)` and `𝔼[X_{n, r}]`, moments about the mean, variance, and scaled
  central moments.
* `dymLuksMean_one` .. `dymLuksMean_five` and `tendsto_dymLuksMean_atTop`: closed-form rational
  expectations `M_n(1), ..., M_n(5)` and the general limit `lim_{n → ∞} M_n(r) = 1` for every
  fixed `r ≥ 1`.

## Source correspondence

* `arXiv:2301.05633v1`, `main.tex` lines 103–104 and 179–212 (Euler operator `(x d/dx)^i` raw
  moments, expectation `M_n(r) = F'_{r, n}(1)`, central/scaled moments, `M_n(1), ..., M_n(5)`,
  and `lim_{n → ∞} M_n(r) = 1`).
-/

public section

namespace Papers.arxiv_2301_05633

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

private lemma sum_range_succ_eq_zero_add_Icc' {M : Type*} [AddCommMonoid M]
    (r : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.range (r + 1), f t = f 0 + ∑ t ∈ Finset.Icc 1 r, f t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_one_two' {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 2, f t = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_Icc_one_three' {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 3, f t = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]

private lemma sum_Icc_one_four' {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 4, f t = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma sum_Icc_one_five' {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 5, f t = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-! ### Section 1: Super-unit radius of convergence, duration `PMF`, and hitting time -/

/-- Summability of `durationRoundProbReal n r k * R ^ k` whenever `R ≥ 0` and
`P_{s, s}(n) * R < 1` for all `1 ≤ s ≤ r`. -/
theorem summable_durationRoundProbReal_mul_pow_of_lt (n r : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hstay : ∀ s ∈ Finset.Icc 1 r, dymLuksProbReal n s 0 * R < 1) :
    Summable (fun k ↦ durationRoundProbReal n r k * R ^ k) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp
    · have hterm_nonneg : ∀ m k, 0 ≤ durationRoundProbReal n m k * R ^ k := fun m k ↦
        mul_nonneg (durationRoundProbReal_nonneg n m k) (pow_nonneg hR k)
      have hsub_stay : ∀ t ∈ Finset.Icc 1 r,
          ∀ s ∈ Finset.Icc 1 (r - t), dymLuksProbReal n s 0 * R < 1 := by
        intro t _ s hs
        exact hstay s (Finset.Icc_subset_Icc_right (Nat.sub_le r t) hs)
      have hih_summ : ∀ t ∈ Finset.Icc 1 r,
          Summable (fun k ↦ durationRoundProbReal n (r - t) k * R ^ k) := fun t ht ↦
        ih (r - t) (by have := (Finset.mem_Icc.mp ht).1; omega) (hsub_stay t ht)
      have hr0_lt : dymLuksProbReal n r 0 * R < 1 :=
        hstay r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
      have hden_pos : 0 < 1 - dymLuksProbReal n r 0 * R := sub_pos.mpr hr0_lt
      let B : ℝ := R * ∑ t ∈ Finset.Icc 1 r,
        dymLuksProbReal n r t * ∑' k, durationRoundProbReal n (r - t) k * R ^ k
      refine summable_of_sum_range_le (hterm_nonneg r) (c := B / (1 - dymLuksProbReal n r 0 * R))
        fun N ↦ ?_
      have hshift :
          ∑ k ∈ Finset.range (N + 1), durationRoundProbReal n r k * R ^ k =
            dymLuksProbReal n r 0 * R *
                (∑ k ∈ Finset.range N, durationRoundProbReal n r k * R ^ k) +
              R * ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t *
                ∑ k ∈ Finset.range N, durationRoundProbReal n (r - t) k * R ^ k := by
        rw [Finset.sum_range_succ', durationRoundProbReal_pos_zero hr, zero_mul, add_zero]
        have hstep : ∀ k, durationRoundProbReal n r (k + 1) * R ^ (k + 1) =
            ∑ t ∈ Finset.range (r + 1),
              R * (dymLuksProbReal n r t * (durationRoundProbReal n (r - t) k * R ^ k)) := by
          intro k
          rw [durationRoundProbReal_pos_succ hr, pow_succ, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
        simp_rw [hstep]
        rw [Finset.sum_comm, sum_range_succ_eq_zero_add_Icc', Nat.sub_zero]
        congr 1
        · rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hmono : ∑ k ∈ Finset.range N, durationRoundProbReal n r k * R ^ k ≤
          ∑ k ∈ Finset.range (N + 1), durationRoundProbReal n r k * R ^ k := by
        rw [Finset.sum_range_succ]
        linarith [hterm_nonneg r N]
      have hpart_le :
          R * (∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t *
              ∑ k ∈ Finset.range N, durationRoundProbReal n (r - t) k * R ^ k) ≤ B := by
        dsimp [B]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) hR
        exact mul_le_mul_of_nonneg_left
          ((hih_summ t ht).sum_le_tsum (Finset.range N) fun k _ ↦ hterm_nonneg (r - t) k)
          (dymLuksProbReal_nonneg n r t)
      have hineq : (1 - dymLuksProbReal n r 0 * R) *
          (∑ k ∈ Finset.range N, durationRoundProbReal n r k * R ^ k) ≤ B := by
        linarith
      rwa [le_div_iff₀' hden_pos]

/-- Power-series convergence `∑_{k ≥ 0} durationRoundProbReal n r k * x ^ k = dymLuksPGF n r x`
on the full domain where `P_{s, s}(n) * |x| < 1` for all `1 ≤ s ≤ r`. -/
theorem hasSum_durationRoundProbReal_mul_pow_of_lt (n r : ℕ) {x : ℝ}
    (hx : ∀ s ∈ Finset.Icc 1 r, dymLuksProbReal n s 0 * |x| < 1) :
    HasSum (fun k ↦ durationRoundProbReal n r k * x ^ k) (dymLuksPGF n r x) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : dymLuksPGF n 0 x = durationRoundProbReal n 0 0 * x ^ 0 := by simp
      rw [h0]
      refine hasSum_single 0 fun k hk ↦ ?_
      cases k with
      | zero => exact False.elim (hk rfl)
      | succ k => simp
    · have hsumm_abs : Summable (fun k ↦ durationRoundProbReal n r k * |x| ^ k) :=
        summable_durationRoundProbReal_mul_pow_of_lt n r (abs_nonneg x) hx
      have hsumm_self : Summable (fun k ↦ durationRoundProbReal n r k * x ^ k) := by
        refine Summable.of_norm_bounded hsumm_abs fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (durationRoundProbReal_nonneg n r k)]
      have hhas_self := hsumm_self.hasSum
      have hterm_has :
          ∀ t ∈ Finset.range (r + 1),
            HasSum (fun k ↦ x * (dymLuksProbReal n r t *
                (durationRoundProbReal n (r - t) k * x ^ k)))
              (x * (dymLuksProbReal n r t *
                if t = 0 then ∑' k, durationRoundProbReal n r k * x ^ k
                else dymLuksPGF n (r - t) x)) := by
        intro t _
        by_cases ht0 : t = 0
        · subst ht0
          simpa only [Nat.sub_zero, ↓reduceIte] using
            (hhas_self.mul_left (dymLuksProbReal n r 0)).mul_left x
        · have ht_lt : r - t < r := by omega
          have hx_sub : ∀ s ∈ Finset.Icc 1 (r - t), dymLuksProbReal n s 0 * |x| < 1 :=
            fun s hs ↦ hx s (Finset.Icc_subset_Icc_right (Nat.sub_le r t) hs)
          simpa only [ht0, ↓reduceIte] using
            ((ih (r - t) ht_lt hx_sub).mul_left (dymLuksProbReal n r t)).mul_left x
      have hsum_range := hasSum_sum hterm_has
      have hfun_eq :
          (fun k ↦ ∑ t ∈ Finset.range (r + 1),
              x * (dymLuksProbReal n r t * (durationRoundProbReal n (r - t) k * x ^ k))) =
            fun k ↦ durationRoundProbReal n r (k + 1) * x ^ (k + 1) := by
        ext k
        rw [durationRoundProbReal_pos_succ hr, pow_succ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hrhs_eq :
          (∑ t ∈ Finset.range (r + 1),
              x * (dymLuksProbReal n r t *
                if t = 0 then ∑' k, durationRoundProbReal n r k * x ^ k
                else dymLuksPGF n (r - t) x)) =
            x * (dymLuksProbReal n r 0 * (∑' k, durationRoundProbReal n r k * x ^ k) +
              ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x) := by
        rw [← Finset.mul_sum, sum_range_succ_eq_zero_add_Icc']
        simp only [↓reduceIte]
        congr 2
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
        simp [ht0]
      rw [hfun_eq, hrhs_eq] at hsum_range
      have hshift0 := (hasSum_nat_add_iff' 1).mpr hhas_self
      rw [Finset.sum_range_one, durationRoundProbReal_pos_zero hr, zero_mul, sub_zero] at hshift0
      have heq_rec := hshift0.unique hsum_range
      have hp0_abs : |dymLuksProbReal n r 0 * x| < 1 := by
        rw [abs_mul, abs_of_nonneg (dymLuksProbReal_nonneg n r 0)]
        exact hx r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
      have hden_ne : 1 - dymLuksProbReal n r 0 * x ≠ 0 := by
        have := (abs_lt.mp hp0_abs).2
        linarith
      have hlin :
          (1 - dymLuksProbReal n r 0 * x) * (∑' k, durationRoundProbReal n r k * x ^ k) =
            x * ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x := by
        linarith
      have htsum_eq : (∑' k, durationRoundProbReal n r k * x ^ k) = dymLuksPGF n r x := by
        rw [dymLuksPGF_pos n hr x, div_mul_eq_mul_div, eq_div_iff hden_ne]
        linarith
      rwa [← htsum_eq]

private noncomputable def maxStayProb (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => max (maxStayProb n r) (dymLuksProbReal n (r + 1) 0)

private lemma maxStayProb_nonneg (n r : ℕ) : 0 ≤ maxStayProb n r := by
  induction r with
  | zero => simp [maxStayProb]
  | succ r ih => exact le_max_of_le_left ih

private lemma le_maxStayProb (n : ℕ) {r s : ℕ} (hs : s ∈ Finset.Icc 1 r) :
    dymLuksProbReal n s 0 ≤ maxStayProb n r := by
  induction r with
  | zero => simp at hs
  | succ r ih =>
    rw [Finset.mem_Icc] at hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (Finset.mem_Icc.mpr ⟨hs.1, by omega⟩)) (le_max_left _ _)

private lemma maxStayProb_lt_one {n r : ℕ}
    (h : ∀ s ∈ Finset.Icc 1 r, dymLuksProbReal n s 0 < 1) :
    maxStayProb n r < 1 := by
  induction r with
  | zero => norm_num [maxStayProb]
  | succ r ih =>
    rw [maxStayProb, max_lt_iff]
    exact ⟨ih fun s hs ↦ h s (Finset.Icc_subset_Icc_right (Nat.le_succ r) hs),
      h (r + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩

/-- Super-unit radius of convergence: whenever `P_{s, s}(n) < 1` for `1 ≤ s ≤ r` (in particular
for all `n ≥ 2` and all `r`), there exists `R > 1` on `(-R, R)` where the Maclaurin series of
`durationRoundProbReal n r` converges to `dymLuksPGF n r`. -/
theorem exists_gt_one_hasSum_durationRoundProbReal_of_lt (n r : ℕ)
    (hstay : ∀ s ∈ Finset.Icc 1 r, dymLuksProbReal n s 0 < 1) :
    ∃ R : ℝ, 1 < R ∧ Summable (fun k ↦ durationRoundProbReal n r k * R ^ k) ∧
      ∀ x : ℝ, |x| < R →
        HasSum (fun k ↦ durationRoundProbReal n r k * x ^ k) (dymLuksPGF n r x) := by
  let p := maxStayProb n r
  have hp0 : 0 ≤ p := maxStayProb_nonneg n r
  have hp1 : p < 1 := maxStayProb_lt_one hstay
  let R : ℝ := 2 / (1 + p)
  have hR_gt : 1 < R := by
    dsimp [R]
    rw [one_lt_div (by linarith)]
    linarith
  have hR_stay : ∀ s ∈ Finset.Icc 1 r, dymLuksProbReal n s 0 * R < 1 := by
    intro s hs
    have hsp : dymLuksProbReal n s 0 ≤ p := le_maxStayProb n hs
    have hpR : p * R < 1 := by
      dsimp [R]
      rw [mul_div_assoc', div_lt_one (by linarith)]
      linarith
    calc
      dymLuksProbReal n s 0 * R ≤ p * R := mul_le_mul_of_nonneg_right hsp (by linarith)
      _ < 1 := hpR
  refine ⟨R, hR_gt, summable_durationRoundProbReal_mul_pow_of_lt n r (by linarith) hR_stay,
    fun x hx ↦ hasSum_durationRoundProbReal_mul_pow_of_lt n r fun s hs ↦ ?_⟩
  calc
    dymLuksProbReal n s 0 * |x| ≤ dymLuksProbReal n s 0 * R :=
      mul_le_mul_of_nonneg_left hx.le (dymLuksProbReal_nonneg n s 0)
    _ < 1 := hR_stay s hs

/-- For `n ≥ 2` cells and any `r : ℕ`, the Maclaurin series of `durationRoundProbReal n r` has
radius of convergence strictly greater than `1`. -/
theorem exists_gt_one_hasSum_durationRoundProbReal {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∃ R : ℝ, 1 < R ∧ Summable (fun k ↦ durationRoundProbReal n r k * R ^ k) ∧
      ∀ x : ℝ, |x| < R →
        HasSum (fun k ↦ durationRoundProbReal n r k * x ^ k) (dymLuksPGF n r x) :=
  exists_gt_one_hasSum_durationRoundProbReal_of_lt n r fun _ hs ↦
    dymLuksProbReal_zero_lt_one hn (Finset.mem_Icc.mp hs).1

/-- Geometric tail bound on `durationRoundProbReal n r k` for `n ≥ 2`. -/
theorem exists_geometric_bound_durationRoundProbReal {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ k : ℕ, durationRoundProbReal n r k ≤ C * ρ ^ k := by
  obtain ⟨R, hR1, hsumm, _⟩ := exists_gt_one_hasSum_durationRoundProbReal hn r
  have hR0 : 0 < R := by linarith
  let C : ℝ := ∑' k, durationRoundProbReal n r k * R ^ k
  have hC0 : 0 ≤ C := tsum_nonneg fun k ↦
    mul_nonneg (durationRoundProbReal_nonneg n r k) (pow_nonneg hR0.le k)
  refine ⟨C, hC0, R⁻¹, inv_nonneg.mpr hR0.le, inv_lt_one_of_one_lt₀ hR1, fun k ↦ ?_⟩
  have hle : durationRoundProbReal n r k * R ^ k ≤ C :=
    hsumm.le_tsum k fun j _ ↦
      mul_nonneg (durationRoundProbReal_nonneg n r j) (pow_nonneg hR0.le j)
  calc
    durationRoundProbReal n r k =
        (durationRoundProbReal n r k * R ^ k) * (R⁻¹) ^ k := by
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hR0.ne'), mul_one]
    _ ≤ C * (R⁻¹) ^ k := mul_le_mul_of_nonneg_right hle (pow_nonneg (inv_nonneg.mpr hR0.le) k)

/-- For `n ≥ 2` cells and any initial ball count `r`, the round-termination probabilities sum to
`1`, so the Dym–Luks game terminates almost surely. -/
theorem hasSum_durationRoundProbReal {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    HasSum (fun k ↦ durationRoundProbReal n r k) 1 := by
  have h := hasSum_durationRoundProbReal_mul_pow_of_lt n r (x := 1) fun s hs ↦ by
    rw [abs_one, mul_one]
    exact dymLuksProbReal_zero_lt_one hn (Finset.mem_Icc.mp hs).1
  simpa [dymLuksPGF_at_one hn r] using h

/-- For `n ≥ 2` cells, `∑' k, durationRoundProbReal n r k = 1`. -/
theorem tsum_durationRoundProbReal {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    (∑' k, durationRoundProbReal n r k) = 1 :=
  (hasSum_durationRoundProbReal hn r).tsum_eq

/-- Degenerate `n = 1, r = 1` almost-sure termination in a single round. -/
theorem hasSum_durationRoundProbReal_one_one :
    HasSum (fun k ↦ durationRoundProbReal 1 1 k) 1 := by
  have h := hasSum_durationRoundProbReal_mul_pow_of_lt 1 1 (x := 1) fun s hs ↦ by
    have hs1 : s = 1 := by rw [Finset.mem_Icc] at hs; omega
    subst hs1
    rw [dymLuksProbReal_one_zero, zero_mul]
    norm_num
  simpa [dymLuksPGF_one le_rfl 1] using h

/-- `ℝ≥0∞`-valued summability identity
`HasSum (fun k ↦ ENNReal.ofReal (durationRoundProbReal n r k)) 1` for `n ≥ 2`. -/
theorem hasSum_ofReal_durationRoundProbReal {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    HasSum (fun k ↦ ENNReal.ofReal (durationRoundProbReal n r k)) 1 := by
  have h := hasSum_durationRoundProbReal hn r
  rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg
    (durationRoundProbReal_nonneg n r) h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- Canonical discrete `PMF ℕ` of the game duration `X_{n, r}` for `n ≥ 2` cells. -/
noncomputable def dymLuksDurationPMF (n : ℕ) (hn : 2 ≤ n) (r : ℕ) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (durationRoundProbReal n r k),
    hasSum_ofReal_durationRoundProbReal hn r⟩

theorem dymLuksDurationPMF_def (n : ℕ) (hn : 2 ≤ n) (r : ℕ) :
    dymLuksDurationPMF n hn r =
      ⟨fun k ↦ ENNReal.ofReal (durationRoundProbReal n r k),
        hasSum_ofReal_durationRoundProbReal hn r⟩ := by
  rfl

@[simp]
theorem dymLuksDurationPMF_apply (n : ℕ) (hn : 2 ≤ n) (r k : ℕ) :
    dymLuksDurationPMF n hn r k = ENNReal.ofReal (durationRoundProbReal n r k) := by
  rfl

/-- Canonical probability measure on `ℕ` of the game duration `X_{n, r}` for `n ≥ 2` cells. -/
noncomputable def dymLuksDurationMeasure (n : ℕ) (hn : 2 ≤ n) (r : ℕ) : Measure ℕ :=
  (dymLuksDurationPMF n hn r).toMeasure

theorem dymLuksDurationMeasure_def (n : ℕ) (hn : 2 ≤ n) (r : ℕ) :
    dymLuksDurationMeasure n hn r = (dymLuksDurationPMF n hn r).toMeasure := by
  rfl

/-- `dymLuksDurationMeasure n hn r` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureDymLuksDurationMeasure (n : ℕ) (hn : 2 ≤ n) (r : ℕ) :
    IsProbabilityMeasure (dymLuksDurationMeasure n hn r) := by
  rw [dymLuksDurationMeasure_def]
  infer_instance

@[simp]
theorem dymLuksDurationMeasure_singleton (n : ℕ) (hn : 2 ≤ n) (r k : ℕ) :
    dymLuksDurationMeasure n hn r {k} = ENNReal.ofReal (durationRoundProbReal n r k) := by
  rw [dymLuksDurationMeasure_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    dymLuksDurationPMF_apply]

@[simp]
theorem dymLuksDurationMeasure_real_singleton (n : ℕ) (hn : 2 ≤ n) (r k : ℕ) :
    (dymLuksDurationMeasure n hn r).real {k} = durationRoundProbReal n r k := by
  rw [measureReal_def, dymLuksDurationMeasure_singleton,
    ENNReal.toReal_ofReal (durationRoundProbReal_nonneg n r k)]

/-- First visit stopping time (valued in `WithTop ℕ`) of the coordinate process on `ℕ → ℕ` to the
absorbing state `0`. -/
noncomputable def dymLuksFirstVisitZero (ω : ℕ → ℕ) : WithTop ℕ :=
  hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {0} 0 ω

theorem dymLuksFirstVisitZero_def :
    dymLuksFirstVisitZero = hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {0} 0 := by
  rfl

@[simp]
theorem dymLuksFirstVisitZero_apply (ω : ℕ → ℕ) :
    dymLuksFirstVisitZero ω = hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {0} 0 ω := by
  rfl

/-- `ℕ`-valued absorption time (duration) to hit `0` along a sample path `ω : ℕ → ℕ`, defaulting
to `0` on the null event `{dymLuksFirstVisitZero = ⊤}`. -/
noncomputable def dymLuksDuration (ω : ℕ → ℕ) : ℕ :=
  (dymLuksFirstVisitZero ω).untopD 0

theorem dymLuksDuration_def :
    dymLuksDuration = fun ω ↦ (dymLuksFirstVisitZero ω).untopD 0 := by
  rfl

@[simp]
theorem dymLuksDuration_apply (ω : ℕ → ℕ) :
    dymLuksDuration ω = (dymLuksFirstVisitZero ω).untopD 0 := by
  rfl

/-- `dymLuksFirstVisitZero ω = k` iff `ω` hits `0` at round `k` and is nonzero before `k`. -/
theorem dymLuksFirstVisitZero_eq_coe_iff {ω : ℕ → ℕ} {k : ℕ} :
    dymLuksFirstVisitZero ω = (k : WithTop ℕ) ↔ ω k = 0 ∧ ∀ j < k, ω j ≠ 0 := by
  rw [dymLuksFirstVisitZero_apply]
  constructor
  · intro hk
    have hne : hittingAfter (fun m (x : ℕ → ℕ) ↦ x m) {0} 0 ω ≠ ⊤ := by
      rw [hk]; exact WithTop.coe_ne_top
    have hmem := hittingAfter_mem_set_of_ne_top hne
    have huntop : (hittingAfter (fun m (x : ℕ → ℕ) ↦ x m) {0} 0 ω).untopA = k := by
      rw [hk]; rfl
    refine ⟨by simpa [huntop] using hmem, fun j hj ↦ ?_⟩
    have hnot := notMem_of_lt_hittingAfter (u := fun m (x : ℕ → ℕ) ↦ x m) (s := {0}) (n := 0)
      (ω := ω) (by rw [hk]; exact WithTop.coe_lt_coe.mpr hj) (Nat.zero_le j)
    simpa using hnot
  · rintro ⟨hk0, hbefore⟩
    apply le_antisymm (hittingAfter_le_of_mem (Nat.zero_le k) (Set.mem_singleton_iff.mpr hk0))
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, hjIco, hj0⟩ := hittingAfter_lt_iff.mp hlt
    exact hbefore j hjIco.2 (Set.mem_singleton_iff.mp hj0)

/-- `dymLuksFirstVisitZero` is measurable with respect to the product σ-algebra on `ℕ → ℕ`. -/
theorem measurable_dymLuksFirstVisitZero : Measurable dymLuksFirstVisitZero := by
  have hcoe : ∀ k : ℕ, MeasurableSet (dymLuksFirstVisitZero ⁻¹' {(k : WithTop ℕ)}) := by
    intro k
    have heq : dymLuksFirstVisitZero ⁻¹' {(k : WithTop ℕ)} =
        ((fun ω : ℕ → ℕ ↦ ω k) ⁻¹' ({0} : Set ℕ)) ∩
          ⋂ j ∈ Finset.range k, ((fun ω : ℕ → ℕ ↦ ω j) ⁻¹' ({0} : Set ℕ)ᶜ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, dymLuksFirstVisitZero_eq_coe_iff,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
    rw [heq]
    refine ((measurable_pi_apply k) (measurableSet_singleton 0)).inter ?_
    exact Finset.measurableSet_biInter (Finset.range k) fun j _ ↦
      (measurable_pi_apply j) (measurableSet_singleton 0).compl
  have hsing : ∀ x : WithTop ℕ, MeasurableSet (dymLuksFirstVisitZero ⁻¹' {x}) := by
    intro x
    cases x using WithTop.recTopCoe with
    | coe k => exact hcoe k
    | top =>
      have htop : dymLuksFirstVisitZero ⁻¹' {(⊤ : WithTop ℕ)} =
          (⋃ k : ℕ, dymLuksFirstVisitZero ⁻¹' {(k : WithTop ℕ)})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
        cases dymLuksFirstVisitZero ω using WithTop.recTopCoe <;> simp
      rw [htop]
      exact (MeasurableSet.iUnion hcoe).compl
  intro s _
  have hs : dymLuksFirstVisitZero ⁻¹' s =
      ⋃ x : s, dymLuksFirstVisitZero ⁻¹' {(x : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun h ↦ ⟨dymLuksFirstVisitZero ω, h, rfl⟩, fun ⟨_, hx, heq⟩ ↦ heq ▸ hx⟩
  rw [hs]
  exact MeasurableSet.iUnion fun x ↦ hsing x.1

/-- `dymLuksDuration` is measurable on sample paths `ℕ → ℕ`. -/
theorem measurable_dymLuksDuration : Measurable dymLuksDuration :=
  (measurable_of_countable fun x : WithTop ℕ ↦ x.untopD 0).comp measurable_dymLuksFirstVisitZero

/-- Under `dymLuksChainLaw n (by omega) r` (`n ≥ 2`), the first visit time to `0` is almost
surely finite. -/
theorem ae_dymLuksFirstVisitZero_ne_top {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∀ᵐ ω ∂dymLuksChainLaw n (by omega) r, dymLuksFirstVisitZero ω ≠ ⊤ := by
  let μ := dymLuksChainLaw n (by omega) r
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint {ω : ℕ → ℕ | dymLuksFirstVisitZero ω = (i : WithTop ℕ)}
        {ω : ℕ → ℕ | dymLuksFirstVisitZero ω = (j : WithTop ℕ)} := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hi hj ↦ hij ?_
    exact WithTop.coe_inj.mp (hi.symm.trans hj)
  have hmeas : ∀ k : ℕ, MeasurableSet {ω : ℕ → ℕ | dymLuksFirstVisitZero ω = (k : WithTop ℕ)} :=
    fun k ↦ measurable_dymLuksFirstVisitZero (measurableSet_singleton (k : WithTop ℕ))
  have hunion : {ω : ℕ → ℕ | dymLuksFirstVisitZero ω ≠ ⊤} =
      ⋃ k : ℕ, {ω : ℕ → ℕ | dymLuksFirstVisitZero ω = (k : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [WithTop.ne_top_iff_exists]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  have hprob : μ {ω : ℕ → ℕ | dymLuksFirstVisitZero ω ≠ ⊤} = 1 := by
    rw [hunion, measure_iUnion hdisj hmeas]
    have hterm : ∀ k : ℕ, μ {ω : ℕ → ℕ | dymLuksFirstVisitZero ω = (k : WithTop ℕ)} =
        ENNReal.ofReal (durationRoundProbReal n r k) := by
      intro k
      have hset : {ω : ℕ → ℕ | dymLuksFirstVisitZero ω = (k : WithTop ℕ)} =
          {ω | ω k = 0 ∧ ∀ j < k, ω j ≠ 0} := by
        ext ω; exact dymLuksFirstVisitZero_eq_coe_iff
      rw [hset]
      exact dymLuksChainLaw_hitting_eq n (by omega) r k
    simp_rw [hterm]
    exact (hasSum_ofReal_durationRoundProbReal hn r).tsum_eq
  rw [ae_iff]
  have hcompl : {ω : ℕ → ℕ | ¬ dymLuksFirstVisitZero ω ≠ ⊤} =
      {ω : ℕ → ℕ | dymLuksFirstVisitZero ω ≠ ⊤}ᶜ := by
    ext ω; simp
  rw [hcompl, measure_compl (MeasurableSet.iUnion hmeas |>.congr hunion.symm)
    (measure_ne_top μ _), measure_univ, hprob, tsub_self]

/-- Exact law identification: the pushforward of `dymLuksChainLaw` under the hitting-time duration
`dymLuksDuration` equals `dymLuksDurationMeasure n hn r`. -/
theorem dymLuksChainLaw_map_dymLuksDuration {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    (dymLuksChainLaw n (by omega) r).map dymLuksDuration = dymLuksDurationMeasure n hn r := by
  rw [Measure.ext_iff_singleton]
  intro k
  rw [Measure.map_apply measurable_dymLuksDuration (measurableSet_singleton k),
    dymLuksDurationMeasure_singleton]
  have hae : (dymLuksDuration ⁻¹' ({k} : Set ℕ)) =ᵐ[dymLuksChainLaw n (by omega) r]
      {ω : ℕ → ℕ | ω k = 0 ∧ ∀ j < k, ω j ≠ 0} := by
    filter_upwards [ae_dymLuksFirstVisitZero_ne_top hn r] with ω hne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [Set.mem_preimage, Set.mem_singleton_iff, dymLuksDuration_apply, ← hm,
      WithTop.untopD_coe, ← dymLuksFirstVisitZero_eq_coe_iff, ← hm]
    exact WithTop.coe_inj.symm
  rw [measure_congr hae, dymLuksChainLaw_hitting_eq n (by omega) r k]

/-- `HasLaw` formulation of `dymLuksChainLaw_map_dymLuksDuration`. -/
theorem hasLaw_dymLuksDuration {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    HasLaw dymLuksDuration (dymLuksDurationMeasure n hn r) (dymLuksChainLaw n (by omega) r) :=
  ⟨measurable_dymLuksDuration.aemeasurable, dymLuksChainLaw_map_dymLuksDuration hn r⟩

/-! ### Section 2: Euler operator `(x d/dx)^m`, raw moments, mean recurrence, and central moments -/

/-- Iterated Euler differential operator `(x d/dx)^m` acting on functions `ℝ → ℝ`. -/
noncomputable def eulerDeriv : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | m + 1, f => fun x ↦ x * deriv (eulerDeriv m f) x

theorem eulerDeriv_def (m : ℕ) (f : ℝ → ℝ) :
    eulerDeriv m f =
      match m with
      | 0 => f
      | m + 1 => fun x ↦ x * deriv (eulerDeriv m f) x := by
  cases m <;> rfl

@[simp]
theorem eulerDeriv_zero (f : ℝ → ℝ) : eulerDeriv 0 f = f := by
  rfl

theorem eulerDeriv_succ (m : ℕ) (f : ℝ → ℝ) :
    eulerDeriv (m + 1) f = fun x ↦ x * deriv (eulerDeriv m f) x := by
  rfl

@[simp]
theorem eulerDeriv_succ_apply (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    eulerDeriv (m + 1) f x = x * deriv (eulerDeriv m f) x := by
  rfl

theorem eulerDeriv_one_apply (f : ℝ → ℝ) (x : ℝ) :
    eulerDeriv 1 f x = x * deriv f x := by
  rfl

theorem eulerDeriv_one_at_one (f : ℝ → ℝ) :
    eulerDeriv 1 f 1 = deriv f 1 := by
  rw [eulerDeriv_one_apply, one_mul]

/-- Smoothness (`C^∞`) of the rational PGF `dymLuksPGF n r` at any point `x` avoiding the poles
`1 - P_{s, s}(n) x = 0` (`1 ≤ s ≤ r`). -/
theorem contDiffAt_dymLuksPGF (n r : ℕ) {x : ℝ}
    (hx : ∀ s ∈ Finset.Icc 1 r, 1 - dymLuksProbReal n s 0 * x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dymLuksPGF n r) x := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : dymLuksPGF n 0 = fun _ ↦ (1 : ℝ) := funext (dymLuksPGF_zero n)
      rw [h0]
      exact contDiffAt_const
    · have hfn : dymLuksPGF n r = fun y ↦
          (y / (1 - dymLuksProbReal n r 0 * y)) *
            ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) y :=
        funext (dymLuksPGF_pos n hr)
      rw [hfn]
      have hden_ne : 1 - dymLuksProbReal n r 0 * x ≠ 0 :=
        hx r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
      have hfrac : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ y / (1 - dymLuksProbReal n r 0 * y)) x :=
        contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hden_ne
      have hsum : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y : ℝ ↦ ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) y) x :=
        ContDiffAt.sum fun t ht ↦ contDiffAt_const.mul <|
          ih (r - t) (by have := (Finset.mem_Icc.mp ht).1; omega) fun s hs ↦
            hx s (Finset.Icc_subset_Icc_right (Nat.sub_le r t) hs)
      exact hfrac.mul hsum

/-- For `n ≥ 2` cells, `dymLuksPGF n r` is `C^∞` at `x = 1`. -/
theorem contDiffAt_dymLuksPGF_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dymLuksPGF n r) 1 :=
  contDiffAt_dymLuksPGF n r fun s hs ↦ by
    have hlt := dymLuksProbReal_zero_lt_one hn (Finset.mem_Icc.mp hs).1
    linarith

/-- For `n ≥ 2` cells, `dymLuksPGF n r` is differentiable at `x = 1`. -/
theorem differentiableAt_dymLuksPGF_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    DifferentiableAt ℝ (dymLuksPGF n r) 1 :=
  (contDiffAt_dymLuksPGF_one hn r).differentiableAt (by simp)

private lemma summable_pow_mul_durationRoundProbReal_mul_pow {n r : ℕ} {R R₁ : ℝ}
    (hR1 : 0 < R₁) (hR_lt : R₁ < R)
    (hsumm : Summable (fun k ↦ durationRoundProbReal n r k * R ^ k)) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * durationRoundProbReal n r k * R₁ ^ k) := by
  have hR0 : 0 < R := lt_trans hR1 hR_lt
  let q : ℝ := R₁ / R
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hR1 hR0), div_lt_one hR0]
    exact hR_lt
  have hgeom : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m hq_norm
  let M : ℝ := ∑' k : ℕ, (k : ℝ) ^ m * q ^ k
  refine Summable.of_norm_bounded (hsumm.mul_left M) fun k ↦ ?_
  have hnonneg : 0 ≤ (k : ℝ) ^ m * durationRoundProbReal n r k * R₁ ^ k :=
    mul_nonneg (mul_nonneg (by positivity) (durationRoundProbReal_nonneg n r k))
      (pow_nonneg hR1.le k)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hle_M : (k : ℝ) ^ m * q ^ k ≤ M :=
    hgeom.le_tsum k fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg (div_pos hR1 hR0).le j)
  have hR1_eq : R₁ ^ k = q ^ k * R ^ k := by
    dsimp [q]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hR0.ne')]
  calc
    (k : ℝ) ^ m * durationRoundProbReal n r k * R₁ ^ k
        = ((k : ℝ) ^ m * q ^ k) * (durationRoundProbReal n r k * R ^ k) := by
          rw [hR1_eq]; ring
    _ ≤ M * (durationRoundProbReal n r k * R ^ k) :=
          mul_le_mul_of_nonneg_right hle_M
            (mul_nonneg (durationRoundProbReal_nonneg n r k) (pow_nonneg hR0.le k))

/-- All polynomial moments `∑_{k ≥ 0} k^m durationRoundProbReal n r k` converge for `n ≥ 2`. -/
theorem summable_pow_mul_durationRoundProbReal {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * durationRoundProbReal n r k) := by
  obtain ⟨R, hR1, hsumm, _⟩ := exists_gt_one_hasSum_durationRoundProbReal hn r
  simpa using summable_pow_mul_durationRoundProbReal_mul_pow zero_lt_one hR1 hsumm m

private lemma hasDerivAt_const_mul_pow_nat (c : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c * z ^ k) (c * ((k : ℝ) * y ^ (k - 1))) y := by
  cases k with
  | zero =>
    simpa using hasDerivAt_const y c
  | succ j =>
    simpa using (hasDerivAt_pow (j + 1) y).const_mul c

/-- Power-series evaluation of the Euler operator `(x d/dx)^m F_{r, n}(x)` on `(-R₁, R₁)`. -/
private theorem eulerDeriv_dymLuksPGF_eq_tsum_on_Ioo (n r : ℕ)
    {R R₁ : ℝ} (hR1 : 1 < R₁) (hR_lt : R₁ < R)
    (hsumm : Summable (fun k ↦ durationRoundProbReal n r k * R ^ k))
    (hpgf : ∀ x : ℝ, |x| < R →
      HasSum (fun k ↦ durationRoundProbReal n r k * x ^ k) (dymLuksPGF n r x)) :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Ioo (-R₁) R₁ →
      eulerDeriv m (dymLuksPGF n r) x =
        ∑' k : ℕ, (k : ℝ) ^ m * durationRoundProbReal n r k * x ^ k := by
  have hR1_pos : 0 < R₁ := by linarith
  intro m
  induction m with
  | zero =>
    intro x hx
    have habs : |x| < R := lt_trans (abs_lt.mpr hx) hR_lt
    simpa using (hpgf x habs).tsum_eq.symm
  | succ m ih =>
    intro x hx
    let g : ℕ → ℝ → ℝ := fun k y ↦ (k : ℝ) ^ m * durationRoundProbReal n r k * y ^ k
    let g' : ℕ → ℝ → ℝ := fun k y ↦
      ((k : ℝ) ^ m * durationRoundProbReal n r k) * ((k : ℝ) * y ^ (k - 1))
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (m + 1) * durationRoundProbReal n r k * R₁ ^ k
    have hu : Summable u :=
      summable_pow_mul_durationRoundProbReal_mul_pow hR1_pos hR_lt hsumm (m + 1)
    have hg0 : Summable (fun k ↦ g k 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        rw [Finset.mem_singleton] at hk
        simp [g, zero_pow hk]
    have hg_bound : ∀ k y, y ∈ Set.Ioo (-R₁) R₁ → ‖g' k y‖ ≤ u k := by
      intro k y hy
      have hy_abs : |y| ≤ R₁ := (abs_lt.mpr hy).le
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      simp only [g', u, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (durationRoundProbReal_nonneg n r k), abs_of_nonneg hk_nonneg]
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        have hpow_le : |y| ^ j ≤ R₁ ^ (j + 1) := calc
          |y| ^ j ≤ R₁ ^ j := pow_le_pow_left₀ (abs_nonneg y) hy_abs j
          _ ≤ R₁ ^ (j + 1) := pow_le_pow_right₀ hR1.le (Nat.le_succ j)
        calc
          ((j + 1 : ℕ) : ℝ) ^ m * durationRoundProbReal n r (j + 1) *
              (((j + 1 : ℕ) : ℝ) * |y| ^ j)
              = (((j + 1 : ℕ) : ℝ) ^ (m + 1) * durationRoundProbReal n r (j + 1)) * |y| ^ j := by
                rw [pow_succ]; ring
          _ ≤ (((j + 1 : ℕ) : ℝ) ^ (m + 1) * durationRoundProbReal n r (j + 1)) *
                R₁ ^ (j + 1) :=
              mul_le_mul_of_nonneg_left hpow_le
                (mul_nonneg (by positivity) (durationRoundProbReal_nonneg n r (j + 1)))
    have hmem0 : (0 : ℝ) ∈ Set.Ioo (-R₁) R₁ := ⟨by linarith, hR1_pos⟩
    have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k y _ ↦ hasDerivAt_const_mul_pow_nat _ k y) hg_bound hmem0 hg0 hx
    have hev : eulerDeriv m (dymLuksPGF n r) =ᶠ[𝓝 x] fun y ↦ ∑' k, g k y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ih hy
    rw [eulerDeriv_succ_apply, hev.deriv_eq, hderiv_tsum.deriv, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    cases k with
    | zero => simp [zero_pow (Nat.succ_ne_zero m)]
    | succ j =>
      change x * (((j + 1 : ℕ) : ℝ) ^ m * durationRoundProbReal n r (j + 1) *
        (((j + 1 : ℕ) : ℝ) * x ^ j)) =
        ((j + 1 : ℕ) : ℝ) ^ (m + 1) * durationRoundProbReal n r (j + 1) * x ^ (j + 1)
      rw [pow_succ ((j + 1 : ℕ) : ℝ) m, pow_succ x j]
      ring

/-- Applying `(x d/dx)^m` to `dymLuksPGF n r` at `x = 1` equals the series
`∑' k, k^m durationRoundProbReal n r k`. -/
theorem eulerDeriv_dymLuksPGF_one_eq_tsum {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    eulerDeriv m (dymLuksPGF n r) 1 =
      ∑' k : ℕ, (k : ℝ) ^ m * durationRoundProbReal n r k := by
  obtain ⟨R, hR1, hsumm, hpgf⟩ := exists_gt_one_hasSum_durationRoundProbReal hn r
  let R₁ : ℝ := (1 + R) / 2
  have h1_lt : 1 < R₁ := by dsimp [R₁]; linarith
  have hR1_lt : R₁ < R := by dsimp [R₁]; linarith
  have hmem1 : (1 : ℝ) ∈ Set.Ioo (-R₁) R₁ := ⟨by linarith, h1_lt⟩
  have heq := eulerDeriv_dymLuksPGF_eq_tsum_on_Ioo n r h1_lt hR1_lt hsumm hpgf m hmem1
  simpa using heq

/-- Every polynomial power `k ↦ (k : ℝ)^m` is integrable under `dymLuksDurationMeasure n hn r`. -/
theorem integrable_pow_dymLuksDurationMeasure {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (dymLuksDurationMeasure n hn r) := by
  rw [← Measure.sum_smul_dirac (dymLuksDurationMeasure n hn r)]
  refine integrable_sum_dirac (fun k ↦ measure_ne_top (dymLuksDurationMeasure n hn r) {k}) ?_
  have hcongr : (fun k : ℕ ↦ ((dymLuksDurationMeasure n hn r) {k}).toReal * ‖(k : ℝ) ^ m‖) =
      fun k : ℕ ↦ (k : ℝ) ^ m * durationRoundProbReal n r k := by
    ext k
    change (dymLuksDurationMeasure n hn r).real {k} * ‖(k : ℝ) ^ m‖ = _
    rw [dymLuksDurationMeasure_real_singleton, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_comm]
  rw [hcongr]
  exact summable_pow_mul_durationRoundProbReal hn r m

/-- `k ↦ (k : ℝ)` is integrable under `dymLuksDurationMeasure n hn r`. -/
theorem integrable_cast_dymLuksDurationMeasure {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r) := by
  simpa using integrable_pow_dymLuksDurationMeasure hn r 1

/-- `k ↦ (k : ℝ)` belongs to `L^2` under `dymLuksDurationMeasure n hn r`. -/
theorem memLp_two_dymLuksDurationMeasure {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (dymLuksDurationMeasure n hn r) := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
  exact integrable_pow_dymLuksDurationMeasure hn r 2

/-- The `m`-th raw moment under `dymLuksDurationMeasure` equals
`∑' k, k^m durationRoundProbReal n r k`. -/
theorem moment_dymLuksDurationMeasure_eq_tsum {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    moment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) =
      ∑' k : ℕ, (k : ℝ) ^ m * durationRoundProbReal n r k := by
  rw [moment_def]
  change (∫ k : ℕ, (k : ℝ) ^ m ∂dymLuksDurationMeasure n hn r) = _
  rw [integral_countable (integrable_pow_dymLuksDurationMeasure hn r m)]
  refine tsum_congr fun k ↦ ?_
  rw [dymLuksDurationMeasure_real_singleton, smul_eq_mul, mul_comm]

/-- **Euler-operator raw moment formula**: for `n ≥ 2` and any `r, m : ℕ`,
`(x d/dx)^m F_{r, n}(x) |_{x = 1} = 𝔼[X_{n, r}^m]`. -/
theorem eulerDeriv_dymLuksPGF_one_eq_moment {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    eulerDeriv m (dymLuksPGF n r) 1 =
      moment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) := by
  rw [eulerDeriv_dymLuksPGF_one_eq_tsum hn r m, moment_dymLuksDurationMeasure_eq_tsum hn r m]

/-- Path-space raw moment identification: `(x d/dx)^m F_{r, n}(x) |_{x = 1}` equals the `m`-th
moment of the Markov chain hitting time `dymLuksDuration` under `dymLuksChainLaw`. -/
theorem eulerDeriv_dymLuksPGF_one_eq_chain_moment {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    eulerDeriv m (dymLuksPGF n r) 1 =
      moment (fun ω ↦ (dymLuksDuration ω : ℝ)) m (dymLuksChainLaw n (by omega) r) := by
  rw [eulerDeriv_dymLuksPGF_one_eq_moment hn r m, moment_def, moment_def,
    ← dymLuksChainLaw_map_dymLuksDuration hn r]
  have hf : AEStronglyMeasurable (fun k : ℕ ↦ (k : ℝ) ^ m)
      ((dymLuksChainLaw n (by omega) r).map dymLuksDuration) :=
    (measurable_of_countable _).aestronglyMeasurable
  symm
  simpa [Pi.pow_apply] using
    (integral_map measurable_dymLuksDuration.aemeasurable hf).symm

/-- Expected duration `M_n(r)` of the Dym–Luks game with `n` cells and `r` initial balls, defined
by the exact first-step linear recurrence. -/
noncomputable def dymLuksMean (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    (1 + ∑ t ∈ (Finset.Icc 1 (r + 1)).attach,
        dymLuksProbReal n (r + 1) t.1 * dymLuksMean n (r + 1 - t.1)) /
      (1 - dymLuksProbReal n (r + 1) 0)
termination_by r => r
decreasing_by
  have ht := (Finset.mem_Icc.mp t.2).1
  omega

/-- At `r = 0` balls, the expected duration is `0`. -/
@[simp]
theorem dymLuksMean_zero (n : ℕ) : dymLuksMean n 0 = 0 := by
  rw [dymLuksMean]

/-- Defining recurrence for `dymLuksMean n (r + 1)`. -/
theorem dymLuksMean_succ (n r : ℕ) :
    dymLuksMean n (r + 1) =
      (1 + ∑ t ∈ Finset.Icc 1 (r + 1),
          dymLuksProbReal n (r + 1) t * dymLuksMean n (r + 1 - t)) /
        (1 - dymLuksProbReal n (r + 1) 0) := by
  conv_lhs => rw [dymLuksMean]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 (r + 1)) fun t ↦
    dymLuksProbReal n (r + 1) t * dymLuksMean n (r + 1 - t)

/-- Defining recurrence for `dymLuksMean n r` when `r ≥ 1`. -/
theorem dymLuksMean_pos (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    dymLuksMean n r =
      (1 + ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksMean n (r - t)) /
        (1 - dymLuksProbReal n r 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact dymLuksMean_succ n k

/-- Cleared-denominator recurrence for `dymLuksMean n r` when `1 - P_{r, r}(n) ≠ 0`. -/
theorem dymLuksMean_mul_one_sub (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (h0 : 1 - dymLuksProbReal n r 0 ≠ 0) :
    (1 - dymLuksProbReal n r 0) * dymLuksMean n r =
      1 + ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksMean n (r - t) := by
  rw [dymLuksMean_pos n hr, mul_div_cancel₀ _ h0]

/-- General derivative identity `M_n(r) = F'_{r, n}(1)` whenever `1 ≤ n` and `P_{s, s}(n) < 1`
for all `1 ≤ s ≤ r`. -/
theorem dymLuksMean_eq_deriv_dymLuksPGF_one_of_lt {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (hstay : ∀ s ∈ Finset.Icc 1 r, dymLuksProbReal n s 0 < 1) :
    dymLuksMean n r = deriv (dymLuksPGF n r) 1 := by
  have hpgf_one : ∀ m ≤ r, dymLuksPGF n m 1 = 1 := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact dymLuksPGF_zero n 1
      · rw [dymLuksPGF_pos n hm_pos 1]
        have hsum_one :
            ∑ t ∈ Finset.Icc 1 m, dymLuksProbReal n m t * dymLuksPGF n (m - t) 1 =
              1 - dymLuksProbReal n m 0 := by
          have hcongr : ∀ t ∈ Finset.Icc 1 m,
              dymLuksProbReal n m t * dymLuksPGF n (m - t) 1 = dymLuksProbReal n m t := by
            intro t ht
            have ht1 := (Finset.mem_Icc.mp ht).1
            rw [ihm (m - t) (by omega) (by omega), mul_one]
          rw [Finset.sum_congr rfl hcongr]
          have htot := sum_dymLuksProbReal hn m
          rw [sum_range_succ_eq_zero_add_Icc'] at htot
          linarith
        rw [hsum_one, mul_one]
        have hlt := hstay m (Finset.mem_Icc.mpr ⟨hm_pos, hm⟩)
        exact div_mul_cancel₀ 1 (by linarith)
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : dymLuksPGF n 0 = fun _ ↦ (1 : ℝ) := funext (dymLuksPGF_zero n)
      rw [dymLuksMean_zero, h0, deriv_const]
    · have hr0_lt : dymLuksProbReal n r 0 < 1 := hstay r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
      have hden_ne : 1 - dymLuksProbReal n r 0 ≠ 0 := by linarith
      have hdiff_r : DifferentiableAt ℝ (dymLuksPGF n r) 1 :=
        (contDiffAt_dymLuksPGF n r fun s hs ↦ by
          have := hstay s hs; linarith).differentiableAt (by simp)
      have hden_ev : ∀ᶠ x in 𝓝 (1 : ℝ), 1 - dymLuksProbReal n r 0 * x ≠ 0 :=
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne
          (by simpa using hden_ne))
      have hev_eq : (fun x : ℝ ↦ (1 - dymLuksProbReal n r 0 * x) * dymLuksPGF n r x) =ᶠ[𝓝 1]
          fun x : ℝ ↦ x * ∑ t ∈ Finset.Icc 1 r,
            dymLuksProbReal n r t * dymLuksPGF n (r - t) x := by
        filter_upwards [hden_ev] with x hx
        exact dymLuksPGF_mul_one_sub n hr hx
      have hlhs : HasDerivAt
          (fun x : ℝ ↦ (1 - dymLuksProbReal n r 0 * x) * dymLuksPGF n r x)
          ((-dymLuksProbReal n r 0) * dymLuksPGF n r 1 +
            (1 - dymLuksProbReal n r 0 * 1) * deriv (dymLuksPGF n r) 1) 1 := by
        have hlin_d : HasDerivAt (fun x : ℝ ↦ 1 - dymLuksProbReal n r 0 * x)
            (-dymLuksProbReal n r 0) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (dymLuksProbReal n r 0)).const_sub 1
        exact hlin_d.mul hdiff_r.hasDerivAt
      have hsum_d : HasDerivAt
          (fun x : ℝ ↦ ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x)
          (∑ t ∈ Finset.Icc 1 r,
            dymLuksProbReal n r t * deriv (dymLuksPGF n (r - t)) 1) 1 := by
        refine HasDerivAt.fun_sum fun t _ ↦ ?_
        have hdiff_sub : DifferentiableAt ℝ (dymLuksPGF n (r - t)) 1 :=
          (contDiffAt_dymLuksPGF n (r - t) fun s hs ↦ by
            have := hstay s (Finset.Icc_subset_Icc_right (Nat.sub_le r t) hs)
            linarith).differentiableAt (by simp)
        exact hdiff_sub.hasDerivAt.const_mul (dymLuksProbReal n r t)
      have hrhs : HasDerivAt
          (fun x : ℝ ↦ x * ∑ t ∈ Finset.Icc 1 r,
            dymLuksProbReal n r t * dymLuksPGF n (r - t) x)
          (1 * (∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) 1) +
            (1 : ℝ) * ∑ t ∈ Finset.Icc 1 r,
              dymLuksProbReal n r t * deriv (dymLuksPGF n (r - t)) 1) 1 :=
        (hasDerivAt_id (1 : ℝ)).mul hsum_d
      have hderiv_eq : (-dymLuksProbReal n r 0) * dymLuksPGF n r 1 +
            (1 - dymLuksProbReal n r 0 * 1) * deriv (dymLuksPGF n r) 1 =
          1 * (∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) 1) +
            (1 : ℝ) * ∑ t ∈ Finset.Icc 1 r,
              dymLuksProbReal n r t * deriv (dymLuksPGF n (r - t)) 1 :=
        hlhs.deriv.symm.trans (hev_eq.deriv_eq.trans hrhs.deriv)
      have hsum_val :
          ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) 1 =
            1 - dymLuksProbReal n r 0 := by
        have hcongr : ∀ t ∈ Finset.Icc 1 r,
            dymLuksProbReal n r t * dymLuksPGF n (r - t) 1 = dymLuksProbReal n r t := by
          intro t _
          rw [hpgf_one (r - t) (Nat.sub_le r t), mul_one]
        rw [Finset.sum_congr rfl hcongr]
        have htot := sum_dymLuksProbReal hn r
        rw [sum_range_succ_eq_zero_add_Icc'] at htot
        linarith
      have hsum_ih :
          ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * deriv (dymLuksPGF n (r - t)) 1 =
            ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksMean n (r - t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht1 := (Finset.mem_Icc.mp ht).1
        have hsub_one : ∀ m ≤ r - t, dymLuksPGF n m 1 = 1 :=
          fun m hm ↦ hpgf_one m (le_trans hm (Nat.sub_le r t))
        rw [ih (r - t) (by omega)
          (fun s hs ↦ hstay s (Finset.Icc_subset_Icc_right (Nat.sub_le r t) hs)) hsub_one]
      rw [hpgf_one r le_rfl, hsum_val, hsum_ih] at hderiv_eq
      rw [dymLuksMean_pos n hr, div_eq_iff hden_ne]
      linarith

/-- For `n ≥ 2` cells, `dymLuksMean n r = deriv (dymLuksPGF n r) 1`. -/
theorem dymLuksMean_eq_deriv_dymLuksPGF_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMean n r = deriv (dymLuksPGF n r) 1 :=
  dymLuksMean_eq_deriv_dymLuksPGF_one_of_lt (by omega) r fun _ hs ↦
    dymLuksProbReal_zero_lt_one hn (Finset.mem_Icc.mp hs).1

/-- For `n ≥ 2` cells, `dymLuksMean n r = eulerDeriv 1 (dymLuksPGF n r) 1`. -/
theorem dymLuksMean_eq_eulerDeriv_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMean n r = eulerDeriv 1 (dymLuksPGF n r) 1 := by
  rw [eulerDeriv_one_at_one, dymLuksMean_eq_deriv_dymLuksPGF_one hn r]

/-- For `n ≥ 2` cells, `dymLuksMean n r` equals the first moment `𝔼[X_{n, r}]` under
`dymLuksDurationMeasure`. -/
theorem dymLuksMean_eq_moment {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMean n r = moment (fun k : ℕ ↦ (k : ℝ)) 1 (dymLuksDurationMeasure n hn r) := by
  rw [dymLuksMean_eq_eulerDeriv_one hn r, eulerDeriv_dymLuksPGF_one_eq_moment hn r 1]

/-- Integral formulation `dymLuksMean n r = ∫ k, (k : ℝ) ∂dymLuksDurationMeasure n hn r`. -/
theorem dymLuksMean_eq_integral {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMean n r = ∫ k : ℕ, (k : ℝ) ∂dymLuksDurationMeasure n hn r := by
  rw [dymLuksMean_eq_moment hn r, moment_one]

/-- Path-space expectation identification: `dymLuksMean n r` equals the expected hitting time
`∫ ω, (dymLuksDuration ω : ℝ) ∂dymLuksChainLaw n (by omega) r`. -/
theorem dymLuksMean_eq_chain_integral {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMean n r = ∫ ω, (dymLuksDuration ω : ℝ) ∂dymLuksChainLaw n (by omega) r := by
  rw [dymLuksMean_eq_eulerDeriv_one hn r, eulerDeriv_dymLuksPGF_one_eq_chain_moment hn r 1,
    moment_one]

/-- Degenerate `n = 1, r = 1` derivative identity `dymLuksMean 1 1 = deriv (dymLuksPGF 1 1) 1`. -/
theorem dymLuksMean_one_one_eq_deriv : dymLuksMean 1 1 = deriv (dymLuksPGF 1 1) 1 :=
  dymLuksMean_eq_deriv_dymLuksPGF_one_of_lt le_rfl 1 fun s hs ↦ by
    have hs1 : s = 1 := by rw [Finset.mem_Icc] at hs; omega
    subst hs1
    rw [dymLuksProbReal_one_zero]
    norm_num

/-- `m`-th central moment (moment about the mean) `𝔼[(X_{n, r} - M_n(r))^m]` of the duration. -/
noncomputable def dymLuksCentralMoment (n : ℕ) (hn : 2 ≤ n) (r m : ℕ) : ℝ :=
  centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r)

theorem dymLuksCentralMoment_def (n : ℕ) (hn : 2 ≤ n) :
    dymLuksCentralMoment n hn =
      fun r m ↦ centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) := by
  rfl

@[simp]
theorem dymLuksCentralMoment_apply (n : ℕ) (hn : 2 ≤ n) (r m : ℕ) :
    dymLuksCentralMoment n hn r m =
      centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) := by
  rfl

/-- Variance `Var_n(r)` of the game duration `X_{n, r}`. -/
noncomputable def dymLuksVariance (n : ℕ) (hn : 2 ≤ n) (r : ℕ) : ℝ :=
  variance (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r)

theorem dymLuksVariance_def (n : ℕ) (hn : 2 ≤ n) :
    dymLuksVariance n hn =
      fun r ↦ variance (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r) := by
  rfl

@[simp]
theorem dymLuksVariance_apply (n : ℕ) (hn : 2 ≤ n) (r : ℕ) :
    dymLuksVariance n hn r = variance (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r) := by
  rfl

/-- The second moment about the mean equals the variance. -/
theorem centralMoment_two_dymLuksDurationMeasure {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    centralMoment (fun k : ℕ ↦ (k : ℝ)) 2 (dymLuksDurationMeasure n hn r) =
      variance (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r) :=
  centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable

/-- `dymLuksCentralMoment` at order `2` equals `dymLuksVariance`. -/
theorem dymLuksCentralMoment_two {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksCentralMoment n hn r 2 = dymLuksVariance n hn r :=
  centralMoment_two_dymLuksDurationMeasure hn r

private lemma integrable_finset_sum_fun' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_fun' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Binomial expansion expressing the `m`-th central moment in terms of `dymLuksMean` and the raw
Euler-derivative moments `(x d/dx)^j F_{r, n}(1)`. -/
theorem centralMoment_dymLuksDurationMeasure_eq_sum_eulerDeriv {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (-dymLuksMean n r) ^ (m - j) *
          eulerDeriv j (dymLuksPGF n r) 1 := by
  let μ := dymLuksDurationMeasure n hn r
  have hmean : (∫ k : ℕ, (k : ℝ) ∂μ) = dymLuksMean n r := (dymLuksMean_eq_integral hn r).symm
  change (∫ k : ℕ, ((k : ℝ) - ∫ x : ℕ, (x : ℝ) ∂μ) ^ m ∂μ) = _
  rw [hmean]
  have hexpand : (fun k : ℕ ↦ ((k : ℝ) - dymLuksMean n r) ^ m) =
      fun k : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (-dymLuksMean n r) ^ (m - j)) * (k : ℝ) ^ j := by
    ext k
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, integral_finset_sum_fun' (Finset.range (m + 1)) fun j _ ↦
    (integrable_pow_dymLuksDurationMeasure hn r j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, eulerDeriv_dymLuksPGF_one_eq_moment hn r j, moment_def]
  rfl

/-- Variance formula `Var_n(r) = (x d/dx)^2 F_{r, n}(1) - M_n(r)^2`. -/
theorem variance_dymLuksDurationMeasure_eq_eulerDeriv {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    variance (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r) =
      eulerDeriv 2 (dymLuksPGF n r) 1 - (dymLuksMean n r) ^ 2 := by
  rw [variance_eq_sub (memLp_two_dymLuksDurationMeasure hn r), ← dymLuksMean_eq_integral hn r,
    eulerDeriv_dymLuksPGF_one_eq_moment hn r 2, moment_def]

/-- Scaled central moment `m_i / m_2^{i / 2}` of the game duration. -/
noncomputable def dymLuksScaledCentralMoment (n : ℕ) (hn : 2 ≤ n) (r m : ℕ) : ℝ :=
  centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) /
    (centralMoment (fun k : ℕ ↦ (k : ℝ)) 2 (dymLuksDurationMeasure n hn r)) ^ ((m : ℝ) / 2)

theorem dymLuksScaledCentralMoment_def (n : ℕ) (hn : 2 ≤ n) :
    dymLuksScaledCentralMoment n hn = fun r m ↦
      centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) /
        (centralMoment (fun k : ℕ ↦ (k : ℝ)) 2 (dymLuksDurationMeasure n hn r)) ^
          ((m : ℝ) / 2) := by
  rfl

@[simp]
theorem dymLuksScaledCentralMoment_apply (n : ℕ) (hn : 2 ≤ n) (r m : ℕ) :
    dymLuksScaledCentralMoment n hn r m =
      centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) /
        (centralMoment (fun k : ℕ ↦ (k : ℝ)) 2 (dymLuksDurationMeasure n hn r)) ^
          ((m : ℝ) / 2) := by
  rfl

/-- Rewrite of `dymLuksScaledCentralMoment` with `variance` in the denominator. -/
theorem dymLuksScaledCentralMoment_eq_div_variance {n : ℕ} (hn : 2 ≤ n) (r m : ℕ) :
    dymLuksScaledCentralMoment n hn r m =
      centralMoment (fun k : ℕ ↦ (k : ℝ)) m (dymLuksDurationMeasure n hn r) /
        (variance (fun k : ℕ ↦ (k : ℝ)) (dymLuksDurationMeasure n hn r)) ^ ((m : ℝ) / 2) := by
  rw [dymLuksScaledCentralMoment_apply, centralMoment_two_dymLuksDurationMeasure hn r]

/-! ### Section 3: Closed-form expectations `M_n(1), ..., M_n(5)` and limit as `n → ∞` -/

private lemma clear_mean_div {a b c d e : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (a * c * e) * ((b / a) * (d / c)) = b * d * e := by
  field_simp [ha, hc]

/-- Closed-form expected duration `M_n(1) = 1` for `n ≥ 1`. -/
theorem dymLuksMean_one {n : ℕ} (hn : 1 ≤ n) : dymLuksMean n 1 = 1 := by
  rw [dymLuksMean_pos n le_rfl, Finset.Icc_self, Finset.sum_singleton,
    dymLuksProbReal_one_zero, dymLuksProbReal_one_one hn, dymLuksMean_zero]
  ring

/-- Closed-form expected duration `M_n(2) = n / (n - 1)` for `n ≥ 2`. -/
theorem dymLuksMean_two {n : ℕ} (hn : 2 ≤ n) :
    dymLuksMean n 2 = (n : ℝ) / ((n : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hd : (n : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : 1 - dymLuksProbReal n 2 0 = ((n : ℝ) - 1) / (n : ℝ) := by
    rw [dymLuksProbReal_two_zero hn1]; field_simp [hn0]
  have hrec := dymLuksMean_mul_one_sub n (by decide : 1 ≤ 2) (hp0 ▸ div_ne_zero hd hn0)
  rw [hp0, sum_Icc_one_two', dymLuksProbReal_two_one, dymLuksProbReal_two_two hn1,
    dymLuksMean_one hn1, dymLuksMean_zero] at hrec
  rw [eq_div_iff hd]
  have hscaled := congrArg ((n : ℝ) * ·) hrec
  have hlhs : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ) * dymLuksMean n 2) =
      dymLuksMean n 2 * ((n : ℝ) - 1) := by field_simp [hn0]
  linarith

/-- Closed-form expected duration `M_n(3) = n (n + 3) / (n^2 - 1)` for `n ≥ 2`. -/
theorem dymLuksMean_three {n : ℕ} (hn : 2 ≤ n) :
    dymLuksMean n 3 = (n : ℝ) * ((n : ℝ) + 3) / ((n : ℝ) ^ 2 - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have hd2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hd3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp0 : 1 - dymLuksProbReal n 3 0 = ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by
    rw [dymLuksProbReal_three_zero hn1]; field_simp [hn2]
  have hrec := dymLuksMean_mul_one_sub n (by decide : 1 ≤ 3) (hp0 ▸ div_ne_zero hd3 hn2)
  rw [hp0, sum_Icc_one_three', dymLuksProbReal_three_one hn1, dymLuksProbReal_three_two,
    dymLuksProbReal_three_three hn1, dymLuksMean_two hn, dymLuksMean_one hn1,
    dymLuksMean_zero] at hrec
  rw [eq_div_iff hd3]
  have hscaled := congrArg (((n : ℝ) ^ 2 * ((n : ℝ) - 1)) * ·) hrec
  have hlhs : ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) *
      (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 * dymLuksMean n 3) =
      dymLuksMean n 3 * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) - 1) := by field_simp [hn0]
  have hrhs : ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) *
      (1 + ((3 * (n : ℝ) - 3) / (n : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - 1)) +
        0 * 1 + ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 2 * 0)) =
      (n : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) - 1) := by field_simp [hn0, hd2]; ring
  rw [hlhs, hrhs] at hscaled
  exact mul_right_cancel₀ hd2 hscaled

/-- Closed-form expected duration `M_n(4)` for `n ≥ 2`. -/
theorem dymLuksMean_four {n : ℕ} (hn : 2 ≤ n) :
    dymLuksMean n 4 =
      ((n : ℝ) ^ 2 + 7 * (n : ℝ) - 2) * (n : ℝ) ^ 2 /
        (((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) * ((n : ℝ) + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let m : ℝ := (n : ℝ) - 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn0
  have hd2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hd3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd4_pos : 0 < (n : ℝ) ^ 3 - 3 * (n : ℝ) + 2 := by
    have : (n : ℝ) ^ 3 - 3 * (n : ℝ) + 2 = m ^ 3 + 6 * m ^ 2 + 9 * m + 4 := by dsimp [m]; ring
    rw [this]; positivity
  have hd4 : (n : ℝ) ^ 3 - 3 * (n : ℝ) + 2 ≠ 0 := hd4_pos.ne'
  have hden : ((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) * ((n : ℝ) + 1) ≠ 0 := mul_ne_zero hd4 hnp1
  have hp0 : 1 - dymLuksProbReal n 4 0 = ((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 3 := by
    rw [dymLuksProbReal_four_zero hn1]; field_simp [hn3]; ring
  have hrec := dymLuksMean_mul_one_sub n (by decide : 1 ≤ 4) (hp0 ▸ div_ne_zero hd4 hn3)
  rw [hp0, sum_Icc_one_four', dymLuksProbReal_four_one hn1, dymLuksProbReal_four_two hn1,
    dymLuksProbReal_four_three, dymLuksProbReal_four_four hn1, dymLuksMean_three hn,
    dymLuksMean_two hn, dymLuksMean_one hn1, dymLuksMean_zero] at hrec
  rw [eq_div_iff hden]
  let Q₁ : ℝ := 4 * (n : ℝ) - 4
  let Q₂ : ℝ := 6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 12
  let M₃ : ℝ := (n : ℝ) * ((n : ℝ) + 3)
  change (((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 3) * dymLuksMean n 4 =
    1 + (Q₁ / (n : ℝ) ^ 3 * (M₃ / ((n : ℝ) ^ 2 - 1)) +
      Q₂ / (n : ℝ) ^ 3 * ((n : ℝ) / ((n : ℝ) - 1)) + 0 * 1 +
      ((n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 + 11 * (n : ℝ) - 6) / (n : ℝ) ^ 3 * 0) at hrec
  have hscaled := congrArg (((n : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 1)) * ·) hrec
  have hlhs : ((n : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 1)) *
      ((((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 3) * dymLuksMean n 4) =
      (dymLuksMean n 4 * (((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) * ((n : ℝ) + 1))) *
        ((n : ℝ) - 1) := by
    rw [show ((n : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 1)) *
        ((((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 3) * dymLuksMean n 4) =
      dymLuksMean n 4 * ((n : ℝ) ^ 2 - 1) *
        ((n : ℝ) ^ 3 * (((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 3)) by ring,
      mul_div_cancel₀ _ hn3]
    ring
  have hfac_d3 : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
  have hrhs : ((n : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 1)) *
      (1 + (Q₁ / (n : ℝ) ^ 3 * (M₃ / ((n : ℝ) ^ 2 - 1)) +
        Q₂ / (n : ℝ) ^ 3 * ((n : ℝ) / ((n : ℝ) - 1)) + 0 * 1 +
        ((n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 + 11 * (n : ℝ) - 6) / (n : ℝ) ^ 3 * 0)) =
      (((n : ℝ) ^ 2 + 7 * (n : ℝ) - 2) * (n : ℝ) ^ 2) * ((n : ℝ) - 1) := by
    have t1 := clear_mean_div (b := Q₁) (d := M₃) (e := 1) hn3 hd3
    have t2 := clear_mean_div (b := Q₂) (d := (n : ℝ)) (e := (n : ℝ) + 1) hn3 hd2
    have hcomb : ((n : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 1)) *
        (1 + (Q₁ / (n : ℝ) ^ 3 * (M₃ / ((n : ℝ) ^ 2 - 1)) +
          Q₂ / (n : ℝ) ^ 3 * ((n : ℝ) / ((n : ℝ) - 1)) + 0 * 1 +
          ((n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 + 11 * (n : ℝ) - 6) / (n : ℝ) ^ 3 * 0)) =
        (n : ℝ) ^ 3 * ((n : ℝ) ^ 2 - 1) + Q₁ * M₃ + Q₂ * (n : ℝ) * ((n : ℝ) + 1) := by
      rw [hfac_d3] at t1 ⊢
      linear_combination t1 + t2
    rw [hcomb]
    dsimp [Q₁, Q₂, M₃]
    ring
  rw [hlhs, hrhs] at hscaled
  exact mul_right_cancel₀ hd2 hscaled

/-- Closed-form expected duration `M_n(5)` for `n ≥ 2`. -/
theorem dymLuksMean_five {n : ℕ} (hn : 2 ≤ n) :
    dymLuksMean n 5 =
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 5 + 12 * (n : ℝ) ^ 4 - 6 * (n : ℝ) ^ 3 +
          48 * (n : ℝ) ^ 2 - 125 * (n : ℝ) + 10) /
        (((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) * ((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let m : ℝ := (n : ℝ) - 2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn4 : (n : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hn0
  have hd2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hd3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hquad_pos : 0 < (n : ℝ) ^ 2 + (n : ℝ) - 2 := by
    have : (n : ℝ) ^ 2 + (n : ℝ) - 2 = m ^ 2 + 5 * m + 4 := by dsimp [m]; ring
    rw [this]; positivity
  have hd4_pos : 0 < (n : ℝ) ^ 3 - 3 * (n : ℝ) + 2 := by
    have : (n : ℝ) ^ 3 - 3 * (n : ℝ) + 2 = m ^ 3 + 6 * m ^ 2 + 9 * m + 4 := by dsimp [m]; ring
    rw [this]; positivity
  have hd5_pos : 0 < (n : ℝ) ^ 4 - 10 * (n : ℝ) + 9 := by
    have : (n : ℝ) ^ 4 - 10 * (n : ℝ) + 9 =
        m ^ 4 + 8 * m ^ 3 + 24 * m ^ 2 + 22 * m + 5 := by dsimp [m]; ring
    rw [this]; positivity
  have hd4 : (n : ℝ) ^ 3 - 3 * (n : ℝ) + 2 ≠ 0 := hd4_pos.ne'
  have hd5 : (n : ℝ) ^ 4 - 10 * (n : ℝ) + 9 ≠ 0 := hd5_pos.ne'
  have hden4 : ((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) * ((n : ℝ) + 1) ≠ 0 := mul_ne_zero hd4 hnp1
  have hden5 : ((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) * ((n : ℝ) ^ 2 + (n : ℝ) - 2) *
      ((n : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd5 hquad_pos.ne') hnp1
  have hp0 : 1 - dymLuksProbReal n 5 0 = ((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) / (n : ℝ) ^ 4 := by
    rw [dymLuksProbReal_five_zero hn1]; field_simp [hn4]; ring
  have hrec := dymLuksMean_mul_one_sub n (by decide : 1 ≤ 5) (hp0 ▸ div_ne_zero hd5 hn4)
  rw [hp0, sum_Icc_one_five', dymLuksProbReal_five_one hn1, dymLuksProbReal_five_two hn1,
    dymLuksProbReal_five_three hn1, dymLuksProbReal_five_four, dymLuksProbReal_five_five hn1,
    dymLuksMean_four hn, dymLuksMean_three hn, dymLuksMean_two hn, dymLuksMean_one hn1,
    dymLuksMean_zero] at hrec
  rw [eq_div_iff hden5]
  let D₄ : ℝ := ((n : ℝ) ^ 3 - 3 * (n : ℝ) + 2) * ((n : ℝ) + 1)
  let Q₁ : ℝ := 15 * (n : ℝ) ^ 2 - 40 * (n : ℝ) + 25
  let Q₂ : ℝ := 10 * (n : ℝ) ^ 2 - 30 * (n : ℝ) + 20
  let Q₃ : ℝ := 10 * (n : ℝ) ^ 3 - 60 * (n : ℝ) ^ 2 + 110 * (n : ℝ) - 60
  let Q₅ : ℝ := (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 35 * (n : ℝ) ^ 2 - 50 * (n : ℝ) + 24
  let M₄ : ℝ := ((n : ℝ) ^ 2 + 7 * (n : ℝ) - 2) * (n : ℝ) ^ 2
  let M₃ : ℝ := (n : ℝ) * ((n : ℝ) + 3)
  change (((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) / (n : ℝ) ^ 4) * dymLuksMean n 5 =
    1 + (Q₁ / (n : ℝ) ^ 4 * (M₄ / D₄) + Q₂ / (n : ℝ) ^ 4 * (M₃ / ((n : ℝ) ^ 2 - 1)) +
      Q₃ / (n : ℝ) ^ 4 * ((n : ℝ) / ((n : ℝ) - 1)) + 0 * 1 + Q₅ / (n : ℝ) ^ 4 * 0) at hrec
  have hscaled := congrArg (((n : ℝ) ^ 4 * D₄) * ·) hrec
  have hlhs : ((n : ℝ) ^ 4 * D₄) *
      ((((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) / (n : ℝ) ^ 4) * dymLuksMean n 5) =
      (dymLuksMean n 5 * (((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) *
        ((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1))) * ((n : ℝ) - 1) := by
    rw [show ((n : ℝ) ^ 4 * D₄) *
        ((((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) / (n : ℝ) ^ 4) * dymLuksMean n 5) =
      dymLuksMean n 5 * D₄ * ((n : ℝ) ^ 4 * (((n : ℝ) ^ 4 - 10 * (n : ℝ) + 9) / (n : ℝ) ^ 4))
        by ring, mul_div_cancel₀ _ hn4]
    dsimp [D₄]; ring
  have hD4_eq3 : D₄ = ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 + (n : ℝ) - 2) := by dsimp [D₄]; ring
  have hD4_eq2 : D₄ = ((n : ℝ) - 1) * (((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1)) := by
    dsimp [D₄]; ring
  have hrhs : ((n : ℝ) ^ 4 * D₄) *
      (1 + (Q₁ / (n : ℝ) ^ 4 * (M₄ / D₄) + Q₂ / (n : ℝ) ^ 4 * (M₃ / ((n : ℝ) ^ 2 - 1)) +
        Q₃ / (n : ℝ) ^ 4 * ((n : ℝ) / ((n : ℝ) - 1)) + 0 * 1 + Q₅ / (n : ℝ) ^ 4 * 0)) =
      ((n : ℝ) ^ 2 * ((n : ℝ) ^ 5 + 12 * (n : ℝ) ^ 4 - 6 * (n : ℝ) ^ 3 +
        48 * (n : ℝ) ^ 2 - 125 * (n : ℝ) + 10)) * ((n : ℝ) - 1) := by
    have t1 := clear_mean_div (b := Q₁) (d := M₄) (e := 1) hn4 hden4
    have t2 := clear_mean_div (b := Q₂) (d := M₃) (e := (n : ℝ) ^ 2 + (n : ℝ) - 2) hn4 hd3
    have t3 := clear_mean_div (b := Q₃) (d := (n : ℝ))
      (e := ((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1)) hn4 hd2
    have h2' : ((n : ℝ) ^ 4 * D₄) * ((Q₂ / (n : ℝ) ^ 4) * (M₃ / ((n : ℝ) ^ 2 - 1))) =
        Q₂ * M₃ * ((n : ℝ) ^ 2 + (n : ℝ) - 2) := by
      have hassoc : ((n : ℝ) ^ 4 * D₄) * ((Q₂ / (n : ℝ) ^ 4) * (M₃ / ((n : ℝ) ^ 2 - 1))) =
          ((n : ℝ) ^ 4 * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 + (n : ℝ) - 2)) *
            ((Q₂ / (n : ℝ) ^ 4) * (M₃ / ((n : ℝ) ^ 2 - 1))) := by rw [hD4_eq3]; ring
      rw [hassoc]; exact t2
    have h3' : ((n : ℝ) ^ 4 * D₄) * ((Q₃ / (n : ℝ) ^ 4) * ((n : ℝ) / ((n : ℝ) - 1))) =
        Q₃ * (n : ℝ) * (((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1)) := by
      have hassoc : ((n : ℝ) ^ 4 * D₄) * ((Q₃ / (n : ℝ) ^ 4) * ((n : ℝ) / ((n : ℝ) - 1))) =
          ((n : ℝ) ^ 4 * ((n : ℝ) - 1) * (((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1))) *
            ((Q₃ / (n : ℝ) ^ 4) * ((n : ℝ) / ((n : ℝ) - 1))) := by rw [hD4_eq2]; ring
      rw [hassoc]; exact t3
    have hcomb : ((n : ℝ) ^ 4 * D₄) *
        (1 + (Q₁ / (n : ℝ) ^ 4 * (M₄ / D₄) + Q₂ / (n : ℝ) ^ 4 * (M₃ / ((n : ℝ) ^ 2 - 1)) +
          Q₃ / (n : ℝ) ^ 4 * ((n : ℝ) / ((n : ℝ) - 1)) + 0 * 1 + Q₅ / (n : ℝ) ^ 4 * 0)) =
        (n : ℝ) ^ 4 * D₄ + Q₁ * M₄ + Q₂ * M₃ * ((n : ℝ) ^ 2 + (n : ℝ) - 2) +
          Q₃ * (n : ℝ) * (((n : ℝ) ^ 2 + (n : ℝ) - 2) * ((n : ℝ) + 1)) := by
      linear_combination t1 + h2' + h3'
    rw [hcomb]
    dsimp [D₄, Q₁, Q₂, Q₃, M₄, M₃]
    ring
  rw [hlhs, hrhs] at hscaled
  exact mul_right_cancel₀ hd2 hscaled

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    have h := (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rwa [one_mul] at h

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rwa [add_zero] at h

/-- Exact product formula `P_{r, 0}(n) = ∏_{k = 0}^{r - 1} (1 - k / n)` for capturing all `r`
balls in one round when `n ≥ 1`. -/
theorem dymLuksProbReal_self_eq_prod {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    dymLuksProbReal n r r = ∏ k ∈ Finset.range r, (1 - (k : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [dymLuksProbReal_apply, dymLuksProb_eq_sum_Icc_balls, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
  push_cast
  have hpow : ((n : ℝ) ^ r) = ∏ _k ∈ Finset.range r, (n : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  field_simp [hn0]

/-- As `n → ∞` for fixed `r`, the probability `P_{r, 0}(n)` that all `r` balls land in distinct
cells tends to `1`. -/
theorem tendsto_dymLuksProbReal_self_atTop (r : ℕ) :
    Tendsto (fun n : ℕ ↦ dymLuksProbReal n r r) atTop (𝓝 1) := by
  have hev : (fun n : ℕ ↦ dymLuksProbReal n r r) =ᶠ[atTop]
      fun n : ℕ ↦ ∏ k ∈ Finset.range r, (1 - (k : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact dymLuksProbReal_self_eq_prod hn r
  rw [tendsto_congr' hev]
  refine tendsto_finset_prod_one (Finset.range r) fun k _ ↦ ?_
  have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  rwa [sub_zero] at hsub

/-- As `n → ∞` for fixed `r` and `t < r`, `P_{r, r - t}(n) = dymLuksProbReal n r t → 0`. -/
theorem tendsto_dymLuksProbReal_atTop_zero {r t : ℕ} (ht : t < r) :
    Tendsto (fun n : ℕ ↦ dymLuksProbReal n r t) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ 1 - dymLuksProbReal n r r) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_dymLuksProbReal_self_atTop r)
    rwa [sub_self] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ dymLuksProbReal_nonneg n r t) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have htot := sum_dymLuksProbReal hn r
  rw [Finset.sum_range_succ] at htot
  have hle : dymLuksProbReal n r t ≤ ∑ s ∈ Finset.range r, dymLuksProbReal n r s :=
    Finset.single_le_sum (fun s _ ↦ dymLuksProbReal_nonneg n r s) (Finset.mem_range.mpr ht)
  linarith

/-- **Asymptotic expectation for fixed ball count**: for every fixed `r ≥ 1`,
`lim_{n → ∞} M_n(r) = 1`. -/
theorem tendsto_dymLuksMean_atTop {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ dymLuksMean n r) atTop (𝓝 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    have heq : ∀ n : ℕ, dymLuksMean n r =
        (1 + ∑ t ∈ Finset.Icc 1 (r - 1), dymLuksProbReal n r t * dymLuksMean n (r - t)) /
          (1 - dymLuksProbReal n r 0) := by
      intro n
      rw [dymLuksMean_pos n hr]
      congr 2
      have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, dymLuksMean_zero, mul_zero,
        zero_add]
    simp_rw [heq]
    have hsum_zero : Tendsto
        (fun n : ℕ ↦ ∑ t ∈ Finset.Icc 1 (r - 1), dymLuksProbReal n r t * dymLuksMean n (r - t))
        atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.Icc 1 (r - 1)) fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      have ht_lt : t < r := by omega
      have hsub_pos : 1 ≤ r - t := by omega
      have hsub_lt : r - t < r := by omega
      have hmul := (tendsto_dymLuksProbReal_atTop_zero ht_lt).mul (ih (r - t) hsub_lt hsub_pos)
      rwa [zero_mul] at hmul
    have hnum : Tendsto
        (fun n : ℕ ↦ 1 + ∑ t ∈ Finset.Icc 1 (r - 1),
          dymLuksProbReal n r t * dymLuksMean n (r - t))
        atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsum_zero
      rwa [add_zero] at h
    have hden : Tendsto (fun n : ℕ ↦ 1 - dymLuksProbReal n r 0) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_dymLuksProbReal_atTop_zero hr)
      rwa [sub_zero] at h
    have hquot := hnum.div hden one_ne_zero
    rwa [div_one] at hquot

end Papers.arxiv_2301_05633
