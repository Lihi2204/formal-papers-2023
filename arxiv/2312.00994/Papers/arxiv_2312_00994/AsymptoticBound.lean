module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Bisain, Alan Edelman, and John Urschel,
   "A New Upper Bound For the Growth Factor in Gaussian Elimination with Complete Pivoting",
   arXiv:2312.00994, https://arxiv.org/abs/2312.00994 (DOI: https://doi.org/10.1112/blms.70034).
   Original paper copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_00994.WilkinsonLP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Bound for the Improved Linear Program

This module formalizes the continuous duality analysis and asymptotic upper bound for the improved
linear program of complete-pivoting growth factors in Gaussian elimination.

## Main declarations

- `improvedAlpha`, `improvedBeta`, `lpInterpFun`, `lpAvgFun`:
  the asymptotic exponent constants `α = 1 / (2 * (2 + (2 - √2) * log 2))`, `β = 41 / 100`,
  the piecewise-constant interpolation `f(t) = q(⌈t⌉) - q(1)`, and its running average
  `F(x) = (1 / x) * ∫ t in 0..x, f(t)`.
- `intervalIntegrable_lpInterpFun`, `lpAvgFun_eq_of_pos`,
  `lpAvgFun_natCast`, `continuousOn_lpAvgFun`: integrability, explicit piecewise
  evaluation, integer-point reduction, and continuity on `(0, ∞)` of `lpAvgFun`.
- `lpAvgFun_ceil_le_of_isImprovedLPFeasible`: finite-`n` continuous relaxation inequality
  relating `F(⌈x⌉)` to `f(√2 * x)` and `f(x)`.
- `lpAvgFun_gt_of_mem_Ioc_base`: base case bound `F(x) > -α * (log x)^2 - β * log x` on
  `(100, min 1700 n]`.
- `lpAvgFun_gt_of_mem_Ioc`, `claim_of_forall_isImprovedLPFeasible`: inductive duality
  proof of `F(x) > -α * (log x)^2 - β * log x` for finite `n` on `(100, n]` and for infinite
  feasible sequences on `(100, ∞)`.
- `improvedLP_diff_le_of_le_first`: objective upper bound
  `q 1 - q n ≤ α * (log n)^2 + (β + 1 / 2) * log n` for every feasible point of the improved LP
  with `q k ≤ q 1` for `1 ≤ k ≤ n`.

## Source correspondence

- `main.tex`:
  - Section 4 (`sec:lpbound`): `improvedAlpha`, `improvedBeta`,
    `improvedLP_diff_le_of_le_first`
  - Section 4.2 (`ineq:f`, `claim`): `lpInterpFun`, `lpAvgFun`,
    `lpAvgFun_ceil_le_of_isImprovedLPFeasible`, `claim_of_forall_isImprovedLPFeasible`
  - Section 4.3 (Base Case): `lpAvgFun_eq_of_pos`, `lpAvgFun_gt_of_mem_Ioc_base`
  - Section 4.4 (Inductive Step): `lpAvgFun_gt_of_mem_Ioc`
-/

public section

namespace Papers.arxiv_2312_00994

/-! ### Constants, Interpolation, and Averaging Function -/

/-- The leading asymptotic exponent constant `α = 1 / (2 * (2 + (2 - √2) * log 2))`. -/
noncomputable def improvedAlpha : ℝ :=
  1 / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2))

/-- The subleading logarithmic constant `β = 41 / 100`. -/
noncomputable def improvedBeta : ℝ :=
  (41 : ℝ) / 100

/-- Piecewise-constant continuous interpolation `f(t) = q(⌈t⌉) - q(1)` of a sequence `q`. -/
noncomputable def lpInterpFun (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  q (Nat.ceil t) - q 1

/-- Continuous geometric-mean average `F(x) = (1 / x) * ∫ t in 0..x, (q(⌈t⌉) - q(1))`. -/
noncomputable def lpAvgFun (q : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 / x) * ∫ t in (0 : ℝ)..x, lpInterpFun q t

theorem improvedAlpha_def :
    improvedAlpha = 1 / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2)) := by rfl

theorem improvedBeta_def : improvedBeta = (41 : ℝ) / 100 := by rfl

theorem lpInterpFun_def (q : ℕ → ℝ) (t : ℝ) :
    lpInterpFun q t = q (Nat.ceil t) - q 1 := by rfl

theorem lpAvgFun_def (q : ℕ → ℝ) (x : ℝ) :
    lpAvgFun q x = (1 / x) * ∫ t in (0 : ℝ)..x, lpInterpFun q t := by rfl

/-! ### Piecewise-Constant Integration Helpers -/

private lemma nat_ceil_eq_of_mem_Ioc {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    Nat.ceil t = k + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
  exact ⟨by simpa using ht.1, ht.2⟩

private lemma intervalIntegrable_comp_ceil_nat (g : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ g (Nat.ceil t)) MeasureTheory.volume (0 : ℝ) (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact (intervalIntegrable_const (c := g (k + 1))).1.congr_fun
      (fun t ht ↦ by simp [nat_ceil_eq_of_mem_Ioc ht]) measurableSet_Ioc

private lemma intervalIntegrable_comp_ceil (g : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ g (Nat.ceil t)) MeasureTheory.volume a b := by
  let m : ℝ := min (min a b) 0
  let N : ℕ := Nat.ceil (max (max a b) 0)
  have hm0 : m ≤ 0 := min_le_right _ _
  have hneg : IntervalIntegrable (fun t : ℝ ↦ g (Nat.ceil t)) MeasureTheory.volume m 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm0]
    exact (intervalIntegrable_const (c := g 0)).1.congr_fun
      (fun t ht ↦ by simp [Nat.ceil_eq_zero.mpr ht.2]) measurableSet_Ioc
  have hfull : IntervalIntegrable (fun t : ℝ ↦ g (Nat.ceil t)) MeasureTheory.volume m (N : ℝ) :=
    hneg.trans (intervalIntegrable_comp_ceil_nat g N)
  refine hfull.mono_set ?_
  have hN : max (max a b) 0 ≤ (N : ℝ) := Nat.le_ceil _
  rw [Set.uIcc_of_le (hm0.trans (Nat.cast_nonneg N))]
  refine Set.uIcc_subset_Icc ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (le_trans (le_max_left a b) (le_max_left _ _)) hN
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (le_trans (le_max_right a b) (le_max_left _ _)) hN

private lemma integral_comp_ceil_nat (g : ℕ → ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..(n : ℝ), g (Nat.ceil t) = ∑ k ∈ Finset.Icc 1 n, g k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_ceil g 0 k) (intervalIntegrable_comp_ceil g k (k + 1 : ℕ)), ih]
    have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (Nat.ceil t) = g (k + 1) := by
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ g (k + 1)) (by
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        rw [Set.uIoc_of_le hle] at ht
        simp [nat_ceil_eq_of_mem_Ioc ht])]
      simp [intervalIntegral.integral_const]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, hIcc, Finset.sum_insert (by simp), add_comm]

private lemma integral_comp_ceil_of_nonneg (g : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, g (Nat.ceil t) =
      (x - (Nat.floor x : ℝ)) * g (Nat.ceil x) + ∑ k ∈ Finset.Icc 1 (Nat.floor x), g k := by
  let m : ℕ := Nat.floor x
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_ceil g 0 m) (intervalIntegrable_comp_ceil g m x),
    integral_comp_ceil_nat g m, add_comm]
  congr 1
  rcases hmx.eq_or_lt with hEq | hLt
  · rw [← hEq]; simp [m]
  · have hceil : Nat.ceil x = m + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
      refine ⟨by simpa using hLt, ?_⟩
      simpa [m, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ g (Nat.ceil x)) (by
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le hmx] at ht
      have htm1 : t ≤ ((m + 1 : ℕ) : ℝ) := ht.2.trans (by
        simpa [m, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le)
      rw [hceil, nat_ceil_eq_of_mem_Ioc ⟨ht.1, htm1⟩])]
    simp [intervalIntegral.integral_const, m]

/-- The piecewise-constant interpolation `lpInterpFun q` is interval integrable everywhere. -/
theorem intervalIntegrable_lpInterpFun (q : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (lpInterpFun q) MeasureTheory.volume a b :=
  intervalIntegrable_comp_ceil (fun k ↦ q k - q 1) a b

/-- Explicit piecewise evaluation of `lpAvgFun q x` for `x > 0`. -/
theorem lpAvgFun_eq_of_pos (q : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    lpAvgFun q x =
      ((x - (Nat.floor x : ℝ)) / x) * (q (Nat.ceil x) - q 1) +
        (1 / x) * ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q k - q 1) := by
  rw [lpAvgFun_def]
  simp_rw [lpInterpFun_def]
  rw [integral_comp_ceil_of_nonneg (fun k ↦ q k - q 1) hx.le]
  ring

/-- Evaluation of `lpAvgFun q` at any natural number `n`. -/
theorem lpAvgFun_natCast (q : ℕ → ℝ) (n : ℕ) :
    lpAvgFun q (n : ℝ) = (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (q k - q 1) := by
  rw [lpAvgFun_def]
  simp_rw [lpInterpFun_def]
  rw [integral_comp_ceil_nat (fun k ↦ q k - q 1) n]

/-- The continuous geometric-mean average `lpAvgFun q` is continuous on `(0, ∞)`. -/
theorem continuousOn_lpAvgFun (q : ℕ → ℝ) : ContinuousOn (lpAvgFun q) (Set.Ioi (0 : ℝ)) := by
  have heq : lpAvgFun q = fun x ↦ (1 / x) * ∫ t in (0 : ℝ)..x, lpInterpFun q t :=
    funext (lpAvgFun_def q)
  have hprim : Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, lpInterpFun q t) :=
    intervalIntegral.continuous_primitive (intervalIntegrable_lpInterpFun q) 0
  have hinv : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) / x) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div continuousOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'
  rw [heq]
  exact hinv.mul hprim.continuousOn

/-! ### Numerical Constants and Calculus Helpers -/

private lemma sqrt_two_gt : (1414213 : ℝ) / 1000000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_lt : Real.sqrt 2 < (1414214 : ℝ) / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma denom_alpha_pos : 0 < 2 + (2 - Real.sqrt 2) * Real.log 2 := by
  nlinarith [sqrt_two_lt, Real.log_two_gt_d9]

private lemma denom_alpha_gt : (2406035 : ℝ) / 1000000 < 2 + (2 - Real.sqrt 2) * Real.log 2 := by
  nlinarith [sqrt_two_lt, Real.log_two_gt_d9]

private lemma denom_alpha_lt : 2 + (2 - Real.sqrt 2) * Real.log 2 < (2406037 : ℝ) / 1000000 := by
  nlinarith [sqrt_two_gt, sqrt_two_lt, Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma improvedAlpha_pos : 0 < improvedAlpha := by
  rw [improvedAlpha_def]; have := denom_alpha_pos; positivity

private lemma improvedAlpha_gt : (2078106 : ℝ) / 10000000 < improvedAlpha := by
  rw [improvedAlpha_def, lt_div_iff₀ (by linarith [denom_alpha_pos])]
  linarith [denom_alpha_lt]

private lemma improvedAlpha_lt : improvedAlpha < (2078108 : ℝ) / 10000000 := by
  rw [improvedAlpha_def, div_lt_iff₀ (by linarith [denom_alpha_pos])]
  linarith [denom_alpha_gt]

private lemma log_eleven_div_four_le :
    Real.log ((11 : ℝ) / 4) ≤ (Real.log 3 + Real.log 5 - Real.log 2 + 1 / 120) / 2 := by
  have h1 : 2 * Real.log ((11 : ℝ) / 4) = Real.log (((11 : ℝ) / 4) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have h2 : ((11 : ℝ) / 4) ^ 2 = (121 / 120) * (3 * 5 / 2) := by norm_num
  have h3 : Real.log ((121 : ℝ) / 120) ≤ 1 / 120 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 121 / 120)
    linarith
  have h4 : Real.log (((121 : ℝ) / 120) * (3 * 5 / 2)) =
      Real.log (121 / 120) + (Real.log 3 + Real.log 5 - Real.log 2) := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  rw [h2, h4] at h1
  linarith

private lemma log_ceil_le_log_add_inv {x : ℝ} (hx : 0 < x) :
    Real.log (Nat.ceil x : ℝ) ≤ Real.log x + 1 / x := by
  have hceil_pos : (0 : ℝ) < Nat.ceil x := lt_of_lt_of_le hx (Nat.le_ceil x)
  have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hdiv : Real.log ((Nat.ceil x : ℝ) / x) ≤ (Nat.ceil x : ℝ) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hceil_pos hx)
  rw [Real.log_div hceil_pos.ne' hx.ne'] at hdiv
  have hfrac : (Nat.ceil x : ℝ) / x - 1 ≤ 1 / x := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx]
    have : (1 / x + 1) * x = x + 1 := by field_simp [hx.ne']; ring
    linarith
  linarith

private lemma antitoneOn_of_hasDerivAt_nonpos' {f : ℝ → ℝ} (f' : ℝ → ℝ) {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ interior s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hneg x hx)

private lemma antitoneOn_log_div_Ici : AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici 9) := by
  refine antitoneOn_of_hasDerivAt_nonpos' (fun t ↦ (1 - Real.log t) / t ^ 2)
    (convex_Ici 9) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    convert (Real.hasDerivAt_log ht0).div (hasDerivAt_id t) ht0 using 1
    · ext x; rfl
    · simp only [id_eq]; field_simp [ht0]
  · rw [interior_Ici] at ht
    have hlog_ge : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
        (le_trans Real.exp_one_lt_three.le (by linarith [Set.mem_Ioi.mp ht]))
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)

private lemma antitoneOn_log_sq_div_Ici :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t) (Set.Ici 9) := by
  refine antitoneOn_of_hasDerivAt_nonpos' (fun t ↦ Real.log t * (2 - Real.log t) / t ^ 2)
    (convex_Ici 9) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hnum : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log t / t) t := by
      convert (Real.hasDerivAt_log ht0).pow 2 using 1; ring
    convert hnum.div (hasDerivAt_id t) ht0 using 1
    · ext x; rfl
    · simp only [id_eq]; field_simp [ht0]
  · rw [interior_Ici] at ht
    have hlog_ge : 2 ≤ Real.log t := by
      rw [← Real.log_exp 2]
      have hexp2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
      exact Real.log_le_log (Real.exp_pos 2) (hexp2.trans (Set.mem_Ioi.mp ht).le)
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg t)

/-! ### Continuous Relaxation Inequality -/

/-- Finite-`n` continuous relaxation inequality: for a feasible point `q` of the
improved LP with `q k ≤ q 1` on `[1, n]` and any `x > 0` whose indices `k = ⌈x⌉` and
`ℓ = ⌈√2 * x⌉ - ⌈x⌉` lie in the LP constraint range, `F(⌈x⌉)` is bounded above by the linearized
combination of `f(√2 * x)` and `f(x)`. -/
theorem lpAvgFun_ceil_le_of_isImprovedLPFeasible {n : ℕ} {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) (hle : ∀ k ∈ Finset.Icc 1 n, q k ≤ q 1)
    {x : ℝ} (hx : 0 < x)
    (hℓ1 : 1 ≤ Nat.ceil (Real.sqrt 2 * x) - Nat.ceil x)
    (hℓk : Nat.ceil (Real.sqrt 2 * x) - Nat.ceil x ≤ Nat.ceil x - 1)
    (hmn : Nat.ceil (Real.sqrt 2 * x) ≤ n) :
    lpAvgFun q (Nat.ceil x : ℝ) ≤
      Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x) +
        (Real.sqrt 2 - 1 - Real.sqrt 2 / x) *
          (Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * x) + lpInterpFun q x) := by
  let k : ℕ := Nat.ceil x
  let m : ℕ := Nat.ceil (Real.sqrt 2 * x)
  let ℓ : ℕ := m - k
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  have hk2 : 2 ≤ k := by omega
  have hkm : k + ℓ = m := Nat.add_sub_cancel' (by omega : k ≤ m)
  have hkn : k ≤ n - 1 := by omega
  have hℓ_mem : ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)) := by
    rw [Finset.mem_Icc]; refine ⟨hℓ1, le_min hℓk (by omega)⟩
  have hk_mem : k ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨hk2, hkn⟩
  have hlp := (isImprovedLPFeasible_def n q).mp hq |>.2 k hk_mem ℓ hℓ_mem
  rw [hkm] at hlp
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsub_sum :
      ∑ i ∈ Finset.Icc 1 k, (q i - q 1) = (∑ i ∈ Finset.Icc 1 k, q i) - (k : ℝ) * q 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]; simp
  have hk_add : ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : ℓ ≤ k)
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 k, (q i - q 1) ≤
        (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
          ((k - ℓ : ℕ) : ℝ) * (q m - q 1) + (ℓ : ℝ) * (q k - q 1) := by
    rw [hsub_sum]
    have hq1 : ((k - ℓ : ℕ) : ℝ) * q 1 + (ℓ : ℝ) * q 1 = (k : ℝ) * q 1 := by
      rw [← add_mul, hk_add]
    linarith
  have hstep1 :
      lpAvgFun q (k : ℝ) ≤
        Real.log ((11 : ℝ) / 4 * k) / 2 +
          (((k - ℓ : ℕ) : ℝ) / (k : ℝ)) * lpInterpFun q (Real.sqrt 2 * x) +
          ((ℓ : ℝ) / (k : ℝ)) * lpInterpFun q x := by
    rw [lpAvgFun_natCast, lpInterpFun_def, lpInterpFun_def]
    have hdiv := div_le_div_of_nonneg_right hsum_le hk_pos.le
    have hlhs : (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, (q i - q 1) =
        (∑ i ∈ Finset.Icc 1 k, (q i - q 1)) / (k : ℝ) := by ring
    have hrhs :
        ((k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
            ((k - ℓ : ℕ) : ℝ) * (q m - q 1) + (ℓ : ℝ) * (q k - q 1)) / (k : ℝ) =
          Real.log ((11 : ℝ) / 4 * k) / 2 +
            (((k - ℓ : ℕ) : ℝ) / (k : ℝ)) * (q m - q 1) +
            ((ℓ : ℝ) / (k : ℝ)) * (q k - q 1) := by
      field_simp [hk_pos.ne']
    linarith
  have hlog_le :
      Real.log ((11 : ℝ) / 4 * k) / 2 ≤ Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x) := by
    rw [Real.log_mul (by norm_num) hk_pos.ne', Real.log_mul (by norm_num) hx.ne']
    have h1 := log_ceil_le_log_add_inv hx
    have h2 : (1 / x) / 2 = 1 / (2 * x) := by ring
    dsimp only [k]; linarith
  have hf_m_nonpos : lpInterpFun q (Real.sqrt 2 * x) ≤ 0 := by
    rw [lpInterpFun_def]
    exact sub_nonpos.mpr (hle m (Finset.mem_Icc.mpr ⟨by omega, hmn⟩))
  have hf_k_nonpos : lpInterpFun q x ≤ 0 := by
    rw [lpInterpFun_def]
    exact sub_nonpos.mpr (hle k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩))
  have hm_lt : (m : ℝ) < Real.sqrt 2 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_ge : Real.sqrt 2 * x ≤ (m : ℝ) := Nat.le_ceil _
  have hk_ge : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk_lt : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hkl_cast : ((k - ℓ : ℕ) : ℝ) = 2 * (k : ℝ) - (m : ℝ) := by
    have : k - ℓ + m = 2 * k := by omega
    have hcast : ((k - ℓ : ℕ) : ℝ) + (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hℓ_cast : (ℓ : ℝ) = (m : ℝ) - (k : ℝ) := by
    have : ℓ + k = m := by omega
    have hcast : (ℓ : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast this
    linarith
  have hcoeff1 : (Real.sqrt 2 - 1 - Real.sqrt 2 / x) * Real.sqrt 2 ≤
      ((k - ℓ : ℕ) : ℝ) / (k : ℝ) := by
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsimp : (Real.sqrt 2 - 1 - Real.sqrt 2 / x) * Real.sqrt 2 = 2 - Real.sqrt 2 - 2 / x := by
      have : (Real.sqrt 2 / x) * Real.sqrt 2 = 2 / x := by
        rw [div_mul_eq_mul_div, hs2]
      linarith
    rw [hsimp, hkl_cast, le_div_iff₀ hk_pos]
    have hmk : (m : ℝ) ≤ (Real.sqrt 2 + 2 / x) * (k : ℝ) := by
      have h1 : (Real.sqrt 2 + 2 / x) * x = Real.sqrt 2 * x + 2 := by field_simp [hx.ne']
      have h2 : (Real.sqrt 2 + 2 / x) * x ≤ (Real.sqrt 2 + 2 / x) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge (by positivity)
      linarith
    linarith
  have hcoeff2 : Real.sqrt 2 - 1 - Real.sqrt 2 / x ≤ (ℓ : ℝ) / (k : ℝ) := by
    rw [hℓ_cast, le_div_iff₀ hk_pos]
    have h1 : (Real.sqrt 2 - Real.sqrt 2 / x) * (x + 1) = Real.sqrt 2 * x - Real.sqrt 2 / x := by
      field_simp [hx.ne']; ring
    have h2 : (Real.sqrt 2 - Real.sqrt 2 / x) * (k : ℝ) ≤ Real.sqrt 2 * x := by
      by_cases hx1 : 1 ≤ x
      · have hnn : 0 ≤ Real.sqrt 2 - Real.sqrt 2 / x := by
          rw [sub_nonneg, div_le_iff₀ hx]; nlinarith [Real.sqrt_nonneg 2]
        have hmul := mul_le_mul_of_nonneg_left hk_lt.le hnn
        have : 0 ≤ Real.sqrt 2 / x := by positivity
        linarith
      · have hnp : Real.sqrt 2 - Real.sqrt 2 / x ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hx]; nlinarith [Real.sqrt_nonneg 2]
        have : (Real.sqrt 2 - Real.sqrt 2 / x) * (k : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hnp hk_pos.le
        linarith [show 0 ≤ Real.sqrt 2 * x by positivity]
    linarith
  have hterm1 :
      (((k - ℓ : ℕ) : ℝ) / (k : ℝ)) * lpInterpFun q (Real.sqrt 2 * x) ≤
        ((Real.sqrt 2 - 1 - Real.sqrt 2 / x) * Real.sqrt 2) * lpInterpFun q (Real.sqrt 2 * x) :=
    mul_le_mul_of_nonpos_right hcoeff1 hf_m_nonpos
  have hterm2 :
      ((ℓ : ℝ) / (k : ℝ)) * lpInterpFun q x ≤
        (Real.sqrt 2 - 1 - Real.sqrt 2 / x) * lpInterpFun q x :=
    mul_le_mul_of_nonpos_right hcoeff2 hf_k_nonpos
  linarith

/-! ### Base Case (Section 4.3) -/

private lemma quad_neg_on_Icc {c b d u₁ u₂ u : ℝ} (hc : 0 < c)
    (hu₁ : u₁ ≤ u) (hu₂ : u ≤ u₂)
    (h1 : c * u₁ ^ 2 - b * u₁ + d < 0) (h2 : c * u₂ ^ 2 - b * u₂ + d < 0) :
    c * u ^ 2 - b * u + d < 0 := by
  rcases eq_or_lt_of_le (hu₁.trans hu₂) with hEq | hlt
  · have : u = u₁ := by linarith
    subst this; exact h1
  · have hpos : 0 < u₂ - u₁ := sub_pos.mpr hlt
    have hconv : c * u ^ 2 - b * u + d ≤
        ((u₂ - u) / (u₂ - u₁)) * (c * u₁ ^ 2 - b * u₁ + d) +
          ((u - u₁) / (u₂ - u₁)) * (c * u₂ ^ 2 - b * u₂ + d) := by
      rw [← sub_nonneg]
      have hid :
          (((u₂ - u) / (u₂ - u₁)) * (c * u₁ ^ 2 - b * u₁ + d) +
            ((u - u₁) / (u₂ - u₁)) * (c * u₂ ^ 2 - b * u₂ + d)) -
            (c * u ^ 2 - b * u + d) = c * (u₂ - u) * (u - u₁) := by
        field_simp [hpos.ne']; ring
      rw [hid]
      exact mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hu₂)) (sub_nonneg.mpr hu₁)
    have hsub1 : 0 ≤ (u₂ - u) / (u₂ - u₁) := div_nonneg (sub_nonneg.mpr hu₂) hpos.le
    have hsub2 : 0 ≤ (u - u₁) / (u₂ - u₁) := div_nonneg (sub_nonneg.mpr hu₁) hpos.le
    have hsum : (u₂ - u) / (u₂ - u₁) + (u - u₁) / (u₂ - u₁) = 1 := by
      field_simp [hpos.ne']; ring
    let M : ℝ := max (c * u₁ ^ 2 - b * u₁ + d) (c * u₂ ^ 2 - b * u₂ + d)
    have hM_neg : M < 0 := max_lt h1 h2
    have hlt' :
        ((u₂ - u) / (u₂ - u₁)) * (c * u₁ ^ 2 - b * u₁ + d) +
          ((u - u₁) / (u₂ - u₁)) * (c * u₂ ^ 2 - b * u₂ + d) ≤ M := by
      have hm1 : ((u₂ - u) / (u₂ - u₁)) * (c * u₁ ^ 2 - b * u₁ + d) ≤
          ((u₂ - u) / (u₂ - u₁)) * M :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hsub1
      have hm2 : ((u - u₁) / (u₂ - u₁)) * (c * u₂ ^ 2 - b * u₂ + d) ≤
          ((u - u₁) / (u₂ - u₁)) * M :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hsub2
      nlinarith
    exact lt_of_le_of_lt (hconv.trans hlt') hM_neg

private lemma base_ineq_on_subinterval {a b x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ≤ Real.log a) (hu₂ : Real.log b ≤ u₂) (hu₁_nn : 0 ≤ u₁)
    (h1 : (1 / 4 - improvedAlpha) * u₁ ^ 2 - improvedBeta * u₁ +
      (Real.log 2 + (1 / a) * ((u₂ + 1 / a) ^ 2 / 4 + (u₂ + 1 / a) / 2 + Real.log 2)) < 0)
    (h2 : (1 / 4 - improvedAlpha) * u₂ ^ 2 - improvedBeta * u₂ +
      (Real.log 2 + (1 / a) * ((u₂ + 1 / a) ^ 2 / 4 + (u₂ + 1 / a) / 2 + Real.log 2)) < 0) :
    (1 / x) * ((Real.log x + 1 / x) ^ 2 / 4 + (Real.log x + 1 / x) / 2 + Real.log 2) +
      ((Real.log x) ^ 2 / 4 + Real.log 2) <
      improvedAlpha * (Real.log x) ^ 2 + improvedBeta * Real.log x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have hlu₁ : u₁ ≤ Real.log x := hu₁.trans (Real.log_le_log ha_pos hax)
  have hlu₂ : Real.log x ≤ u₂ := (Real.log_le_log hx_pos hxb).trans hu₂
  have hinv_le : 1 / x ≤ 1 / a := one_div_le_one_div_of_le ha_pos hax
  have hlog_nn : 0 ≤ Real.log x := le_trans hu₁_nn hlu₁
  have htail_le :
      (1 / x) * ((Real.log x + 1 / x) ^ 2 / 4 + (Real.log x + 1 / x) / 2 + Real.log 2) ≤
        (1 / a) * ((u₂ + 1 / a) ^ 2 / 4 + (u₂ + 1 / a) / 2 + Real.log 2) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hinner :
        (Real.log x + 1 / x) ^ 2 / 4 + (Real.log x + 1 / x) / 2 + Real.log 2 ≤
          (u₂ + 1 / a) ^ 2 / 4 + (u₂ + 1 / a) / 2 + Real.log 2 := by
      have hs : Real.log x + 1 / x ≤ u₂ + 1 / a := add_le_add hlu₂ hinv_le
      have hsnn : 0 ≤ Real.log x + 1 / x := by positivity
      have hsq : (Real.log x + 1 / x) ^ 2 ≤ (u₂ + 1 / a) ^ 2 := by nlinarith
      linarith
    exact mul_le_mul hinv_le hinner (by positivity) (by positivity)
  have hc_pos : 0 < 1 / 4 - improvedAlpha := by linarith [improvedAlpha_lt]
  have hq := quad_neg_on_Icc hc_pos hlu₁ hlu₂ h1 h2
  linarith

private lemma base_poly_lt {x : ℝ} (hx1 : 100 ≤ x) (hx2 : x ≤ 1700) :
    (1 / x) * ((Real.log x + 1 / x) ^ 2 / 4 + (Real.log x + 1 / x) / 2 + Real.log 2) +
      ((Real.log x) ^ 2 / 4 + Real.log 2) <
      improvedAlpha * (Real.log x) ^ 2 + improvedBeta * Real.log x := by
  have hlog100 : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog300 : Real.log 300 = 2 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (300 : ℝ) = 2 ^ 2 * 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog1200 : Real.log 1200 = 4 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (1200 : ℝ) = 2 ^ 4 * 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog1728 : Real.log 1728 = 6 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (1728 : ℝ) = 2 ^ 6 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog1700 : Real.log 1700 ≤ 6 * Real.log 2 + 3 * Real.log 3 := by
    rw [← hlog1728]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hα := improvedAlpha_gt
  have hβ : improvedBeta = 41 / 100 := improvedBeta_def
  by_cases h300 : x ≤ 300
  · refine base_ineq_on_subinterval (a := 100) (b := 300) (by norm_num) hx1 h300
      (u₁ := 4605 / 1000) (u₂ := 5704 / 1000) ?_ ?_ (by norm_num) ?_ ?_
    · rw [hlog100]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    · rw [hlog300]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
    · rw [hβ]; nlinarith [Real.log_two_lt_d9]
    · rw [hβ]; nlinarith [Real.log_two_lt_d9]
  · push Not at h300
    by_cases h1200 : x ≤ 1200
    · refine base_ineq_on_subinterval (a := 300) (b := 1200) (by norm_num) h300.le h1200
        (u₁ := 5703 / 1000) (u₂ := 7091 / 1000) ?_ ?_ (by norm_num) ?_ ?_
      · rw [hlog300]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      · rw [hlog1200]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
      · rw [hβ]; nlinarith [Real.log_two_lt_d9]
      · rw [hβ]; nlinarith [Real.log_two_lt_d9]
    · push Not at h1200
      refine base_ineq_on_subinterval (a := 1200) (b := 1700) (by norm_num) h1200.le hx2
        (u₁ := 7090 / 1000) (u₂ := 7455 / 1000) ?_ ?_ (by norm_num) ?_ ?_
      · rw [hlog1200]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      · linarith [hlog1700, Real.log_two_lt_d9, Real.log_three_lt_d9]
      · rw [hβ]; nlinarith [Real.log_two_lt_d9]
      · rw [hβ]; nlinarith [Real.log_two_lt_d9]

/-- Base case of the continuous duality lower bound: for any feasible point `q` of Wilkinson's LP
on `n` steps with `q k ≤ q 1` for `1 ≤ k ≤ n`, every `x ∈ (100, min 1700 n]` satisfies
`lpAvgFun q x > -improvedAlpha * (Real.log x)^2 - improvedBeta * Real.log x`. -/
theorem lpAvgFun_gt_of_mem_Ioc_base {n : ℕ} {q : ℕ → ℝ}
    (hq : IsWilkinsonLPFeasible n q) (hle : ∀ k ∈ Finset.Icc 1 n, q k ≤ q 1)
    {x : ℝ} (hx : x ∈ Set.Ioc (100 : ℝ) (min 1700 (n : ℝ))) :
    lpAvgFun q x > -improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x := by
  have hx100 : (100 : ℝ) < x := hx.1
  have hx1700 : x ≤ 1700 := le_trans hx.2 (min_le_left _ _)
  have hxn : x ≤ (n : ℝ) := le_trans hx.2 (min_le_right _ _)
  have hx_pos : 0 < x := by linarith
  have hceil_le_n : Nat.ceil x ≤ n := Nat.ceil_le.mpr hxn
  have hceil1 : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hfl_pos_nat : 1 ≤ Nat.floor x := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by norm_num; linarith)
  have hfl_le_n : Nat.floor x ≤ n :=
    le_trans (Nat.floor_le_ceil x) hceil_le_n
  have hwilk : q 1 - q (Nat.ceil x) ≤
      (Real.log (Nat.ceil x : ℝ)) ^ 2 / 4 + Real.log (Nat.ceil x : ℝ) / 2 + Real.log 2 := by
    have hw := wilkinson_lp_le hceil1 (isWilkinsonLPFeasible_of_le hceil_le_n hq)
    have hg := geomMeanLPBound_le hceil1
    rw [wilkinsonLPBound_def] at hw
    rw [geomMeanLPBound_def] at hg
    linarith
  have hgeom : (1 / (Nat.floor x : ℝ)) * ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q 1 - q k) ≤
      (Real.log (Nat.floor x : ℝ)) ^ 2 / 4 + Real.log 2 :=
    (geomMean_lp_le hfl_pos_nat (isWilkinsonLPFeasible_of_le hfl_le_n hq)).trans
      (geomMeanLPBound_le hfl_pos_nat)
  have hfl_pos : (0 : ℝ) < Nat.floor x := by positivity
  have hfl_le_x : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hsum_neg :
      (1 / x) * ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q k - q 1) ≥
        -((Real.log x) ^ 2 / 4 + Real.log 2) := by
    have hflip :
        ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q k - q 1) =
          -∑ k ∈ Finset.Icc 1 (Nat.floor x), (q 1 - q k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_le : ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q 1 - q k) ≤
        (Nat.floor x : ℝ) * ((Real.log (Nat.floor x : ℝ)) ^ 2 / 4 + Real.log 2) := by
      have := mul_le_mul_of_nonneg_left hgeom hfl_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hfl_pos.ne', one_mul] at this
    have hlog_fl : Real.log (Nat.floor x : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le_x
    have hlog_fl_nn : 0 ≤ Real.log (Nat.floor x : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hfl_pos_nat)
    have hlog_sq : (Real.log (Nat.floor x : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdiv_le :
        (1 / x) * ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q 1 - q k) ≤
          (Real.log x) ^ 2 / 4 + Real.log 2 := calc
      (1 / x) * ∑ k ∈ Finset.Icc 1 (Nat.floor x), (q 1 - q k)
          ≤ (1 / x) * ((Nat.floor x : ℝ) * ((Real.log (Nat.floor x : ℝ)) ^ 2 / 4 + Real.log 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / x) * (x * ((Real.log x) ^ 2 / 4 + Real.log 2)) := by gcongr
      _ = (Real.log x) ^ 2 / 4 + Real.log 2 := by field_simp [hx_pos.ne']
    rw [hflip]; linarith
  have hfrac_le : (x - (Nat.floor x : ℝ)) / x ≤ 1 / x :=
    div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hx_pos.le
  have hq_ceil_nonpos : q (Nat.ceil x) - q 1 ≤ 0 :=
    sub_nonpos.mpr (hle (Nat.ceil x) (Finset.mem_Icc.mpr ⟨hceil1, hceil_le_n⟩))
  have hlog_ceil : Real.log (Nat.ceil x : ℝ) ≤ Real.log x + 1 / x :=
    log_ceil_le_log_add_inv hx_pos
  have hlog_ceil_nn : 0 ≤ Real.log (Nat.ceil x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hceil1)
  have hwilk_x :
      q 1 - q (Nat.ceil x) ≤
        (Real.log x + 1 / x) ^ 2 / 4 + (Real.log x + 1 / x) / 2 + Real.log 2 := by
    have hsq : (Real.log (Nat.ceil x : ℝ)) ^ 2 ≤ (Real.log x + 1 / x) ^ 2 := by nlinarith
    linarith
  have hhead_ge :
      ((x - (Nat.floor x : ℝ)) / x) * (q (Nat.ceil x) - q 1) ≥
        -(1 / x) * ((Real.log x + 1 / x) ^ 2 / 4 + (Real.log x + 1 / x) / 2 + Real.log 2) := by
    have h1 := mul_le_mul_of_nonpos_right hfrac_le hq_ceil_nonpos
    have h2 := mul_le_mul_of_nonneg_left hwilk_x (by positivity : (0 : ℝ) ≤ 1 / x)
    linarith
  have hF := lpAvgFun_eq_of_pos q hx_pos
  have hpoly := base_poly_lt hx100.le hx1700
  linarith

/-! ### Inductive Step Integrals and Algebraic Reduction (Section 4.4) -/

private lemma intervalIntegrable_lpInterpFun_comp_sqrt_two (q : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ lpInterpFun q (Real.sqrt 2 * x))
      MeasureTheory.volume a b := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simpa [mul_div_cancel_left₀ _ hs2_ne] using
    (intervalIntegrable_lpInterpFun q (Real.sqrt 2 * a) (Real.sqrt 2 * b)).comp_mul_left
      (c := Real.sqrt 2)

private lemma integral_lpInterpFun_combo (q : ℕ → ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (y / 2)..(y / Real.sqrt 2),
      (Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * x) + lpInterpFun q x) =
      (y / 2) * (2 * lpAvgFun q y - lpAvgFun q (y / 2)) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hint1 : IntervalIntegrable (fun x ↦ Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * x))
      MeasureTheory.volume (y / 2) (y / Real.sqrt 2) :=
    (intervalIntegrable_lpInterpFun_comp_sqrt_two q _ _).const_mul _
  have hint2 : IntervalIntegrable (lpInterpFun q)
      MeasureTheory.volume (y / 2) (y / Real.sqrt 2) :=
    intervalIntegrable_lpInterpFun q _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have hcomp :
      Real.sqrt 2 * ∫ x in (y / 2)..(y / Real.sqrt 2), lpInterpFun q (Real.sqrt 2 * x) =
        ∫ u in (y / Real.sqrt 2)..y, lpInterpFun q u := by
    have h := intervalIntegral.smul_integral_comp_mul_left (f := lpInterpFun q)
      (a := y / 2) (b := y / Real.sqrt 2) (Real.sqrt 2)
    rw [smul_eq_mul] at h
    have ha : Real.sqrt 2 * (y / 2) = y / Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs2_pos.ne']; nlinarith
    have hb : Real.sqrt 2 * (y / Real.sqrt 2) = y := mul_div_cancel₀ y hs2_pos.ne'
    rwa [ha, hb] at h
  rw [hcomp, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lpInterpFun q _ _) (intervalIntegrable_lpInterpFun q _ _)]
  have hadj :
      (∫ u in (0 : ℝ)..(y / 2), lpInterpFun q u) + (∫ u in (y / 2)..y, lpInterpFun q u) =
        ∫ u in (0 : ℝ)..y, lpInterpFun q u :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_lpInterpFun q _ _) (intervalIntegrable_lpInterpFun q _ _)
  have hFy : ∫ u in (0 : ℝ)..y, lpInterpFun q u = y * lpAvgFun q y := by
    rw [lpAvgFun_def]; field_simp [hy.ne']
  have hFy2 : ∫ u in (0 : ℝ)..(y / 2), lpInterpFun q u = (y / 2) * lpAvgFun q (y / 2) := by
    rw [lpAvgFun_def]; field_simp [hy.ne']
  linarith

private lemma integral_log_tail_avg {y : ℝ} (hy : 0 < y) :
    (1 / (y / Real.sqrt 2 - y / 2)) *
      ∫ x in (y / 2)..(y / Real.sqrt 2), (Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x)) =
      Real.log y / 2 +
        (Real.log 2 + Real.sqrt 2 * Real.log (11 / 4) - Real.sqrt 2) / (2 * Real.sqrt 2) +
        (Real.sqrt 2 + 1) * Real.log 2 / (2 * y) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by linarith [sqrt_two_lt]
  have hab : y / 2 ≤ y / Real.sqrt 2 :=
    div_le_div_of_nonneg_left hy.le hs2_pos hs2_lt2.le
  let G : ℝ → ℝ := fun x ↦ (x * Real.log ((11 : ℝ) / 4 * x) - x) / 2 + Real.log x / 2
  have hderiv : ∀ x ∈ Set.uIcc (y / 2) (y / Real.sqrt 2),
      HasDerivAt G (Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hmul : HasDerivAt (fun t : ℝ ↦ (11 : ℝ) / 4 * t) ((11 : ℝ) / 4) x := by
      simpa using (hasDerivAt_id x).const_mul ((11 : ℝ) / 4)
    have hlog11 : HasDerivAt (fun t : ℝ ↦ Real.log ((11 : ℝ) / 4 * t)) (1 / x) x := by
      convert hmul.log (by positivity : (11 : ℝ) / 4 * x ≠ 0) using 1
      field_simp [hx_pos.ne']
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log ((11 : ℝ) / 4 * t) - t)
        (Real.log ((11 : ℝ) / 4 * x)) x := by
      have hmul' : HasDerivAt (fun t : ℝ ↦ t * Real.log ((11 : ℝ) / 4 * t))
          (1 * Real.log ((11 : ℝ) / 4 * x) + x * (1 / x)) x :=
        (hasDerivAt_id' x).mul hlog11
      convert hmul'.sub (hasDerivAt_id' x) using 1
      field_simp [hx_pos.ne']; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log t / 2) (1 / (2 * x)) x := by
      convert (Real.hasDerivAt_log hx_pos.ne').div_const 2 using 1; ring
    exact (h1.div_const 2).add h2
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log ((11 : ℝ) / 4 * x) / 2 + 1 / (2 * x))
      (Set.uIcc (y / 2) (y / Real.sqrt 2)) := by
    rw [Set.uIcc_of_le hab]
    have hpos : ∀ x ∈ Set.Icc (y / 2) (y / Real.sqrt 2), 0 < x :=
      fun x hx ↦ lt_of_lt_of_le (by positivity) hx.1
    refine ContinuousOn.add ?_ ?_
    · exact ((continuousOn_const.mul continuousOn_id).log fun x hx ↦
        (mul_pos (by norm_num) (hpos x hx)).ne').div_const 2
    · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun x hx ↦ (mul_pos (by norm_num) (hpos x hx)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G]
  have hlog_ys2 : Real.log (y / Real.sqrt 2) = Real.log y - Real.log 2 / 2 := by
    rw [Real.log_div hy.ne' hs2_pos.ne', Real.log_sqrt (by norm_num)]
  have hlog_y2 : Real.log (y / 2) = Real.log y - Real.log 2 :=
    Real.log_div hy.ne' (by norm_num)
  have hlog_11_ys2 : Real.log ((11 : ℝ) / 4 * (y / Real.sqrt 2)) =
      Real.log (11 / 4) + Real.log y - Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) (div_pos hy hs2_pos).ne', hlog_ys2]; ring
  have hlog_11_y2 : Real.log ((11 : ℝ) / 4 * (y / 2)) =
      Real.log (11 / 4) + Real.log y - Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), hlog_y2]; ring
  rw [hlog_ys2, hlog_y2, hlog_11_ys2, hlog_11_y2]
  have hden_ne : y / Real.sqrt 2 - y / 2 ≠ 0 := (sub_pos.mpr
    (div_lt_div_of_pos_left hy hs2_pos hs2_lt2)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_den : 1 / (y / Real.sqrt 2 - y / 2) = 2 * (Real.sqrt 2 + 1) / y := by
    rw [div_eq_div_iff hden_ne hy.ne']
    have hmul : (Real.sqrt 2 + 1) * (y / Real.sqrt 2 - y / 2) = y / 2 := by
      field_simp [hs2_pos.ne']
      nlinarith [hs2_sq]
    linarith
  rw [hinv_den]
  field_simp [hy.ne', hs2_pos.ne']
  ring_nf
  simp only [hs2_sq]
  ring

private lemma integral_lower_bound_avg {y : ℝ} (hy : 0 < y) :
    (1 / (y / Real.sqrt 2 - y / 2)) *
      ∫ x in (y / 2)..(y / Real.sqrt 2),
        (-improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x -
          2 * improvedAlpha * Real.log x / x - improvedBeta / x - improvedAlpha / x ^ 2) =
      -improvedAlpha * (Real.log y) ^ 2 -
        ((Real.sqrt 2 * Real.log 2 - 2) * improvedAlpha + improvedBeta) * Real.log y -
        (2 - (3 + Real.sqrt 2) * (Real.log 2) ^ 2 / (2 * Real.sqrt 2) -
          Real.sqrt 2 * Real.log 2) * improvedAlpha -
        (Real.log 2 / Real.sqrt 2 - 1) * improvedBeta -
        2 * (Real.sqrt 2 + 1) * improvedAlpha * Real.log 2 * Real.log y / y -
        (Real.sqrt 2 + 1) *
          (improvedBeta * Real.log 2 - (3 / 2) * improvedAlpha * (Real.log 2) ^ 2) / y -
        2 * Real.sqrt 2 * improvedAlpha / y ^ 2 := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by linarith [sqrt_two_lt]
  have hab : y / 2 ≤ y / Real.sqrt 2 :=
    div_le_div_of_nonneg_left hy.le hs2_pos hs2_lt2.le
  let G : ℝ → ℝ := fun x ↦
    -improvedAlpha * x * ((Real.log x) ^ 2 - 2 * Real.log x + 2) -
      improvedBeta * x * (Real.log x - 1) -
      improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x + improvedAlpha / x
  have hderiv : ∀ x ∈ Set.uIcc (y / 2) (y / Real.sqrt 2),
      HasDerivAt G
        (-improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x -
          2 * improvedAlpha * Real.log x / x - improvedBeta / x - improvedAlpha / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hlog := Real.hasDerivAt_log hx_pos.ne'
    have hlog2 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * Real.log x / x) x := by
      convert hlog.pow 2 using 1; ring
    have ht1 : HasDerivAt (fun t : ℝ ↦ -improvedAlpha * t * ((Real.log t) ^ 2 - 2 * Real.log t + 2))
        (-improvedAlpha * (Real.log x) ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ -improvedAlpha * t) (-improvedAlpha) x := by
        simpa using (hasDerivAt_id x).const_mul (-improvedAlpha)
      have hb : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2 - 2 * Real.log t + 2)
          (2 * Real.log x / x - 2 / x) x := by
        convert (hlog2.sub (hlog.const_mul 2)).add_const 2 using 1; ring
      convert ha.mul hb using 1
      field_simp [hx_pos.ne']; ring
    have ht2 : HasDerivAt (fun t : ℝ ↦ improvedBeta * t * (Real.log t - 1))
        (improvedBeta * Real.log x) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ improvedBeta * t) improvedBeta x := by
        simpa using (hasDerivAt_id x).const_mul improvedBeta
      have hb : HasDerivAt (fun t : ℝ ↦ Real.log t - 1) (1 / x) x := by
        convert hlog.sub_const 1 using 1; simp [one_div]
      convert ha.mul hb using 1
      field_simp [hx_pos.ne']; ring
    have ht3 : HasDerivAt (fun t : ℝ ↦ improvedAlpha * (Real.log t) ^ 2)
        (2 * improvedAlpha * Real.log x / x) x := by
      convert hlog2.const_mul improvedAlpha using 1; ring
    have ht4 : HasDerivAt (fun t : ℝ ↦ improvedBeta * Real.log t) (improvedBeta / x) x := by
      convert hlog.const_mul improvedBeta using 1; ring
    have ht5 : HasDerivAt (fun t : ℝ ↦ improvedAlpha / t) (-improvedAlpha / x ^ 2) x := by
      convert (hasDerivAt_inv hx_pos.ne').const_mul improvedAlpha using 1
      · ext t; simp [div_eq_mul_inv]
      · ring
    convert (((ht1.sub ht2).sub ht3).sub ht4).add ht5 using 1; ring
  have hcont : ContinuousOn
      (fun x : ℝ ↦ -improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x -
        2 * improvedAlpha * Real.log x / x - improvedBeta / x - improvedAlpha / x ^ 2)
      (Set.uIcc (y / 2) (y / Real.sqrt 2)) := by
    rw [Set.uIcc_of_le hab]
    have hpos : ∀ x ∈ Set.Icc (y / 2) (y / Real.sqrt 2), x ≠ 0 :=
      fun x hx ↦ (lt_of_lt_of_le (by positivity) hx.1).ne'
    have hcl : ContinuousOn Real.log (Set.Icc (y / 2) (y / Real.sqrt 2)) :=
      continuousOn_id.log hpos
    exact ((((continuousOn_const.mul (hcl.pow 2)).sub (continuousOn_const.mul hcl)).sub
      ((continuousOn_const.mul hcl).div continuousOn_id hpos)).sub
      (continuousOn_const.div continuousOn_id hpos)).sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun x hx ↦ pow_ne_zero 2 (hpos x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G]
  have hlog_ys2 : Real.log (y / Real.sqrt 2) = Real.log y - Real.log 2 / 2 := by
    rw [Real.log_div hy.ne' hs2_pos.ne', Real.log_sqrt (by norm_num)]
  have hlog_y2 : Real.log (y / 2) = Real.log y - Real.log 2 :=
    Real.log_div hy.ne' (by norm_num)
  rw [hlog_ys2, hlog_y2]
  have hden_ne : y / Real.sqrt 2 - y / 2 ≠ 0 := (sub_pos.mpr
    (div_lt_div_of_pos_left hy hs2_pos hs2_lt2)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_cu : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2_sq, mul_comm]
  have hinv_den : 1 / (y / Real.sqrt 2 - y / 2) = 2 * (Real.sqrt 2 + 1) / y := by
    rw [div_eq_div_iff hden_ne hy.ne']
    have hmul : (Real.sqrt 2 + 1) * (y / Real.sqrt 2 - y / 2) = y / 2 := by
      field_simp [hs2_pos.ne']
      nlinarith [hs2_sq]
    linarith
  rw [hinv_den]
  field_simp [hy.ne', hs2_pos.ne']
  ring_nf
  simp only [hs2_cu, hs2_sq]
  ring

private lemma inductive_step_const_gt :
    ((Real.sqrt 2 - 1) * Real.log 2 + Real.sqrt 2) / Real.sqrt 2 * improvedBeta +
      ((2 - Real.sqrt 2) * (Real.log 2) ^ 2 -
        4 * (2 - Real.sqrt 2) * (Real.log (11 / 4) - 1) * Real.log 2 -
        8 * Real.log (11 / 4)) / (8 * (2 + (2 - Real.sqrt 2) * Real.log 2)) >
      (86 : ℝ) / 1000 := by
  set s := Real.sqrt 2
  set l2 := Real.log 2
  set D := 2 + (2 - s) * l2
  have hs2_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hD_pos : 0 < D := denom_alpha_pos
  have hsplit :
      ((s - 1) * l2 + s) / s * improvedBeta +
        ((2 - s) * l2 ^ 2 - 4 * (2 - s) * (Real.log (11 / 4) - 1) * l2 -
          8 * Real.log (11 / 4)) / (8 * D) =
        (1 + (1 - s / 2) * l2) * (41 / 100) +
          ((2 - s) * l2 ^ 2 + 4 * (2 - s) * l2) / (8 * D) - Real.log (11 / 4) / 2 := by
    rw [improvedBeta_def]
    have h1 : ((s - 1) * l2 + s) / s = 1 + (1 - s / 2) * l2 := by
      field_simp [hs2_pos.ne']; ring_nf; simp only [hs2_sq]; ring
    have hnum : (2 - s) * l2 ^ 2 - 4 * (2 - s) * (Real.log (11 / 4) - 1) * l2 -
        8 * Real.log (11 / 4) =
        ((2 - s) * l2 ^ 2 + 4 * (2 - s) * l2) - 4 * D * Real.log (11 / 4) := by
      dsimp only [D]; ring
    have h2 :
        ((2 - s) * l2 ^ 2 - 4 * (2 - s) * (Real.log (11 / 4) - 1) * l2 -
          8 * Real.log (11 / 4)) / (8 * D) =
        ((2 - s) * l2 ^ 2 + 4 * (2 - s) * l2) / (8 * D) - Real.log (11 / 4) / 2 := by
      rw [hnum, sub_div]
      congr 1
      field_simp [hD_pos.ne']; ring
    rw [h1, h2]; ring
  rw [hsplit]
  have hs_lo : (1414213 : ℝ) / 1000000 < s := sqrt_two_gt
  have hs_hi : s < (1414214 : ℝ) / 1000000 := sqrt_two_lt
  have hD_hi : D < (2406037 : ℝ) / 1000000 := denom_alpha_lt
  have hl2_lo : (6931471803 : ℝ) / 10000000000 < l2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2_hi : l2 < (6931471808 : ℝ) / 10000000000 := by
    have := Real.log_two_lt_d9; linarith
  have hl114_hi : Real.log ((11 : ℝ) / 4) < (101162 : ℝ) / 100000 := by
    have h1 := log_eleven_div_four_le
    linarith [Real.log_three_lt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9]
  have hprod_lo : (20301 : ℝ) / 100000 < (1 - s / 2) * l2 := by nlinarith
  have hterm1 : (49323 : ℝ) / 100000 < (1 + (1 - s / 2) * l2) * (41 / 100) := by linarith
  have hterm2 : (9898 : ℝ) / 100000 < ((2 - s) * l2 ^ 2 + 4 * (2 - s) * l2) / (8 * D) := by
    rw [lt_div_iff₀ (by linarith)]
    have hnum_lo : (19054 : ℝ) / 10000 < (2 - s) * (l2 ^ 2 + 4 * l2) := by
      have hl2_sq : (48045 : ℝ) / 100000 < l2 ^ 2 := by nlinarith
      nlinarith
    nlinarith
  linarith

private lemma inductive_step_err_gt {y : ℝ} (hy : 1700 < y) :
    -((2 + Real.sqrt 2) / (2 + (2 - Real.sqrt 2) * Real.log 2)) * ((Real.log y) ^ 2 / y) -
      ((4 + 2 * Real.sqrt 2) * improvedBeta +
        (5 + 3 * Real.sqrt 2) * Real.log 2 / (2 + (2 - Real.sqrt 2) * Real.log 2)) *
        (Real.log y / y) +
      ((11 + 7 * Real.sqrt 2) * (Real.log 2) ^ 2 / (4 * (2 + (2 - Real.sqrt 2) * Real.log 2)) -
        (5 + 3 * Real.sqrt 2) * improvedBeta * Real.log 2 - (Real.sqrt 2 + 1) * Real.log 2 / 2) *
        (1 / y) -
      (Real.sqrt 2 / (2 + (2 - Real.sqrt 2) * Real.log 2)) * (1 / y ^ 2) >
      -(8 : ℝ) / 100 := by
  set s := Real.sqrt 2
  set l2 := Real.log 2
  set D := 2 + (2 - s) * l2
  have hD_pos : 0 < D := denom_alpha_pos
  have hD_lo : (2406035 : ℝ) / 1000000 < D := denom_alpha_gt
  have hD_hi : D < (2406037 : ℝ) / 1000000 := denom_alpha_lt
  have hs_lo : (1414213 : ℝ) / 1000000 < s := sqrt_two_gt
  have hs_hi : s < (1414214 : ℝ) / 1000000 := sqrt_two_lt
  have hl2_lo : (6931471803 : ℝ) / 10000000000 < l2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2_hi : l2 < (6931471808 : ℝ) / 10000000000 := by
    have := Real.log_two_lt_d9; linarith
  have hc1 : (2 + s) / D ≤ 3 / 2 := by rw [div_le_iff₀ hD_pos]; linarith
  have hc2 : (4 + 2 * s) * improvedBeta + (5 + 3 * s) * l2 / D ≤ 6 := by
    rw [improvedBeta_def]
    have hfrac : (5 + 3 * s) * l2 / D ≤ 3 := by rw [div_le_iff₀ hD_pos]; nlinarith
    nlinarith
  have hc3 : -3 ≤ (11 + 7 * s) * l2 ^ 2 / (4 * D) - (5 + 3 * s) * improvedBeta * l2 -
      (s + 1) * l2 / 2 := by
    rw [improvedBeta_def]
    have hfrac : (1 : ℝ) ≤ (11 + 7 * s) * l2 ^ 2 / (4 * D) := by
      rw [le_div_iff₀ (by linarith)]
      have hl2_sq : (48045 : ℝ) / 100000 < l2 ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hc4 : s / D ≤ 1 := by rw [div_le_iff₀ hD_pos]; linarith
  have hy_pos : 0 < y := by linarith
  have hly_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hly2_div : (Real.log y) ^ 2 / y ≤ (Real.log 1700) ^ 2 / 1700 :=
    antitoneOn_log_sq_div_Ici (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr (by linarith)) hy.le
  have hly_div : Real.log y / y ≤ Real.log 1700 / 1700 :=
    antitoneOn_log_div_Ici (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr (by linarith)) hy.le
  have h1y : 1 / y ≤ 1 / 1700 := one_div_le_one_div_of_le (by norm_num) hy.le
  have h1y2 : 1 / y ^ 2 ≤ 1 / (1700 : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hlog1700 : Real.log 1700 ≤ 7455 / 1000 := by
    have h1 : Real.log 1700 ≤ Real.log 1728 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 1728 = 6 * Real.log 2 + 3 * Real.log 3 := by
      rw [show (1728 : ℝ) = 2 ^ 6 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlog1700_nn : 0 ≤ Real.log 1700 := Real.log_nonneg (by norm_num)
  have hsq1700 : (Real.log 1700) ^ 2 ≤ (7455 / 1000 : ℝ) ^ 2 := by nlinarith
  have hstep1 :
      -((2 + s) / D) * ((Real.log y) ^ 2 / y) ≥ -(3 / 2) * ((Real.log y) ^ 2 / y) := by
    nlinarith [div_nonneg (sq_nonneg (Real.log y)) hy_pos.le]
  have hstep2 :
      -((4 + 2 * s) * improvedBeta + (5 + 3 * s) * l2 / D) * (Real.log y / y) ≥
        -6 * (Real.log y / y) := by
    nlinarith [div_nonneg hly_nn hy_pos.le]
  have hstep3 :
      ((11 + 7 * s) * l2 ^ 2 / (4 * D) - (5 + 3 * s) * improvedBeta * l2 - (s + 1) * l2 / 2) *
        (1 / y) ≥ -3 * (1 / y) := by
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hy_pos.le]
  have hstep4 : -(s / D) * (1 / y ^ 2) ≥ -1 * (1 / y ^ 2) := by
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg y)]
  linarith

private lemma inductive_step_poly_id {s l2 l114 b y ly : ℝ}
    (hs2 : s ^ 2 = 2) (hs0 : s ≠ 0) (hy0 : y ≠ 0) (hD0 : 2 + (2 - s) * l2 ≠ 0) :
    let a : ℝ := 1 / (2 * (2 + (2 - s) * l2))
    (-a * ly ^ 2 - ((s * l2 - 2) * a + b) * ly -
      (2 - (3 + s) * l2 ^ 2 / (2 * s) - s * l2) * a - (l2 / s - 1) * b -
      2 * (s + 1) * a * l2 * ly / y -
      (s + 1) * (b * l2 - (3 / 2) * a * l2 ^ 2) / y - 2 * s * a / y ^ 2) -
    ((1 - (4 + 2 * s) / y) * (-a * ly ^ 2 - (2 * a * l2 + b) * ly + a * l2 ^ 2 - b * l2) +
      (ly / 2 + (l2 + s * l114 - s) / (2 * s) + (s + 1) * l2 / (2 * y))) =
    (((s - 1) * l2 + s) / s * b +
      ((2 - s) * l2 ^ 2 - 4 * (2 - s) * (l114 - 1) * l2 - 8 * l114) /
        (8 * (2 + (2 - s) * l2))) +
    (-((2 + s) / (2 + (2 - s) * l2)) * (ly ^ 2 / y) -
      ((4 + 2 * s) * b + (5 + 3 * s) * l2 / (2 + (2 - s) * l2)) * (ly / y) +
      ((11 + 7 * s) * l2 ^ 2 / (4 * (2 + (2 - s) * l2)) -
        (5 + 3 * s) * b * l2 - (s + 1) * l2 / 2) * (1 / y) -
      (s / (2 + (2 - s) * l2)) * (1 / y ^ 2)) := by
  intro a
  dsimp only [a]
  have hs3 : s ^ 3 = 2 * s := by rw [pow_succ, hs2, mul_comm]
  field_simp [hy0, hs0, hD0]
  ring_nf
  simp only [hs3, hs2]
  ring

private lemma inductive_step_contradiction {y : ℝ} (hy : 1700 < y)
    (hineq :
      -improvedAlpha * (Real.log y) ^ 2 -
        ((Real.sqrt 2 * Real.log 2 - 2) * improvedAlpha + improvedBeta) * Real.log y -
        (2 - (3 + Real.sqrt 2) * (Real.log 2) ^ 2 / (2 * Real.sqrt 2) -
          Real.sqrt 2 * Real.log 2) * improvedAlpha -
        (Real.log 2 / Real.sqrt 2 - 1) * improvedBeta -
        2 * (Real.sqrt 2 + 1) * improvedAlpha * Real.log 2 * Real.log y / y -
        (Real.sqrt 2 + 1) *
          (improvedBeta * Real.log 2 - (3 / 2) * improvedAlpha * (Real.log 2) ^ 2) / y -
        2 * Real.sqrt 2 * improvedAlpha / y ^ 2 <
      (1 - (4 + 2 * Real.sqrt 2) / y) *
        (-improvedAlpha * (Real.log y) ^ 2 -
          (2 * improvedAlpha * Real.log 2 + improvedBeta) * Real.log y +
          improvedAlpha * (Real.log 2) ^ 2 - improvedBeta * Real.log 2) +
        (Real.log y / 2 +
          (Real.log 2 + Real.sqrt 2 * Real.log (11 / 4) - Real.sqrt 2) / (2 * Real.sqrt 2) +
          (Real.sqrt 2 + 1) * Real.log 2 / (2 * y))) : False := by
  have hy_pos : 0 < y := by linarith
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hid := inductive_step_poly_id
    (s := Real.sqrt 2) (l2 := Real.log 2) (l114 := Real.log (11 / 4))
    (b := improvedBeta) (y := y) (ly := Real.log y)
    (Real.sq_sqrt (by norm_num)) hs2_pos.ne' hy_pos.ne' denom_alpha_pos.ne'
  dsimp only at hid
  rw [← improvedAlpha_def] at hid
  linarith [inductive_step_const_gt, inductive_step_err_gt hy]

/-! ### Continuous Geometric-Mean Lower Bound (Finite-`n` and Infinite-Sequence Forms) -/

/-- Finite-`n` continuous geometric-mean lower bound: for any feasible point `q` of the improved LP
on `n` steps with `q k ≤ q 1` for `1 ≤ k ≤ n`, every `x ∈ (100, n]` satisfies
`lpAvgFun q x > -improvedAlpha * (Real.log x)^2 - improvedBeta * Real.log x`. -/
theorem lpAvgFun_gt_of_mem_Ioc {n : ℕ} {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) (hle : ∀ k ∈ Finset.Icc 1 n, q k ≤ q 1)
    {x : ℝ} (hx : x ∈ Set.Ioc (100 : ℝ) (n : ℝ)) :
    lpAvgFun q x > -improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x := by
  by_contra hnot
  push Not at hnot
  have hwilk : IsWilkinsonLPFeasible n q := (isImprovedLPFeasible_def n q).mp hq |>.1
  have hx1700 : 1700 < x := by
    by_contra hle1700
    push Not at hle1700
    have hbase := lpAvgFun_gt_of_mem_Ioc_base hwilk hle ⟨hx.1, le_min hle1700 hx.2⟩
    linarith
  let φ : ℝ → ℝ := fun y ↦
    lpAvgFun q y + improvedAlpha * (Real.log y) ^ 2 + improvedBeta * Real.log y
  let S : Set ℝ := {y ∈ Set.Icc (1700 : ℝ) (n : ℝ) | φ y ≤ 0}
  have hS_ne : S.Nonempty := ⟨x, ⟨hx1700.le, hx.2⟩, by dsimp only [φ]; linarith⟩
  have hS_bdd : BddBelow S := ⟨1700, fun y hy ↦ hy.1.1⟩
  have hφ_cont : ContinuousOn φ (Set.Icc (1700 : ℝ) (n : ℝ)) := by
    have hsub : Set.Icc (1700 : ℝ) (n : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
      fun y hy ↦ lt_of_lt_of_le (by norm_num) hy.1
    have hlog_cont : ContinuousOn Real.log (Set.Icc (1700 : ℝ) (n : ℝ)) :=
      continuousOn_id.log fun y hy ↦ (hsub hy).ne'
    exact ((continuousOn_lpAvgFun q).mono hsub).add
      (continuousOn_const.mul (hlog_cont.pow 2)) |>.add (continuousOn_const.mul hlog_cont)
  have hS_closed : IsClosed S :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let y₀ : ℝ := sInf S
  have hy₀_mem : y₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hy₀_le_n : y₀ ≤ (n : ℝ) := hy₀_mem.1.2
  have hy₀_gt : 1700 < y₀ := by
    rcases hy₀_mem.1.1.eq_or_lt with hEq | hLt
    · have h1700 : (1700 : ℝ) ∈ Set.Ioc (100 : ℝ) (min 1700 (n : ℝ)) :=
        ⟨by norm_num, le_min le_rfl (by linarith)⟩
      have hbase := lpAvgFun_gt_of_mem_Ioc_base hwilk hle h1700
      have hφ0 := hy₀_mem.2
      rw [← hEq] at hφ0; dsimp only [φ] at hφ0; linarith
    · exact hLt
  have hgt_below : ∀ t : ℝ, 100 < t → t < y₀ →
      lpAvgFun q t > -improvedAlpha * (Real.log t) ^ 2 - improvedBeta * Real.log t := by
    intro t ht1 ht2
    by_cases ht1700 : t ≤ 1700
    · exact lpAvgFun_gt_of_mem_Ioc_base hwilk hle ⟨ht1, le_min ht1700 (ht2.le.trans hy₀_le_n)⟩
    · push Not at ht1700
      have hnotS : t ∉ S := notMem_of_lt_csInf ht2 hS_bdd
      have : ¬ φ t ≤ 0 := fun hφt ↦ hnotS ⟨⟨ht1700.le, ht2.le.trans hy₀_le_n⟩, hφt⟩
      dsimp only [φ] at this; linarith
  have hy₀_pos : 0 < y₀ := by linarith
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by linarith [sqrt_two_lt]
  have hs2_gt : (1414213 : ℝ) / 1000000 < Real.sqrt 2 := sqrt_two_gt
  have hab : y₀ / 2 ≤ y₀ / Real.sqrt 2 := div_le_div_of_nonneg_left hy₀_pos.le hs2_pos hs2_lt2.le
  have hden_pos : 0 < y₀ / Real.sqrt 2 - y₀ / 2 :=
    sub_pos.mpr (div_lt_div_of_pos_left hy₀_pos hs2_pos hs2_lt2)
  have hpt_upper : ∀ t ∈ Set.Icc (y₀ / 2) (y₀ / Real.sqrt 2),
      lpAvgFun q (Nat.ceil t : ℝ) ≤
        Real.log ((11 : ℝ) / 4 * t) / 2 + 1 / (2 * t) +
          (Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y₀) *
            (Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * t) + lpInterpFun q t) := by
    intro t ht
    have ht_ge : y₀ / 2 ≤ t := ht.1
    have ht_le : t ≤ y₀ / Real.sqrt 2 := ht.2
    have ht_pos : 0 < t := by linarith
    have hs2t_le : Real.sqrt 2 * t ≤ y₀ := by
      have := mul_le_mul_of_nonneg_left ht_le hs2_pos.le
      rwa [mul_div_cancel₀ y₀ hs2_pos.ne'] at this
    have hmn : Nat.ceil (Real.sqrt 2 * t) ≤ n := Nat.ceil_le.mpr (hs2t_le.trans hy₀_le_n)
    have hℓ1 : 1 ≤ Nat.ceil (Real.sqrt 2 * t) - Nat.ceil t := by
      have h1 : (Nat.ceil t : ℝ) < Real.sqrt 2 * t := by
        have hlt := Nat.ceil_lt_add_one ht_pos.le
        nlinarith
      have h2 : (Nat.ceil t : ℝ) < (Nat.ceil (Real.sqrt 2 * t) : ℝ) :=
        lt_of_lt_of_le h1 (Nat.le_ceil _)
      have h3 : Nat.ceil t < Nat.ceil (Real.sqrt 2 * t) := by exact_mod_cast h2
      omega
    have hℓk : Nat.ceil (Real.sqrt 2 * t) - Nat.ceil t ≤ Nat.ceil t - 1 := by
      have h1 : (Nat.ceil (Real.sqrt 2 * t) : ℝ) + 1 < 2 * (Nat.ceil t : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt 2 * t)
        have hge := Nat.le_ceil t
        nlinarith [sqrt_two_lt]
      have h2 : Nat.ceil (Real.sqrt 2 * t) + 1 < 2 * Nat.ceil t := by exact_mod_cast h1
      omega
    have hineq_f := lpAvgFun_ceil_le_of_isImprovedLPFeasible hq hle ht_pos hℓ1 hℓk hmn
    have hcoeff : Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y₀ ≤ Real.sqrt 2 - 1 - Real.sqrt 2 / t := by
      have : Real.sqrt 2 / t ≤ Real.sqrt 2 / (y₀ / 2) :=
        div_le_div_of_nonneg_left hs2_pos.le (by positivity) ht_ge
      rw [div_div_eq_mul_div, mul_comm (Real.sqrt 2) 2] at this
      linarith
    have hf_nonpos : Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * t) + lpInterpFun q t ≤ 0 := by
      have h1 : lpInterpFun q (Real.sqrt 2 * t) ≤ 0 := by
        rw [lpInterpFun_def]
        exact sub_nonpos.mpr (hle _ (Finset.mem_Icc.mpr
          ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hmn⟩))
      have h2 : lpInterpFun q t ≤ 0 := by
        rw [lpInterpFun_def]
        have hceil_t : Nat.ceil t ≤ n :=
          Nat.ceil_le.mpr
            (le_trans ht_le (le_trans (div_le_self hy₀_pos.le (by linarith)) hy₀_le_n))
        exact sub_nonpos.mpr (hle _ (Finset.mem_Icc.mpr
          ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne', hceil_t⟩))
      nlinarith
    have hmul := mul_le_mul_of_nonpos_right hcoeff hf_nonpos
    linarith
  have hpt_lower : ∀ t ∈ Set.Icc (y₀ / 2) (y₀ / Real.sqrt 2),
      -improvedAlpha * (Real.log t) ^ 2 - improvedBeta * Real.log t -
        2 * improvedAlpha * Real.log t / t - improvedBeta / t - improvedAlpha / t ^ 2 ≤
        lpAvgFun q (Nat.ceil t : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hceil_gt100 : 100 < (Nat.ceil t : ℝ) := lt_of_lt_of_le (by linarith [ht.1]) (Nat.le_ceil t)
    have hceil_lt_y₀ : (Nat.ceil t : ℝ) < y₀ := by
      have h1 := Nat.ceil_lt_add_one ht_pos.le
      have h2 : y₀ / Real.sqrt 2 + 1 < y₀ := by
        have h3 : (y₀ / Real.sqrt 2) * Real.sqrt 2 = y₀ := div_mul_cancel₀ y₀ hs2_pos.ne'
        nlinarith [ht.2]
      linarith [ht.2]
    have hgt := hgt_below (Nat.ceil t : ℝ) hceil_gt100 hceil_lt_y₀
    have hlog_le : Real.log (Nat.ceil t : ℝ) ≤ Real.log t + 1 / t := log_ceil_le_log_add_inv ht_pos
    have hlog_nn : 0 ≤ Real.log (Nat.ceil t : ℝ) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (Nat.ceil t : ℝ)) ^ 2 ≤ (Real.log t + 1 / t) ^ 2 := by nlinarith
    have hα_pos : 0 < improvedAlpha := improvedAlpha_pos
    have hβ_pos : 0 < improvedBeta := by rw [improvedBeta_def]; norm_num
    have hexp : (Real.log t + 1 / t) ^ 2 = (Real.log t) ^ 2 + 2 * Real.log t / t + 1 / t ^ 2 := by
      field_simp [ht_pos.ne']; ring
    have hcomb :
        -improvedAlpha * (Real.log t) ^ 2 - improvedBeta * Real.log t -
          2 * improvedAlpha * Real.log t / t - improvedBeta / t - improvedAlpha / t ^ 2 =
          -improvedAlpha * (Real.log t + 1 / t) ^ 2 - improvedBeta * (Real.log t + 1 / t) := by
      rw [hexp]; ring
    rw [hcomb]; nlinarith
  have hint_mid : IntervalIntegrable (fun t : ℝ ↦ lpAvgFun q (Nat.ceil t : ℝ))
      MeasureTheory.volume (y₀ / 2) (y₀ / Real.sqrt 2) :=
    intervalIntegrable_comp_ceil (fun k ↦ lpAvgFun q (k : ℝ)) _ _
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ Real.log ((11 : ℝ) / 4 * t) / 2 + 1 / (2 * t))
      MeasureTheory.volume (y₀ / 2) (y₀ / Real.sqrt 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hpos : ∀ t ∈ Set.Icc (y₀ / 2) (y₀ / Real.sqrt 2), 0 < t := fun t ht ↦ by linarith [ht.1]
    exact (((continuousOn_const.mul continuousOn_id).log
      fun t ht ↦ (mul_pos (by norm_num) (hpos t ht)).ne').div_const 2).add
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ (mul_pos (by norm_num) (hpos t ht)).ne')
  have hint_combo : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * t) + lpInterpFun q t)
      MeasureTheory.volume (y₀ / 2) (y₀ / Real.sqrt 2) :=
    ((intervalIntegrable_lpInterpFun_comp_sqrt_two q _ _).const_mul _).add
      (intervalIntegrable_lpInterpFun q _ _)
  have hint_low : IntervalIntegrable
      (fun t : ℝ ↦ -improvedAlpha * (Real.log t) ^ 2 - improvedBeta * Real.log t -
        2 * improvedAlpha * Real.log t / t - improvedBeta / t - improvedAlpha / t ^ 2)
      MeasureTheory.volume (y₀ / 2) (y₀ / Real.sqrt 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hpos : ∀ t ∈ Set.Icc (y₀ / 2) (y₀ / Real.sqrt 2), t ≠ 0 :=
      fun t ht ↦ (show 0 < t by linarith [ht.1]).ne'
    have hcl : ContinuousOn Real.log (Set.Icc (y₀ / 2) (y₀ / Real.sqrt 2)) :=
      continuousOn_id.log hpos
    exact ((((continuousOn_const.mul (hcl.pow 2)).sub (continuousOn_const.mul hcl)).sub
      ((continuousOn_const.mul hcl).div continuousOn_id hpos)).sub
      (continuousOn_const.div continuousOn_id hpos)).sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (hpos t ht))
  have hint_le_upper := intervalIntegral.integral_mono_on hab hint_mid
    (hint_log.add (hint_combo.const_mul _)) hpt_upper
  have hint_le_lower := intervalIntegral.integral_mono_on hab hint_low hint_mid hpt_lower
  have hchain :
      (1 / (y₀ / Real.sqrt 2 - y₀ / 2)) *
        ∫ t in (y₀ / 2)..(y₀ / Real.sqrt 2),
          (-improvedAlpha * (Real.log t) ^ 2 - improvedBeta * Real.log t -
            2 * improvedAlpha * Real.log t / t - improvedBeta / t - improvedAlpha / t ^ 2) ≤
      (1 / (y₀ / Real.sqrt 2 - y₀ / 2)) *
        ∫ t in (y₀ / 2)..(y₀ / Real.sqrt 2),
          (Real.log ((11 : ℝ) / 4 * t) / 2 + 1 / (2 * t) +
            (Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y₀) *
              (Real.sqrt 2 * lpInterpFun q (Real.sqrt 2 * t) + lpInterpFun q t)) :=
    mul_le_mul_of_nonneg_left (hint_le_lower.trans hint_le_upper) (by positivity)
  rw [intervalIntegral.integral_add hint_log (hint_combo.const_mul _),
    intervalIntegral.integral_const_mul, mul_add, integral_log_tail_avg hy₀_pos,
    integral_lpInterpFun_combo q hy₀_pos, integral_lower_bound_avg hy₀_pos] at hchain
  have hcoeff_simp :
      (1 / (y₀ / Real.sqrt 2 - y₀ / 2)) *
        ((Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y₀) *
          ((y₀ / 2) * (2 * lpAvgFun q y₀ - lpAvgFun q (y₀ / 2)))) =
      (1 - (4 + 2 * Real.sqrt 2) / y₀) * (2 * lpAvgFun q y₀ - lpAvgFun q (y₀ / 2)) := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv_den : 1 / (y₀ / Real.sqrt 2 - y₀ / 2) = 2 * (Real.sqrt 2 + 1) / y₀ := by
      rw [div_eq_div_iff hden_pos.ne' hy₀_pos.ne']
      have hmul : (Real.sqrt 2 + 1) * (y₀ / Real.sqrt 2 - y₀ / 2) = y₀ / 2 := by
        field_simp [hs2_pos.ne']; nlinarith [hs2_sq]
      linarith
    have hfac :
        (2 * (Real.sqrt 2 + 1) / y₀) * (Real.sqrt 2 - 1 - 2 * Real.sqrt 2 / y₀) * (y₀ / 2) =
          1 - (4 + 2 * Real.sqrt 2) / y₀ := by
      field_simp [hy₀_pos.ne']
      ring_nf; simp only [hs2_sq]; ring
    rw [hinv_den, ← mul_assoc, ← mul_assoc, hfac]
  rw [hcoeff_simp] at hchain
  have hFy₀ : lpAvgFun q y₀ ≤ -improvedAlpha * (Real.log y₀) ^ 2 - improvedBeta * Real.log y₀ := by
    have := hy₀_mem.2; dsimp only [φ] at this; linarith
  have hFy₀2 : lpAvgFun q (y₀ / 2) >
      -improvedAlpha * (Real.log (y₀ / 2)) ^ 2 - improvedBeta * Real.log (y₀ / 2) :=
    hgt_below (y₀ / 2) (by linarith) (by linarith)
  have hlog_y2 : Real.log (y₀ / 2) = Real.log y₀ - Real.log 2 :=
    Real.log_div hy₀_pos.ne' (by norm_num)
  rw [hlog_y2] at hFy₀2
  have h2F_lt :
      2 * lpAvgFun q y₀ - lpAvgFun q (y₀ / 2) <
        -improvedAlpha * (Real.log y₀) ^ 2 -
          (2 * improvedAlpha * Real.log 2 + improvedBeta) * Real.log y₀ +
          improvedAlpha * (Real.log 2) ^ 2 - improvedBeta * Real.log 2 := by
    have hexp :
        -improvedAlpha * (Real.log y₀ - Real.log 2) ^ 2 -
          improvedBeta * (Real.log y₀ - Real.log 2) =
        -improvedAlpha * (Real.log y₀) ^ 2 +
          (2 * improvedAlpha * Real.log 2 - improvedBeta) * Real.log y₀ -
          improvedAlpha * (Real.log 2) ^ 2 + improvedBeta * Real.log 2 := by ring
    linarith [hFy₀, hFy₀2, hexp]
  have hfac_pos : 0 < 1 - (4 + 2 * Real.sqrt 2) / y₀ := by
    rw [sub_pos, div_lt_one hy₀_pos]; linarith [sqrt_two_lt]
  have hstrict := mul_lt_mul_of_pos_left h2F_lt hfac_pos
  exact inductive_step_contradiction hy₀_gt (by linarith)

/-- Infinite-sequence continuous geometric-mean lower bound: if `q k ≤ q 1` for all `k ≥ 1` and `q`
is feasible for the improved LP on every finite prefix `n ≥ 1`, then
`lpAvgFun q x > -improvedAlpha * (Real.log x)^2 - improvedBeta * Real.log x` for all `x > 100`. -/
theorem claim_of_forall_isImprovedLPFeasible {q : ℕ → ℝ}
    (hle : ∀ k, 1 ≤ k → q k ≤ q 1) (hq : ∀ n, 1 ≤ n → IsImprovedLPFeasible n q)
    {x : ℝ} (hx : 100 < x) :
    lpAvgFun q x > -improvedAlpha * (Real.log x) ^ 2 - improvedBeta * Real.log x := by
  let n : ℕ := Nat.ceil x
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  exact lpAvgFun_gt_of_mem_Ioc (hq n hn1) (fun k hk ↦ hle k (Finset.mem_Icc.mp hk).1)
    ⟨hx, Nat.le_ceil x⟩

/-! ### Objective Bound for the Improved Linear Program -/

private lemma log_seven_gt : (4 * Real.log 2 + Real.log 3) / 2 < Real.log 7 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 4 * 3)
    (by norm_num : (2 : ℝ) ^ 4 * 3 < 7 ^ 2)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

private lemma log_seven_lt : Real.log 7 < (Real.log 2 + 2 * Real.log 5) / 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 7 ^ 2)
    (by norm_num : (7 : ℝ) ^ 2 < 2 * 5 ^ 2)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

private lemma geomMeanLPBound_le_improved_small {n : ℕ} (hn1 : 1 ≤ n) (hn100 : n ≤ 100) :
    geomMeanLPBound n ≤ improvedAlpha * (Real.log n) ^ 2 + improvedBeta * Real.log n := by
  by_cases hn10 : 10 ≤ n
  · have hg := geomMeanLPBound_le hn1
    have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
    have hlog100 : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
    have hu₁ : (2302 : ℝ) / 1000 ≤ Real.log n := by
      have h1 : (2302 : ℝ) / 1000 ≤ Real.log 10 := by
        rw [hlog10]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
      exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn10))
    have hu₂ : Real.log n ≤ (4606 : ℝ) / 1000 := by
      have h1 : Real.log 100 ≤ (4606 : ℝ) / 1000 := by
        rw [hlog100]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
      exact (Real.log_le_log (by positivity) (by exact_mod_cast hn100)).trans h1
    have hc_pos : 0 < 1 / 4 - improvedAlpha := by linarith [improvedAlpha_lt]
    have hα := improvedAlpha_gt
    have hβ : improvedBeta = 41 / 100 := improvedBeta_def
    have hq := quad_neg_on_Icc (b := improvedBeta) (d := Real.log 2) hc_pos hu₁ hu₂
      (by rw [hβ]; nlinarith [Real.log_two_lt_d9])
      (by rw [hβ]; nlinarith [Real.log_two_lt_d9])
    linarith
  · have hα := improvedAlpha_gt
    have hβ : improvedBeta = 41 / 100 := improvedBeta_def
    have hl2_lo := Real.log_two_gt_d9
    have hl2_hi := Real.log_two_lt_d9
    have hl3_lo := Real.log_three_gt_d9
    have hl3_hi := Real.log_three_lt_d9
    have hl4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
    have hl5_lo := Real.log_five_gt_d9
    have hl5_hi := Real.log_five_lt_d9
    have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hl7_lo := log_seven_gt
    have hl7_hi := log_seven_lt
    have hl8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have hl9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    · simp
    · rw [geomMeanLPBound_def, Finset.Icc_self, Finset.sum_singleton, hβ]
      norm_num; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 5 = {2, 3, 4, 5} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 6 = {2, 3, 4, 5, 6} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 7 = {2, 3, 4, 5, 6, 7} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 8 = {2, 3, 4, 5, 6, 7, 8} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith
    · rw [geomMeanLPBound_def, show Finset.Icc (2 : ℕ) 9 = {2, 3, 4, 5, 6, 7, 8, 9} by decide, hβ]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; nlinarith

/-- Objective upper bound for the improved linear program under the pivot-dominance assumption
`q k ≤ q 1` for `1 ≤ k ≤ n`. -/
theorem improvedLP_diff_le_of_le_first {n : ℕ} (hn : 1 ≤ n) {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) (hle : ∀ k ∈ Finset.Icc 1 n, q k ≤ q 1) :
    q 1 - q n ≤ improvedAlpha * (Real.log n) ^ 2 + (improvedBeta + 1 / 2) * Real.log n := by
  have hwilk : IsWilkinsonLPFeasible n q := (isImprovedLPFeasible_def n q).mp hq |>.1
  by_cases hn100 : n ≤ 100
  · have hw := wilkinson_lp_le hn hwilk
    have hg := geomMeanLPBound_le_improved_small hn hn100
    rw [wilkinsonLPBound_def] at hw
    rw [geomMeanLPBound_def] at hg
    linarith
  · push Not at hn100
    have hclaim := lpAvgFun_gt_of_mem_Ioc hq hle
      (x := (n : ℝ)) ⟨by exact_mod_cast hn100, le_rfl⟩
    rw [lpAvgFun_natCast] at hclaim
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 n, (q k - q 1) = (∑ k ∈ Finset.Icc 1 n, q k) - (n : ℝ) * q 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]; simp
    have hlp_n := (isWilkinsonLPFeasible_def n q).mp hwilk n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
    have hdiv : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (q k - q 1) ≤
        Real.log n / 2 + q n - q 1 := by
      rw [hsum_eq, one_div_mul_eq_div, div_le_iff₀ hn_pos]
      linarith
    linarith

end Papers.arxiv_2312_00994

end
