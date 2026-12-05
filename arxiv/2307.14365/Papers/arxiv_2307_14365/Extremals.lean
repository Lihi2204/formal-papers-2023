module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
   univalent functions", arXiv:2307.14365, https://arxiv.org/abs/2307.14365. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14365.Coefficients
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import Mathlib.Analysis.Complex.HasPrimitives

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Sharp Extremal Functions and Theorem 3.1 Sharpness Erratum

Extremal functions witnessing the sharp bounds on `hankel21InvLogCoeff` ($H_{2,1}(F_{f^{-1}}/2)$)
in Sections 3–5 of Mandal and Ahamed (`arXiv:2307.14365`), and the Theorem 3.1 sharpness erratum:

1. `starlikeHalfExtremal` in `Complex.IsStarlikeOfOrder (1 / 2)` with
   `‖hankel21InvLogCoeff starlikeHalfExtremal‖ = 19 / 288`.
2. `paperStarlikeBeta = Real.sqrt 19 / (3 * Real.sqrt 2)`: `1 < paperStarlikeBeta`, pole at
   `((18 / 19 : ℝ) ^ (1 / 4 : ℝ) : ℂ) ∈ ball 0 1`, negative real part at `(99 / 100 : ℂ)`, and
   `not_exists_isStarlikeOfOrder_half_logDeriv_eq_paperBeta` (`\label{th-3.1}`,
   `main.tex:531-535`).
3. `convexHalfExtremal` via `Complex.wedgeIntegral` in `Complex.IsConvexOfOrder (1 / 2)`
   (`‖hankel21InvLogCoeff‖ = 1 / 144`, `main.tex:603-606`).
4. `boundedTurningHalfExtremal` in `IsBoundedTurningOfOrder (1 / 2)`
   (`‖hankel21InvLogCoeff‖ = 1 / 36`, `main.tex:675-678`).
-/

public section

open Complex Metric Set Filter Topology

namespace Papers.arxiv_2307_14365

section Helpers

private lemma hasDerivAt_iteratedDeriv {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (z : ℂ) (hz : z ∈ U) (n : ℕ) :
    HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F z) z := by
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F) U := fun k ↦ by
    induction k with
    | zero => simpa using hF
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
  rw [iteratedDeriv_succ]
  exact ((hdiff n).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma taylorCoeffZero_id_mul_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * g z) (n + 1) = taylorCoeffZero g n := by
  let a : ℕ → ℂ | 0 => 0 | k + 1 => taylorCoeffZero g k
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m) (z * g z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1]
    simpa [a] using ((hasSum_taylorCoeffZero_mul_pow hg hz).mul_left z).congr_fun fun _ ↦ by ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

private lemma taylorCoeffZero_succ_of_deriv_eventuallyEq {f g : ℂ → ℂ}
    (hev : deriv f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    taylorCoeffZero f (n + 1) = taylorCoeffZero g n / (n + 1 : ℂ) := by
  rw [taylorCoeffZero_def, iteratedDeriv_succ', hev.iteratedDeriv_eq, taylorCoeffZero_def,
    Nat.factorial_succ]
  push_cast
  field_simp [Nat.succ_ne_zero n, Nat.factorial_ne_zero n]

private lemma one_add_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  have hneg : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  simpa [sub_neg_eq_add] using Complex.one_sub_mem_slitPlane_of_mem_ball hneg

private lemma sq_mem_ball_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow] at *; nlinarith [norm_nonneg z]

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero
    (Complex.one_sub_mem_slitPlane_of_mem_ball (sq_mem_ball_of_mem_ball hz))

private lemma hasDerivAt_log_one_add {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) (1 + z)⁻¹ z := by
  have h := (Complex.hasDerivAt_log hz).comp z ((hasDerivAt_id' z).const_add 1)
  change HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) ((1 + z)⁻¹ * 1) z at h
  simpa only [mul_one] using h

private lemma taylorCoeffZero_of_ode {g : ℂ → ℂ} {c : ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - z ^ 2) * deriv g z = (z + c) * g z) :
    taylorCoeffZero g 1 = c ∧
      taylorCoeffZero g 2 = (1 + c ^ 2) / 2 ∧
      taylorCoeffZero g 3 = c * (5 + c ^ 2) / 6 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd := hasDerivAt_iteratedDeriv isOpen_ball hg
  have hode0 : (fun z ↦ (1 - z ^ 2) * iteratedDeriv 1 g z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (z + c) * g z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun z hz ↦ by
      rw [iteratedDeriv_one]; exact hode z hz
  have hode1 : (fun z ↦ -2 * z * iteratedDeriv 1 g z + (1 - z ^ 2) * iteratedDeriv 2 g z)
      =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z + (z + c) * iteratedDeriv 1 g z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hode0.eventuallyEq_nhds] with z hz heq
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ w + c) 1 z := by
      simpa using (hasDerivAt_id' z).add_const c
    have hEq := (h1.fun_mul (hd z hz 1)).deriv.symm.trans
      (heq.deriv_eq.trans (h2.fun_mul (hd z hz 0)).deriv)
    simp only [iteratedDeriv_zero, one_mul] at hEq; linear_combination hEq
  have hode2 :
      (fun z ↦ -2 * iteratedDeriv 1 g z - 4 * z * iteratedDeriv 2 g z +
        (1 - z ^ 2) * iteratedDeriv 3 g z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * iteratedDeriv 1 g z + (z + c) * iteratedDeriv 2 g z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hode1.eventuallyEq_nhds] with z hz heq
    have h1 : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
      simpa using (hasDerivAt_id' z).const_mul (-2 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub (1 : ℂ)
    have h3 : HasDerivAt (fun w : ℂ ↦ w + c) 1 z := by
      simpa using (hasDerivAt_id' z).add_const c
    have hEq := ((h1.fun_mul (hd z hz 1)).fun_add (h2.fun_mul (hd z hz 2))).deriv.symm.trans
      (heq.deriv_eq.trans ((hd z hz 0).fun_add (h3.fun_mul (hd z hz 1))).deriv)
    simp only [one_mul] at hEq; linear_combination hEq
  have hg1 : iteratedDeriv 1 g 0 = c := by
    have h := hode0.self_of_nhds; dsimp only at h; rw [hg0] at h; linear_combination h
  have hg2 : iteratedDeriv 2 g 0 = 1 + c ^ 2 := by
    have h := hode1.self_of_nhds; dsimp only at h; rw [hg0, hg1] at h; linear_combination h
  have hg3 : iteratedDeriv 3 g 0 = c * (5 + c ^ 2) := by
    have h := hode2.self_of_nhds; dsimp only at h; rw [hg1, hg2] at h; linear_combination h
  exact ⟨by simp [taylorCoeffZero_def, hg1], by simp [taylorCoeffZero_def, Nat.factorial, hg2],
    by simp [taylorCoeffZero_def, Nat.factorial, hg3]⟩

end Helpers

/-! ### Section 1: True extremal for $\mathcal{S}^*(1/2)$ -/

section StarlikeExtremal

/-- The sharp extremal function `f_* ∈ S*(1/2)` with
`‖hankel21InvLogCoeff starlikeHalfExtremal‖ = 19 / 288`. -/
noncomputable def starlikeHalfExtremal (z : ℂ) : ℂ :=
  z * Complex.exp
    ((-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 - z) +
      (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 + z))

/-- Definitional formula for `starlikeHalfExtremal`. -/
theorem starlikeHalfExtremal_def :
    starlikeHalfExtremal = fun z ↦
      z * Complex.exp
        ((-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 - z) +
          (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 + z)) :=
  funext fun _ ↦ by rw [starlikeHalfExtremal]

/-- Pointwise evaluation formula for `starlikeHalfExtremal`. -/
theorem starlikeHalfExtremal_apply (z : ℂ) :
    starlikeHalfExtremal z =
      z * Complex.exp
        ((-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 - z) +
          (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 + z)) := by
  rw [starlikeHalfExtremal]

/-- `starlikeHalfExtremal 0 = 0`. -/
@[simp]
theorem starlikeHalfExtremal_zero : starlikeHalfExtremal 0 = 0 := by
  simp [starlikeHalfExtremal_apply]

private noncomputable def starlikeHalfExp (z : ℂ) : ℂ :=
  Complex.exp
    ((-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 - z) +
      (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 + z))

private lemma starlikeHalfExp_eq (z : ℂ) :
    starlikeHalfExp z =
      Complex.exp
        ((-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 - z) +
          (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 + z)) := by
  rw [starlikeHalfExp]

private lemma starlikeHalfExtremal_eq_mul_exp (z : ℂ) :
    starlikeHalfExtremal z = z * starlikeHalfExp z := by
  rw [starlikeHalfExtremal_apply, starlikeHalfExp_eq]

private lemma hasDerivAt_starlikeHalfExp {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt starlikeHalfExp
      ((z + 1 / (Real.sqrt 6 : ℂ)) / (1 - z ^ 2) * starlikeHalfExp z) z := by
  have h1m : 1 - z ∈ Complex.slitPlane := Complex.one_sub_mem_slitPlane_of_mem_ball hz
  have h1p : 1 + z ∈ Complex.slitPlane := one_add_mem_slitPlane_of_mem_ball hz
  have hlog :
      HasDerivAt
        (fun w : ℂ ↦
          (-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 - w) +
            (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))) * Complex.log (1 + w))
        ((z + 1 / (Real.sqrt 6 : ℂ)) / (1 - z ^ 2)) z := by
    refine ((Complex.hasDerivAt_log_one_sub h1m).const_mul (-1 / 2 - 1 / (2 * (Real.sqrt 6 : ℂ)))
      |>.add ((hasDerivAt_log_one_add h1p).const_mul
        (-1 / 2 + 1 / (2 * (Real.sqrt 6 : ℂ))))).congr_deriv ?_
    have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [Complex.slitPlane_ne_zero h1m, Complex.slitPlane_ne_zero h1p,
      one_sub_sq_ne_zero_of_mem_ball hz, hs6_ne]
    ring
  rw [show starlikeHalfExp = _ from funext starlikeHalfExp_eq]
  simpa [starlikeHalfExp_eq, mul_comm] using hlog.cexp

private lemma differentiableOn_starlikeHalfExp :
    DifferentiableOn ℂ starlikeHalfExp (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_starlikeHalfExp hz).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_starlikeHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt starlikeHalfExtremal
      (starlikeHalfExp z +
        z * ((z + 1 / (Real.sqrt 6 : ℂ)) / (1 - z ^ 2) * starlikeHalfExp z)) z := by
  rw [show starlikeHalfExtremal = _ from funext starlikeHalfExtremal_eq_mul_exp]
  simpa [one_mul] using (hasDerivAt_id' z).fun_mul (hasDerivAt_starlikeHalfExp hz)

/-- `starlikeHalfExtremal` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_starlikeHalfExtremal :
    Complex.IsNormalizedAnalytic starlikeHalfExtremal := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨fun _ hz ↦ (hasDerivAt_starlikeHalfExtremal hz).differentiableAt.differentiableWithinAt,
    starlikeHalfExtremal_zero, ?_⟩
  simpa [starlikeHalfExp_eq] using
    (hasDerivAt_starlikeHalfExtremal (mem_ball_self one_pos)).deriv

/-- Everywhere on `ℂ`, `dslope starlikeHalfExtremal 0` is nonzero. -/
theorem dslope_starlikeHalfExtremal_zero_ne_zero (z : ℂ) :
    dslope starlikeHalfExtremal 0 z ≠ 0 := by
  by_cases hz : z = 0
  · subst hz; rw [dslope_same, isNormalizedAnalytic_starlikeHalfExtremal.deriv_zero]
    exact one_ne_zero
  · rw [dslope_of_ne _ hz, slope_def_field, starlikeHalfExtremal_zero, sub_zero, sub_zero,
      starlikeHalfExtremal_eq_mul_exp, mul_div_cancel_left₀ _ hz, starlikeHalfExp_eq]
    exact Complex.exp_ne_zero _

private lemma dslope_starlikeHalfExtremal_eq :
    dslope starlikeHalfExtremal 0 = starlikeHalfExp := by
  ext z
  by_cases hz : z = 0
  · subst hz; rw [dslope_same, isNormalizedAnalytic_starlikeHalfExtremal.deriv_zero]
    simp [starlikeHalfExp_eq]
  · rw [dslope_of_ne _ hz, slope_def_field, starlikeHalfExtremal_zero, sub_zero, sub_zero,
      starlikeHalfExtremal_eq_mul_exp, mul_div_cancel_left₀ _ hz]

/-- On `Metric.ball (0 : ℂ) 1`, `Complex.logDerivNormalized starlikeHalfExtremal z` equals
`(1 + z / (Real.sqrt 6 : ℂ)) / (1 - z ^ 2)`. -/
theorem logDerivNormalized_starlikeHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.logDerivNormalized starlikeHalfExtremal z =
      (1 + z / (Real.sqrt 6 : ℂ)) / (1 - z ^ 2) := by
  rw [logDerivNormalized_def, dslope_starlikeHalfExtremal_eq,
    (hasDerivAt_starlikeHalfExp hz).deriv]
  have hexp : starlikeHalfExp z ≠ 0 := by rw [starlikeHalfExp_eq]; exact Complex.exp_ne_zero _
  field_simp [hexp, one_sub_sq_ne_zero_of_mem_ball hz]
  ring

/-- The true extremal `starlikeHalfExtremal` belongs to `Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isStarlikeOfOrder_half_starlikeHalfExtremal :
    Complex.IsStarlikeOfOrder (1 / 2) starlikeHalfExtremal := by
  let t : ℝ := 1 / Real.sqrt 6
  have hs6_gt_one : 1 < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht_pos : 0 < t := div_pos one_pos (zero_lt_one.trans hs6_gt_one)
  have ht_norm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (div_lt_one (zero_lt_one.trans hs6_gt_one)).mpr hs6_gt_one
  have hp := Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo ht_norm
    (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
  rw [isStarlikeOfOrder_iff]
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr isNormalizedAnalytic_starlikeHalfExtremal,
    fun z _ ↦ dslope_starlikeHalfExtremal_zero_ne_zero z, fun z hz ↦ ?_⟩
  have ht_eq : (Real.sqrt 6 : ℂ)⁻¹ = (t : ℂ) := by dsimp only [t]; push_cast; rw [one_div]
  have hlog : Complex.logDerivNormalized starlikeHalfExtremal z =
      (Complex.caratheodoryExtremalTwo (t : ℂ) 1 z + 1) / ((2 : ℝ) : ℂ) := by
    rw [logDerivNormalized_starlikeHalfExtremal hz, Complex.caratheodoryExtremalTwo_apply,
      Complex.conj_ofReal, div_eq_mul_inv z (Real.sqrt 6 : ℂ), ht_eq]
    norm_num; field_simp [one_sub_sq_ne_zero_of_mem_ball hz]; ring
  rw [hlog, div_ofReal_re, add_re, one_re]
  linarith [hp.re_pos hz]

private lemma starlikeHalfExp_taylorCoeffs :
    taylorCoeffZero starlikeHalfExp 1 = 1 / (Real.sqrt 6 : ℂ) ∧
      taylorCoeffZero starlikeHalfExp 2 = 7 / 12 ∧
      taylorCoeffZero starlikeHalfExp 3 = 31 / (36 * (Real.sqrt 6 : ℂ)) := by
  have hc := taylorCoeffZero_of_ode (c := 1 / (Real.sqrt 6 : ℂ))
    differentiableOn_starlikeHalfExp (by simp [starlikeHalfExp_eq]) fun z hz ↦ by
      rw [(hasDerivAt_starlikeHalfExp hz).deriv]
      field_simp [one_sub_sq_ne_zero_of_mem_ball hz]
  have hs6_sq : (1 / (Real.sqrt 6 : ℂ)) ^ 2 = 1 / 6 := by
    rw [one_div, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hc.1, by rw [hc.2.1, hs6_sq]; norm_num, by rw [hc.2.2, hs6_sq]; ring⟩

/-- Second Taylor coefficient at `0` of `starlikeHalfExtremal`. -/
theorem taylorCoeffZero_starlikeHalfExtremal_two :
    taylorCoeffZero starlikeHalfExtremal 2 = 1 / (Real.sqrt 6 : ℂ) := by
  rw [show starlikeHalfExtremal = _ from funext starlikeHalfExtremal_eq_mul_exp]
  exact (taylorCoeffZero_id_mul_succ differentiableOn_starlikeHalfExp 1).trans
    starlikeHalfExp_taylorCoeffs.1

/-- Third Taylor coefficient at `0` of `starlikeHalfExtremal`. -/
theorem taylorCoeffZero_starlikeHalfExtremal_three :
    taylorCoeffZero starlikeHalfExtremal 3 = 7 / 12 := by
  rw [show starlikeHalfExtremal = _ from funext starlikeHalfExtremal_eq_mul_exp]
  exact (taylorCoeffZero_id_mul_succ differentiableOn_starlikeHalfExp 2).trans
    starlikeHalfExp_taylorCoeffs.2.1

/-- Fourth Taylor coefficient at `0` of `starlikeHalfExtremal`. -/
theorem taylorCoeffZero_starlikeHalfExtremal_four :
    taylorCoeffZero starlikeHalfExtremal 4 = 31 / (36 * (Real.sqrt 6 : ℂ)) := by
  rw [show starlikeHalfExtremal = _ from funext starlikeHalfExtremal_eq_mul_exp]
  exact (taylorCoeffZero_id_mul_succ differentiableOn_starlikeHalfExp 3).trans
    starlikeHalfExp_taylorCoeffs.2.2

/-- Exact value of `hankel21InvLogCoeff starlikeHalfExtremal`. -/
theorem hankel21InvLogCoeff_starlikeHalfExtremal :
    hankel21InvLogCoeff starlikeHalfExtremal = -(19 / 288 : ℂ) := by
  rw [hankel21InvLogCoeff_eq_taylorCoeffZero isNormalizedAnalytic_starlikeHalfExtremal,
    taylorCoeffZero_starlikeHalfExtremal_two, taylorCoeffZero_starlikeHalfExtremal_three,
    taylorCoeffZero_starlikeHalfExtremal_four]
  have hs6_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs6_pow4 : (Real.sqrt 6 : ℂ) ^ 4 = 36 := by
    rw [show (Real.sqrt 6 : ℂ) ^ 4 = ((Real.sqrt 6 : ℂ) ^ 2) ^ 2 by ring, hs6_sq]; norm_num
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs6_ne]; rw [hs6_sq, hs6_pow4]; norm_num

/-- Sharpness witness for starlike functions of order `1 / 2`:
`‖hankel21InvLogCoeff starlikeHalfExtremal‖ = 19 / 288`. -/
theorem norm_hankel21InvLogCoeff_starlikeHalfExtremal :
    ‖hankel21InvLogCoeff starlikeHalfExtremal‖ = 19 / 288 := by
  rw [hankel21InvLogCoeff_starlikeHalfExtremal, norm_neg]; norm_num

end StarlikeExtremal

/-! ### Section 2: Sharpness erratum for $\mathcal{S}^*(1/2)$ (`paperStarlikeBeta`) -/

section Theorem31Erratum

/-- The coefficient parameter $\beta = \sqrt{19} / (3 \sqrt{2})$ from the proposed sharpness
candidate for starlike functions of order `1 / 2`. -/
noncomputable def paperStarlikeBeta : ℝ := Real.sqrt 19 / (3 * Real.sqrt 2)

/-- Definitional formula for `paperStarlikeBeta`. -/
theorem paperStarlikeBeta_def : paperStarlikeBeta = Real.sqrt 19 / (3 * Real.sqrt 2) := by
  rw [paperStarlikeBeta]

private lemma paperStarlikeBeta_pos : 0 < paperStarlikeBeta := by
  rw [paperStarlikeBeta_def]; positivity

private lemma paperStarlikeBeta_sq : paperStarlikeBeta ^ 2 = 19 / 18 := by
  rw [paperStarlikeBeta_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- `1 < paperStarlikeBeta`. -/
theorem one_lt_paperStarlikeBeta : 1 < paperStarlikeBeta := by
  nlinarith [paperStarlikeBeta_pos, paperStarlikeBeta_sq]

/-- The point `z₀ = ((18 / 19 : ℝ) ^ (1 / 4 : ℝ) : ℂ)` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem paperStarlikeBeta_pole_mem_ball :
    (((18 / 19 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- `1 - (paperStarlikeBeta : ℂ) * z₀ ^ 2 = 0` at `z₀ = ((18 / 19 : ℝ) ^ (1 / 4 : ℝ) : ℂ)`. -/
theorem one_sub_paperStarlikeBeta_mul_pole_sq :
    1 - (paperStarlikeBeta : ℂ) * (((18 / 19 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 2 = 0 := by
  let x₀ : ℝ := (18 / 19 : ℝ) ^ (1 / 4 : ℝ)
  have hx₀_pow4 : x₀ ^ 4 = 18 / 19 := by
    dsimp only [x₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hprod_sq : (paperStarlikeBeta * x₀ ^ 2) ^ 2 = 1 := by
    calc (paperStarlikeBeta * x₀ ^ 2) ^ 2 = paperStarlikeBeta ^ 2 * x₀ ^ 4 := by ring
      _ = 1 := by rw [paperStarlikeBeta_sq, hx₀_pow4]; norm_num
  have hprod : paperStarlikeBeta * x₀ ^ 2 = 1 := by
    nlinarith [mul_pos paperStarlikeBeta_pos
      (sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 18 / 19) (1 / 4)))]
  rw [show 1 - (paperStarlikeBeta : ℂ) * (x₀ : ℂ) ^ 2 =
      ((1 - paperStarlikeBeta * x₀ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    hprod, sub_self, Complex.ofReal_zero]

/-- Existence of a unit-disc pole `z₀ ∈ ball 0 1` with `1 - β * z₀ ^ 2 = 0`. -/
theorem exists_mem_ball_one_sub_paperStarlikeBeta_sq_eq_zero :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, 1 - (paperStarlikeBeta : ℂ) * z₀ ^ 2 = 0 :=
  ⟨_, paperStarlikeBeta_pole_mem_ball, one_sub_paperStarlikeBeta_mul_pole_sq⟩

/-- The point `(99 / 100 : ℂ)` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem paperStarlikeBeta_negRe_mem_ball : (99 / 100 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [show (99 / 100 : ℂ) = ((99 / 100 : ℝ) : ℂ) by push_cast; rfl, mem_ball_zero_iff,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num

private lemma one_sub_paperStarlikeBeta_mul_negRe_lt_zero :
    1 - paperStarlikeBeta * (99 / 100 : ℝ) ^ 2 < 0 := by
  have hprod_sq : 1 < (paperStarlikeBeta * (99 / 100 : ℝ) ^ 2) ^ 2 := by
    calc (1 : ℝ) < (19 / 18 : ℝ) * (99 / 100 : ℝ) ^ 4 := by norm_num
      _ = (paperStarlikeBeta * (99 / 100 : ℝ) ^ 2) ^ 2 := by rw [← paperStarlikeBeta_sq]; ring
  nlinarith [mul_nonneg paperStarlikeBeta_pos.le (sq_nonneg (99 / 100 : ℝ))]

/-- At `(99 / 100 : ℂ)`, `1 - (paperStarlikeBeta : ℂ) * (99 / 100 : ℂ) ^ 2 ≠ 0`. -/
theorem one_sub_paperStarlikeBeta_mul_negRe_sq_ne_zero :
    1 - (paperStarlikeBeta : ℂ) * (99 / 100 : ℂ) ^ 2 ≠ 0 := by
  rw [show 1 - (paperStarlikeBeta : ℂ) * (99 / 100 : ℂ) ^ 2 =
      ((1 - paperStarlikeBeta * (99 / 100 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr one_sub_paperStarlikeBeta_mul_negRe_lt_zero.ne

/-- At `(99 / 100 : ℂ)`, `((1 - (paperStarlikeBeta : ℂ) * (99 / 100 : ℂ) ^ 2)⁻¹).re < 0`. -/
theorem re_inv_one_sub_paperStarlikeBeta_mul_negRe_sq_lt_zero :
    ((1 - (paperStarlikeBeta : ℂ) * (99 / 100 : ℂ) ^ 2)⁻¹).re < 0 := by
  rw [show (1 - (paperStarlikeBeta : ℂ) * (99 / 100 : ℂ) ^ 2)⁻¹ =
      (((1 - paperStarlikeBeta * (99 / 100 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  exact inv_lt_zero.mpr one_sub_paperStarlikeBeta_mul_negRe_lt_zero

/-- Existence of `z₁ ∈ ball 0 1` where `1 - β * z₁ ^ 2 ≠ 0` and `(1 - β * z₁ ^ 2)⁻¹` has
negative real part. -/
theorem exists_mem_ball_re_inv_one_sub_paperStarlikeBeta_sq_neg :
    ∃ z₁ ∈ Metric.ball (0 : ℂ) 1,
      1 - (paperStarlikeBeta : ℂ) * z₁ ^ 2 ≠ 0 ∧
        ((1 - (paperStarlikeBeta : ℂ) * z₁ ^ 2)⁻¹).re < 0 :=
  ⟨(99 / 100 : ℂ), paperStarlikeBeta_negRe_mem_ball,
    one_sub_paperStarlikeBeta_mul_negRe_sq_ne_zero,
    re_inv_one_sub_paperStarlikeBeta_mul_negRe_sq_lt_zero⟩

/-- No function `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` can satisfy
`z * deriv f z / f z = 1 / (1 - (paperStarlikeBeta : ℂ) * z ^ 2)` on
`Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem not_exists_isStarlikeOfOrder_half_logDeriv_eq_paperBeta :
    ¬ ∃ f : ℂ → ℂ, Complex.IsStarlikeOfOrder (1 / 2) f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        z * deriv f z / f z = 1 / (1 - (paperStarlikeBeta : ℂ) * z ^ 2) := by
  rintro ⟨f, hf, hEq⟩
  obtain ⟨z₀, hz₀_mem, hz₀_root⟩ := exists_mem_ball_one_sub_paperStarlikeBeta_sq_eq_zero
  have hnorm : Complex.IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have hdiff_log : DifferentiableOn ℂ (Complex.logDerivNormalized f) (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hnorm.differentiableOn
      hf.2.1
  have hz₀_ne0 : z₀ ≠ 0 := fun h0 ↦ by rw [h0] at hz₀_root; norm_num at hz₀_root
  have hcont : ContinuousAt
      (fun w : ℂ ↦ (1 - (paperStarlikeBeta : ℂ) * w ^ 2) * Complex.logDerivNormalized f w) z₀ :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt).mul
      (hdiff_log.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀_mem))
  have htend0 : Tendsto
      (fun w : ℂ ↦ (1 - (paperStarlikeBeta : ℂ) * w ^ 2) * Complex.logDerivNormalized f w)
      (𝓝[≠] z₀) (𝓝 0) := by
    simpa [hz₀_root] using hcont.continuousWithinAt.tendsto
  have hev_one :
      (fun w : ℂ ↦ (1 - (paperStarlikeBeta : ℂ) * w ^ 2) * Complex.logDerivNormalized f w)
        =ᶠ[𝓝[≠] z₀] fun _ ↦ (1 : ℂ) := by
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ ({0, -z₀} : Set ℂ)ᶜ) :=
      isOpen_ball.inter (({0, -z₀} : Set ℂ).toFinite.isClosed.isOpen_compl)
    have hz₀_in : z₀ ∈ Metric.ball (0 : ℂ) 1 ∩ ({0, -z₀} : Set ℂ)ᶜ :=
      ⟨hz₀_mem, by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hz₀_ne0, fun hneg ↦ hz₀_ne0 ((mul_eq_zero.mp (by linear_combination hneg :
          (2 : ℂ) * z₀ = 0)).resolve_left (by norm_num))⟩⟩
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz₀_in), self_mem_nhdsWithin] with
      w ⟨hw_ball, hw_compl⟩ hw_ne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw_compl
    have hden_ne : 1 - (paperStarlikeBeta : ℂ) * w ^ 2 ≠ 0 := by
      intro hden0
      have hsq : w ^ 2 - z₀ ^ 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination -hden0 + hz₀_root :
          (paperStarlikeBeta : ℂ) * (w ^ 2 - z₀ ^ 2) = 0)).resolve_left
          (Complex.ofReal_ne_zero.mpr paperStarlikeBeta_pos.ne')
      rcases mul_eq_zero.mp (by linear_combination hsq : (w - z₀) * (w + z₀) = 0) with h1 | h2
      · exact hw_ne (sub_eq_zero.mp h1)
      · exact hw_compl.2 (eq_neg_of_add_eq_zero_left h2)
    have hfw_ne : f w ≠ 0 := by
      rw [hnorm.eq_mul_dslope w]; exact mul_ne_zero hw_compl.1 (hf.2.1 w hw_ball)
    have hdiff_w : DifferentiableAt ℂ f w :=
      hnorm.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_ball)
    rw [logDerivNormalized_eq_mul_deriv_div hdiff_w hnorm.map_zero hw_compl.1 hfw_ne,
      hEq w hw_ball hw_compl.1, one_div, mul_inv_cancel₀ hden_ne]
  exact zero_ne_one (tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' hev_one.symm))

/-- Non-vacuity witness: `Complex.IsStarlikeOfOrder (1 / 2)` is genuinely inhabited. -/
theorem exists_isStarlikeOfOrder_half :
    ∃ f : ℂ → ℂ, Complex.IsStarlikeOfOrder (1 / 2) f :=
  ⟨starlikeHalfExtremal, isStarlikeOfOrder_half_starlikeHalfExtremal⟩

end Theorem31Erratum

/-! ### Section 3: True extremal for $\mathcal{S}^c(1/2)$ -/

section ConvexExtremal

/-- The sharp extremal function `f_c ∈ S^c(1/2)` with
`‖hankel21InvLogCoeff convexHalfExtremal‖ = 1 / 144`. -/
noncomputable def convexHalfExtremal (z : ℂ) : ℂ :=
  Complex.wedgeIntegral 0 z (fun w ↦ Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - w ^ 2)))

/-- Definitional formula for `convexHalfExtremal`. -/
theorem convexHalfExtremal_def :
    convexHalfExtremal = fun z ↦
      Complex.wedgeIntegral 0 z
        (fun w ↦ Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - w ^ 2))) :=
  funext fun _ ↦ by rw [convexHalfExtremal]

/-- Pointwise evaluation formula for `convexHalfExtremal`. -/
theorem convexHalfExtremal_apply (z : ℂ) :
    convexHalfExtremal z =
      Complex.wedgeIntegral 0 z
        (fun w ↦ Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - w ^ 2))) := by
  rw [convexHalfExtremal]

/-- `convexHalfExtremal 0 = 0`. -/
@[simp]
theorem convexHalfExtremal_zero : convexHalfExtremal 0 = 0 := by
  simp [convexHalfExtremal_apply, Complex.wedgeIntegral]

private noncomputable def convexHalfIntegrand (w : ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - w ^ 2))

private lemma convexHalfIntegrand_eq (w : ℂ) :
    convexHalfIntegrand w = Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - w ^ 2)) := by
  rw [convexHalfIntegrand]

private lemma hasDerivAt_convexHalfIntegrand {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt convexHalfIntegrand (z / (1 - z ^ 2) * convexHalfIntegrand z) z := by
  have h1m : 1 - z ^ 2 ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_of_mem_ball (sq_mem_ball_of_mem_ball hz)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ -(1 / 2 : ℂ) * Complex.log (1 - w ^ 2))
      (z / (1 - z ^ 2)) z := by
    refine (((Complex.hasDerivAt_log h1m).comp z hsub).const_mul (-(1 / 2 : ℂ))).congr_deriv ?_
    field_simp [Complex.slitPlane_ne_zero h1m]
  rw [show convexHalfIntegrand = _ from funext convexHalfIntegrand_eq]
  simpa [convexHalfIntegrand_eq, mul_comm] using hlog.cexp

private lemma differentiableOn_convexHalfIntegrand :
    DifferentiableOn ℂ convexHalfIntegrand (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_convexHalfIntegrand hz).differentiableAt.differentiableWithinAt

/-- For `z ∈ Metric.ball (0 : ℂ) 1`, `convexHalfExtremal` has derivative
`Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z ^ 2))`. -/
theorem hasDerivAt_convexHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt convexHalfExtremal (Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z ^ 2))) z := by
  have hfun : convexHalfExtremal = fun w : ℂ ↦ Complex.wedgeIntegral 0 w convexHalfIntegrand := by
    ext w; rw [convexHalfExtremal_apply, ← funext convexHalfIntegrand_eq]
  rw [hfun]
  exact differentiableOn_convexHalfIntegrand.isConservativeOn.hasDerivAt_wedgeIntegral
    differentiableOn_convexHalfIntegrand.continuousOn hz

/-- On `Metric.ball (0 : ℂ) 1`, `deriv convexHalfExtremal z` equals
`Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z ^ 2))`. -/
theorem deriv_convexHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv convexHalfExtremal z = Complex.exp (-(1 / 2 : ℂ) * Complex.log (1 - z ^ 2)) :=
  (hasDerivAt_convexHalfExtremal hz).deriv

/-- `convexHalfExtremal` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_convexHalfExtremal :
    Complex.IsNormalizedAnalytic convexHalfExtremal := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨fun _ hz ↦ (hasDerivAt_convexHalfExtremal hz).differentiableAt.differentiableWithinAt,
    convexHalfExtremal_zero, ?_⟩
  rw [deriv_convexHalfExtremal (mem_ball_self one_pos)]; simp

/-- On `Metric.ball (0 : ℂ) 1`, `1 + z * f_c''(z) / f_c'(z) = (1 - z ^ 2)⁻¹`. -/
theorem one_add_mul_deriv_div_convexHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv convexHalfExtremal) z / deriv convexHalfExtremal z = (1 - z ^ 2)⁻¹ := by
  have hev : deriv convexHalfExtremal =ᶠ[𝓝 z] convexHalfIntegrand :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      rw [deriv_convexHalfExtremal hw, convexHalfIntegrand_eq]
  rw [hev.deriv_eq, (hasDerivAt_convexHalfIntegrand hz).deriv, deriv_convexHalfExtremal hz,
    ← convexHalfIntegrand_eq]
  have hexp : convexHalfIntegrand z ≠ 0 := by
    rw [convexHalfIntegrand_eq]; exact Complex.exp_ne_zero _
  field_simp [hexp, one_sub_sq_ne_zero_of_mem_ball hz]; ring

/-- The extremal `convexHalfExtremal` belongs to `Complex.IsConvexOfOrder (1 / 2)`. -/
theorem isConvexOfOrder_half_convexHalfExtremal :
    Complex.IsConvexOfOrder (1 / 2) convexHalfExtremal := by
  rw [isConvexOfOrder_iff]
  refine ⟨isNormalizedAnalytic_convexHalfExtremal, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [deriv_convexHalfExtremal hz]; exact Complex.exp_ne_zero _
  · rw [one_add_mul_deriv_div_convexHalfExtremal hz]
    exact Complex.one_half_lt_re_inv_one_sub (sq_mem_ball_of_mem_ball hz)

private lemma convexHalfIntegrand_taylorCoeffs :
    taylorCoeffZero convexHalfIntegrand 1 = 0 ∧
      taylorCoeffZero convexHalfIntegrand 2 = 1 / 2 ∧
      taylorCoeffZero convexHalfIntegrand 3 = 0 := by
  have hc := taylorCoeffZero_of_ode (c := 0) differentiableOn_convexHalfIntegrand
    (by simp [convexHalfIntegrand_eq]) fun z hz ↦ by
      rw [(hasDerivAt_convexHalfIntegrand hz).deriv]
      field_simp [one_sub_sq_ne_zero_of_mem_ball hz]; ring
  exact ⟨hc.1, by rw [hc.2.1]; norm_num, by rw [hc.2.2]; norm_num⟩

private lemma deriv_convexHalfExtremal_eventuallyEq :
    deriv convexHalfExtremal =ᶠ[𝓝 (0 : ℂ)] convexHalfIntegrand :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦ by
    rw [deriv_convexHalfExtremal hz, convexHalfIntegrand_eq]

/-- Second Taylor coefficient at `0` of `convexHalfExtremal`. -/
theorem taylorCoeffZero_convexHalfExtremal_two :
    taylorCoeffZero convexHalfExtremal 2 = 0 := by
  rw [taylorCoeffZero_succ_of_deriv_eventuallyEq deriv_convexHalfExtremal_eventuallyEq 1,
    convexHalfIntegrand_taylorCoeffs.1, zero_div]

/-- Third Taylor coefficient at `0` of `convexHalfExtremal`. -/
theorem taylorCoeffZero_convexHalfExtremal_three :
    taylorCoeffZero convexHalfExtremal 3 = 1 / 6 := by
  rw [taylorCoeffZero_succ_of_deriv_eventuallyEq deriv_convexHalfExtremal_eventuallyEq 2,
    convexHalfIntegrand_taylorCoeffs.2.1]; norm_num

/-- Fourth Taylor coefficient at `0` of `convexHalfExtremal`. -/
theorem taylorCoeffZero_convexHalfExtremal_four :
    taylorCoeffZero convexHalfExtremal 4 = 0 := by
  rw [taylorCoeffZero_succ_of_deriv_eventuallyEq deriv_convexHalfExtremal_eventuallyEq 3,
    convexHalfIntegrand_taylorCoeffs.2.2, zero_div]

/-- Exact value of `hankel21InvLogCoeff convexHalfExtremal`. -/
theorem hankel21InvLogCoeff_convexHalfExtremal :
    hankel21InvLogCoeff convexHalfExtremal = -(1 / 144 : ℂ) := by
  rw [hankel21InvLogCoeff_eq_taylorCoeffZero isNormalizedAnalytic_convexHalfExtremal,
    taylorCoeffZero_convexHalfExtremal_two, taylorCoeffZero_convexHalfExtremal_three,
    taylorCoeffZero_convexHalfExtremal_four]
  norm_num

/-- Sharpness witness for convex functions of order `1 / 2`:
`‖hankel21InvLogCoeff convexHalfExtremal‖ = 1 / 144`. -/
theorem norm_hankel21InvLogCoeff_convexHalfExtremal :
    ‖hankel21InvLogCoeff convexHalfExtremal‖ = 1 / 144 := by
  rw [hankel21InvLogCoeff_convexHalfExtremal, norm_neg]; norm_num

end ConvexExtremal

/-! ### Section 4: True extremal for $\mathcal{R}(1/2)$ -/

section BoundedTurningExtremal

/-- The sharp extremal function `f_r ∈ R(1/2)` satisfying `‖hankel21InvLogCoeff f_r‖ = 1 / 36`. -/
noncomputable def boundedTurningHalfExtremal (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.log (1 + z) - Complex.log (1 - z))

/-- Definitional formula for `boundedTurningHalfExtremal`. -/
theorem boundedTurningHalfExtremal_def :
    boundedTurningHalfExtremal = fun z ↦
      (1 / 2 : ℂ) * (Complex.log (1 + z) - Complex.log (1 - z)) :=
  funext fun _ ↦ by rw [boundedTurningHalfExtremal]

/-- Pointwise evaluation formula for `boundedTurningHalfExtremal`. -/
theorem boundedTurningHalfExtremal_apply (z : ℂ) :
    boundedTurningHalfExtremal z = (1 / 2 : ℂ) * (Complex.log (1 + z) - Complex.log (1 - z)) := by
  rw [boundedTurningHalfExtremal]

/-- `boundedTurningHalfExtremal 0 = 0`. -/
@[simp]
theorem boundedTurningHalfExtremal_zero : boundedTurningHalfExtremal 0 = 0 := by
  simp [boundedTurningHalfExtremal_apply]

/-- For `z ∈ Metric.ball (0 : ℂ) 1`, `boundedTurningHalfExtremal` has derivative
`(1 - z ^ 2)⁻¹`. -/
theorem hasDerivAt_boundedTurningHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt boundedTurningHalfExtremal (1 - z ^ 2)⁻¹ z := by
  have h1p : 1 + z ∈ Complex.slitPlane := one_add_mem_slitPlane_of_mem_ball hz
  have h1m : 1 - z ∈ Complex.slitPlane := Complex.one_sub_mem_slitPlane_of_mem_ball hz
  rw [boundedTurningHalfExtremal_def]
  refine (((hasDerivAt_log_one_add h1p).sub
    (Complex.hasDerivAt_log_one_sub h1m)).const_mul (1 / 2 : ℂ)).congr_deriv ?_
  field_simp [Complex.slitPlane_ne_zero h1p, Complex.slitPlane_ne_zero h1m,
    one_sub_sq_ne_zero_of_mem_ball hz]
  ring

/-- On `Metric.ball (0 : ℂ) 1`, `deriv boundedTurningHalfExtremal z = (1 - z ^ 2)⁻¹`. -/
theorem deriv_boundedTurningHalfExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv boundedTurningHalfExtremal z = (1 - z ^ 2)⁻¹ :=
  (hasDerivAt_boundedTurningHalfExtremal hz).deriv

/-- `boundedTurningHalfExtremal` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_boundedTurningHalfExtremal :
    Complex.IsNormalizedAnalytic boundedTurningHalfExtremal := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨fun _ hz ↦
      (hasDerivAt_boundedTurningHalfExtremal hz).differentiableAt.differentiableWithinAt,
    boundedTurningHalfExtremal_zero, ?_⟩
  rw [deriv_boundedTurningHalfExtremal (mem_ball_self one_pos)]; norm_num

/-- The extremal `boundedTurningHalfExtremal` belongs to `IsBoundedTurningOfOrder (1 / 2)`. -/
theorem isBoundedTurningOfOrder_half_boundedTurningHalfExtremal :
    IsBoundedTurningOfOrder (1 / 2) boundedTurningHalfExtremal := by
  rw [isBoundedTurningOfOrder_iff]
  refine ⟨isNormalizedAnalytic_boundedTurningHalfExtremal, fun z hz ↦ ?_⟩
  rw [deriv_boundedTurningHalfExtremal hz]
  exact Complex.one_half_lt_re_inv_one_sub (sq_mem_ball_of_mem_ball hz)

private lemma inv_one_sub_sq_taylorCoeff (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) n = if Even n then 1 else 0 := by
  let a : ℕ → ℂ := fun m ↦ if Even m then 1 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ a m * z ^ m) (1 - z ^ 2)⁻¹ := by
    intro z hz
    have hgeom := hasSum_geometric_of_norm_lt_one
      (mem_ball_zero_iff.mp (sq_mem_ball_of_mem_ball hz))
    refine (Function.Injective.hasSum_iff (f := fun m : ℕ ↦ a m * z ^ m) (g := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp at h; omega) ?_).mp ?_
    · intro m hm
      have hnot : ¬ Even m := by rintro ⟨k, rfl⟩; exact hm ⟨k, show 2 * k = k + k by omega⟩
      simp [a, hnot]
    · exact hgeom.congr_fun fun k ↦ by
        have hev : Even (2 * k) := ⟨k, two_mul k⟩; simp [a, hev, pow_mul]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

private lemma deriv_boundedTurningHalfExtremal_eventuallyEq :
    deriv boundedTurningHalfExtremal =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ (1 - z ^ 2)⁻¹ :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun _ hz ↦
    deriv_boundedTurningHalfExtremal hz

/-- Second Taylor coefficient at `0` of `boundedTurningHalfExtremal`. -/
theorem taylorCoeffZero_boundedTurningHalfExtremal_two :
    taylorCoeffZero boundedTurningHalfExtremal 2 = 0 := by
  rw [taylorCoeffZero_succ_of_deriv_eventuallyEq deriv_boundedTurningHalfExtremal_eventuallyEq 1,
    inv_one_sub_sq_taylorCoeff 1, ite_eq_right_iff.mpr (by decide), zero_div]

/-- Third Taylor coefficient at `0` of `boundedTurningHalfExtremal`. -/
theorem taylorCoeffZero_boundedTurningHalfExtremal_three :
    taylorCoeffZero boundedTurningHalfExtremal 3 = 1 / 3 := by
  rw [taylorCoeffZero_succ_of_deriv_eventuallyEq deriv_boundedTurningHalfExtremal_eventuallyEq 2,
    inv_one_sub_sq_taylorCoeff 2, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : Even 2) h)]
  norm_num

/-- Fourth Taylor coefficient at `0` of `boundedTurningHalfExtremal`. -/
theorem taylorCoeffZero_boundedTurningHalfExtremal_four :
    taylorCoeffZero boundedTurningHalfExtremal 4 = 0 := by
  rw [taylorCoeffZero_succ_of_deriv_eventuallyEq deriv_boundedTurningHalfExtremal_eventuallyEq 3,
    inv_one_sub_sq_taylorCoeff 3, ite_eq_right_iff.mpr (by decide), zero_div]

/-- Exact value of `hankel21InvLogCoeff boundedTurningHalfExtremal`. -/
theorem hankel21InvLogCoeff_boundedTurningHalfExtremal :
    hankel21InvLogCoeff boundedTurningHalfExtremal = -(1 / 36 : ℂ) := by
  rw [hankel21InvLogCoeff_eq_taylorCoeffZero isNormalizedAnalytic_boundedTurningHalfExtremal,
    taylorCoeffZero_boundedTurningHalfExtremal_two,
    taylorCoeffZero_boundedTurningHalfExtremal_three,
    taylorCoeffZero_boundedTurningHalfExtremal_four]
  norm_num

/-- Sharpness witness for bounded turning functions of order `1 / 2`:
`‖hankel21InvLogCoeff boundedTurningHalfExtremal‖ = 1 / 36`. -/
theorem norm_hankel21InvLogCoeff_boundedTurningHalfExtremal :
    ‖hankel21InvLogCoeff boundedTurningHalfExtremal‖ = 1 / 36 := by
  rw [hankel21InvLogCoeff_boundedTurningHalfExtremal, norm_neg]; norm_num

end BoundedTurningExtremal

end Papers.arxiv_2307_14365
