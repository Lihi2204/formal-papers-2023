module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, G. Murugusundaramoorthy,
   D. J. Prabhakaran, "Univalent Functions with Non-Negative Coefficients involving Clausen's
   Hypergeometric Function", arXiv:2301.12927, https://arxiv.org/abs/2301.12927. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12927.Classes
public import Papers.arxiv_2301_12927.ClausenSummation
public import Papers.arxiv_2301_12927.CoeffCriteria

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Clausen Membership Criteria and Theorems 1–2 for `arxiv-2301.12927`

Formalizes the complex-coefficient criteria, real Clausen coefficient series helpers, Theorem 1,
Theorem 2 impossibility and negative-parameter repair, joint domain witnesses, and boundary
counterexamples from `main.tex` (`arXiv:2301.12927`,
lines 201–301) under standard Lean axioms.

## Main declarations

* `ascPochhammer_ofReal`, `norm_ascPochhammer_le`: real-cast and norm bounds for Pochhammer symbols.
* `starlike_weight_pos`: positivity of the linear upper-starlike coefficient weights.
* `isLambdaUpperStarlike_of_norm_summable_le`, `isLambdaUpperConvex_of_norm_summable_le`:
  complex-coefficient sufficiency criteria on `Complex.IsNormalizedAnalytic`.
* `clausenCoeffR`, `clausenCoeffR_def`, `clausenCoeffR_zero`, `clausenCoeffR_nonneg_of_nonneg`,
  `norm_taylorCoeffZero_shiftedClausen_le`, `taylorCoeffZero_shiftedClausen_ofReal`,
  `isNonnegCoeffAnalytic_shiftedClausen_of_pos`, `hasSum_starlike_clausenCoeffR`:
  real Clausen series terms, bounds, and weighted summation identities.
* `isLambdaUpperStarlike_shiftedClausen`, `isLambdaUpperStarlikeNonneg_shiftedClausen`,
  `isLambdaUpperStarlikeNonneg_shiftedClausen_witness`,
  `not_isNonnegCoeffAnalytic_shiftedClausen_neg_half`,
  `not_isLambdaUpperStarlikeNonneg_shiftedClausen_of_c_lt_b`: Theorem 1, witness, and
  counterexamples.
* `not_isLambdaUpperConvex_shiftedClausen_of_pos`,
  `not_isLambdaUpperConvexNonneg_shiftedClausen_of_pos`,
  `theorem2_counterexample_eq_satisfied_but_not_convex`,
  `exists_theorem2_hypotheses_witness`, `not_theorem2_literal`,
  `isLambdaUpperConvex_shiftedClausen_of_neg`,
  `isLambdaUpperConvex_shiftedClausen_neg_half_witness`: Theorem 2 impossibility and repair.

## Source correspondence

* `main.tex` (`\label{chp2thm1eqn1}`, lines 201–233): Theorem 1.
* `main.tex` (`\label{chp2thm2eqn1}`, lines 235–301): Theorem 2.

## Formalization notes

See `Papers/arxiv_2301_12927/README.md` (`## Formalization Notes` and `## Refuted Key Results`):
* Theorem 1 requires `b < c`, real `0 < a < 1` for `IsLambdaUpperStarlikeNonneg` (`‖a‖ < 1` suffices
  for `IsLambdaUpperStarlike`), and `0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)` from Lemma 1.
* Theorem 2 fails for all `0 < a < 1`, `b, c > 0`, `1 < α`, `0 ≤ lam < 1 / α` due to divergence of
  the weighted series; repaired for `-1 < a < 0`, `0 < b`, `0 < c`, `c ≠ b` in
  `IsLambdaUpperConvex`.
-/

public section
noncomputable section

open Complex Filter Metric Set Topology
open scoped Nat Real

namespace Papers.arxiv_2301_12927

/-! ### 0. Bridge Helpers -/

/-- Real-cast identity for ascending Pochhammer evaluations. -/
theorem ascPochhammer_ofReal (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast; rfl

/-- Upper bound `‖(a)_n‖ ≤ (‖a‖)_n` for complex ascending Pochhammer evaluations. -/
theorem norm_ascPochhammer_le (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hnn : 0 ≤ (ascPochhammer ℝ k).eval ‖a‖ := (norm_nonneg _).trans ih
    have hadd : ‖a + (k : ℂ)‖ ≤ ‖a‖ + (k : ℝ) := by
      simpa using norm_add_le a (k : ℂ)
    exact mul_le_mul ih hadd (norm_nonneg _) hnn

private lemma isNormalizedAnalytic_mul_deriv {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ z * deriv f z) := by
  have hd : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  refine (isNormalizedAnalytic_iff).mpr ⟨differentiableOn_id.mul hd, by simp, ?_⟩
  have h1 : HasDerivAt (fun z ↦ z * deriv f z)
      (1 * deriv f 0 + 0 * deriv (deriv f) 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul
      ((hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt)
  simpa [hf.deriv_zero] using h1.deriv

private lemma hasSum_taylorCoeffZero_deriv_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - 1) := by
  have hs := hasSum_taylorCoeffZero_deriv hf.differentiableOn hz
  rw [← hasSum_nat_add_iff' 1] at hs
  simpa [taylorCoeffZero_one, hf.deriv_zero, Nat.add_assoc] using hs

private lemma hasSum_taylorCoeffZero_dslope_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 2) * z ^ (n + 1)) (dslope f 0 z - 1) := by
  have hs := hasSum_taylorCoeffZero_dslope hf hz
  rw [← hasSum_nat_add_iff' 1] at hs
  simpa [taylorCoeffZero_one, hf.deriv_zero, Nat.add_assoc] using hs

private lemma re_lt_iff_norm_sub_one_lt {α : ℝ} (hα : 1 < α) (w : ℂ) :
    w.re < α ↔ ‖w - 1‖ < ‖((2 * α - 1 : ℝ) : ℂ) - w‖ := by
  have hsq : ‖((2 * α - 1 : ℝ) : ℂ) - w‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * (α - 1) * (α - w.re) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, sub_zero, zero_sub,
      mul_neg]
    ring
  have hsub : ‖w - 1‖ ^ 2 < ‖((2 * α - 1 : ℝ) : ℂ) - w‖ ^ 2 ↔
      0 < 4 * (α - 1) * (α - w.re) := by rw [← sub_pos, hsq]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hsub]
  have hpos : 0 < 4 * (α - 1) := by linarith
  exact ⟨fun h ↦ mul_pos hpos (sub_pos.mpr h), fun h ↦ by
    nlinarith [pos_of_mul_pos_right h hpos.le]⟩

private lemma tsum_nonneg_mul_pow_le {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 ≤ w n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hsum : Summable w) :
    Summable (fun n : ℕ ↦ w n * ‖z‖ ^ (n + 1)) ∧
      (∑' n : ℕ, w n * ‖z‖ ^ (n + 1)) ≤ ‖z‖ * ∑' n : ℕ, w n := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsz : Summable (fun n : ℕ ↦ w n * ‖z‖ ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw n) (pow_nonneg (norm_nonneg z) _))
      (fun n ↦ mul_le_of_le_one_right (hw n) (pow_le_one₀ (norm_nonneg z) hz1.le)) hsum
  refine ⟨hsz, ?_⟩
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsz (hsum.mul_left _)
  rw [mul_comm ‖z‖ (w n)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (norm_nonneg z) hz1.le (Nat.succ_ne_zero n)) (hw n)

private lemma norm_tsum_complex_coeff_le {w : ℕ → ℝ} {a : ℕ → ℂ}
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {S : ℂ}
    (hS : HasSum (fun n : ℕ ↦ ((w n : ℝ) : ℂ) * a n * z ^ (n + 1)) S)
    (hsum : Summable (fun n : ℕ ↦ |w n| * ‖a n‖)) :
    Summable (fun n : ℕ ↦ |w n| * ‖a n‖ * ‖z‖ ^ (n + 1)) ∧
      ‖S‖ ≤ ∑' n : ℕ, |w n| * ‖a n‖ * ‖z‖ ^ (n + 1) := by
  have hsz := (tsum_nonneg_mul_pow_le (fun n ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) hz
    hsum).1
  have ht : ∀ n : ℕ, ‖((w n : ℝ) : ℂ) * a n * z ^ (n + 1)‖ =
      |w n| * ‖a n‖ * ‖z‖ ^ (n + 1) := fun n ↦ by
    simp [norm_pow, Complex.norm_real]
  refine ⟨hsz, ?_⟩
  rw [← hS.tsum_eq]
  simpa only [ht] using norm_tsum_le_tsum_norm (hsz.congr fun n ↦ (ht n).symm)

private lemma starlike_weight_ge {α lam : ℝ} (hα : 1 < α)
    (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1)) (n : ℕ) :
    (α - 1) * (1 + (n + 1 : ℝ) * lam) ≤ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hmul : (2 * α - 1) * lam ≤ 3 - 2 * α := (le_div_iff₀' h2α).mp hlam_ub
  have h1 : (2 * α - 1) * lam < 1 := by linarith
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

/-- Positivity of the linear upper-starlike coefficient weights when `1 < α` and
`0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`. -/
theorem starlike_weight_pos {α lam : ℝ} (hα : 1 < α) (hlam0 : 0 ≤ lam)
    (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1)) (n : ℕ) :
    0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hα) (by positivity)) (starlike_weight_ge hα hlam_ub n)

/-- Complex-coefficient sufficiency for `IsLambdaUpperStarlike lam α` in the repaired regime
`1 < α`, `0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`. -/
theorem isLambdaUpperStarlike_of_norm_summable_le {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1)) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖) ≤ α - 1) :
    IsLambdaUpperStarlike lam α f := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hlam1 : lam < 1 := hlam_ub.trans_lt ((div_lt_one h2α).mpr (by linarith))
  let c : ℕ → ℝ := fun n ↦ 1 + (n + 1 : ℝ) * lam
  let a : ℕ → ℂ := fun n ↦ taylorCoeffZero f (n + 2)
  let w : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) - c n * α
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by dsimp [c]; positivity
  have hw_ge : ∀ n : ℕ, (α - 1) * c n ≤ w n := starlike_weight_ge hα hlam_ub
  have hw_pos : ∀ n : ℕ, 0 < w n := starlike_weight_pos hα hlam0 hlam_ub
  have hc_sum : Summable (fun n : ℕ ↦ c n * ‖a n‖) := by
    have hmul : Summable (fun n : ℕ ↦ (α - 1) * (c n * ‖a n‖)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (sub_pos.mpr hα).le (mul_nonneg (hc_pos n).le (norm_nonneg _)))
        (fun n ↦ by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hw_ge n) (norm_nonneg _))
        hsum
    simpa [inv_mul_cancel_left₀ (sub_pos.mpr hα).ne'] using hmul.mul_left (α - 1)⁻¹
  have hc_le : (∑' n : ℕ, c n * ‖a n‖) ≤ 1 := by
    have hmul_le : (∑' n : ℕ, (α - 1) * (c n * ‖a n‖)) ≤ α - 1 :=
      (Summable.tsum_le_tsum
        (fun n ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw_ge n) (norm_nonneg _))
        (hc_sum.mul_left _) hsum).trans hle
    rw [tsum_mul_left] at hmul_le; nlinarith [sub_pos.mpr hα]
  have hD_hasSum : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      HasSum (fun n : ℕ ↦ ((c n : ℝ) : ℂ) * a n * z ^ (n + 1))
        (dslope (lambdaOp lam f) 0 z - 1) := by
    intro z hz
    have hcomb := ((hasSum_taylorCoeffZero_dslope_sub_one hf hz).mul_left (1 - (lam : ℂ))).add
      ((hasSum_taylorCoeffZero_deriv_sub_one hf hz).mul_left (lam : ℂ))
    have heq : (1 - (lam : ℂ)) * (dslope f 0 z - 1) + (lam : ℂ) * (deriv f z - 1) =
        dslope (lambdaOp lam f) 0 z - 1 := by
      rw [dslope_lambdaOp_eq hf z]; ring
    rw [heq] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    dsimp [c, a]; push_cast; ring
  have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (lambdaOp lam f) 0 z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hc_abs : Summable (fun n : ℕ ↦ |c n| * ‖a n‖) :=
      hc_sum.congr fun n ↦ by rw [abs_of_pos (hc_pos n)]
    have h1 := (norm_tsum_complex_coeff_le hz (hD_hasSum hz) hc_abs).2
    have h2 := (tsum_nonneg_mul_pow_le
      (fun n ↦ mul_nonneg (hc_pos n).le (norm_nonneg _)) hz hc_sum).2
    have hceq : (fun n : ℕ ↦ |c n| * ‖a n‖ * ‖z‖ ^ (n + 1)) =
        fun n ↦ c n * ‖a n‖ * ‖z‖ ^ (n + 1) := funext fun n ↦ by rw [abs_of_pos (hc_pos n)]
    rw [hceq] at h1
    have hD_norm : ‖dslope (lambdaOp lam f) 0 z - 1‖ < 1 := by
      linarith [mul_le_mul_of_nonneg_left hc_le (norm_nonneg z)]
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hD_norm; exact lt_irrefl _ hD_norm
  refine isLambdaUpperStarlike_iff.mpr ⟨hf, hD_ne, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hD_ne_z : dslope (lambdaOp lam f) 0 z ≠ 0 := hD_ne z hz
  rw [re_lt_iff_norm_sub_one_lt hα,
    ← mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hD_ne_z), ← norm_mul, ← norm_mul]
  have hL : (deriv f z / dslope (lambdaOp lam f) 0 z - 1) * dslope (lambdaOp lam f) 0 z =
      deriv f z - dslope (lambdaOp lam f) 0 z := by field_simp [hD_ne_z]
  have hR : (((2 * α - 1 : ℝ) : ℂ) - deriv f z / dslope (lambdaOp lam f) 0 z) *
      dslope (lambdaOp lam f) 0 z =
      ((2 * α - 1 : ℝ) : ℂ) * dslope (lambdaOp lam f) 0 z - deriv f z := by field_simp [hD_ne_z]
  rw [hL, hR]
  have hds := hasSum_taylorCoeffZero_dslope_sub_one hf hz
  have hdr := hasSum_taylorCoeffZero_deriv_sub_one hf hz
  let u : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (1 - lam)
  let v : ℕ → ℝ := fun n ↦ (2 * α - 1) * c n - (n + 2 : ℝ)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr hlam1.le)
  have hv_nonpos : ∀ n : ℕ, v n ≤ 0 := fun n ↦ by
    have := hw_ge n; dsimp [v, w] at *; linarith
  have huv_eq : ∀ n : ℕ, |u n| + |v n| = 2 * w n := fun n ↦ by
    rw [abs_of_nonneg (hu_nonneg n), abs_of_nonpos (hv_nonpos n)]
    dsimp [u, v, w, c]; ring
  have hS1 : HasSum (fun n : ℕ ↦ ((u n : ℝ) : ℂ) * a n * z ^ (n + 1))
      (deriv f z - dslope (lambdaOp lam f) 0 z) := by
    have hcomb := (hdr.sub hds).mul_left (1 - (lam : ℂ))
    have heq : (1 - (lam : ℂ)) * ((deriv f z - 1) - (dslope f 0 z - 1)) =
        deriv f z - dslope (lambdaOp lam f) 0 z := by
      rw [dslope_lambdaOp_eq hf z]; ring
    rw [heq] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    dsimp [u, a]; push_cast; ring
  have hS2 : HasSum (fun n : ℕ ↦ ((v n : ℝ) : ℂ) * a n * z ^ (n + 1))
      (((2 * α - 1 : ℝ) : ℂ) * (dslope (lambdaOp lam f) 0 z - 1) - (deriv f z - 1)) := by
    refine (((hD_hasSum hz).mul_left ((2 * α - 1 : ℝ) : ℂ)).sub hdr).congr_fun fun n ↦ ?_
    dsimp [v, a]; push_cast; ring
  have hsum1_a : Summable (fun n : ℕ ↦ |u n| * ‖a n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun n ↦ by
        have hle1 : |u n| ≤ 2 * w n := by linarith [abs_nonneg (v n), huv_eq n]
        rw [show 2 * (w n * ‖a n‖) = (2 * w n) * ‖a n‖ by ring]
        exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
      (hsum.mul_left 2)
  have hsum2_a : Summable (fun n : ℕ ↦ |v n| * ‖a n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun n ↦ by
        have hle1 : |v n| ≤ 2 * w n := by linarith [abs_nonneg (u n), huv_eq n]
        rw [show 2 * (w n * ‖a n‖) = (2 * w n) * ‖a n‖ by ring]
        exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
      (hsum.mul_left 2)
  obtain ⟨hsum1, hbound1⟩ := norm_tsum_complex_coeff_le hz hS1 hsum1_a
  obtain ⟨hsum2, hbound2⟩ := norm_tsum_complex_coeff_le hz hS2 hsum2_a
  have hsum_add : (∑' n : ℕ, |u n| * ‖a n‖ * ‖z‖ ^ (n + 1)) +
      (∑' n : ℕ, |v n| * ‖a n‖ * ‖z‖ ^ (n + 1)) < 2 * (α - 1) := by
    rw [← hsum1.tsum_add hsum2]
    have hterm_eq : (fun n : ℕ ↦
        |u n| * ‖a n‖ * ‖z‖ ^ (n + 1) + |v n| * ‖a n‖ * ‖z‖ ^ (n + 1)) =
        fun n : ℕ ↦ 2 * (w n * ‖a n‖) * ‖z‖ ^ (n + 1) := by
      ext n; rw [← add_mul, ← add_mul, huv_eq n]; ring
    rw [hterm_eq]
    have h2w := (tsum_nonneg_mul_pow_le
      (fun n ↦ mul_nonneg zero_le_two (mul_nonneg (hw_pos n).le (norm_nonneg _))) hz
      (hsum.mul_left 2)).2
    have h2 : ‖z‖ * ∑' n : ℕ, 2 * (w n * ‖a n‖) ≤ ‖z‖ * (2 * (α - 1)) := by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
    have h3 : ‖z‖ * (2 * (α - 1)) < 1 * (2 * (α - 1)) :=
      mul_lt_mul_of_pos_right hz1 (by linarith)
    linarith
  have htri : 2 * (α - 1) ≤
      ‖((2 * α - 1 : ℝ) : ℂ) * dslope (lambdaOp lam f) 0 z - deriv f z‖ +
        ‖((2 * α - 1 : ℝ) : ℂ) * (dslope (lambdaOp lam f) 0 z - 1) - (deriv f z - 1)‖ := by
    have hid : ((2 * (α - 1) : ℝ) : ℂ) =
        (((2 * α - 1 : ℝ) : ℂ) * dslope (lambdaOp lam f) 0 z - deriv f z) -
          (((2 * α - 1 : ℝ) : ℂ) * (dslope (lambdaOp lam f) 0 z - 1) - (deriv f z - 1)) := by
      push_cast; ring
    have hnorm2 : ‖((2 * (α - 1) : ℝ) : ℂ)‖ = 2 * (α - 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [← hnorm2, hid]; exact norm_sub_le _ _
  linarith

/-- Complex-coefficient sufficiency for `IsLambdaUpperConvex lam α` in the repaired regime
`1 < α`, `0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`. -/
theorem isLambdaUpperConvex_of_norm_summable_le {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1)) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero f (n + 2)‖) ≤ α - 1) :
    IsLambdaUpperConvex lam α f := by
  rw [isLambdaUpperConvex_iff_isLambdaUpperStarlike]
  have hnorm : ∀ n : ℕ, ‖taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)‖ =
      (n + 2 : ℝ) * ‖taylorCoeffZero f (n + 2)‖ := fun n ↦ by
    rw [taylorCoeffZero_mul_deriv hf.differentiableOn (n + 2), norm_mul, Complex.norm_natCast]
    push_cast; rfl
  have hterm : (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)‖) =
      fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          ‖taylorCoeffZero f (n + 2)‖ := by
    ext n; rw [hnorm n]; ring
  exact ⟨hf, isLambdaUpperStarlike_of_norm_summable_le hα hlam0 hlam_ub
    (isNormalizedAnalytic_mul_deriv hf) (by simpa only [hterm] using hsum)
    (by simpa only [hterm] using hle)⟩

/-! ### 1. Real Clausen Coefficient Series Helpers -/

/-- The `n`-th real series coefficient `(x)_n (b)_n (c)_n / ((b + 1)_n (c + 1)_n (1)_n)` of
Clausen's hypergeometric function ${}_3F_2(x, b, c; b + 1, c + 1; 1)$. -/
def clausenCoeffR (x b c : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval x * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
    ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
      (ascPochhammer ℝ n).eval 1)

/-- Definitional expansion of `clausenCoeffR`. -/
theorem clausenCoeffR_def (x b c : ℝ) (n : ℕ) :
    clausenCoeffR x b c n =
      ((ascPochhammer ℝ n).eval x * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ n).eval 1) := by
  rw [clausenCoeffR]

/-- Zero-th coefficient `clausenCoeffR x b c 0 = 1`. -/
theorem clausenCoeffR_zero (x b c : ℝ) : clausenCoeffR x b c 0 = 1 := by
  simp [clausenCoeffR]

private lemma clausenCoeffR_pos_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : 0 < clausenCoeffR a b c n := by
  dsimp [clausenCoeffR]
  have h1 := ascPochhammer_pos n a ha
  have h2 := ascPochhammer_pos n b hb
  have h3 := ascPochhammer_pos n c hc
  have h4 := ascPochhammer_pos n (b + 1) (by positivity)
  have h5 := ascPochhammer_pos n (c + 1) (by positivity)
  have h6 := ascPochhammer_pos n (1 : ℝ) zero_lt_one
  exact div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos (mul_pos h4 h5) h6)

/-- Non-negativity of `clausenCoeffR a b c n` when `0 ≤ a`, `0 < b`, and `0 < c`. -/
theorem clausenCoeffR_nonneg_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : 0 ≤ clausenCoeffR a b c n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · cases n with
    | zero => simp [clausenCoeffR]
    | succ k => simp [clausenCoeffR]
  · exact (clausenCoeffR_pos_of_pos ha_pos hb hc n).le

private lemma clausenCoeffR_neg_of_neg_one_lt_neg {a b c : ℝ} (ha_gt : -1 < a) (ha0 : a < 0)
    (hb : 0 < b) (hc : 0 < c) (n : ℕ) : clausenCoeffR a b c (n + 1) < 0 := by
  dsimp [clausenCoeffR]
  have ha_succ : (ascPochhammer ℝ (n + 1)).eval a < 0 := by
    have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    have hleft : (ascPochhammer ℝ (n + 1)).eval a =
        a * (ascPochhammer ℝ n).eval (a + 1) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
        ascPochhammer_eval_comp]
      simp
    rw [hleft]
    exact mul_neg_of_neg_of_pos ha0 (ascPochhammer_pos n (a + 1) (by linarith))
  have h2 := ascPochhammer_pos (n + 1) b hb
  have h3 := ascPochhammer_pos (n + 1) c hc
  have h4 := ascPochhammer_pos (n + 1) (b + 1) (by positivity)
  have h5 := ascPochhammer_pos (n + 1) (c + 1) (by positivity)
  have h6 := ascPochhammer_pos (n + 1) (1 : ℝ) zero_lt_one
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_succ h2) h3)
    (mul_pos (mul_pos h4 h5) h6)

/-- Majorant bound
`‖taylorCoeffZero (shiftedClausen a b c) (n + 2)‖ ≤ clausenCoeffR ‖a‖ b c (n + 1)`
for positive `b` and `c`. -/
theorem norm_taylorCoeffZero_shiftedClausen_le (a : ℂ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) :
    ‖taylorCoeffZero (shiftedClausen a (b : ℂ) (c : ℂ)) (n + 2)‖ ≤
      clausenCoeffR ‖a‖ b c (n + 1) := by
  have hnr := nonResonantLower_succ_of_pos hb hc
  rw [taylorCoeffZero_shiftedClausen_succ hnr (n + 1), generalizedCoeff_clausen_eq]
  have hb1 : (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hc1 : (c : ℂ) + 1 = ((c + 1 : ℝ) : ℂ) := by push_cast; rfl
  have h1c : (1 : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; rfl
  have hden :
      ((ascPochhammer ℂ (n + 1)).eval ((b : ℂ) + 1) *
          (ascPochhammer ℂ (n + 1)).eval ((c : ℂ) + 1) *
          (ascPochhammer ℂ (n + 1)).eval 1) =
        (((ascPochhammer ℝ (n + 1)).eval (b + 1) *
            (ascPochhammer ℝ (n + 1)).eval (c + 1) *
            (ascPochhammer ℝ (n + 1)).eval 1 : ℝ) : ℂ) := by
    rw [hb1, hc1, h1c, ascPochhammer_ofReal, ascPochhammer_ofReal, ascPochhammer_ofReal]
    push_cast; rfl
  have hden_pos :
      0 < (ascPochhammer ℝ (n + 1)).eval (b + 1) *
        (ascPochhammer ℝ (n + 1)).eval (c + 1) *
        (ascPochhammer ℝ (n + 1)).eval 1 := by
    have h4 := ascPochhammer_pos (n + 1) (b + 1) (by positivity)
    have h5 := ascPochhammer_pos (n + 1) (c + 1) (by positivity)
    have h6 := ascPochhammer_pos (n + 1) (1 : ℝ) zero_lt_one
    exact mul_pos (mul_pos h4 h5) h6
  rw [hden, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, norm_mul, norm_mul,
    ascPochhammer_ofReal, ascPochhammer_ofReal, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (ascPochhammer_pos (n + 1) b hb).le,
    Real.norm_of_nonneg (ascPochhammer_pos (n + 1) c hc).le]
  dsimp [clausenCoeffR]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_ascPochhammer_le a (n + 1))
        (ascPochhammer_pos (n + 1) b hb).le)
      (ascPochhammer_pos (n + 1) c hc).le)
    hden_pos.le

/-- Real-parameter Taylor coefficients of `shiftedClausen` at `n + 1`. -/
theorem taylorCoeffZero_shiftedClausen_ofReal (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) :
    taylorCoeffZero (shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)) (n + 1) =
      (clausenCoeffR a b c n : ℂ) := by
  have hnr := nonResonantLower_succ_of_pos hb hc
  rw [taylorCoeffZero_shiftedClausen_succ hnr n, generalizedCoeff_clausen_eq]
  have hb1 : (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hc1 : (c : ℂ) + 1 = ((c + 1 : ℝ) : ℂ) := by push_cast; rfl
  have h1c : (1 : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hb1, hc1, h1c]
  simp only [ascPochhammer_ofReal]
  dsimp [clausenCoeffR]
  push_cast; rfl

/-- Membership of `shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)` in `IsNonnegCoeffAnalytic` when
`0 < a`, `0 < b`, and `0 < c`. -/
theorem isNonnegCoeffAnalytic_shiftedClausen_of_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsNonnegCoeffAnalytic (shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)) := by
  have hnr := nonResonantLower_succ_of_pos hb hc
  refine isNonnegCoeffAnalytic_iff.mpr ⟨isNormalizedAnalytic_shiftedClausen hnr, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [taylorCoeffZero_shiftedClausen_ofReal a hb hc m, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, (clausenCoeffR_pos_of_pos ha hb hc m).le⟩

/-- Weighted tail sum of the upper-starlike linear combination of `clausenCoeffR` for `x < 1`,
`0 < b`, `0 < c`, `c ≠ b`. -/
theorem hasSum_starlike_clausenCoeffR {x b c lam α : ℝ}
    (hx1 : x < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        clausenCoeffR x b c (n + 1))
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - x + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - x + c)) +
        (α - 1)) := by
  have h0 : HasSum (fun n : ℕ ↦ clausenCoeffR x b c n)
      ((b * c / (c - b)) * Real.Gamma (1 - x) *
        (Real.Gamma b / Real.Gamma (1 - x + b) - Real.Gamma c / Real.Gamma (1 - x + c))) := by
    refine (hasSum_clausenThreeTwo_one hx1 hb hc hbc).congr_fun fun n ↦ ?_
    dsimp [clausenCoeffR]; rw [ascPochhammer_eval_one_real n]
  have h1 : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * clausenCoeffR x b c n)
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - x + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - x + c))) := by
    refine (hasSum_clausenWeighted_one hx1 hb hc hbc).congr_fun fun n ↦ ?_
    dsimp [clausenCoeffR]; ring
  have hcomb : HasSum (fun n : ℕ ↦
      ((n + 1 : ℝ) - (1 + (n : ℝ) * lam) * α) * clausenCoeffR x b c n)
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - x + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - x + c))) := by
    have hs := (h1.mul_left (1 - α * lam)).sub (h0.mul_left (α * (1 - lam)))
    convert hs.congr_fun ?_ using 1
    · ring
    · intro n; ring
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      ((n + 1 : ℝ) - (1 + (n : ℝ) * lam) * α) * clausenCoeffR x b c n) 1).mpr hcomb
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, zero_add,
    clausenCoeffR_zero, mul_one] at hshift
  have hshift' := hshift.congr_fun (g := fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * clausenCoeffR x b c (n + 1)) fun n ↦ by
    push_cast; ring
  convert hshift' using 1
  ring

private lemma hasSum_convex_clausenCoeffR {x b c lam α : ℝ}
    (hx0 : x < 0) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦ (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        clausenCoeffR x b c (n + 1))
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        (((b - 1) * (b * (1 - α * lam) - (1 - α)) * Real.Gamma b) / Real.Gamma (1 - x + b) -
          ((c - 1) * (c * (1 - α * lam) - (1 - α)) * Real.Gamma c) / Real.Gamma (1 - x + c)) +
        (α - 1)) := by
  have h1 : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * clausenCoeffR x b c n)
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - x + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - x + c))) := by
    refine (hasSum_clausenWeighted_one (by linarith : x < 1) hb hc hbc).congr_fun fun n ↦ ?_
    dsimp [clausenCoeffR]; ring
  have h2 : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * clausenCoeffR x b c n)
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        ((1 - b) ^ 2 * Real.Gamma b / Real.Gamma (1 - x + b) -
          (1 - c) ^ 2 * Real.Gamma c / Real.Gamma (1 - x + c))) := by
    refine (hasSum_clausenWeighted_two hx0 hb hc hbc).congr_fun fun n ↦ ?_
    dsimp [clausenCoeffR]; ring
  have hcomb : HasSum (fun n : ℕ ↦
      (n + 1 : ℝ) * ((n + 1 : ℝ) - (1 + (n : ℝ) * lam) * α) * clausenCoeffR x b c n)
      ((b * c * Real.Gamma (1 - x) / (c - b)) *
        (((b - 1) * (b * (1 - α * lam) - (1 - α)) * Real.Gamma b) / Real.Gamma (1 - x + b) -
          ((c - 1) * (c * (1 - α * lam) - (1 - α)) * Real.Gamma c) /
            Real.Gamma (1 - x + c))) := by
    have hs := (h2.mul_left (1 - α * lam)).sub (h1.mul_left (α * (1 - lam)))
    convert hs.congr_fun ?_ using 1
    · ring
    · intro n; ring
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      (n + 1 : ℝ) * ((n + 1 : ℝ) - (1 + (n : ℝ) * lam) * α) * clausenCoeffR x b c n) 1).mpr hcomb
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, zero_add,
    clausenCoeffR_zero, one_mul, mul_one] at hshift
  have hshift' := hshift.congr_fun (g := fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        clausenCoeffR x b c (n + 1)) fun n ↦ by
    push_cast; ring
  convert hshift' using 1
  ring

/-! ### 2. Theorem 1 (`chp2thm1eqn1`, `main.tex:201–233`) -/

/-- Sufficient condition for `shiftedClausen a (b : ℂ) (c : ℂ)` to belong to
`IsLambdaUpperStarlike lam α` for complex `a` with `‖a‖ < 1`, `0 < b < c`, `1 < α`, and
`0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`. -/
theorem isLambdaUpperStarlike_shiftedClausen {a : ℂ} (ha1 : ‖a‖ < 1)
    {b c lam α : ℝ} (hb : 0 < b) (hbc : b < c) (hα : 1 < α) (hlam0 : 0 ≤ lam)
    (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hineq : ((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - ‖a‖ + b) ≤
      ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - ‖a‖ + c)) :
    IsLambdaUpperStarlike lam α (shiftedClausen a (b : ℂ) (c : ℂ)) := by
  have hc : 0 < c := hb.trans hbc
  let f := shiftedClausen a (b : ℂ) (c : ℂ)
  have hf : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_shiftedClausen (nonResonantLower_succ_of_pos hb hc)
  have hs_maj := hasSum_starlike_clausenCoeffR (lam := lam) (α := α) ha1 hb hc hbc.ne'
  have hw_pos : ∀ n : ℕ, 0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α :=
    starlike_weight_pos hα hlam0 hlam_ub
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖ ≤
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * clausenCoeffR ‖a‖ b c (n + 1) :=
    fun n ↦ mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_shiftedClausen_le a hb hc n)
      (hw_pos n).le
  have hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_pos n).le (norm_nonneg _)) hle_term
      hs_maj.summable
  have htsum_le :
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖) ≤
        α - 1 := by
    have h1 := Summable.tsum_le_tsum hle_term hsum hs_maj.summable
    rw [hs_maj.tsum_eq] at h1
    have hfac : 0 ≤ b * c * Real.Gamma (1 - ‖a‖) / (c - b) := by
      have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - ‖a‖)
      have hcb : 0 < c - b := sub_pos.mpr hbc
      positivity
    have hnonpos : (b * c * Real.Gamma (1 - ‖a‖) / (c - b)) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - ‖a‖ + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - ‖a‖ + c)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.mpr hineq)
    linarith
  exact isLambdaUpperStarlike_of_norm_summable_le hα hlam0 hlam_ub hf hsum htsum_le

/-- Sufficient condition for `shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)` to belong to
`IsLambdaUpperStarlikeNonneg lam α` for real `0 < a < 1`, `0 < b < c`, `1 < α`, and
`0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`. -/
theorem isLambdaUpperStarlikeNonneg_shiftedClausen {a b c lam α : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hbc : b < c) (hα : 1 < α) (hlam0 : 0 ≤ lam)
    (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hineq : ((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) ≤
      ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c)) :
    IsLambdaUpperStarlikeNonneg lam α (shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)) := by
  have hnorm_a : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  refine isLambdaUpperStarlikeNonneg_iff.mpr
    ⟨isLambdaUpperStarlike_shiftedClausen (by rwa [hnorm_a])
      hb hbc hα hlam0 hlam_ub (by simpa only [hnorm_a] using hineq),
      isNonnegCoeffAnalytic_shiftedClausen_of_pos ha0 hb (hb.trans hbc)⟩

/-- Joint domain witness for `isLambdaUpperStarlikeNonneg_shiftedClausen` at `a = 1/5`, `b = 1`,
`c = 2`, `lam = 1/10`, `α = 4/3`. -/
theorem isLambdaUpperStarlikeNonneg_shiftedClausen_witness :
    IsLambdaUpperStarlikeNonneg (1 / 10) (4 / 3)
      (shiftedClausen ((1 / 5 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ)) := by
  refine isLambdaUpperStarlikeNonneg_shiftedClausen (a := 1 / 5) (b := 1) (c := 2)
    (lam := 1 / 10) (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  have hG95 : 0 < Real.Gamma (9 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hG145 : Real.Gamma (14 / 5) = (9 / 5) * Real.Gamma (9 / 5) := by
    simpa [show (9 / 5 : ℝ) + 1 = 14 / 5 by norm_num] using
      Real.Gamma_add_one (show (9 / 5 : ℝ) ≠ 0 by norm_num)
  rw [show (1 - (1 / 5 : ℝ) + 1 : ℝ) = 9 / 5 by norm_num,
    show (1 - (1 / 5 : ℝ) + 2 : ℝ) = 14 / 5 by norm_num,
    Real.Gamma_one, Real.Gamma_two, hG145]
  rw [div_le_div_iff₀ hG95 (by positivity)]
  nlinarith

/-- Counterexample witness showing real `0 < a` is essential for membership in
`IsNonnegCoeffAnalytic`: `shiftedClausen (-1/2) 1 2` has negative second Taylor coefficient. -/
theorem not_isNonnegCoeffAnalytic_shiftedClausen_neg_half :
    ¬ IsNonnegCoeffAnalytic (shiftedClausen (-1 / 2 : ℂ) 1 2) := by
  intro hv
  have h2 := ((isNonnegCoeffAnalytic_iff.mp hv).2 2 le_rfl).2
  have htc : taylorCoeffZero (shiftedClausen ((-1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ)) 2 =
      (clausenCoeffR (-1 / 2) 1 2 1 : ℂ) :=
    taylorCoeffZero_shiftedClausen_ofReal (-1 / 2) (by norm_num) (by norm_num) 1
  have hval : clausenCoeffR (-1 / 2) 1 2 1 = -1 / 6 := by
    simp [clausenCoeffR, ascPochhammer_one]; norm_num
  have heq : shiftedClausen (-1 / 2 : ℂ) 1 2 =
      shiftedClausen ((-1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, htc, Complex.ofReal_re, hval] at h2
  norm_num at h2

/-- Counterexample showing `b < c` cannot be weakened to `c ≠ b` in the upper-starlike Clausen
inclusion: at `a = 1/2`, `b = 2`, `c = 1`, `lam = 0`, `α = 4/3`, the Gamma inequality holds while
`shiftedClausen (1/2) 2 1` fails to lie in `IsLambdaUpperStarlikeNonneg 0 (4/3)`. -/
theorem not_isLambdaUpperStarlikeNonneg_shiftedClausen_of_c_lt_b :
    (((1 - (4 / 3 : ℝ) - 2 * (1 - (4 / 3 : ℝ) * 0)) * Real.Gamma 2) /
        Real.Gamma (1 - (1 / 2 : ℝ) + 2) ≤
      ((1 - (4 / 3 : ℝ) - 1 * (1 - (4 / 3 : ℝ) * 0)) * Real.Gamma 1) /
        Real.Gamma (1 - (1 / 2 : ℝ) + 1)) ∧
    ¬ IsLambdaUpperStarlikeNonneg 0 (4 / 3) (shiftedClausen ((1 / 2 : ℝ) : ℂ) 2 1) := by
  have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG52 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hineq :
      (((1 - (4 / 3 : ℝ) - 2 * (1 - (4 / 3 : ℝ) * 0)) * Real.Gamma 2) /
          Real.Gamma (1 - (1 / 2 : ℝ) + 2) ≤
        ((1 - (4 / 3 : ℝ) - 1 * (1 - (4 / 3 : ℝ) * 0)) * Real.Gamma 1) /
          Real.Gamma (1 - (1 / 2 : ℝ) + 1)) := by
    rw [show (1 - (1 / 2 : ℝ) + 2 : ℝ) = 5 / 2 by norm_num,
      show (1 - (1 / 2 : ℝ) + 1 : ℝ) = 3 / 2 by norm_num,
      Real.Gamma_two, Real.Gamma_one, hG52, div_le_div_iff₀ (by positivity) hG32]
    nlinarith
  refine ⟨hineq, fun hst ↦ ?_⟩
  have hst' : IsLambdaUpperStarlikeNonneg 0 (4 / 3)
      (shiftedClausen ((1 / 2 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ)) := by
    simpa using hst
  have hv := isNonnegCoeffAnalytic_shiftedClausen_of_pos (a := 1 / 2) (b := 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hle := ((isLambdaUpperStarlikeNonneg_iff_summable_le (by norm_num : (1 : ℝ) < 4 / 3)
    le_rfl (by norm_num) hv).mp hst').2
  have hsum := hasSum_starlike_clausenCoeffR (x := 1 / 2) (b := 2) (c := 1) (lam := 0)
    (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hterm : (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * 0) * (4 / 3 : ℝ)) *
        (taylorCoeffZero (shiftedClausen ((1 / 2 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ))
          (n + 2)).re) =
      fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * 0) * (4 / 3 : ℝ)) *
        clausenCoeffR (1 / 2) 2 1 (n + 1) := by
    ext n
    rw [taylorCoeffZero_shiftedClausen_ofReal (1 / 2) (by norm_num) (by norm_num) (n + 1),
      Complex.ofReal_re]
  rw [hterm, hsum.tsum_eq] at hle
  have hG12 : Real.Gamma (1 - (1 / 2 : ℝ)) = Real.Gamma (1 / 2) := by norm_num
  have hG32' : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG12_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [show (1 - (1 / 2 : ℝ) + 2 : ℝ) = 5 / 2 by norm_num,
    show (1 - (1 / 2 : ℝ) + 1 : ℝ) = 3 / 2 by norm_num,
    hG12, Real.Gamma_two, Real.Gamma_one, hG52, hG32'] at hle
  have heval : (2 * 1 * Real.Gamma (1 / 2) / (1 - 2)) *
      (((1 - 4 / 3 - 2 * (1 - 4 / 3 * 0)) * 1) / (3 / 2 * (1 / 2 * Real.Gamma (1 / 2))) -
        ((1 - 4 / 3 - 1 * (1 - 4 / 3 * 0)) * 1) / (1 / 2 * Real.Gamma (1 / 2))) +
      (4 / 3 - 1) = 11 / 9 := by
    field_simp [hG12_pos.ne']; ring
  linarith

/-! ### 3. Theorem 2 (`chp2thm2eqn1`, `main.tex:235–301`) -/

private lemma hasSum_ofReal_im_zero_coeff {w : ℕ → ℝ} {r : ℝ} {S : ℂ}
    (h : HasSum (fun n : ℕ ↦ ((w n : ℝ) : ℂ) * (r : ℂ) ^ n) S) :
    S.im = 0 ∧ HasSum (fun n : ℕ ↦ w n * r ^ n) S.re := by
  have him : S.im = 0 := by
    have h0 := Complex.imCLM.hasSum h
    rw [show (fun n : ℕ ↦ Complex.imCLM (((w n : ℝ) : ℂ) * (r : ℂ) ^ n)) = fun _ ↦ 0 from
      funext fun n ↦ by simp [Complex.imCLM_apply, ← Complex.ofReal_pow]] at h0
    simpa [Complex.imCLM_apply] using h0.unique hasSum_zero
  refine ⟨him, (Complex.reCLM.hasSum h).congr_fun fun n ↦ ?_⟩
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow]

/-- Impossibility of upper-convexity for `shiftedClausen (a : ℂ) b c` across the entire positive
parameter regime: for all `0 < a < 1`, `0 < b`, `0 < c`, `1 < α`, and `0 ≤ lam < 1 / α`,
`shiftedClausen (a : ℂ) b c` never lies in `IsLambdaUpperConvex lam α`. -/
theorem not_isLambdaUpperConvex_shiftedClausen_of_pos {a b c lam α : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_lt : lam < 1 / α) :
    ¬ IsLambdaUpperConvex lam α (shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)) := by
  intro hcv
  let f := shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)
  have hf := (isLambdaUpperConvex_iff.mp hcv).1
  have hC_pos : ∀ n : ℕ, 0 < clausenCoeffR a b c n := clausenCoeffR_pos_of_pos ha0 hb hc
  let c' : ℝ := max b c + 1
  have hc' : 0 < c' := by positivity
  have hbc' : c' ≠ b := by
    dsimp [c']; linarith [le_max_left b c]
  have hcc' : c ≤ c' := (le_max_right b c).trans (by linarith)
  have hsum_c' := (hasSum_clausenWeighted_one ha1 hb hc' hbc').summable
  have hle_c' : ∀ n : ℕ,
      (n + 1 : ℝ) * clausenCoeffR a b c n ≤
        ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c') /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c' + 1) *
            (ascPochhammer ℝ n).eval 1) := fun n ↦ by
    dsimp [clausenCoeffR]
    have hca : (ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval (c + 1) ≤
        (ascPochhammer ℝ n).eval c' / (ascPochhammer ℝ n).eval (c' + 1) := by
      rw [ascPochhammer_eval_div_succ_of_pos hc n, ascPochhammer_eval_div_succ_of_pos hc' n]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hpa := (ascPochhammer_pos n a ha0).le
    have hpb := (ascPochhammer_pos n b hb).le
    have hpb1 := (ascPochhammer_pos n (b + 1) (by positivity)).le
    have hp1 := (ascPochhammer_pos n (1 : ℝ) zero_lt_one).le
    have hl : (n + 1 : ℝ) * ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ n).eval 1)) =
        ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval 1)) *
        ((ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval (c + 1)) := by ring
    have hr : (n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c' /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c' + 1) *
          (ascPochhammer ℝ n).eval 1) =
        ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval 1)) *
        ((ascPochhammer ℝ n).eval c' / (ascPochhammer ℝ n).eval (c' + 1)) := by ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left hca
      (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hpa) hpb) (mul_nonneg hpb1 hp1))
  have hsum_1 : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * clausenCoeffR a b c n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hC_pos n).le) hle_c' hsum_c'
  have hnsum_12 : ¬ Summable (fun n : ℕ ↦ (n : ℝ) * (n + 1 : ℝ) * clausenCoeffR a b c n) := by
    intro hsum_12
    apply not_summable_clausenWeighted_two_of_pos ha0 hb hc
    refine (hsum_12.add hsum_1).congr fun n ↦ ?_
    dsimp [clausenCoeffR]; ring
  let S₁ : ℝ := ∑' n : ℕ, (n + 1 : ℝ) * clausenCoeffR a b c n
  have h1_lam : 0 < 1 - α * lam := by
    have hmul := (lt_div_iff₀ (zero_lt_one.trans hα)).mp hlam_lt
    linarith
  let M : ℝ := (α - 1) * S₁ / (1 - α * lam)
  have hN_exists : ∃ N : ℕ, M + 1 < ∑ n ∈ Finset.range N,
      (n : ℝ) * (n + 1 : ℝ) * clausenCoeffR a b c n := by
    by_contra hfor
    push Not at hfor
    exact hnsum_12 (summable_of_sum_range_le
      (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by positivity)) (hC_pos n).le) hfor)
  obtain ⟨N, hN⟩ := hN_exists
  let p : ℝ → ℝ := fun r ↦
    ∑ n ∈ Finset.range N, (n : ℝ) * (n + 1 : ℝ) * clausenCoeffR a b c n * r ^ n
  have hp_cont : Continuous p := by fun_prop
  have hp1 : M + 1 < p 1 := by simpa [p] using hN
  have hp_tend : Tendsto p (𝓝[<] 1) (𝓝 (p 1)) := (hp_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hmem_int : Ioo (0 : ℝ) 1 ∩ p ⁻¹' Ioi M ∈ 𝓝[<] 1 :=
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one) (hp_tend (Ioi_mem_nhds (by linarith : M < p 1)))
  obtain ⟨r, hr_mem, hr_gt⟩ := Filter.nonempty_of_mem hmem_int
  have hr0 : 0 < r := hr_mem.1
  have hr1 : r < 1 := hr_mem.2
  have hzr : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have hdr_c : HasSum (fun n : ℕ ↦
      (((n + 1 : ℝ) * clausenCoeffR a b c n : ℝ) : ℂ) * (r : ℂ) ^ n) (deriv f (r : ℂ)) := by
    refine (hasSum_taylorCoeffZero_deriv hf.differentiableOn hzr).congr_fun fun n ↦ ?_
    rw [taylorCoeffZero_shiftedClausen_ofReal a hb hc n]; push_cast; ring
  obtain ⟨hD_im, hD_re⟩ := hasSum_ofReal_im_zero_coeff hdr_c
  have hD_le : (deriv f (r : ℂ)).re ≤ S₁ := by
    rw [← hD_re.tsum_eq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hD_re.summable hsum_1
    have hpow : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (hC_pos n).le) hpow
  have hD_ge_one : 1 ≤ (deriv f (r : ℂ)).re := by
    have h0_le := hD_re.summable.sum_le_tsum (Finset.range 1) fun n _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hC_pos n).le) (pow_nonneg hr0.le n)
    rw [hD_re.tsum_eq, Finset.sum_range_one] at h0_le
    simpa [clausenCoeffR_zero] using h0_le
  have hdf_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hdr2_c : HasSum (fun n : ℕ ↦
      (((n : ℝ) * (n + 1 : ℝ) * clausenCoeffR a b c n : ℝ) : ℂ) * (r : ℂ) ^ n)
      ((r : ℂ) * deriv (deriv f) (r : ℂ)) := by
    have hs2 := (hasSum_taylorCoeffZero_deriv hdf_diff hzr).mul_left (r : ℂ)
    have htc2 : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * taylorCoeffZero (deriv f) (n + 1) =
        ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) := fun n ↦ by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ',
        Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
      have hnf : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      field_simp [hn1, hn2, hnf]
    have hcon : HasSum (fun n : ℕ ↦
        (((n + 1 : ℝ) * (n + 2 : ℝ) * clausenCoeffR a b c (n + 1) : ℝ) : ℂ) *
          (r : ℂ) ^ (n + 1))
        ((r : ℂ) * deriv (deriv f) (r : ℂ)) := by
      refine hs2.congr_fun fun n ↦ ?_
      rw [htc2 n, taylorCoeffZero_shiftedClausen_ofReal a hb hc (n + 1), pow_succ]
      push_cast; ring
    rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦
        (((n : ℝ) * (n + 1 : ℝ) * clausenCoeffR a b c n : ℝ) : ℂ) * (r : ℂ) ^ n) 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, Complex.ofReal_zero, sub_zero]
    exact hcon.congr_fun fun n ↦ by push_cast; ring
  obtain ⟨hE_im, hE_re⟩ := hasSum_ofReal_im_zero_coeff hdr2_c
  have hE_gt : M < ((r : ℂ) * deriv (deriv f) (r : ℂ)).re := by
    have hsum_le := hE_re.summable.sum_le_tsum (Finset.range N) fun n _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by positivity)) (hC_pos n).le)
        (pow_nonneg hr0.le n)
    rw [hE_re.tsum_eq] at hsum_le
    exact lt_of_lt_of_le hr_gt (by simpa [p, mul_assoc] using hsum_le)
  have hM_nn : 0 ≤ M := by
    have hS1_nn : 0 ≤ S₁ := tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hC_pos n).le
    exact div_nonneg (mul_nonneg (sub_pos.mpr hα).le hS1_nn) h1_lam.le
  have hE_pos : 0 < ((r : ℂ) * deriv (deriv f) (r : ℂ)).re := hM_nn.trans_lt hE_gt
  have hden_pos : 0 < (deriv f (r : ℂ)).re + lam * ((r : ℂ) * deriv (deriv f) (r : ℂ)).re := by
    nlinarith
  have hq_lt := (isLambdaUpperConvex_iff.mp hcv).2.2 (r : ℂ) hzr
  have hD_c : deriv f (r : ℂ) = ((deriv f (r : ℂ)).re : ℂ) := Complex.ext rfl hD_im
  have hE_c : (r : ℂ) * deriv (deriv f) (r : ℂ) =
      (((r : ℂ) * deriv (deriv f) (r : ℂ)).re : ℂ) := Complex.ext rfl hE_im
  have hq_re : ((deriv f (r : ℂ) + (r : ℂ) * deriv (deriv f) (r : ℂ)) /
        (deriv f (r : ℂ) + (lam : ℂ) * ((r : ℂ) * deriv (deriv f) (r : ℂ)))).re =
      ((deriv f (r : ℂ)).re + ((r : ℂ) * deriv (deriv f) (r : ℂ)).re) /
        ((deriv f (r : ℂ)).re + lam * ((r : ℂ) * deriv (deriv f) (r : ℂ)).re) := by
    conv_lhs => rw [hD_c, hE_c]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hq_re, div_lt_iff₀ hden_pos] at hq_lt
  have hprod : (α - 1) * S₁ < (1 - α * lam) * ((r : ℂ) * deriv (deriv f) (r : ℂ)).re :=
    (div_lt_iff₀' h1_lam).mp hE_gt
  have hprod2 : (α - 1) * (deriv f (r : ℂ)).re ≤ (α - 1) * S₁ :=
    mul_le_mul_of_nonneg_left hD_le (sub_pos.mpr hα).le
  nlinarith

/-- Impossibility of upper-convexity in `IsLambdaUpperConvexNonneg lam α` across the positive
parameter regime `0 < a < 1`, `0 < b`, `0 < c`, `1 < α`, `0 ≤ lam < 1 / α`. -/
theorem not_isLambdaUpperConvexNonneg_shiftedClausen_of_pos {a b c lam α : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_lt : lam < 1 / α) :
    ¬ IsLambdaUpperConvexNonneg lam α (shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)) :=
  fun h ↦ not_isLambdaUpperConvex_shiftedClausen_of_pos ha0 ha1 hb hc hα hlam0 hlam_lt
    (isLambdaUpperConvexNonneg_iff.mp h).1

/-- Concrete counterexample at `a = 1/2`, `b = 3/2`, `c = 5/2`, `lam = 0`, `α = 4/3` satisfying
the positive-parameter Gamma inequality while `shiftedClausen` fails
`IsLambdaUpperConvexNonneg 0 (4/3)`. -/
theorem theorem2_counterexample_eq_satisfied_but_not_convex :
    ((((3 / 2 : ℝ) - 1) * ((3 / 2 : ℝ) * (1 - (4 / 3 : ℝ) * 0) - (1 - (4 / 3 : ℝ))) *
        Real.Gamma (3 / 2)) / Real.Gamma (1 - (1 / 2 : ℝ) + (3 / 2 : ℝ)) ≤
      (((5 / 2 : ℝ) - 1) * ((5 / 2 : ℝ) * (1 - (4 / 3 : ℝ) * 0) - (1 - (4 / 3 : ℝ))) *
        Real.Gamma (5 / 2)) / Real.Gamma (1 - (1 / 2 : ℝ) + (5 / 2 : ℝ))) ∧
    ¬ IsLambdaUpperConvexNonneg 0 (4 / 3)
      (shiftedClausen ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)) := by
  have hG12_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG52 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two,
      mul_one]
  refine ⟨?_, not_isLambdaUpperConvexNonneg_shiftedClausen_of_pos (a := 1 / 2) (b := 3 / 2)
    (c := 5 / 2) (lam := 0) (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num)⟩
  rw [show (1 - (1 / 2 : ℝ) + (3 / 2 : ℝ) : ℝ) = 2 by norm_num,
    show (1 - (1 / 2 : ℝ) + (5 / 2 : ℝ) : ℝ) = 3 by norm_num,
    Real.Gamma_two, hG3, hG52, hG32]
  nlinarith

/-- Standing-hypothesis non-vacuity witness for Theorem 2 (`\label{chp2thm2eqn1}`,
`main.tex:235–241`): `a = 1/2`, `b = 3/2`, `c = 5/2`, `lam = 0`, `α = 4/3` simultaneously satisfy
all standing and local hypotheses of Theorem 2 including the Gamma inequality. -/
theorem exists_theorem2_hypotheses_witness :
    ∃ (a : ℂ) (b c lam α : ℝ),
      a ≠ 0 ∧ 0 < b ∧ 0 < c ∧ c ≠ b ∧ ‖a‖ < min 1 (min (b + 1) (c + 1)) ∧
      1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1 ∧
      (((b - 1) * (b * (1 - α * lam) - (1 - α)) * Real.Gamma b) /
          Real.Gamma (1 - ‖a‖ + b) ≤
        ((c - 1) * (c * (1 - α * lam) - (1 - α)) * Real.Gamma c) /
          Real.Gamma (1 - ‖a‖ + c)) := by
  refine ⟨((1 / 2 : ℝ) : ℂ), 3 / 2, 5 / 2, 0, 4 / 3, ?_⟩
  have ha_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    le_rfl, by norm_num, ?_⟩
  · rw [ha_norm]; norm_num
  · rw [ha_norm]
    exact theorem2_counterexample_eq_satisfied_but_not_convex.1

/-- Case-2 refutation of the literal Theorem 2 statement (`\label{chp2thm2eqn1}`,
`main.tex:235–241`) under all standing and local paper hypotheses. -/
theorem not_theorem2_literal :
    ¬ (∀ (a : ℂ) (b c lam α : ℝ),
      a ≠ 0 → 0 < b → 0 < c → c ≠ b → ‖a‖ < min 1 (min (b + 1) (c + 1)) →
      1 < α → α ≤ 4 / 3 → 0 ≤ lam → lam < 1 →
      (((b - 1) * (b * (1 - α * lam) - (1 - α)) * Real.Gamma b) /
          Real.Gamma (1 - ‖a‖ + b) ≤
        ((c - 1) * (c * (1 - α * lam) - (1 - α)) * Real.Gamma c) /
          Real.Gamma (1 - ‖a‖ + c)) →
      IsLambdaUpperConvexNonneg lam α (shiftedClausen a (b : ℂ) (c : ℂ))) := by
  intro h
  have ha_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  exact theorem2_counterexample_eq_satisfied_but_not_convex.2
    (h ((1 / 2 : ℝ) : ℂ) (3 / 2) (5 / 2) 0 (4 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by rw [ha_norm]; exact theorem2_counterexample_eq_satisfied_but_not_convex.1))

/-- Repaired upper-convexity criterion for negative parameter `-1 < a < 0`: sufficient condition
for `shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)` to belong to `IsLambdaUpperConvex lam α` when
`0 < b`, `0 < c`, `c ≠ b`, `1 < α`, and `0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`. -/
theorem isLambdaUpperConvex_shiftedClausen_of_neg {a b c lam α : ℝ}
    (ha_gt : -1 < a) (ha0 : a < 0) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hineq : -(b * c * Real.Gamma (1 - a) / (c - b)) *
      ((((b - 1) * (b * (1 - α * lam) - (1 - α)) * Real.Gamma b) /
          Real.Gamma (1 - a + b)) -
        (((c - 1) * (c * (1 - α * lam) - (1 - α)) * Real.Gamma c) /
          Real.Gamma (1 - a + c))) ≤ 2 * (α - 1)) :
    IsLambdaUpperConvex lam α (shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)) := by
  let f := shiftedClausen (a : ℂ) (b : ℂ) (c : ℂ)
  have hf : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_shiftedClausen (nonResonantLower_succ_of_pos hb hc)
  have hnorm_tc : ∀ n : ℕ, ‖taylorCoeffZero f (n + 2)‖ = -clausenCoeffR a b c (n + 1) :=
    fun n ↦ by
      rw [taylorCoeffZero_shiftedClausen_ofReal a hb hc (n + 1), Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (clausenCoeffR_neg_of_neg_one_lt_neg ha_gt ha0 hb hc n)]
  have hs := (hasSum_convex_clausenCoeffR (lam := lam) (α := α) ha0 hb hc hbc).neg
  have hsum_eq : (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖) =
      fun n : ℕ ↦
        -((n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          clausenCoeffR a b c (n + 1)) := by
    ext n; rw [hnorm_tc n]; ring
  have hs' : HasSum (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖)
      (-(b * c * Real.Gamma (1 - a) / (c - b)) *
        ((((b - 1) * (b * (1 - α * lam) - (1 - α)) * Real.Gamma b) /
            Real.Gamma (1 - a + b)) -
          (((c - 1) * (c * (1 - α * lam) - (1 - α)) * Real.Gamma c) /
            Real.Gamma (1 - a + c))) - (α - 1)) := by
    rw [hsum_eq]
    convert hs using 1
    ring
  exact isLambdaUpperConvex_of_norm_summable_le hα hlam0 hlam_ub hf hs'.summable
    (by rw [hs'.tsum_eq]; linarith)

/-- Joint non-degenerate witness for the negative-parameter upper-convexity criterion at
`a = -1/2`, `b = 1/2`, `c = 1`, `lam = 1/10`, `α = 4/3`. -/
theorem isLambdaUpperConvex_shiftedClausen_neg_half_witness :
    IsLambdaUpperConvex (1 / 10) (4 / 3)
      (shiftedClausen ((-1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) : ℂ)) := by
  refine isLambdaUpperConvex_shiftedClausen_of_neg (a := -1 / 2) (b := 1 / 2) (c := 1)
    (lam := 1 / 10) (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hG32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG12_sq : Real.Gamma (1 / 2) * Real.Gamma (1 / 2) = π := by
    rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  rw [show (1 - (-1 / 2 : ℝ) : ℝ) = 3 / 2 by norm_num,
    show (3 / 2 + (1 / 2 : ℝ) : ℝ) = 2 by norm_num,
    show (3 / 2 + (1 : ℝ) : ℝ) = 5 / 2 by norm_num,
    hG32, Real.Gamma_two, Real.Gamma_one]
  have hsimp : -((1 / 2 : ℝ) * 1 * (1 / 2 * Real.Gamma (1 / 2)) / (1 - 1 / 2)) *
      (((1 / 2 - 1) * (1 / 2 * (1 - 4 / 3 * (1 / 10)) - (1 - 4 / 3)) * Real.Gamma (1 / 2)) / 1 -
        ((1 - 1) * (1 * (1 - 4 / 3 * (1 / 10)) - (1 - 4 / 3)) * 1) / Real.Gamma (5 / 2)) =
      (23 / 120 : ℝ) * (Real.Gamma (1 / 2) * Real.Gamma (1 / 2)) := by ring
  rw [hsimp, hG12_sq]
  linarith [Real.pi_lt_d2]

end Papers.arxiv_2301_12927

end
