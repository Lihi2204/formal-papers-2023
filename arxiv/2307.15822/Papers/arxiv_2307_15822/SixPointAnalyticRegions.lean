module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.LinearizationLemma

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2307_15822.SixPointLinearizationGrid

/-!
# Six-Point Large-`a` Analytic Region Estimates (Appendix D.5.4–D.5.6)

Formalizes the first-partial sign at `(-√2 / 2, 0)` (Appendix D.5.4), the trigonometric concavity
and monotonicity lemma `sinfacts` together with the gradient-ratio comparison `sixPtL1 > 0` on
`[0, 1] × [-1/2, 0]` (Appendix D.5.5), and the logarithmic-derivative comparison `sixPtL2 > 0` on
`([-1, 0] × [-1/2, -1/5]) ∪ ([-1, -√2 / 2] × [-1/2, 0])` via `sixPtN2 < 0` and coordinatewise
strict antitonicity (Appendix D.5.6) from Hardin and Tenpas, *Universally Optimal Periodic
Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.deriv_tildeFL_sub_g6Large_fst_neg_sqrt2_zero_pos`:
  `0 < ∂₁(tildeFL a - g6Large a)(-√2 / 2, 0)` for `a ≥ 96 / 10` (Appendix D.5.4).
* `Papers.arxiv_2307_15822.sincArccos`,
  `Papers.arxiv_2307_15822.concaveOn_two_pi_sqrt_div_arccos`,
  `Papers.arxiv_2307_15822.concaveOn_sincArccos_Icc`,
  `Papers.arxiv_2307_15822.strictAntiOn_arccos_div_sin`,
  `Papers.arxiv_2307_15822.antitoneOn_arccos_div_sin`: trigonometric concavity and monotonicity
  properties for `arccos` (`\label{sinfacts}`, Appendix D.5.5).
* `Papers.arxiv_2307_15822.sixPtL1`,
  `Papers.arxiv_2307_15822.deriv_g6Large_fst_pos_of_ge_neg_half`,
  `Papers.arxiv_2307_15822.sixPtL1_pos`: positivity of `sixPtL1 a p` on `[0, 1] × [-1/2, 0]` for
  `a ≥ 96 / 10` (Appendix D.5.5).
* `Papers.arxiv_2307_15822.sixPtL2`, `Papers.arxiv_2307_15822.sixPtN2`,
  `Papers.arxiv_2307_15822.sixPtN2_neg_half_neg`, `Papers.arxiv_2307_15822.sixPtN2_neg`,
  `Papers.arxiv_2307_15822.sixPtL2_zero_neg_fifth_pos`,
  `Papers.arxiv_2307_15822.sixPtL2_neg_sqrt2_zero_pos`,
  `Papers.arxiv_2307_15822.strictAntiOn_sixPtL2_fst`,
  `Papers.arxiv_2307_15822.strictAntiOn_sixPtL2_snd`,
  `Papers.arxiv_2307_15822.sixPtL2_pos_on_regionE`: logarithmic-derivative comparison on Region E
  for `a ≥ 96 / 10` (Appendix D.5.6).

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`), Section 5.3, line 1811 prints
`∂L₂ / ∂t₁ = - f̃₁''(t₁) f̃₁(t₁) / (f̃₁'(t₁))² - 1 < 0`, retaining an extra `- 1` after simplifying
`((f̃₁')² - f̃₁'' f̃₁) / (f̃₁')² - 1 = - f̃₁'' f̃₁ / (f̃₁')²`. Because `f̃₁ > 0` and `f̃₁'' > 0` on
`[-1, 1]`, the exact derivative `- f̃₁''(t₁) f̃₁(t₁) / (f̃₁'(t₁))²` is already strictly negative, so
strict antitonicity (`strictAntiOn_sixPtL2_fst`) holds unchanged.
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

open scoped ContDiff

/-! ### 1. Numerical Enclosures, `arccos` Evaluations, and Appendix D.5.4 -/

private lemma exp_poly4_le {w : ℝ} (hw : 0 ≤ w) :
    1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 ≤ Real.exp w := by
  have h := Real.sum_le_exp_of_nonneg hw 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

private lemma sin_three_pi_div_four : Real.sin (2 * Real.pi * (3 / 8 : ℝ)) = Real.sqrt 2 / 2 := by
  rw [show 2 * Real.pi * (3 / 8 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

/-- **Appendix D.5.4**:
for `a ≥ 96 / 10`, the first partial derivative `∂₁(tildeFL a - g6Large a)` at `(-√2 / 2, 0)` is
strictly positive. -/
theorem deriv_tildeFL_sub_g6Large_fst_neg_sqrt2_zero_pos {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < deriv (fun s₁ ↦ tildeFL a (s₁, 0) - g6Large a (s₁, 0)) (-Real.sqrt 2 / 2) := by
  have ha0 : 0 < a := by linarith
  have hs2 := sqrt_two_bounds; have hpi := pi_bounds_d4
  obtain ⟨-, hinv_sp_hi, -, -⟩ := coeff_pi_sqrt3_bounds
  have hd_eq : deriv (fun s₁ ↦ tildeFL a (s₁, 0) - g6Large a (s₁, 0)) (-Real.sqrt 2 / 2) =
      deriv (f1Large a) (-Real.sqrt 2 / 2) * f2Large a 0 - a10Large a := by
    have hf1 : HasDerivAt (f1Large a) (deriv (f1Large a) (-Real.sqrt 2 / 2)) (-Real.sqrt 2 / 2) :=
      (((contDiff_f1Large ha0).differentiable (by simp)) _).hasDerivAt
    have hg : HasDerivAt (fun s₁ : ℝ ↦ g6Large a (s₁, 0)) (a10Large a) (-Real.sqrt 2 / 2) := by
      have hlin : HasDerivAt (fun s₁ : ℝ ↦ a00Large a + a10Large a * s₁ + a02Large a * (1 / 4))
          (a10Large a) (-Real.sqrt 2 / 2) :=
        (((hasDerivAt_const _ (a00Large a)).add
          ((hasDerivAt_id _).const_mul (a10Large a))).add
          (hasDerivAt_const _ (a02Large a * (1 / 4)))).congr_deriv (by ring)
      exact hlin.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s₁ ↦ by dsimp only; rw [g6Large_def]; ring)
    have hF : HasDerivAt (fun s₁ : ℝ ↦ tildeFL a (s₁, 0))
        (deriv (f1Large a) (-Real.sqrt 2 / 2) * f2Large a 0) (-Real.sqrt 2 / 2) :=
      (hf1.mul_const (f2Large a 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s₁ ↦ by
          dsimp only; rw [tildeFL_eq_f1Large_mul_f2Large ha0])
    exact (hF.sub hg).deriv
  rw [hd_eq]
  have ht1_oo : -Real.sqrt 2 / 2 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
  have hbd := (basicderivs ha ht1_oo).1
  rw [arccos_neg_sqrt2_div_two_pi, sin_three_pi_div_four] at hbd
  have hf2 := (f2Large_bounds_of_mem_Icc ha (t₂ := 0) ⟨by norm_num, by norm_num⟩).1
  rw [arccos_zero_div_two_pi] at hf2
  have ha10 := (abounds ha).2.1.2.2
  have hnum_pos : 0 < (3 / 8 : ℝ) - (1 - 3 / 8) * Real.exp (-a * (1 - 2 * (3 / 8 : ℝ))) := by
    have hexp_le : Real.exp (-a * (1 - 2 * (3 / 8 : ℝ))) ≤ 1 / 3 := by
      have h3 : (3 : ℝ) ≤ Real.exp (a / 4) :=
        le_trans (by linarith) (Real.add_one_le_exp (a / 4))
      rw [show -a * (1 - 2 * (3 / 8 : ℝ)) = -(a / 4) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have hprod_lb : Real.exp (-a / 3) * (Real.sqrt 2 *
      (3 * a * Real.exp (a / 192) - 5 * a * Real.exp (-47 * a / 192)) / (8 * Real.pi)) ≤
      deriv (f1Large a) (-Real.sqrt 2 / 2) * f2Large a 0 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul hbd hf2.le (Real.exp_pos _).le
      (le_trans (by positivity) hbd))
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp1 : Real.exp (-a / 3) * Real.exp (a / 192) =
        Real.exp (-a * (3 / 8 : ℝ) ^ 2) * Real.exp (-3 * a * (1 / 4 : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-a / 3) * Real.exp (-47 * a / 192) =
        Real.exp (-a * (3 / 8 : ℝ) ^ 2) * Real.exp (-a * (1 - 2 * (3 / 8 : ℝ))) *
          Real.exp (-3 * a * (1 / 4 : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show Real.exp (-a / 3) * (Real.sqrt 2 *
          (3 * a * Real.exp (a / 192) - 5 * a * Real.exp (-47 * a / 192)) / (8 * Real.pi)) =
        Real.sqrt 2 / (8 * Real.pi) * (3 * a * (Real.exp (-a / 3) * Real.exp (a / 192)) -
          5 * a * (Real.exp (-a / 3) * Real.exp (-47 * a / 192))) by ring, hexp1, hexp2]
    field_simp [Real.pi_ne_zero, hs2_ne]; rw [hs2_sq]; ring
  refine pos_of_mul_pos_right ?_ (Real.exp_pos (a / 3)).le
  rw [mul_sub]
  have hprod_lb' : Real.sqrt 2 *
      (3 * a * Real.exp (a / 192) - 5 * a * Real.exp (-47 * a / 192)) / (8 * Real.pi) ≤
      Real.exp (a / 3) * (deriv (f1Large a) (-Real.sqrt 2 / 2) * f2Large a 0) := by
    have hm := mul_le_mul_of_nonneg_left hprod_lb (Real.exp_pos (a / 3)).le
    rwa [exp_third_mul_neg_third] at hm
  let h : ℝ → ℝ := fun s ↦ Real.sqrt 2 *
      (3 * s * Real.exp (s / 192) - 5 * s * Real.exp (-47 * s / 192)) / (8 * Real.pi) - a10Upper s
  suffices hpos : 0 < h a by dsimp only [h] at hpos; linarith
  have hder : ∀ s : ℝ, HasDerivAt h (Real.sqrt 2 *
      (3 * (1 + s / 192) * Real.exp (s / 192) +
        5 * (47 * s / 192 - 1) * Real.exp (-47 * s / 192)) / (8 * Real.pi) -
      (1 + epsLarge) / (Real.sqrt 3 * Real.pi)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ 3 * u * Real.exp (u / 192))
        (3 * (1 + s / 192) * Real.exp (s / 192)) s :=
      (((hasDerivAt_id' s).const_mul 3).mul
        (((hasDerivAt_id' s).div_const 192).exp)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 5 * u * Real.exp (-47 * u / 192))
        (-5 * (47 * s / 192 - 1) * Real.exp (-47 * s / 192)) s :=
      (((hasDerivAt_id' s).const_mul 5).mul
        ((((hasDerivAt_id' s).const_mul (-47)).div_const 192).exp)).congr_deriv (by ring)
    have hda10 : HasDerivAt a10Upper ((1 + epsLarge) / (Real.sqrt 3 * Real.pi)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (-1 + 3 * epsLarge) +
          ((1 + epsLarge) / (Real.sqrt 3 * Real.pi)) * u)
          ((1 + epsLarge) / (Real.sqrt 3 * Real.pi)) s :=
        ((hasDerivAt_const s _).add ((hasDerivAt_id s).const_mul _)).congr_deriv (by ring)
      exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        rw [a10Upper_def]; ring)
    exact (((((hd1.sub hd2).const_mul (Real.sqrt 2)).div_const (8 * Real.pi)).sub
      hda10)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici (96 / 10)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s _ ↦ (hder s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hder s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hder s).deriv]
        have hs_ge : (96 / 10 : ℝ) ≤ s := interior_subset hs
        have hexp_ge : 21 / 20 ≤ Real.exp (s / 192) :=
          le_trans (by linarith : (21 / 20 : ℝ) ≤ s / 192 + 1) (Real.add_one_le_exp (s / 192))
        have hterm2_nn : 0 ≤ 5 * (47 * s / 192 - 1) * Real.exp (-47 * s / 192) :=
          mul_nonneg (by linarith) (Real.exp_pos _).le
        have hnum_ge : 3 * (21 / 20) * (21 / 20) ≤
            3 * (1 + s / 192) * Real.exp (s / 192) +
              5 * (47 * s / 192 - 1) * Real.exp (-47 * s / 192) := by nlinarith
        have hlhs_ge : (14142 / 10000 : ℝ) * (3 * (21 / 20) * (21 / 20)) /
            (8 * (31416 / 10000)) ≤ Real.sqrt 2 *
            (3 * (1 + s / 192) * Real.exp (s / 192) +
              5 * (47 * s / 192 - 1) * Real.exp (-47 * s / 192)) / (8 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [hs2.1, hpi.2]
        rw [epsLarge_def, show (1 + 1 / 1000 : ℝ) / (Real.sqrt 3 * Real.pi) =
          (1 + 1 / 1000) * (1 / (Real.sqrt 3 * Real.pi)) by ring]
        linarith
  refine lt_of_lt_of_le ?_ (hmono (le_rfl : (96 / 10 : ℝ) ∈ Set.Ici (96 / 10)) ha ha)
  dsimp only [h]
  rw [show (96 / 10 : ℝ) / 192 = 1 / 20 by norm_num,
    show -47 * (96 / 10 : ℝ) / 192 = -(47 / 20 : ℝ) by norm_num]
  have he1 : 1 + (1 / 20 : ℝ) + (1 / 20) ^ 2 / 2 + (1 / 20) ^ 3 / 6 + (1 / 20) ^ 4 / 24 ≤
      Real.exp (1 / 20) := exp_poly4_le (by norm_num)
  have he2 : Real.exp (-(47 / 20 : ℝ)) ≤
      1 / (1 + (47 / 20 : ℝ) + (47 / 20) ^ 2 / 2 + (47 / 20) ^ 3 / 6 + (47 / 20) ^ 4 / 24) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (exp_poly4_le (by norm_num))
  have hlhs_96 : (14142 / 10000 : ℝ) * (3 * (96 / 10) *
      (1 + (1 / 20 : ℝ) + (1 / 20) ^ 2 / 2 + (1 / 20) ^ 3 / 6 + (1 / 20) ^ 4 / 24) -
      5 * (96 / 10) * (1 / (1 + (47 / 20 : ℝ) + (47 / 20) ^ 2 / 2 + (47 / 20) ^ 3 / 6 +
        (47 / 20) ^ 4 / 24))) / (8 * (31416 / 10000)) ≤
      Real.sqrt 2 * (3 * (96 / 10) * Real.exp (1 / 20) -
        5 * (96 / 10) * Real.exp (-(47 / 20 : ℝ))) / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [hs2.1, hpi.2]
  rw [a10Upper_def, epsLarge_def,
    show (1 + 1 / 1000 : ℝ) * (96 / 10) / (Real.sqrt 3 * Real.pi) =
      ((1 + 1 / 1000 : ℝ) * (96 / 10)) * (1 / (Real.sqrt 3 * Real.pi)) by ring]
  linarith

/-! ### 2. Trigonometric Concavity/Monotonicity (`sinfacts`) and `sixPtL1_pos` (Appendix D.5.5) -/

private lemma sin_sub_mul_cos_pos {y : ℝ} (hy : y ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin y - y * Real.cos y := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (s * Real.sin s) s :=
    fun s ↦ ((Real.hasDerivAt_sin s).sub
      ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))).congr_deriv (by ring)
  have hsm : StrictMonoOn (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hd s).deriv]
        exact mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  simpa using hsm ⟨le_rfl, Real.pi_pos.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1

private lemma sinc_aux_num_nonneg {y : ℝ} (hy : y ∈ Set.Icc 0 Real.pi) :
    0 ≤ y ^ 2 + y * Real.sin y * Real.cos y - 2 * Real.sin y ^ 2 := by
  let N₁ : ℝ → ℝ := fun s ↦ s ^ 2 + s * Real.sin s * Real.cos s - 2 * Real.sin s ^ 2
  let N₁' : ℝ → ℝ := fun s ↦
    s * (2 + Real.cos s ^ 2 - Real.sin s ^ 2) - 3 * Real.sin s * Real.cos s
  have hd1 : ∀ s : ℝ, HasDerivAt N₁ (N₁' s) s := fun s ↦ by
    have h1 := hasDerivAt_pow 2 s
    have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.sin u * Real.cos u)
        ((1 * Real.sin s + s * Real.cos s) * Real.cos s +
          s * Real.sin s * -Real.sin s) s :=
      ((hasDerivAt_id' s).mul (Real.hasDerivAt_sin s)).mul (Real.hasDerivAt_cos s)
    have h3 := ((Real.hasDerivAt_sin s).pow 2).const_mul 2
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp only [N₁']; ring)
  have hd2 : ∀ s : ℝ, HasDerivAt N₁' (4 * Real.sin s * (Real.sin s - s * Real.cos s)) s :=
    fun s ↦ by
      have hsc : HasDerivAt (fun u : ℝ ↦ 2 + Real.cos u ^ 2 - Real.sin u ^ 2)
          (-4 * Real.sin s * Real.cos s) s :=
        (((hasDerivAt_const s (2 : ℝ)).add ((Real.hasDerivAt_cos s).pow 2)).sub
          ((Real.hasDerivAt_sin s).pow 2)).congr_deriv (by ring)
      have hprod := (hasDerivAt_id' s).mul hsc
      have h3sc := (((Real.hasDerivAt_sin s).const_mul 3).mul (Real.hasDerivAt_cos s))
      refine ((hprod.sub h3sc).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hpyth : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      linear_combination (-2 : ℝ) * hpyth
  have hm1 : MonotoneOn N₁' (Set.Icc 0 Real.pi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (fun s _ ↦ (hd2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd2 s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hd2 s).deriv]
        exact mul_nonneg (mul_nonneg (by norm_num)
          (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le) (sin_sub_mul_cos_pos hs).le
  have hm0 : MonotoneOn N₁ (Set.Icc 0 Real.pi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (fun s _ ↦ (hd1 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd1 s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hd1 s).deriv]
        have h0 := hm1 ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
        simpa [N₁'] using h0
  simpa [N₁] using hm0 ⟨le_rfl, Real.pi_pos.le⟩ hy hy.1

private lemma monotoneOn_sinc_psi :
    MonotoneOn (fun y : ℝ ↦ (Real.sin y - y * Real.cos y) / (y ^ 2 * Real.sin y))
      (Set.Ioo 0 Real.pi) := by
  have hd : ∀ y ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ ↦ (Real.sin s - s * Real.cos s) / (s ^ 2 * Real.sin s))
        (y * (y ^ 2 + y * Real.sin y * Real.cos y - 2 * Real.sin y ^ 2) /
          (y ^ 2 * Real.sin y) ^ 2) y := fun y hy ↦ by
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    have hden_ne : y ^ 2 * Real.sin y ≠ 0 := (mul_pos (sq_pos_of_pos hy.1) hsin).ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (y * Real.sin y) y :=
      ((Real.hasDerivAt_sin y).sub
        ((hasDerivAt_id' y).mul (Real.hasDerivAt_cos y))).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sin s)
        (2 * y * Real.sin y + y ^ 2 * Real.cos y) y :=
      ((hasDerivAt_pow 2 y).mul (Real.hasDerivAt_sin y)).congr_deriv (by ring)
    refine (hnum.div hden hden_ne).congr_deriv ?_
    congr 1
    have hpyth : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    linear_combination y ^ 3 * hpyth
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 Real.pi)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
  have hy' : y ∈ Set.Ioo 0 Real.pi := interior_subset hy
  rw [(hd y hy').deriv]
  exact div_nonneg (mul_nonneg hy'.1.le (sinc_aux_num_nonneg ⟨hy'.1.le, hy'.2.le⟩)) (sq_nonneg _)

private lemma arccos_mem_Ioo_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos t ∈ Set.Ioo 0 Real.pi := by
  have h1 := Real.strictAntiOn_arccos ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2
  have h2 := Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  rw [Real.arccos_one] at h1; rw [Real.arccos_neg_one] at h2
  exact ⟨h1, h2⟩

private lemma hasDerivAt_two_pi_sqrt_div_arccos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    let y := Real.arccos t
    HasDerivAt (fun s ↦ 2 * Real.pi * Real.sqrt (1 - s ^ 2) / Real.arccos s)
      (2 * Real.pi * ((Real.sin y - y * Real.cos y) / (y ^ 2 * Real.sin y))) t := by
  dsimp only
  set y := Real.arccos t
  have hy : y ∈ Set.Ioo 0 Real.pi := arccos_mem_Ioo_of_mem_Ioo ht
  have hy_ne : y ≠ 0 := hy.1.ne'
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hsqrt_eq : Real.sqrt (1 - t ^ 2) = Real.sin y := (Real.sin_arccos t).symm
  have hg : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * (Real.sin u / u))
      (2 * Real.pi * ((Real.cos y * y - Real.sin y * 1) / y ^ 2)) y :=
    (((Real.hasDerivAt_sin y).div (hasDerivAt_id' y) hy_ne).const_mul (2 * Real.pi))
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - t ^ 2))) t :=
    Real.hasDerivAt_arccos ht.1.ne' ht.2.ne
  have hcomp0 := HasDerivAt.comp t hg harc
  have hcomp : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (Real.sin (Real.arccos s) / Real.arccos s))
      (2 * Real.pi * ((Real.sin y - y * Real.cos y) / (y ^ 2 * Real.sin y))) t :=
    (hcomp0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv
      (by rw [hsqrt_eq]; field_simp [hy_ne, hsin_pos.ne']; ring)
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only; rw [Real.sin_arccos, mul_div_assoc])

/-- Continuous extension of `t ↦ 2π √(1 - t²) / arccos t` across `t = 1` (value `2π` at `1`). -/
def sincArccos (t : ℝ) : ℝ :=
  if t = 1 then 2 * Real.pi else 2 * Real.pi * Real.sqrt (1 - t ^ 2) / Real.arccos t

/-- Unapplied definitional unfolding of `sincArccos`. -/
theorem sincArccos_def : sincArccos = fun t ↦
    if t = 1 then 2 * Real.pi else 2 * Real.pi * Real.sqrt (1 - t ^ 2) / Real.arccos t := by rfl

@[simp] theorem sincArccos_apply (t : ℝ) :
    sincArccos t =
      if t = 1 then 2 * Real.pi else 2 * Real.pi * Real.sqrt (1 - t ^ 2) / Real.arccos t := by rfl

private lemma sincArccos_one : sincArccos 1 = 2 * Real.pi := by simp

private lemma sincArccos_of_ne_one {t : ℝ} (ht : t ≠ 1) :
    sincArccos t = 2 * Real.pi * Real.sqrt (1 - t ^ 2) / Real.arccos t := by simp [ht]

private lemma sincArccos_zero : sincArccos 0 = 4 := by
  have harc0 : Real.arccos 0 = Real.pi / 2 := Real.arccos_zero
  rw [sincArccos_of_ne_one zero_ne_one, harc0]
  norm_num; field_simp [Real.pi_ne_zero]; ring

/-- **Lemma `sinfacts`, Part 1 (open interval)**:
`t₁ ↦ 2π √(1 - t₁²) / arccos t₁` is concave on `(-1, 1)`. -/
theorem concaveOn_two_pi_sqrt_div_arccos :
    ConcaveOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (fun t₁ ↦ 2 * Real.pi * Real.sqrt (1 - t₁ ^ 2) / Real.arccos t₁) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo (-1) 1)
    (fun t ht ↦ (hasDerivAt_two_pi_sqrt_div_arccos ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_two_pi_sqrt_div_arccos
      (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : t₁ ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset ht₁
  have ht₂' : t₂ ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset ht₂
  rw [(hasDerivAt_two_pi_sqrt_div_arccos ht₁').deriv,
    (hasDerivAt_two_pi_sqrt_div_arccos ht₂').deriv]
  exact mul_le_mul_of_nonneg_left (monotoneOn_sinc_psi (arccos_mem_Ioo_of_mem_Ioo ht₂')
    (arccos_mem_Ioo_of_mem_Ioo ht₁')
    (Real.strictAntiOn_arccos.antitoneOn ⟨ht₁'.1.le, ht₁'.2.le⟩ ⟨ht₂'.1.le, ht₂'.2.le⟩ hle))
    (by positivity)

/-- **Lemma `sinfacts`, Part 1 (closed interval `[0, 1]`)**:
the continuous extension `sincArccos` is concave on `[0, 1]`. -/
theorem concaveOn_sincArccos_Icc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) sincArccos := by
  have hd_on : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt sincArccos
      (2 * Real.pi * ((Real.sin (Real.arccos t) - Real.arccos t * Real.cos (Real.arccos t)) /
        (Real.arccos t ^ 2 * Real.sin (Real.arccos t)))) t := fun t ht ↦ by
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    refine (hasDerivAt_two_pi_sqrt_div_arccos ht').congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds ht.2] with s (hs : s < 1)
    exact sincArccos_of_ne_one hs.ne
  have hcont : ContinuousOn sincArccos (Set.Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
      have hδ_arc : ContinuousAt Real.arccos 1 := Real.continuous_arccos.continuousAt
      rw [Metric.continuousAt_iff] at hδ_arc
      have hη_pos : 0 < Real.sqrt (3 * ε / Real.pi) := Real.sqrt_pos.mpr (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := hδ_arc (Real.sqrt (3 * ε / Real.pi)) hη_pos
      refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
      rw [sincArccos_one]
      by_cases hs1 : s = 1
      · subst hs1; simp [hε]
      · rw [sincArccos_of_ne_one hs1]
        have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
        have hy_pos : 0 < Real.arccos s :=
          (arccos_mem_Ioo_of_mem_Ioo ⟨by linarith [hs.1], hs_lt1⟩).1
        have hy_lt : Real.arccos s < Real.sqrt (3 * ε / Real.pi) := by
          have := hδ hdist; rwa [Real.arccos_one, Real.dist_eq, sub_zero,
            abs_of_pos hy_pos] at this
        have hsin_bds := sin_taylor_bounds hy_pos.le
        rw [← Real.sin_arccos s, Real.dist_eq]
        have hle1 : 2 * Real.pi * Real.sin (Real.arccos s) / Real.arccos s ≤ 2 * Real.pi := by
          rw [div_le_iff₀ hy_pos]; nlinarith [hsin_bds.2.1, Real.pi_pos]
        have hge1 : 2 * Real.pi - 2 * Real.pi * Real.arccos s ^ 2 / 6 ≤
            2 * Real.pi * Real.sin (Real.arccos s) / Real.arccos s := by
          rw [le_div_iff₀ hy_pos]
          have hm := mul_le_mul_of_nonneg_left hsin_bds.1 (by positivity : 0 ≤ 2 * Real.pi)
          linarith [show 2 * Real.pi * (Real.arccos s - Real.arccos s ^ 3 / 6) =
            (2 * Real.pi - 2 * Real.pi * Real.arccos s ^ 2 / 6) * Real.arccos s by ring]
        rw [abs_of_nonpos (by linarith)]
        have hsq_lt : Real.arccos s ^ 2 < 3 * ε / Real.pi := by
          have := mul_self_lt_mul_self hy_pos.le hy_lt
          rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at this
        have hmul_lt := mul_lt_mul_of_pos_left hsq_lt (by positivity : 0 < Real.pi / 3)
        rw [show Real.pi / 3 * (3 * ε / Real.pi) = ε by field_simp [Real.pi_ne_zero]] at hmul_lt
        linarith
    · have hc_open : ContinuousAt
          (fun s ↦ 2 * Real.pi * Real.sqrt (1 - s ^ 2) / Real.arccos s) t :=
        (hasDerivAt_two_pi_sqrt_div_arccos ⟨by linarith [ht.1], hlt⟩).continuousAt
      refine (hc_open.congr ?_).continuousWithinAt
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 1)
      exact (sincArccos_of_ne_one hs.ne).symm
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hcont
    (fun t ht ↦ (hd_on t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro t₁ ht₁ t₂ ht₂ hle
  rw [(hd_on t₁ ht₁).deriv, (hd_on t₂ ht₂).deriv]
  have ht₁' : t₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₁.1], ht₁.2⟩
  have ht₂' : t₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₂.1], ht₂.2⟩
  exact mul_le_mul_of_nonneg_left (monotoneOn_sinc_psi (arccos_mem_Ioo_of_mem_Ioo ht₂')
    (arccos_mem_Ioo_of_mem_Ioo ht₁')
    (Real.strictAntiOn_arccos.antitoneOn ⟨ht₁'.1.le, ht₁'.2.le⟩ ⟨ht₂'.1.le, ht₂'.2.le⟩ hle))
    (by positivity)

private lemma strictMonoOn_id_div_sin :
    StrictMonoOn (fun y : ℝ ↦ y / Real.sin y) (Set.Ioo 0 Real.pi) := by
  have hd : ∀ y ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ ↦ s / Real.sin s)
        ((Real.sin y - y * Real.cos y) / Real.sin y ^ 2) y := fun y hy ↦
    (((hasDerivAt_id' y).div (Real.hasDerivAt_sin y)
      (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne')).congr_deriv (by ring)
  exact strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ by
      have hy' : y ∈ Set.Ioo 0 Real.pi := interior_subset hy
      rw [(hd y hy').deriv]
      exact div_pos (sin_sub_mul_cos_pos hy')
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hy'.1 hy'.2))

/-- **Lemma `sinfacts`, Part 2 (strict)**:
`t₂ ↦ (arccos t₂ / (2π)) / sin(arccos t₂)` is strictly decreasing on `(-1, 1)`. -/
theorem strictAntiOn_arccos_div_sin :
    StrictAntiOn (fun t₂ ↦ (Real.arccos t₂ / (2 * Real.pi)) / Real.sin (Real.arccos t₂))
      (Set.Ioo (-1 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have harc_lt := Real.strictAntiOn_arccos ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hlt
  have hdiv_lt := strictMonoOn_id_div_sin (arccos_mem_Ioo_of_mem_Ioo ht₂)
    (arccos_mem_Ioo_of_mem_Ioo ht₁) harc_lt
  simpa only [div_right_comm _ (2 * Real.pi)] using
    div_lt_div_of_pos_right hdiv_lt (by positivity : 0 < 2 * Real.pi)

/-- **Lemma `sinfacts`, Part 2 (non-strict)**:
`t₂ ↦ (arccos t₂ / (2π)) / sin(arccos t₂)` is antitone on `(-1, 1)`. -/
theorem antitoneOn_arccos_div_sin :
    AntitoneOn (fun t₂ ↦ (Real.arccos t₂ / (2 * Real.pi)) / Real.sin (Real.arccos t₂))
      (Set.Ioo (-1 : ℝ) 1) :=
  strictAntiOn_arccos_div_sin.antitoneOn

/-- Six-point gradient-slope difference `L₁(t₁, t₂)` (`main.tex` line 1755 / 3241). -/
def sixPtL1 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (deriv (f2Large a) p.2 * f1Large a p.1) / (deriv (f1Large a) p.1 * f2Large a p.2) -
    deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 / deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1

/-- Unapplied definitional unfolding of `sixPtL1`. -/
theorem sixPtL1_def : sixPtL1 = fun a p ↦
    (deriv (f2Large a) p.2 * f1Large a p.1) / (deriv (f1Large a) p.1 * f2Large a p.2) -
      deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 / deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 := by rfl

@[simp] theorem sixPtL1_apply (a : ℝ) (p : ℝ × ℝ) :
    sixPtL1 a p =
      (deriv (f2Large a) p.2 * f1Large a p.1) / (deriv (f1Large a) p.1 * f2Large a p.2) -
        deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 /
          deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 := by rfl

private lemma deriv_g6Large_fst (a : ℝ) (p : ℝ × ℝ) :
    deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 = a10Large a + a02Large a * p.2 := by
  have hd : HasDerivAt (fun s₁ : ℝ ↦ (a00Large a + a01Large a * p.2 +
      a02Large a * (p.2 ^ 2 + 1 / 4)) + (a10Large a + a02Large a * p.2) * s₁)
      (a10Large a + a02Large a * p.2) p.1 :=
    ((hasDerivAt_const p.1 _).add ((hasDerivAt_id p.1).const_mul _)).congr_deriv (by ring)
  exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s₁ ↦ by rw [g6Large_def]; ring)).deriv

private lemma deriv_g6Large_snd (a : ℝ) (p : ℝ × ℝ) :
    deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 =
      a01Large a + a02Large a * (p.1 + 2 * p.2) := by
  have hd : HasDerivAt (fun s₂ : ℝ ↦ (a00Large a + a10Large a * p.1 + a02Large a * (1 / 4)) +
      (a01Large a + a02Large a * p.1) * s₂ + a02Large a * s₂ ^ 2)
      (a01Large a + a02Large a * (p.1 + 2 * p.2)) p.2 :=
    (((hasDerivAt_const p.2 _).add ((hasDerivAt_id p.2).const_mul _)).add
      ((hasDerivAt_pow 2 p.2).const_mul (a02Large a))).congr_deriv (by ring)
  exact (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s₂ ↦ by rw [g6Large_def]; ring)).deriv

private lemma a10Lower_add_mul_a02Upper_pos {a t₂ : ℝ} (ha : 96 / 10 ≤ a) (ht₂ : -1 / 2 ≤ t₂) :
    0 < a10Lower a + t₂ * a02Upper a := by
  obtain ⟨hinv_sp_lo, -, -, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
  have ha02U_pos : 0 < a02Upper a := by
    rw [a02Upper_def, epsLarge_def, eps2Large_def,
      show Real.sqrt 3 * a * (1 + 1 / 1000) / (2 * Real.pi) =
        (a * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]
    have := mul_le_mul_of_nonneg_left coeff_pi_sqrt3_bounds.2.2.1 (by positivity :
      0 ≤ a * (1 + 1 / 1000 : ℝ) / 2)
    nlinarith
  have hge : a10Lower a - (1 / 2) * a02Upper a ≤ a10Lower a + t₂ * a02Upper a := by nlinarith
  refine lt_of_lt_of_le ?_ hge
  rw [a10Lower_def, a02Upper_def, epsLarge_def, eps2Large_def,
    show (1 - 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
      ((1 - 1 / 1000 : ℝ) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring,
    show Real.sqrt 3 * a * (1 + 1 / 1000 : ℝ) / (2 * Real.pi) =
      (a * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]
  nlinarith

/-- Positivity of `∂₁ g6Large a p = a10Large a + a02Large a * p.2` for `a ≥ 96 / 10` and
`-1 / 2 ≤ p.2`. -/
theorem deriv_g6Large_fst_pos_of_ge_neg_half {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp2 : -1 / 2 ≤ p.2) :
    0 < deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 := by
  rw [deriv_g6Large_fst]
  obtain ⟨-, ha10, -, ha02, -⟩ := abounds ha
  refine pos_of_mul_pos_right ?_ (Real.exp_pos (a / 3)).le
  rw [mul_add, ← mul_assoc]
  rcases le_or_gt 0 p.2 with hp2_nn | hp2_neg
  · have hpos0 : 0 < a10Lower a := by
      simpa using a10Lower_add_mul_a02Upper_pos (t₂ := 0) ha (by norm_num)
    have hnn2 : 0 ≤ Real.exp (a / 3) * a02Large a * p.2 :=
      mul_nonneg (le_trans ha02.1 ha02.2.1) hp2_nn
    linarith [ha10.2.1]
  · have hm := mul_le_mul_of_nonpos_right ha02.2.2 hp2_neg.le
    linarith [a10Lower_add_mul_a02Upper_pos ha hp2, ha10.2.1]

private lemma f1Large_div_deriv_gt_sincArccos {a t₁ : ℝ} (ha : 96 / 10 ≤ a)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) :
    (Real.pi / a) * sincArccos t₁ < f1Large a t₁ / deriv (f1Large a) t₁ := by
  have ha0 : 0 < a := by linarith
  have hdf1_pos : 0 < deriv (f1Large a) t₁ := deriv_f1Large_pos ha0 ⟨by linarith [ht₁.1], ht₁.2⟩
  by_cases ht1_eq : t₁ = 1
  · subst ht1_eq; rw [sincArccos_one]
    have hf1 := (f1Large_one_bounds ha).1
    have hdf1 := (deriv_f1Large_one_bounds ha).2
    rw [lt_div_iff₀ hdf1_pos]
    have hm := mul_lt_mul_of_pos_left hdf1 (by positivity : 0 < Real.pi / a * (2 * Real.pi))
    have hid : Real.pi / a * (2 * Real.pi) * (a / (2 * Real.pi ^ 2)) = 1 := by
      field_simp [ha0.ne', Real.pi_ne_zero]
    linarith
  · rw [sincArccos_of_ne_one ht1_eq]
    have ht₁_lt : t₁ < 1 := lt_of_le_of_ne ht₁.2 ht1_eq
    have ht₁_oo : t₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₁.1], ht₁_lt⟩
    have hbv := (basicvalues ha ⟨by linarith [ht₁.1], ht₁.2⟩).2.2.2.1
    have hbd := (basicderivs ha ht₁_oo).2
    set x := Real.arccos t₁ / (2 * Real.pi)
    have hx_pos : 0 < x := div_pos (arccos_mem_Ioo_of_mem_Ioo ht₁_oo).1 (by positivity)
    have hsin_eq : Real.sin (2 * Real.pi * x) = Real.sqrt (1 - t₁ ^ 2) := by
      dsimp only [x]
      rw [show 2 * Real.pi * (Real.arccos t₁ / (2 * Real.pi)) = Real.arccos t₁ by
        field_simp [Real.pi_ne_zero], Real.sin_arccos]
    rw [hsin_eq] at hbd
    rw [lt_div_iff₀ hdf1_pos]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd
      (mul_nonneg (by positivity) (div_nonneg (by positivity) (Real.arccos_nonneg _))))
      (lt_of_eq_of_lt ?_ hbv)
    have harc_ne : Real.arccos t₁ ≠ 0 := (arccos_mem_Ioo_of_mem_Ioo ht₁_oo).1.ne'
    have hsqrt_pos : 0 < Real.sqrt (1 - t₁ ^ 2) := by
      rw [← Real.sin_arccos]; exact Real.sin_pos_of_pos_of_lt_pi
        (arccos_mem_Ioo_of_mem_Ioo ht₁_oo).1 (arccos_mem_Ioo_of_mem_Ioo ht₁_oo).2
    dsimp only [x]
    field_simp [ha0.ne', Real.pi_ne_zero, harc_ne, hsqrt_pos.ne']

private lemma g6Large_grad_ratio_le_at_96 {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 / 2 : ℝ) 0) :
    deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 / deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 ≤
      2 + (1 + 6 * epsLarge + a02Upper (96 / 10) * p.1) /
        (a10Lower (96 / 10) + p.2 * a02Upper (96 / 10)) := by
  have hd1_pos : 0 < deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 :=
    deriv_g6Large_fst_pos_of_ge_neg_half ha hp2.1
  rw [deriv_g6Large_fst] at hd1_pos
  rw [deriv_g6Large_snd, deriv_g6Large_fst]
  have ha01_rel : a01Large a = 2 * a10Large a +
      (f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) := by
    rw [a10Large_def]; ring
  rw [ha01_rel, show 2 * a10Large a +
      (f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) +
      a02Large a * (p.1 + 2 * p.2) =
      2 * (a10Large a + a02Large a * p.2) +
        ((f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) +
          a02Large a * p.1) by ring, add_div, mul_div_cancel_right₀ 2 hd1_pos.ne']
  refine add_le_add_right ?_ 2
  obtain ⟨-, ha10, -, ha02, -⟩ := abounds ha
  have hdiff := f1Large_f2Large_diff_bounds ha
  have hnum_ub : Real.exp (a / 3) *
      ((f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) +
        a02Large a * p.1) ≤ 1 + 6 * epsLarge + a02Upper a * p.1 := by
    rw [mul_add, ← mul_assoc]
    have hd_ub : Real.exp (a / 3) *
        (f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) ≤
        1 + 6 * epsLarge := by
      have hm := mul_le_mul_of_nonneg_left hdiff.2 (Real.exp_pos (a / 3)).le
      rwa [exp_third_mul_neg_third] at hm
    exact add_le_add hd_ub (mul_le_mul_of_nonneg_right ha02.2.2 hp1.1)
  have hden_lb : a10Lower a + p.2 * a02Upper a ≤
      Real.exp (a / 3) * (a10Large a + a02Large a * p.2) := by
    rw [mul_add, ← mul_assoc]
    have hm := mul_le_mul_of_nonpos_right ha02.2.2 hp2.2
    linarith [ha10.2.1]
  have hden_a_pos : 0 < a10Lower a + p.2 * a02Upper a := a10Lower_add_mul_a02Upper_pos ha hp2.1
  have hden_96_pos : 0 < a10Lower (96 / 10) + p.2 * a02Upper (96 / 10) :=
    a10Lower_add_mul_a02Upper_pos le_rfl hp2.1
  have ha02U_nn : 0 ≤ a02Upper a := le_trans (le_trans ha02.1 ha02.2.1) ha02.2.2
  have hstep1 : ((f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) +
        a02Large a * p.1) / (a10Large a + a02Large a * p.2) ≤
      (1 + 6 * epsLarge + a02Upper a * p.1) / (a10Lower a + p.2 * a02Upper a) := by
    rw [show ((f1Large a (-1) * f2Large a (1 / 2) - f1Large a 1 * f2Large a (-1 / 2)) +
          a02Large a * p.1) / (a10Large a + a02Large a * p.2) =
        (Real.exp (a / 3) * ((f1Large a (-1) * f2Large a (1 / 2) -
          f1Large a 1 * f2Large a (-1 / 2)) + a02Large a * p.1)) /
          (Real.exp (a / 3) * (a10Large a + a02Large a * p.2)) by
      rw [mul_div_mul_left _ _ (Real.exp_pos (a / 3)).ne']]
    exact div_le_div₀ (by have := hp1.1; rw [epsLarge_def]; positivity)
      hnum_ub hden_a_pos hden_lb
  refine le_trans hstep1 ?_
  rw [div_le_div_iff₀ hden_a_pos hden_96_pos]
  let c₀ : ℝ := 1 + 6 * epsLarge + p.1 * ((8 / 9) * ((9 / 8) * eps2Large - (1 + epsLarge)))
  let c₁ : ℝ := p.1 * (4 * Real.sqrt 3 * (1 + epsLarge) / (9 * Real.pi))
  let d₀ : ℝ := (1 / 2) * (-1 - 6 * epsLarge) +
    p.2 * ((8 / 9) * ((9 / 8) * eps2Large - (1 + epsLarge)))
  let d₁ : ℝ := (1 - epsLarge) / (Real.sqrt 3 * Real.pi) +
    p.2 * (4 * Real.sqrt 3 * (1 + epsLarge) / (9 * Real.pi))
  have hN : ∀ s : ℝ, 1 + 6 * epsLarge + a02Upper s * p.1 = c₀ + c₁ * s := fun s ↦ by
    dsimp only [c₀, c₁]; rw [a02Upper_def]; ring
  have hD : ∀ s : ℝ, a10Lower s + p.2 * a02Upper s = d₀ + d₁ * s := fun s ↦ by
    dsimp only [d₀, d₁]; rw [a10Lower_def, a02Upper_def]; ring
  rw [hN a, hD a, hN (96 / 10), hD (96 / 10)]
  have hc0_pos : 0 < c₀ := by
    dsimp only [c₀]; rw [epsLarge_def, eps2Large_def]; linarith [hp1.2]
  have hc1_nn : 0 ≤ c₁ := by
    dsimp only [c₁]; rw [epsLarge_def]; exact mul_nonneg hp1.1 (by positivity)
  have hd0_neg : d₀ < 0 := by
    dsimp only [d₀]; rw [epsLarge_def, eps2Large_def]; linarith [hp2.1]
  have hd1_pos : 0 < d₁ := by
    dsimp only [d₁]; rw [epsLarge_def]
    obtain ⟨hinv_sp_lo, -, -, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
    have hge : (1 - 1 / 1000 : ℝ) * (1 / (Real.sqrt 3 * Real.pi)) -
        (1 / 2) * (4 * (1 + 1 / 1000) / 9 * (Real.sqrt 3 / Real.pi)) ≤
        (1 - 1 / 1000) / (Real.sqrt 3 * Real.pi) +
          p.2 * (4 * Real.sqrt 3 * (1 + 1 / 1000) / (9 * Real.pi)) := by
      have hm := mul_le_mul_of_nonneg_right hp2.1
        (by positivity : 0 ≤ 4 * Real.sqrt 3 * (1 + 1 / 1000 : ℝ) / (9 * Real.pi))
      linarith [show (1 - 1 / 1000 : ℝ) / (Real.sqrt 3 * Real.pi) =
          (1 - 1 / 1000) * (1 / (Real.sqrt 3 * Real.pi)) by ring,
        show 4 * Real.sqrt 3 * (1 + 1 / 1000 : ℝ) / (9 * Real.pi) =
          4 * (1 + 1 / 1000) / 9 * (Real.sqrt 3 / Real.pi) by ring]
    linarith
  have hdet_neg : c₁ * d₀ - c₀ * d₁ ≤ 0 := by nlinarith
  have hid : (c₀ + c₁ * a) * (d₀ + d₁ * (96 / 10)) -
      (c₀ + c₁ * (96 / 10)) * (d₀ + d₁ * a) = (a - 96 / 10) * (c₁ * d₀ - c₀ * d₁) := by ring
  nlinarith

private def sin2PiUb (z : ℝ) : ℝ :=
  let th := 2 * (31415 / 10000) * (z - 1 / 4)
  1 - th ^ 2 / 2 + th ^ 4 / 24

private def cos2PiLb (z : ℝ) : ℝ :=
  let th := 2 * (31416 / 10000) * (z - 1 / 4)
  0 - (th - th ^ 3 / 6 + th ^ 5 / 120)

private lemma sin_cos_u_quarter_third_bounds {z : ℝ} (hz : z ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) :
    0 < sin2PiUb z ∧ Real.sin (2 * Real.pi * z) ≤ sin2PiUb z ∧
      cos2PiLb z ≤ Real.cos (2 * Real.pi * z) := by
  have hpi := pi_bounds_d4
  have hsub_nn : 0 ≤ z - 1 / 4 := by linarith [hz.1]
  have hsub_le : z - 1 / 4 ≤ 1 / 12 := by linarith [hz.2]
  set th_lo := 2 * (31415 / 10000 : ℝ) * (z - 1 / 4)
  set th_ex := 2 * Real.pi * (z - 1 / 4)
  set th_hi := 2 * (31416 / 10000 : ℝ) * (z - 1 / 4)
  have hlo_nn : 0 ≤ th_lo := by positivity
  have hhi_nn : 0 ≤ th_hi := by positivity
  have hlo_ex : th_lo ≤ th_ex := mul_le_mul_of_nonneg_right (by linarith [hpi.1]) hsub_nn
  have hex_hi : th_ex ≤ th_hi := mul_le_mul_of_nonneg_right (by linarith [hpi.2]) hsub_nn
  have hhi_pi2 : th_hi ≤ Real.pi / 2 := by dsimp only [th_hi]; linarith [hpi.1]
  have hsin_eq : Real.sin (2 * Real.pi * z) = Real.cos th_ex := by
    rw [show 2 * Real.pi * z = th_ex + Real.pi / 2 by dsimp only [th_ex]; ring,
      Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos (2 * Real.pi * z) = -Real.sin th_ex := by
    rw [show 2 * Real.pi * z = th_ex + Real.pi / 2 by dsimp only [th_ex]; ring,
      Real.cos_add_pi_div_two]
  have hcos_anti := Real.strictAntiOn_cos.antitoneOn
    ⟨hlo_nn, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hlo_ex
  have hsin_mono := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], hhi_pi2⟩ hex_hi
  have hlo_sq : th_lo ^ 2 ≤ 1 := by
    have : th_lo ≤ 1 := by dsimp only [th_lo]; linarith
    nlinarith
  have hsin_ub_pos : 0 < sin2PiUb z := by
    change 0 < 1 - th_lo ^ 2 / 2 + th_lo ^ 4 / 24
    nlinarith [sq_nonneg (th_lo ^ 2)]
  have hsin_le : Real.sin (2 * Real.pi * z) ≤ sin2PiUb z := by
    rw [hsin_eq]; exact le_trans hcos_anti (sin_taylor_bounds hlo_nn).2.2.2.2
  have hcos_ge : cos2PiLb z ≤ Real.cos (2 * Real.pi * z) := by
    rw [hcos_eq]; dsimp only [cos2PiLb]
    have := le_trans hsin_mono (sin_taylor_bounds hhi_nn).2.2.1
    dsimp only [th_hi] at this; linarith
  exact ⟨hsin_ub_pos, hsin_le, hcos_ge⟩

private def l1StepCert (u_lo u_hi : ℝ) : Prop :=
  let pi_lo : ℝ := 31415 / 10000; let pi_hi : ℝ := 31416 / 10000
  let s3_hi : ℝ := 17321 / 10000
  let eps : ℝ := 1 / 1000; let eps2 : ℝ := 1 / 100; let a0 : ℝ := 96 / 10
  let M_lo := 3 * u_lo * (1 - eps) / ((1 + eps) * sin2PiUb u_lo)
  let a10L_lo := (1 / 2) * (-1 - 6 * eps) + (1 - eps) * a0 / (s3_hi * pi_hi)
  let a02U_hi := (8 / 9) * ((9 / 8) * eps2 - (1 + eps) + s3_hi * a0 * (1 + eps) / (2 * pi_lo))
  let t2_lo := max (-1 / 2) (cos2PiLb u_hi)
  let den_lo := a10L_lo + t2_lo * a02U_hi
  u_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) ∧ u_hi ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) ∧
    0 < den_lo ∧
    2 + (1 + 6 * eps) / den_lo < M_lo * 4 ∧
    2 + (1 + 6 * eps + a02U_hi) / den_lo < M_lo * (2 * pi_lo)

private lemma sixPtL1_pos_of_u_sub {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 / 2 : ℝ) 0)
    {u_lo u_hi : ℝ} (hu : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc u_lo u_hi)
    (hcert : l1StepCert u_lo u_hi) :
    0 < sixPtL1 a p := by
  obtain ⟨hulo_in, huhi_in, hden_lo_pos, hv0, hv1⟩ := hcert
  have ha0 : 0 < a := by linarith only [ha]
  have hpi := pi_bounds_d4
  obtain ⟨hinv_sp_lo, -, -, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
  set u := Real.arccos p.2 / (2 * Real.pi)
  have hu_in : u ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := ⟨le_trans hulo_in.1 hu.1, le_trans hu.2 huhi_in.2⟩
  have hf2_bds := (f2Large_bounds_of_mem_Icc ha (t₂ := p.2) ⟨hp2.1, by linarith only [hp2.2]⟩).2
  have hdf2_bds := (deriv_f2Large_gt_on_Icc ha (t₂ := p.2) ⟨hp2.1, by linarith only [hp2.2]⟩).1
  have hf2_pos : 0 < f2Large a p.2 := f2Large_pos ha0 (by linarith only [hp2.1])
  have hf2_ratio : (3 * a / Real.pi) * ((1 - epsLarge) / (1 + epsLarge)) *
      (u / Real.sin (2 * Real.pi * u)) < deriv (f2Large a) p.2 / f2Large a p.2 := by
    have hsin_pos : 0 < Real.sin (2 * Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [hu_in.1, Real.pi_pos])
        (by nlinarith only [hu_in.2, Real.pi_pos])
    have hu_pos : 0 < u := by linarith only [hu_in.1]
    have he1_pos : 0 < 1 - epsLarge := by rw [epsLarge_def]; norm_num
    have he2_pos : 0 < 1 + epsLarge := by rw [epsLarge_def]; norm_num
    rw [lt_div_iff₀ hf2_pos]
    have hmul : (3 * a / Real.pi) * ((1 - epsLarge) / (1 + epsLarge)) *
          (u / Real.sin (2 * Real.pi * u)) * f2Large a p.2 <
        (3 * a / Real.pi) * ((1 - epsLarge) / (1 + epsLarge)) *
          (u / Real.sin (2 * Real.pi * u)) * ((1 + epsLarge) * Real.exp (-3 * a * u ^ 2)) :=
      mul_lt_mul_of_pos_left hf2_bds (by positivity)
    refine lt_of_lt_of_le hmul (le_trans (le_of_eq ?_) hdf2_bds.le)
    dsimp only [u]
    field_simp [Real.pi_ne_zero, hsin_pos.ne', he2_pos.ne']
  have hu_div_mono : u_lo / sin2PiUb u_lo ≤ u / Real.sin (2 * Real.pi * u) := by
    have hsin_lo_pos : 0 < Real.sin (2 * Real.pi * u_lo) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [hulo_in.1, Real.pi_pos])
        (by nlinarith only [hulo_in.2, Real.pi_pos])
    have hub := sin_cos_u_quarter_third_bounds hulo_in
    have hstep1 : u_lo / sin2PiUb u_lo ≤ u_lo / Real.sin (2 * Real.pi * u_lo) :=
      div_le_div_of_nonneg_left (by linarith only [hulo_in.1]) hsin_lo_pos hub.2.1
    have hstep2 : (2 * Real.pi * u_lo) / Real.sin (2 * Real.pi * u_lo) ≤
        (2 * Real.pi * u) / Real.sin (2 * Real.pi * u) :=
      strictMonoOn_id_div_sin.monotoneOn
        ⟨by nlinarith only [hulo_in.1, Real.pi_pos], by nlinarith only [hulo_in.2, Real.pi_pos]⟩
        ⟨by nlinarith only [hu_in.1, Real.pi_pos], by nlinarith only [hu_in.2, Real.pi_pos]⟩
        (mul_le_mul_of_nonneg_left hu.1 (by positivity))
    rw [mul_div_assoc, mul_div_assoc] at hstep2
    exact le_trans hstep1 (le_of_mul_le_mul_left hstep2 (by positivity))
  let M_lo := 3 * u_lo * (1 - (1 / 1000 : ℝ)) / ((1 + 1 / 1000) * sin2PiUb u_lo)
  have hM_pos : 0 < M_lo := by
    dsimp only [M_lo]
    have := (sin_cos_u_quarter_third_bounds hulo_in).1
    have : 0 < u_lo := by linarith only [hulo_in.1]
    positivity
  have hconc := concaveOn_sincArccos_Icc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.mpr hp1.2) hp1.1 (sub_add_cancel 1 p.1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconc
  rw [sincArccos_zero] at hconc
  have hsinc1 : 2 * (31415 / 10000 : ℝ) ≤ sincArccos 1 := by
    rw [sincArccos_one]; linarith only [hpi.1]
  have hsinc_nn : 0 ≤ sincArccos p.1 := by nlinarith only [hp1.1, hp1.2, hconc, hsinc1]
  have hfirst_gt : M_lo * sincArccos p.1 <
      (deriv (f2Large a) p.2 * f1Large a p.1) / (deriv (f1Large a) p.1 * f2Large a p.2) := by
    have hf1_rat := f1Large_div_deriv_gt_sincArccos ha hp1
    have hf2_ge : (3 * a / Real.pi) * ((1 - epsLarge) / (1 + epsLarge)) *
        (u_lo / sin2PiUb u_lo) < deriv (f2Large a) p.2 / f2Large a p.2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu_div_mono
        (by rw [epsLarge_def]; positivity)) hf2_ratio
    have hnn_lhs : 0 ≤ (3 * a / Real.pi) * ((1 - epsLarge) / (1 + epsLarge)) *
        (u_lo / sin2PiUb u_lo) := by
      have := (sin_cos_u_quarter_third_bounds hulo_in).1
      have : 0 < u_lo := by linarith only [hulo_in.1]
      rw [epsLarge_def]; positivity
    have hmul := mul_lt_mul'' hf2_ge hf1_rat hnn_lhs (mul_nonneg (by positivity) hsinc_nn)
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hmul
      (by rw [div_mul_div_comm, mul_comm (f2Large a p.2)]))
    dsimp only [M_lo]; rw [epsLarge_def]
    field_simp [ha0.ne', Real.pi_ne_zero]
  have ht2_ge : max (-1 / 2) (cos2PiLb u_hi) ≤ p.2 := by
    refine max_le hp2.1 ?_
    have hc := (sin_cos_u_quarter_third_bounds huhi_in).2.2
    have hcos_p2 : Real.cos (2 * Real.pi * u) = p.2 := by
      dsimp only [u]
      rw [show 2 * Real.pi * (Real.arccos p.2 / (2 * Real.pi)) = Real.arccos p.2 by
        field_simp [Real.pi_ne_zero],
        Real.cos_arccos (by linarith only [hp2.1]) (by linarith only [hp2.2])]
    rw [← hcos_p2]
    exact le_trans hc (Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith only [hu_in.1, Real.pi_pos], by nlinarith only [hu_in.2, Real.pi_pos]⟩
      ⟨by nlinarith only [huhi_in.1, Real.pi_pos], by nlinarith only [huhi_in.2, Real.pi_pos]⟩
      (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
  let a10L_lo : ℝ := (1 / 2) * (-1 - 6 * (1 / 1000)) +
    (1 - 1 / 1000) * (96 / 10) / ((17321 / 10000) * (31416 / 10000))
  let a02U_hi : ℝ := (8 / 9) * ((9 / 8) * (1 / 100) - (1 + 1 / 1000) +
    (17321 / 10000) * (96 / 10) * (1 + 1 / 1000) / (2 * (31415 / 10000)))
  let den_lo : ℝ := a10L_lo + max (-1 / 2) (cos2PiLb u_hi) * a02U_hi
  have ha10_ge : a10L_lo ≤ a10Lower (96 / 10) := by
    dsimp only [a10L_lo]; rw [a10Lower_def, epsLarge_def,
      show (1 - 1 / 1000 : ℝ) * (96 / 10) / (Real.sqrt 3 * Real.pi) =
        ((1 - 1 / 1000) * (96 / 10)) * (1 / (Real.sqrt 3 * Real.pi)) by ring,
      show (1 - 1 / 1000 : ℝ) * (96 / 10) / ((17321 / 10000) * (31416 / 10000)) =
        ((1 - 1 / 1000) * (96 / 10)) * (1 / ((17321 / 10000) * (31416 / 10000))) by ring]
    linarith only [hinv_sp_lo]
  have ha02_le : a02Upper (96 / 10) ≤ a02U_hi := by
    dsimp only [a02U_hi]; rw [a02Upper_def, epsLarge_def, eps2Large_def,
      show Real.sqrt 3 * (96 / 10 : ℝ) * (1 + 1 / 1000) / (2 * Real.pi) =
        ((96 / 10 : ℝ) * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]
    linarith only [hs3_pi_hi]
  have hden_ge : den_lo ≤ a10Lower (96 / 10) + p.2 * a02Upper (96 / 10) := by
    dsimp only [den_lo]
    have h1 := mul_le_mul_of_nonpos_left ha02_le hp2.2
    have h2 := mul_le_mul_of_nonneg_right ht2_ge
      (show 0 ≤ a02U_hi by dsimp only [a02U_hi]; positivity)
    linarith only [ha10_ge, h1, h2]
  have hsecond_le : deriv (fun s₂ ↦ g6Large a (p.1, s₂)) p.2 /
        deriv (fun s₁ ↦ g6Large a (s₁, p.2)) p.1 ≤
      2 + (1 + 6 * (1 / 1000 : ℝ) + a02U_hi * p.1) / den_lo := by
    refine le_trans (g6Large_grad_ratio_le_at_96 ha hp1 hp2) (add_le_add_right ?_ 2)
    rw [epsLarge_def]
    exact div_le_div₀ (by have := hp1.1; dsimp only [a02U_hi]; positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right ha02_le hp1.1) _) hden_lo_pos hden_ge
  have haff : 2 + (1 + 6 * (1 / 1000 : ℝ) + a02U_hi * p.1) / den_lo =
      (1 - p.1) * (2 + (1 + 6 * (1 / 1000 : ℝ)) / den_lo) +
        p.1 * (2 + (1 + 6 * (1 / 1000 : ℝ) + a02U_hi) / den_lo) := by ring
  rw [sixPtL1_apply]
  have hm_conc := mul_le_mul_of_nonneg_left hconc hM_pos.le
  have hm_s1 := mul_le_mul_of_nonneg_left hsinc1 (mul_nonneg hM_pos.le hp1.1)
  have hv0' : (1 - p.1) * (2 + (1 + 6 * (1 / 1000 : ℝ)) / den_lo) ≤
      (1 - p.1) * (M_lo * 4) := mul_le_mul_of_nonneg_left hv0.le (sub_nonneg.mpr hp1.2)
  have hv1' : p.1 * (2 + (1 + 6 * (1 / 1000 : ℝ) + a02U_hi) / den_lo) ≤
      p.1 * (M_lo * (2 * (31415 / 10000))) := mul_le_mul_of_nonneg_left hv1.le hp1.1
  linarith only [hfirst_gt, hsecond_le, haff, hm_conc, hm_s1, hv0', hv1']

/-- **Appendix D.5.5**:
for `a ≥ 96 / 10` and `p ∈ [0, 1] × [-1 / 2, 0]`, the gradient-slope difference `sixPtL1 a p` is
strictly positive. -/
theorem sixPtL1_pos {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 / 2 : ℝ) 0) :
    0 < sixPtL1 a p := by
  have hu_mem : Real.arccos p.2 / (2 * Real.pi) ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := by
    rw [← arccos_zero_div_two_pi, ← arccos_neg_half_div_two_pi]
    exact ⟨div_le_div_of_nonneg_right
        (Real.strictAntiOn_arccos.antitoneOn ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
          ⟨by norm_num, by norm_num⟩ hp2.2) (by positivity),
      div_le_div_of_nonneg_right
        (Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hp2.1) (by positivity)⟩
  set u := Real.arccos p.2 / (2 * Real.pi)
  rcases le_or_gt u (13 / 48) with h1 | h1
  · exact sixPtL1_pos_of_u_sub ha hp1 hp2 ⟨hu_mem.1, h1⟩
      (by dsimp only [l1StepCert, sin2PiUb, cos2PiLb]; norm_num)
  rcases le_or_gt u (7 / 24) with h2 | h2
  · exact sixPtL1_pos_of_u_sub ha hp1 hp2 ⟨h1.le, h2⟩
      (by dsimp only [l1StepCert, sin2PiUb, cos2PiLb]; norm_num)
  rcases le_or_gt u (5 / 16) with h3 | h3
  · exact sixPtL1_pos_of_u_sub ha hp1 hp2 ⟨h2.le, h3⟩
      (by dsimp only [l1StepCert, sin2PiUb, cos2PiLb]; norm_num)
  rcases le_or_gt u (31 / 96) with h4 | h4
  · exact sixPtL1_pos_of_u_sub ha hp1 hp2 ⟨h3.le, h4⟩
      (by dsimp only [l1StepCert, sin2PiUb, cos2PiLb]; norm_num)
  · exact sixPtL1_pos_of_u_sub ha hp1 hp2 ⟨h4.le, hu_mem.2⟩
      (by dsimp only [l1StepCert, sin2PiUb, cos2PiLb]; norm_num)

/-! ### 3. Logarithmic-Derivative Comparison `sixPtL2` on Region E (Appendix D.5.6) -/

/-- Six-point logarithmic-derivative comparison function `L₂(t₁, t₂)` (`main.tex` line 1805). -/
def sixPtL2 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  f1Large a p.1 / deriv (f1Large a) p.1 - p.1 -
    g6Large a (0, p.2) / (a10Large a + a02Large a * p.2)

/-- Unapplied definitional unfolding of `sixPtL2`. -/
theorem sixPtL2_def : sixPtL2 = fun a p ↦
    f1Large a p.1 / deriv (f1Large a) p.1 - p.1 -
      g6Large a (0, p.2) / (a10Large a + a02Large a * p.2) := by rfl

@[simp] theorem sixPtL2_apply (a : ℝ) (p : ℝ × ℝ) :
    sixPtL2 a p =
      f1Large a p.1 / deriv (f1Large a) p.1 - p.1 -
        g6Large a (0, p.2) / (a10Large a + a02Large a * p.2) := by rfl

/-- Numerator `N₂(t₂)` of `∂₂ L₂(t₁, t₂)` (`main.tex` line 1816). -/
def sixPtN2 (a t₂ : ℝ) : ℝ :=
  b00Large a * a02Large a - a01Large a * a10Large a -
    a02Large a * t₂ * (2 * a10Large a + a02Large a * t₂)

/-- Unapplied definitional unfolding of `sixPtN2`. -/
theorem sixPtN2_def : sixPtN2 = fun a t₂ ↦
    b00Large a * a02Large a - a01Large a * a10Large a -
      a02Large a * t₂ * (2 * a10Large a + a02Large a * t₂) := by rfl

@[simp] theorem sixPtN2_apply (a t₂ : ℝ) :
    sixPtN2 a t₂ =
      b00Large a * a02Large a - a01Large a * a10Large a -
        a02Large a * t₂ * (2 * a10Large a + a02Large a * t₂) := by rfl

/-- Negativity of `sixPtN2 a (-1 / 2)` for `a ≥ 96 / 10`. -/
theorem sixPtN2_neg_half_neg {a : ℝ} (ha : 96 / 10 ≤ a) : sixPtN2 a (-1 / 2) < 0 := by
  obtain ⟨ha01, ha10, ha00, ha02, -⟩ := abounds ha
  obtain ⟨hinv_sp_lo, hinv_sp_hi, -, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
  have hid : sixPtN2 a (-1 / 2) =
      a02Large a * (a00Large a + a10Large a) - a01Large a * a10Large a := by
    rw [sixPtN2_apply, b00Large_def]; ring
  rw [hid]
  refine neg_of_mul_neg_right ?_ (mul_pos (Real.exp_pos (a / 3)) (Real.exp_pos (a / 3))).le
  have hexp_prod : Real.exp (a / 3) * Real.exp (a / 3) *
      (a02Large a * (a00Large a + a10Large a) - a01Large a * a10Large a) =
      (Real.exp (a / 3) * a02Large a) *
        (Real.exp (a / 3) * a00Large a + Real.exp (a / 3) * a10Large a) -
      (Real.exp (a / 3) * a01Large a) * (Real.exp (a / 3) * a10Large a) := by ring
  rw [hexp_prod]
  have h1 : (Real.exp (a / 3) * a02Large a) *
      (Real.exp (a / 3) * a00Large a + Real.exp (a / 3) * a10Large a) ≤
      a02Upper a * (a00Upper a + a10Upper a) :=
    mul_le_mul ha02.2.2 (add_le_add ha00.2.2 ha10.2.2)
      (add_nonneg (le_trans ha00.1 ha00.2.1) (le_trans ha10.1 ha10.2.1))
      (le_trans (le_trans ha02.1 ha02.2.1) ha02.2.2)
  have h2 : a01Lower a * a10Lower a ≤
      (Real.exp (a / 3) * a01Large a) * (Real.exp (a / 3) * a10Large a) :=
    mul_le_mul ha01.2.1 ha10.2.1 ha10.1 (le_trans ha01.1 ha01.2.1)
  let A2_0 : ℝ := (8 / 9) * ((9 / 8) * (1 / 100) - (1 + 1 / 1000))
  let A2_1 : ℝ := 4 * (17321 / 10000) * (1 + 1 / 1000) / (9 * (31415 / 10000))
  let S_0 : ℝ := (3 / 2) * (1 + 3 * (1 / 1000)) + (1 / 2) * (-1 + 3 * (1 / 1000))
  let S_1 : ℝ := (1 + 1 / 1000) / ((17320 / 10000) * (31415 / 10000))
  let B1_1 : ℝ := 2 * (1 - 1 / 1000) / ((17321 / 10000) * (31416 / 10000))
  let B2_0 : ℝ := (1 / 2) * (-1 - 6 * (1 / 1000))
  let B2_1 : ℝ := (1 - 1 / 1000) / ((17321 / 10000) * (31416 / 10000))
  have ha02_ub : a02Upper a ≤ A2_0 + A2_1 * a := by
    dsimp only [A2_0, A2_1]; rw [a02Upper_def, epsLarge_def, eps2Large_def,
      show Real.sqrt 3 * a * (1 + 1 / 1000 : ℝ) / (2 * Real.pi) =
        (a * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]; nlinarith
  have hsum_ub : a00Upper a + a10Upper a ≤ S_0 + S_1 * a := by
    dsimp only [S_0, S_1]; rw [a00Upper_def, a10Upper_def, epsLarge_def,
      show (1 + 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
        ((1 + 1 / 1000) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; nlinarith
  have ha01_lb : B1_1 * a ≤ a01Lower a := by
    dsimp only [B1_1]; rw [a01Lower_def, epsLarge_def,
      show 2 * (1 - 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
        (2 * (1 - 1 / 1000) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; nlinarith
  have ha10_lb : B2_0 + B2_1 * a ≤ a10Lower a := by
    dsimp only [B2_0, B2_1]; rw [a10Lower_def, epsLarge_def,
      show (1 - 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
        ((1 - 1 / 1000) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; nlinarith
  have hprod1 : a02Upper a * (a00Upper a + a10Upper a) ≤ (A2_0 + A2_1 * a) * (S_0 + S_1 * a) :=
    mul_le_mul ha02_ub hsum_ub
      (add_nonneg (le_trans ha00.1 (le_trans ha00.2.1 ha00.2.2))
        (le_trans ha10.1 (le_trans ha10.2.1 ha10.2.2)))
      (le_trans (le_trans ha02.1 (le_trans ha02.2.1 ha02.2.2)) ha02_ub)
  have hprod2 : (B1_1 * a) * (B2_0 + B2_1 * a) ≤ a01Lower a * a10Lower a :=
    mul_le_mul ha01_lb ha10_lb (by dsimp only [B2_0, B2_1]; linarith)
      (le_trans (by dsimp only [B1_1]; positivity) ha01_lb)
  have hq : (A2_0 + A2_1 * a) * (S_0 + S_1 * a) - (B1_1 * a) * (B2_0 + B2_1 * a) < 0 := by
    dsimp only [A2_0, A2_1, S_0, S_1, B1_1, B2_0, B2_1]; nlinarith
  linarith

/-- Negativity of `sixPtN2 a t₂` for all `a ≥ 96 / 10` and `t₂ ≥ -1 / 2`. -/
theorem sixPtN2_neg {a t₂ : ℝ} (ha : 96 / 10 ≤ a) (ht₂ : -1 / 2 ≤ t₂) :
    sixPtN2 a t₂ < 0 := by
  have hbase := sixPtN2_neg_half_neg ha
  have ha02_nn : 0 ≤ a02Large a :=
    nonneg_of_mul_nonneg_right (le_trans (abounds ha).2.2.2.1.1 (abounds ha).2.2.2.1.2.1)
      (Real.exp_pos _)
  have ha10_half_pos : 0 < a10Large a + a02Large a * (-1 / 2) := by
    have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, -1 / 2)) le_rfl
    rwa [deriv_g6Large_fst] at this
  have ha10_t2_pos : 0 < a10Large a + a02Large a * t₂ := by
    have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, t₂)) ht₂
    rwa [deriv_g6Large_fst] at this
  have hdiff : sixPtN2 a (-1 / 2) - sixPtN2 a t₂ =
      a02Large a * (t₂ + 1 / 2) *
        ((a10Large a + a02Large a * (-1 / 2)) + (a10Large a + a02Large a * t₂)) := by
    rw [sixPtN2_apply, sixPtN2_apply]; ring
  have hdiff_nn : 0 ≤ sixPtN2 a (-1 / 2) - sixPtN2 a t₂ := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg ha02_nn (by linarith)) (by positivity)
  linarith

/-- Positivity of `sixPtL2 a (0, -1 / 5)` for `a ≥ 96 / 10`. -/
theorem sixPtL2_zero_neg_fifth_pos {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < sixPtL2 a (0, -1 / 5) := by
  have ha0 : 0 < a := by linarith
  have hpi := pi_bounds_d4
  obtain ⟨hinv_sp_lo, -, -, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
  have hf1_rat : 4 * Real.pi / a < f1Large a 0 / deriv (f1Large a) 0 := by
    have h := f1Large_div_deriv_gt_sincArccos ha (t₁ := 0) ⟨le_rfl, zero_le_one⟩
    rw [sincArccos_zero] at h
    exact lt_of_eq_of_lt (by ring) h
  have hden_pos : 0 < a10Large a + a02Large a * (-1 / 5) := by
    have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, -1 / 5)) (by norm_num)
    rwa [deriv_g6Large_fst] at this
  rw [sixPtL2_apply, sub_zero]
  rcases le_or_gt (g6Large a (0, -1 / 5)) 0 with hg_np | hg_pos
  · have hdiv_np : g6Large a (0, -1 / 5) / (a10Large a + a02Large a * (-1 / 5)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hg_np hden_pos.le
    have : 0 < 4 * Real.pi / a := by positivity
    linarith
  · obtain ⟨ha01, ha10, -, ha02, hb00⟩ := abounds ha
    let N0 : ℝ := (3 / 2) * (1 + 3 * (1 / 1000)) + (1 / 4) * (1 / 100) -
      (2 / 9) * (1 + 1 / 1000) + (8 / 225) * ((9 / 8) * (1 / 100) - (1 + 1 / 1000))
    let N1 : ℝ := (17321 / 10000) * (1 + 1 / 1000) / (9 * (31415 / 10000)) -
      2 * (1 - 1 / 1000) / (5 * (17321 / 10000) * (31416 / 10000)) +
      4 * (17321 / 10000) * (1 + 1 / 1000) / (225 * (31415 / 10000))
    let D0 : ℝ := (1 / 2) * (-1 - 6 * (1 / 1000)) -
      (8 / 45) * ((9 / 8) * (1 / 100) - (1 + 1 / 1000))
    let D1 : ℝ := (1 - 1 / 1000) / ((17321 / 10000) * (31416 / 10000)) -
      (4 / 45) * (17321 / 10000) * (1 + 1 / 1000) / (31415 / 10000)
    have ha02_ub : Real.exp (a / 3) * a02Large a ≤
        (8 / 9) * ((9 / 8) * (1 / 100) - (1 + 1 / 1000)) +
          (4 * (17321 / 10000) * (1 + 1 / 1000) / (9 * (31415 / 10000))) * a := by
      refine le_trans ha02.2.2 ?_
      rw [a02Upper_def, epsLarge_def, eps2Large_def,
        show Real.sqrt 3 * a * (1 + 1 / 1000 : ℝ) / (2 * Real.pi) =
          (a * (1 + 1 / 1000) / 2) * (Real.sqrt 3 / Real.pi) by ring]; nlinarith
    have hnum_ub : Real.exp (a / 3) * g6Large a (0, -1 / 5) ≤ N0 + N1 * a := by
      rw [g6Large_def, show a00Large a + a10Large a * 0 + a01Large a * (-1 / 5) +
          a02Large a * (0 * (-1 / 5) + (-1 / 5) ^ 2 + 1 / 4) =
          b00Large a - (1 / 5) * a01Large a + (1 / 25) * a02Large a by rw [b00Large_def]; ring,
        mul_add, mul_sub, ← mul_assoc, ← mul_assoc]
      have hb_ub : b00Upper a ≤ (3 / 2) * (1 + 3 * (1 / 1000)) + (1 / 4) * (1 / 100) -
          (2 / 9) * (1 + 1 / 1000) +
          ((17321 / 10000) * (1 + 1 / 1000) / (9 * (31415 / 10000))) * a := by
        rw [b00Upper_def, epsLarge_def, eps2Large_def,
          show Real.sqrt 3 * a * (1 + 1 / 1000 : ℝ) / (9 * Real.pi) =
            (a * (1 + 1 / 1000) / 9) * (Real.sqrt 3 / Real.pi) by ring]; nlinarith
      have ha01_lb : (2 * (1 - 1 / 1000) / ((17321 / 10000) * (31416 / 10000))) * a ≤
          a01Lower a := by
        rw [a01Lower_def, epsLarge_def,
          show 2 * (1 - 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
            (2 * (1 - 1 / 1000) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; nlinarith
      dsimp only [N0, N1]; linarith [hb00.2.2, ha01.2.1]
    have hden_lb : D0 + D1 * a ≤ Real.exp (a / 3) * (a10Large a + a02Large a * (-1 / 5)) := by
      rw [mul_add, ← mul_assoc]
      have ha10_lb : (1 / 2) * (-1 - 6 * (1 / 1000)) +
          ((1 - 1 / 1000) / ((17321 / 10000) * (31416 / 10000))) * a ≤ a10Lower a := by
        rw [a10Lower_def, epsLarge_def,
          show (1 - 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
            ((1 - 1 / 1000) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring]; nlinarith
      dsimp only [D0, D1]; linarith [ha10.2.1]
    have hD_pos : 0 < D0 + D1 * a := by dsimp only [D0, D1]; linarith
    have hN_nn : 0 ≤ N0 + N1 * a := le_trans (mul_pos (Real.exp_pos _) hg_pos).le hnum_ub
    have hrat_le : g6Large a (0, -1 / 5) / (a10Large a + a02Large a * (-1 / 5)) ≤
        (N0 + N1 * a) / (D0 + D1 * a) := by
      rw [show g6Large a (0, -1 / 5) / (a10Large a + a02Large a * (-1 / 5)) =
        (Real.exp (a / 3) * g6Large a (0, -1 / 5)) /
          (Real.exp (a / 3) * (a10Large a + a02Large a * (-1 / 5))) by
          rw [mul_div_mul_left _ _ (Real.exp_pos (a / 3)).ne']]
      exact div_le_div₀ hN_nn hnum_ub hD_pos hden_lb
    have hquad_lt : (N0 + N1 * a) / (D0 + D1 * a) < 4 * Real.pi / a := by
      rw [div_lt_div_iff₀ hD_pos ha0]
      have hquad_pos : 0 < 4 * (31415 / 10000 : ℝ) * (D0 + D1 * a) - (N0 + N1 * a) * a := by
        dsimp only [N0, N1, D0, D1]; nlinarith
      have hpi_mul := mul_lt_mul_of_pos_right
        (by linarith [hpi.1] : 4 * (31415 / 10000 : ℝ) < 4 * Real.pi) hD_pos
      exact lt_trans (sub_pos.mp hquad_pos) hpi_mul
    linarith

private lemma exp_neg_quarter_lb {a a_hi t_lo : ℝ} (ha_hi : a ≤ a_hi) (hahi_le : a_hi ≤ 12)
    (hahi_nn : 0 ≤ a_hi) (hcert : let s := a_hi / 16
      t_lo ≤ (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120) ^ 4) :
    t_lo ≤ Real.exp (-a / 4) := by
  rcases eq_or_lt_of_le hahi_nn with rfl | hpos
  · norm_num at hcert
    exact le_trans hcert (Real.one_le_exp (by linarith))
  · have hlb := expLb_le_exp (w := -a_hi / 4) (by linarith)
    rw [expLb_apply] at hlb
    have hneg : ¬ (0 ≤ -a_hi / 4) := by linarith
    split_ifs at hlb
    have hpoly : (1 + (-a_hi / 4) / 4 + ((-a_hi / 4) / 4) ^ 2 / 2 + ((-a_hi / 4) / 4) ^ 3 / 6 +
        ((-a_hi / 4) / 4) ^ 4 / 24 + ((-a_hi / 4) / 4) ^ 5 / 120) ^ 4 =
        (1 - a_hi / 16 + (a_hi / 16) ^ 2 / 2 - (a_hi / 16) ^ 3 / 6 + (a_hi / 16) ^ 4 / 24 -
          (a_hi / 16) ^ 5 / 120) ^ 4 := by ring
    dsimp only at hlb hcert
    rw [hpoly] at hlb
    exact le_trans hcert (le_trans hlb (Real.exp_le_exp.mpr (by linarith)))

private def l2B0 : ℝ :=
  (3 / 2) * (1 + 3 * (1 / 1000)) + (1 / 4) * (1 / 100) - (2 / 9) * (1 + 1 / 1000)

private def l2B1 : ℝ := (17321 / 10000) * (1 + 1 / 1000) / (9 * (31415 / 10000))

private def l2A0 : ℝ := (1 / 2) * (-1 - 6 * (1 / 1000))

private def l2A1 : ℝ := (1 - 1 / 1000) / ((17321 / 10000) * (31416 / 10000))

private def l2P2 : ℝ := (14142 / 10000 / 2) * l2A1 - l2B1

private def l2P1 (c_lo : ℝ) : ℝ := c_lo * l2A1 + (14142 / 10000 / 2) * l2A0 - l2B0

private def l2P0 (c_lo : ℝ) : ℝ := c_lo * l2A0

private def l2Sqrt2Cert (a_lo t_lo c_lo : ℝ) : Prop :=
  0 ≤ t_lo ∧ t_lo < 1 / 2 ∧ 0 < c_lo ∧
    c_lo * (3 - (5 - 1 / 1000) * t_lo) ≤ 4 * (14142 / 10000) * (31415 / 10000) * (1 + t_lo) ∧
    0 < l2P2 ∧ 0 < 2 * l2P2 * a_lo + l2P1 c_lo ∧
    0 < l2P2 * a_lo ^ 2 + l2P1 c_lo * a_lo + l2P0 c_lo

private lemma sixPtL2_neg_sqrt2_zero_of_sub {a a_lo t_lo c_lo : ℝ} (ha : 96 / 10 ≤ a)
    (halo : a_lo ≤ a) (ht : t_lo ≤ Real.exp (-a / 4)) (hcert : l2Sqrt2Cert a_lo t_lo c_lo) :
    0 < sixPtL2 a (-Real.sqrt 2 / 2, 0) := by
  obtain ⟨ht_nn, ht_lt, hc_pos, hc_le, hp2_pos, hder_pos, hval_pos⟩ := hcert
  have ha0 : 0 < a := by linarith only [ha]
  have hs2 := sqrt_two_bounds; have hpi := pi_bounds_d4
  obtain ⟨hinv_sp_lo, -, -, hs3_pi_hi⟩ := coeff_pi_sqrt3_bounds
  have ht1_oo : -Real.sqrt 2 / 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hs2.2], by linarith only [hs2.1]⟩
  have hbv := (basicvalues ha ⟨ht1_oo.1.le, ht1_oo.2.le⟩).1
  have hbd3 := deriv_f1Large_le_three_term ha ht1_oo; dsimp only at hbd3
  rw [arccos_neg_sqrt2_div_two_pi] at hbv hbd3; rw [sin_three_pi_div_four] at hbd3
  have hexp_tail : 11 * Real.exp (-3 * a / 2) ≤ epsLarge := by
    rw [epsLarge_def]
    have h72 : Real.exp (36 / 5 : ℝ) ^ 2 ≤ Real.exp (3 * a / 2) := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith only [ha])
    have hp4 := exp_poly4_le (w := 36 / 5) (by norm_num)
    have hbig : (11000 : ℝ) ≤ Real.exp (36 / 5) ^ 2 := by nlinarith only [hp4]
    have hinv : Real.exp (-3 * a / 2) ≤ 1 / 11000 := by
      rw [show -3 * a / 2 = -(3 * a / 2) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans hbig h72)
    linarith only [hinv]
  have ht_ub : Real.exp (-a / 4) ≤ 1 / 5 := by
    have hp4 := exp_poly4_le (w := 12 / 5) (by norm_num)
    have hle : (5 : ℝ) ≤ Real.exp (a / 4) :=
      le_trans (by norm_num) (le_trans hp4 (Real.exp_le_exp.mpr (by linarith only [ha])))
    rw [show -a / 4 = -(a / 4) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hle
  have hdf1_pos : 0 < deriv (f1Large a) (-Real.sqrt 2 / 2) :=
    deriv_f1Large_pos ha0 ⟨ht1_oo.1.le, ht1_oo.2.le⟩
  have hdf1_ub : deriv (f1Large a) (-Real.sqrt 2 / 2) ≤
      a * Real.exp (-9 * a / 64) * (3 - (5 - epsLarge) * Real.exp (-a / 4)) /
        (4 * Real.sqrt 2 * Real.pi) := by
    refine le_trans hbd3 ?_
    have hexp_split : Real.exp (-a * (1 + 2 * (3 / 8 : ℝ))) =
        Real.exp (-3 * a / 2) * Real.exp (-a / 4) := by rw [← Real.exp_add]; congr 1; ring
    have hinner : (3 / 8 : ℝ) - (1 - 3 / 8) * Real.exp (-a * (1 - 2 * (3 / 8 : ℝ))) +
          (3 / 8 + 1) * Real.exp (-a * (1 + 2 * (3 / 8 : ℝ))) ≤
        (3 - (5 - epsLarge) * Real.exp (-a / 4)) / 8 := by
      rw [hexp_split, show -a * (1 - 2 * (3 / 8 : ℝ)) = -a / 4 by ring]
      linarith only [mul_le_mul_of_nonneg_right hexp_tail (Real.exp_pos (-a / 4)).le]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (by positivity :
        0 ≤ a * Real.exp (-a * (3 / 8 : ℝ) ^ 2))) (by positivity : 0 ≤ Real.pi * (Real.sqrt 2 / 2))
    refine le_trans h1 (le_of_eq ?_)
    rw [show -a * (3 / 8 : ℝ) ^ 2 = -9 * a / 64 by ring]; field_simp [Real.pi_ne_zero, hs2_ne]; ring
  have hf1_lb : Real.exp (-9 * a / 64) * (1 + Real.exp (-a / 4)) <
      f1Large a (-Real.sqrt 2 / 2) := by
    refine lt_of_eq_of_lt ?_ hbv
    rw [mul_add, mul_one, ← Real.exp_add]
    congr 2 <;> ring
  have hrat_f1 : c_lo / a <
      f1Large a (-Real.sqrt 2 / 2) / deriv (f1Large a) (-Real.sqrt 2 / 2) := by
    rw [lt_div_iff₀ hdf1_pos]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdf1_ub (by positivity))
      (lt_of_le_of_lt ?_ hf1_lb)
    rw [epsLarge_def]
    have hden_t0_pos : 0 < 3 - (5 - 1 / 1000 : ℝ) * t_lo := by linarith only [ht_lt]
    have hc_div : c_lo ≤ 4 * (14142 / 10000) * (31415 / 10000) *
        ((1 + t_lo) / (3 - (5 - 1 / 1000) * t_lo)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden_t0_pos]; exact hc_le
    have hmon_t : (1 + t_lo) / (3 - (5 - 1 / 1000) * t_lo) ≤
        (1 + Real.exp (-a / 4)) / (3 - (5 - 1 / 1000 : ℝ) * Real.exp (-a / 4)) := by
      rw [div_le_div_iff₀ hden_t0_pos (by linarith only [ht_ub])]
      nlinarith only [ht, ht_nn, ht_lt, ht_ub]
    have hprod_pi : (14142 / 10000 : ℝ) * (31415 / 10000) ≤ Real.sqrt 2 * Real.pi :=
      mul_le_mul hs2.1.le hpi.1.le (by norm_num) (Real.sqrt_nonneg 2)
    have hden_pos1 : 0 < 3 - (5 - 1 / 1000 : ℝ) * Real.exp (-a / 4) := by linarith only [ht_ub]
    have hc_le2 : c_lo ≤ 4 * Real.sqrt 2 * Real.pi *
        ((1 + Real.exp (-a / 4)) / (3 - (5 - 1 / 1000) * Real.exp (-a / 4))) := by
      refine le_trans hc_div ?_
      have h4p : 4 * (14142 / 10000 : ℝ) * (31415 / 10000) ≤ 4 * Real.sqrt 2 * Real.pi := by
        linarith only [hprod_pi]
      exact mul_le_mul h4p hmon_t (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_right hc_le2
      (show 0 ≤ Real.exp (-9 * a / 64) * (3 - (5 - 1 / 1000) * Real.exp (-a / 4)) /
        (4 * Real.sqrt 2 * Real.pi) by positivity)
    have hlhs : c_lo / a * (a * Real.exp (-9 * a / 64) *
        (3 - (5 - 1 / 1000) * Real.exp (-a / 4)) / (4 * Real.sqrt 2 * Real.pi)) =
        c_lo * (Real.exp (-9 * a / 64) * (3 - (5 - 1 / 1000) * Real.exp (-a / 4)) /
          (4 * Real.sqrt 2 * Real.pi)) := by have ha_ne : a ≠ 0 := ha0.ne'; field_simp [ha_ne]
    have hrhs : 4 * Real.sqrt 2 * Real.pi *
        ((1 + Real.exp (-a / 4)) / (3 - (5 - 1 / 1000) * Real.exp (-a / 4))) *
        (Real.exp (-9 * a / 64) * (3 - (5 - 1 / 1000) * Real.exp (-a / 4)) /
          (4 * Real.sqrt 2 * Real.pi)) =
        Real.exp (-9 * a / 64) * (1 + Real.exp (-a / 4)) := by
      have h4p_ne : (4 * Real.sqrt 2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [show 4 * Real.sqrt 2 * Real.pi *
            ((1 + Real.exp (-a / 4)) / (3 - (5 - 1 / 1000) * Real.exp (-a / 4))) *
            (Real.exp (-9 * a / 64) * (3 - (5 - 1 / 1000) * Real.exp (-a / 4)) /
              (4 * Real.sqrt 2 * Real.pi)) =
          ((4 * Real.sqrt 2 * Real.pi) / (4 * Real.sqrt 2 * Real.pi)) *
            (((3 - (5 - 1 / 1000) * Real.exp (-a / 4)) /
              (3 - (5 - 1 / 1000) * Real.exp (-a / 4))) *
              (Real.exp (-9 * a / 64) * (1 + Real.exp (-a / 4)))) by ring,
        div_self h4p_ne, div_self hden_pos1.ne', one_mul, one_mul]
    exact le_trans (le_of_eq hlhs) (le_trans hm (le_of_eq hrhs))
  obtain ⟨-, ha10, -, -, hb00⟩ := abounds ha
  have hg0 : g6Large a (0, 0) = b00Large a := by rw [g6Large_def, b00Large_def]; ring
  have ha10_pos : 0 < a10Large a := by
    have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, 0)) (by norm_num)
    rwa [deriv_g6Large_fst, mul_zero, add_zero] at this
  have hA_pos : 0 < l2A0 + l2A1 * a := by dsimp only [l2A0, l2A1]; linarith only [ha]
  have hb_ub : Real.exp (a / 3) * b00Large a ≤ l2B0 + l2B1 * a := by
    refine le_trans hb00.2.2 ?_
    dsimp only [l2B0, l2B1]; rw [b00Upper_def, epsLarge_def, eps2Large_def,
      show Real.sqrt 3 * a * (1 + 1 / 1000 : ℝ) / (9 * Real.pi) =
        (a * (1 + 1 / 1000) / 9) * (Real.sqrt 3 / Real.pi) by ring]
    nlinarith only [ha, hs3_pi_hi]
  have ha10_lb : l2A0 + l2A1 * a ≤ Real.exp (a / 3) * a10Large a := by
    refine le_trans ?_ ha10.2.1
    dsimp only [l2A0, l2A1]; rw [a10Lower_def, epsLarge_def,
      show (1 - 1 / 1000 : ℝ) * a / (Real.sqrt 3 * Real.pi) =
        ((1 - 1 / 1000) * a) * (1 / (Real.sqrt 3 * Real.pi)) by ring]
    nlinarith only [ha, hinv_sp_lo]
  have hb_rat : b00Large a / a10Large a ≤ (l2B0 + l2B1 * a) / (l2A0 + l2A1 * a) := by
    rw [show b00Large a / a10Large a = (Real.exp (a / 3) * b00Large a) /
        (Real.exp (a / 3) * a10Large a) by rw [mul_div_mul_left _ _ (Real.exp_pos (a / 3)).ne']]
    exact div_le_div₀ (le_trans (le_trans hb00.1 hb00.2.1) hb_ub) hb_ub hA_pos ha10_lb
  rw [sixPtL2_apply, hg0, mul_zero, add_zero]
  have hquad : (l2B0 + l2B1 * a) / (l2A0 + l2A1 * a) < c_lo / a + (14142 / 10000) / 2 := by
    rw [div_add_div _ _ ha0.ne' (by norm_num), div_lt_div_iff₀ hA_pos (by positivity)]
    have hid : (c_lo * 2 + a * (14142 / 10000)) * (l2A0 + l2A1 * a) - (l2B0 + l2B1 * a) * (a * 2) =
        2 * (l2P2 * a ^ 2 + l2P1 c_lo * a + l2P0 c_lo) := by dsimp only [l2P2, l2P1, l2P0]; ring
    have hslope : 0 ≤ l2P2 * (a + a_lo) + l2P1 c_lo := by
      rw [show l2P2 * (a + a_lo) + l2P1 c_lo =
        (2 * l2P2 * a_lo + l2P1 c_lo) + l2P2 * (a - a_lo) by ring]
      exact add_nonneg hder_pos.le (mul_nonneg hp2_pos.le (sub_nonneg.mpr halo))
    have hdiff : l2P2 * a ^ 2 + l2P1 c_lo * a + l2P0 c_lo -
          (l2P2 * a_lo ^ 2 + l2P1 c_lo * a_lo + l2P0 c_lo) =
        (a - a_lo) * (l2P2 * (a + a_lo) + l2P1 c_lo) := by ring
    have hinc : l2P2 * a_lo ^ 2 + l2P1 c_lo * a_lo + l2P0 c_lo ≤
        l2P2 * a ^ 2 + l2P1 c_lo * a + l2P0 c_lo := by nlinarith only [halo, hslope, hdiff]
    linarith only [hid, hinc, hval_pos]
  linarith only [hrat_f1, hb_rat, hquad, hs2.1]

/-- **Appendix D.5.6**: positivity of `sixPtL2 a (-√2 / 2, 0)` for all `a ≥ 96 / 10`. -/
theorem sixPtL2_neg_sqrt2_zero_pos {a : ℝ} (ha : 96 / 10 ≤ a) :
    0 < sixPtL2 a (-Real.sqrt 2 / 2, 0) := by
  rcases le_or_gt a (97 / 10) with h1 | h1
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 88 / 1000) (c_lo := 944 / 125) ha ha
      (exp_neg_quarter_lb h1 (by norm_num) (by norm_num) (by norm_num))
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)
  rcases le_or_gt a (98 / 10) with h2 | h2
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 86 / 1000) (c_lo := 7509 / 1000) ha h1.le
      (exp_neg_quarter_lb h2 (by norm_num) (by norm_num) (by norm_num))
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)
  rcases le_or_gt a 10 with h3 | h3
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 81 / 1000) (c_lo := 3701 / 500) ha h2.le
      (exp_neg_quarter_lb h3 (by norm_num) (by norm_num) (by norm_num))
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)
  rcases le_or_gt a (104 / 10) with h4 | h4
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 74 / 1000) (c_lo := 907 / 125) ha h3.le
      (exp_neg_quarter_lb h4 (by norm_num) (by norm_num) (by norm_num))
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)
  rcases le_or_gt a 11 with h5 | h5
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 63 / 1000) (c_lo := 1407 / 200) ha h4.le
      (exp_neg_quarter_lb h5 (by norm_num) (by norm_num) (by norm_num))
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)
  rcases le_or_gt a 12 with h6 | h6
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 49 / 1000) (c_lo := 3383 / 500) ha h5.le
      (exp_neg_quarter_lb h6 (by norm_num) (by norm_num) (by norm_num))
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)
  · exact sixPtL2_neg_sqrt2_zero_of_sub (t_lo := 0) (c_lo := 5923 / 1000) ha h6.le
      (Real.exp_pos _).le
      (by dsimp only [l2Sqrt2Cert, l2P2, l2P1, l2P0, l2A0, l2A1, l2B0, l2B1]; norm_num)

/-- Strict antitonicity of `s₁ ↦ sixPtL2 a (s₁, t₂)` on `[-1, 1]` for `0 < a`. -/
theorem strictAntiOn_sixPtL2_fst {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    StrictAntiOn (fun s₁ ↦ sixPtL2 a (s₁, t₂)) (Set.Icc (-1 : ℝ) 1) := by
  have hcd : ContDiff ℝ ∞ (f1Large a) := (contDiff_f1Large ha).of_le (by simp)
  have hd0 : Differentiable ℝ (f1Large a) := hcd.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv (f1Large a)) :=
    (hcd.iterate_deriv 1).differentiable (by simp)
  have hd_on : ∀ s₁ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun u ↦ sixPtL2 a (u, t₂))
        (-(f1Large a s₁ * iteratedDeriv 2 (f1Large a) s₁) / deriv (f1Large a) s₁ ^ 2) s₁ :=
    fun s₁ hs₁ ↦ by
      have hdf1_pos := deriv_f1Large_pos ha hs₁
      have hdiv := (hd0 s₁).hasDerivAt.div (hd1 s₁).hasDerivAt hdf1_pos.ne'
      have hsub := (hdiv.sub (hasDerivAt_id' s₁)).sub_const
        (g6Large a (0, t₂) / (a10Large a + a02Large a * t₂))
      refine (hsub.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ (sixPtL2_apply a (u, t₂)).symm)).congr_deriv ?_
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      field_simp [hdf1_pos.ne']; ring
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1)
    (fun s₁ hs₁ ↦ (hd_on s₁ hs₁).continuousAt.continuousWithinAt) fun s₁ hs₁ ↦ ?_
  have hs₁_cc : s₁ ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hs₁
  rw [(hd_on s₁ hs₁_cc).deriv]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (f1Large_pos ha hs₁_cc.1) (iteratedDeriv_f1Large_pos ha 2 hs₁_cc)))
    (sq_pos_of_pos (deriv_f1Large_pos ha hs₁_cc))

/-- Strict antitonicity of `s₂ ↦ sixPtL2 a (t₁, s₂)` on `[-1 / 2, 1]` for `a ≥ 96 / 10`. -/
theorem strictAntiOn_sixPtL2_snd {a : ℝ} (ha : 96 / 10 ≤ a) (t₁ : ℝ) :
    StrictAntiOn (fun s₂ ↦ sixPtL2 a (t₁, s₂)) (Set.Icc (-1 / 2 : ℝ) 1) := by
  have hd_on : ∀ s₂ ∈ Set.Icc (-1 / 2 : ℝ) 1,
      HasDerivAt (fun u ↦ sixPtL2 a (t₁, u))
        (sixPtN2 a s₂ / (a10Large a + a02Large a * s₂) ^ 2) s₂ := fun s₂ hs₂ ↦ by
    have hden_pos : 0 < a10Large a + a02Large a * s₂ := by
      have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, s₂)) hs₂.1
      rwa [deriv_g6Large_fst] at this
    have hnum : HasDerivAt (fun u : ℝ ↦ b00Large a + a01Large a * u + a02Large a * u ^ 2)
        (a01Large a + 2 * a02Large a * s₂) s₂ :=
      (((hasDerivAt_const s₂ _).add ((hasDerivAt_id' s₂).const_mul _)).add
        ((hasDerivAt_pow 2 s₂).const_mul (a02Large a))).congr_deriv (by ring)
    have hnum' : HasDerivAt (fun u : ℝ ↦ g6Large a (0, u))
        (a01Large a + 2 * a02Large a * s₂) s₂ :=
      hnum.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [g6Large_def, b00Large_def]; ring)
    have hden : HasDerivAt (fun u : ℝ ↦ a10Large a + a02Large a * u) (a02Large a) s₂ :=
      ((hasDerivAt_const s₂ _).add ((hasDerivAt_id' s₂).const_mul _)).congr_deriv (by ring)
    have hsub := (hasDerivAt_const s₂ (f1Large a t₁ / deriv (f1Large a) t₁ - t₁)).sub
      (hnum'.div hden hden_pos.ne')
    refine (hsub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (sixPtL2_apply a (t₁, u)).symm)).congr_deriv ?_
    rw [g6Large_def, sixPtN2_apply, b00Large_def]; dsimp only
    field_simp [hden_pos.ne']; ring
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1 / 2) 1)
    (fun s₂ hs₂ ↦ (hd_on s₂ hs₂).continuousAt.continuousWithinAt) fun s₂ hs₂ ↦ ?_
  have hs₂_cc : s₂ ∈ Set.Icc (-1 / 2 : ℝ) 1 := interior_subset hs₂
  have hden_pos : 0 < a10Large a + a02Large a * s₂ := by
    have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, s₂)) hs₂_cc.1
    rwa [deriv_g6Large_fst] at this
  rw [(hd_on s₂ hs₂_cc).deriv]
  exact div_neg_of_neg_of_pos (sixPtN2_neg ha hs₂_cc.1) (sq_pos_of_pos hden_pos)

/-- **Appendix D.5.6**:
for `a ≥ 96 / 10`, `sixPtL2 a p > 0` throughout
`([-1, 0] × [-1/2, -1/5]) ∪ ([-1, -√2 / 2] × [-1/2, 0])`. -/
theorem sixPtL2_pos_on_regionE {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 / 2 : ℝ) (-1 / 5)) ∪
      (Set.Icc (-1 : ℝ) (-Real.sqrt 2 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) 0)) :
    0 < sixPtL2 a p := by
  have ha0 : 0 < a := by linarith
  have hs2 := sqrt_two_bounds
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have h1 := (strictAntiOn_sixPtL2_fst ha0 p.2).antitoneOn
      ⟨hp1.1, by linarith [hp1.2]⟩ ⟨by norm_num, by norm_num⟩ hp1.2
    have h2 := (strictAntiOn_sixPtL2_snd ha 0).antitoneOn
      ⟨hp2.1, by linarith [hp2.2]⟩ ⟨by norm_num, by norm_num⟩ hp2.2
    exact lt_of_lt_of_le (sixPtL2_zero_neg_fifth_pos ha) (le_trans h2 h1)
  · have h1 := (strictAntiOn_sixPtL2_fst ha0 p.2).antitoneOn
      ⟨hp1.1, by linarith [hp1.2, hs2.1]⟩ ⟨by linarith [hs2.2], by linarith [hs2.1]⟩ hp1.2
    have h2 := (strictAntiOn_sixPtL2_snd ha (-Real.sqrt 2 / 2)).antitoneOn
      ⟨hp2.1, by linarith [hp2.2]⟩ ⟨by norm_num, by norm_num⟩ hp2.2
    exact lt_of_lt_of_le (sixPtL2_neg_sqrt2_zero_pos ha) (le_trans h2 h1)

end

end Papers.arxiv_2307_15822
