module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Xin-Yu Wang, "Robust
   Trading in a Generalized Lattice Market", arXiv:2310.11023 (v1),
   https://arxiv.org/abs/2310.11023v1, DOI: https://doi.org/10.1016/j.jedc.2025.105083. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Convex and Monotone Exponential Functions

This module formalizes under standard Lean axioms the auxiliary exponential functions,
strict convexity and monotonicity results, stationary-point characterizations, and right-branch
inverse functions used in the gain-loss analysis of Chung-Han Hsieh and Xin-Yu Wang,
"Robust Trading in a Generalized Lattice Market" (`arXiv:2310.11023v1`).

## Main declarations

- `Papers.arxiv_2310_11023.expSum`: auxiliary sum
  `\theta(\varepsilon) = a^\varepsilon + b^\varepsilon`.
- `Papers.arxiv_2310_11023.strictConvexOn_expSum`,
  `Papers.arxiv_2310_11023.strictConvexOn_expSum_Ioi`: strict convexity of `\theta` on `ℝ` and
  on `(0, ∞)` when `a, b > 0` and `a, b ≠ 1`.
- `Papers.arxiv_2310_11023.hasDerivAt_expSum`: derivative formula
  `\theta'(\varepsilon) = a^\varepsilon \log a + b^\varepsilon \log b`.
- `Papers.arxiv_2310_11023.expSumMinPt`: the unique stationary point
  `\varepsilon^* = \log(-\log b / \log a) / (\log a - \log b)`.
- `Papers.arxiv_2310_11023.expSumMinPt_foc`, `Papers.arxiv_2310_11023.expSum_foc_unique`,
  `Papers.arxiv_2310_11023.isStrictMinOn_expSum_univ`,
  `Papers.arxiv_2310_11023.expSumMinPt_pos_iff`,
  `Papers.arxiv_2310_11023.isUniqueMinOn_expSum_Ioi_of_mul_lt_one`,
  `Papers.arxiv_2310_11023.strictMonoOn_expSum_Ici`,
  `Papers.arxiv_2310_11023.strictAntiOn_expSum_Iic`: global and positive-half-line minimizer
  and monotonicity properties of `\theta`.
- `Papers.arxiv_2310_11023.counterexample_lemma_strict_convexity`: explicit counterexample
  `(a, b) = (4, 1 / 2)` showing that `\varepsilon^* > 0` requires the additional condition
  `a * b < 1`.
- `Papers.arxiv_2310_11023.tendsto_expSum_atTop`,
  `Papers.arxiv_2310_11023.Ici_subset_image_Ici_expSum`,
  `Papers.arxiv_2310_11023.expSumInv`, `Papers.arxiv_2310_11023.expSum_expSumInv`,
  `Papers.arxiv_2310_11023.expSumMinPt_le_expSumInv`,
  `Papers.arxiv_2310_11023.expSumMinPt_lt_expSumInv`,
  `Papers.arxiv_2310_11023.expSumMinPt_lt_expSumInv_of_two_le`,
  `Papers.arxiv_2310_11023.expSumInv_lt_iff`: surjectivity and exact right-branch inverse
  `\theta^{-1}` on `[\varepsilon^*, \infty)`.
- `Papers.arxiv_2310_11023.symmExpSum`, `Papers.arxiv_2310_11023.strictMonoOn_symmExpSum_Ioi`,
  `Papers.arxiv_2310_11023.strictMonoOn_symmExpSum_Ici`,
  `Papers.arxiv_2310_11023.bddBelow_symmExpSum_Ioi`,
  `Papers.arxiv_2310_11023.sInf_symmExpSum_Ioi`, `Papers.arxiv_2310_11023.symmExpSumInv`,
  `Papers.arxiv_2310_11023.symmExpSum_symmExpSumInv`,
  `Papers.arxiv_2310_11023.symmExpSumInv_pos`, `Papers.arxiv_2310_11023.symmExpSumInv_lt_iff`:
  strict monotonicity, infimum `2`, and exact positive-branch inverse `\phi^{-1}` of
  `\phi(\varepsilon) = z^\varepsilon + z^{-\varepsilon}`.

## Source correspondence

- Lemma 3.6: `expSum`, `strictConvexOn_expSum`,
  `strictConvexOn_expSum_Ioi`, `hasDerivAt_expSum`, `expSumMinPt`, `expSumMinPt_foc`,
  `expSum_foc_unique`, `isStrictMinOn_expSum_univ`, `expSumMinPt_pos_iff`,
  `isUniqueMinOn_expSum_Ioi_of_mul_lt_one`, `strictMonoOn_expSum_Ici`, `strictAntiOn_expSum_Iic`,
  and `counterexample_lemma_strict_convexity`.
- Theorem 3.2 (right-branch inverse `\theta^{-1}`): `tendsto_expSum_atTop`,
  `Ici_subset_image_Ici_expSum`, `expSumInv`, `expSum_expSumInv`, `expSumMinPt_le_expSumInv`,
  `expSumMinPt_lt_expSumInv`, `expSumMinPt_lt_expSumInv_of_two_le`, and `expSumInv_lt_iff`.
- Lemma 3.7 and Theorem 3.3
  (, inverse `\phi^{-1}`): `symmExpSum`,
  `strictMonoOn_symmExpSum_Ioi`, `strictMonoOn_symmExpSum_Ici`, `bddBelow_symmExpSum_Ioi`,
  `sInf_symmExpSum_Ioi`, `symmExpSumInv`, `symmExpSum_symmExpSumInv`, `symmExpSumInv_pos`, and
  `symmExpSumInv_lt_iff`.

## Formalization Notes

- In `arXiv:2310.11023v1`, Lemma 3.6 states that for
  `\theta(\varepsilon) = a^\varepsilon + b^\varepsilon` on `\mathbb{R}_{++} = (0, \infty)`,
  whenever either `a > 1` and `b < 1` or `a < 1` and `b > 1`, the function attains a unique
  minimum at some `\varepsilon^* > 0` satisfying
  `a^{\varepsilon^*} \log a + b^{\varepsilon^*} \log b = 0`. On `\mathbb{R}`, the unique global
  minimizer is `\varepsilon^* = \log(-\log b / \log a) / (\log a - \log b)`, and
  `expSumMinPt_pos_iff` shows that `\varepsilon^* > 0` holds if and only if `a * b < 1`. When
  `a * b \ge 1` (for example `(a, b) = (4, 1 / 2)`, where `a * b = 2 > 1` and
  `\varepsilon^* = -1 / 3 < 0`), `\theta` is strictly increasing on `(0, \infty)`, attains no
  minimum on `(0, \infty)`, and satisfies `\theta'(\varepsilon) > 0` for all `\varepsilon > 0`
  (`counterexample_lemma_strict_convexity`). In the subsequent application to Theorem 3.2,
  the parameters satisfy `a_i b_i < 1`, so `\varepsilon_i^* > 0` holds there.
- In the second sentence of Lemma 3.6, the source text
  writes `\phi(\varepsilon)` as a typographical slip for `\theta(\varepsilon)`.
-/

public section

namespace Papers.arxiv_2310_11023

/-! ### Auxiliary Exponential Sum and Strict Convexity -/

/-- Auxiliary exponential sum `\theta(\varepsilon) = a^\varepsilon + b^\varepsilon` on `ℝ`. -/
@[expose]
noncomputable def expSum (a b ε : ℝ) : ℝ := a ^ ε + b ^ ε

/-- Unfolding identity for `expSum`. -/
theorem expSum_def (a b ε : ℝ) : expSum a b ε = a ^ ε + b ^ ε := rfl

/-- Evaluation identity for `expSum`. -/
@[simp, grind =]
theorem expSum_apply (a b ε : ℝ) : expSum a b ε = a ^ ε + b ^ ε := rfl

/-- Evaluation of `expSum` at `0`: `a ^ 0 + b ^ 0 = 2`. -/
theorem expSum_zero (a b : ℝ) : expSum a b 0 = 2 := by
  simp only [expSum_apply, Real.rpow_zero]
  norm_num

private lemma strictConvexOn_rpow_left {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ a ^ x) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  have hxy' : Real.log a * x ≠ Real.log a * y := fun h ↦ hxy (mul_left_cancel₀ hlog h)
  have hexp := strictConvexOn_exp.2 (Set.mem_univ (Real.log a * x))
    (Set.mem_univ (Real.log a * y)) hxy' hu hv huv
  simp only [smul_eq_mul] at hexp ⊢
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
  have hlin : Real.log a * (u * x + v * y) = u * (Real.log a * x) + v * (Real.log a * y) := by
    ring
  rw [hlin]
  exact hexp

/-- Strict convexity of `expSum a b` on `ℝ` whenever `0 < a`, `a ≠ 1`, `0 < b`, and `b ≠ 1`. -/
theorem strictConvexOn_expSum {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hb : 0 < b) (hb1 : b ≠ 1) :
    StrictConvexOn ℝ Set.univ (expSum a b) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hax := (strictConvexOn_rpow_left ha ha1).2 (Set.mem_univ x) (Set.mem_univ y) hxy hu hv huv
  have hbx := (strictConvexOn_rpow_left hb hb1).2 (Set.mem_univ x) (Set.mem_univ y) hxy hu hv huv
  simp only [expSum_apply, smul_eq_mul] at hax hbx ⊢
  linarith

/-- Strict convexity of `expSum a b` on `(0, ∞)` whenever `0 < a`, `a ≠ 1`, `0 < b`, and `b ≠ 1`. -/
theorem strictConvexOn_expSum_Ioi {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hb : 0 < b) (hb1 : b ≠ 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (expSum a b) := by
  refine ⟨convex_Ioi 0, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  exact (strictConvexOn_expSum ha ha1 hb hb1).2 (Set.mem_univ x) (Set.mem_univ y) hxy hu hv huv

/-- Derivative of `expSum a b` at any `ε : ℝ` for positive bases `0 < a` and `0 < b`. -/
theorem hasDerivAt_expSum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ε : ℝ) :
    HasDerivAt (expSum a b) (a ^ ε * Real.log a + b ^ ε * Real.log b) ε := by
  have ha' : HasDerivAt (fun x : ℝ ↦ a ^ x) (Real.log a * 1 * a ^ ε) ε :=
    (hasDerivAt_id ε).const_rpow ha
  have hb' : HasDerivAt (fun x : ℝ ↦ b ^ x) (Real.log b * 1 * b ^ ε) ε :=
    (hasDerivAt_id ε).const_rpow hb
  exact (ha'.add hb').congr_deriv (by ring)

private lemma differentiable_expSum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Differentiable ℝ (expSum a b) :=
  fun ε ↦ (hasDerivAt_expSum ha hb ε).differentiableAt

private lemma continuous_expSum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (expSum a b) :=
  (differentiable_expSum ha hb).continuous

/-! ### Stationary Point and Global Minimizer of `expSum` -/

/-- Unique global minimizer `\varepsilon^* = \log(-\log b / \log a) / (\log a - \log b)` of
`expSum a b` on `ℝ` when `a` and `b` lie on opposite sides of `1`. -/
@[expose]
noncomputable def expSumMinPt (a b : ℝ) : ℝ :=
  Real.log (-Real.log b / Real.log a) / (Real.log a - Real.log b)

/-- Unfolding identity for `expSumMinPt`. -/
theorem expSumMinPt_def (a b : ℝ) :
    expSumMinPt a b = Real.log (-Real.log b / Real.log a) / (Real.log a - Real.log b) := rfl

private lemma opp_signs_props {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    0 < a ∧ 0 < b ∧ a ≠ 1 ∧ b ≠ 1 ∧ 0 < -Real.log b / Real.log a ∧ Real.log a - Real.log b ≠ 0 := by
  rcases h with ⟨ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb1⟩
  · have ha0 : 0 < a := by linarith
    have hloga : 0 < Real.log a := Real.log_pos ha1
    have hlogb : Real.log b < 0 := Real.log_neg hb0 hb1
    exact ⟨ha0, hb0, ha1.ne', hb1.ne, div_pos (neg_pos.mpr hlogb) hloga, by linarith⟩
  · have hb0 : 0 < b := by linarith
    have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
    have hlogb : 0 < Real.log b := Real.log_pos hb1
    exact ⟨ha0, hb0, ha1.ne, hb1.ne', div_pos_of_neg_of_neg (neg_neg_of_pos hlogb) hloga,
      by linarith⟩

/-- Uniqueness of the first-order optimality condition for `expSum a b`: when `a` and `b` lie on
opposite sides of `1`, `a ^ ε * Real.log a + b ^ ε * Real.log b = 0` holds if and only if
`ε = expSumMinPt a b`. -/
theorem expSum_foc_unique {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) (ε : ℝ) :
    a ^ ε * Real.log a + b ^ ε * Real.log b = 0 ↔ ε = expSumMinPt a b := by
  obtain ⟨ha, hb, ha1, _, hratio, hdiff⟩ := opp_signs_props h
  have hloga : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  have haε : 0 < a ^ ε := Real.rpow_pos_of_pos ha ε
  have hbε : 0 < b ^ ε := Real.rpow_pos_of_pos hb ε
  have hexp_ratio : a ^ ε / b ^ ε = Real.exp ((Real.log a - Real.log b) * ε) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_sub]
    ring_nf
  have hstep1 : a ^ ε * Real.log a + b ^ ε * Real.log b = 0 ↔
      a ^ ε / b ^ ε = -Real.log b / Real.log a := by
    rw [div_eq_div_iff hbε.ne' hloga]
    constructor <;> intro h0 <;> linarith
  rw [hstep1, hexp_ratio]
  constructor
  · intro heq
    have hlog := congrArg Real.log heq
    rw [Real.log_exp] at hlog
    rw [expSumMinPt_def, eq_div_iff hdiff]
    linarith
  · intro heq
    subst heq
    rw [expSumMinPt_def, mul_div_cancel₀ _ hdiff, Real.exp_log hratio]

/-- First-order optimality condition for `expSum a b` at `expSumMinPt a b`. -/
theorem expSumMinPt_foc {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    a ^ expSumMinPt a b * Real.log a + b ^ expSumMinPt a b * Real.log b = 0 :=
  (expSum_foc_unique h (expSumMinPt a b)).mpr rfl

private lemma deriv_expSum_pos_of_gt_minPt {a b ε : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hε : expSumMinPt a b < ε) :
    0 < a ^ ε * Real.log a + b ^ ε * Real.log b := by
  have hfoc := expSumMinPt_foc h
  rcases h with ⟨ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb1⟩
  · have hloga : 0 < Real.log a := Real.log_pos ha1
    have hlogb : Real.log b < 0 := Real.log_neg hb0 hb1
    have ha_lt := Real.rpow_lt_rpow_of_exponent_lt ha1 hε
    have hb_lt := Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 hε
    have h1 := mul_lt_mul_of_pos_right ha_lt hloga
    have h2 := mul_lt_mul_of_pos_right hb_lt (neg_pos.mpr hlogb)
    linarith
  · have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
    have hlogb : 0 < Real.log b := Real.log_pos hb1
    have ha_lt := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hε
    have hb_lt := Real.rpow_lt_rpow_of_exponent_lt hb1 hε
    have h1 := mul_lt_mul_of_pos_right ha_lt (neg_pos.mpr hloga)
    have h2 := mul_lt_mul_of_pos_right hb_lt hlogb
    linarith

private lemma deriv_expSum_neg_of_lt_minPt {a b ε : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hε : ε < expSumMinPt a b) :
    a ^ ε * Real.log a + b ^ ε * Real.log b < 0 := by
  have hfoc := expSumMinPt_foc h
  rcases h with ⟨ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb1⟩
  · have hloga : 0 < Real.log a := Real.log_pos ha1
    have hlogb : Real.log b < 0 := Real.log_neg hb0 hb1
    have ha_lt := Real.rpow_lt_rpow_of_exponent_lt ha1 hε
    have hb_lt := Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 hε
    have h1 := mul_lt_mul_of_pos_right ha_lt hloga
    have h2 := mul_lt_mul_of_pos_right hb_lt (neg_pos.mpr hlogb)
    linarith
  · have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
    have hlogb : 0 < Real.log b := Real.log_pos hb1
    have ha_lt := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hε
    have hb_lt := Real.rpow_lt_rpow_of_exponent_lt hb1 hε
    have h1 := mul_lt_mul_of_pos_right ha_lt (neg_pos.mpr hloga)
    have h2 := mul_lt_mul_of_pos_right hb_lt hlogb
    linarith

/-- `expSum a b` is strictly increasing on `[expSumMinPt a b, ∞)` when `a` and `b` lie on
opposite sides of `1`. -/
theorem strictMonoOn_expSum_Ici {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    StrictMonoOn (expSum a b) (Set.Ici (expSumMinPt a b)) := by
  obtain ⟨ha, hb, _⟩ := opp_signs_props h
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _) (continuous_expSum ha hb).continuousOn
    (fun x _ ↦ (hasDerivAt_expSum ha hb x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_expSum_pos_of_gt_minPt h hx

/-- `expSum a b` is strictly decreasing on `(-∞, expSumMinPt a b]` when `a` and `b` lie on
opposite sides of `1`. -/
theorem strictAntiOn_expSum_Iic {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    StrictAntiOn (expSum a b) (Set.Iic (expSumMinPt a b)) := by
  obtain ⟨ha, hb, _⟩ := opp_signs_props h
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic _) (continuous_expSum ha hb).continuousOn
    (fun x _ ↦ (hasDerivAt_expSum ha hb x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Iic] at hx
  exact deriv_expSum_neg_of_lt_minPt h hx

/-- Strict global minimality of `expSumMinPt a b` for `expSum a b` on `ℝ` when `a` and `b` lie
on opposite sides of `1`. -/
theorem isStrictMinOn_expSum_univ {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    ∀ ε : ℝ, ε ≠ expSumMinPt a b → expSum a b (expSumMinPt a b) < expSum a b ε := by
  intro ε hne
  rcases lt_trichotomy ε (expSumMinPt a b) with hlt | rfl | hgt
  · exact strictAntiOn_expSum_Iic h hlt.le le_rfl hlt
  · exact absurd rfl hne
  · exact strictMonoOn_expSum_Ici h le_rfl hgt.le hgt

/-- When `expSumMinPt a b ≠ 0` and `a, b` lie on opposite sides of `1`, the minimum value
`expSum a b (expSumMinPt a b)` is strictly less than `2`. -/
theorem expSum_min_lt_two {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hne : expSumMinPt a b ≠ 0) :
    expSum a b (expSumMinPt a b) < 2 := by
  calc
    expSum a b (expSumMinPt a b) < expSum a b 0 := isStrictMinOn_expSum_univ h 0 hne.symm
    _ = 2 := expSum_zero a b

/-- When `a` and `b` lie on opposite sides of `1`, the global minimum value
`expSum a b (expSumMinPt a b)` is at most `2`. -/
theorem expSum_min_le_two {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    expSum a b (expSumMinPt a b) ≤ 2 := by
  rcases eq_or_ne (expSumMinPt a b) 0 with h0 | hne
  · rw [h0, expSum_zero]
  · exact (expSum_min_lt_two h hne).le

/-- Positivity criterion for the global minimizer: when `a` and `b` lie on opposite sides of `1`,
`0 < expSumMinPt a b` holds if and only if `a * b < 1`. -/
theorem expSumMinPt_pos_iff {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    0 < expSumMinPt a b ↔ a * b < 1 := by
  rcases h with ⟨ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb1⟩
  · have ha0 : 0 < a := by linarith
    have hloga : 0 < Real.log a := Real.log_pos ha1
    have hlogb : Real.log b < 0 := Real.log_neg hb0 hb1
    have hdiff : 0 < Real.log a - Real.log b := by linarith
    have hratio : 0 < -Real.log b / Real.log a := div_pos (neg_pos.mpr hlogb) hloga
    rw [expSumMinPt_def, div_pos_iff_of_pos_right hdiff, Real.log_pos_iff hratio.le,
      one_lt_div hloga, ← Real.log_neg_iff (mul_pos ha0 hb0), Real.log_mul ha0.ne' hb0.ne']
    constructor <;> intro h' <;> linarith
  · have hb0 : 0 < b := by linarith
    have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
    have hlogb : 0 < Real.log b := Real.log_pos hb1
    have hdiff : 0 < Real.log b - Real.log a := by linarith
    have hratio : 0 < -Real.log b / Real.log a :=
      div_pos_of_neg_of_neg (neg_neg_of_pos hlogb) hloga
    have hneg : Real.log a - Real.log b = -(Real.log b - Real.log a) := by ring
    have hrewrite : expSumMinPt a b =
        (-Real.log (-Real.log b / Real.log a)) / (Real.log b - Real.log a) := by
      rw [expSumMinPt_def, hneg, div_neg, ← neg_div]
    have hratio_eq : -Real.log b / Real.log a = Real.log b / (-Real.log a) := by
      rw [neg_div, ← div_neg]
    rw [hrewrite, div_pos_iff_of_pos_right hdiff, neg_pos, Real.log_neg_iff hratio, hratio_eq,
      div_lt_one (neg_pos.mpr hloga), ← Real.log_neg_iff (mul_pos ha0 hb0),
      Real.log_mul ha0.ne' hb0.ne']
    constructor <;> intro h' <;> linarith

/-- When `a` and `b` lie on opposite sides of `1` and `a * b < 1`, `expSumMinPt a b` belongs to
`(0, ∞)` and is the strict global minimizer of `expSum a b` on `(0, ∞)`. -/
theorem isUniqueMinOn_expSum_Ioi_of_mul_lt_one {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) (hab : a * b < 1) :
    expSumMinPt a b ∈ Set.Ioi 0 ∧
      ∀ ε ∈ Set.Ioi 0, ε ≠ expSumMinPt a b → expSum a b (expSumMinPt a b) < expSum a b ε :=
  ⟨(expSumMinPt_pos_iff h).mpr hab, fun ε _ hne ↦ isStrictMinOn_expSum_univ h ε hne⟩

/-- When `a` and `b` lie on opposite sides of `1` and `a * b < 1`, the minimum value
`expSum a b (expSumMinPt a b)` is strictly less than `2`. -/
theorem expSum_min_lt_two_of_mul_lt_one {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) (hab : a * b < 1) :
    expSum a b (expSumMinPt a b) < 2 :=
  expSum_min_lt_two h ((expSumMinPt_pos_iff h).mpr hab).ne'

/-- Counterexample showing that `a > 1` and `0 < b < 1` alone do not imply that
`expSum a b` attains a minimum on `(0, ∞)` or has a stationary point in `(0, ∞)`: for
`a = 4` and `b = 1 / 2` (so `a * b = 2 > 1`), `expSum 4 (1 / 2)` has no minimizer in `(0, ∞)`
and its derivative is strictly positive for all `ε > 0`. -/
theorem counterexample_lemma_strict_convexity :
    ((1 : ℝ) < 4 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (¬ ∃ ε₀ > 0, ∀ ε > 0, expSum 4 (1 / 2) ε₀ ≤ expSum 4 (1 / 2) ε) ∧
    (∀ ε : ℝ, 0 < ε → (4 : ℝ) ^ ε * Real.log 4 + (1 / 2 : ℝ) ^ ε * Real.log (1 / 2) ≠ 0) := by
  have h1 : (1 : ℝ) < 4 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hopp : ((1 : ℝ) < 4 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∨
      (0 < (4 : ℝ) ∧ (4 : ℝ) < 1 ∧ 1 < (1 / 2 : ℝ)) := Or.inl h1
  have hmin_le : expSumMinPt 4 (1 / 2) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hmul : (4 : ℝ) * (1 / 2 : ℝ) < 1 := (expSumMinPt_pos_iff hopp).mp hpos
    norm_num at hmul
  refine ⟨h1, ?_, ?_⟩
  · rintro ⟨ε₀, hε₀, hmin⟩
    have hhalf_pos : 0 < ε₀ / 2 := half_pos hε₀
    have hhalf_lt : ε₀ / 2 < ε₀ := half_lt_self hε₀
    have hlt := strictMonoOn_expSum_Ici hopp
      (hmin_le.trans hhalf_pos.le) (hmin_le.trans hε₀.le) hhalf_lt
    exact not_lt_of_ge (hmin (ε₀ / 2) hhalf_pos) hlt
  · intro ε hε
    exact (deriv_expSum_pos_of_gt_minPt hopp (hmin_le.trans_lt hε)).ne'

/-! ### Right-Branch Inverse `expSumInv` -/

/-- `expSum a b ε` diverges to `+∞` as `ε → +∞` whenever `a, b > 0` and at least one of `a, b`
exceeds `1`. -/
theorem tendsto_expSum_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 1 < a ∨ 1 < b) :
    Filter.Tendsto (expSum a b) Filter.atTop Filter.atTop := by
  rcases h with ha1 | hb1
  · refine Filter.tendsto_atTop_mono (fun ε ↦ ?_) (tendsto_rpow_atTop_of_base_gt_one a ha1)
    exact le_add_of_nonneg_right (Real.rpow_nonneg hb.le ε)
  · refine Filter.tendsto_atTop_mono (fun ε ↦ ?_) (tendsto_rpow_atTop_of_base_gt_one b hb1)
    exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le ε)

/-- Surjectivity of `expSum a b` from `[expSumMinPt a b, ∞)` onto
`[expSum a b (expSumMinPt a b), ∞)` via the Intermediate Value Theorem. -/
theorem Ici_subset_image_Ici_expSum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 1 < a ∨ 1 < b) :
    Set.Ici (expSum a b (expSumMinPt a b)) ⊆ Set.image (expSum a b) (Set.Ici (expSumMinPt a b)) :=
  intermediate_value_Ici (continuous_expSum ha hb).continuousOn (tendsto_expSum_atTop ha hb h)

/-- Right-branch inverse `\theta^{-1}(y)` of `expSum a b` on `[expSumMinPt a b, ∞)`: returns the
unique `ε ≥ expSumMinPt a b` satisfying `expSum a b ε = y` when `expSum a b (expSumMinPt a b) ≤ y`,
and `expSumMinPt a b` otherwise. -/
@[expose]
noncomputable def expSumInv (a b y : ℝ) : ℝ :=
  @dite _ (∃ ε, expSumMinPt a b ≤ ε ∧ expSum a b ε = y)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ expSumMinPt a b)

/-- Unfolding identity for `expSumInv`. -/
theorem expSumInv_def (a b y : ℝ) :
    expSumInv a b y =
      @dite _ (∃ ε, expSumMinPt a b ≤ ε ∧ expSum a b ε = y)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ expSumMinPt a b) := rfl

/-- `expSumInv a b y` always lies in `[expSumMinPt a b, ∞)`. -/
theorem expSumMinPt_le_expSumInv (a b y : ℝ) :
    expSumMinPt a b ≤ expSumInv a b y := by
  rw [expSumInv_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · exact le_rfl

/-- Right-inverse identity `expSum a b (expSumInv a b y) = y` for `y ≥ expSum a b (expSumMinPt a b)`
when `a` and `b` lie on opposite sides of `1`. -/
theorem expSum_expSumInv {a b y : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hy : expSum a b (expSumMinPt a b) ≤ y) :
    expSum a b (expSumInv a b y) = y := by
  obtain ⟨ha, hb, _⟩ := opp_signs_props h
  have hgt : 1 < a ∨ 1 < b := by
    rcases h with ⟨ha', _⟩ | ⟨_, _, hb'⟩
    · exact Or.inl ha'
    · exact Or.inr hb'
  have hex : ∃ ε, expSumMinPt a b ≤ ε ∧ expSum a b ε = y := by
    obtain ⟨ε, hε, heq⟩ := Ici_subset_image_Ici_expSum ha hb hgt hy
    exact ⟨ε, hε, heq⟩
  rw [expSumInv_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Left-inverse identity `expSumInv a b (expSum a b ε) = ε` on `[expSumMinPt a b, ∞)` when `a`
and `b` lie on opposite sides of `1`. -/
theorem expSumInv_expSum {a b ε : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hε : expSumMinPt a b ≤ ε) :
    expSumInv a b (expSum a b ε) = ε := by
  have hy : expSum a b (expSumMinPt a b) ≤ expSum a b ε :=
    (strictMonoOn_expSum_Ici h).monotoneOn le_rfl hε hε
  exact (strictMonoOn_expSum_Ici h).injOn
    (expSumMinPt_le_expSumInv a b (expSum a b ε)) hε (expSum_expSumInv h hy)

/-- Strict inequality `expSumMinPt a b < expSumInv a b y` whenever `y` strictly exceeds the
minimum value `expSum a b (expSumMinPt a b)`. -/
theorem expSumMinPt_lt_expSumInv {a b y : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hy : expSum a b (expSumMinPt a b) < y) :
    expSumMinPt a b < expSumInv a b y := by
  refine lt_of_le_of_ne (expSumMinPt_le_expSumInv a b y) ?_
  intro heq
  have hval := expSum_expSumInv h hy.le
  rw [← heq] at hval
  linarith

/-- Strict inequality `expSumMinPt a b < expSumInv a b y` whenever `a * b < 1` and `2 ≤ y`. -/
theorem expSumMinPt_lt_expSumInv_of_two_le {a b y : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hab : a * b < 1) (hy : 2 ≤ y) :
    expSumMinPt a b < expSumInv a b y :=
  expSumMinPt_lt_expSumInv h ((expSum_min_lt_two_of_mul_lt_one h hab).trans_le hy)

/-- Order equivalence characterizing `expSumInv a b y < ε` for `y ≥ expSum a b (expSumMinPt a b)`
when `a` and `b` lie on opposite sides of `1`. -/
theorem expSumInv_lt_iff {a b y ε : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b))
    (hy : expSum a b (expSumMinPt a b) ≤ y) :
    expSumInv a b y < ε ↔ expSumMinPt a b < ε ∧ y < expSum a b ε := by
  have hinv_ge := expSumMinPt_le_expSumInv a b y
  have hinv_eq := expSum_expSumInv h hy
  constructor
  · intro hlt
    refine ⟨hinv_ge.trans_lt hlt, ?_⟩
    rw [← hinv_eq]
    exact strictMonoOn_expSum_Ici h hinv_ge (hinv_ge.trans_lt hlt).le hlt
  · rintro ⟨hε, hlt⟩
    by_contra hle
    push Not at hle
    have hmono := (strictMonoOn_expSum_Ici h).monotoneOn hε.le hinv_ge hle
    linarith

/-- `expSumInv a b` is strictly increasing on `[expSum a b (expSumMinPt a b), ∞)` when `a`
and `b` lie on opposite sides of `1`. -/
theorem strictMonoOn_expSumInv {a b : ℝ}
    (h : (1 < a ∧ 0 < b ∧ b < 1) ∨ (0 < a ∧ a < 1 ∧ 1 < b)) :
    StrictMonoOn (expSumInv a b) (Set.Ici (expSum a b (expSumMinPt a b))) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [expSumInv_lt_iff h hy₁]
  refine ⟨expSumMinPt_lt_expSumInv h (lt_of_le_of_lt hy₁ hlt), ?_⟩
  rwa [expSum_expSumInv h hy₂]

/-! ### Symmetric Auxiliary Function and Inverse `symmExpSumInv` -/

/-- Auxiliary symmetric exponential sum `\phi(\varepsilon) = z^\varepsilon + z^{-\varepsilon}`
on `ℝ`. -/
@[expose]
noncomputable def symmExpSum (z ε : ℝ) : ℝ := z ^ ε + z ^ (-ε)

/-- Unfolding identity for `symmExpSum`. -/
theorem symmExpSum_def (z ε : ℝ) : symmExpSum z ε = z ^ ε + z ^ (-ε) := rfl

/-- Evaluation identity for `symmExpSum`. -/
@[simp, grind =]
theorem symmExpSum_apply (z ε : ℝ) : symmExpSum z ε = z ^ ε + z ^ (-ε) := rfl

/-- Evaluation of `symmExpSum` at `0`: `z ^ 0 + z ^ (-0) = 2`. -/
theorem symmExpSum_zero (z : ℝ) : symmExpSum z 0 = 2 := by
  simp only [symmExpSum_apply, neg_zero, Real.rpow_zero]
  norm_num

/-- Rewriting `symmExpSum z ε` as `expSum z z⁻¹ ε`. -/
theorem symmExpSum_eq_expSum (z ε : ℝ) : symmExpSum z ε = expSum z z⁻¹ ε := by
  simp [symmExpSum_apply, expSum_apply, Real.rpow_neg_eq_inv_rpow]

private lemma opp_signs_self_inv {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    (1 < z ∧ 0 < z⁻¹ ∧ z⁻¹ < 1) ∨ (0 < z ∧ z < 1 ∧ 1 < z⁻¹) := by
  rcases lt_trichotomy z 1 with hlt | rfl | hgt
  · exact Or.inr ⟨hz, hlt, one_lt_inv₀ hz |>.mpr hlt⟩
  · exact absurd rfl hz1
  · exact Or.inl ⟨hgt, inv_pos.mpr hz, inv_lt_one_of_one_lt₀ hgt⟩

/-- For `0 < z` with `z ≠ 1`, the unique minimizer of `expSum z z⁻¹` is `0`. -/
@[simp, grind =]
theorem expSumMinPt_self_inv {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    expSumMinPt z z⁻¹ = 0 := by
  symm
  rw [← expSum_foc_unique (opp_signs_self_inv hz hz1) 0]
  simp [Real.rpow_zero, Real.log_inv]

/-- `symmExpSum z` is strictly increasing on `[0, ∞)` whenever `0 < z` and `z ≠ 1`. -/
theorem strictMonoOn_symmExpSum_Ici {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    StrictMonoOn (symmExpSum z) (Set.Ici 0) := by
  have hmono := strictMonoOn_expSum_Ici (opp_signs_self_inv hz hz1)
  rw [expSumMinPt_self_inv hz hz1] at hmono
  intro x hx y hy hxy
  rw [symmExpSum_eq_expSum, symmExpSum_eq_expSum]
  exact hmono hx hy hxy

/-- `symmExpSum z` is strictly increasing on `(0, ∞)` whenever `0 < z` and `z ≠ 1`. -/
theorem strictMonoOn_symmExpSum_Ioi {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    StrictMonoOn (symmExpSum z) (Set.Ioi 0) :=
  (strictMonoOn_symmExpSum_Ici hz hz1).mono Set.Ioi_subset_Ici_self

/-- `symmExpSum z '' Set.Ioi 0` is bounded below by `2` whenever `0 < z` and `z ≠ 1`. -/
theorem bddBelow_symmExpSum_Ioi {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    BddBelow (Set.image (symmExpSum z) (Set.Ioi 0)) := by
  refine ⟨2, ?_⟩
  rintro y ⟨ε, hε, rfl⟩
  have hlt := strictMonoOn_symmExpSum_Ici hz hz1 le_rfl (Set.mem_Ioi.mp hε).le hε
  rw [symmExpSum_zero] at hlt
  exact hlt.le

/-- Infimum of `symmExpSum z` over `(0, ∞)` is `2` whenever `0 < z` and `z ≠ 1`. -/
theorem sInf_symmExpSum_Ioi {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    sInf (Set.image (symmExpSum z) (Set.Ioi 0)) = 2 := by
  have hne : (Set.image (symmExpSum z) (Set.Ioi 0)).Nonempty :=
    ⟨symmExpSum z 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  have hge : 2 ≤ sInf (Set.image (symmExpSum z) (Set.Ioi 0)) := by
    refine le_csInf hne ?_
    rintro y ⟨ε, hε, rfl⟩
    have hlt := strictMonoOn_symmExpSum_Ici hz hz1 le_rfl (Set.mem_Ioi.mp hε).le hε
    rw [symmExpSum_zero] at hlt
    exact hlt.le
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  let m : ℝ := (2 + sInf (Set.image (symmExpSum z) (Set.Ioi 0))) / 2
  have hm_gt : 2 < m := by dsimp only [m]; linarith
  have hm_lt : m < sInf (Set.image (symmExpSum z) (Set.Ioi 0)) := by dsimp only [m]; linarith
  have hcont : Continuous (symmExpSum z) := by
    have hfun : symmExpSum z = expSum z z⁻¹ := funext (symmExpSum_eq_expSum z)
    rw [hfun]
    exact continuous_expSum hz (inv_pos.mpr hz)
  have hnhds : {ε : ℝ | symmExpSum z ε < m} ∈ nhds (0 : ℝ) := by
    refine hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    rwa [symmExpSum_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hhalf_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hval_lt : symmExpSum z (δ / 2) < m := hball hhalf_mem
  have hle_inf : sInf (Set.image (symmExpSum z) (Set.Ioi 0)) ≤ symmExpSum z (δ / 2) :=
    csInf_le (bddBelow_symmExpSum_Ioi hz hz1) ⟨δ / 2, half_pos hδ, rfl⟩
  linarith

/-- Positive-branch inverse `\phi^{-1}(y)` of `symmExpSum z` on `[0, ∞)`: returns the unique
`ε ≥ 0` satisfying `symmExpSum z ε = y` when `1 < z` and `2 ≤ y`, and `0` otherwise. -/
@[expose]
noncomputable def symmExpSumInv (z y : ℝ) : ℝ :=
  @ite _ (1 < z ∧ 2 ≤ y) (Classical.propDecidable _) (expSumInv z z⁻¹ y) 0

/-- Unfolding identity for `symmExpSumInv`. -/
theorem symmExpSumInv_def (z y : ℝ) :
    symmExpSumInv z y =
      @ite _ (1 < z ∧ 2 ≤ y) (Classical.propDecidable _) (expSumInv z z⁻¹ y) 0 := rfl

/-- `symmExpSumInv z y` is always nonnegative. -/
theorem symmExpSumInv_nonneg (z y : ℝ) : 0 ≤ symmExpSumInv z y := by
  rw [symmExpSumInv_def]
  split_ifs with h
  · have hz : 0 < z := zero_lt_one.trans h.1
    simpa [expSumMinPt_self_inv hz h.1.ne'] using expSumMinPt_le_expSumInv z z⁻¹ y
  · exact le_rfl

/-- Right-inverse identity `symmExpSum z (symmExpSumInv z y) = y` for `1 < z` and `2 ≤ y`. -/
theorem symmExpSum_symmExpSumInv {z y : ℝ} (hz : 1 < z) (hy : 2 ≤ y) :
    symmExpSum z (symmExpSumInv z y) = y := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hopp := opp_signs_self_inv hz0 hz.ne'
  rw [symmExpSumInv_def, ite_eq_left ⟨hz, hy⟩, symmExpSum_eq_expSum]
  refine expSum_expSumInv hopp ?_
  rwa [expSumMinPt_self_inv hz0 hz.ne', ← symmExpSum_eq_expSum, symmExpSum_zero]

/-- Left-inverse identity `symmExpSumInv z (symmExpSum z ε) = ε` on `[0, ∞)` for `1 < z`. -/
theorem symmExpSumInv_symmExpSum {z ε : ℝ} (hz : 1 < z) (hε : 0 ≤ ε) :
    symmExpSumInv z (symmExpSum z ε) = ε := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hy : 2 ≤ symmExpSum z ε := by
    have hmono := (strictMonoOn_symmExpSum_Ici hz0 hz.ne').monotoneOn le_rfl hε hε
    rwa [symmExpSum_zero] at hmono
  rw [symmExpSumInv_def, ite_eq_left ⟨hz, hy⟩, symmExpSum_eq_expSum]
  refine expSumInv_expSum (opp_signs_self_inv hz0 hz.ne') ?_
  rwa [expSumMinPt_self_inv hz0 hz.ne']

/-- Strict positivity `0 < symmExpSumInv z y` for `1 < z` and `2 < y`. -/
theorem symmExpSumInv_pos {z y : ℝ} (hz : 1 < z) (hy : 2 < y) :
    0 < symmExpSumInv z y := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hopp := opp_signs_self_inv hz0 hz.ne'
  rw [symmExpSumInv_def, ite_eq_left ⟨hz, hy.le⟩]
  have hlt := expSumMinPt_lt_expSumInv hopp
    (by rwa [expSumMinPt_self_inv hz0 hz.ne', ← symmExpSum_eq_expSum, symmExpSum_zero])
  rwa [expSumMinPt_self_inv hz0 hz.ne'] at hlt

/-- Order equivalence `symmExpSumInv z y < ε ↔ y < symmExpSum z ε` for `1 < z`, `2 ≤ y`, and
`0 ≤ ε`. -/
theorem symmExpSumInv_lt_iff {z y ε : ℝ} (hz : 1 < z) (hy : 2 ≤ y) (hε : 0 ≤ ε) :
    symmExpSumInv z y < ε ↔ y < symmExpSum z ε := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hopp := opp_signs_self_inv hz0 hz.ne'
  have hmin : expSumMinPt z z⁻¹ = 0 := expSumMinPt_self_inv hz0 hz.ne'
  have hy' : expSum z z⁻¹ (expSumMinPt z z⁻¹) ≤ y := by
    rwa [hmin, ← symmExpSum_eq_expSum, symmExpSum_zero]
  rw [symmExpSumInv_def, ite_eq_left ⟨hz, hy⟩, expSumInv_lt_iff hopp hy', hmin,
    ← symmExpSum_eq_expSum]
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simp only [lt_irrefl, symmExpSum_zero, false_and, false_iff, not_lt]
    exact hy
  · exact and_iff_right hpos

end Papers.arxiv_2310_11023
