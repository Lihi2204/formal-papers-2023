module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2305_13251.SufficientCriteria

/-!
# `p`-Relative Metric: Basic Properties, H4D, and Positive-Ray Pullback

Formalization of the first part of Example 5.2 of `arXiv:2305.13251v1` (`DR.tex` lines
1770–1787): definition and basic algebraic and order properties of the `p`-relative metric
candidate `pRelativeDist p`, verification of hypotheses H1, H2, and H4D, and proof of the
triangle inequality on `(0, ∞)` and `(-∞, 0)` via Theorem `t_4` applied to the exponential
pullback `expPullback p`.

## Main declarations

- `pRelativeDist`, `pRelativeDist_def`, `pRelativeDist_apply`, `pRelativeDist_sum_pos`,
  `pRelativeDist_nonneg`, `pRelativeDist_self`: the `p`-relative metric candidate (`DR.tex` lines
  1770–1787, label `e_2`) and basic positivity/diagonal properties.
- `posDefOffDiag_pRelativeDist`, `isSymmetricDist_pRelativeDist`,
  `hasEqualInfLimits_pRelativeDist`: hypotheses H1, H2, and H4D for `pRelativeDist p`.
- `pRelativeDist_neg_neg`, `pRelativeDist_smul`, `pRelativeDist_zero_right`,
  `pRelativeDist_zero_left`, `pRelativeDist_le_one_of_nonneg`,
  `one_le_pRelativeDist_of_neg_pos`, `pRelativeDist_of_neg_pos_le`: reflection, scaling,
  boundary, and mixed-sign estimates.
- `expPullback`, `expPullback_def`, `expPullback_apply`, `contDiffOn_expPullback`,
  `posDefOffDiag_expPullback`, `isSymmetricDist_expPullback`, `crossPartialNonnegOn_expPullback`,
  `hasEqualInfLimits_expPullback`, `isDistance_expPullback`: `C²` pullback
  `(a, b) ↦ d_p(e^a, e^b)` proved to be a distance on `ℝ` via Theorem `t_4`
  (`isDistance_of_hasEqualInfLimits`).
- `crossPartialNonnegOn_pRelativeDist_pos`, `pRelativeDist_triangle_pos`,
  `pRelativeDist_triangle_neg`: H3 on `(0, ∞)² \ Δ` and same-sign triangle inequalities for
  `pRelativeDist p`.

## Source correspondence

- `DR.tex` lines 1770–1787: Example 5.2 (`p`-relative metric).
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

/-! ### Example 5.2: `p`-relative metric definition and basic properties -/

/-- The `p`-relative metric candidate on `ℝ`: `|y - x| / (|x|^p + |y|^p)^(1/p)` off `(0, 0)`
and `0` at `(0, 0)`. -/
noncomputable def pRelativeDist (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q = (0, 0) then 0 else |q.2 - q.1| / (|q.1| ^ p + |q.2| ^ p) ^ (1 / p)

/-- Function-level unfolding lemma for `pRelativeDist`. -/
theorem pRelativeDist_def (p : ℝ) :
    pRelativeDist p = fun q : ℝ × ℝ ↦
      if q = (0, 0) then 0 else |q.2 - q.1| / (|q.1| ^ p + |q.2| ^ p) ^ (1 / p) := by
  rfl

/-- Pointwise evaluation formula for `pRelativeDist`. -/
@[simp]
theorem pRelativeDist_apply (p : ℝ) (q : ℝ × ℝ) :
    pRelativeDist p q =
      if q = (0, 0) then 0 else |q.2 - q.1| / (|q.1| ^ p + |q.2| ^ p) ^ (1 / p) := by
  rfl

/-- Positivity of `|x| ^ p + |y| ^ p` away from `(0, 0)`. -/
theorem pRelativeDist_sum_pos {x y : ℝ} (h : (x, y) ≠ (0, 0)) (p : ℝ) :
    0 < |x| ^ p + |y| ^ p := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy ↦ h (Prod.ext hx hy)
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg x) p)
      (Real.rpow_pos_of_pos (abs_pos.mpr hy) p)
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr hx) p)
      (Real.rpow_nonneg (abs_nonneg y) p)

private theorem pRelativeDist_denom_pos {x y : ℝ} (h : (x, y) ≠ (0, 0)) (p : ℝ) :
    0 < (|x| ^ p + |y| ^ p) ^ (1 / p) :=
  Real.rpow_pos_of_pos (pRelativeDist_sum_pos h p) (1 / p)

/-- `pRelativeDist p` is non-negative everywhere on `ℝ²`. -/
theorem pRelativeDist_nonneg (p x y : ℝ) : 0 ≤ pRelativeDist p (x, y) := by
  rw [pRelativeDist_apply]
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (pRelativeDist_denom_pos h p).le

/-- `pRelativeDist p` vanishes at `(x, x)`. -/
theorem pRelativeDist_self (p x : ℝ) : pRelativeDist p (x, x) = 0 := by
  rw [pRelativeDist_apply]; split_ifs <;> simp

/-- `pRelativeDist p` satisfies H1 (`PosDefOffDiag`). -/
theorem posDefOffDiag_pRelativeDist (p : ℝ) : PosDefOffDiag (pRelativeDist p) := by
  rw [posDefOffDiag_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ pRelativeDist_self p x⟩
  have hne : (x, y) ≠ (0, 0) := fun h ↦
    hxy ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy.symm)) (pRelativeDist_denom_pos hne p)

/-- `pRelativeDist p` satisfies H2 (`IsSymmetricDist`). -/
theorem isSymmetricDist_pRelativeDist (p : ℝ) : IsSymmetricDist (pRelativeDist p) := by
  rw [isSymmetricDist_iff]
  intro x y
  by_cases h : (x, y) = (0, 0)
  · have h' : (y, x) = (0, 0) := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 h).elim,
      ite_eq_left_iff.mpr fun h0 ↦ (h0 h').elim]
  · have h' : (y, x) ≠ (0, 0) := fun h0 ↦
      h (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
    rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (h' h0).elim]
    dsimp only; rw [abs_sub_comm, add_comm]

/-- `pRelativeDist p` is invariant under negation of both coordinates. -/
theorem pRelativeDist_neg_neg (p x y : ℝ) :
    pRelativeDist p (-x, -y) = pRelativeDist p (x, y) := by
  by_cases h : (x, y) = (0, 0)
  · have h' : (-x, -y) = (0, 0) :=
      Prod.ext (neg_eq_zero.mpr (congrArg Prod.fst h)) (neg_eq_zero.mpr (congrArg Prod.snd h))
    rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 h').elim,
      ite_eq_left_iff.mpr fun h0 ↦ (h0 h).elim]
  · have h' : (-x, -y) ≠ (0, 0) := fun h0 ↦ h <| Prod.ext
      (neg_eq_zero.mp (congrArg Prod.fst h0)) (neg_eq_zero.mp (congrArg Prod.snd h0))
    rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h' h0).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
    dsimp only; rw [abs_neg, abs_neg, show -y - -x = -(y - x) by ring, abs_neg]

/-- `pRelativeDist p` is invariant under positive rescaling for `p ≠ 0`. -/
theorem pRelativeDist_smul {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    pRelativeDist p (c * x, c * y) = pRelativeDist p (x, y) := by
  by_cases h : (x, y) = (0, 0)
  · have h' : (c * x, c * y) = (0, 0) :=
      Prod.ext (mul_eq_zero.mpr (Or.inr (congrArg Prod.fst h)))
        (mul_eq_zero.mpr (Or.inr (congrArg Prod.snd h)))
    rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 h').elim,
      ite_eq_left_iff.mpr fun h0 ↦ (h0 h).elim]
  · have h' : (c * x, c * y) ≠ (0, 0) := fun h0 ↦ h <| Prod.ext
      ((mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hc.ne')
      ((mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hc.ne')
    rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h' h0).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
    dsimp only
    have hnum : |c * y - c * x| = c * |y - x| := by
      rw [show c * y - c * x = c * (y - x) by ring, abs_mul, abs_of_pos hc]
    have hsum : |c * x| ^ p + |c * y| ^ p = c ^ p * (|x| ^ p + |y| ^ p) := by
      rw [abs_mul, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg x),
        Real.mul_rpow hc.le (abs_nonneg y), mul_add]
    have hden : (c ^ p * (|x| ^ p + |y| ^ p)) ^ (1 / p) =
        c * (|x| ^ p + |y| ^ p) ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hc.le p) (pRelativeDist_sum_pos h p).le,
        ← Real.rpow_mul hc.le, mul_one_div_cancel hp, Real.rpow_one]
    rw [hnum, hsum, hden, mul_div_mul_left _ _ hc.ne']

/-- `pRelativeDist p (x, 0) = 1` for every `x ≠ 0` and `p ≠ 0`. -/
theorem pRelativeDist_zero_right {p x : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) :
    pRelativeDist p (x, 0) = 1 := by
  have hne : (x, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hx (congrArg Prod.fst h)
  rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
  dsimp only
  rw [abs_zero, Real.zero_rpow hp, add_zero, zero_sub, abs_neg,
    ← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hp, Real.rpow_one,
    div_self (abs_pos.mpr hx).ne']

/-- `pRelativeDist p (0, x) = 1` for every `x ≠ 0` and `p ≠ 0`. -/
theorem pRelativeDist_zero_left {p x : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) :
    pRelativeDist p (0, x) = 1 := by
  rw [(isSymmetricDist_iff _).mp (isSymmetricDist_pRelativeDist p),
    pRelativeDist_zero_right hx hp]

/-- For non-negative `x, y` and `p > 0`, `pRelativeDist p (x, y) ≤ 1`. -/
theorem pRelativeDist_le_one_of_nonneg {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pRelativeDist p (x, y) ≤ 1 := by
  by_cases h : (x, y) = (0, 0)
  · rw [pRelativeDist_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 h).elim]; norm_num
  · rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
    dsimp only; rw [div_le_one (pRelativeDist_denom_pos h p)]
    have hmax : 0 ≤ max x y := le_max_of_le_left hx
    have hnum_le : |y - x| ≤ max x y :=
      abs_le.mpr ⟨by linarith [le_max_left x y, le_max_right x y],
        by linarith [le_max_left x y, le_max_right x y]⟩
    have hpow_le : (max x y) ^ p ≤ |x| ^ p + |y| ^ p := by
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx p)
      · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy p)
    calc |y - x| ≤ max x y := hnum_le
      _ = ((max x y) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hmax, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (|x| ^ p + |y| ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hmax p) hpow_le (one_div_pos.mpr hp).le

/-- For `x < 0 < y` and `1 ≤ p`, `1 ≤ pRelativeDist p (x, y)`. -/
theorem one_le_pRelativeDist_of_neg_pos {p x y : ℝ} (hp : 1 ≤ p) (hx : x < 0) (hy : 0 < y) :
    1 ≤ pRelativeDist p (x, y) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hne : (x, y) ≠ (0, 0) := fun h ↦ hx.ne (congrArg Prod.fst h)
  rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
  dsimp only; rw [one_le_div (pRelativeDist_denom_pos hne p)]
  have hsub : |y - x| = |x| + |y| := by
    rw [abs_of_pos (sub_pos.mpr (hx.trans hy)), abs_of_neg hx, abs_of_pos hy]; ring
  calc (|x| ^ p + |y| ^ p) ^ (1 / p)
      ≤ ((|x| + |y|) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (pRelativeDist_sum_pos hne p).le
          (Real.add_rpow_le_rpow_add (abs_nonneg x) (abs_nonneg y) hp) (one_div_pos.mpr hp0).le
    _ = |x| + |y| := by
        rw [← Real.rpow_mul (add_nonneg (abs_nonneg x) (abs_nonneg y)),
          mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = |y - x| := hsub.symm

/-- For `x < 0 < y` and `1 ≤ p`, `pRelativeDist p (x, y) ≤ 2 ^ (1 - 1 / p) ≤ 2`. -/
theorem pRelativeDist_of_neg_pos_le {p x y : ℝ} (hp : 1 ≤ p) (hx : x < 0) (hy : 0 < y) :
    pRelativeDist p (x, y) ≤ 2 ^ (1 - 1 / p) ∧ (2 : ℝ) ^ (1 - 1 / p) ≤ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hne : (x, y) ≠ (0, 0) := fun h ↦ hx.ne (congrArg Prod.fst h)
  have hsub : |y - x| = |x| + |y| := by
    rw [abs_of_pos (sub_pos.mpr (hx.trans hy)), abs_of_neg hx, abs_of_pos hy]; ring
  have hconv : ((1 / 2 : ℝ) • |x| + (1 / 2 : ℝ) • |y|) ^ p ≤
      (1 / 2 : ℝ) • |x| ^ p + (1 / 2 : ℝ) • |y| ^ p :=
    (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y))
      (by norm_num) (by norm_num) (by norm_num)
  have hpow : (|x| + |y|) ^ p ≤ 2 ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
    have hmul : (|x| + |y|) ^ p = 2 ^ p * (((1 / 2 : ℝ) • |x| + (1 / 2 : ℝ) • |y|) ^ p) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; simp [smul_eq_mul]; ring
    rw [hmul]
    calc 2 ^ p * (((1 / 2 : ℝ) • |x| + (1 / 2 : ℝ) • |y|) ^ p)
        ≤ 2 ^ p * ((1 / 2 : ℝ) • |x| ^ p + (1 / 2 : ℝ) • |y| ^ p) :=
          mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num) p)
      _ = 2 ^ p / 2 * (|x| ^ p + |y| ^ p) := by simp only [smul_eq_mul]; ring
      _ = 2 ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have hrpow : |x| + |y| ≤ 2 ^ (1 - 1 / p) * (|x| ^ p + |y| ^ p) ^ (1 / p) := by
    have h1 : ((|x| + |y|) ^ p) ^ (1 / p) = |x| + |y| := by
      rw [← Real.rpow_mul (add_nonneg (abs_nonneg x) (abs_nonneg y)),
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h2 : (2 ^ (p - 1) * (|x| ^ p + |y| ^ p)) ^ (1 / p) =
        2 ^ (1 - 1 / p) * (|x| ^ p + |y| ^ p) ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (pRelativeDist_sum_pos hne p).le,
        ← Real.rpow_mul (by norm_num)]
      congr 2; field_simp
    calc |x| + |y| = ((|x| + |y|) ^ p) ^ (1 / p) := h1.symm
      _ ≤ (2 ^ (p - 1) * (|x| ^ p + |y| ^ p)) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hpow (one_div_pos.mpr hp0).le
      _ = 2 ^ (1 - 1 / p) * (|x| ^ p + |y| ^ p) ^ (1 / p) := h2
  refine ⟨?_, ?_⟩
  · rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
    dsimp only; rw [hsub, div_le_iff₀ (pRelativeDist_denom_pos hne p)]; exact hrpow
  · calc (2 : ℝ) ^ (1 - 1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [one_div_pos.mpr hp0])
      _ = 2 := Real.rpow_one 2

/-! ### Asymptotic limit H4D (`DR.tex:1781`) -/

private theorem tendsto_pRelativeDist_atTop_snd {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ pRelativeDist p (c, lam)) atTop (𝓝 1) := by
  have hev : (fun lam : ℝ ↦ pRelativeDist p (c, lam)) =ᶠ[atTop]
      fun lam : ℝ ↦ |1 - c / lam| / ((|c| / lam) ^ p + 1) ^ (1 / p) := by
    filter_upwards [eventually_ge_atTop (max 1 (|c| + 1))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hlam)
    have hne : (c, lam) ≠ (0, 0) := fun h ↦ hlam_pos.ne' (congrArg Prod.snd h)
    rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]; dsimp only
    have hnum : |lam - c| = lam * |1 - c / lam| := by
      rw [show lam - c = lam * (1 - c / lam) by field_simp, abs_mul, abs_of_pos hlam_pos]
    have hsum : |c| ^ p + |lam| ^ p = lam ^ p * ((|c| / lam) ^ p + 1) := by
      rw [abs_of_pos hlam_pos, Real.div_rpow (abs_nonneg c) hlam_pos.le p]
      have hlp : lam ^ p ≠ 0 := (Real.rpow_pos_of_pos hlam_pos p).ne'
      field_simp
    have hden : (|c| ^ p + |lam| ^ p) ^ (1 / p) = lam * ((|c| / lam) ^ p + 1) ^ (1 / p) := by
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg hlam_pos.le p)
        (add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg c) hlam_pos.le) p) zero_le_one),
        ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hnum, hden, mul_div_mul_left _ _ hlam_pos.ne']
  rw [tendsto_congr' hev]
  have hc0 : Tendsto (fun lam : ℝ ↦ c / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hc_abs0 : Tendsto (fun lam : ℝ ↦ |c| / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum_t : Tendsto (fun lam : ℝ ↦ |1 - c / lam|) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      continuous_abs.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1 : ℝ))).sub hc0)
  have hrpow0 : Tendsto (fun lam : ℝ ↦ (|c| / lam) ^ p) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hcont.tendsto.comp hc_abs0
  have hden_t : Tendsto (fun lam : ℝ ↦ ((|c| / lam) ^ p + 1) ^ (1 / p)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 1 :=
      Real.continuousAt_rpow_const 1 (1 / p) (Or.inl one_ne_zero)
    have hadd : Tendsto (fun lam : ℝ ↦ (|c| / lam) ^ p + 1) atTop (𝓝 1) := by
      simpa using hrpow0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [Function.comp_def] using hcont.tendsto.comp hadd
  simpa [Pi.div_def] using hnum_t.div hden_t one_ne_zero

private theorem tendsto_pRelativeDist_atBot_snd {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ pRelativeDist p (c, lam)) atBot (𝓝 1) := by
  have heq : (fun lam : ℝ ↦ pRelativeDist p (c, lam)) =
      fun lam : ℝ ↦ pRelativeDist p (-c, -lam) := by
    ext lam; simpa using (pRelativeDist_neg_neg p c lam).symm
  rw [heq]
  exact (tendsto_pRelativeDist_atTop_snd hp (-c)).comp tendsto_neg_atBot_atTop

/-- `pRelativeDist p` satisfies H4D (`HasEqualInfLimits`) for every `p > 0` (`DR.tex:1781`). -/
theorem hasEqualInfLimits_pRelativeDist {p : ℝ} (hp : 0 < p) :
    HasEqualInfLimits (pRelativeDist p) := by
  rw [hasEqualInfLimits_iff]
  intro c
  exact ⟨1, tendsto_pRelativeDist_atBot_snd hp c, tendsto_pRelativeDist_atTop_snd hp c⟩

/-! ### Positive-ray exponential pullback and Theorem `t_4` -/

/-- Exponential pullback `expPullback p (a, b) = pRelativeDist p (e^a, e^b)`. -/
noncomputable def expPullback (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  pRelativeDist p (Real.exp q.1, Real.exp q.2)

/-- Function-level unfolding lemma for `expPullback`. -/
theorem expPullback_def (p : ℝ) :
    expPullback p = fun q : ℝ × ℝ ↦ pRelativeDist p (Real.exp q.1, Real.exp q.2) := by
  rfl

/-- Pointwise evaluation formula for `expPullback`. -/
@[simp]
theorem expPullback_apply (p : ℝ) (q : ℝ × ℝ) :
    expPullback p q = pRelativeDist p (Real.exp q.1, Real.exp q.2) := by
  rfl

private noncomputable def signedExpPullback (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  (Real.exp q.2 - Real.exp q.1) * (Real.exp (p * q.1) + Real.exp (p * q.2)) ^ (-(1 / p))

private theorem exp_p_sum_pos (p a b : ℝ) : 0 < Real.exp (p * a) + Real.exp (p * b) :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem rpow_neg_split {s q : ℝ} (hs : 0 < s) : s ^ (-q) = s * s ^ (-(1 + q)) := by
  conv_lhs => rw [show -q = 1 + -(1 + q) by ring]
  rw [Real.rpow_add hs, Real.rpow_one]

private theorem contDiff_signedExpPullback (p : ℝ) : ContDiff ℝ 2 (signedExpPullback p) := by
  rw [contDiff_iff_contDiffAt]; intro q
  have h1 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ Real.exp r.2 - Real.exp r.1) q :=
    contDiffAt_snd.exp.sub contDiffAt_fst.exp
  have h2 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ Real.exp (p * r.1) + Real.exp (p * r.2)) q :=
    (contDiffAt_const.mul contDiffAt_fst).exp.add (contDiffAt_const.mul contDiffAt_snd).exp
  exact h1.mul (h2.rpow contDiffAt_const (exp_p_sum_pos p q.1 q.2).ne')

private theorem expPullback_eq_signed_of_lt {p a b : ℝ} (hab : a < b) :
    expPullback p (a, b) = signedExpPullback p (a, b) := by
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have hne : (Real.exp a, Real.exp b) ≠ (0, 0) := fun h ↦ ha.ne' (congrArg Prod.fst h)
  rw [expPullback_apply, pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
  dsimp only
  rw [signedExpPullback, abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hab)), abs_of_pos ha,
    abs_of_pos hb, ← Real.exp_mul, ← Real.exp_mul, mul_comm a p, mul_comm b p,
    Real.rpow_neg (exp_p_sum_pos p a b).le, div_eq_mul_inv]

private theorem expPullback_eventuallyEq_upper {p : ℝ} {q : ℝ × ℝ} (hq : q.1 < q.2) :
    expPullback p =ᶠ[𝓝 q] signedExpPullback p := by
  filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hq] with r hr
  exact expPullback_eq_signed_of_lt hr

private theorem expPullback_eventuallyEq_lower {p : ℝ} {q : ℝ × ℝ} (hq : q.2 < q.1) :
    expPullback p =ᶠ[𝓝 q] fun r : ℝ × ℝ ↦ signedExpPullback p r.swap := by
  filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hq] with r hr
  rw [expPullback_apply, (isSymmetricDist_iff _).mp (isSymmetricDist_pRelativeDist p)]
  change expPullback p (r.2, r.1) = signedExpPullback p (r.2, r.1)
  exact expPullback_eq_signed_of_lt hr

/-- `expPullback p` is `C²` off the diagonal `Δ`. -/
theorem contDiffOn_expPullback (p : ℝ) : ContDiffOn ℝ 2 (expPullback p) diagSetᶜ := by
  intro q hq
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hq) with hlt | hgt
  · exact ((contDiff_signedExpPullback p).contDiffAt.congr_of_eventuallyEq
      (expPullback_eventuallyEq_upper hlt)).contDiffWithinAt
  · have hswap : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ signedExpPullback p r.swap) q :=
      (contDiff_signedExpPullback p).contDiffAt.comp q
        (contDiffAt_snd.prodMk contDiffAt_fst)
    exact (hswap.congr_of_eventuallyEq (expPullback_eventuallyEq_lower hgt)).contDiffWithinAt

/-- `expPullback p` satisfies H1 (`PosDefOffDiag`). -/
theorem posDefOffDiag_expPullback (p : ℝ) : PosDefOffDiag (expPullback p) := by
  rw [posDefOffDiag_iff]
  have hpos := (posDefOffDiag_iff _).mp (posDefOffDiag_pRelativeDist p)
  refine ⟨fun a b hab ↦ ?_, fun a ↦ hpos.2 (Real.exp a)⟩
  rw [expPullback_apply]
  exact hpos.1 (Real.exp a) (Real.exp b) (fun h ↦ hab (Real.exp_injective h))

/-- `expPullback p` satisfies H2 (`IsSymmetricDist`). -/
theorem isSymmetricDist_expPullback (p : ℝ) : IsSymmetricDist (expPullback p) := by
  rw [isSymmetricDist_iff]
  intro a b; rw [expPullback_apply, expPullback_apply]
  exact (isSymmetricDist_iff _).mp (isSymmetricDist_pRelativeDist p) (Real.exp a) (Real.exp b)

private theorem partial1_signedExpPullback {p : ℝ} (hp : p ≠ 0) (a b : ℝ) :
    partial1 (signedExpPullback p) (a, b) =
      -(Real.exp a * Real.exp (p * b) + Real.exp b * Real.exp (p * a)) *
        (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 + 1 / p)) := by
  rw [partial1_def]; dsimp only
  have hS_pos := exp_p_sum_pos p a b
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp b - Real.exp s) (-Real.exp a) a := by
    simpa using (Real.hasDerivAt_exp a).const_sub (Real.exp b)
  have hd_sum : HasDerivAt (fun s : ℝ ↦ Real.exp (p * s) + Real.exp (p * b))
      (p * Real.exp (p * a)) a := by
    have hmul : HasDerivAt (fun s : ℝ ↦ p * s) p a := by
      simpa using (hasDerivAt_id a).const_mul p
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (p * s)) (p * Real.exp (p * a)) a := by
      simpa [mul_comm] using hmul.exp
    exact hexp.add_const _
  have hd2 : HasDerivAt (fun s : ℝ ↦ (Real.exp (p * s) + Real.exp (p * b)) ^ (-(1 / p)))
      ((p * Real.exp (p * a)) * (-(1 / p)) *
        (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 / p) - 1)) a :=
    hd_sum.rpow_const (Or.inl hS_pos.ne')
  have hprod : HasDerivAt (fun s : ℝ ↦ signedExpPullback p (s, b))
      ((-Real.exp a) * (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 / p)) +
        (Real.exp b - Real.exp a) *
          ((p * Real.exp (p * a)) * (-(1 / p)) *
            (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 / p) - 1))) a := hd1.mul hd2
  rw [hprod.deriv, show -(1 / p) - 1 =
    -(1 + 1 / p) by ring, rpow_neg_split hS_pos]; field_simp; ring

private theorem crossPartial12_signedExpPullback {p : ℝ} (hp : p ≠ 0) (a b : ℝ) :
    crossPartial12 (signedExpPullback p) (a, b) =
      (Real.exp (a + 2 * p * b) - Real.exp (b + 2 * p * a) +
        p * (Real.exp b - Real.exp a) * Real.exp (p * a + p * b)) *
        (Real.exp (p * a) + Real.exp (p * b)) ^ (-(2 + 1 / p)) := by
  have hS_pos := exp_p_sum_pos p a b
  have heq : (fun t : ℝ ↦ partial1 (signedExpPullback p) (a, t)) = fun t : ℝ ↦
      -(Real.exp a * Real.exp (p * t) + Real.exp t * Real.exp (p * a)) *
        (Real.exp (p * a) + Real.exp (p * t)) ^ (-(1 + 1 / p)) := by
    ext t; exact partial1_signedExpPullback hp a t
  rw [crossPartial12_def, partial2_def]; dsimp only; rw [heq]
  have hpt : HasDerivAt (fun t : ℝ ↦ p * t) p b := by
    simpa using (hasDerivAt_id b).const_mul p
  have hexp_pt : HasDerivAt (fun t : ℝ ↦ Real.exp (p * t)) (p * Real.exp (p * b)) b := by
    simpa [mul_comm] using hpt.exp
  have hd_num : HasDerivAt
      (fun t : ℝ ↦ -(Real.exp a * Real.exp (p * t) + Real.exp t * Real.exp (p * a)))
      (-(Real.exp a * (p * Real.exp (p * b)) + Real.exp b * Real.exp (p * a))) b :=
    ((hexp_pt.const_mul _).add ((Real.hasDerivAt_exp b).mul_const _)).neg
  have hd_den : HasDerivAt (fun t : ℝ ↦ (Real.exp (p * a) + Real.exp (p * t)) ^ (-(1 + 1 / p)))
      ((p * Real.exp (p * b)) * (-(1 + 1 / p)) *
        (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 + 1 / p) - 1)) b :=
    (hexp_pt.const_add _).rpow_const (Or.inl hS_pos.ne')
  have hprod : HasDerivAt
      (fun t : ℝ ↦ -(Real.exp a * Real.exp (p * t) + Real.exp t * Real.exp (p * a)) *
        (Real.exp (p * a) + Real.exp (p * t)) ^ (-(1 + 1 / p)))
      (-(Real.exp a * (p * Real.exp (p * b)) + Real.exp b * Real.exp (p * a)) *
          (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 + 1 / p)) +
        -(Real.exp a * Real.exp (p * b) + Real.exp b * Real.exp (p * a)) *
          ((p * Real.exp (p * b)) * (-(1 + 1 / p)) *
            (Real.exp (p * a) + Real.exp (p * b)) ^ (-(1 + 1 / p) - 1))) b :=
    hd_num.mul hd_den
  have hA : Real.exp (a + 2 * p * b) = Real.exp a * Real.exp (p * b) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hB : Real.exp (b + 2 * p * a) = Real.exp b * Real.exp (p * a) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hAB : Real.exp (p * a + p * b) = Real.exp (p * a) * Real.exp (p * b) := Real.exp_add _ _
  rw [hprod.deriv, show -(1 + 1 / p) - 1 = -(2 + 1 / p) by ring,
    rpow_neg_split hS_pos, show 1 + (1 + 1 / p) = 2 + 1 / p by ring, hA, hB, hAB]; field_simp; ring

private theorem crossPartial12_signedExpPullback_nonneg {p a b : ℝ} (hp : 1 ≤ p) (hab : a < b) :
    0 ≤ crossPartial12 (signedExpPullback p) (a, b) := by
  rw [crossPartial12_signedExpPullback (zero_lt_one.trans_le hp).ne' a b]
  have hexp_le1 : Real.exp (b + 2 * p * a) ≤ Real.exp (a + 2 * p * b) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_nonneg (by linarith : 0 ≤ 2 * p - 1) (sub_pos.mpr hab).le]
  have hexp_le2 : 0 ≤ p * (Real.exp b - Real.exp a) * Real.exp (p * a + p * b) :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (Real.exp_le_exp.mpr hab.le)))
      (Real.exp_pos _).le
  exact mul_nonneg (add_nonneg (sub_nonneg.mpr hexp_le1) hexp_le2)
    (Real.rpow_nonneg (exp_p_sum_pos p a b).le _)

/-- `expPullback p` satisfies H3 (`CrossPartialNonnegOn`) off `Δ` for all `1 ≤ p`. -/
theorem crossPartialNonnegOn_expPullback {p : ℝ} (hp : 1 ≤ p) :
    CrossPartialNonnegOn (expPullback p) diagSetᶜ := by
  rw [crossPartialNonnegOn_iff]
  intro ⟨a, b⟩ hab
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hab) with hlt | hgt
  · have hev : (fun t : ℝ ↦ partial1 (expPullback p) (a, t)) =ᶠ[𝓝 b]
        fun t : ℝ ↦ partial1 (signedExpPullback p) (a, t) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hlt] with t ht
      have hslice : (fun s : ℝ ↦ expPullback p (s, t)) =ᶠ[𝓝 a]
          fun s : ℝ ↦ signedExpPullback p (s, t) :=
        (expPullback_eventuallyEq_upper (p := p) ht).comp_tendsto
          (continuousAt_id.prodMk continuousAt_const)
      rw [partial1_def, partial1_def]; exact hslice.deriv_eq
    rw [crossPartial12_def, partial2_def]; dsimp only; rw [hev.deriv_eq]
    have hres := crossPartial12_signedExpPullback_nonneg hp hlt
    rw [crossPartial12_def, partial2_def] at hres; exact hres
  · have hev : (fun t : ℝ ↦ partial1 (expPullback p) (a, t)) =ᶠ[𝓝 b]
        fun t : ℝ ↦ partial2 (signedExpPullback p) (t, a) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hgt] with t ht
      have hslice : (fun s : ℝ ↦ expPullback p (s, t)) =ᶠ[𝓝 a]
          fun s : ℝ ↦ signedExpPullback p (t, s) :=
        (expPullback_eventuallyEq_lower (p := p) ht).comp_tendsto
          (continuousAt_id.prodMk continuousAt_const)
      rw [partial1_def, partial2_def]; exact hslice.deriv_eq
    rw [crossPartial12_def, partial2_def]; dsimp only; rw [hev.deriv_eq]
    have hcp : deriv (fun t : ℝ ↦ partial2 (signedExpPullback p) (t, a)) b =
        crossPartial21 (signedExpPullback p) (b, a) := by rw [crossPartial21_def, partial1_def]
    rw [hcp, ← crossPartial12_eq_crossPartial21 ((contDiff_signedExpPullback p).contDiffAt)]
    exact crossPartial12_signedExpPullback_nonneg hp hgt

/-- As a corollary of `crossPartialNonnegOn_expPullback`, `pRelativeDist p` satisfies
`CrossPartialNonnegOn` on `(0, ∞)² \ Δ` for all `1 ≤ p`. -/
theorem crossPartialNonnegOn_pRelativeDist_pos {p : ℝ} (hp : 1 ≤ p) :
    CrossPartialNonnegOn (pRelativeDist p) ({q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} \ diagSet) := by
  rw [crossPartialNonnegOn_iff]
  intro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
  have hlog_ne : (Real.log x, Real.log y) ∈ diagSetᶜ :=
    mem_compl_diagSet.mpr fun h ↦ hne (mem_diagSet.mpr ((Real.log_injOn_pos hx hy) h))
  have hC1 : ContDiffAt ℝ 1 (partial1 (expPullback p)) (Real.log x, Real.log y) :=
    contDiffAt_one_partial1 ((contDiffOn_expPullback p).contDiffAt
      (isOpen_compl_diagSet.mem_nhds hlog_ne))
  have hxy_ne : y ≠ x := fun h ↦ hne (mem_diagSet.mpr h.symm)
  have hev_p1 : (fun t : ℝ ↦ partial1 (pRelativeDist p) (x, t)) =ᶠ[𝓝 y]
      fun t : ℝ ↦ (1 / x) * partial1 (expPullback p) (Real.log x, Real.log t) := by
    filter_upwards [(isOpen_Ioi.inter isClosed_singleton.isOpen_compl).mem_nhds
      ⟨hy, hxy_ne⟩] with t ⟨ht, htx⟩
    have hslice : (fun s : ℝ ↦ pRelativeDist p (s, t)) =ᶠ[𝓝 x]
        fun s : ℝ ↦ expPullback p (Real.log s, Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
      rw [expPullback_apply, Real.exp_log hs, Real.exp_log ht]
    have hlog_t : (Real.log x, Real.log t) ∈ diagSetᶜ :=
      mem_compl_diagSet.mpr fun h ↦ htx ((Real.log_injOn_pos hx ht) h).symm
    have hdiff_exp : DifferentiableAt ℝ (expPullback p) (Real.log x, Real.log t) :=
      ((contDiffOn_expPullback p).contDiffAt
        (isOpen_compl_diagSet.mem_nhds hlog_t)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ ↦ (Real.log s, Real.log t)) (x⁻¹, (0 : ℝ)) x :=
      (Real.hasDerivAt_log hx.ne').prodMk (hasDerivAt_const x (Real.log t))
    have hcomp : HasDerivAt (fun s : ℝ ↦ expPullback p (Real.log s, Real.log t))
        (fderiv ℝ (expPullback p) (Real.log x, Real.log t) (x⁻¹, (0 : ℝ))) x := by
      simpa [Function.comp_def] using hdiff_exp.hasFDerivAt.comp_hasDerivAt x hline
    have hsmul : (x⁻¹, (0 : ℝ)) = x⁻¹ • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [partial1_def]; dsimp only
    rw [hslice.deriv_eq, hcomp.deriv, hsmul, map_smul, smul_eq_mul,
      ← partial1_eq_fderiv hdiff_exp, one_div]
  rw [crossPartial12_def, partial2_def]; dsimp only; rw [hev_p1.deriv_eq]
  have hdiff_p1 : DifferentiableAt ℝ (partial1 (expPullback p)) (Real.log x, Real.log y) :=
    hC1.differentiableAt (by norm_num)
  have hline2 : HasDerivAt (fun t : ℝ ↦ (Real.log x, Real.log t)) ((0 : ℝ), y⁻¹) y :=
    (hasDerivAt_const y (Real.log x)).prodMk (Real.hasDerivAt_log hy.ne')
  have hcomp2 : HasDerivAt
      (fun t : ℝ ↦ (1 / x) * partial1 (expPullback p) (Real.log x, Real.log t))
      ((1 / x) * fderiv ℝ (partial1 (expPullback p)) (Real.log x, Real.log y)
        ((0 : ℝ), y⁻¹)) y := by
    simpa [Function.comp_def] using
      (hdiff_p1.hasFDerivAt.comp_hasDerivAt y hline2).const_mul (1 / x)
  have hsmul2 : ((0 : ℝ), y⁻¹) = y⁻¹ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hcomp2.deriv, hsmul2, map_smul, smul_eq_mul, ← partial2_eq_fderiv hdiff_p1,
    ← crossPartial12_def]
  have hcross := (crossPartialNonnegOn_iff _ _).mp (crossPartialNonnegOn_expPullback hp)
    (Real.log x, Real.log y) hlog_ne
  exact mul_nonneg (one_div_nonneg.mpr hx.le) (mul_nonneg (inv_nonneg.mpr hy.le) hcross)

private theorem tendsto_expPullback_atBot {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ expPullback p (c, lam)) atBot (𝓝 1) := by
  have heq : (fun lam : ℝ ↦ expPullback p (c, lam)) =
      fun lam : ℝ ↦ |Real.exp lam - Real.exp c| /
        (Real.exp c ^ p + Real.exp lam ^ p) ^ (1 / p) := by
    ext lam
    have hne : (Real.exp c, Real.exp lam) ≠ (0, 0) :=
      fun h ↦ (Real.exp_pos c).ne' (congrArg Prod.fst h)
    rw [expPullback_apply, pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
    dsimp only; rw [abs_of_pos (Real.exp_pos c), abs_of_pos (Real.exp_pos lam)]
  rw [heq]
  have hnum : Tendsto (fun lam : ℝ ↦ |Real.exp lam - Real.exp c|) atBot (𝓝 (Real.exp c)) := by
    simpa [Function.comp_def, abs_of_pos (Real.exp_pos c)] using
      continuous_abs.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.sub (tendsto_const_nhds (x := Real.exp c)))
  have hrpow : Tendsto (fun lam : ℝ ↦ Real.exp lam ^ p) atBot (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
      hcont.tendsto.comp Real.tendsto_exp_atBot
  have hden : Tendsto (fun lam : ℝ ↦ (Real.exp c ^ p + Real.exp lam ^ p) ^ (1 / p))
      atBot (𝓝 (Real.exp c)) := by
    have hS0 : Real.exp c ^ p ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos c) p).ne'
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) (Real.exp c ^ p) :=
      Real.continuousAt_rpow_const (Real.exp c ^ p) (1 / p) (Or.inl hS0)
    have hadd : Tendsto (fun lam : ℝ ↦ Real.exp c ^ p + Real.exp lam ^ p) atBot
        (𝓝 (Real.exp c ^ p)) := by
      simpa using (tendsto_const_nhds (x := Real.exp c ^ p)).add hrpow
    have hpow : (Real.exp c ^ p) ^ (1 / p) = Real.exp c := by
      rw [← Real.rpow_mul (Real.exp_pos c).le, mul_one_div_cancel hp.ne', Real.rpow_one]
    have htend : Tendsto (fun lam : ℝ ↦ (Real.exp c ^ p + Real.exp lam ^ p) ^ (1 / p)) atBot
        (𝓝 ((Real.exp c ^ p) ^ (1 / p))) := by
      simpa [Function.comp_def] using hcont.tendsto.comp hadd
    rwa [hpow] at htend
  simpa [Pi.div_def, div_self (Real.exp_pos c).ne'] using hnum.div hden (Real.exp_pos c).ne'

/-- `expPullback p` satisfies H4D (`HasEqualInfLimits`) for every `p > 0`. -/
theorem hasEqualInfLimits_expPullback {p : ℝ} (hp : 0 < p) :
    HasEqualInfLimits (expPullback p) := by
  rw [hasEqualInfLimits_iff]
  intro c
  exact ⟨1, tendsto_expPullback_atBot hp c,
    (tendsto_pRelativeDist_atTop_snd hp (Real.exp c)).comp Real.tendsto_exp_atTop⟩

/-- `expPullback p` is a distance on `ℝ` for every `1 ≤ p` by Theorem `t_4`. -/
theorem isDistance_expPullback {p : ℝ} (hp : 1 ≤ p) : IsDistance (expPullback p) :=
  isDistance_of_hasEqualInfLimits (contDiffOn_expPullback p) (posDefOffDiag_expPullback p)
    (isSymmetricDist_expPullback p) (crossPartialNonnegOn_expPullback hp)
    (hasEqualInfLimits_expPullback (zero_lt_one.trans_le hp))

/-- Triangle inequality for `pRelativeDist p` on `(0, ∞)`. -/
theorem pRelativeDist_triangle_pos {p x y z : ℝ} (hp : 1 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    pRelativeDist p (x, z) ≤ pRelativeDist p (x, y) + pRelativeDist p (y, z) := by
  have h := (isDistance_expPullback hp).triangle (Real.log x) (Real.log y) (Real.log z)
  simpa only [expPullback_apply, Real.exp_log hx, Real.exp_log hy, Real.exp_log hz] using h

/-- Triangle inequality for `pRelativeDist p` on `(-∞, 0)`. -/
theorem pRelativeDist_triangle_neg {p x y z : ℝ} (hp : 1 ≤ p)
    (hx : x < 0) (hy : y < 0) (hz : z < 0) :
    pRelativeDist p (x, z) ≤ pRelativeDist p (x, y) + pRelativeDist p (y, z) := by
  rw [← pRelativeDist_neg_neg p x z, ← pRelativeDist_neg_neg p x y, ← pRelativeDist_neg_neg p y z]
  exact pRelativeDist_triangle_pos hp (neg_pos.mpr hx) (neg_pos.mpr hy) (neg_pos.mpr hz)

end Papers.arxiv_2305_13251

end
