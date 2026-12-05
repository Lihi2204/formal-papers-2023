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
public import Papers.arxiv_2305_13251.ExamplesPRelativePullback

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2305_13251.CrossPartialTriangle

/-!
# `p`-Relative Metric Triangle Inequality and Relative Metric

Formalization of the fourth-quadrant cross-partial refutation of H3', mixed-sign estimates, and
full metric proof for `pRelativeDist p` (`1 ≤ p`, Example 5.2) and of the relative metric
`relativeDist` as its `p → ∞` limit (Example 5.3) from `arXiv:2305.13251v1` (`DR.tex` lines
1770–1805), using standard Lean axioms.

## Main declarations

- `crossPartial12_pRelativeDist_of_pos_neg`, `crossPartial12_pRelativeDist_one_neg_one`,
  `crossPartial12_pRelativeDist_one_neg_one_lt_zero`, `not_crossPartialNonnegOn_pRelativeDist`:
  exact fourth-quadrant cross-partial formula for `pRelativeDist p` and refutation of H3'
  (`CrossPartialNonnegOn`) for every `p > 1` (`DR.tex` line 1781 erratum).
- `isDistance_pRelativeDist`: full proof that `IsDistance (pRelativeDist p)` for all `1 ≤ p`.
- `relativeDist`, `relativeDist_def`, `relativeDist_apply`, `relativeDist_self`: the relative
  metric `|y - x| / max |x| |y|` off `(0, 0)` (`DR.tex` lines 1788–1805).
- `posDefOffDiag_relativeDist`, `isSymmetricDist_relativeDist`: hypotheses H1 and H2 for
  `relativeDist`.
- `tendsto_pRelativeDist_atTop`: pointwise convergence `pRelativeDist p q → relativeDist q` as
  `p → ∞`.
- `isDistance_relativeDist`: proof that `IsDistance relativeDist` by passage to the limit.

## Source correspondence

- `DR.tex` lines 1770–1787: Example 5.2 (`p`-relative metric).
- `DR.tex` lines 1788–1805: Example 5.3 (relative metric).
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

/-! ### Fourth-quadrant cross-partial formula and H3' refutation (`DR.tex:1781`) -/

private noncomputable def fourthQuadFormula (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  (q.1 - q.2) * (q.1 ^ p + (-q.2) ^ p) ^ (-(1 / p))

private theorem partial1_fourthQuadFormula {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : y < 0) :
    partial1 (fourthQuadFormula p) (x, y) =
      ((-y) ^ p + y * x ^ (p - 1)) * (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)) := by
  rw [partial1_def]; dsimp only
  have hy_pos : 0 < -y := neg_pos.mpr hy
  have hS_pos : 0 < x ^ p + (-y) ^ p :=
    add_pos (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos hy_pos p)
  have hd1 : HasDerivAt (fun s : ℝ ↦ s - y) 1 x := (hasDerivAt_id x).sub_const y
  have hd_sum : HasDerivAt (fun s : ℝ ↦ s ^ p + (-y) ^ p) (p * x ^ (p - 1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).add_const _
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ p + (-y) ^ p) ^ (-(1 / p)))
      ((p * x ^ (p - 1)) * (-(1 / p)) * (x ^ p + (-y) ^ p) ^ (-(1 / p) - 1)) x :=
    hd_sum.rpow_const (Or.inl hS_pos.ne')
  have hprod : HasDerivAt (fun s : ℝ ↦ fourthQuadFormula p (s, y))
      (1 * (x ^ p + (-y) ^ p) ^ (-(1 / p)) +
        (x - y) * (p * x ^ (p - 1) * -(1 / p) * (x ^ p + (-y) ^ p) ^ (-(1 / p) - 1))) x :=
    hd1.mul hd2
  rw [hprod.deriv]
  have hpow1 : (x ^ p + (-y) ^ p) ^ (-(1 / p)) =
      (x ^ p + (-y) ^ p) * (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)) := by
    conv_lhs => rw [show -(1 / p) = 1 + -(1 + 1 / p) by ring]
    rw [Real.rpow_add hS_pos, Real.rpow_one]
  have hpow2 : x * x ^ (p - 1) = x ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [show -(1 / p) - 1 = -(1 + 1 / p) by ring, hpow1]
  have hp0 : p ≠ 0 := hp.ne'
  calc 1 * ((x ^ p + (-y) ^ p) * (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p))) +
        (x - y) * (p * x ^ (p - 1) * -(1 / p) * (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)))
      = ((x ^ p + (-y) ^ p) - (x * x ^ (p - 1) - y * x ^ (p - 1))) *
          (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)) := by field_simp; ring
    _ = ((-y) ^ p + y * x ^ (p - 1)) * (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)) := by
        rw [hpow2]; ring

/-- Exact cross-partial derivative of `pRelativeDist p` in the open fourth quadrant
`{q | 0 < q.1 ∧ q.2 < 0}` (`DR.tex` line 1781 erratum: the second numerator term contains
`|x| + |y| = x + (-y)`, not `|x| - |y|`). -/
theorem crossPartial12_pRelativeDist_of_pos_neg {p x y : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hy : y < 0) :
    crossPartial12 (pRelativeDist p) (x, y) =
      (x ^ (2 * p - 1) + (-y) ^ (2 * p - 1) -
        p * (x + (-y)) * (x * (-y)) ^ (p - 1)) /
        (x ^ p + (-y) ^ p) ^ (2 + 1 / p) := by
  have hy_pos : 0 < -y := neg_pos.mpr hy
  have hS_pos : 0 < x ^ p + (-y) ^ p :=
    add_pos (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos hy_pos p)
  have hp0 : p ≠ 0 := hp.ne'
  have hev_p1 : (fun t : ℝ ↦ partial1 (pRelativeDist p) (x, t)) =ᶠ[𝓝 y]
      fun t : ℝ ↦ ((-t) ^ p + t * x ^ (p - 1)) * (x ^ p + (-t) ^ p) ^ (-(1 + 1 / p)) := by
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hy] with t ht
    have ht' : t < 0 := ht
    have hslice : (fun s : ℝ ↦ pRelativeDist p (s, t)) =ᶠ[𝓝 x]
        fun s : ℝ ↦ fourthQuadFormula p (s, t) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx] with s hs
      have hs' : 0 < s := hs
      have hne : (s, t) ≠ (0, 0) := fun h ↦ hs'.ne' (congrArg Prod.fst h)
      rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]; dsimp only
      have hsub : |t - s| = s - t := by rw [abs_of_neg (sub_neg.mpr (ht'.trans hs'))]; ring
      rw [fourthQuadFormula, hsub, abs_of_pos hs', abs_of_neg ht',
        Real.rpow_neg (add_pos (Real.rpow_pos_of_pos hs' p)
          (Real.rpow_pos_of_pos (neg_pos.mpr ht') p)).le, div_eq_mul_inv]
    rw [partial1_def]; dsimp only; rw [hslice.deriv_eq]
    have hp1 := partial1_fourthQuadFormula hp hx ht'
    rw [partial1_def] at hp1
    exact hp1
  rw [crossPartial12_def, partial2_def]; dsimp only; rw [hev_p1.deriv_eq]
  have hd_neg_t : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
  have hd_pow_t : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (-1 * p * (-y) ^ (p - 1)) y :=
    hd_neg_t.rpow_const (Or.inl hy_pos.ne')
  have hd_mul : HasDerivAt (fun t : ℝ ↦ t * x ^ (p - 1)) (x ^ (p - 1)) y := by
    simpa using (hasDerivAt_id y).mul_const (x ^ (p - 1))
  have hd_num : HasDerivAt (fun t : ℝ ↦ (-t) ^ p + t * x ^ (p - 1))
      (-1 * p * (-y) ^ (p - 1) + x ^ (p - 1)) y := hd_pow_t.add hd_mul
  have hd_den : HasDerivAt (fun t : ℝ ↦ (x ^ p + (-t) ^ p) ^ (-(1 + 1 / p)))
      ((-1 * p * (-y) ^ (p - 1)) * (-(1 + 1 / p)) *
        (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p) - 1)) y :=
    (hd_pow_t.const_add (x ^ p)).rpow_const (Or.inl hS_pos.ne')
  have hprod : HasDerivAt
      (fun t : ℝ ↦ ((-t) ^ p + t * x ^ (p - 1)) * (x ^ p + (-t) ^ p) ^ (-(1 + 1 / p)))
      ((-1 * p * (-y) ^ (p - 1) + x ^ (p - 1)) * (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)) +
        ((-y) ^ p + y * x ^ (p - 1)) *
          ((-1 * p * (-y) ^ (p - 1)) * (-(1 + 1 / p)) *
            (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p) - 1))) y := hd_num.mul hd_den
  rw [hprod.deriv]
  have hS1 : (x ^ p + (-y) ^ p) ^ (-(1 + 1 / p)) =
      (x ^ p + (-y) ^ p) * (x ^ p + (-y) ^ p) ^ (-(2 + 1 / p)) := by
    conv_lhs => rw [show -(1 + 1 / p) = 1 + -(2 + 1 / p) by ring]
    rw [Real.rpow_add hS_pos, Real.rpow_one]
  have hx_pow : x ^ (p - 1) * x ^ p = x ^ (2 * p - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hy_pow : (-y) ^ (p - 1) * (-y) ^ p = (-y) ^ (2 * p - 1) := by
    rw [← Real.rpow_add hy_pos]; congr 1; ring
  have hx_pow' : x * x ^ (p - 1) = x ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  have hy_pow' : (-y) * (-y) ^ (p - 1) = (-y) ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hy_pos, Real.rpow_one]
  have hxy_mul : (x * (-y)) ^ (p - 1) = x ^ (p - 1) * (-y) ^ (p - 1) :=
    Real.mul_rpow hx.le hy_pos.le
  rw [show -(1 + 1 / p) - 1 = -(2 + 1 / p) by ring, hS1, Real.rpow_neg hS_pos.le]
  have hfactor : (-1 * p * (-y) ^ (p - 1) + x ^ (p - 1)) *
      ((x ^ p + (-y) ^ p) * ((x ^ p + (-y) ^ p) ^ (2 + 1 / p))⁻¹) +
      ((-y) ^ p + y * x ^ (p - 1)) *
        (-1 * p * (-y) ^ (p - 1) * -(1 + 1 / p) *
          ((x ^ p + (-y) ^ p) ^ (2 + 1 / p))⁻¹) =
      ((-1 * p * (-y) ^ (p - 1) + x ^ (p - 1)) * (x ^ p + (-y) ^ p) +
        ((-y) ^ p + y * x ^ (p - 1)) * (-1 * p * (-y) ^ (p - 1) * -(1 + 1 / p))) /
        (x ^ p + (-y) ^ p) ^ (2 + 1 / p) := by
    rw [div_eq_mul_inv]; ring
  rw [hfactor]
  congr 1
  calc (-1 * p * (-y) ^ (p - 1) + x ^ (p - 1)) * (x ^ p + (-y) ^ p) +
        ((-y) ^ p + y * x ^ (p - 1)) * (-1 * p * (-y) ^ (p - 1) * -(1 + 1 / p))
      = x ^ (p - 1) * x ^ p + (-y) ^ (p - 1) * (-y) ^ p - p * x ^ p * (-y) ^ (p - 1) +
          (x ^ (p - 1) * (-y) ^ p + p * y * x ^ (p - 1) * (-y) ^ (p - 1) +
            y * x ^ (p - 1) * (-y) ^ (p - 1)) := by field_simp; ring
    _ = x ^ (2 * p - 1) + (-y) ^ (2 * p - 1) -
          p * (x + (-y)) * (x * (-y)) ^ (p - 1) := by
        rw [hx_pow, hy_pow, hxy_mul, ← hx_pow', ← hy_pow']; ring

/-- Exact cross-partial value at `(1, -1)` for `p > 0`: `2 * (1 - p) / 2 ^ (2 + 1 / p)`. -/
theorem crossPartial12_pRelativeDist_one_neg_one {p : ℝ} (hp : 0 < p) :
    crossPartial12 (pRelativeDist p) (1, -1) = 2 * (1 - p) / 2 ^ (2 + 1 / p) := by
  rw [crossPartial12_pRelativeDist_of_pos_neg hp one_pos (by norm_num)]
  simp only [neg_neg, one_mul, Real.one_rpow]; ring

/-- For every `p > 1`, `∂₁₂ (pRelativeDist p) (1, -1) < 0`. -/
theorem crossPartial12_pRelativeDist_one_neg_one_lt_zero {p : ℝ} (hp : 1 < p) :
    crossPartial12 (pRelativeDist p) (1, -1) < 0 := by
  rw [crossPartial12_pRelativeDist_one_neg_one (zero_lt_one.trans hp)]
  exact div_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Hypothesis H3' (`CrossPartialNonnegOn`) off `Δ ∪ {q | q.1 * q.2 = 0}` fails for every
`p > 1`, so Theorem `t_5` is inapplicable to `pRelativeDist p` for `p > 1`. -/
theorem not_crossPartialNonnegOn_pRelativeDist {p : ℝ} (hp : 1 < p) :
    ¬ CrossPartialNonnegOn (pRelativeDist p) (diagSetᶜ \ {q : ℝ × ℝ | q.1 * q.2 = 0}) := by
  rw [crossPartialNonnegOn_iff]
  intro h
  have hmem : ((1 : ℝ), (-1 : ℝ)) ∈ diagSetᶜ \ {q : ℝ × ℝ | q.1 * q.2 = 0} :=
    ⟨mem_compl_diagSet.mpr (by norm_num), by simp⟩
  exact (crossPartial12_pRelativeDist_one_neg_one_lt_zero hp).not_ge (h (1, -1) hmem)

/-! ### Mixed-sign estimates and full metric proof for `pRelativeDist p` -/

private theorem pRelativeDist_denom_pos {x y : ℝ} (h : (x, y) ≠ (0, 0)) (p : ℝ) :
    0 < (|x| ^ p + |y| ^ p) ^ (1 / p) :=
  Real.rpow_pos_of_pos (pRelativeDist_sum_pos h p) (1 / p)

private noncomputable def gRel (p t : ℝ) : ℝ :=
  (1 + t) / (1 + t ^ p) ^ (1 / p)

private theorem gRel_eq_pRelativeDist {p t : ℝ} (ht : 0 < t) :
    gRel p t = pRelativeDist p (-1, t) := by
  have hne : ((-1 : ℝ), t) ≠ (0, 0) := by norm_num
  rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]; dsimp only
  rw [gRel, show |t - -1| = 1 + t by rw [abs_of_pos (by linarith)]; ring,
    abs_neg, abs_one, Real.one_rpow, abs_of_pos ht]

private theorem gRel_inv {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    gRel p (1 / t) = gRel p t := by
  rw [gRel_eq_pRelativeDist (one_div_pos.mpr ht), gRel_eq_pRelativeDist ht,
    (isSymmetricDist_iff _).mp (isSymmetricDist_pRelativeDist p) (-1) (1 / t),
    ← pRelativeDist_neg_neg p (-1) t, ← pRelativeDist_smul ht hp.ne' (1 / t) (-1)]
  congr 1; ext <;> [field_simp; ring]

private theorem hasDerivAt_gRel {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    HasDerivAt (gRel p) ((1 - t ^ (p - 1)) / (1 + t ^ p) ^ (1 + 1 / p)) t := by
  have hS_pos : 0 < 1 + t ^ p := add_pos zero_lt_one (Real.rpow_pos_of_pos ht p)
  have hden_ne : (1 + t ^ p) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hS_pos (1 / p)).ne'
  have hd_num : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hd_sum : HasDerivAt (fun u : ℝ ↦ 1 + u ^ p) (p * t ^ (p - 1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_add 1
  have hd_den : HasDerivAt (fun u : ℝ ↦ (1 + u ^ p) ^ (1 / p))
      (p * t ^ (p - 1) * (1 / p) * (1 + t ^ p) ^ (1 / p - 1)) t :=
    hd_sum.rpow_const (Or.inl hS_pos.ne')
  have hdiv : HasDerivAt (gRel p)
      ((1 * (1 + t ^ p) ^ (1 / p) -
        (1 + t) * (p * t ^ (p - 1) * (1 / p) * (1 + t ^ p) ^ (1 / p - 1))) /
        ((1 + t ^ p) ^ (1 / p)) ^ 2) t :=
    hd_num.div hd_den hden_ne
  have hp0 : p ≠ 0 := hp.ne'
  have hS1 : (1 + t ^ p) ^ (1 / p) = (1 + t ^ p) * (1 + t ^ p) ^ (1 / p - 1) := by
    conv_lhs => rw [show 1 / p = 1 + (1 / p - 1) by ring]
    rw [Real.rpow_add hS_pos, Real.rpow_one]
  have hS2 : ((1 + t ^ p) ^ (1 / p)) ^ 2 =
      (1 + t ^ p) ^ (1 + 1 / p) * (1 + t ^ p) ^ (1 / p - 1) := by
    rw [sq, ← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]; congr 1; ring
  have htp : t * t ^ (p - 1) = t ^ p := by
    conv_rhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add ht, Real.rpow_one]
  have hS_pow_ne : (1 + t ^ p) ^ (1 / p - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hS_pos (1 / p - 1)).ne'
  have hderiv_eq : (1 * (1 + t ^ p) ^ (1 / p) -
      (1 + t) * (p * t ^ (p - 1) * (1 / p) * (1 + t ^ p) ^ (1 / p - 1))) /
      ((1 + t ^ p) ^ (1 / p)) ^ 2 = (1 - t ^ (p - 1)) / (1 + t ^ p) ^ (1 + 1 / p) := by
    have h1 : p * t ^ (p - 1) * (1 / p) = t ^ (p - 1) := by field_simp
    rw [hS2, hS1, h1]
    have hnum_eq : 1 * ((1 + t ^ p) * (1 + t ^ p) ^ (1 / p - 1)) -
        (1 + t) * (t ^ (p - 1) * (1 + t ^ p) ^ (1 / p - 1)) =
        (1 - t ^ (p - 1)) * (1 + t ^ p) ^ (1 / p - 1) := by
      calc 1 * ((1 + t ^ p) * (1 + t ^ p) ^ (1 / p - 1)) -
            (1 + t) * (t ^ (p - 1) * (1 + t ^ p) ^ (1 / p - 1))
          = (1 + t ^ p - t ^ (p - 1) - t * t ^ (p - 1)) * (1 + t ^ p) ^ (1 / p - 1) := by ring
        _ = (1 - t ^ (p - 1)) * (1 + t ^ p) ^ (1 / p - 1) := by rw [htp]; ring
    rw [hnum_eq, mul_div_mul_right _ _ hS_pow_ne]
  exact hderiv_eq ▸ hdiv

private theorem monotoneOn_gRel {p : ℝ} (hp : 1 ≤ p) : MonotoneOn (gRel p) (Ioc 0 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (fun t ht ↦ (hasDerivAt_gRel hp0 ht.1).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioc]
    exact fun t ht ↦ (hasDerivAt_gRel hp0 ht.1).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]; intro t ht; rw [(hasDerivAt_gRel hp0 ht.1).deriv]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2.le (sub_nonneg.mpr hp)))
      (Real.rpow_nonneg (add_pos zero_lt_one (Real.rpow_pos_of_pos ht.1 p)).le _)

private theorem gRel_sub_le_Ioc {p v w : ℝ} (hp : 1 ≤ p)
    (hv : 0 < v) (hvw : v < w) (hw : w ≤ 1) :
    0 ≤ gRel p w - gRel p v ∧ gRel p w - gRel p v ≤ pRelativeDist p (v, w) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨sub_nonneg.mpr (monotoneOn_gRel hp ⟨hv, hvw.le.trans hw⟩ ⟨hv.trans hvw, hw⟩ hvw.le), ?_⟩
  have hvw_ne : (v, w) ≠ (0, 0) := fun h ↦ hv.ne' (congrArg Prod.fst h)
  have hv_le_w : (1 + v ^ p) ^ (1 / p) ≤ (1 + w ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (add_pos zero_lt_one (Real.rpow_pos_of_pos hv p)).le
      (add_le_add_right (Real.rpow_le_rpow hv.le hvw.le hp0.le) 1) (one_div_pos.mpr hp0).le
  have h1 : gRel p w ≤ (1 + w) / (1 + v ^ p) ^ (1 / p) := by
    rw [gRel]
    exact div_le_div_of_nonneg_left (by linarith [hv.trans hvw])
      (Real.rpow_pos_of_pos (add_pos zero_lt_one (Real.rpow_pos_of_pos hv p)) (1 / p)) hv_le_w
  have h2 : gRel p w - gRel p v ≤ (w - v) / (1 + v ^ p) ^ (1 / p) := by
    calc gRel p w - gRel p v
        ≤ (1 + w) / (1 + v ^ p) ^ (1 / p) - (1 + v) / (1 + v ^ p) ^ (1 / p) :=
          sub_le_sub_right h1 _
      _ = (w - v) / (1 + v ^ p) ^ (1 / p) := by rw [← sub_div]; ring_nf
  have hsum_le : |v| ^ p + |w| ^ p ≤ 1 + v ^ p := by
    rw [abs_of_pos hv, abs_of_pos (hv.trans hvw)]
    linarith [Real.rpow_le_one (hv.trans hvw).le hw hp0.le]
  have hden_le : (|v| ^ p + |w| ^ p) ^ (1 / p) ≤ (1 + v ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (pRelativeDist_sum_pos hvw_ne p).le hsum_le (one_div_pos.mpr hp0).le
  have h3 : (w - v) / (1 + v ^ p) ^ (1 / p) ≤ pRelativeDist p (v, w) := by
    rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hvw_ne h0).elim]; dsimp only
    rw [abs_of_pos (sub_pos.mpr hvw)]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hvw).le
      (pRelativeDist_denom_pos hvw_ne p) hden_le
  exact h2.trans h3

private theorem pRelativeDist_antitone_left_Ioo {p r₁ r₂ : ℝ} (hp : 0 < p)
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    pRelativeDist p (r₂, 1) ≤ pRelativeDist p (r₁, 1) := by
  have hr₂_pos : 0 < r₂ := hr₁.trans_le hr
  have hne1 : (r₁, (1 : ℝ)) ≠ (0, 0) := by norm_num
  have hne2 : (r₂, (1 : ℝ)) ≠ (0, 0) := by norm_num
  rw [pRelativeDist_apply, pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne2 h0).elim,
    ite_eq_right_iff.mpr fun h0 ↦ (hne1 h0).elim]; dsimp only
  rw [abs_of_pos (sub_pos.mpr hr₂), abs_of_pos (sub_pos.mpr (hr.trans_lt hr₂)),
    abs_of_pos hr₂_pos, abs_of_pos hr₁, abs_one, Real.one_rpow]
  have hden_le : (r₁ ^ p + 1) ^ (1 / p) ≤ (r₂ ^ p + 1) ^ (1 / p) :=
    Real.rpow_le_rpow (add_pos (Real.rpow_pos_of_pos hr₁ p) zero_lt_one).le
      (add_le_add_left (Real.rpow_le_rpow hr₁.le hr hp.le) 1) (one_div_pos.mpr hp).le
  exact div_le_div₀ (sub_pos.mpr (hr.trans_lt hr₂)).le (by linarith)
    (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hr₁ p) zero_lt_one) (1 / p)) hden_le

private theorem abs_gRel_sub_le {p v w : ℝ} (hp : 1 ≤ p) (hv : 0 < v) (hvw : v < w) :
    |gRel p w - gRel p v| ≤ pRelativeDist p (v, w) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw_pos : 0 < w := hv.trans hvw
  by_cases hw1 : w ≤ 1
  · have h := gRel_sub_le_Ioc hp hv hvw hw1; rw [abs_of_nonneg h.1]; exact h.2
  · have hw_gt1 : 1 < w := lt_of_not_ge hw1
    by_cases hv1 : 1 ≤ v
    · have hinv_lt : 1 / w < 1 / v := one_div_lt_one_div_of_lt hv hvw
      have h := gRel_sub_le_Ioc hp (one_div_pos.mpr hw_pos) hinv_lt
        (div_le_one_of_le₀ hv1 hv.le)
      have hsub : |gRel p w - gRel p v| = gRel p (1 / v) - gRel p (1 / w) := by
        rw [abs_sub_comm, ← gRel_inv hp0 hv, ← gRel_inv hp0 hw_pos, abs_of_nonneg h.1]
      have hdist : pRelativeDist p (1 / w, 1 / v) = pRelativeDist p (v, w) := by
        rw [← pRelativeDist_smul (one_div_pos.mpr (mul_pos hv hw_pos)) hp0.ne' v w]
        congr 1; ext <;> [field_simp; field_simp]
      rw [hsub, ← hdist]; exact h.2
    · have hv_lt1 : v < 1 := lt_of_not_ge hv1
      have h1w : 1 / w < 1 := (div_lt_one hw_pos).mpr hw_gt1
      have hA := gRel_sub_le_Ioc hp hv hv_lt1 le_rfl
      have hB := gRel_sub_le_Ioc hp (one_div_pos.mpr hw_pos) h1w le_rfl
      rw [gRel_inv hp0 hw_pos] at hB
      have hsmul1 : pRelativeDist p (1 / w, 1) = pRelativeDist p (1, w) := by
        rw [← pRelativeDist_smul hw_pos hp0.ne' (1 / w) 1]
        congr 1; ext <;> [field_simp; simp]
      have hsmul2 : pRelativeDist p (v / w, 1) = pRelativeDist p (v, w) := by
        rw [← pRelativeDist_smul (one_div_pos.mpr hw_pos) hp0.ne' v w]
        congr 1; ext <;> [field_simp; field_simp]
      have hv_vw : pRelativeDist p (v, 1) ≤ pRelativeDist p (v, w) := by
        rw [← hsmul2]
        exact pRelativeDist_antitone_left_Ioo hp0 (div_pos hv hw_pos)
          (div_le_self hv.le hw_gt1.le) hv_lt1
      have hw_vw : pRelativeDist p (1, w) ≤ pRelativeDist p (v, w) := by
        rw [← hsmul1, ← hsmul2]
        exact pRelativeDist_antitone_left_Ioo hp0 (div_pos hv hw_pos)
          (div_le_div_of_nonneg_right hv_lt1.le hw_pos.le) h1w
      have hsplit : gRel p w - gRel p v = (gRel p 1 - gRel p v) - (gRel p 1 - gRel p w) := by ring
      rw [hsplit, abs_le]
      exact ⟨by linarith [hA.1, hB.2, hsmul1, hw_vw], by linarith [hB.1, hA.2, hv_vw]⟩

private theorem pRelativeDist_triangle_neg_pos_pos {p x y z : ℝ} (hp : 1 ≤ p)
    (hx : x < 0) (hy : 0 < y) (hz : y < z) :
    pRelativeDist p (x, z) ≤ pRelativeDist p (x, y) + pRelativeDist p (y, z) ∧
    pRelativeDist p (x, y) ≤ pRelativeDist p (x, z) + pRelativeDist p (y, z) ∧
    pRelativeDist p (y, z) ≤ pRelativeDist p (x, y) + pRelativeDist p (x, z) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc : 0 < -x := neg_pos.mpr hx
  have hv : 0 < y / (-x) := div_pos hy hc
  have hvw : y / (-x) < z / (-x) := div_lt_div_of_pos_right hz hc
  have hxy_eq : pRelativeDist p (x, y) = gRel p (y / (-x)) := by
    rw [gRel_eq_pRelativeDist hv, ← pRelativeDist_smul hc hp0.ne' (-1) (y / (-x))]
    congr 1; ext <;> [ring; (dsimp only; rw [mul_div_cancel₀ _ hc.ne'])]
  have hxz_eq : pRelativeDist p (x, z) = gRel p (z / (-x)) := by
    rw [gRel_eq_pRelativeDist (hv.trans hvw), ← pRelativeDist_smul hc hp0.ne' (-1) (z / (-x))]
    congr 1; ext <;> [ring; (dsimp only; rw [mul_div_cancel₀ _ hc.ne'])]
  have hyz_eq : pRelativeDist p (y, z) = pRelativeDist p (y / (-x), z / (-x)) := by
    rw [← pRelativeDist_smul hc hp0.ne' (y / (-x)) (z / (-x))]
    congr 1; ext <;> (dsimp only; rw [mul_div_cancel₀ _ hc.ne'])
  have habs := abs_gRel_sub_le hp hv hvw
  rw [← hxy_eq, ← hxz_eq, ← hyz_eq, abs_le] at habs
  have h3_1 := pRelativeDist_le_one_of_nonneg hp0 hy.le (hy.trans hz).le
  have h3_2 := one_le_pRelativeDist_of_neg_pos hp hx hy
  have h3_3 := pRelativeDist_nonneg p x z
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem pRelativeDist_triangle_of_lt {p x y z : ℝ} (hp : 1 ≤ p)
    (hxy : x < y) (hyz : y < z) :
    pRelativeDist p (x, z) ≤ pRelativeDist p (x, y) + pRelativeDist p (y, z) ∧
    pRelativeDist p (x, y) ≤ pRelativeDist p (x, z) + pRelativeDist p (y, z) ∧
    pRelativeDist p (y, z) ≤ pRelativeDist p (x, y) + pRelativeDist p (x, z) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsym := (isSymmetricDist_iff _).mp (isSymmetricDist_pRelativeDist p)
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · have hx_neg := hxy.trans hyz |>.trans hz_neg
      refine ⟨pRelativeDist_triangle_neg hp hx_neg hy_neg hz_neg, ?_, ?_⟩
      · simpa only [hsym z y] using pRelativeDist_triangle_neg hp hx_neg hz_neg hy_neg
      · simpa only [hsym y x] using pRelativeDist_triangle_neg hp hy_neg hx_neg hz_neg
    · rw [pRelativeDist_zero_right (hxy.trans hy_neg).ne hp0.ne',
        pRelativeDist_zero_right hy_neg.ne hp0.ne']
      have h0 := pRelativeDist_nonneg p x y
      have h1 : pRelativeDist p (x, y) ≤ 1 := by
        rw [← pRelativeDist_neg_neg]
        exact pRelativeDist_le_one_of_nonneg hp0 (neg_nonneg.mpr (hxy.trans hy_neg).le)
          (neg_nonneg.mpr hy_neg.le)
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hneg := pRelativeDist_triangle_neg_pos_pos hp (neg_lt_zero.mpr hz_pos)
        (neg_pos.mpr hy_neg) (neg_lt_neg hxy)
      rw [← pRelativeDist_neg_neg p x z, ← pRelativeDist_neg_neg p x y,
        ← pRelativeDist_neg_neg p y z, hsym (-x) (-z), hsym (-x) (-y), hsym (-y) (-z)]
      exact ⟨by linarith [hneg.1], by linarith [hneg.2.2], by linarith [hneg.2.1]⟩
  · rw [pRelativeDist_zero_right hxy.ne hp0.ne', pRelativeDist_zero_left hyz.ne' hp0.ne']
    have hle := pRelativeDist_of_neg_pos_le hp hxy hyz
    have h0 := pRelativeDist_nonneg p x z
    exact ⟨by linarith, by linarith, by linarith⟩
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · exact pRelativeDist_triangle_neg_pos_pos hp hx_neg hy_pos hyz
    · rw [pRelativeDist_zero_left (hy_pos.trans hyz).ne' hp0.ne',
        pRelativeDist_zero_left hy_pos.ne' hp0.ne']
      have h0 := pRelativeDist_nonneg p y z
      have h1 := pRelativeDist_le_one_of_nonneg hp0 hy_pos.le (hy_pos.trans hyz).le
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hz_pos := hy_pos.trans hyz
      refine ⟨pRelativeDist_triangle_pos hp hx_pos hy_pos hz_pos, ?_, ?_⟩
      · simpa only [hsym z y] using pRelativeDist_triangle_pos hp hx_pos hz_pos hy_pos
      · simpa only [hsym y x] using pRelativeDist_triangle_pos hp hy_pos hx_pos hz_pos

/-- For every `1 ≤ p`, `pRelativeDist p` is a distance on `ℝ` (`DR.tex` lines 1770–1787,
Example 5.2). -/
theorem isDistance_pRelativeDist {p : ℝ} (hp : 1 ≤ p) : IsDistance (pRelativeDist p) :=
  isDistance_of_strictMono_triangle (posDefOffDiag_pRelativeDist p)
    (isSymmetricDist_pRelativeDist p)
    (fun _ _ _ hxy hyz ↦ (pRelativeDist_triangle_of_lt hp hxy hyz).1)
    (fun _ _ _ hxy hyz ↦ (pRelativeDist_triangle_of_lt hp hxy hyz).2.1)
    (fun _ _ _ hxy hyz ↦ (pRelativeDist_triangle_of_lt hp hxy hyz).2.2)

/-! ### Example 5.3: Relative metric (`DR.tex:1788–1805`) -/

/-- The relative metric on `ℝ`: `|y - x| / max |x| |y|` off `(0, 0)` and `0` at `(0, 0)`. -/
noncomputable def relativeDist (q : ℝ × ℝ) : ℝ :=
  if q = (0, 0) then 0 else |q.2 - q.1| / max |q.1| |q.2|

/-- Function-level unfolding lemma for `relativeDist`. -/
theorem relativeDist_def :
    relativeDist = fun q : ℝ × ℝ ↦
      if q = (0, 0) then 0 else |q.2 - q.1| / max |q.1| |q.2| := by
  rfl

/-- Pointwise evaluation formula for `relativeDist`. -/
@[simp]
theorem relativeDist_apply (q : ℝ × ℝ) :
    relativeDist q = if q = (0, 0) then 0 else |q.2 - q.1| / max |q.1| |q.2| := by
  rfl

/-- `relativeDist` vanishes at `(x, x)`. -/
theorem relativeDist_self (x : ℝ) : relativeDist (x, x) = 0 := by
  rw [relativeDist_apply]; split_ifs <;> simp

private theorem relativeDist_denom_pos {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    0 < max |x| |y| := by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hcon; push Not at hcon; exact h (Prod.ext hcon.1 hcon.2)
  rcases hne with hx | hy
  · exact lt_max_of_lt_left (abs_pos.mpr hx)
  · exact lt_max_of_lt_right (abs_pos.mpr hy)

/-- `relativeDist` satisfies H1 (`PosDefOffDiag`). -/
theorem posDefOffDiag_relativeDist : PosDefOffDiag relativeDist := by
  rw [posDefOffDiag_iff]
  refine ⟨fun x y hxy ↦ ?_, relativeDist_self⟩
  have hne : (x, y) ≠ (0, 0) := fun h ↦
    hxy ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  rw [relativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]; dsimp only
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy.symm)) (relativeDist_denom_pos hne)

/-- `relativeDist` satisfies H2 (`IsSymmetricDist`). -/
theorem isSymmetricDist_relativeDist : IsSymmetricDist relativeDist := by
  rw [isSymmetricDist_iff]
  intro x y
  by_cases h : (x, y) = (0, 0)
  · have h' : (y, x) = (0, 0) := Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    rw [relativeDist_apply, relativeDist_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 h).elim,
      ite_eq_left_iff.mpr fun h0 ↦ (h0 h').elim]
  · have h' : (y, x) ≠ (0, 0) := fun h0 ↦
      h (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
    rw [relativeDist_apply, relativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim,
      ite_eq_right_iff.mpr fun h0 ↦ (h' h0).elim]
    dsimp only; rw [abs_sub_comm, max_comm]

/-- Pointwise convergence of the `p`-relative metric `pRelativeDist p` to the relative metric
`relativeDist` as `p → ∞`. -/
theorem tendsto_pRelativeDist_atTop (q : ℝ × ℝ) :
    Tendsto (fun p : ℝ ↦ pRelativeDist p q) atTop (𝓝 (relativeDist q)) := by
  rcases q with ⟨x, y⟩
  by_cases h : (x, y) = (0, 0)
  · simp [h]
  · have hM_pos : 0 < max |x| |y| := relativeDist_denom_pos h
    have hden_lim : Tendsto (fun p : ℝ ↦ (|x| ^ p + |y| ^ p) ^ (1 / p))
        atTop (𝓝 (max |x| |y|)) := by
      have hlow : ∀ᶠ p : ℝ in atTop, max |x| |y| ≤ (|x| ^ p + |y| ^ p) ^ (1 / p) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
        have hp0 : 0 < p := zero_lt_one.trans_le hp
        have hpow : (max |x| |y|) ^ p ≤ |x| ^ p + |y| ^ p := by
          rcases le_total |x| |y| with hxy | hyx
          · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) p)
          · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) p)
        calc max |x| |y| = ((max |x| |y|) ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
          _ ≤ (|x| ^ p + |y| ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le p) hpow (one_div_pos.mpr hp0).le
      have hupp : ∀ᶠ p : ℝ in atTop,
          (|x| ^ p + |y| ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * max |x| |y| := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
        have hp0 : 0 < p := zero_lt_one.trans_le hp
        have hpow : |x| ^ p + |y| ^ p ≤ 2 * (max |x| |y|) ^ p := by
          linarith [Real.rpow_le_rpow (abs_nonneg x) (le_max_left |x| |y|) hp0.le,
            Real.rpow_le_rpow (abs_nonneg y) (le_max_right |x| |y|) hp0.le]
        calc (|x| ^ p + |y| ^ p) ^ (1 / p)
            ≤ (2 * (max |x| |y|) ^ p) ^ (1 / p) :=
              Real.rpow_le_rpow (pRelativeDist_sum_pos h p).le hpow (one_div_pos.mpr hp0).le
          _ = (2 : ℝ) ^ (1 / p) * ((max |x| |y|) ^ p) ^ (1 / p) :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_pos.le p)
          _ = (2 : ℝ) ^ (1 / p) * max |x| |y| := by
              rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      have h2_lim : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p) * max |x| |y|)
          atTop (𝓝 (max |x| |y|)) := by
        have hinv : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hcont : Continuous (fun q : ℝ ↦ (2 : ℝ) ^ q) :=
          continuous_const.rpow continuous_id fun _ ↦ Or.inl (by norm_num)
        have h2pow : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p)) atTop (𝓝 1) := by
          simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hinv
        simpa using h2pow.mul (tendsto_const_nhds (x := max |x| |y|))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_lim hlow hupp
    have heq : (fun p : ℝ ↦ pRelativeDist p (x, y)) =
        fun p : ℝ ↦ |y - x| / (|x| ^ p + |y| ^ p) ^ (1 / p) := by
      ext p; rw [pRelativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
    rw [heq, relativeDist_apply, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
    exact tendsto_const_nhds.div hden_lim hM_pos.ne'

/-- `relativeDist` is a distance on `ℝ` (`DR.tex` lines 1788–1805, Example 5.3). -/
theorem isDistance_relativeDist : IsDistance relativeDist := by
  rw [isDistance_iff]
  refine ⟨fun x y ↦ ?_, (posDefOffDiag_iff _).mp posDefOffDiag_relativeDist |> fun ⟨hgt, hself⟩ ↦
      fun x y ↦ ⟨fun h0 ↦ by_contra fun hne ↦ (hgt x y hne).ne' h0, fun h ↦ h ▸ hself x⟩,
    (isSymmetricDist_iff _).mp isSymmetricDist_relativeDist, fun x y z ↦ ?_⟩
  · refine ge_of_tendsto (tendsto_pRelativeDist_atTop (x, y)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    exact (isDistance_pRelativeDist hp).nonneg x y
  · refine le_of_tendsto_of_tendsto (tendsto_pRelativeDist_atTop (x, z))
      ((tendsto_pRelativeDist_atTop (x, y)).add (tendsto_pRelativeDist_atTop (y, z))) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    exact (isDistance_pRelativeDist hp).triangle x y z

end Papers.arxiv_2305_13251

end
