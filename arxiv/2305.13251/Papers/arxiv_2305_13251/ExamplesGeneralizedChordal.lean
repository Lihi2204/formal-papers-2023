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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Topology.Order.OrderClosed
import Papers.arxiv_2305_13251.SmoothExtension

/-!
# Example 5.5: Generalized Chordal Metric

Formalization of Example 5.5 of `arXiv:2305.13251v1` (`DR.tex` lines 1816–1829): the generalized
chordal distance `genChordalDist α β p` for `α > 0`, `β ≥ 0`, and `p ≥ 1`, proved via the
normalized candidate `stdGenChordalDist p = genChordalDist 1 1 p`, odd-power reparametrization
`x ↦ x^(2n+1)` and Theorem `t_5` (`isDistance_of_smooth_reparam`), using standard Lean axioms.

## Main declarations

- `genChordalDist`, `genChordalDist_def`, `genChordalDist_apply`: the generalized chordal
  metric candidate `|y - x| / ((α + β|x|^p)^(1/p) (α + β|y|^p)^(1/p))`.
- `stdGenChordalDist`, `stdGenChordalDist_def`, `stdGenChordalDist_apply`: the normalized
  generalized chordal metric `d_g = genChordalDist 1 1 p`.
- `posDefOffDiag_stdGenChordalDist`, `isSymmetricDist_stdGenChordalDist`,
  `contDiffAt_stdGenChordalDist`, `subset_closure_compl_diagSet_sdiff_axes`,
  `contDiffOn_stdGenChordalDist_oddPow`: hypotheses H1, H2, regularity on `ℝ² \ (Δ ∪ Λ)`,
  density of `ℝ² \ (Δ ∪ Λ)` in `ℝ² \ Δ`, and `C²` regularity of `d_g ∘ (h × h)` off `Δ`.
- `crossPartial12_stdGenChordalDist`, `crossPartialNonnegOn_stdGenChordalDist`,
  `paper_crossPartialNum_two_one_lt_zero`, `crossPartial12_stdGenChordalDist_two_one_pos`:
  exact cross-partial formula on `ℝ² \ (Δ ∪ Λ)` (`H3'`) and explicit verification of the
  missing sign factor in `DR.tex` line 1827.
- `tendsto_stdGenChordalDist_atTop`, `tendsto_stdGenChordalDist_atBot`,
  `stdGenChordalDist_limit_lt_one`, `hasEqualInfLimits_stdGenChordalDist`: true asymptotic
  limits `(1 + |c|^p)^(-(1/p))` at `±∞` and hypothesis H4D.
- `isDistance_stdGenChordalDist`, `genChordalDist_zero_right`,
  `genChordalDist_eq_mul_stdGenChordalDist`, `isDistance_genChordalDist`: full proof that
  `genChordalDist α β p` is a distance on `ℝ` for all `α > 0`, `β ≥ 0`, and `p ≥ 1`.

## Source correspondence

- `DR.tex` lines 1816–1829: Example 5.5 (Generalized chordal metric).

## Formalization Notes

1. **Degenerate case `β = 0` (`DR.tex` lines 1817, 1823)**: for `β = 0`, the paper's change of
   variables `g(s) = (β / α)^(1/p) s` collapses to `0` and the prefactor `(α * β)^(-1/p)`
   involves division by zero. Directly from the definition, `genChordalDist α 0 p` equals the
   scaled Euclidean metric `α^(-(2/p)) * |y - x|` (`genChordalDist_zero_right`).
2. **Missing `sgn(y - x)` in `∂₁₂ d_g` (`DR.tex` line 1827)**: the paper prints
   `∂₁₂ d_g(x, y) = (sgn(y)|y|^(p-1) - sgn(x)|x|^(p-1)) /`
   `((1 + |x|^p)^((p+1)/p) (1 + |y|^p)^((p+1)/p))`
   without `sgn(y - x)` or absolute value in the numerator. At `(2, 1) ∈ Δᶜ \ Λ`, this
   expression is strictly negative for every `p > 1` (`paper_crossPartialNum_two_one_lt_zero`),
   whereas the true cross partial has `|Real.sign y * |y|^(p-1) - Real.sign x * |x|^(p-1)|` in
   the numerator (`crossPartial12_stdGenChordalDist`) and is nonnegative on `diagSetᶜ \ Λ`.
3. **Asymptotic limit at `±∞` (`DR.tex` line 1827)**: the paper writes
   `lim_{λ → ±∞} d_g(c, λ) = 1`, whereas the true limit is `(1 + |c|^p)^(-(1/p))`, which is
   strictly less than `1` whenever `c ≠ 0` and `p > 0` (`stdGenChordalDist_limit_lt_one`). Both
   one-sided limits are nevertheless equal, so `HasEqualInfLimits (stdGenChordalDist p)` holds.
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

/-! ### Definitions and basic properties (`DR.tex:1816–1826`) -/

/-- The generalized chordal metric candidate on `ℝ`:
`|y - x| / ((α + β * |x| ^ p) ^ (1 / p) * (α + β * |y| ^ p) ^ (1 / p))`. -/
noncomputable def genChordalDist (α β p : ℝ) (q : ℝ × ℝ) : ℝ :=
  |q.2 - q.1| / ((α + β * |q.1| ^ p) ^ (1 / p) * (α + β * |q.2| ^ p) ^ (1 / p))

/-- Function-level unfolding lemma for `genChordalDist`. -/
theorem genChordalDist_def (α β p : ℝ) :
    genChordalDist α β p = fun q : ℝ × ℝ ↦
      |q.2 - q.1| / ((α + β * |q.1| ^ p) ^ (1 / p) * (α + β * |q.2| ^ p) ^ (1 / p)) := by
  rfl

/-- Pointwise evaluation formula for `genChordalDist`. -/
@[simp]
theorem genChordalDist_apply (α β p : ℝ) (q : ℝ × ℝ) :
    genChordalDist α β p q =
      |q.2 - q.1| / ((α + β * |q.1| ^ p) ^ (1 / p) * (α + β * |q.2| ^ p) ^ (1 / p)) := by
  rfl

/-- The normalized generalized chordal metric `d_g = genChordalDist 1 1 p` (`DR.tex` line 1823).
-/
noncomputable def stdGenChordalDist (p : ℝ) : ℝ × ℝ → ℝ :=
  genChordalDist 1 1 p

/-- Function-level unfolding lemma for `stdGenChordalDist`. -/
theorem stdGenChordalDist_def (p : ℝ) :
    stdGenChordalDist p = genChordalDist 1 1 p := by
  rfl

/-- Pointwise evaluation formula for `stdGenChordalDist`. -/
@[simp]
theorem stdGenChordalDist_apply (p : ℝ) (q : ℝ × ℝ) :
    stdGenChordalDist p q =
      |q.2 - q.1| / ((1 + |q.1| ^ p) ^ (1 / p) * (1 + |q.2| ^ p) ^ (1 / p)) := by
  rw [stdGenChordalDist, genChordalDist_apply, one_mul, one_mul]

private theorem one_add_abs_rpow_pos (p x : ℝ) : 0 < 1 + |x| ^ p := by
  have hx : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
  linarith

private theorem stdGenDenom_pos (p x y : ℝ) :
    0 < (1 + |x| ^ p) ^ (1 / p) * (1 + |y| ^ p) ^ (1 / p) :=
  mul_pos (Real.rpow_pos_of_pos (one_add_abs_rpow_pos p x) _)
    (Real.rpow_pos_of_pos (one_add_abs_rpow_pos p y) _)

/-- `stdGenChordalDist p` satisfies H1 (`PosDefOffDiag`). -/
theorem posDefOffDiag_stdGenChordalDist (p : ℝ) : PosDefOffDiag (stdGenChordalDist p) := by
  rw [posDefOffDiag_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ by simp⟩
  rw [stdGenChordalDist_apply]
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy.symm)) (stdGenDenom_pos p x y)

/-- `stdGenChordalDist p` satisfies H2 (`IsSymmetricDist`). -/
theorem isSymmetricDist_stdGenChordalDist (p : ℝ) : IsSymmetricDist (stdGenChordalDist p) := by
  rw [isSymmetricDist_iff]
  intro x y
  rw [stdGenChordalDist_apply, stdGenChordalDist_apply, abs_sub_comm,
    mul_comm ((1 + |x| ^ p) ^ (1 / p))]

/-- `stdGenChordalDist p` is invariant under simultaneous negation of both arguments. -/
theorem stdGenChordalDist_neg_neg (p x y : ℝ) :
    stdGenChordalDist p (-x, -y) = stdGenChordalDist p (x, y) := by
  rw [stdGenChordalDist_apply, stdGenChordalDist_apply, abs_neg, abs_neg,
    show -y - -x = -(y - x) by ring, abs_neg]

/-! ### Regularity on `ℝ² \ (Δ ∪ Λ)` and odd-power reparametrization (`DR.tex:1823–1825`) -/

private theorem contDiffAt_abs_rpow_of_ne (p : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ |u| ^ p) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 t] fun u : ℝ ↦ (-u) ^ p := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [abs_of_neg hu]
    have hpow : ContDiffAt ℝ 2 (fun u : ℝ ↦ (-u) ^ p) t :=
      (Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr ht)).comp t contDiff_neg.contDiffAt
    exact hpow.congr_of_eventuallyEq hev
  · have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 t] fun u : ℝ ↦ u ^ p := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      rw [abs_of_pos hu]
    exact (Real.contDiffAt_rpow_const_of_ne ht).congr_of_eventuallyEq hev

/-- `stdGenChordalDist p` is `C²` at every point of `diagSetᶜ \ {q | q.1 * q.2 = 0}`. -/
theorem contDiffAt_stdGenChordalDist (p : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ diagSetᶜ \ {r : ℝ × ℝ | r.1 * r.2 = 0}) :
    ContDiffAt ℝ 2 (stdGenChordalDist p) q := by
  rcases q with ⟨x, y⟩
  have hdiag : x ≠ y := mem_compl_diagSet.mp hq.1
  have hmul : x * y ≠ 0 := hq.2
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hmul
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hmul
  have hfx_pow : ContDiffAt ℝ 2 (fun u : ℝ ↦ u ^ (1 / p)) (1 + |x| ^ p) :=
    Real.contDiffAt_rpow_const_of_ne (one_add_abs_rpow_pos p x).ne'
  have hfy_pow : ContDiffAt ℝ 2 (fun u : ℝ ↦ u ^ (1 / p)) (1 + |y| ^ p) :=
    Real.contDiffAt_rpow_const_of_ne (one_add_abs_rpow_pos p y).ne'
  have hsum_x : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + |t| ^ p) x :=
    contDiffAt_const.add (contDiffAt_abs_rpow_of_ne p hx0)
  have hsum_y : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + |t| ^ p) y :=
    contDiffAt_const.add (contDiffAt_abs_rpow_of_ne p hy0)
  have hfx : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 + |t| ^ p) ^ (1 / p)) x :=
    hfx_pow.comp (g := fun u : ℝ ↦ u ^ (1 / p)) x hsum_x
  have hfy : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 + |t| ^ p) ^ (1 / p)) y :=
    hfy_pow.comp (g := fun u : ℝ ↦ u ^ (1 / p)) y hsum_y
  have hden : ContDiffAt ℝ 2
      (fun r : ℝ × ℝ ↦ (1 + |r.1| ^ p) ^ (1 / p) * (1 + |r.2| ^ p) ^ (1 / p)) (x, y) :=
    (hfx.comp (x, y) contDiffAt_fst).mul (hfy.comp (x, y) contDiffAt_snd)
  have hden_ne : (1 + |x| ^ p) ^ (1 / p) * (1 + |y| ^ p) ^ (1 / p) ≠ 0 :=
    (stdGenDenom_pos p x y).ne'
  rcases lt_or_gt_of_ne hdiag with hlt | hgt
  · have hq_reg : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦
        (r.2 - r.1) / ((1 + |r.1| ^ p) ^ (1 / p) * (1 + |r.2| ^ p) ^ (1 / p))) (x, y) :=
      (contDiffAt_snd.sub contDiffAt_fst).div hden hden_ne
    have hev : stdGenChordalDist p =ᶠ[𝓝 (x, y)] fun r : ℝ × ℝ ↦
        (r.2 - r.1) / ((1 + |r.1| ^ p) ^ (1 / p) * (1 + |r.2| ^ p) ^ (1 / p)) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with r hr
      rw [stdGenChordalDist_apply, abs_of_pos (sub_pos.mpr hr)]
    exact hq_reg.congr_of_eventuallyEq hev
  · have hq_reg : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦
        (r.1 - r.2) / ((1 + |r.1| ^ p) ^ (1 / p) * (1 + |r.2| ^ p) ^ (1 / p))) (x, y) :=
      (contDiffAt_fst.sub contDiffAt_snd).div hden hden_ne
    have hev : stdGenChordalDist p =ᶠ[𝓝 (x, y)] fun r : ℝ × ℝ ↦
        (r.1 - r.2) / ((1 + |r.1| ^ p) ^ (1 / p) * (1 + |r.2| ^ p) ^ (1 / p)) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with r hr
      rw [stdGenChordalDist_apply, abs_of_neg (sub_neg.mpr hr), neg_sub]
    exact hq_reg.congr_of_eventuallyEq hev

/-- `diagSetᶜ \ {q | q.1 * q.2 = 0}` is dense in `diagSetᶜ`. -/
theorem subset_closure_compl_diagSet_sdiff_axes :
    diagSetᶜ ⊆ closure (diagSetᶜ \ {q : ℝ × ℝ | q.1 * q.2 = 0}) := by
  rintro ⟨x, y⟩ hxy
  have hne : x ≠ y := mem_compl_diagSet.mp hxy
  let seq : ℕ → ℝ × ℝ := fun k ↦ (x + 1 / ((k : ℝ) + 1), y + 2 / ((k : ℝ) + 1))
  have hinv1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht1 : Tendsto (fun k : ℕ ↦ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add hinv1
  have ht2 : Tendsto (fun k : ℕ ↦ y + 2 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.add hinv2
  have htend : Tendsto seq atTop (𝓝 (x, y)) := ht1.prodMk_nhds ht2
  have hev_diag : ∀ᶠ k in atTop, seq k ∈ diagSetᶜ := by
    have hsub : Tendsto (fun k : ℕ ↦ (seq k).1 - (seq k).2) atTop (𝓝 (x - y)) := ht1.sub ht2
    exact (hsub.eventually_ne (sub_ne_zero.mpr hne)).mono fun k hk ↦
      mem_compl_diagSet.mpr (sub_ne_zero.mp hk)
  have hev_x : ∀ᶠ k in atTop, (seq k).1 ≠ 0 := by
    by_cases hx : x = 0
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      simp only [seq, hx, zero_add]
      positivity
    · exact ht1.eventually_ne hx
  have hev_y : ∀ᶠ k in atTop, (seq k).2 ≠ 0 := by
    by_cases hy : y = 0
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      simp only [seq, hy, zero_add]
      positivity
    · exact ht2.eventually_ne hy
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [hev_diag, hev_x, hev_y] with k hk_d hk_x hk_y
  exact ⟨hk_d, mul_ne_zero hk_x hk_y⟩

/-- For `p > 0` and `n : ℕ` with `(2n + 1)p > 2`, the odd-power reparametrization
`(x, y) ↦ stdGenChordalDist p (x ^ (2n + 1), y ^ (2n + 1))` is `C²` on `diagSetᶜ`
(`DR.tex` lines 1823–1825). -/
theorem contDiffOn_stdGenChordalDist_oddPow {p : ℝ} {n : ℕ} (hp : 0 < p)
    (hnp : 2 < ((2 * n + 1 : ℕ) : ℝ) * p) :
    ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ stdGenChordalDist p (q.1 ^ (2 * n + 1), q.2 ^ (2 * n + 1))) diagSetᶜ := by
  have hpow_cd : ContDiff ℝ 2 (fun t : ℝ ↦ |t ^ (2 * n + 1)| ^ p) :=
    contDiff_abs_oddPow_rpow hp hnp
  have hden_1d : ContDiff ℝ 2 (fun t : ℝ ↦ (1 + |t ^ (2 * n + 1)| ^ p) ^ (1 / p)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hpos : 1 + |t ^ (2 * n + 1)| ^ p ≠ 0 := (one_add_abs_rpow_pos p _).ne'
    exact (Real.contDiffAt_rpow_const_of_ne hpos).comp t (contDiffAt_const.add hpow_cd.contDiffAt)
  let D : ℝ × ℝ → ℝ := fun q ↦
    (1 + |q.1 ^ (2 * n + 1)| ^ p) ^ (1 / p) * (1 + |q.2 ^ (2 * n + 1)| ^ p) ^ (1 / p)
  have hden : ContDiff ℝ 2 D := (hden_1d.comp contDiff_fst).mul (hden_1d.comp contDiff_snd)
  have hden_ne : ∀ q : ℝ × ℝ, D q ≠ 0 :=
    fun q ↦ (stdGenDenom_pos p (q.1 ^ (2 * n + 1)) (q.2 ^ (2 * n + 1))).ne'
  have hnum_upper : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2 ^ (2 * n + 1) - q.1 ^ (2 * n + 1)) :=
    (contDiff_snd.pow (2 * n + 1)).sub (contDiff_fst.pow (2 * n + 1))
  have hnum_lower : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ (2 * n + 1) - q.2 ^ (2 * n + 1)) :=
    (contDiff_fst.pow (2 * n + 1)).sub (contDiff_snd.pow (2 * n + 1))
  intro q hq
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hq) with hlt | hgt
  · have hq_reg : ContDiffAt ℝ 2 (fun r ↦ (r.2 ^ (2 * n + 1) - r.1 ^ (2 * n + 1)) / D r) q :=
      (hnum_upper.div hden hden_ne).contDiffAt
    have hev : (fun r ↦ stdGenChordalDist p (r.1 ^ (2 * n + 1), r.2 ^ (2 * n + 1))) =ᶠ[𝓝 q]
        fun r ↦ (r.2 ^ (2 * n + 1) - r.1 ^ (2 * n + 1)) / D r := by
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with r hr
      rw [stdGenChordalDist_apply, abs_of_pos (sub_pos.mpr (strictMono_odd_pow n hr))]
    exact (hq_reg.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hq_reg : ContDiffAt ℝ 2 (fun r ↦ (r.1 ^ (2 * n + 1) - r.2 ^ (2 * n + 1)) / D r) q :=
      (hnum_lower.div hden hden_ne).contDiffAt
    have hev : (fun r ↦ stdGenChordalDist p (r.1 ^ (2 * n + 1), r.2 ^ (2 * n + 1))) =ᶠ[𝓝 q]
        fun r ↦ (r.1 ^ (2 * n + 1) - r.2 ^ (2 * n + 1)) / D r := by
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with r hr
      rw [stdGenChordalDist_apply, abs_of_neg (sub_neg.mpr (strictMono_odd_pow n hr)), neg_sub]
    exact (hq_reg.congr_of_eventuallyEq hev).contDiffWithinAt

/-! ### Cross-partial derivative of `stdGenChordalDist` and `DR.tex:1827` erratum -/

private noncomputable def stdGenFactor (p t : ℝ) : ℝ :=
  (1 + |t| ^ p) ^ (-(1 / p))

private noncomputable def stdGenSigned (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  (q.2 - q.1) * stdGenFactor p q.1 * stdGenFactor p q.2

private theorem stdGenChordalDist_eq_abs_signed (p : ℝ) (q : ℝ × ℝ) :
    stdGenChordalDist p q = |q.2 - q.1| * stdGenFactor p q.1 * stdGenFactor p q.2 := by
  rw [stdGenChordalDist_apply, stdGenFactor, stdGenFactor,
    Real.rpow_neg (one_add_abs_rpow_pos p q.1).le,
    Real.rpow_neg (one_add_abs_rpow_pos p q.2).le, div_eq_mul_inv, mul_inv, mul_assoc]

private theorem stdGenChordalDist_eventuallyEq_upper {p : ℝ} {q : ℝ × ℝ} (hq : q.1 < q.2) :
    stdGenChordalDist p =ᶠ[𝓝 q] stdGenSigned p := by
  filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hq] with r hr
  rw [stdGenChordalDist_eq_abs_signed, stdGenSigned, abs_of_pos (sub_pos.mpr hr)]

private theorem stdGenChordalDist_eventuallyEq_lower {p : ℝ} {q : ℝ × ℝ} (hq : q.2 < q.1) :
    stdGenChordalDist p =ᶠ[𝓝 q] -stdGenSigned p := by
  filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hq] with r hr
  rw [stdGenChordalDist_eq_abs_signed, Pi.neg_apply, stdGenSigned,
    abs_of_neg (sub_neg.mpr hr), neg_mul, neg_mul]

private theorem hasDerivAt_abs_rpow_of_ne (p : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ p) (p * Real.sign t * |t| ^ (p - 1)) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 t] fun u : ℝ ↦ (-u) ^ p := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [abs_of_neg hu]
    have hpow : HasDerivAt (fun u : ℝ ↦ (-u) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr ht))).comp t (hasDerivAt_neg t)
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.sign_of_neg hlt, abs_of_neg hlt]
    ring
  · have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 t] fun u : ℝ ↦ u ^ p := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      rw [abs_of_pos hu]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht)
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]

private theorem hasDerivAt_stdGenFactor {p t : ℝ} (hp : 0 < p) (ht : t ≠ 0) :
    HasDerivAt (stdGenFactor p)
      (-(Real.sign t * |t| ^ (p - 1)) / (1 + |t| ^ p) ^ ((p + 1) / p)) t := by
  have hsum : HasDerivAt (fun u : ℝ ↦ 1 + |u| ^ p) (p * Real.sign t * |t| ^ (p - 1)) t :=
    (hasDerivAt_abs_rpow_of_ne p ht).const_add 1
  have hrpow := hsum.rpow_const (p := -(1 / p)) (Or.inl (one_add_abs_rpow_pos p t).ne')
  refine hrpow.congr_deriv ?_
  have hp0 : p ≠ 0 := hp.ne'
  have hexp : -(1 / p) - 1 = -((p + 1) / p) := by field_simp; ring
  rw [hexp, Real.rpow_neg (one_add_abs_rpow_pos p t).le]
  field_simp

private theorem partial1_stdGenSigned {p x y : ℝ} (hp : 0 < p) (hx : x ≠ 0) :
    partial1 (stdGenSigned p) (x, y) =
      (-stdGenFactor p x +
        (y - x) * (-(Real.sign x * |x| ^ (p - 1)) / (1 + |x| ^ p) ^ ((p + 1) / p))) *
        stdGenFactor p y := by
  rw [partial1_def]
  have hd1 : HasDerivAt (fun s : ℝ ↦ y - s) (-1) x := (hasDerivAt_id x).const_sub y
  have hd2 : HasDerivAt (stdGenFactor p)
      (-(Real.sign x * |x| ^ (p - 1)) / (1 + |x| ^ p) ^ ((p + 1) / p)) x :=
    hasDerivAt_stdGenFactor hp hx
  have hmul := (hd1.mul hd2).mul_const (stdGenFactor p y)
  simpa [stdGenSigned, neg_one_mul] using hmul.deriv

private theorem sign_mul_abs (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

private theorem sign_mul_self_of_ne {t : ℝ} (ht : t ≠ 0) : Real.sign t * Real.sign t = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero t ht with h | h <;> rw [h] <;> norm_num

private theorem abs_mul_abs_rpow_sub_one {p t : ℝ} (ht : t ≠ 0) :
    |t| * |t| ^ (p - 1) = |t| ^ p := by
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  conv_rhs => rw [show p = 1 + (p - 1) by ring]
  rw [Real.rpow_add ht_abs, Real.rpow_one]

private theorem crossPartial12_stdGenSigned {p x y : ℝ} (hp : 0 < p) (hx : x ≠ 0) (hy : y ≠ 0) :
    crossPartial12 (stdGenSigned p) (x, y) =
      (Real.sign y * |y| ^ (p - 1) - Real.sign x * |x| ^ (p - 1)) /
        ((1 + |x| ^ p) ^ ((p + 1) / p) * (1 + |y| ^ p) ^ ((p + 1) / p)) := by
  rw [crossPartial12_def, partial2_def]
  have heq : (fun t : ℝ ↦ partial1 (stdGenSigned p) (x, t)) = fun t : ℝ ↦
      (-stdGenFactor p x +
        (t - x) * (-(Real.sign x * |x| ^ (p - 1)) / (1 + |x| ^ p) ^ ((p + 1) / p))) *
        stdGenFactor p t := by
    ext t
    exact partial1_stdGenSigned hp hx
  rw [heq]
  let φx := -(Real.sign x * |x| ^ (p - 1)) / (1 + |x| ^ p) ^ ((p + 1) / p)
  let φy := -(Real.sign y * |y| ^ (p - 1)) / (1 + |y| ^ p) ^ ((p + 1) / p)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ -stdGenFactor p x + (t - x) * φx) φx y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - x) * φx) (1 * φx) y :=
      ((hasDerivAt_id y).sub_const x).mul_const φx
    simpa using h1.const_add (-stdGenFactor p x)
  have hd_fac : HasDerivAt (stdGenFactor p) φy y := hasDerivAt_stdGenFactor hp hy
  have hprod : HasDerivAt (fun t : ℝ ↦ (-stdGenFactor p x + (t - x) * φx) * stdGenFactor p t)
      (φx * stdGenFactor p y + (-stdGenFactor p x + (y - x) * φx) * φy) y :=
    hd_lin.mul hd_fac
  dsimp only
  rw [hprod.deriv]
  have hp0 : p ≠ 0 := hp.ne'
  have hAx_pos : 0 < 1 + |x| ^ p := one_add_abs_rpow_pos p x
  have hAy_pos : 0 < 1 + |y| ^ p := one_add_abs_rpow_pos p y
  have hDx_ne : (1 + |x| ^ p) ^ ((p + 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hAx_pos _).ne'
  have hDy_ne : (1 + |y| ^ p) ^ ((p + 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hAy_pos _).ne'
  have hfx_eq : stdGenFactor p x = (1 + |x| ^ p) / (1 + |x| ^ p) ^ ((p + 1) / p) := by
    rw [stdGenFactor, eq_div_iff hDx_ne, ← Real.rpow_add hAx_pos]
    conv_rhs => rw [← Real.rpow_one (1 + |x| ^ p)]
    congr 1; field_simp; ring
  have hfy_eq : stdGenFactor p y = (1 + |y| ^ p) / (1 + |y| ^ p) ^ ((p + 1) / p) := by
    rw [stdGenFactor, eq_div_iff hDy_ne, ← Real.rpow_add hAy_pos]
    conv_rhs => rw [← Real.rpow_one (1 + |y| ^ p)]
    congr 1; field_simp; ring
  dsimp only [φx, φy]
  rw [hfx_eq, hfy_eq]
  field_simp
  have hx_id : x = Real.sign x * |x| := (sign_mul_abs x).symm
  have hy_id : y = Real.sign y * |y| := (sign_mul_abs y).symm
  have hsx2 : Real.sign x * Real.sign x = 1 := sign_mul_self_of_ne hx
  have hsy2 : Real.sign y * Real.sign y = 1 := sign_mul_self_of_ne hy
  have hxp : |x| ^ p = |x| * |x| ^ (p - 1) := (abs_mul_abs_rpow_sub_one hx).symm
  have hyp : |y| ^ p = |y| * |y| ^ (p - 1) := (abs_mul_abs_rpow_sub_one hy).symm
  rw [hxp, hyp]
  linear_combination
    (Real.sign x * |x| ^ (p - 1) * Real.sign y * |y| ^ (p - 1)) * hy_id -
      (Real.sign x * |x| ^ (p - 1) * Real.sign y * |y| ^ (p - 1)) * hx_id -
      (|x| * |x| ^ (p - 1) * Real.sign y * |y| ^ (p - 1)) * hsx2 +
      (|y| * |y| ^ (p - 1) * Real.sign x * |x| ^ (p - 1)) * hsy2

private theorem sign_mul_abs_rpow_mono {p : ℝ} (hp : 1 ≤ p) :
    Monotone (fun t : ℝ ↦ Real.sign t * |t| ^ (p - 1)) := by
  intro a b hab
  dsimp only
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, abs_of_neg ha, abs_of_neg hb]
    have hle : (-b) ^ (p - 1) ≤ (-a) ^ (p - 1) :=
      Real.rpow_le_rpow (neg_pos.mpr hb).le (neg_le_neg hab) hp1
    linarith
  · rw [Real.sign_of_neg ha]
    have h1 : -1 * |a| ^ (p - 1) ≤ 0 := by
      have : 0 ≤ |a| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg a) _
      linarith
    have h2 : 0 ≤ Real.sign b * |b| ^ (p - 1) := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · rw [Real.sign_of_pos hb_pos, one_mul]
        exact Real.rpow_nonneg (abs_nonneg b) _
    exact h1.trans h2
  · exact absurd (hb.trans_le ha) (not_lt.mpr hab)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [Real.sign_zero, zero_mul]
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · rw [Real.sign_of_pos hb_pos, one_mul]
        exact Real.rpow_nonneg (abs_nonneg b) _
    · have hb_pos : 0 < b := ha_pos.trans_le hab
      rw [Real.sign_of_pos ha_pos, Real.sign_of_pos hb_pos, abs_of_pos ha_pos, abs_of_pos hb_pos,
        one_mul, one_mul]
      exact Real.rpow_le_rpow ha_pos.le hab hp1

/-- Exact cross-partial formula for `stdGenChordalDist p` on `diagSetᶜ \ {q | q.1 * q.2 = 0}`
when `1 ≤ p` (`DR.tex` line 1827 with the missing absolute value / `sgn(y - x)` factor restored).
-/
theorem crossPartial12_stdGenChordalDist {p x y : ℝ} (hp : 1 ≤ p)
    (hxy : (x, y) ∈ diagSetᶜ \ {q : ℝ × ℝ | q.1 * q.2 = 0}) :
    crossPartial12 (stdGenChordalDist p) (x, y) =
      |Real.sign y * |y| ^ (p - 1) - Real.sign x * |x| ^ (p - 1)| /
        ((1 + |x| ^ p) ^ ((p + 1) / p) * (1 + |y| ^ p) ^ ((p + 1) / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdiag : x ≠ y := mem_compl_diagSet.mp hxy.1
  have hmul : x * y ≠ 0 := hxy.2
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hmul
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hmul
  have hcp : crossPartial12 (stdGenSigned p) (x, y) =
      deriv (fun t ↦ partial1 (stdGenSigned p) (x, t)) y := by
    rw [crossPartial12_def, partial2_def]
  rcases lt_or_gt_of_ne hdiag with hlt | hgt
  · have hp1 : (fun t ↦ partial1 (stdGenChordalDist p) (x, t)) =ᶠ[𝓝 y]
        fun t ↦ partial1 (stdGenSigned p) (x, t) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hlt] with t ht
      have hs : (fun s ↦ stdGenChordalDist p (s, t)) =ᶠ[𝓝 x] fun s ↦ stdGenSigned p (s, t) :=
        (stdGenChordalDist_eventuallyEq_upper ht).comp_tendsto
          (continuousAt_id.prodMk continuousAt_const)
      rw [partial1_def, partial1_def, hs.deriv_eq]
    rw [crossPartial12_def, partial2_def, hp1.deriv_eq, ← hcp,
      crossPartial12_stdGenSigned hp0 hx0 hy0]
    have hnonneg : 0 ≤ Real.sign y * |y| ^ (p - 1) - Real.sign x * |x| ^ (p - 1) :=
      sub_nonneg.mpr (sign_mul_abs_rpow_mono hp hlt.le)
    rw [abs_of_nonneg hnonneg]
  · have hp1 : (fun t ↦ partial1 (stdGenChordalDist p) (x, t)) =ᶠ[𝓝 y]
        fun t ↦ -partial1 (stdGenSigned p) (x, t) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hgt] with t ht
      have hs : (fun s ↦ stdGenChordalDist p (s, t)) =ᶠ[𝓝 x] fun s ↦ -stdGenSigned p (s, t) :=
        (stdGenChordalDist_eventuallyEq_lower ht).comp_tendsto
          (continuousAt_id.prodMk continuousAt_const)
      rw [partial1_def, hs.deriv_eq, deriv.fun_neg, partial1_def]
    rw [crossPartial12_def, partial2_def, hp1.deriv_eq, deriv.fun_neg, ← hcp,
      crossPartial12_stdGenSigned hp0 hx0 hy0, ← neg_div]
    have hnonpos : Real.sign y * |y| ^ (p - 1) - Real.sign x * |x| ^ (p - 1) ≤ 0 :=
      sub_nonpos.mpr (sign_mul_abs_rpow_mono hp hgt.le)
    rw [abs_of_nonpos hnonpos]

/-- `stdGenChordalDist p` satisfies H3' (`CrossPartialNonnegOn`) on
`diagSetᶜ \ {q | q.1 * q.2 = 0}` for `1 ≤ p`. -/
theorem crossPartialNonnegOn_stdGenChordalDist {p : ℝ} (hp : 1 ≤ p) :
    CrossPartialNonnegOn (stdGenChordalDist p) (diagSetᶜ \ {q : ℝ × ℝ | q.1 * q.2 = 0}) := by
  rw [crossPartialNonnegOn_iff]
  rintro ⟨x, y⟩ hxy
  rw [crossPartial12_stdGenChordalDist hp hxy]
  exact div_nonneg (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (one_add_abs_rpow_pos p x).le _)
      (Real.rpow_nonneg (one_add_abs_rpow_pos p y).le _))

/-- Erratum companion (`DR.tex` line 1827): the paper's unsigned numerator
`Real.sign y * |y| ^ (p - 1) - Real.sign x * |x| ^ (p - 1)` is strictly negative at `(2, 1)`
whenever `1 < p`. -/
theorem paper_crossPartialNum_two_one_lt_zero {p : ℝ} (hp : 1 < p) :
    Real.sign (1 : ℝ) * |(1 : ℝ)| ^ (p - 1) - Real.sign (2 : ℝ) * |(2 : ℝ)| ^ (p - 1) < 0 := by
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp)
  have h1 : Real.sign (1 : ℝ) * |(1 : ℝ)| ^ (p - 1) = 1 := by norm_num
  have h2' : Real.sign (2 : ℝ) * |(2 : ℝ)| ^ (p - 1) = (2 : ℝ) ^ (p - 1) := by
    rw [Real.sign_of_pos (by norm_num), abs_of_pos (by norm_num), one_mul]
  linarith

/-- Erratum companion (`DR.tex` line 1827): at `(2, 1) ∈ diagSetᶜ \ {q | q.1 * q.2 = 0}`, the
true cross partial `crossPartial12 (stdGenChordalDist p) (2, 1)` is strictly positive for
`1 < p` (whereas the paper's unsigned expression is strictly negative). -/
theorem crossPartial12_stdGenChordalDist_two_one_pos {p : ℝ} (hp : 1 < p) :
    0 < crossPartial12 (stdGenChordalDist p) (2, 1) := by
  have hmem : ((2 : ℝ), (1 : ℝ)) ∈ diagSetᶜ \ {q : ℝ × ℝ | q.1 * q.2 = 0} :=
    ⟨mem_compl_diagSet.mpr (by norm_num), by norm_num⟩
  rw [crossPartial12_stdGenChordalDist hp.le hmem]
  have hnum_neg :
      Real.sign (1 : ℝ) * |(1 : ℝ)| ^ (p - 1) - Real.sign (2 : ℝ) * |(2 : ℝ)| ^ (p - 1) < 0 :=
    paper_crossPartialNum_two_one_lt_zero hp
  exact div_pos (abs_pos.mpr hnum_neg.ne)
    (mul_pos (Real.rpow_pos_of_pos (one_add_abs_rpow_pos p 2) _)
      (Real.rpow_pos_of_pos (one_add_abs_rpow_pos p 1) _))

/-! ### Asymptotic limits and H4D (`DR.tex:1827` erratum) -/

/-- Right asymptotic limit (`DR.tex` line 1827 erratum): for `p > 0` and fixed `c : ℝ`,
`stdGenChordalDist p (c, λ) → (1 + |c| ^ p) ^ (-(1 / p))` as `λ → +∞`. -/
theorem tendsto_stdGenChordalDist_atTop {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ stdGenChordalDist p (c, lam)) atTop
      (𝓝 ((1 + |c| ^ p) ^ (-(1 / p)))) := by
  have hev : (fun lam : ℝ ↦ stdGenChordalDist p (c, lam)) =ᶠ[atTop]
      fun lam : ℝ ↦ (1 - c / lam) /
        ((1 + |c| ^ p) ^ (1 / p) * ((1 / lam) ^ p + 1) ^ (1 / p)) := by
    filter_upwards [eventually_ge_atTop (max c 0 + 1)] with lam hlam
    have hlam_pos : 0 < lam := by linarith [le_max_right c 0]
    have hgt : c < lam := by linarith [le_max_left c 0]
    have hnum : |lam - c| = lam * (1 - c / lam) := by
      rw [abs_of_pos (sub_pos.mpr hgt)]
      field_simp
    have hsum : 1 + |lam| ^ p = lam ^ p * ((1 / lam) ^ p + 1) := by
      rw [abs_of_pos hlam_pos, Real.div_rpow zero_le_one hlam_pos.le p, Real.one_rpow]
      have hlp : lam ^ p ≠ 0 := (Real.rpow_pos_of_pos hlam_pos p).ne'
      field_simp
    have hfac : (1 + |lam| ^ p) ^ (1 / p) = lam * ((1 / lam) ^ p + 1) ^ (1 / p) := by
      have hr : 0 ≤ (1 / lam) ^ p + 1 :=
        add_nonneg (Real.rpow_nonneg (one_div_nonneg.mpr hlam_pos.le) p) zero_le_one
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg hlam_pos.le p) hr,
        ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [stdGenChordalDist_apply, hnum, hfac]
    have hc_ne : (1 + |c| ^ p) ^ (1 / p) ≠ 0 :=
      (Real.rpow_pos_of_pos (one_add_abs_rpow_pos p c) _).ne'
    have hr_ne : ((1 / lam) ^ p + 1) ^ (1 / p) ≠ 0 :=
      (Real.rpow_pos_of_pos
        (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (one_div_nonneg.mpr hlam_pos.le) p) one_pos)
        _).ne'
    field_simp
  rw [tendsto_congr' hev]
  have hc0 : Tendsto (fun lam : ℝ ↦ c / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv0 : Tendsto (fun lam : ℝ ↦ 1 / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum_t : Tendsto (fun lam : ℝ ↦ 1 - c / lam) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc0
  have hrpow0 : Tendsto (fun lam : ℝ ↦ (1 / lam) ^ p) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hcont.tendsto.comp hinv0
  have hden_lam : Tendsto (fun lam : ℝ ↦ ((1 / lam) ^ p + 1) ^ (1 / p)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 1 :=
      Real.continuousAt_rpow_const 1 (1 / p) (Or.inl one_ne_zero)
    have hadd : Tendsto (fun lam : ℝ ↦ (1 / lam) ^ p + 1) atTop (𝓝 1) := by
      simpa using hrpow0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [Function.comp_def] using hcont.tendsto.comp hadd
  have hden_t : Tendsto (fun lam : ℝ ↦ (1 + |c| ^ p) ^ (1 / p) * ((1 / lam) ^ p + 1) ^ (1 / p))
      atTop (𝓝 ((1 + |c| ^ p) ^ (1 / p))) := by
    simpa using tendsto_const_nhds.mul hden_lam
  have hdiv := hnum_t.div hden_t (Real.rpow_pos_of_pos (one_add_abs_rpow_pos p c) _).ne'
  have hlim : 1 / (1 + |c| ^ p) ^ (1 / p) = (1 + |c| ^ p) ^ (-(1 / p)) := by
    rw [one_div, Real.rpow_neg (one_add_abs_rpow_pos p c).le]
  rwa [hlim] at hdiv

/-- Left asymptotic limit (`DR.tex` line 1827 erratum): for `p > 0` and fixed `c : ℝ`,
`stdGenChordalDist p (c, λ) → (1 + |c| ^ p) ^ (-(1 / p))` as `λ → -∞`. -/
theorem tendsto_stdGenChordalDist_atBot {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ stdGenChordalDist p (c, lam)) atBot
      (𝓝 ((1 + |c| ^ p) ^ (-(1 / p)))) := by
  have heq : (fun lam : ℝ ↦ stdGenChordalDist p (c, lam)) =
      fun lam : ℝ ↦ stdGenChordalDist p (-c, -lam) := by
    ext lam
    exact (stdGenChordalDist_neg_neg p c lam).symm
  rw [heq, ← abs_neg c]
  exact (tendsto_stdGenChordalDist_atTop hp (-c)).comp tendsto_neg_atBot_atTop

/-- Erratum companion (`DR.tex` line 1827): for `p > 0` and `c ≠ 0`, the true asymptotic limit
`(1 + |c| ^ p) ^ (-(1 / p))` is strictly less than the value `1` printed in the paper. -/
theorem stdGenChordalDist_limit_lt_one {p c : ℝ} (hp : 0 < p) (hc : c ≠ 0) :
    (1 + |c| ^ p) ^ (-(1 / p)) < 1 := by
  have hcp : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
  have hbase : 1 < 1 + |c| ^ p := by linarith
  have hpow : 1 < (1 + |c| ^ p) ^ (1 / p) := Real.one_lt_rpow hbase (one_div_pos.mpr hp)
  rw [Real.rpow_neg (one_add_abs_rpow_pos p c).le]
  exact inv_lt_one_of_one_lt₀ hpow

/-- `stdGenChordalDist p` satisfies H4D (`HasEqualInfLimits`) for every `p > 0`. -/
theorem hasEqualInfLimits_stdGenChordalDist {p : ℝ} (hp : 0 < p) :
    HasEqualInfLimits (stdGenChordalDist p) := by
  rw [hasEqualInfLimits_iff]
  intro c
  exact ⟨(1 + |c| ^ p) ^ (-(1 / p)),
    tendsto_stdGenChordalDist_atBot hp c, tendsto_stdGenChordalDist_atTop hp c⟩

/-! ### Metric theorems for `stdGenChordalDist` and `genChordalDist` (`DR.tex:1816–1828`) -/

/-- `stdGenChordalDist p` is a distance on `ℝ` for every `1 ≤ p` (`DR.tex` lines 1823–1828),
proved by applying Theorem `t_5` (`isDistance_of_smooth_reparam`) with `h(x) = x ^ 3`. -/
theorem isDistance_stdGenChordalDist {p : ℝ} (hp : 1 ≤ p) : IsDistance (stdGenChordalDist p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnp : 2 < ((2 * 1 + 1 : ℕ) : ℝ) * p := by norm_num; linarith
  refine isDistance_of_smooth_reparam (Λ := {q : ℝ × ℝ | q.1 * q.2 = 0})
    (h := fun x : ℝ ↦ x ^ (2 * 1 + 1)) (fun _ hq ↦ contDiffAt_stdGenChordalDist p hq)
    subset_closure_compl_diagSet_sdiff_axes (strictMono_odd_pow 1) (surjective_odd_pow 1)
    (differentiable_odd_pow 1) (contDiffOn_stdGenChordalDist_oddPow hp0 hnp)
    (posDefOffDiag_stdGenChordalDist p) (isSymmetricDist_stdGenChordalDist p)
    (crossPartialNonnegOn_stdGenChordalDist hp)
    (Or.inr (Or.inr (hasEqualInfLimits_stdGenChordalDist hp0)))

/-- Degenerate case `β = 0` (`DR.tex` lines 1817, 1823 erratum): when `α > 0` and `β = 0`,
`genChordalDist α 0 p (x, y) = α ^ (-(2 / p)) * |y - x|`. -/
theorem genChordalDist_zero_right {α p : ℝ} (hα : 0 < α) (q : ℝ × ℝ) :
    genChordalDist α 0 p q = α ^ (-(2 / p)) * |q.2 - q.1| := by
  rw [genChordalDist_apply]
  simp only [zero_mul, add_zero]
  rw [← Real.rpow_add hα, show 1 / p + 1 / p = 2 / p by ring, div_eq_mul_inv,
    ← Real.rpow_neg hα.le, mul_comm]

/-- Rescaling identity (`DR.tex` line 1823): for `α > 0`, `β > 0`, and `p > 0`, setting
`g s = (β / α) ^ (1 / p) * s`,
`genChordalDist α β p (x, y) = (α * β) ^ (-(1 / p)) * stdGenChordalDist p (g x, g y)`. -/
theorem genChordalDist_eq_mul_stdGenChordalDist {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (q : ℝ × ℝ) :
    genChordalDist α β p q =
      (α * β) ^ (-(1 / p)) *
        stdGenChordalDist p ((β / α) ^ (1 / p) * q.1, (β / α) ^ (1 / p) * q.2) := by
  let r : ℝ := (β / α) ^ (1 / p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hβ hα) _
  have hr_p : r ^ p = β / α := by
    dsimp only [r]
    rw [← Real.rpow_mul (div_pos hβ hα).le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hnum : |r * q.2 - r * q.1| = r * |q.2 - q.1| := by
    rw [← mul_sub, abs_mul, abs_of_pos hr_pos]
  have hfac : ∀ t : ℝ, (1 + |r * t| ^ p) ^ (1 / p) =
      α ^ (-(1 / p)) * (α + β * |t| ^ p) ^ (1 / p) := fun t ↦ by
    have hsum : 1 + |r * t| ^ p = α⁻¹ * (α + β * |t| ^ p) := by
      rw [abs_mul, abs_of_pos hr_pos, Real.mul_rpow hr_pos.le (abs_nonneg t), hr_p]
      field_simp [hα.ne']
    have hsum_nonneg : 0 ≤ α + β * |t| ^ p :=
      add_nonneg hα.le (mul_nonneg hβ.le (Real.rpow_nonneg (abs_nonneg t) p))
    rw [hsum, Real.mul_rpow (inv_nonneg.mpr hα.le) hsum_nonneg,
      Real.inv_rpow hα.le, Real.rpow_neg hα.le]
  have hpref : (α * β) ^ (-(1 / p)) * r = α ^ (-(1 / p)) * α ^ (-(1 / p)) := by
    dsimp only [r]
    rw [Real.rpow_neg (mul_pos hα hβ).le, Real.mul_rpow hα.le hβ.le,
      Real.div_rpow hβ.le hα.le, Real.rpow_neg hα.le]
    have ha : α ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have hb : β ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    field_simp
  rw [genChordalDist_apply, stdGenChordalDist_apply]
  dsimp only
  rw [hnum, hfac q.1, hfac q.2]
  have hαn : α ^ (-(1 / p)) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have h1 : (α + β * |q.1| ^ p) ^ (1 / p) ≠ 0 :=
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hα
      (mul_nonneg hβ.le (Real.rpow_nonneg (abs_nonneg q.1) p))) _).ne'
  have h2 : (α + β * |q.2| ^ p) ^ (1 / p) ≠ 0 :=
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hα
      (mul_nonneg hβ.le (Real.rpow_nonneg (abs_nonneg q.2) p))) _).ne'
  calc |q.2 - q.1| / ((α + β * |q.1| ^ p) ^ (1 / p) * (α + β * |q.2| ^ p) ^ (1 / p))
      = (α ^ (-(1 / p)) * α ^ (-(1 / p))) * |q.2 - q.1| /
          ((α ^ (-(1 / p)) * (α + β * |q.1| ^ p) ^ (1 / p)) *
            (α ^ (-(1 / p)) * (α + β * |q.2| ^ p) ^ (1 / p))) := by field_simp
    _ = ((α * β) ^ (-(1 / p)) * r) * |q.2 - q.1| /
          ((α ^ (-(1 / p)) * (α + β * |q.1| ^ p) ^ (1 / p)) *
            (α ^ (-(1 / p)) * (α + β * |q.2| ^ p) ^ (1 / p))) := by rw [← hpref]
    _ = (α * β) ^ (-(1 / p)) * (r * |q.2 - q.1| /
          ((α ^ (-(1 / p)) * (α + β * |q.1| ^ p) ^ (1 / p)) *
            (α ^ (-(1 / p)) * (α + β * |q.2| ^ p) ^ (1 / p)))) := by ring

private theorem isDistance_const_mul {c : ℝ} (hc : 0 < c) {d : ℝ × ℝ → ℝ} (hd : IsDistance d) :
    IsDistance (fun q : ℝ × ℝ ↦ c * d q) := by
  rw [isDistance_iff]
  refine ⟨fun x y ↦ mul_nonneg hc.le (hd.nonneg x y), fun x y ↦ ?_,
    fun x y ↦ by rw [hd.symm x y], fun x y z ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hd.eq_zero_iff]
  · calc c * d (x, z)
        ≤ c * (d (x, y) + d (y, z)) := mul_le_mul_of_nonneg_left (hd.triangle x y z) hc.le
      _ = c * d (x, y) + c * d (y, z) := mul_add _ _ _

/-- Example 5.5 (`DR.tex` lines 1816–1829): for every `α > 0`, `β ≥ 0`, and `p ≥ 1`, the
generalized chordal metric `genChordalDist α β p` is a distance on `ℝ`. -/
theorem isDistance_genChordalDist {α β p : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hp : 1 ≤ p) :
    IsDistance (genChordalDist α β p) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hc : 0 < α ^ (-(2 / p)) := Real.rpow_pos_of_pos hα _
    have habs : IsDistance (fun q : ℝ × ℝ ↦ |q.2 - q.1|) := by
      rw [isDistance_iff]
      refine ⟨fun _ _ ↦ abs_nonneg _, fun x y ↦ ?_,
        fun x y ↦ abs_sub_comm _ _, fun x y z ↦ ?_⟩
      · dsimp only; rw [abs_eq_zero, sub_eq_zero, eq_comm]
      · dsimp only; linarith [abs_sub_le z y x]
    have heq : genChordalDist α 0 p = fun q : ℝ × ℝ ↦ α ^ (-(2 / p)) * |q.2 - q.1| :=
      funext (genChordalDist_zero_right hα)
    rw [heq]
    exact isDistance_const_mul hc habs
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    let g : ℝ → ℝ := fun s ↦ (β / α) ^ (1 / p) * s
    have hr_pos : 0 < (β / α) ^ (1 / p) := Real.rpow_pos_of_pos (div_pos hβ_pos hα) _
    have hg_bij : Function.Bijective g := by
      refine ⟨fun x y hxy ↦ mul_left_cancel₀ hr_pos.ne' hxy, fun y ↦ ?_⟩
      refine ⟨((β / α) ^ (1 / p))⁻¹ * y, ?_⟩
      dsimp only [g]
      field_simp [hr_pos.ne']
    have hd_comp : IsDistance (fun q : ℝ × ℝ ↦ stdGenChordalDist p (g q.1, g q.2)) :=
      (isDistance_comp_iff hg_bij).mp (isDistance_stdGenChordalDist hp)
    have hc : 0 < (α * β) ^ (-(1 / p)) := Real.rpow_pos_of_pos (mul_pos hα hβ_pos) _
    have heq : genChordalDist α β p =
        fun q : ℝ × ℝ ↦ (α * β) ^ (-(1 / p)) * stdGenChordalDist p (g q.1, g q.2) :=
      funext (genChordalDist_eq_mul_stdGenChordalDist hα hβ_pos hp0)
    rw [heq]
    exact isDistance_const_mul hc hd_comp

end Papers.arxiv_2305_13251

end
