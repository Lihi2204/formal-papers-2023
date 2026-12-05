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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_13251.SufficientCriteria
import Papers.arxiv_2305_13251.TranslationInvariant

/-!
# Basic Metric Examples: Concave Translation Invariant and Chordal Metrics

Formalization of Examples 5.1 and 5.4 of `arXiv:2305.13251v1` (`DR.tex` lines 1761–1768 and
1806–1814):

1. **Example 5.1 (Concave translation invariant metric)**: both arguments from the paper are
   formalized for a concave function `g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0` and `g x > 0` for
   `x > 0`:
   - without differentiability, proving `MonotoneOn g (Ici 0)` and subadditivity of `g` on `ℝ≥0`
     and applying Corollary `c1` (`isDistance_translationInvariant_monotone_iff`);
   - assuming `C²` regularity on `(0, ∞)`, proving the cross-partial identity
     `∂₁₂ d(x, y) = -g''(|y - x|) ≥ 0` off the diagonal together with H1, H2, and H4A, and
     applying Theorem `t_1` (`isDistance_of_monotoneAwayFromDiag`).
2. **Example 5.4 (Chordal metric)**: definition of `chordalDist`, verification of `C²` regularity
   off `Δ`, H1, H2, the exact cross-partial formula
   `∂₁₂ d(x, y) = 2 |x - y| / ((1 + x²)^(3/2) (1 + y²)^(3/2)) > 0`, and equal limits
   `2 / √(1 + c²)` at `±∞` (H4D and H4B), proving `IsDistance chordalDist` via Theorems `t_4`
   and `t_2`.

## Main declarations

- `monotoneOn_of_concaveOn_nonneg`, `subadditive_of_concaveOn_nonneg`,
  `monotoneOn_Ioi_of_concaveOn_nonneg`, `subadditive_of_concaveOn_Ioi_nonneg`: monotonicity and
  subadditivity on `[0, ∞)` and `(0, ∞)` for non-negative concave functions.
- `isTranslationInvariant_absSub`, `isDistance_concave_of_concaveOn`,
  `isDistance_concave_of_concaveOn_Ioi`: translation invariance and metric property via Corollary
  `c1` without differentiability.
- `second_deriv_nonpos_of_concaveOn`, `crossPartial12_absSub_eq`,
  `isDistance_concave_of_contDiffOn`, `concaveOn_div_one_add`, `contDiffOn_div_one_add`,
  `isDistance_div_one_add_absSub`: cross-partial formula, Theorem `t_1` criterion under `C²`
  regularity on `(0, ∞)`, and concrete witness `|y - x| / (1 + |y - x|)`.
- `chordalDist`, `chordalDist_def`, `chordalDist_apply`: the chordal distance on `ℝ`.
- `continuous_chordalDist`, `contDiffOn_chordalDist`, `posDefOffDiag_chordalDist`,
  `isSymmetricDist_chordalDist`, `crossPartial12_chordalDist`,
  `crossPartialNonnegOn_chordalDist`, `triangle_mid_chordalDist`: global continuity, `C²`
  regularity, H1–H3, and Lemma `lem3` witness for `chordalDist`.
- `tendsto_chordalDist_atTop`, `tendsto_chordalDist_atBot`, `hasEqualInfLimits_chordalDist`,
  `hasAsymptoticDiffBound_chordalDist`, `isDistance_chordalDist`: asymptotic limits (H4D/H4B)
  and metric property for `chordalDist` via Theorems `t_4` and `t_2`.

## Source correspondence

- `DR.tex` lines 1761–1768: Example 5.1 (Concave translation invariant metric).
- `DR.tex` lines 1806–1814: Example 5.4 (Chordal metric).

## Formalization Notes

None for Examples 5.1 and 5.4 (`DR.tex` lines 1761–1768 and 1806–1814).
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology
open scoped NNReal

/-! ### Example 5.1: Concave translation invariant metric (`DR.tex:1761–1768`) -/

/-- A non-negative concave function on `[0, ∞)` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_of_concaveOn_nonneg {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici 0) g) (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x) :
    MonotoneOn g (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  by_contra hnot
  have hlt_g : g b < g a := lt_of_not_ge hnot
  have hga_gb : 0 < g a - g b := sub_pos.mpr hlt_g
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hpos_m : 0 < max (g b) 0 + 1 := by positivity
  let t : ℝ := b + (b - a) * (max (g b) 0 + 1) / (g a - g b)
  have hbt : b < t := by
    dsimp [t]
    linarith [div_pos (mul_pos hba hpos_m) hga_gb]
  have ht : t ∈ Ici (0 : ℝ) := mem_Ici.mpr ((mem_Ici.mp hb).trans hbt.le)
  have hta : 0 < t - a := by linarith
  have htb : 0 < t - b := by linarith
  let α : ℝ := (t - b) / (t - a)
  let β : ℝ := (b - a) / (t - a)
  have hα : 0 ≤ α := div_nonneg htb.le hta.le
  have hβ : 0 ≤ β := div_nonneg hba.le hta.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, sub_add_sub_cancel, div_self hta.ne']
  have hcomb : α • a + β • t = b := by
    change α * a + β * t = b
    dsimp [α, β]
    field_simp [hta.ne']
    ring
  have hconc := hg_conc.2 ha ht hα hβ hαβ
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have hmul : (t - b) * g a + (b - a) * g t ≤ (t - a) * g b := by
    have h1 : (t - a) * (α * g a + β * g t) ≤ (t - a) * g b :=
      mul_le_mul_of_nonneg_left hconc hta.le
    dsimp [α, β] at h1
    have h2 : (t - a) * ((t - b) / (t - a) * g a + (b - a) / (t - a) * g t) =
        (t - b) * g a + (b - a) * g t := by
      field_simp [hta.ne']
    linarith [h1, h2]
  have htb_eq : (t - b) * (g a - g b) = (b - a) * (max (g b) 0 + 1) := by
    dsimp [t]
    have hsub : b + (b - a) * (max (g b) 0 + 1) / (g a - g b) - b =
        (b - a) * (max (g b) 0 + 1) / (g a - g b) := by ring
    rw [hsub, div_mul_cancel₀ _ hga_gb.ne']
  have hgt_neg : (b - a) * g t < 0 := by
    have hgb_lt : g b < max (g b) 0 + 1 := (le_max_left (g b) 0).trans_lt (lt_add_one _)
    have hrhs : (b - a) * g b - (b - a) * (max (g b) 0 + 1) < 0 := by nlinarith
    linarith [hmul, htb_eq, hrhs]
  have hgt_nonneg : 0 ≤ (b - a) * g t := mul_nonneg hba.le (hg_nonneg t (mem_Ici.mp ht))
  linarith

/-- A concave function on `[0, ∞)` with `0 ≤ g 0` is subadditive on `ℝ≥0`. -/
theorem subadditive_of_concaveOn_nonneg {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici 0) g) (hg0 : 0 ≤ g 0) :
    Subadditive (fun x : ℝ≥0 ↦ g x) := by
  intro x y
  dsimp only
  by_cases hs : (x : ℝ) + (y : ℝ) = 0
  · have hx0 : (x : ℝ) = 0 := by linarith [NNReal.coe_nonneg x, NNReal.coe_nonneg y]
    have hy0 : (y : ℝ) = 0 := by linarith [NNReal.coe_nonneg x, NNReal.coe_nonneg y]
    rw [NNReal.coe_add, hs, hx0, hy0]
    linarith
  have hs_pos : 0 < (x : ℝ) + (y : ℝ) :=
    lt_of_le_of_ne (add_nonneg (NNReal.coe_nonneg x) (NNReal.coe_nonneg y)) (Ne.symm hs)
  let s : ℝ := (x : ℝ) + (y : ℝ)
  have hs_mem : s ∈ Ici (0 : ℝ) := mem_Ici.mpr hs_pos.le
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  let a : ℝ := (x : ℝ) / s
  let b : ℝ := (y : ℝ) / s
  have ha0 : 0 ≤ a := div_nonneg (NNReal.coe_nonneg x) hs_pos.le
  have hb0 : 0 ≤ b := div_nonneg (NNReal.coe_nonneg y) hs_pos.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self hs_pos.ne']
  have hba : b + a = 1 := by rw [add_comm, hab]
  have hx_comb : b • (0 : ℝ) + a • s = (x : ℝ) := by
    dsimp [a, s]
    simp only [mul_zero, zero_add]
    exact div_mul_cancel₀ (x : ℝ) hs_pos.ne'
  have hy_comb : a • (0 : ℝ) + b • s = (y : ℝ) := by
    dsimp [b, s]
    simp only [mul_zero, zero_add]
    exact div_mul_cancel₀ (y : ℝ) hs_pos.ne'
  have hcx := hg_conc.2 h0_mem hs_mem hb0 ha0 hba
  have hcy := hg_conc.2 h0_mem hs_mem ha0 hb0 hab
  rw [hx_comb] at hcx
  rw [hy_comb] at hcy
  simp only [smul_eq_mul] at hcx hcy
  have hsum : (a + b) * g 0 + (a + b) * g s ≤ g x + g y := by linarith
  rw [hab, one_mul, one_mul] at hsum
  rw [NNReal.coe_add]
  linarith

/-- Any function of the form `(x, y) ↦ g |y - x|` is translation invariant. -/
theorem isTranslationInvariant_absSub (g : ℝ → ℝ) :
    IsTranslationInvariant (fun p : ℝ × ℝ ↦ g |p.2 - p.1|) :=
  (isTranslationInvariant_iff _).2 fun x y z ↦ by simp [add_sub_add_right_eq_sub]

/-- If `g : ℝ → ℝ` is concave on `[0, ∞)` with `g 0 = 0` and `g x > 0` for `x > 0`, then
`(x, y) ↦ g |y - x|` is a distance on `ℝ` (without differentiability assumptions). -/
theorem isDistance_concave_of_concaveOn {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici 0) g) (hg0 : g 0 = 0) (hgpos : ∀ x > 0, 0 < g x) :
    IsDistance (fun p : ℝ × ℝ ↦ g |p.2 - p.1|) := by
  have hg_nonneg : ∀ x ≥ 0, 0 ≤ g x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact hg0.ge
    · exact (hgpos x hpos).le
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_concaveOn_nonneg hg_conc hg_nonneg
  have hsub : Subadditive (fun x : ℝ≥0 ↦ g x) :=
    subadditive_of_concaveOn_nonneg hg_conc hg0.ge
  have hres := (isDistance_translationInvariant_monotone_iff
    (fun p : ℝ × ℝ ↦ g |p.2 - p.1|)).2
  refine (hres ⟨fun x : ℝ≥0 ↦ g x, hsub, fun x y hxy ↦ ?_, ?_, fun x hx ↦ ?_,
    fun x y ↦ ?_⟩).2.1
  · exact hmono (mem_Ici.mpr (NNReal.coe_nonneg x)) (mem_Ici.mpr (NNReal.coe_nonneg y))
      (NNReal.coe_le_coe.2 hxy)
  · simpa using hg0
  · exact hgpos x (NNReal.coe_pos.2 hx)
  · dsimp only
    rw [coe_nnNorm, Real.norm_eq_abs]

/-- A non-negative concave function on `(0, ∞)` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_Ioi_of_concaveOn_nonneg {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ioi 0) g) (hg_nonneg : ∀ x > 0, 0 ≤ g x) :
    MonotoneOn g (Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  by_contra hnot
  have hga_gb : 0 < g a - g b := sub_pos.mpr (lt_of_not_ge hnot)
  have hba : 0 < b - a := sub_pos.mpr hlt
  let t : ℝ := b + (b - a) * (max (g b) 0 + 1) / (g a - g b)
  have hbt : b < t := by
    dsimp [t]; linarith [div_pos (mul_pos hba (by positivity : 0 < max (g b) 0 + 1)) hga_gb]
  have ht : t ∈ Ioi (0 : ℝ) := mem_Ioi.mpr ((mem_Ioi.mp hb).trans hbt)
  have hta : 0 < t - a := by linarith
  have hconc := hg_conc.2 ha ht (div_nonneg (sub_pos.mpr hbt).le hta.le)
    (div_nonneg hba.le hta.le) (by rw [← add_div, sub_add_sub_cancel, div_self hta.ne'])
  rw [show ((t - b) / (t - a)) • a + ((b - a) / (t - a)) • t = b by
    simp only [smul_eq_mul]; field_simp [hta.ne']; ring, smul_eq_mul, smul_eq_mul] at hconc
  have h1 := mul_le_mul_of_nonneg_left hconc hta.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hta.ne', ← mul_assoc,
    mul_div_cancel₀ _ hta.ne'] at h1
  have htb_eq : (t - b) * (g a - g b) = (b - a) * (max (g b) 0 + 1) := by
    dsimp [t]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hga_gb.ne']
  have hgb_lt : g b < max (g b) 0 + 1 := (le_max_left (g b) 0).trans_lt (lt_add_one _)
  have hgt_nonneg : 0 ≤ (b - a) * g t := mul_nonneg hba.le (hg_nonneg t (mem_Ioi.mp ht))
  nlinarith

/-- A non-negative concave function on `(0, ∞)` vanishing at `0` is subadditive on `ℝ≥0`. -/
theorem subadditive_of_concaveOn_Ioi_nonneg {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ioi 0) g) (hg0 : g 0 = 0) (hg_nonneg : ∀ x > 0, 0 ≤ g x) :
    Subadditive (fun x : ℝ≥0 ↦ g x) := by
  have hray : ∀ {u v : ℝ}, 0 < u → u < v → (u / v) * g v ≤ g u := by
    intro u v hu huv
    have hv : 0 < v := hu.trans huv
    have hcont : ContinuousAt (fun ε : ℝ ↦ ((u - ε) / (v - ε)) * g v) 0 :=
      ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hv.ne')).mul continuousAt_const
    have htend : Tendsto (fun ε : ℝ ↦ ((u - ε) / (v - ε)) * g v) (𝓝[>] 0)
        (𝓝 ((u / v) * g v)) := by
      simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
    have hεv : 0 < v - ε := sub_pos.mpr (hε.2.trans huv)
    have hα : 0 ≤ (v - u) / (v - ε) := div_nonneg (sub_pos.mpr huv).le hεv.le
    have hconc := hg_conc.2 (mem_Ioi.mpr hε.1) (mem_Ioi.mpr hv) hα
      (div_nonneg (sub_pos.mpr hε.2).le hεv.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hεv.ne'])
    rw [show ((v - u) / (v - ε)) • ε + ((u - ε) / (v - ε)) • v = u by
      simp only [smul_eq_mul]; field_simp [hεv.ne']; ring, smul_eq_mul, smul_eq_mul] at hconc
    linarith [mul_nonneg hα (hg_nonneg ε hε.1)]
  intro x y
  by_cases hx : x = 0
  · subst hx; simp [hg0]
  by_cases hy : y = 0
  · subst hy; simp [hg0]
  have hx' : (0 : ℝ) < x := NNReal.coe_pos.2 (pos_iff_ne_zero.mpr hx)
  have hy' : (0 : ℝ) < y := NNReal.coe_pos.2 (pos_iff_ne_zero.mpr hy)
  have hs' : (0 : ℝ) < (x : ℝ) + y := add_pos hx' hy'
  dsimp only; rw [NNReal.coe_add]
  linarith [hray hx' (lt_add_of_pos_right (x : ℝ) hy'),
    hray hy' (lt_add_of_pos_left (y : ℝ) hx'),
    show (x : ℝ) / ((x : ℝ) + y) * g (x + y) + y / ((x : ℝ) + y) * g (x + y) =
      g (x + y) by rw [← add_mul, ← add_div, div_self hs'.ne', one_mul]]

/-- If `g : ℝ → ℝ` is concave on `(0, ∞)` with `g 0 = 0` and `g x > 0` for `x > 0`, then
`(x, y) ↦ g |y - x|` is a distance on `ℝ`. -/
theorem isDistance_concave_of_concaveOn_Ioi {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ioi 0) g) (hg0 : g 0 = 0) (hgpos : ∀ x > 0, 0 < g x) :
    IsDistance (fun p : ℝ × ℝ ↦ g |p.2 - p.1|) := by
  have hg_nonneg : ∀ x > 0, 0 ≤ g x := fun x hx ↦ (hgpos x hx).le
  refine ((isDistance_translationInvariant_monotone_iff
    (fun p : ℝ × ℝ ↦ g |p.2 - p.1|)).2 ⟨fun x : ℝ≥0 ↦ g x,
    subadditive_of_concaveOn_Ioi_nonneg hg_conc hg0 hg_nonneg, fun x y hxy ↦ ?_,
    by simpa using hg0, fun x hx ↦ hgpos x (NNReal.coe_pos.2 hx),
    fun x y ↦ by dsimp only; rw [coe_nnNorm, Real.norm_eq_abs]⟩).2.1
  by_cases hx : x = 0
  · subst hx; by_cases hy : y = 0
    · subst hy; rfl
    · simpa [hg0] using hg_nonneg y (NNReal.coe_pos.2 (pos_iff_ne_zero.mpr hy))
  · have hx' : 0 < x := pos_iff_ne_zero.mpr hx
    exact monotoneOn_Ioi_of_concaveOn_nonneg hg_conc hg_nonneg
      (mem_Ioi.mpr (NNReal.coe_pos.2 hx'))
      (mem_Ioi.mpr (NNReal.coe_pos.2 (hx'.trans_le hxy))) (NNReal.coe_le_coe.2 hxy)

private theorem contDiffAt_one_deriv {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 1 (deriv g) x := by
  have hfd : ContDiffAt ℝ 1 (fun y : ℝ ↦ fderiv ℝ g y 1) x :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually (by decide)] with y hy
  have hdiff : DifferentiableAt ℝ g y := hy.differentiableAt (by norm_num)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv

/-- If `g : ℝ → ℝ` is concave on `[0, ∞)` and `C²` on `(0, ∞)`, then `g''(x) ≤ 0` for all
`x > 0`. -/
theorem second_deriv_nonpos_of_concaveOn {g : ℝ → ℝ}
    (hg_diff : ContDiffOn ℝ 2 g (Ioi 0)) (hg_conc : ConcaveOn ℝ (Ici 0) g) :
    ∀ x > 0, deriv (deriv g) x ≤ 0 := by
  intro x hx
  have hg_conc' : ConcaveOn ℝ (Ioi 0) g := hg_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hconv : ConvexOn ℝ (Ioi 0) (-g) := hg_conc'.neg
  have hdiff_all : ∀ y ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (-g) y := fun y hy ↦
    ((hg_diff.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).neg
  have hmono : MonotoneOn (deriv (-g)) (Ioi 0) := hconv.monotoneOn_deriv hdiff_all
  have hderiv_neg : deriv (-g) = fun y ↦ -deriv g y := funext fun y ↦ deriv.fun_neg
  rw [hderiv_neg] at hmono
  have hx_at : ContDiffAt ℝ 2 g x := hg_diff.contDiffAt (isOpen_Ioi.mem_nhds hx)
  have hdiff2 : DifferentiableAt ℝ (deriv g) x :=
    (contDiffAt_one_deriv hx_at).differentiableAt (by norm_num)
  have htend : Tendsto (fun h : ℝ ↦ (-deriv g (x + h) - -deriv g x) / h) (𝓝[>] 0)
      (𝓝 (-deriv (deriv g) x)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ -deriv g y) (-deriv (deriv g) x) x :=
      hdiff2.hasDerivAt.neg
    have hd' := hasDerivAt_iff_tendsto_slope.mp hd
    have hcomp : Tendsto (fun h : ℝ ↦ x + h) (𝓝[>] 0) (𝓝[≠] x) := by
      rw [tendsto_nhdsWithin_iff]
      have hcont : ContinuousAt (fun h : ℝ ↦ x + h) 0 := continuousAt_const.add continuousAt_id
      refine ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact ne_of_gt (lt_add_of_pos_right x (mem_Ioi.mp hh))
    have hlim := hd'.comp hcomp
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := (mem_Ioi.mp hh).ne'
    simp [slope, vsub_eq_sub, add_sub_cancel_left, div_eq_inv_mul]
  have hnonneg : 0 ≤ -deriv (deriv g) x := by
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := mem_Ioi.mp hh
    have hle : -deriv g x ≤ -deriv g (x + h) :=
      hmono hx (mem_Ioi.mpr (add_pos hx hh_pos)) (by linarith)
    exact div_nonneg (sub_nonneg.mpr hle) hh_pos.le
  linarith

/-- If `g : ℝ → ℝ` is `C²` on `(0, ∞)`, then `(x, y) ↦ g |y - x|` is `C²` off the diagonal `Δ`.
-/
theorem contDiffOn_absSub {g : ℝ → ℝ} (hg_diff : ContDiffOn ℝ 2 g (Ioi 0)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ g |p.2 - p.1|) diagSetᶜ := by
  intro p hp
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp) with hlt | hgt
  · have hg_at : ContDiffAt ℝ 2 g (p.2 - p.1) :=
      hg_diff.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))
    have hcomp : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ g (q.2 - q.1)) p :=
      hg_at.comp p (contDiff_snd.sub contDiff_fst).contDiffAt
    refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with q hq
    rw [abs_of_pos (sub_pos.mpr hq)]
  · have hg_at : ContDiffAt ℝ 2 g (p.1 - p.2) :=
      hg_diff.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt))
    have hcomp : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ g (q.1 - q.2)) p :=
      hg_at.comp p (contDiff_fst.sub contDiff_snd).contDiffAt
    refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with q hq
    rw [abs_of_neg (sub_neg.mpr hq), neg_sub]

/-- For `g` that is `C²` on `(0, ∞)` and `x ≠ y`, the cross-partial derivative of
`(x, y) ↦ g |y - x|` equals `-g''(|y - x|)`. -/
theorem crossPartial12_absSub_eq {g : ℝ → ℝ} (hg_diff : ContDiffOn ℝ 2 g (Ioi 0))
    {x y : ℝ} (hxy : x ≠ y) :
    crossPartial12 (fun p : ℝ × ℝ ↦ g |p.2 - p.1|) (x, y) = -deriv (deriv g) |y - x| := by
  let d : ℝ × ℝ → ℝ := fun p ↦ g |p.2 - p.1|
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hp1_eq : ∀ u v : ℝ, u < v → partial1 d (u, v) = -deriv g (v - u) := by
      intro u v huv
      have hslice : (fun s : ℝ ↦ d (s, v)) =ᶠ[𝓝 u] (fun s : ℝ ↦ g (v - s)) := by
        filter_upwards [Iio_mem_nhds huv] with s hs
        dsimp [d]
        rw [abs_of_pos (sub_pos.mpr hs)]
      have hg_at : ContDiffAt ℝ 2 g (v - u) :=
        hg_diff.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr huv))
      have hd1 : HasDerivAt g (deriv g (v - u)) (v - u) :=
        (hg_at.differentiableAt (by norm_num)).hasDerivAt
      have hsub : HasDerivAt (fun s : ℝ ↦ v - s) (-1) u := (hasDerivAt_id' u).const_sub v
      have hcomp : HasDerivAt (fun s : ℝ ↦ g (v - s)) (deriv g (v - u) * (-1)) u :=
        hd1.comp u hsub
      rw [partial1_def, hslice.deriv_eq, hcomp.deriv]
      ring
    have hslice2 : (fun t : ℝ ↦ partial1 d (x, t)) =ᶠ[𝓝 y] (fun t : ℝ ↦ -deriv g (t - x)) := by
      filter_upwards [Ioi_mem_nhds hlt] with t ht
      exact hp1_eq x t ht
    have hg_at : ContDiffAt ℝ 2 g (y - x) :=
      hg_diff.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))
    have hd2 : HasDerivAt (deriv g) (deriv (deriv g) (y - x)) (y - x) :=
      ((contDiffAt_one_deriv hg_at).differentiableAt (by norm_num)).hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ t - x) 1 y := (hasDerivAt_id' y).sub_const x
    have hcomp : HasDerivAt (fun t : ℝ ↦ -deriv g (t - x))
        (-(deriv (deriv g) (y - x) * 1)) y := by
      simpa [Function.comp_def] using (hd2.comp y hsub).fun_neg
    rw [crossPartial12_def, partial2_def, hslice2.deriv_eq, hcomp.deriv,
      abs_of_pos (sub_pos.mpr hlt)]
    ring
  · have hp1_eq : ∀ u v : ℝ, v < u → partial1 d (u, v) = deriv g (u - v) := by
      intro u v hvu
      have hslice : (fun s : ℝ ↦ d (s, v)) =ᶠ[𝓝 u] (fun s : ℝ ↦ g (s - v)) := by
        filter_upwards [Ioi_mem_nhds hvu] with s hs
        dsimp [d]
        rw [abs_of_neg (sub_neg.mpr hs), neg_sub]
      have hg_at : ContDiffAt ℝ 2 g (u - v) :=
        hg_diff.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hvu))
      have hd1 : HasDerivAt g (deriv g (u - v)) (u - v) :=
        (hg_at.differentiableAt (by norm_num)).hasDerivAt
      have hsub : HasDerivAt (fun s : ℝ ↦ s - v) 1 u := (hasDerivAt_id' u).sub_const v
      have hcomp : HasDerivAt (fun s : ℝ ↦ g (s - v)) (deriv g (u - v) * 1) u :=
        hd1.comp u hsub
      rw [partial1_def, hslice.deriv_eq, hcomp.deriv, mul_one]
    have hslice2 : (fun t : ℝ ↦ partial1 d (x, t)) =ᶠ[𝓝 y] (fun t : ℝ ↦ deriv g (x - t)) := by
      filter_upwards [Iio_mem_nhds hgt] with t ht
      exact hp1_eq x t ht
    have hg_at : ContDiffAt ℝ 2 g (x - y) :=
      hg_diff.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt))
    have hd2 : HasDerivAt (deriv g) (deriv (deriv g) (x - y)) (x - y) :=
      ((contDiffAt_one_deriv hg_at).differentiableAt (by norm_num)).hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := (hasDerivAt_id' y).const_sub x
    have hcomp : HasDerivAt (fun t : ℝ ↦ deriv g (x - t))
        (deriv (deriv g) (x - y) * (-1)) y :=
      hd2.comp y hsub
    rw [crossPartial12_def, partial2_def, hslice2.deriv_eq, hcomp.deriv,
      abs_of_neg (sub_neg.mpr hgt), neg_sub]
    ring

/-- If `g : ℝ → ℝ` is `C²` on `(0, ∞)` and concave on `[0, ∞)` with `g 0 = 0` and `g x > 0` for
`x > 0`, then `(x, y) ↦ g |y - x|` is a distance on `ℝ` via the off-diagonal cross-partial
monotonicity criterion. -/
theorem isDistance_concave_of_contDiffOn {g : ℝ → ℝ}
    (hg_diff : ContDiffOn ℝ 2 g (Ioi 0)) (hg_conc : ConcaveOn ℝ (Ici 0) g)
    (hg0 : g 0 = 0) (hgpos : ∀ x > 0, 0 < g x) :
    IsDistance (fun p : ℝ × ℝ ↦ g |p.2 - p.1|) := by
  let d : ℝ × ℝ → ℝ := fun p ↦ g |p.2 - p.1|
  have hg_nonneg : ∀ x ≥ 0, 0 ≤ g x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact hg0.ge
    · exact (hgpos x hpos).le
  have hmono_g : MonotoneOn g (Ici 0) := monotoneOn_of_concaveOn_nonneg hg_conc hg_nonneg
  have hpos : PosDefOffDiag d := (posDefOffDiag_iff d).mpr
    ⟨fun x y hne ↦ hgpos |y - x| (abs_pos.mpr (sub_ne_zero.mpr hne.symm)),
     fun x ↦ by dsimp [d]; rw [sub_self, abs_zero, hg0]⟩
  have hsymm : IsSymmetricDist d := (isSymmetricDist_iff d).mpr fun x y ↦ by
    dsimp [d]; rw [abs_sub_comm]
  have hcross : CrossPartialNonnegOn d diagSetᶜ := (crossPartialNonnegOn_iff d diagSetᶜ).mpr
    fun ⟨x, y⟩ hp ↦ by
      have hne : x ≠ y := mem_compl_diagSet.mp hp
      rw [crossPartial12_absSub_eq hg_diff hne]
      exact neg_nonneg.mpr
        (second_deriv_nonpos_of_concaveOn hg_diff hg_conc |y - x|
          (abs_pos.mpr (sub_ne_zero.mpr hne.symm)))
  have hmono_d : MonotoneAwayFromDiag d := (monotoneAwayFromDiag_iff d).mpr fun a ↦ by
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · dsimp [d]
      rw [abs_of_pos (sub_pos.mpr (mem_Iio.mp hy)), abs_of_pos (sub_pos.mpr (mem_Iio.mp hx))]
      exact hmono_g (mem_Ici.mpr (sub_nonneg.mpr (mem_Iio.mp hy).le))
        (mem_Ici.mpr (sub_nonneg.mpr (mem_Iio.mp hx).le)) (by linarith)
    · dsimp [d]
      rw [abs_of_neg (sub_neg.mpr (mem_Ioi.mp hx)), neg_sub,
        abs_of_neg (sub_neg.mpr (mem_Ioi.mp hy)), neg_sub]
      exact hmono_g (mem_Ici.mpr (sub_nonneg.mpr (mem_Ioi.mp hx).le))
        (mem_Ici.mpr (sub_nonneg.mpr (mem_Ioi.mp hy).le)) (by linarith)
  exact isDistance_of_monotoneAwayFromDiag (contDiffOn_absSub hg_diff) hpos hsymm hcross hmono_d

/-- `x ↦ x / (1 + x)` is concave on `[0, ∞)`. -/
theorem concaveOn_div_one_add : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x / (1 + x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx1 : 0 < 1 + x := by linarith [mem_Ici.mp hx]
  have hy1 : 0 < 1 + y := by linarith [mem_Ici.mp hy]
  have hz1 : 0 < 1 + (a * x + b * y) := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
  rw [← sub_nonneg, show (a * x + b * y) / (1 + (a * x + b * y)) -
      (a * (x / (1 + x)) + b * (y / (1 + y))) = a * b * (x - y) ^ 2 /
        ((1 + (a * x + b * y)) * (1 + x) * (1 + y)) from by
    field_simp; rw [show b = 1 - a by linarith]; ring]
  positivity

/-- `x ↦ x / (1 + x)` is `C²` on `(0, ∞)`. -/
theorem contDiffOn_div_one_add : ContDiffOn ℝ 2 (fun x : ℝ ↦ x / (1 + x)) (Ioi 0) :=
  contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun _ hx ↦ by linarith [mem_Ioi.mp hx]

/-- Non-vacuity witness for Example 5.1 (`isDistance_concave_of_contDiffOn`):
`(x, y) ↦ |y - x| / (1 + |y - x|)` is a distance on `ℝ`. -/
theorem isDistance_div_one_add_absSub :
    IsDistance (fun p : ℝ × ℝ ↦ |p.2 - p.1| / (1 + |p.2 - p.1|)) :=
  isDistance_concave_of_contDiffOn contDiffOn_div_one_add concaveOn_div_one_add (by norm_num)
    fun _ hx ↦ div_pos hx (by linarith)

/-! ### Example 5.4: Chordal metric (`DR.tex:1806–1814`) -/

/-- The chordal metric candidate on `ℝ`: `2 * |y - x| / (√(1 + x²) * √(1 + y²))`. -/
noncomputable def chordalDist (p : ℝ × ℝ) : ℝ :=
  2 * |p.2 - p.1| / (√(1 + p.1 ^ 2) * √(1 + p.2 ^ 2))

/-- Function-level formula for `chordalDist`. -/
theorem chordalDist_def :
    chordalDist = fun p : ℝ × ℝ ↦ 2 * |p.2 - p.1| / (√(1 + p.1 ^ 2) * √(1 + p.2 ^ 2)) := by
  rfl

/-- Evaluation formula for `chordalDist`. -/
@[simp]
theorem chordalDist_apply (p : ℝ × ℝ) :
    chordalDist p = 2 * |p.2 - p.1| / (√(1 + p.1 ^ 2) * √(1 + p.2 ^ 2)) := by
  rfl

private noncomputable def signedChordal (p : ℝ × ℝ) : ℝ :=
  2 * (p.2 - p.1) / (√(1 + p.1 ^ 2) * √(1 + p.2 ^ 2))

private theorem sqrt_one_add_sq_pos (t : ℝ) : 0 < √(1 + t ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private theorem chordalDenom_pos (x y : ℝ) : 0 < √(1 + x ^ 2) * √(1 + y ^ 2) :=
  mul_pos (sqrt_one_add_sq_pos x) (sqrt_one_add_sq_pos y)

private theorem contDiff_signedChordal : ContDiff ℝ 2 signedChordal := by
  have hsq : ContDiff ℝ 2 (fun t : ℝ ↦ √(1 + t ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity
  exact (contDiff_const.mul (contDiff_snd.sub contDiff_fst)).div
    ((hsq.comp contDiff_fst).mul (hsq.comp contDiff_snd))
    fun p ↦ (chordalDenom_pos p.1 p.2).ne'

private theorem chordalDist_eventuallyEq_upper {p : ℝ × ℝ} (hp : p.1 < p.2) :
    chordalDist =ᶠ[𝓝 p] signedChordal := by
  filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hp] with q hq
  rw [chordalDist_apply, signedChordal, abs_of_pos (sub_pos.mpr hq)]

private theorem chordalDist_eventuallyEq_lower {p : ℝ × ℝ} (hp : p.2 < p.1) :
    chordalDist =ᶠ[𝓝 p] -signedChordal := by
  filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hp] with q hq
  rw [chordalDist_apply, Pi.neg_apply, signedChordal, abs_of_neg (sub_neg.mpr hq),
    mul_neg, neg_div]

/-- `chordalDist` is `C²` off the diagonal `Δ`. -/
theorem contDiffOn_chordalDist : ContDiffOn ℝ 2 chordalDist diagSetᶜ := by
  intro p hp
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp) with hlt | hgt
  · exact (contDiff_signedChordal.contDiffAt.congr_of_eventuallyEq
      (chordalDist_eventuallyEq_upper hlt)).contDiffWithinAt
  · exact (contDiff_signedChordal.neg.contDiffAt.congr_of_eventuallyEq
      (chordalDist_eventuallyEq_lower hgt)).contDiffWithinAt

/-- `chordalDist` is continuous on `ℝ × ℝ` (continuity hypothesis of Lemma `lem3`). -/
theorem continuous_chordalDist : Continuous chordalDist := by
  rw [chordalDist_def]
  exact (continuous_const.mul (continuous_snd.sub continuous_fst).abs).div
    (((continuous_const.add (continuous_fst.pow 2)).sqrt).mul
      ((continuous_const.add (continuous_snd.pow 2)).sqrt))
    fun p ↦ (chordalDenom_pos p.1 p.2).ne'

/-- `chordalDist` satisfies H1 (`PosDefOffDiag`). -/
theorem posDefOffDiag_chordalDist : PosDefOffDiag chordalDist := by
  rw [posDefOffDiag_iff]
  refine ⟨fun x y hne ↦ ?_, fun x ↦ by simp⟩
  rw [chordalDist_apply]
  exact div_pos (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne.symm)))
    (chordalDenom_pos x y)

/-- `chordalDist` satisfies H2 (`IsSymmetricDist`). -/
theorem isSymmetricDist_chordalDist : IsSymmetricDist chordalDist := by
  rw [isSymmetricDist_iff]
  intro x y
  rw [chordalDist_apply, chordalDist_apply, abs_sub_comm, mul_comm (√(1 + x ^ 2))]

private theorem hasDerivAt_sqrt_one_add_sq' (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) (t / √(1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h2 := h1.sqrt (by positivity)
  have heq : (2 * t) / (2 * √(1 + t ^ 2)) = t / √(1 + t ^ 2) := by
    have hs := (sqrt_one_add_sq_pos t).ne'
    field_simp
  rwa [heq] at h2

private theorem partial1_signedChordal (x y : ℝ) :
    partial1 signedChordal (x, y) =
      -2 * (1 + x * y) / (√(1 + x ^ 2) ^ 3 * √(1 + y ^ 2)) := by
  rw [partial1_def]
  have hsx : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hsy : √(1 + y ^ 2) ≠ 0 := (sqrt_one_add_sq_pos y).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * (y - u)) (-2) x := by
    simpa using ((hasDerivAt_id' x).const_sub y).const_mul 2
  have hden : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2) * √(1 + y ^ 2))
      (x / √(1 + x ^ 2) * √(1 + y ^ 2)) x :=
    (hasDerivAt_sqrt_one_add_sq' x).mul_const (√(1 + y ^ 2))
  have hq := hnum.fun_div hden (chordalDenom_pos x y).ne'
  simp only [signedChordal]
  rw [hq.deriv]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem crossPartial12_signedChordal (x y : ℝ) :
    crossPartial12 signedChordal (x, y) =
      2 * (y - x) / (√(1 + x ^ 2) ^ 3 * √(1 + y ^ 2) ^ 3) := by
  rw [crossPartial12_def, partial2_def]
  have heq : (fun t : ℝ ↦ partial1 signedChordal (x, t)) =
      fun t : ℝ ↦ -2 * (1 + x * t) / (√(1 + x ^ 2) ^ 3 * √(1 + t ^ 2)) := by
    ext t
    exact partial1_signedChordal x t
  rw [heq]
  have hsx : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hsy : √(1 + y ^ 2) ≠ 0 := (sqrt_one_add_sq_pos y).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ -2 * (1 + x * t)) (-2 * x) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + x * t) x y := by
      simpa using ((hasDerivAt_id' y).const_mul x).const_add 1
    simpa [mul_assoc] using h1.const_mul (-2)
  have hden : HasDerivAt (fun t : ℝ ↦ √(1 + x ^ 2) ^ 3 * √(1 + t ^ 2))
      (√(1 + x ^ 2) ^ 3 * (y / √(1 + y ^ 2))) y :=
    (hasDerivAt_sqrt_one_add_sq' y).const_mul (√(1 + x ^ 2) ^ 3)
  have hden_ne : √(1 + x ^ 2) ^ 3 * √(1 + y ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hsx) hsy
  have hq := hnum.fun_div hden hden_ne
  rw [hq.deriv]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem partial1_chordalDist_of_lt {x y : ℝ} (h : x < y) :
    partial1 chordalDist (x, y) = partial1 signedChordal (x, y) := by
  have hslice : (fun u ↦ chordalDist (u, y)) =ᶠ[𝓝 x] (fun u ↦ signedChordal (u, y)) :=
    (chordalDist_eventuallyEq_upper h).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  rw [partial1_def, partial1_def, hslice.deriv_eq]

private theorem partial1_chordalDist_of_gt {x y : ℝ} (h : y < x) :
    partial1 chordalDist (x, y) = -partial1 signedChordal (x, y) := by
  have hslice : (fun u ↦ chordalDist (u, y)) =ᶠ[𝓝 x] (fun u ↦ -signedChordal (u, y)) :=
    (chordalDist_eventuallyEq_lower h).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  rw [partial1_def, hslice.deriv_eq, deriv.fun_neg, partial1_def]

private theorem sqrt_cube_eq_rpow (t : ℝ) :
    √(1 + t ^ 2) ^ 3 = (1 + t ^ 2) ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Exact cross-partial formula for `chordalDist` off the diagonal `Δ`:
`∂₁₂ chordalDist(x, y) = 2 |x - y| / ((1 + x²)^(3/2) (1 + y²)^(3/2))`. -/
theorem crossPartial12_chordalDist {x y : ℝ} (hxy : x ≠ y) :
    crossPartial12 chordalDist (x, y) =
      2 * |x - y| / ((1 + x ^ 2) ^ (3 / 2 : ℝ) * (1 + y ^ 2) ^ (3 / 2 : ℝ)) := by
  have hcp : crossPartial12 signedChordal (x, y) =
      deriv (fun t ↦ partial1 signedChordal (x, t)) y := by
    rw [crossPartial12_def, partial2_def]
  rw [← sqrt_cube_eq_rpow x, ← sqrt_cube_eq_rpow y]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hslice2 : (fun t ↦ partial1 chordalDist (x, t)) =ᶠ[𝓝 y]
        (fun t ↦ partial1 signedChordal (x, t)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hlt] with t ht
      exact partial1_chordalDist_of_lt ht
    rw [crossPartial12_def, partial2_def, hslice2.deriv_eq, ← hcp,
      crossPartial12_signedChordal, abs_of_neg (sub_neg.mpr hlt), neg_sub]
  · have hslice2 : (fun t ↦ partial1 chordalDist (x, t)) =ᶠ[𝓝 y]
        (fun t ↦ -partial1 signedChordal (x, t)) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hgt] with t ht
      exact partial1_chordalDist_of_gt ht
    rw [crossPartial12_def, partial2_def, hslice2.deriv_eq, deriv.fun_neg, ← hcp,
      crossPartial12_signedChordal, abs_of_pos (sub_pos.mpr hgt), ← neg_div]
    congr 1
    ring

/-- The cross-partial derivative of `chordalDist` is strictly positive off the diagonal `Δ`. -/
theorem crossPartial12_chordalDist_pos {x y : ℝ} (hxy : x ≠ y) :
    0 < crossPartial12 chordalDist (x, y) := by
  rw [crossPartial12_chordalDist hxy]
  exact div_pos (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hxy)))
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))

/-- `chordalDist` satisfies H3 (`CrossPartialNonnegOn` off `Δ`). -/
theorem crossPartialNonnegOn_chordalDist : CrossPartialNonnegOn chordalDist diagSetᶜ :=
  (crossPartialNonnegOn_iff chordalDist diagSetᶜ).mpr fun _ hp ↦
    (crossPartial12_chordalDist_pos (mem_compl_diagSet.mp hp)).le

private theorem chordalDist_limit_common (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ (2 * (1 - c / lam)) / (√(1 + c ^ 2) * √(1 / lam ^ 2 + 1)))
      atTop (𝓝 (2 / √(1 + c ^ 2))) ∧
    Tendsto (fun lam : ℝ ↦ (2 * (1 - c / lam)) / (√(1 + c ^ 2) * √(1 / lam ^ 2 + 1)))
      atBot (𝓝 (2 / √(1 + c ^ 2))) := by
  have hsc : √(1 + c ^ 2) ≠ 0 := (sqrt_one_add_sq_pos c).ne'
  have hlim_val : (2 * (1 - 0)) / (√(1 + c ^ 2) * √(0 + 1)) = 2 / √(1 + c ^ 2) := by
    simp
  constructor
  · have h1 : Tendsto (fun lam : ℝ ↦ c / lam) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun lam : ℝ ↦ 1 / lam ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    have hnum : Tendsto (fun lam : ℝ ↦ 2 * (1 - c / lam)) atTop (𝓝 (2 * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
    have hden : Tendsto (fun lam : ℝ ↦ √(1 + c ^ 2) * √(1 / lam ^ 2 + 1)) atTop
        (𝓝 (√(1 + c ^ 2) * √(0 + 1))) :=
      tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto _).comp (h2.add tendsto_const_nhds))
    have hdiv : Tendsto
        (fun lam : ℝ ↦ (2 * (1 - c / lam)) / (√(1 + c ^ 2) * √(1 / lam ^ 2 + 1)))
        atTop (𝓝 ((2 * (1 - 0)) / (√(1 + c ^ 2) * √(0 + 1)))) :=
      hnum.div hden (by simp [hsc])
    rwa [hlim_val] at hdiv
  · have h1 : Tendsto (fun lam : ℝ ↦ c / lam) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atBot tendsto_id
    have hsq_bot : Tendsto (fun lam : ℝ ↦ lam ^ 2) atBot atTop := by
      have h := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using h
    have h2 : Tendsto (fun lam : ℝ ↦ 1 / lam ^ 2) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq_bot
    have hnum : Tendsto (fun lam : ℝ ↦ 2 * (1 - c / lam)) atBot (𝓝 (2 * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
    have hden : Tendsto (fun lam : ℝ ↦ √(1 + c ^ 2) * √(1 / lam ^ 2 + 1)) atBot
        (𝓝 (√(1 + c ^ 2) * √(0 + 1))) :=
      tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto _).comp (h2.add tendsto_const_nhds))
    have hdiv : Tendsto
        (fun lam : ℝ ↦ (2 * (1 - c / lam)) / (√(1 + c ^ 2) * √(1 / lam ^ 2 + 1)))
        atBot (𝓝 ((2 * (1 - 0)) / (√(1 + c ^ 2) * √(0 + 1)))) :=
      hnum.div hden (by simp [hsc])
    rwa [hlim_val] at hdiv

/-- Right asymptotic limit: `lim_{λ → +∞} chordalDist(c, λ) = 2 / √(1 + c²)`. -/
theorem tendsto_chordalDist_atTop (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ chordalDist (c, lam)) atTop (𝓝 (2 / √(1 + c ^ 2))) := by
  refine (chordalDist_limit_common c).1.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨max c 0 + 1, fun lam hlam ↦ ?_⟩
  have hpos : 0 < lam := by linarith [le_max_right c 0]
  have hgt : c < lam := by linarith [le_max_left c 0]
  have hsq : √(1 + lam ^ 2) = lam * √(1 / lam ^ 2 + 1) := by
    calc √(1 + lam ^ 2)
        = √(lam ^ 2 * (1 / lam ^ 2 + 1)) := by
          congr 1
          field_simp [hpos.ne']
      _ = √(lam ^ 2) * √(1 / lam ^ 2 + 1) := Real.sqrt_mul (sq_nonneg lam) _
      _ = lam * √(1 / lam ^ 2 + 1) := by rw [Real.sqrt_sq hpos.le]
  rw [chordalDist_apply, abs_of_pos (sub_pos.mpr hgt), hsq]
  field_simp [hpos.ne', (sqrt_one_add_sq_pos c).ne']

/-- Left asymptotic limit: `lim_{λ → -∞} chordalDist(c, λ) = 2 / √(1 + c²)`. -/
theorem tendsto_chordalDist_atBot (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ chordalDist (c, lam)) atBot (𝓝 (2 / √(1 + c ^ 2))) := by
  refine (chordalDist_limit_common c).2.congr' ?_
  rw [Filter.EventuallyEq, eventually_atBot]
  refine ⟨min c 0 - 1, fun lam hlam ↦ ?_⟩
  have hneg : lam < 0 := by linarith [min_le_right c 0]
  have hlt : lam < c := by linarith [min_le_left c 0]
  have hnpos : 0 < -lam := neg_pos.mpr hneg
  have hsq : √(1 + lam ^ 2) = (-lam) * √(1 / lam ^ 2 + 1) := by
    calc √(1 + lam ^ 2)
        = √((-lam) ^ 2 * (1 / lam ^ 2 + 1)) := by
          congr 1
          rw [neg_sq]
          field_simp [hneg.ne]
      _ = √((-lam) ^ 2) * √(1 / lam ^ 2 + 1) := Real.sqrt_mul (sq_nonneg (-lam)) _
      _ = (-lam) * √(1 / lam ^ 2 + 1) := by rw [Real.sqrt_sq hnpos.le]
  rw [chordalDist_apply, abs_of_neg (sub_neg.mpr hlt), neg_sub, hsq]
  field_simp [hneg.ne, (sqrt_one_add_sq_pos c).ne']
  ring

/-- `chordalDist` satisfies H4D (`HasEqualInfLimits`). -/
theorem hasEqualInfLimits_chordalDist : HasEqualInfLimits chordalDist :=
  (hasEqualInfLimits_iff chordalDist).mpr fun c ↦
    ⟨2 / √(1 + c ^ 2), tendsto_chordalDist_atBot c, tendsto_chordalDist_atTop c⟩

/-- `chordalDist` satisfies H4B (`HasAsymptoticDiffBound`). -/
theorem hasAsymptoticDiffBound_chordalDist : HasAsymptoticDiffBound chordalDist :=
  (hasAsymptoticDiffBound_iff chordalDist).mpr fun a b _ ↦ by
    obtain ⟨La, ha_bot, ha_top⟩ := (hasEqualInfLimits_iff chordalDist).mp
      hasEqualInfLimits_chordalDist a
    obtain ⟨Lb, hb_bot, hb_top⟩ := (hasEqualInfLimits_iff chordalDist).mp
      hasEqualInfLimits_chordalDist b
    exact ⟨Lb - La, Lb - La, hb_top.sub ha_top, hb_bot.sub ha_bot, le_rfl⟩

/-- The chordal metric `chordalDist` is a distance on `ℝ`. -/
theorem isDistance_chordalDist : IsDistance chordalDist :=
  isDistance_of_hasEqualInfLimits contDiffOn_chordalDist posDefOffDiag_chordalDist
    isSymmetricDist_chordalDist crossPartialNonnegOn_chordalDist hasEqualInfLimits_chordalDist

/-- Non-vacuity witness for Lemma `lem3` (`triangle_mid_of_continuous`) via `chordalDist`. -/
theorem triangle_mid_chordalDist {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    chordalDist (x, z) ≤ chordalDist (x, y) + chordalDist (y, z) :=
  triangle_mid_of_continuous contDiffOn_chordalDist continuous_chordalDist
    (nonneg_of_posDefOffDiag posDefOffDiag_chordalDist) crossPartialNonnegOn_chordalDist hxy hyz

end Papers.arxiv_2305_13251

end
