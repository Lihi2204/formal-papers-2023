module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_03884.CubeSimplexGraph
public import Papers.arxiv_2303_03884.QuadraticRootStability

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Section 4.1–4.3 and Section 5(c)–(d): Slice Dynamics of the $S^3 \times S^3$ QSOBP

This module formalizes Sections 4.1–4.3 (`\ref{w0kso}`–`\ref{v2set}`) and Section 5(c)–(d) of
Z. S. Boxonov, *On dynamical systems of quadratic stochastic operators constructed for bisexual
populations* (`arXiv:2303.03884`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Slice decoupling (`\ref{w0kso}`, `\ref{wxykso}`, `\ref{x-u}`)**:
   - `sec4W1`, `sec4W2`: decoupled planar quadratic operators on `[0, a₀] × [0, c₀]` and
     `[0, 1 - a₀] × [0, 1 - c₀]`.
   - `invSliceEquiv`: homeomorphism identifying each invariant slice `sec4InvSlice a₀ c₀` with
     `([0, a₀] × [0, c₀]) × ([0, 1 - a₀] × [0, 1 - c₀])`, together with the one-step and
     iterated semiconjugacies `invSliceEquiv_sec4V`, `invSliceEquiv_sec4V_iterate`, and
     `sec4V_iterate_symm_invSliceEquiv`.
   - `sec4W1_conj_reflect`: involution conjugating `sec4W1 a c a₀ c₀` with
     `sec4W1 (1 - a) (1 - c) a₀ c₀`.
2. **Fixed points (`Proposition \label{xyuvfix}`, `Proposition \label{pro5}`, Erratum 4)**:
   - `sec4CritCurve`, `fixedPoints_sec4W1_inter_rect`, `fixedPoints_sec4W2_inter_rect`, and
     `fixedPoints_sec4V_inter_invSlice` across all four regimes `(a + c ≶ 1) × (b + d ≶ 1)`.
   - `erratum4_fixedPt_sec4V_not_listed`: fixed point `(0, a₀, 1 - a₀, 0; 0, c₀, 1 - c₀, 0)`
     in `sec4InvSlice a₀ c₀` omitted from the two-corner list in Proposition 5 (`\ref{pro5}`).
3. **Jacobian stability (`Proposition` on lines 662–673)**:
   - `hasFDerivAt_sec4W1`, `jacobiMatrix2D_sec4W1`, `isAttractingFixedPt2D_sec4W1_zero`,
     `isSaddleFixedPt2D_sec4W1_zero`, `isAttractingFixedPt2D_sec4W1_top`,
     `isSaddleFixedPt2D_sec4W1_top`, and `not_isHyperbolicFixedPt2D_sec4W1_critCurve`.
4. **Non-critical limit sets and biological survival laws (`\ref{wset}`, `\ref{wuvset}`,
   `\ref{v2set}`, Section 5(c)–(d))**:
   - `tendsto_sec4W1_iterate_of_lt`, `tendsto_sec4W1_iterate_of_gt`,
     `tendsto_sec4W2_iterate_of_lt`, `tendsto_sec4W2_iterate_of_gt`, and
     `tendsto_sec4V_iterate`.
   - `sec4_equilibrium_dichotomy` and `sec4_bio_survival_lt_lt`, `sec4_bio_survival_lt_gt`,
     `sec4_bio_survival_gt_lt`, `sec4_bio_survival_gt_gt`.

## Source correspondence

- `main.tex` (`arXiv:2303.03884`):
  - Section 4 (`\ref{w0kso}`, `\ref{parshart}`, `\ref{x-u}`, `\ref{wxykso}`): `sec4W1`, `sec4W2`,
    `invSliceEquiv`, `invSliceEquiv_sec4V`, `sec4W1_conj_reflect`.
  - Section 4.1 (`\ref{xyuvfix}`, `\ref{pro5}`): `sec4CritCurve`,
    `fixedPoints_sec4W1_inter_rect`, `fixedPoints_sec4W2_inter_rect`,
    `fixedPoints_sec4V_inter_invSlice`, `erratum4_fixedPt_sec4V_not_listed`.
  - Section 4.2 (lines 662–673): `hasFDerivAt_sec4W1`, `jacobiMatrix2D_sec4W1`,
    `isAttractingFixedPt2D_sec4W1_zero`, `isSaddleFixedPt2D_sec4W1_zero`,
    `isAttractingFixedPt2D_sec4W1_top`, `isSaddleFixedPt2D_sec4W1_top`,
    `not_isHyperbolicFixedPt2D_sec4W1_critCurve`.
  - Section 4.3 (`\ref{wset}`, `\ref{wuvset}`, `\ref{v2set}`): `tendsto_sec4W1_iterate_of_lt`,
    `tendsto_sec4W1_iterate_of_gt`, `tendsto_sec4W2_iterate_of_lt`,
    `tendsto_sec4W2_iterate_of_gt`, `tendsto_sec4V_iterate`.
  - Section 5(c)–(d) (lines 988–996): `sec4_equilibrium_dichotomy`, `sec4_bio_survival_lt_lt`,
    `sec4_bio_survival_lt_gt`, `sec4_bio_survival_gt_lt`, `sec4_bio_survival_gt_gt`.

## Formalization notes

1. **Erratum 4 (Section 4.1, `\ref{pro5}`, line 632)**: when `a + c ≠ 1` and `b + d ≠ 1`,
   `sec4InvSlice a₀ c₀` contains four corner fixed points of `sec4V` (corresponding to
   `{(0, 0), (a₀, c₀)} × {(0, 0), (1 - a₀, 1 - c₀)}`), whereas Proposition 5 lists only the two
   diagonal corners `(0, a₀, 0, 1 - a₀; 0, c₀, 0, 1 - c₀)` and
   `(a₀, 0, 1 - a₀, 0; c₀, 0, 1 - c₀, 0)` (`erratum4_fixedPt_sec4V_not_listed`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Convexity Dynamics Filter Function Matrix Polynomial Set
open scoped Topology

/-! ### Section 4: Slice Decoupling (`W₀ = (W₁, W₂)`) and Reflection Symmetry -/

section Sec4Decoupling

/-- First decoupled planar operator `W₁ : ℝ × ℝ → ℝ × ℝ` in coordinates `(x, y) = (x₁, y₁)`
(`\ref{wxykso}`). -/
def sec4W1 (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - (1 - a) * z.1 * (c₀ - z.2) + a * (a₀ - z.1) * z.2,
    z.2 - (1 - c) * (a₀ - z.1) * z.2 + c * z.1 * (c₀ - z.2))

/-- Definitional unfolding of `sec4W1`. -/
theorem sec4W1_def (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    sec4W1 a c a₀ c₀ z =
      (z.1 - (1 - a) * z.1 * (c₀ - z.2) + a * (a₀ - z.1) * z.2,
        z.2 - (1 - c) * (a₀ - z.1) * z.2 + c * z.1 * (c₀ - z.2)) :=
  rfl

/-- First coordinate of `sec4W1`. -/
@[simp, grind =]
theorem sec4W1_fst (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    (sec4W1 a c a₀ c₀ z).1 = z.1 - (1 - a) * z.1 * (c₀ - z.2) + a * (a₀ - z.1) * z.2 :=
  rfl

/-- Second coordinate of `sec4W1`. -/
@[simp, grind =]
theorem sec4W1_snd (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    (sec4W1 a c a₀ c₀ z).2 = z.2 - (1 - c) * (a₀ - z.1) * z.2 + c * z.1 * (c₀ - z.2) :=
  rfl

/-- `sec4W1 a c a₀ c₀` is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_sec4W1 (a c a₀ c₀ : ℝ) : Continuous (sec4W1 a c a₀ c₀) := by
  change Continuous fun z : ℝ × ℝ ↦
    (z.1 - (1 - a) * z.1 * (c₀ - z.2) + a * (a₀ - z.1) * z.2,
      z.2 - (1 - c) * (a₀ - z.1) * z.2 + c * z.1 * (c₀ - z.2))
  fun_prop

/-- Second decoupled planar operator `W₂ : ℝ × ℝ → ℝ × ℝ` in coordinates `(u, v) = (x₃, y₃)`,
obtained from `sec4W1` via `(a, c, a₀, c₀) ↦ (b, d, 1 - a₀, 1 - c₀)` (`\ref{w0kso}`,
`\ref{x-u}`). -/
def sec4W2 (b d a₀ c₀ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  sec4W1 b d (1 - a₀) (1 - c₀)

/-- Definitional unfolding of `sec4W2`. -/
theorem sec4W2_def (b d a₀ c₀ : ℝ) :
    sec4W2 b d a₀ c₀ = sec4W1 b d (1 - a₀) (1 - c₀) :=
  rfl

/-- Pointwise evaluation of `sec4W2`. -/
@[simp, grind =]
theorem sec4W2_apply (b d a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    sec4W2 b d a₀ c₀ z = sec4W1 b d (1 - a₀) (1 - c₀) z :=
  rfl

/-- `sec4W1 a c a₀ c₀` maps `[0, a₀] × [0, c₀]` into itself whenever `a, c, a₀, c₀ ∈ [0, 1]`. -/
theorem sec4W1_mapsTo_closedRect {a c a₀ c₀ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1) :
    MapsTo (sec4W1 a c a₀ c₀) (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀)
      (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  dsimp only at hx0 hx1 hy0 hy1
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have ha0x : 0 ≤ a₀ - x := sub_nonneg.mpr hx1
  have hc0y : 0 ≤ c₀ - y := sub_nonneg.mpr hy1
  have hc0y_le : c₀ - y ≤ 1 := by linarith [hc₀.2]
  have ha0x_le : a₀ - x ≤ 1 := by linarith [ha₀.2]
  have hy_le : y ≤ 1 := hy1.trans hc₀.2
  have hx_le : x ≤ 1 := hx1.trans ha₀.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [sec4W1_fst, sec4W1_snd]
  · have hmul : (1 - a) * (c₀ - y) ≤ 1 := by
      have := mul_le_mul (by linarith [ha.1] : 1 - a ≤ 1) hc0y_le hc0y zero_le_one
      linarith
    have hid :
        x - (1 - a) * x * (c₀ - y) + a * (a₀ - x) * y =
          x * (1 - (1 - a) * (c₀ - y)) + a * (a₀ - x) * y := by ring
    have ht1 : 0 ≤ x * (1 - (1 - a) * (c₀ - y)) := mul_nonneg hx0 (by linarith)
    have ht2 : 0 ≤ a * (a₀ - x) * y := mul_nonneg (mul_nonneg ha.1 ha0x) hy0
    linarith
  · have hmul : a * y ≤ 1 := by nlinarith [ha.1, ha.2]
    have hid :
        a₀ - (x - (1 - a) * x * (c₀ - y) + a * (a₀ - x) * y) =
          (a₀ - x) * (1 - a * y) + (1 - a) * x * (c₀ - y) := by ring
    have ht1 : 0 ≤ (a₀ - x) * (1 - a * y) := mul_nonneg ha0x (by linarith)
    have ht2 : 0 ≤ (1 - a) * x * (c₀ - y) := mul_nonneg (mul_nonneg h1a hx0) hc0y
    linarith
  · have hmul : (1 - c) * (a₀ - x) ≤ 1 := by
      have := mul_le_mul (by linarith [hc.1] : 1 - c ≤ 1) ha0x_le ha0x zero_le_one
      linarith
    have hid :
        y - (1 - c) * (a₀ - x) * y + c * x * (c₀ - y) =
          y * (1 - (1 - c) * (a₀ - x)) + c * x * (c₀ - y) := by ring
    have ht1 : 0 ≤ y * (1 - (1 - c) * (a₀ - x)) := mul_nonneg hy0 (by linarith)
    have ht2 : 0 ≤ c * x * (c₀ - y) := mul_nonneg (mul_nonneg hc.1 hx0) hc0y
    linarith
  · have hmul : c * x ≤ 1 := by nlinarith [hc.1, hc.2]
    have hid :
        c₀ - (y - (1 - c) * (a₀ - x) * y + c * x * (c₀ - y)) =
          (c₀ - y) * (1 - c * x) + (1 - c) * (a₀ - x) * y := by ring
    have ht1 : 0 ≤ (c₀ - y) * (1 - c * x) := mul_nonneg hc0y (by linarith)
    have ht2 : 0 ≤ (1 - c) * (a₀ - x) * y := mul_nonneg (mul_nonneg h1c ha0x) hy0
    linarith

/-- `sec4W2 b d a₀ c₀` maps `[0, 1 - a₀] × [0, 1 - c₀]` into itself whenever
`b, d, a₀, c₀ ∈ [0, 1]`. -/
theorem sec4W2_mapsTo_closedRect {b d a₀ c₀ : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hd : d ∈ Icc (0 : ℝ) 1) (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1) :
    MapsTo (sec4W2 b d a₀ c₀) (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀))
      (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
  sec4W1_mapsTo_closedRect hb hd ⟨sub_nonneg.mpr ha₀.2, sub_le_self 1 ha₀.1⟩
    ⟨sub_nonneg.mpr hc₀.2, sub_le_self 1 hc₀.1⟩

/-- `sec4W1 a c a₀ c₀` maps the open rectangle `(0, a₀) × (0, c₀)` into itself whenever
`a, c, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4W1_mapsTo_openRect {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    MapsTo (sec4W1 a c a₀ c₀) (Ioo (0 : ℝ) a₀ ×ˢ Ioo (0 : ℝ) c₀)
      (Ioo (0 : ℝ) a₀ ×ˢ Ioo (0 : ℝ) c₀) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  dsimp only at hx0 hx1 hy0 hy1
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have ha0x : 0 < a₀ - x := sub_pos.mpr hx1
  have hc0y : 0 < c₀ - y := sub_pos.mpr hy1
  have hc0y_lt : c₀ - y < 1 := by linarith [hc₀.2]
  have ha0x_lt : a₀ - x < 1 := by linarith [ha₀.2]
  have hy_lt : y < 1 := hy1.trans hc₀.2
  have hx_lt : x < 1 := hx1.trans ha₀.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [sec4W1_fst, sec4W1_snd]
  · have hmul : (1 - a) * (c₀ - y) < 1 := by
      have := mul_lt_mul'' (by linarith [ha.1] : 1 - a < 1) hc0y_lt h1a.le hc0y.le
      linarith
    have hid :
        x - (1 - a) * x * (c₀ - y) + a * (a₀ - x) * y =
          x * (1 - (1 - a) * (c₀ - y)) + a * (a₀ - x) * y := by ring
    have ht1 : 0 < x * (1 - (1 - a) * (c₀ - y)) := mul_pos hx0 (by linarith)
    have ht2 : 0 < a * (a₀ - x) * y := mul_pos (mul_pos ha.1 ha0x) hy0
    linarith
  · have hmul : a * y < 1 := by nlinarith [ha.1, ha.2]
    have hid :
        a₀ - (x - (1 - a) * x * (c₀ - y) + a * (a₀ - x) * y) =
          (a₀ - x) * (1 - a * y) + (1 - a) * x * (c₀ - y) := by ring
    have ht1 : 0 < (a₀ - x) * (1 - a * y) := mul_pos ha0x (by linarith)
    have ht2 : 0 < (1 - a) * x * (c₀ - y) := mul_pos (mul_pos h1a hx0) hc0y
    linarith
  · have hmul : (1 - c) * (a₀ - x) < 1 := by
      have := mul_lt_mul'' (by linarith [hc.1] : 1 - c < 1) ha0x_lt h1c.le ha0x.le
      linarith
    have hid :
        y - (1 - c) * (a₀ - x) * y + c * x * (c₀ - y) =
          y * (1 - (1 - c) * (a₀ - x)) + c * x * (c₀ - y) := by ring
    have ht1 : 0 < y * (1 - (1 - c) * (a₀ - x)) := mul_pos hy0 (by linarith)
    have ht2 : 0 < c * x * (c₀ - y) := mul_pos (mul_pos hc.1 hx0) hc0y
    linarith
  · have hmul : c * x < 1 := by nlinarith [hc.1, hc.2]
    have hid :
        c₀ - (y - (1 - c) * (a₀ - x) * y + c * x * (c₀ - y)) =
          (c₀ - y) * (1 - c * x) + (1 - c) * (a₀ - x) * y := by ring
    have ht1 : 0 < (c₀ - y) * (1 - c * x) := mul_pos hc0y (by linarith)
    have ht2 : 0 < (1 - c) * (a₀ - x) * y := mul_pos (mul_pos h1c ha0x) hy0
    linarith

/-- Construct an element of `StdSimplex ℝ (Fin 4)` from four nonnegative weights summing to `1`. -/
noncomputable def mkSimplexFin4 (w0 w1 w2 w3 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (htot : w0 + w1 + w2 + w3 = 1) : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![w0, w1, w2, w3]
  nonneg i := by
    fin_cases i <;> simp [h0, h1, h2, h3]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]
    simpa using htot

/-- Coordinate evaluation of `mkSimplexFin4`. -/
@[simp]
theorem mkSimplexFin4_weights (w0 w1 w2 w3 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1)
    (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (htot : w0 + w1 + w2 + w3 = 1) (i : Fin 4) :
    (mkSimplexFin4 w0 w1 w2 w3 h0 h1 h2 h3 htot).weights i = ![w0, w1, w2, w3] i := by
  simp [mkSimplexFin4]

/-- Homeomorphism identifying the invariant slice `sec4InvSlice a₀ c₀` with the product of
rectangles `([0, a₀] × [0, c₀]) × ([0, 1 - a₀] × [0, 1 - c₀])` via
`z ↦ ((z.1.1.weights 0, z.1.2.weights 0), (z.1.1.weights 2, z.1.2.weights 2))`. -/
noncomputable def invSliceEquiv {a₀ c₀ : ℝ} (_ha₀ : a₀ ∈ Icc (0 : ℝ) 1)
    (_hc₀ : c₀ ∈ Icc (0 : ℝ) 1) :
    ↥(sec4InvSlice a₀ c₀) ≃ₜ
      ((Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) ×
        (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀))) where
  toFun z :=
    (⟨(z.1.1.weights 0, z.1.2.weights 0),
        ⟨⟨z.1.1.weights_nonneg 0, by linarith [z.2.1, z.1.1.weights_nonneg 1]⟩,
          ⟨z.1.2.weights_nonneg 0, by linarith [z.2.2.2.1, z.1.2.weights_nonneg 1]⟩⟩⟩,
      ⟨(z.1.1.weights 2, z.1.2.weights 2),
        ⟨⟨z.1.1.weights_nonneg 2, by linarith [z.2.2.1, z.1.1.weights_nonneg 3]⟩,
          ⟨z.1.2.weights_nonneg 2, by linarith [z.2.2.2.2, z.1.2.weights_nonneg 3]⟩⟩⟩)
  invFun pq :=
    ⟨(mkSimplexFin4 pq.1.1.1 (a₀ - pq.1.1.1) pq.2.1.1 (1 - a₀ - pq.2.1.1)
          pq.1.2.1.1 (sub_nonneg.mpr pq.1.2.1.2)
          pq.2.2.1.1 (sub_nonneg.mpr pq.2.2.1.2) (by ring),
        mkSimplexFin4 pq.1.1.2 (c₀ - pq.1.1.2) pq.2.1.2 (1 - c₀ - pq.2.1.2)
          pq.1.2.2.1 (sub_nonneg.mpr pq.1.2.2.2)
          pq.2.2.2.1 (sub_nonneg.mpr pq.2.2.2.2) (by ring)),
      ⟨by simp, by simp, by simp, by simp⟩⟩
  left_inv z := by
    apply Subtype.ext
    ext i
    · fin_cases i <;> simp
      · linarith [z.2.1]
      · linarith [z.2.2.1]
    · fin_cases i <;> simp
      · linarith [z.2.2.2.1]
      · linarith [z.2.2.2.2]
  right_inv pq := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_)) <;> simp
  continuous_toFun := by
    have hfst : Continuous fun z : ↥(sec4InvSlice a₀ c₀) ↦ z.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous fun z : ↥(sec4InvSlice a₀ c₀) ↦ z.1.2 :=
      continuous_snd.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact ((StdSimplex.continuous_weights_apply ℝ (0 : Fin 4)).comp hfst).prodMk
        ((StdSimplex.continuous_weights_apply ℝ (0 : Fin 4)).comp hsnd)
    · refine Continuous.subtype_mk ?_ _
      exact ((StdSimplex.continuous_weights_apply ℝ (2 : Fin 4)).comp hfst).prodMk
        ((StdSimplex.continuous_weights_apply ℝ (2 : Fin 4)).comp hsnd)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff, continuous_pi_iff]
      intro i
      have hx : Continuous fun pq :
          ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) ×
            ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) ↦ pq.1.1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      have hu : Continuous fun pq :
          ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) ×
            ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) ↦ pq.2.1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      fin_cases i
      · exact hx
      · exact continuous_const.sub hx
      · exact hu
      · exact continuous_const.sub hu
    · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff, continuous_pi_iff]
      intro i
      have hy : Continuous fun pq :
          ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) ×
            ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) ↦ pq.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      have hv : Continuous fun pq :
          ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) ×
            ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) ↦ pq.2.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      fin_cases i
      · exact hy
      · exact continuous_const.sub hy
      · exact hv
      · exact continuous_const.sub hv

/-- Coordinate evaluation of `invSliceEquiv`. -/
@[simp]
theorem invSliceEquiv_apply {a₀ c₀ : ℝ} (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1)
    (z : ↥(sec4InvSlice a₀ c₀)) :
    ((invSliceEquiv ha₀ hc₀ z).1.1, (invSliceEquiv ha₀ hc₀ z).2.1) =
      ((z.1.1.weights 0, z.1.2.weights 0), (z.1.1.weights 2, z.1.2.weights 2)) :=
  rfl

/-- Inverse coordinate evaluation of `invSliceEquiv`. -/
@[simp]
theorem invSliceEquiv_symm_apply_weights {a₀ c₀ : ℝ} (ha₀ : a₀ ∈ Icc (0 : ℝ) 1)
    (hc₀ : c₀ ∈ Icc (0 : ℝ) 1)
    (p : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀))
    (q : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀))) :
    (((invSliceEquiv ha₀ hc₀).symm (p, q)).1.1.weights 0 = p.1.1 ∧
      ((invSliceEquiv ha₀ hc₀).symm (p, q)).1.1.weights 1 = a₀ - p.1.1 ∧
      ((invSliceEquiv ha₀ hc₀).symm (p, q)).1.1.weights 2 = q.1.1 ∧
      ((invSliceEquiv ha₀ hc₀).symm (p, q)).1.1.weights 3 = 1 - a₀ - q.1.1) ∧
    (((invSliceEquiv ha₀ hc₀).symm (p, q)).1.2.weights 0 = p.1.2 ∧
      ((invSliceEquiv ha₀ hc₀).symm (p, q)).1.2.weights 1 = c₀ - p.1.2 ∧
      ((invSliceEquiv ha₀ hc₀).symm (p, q)).1.2.weights 2 = q.1.2 ∧
      ((invSliceEquiv ha₀ hc₀).symm (p, q)).1.2.weights 3 = 1 - c₀ - q.1.2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp [invSliceEquiv]

/-- One-step slice decoupling: on `sec4InvSlice a₀ c₀`, `sec4V` decouples into `sec4W1 a c a₀ c₀`
and `sec4W2 b d a₀ c₀` (`\ref{w0kso}`). -/
theorem invSliceEquiv_sec4V {a b c d a₀ c₀ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1)
    (z : ↥(sec4InvSlice a₀ c₀)) :
    (invSliceEquiv ha₀ hc₀
      ⟨sec4V a b c d ha hb hc hd z.1,
        mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀ z.2⟩).1.1 =
        sec4W1 a c a₀ c₀ (invSliceEquiv ha₀ hc₀ z).1.1 ∧
      (invSliceEquiv ha₀ hc₀
        ⟨sec4V a b c d ha hb hc hd z.1,
          mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀ z.2⟩).2.1 =
        sec4W2 b d a₀ c₀ (invSliceEquiv ha₀ hc₀ z).2.1 := by
  obtain ⟨hx01, hx23, hy01, hy23⟩ := z.2
  have hx1 : z.1.1.weights 1 = a₀ - z.1.1.weights 0 := by linarith
  have hx3 : z.1.1.weights 3 = 1 - a₀ - z.1.1.weights 2 := by linarith
  have hy1 : z.1.2.weights 1 = c₀ - z.1.2.weights 0 := by linarith
  have hy3 : z.1.2.weights 3 = 1 - c₀ - z.1.2.weights 2 := by linarith
  constructor
  · ext
    · change (sec4V a b c d ha hb hc hd z.1).1.weights 0 =
        (sec4W1 a c a₀ c₀ (z.1.1.weights 0, z.1.2.weights 0)).1
      rw [weights_sec4V_fst_0, sec4W1_fst, hx1, hy1]
    · change (sec4V a b c d ha hb hc hd z.1).2.weights 0 =
        (sec4W1 a c a₀ c₀ (z.1.1.weights 0, z.1.2.weights 0)).2
      rw [weights_sec4V_snd_0, sec4W1_snd, hx1, hy1]
  · ext
    · change (sec4V a b c d ha hb hc hd z.1).1.weights 2 =
        (sec4W2 b d a₀ c₀ (z.1.1.weights 2, z.1.2.weights 2)).1
      rw [weights_sec4V_fst_2, sec4W2_apply, sec4W1_fst, hx3, hy3]
    · change (sec4V a b c d ha hb hc hd z.1).2.weights 2 =
        (sec4W2 b d a₀ c₀ (z.1.1.weights 2, z.1.2.weights 2)).2
      rw [weights_sec4V_snd_2, sec4W2_apply, sec4W1_snd, hx3, hy3]

/-- Iterated slice decoupling between `sec4V` and `(sec4W1, sec4W2)` on `sec4InvSlice a₀ c₀`. -/
theorem invSliceEquiv_sec4V_iterate {a b c d a₀ c₀ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (z : ↥(sec4InvSlice a₀ c₀)) :
    (invSliceEquiv ha₀ hc₀
      ⟨(sec4V a b c d ha hb hc hd)^[n] z.1,
        (mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀).iterate n z.2⟩).1.1 =
        (sec4W1 a c a₀ c₀)^[n] (invSliceEquiv ha₀ hc₀ z).1.1 ∧
      (invSliceEquiv ha₀ hc₀
        ⟨(sec4V a b c d ha hb hc hd)^[n] z.1,
          (mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀).iterate n z.2⟩).2.1 =
        (sec4W2 b d a₀ c₀)^[n] (invSliceEquiv ha₀ hc₀ z).2.1 := by
  induction n generalizing z with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let z1 : ↥(sec4InvSlice a₀ c₀) :=
      ⟨sec4V a b c d ha hb hc hd z.1, mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀ z.2⟩
    have h1 := ih z1
    have hstep := invSliceEquiv_sec4V ha hb hc hd ha₀ hc₀ z
    simp only [Function.iterate_succ_apply]
    exact ⟨h1.1.trans (congr_arg _ hstep.1), h1.2.trans (congr_arg _ hstep.2)⟩

/-- Iterated semiconjugacy in the inverse direction via `(invSliceEquiv ha₀ hc₀).symm`. -/
theorem sec4V_iterate_symm_invSliceEquiv {a b c d a₀ c₀ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (p : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀))
    (q : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀))) :
    (sec4V a b c d ha hb hc hd)^[n] ((invSliceEquiv ha₀ hc₀).symm (p, q)).1 =
      ((invSliceEquiv ha₀ hc₀).symm
        (⟨(sec4W1 a c a₀ c₀)^[n] p.1,
            (sec4W1_mapsTo_closedRect ha hc ha₀ hc₀).iterate n p.2⟩,
          ⟨(sec4W2 b d a₀ c₀)^[n] q.1,
            (sec4W2_mapsTo_closedRect hb hd ha₀ hc₀).iterate n q.2⟩)).1 := by
  let z₀ : ↥(sec4InvSlice a₀ c₀) := (invSliceEquiv ha₀ hc₀).symm (p, q)
  have hzn : (sec4V a b c d ha hb hc hd)^[n] z₀.1 ∈ sec4InvSlice a₀ c₀ :=
    (mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀).iterate n z₀.2
  have h := congr_arg (fun r ↦ ((invSliceEquiv ha₀ hc₀).symm r).1)
    (show invSliceEquiv ha₀ hc₀ ⟨(sec4V a b c d ha hb hc hd)^[n] z₀.1, hzn⟩ =
        (⟨(sec4W1 a c a₀ c₀)^[n] p.1,
            (sec4W1_mapsTo_closedRect ha hc ha₀ hc₀).iterate n p.2⟩,
          ⟨(sec4W2 b d a₀ c₀)^[n] q.1,
            (sec4W2_mapsTo_closedRect hb hd ha₀ hc₀).iterate n q.2⟩) by
      obtain ⟨h1, h2⟩ := invSliceEquiv_sec4V_iterate ha hb hc hd ha₀ hc₀ n z₀
      have hpq : invSliceEquiv ha₀ hc₀ z₀ = (p, q) :=
        (invSliceEquiv ha₀ hc₀).apply_symm_apply (p, q)
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · rw [h1, hpq]
      · rw [h2, hpq])
  simpa [z₀] using h

/-- Reflection conjugacy relating `sec4W1 a c a₀ c₀` and `sec4W1 (1 - a) (1 - c) a₀ c₀` under
`(x, y) ↦ (a₀ - x, c₀ - y)`. -/
theorem sec4W1_conj_reflect (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    (a₀ - (sec4W1 a c a₀ c₀ z).1, c₀ - (sec4W1 a c a₀ c₀ z).2) =
      sec4W1 (1 - a) (1 - c) a₀ c₀ (a₀ - z.1, c₀ - z.2) := by
  ext <;> simp only [sec4W1_fst, sec4W1_snd] <;> ring

/-- Iterated reflection conjugacy for `sec4W1`. -/
theorem sec4W1_iterate_conj_reflect (a c a₀ c₀ : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    (a₀ - ((sec4W1 a c a₀ c₀)^[n] z).1, c₀ - ((sec4W1 a c a₀ c₀)^[n] z).2) =
      (sec4W1 (1 - a) (1 - c) a₀ c₀)^[n] (a₀ - z.1, c₀ - z.2) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [← sec4W1_conj_reflect, ih]

end Sec4Decoupling

/-! ### Section 4.1: Fixed Points of `W₁`, `W₂`, and `V` (`\ref{xyuvfix}`, `\ref{pro5}`) -/

section Sec4FixedPoints

/-- The critical fixed-point curve `y = c * c₀ * x / (a * a₀ + (c - a) * x)` inside
`[0, a₀] × [0, c₀]` when `a + c = 1` (`\ref{xyfix}`). -/
def sec4CritCurve (a c a₀ c₀ : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀ | z.2 = c * c₀ * z.1 / (a * a₀ + (c - a) * z.1)}

/-- Definitional unfolding of `sec4CritCurve`. -/
theorem sec4CritCurve_def (a c a₀ c₀ : ℝ) :
    sec4CritCurve a c a₀ c₀ =
      {z ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀ | z.2 = c * c₀ * z.1 / (a * a₀ + (c - a) * z.1)} :=
  rfl

/-- Membership characterization for `sec4CritCurve`. -/
@[simp, grind =]
theorem mem_sec4CritCurve_iff {a c a₀ c₀ : ℝ} {z : ℝ × ℝ} :
    z ∈ sec4CritCurve a c a₀ c₀ ↔
      z ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀ ∧ z.2 = c * c₀ * z.1 / (a * a₀ + (c - a) * z.1) :=
  Iff.rfl

private lemma sec4CritCurve_denom_pos {a c a₀ x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (ha₀ : 0 < a₀) (hx : x ∈ Icc (0 : ℝ) a₀) :
    0 < a * a₀ + (c - a) * x := by
  have hid : a * a₀ + (c - a) * x = a * (a₀ - x) + c * x := by ring
  rw [hid]
  by_cases hx0 : x = 0
  · subst hx0
    simp [mul_pos ha ha₀]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have h1 : 0 ≤ a * (a₀ - x) := mul_nonneg ha.le (sub_nonneg.mpr hx.2)
    have h2 : 0 < c * x := mul_pos hc hxpos
    linarith

private lemma sec4CritCurve_snd_mem_Icc {a c a₀ c₀ x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (ha₀ : 0 < a₀) (hc₀ : 0 ≤ c₀) (hx : x ∈ Icc (0 : ℝ) a₀) :
    c * c₀ * x / (a * a₀ + (c - a) * x) ∈ Icc (0 : ℝ) c₀ := by
  have hden : 0 < a * a₀ + (c - a) * x := sec4CritCurve_denom_pos ha hc ha₀ hx
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg hc.le hc₀) hx.1) hden.le, ?_⟩
  rw [div_le_iff₀ hden]
  have hdiff : c₀ * (a * a₀ + (c - a) * x) - c * c₀ * x = a * c₀ * (a₀ - x) := by ring
  have hnonneg : 0 ≤ a * c₀ * (a₀ - x) :=
    mul_nonneg (mul_nonneg ha.le hc₀) (sub_nonneg.mpr hx.2)
  linarith

/-- **Proposition 4 (`\ref{xyuvfix}`, part 1)**: fixed points of `sec4W1 a c a₀ c₀` inside
`[0, a₀] × [0, c₀]` equal `{(0, 0), (a₀, c₀)}` when `a + c ≠ 1` and `sec4CritCurve a c a₀ c₀`
when `a + c = 1`. -/
theorem fixedPoints_sec4W1_inter_rect {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    fixedPoints (sec4W1 a c a₀ c₀) ∩ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) =
      if a + c ≠ 1 then {(0, 0), (a₀, c₀)} else sec4CritCurve a c a₀ c₀ := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_fixedPoints_iff, sec4W1_def, Prod.mk.injEq, Set.mem_prod,
    Set.mem_Icc]
  split_ifs with hne
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have he1 : (1 - a) * x * (c₀ - y) = a * (a₀ - x) * y := by linarith
      have he2 : (1 - c) * (a₀ - x) * y = c * x * (c₀ - y) := by linarith
      have hsum : (1 - a - c) * (x * (c₀ - y) + (a₀ - x) * y) = 0 := by linarith
      have h1ac : 1 - a - c ≠ 0 := by intro h0; exact hne (by linarith)
      have hboth : x * (c₀ - y) + (a₀ - x) * y = 0 :=
        (mul_eq_zero.mp hsum).resolve_left h1ac
      have hterm1 : 0 ≤ x * (c₀ - y) := mul_nonneg hx0 (sub_nonneg.mpr hy1)
      have hterm2 : 0 ≤ (a₀ - x) * y := mul_nonneg (sub_nonneg.mpr hx1) hy0
      have ht1 : x * (c₀ - y) = 0 := by linarith
      have ht2 : (a₀ - x) * y = 0 := by linarith
      rcases mul_eq_zero.mp ht1 with rfl | hcy
      · left
        refine ⟨rfl, ?_⟩
        rcases mul_eq_zero.mp ht2 with ha0 | rfl
        · exfalso; linarith [ha₀.1]
        · rfl
      · right
        have hyc₀ : y = c₀ := by linarith
        refine ⟨?_, hyc₀⟩
        rcases mul_eq_zero.mp ht2 with ha0 | hy0'
        · linarith
        · exfalso; linarith [hc₀.1]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨by ring, by ring⟩, ⟨le_rfl, ha₀.1.le⟩, ⟨le_rfl, hc₀.1.le⟩⟩
      · exact ⟨⟨by ring, by ring⟩, ⟨ha₀.1.le, le_rfl⟩, ⟨hc₀.1.le, le_rfl⟩⟩
  · push Not at hne
    rw [mem_sec4CritCurve_iff]
    simp only [Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hden : a * a₀ + (c - a) * x ≠ 0 :=
        (sec4CritCurve_denom_pos ha.1 hc.1 ha₀.1 ⟨hx0, hx1⟩).ne'
      refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, ?_⟩
      rw [eq_div_iff hden]
      have hc1 : c = 1 - a := by linarith
      rw [hc1]
      linarith
    · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hy⟩
      have hden : a * a₀ + (c - a) * x ≠ 0 :=
        (sec4CritCurve_denom_pos ha.1 hc.1 ha₀.1 ⟨hx0, hx1⟩).ne'
      have hmul : y * (a * a₀ + (c - a) * x) = c * c₀ * x := (eq_div_iff hden).mp hy
      have hc1 : c = 1 - a := by linarith
      rw [hc1] at hmul ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩

/-- **Proposition 4 (`\ref{xyuvfix}`, part 2)**: fixed points of `sec4W2 b d a₀ c₀` inside
`[0, 1 - a₀] × [0, 1 - c₀]` equal `{(0, 0), (1 - a₀, 1 - c₀)}` when `b + d ≠ 1` and
`sec4CritCurve b d (1 - a₀) (1 - c₀)` when `b + d = 1`. -/
theorem fixedPoints_sec4W2_inter_rect {b d a₀ c₀ : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hd : d ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    fixedPoints (sec4W2 b d a₀ c₀) ∩ (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) =
      if b + d ≠ 1 then {(0, 0), (1 - a₀, 1 - c₀)}
      else sec4CritCurve b d (1 - a₀) (1 - c₀) :=
  fixedPoints_sec4W1_inter_rect hb hd ⟨sub_pos.mpr ha₀.2, sub_lt_self 1 ha₀.1⟩
    ⟨sub_pos.mpr hc₀.2, sub_lt_self 1 hc₀.1⟩

/-- **Proposition 5 (`\ref{pro5}`, corrected for Erratum 4)**: complete characterization of the
fixed points of `sec4V` inside `sec4InvSlice a₀ c₀` across all four parameter regimes
`(a + c ≠ 1 vs = 1) × (b + d ≠ 1 vs = 1)`. -/
theorem fixedPoints_sec4V_inter_invSlice {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    fixedPoints (sec4V a b c d (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
      (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hd)) ∩ sec4InvSlice a₀ c₀ =
      {z ∈ sec4InvSlice a₀ c₀ |
        ((z.1.weights 0, z.2.weights 0) ∈
          if a + c ≠ 1 then {(0, 0), (a₀, c₀)} else sec4CritCurve a c a₀ c₀) ∧
        ((z.1.weights 2, z.2.weights 2) ∈
          if b + d ≠ 1 then {(0, 0), (1 - a₀, 1 - c₀)}
          else sec4CritCurve b d (1 - a₀) (1 - c₀))} := by
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  have hc' := Ioo_subset_Icc_self hc
  have hd' := Ioo_subset_Icc_self hd
  have ha₀' := Ioo_subset_Icc_self ha₀
  have hc₀' := Ioo_subset_Icc_self hc₀
  ext z
  simp only [Set.mem_inter_iff, mem_fixedPoints_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hfix, hz⟩
    let zs : ↥(sec4InvSlice a₀ c₀) := ⟨z, hz⟩
    have hstep := invSliceEquiv_sec4V ha' hb' hc' hd' ha₀' hc₀' zs
    have hfix_sub :
        (⟨sec4V a b c d ha' hb' hc' hd' z,
            mapsTo_sec4V_sec4InvSlice ha' hb' hc' hd' a₀ c₀ hz⟩ :
          ↥(sec4InvSlice a₀ c₀)) = zs :=
      Subtype.ext hfix
    rw [hfix_sub] at hstep
    have hw1 : (z.1.weights 0, z.2.weights 0) ∈
        fixedPoints (sec4W1 a c a₀ c₀) ∩ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
      ⟨mem_fixedPoints_iff.mpr hstep.1.symm, (invSliceEquiv ha₀' hc₀' zs).1.2⟩
    have hw2 : (z.1.weights 2, z.2.weights 2) ∈
        fixedPoints (sec4W2 b d a₀ c₀) ∩ (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
      ⟨mem_fixedPoints_iff.mpr hstep.2.symm, (invSliceEquiv ha₀' hc₀' zs).2.2⟩
    rw [fixedPoints_sec4W1_inter_rect ha hc ha₀ hc₀] at hw1
    rw [fixedPoints_sec4W2_inter_rect hb hd ha₀ hc₀] at hw2
    exact ⟨hz, hw1, hw2⟩
  · rintro ⟨hz, hw1, hw2⟩
    let zs : ↥(sec4InvSlice a₀ c₀) := ⟨z, hz⟩
    have hw1' : (z.1.weights 0, z.2.weights 0) ∈
        fixedPoints (sec4W1 a c a₀ c₀) ∩ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) := by
      rw [fixedPoints_sec4W1_inter_rect ha hc ha₀ hc₀]
      exact hw1
    have hw2' : (z.1.weights 2, z.2.weights 2) ∈
        fixedPoints (sec4W2 b d a₀ c₀) ∩ (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) := by
      rw [fixedPoints_sec4W2_inter_rect hb hd ha₀ hc₀]
      exact hw2
    have hstep := invSliceEquiv_sec4V ha' hb' hc' hd' ha₀' hc₀' zs
    have hz1 : ((invSliceEquiv ha₀' hc₀' zs).1 : ℝ × ℝ) = (z.1.weights 0, z.2.weights 0) :=
      congr_arg Prod.fst (invSliceEquiv_apply ha₀' hc₀' zs)
    have hz2 : ((invSliceEquiv ha₀' hc₀' zs).2 : ℝ × ℝ) = (z.1.weights 2, z.2.weights 2) :=
      congr_arg Prod.snd (invSliceEquiv_apply ha₀' hc₀' zs)
    rw [hz1, hz2] at hstep
    have heq_sub :
        (⟨sec4V a b c d ha' hb' hc' hd' z,
            mapsTo_sec4V_sec4InvSlice ha' hb' hc' hd' a₀ c₀ hz⟩ :
          ↥(sec4InvSlice a₀ c₀)) = zs := by
      apply (invSliceEquiv ha₀' hc₀').injective
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact hstep.1.trans (mem_fixedPoints_iff.mp hw1'.1)
      · exact hstep.2.trans (mem_fixedPoints_iff.mp hw2'.1)
    exact ⟨congr_arg Subtype.val heq_sub, hz⟩

/-- **Erratum 4 witness (Section 4.1, `\ref{pro5}`, line 632)**: the corner state
`z₀ = (0, a₀, 1 - a₀, 0; 0, c₀, 1 - c₀, 0)` lies in `sec4InvSlice a₀ c₀`, is a fixed point of
`sec4V`, and is distinct from both corners `(0, a₀, 0, 1 - a₀; 0, c₀, 0, 1 - c₀)` and
`(a₀, 0, 1 - a₀, 0; c₀, 0, 1 - c₀, 0)` listed in line 632 of Proposition 5. -/
theorem erratum4_fixedPt_sec4V_not_listed {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ z₀ ∈ sec4InvSlice a₀ c₀,
      z₀.1.weights 0 = 0 ∧ z₀.1.weights 1 = a₀ ∧
      z₀.1.weights 2 = 1 - a₀ ∧ z₀.1.weights 3 = 0 ∧
      z₀.2.weights 0 = 0 ∧ z₀.2.weights 1 = c₀ ∧
      z₀.2.weights 2 = 1 - c₀ ∧ z₀.2.weights 3 = 0 ∧
      z₀ ∈ fixedPoints (sec4V a b c d ha hb hc hd) ∧
      (∀ z₁ ∈ sec4InvSlice a₀ c₀, z₁.1.weights 2 = 0 → z₀ ≠ z₁) ∧
      (∀ z₂ ∈ sec4InvSlice a₀ c₀, z₂.1.weights 0 = a₀ → z₀ ≠ z₂) := by
  let z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) :=
    (mkSimplexFin4 0 a₀ (1 - a₀) 0 le_rfl ha₀.1.le (sub_nonneg.mpr ha₀.2.le) le_rfl (by ring),
      mkSimplexFin4 0 c₀ (1 - c₀) 0 le_rfl hc₀.1.le (sub_nonneg.mpr hc₀.2.le) le_rfl (by ring))
  refine ⟨z₀, ⟨by simp [z₀], by simp [z₀], by simp [z₀], by simp [z₀]⟩,
    by simp [z₀], by simp [z₀], by simp [z₀], by simp [z₀],
    by simp [z₀], by simp [z₀], by simp [z₀], by simp [z₀], ?_, ?_, ?_⟩
  · rw [mem_fixedPoints_iff]
    ext i
    · fin_cases i
      · simp [z₀, weights_sec4V_fst_0]
      · simp [z₀, weights_sec4V_fst_1]
      · simp [z₀, weights_sec4V_fst_2]
      · simp [z₀, weights_sec4V_fst_3]
    · fin_cases i
      · simp [z₀, weights_sec4V_snd_0]
      · simp [z₀, weights_sec4V_snd_1]
      · simp [z₀, weights_sec4V_snd_2]
      · simp [z₀, weights_sec4V_snd_3]
  · intro z₁ _ hz1 heq
    have h2 := congr_arg (fun w : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) ↦ w.1.weights 2) heq
    simp [z₀, hz1] at h2
    linarith [ha₀.2]
  · intro z₂ _ hz2 heq
    have h0 := congr_arg (fun w : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) ↦ w.1.weights 0) heq
    simp [z₀, hz2] at h0
    linarith [ha₀.1]

end Sec4FixedPoints

/-! ### Section 4.2: Jacobian Classification of Fixed Points (Lines 662–673) -/

section Sec4Jacobian

/-- Explicit Fréchet derivative of `sec4W1 a c a₀ c₀` at any point `z : ℝ × ℝ`. -/
theorem hasFDerivAt_sec4W1 (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (sec4W1 a c a₀ c₀)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ -
          ((1 - a) * (c₀ - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - a) * z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          ((a * (a₀ - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            z.2 • (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ)))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ -
          (((1 - c) * (a₀ - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            z.2 • ((1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ)))) +
          ((c * (c₀ - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (c * z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
  have hfst : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hc0y : HasFDerivAt (fun w : ℝ × ℝ ↦ c₀ - w.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa using (hasFDerivAt_const c₀ z).fun_sub hsnd
  have ha0x : HasFDerivAt (fun w : ℝ × ℝ ↦ a₀ - w.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa using (hasFDerivAt_const a₀ z).fun_sub hfst
  have ht1 :
      HasFDerivAt (fun w : ℝ × ℝ ↦ (1 - a) * w.1 * (c₀ - w.2))
        (((1 - a) * (c₀ - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          ((1 - a) * z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert (hfst.const_mul (1 - a)).fun_mul hc0y using 1
    ext
    · simp; ring
    · simp
  have ht2 :
      HasFDerivAt (fun w : ℝ × ℝ ↦ a * (a₀ - w.1) * w.2)
        ((a * (a₀ - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          z.2 • (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ))) z :=
    (ha0x.const_mul a).fun_mul hsnd
  have hg1 :
      HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 - (1 - a) * w.1 * (c₀ - w.2) + a * (a₀ - w.1) * w.2)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ -
          ((1 - a) * (c₀ - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - a) * z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          ((a * (a₀ - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            z.2 • (a • (-ContinuousLinearMap.fst ℝ ℝ ℝ)))) z := by
    convert (hfst.fun_sub ht1).fun_add ht2 using 1
    ext <;> simp
  have hu1 :
      HasFDerivAt (fun w : ℝ × ℝ ↦ (1 - c) * (a₀ - w.1) * w.2)
        (((1 - c) * (a₀ - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          z.2 • ((1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ))) z :=
    (ha0x.const_mul (1 - c)).fun_mul hsnd
  have hu2 :
      HasFDerivAt (fun w : ℝ × ℝ ↦ c * w.1 * (c₀ - w.2))
        ((c * (c₀ - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (c * z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    convert (hfst.const_mul c).fun_mul hc0y using 1
    ext
    · simp; ring
    · simp
  have hg2 :
      HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 - (1 - c) * (a₀ - w.1) * w.2 + c * w.1 * (c₀ - w.2))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ -
          (((1 - c) * (a₀ - z.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            z.2 • ((1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ)))) +
          ((c * (c₀ - z.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (c * z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hsnd.fun_sub hu1).fun_add hu2
  exact hg1.prodMk hg2

/-- `sec4W1 a c a₀ c₀` is differentiable everywhere on `ℝ × ℝ`. -/
@[fun_prop]
theorem differentiableAt_sec4W1 (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    DifferentiableAt ℝ (sec4W1 a c a₀ c₀) z :=
  (hasFDerivAt_sec4W1 a c a₀ c₀ z).differentiableAt

/-- Explicit `2 × 2` Jacobian matrix `J_{W₁}(x, y)` of `sec4W1 a c a₀ c₀` (`J_{W₁}` on line 676). -/
theorem jacobiMatrix2D_sec4W1 (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    jacobiMatrix2D (sec4W1 a c a₀ c₀) z =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then 1 - (1 - a) * c₀ + (1 - 2 * a) * z.2 else a * a₀ + (1 - 2 * a) * z.1)
        else
          (if j = 0 then c * c₀ + (1 - 2 * c) * z.2 else 1 - (1 - c) * a₀ + (1 - 2 * c) * z.1) := by
  have hf := (hasFDerivAt_sec4W1 a c a₀ c₀ z).fderiv
  ext i j
  rw [jacobiMatrix2D_apply, hf]
  fin_cases i <;> fin_cases j <;>
    simp [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one] <;> ring

private lemma one_sub_trace_add_det_sec4W1 (a c a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    1 - (jacobiMatrix2D (sec4W1 a c a₀ c₀) z).trace +
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) z).det =
      (1 - a - c) * (a₀ * c₀ - c₀ * z.1 - a₀ * z.2) := by
  rw [jacobiMatrix2D_sec4W1]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.of_apply,
    ↓reduceIte, Fin.isValue, one_ne_zero]
  ring

private lemma trace_det_sec4W1_zero {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    1 - (jacobiMatrix2D (sec4W1 a c a₀ c₀) (0, 0)).trace +
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) (0, 0)).det =
      (1 - a - c) * a₀ * c₀ ∧
      0 < 1 + (jacobiMatrix2D (sec4W1 a c a₀ c₀) (0, 0)).trace +
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) (0, 0)).det ∧
      (jacobiMatrix2D (sec4W1 a c a₀ c₀) (0, 0)).det < 1 := by
  have h1a0 : 0 < 1 - a₀ := sub_pos.mpr ha₀.2
  have h1c0 : 0 < 1 - c₀ := sub_pos.mpr hc₀.2
  refine ⟨?_, ?_, ?_⟩
  · rw [one_sub_trace_add_det_sec4W1]
    ring
  · rw [jacobiMatrix2D_sec4W1]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.of_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero]
    have ht1 : 0 < a * c₀ * (2 - a₀) := mul_pos (mul_pos ha.1 hc₀.1) (by linarith)
    have ht2 : 0 < c * a₀ * (2 - c₀) := mul_pos (mul_pos hc.1 ha₀.1) (by linarith)
    have ht3 : 0 < a₀ * c₀ := mul_pos ha₀.1 hc₀.1
    linarith
  · have hc1 : c * (1 - c₀) < 1 := by
      have : c * (1 - c₀) < 1 * 1 := mul_lt_mul'' hc.2 (by linarith [hc₀.1]) hc.1.le h1c0.le
      linarith
    have hpos : 0 < c₀ * (1 - a) * (1 - a₀) + a₀ * (1 - c * (1 - c₀)) :=
      add_pos (mul_pos (mul_pos hc₀.1 (sub_pos.mpr ha.2)) h1a0) (mul_pos ha₀.1 (by linarith))
    have hdet :
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) (0, 0)).det =
          1 - (c₀ * (1 - a) * (1 - a₀) + a₀ * (1 - c * (1 - c₀))) := by
      rw [jacobiMatrix2D_sec4W1]
      simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
      ring
    linarith

private lemma trace_det_sec4W1_top {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    1 - (jacobiMatrix2D (sec4W1 a c a₀ c₀) (a₀, c₀)).trace +
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) (a₀, c₀)).det =
      (a + c - 1) * a₀ * c₀ ∧
      0 < 1 + (jacobiMatrix2D (sec4W1 a c a₀ c₀) (a₀, c₀)).trace +
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) (a₀, c₀)).det ∧
      (jacobiMatrix2D (sec4W1 a c a₀ c₀) (a₀, c₀)).det < 1 := by
  have h1a0 : 0 < 1 - a₀ := sub_pos.mpr ha₀.2
  have h1c0 : 0 < 1 - c₀ := sub_pos.mpr hc₀.2
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  refine ⟨?_, ?_, ?_⟩
  · rw [one_sub_trace_add_det_sec4W1]
    ring
  · rw [jacobiMatrix2D_sec4W1]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.of_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero]
    have ht1 : 0 < (1 - a) * c₀ * (2 - a₀) := mul_pos (mul_pos h1a hc₀.1) (by linarith)
    have ht2 : 0 < (1 - c) * a₀ * (2 - c₀) := mul_pos (mul_pos h1c ha₀.1) (by linarith)
    have ht3 : 0 < a₀ * c₀ := mul_pos ha₀.1 hc₀.1
    linarith
  · have hc1 : (1 - c) * (1 - c₀) < 1 := by
      have : (1 - c) * (1 - c₀) < 1 * 1 :=
        mul_lt_mul'' (by linarith [hc.1]) (by linarith [hc₀.1]) h1c.le h1c0.le
      linarith
    have hpos : 0 < c₀ * a * (1 - a₀) + a₀ * (1 - (1 - c) * (1 - c₀)) :=
      add_pos (mul_pos (mul_pos hc₀.1 ha.1) h1a0) (mul_pos ha₀.1 (by linarith))
    have hdet :
        (jacobiMatrix2D (sec4W1 a c a₀ c₀) (a₀, c₀)).det =
          1 - (c₀ * a * (1 - a₀) + a₀ * (1 - (1 - c) * (1 - c₀))) := by
      rw [jacobiMatrix2D_sec4W1]
      simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
      ring
    linarith

/-- Section 4.2 Proposition (part 1a): `(0, 0)` is an attracting fixed point of `sec4W1 a c a₀ c₀`
when `a + c < 1`. -/
theorem isAttractingFixedPt2D_sec4W1_zero {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : a + c < 1) :
    IsAttractingFixedPt2D (sec4W1 a c a₀ c₀) (0, 0) := by
  obtain ⟨hF1, hFm1, hC⟩ := trace_det_sec4W1_zero ha hc ha₀ hc₀
  have hfix : IsFixedPt (sec4W1 a c a₀ c₀) (0, 0) := by
    simp [IsFixedPt, sec4W1]
  exact isAttractingFixedPt2D_of_trace_det hfix (differentiableAt_sec4W1 a c a₀ c₀ (0, 0))
    (by rw [hF1]; exact mul_pos (mul_pos (by linarith) ha₀.1) hc₀.1) hFm1 hC

/-- Section 4.2 Proposition (part 1b): `(0, 0)` is a saddle fixed point of `sec4W1 a c a₀ c₀`
when `1 < a + c`. -/
theorem isSaddleFixedPt2D_sec4W1_zero {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : 1 < a + c) :
    IsSaddleFixedPt2D (sec4W1 a c a₀ c₀) (0, 0) := by
  obtain ⟨hF1, hFm1, _⟩ := trace_det_sec4W1_zero ha hc ha₀ hc₀
  have hfix : IsFixedPt (sec4W1 a c a₀ c₀) (0, 0) := by
    simp [IsFixedPt, sec4W1]
  exact isSaddleFixedPt2D_of_trace_det hfix (differentiableAt_sec4W1 a c a₀ c₀ (0, 0))
    (by rw [hF1]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) ha₀.1) hc₀.1)
    hFm1

/-- Section 4.2 Proposition (part 2a): `(a₀, c₀)` is an attracting fixed point of `sec4W1 a c a₀ c₀`
when `1 < a + c`. -/
theorem isAttractingFixedPt2D_sec4W1_top {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : 1 < a + c) :
    IsAttractingFixedPt2D (sec4W1 a c a₀ c₀) (a₀, c₀) := by
  obtain ⟨hF1, hFm1, hC⟩ := trace_det_sec4W1_top ha hc ha₀ hc₀
  have hfix : IsFixedPt (sec4W1 a c a₀ c₀) (a₀, c₀) := by
    simp [IsFixedPt, sec4W1]
  exact isAttractingFixedPt2D_of_trace_det hfix (differentiableAt_sec4W1 a c a₀ c₀ (a₀, c₀))
    (by rw [hF1]; exact mul_pos (mul_pos (sub_pos.mpr hac) ha₀.1) hc₀.1) hFm1 hC

/-- Section 4.2 Proposition (part 2b): `(a₀, c₀)` is a saddle fixed point of `sec4W1 a c a₀ c₀`
when `a + c < 1`. -/
theorem isSaddleFixedPt2D_sec4W1_top {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : a + c < 1) :
    IsSaddleFixedPt2D (sec4W1 a c a₀ c₀) (a₀, c₀) := by
  obtain ⟨hF1, hFm1, _⟩ := trace_det_sec4W1_top ha hc ha₀ hc₀
  have hfix : IsFixedPt (sec4W1 a c a₀ c₀) (a₀, c₀) := by
    simp [IsFixedPt, sec4W1]
  exact isSaddleFixedPt2D_of_trace_det hfix (differentiableAt_sec4W1 a c a₀ c₀ (a₀, c₀))
    (by rw [hF1]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hac) ha₀.1) hc₀.1)
    hFm1

/-- Section 4.2 Proposition (part 3): when `a + c = 1`, every point on `sec4CritCurve a c a₀ c₀`
is a non-hyperbolic fixed point of `sec4W1 a c a₀ c₀`. -/
theorem not_isHyperbolicFixedPt2D_sec4W1_critCurve {a c a₀ c₀ : ℝ} (hac : a + c = 1)
    {z : ℝ × ℝ} (_hz : z ∈ sec4CritCurve a c a₀ c₀) :
    ¬ IsHyperbolicFixedPt2D (sec4W1 a c a₀ c₀) z := by
  apply not_isHyperbolicFixedPt2D_of_trace_det
  rw [one_sub_trace_add_det_sec4W1]
  have h0 : 1 - a - c = 0 := by linarith
  rw [h0, zero_mul]

end Sec4Jacobian

/-! ### Section 4.3 and Section 5(c)–(d): Trajectory Limits and Biological Survival Laws -/

section Sec4LimitsAndBio

/-- **Theorem 2 (`\ref{wset}`, case `a + c < 1`)**: every trajectory of `sec4W1 a c a₀ c₀` in
`([0, a₀] × [0, c₀]) \ {(a₀, c₀)}` converges to `(0, 0)`. -/
theorem tendsto_sec4W1_iterate_of_lt {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : a + c < 1) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) \ {(a₀, c₀)}) :
    Tendsto (fun n ↦ (sec4W1 a c a₀ c₀)^[n] z₀) atTop (𝓝 (0, 0)) := by
  have inv : ∀ n, (sec4W1 a c a₀ c₀)^[n] z₀ ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀ := fun n ↦
    (sec4W1_mapsTo_closedRect (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hc)
      (Ioo_subset_Icc_self ha₀) (Ioo_subset_Icc_self hc₀)).iterate n hz₀.1
  let x : ℕ → ℝ := fun n ↦ ((sec4W1 a c a₀ c₀)^[n] z₀).1
  let y : ℕ → ℝ := fun n ↦ ((sec4W1 a c a₀ c₀)^[n] z₀).2
  let k : ℝ := (1 - a) / c
  have hk_gt : 1 < k := by
    rw [one_lt_div hc.1]
    linarith
  have hkc : k * c = 1 - a := div_mul_cancel₀ (1 - a) hc.1.ne'
  let L₁ : ℕ → ℝ := fun n ↦ x n + y n
  let L₂ : ℕ → ℝ := fun n ↦ x n + k * y n
  have hL₁_anti : Antitone L₁ := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hxn := (inv n).1
    have hyn := (inv n).2
    have hstep :
        L₁ (n + 1) - L₁ n =
          (a + c - 1) * (x n * (c₀ - y n) + (a₀ - x n) * y n) := by
      dsimp only [L₁, x, y]
      rw [Function.iterate_succ_apply', sec4W1_fst, sec4W1_snd]
      ring
    have hnonneg : 0 ≤ x n * (c₀ - y n) + (a₀ - x n) * y n :=
      add_nonneg (mul_nonneg hxn.1 (sub_nonneg.mpr hyn.2)) (mul_nonneg (sub_nonneg.mpr hxn.2) hyn.1)
    have hle : L₁ (n + 1) - L₁ n ≤ 0 := by
      rw [hstep]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hac.le) hnonneg
    linarith
  have hL₂_anti : Antitone L₂ := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hxn := (inv n).1
    have hyn := (inv n).2
    have hstep : L₂ (n + 1) - L₂ n = (1 - k) * (a₀ - x n) * y n := by
      dsimp only [L₂, k, x, y]
      rw [Function.iterate_succ_apply', sec4W1_fst, sec4W1_snd]
      field_simp [hc.1.ne']
      ring
    have hle : L₂ (n + 1) - L₂ n ≤ 0 := by
      rw [hstep]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk_gt.le) (sub_nonneg.mpr hxn.2)) hyn.1
    linarith
  have hL₁_bdd : BddBelow (Set.range L₁) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact add_nonneg (inv n).1.1 (inv n).2.1⟩
  have hL₂_bdd : BddBelow (Set.range L₂) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact add_nonneg (inv n).1.1 (mul_nonneg (zero_le_one.trans hk_gt.le)
      (inv n).2.1)⟩
  let l₁ : ℝ := ⨅ n, L₁ n
  let l₂ : ℝ := ⨅ n, L₂ n
  have hl₁ : Tendsto L₁ atTop (𝓝 l₁) := tendsto_atTop_ciInf hL₁_anti hL₁_bdd
  have hl₂ : Tendsto L₂ atTop (𝓝 l₂) := tendsto_atTop_ciInf hL₂_anti hL₂_bdd
  let yStar : ℝ := (l₂ - l₁) / (k - 1)
  let xStar : ℝ := l₁ - yStar
  have hk1 : k - 1 ≠ 0 := (sub_pos.mpr hk_gt).ne'
  have hy_eq : y = fun n ↦ (L₂ n - L₁ n) / (k - 1) := by
    ext n
    dsimp only [L₁, L₂]
    rw [eq_div_iff hk1]
    ring
  have hx_eq : x = fun n ↦ L₁ n - y n := by
    ext n
    dsimp only [L₁]
    ring
  have hy : Tendsto y atTop (𝓝 yStar) := by
    rw [hy_eq]
    exact (hl₂.sub hl₁).div_const (k - 1)
  have hx : Tendsto x atTop (𝓝 xStar) := by
    rw [hx_eq]
    exact hl₁.sub hy
  have hxy : Tendsto (fun n ↦ (sec4W1 a c a₀ c₀)^[n] z₀) atTop (𝓝 (xStar, yStar)) :=
    hx.prodMk_nhds hy
  have hxy_next : Tendsto (fun n ↦ (sec4W1 a c a₀ c₀)^[n + 1] z₀) atTop (𝓝 (xStar, yStar)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hxy
  have hxy_cont :
      Tendsto (fun n ↦ sec4W1 a c a₀ c₀ ((sec4W1 a c a₀ c₀)^[n] z₀)) atTop
        (𝓝 (sec4W1 a c a₀ c₀ (xStar, yStar))) :=
    ((continuous_sec4W1 a c a₀ c₀).tendsto (xStar, yStar)).comp hxy
  have hfix : sec4W1 a c a₀ c₀ (xStar, yStar) = (xStar, yStar) := by
    have hseq : (fun n ↦ (sec4W1 a c a₀ c₀)^[n + 1] z₀) =
        fun n ↦ sec4W1 a c a₀ c₀ ((sec4W1 a c a₀ c₀)^[n] z₀) := by
      ext n <;> rw [Function.iterate_succ_apply']
    rw [hseq] at hxy_next
    exact tendsto_nhds_unique hxy_cont hxy_next
  have hmem_rect : (xStar, yStar) ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀ :=
    ⟨⟨ge_of_tendsto hx (Eventually.of_forall fun n ↦ (inv n).1.1),
        le_of_tendsto hx (Eventually.of_forall fun n ↦ (inv n).1.2)⟩,
      ⟨ge_of_tendsto hy (Eventually.of_forall fun n ↦ (inv n).2.1),
        le_of_tendsto hy (Eventually.of_forall fun n ↦ (inv n).2.2)⟩⟩
  have hmem_fix :
      (xStar, yStar) ∈ fixedPoints (sec4W1 a c a₀ c₀) ∩ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
    ⟨hfix, hmem_rect⟩
  rw [fixedPoints_sec4W1_inter_rect ha hc ha₀ hc₀, ite_eq_left_iff.mpr fun h ↦ absurd hac.ne h]
    at hmem_fix
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_fix
  rcases hmem_fix with hzero | htop
  · rwa [← hzero]
  · exfalso
    have hl₁_le : l₁ ≤ L₁ 0 := ciInf_le hL₁_bdd 0
    have hl₁_eq : l₁ = xStar + yStar := by dsimp [xStar]; ring
    have htop1 : xStar = a₀ := congr_arg Prod.fst htop
    have htop2 : yStar = c₀ := congr_arg Prod.snd htop
    have hL₁_0 : L₁ 0 = z₀.1 + z₀.2 := rfl
    have hz_eq : z₀ = (a₀, c₀) := by
      ext <;> linarith [hz₀.1.1.2, hz₀.1.2.2]
    exact hz₀.2 hz_eq

/-- **Theorem 2 (`\ref{wset}`, case `1 < a + c`)**: every trajectory of `sec4W1 a c a₀ c₀` in
`([0, a₀] × [0, c₀]) \ {(0, 0)}` converges to `(a₀, c₀)`. -/
theorem tendsto_sec4W1_iterate_of_gt {a c a₀ c₀ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : 1 < a + c) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) \ {(0, 0)}) :
    Tendsto (fun n ↦ (sec4W1 a c a₀ c₀)^[n] z₀) atTop (𝓝 (a₀, c₀)) := by
  have hw₀ :
      (a₀ - z₀.1, c₀ - z₀.2) ∈ (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) \ {(a₀, c₀)} := by
    refine ⟨⟨⟨sub_nonneg.mpr hz₀.1.1.2, sub_le_self a₀ hz₀.1.1.1⟩,
        ⟨sub_nonneg.mpr hz₀.1.2.2, sub_le_self c₀ hz₀.1.2.1⟩⟩, ?_⟩
    intro heq
    apply hz₀.2
    ext
    · linarith [congr_arg Prod.fst heq]
    · linarith [congr_arg Prod.snd heq]
  have href := tendsto_sec4W1_iterate_of_lt ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
    ⟨sub_pos.mpr hc.2, sub_lt_self 1 hc.1⟩ ha₀ hc₀ (by linarith) hw₀
  have h1 := (tendsto_const_nhds (x := a₀)).sub (continuous_fst.tendsto (0, 0) |>.comp href)
  have h2 := (tendsto_const_nhds (x := c₀)).sub (continuous_snd.tendsto (0, 0) |>.comp href)
  have hprod :
      Tendsto (fun n ↦
          (a₀ - ((sec4W1 (1 - a) (1 - c) a₀ c₀)^[n] (a₀ - z₀.1, c₀ - z₀.2)).1,
            c₀ - ((sec4W1 (1 - a) (1 - c) a₀ c₀)^[n] (a₀ - z₀.1, c₀ - z₀.2)).2))
        atTop (𝓝 (a₀ - 0, c₀ - 0)) :=
    h1.prodMk_nhds h2
  have heq_fn :
      (fun n ↦
          (a₀ - ((sec4W1 (1 - a) (1 - c) a₀ c₀)^[n] (a₀ - z₀.1, c₀ - z₀.2)).1,
            c₀ - ((sec4W1 (1 - a) (1 - c) a₀ c₀)^[n] (a₀ - z₀.1, c₀ - z₀.2)).2)) =
        fun n ↦ (sec4W1 a c a₀ c₀)^[n] z₀ := by
    ext n <;> simp [← sec4W1_iterate_conj_reflect]
  rw [heq_fn, sub_zero, sub_zero] at hprod
  exact hprod

/-- **Theorem 3 (`\ref{wuvset}`, case `b + d < 1`)**: every trajectory of `sec4W2 b d a₀ c₀` in
`([0, 1 - a₀] × [0, 1 - c₀]) \ {(1 - a₀, 1 - c₀)}` converges to `(0, 0)`. -/
theorem tendsto_sec4W2_iterate_of_lt {b d a₀ c₀ : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hd : d ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hbd : b + d < 1) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) \ {(1 - a₀, 1 - c₀)}) :
    Tendsto (fun n ↦ (sec4W2 b d a₀ c₀)^[n] z₀) atTop (𝓝 (0, 0)) :=
  tendsto_sec4W1_iterate_of_lt hb hd ⟨sub_pos.mpr ha₀.2, sub_lt_self 1 ha₀.1⟩
    ⟨sub_pos.mpr hc₀.2, sub_lt_self 1 hc₀.1⟩ hbd hz₀

/-- **Theorem 3 (`\ref{wuvset}`, case `1 < b + d`)**: every trajectory of `sec4W2 b d a₀ c₀` in
`([0, 1 - a₀] × [0, 1 - c₀]) \ {(0, 0)}` converges to `(1 - a₀, 1 - c₀)`. -/
theorem tendsto_sec4W2_iterate_of_gt {b d a₀ c₀ : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hd : d ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hbd : 1 < b + d) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ (Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) \ {(0, 0)}) :
    Tendsto (fun n ↦ (sec4W2 b d a₀ c₀)^[n] z₀) atTop (𝓝 (1 - a₀, 1 - c₀)) :=
  tendsto_sec4W1_iterate_of_gt hb hd ⟨sub_pos.mpr ha₀.2, sub_lt_self 1 ha₀.1⟩
    ⟨sub_pos.mpr hc₀.2, sub_lt_self 1 hc₀.1⟩ hbd hz₀

private lemma tendsto_sec4V_of_tendsto_W1_W2 {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hc₀ : c₀ ∈ Icc (0 : ℝ) 1)
    {z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)} (hz₀ : z₀ ∈ sec4InvSlice a₀ c₀)
    {pStar : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀)}
    {qStar : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀))}
    (hp : Tendsto (fun n ↦ (sec4W1 a c a₀ c₀)^[n] (z₀.1.weights 0, z₀.2.weights 0))
      atTop (𝓝 pStar.1))
    (hq : Tendsto (fun n ↦ (sec4W2 b d a₀ c₀)^[n] (z₀.1.weights 2, z₀.2.weights 2))
      atTop (𝓝 qStar.1)) :
    Tendsto (fun n ↦ (sec4V a b c d ha hb hc hd)^[n] z₀) atTop
      (𝓝 ((invSliceEquiv ha₀ hc₀).symm (pStar, qStar)).1) := by
  let zs : ↥(sec4InvSlice a₀ c₀) := ⟨z₀, hz₀⟩
  let u : ℕ → ↥(sec4InvSlice a₀ c₀) := fun n ↦
    ⟨(sec4V a b c d ha hb hc hd)^[n] z₀,
      (mapsTo_sec4V_sec4InvSlice ha hb hc hd a₀ c₀).iterate n hz₀⟩
  have hz1 : (invSliceEquiv ha₀ hc₀ zs).1.1 = (z₀.1.weights 0, z₀.2.weights 0) :=
    congr_arg Prod.fst (invSliceEquiv_apply ha₀ hc₀ zs)
  have hz2 : (invSliceEquiv ha₀ hc₀ zs).2.1 = (z₀.1.weights 2, z₀.2.weights 2) :=
    congr_arg Prod.snd (invSliceEquiv_apply ha₀ hc₀ zs)
  have hu1 : Tendsto (fun n ↦ (invSliceEquiv ha₀ hc₀ (u n)).1.1) atTop (𝓝 pStar.1) := by
    rw [← hz1] at hp
    exact hp.congr fun n ↦ (invSliceEquiv_sec4V_iterate ha hb hc hd ha₀ hc₀ n zs).1.symm
  have hu2 : Tendsto (fun n ↦ (invSliceEquiv ha₀ hc₀ (u n)).2.1) atTop (𝓝 qStar.1) := by
    rw [← hz2] at hq
    exact hq.congr fun n ↦ (invSliceEquiv_sec4V_iterate ha hb hc hd ha₀ hc₀ n zs).2.symm
  have hu_eq : Tendsto (fun n ↦ invSliceEquiv ha₀ hc₀ (u n)) atTop (𝓝 (pStar, qStar)) :=
    (tendsto_subtype_rng.mpr hu1).prodMk_nhds (tendsto_subtype_rng.mpr hu2)
  have hu_sub : Tendsto u atTop (𝓝 ((invSliceEquiv ha₀ hc₀).symm (pStar, qStar))) := by
    have hcont := ((invSliceEquiv ha₀ hc₀).symm.continuous.tendsto (pStar, qStar)).comp hu_eq
    simpa [Function.comp_def] using hcont
  exact continuous_subtype_val.continuousAt.tendsto.comp hu_sub

/-- **Theorem 4 (`\ref{v2set}`)**: global convergence of `sec4V` trajectories on
`sec4InvSlice a₀ c₀` across all four non-critical parameter regimes `(a + c ≶ 1) × (b + d ≶ 1)`
away from the unstable corner planes. -/
theorem tendsto_sec4V_iterate {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    {z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)}
    (hz₀ : z₀ ∈ sec4InvSlice a₀ c₀) :
    let ha' := Ioo_subset_Icc_self ha
    let hb' := Ioo_subset_Icc_self hb
    let hc' := Ioo_subset_Icc_self hc
    let hd' := Ioo_subset_Icc_self hd
    (a + c < 1 → b + d < 1 →
      (z₀.1.weights 0, z₀.2.weights 0) ≠ (a₀, c₀) →
      (z₀.1.weights 2, z₀.2.weights 2) ≠ (1 - a₀, 1 - c₀) →
      ∃ zStar ∈ sec4InvSlice a₀ c₀,
        Tendsto (fun n ↦ (sec4V a b c d ha' hb' hc' hd')^[n] z₀) atTop (𝓝 zStar) ∧
        zStar.1.weights 0 = 0 ∧ zStar.1.weights 1 = a₀ ∧
        zStar.1.weights 2 = 0 ∧ zStar.1.weights 3 = 1 - a₀ ∧
        zStar.2.weights 0 = 0 ∧ zStar.2.weights 1 = c₀ ∧
        zStar.2.weights 2 = 0 ∧ zStar.2.weights 3 = 1 - c₀) ∧
    (a + c < 1 → 1 < b + d →
      (z₀.1.weights 0, z₀.2.weights 0) ≠ (a₀, c₀) →
      (z₀.1.weights 2, z₀.2.weights 2) ≠ (0, 0) →
      ∃ zStar ∈ sec4InvSlice a₀ c₀,
        Tendsto (fun n ↦ (sec4V a b c d ha' hb' hc' hd')^[n] z₀) atTop (𝓝 zStar) ∧
        zStar.1.weights 0 = 0 ∧ zStar.1.weights 1 = a₀ ∧
        zStar.1.weights 2 = 1 - a₀ ∧ zStar.1.weights 3 = 0 ∧
        zStar.2.weights 0 = 0 ∧ zStar.2.weights 1 = c₀ ∧
        zStar.2.weights 2 = 1 - c₀ ∧ zStar.2.weights 3 = 0) ∧
    (1 < a + c → b + d < 1 →
      (z₀.1.weights 0, z₀.2.weights 0) ≠ (0, 0) →
      (z₀.1.weights 2, z₀.2.weights 2) ≠ (1 - a₀, 1 - c₀) →
      ∃ zStar ∈ sec4InvSlice a₀ c₀,
        Tendsto (fun n ↦ (sec4V a b c d ha' hb' hc' hd')^[n] z₀) atTop (𝓝 zStar) ∧
        zStar.1.weights 0 = a₀ ∧ zStar.1.weights 1 = 0 ∧
        zStar.1.weights 2 = 0 ∧ zStar.1.weights 3 = 1 - a₀ ∧
        zStar.2.weights 0 = c₀ ∧ zStar.2.weights 1 = 0 ∧
        zStar.2.weights 2 = 0 ∧ zStar.2.weights 3 = 1 - c₀) ∧
    (1 < a + c → 1 < b + d →
      (z₀.1.weights 0, z₀.2.weights 0) ≠ (0, 0) →
      (z₀.1.weights 2, z₀.2.weights 2) ≠ (0, 0) →
      ∃ zStar ∈ sec4InvSlice a₀ c₀,
        Tendsto (fun n ↦ (sec4V a b c d ha' hb' hc' hd')^[n] z₀) atTop (𝓝 zStar) ∧
        zStar.1.weights 0 = a₀ ∧ zStar.1.weights 1 = 0 ∧
        zStar.1.weights 2 = 1 - a₀ ∧ zStar.1.weights 3 = 0 ∧
        zStar.2.weights 0 = c₀ ∧ zStar.2.weights 1 = 0 ∧
        zStar.2.weights 2 = 1 - c₀ ∧ zStar.2.weights 3 = 0) := by
  intro ha' hb' hc' hd'
  have ha₀' := Ioo_subset_Icc_self ha₀
  have hc₀' := Ioo_subset_Icc_self hc₀
  let zs : ↥(sec4InvSlice a₀ c₀) := ⟨z₀, hz₀⟩
  have hp_mem : (z₀.1.weights 0, z₀.2.weights 0) ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀ :=
    (invSliceEquiv ha₀' hc₀' zs).1.2
  have hq_mem :
      (z₀.1.weights 2, z₀.2.weights 2) ∈ Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀) :=
    (invSliceEquiv ha₀' hc₀' zs).2.2
  let p0 : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
    ⟨(0, 0), ⟨⟨le_rfl, ha₀.1.le⟩, ⟨le_rfl, hc₀.1.le⟩⟩⟩
  let pTop : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
    ⟨(a₀, c₀), ⟨⟨ha₀.1.le, le_rfl⟩, ⟨hc₀.1.le, le_rfl⟩⟩⟩
  let q0 : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
    ⟨(0, 0), ⟨⟨le_rfl, sub_nonneg.mpr ha₀.2.le⟩, ⟨le_rfl, sub_nonneg.mpr hc₀.2.le⟩⟩⟩
  let qTop : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
    ⟨(1 - a₀, 1 - c₀), ⟨⟨sub_nonneg.mpr ha₀.2.le, le_rfl⟩, ⟨sub_nonneg.mpr hc₀.2.le, le_rfl⟩⟩⟩
  refine ⟨fun hac hbd hp_ne hq_ne ↦ ?_, fun hac hbd hp_ne hq_ne ↦ ?_,
    fun hac hbd hp_ne hq_ne ↦ ?_, fun hac hbd hp_ne hq_ne ↦ ?_⟩
  · refine ⟨((invSliceEquiv ha₀' hc₀').symm (p0, q0)).1,
      ((invSliceEquiv ha₀' hc₀').symm (p0, q0)).2,
      tendsto_sec4V_of_tendsto_W1_W2 ha' hb' hc' hd' ha₀' hc₀' hz₀
        (tendsto_sec4W1_iterate_of_lt ha hc ha₀ hc₀ hac ⟨hp_mem, hp_ne⟩)
        (tendsto_sec4W2_iterate_of_lt hb hd ha₀ hc₀ hbd ⟨hq_mem, hq_ne⟩), ?_⟩
    simp [p0, q0]
  · refine ⟨((invSliceEquiv ha₀' hc₀').symm (p0, qTop)).1,
      ((invSliceEquiv ha₀' hc₀').symm (p0, qTop)).2,
      tendsto_sec4V_of_tendsto_W1_W2 ha' hb' hc' hd' ha₀' hc₀' hz₀
        (tendsto_sec4W1_iterate_of_lt ha hc ha₀ hc₀ hac ⟨hp_mem, hp_ne⟩)
        (tendsto_sec4W2_iterate_of_gt hb hd ha₀ hc₀ hbd ⟨hq_mem, hq_ne⟩), ?_⟩
    simp [p0, qTop]
  · refine ⟨((invSliceEquiv ha₀' hc₀').symm (pTop, q0)).1,
      ((invSliceEquiv ha₀' hc₀').symm (pTop, q0)).2,
      tendsto_sec4V_of_tendsto_W1_W2 ha' hb' hc' hd' ha₀' hc₀' hz₀
        (tendsto_sec4W1_iterate_of_gt ha hc ha₀ hc₀ hac ⟨hp_mem, hp_ne⟩)
        (tendsto_sec4W2_iterate_of_lt hb hd ha₀ hc₀ hbd ⟨hq_mem, hq_ne⟩), ?_⟩
    simp [pTop, q0]
  · refine ⟨((invSliceEquiv ha₀' hc₀').symm (pTop, qTop)).1,
      ((invSliceEquiv ha₀' hc₀').symm (pTop, qTop)).2,
      tendsto_sec4V_of_tendsto_W1_W2 ha' hb' hc' hd' ha₀' hc₀' hz₀
        (tendsto_sec4W1_iterate_of_gt ha hc ha₀ hc₀ hac ⟨hp_mem, hp_ne⟩)
        (tendsto_sec4W2_iterate_of_gt hb hd ha₀ hc₀ hbd ⟨hq_mem, hq_ne⟩), ?_⟩
    simp [pTop, qTop]

/-- **Section 5(c)**: in `sec4InvSlice a₀ c₀`, `sec4V` has finitely many (at most four)
equilibria when `a + c ≠ 1 ∧ b + d ≠ 1`, and infinitely many (a continuum of) equilibria when
`a + c = 1 ∨ b + d = 1`. -/
theorem sec4_equilibrium_dichotomy {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    let ha' := Ioo_subset_Icc_self ha
    let hb' := Ioo_subset_Icc_self hb
    let hc' := Ioo_subset_Icc_self hc
    let hd' := Ioo_subset_Icc_self hd
    (a + c ≠ 1 ∧ b + d ≠ 1 →
      (fixedPoints (sec4V a b c d ha' hb' hc' hd') ∩ sec4InvSlice a₀ c₀).Finite) ∧
    (a + c = 1 ∨ b + d = 1 →
      (fixedPoints (sec4V a b c d ha' hb' hc' hd') ∩ sec4InvSlice a₀ c₀).Infinite) := by
  intro ha' hb' hc' hd'
  have ha₀' := Ioo_subset_Icc_self ha₀
  have hc₀' := Ioo_subset_Icc_self hc₀
  refine ⟨fun ⟨hac, hbd⟩ ↦ ?_, fun hor ↦ ?_⟩
  · rw [fixedPoints_sec4V_inter_invSlice ha hb hc hd ha₀ hc₀,
      ite_eq_left_iff.mpr (fun h ↦ absurd hac h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hbd h)]
    let p0 : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
      ⟨(0, 0), ⟨⟨le_rfl, ha₀.1.le⟩, ⟨le_rfl, hc₀.1.le⟩⟩⟩
    let p1 : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
      ⟨(a₀, c₀), ⟨⟨ha₀.1.le, le_rfl⟩, ⟨hc₀.1.le, le_rfl⟩⟩⟩
    let q0 : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
      ⟨(0, 0), ⟨⟨le_rfl, sub_nonneg.mpr ha₀.2.le⟩, ⟨le_rfl, sub_nonneg.mpr hc₀.2.le⟩⟩⟩
    let q1 : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
      ⟨(1 - a₀, 1 - c₀),
        ⟨⟨sub_nonneg.mpr ha₀.2.le, le_rfl⟩, ⟨sub_nonneg.mpr hc₀.2.le, le_rfl⟩⟩⟩
    let S : Set (StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)) :=
      {((invSliceEquiv ha₀' hc₀').symm (p0, q0)).1,
        ((invSliceEquiv ha₀' hc₀').symm (p0, q1)).1,
        ((invSliceEquiv ha₀' hc₀').symm (p1, q0)).1,
        ((invSliceEquiv ha₀' hc₀').symm (p1, q1)).1}
    refine (Set.toFinite S).subset ?_
    rintro z ⟨hz, hw1, hw2⟩
    let zs : ↥(sec4InvSlice a₀ c₀) := ⟨z, hz⟩
    have hzs_eq : ((invSliceEquiv ha₀' hc₀').symm (invSliceEquiv ha₀' hc₀' zs)).1 = z :=
      congr_arg Subtype.val ((invSliceEquiv ha₀' hc₀').symm_apply_apply zs)
    have hz1 := congr_arg Prod.fst (invSliceEquiv_apply ha₀' hc₀' zs)
    have hz2 := congr_arg Prod.snd (invSliceEquiv_apply ha₀' hc₀' zs)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
    have hp_or :
        (invSliceEquiv ha₀' hc₀' zs).1 = p0 ∨ (invSliceEquiv ha₀' hc₀' zs).1 = p1 := by
      rcases hw1 with h | h <;> [left; right] <;> exact Subtype.ext (hz1.trans h)
    have hq_or :
        (invSliceEquiv ha₀' hc₀' zs).2 = q0 ∨ (invSliceEquiv ha₀' hc₀' zs).2 = q1 := by
      rcases hw2 with h | h <;> [left; right] <;> exact Subtype.ext (hz2.trans h)
    rw [← hzs_eq]
    rcases hp_or with hp | hp <;> rcases hq_or with hq | hq
    · have hpair : invSliceEquiv ha₀' hc₀' zs = (p0, q0) := Prod.ext hp hq
      simp [hpair, S]
    · have hpair : invSliceEquiv ha₀' hc₀' zs = (p0, q1) := Prod.ext hp hq
      simp [hpair, S]
    · have hpair : invSliceEquiv ha₀' hc₀' zs = (p1, q0) := Prod.ext hp hq
      simp [hpair, S]
    · have hpair : invSliceEquiv ha₀' hc₀' zs = (p1, q1) := Prod.ext hp hq
      simp [hpair, S]
  · rw [fixedPoints_sec4V_inter_invSlice ha hb hc hd ha₀ hc₀]
    rcases hor with hac | hbd
    · let q0 : ↥(Icc (0 : ℝ) (1 - a₀) ×ˢ Icc (0 : ℝ) (1 - c₀)) :=
        ⟨(0, 0), ⟨⟨le_rfl, sub_nonneg.mpr ha₀.2.le⟩, ⟨le_rfl, sub_nonneg.mpr hc₀.2.le⟩⟩⟩
      let f : Icc (0 : ℝ) a₀ → StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) := fun x ↦
        ((invSliceEquiv ha₀' hc₀').symm
          (⟨(x.1, c * c₀ * x.1 / (a * a₀ + (c - a) * x.1)),
              ⟨x.2, sec4CritCurve_snd_mem_Icc ha.1 hc.1 ha₀.1 hc₀.1.le x.2⟩⟩, q0)).1
      have hinj : Injective f := by
        intro x₁ x₂ hfx
        apply Subtype.ext
        have h0 := congr_arg
          (fun w : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) ↦ w.1.weights 0) hfx
        simpa [f] using h0
      have hsub :
          Set.range f ⊆
            {z ∈ sec4InvSlice a₀ c₀ |
              ((z.1.weights 0, z.2.weights 0) ∈
                if a + c ≠ 1 then {(0, 0), (a₀, c₀)} else sec4CritCurve a c a₀ c₀) ∧
              ((z.1.weights 2, z.2.weights 2) ∈
                if b + d ≠ 1 then {(0, 0), (1 - a₀, 1 - c₀)}
                else sec4CritCurve b d (1 - a₀) (1 - c₀))} := by
        rintro _ ⟨x, rfl⟩
        have hy_mem := sec4CritCurve_snd_mem_Icc ha.1 hc.1 ha₀.1 hc₀.1.le x.2
        refine ⟨((invSliceEquiv ha₀' hc₀').symm _).2, ?_, ?_⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hac h), mem_sec4CritCurve_iff]
          refine ⟨⟨by simp [f], by simpa [f] using hy_mem⟩, by simp [f]⟩
        · split_ifs
          · left; simp [f, q0]
          · rw [mem_sec4CritCurve_iff]
            (refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> simp [f, q0]) <;> linarith [ha₀.2, hc₀.2]
      have hinf : Infinite (Icc (0 : ℝ) a₀) := (Icc_infinite ha₀.1).to_subtype
      exact (Set.infinite_range_of_injective hinj).mono hsub
    · let p0 : ↥(Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) :=
        ⟨(0, 0), ⟨⟨le_rfl, ha₀.1.le⟩, ⟨le_rfl, hc₀.1.le⟩⟩⟩
      have ha₀1 : 0 < 1 - a₀ := sub_pos.mpr ha₀.2
      have hc₀1 : 0 ≤ 1 - c₀ := sub_nonneg.mpr hc₀.2.le
      let f : Icc (0 : ℝ) (1 - a₀) → StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) := fun u ↦
        ((invSliceEquiv ha₀' hc₀').symm
          (p0, ⟨(u.1, d * (1 - c₀) * u.1 / (b * (1 - a₀) + (d - b) * u.1)),
              ⟨u.2, sec4CritCurve_snd_mem_Icc hb.1 hd.1 ha₀1 hc₀1 u.2⟩⟩)).1
      have hinj : Injective f := by
        intro u₁ u₂ hfu
        apply Subtype.ext
        have h2 := congr_arg
          (fun w : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4) ↦ w.1.weights 2) hfu
        simpa [f] using h2
      have hsub :
          Set.range f ⊆
            {z ∈ sec4InvSlice a₀ c₀ |
              ((z.1.weights 0, z.2.weights 0) ∈
                if a + c ≠ 1 then {(0, 0), (a₀, c₀)} else sec4CritCurve a c a₀ c₀) ∧
              ((z.1.weights 2, z.2.weights 2) ∈
                if b + d ≠ 1 then {(0, 0), (1 - a₀, 1 - c₀)}
                else sec4CritCurve b d (1 - a₀) (1 - c₀))} := by
        rintro _ ⟨u, rfl⟩
        have hv_mem := sec4CritCurve_snd_mem_Icc hb.1 hd.1 ha₀1 hc₀1 u.2
        refine ⟨((invSliceEquiv ha₀' hc₀').symm _).2, ?_, ?_⟩
        · split_ifs
          · left; simp [f, p0]
          · rw [mem_sec4CritCurve_iff]
            (refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> simp [f, p0]) <;> linarith [ha₀.1, hc₀.1]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hbd h), mem_sec4CritCurve_iff]
          refine ⟨⟨by simp [f], by simpa [f] using hv_mem⟩, by simp [f]⟩
      have hinf : Infinite (Icc (0 : ℝ) (1 - a₀)) := (Icc_infinite ha₀1).to_subtype
      exact (Set.infinite_range_of_injective hinj).mono hsub

private lemma tendsto_sec4_weights_of_tendsto
    {u : ℕ → StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)}
    {zStar : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)}
    (hu : Tendsto u atTop (𝓝 zStar))
    {w0 w1 w2 w3 v0 v1 v2 v3 : ℝ}
    (h0 : zStar.1.weights 0 = w0) (h1 : zStar.1.weights 1 = w1)
    (h2 : zStar.1.weights 2 = w2) (h3 : zStar.1.weights 3 = w3)
    (g0 : zStar.2.weights 0 = v0) (g1 : zStar.2.weights 1 = v1)
    (g2 : zStar.2.weights 2 = v2) (g3 : zStar.2.weights 3 = v3) :
    Tendsto (fun n ↦ (u n).1.weights 0) atTop (𝓝 w0) ∧
      Tendsto (fun n ↦ (u n).1.weights 1) atTop (𝓝 w1) ∧
      Tendsto (fun n ↦ (u n).1.weights 2) atTop (𝓝 w2) ∧
      Tendsto (fun n ↦ (u n).1.weights 3) atTop (𝓝 w3) ∧
      Tendsto (fun n ↦ (u n).2.weights 0) atTop (𝓝 v0) ∧
      Tendsto (fun n ↦ (u n).2.weights 1) atTop (𝓝 v1) ∧
      Tendsto (fun n ↦ (u n).2.weights 2) atTop (𝓝 v2) ∧
      Tendsto (fun n ↦ (u n).2.weights 3) atTop (𝓝 v3) := by
  have hF : ∀ i : Fin 4, Tendsto (fun n ↦ (u n).1.weights i) atTop (𝓝 (zStar.1.weights i)) :=
    fun i ↦ (((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).tendsto zStar).comp hu
  have hM : ∀ i : Fin 4, Tendsto (fun n ↦ (u n).2.weights i) atTop (𝓝 (zStar.2.weights i)) :=
    fun i ↦ (((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd).tendsto zStar).comp hu
  exact ⟨h0 ▸ hF 0, h1 ▸ hF 1, h2 ▸ hF 2, h3 ▸ hF 3,
    g0 ▸ hM 0, g1 ▸ hM 1, g2 ▸ hM 2, g3 ▸ hM 3⟩

/-- **Section 5(d.1)**: when `a + c < 1` and `b + d < 1`, female and male types `2` and `4`
survive with positive probabilities `a₀, 1 - a₀` and `c₀, 1 - c₀`, while types `1` and `3`
disappear (`0`). -/
theorem sec4_bio_survival_lt_lt {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : a + c < 1) (hbd : b + d < 1)
    {z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)} (hz₀ : z₀ ∈ sec4InvSlice a₀ c₀)
    (hp : (z₀.1.weights 0, z₀.2.weights 0) ≠ (a₀, c₀))
    (hq : (z₀.1.weights 2, z₀.2.weights 2) ≠ (1 - a₀, 1 - c₀)) :
    let ha' := Ioo_subset_Icc_self ha; let hb' := Ioo_subset_Icc_self hb
    let hc' := Ioo_subset_Icc_self hc; let hd' := Ioo_subset_Icc_self hd
    Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 1) atTop (𝓝 a₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 3) atTop (𝓝 (1 - a₀)) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 1) atTop (𝓝 c₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 3) atTop
        (𝓝 (1 - c₀)) := by
  obtain ⟨_, _, htend, h0, h1, h2, h3, g0, g1, g2, g3⟩ :=
    (tendsto_sec4V_iterate ha hb hc hd ha₀ hc₀ hz₀).1 hac hbd hp hq
  exact tendsto_sec4_weights_of_tendsto htend h0 h1 h2 h3 g0 g1 g2 g3

/-- **Section 5(d.2)**: when `a + c < 1` and `1 < b + d`, female and male types `2` and `3`
survive with positive probabilities `a₀, 1 - a₀` and `c₀, 1 - c₀`, while types `1` and `4`
disappear (`0`). -/
theorem sec4_bio_survival_lt_gt {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : a + c < 1) (hbd : 1 < b + d)
    {z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)} (hz₀ : z₀ ∈ sec4InvSlice a₀ c₀)
    (hp : (z₀.1.weights 0, z₀.2.weights 0) ≠ (a₀, c₀))
    (hq : (z₀.1.weights 2, z₀.2.weights 2) ≠ (0, 0)) :
    let ha' := Ioo_subset_Icc_self ha; let hb' := Ioo_subset_Icc_self hb
    let hc' := Ioo_subset_Icc_self hc; let hd' := Ioo_subset_Icc_self hd
    Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 1) atTop (𝓝 a₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 2) atTop (𝓝 (1 - a₀)) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 3) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 1) atTop (𝓝 c₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 2) atTop (𝓝 (1 - c₀)) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 3) atTop (𝓝 0) := by
  obtain ⟨_, _, htend, h0, h1, h2, h3, g0, g1, g2, g3⟩ :=
    (tendsto_sec4V_iterate ha hb hc hd ha₀ hc₀ hz₀).2.1 hac hbd hp hq
  exact tendsto_sec4_weights_of_tendsto htend h0 h1 h2 h3 g0 g1 g2 g3

/-- **Section 5(d.3)**: when `1 < a + c` and `b + d < 1`, female and male types `1` and `4`
survive with positive probabilities `a₀, 1 - a₀` and `c₀, 1 - c₀`, while types `2` and `3`
disappear (`0`). -/
theorem sec4_bio_survival_gt_lt {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : 1 < a + c) (hbd : b + d < 1)
    {z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)} (hz₀ : z₀ ∈ sec4InvSlice a₀ c₀)
    (hp : (z₀.1.weights 0, z₀.2.weights 0) ≠ (0, 0))
    (hq : (z₀.1.weights 2, z₀.2.weights 2) ≠ (1 - a₀, 1 - c₀)) :
    let ha' := Ioo_subset_Icc_self ha; let hb' := Ioo_subset_Icc_self hb
    let hc' := Ioo_subset_Icc_self hc; let hd' := Ioo_subset_Icc_self hd
    Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 0) atTop (𝓝 a₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 3) atTop (𝓝 (1 - a₀)) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 0) atTop (𝓝 c₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 3) atTop
        (𝓝 (1 - c₀)) := by
  obtain ⟨_, _, htend, h0, h1, h2, h3, g0, g1, g2, g3⟩ :=
    (tendsto_sec4V_iterate ha hb hc hd ha₀ hc₀ hz₀).2.2.1 hac hbd hp hq
  exact tendsto_sec4_weights_of_tendsto htend h0 h1 h2 h3 g0 g1 g2 g3

/-- **Section 5(d.4)**: when `1 < a + c` and `1 < b + d`, female and male types `1` and `3`
survive with positive probabilities `a₀, 1 - a₀` and `c₀, 1 - c₀`, while types `2` and `4`
disappear (`0`). -/
theorem sec4_bio_survival_gt_gt {a b c d a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hac : 1 < a + c) (hbd : 1 < b + d)
    {z₀ : StdSimplex ℝ (Fin 4) × StdSimplex ℝ (Fin 4)} (hz₀ : z₀ ∈ sec4InvSlice a₀ c₀)
    (hp : (z₀.1.weights 0, z₀.2.weights 0) ≠ (0, 0))
    (hq : (z₀.1.weights 2, z₀.2.weights 2) ≠ (0, 0)) :
    let ha' := Ioo_subset_Icc_self ha; let hb' := Ioo_subset_Icc_self hb
    let hc' := Ioo_subset_Icc_self hc; let hd' := Ioo_subset_Icc_self hd
    Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 0) atTop (𝓝 a₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 2) atTop (𝓝 (1 - a₀)) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).1.weights 3) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 0) atTop (𝓝 c₀) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 2) atTop (𝓝 (1 - c₀)) ∧
      Tendsto (fun n ↦ ((sec4V a b c d ha' hb' hc' hd')^[n] z₀).2.weights 3) atTop (𝓝 0) := by
  obtain ⟨_, _, htend, h0, h1, h2, h3, g0, g1, g2, g3⟩ :=
    (tendsto_sec4V_iterate ha hb hc hd ha₀ hc₀ hz₀).2.2.2 hac hbd hp hq
  exact tendsto_sec4_weights_of_tendsto htend h0 h1 h2 h3 g0 g1 g2 g3

end Sec4LimitsAndBio

end Papers.arxiv_2303_03884
