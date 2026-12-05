module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan L. Cieśliński, Maciej Jurgielewicz, "On
   geometric interpretation of Euler's substitutions", arXiv:2310.12160 (v1),
   https://arxiv.org/abs/2310.12160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of the quadratic curve `y² = a x² + b x + c`

This module formalizes the geometric classification and characteristic points of the quadratic
curve `Q_{abc} = {(x, y) ∈ ℝ² | y² = a x² + b x + c}` from Sections 3.1–3.3 and Section 4 of
Jan L. Cieśliński and Maciej Jurgielewicz, *On geometric interpretation of Euler's substitutions*,
`arXiv:2310.12160v1`.

## Main declarations

* `Papers.arxiv_2310_12160.quadraticPoly`: the quadratic `a * x ^ 2 + b * x + c`.
* `Papers.arxiv_2310_12160.conicCurve`: the locus `Q_{abc} ⊆ ℝ × ℝ`.
* `Papers.arxiv_2310_12160.conicCenterX`, `conicVertexSqY`: the canonical center `p = -b / (2a)`
  and vertical intercept parameter `q = -discrim a b c / (4a)`.
* `Papers.arxiv_2310_12160.conicCurve_eq_empty_of_neg_of_discrim_neg`,
  `conicCurve_eq_singleton_of_neg_of_discrim_zero`,
  `conicCurve_ellipse_characterization`: elliptic classification (`a < 0`).
* `Papers.arxiv_2310_12160.conicCurve_parabola_iff`: parabolic characterization (`a = 0, b ≠ 0`).
* `Papers.arxiv_2310_12160.conicCurve_hyperbola_vertical_of_pos_of_discrim_neg`,
  `conicCurve_pair_lines_of_pos_of_discrim_zero`,
  `conicCurve_hyperbola_horizontal_of_pos_of_discrim_pos`: hyperbolic classification (`a > 0`).
* `Papers.arxiv_2310_12160.yIntercepts_mem_conicCurve`, `xIntercepts_mem_conicCurve`,
  `conicRoot₁_def`, `conicRoot₂_def`,
  `verticalExtrema_mem_conicCurve`, `verticalExtrema_ellipse_bounds`,
  `verticalExtrema_hyperbola_bounds`: characteristic points `V₁, V₂, R₁, R₂, M₁, M₂` on `Q_{abc}`.

## Source correspondence

* `CJ-Euler-substitutions-arxiv.tex` (`arXiv:2310.12160v1`), `\label{conic}`, Sec. 3.1–3.3,
  Sec. 4, Eq. `\label{ypq}`, and Figs. `\ref{elipsa}`, `\ref{hip}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_12160

/-! ### Quadratic polynomial, conic locus, and canonical vertex form -/

/-- The quadratic polynomial `a * x ^ 2 + b * x + c` appearing under the radical in Euler's
substitutions. -/
def quadraticPoly (a b c x : ℝ) : ℝ :=
  a * x ^ 2 + b * x + c

lemma quadraticPoly_def (a b c x : ℝ) :
    quadraticPoly a b c x = a * x ^ 2 + b * x + c :=
  rfl

/-- The quadratic curve `Q_{abc} = {(x, y) ∈ ℝ × ℝ | y ^ 2 = a * x ^ 2 + b * x + c}`. -/
def conicCurve (a b c : ℝ) : Set (ℝ × ℝ) :=
  {P : ℝ × ℝ | P.2 ^ 2 = quadraticPoly a b c P.1}

@[simp]
lemma mem_conicCurve_iff (a b c : ℝ) (P : ℝ × ℝ) :
    P ∈ conicCurve a b c ↔ P.2 ^ 2 = quadraticPoly a b c P.1 :=
  Iff.rfl

/-- The symmetry-axis coordinate `p = -b / (2 * a)` in the canonical form `a * (x - p)^2 + q`
for `a ≠ 0`. -/
def conicCenterX (a b : ℝ) : ℝ :=
  -b / (2 * a)

lemma conicCenterX_def (a b : ℝ) : conicCenterX a b = -b / (2 * a) := rfl

/-- The canonical constant term `q = -discrim a b c / (4 * a)` in `a * (x - p)^2 + q`
for `a ≠ 0`. -/
def conicVertexSqY (a b c : ℝ) : ℝ :=
  -discrim a b c / (4 * a)

lemma conicVertexSqY_def (a b c : ℝ) : conicVertexSqY a b c = -discrim a b c / (4 * a) := rfl

/-- Completing the square for `a ≠ 0`: `a x² + b x + c = a (x - p)² + q`, where `p = -b / (2a)`
and `q = -Δ / (4a)`. -/
theorem quadraticPoly_eq_vertex_form {a : ℝ} (ha : a ≠ 0) (b c x : ℝ) :
    quadraticPoly a b c x =
      a * (x - conicCenterX a b) ^ 2 + conicVertexSqY a b c := by
  rw [quadraticPoly_def, conicCenterX_def, conicVertexSqY_def, discrim]
  field_simp
  ring

/-- Expression for `c - b ^ 2 / (4 * a)` in terms of `conicVertexSqY` when `a ≠ 0`. -/
theorem sub_sq_div_four_mul_eq_conicVertexSqY {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    c - b ^ 2 / (4 * a) = conicVertexSqY a b c := by
  rw [conicVertexSqY_def, discrim]
  field_simp
  ring

/-- In the elliptic case `a < 0`, `c - b ^ 2 / (4 * a) = discrim a b c / (4 * |a|)`. -/
theorem elliptic_rhs_eq_discrim_div {a : ℝ} (ha : a < 0) (b c : ℝ) :
    c - b ^ 2 / (4 * a) = discrim a b c / (4 * |a|) := by
  have ha0 : a ≠ 0 := ha.ne
  rw [abs_of_neg ha, discrim]
  field_simp
  ring

/-- Elliptic canonical form (`a < 0`): `y ^ 2 = a * x ^ 2 + b * x + c` is equivalent to
`y ^ 2 + |a| * (x - b / (2 * |a|)) ^ 2 = c - b ^ 2 / (4 * a)`. -/
theorem elliptic_canonical_form {a : ℝ} (ha : a < 0) (b c x y : ℝ) :
    y ^ 2 = quadraticPoly a b c x ↔
      y ^ 2 + |a| * (x - b / (2 * |a|)) ^ 2 = c - b ^ 2 / (4 * a) := by
  rw [quadraticPoly_def, abs_of_neg ha]
  have ha0 : a ≠ 0 := ha.ne
  constructor <;> intro h
  · have h' : y ^ 2 + (-a) * (x - b / (2 * (-a))) ^ 2 - (c - b ^ 2 / (4 * a)) =
        y ^ 2 - (a * x ^ 2 + b * x + c) := by
      field_simp
      ring
    linarith
  · have h' : y ^ 2 - (a * x ^ 2 + b * x + c) =
        y ^ 2 + (-a) * (x - b / (2 * (-a))) ^ 2 - (c - b ^ 2 / (4 * a)) := by
      field_simp
      ring
    linarith

/-- Hyperbolic canonical form (`a > 0`): `y ^ 2 = a * x ^ 2 + b * x + c` is equivalent to
`y ^ 2 - a * (x + b / (2 * a)) ^ 2 = c - b ^ 2 / (4 * a)`. -/
theorem hyperbolic_canonical_form {a : ℝ} (ha : 0 < a) (b c x y : ℝ) :
    y ^ 2 = quadraticPoly a b c x ↔
      y ^ 2 - a * (x + b / (2 * a)) ^ 2 = c - b ^ 2 / (4 * a) := by
  rw [quadraticPoly_def]
  have ha0 : a ≠ 0 := ha.ne'
  constructor <;> intro h
  · have h' : y ^ 2 - a * (x + b / (2 * a)) ^ 2 - (c - b ^ 2 / (4 * a)) =
        y ^ 2 - (a * x ^ 2 + b * x + c) := by
      field_simp
      ring
    linarith
  · have h' : y ^ 2 - (a * x ^ 2 + b * x + c) =
        y ^ 2 - a * (x + b / (2 * a)) ^ 2 - (c - b ^ 2 / (4 * a)) := by
      field_simp
      ring
    linarith

/-! ### Geometric classification of `Q_{abc}` (Sections 3.1–3.3) -/

/-- Elliptic case with `Δ < 0` (`a < 0`): the conic `Q_{abc}` is empty. -/
theorem conicCurve_eq_empty_of_neg_of_discrim_neg {a b c : ℝ}
    (ha : a < 0) (hd : discrim a b c < 0) :
    conicCurve a b c = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_conicCurve_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  rw [elliptic_canonical_form ha, elliptic_rhs_eq_discrim_div ha] at h
  have hpos : 0 ≤ y ^ 2 + |a| * (x - b / (2 * |a|)) ^ 2 := by positivity
  have hneg : discrim a b c / (4 * |a|) < 0 :=
    div_neg_of_neg_of_pos hd (mul_pos (by positivity) (abs_pos.mpr ha.ne))
  linarith

/-- Elliptic case with `Δ = 0` (`a < 0`): the conic `Q_{abc}` is the single point
`{(b / (2 * |a|), 0)}`. -/
theorem conicCurve_eq_singleton_of_neg_of_discrim_zero {a b c : ℝ}
    (ha : a < 0) (hd : discrim a b c = 0) :
    conicCurve a b c = {(b / (2 * |a|), 0)} := by
  ext ⟨x, y⟩
  simp only [mem_conicCurve_iff, Set.mem_singleton_iff, Prod.ext_iff]
  rw [elliptic_canonical_form ha, elliptic_rhs_eq_discrim_div ha, hd, zero_div]
  have ha_abs : 0 < |a| := abs_pos.mpr ha.ne
  constructor
  · intro h
    have hy0 : y ^ 2 = 0 := by
      have h1 : 0 ≤ |a| * (x - b / (2 * |a|)) ^ 2 := by positivity
      have h2 : 0 ≤ y ^ 2 := sq_nonneg y
      linarith
    have hy : y = 0 := sq_eq_zero_iff.mp hy0
    have hx0 : (x - b / (2 * |a|)) ^ 2 = 0 := by
      rw [hy0, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left ha_abs.ne'
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx0), hy⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Elliptic case with `Δ > 0` (`a < 0`): `Q_{abc}` satisfies the standard ellipse equation
centered at `(conicCenterX a b, 0)`. -/
theorem conicCurve_ellipse_characterization {a b c : ℝ}
    (ha : a < 0) (hd : 0 < discrim a b c) (P : ℝ × ℝ) :
    P ∈ conicCurve a b c ↔
      (P.1 - conicCenterX a b) ^ 2 / (discrim a b c / (4 * a ^ 2)) +
        P.2 ^ 2 / conicVertexSqY a b c = 1 := by
  have ha0 : a ≠ 0 := ha.ne
  have hd0 : discrim a b c ≠ 0 := hd.ne'
  rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha0, conicVertexSqY_def]
  constructor <;> intro h
  · rw [h]
    field_simp
    ring
  · have hmul := congrArg (fun z => z * (-discrim a b c / (4 * a))) h
    field_simp at hmul ⊢
    linarith

/-- In the non-degenerate elliptic case (`a < 0`, `Δ > 0`), the ellipse `Q_{abc}` is nonempty
and bounded in both coordinates. -/
theorem conicCurve_ellipse_nonempty_and_bounded {a b c : ℝ}
    (ha : a < 0) (hd : 0 < discrim a b c) :
    (conicCurve a b c).Nonempty ∧
      ∀ P ∈ conicCurve a b c,
        |P.1 - conicCenterX a b| ≤ √(discrim a b c) / (2 * |a|) ∧
          |P.2| ≤ √(conicVertexSqY a b c) := by
  have hq_pos : 0 < conicVertexSqY a b c := by
    rw [conicVertexSqY_def, neg_div, neg_pos]
    exact div_neg_of_pos_of_neg hd (by linarith)
  refine ⟨⟨(conicCenterX a b, √(conicVertexSqY a b c)), ?_⟩, ?_⟩
  · simp [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha.ne, Real.sq_sqrt hq_pos.le]
  · intro P hP
    rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha.ne] at hP
    have hy_sq : P.2 ^ 2 ≤ conicVertexSqY a b c := by
      have hterm : a * (P.1 - conicCenterX a b) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
      linarith
    have hx_sq : (P.1 - conicCenterX a b) ^ 2 ≤ discrim a b c / (4 * a ^ 2) := by
      have hneg_a : 0 < -a := neg_pos.mpr ha
      have hle : (-a) * (P.1 - conicCenterX a b) ^ 2 ≤ conicVertexSqY a b c := by
        linarith [sq_nonneg P.2]
      rw [conicVertexSqY_def] at hle
      have hdiv : (P.1 - conicCenterX a b) ^ 2 ≤ (-discrim a b c / (4 * a)) / (-a) :=
        (le_div_iff₀' hneg_a).mpr hle
      refine hdiv.trans_eq ?_
      field_simp [ha.ne]
    constructor
    · have hr : √(discrim a b c / (4 * a ^ 2)) = √(discrim a b c) / (2 * |a|) := by
        rw [Real.sqrt_div hd.le, show (4 : ℝ) * a ^ 2 = (2 * |a|) ^ 2 by
          rw [mul_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
      rw [← hr, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hx_sq
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hy_sq

/-- Parabolic case (`a = 0`, `b ≠ 0`): `Q_{0bc}` is a parabola `x = (y ^ 2 - c) / b` symmetric
across the `x`-axis `y = 0`. -/
theorem conicCurve_parabola_iff {b c : ℝ} (hb : b ≠ 0) (P : ℝ × ℝ) :
    P ∈ conicCurve 0 b c ↔ P.1 = (P.2 ^ 2 - c) / b := by
  rw [mem_conicCurve_iff, quadraticPoly_def, zero_mul, zero_add]
  constructor <;> intro h
  · exact (eq_div_iff hb).mpr (by linarith)
  · rw [h, mul_div_cancel₀ _ hb]
    ring

/-- Symmetry of the parabolic conic `Q_{0bc}` across `y = 0`. -/
theorem conicCurve_parabola_symm (b c : ℝ) (P : ℝ × ℝ) :
    P ∈ conicCurve 0 b c ↔ (P.1, -P.2) ∈ conicCurve 0 b c := by
  simp only [mem_conicCurve_iff, neg_sq]

/-- Hyperbolic case with `Δ < 0` (`a > 0`): `Q_{abc}` is a hyperbola with vertices on the line
`x = -b / (2 * a)` and satisfying `y ^ 2 / q - (x - p) ^ 2 / (q / a) = 1`. -/
theorem conicCurve_hyperbola_vertical_of_pos_of_discrim_neg {a b c : ℝ}
    (ha : 0 < a) (hd : discrim a b c < 0) :
    (∀ P : ℝ × ℝ, P ∈ conicCurve a b c ↔
      P.2 ^ 2 / conicVertexSqY a b c -
        (P.1 - conicCenterX a b) ^ 2 / (conicVertexSqY a b c / a) = 1) ∧
      (∀ P ∈ conicCurve a b c, √(conicVertexSqY a b c) ≤ |P.2|) := by
  have hq_pos : 0 < conicVertexSqY a b c := by
    rw [conicVertexSqY_def, neg_div, neg_pos]
    exact div_neg_of_neg_of_pos hd (by positivity)
  have hqa_pos : 0 < conicVertexSqY a b c / a := div_pos hq_pos ha
  constructor
  · intro P
    rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha.ne']
    have ha0 : a ≠ 0 := ha.ne'
    have hq0 : conicVertexSqY a b c ≠ 0 := hq_pos.ne'
    constructor <;> intro h
    · rw [h]
      field_simp
      ring
    · have heq := congrArg (fun z => z * conicVertexSqY a b c) h
      field_simp at heq ⊢
      linarith
  · intro P hP
    rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha.ne'] at hP
    have hle : conicVertexSqY a b c ≤ P.2 ^ 2 := by
      have hterm : 0 ≤ a * (P.1 - conicCenterX a b) ^ 2 :=
        mul_nonneg ha.le (sq_nonneg _)
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle

/-- Hyperbolic degenerate case with `Δ = 0` (`a > 0`): `Q_{abc}` is the pair of intersecting
lines `y = ± √a * (x - p)` meeting at `(p, 0)`. -/
theorem conicCurve_pair_lines_of_pos_of_discrim_zero {a b c : ℝ}
    (ha : 0 < a) (hd : discrim a b c = 0) (P : ℝ × ℝ) :
    P ∈ conicCurve a b c ↔
      P.2 = √a * (P.1 - conicCenterX a b) ∨
        P.2 = -√a * (P.1 - conicCenterX a b) := by
  rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha.ne', conicVertexSqY_def, hd,
    neg_zero, zero_div, add_zero]
  have hsq : a * (P.1 - conicCenterX a b) ^ 2 = (√a * (P.1 - conicCenterX a b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg, neg_mul]

/-- Hyperbolic case with `Δ > 0` (`a > 0`): `Q_{abc}` is a hyperbola with vertices on the
`x`-axis and satisfying `(x - p) ^ 2 / (Δ / (4a²)) - y ^ 2 / (Δ / (4a)) = 1`. -/
theorem conicCurve_hyperbola_horizontal_of_pos_of_discrim_pos {a b c : ℝ}
    (ha : 0 < a) (hd : 0 < discrim a b c) :
    (∀ P : ℝ × ℝ, P ∈ conicCurve a b c ↔
      (P.1 - conicCenterX a b) ^ 2 / (discrim a b c / (4 * a ^ 2)) -
        P.2 ^ 2 / (discrim a b c / (4 * a)) = 1) ∧
      (∀ P ∈ conicCurve a b c, √(discrim a b c) / (2 * a) ≤ |P.1 - conicCenterX a b|) := by
  have hd0 : discrim a b c ≠ 0 := hd.ne'
  have ha0 : a ≠ 0 := ha.ne'
  constructor
  · intro P
    rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha0, conicVertexSqY_def]
    constructor <;> intro h
    · rw [h]
      field_simp
      ring
    · have heq := congrArg (fun z => z * (discrim a b c / (4 * a))) h
      field_simp at heq ⊢
      linarith
  · intro P hP
    rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha0, conicVertexSqY_def] at hP
    have hle : discrim a b c / (4 * a ^ 2) ≤ (P.1 - conicCenterX a b) ^ 2 := by
      have hy : 0 ≤ P.2 ^ 2 := sq_nonneg P.2
      have h1 : discrim a b c / (4 * a) ≤ a * (P.1 - conicCenterX a b) ^ 2 := by
        rw [neg_div] at hP
        linarith
      have h2 := (div_le_iff₀' ha).mpr h1
      refine le_of_eq_of_le ?_ h2
      field_simp
    have hr : √(discrim a b c / (4 * a ^ 2)) = √(discrim a b c) / (2 * a) := by
      rw [Real.sqrt_div hd.le, show (4 : ℝ) * a ^ 2 = (2 * a) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [← hr, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle

/-! ### Characteristic points `V₁, V₂, R₁, R₂, M₁, M₂` on `Q_{abc}` (Section 4) -/

/-- The first root `(-b + √Δ) / (2 * a)` of `a x² + b x + c` (`R₂` on the `x`-axis). -/
def conicRoot₁ (a b c : ℝ) : ℝ :=
  (-b + √(discrim a b c)) / (2 * a)

lemma conicRoot₁_def (a b c : ℝ) :
    conicRoot₁ a b c = (-b + √(discrim a b c)) / (2 * a) := rfl

/-- The second root `(-b - √Δ) / (2 * a)` of `a x² + b x + c` (`R₁` on the `x`-axis). -/
def conicRoot₂ (a b c : ℝ) : ℝ :=
  (-b - √(discrim a b c)) / (2 * a)

lemma conicRoot₂_def (a b c : ℝ) :
    conicRoot₂ a b c = (-b - √(discrim a b c)) / (2 * a) := rfl

/-- When `a ≠ 0` and `Δ ≥ 0`, `a x² + b x + c` factors as `a * (x - x₁) * (x - x₂)`. -/
theorem quadraticPoly_eq_factored {a : ℝ} (ha : a ≠ 0) (b c : ℝ)
    (hd : 0 ≤ discrim a b c) (x : ℝ) :
    quadraticPoly a b c x = a * (x - conicRoot₁ a b c) * (x - conicRoot₂ a b c) := by
  rw [quadraticPoly_def, conicRoot₁_def, conicRoot₂_def]
  have hsq : √(discrim a b c) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [Real.sq_sqrt hd, discrim]
  field_simp
  rw [show (a * x * 2 - (-b + √(discrim a b c))) * (a * x * 2 - (-b - √(discrim a b c))) =
    (2 * a * x + b) ^ 2 - √(discrim a b c) ^ 2 by ring, hsq]
  ring

/-- The roots `conicRoot₁` and `conicRoot₂` are distinct whenever `a ≠ 0` and `Δ > 0`. -/
theorem conicRoot₁_ne_conicRoot₂ {a b c : ℝ} (ha : a ≠ 0) (hd : 0 < discrim a b c) :
    conicRoot₁ a b c ≠ conicRoot₂ a b c := by
  rw [conicRoot₁_def, conicRoot₂_def, ne_eq, div_left_inj₀ (mul_ne_zero two_ne_zero ha)]
  have hs : 0 < √(discrim a b c) := Real.sqrt_pos.mpr hd
  linarith

/-- The `y`-axis intersection points `V₁ = (0, √c)` and `V₂ = (0, -√c)` belong to `Q_{abc}`
whenever `c ≥ 0`. -/
theorem yIntercepts_mem_conicCurve (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (0, √c) ∈ conicCurve a b c ∧ (0, -√c) ∈ conicCurve a b c := by
  simp only [mem_conicCurve_iff, quadraticPoly_def, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, neg_sq, Real.sq_sqrt hc, and_self]

/-- The `x`-axis intersection points `R₁, R₂ = (x_{1,2}, 0)` belong to `Q_{abc}` whenever
`a ≠ 0` and `Δ ≥ 0`. -/
theorem xIntercepts_mem_conicCurve {a b c : ℝ} (ha : a ≠ 0) (hd : 0 ≤ discrim a b c) :
    (conicRoot₁ a b c, 0) ∈ conicCurve a b c ∧ (conicRoot₂ a b c, 0) ∈ conicCurve a b c := by
  simp only [mem_conicCurve_iff, quadraticPoly_eq_factored ha b c hd, sub_self, mul_zero,
    zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, and_self]

/-- The vertical extrema `M₁ = (p, -√q)` and `M₂ = (p, √q)` belong to `Q_{abc}` whenever
`a ≠ 0` and `q = conicVertexSqY a b c ≥ 0`. -/
theorem verticalExtrema_mem_conicCurve {a b c : ℝ} (ha : a ≠ 0)
    (hq : 0 ≤ conicVertexSqY a b c) :
    (conicCenterX a b, -√(conicVertexSqY a b c)) ∈ conicCurve a b c ∧
      (conicCenterX a b, √(conicVertexSqY a b c)) ∈ conicCurve a b c := by
  simp only [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, neg_sq,
    Real.sq_sqrt hq, and_self]

/-- On an ellipse (`a < 0`, `Δ > 0`), `M₁ = (p, -√q)` minimizes `y` and `M₂ = (p, √q)` maximizes
`y` over all `(x, y) ∈ Q_{abc}`, with equality only at `x = p`. -/
theorem verticalExtrema_ellipse_bounds {a b c : ℝ} (ha : a < 0) (hd : 0 < discrim a b c) :
    let p := conicCenterX a b
    let q := conicVertexSqY a b c
    0 < q ∧ (p, -√q) ∈ conicCurve a b c ∧ (p, √q) ∈ conicCurve a b c ∧
      (∀ P ∈ conicCurve a b c, -√q ≤ P.2 ∧ P.2 ≤ √q) ∧
      (∀ P ∈ conicCurve a b c, (P.2 = √q ↔ P = (p, √q)) ∧ (P.2 = -√q ↔ P = (p, -√q))) := by
  intro p q
  have hq : 0 < q := by
    change 0 < conicVertexSqY a b c
    rw [conicVertexSqY_def, neg_div, neg_pos]
    exact div_neg_of_pos_of_neg hd (by linarith)
  have hmem := verticalExtrema_mem_conicCurve ha.ne hq.le
  refine ⟨hq, hmem.1, hmem.2, ?_, ?_⟩
  · intro P hP
    have hbd := (conicCurve_ellipse_nonempty_and_bounded ha hd).2 P hP
    exact abs_le.mp hbd.2
  · intro P hP
    rw [mem_conicCurve_iff, quadraticPoly_eq_vertex_form ha.ne] at hP
    change P.2 ^ 2 = a * (P.1 - p) ^ 2 + q at hP
    constructor
    · constructor
      · intro hy
        have hx : P.1 = p := by
          have : a * (P.1 - p) ^ 2 = 0 := by
            rw [hy, Real.sq_sqrt hq.le] at hP
            linarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left ha.ne))
        exact Prod.ext hx hy
      · rintro rfl; rfl
    · constructor
      · intro hy
        have hx : P.1 = p := by
          have : a * (P.1 - p) ^ 2 = 0 := by
            rw [hy, neg_sq, Real.sq_sqrt hq.le] at hP
            linarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left ha.ne))
        exact Prod.ext hx hy
      · rintro rfl; rfl

/-- On a vertical hyperbola (`a > 0`, `Δ < 0`), `M₂ = (p, √q)` minimizes `y` on the upper branch
`y > 0` and `M₁ = (p, -√q)` maximizes `y` on the lower branch `y < 0`. -/
theorem verticalExtrema_hyperbola_bounds {a b c : ℝ} (ha : 0 < a) (hd : discrim a b c < 0) :
    let p := conicCenterX a b
    let q := conicVertexSqY a b c
    0 < q ∧ (p, -√q) ∈ conicCurve a b c ∧ (p, √q) ∈ conicCurve a b c ∧
      ∀ P ∈ conicCurve a b c, (0 ≤ P.2 → √q ≤ P.2) ∧ (P.2 ≤ 0 → P.2 ≤ -√q) := by
  intro p q
  have hq : 0 < q := by
    change 0 < conicVertexSqY a b c
    rw [conicVertexSqY_def, neg_div, neg_pos]
    exact div_neg_of_neg_of_pos hd (by positivity)
  have hmem := verticalExtrema_mem_conicCurve ha.ne' hq.le
  refine ⟨hq, hmem.1, hmem.2, ?_⟩
  intro P hP
  have hbd := (conicCurve_hyperbola_vertical_of_pos_of_discrim_neg ha hd).2 P hP
  change √q ≤ |P.2| at hbd
  constructor
  · intro hy
    rwa [abs_of_nonneg hy] at hbd
  · intro hy
    rw [abs_of_nonpos hy] at hbd
    linarith

end Papers.arxiv_2310_12160
