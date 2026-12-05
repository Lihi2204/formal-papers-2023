module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Partha Pratim Roy, "The
   third Hankel determinant for inverse coefficients of starlike functions of order 1/2",
   arXiv:2307.02746 (v1), https://arxiv.org/abs/2307.02746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameterized Hankel Forms and Closed-Cuboid Optimization on $\Omega = [0, 2] \times [0, 1]^2$

This module formalizes the parameterization `\label{e-2.15}`, the triangle-inequality reduction
`\label{e-2.17}`, and the full closed-cuboid optimization over
$\Omega = [0, 2] \times [0, 1] \times [0, 1]$ from Section 2 of Ahamed and Roy
(`arXiv:2307.02746v1`):

1. **Exact parameterized complex forms**: both the inverse polynomial
   `hankelInvPoly` (representing `9216 * H₃(1)(f⁻¹)`) and the direct polynomial `hankelDirPoly`
   (representing `9216 * H₃(1)(f)`) expand cleanly in terms of `(c, δ, η, ρ)` via `g₁Inv`/`g₁Dir`,
   `g₂Param`, `g₃Param`, and `vParam` (correcting the printed misplacement of `2 c² δ²` outside
   `(4 - c²)²` in `\label{e-2.15}`).
2. **Modulus bounds**: triangle-inequality bounds for both `‖hankelInvPoly‖`
   (using `|36 - 13 c²|` rather than `36 - 13 c²`) and `‖hankelDirPoly‖` in terms of the unified
   cuboid majorant `cuboidMajorant c x y`.
3. **Closed-cuboid optimization (Cases 1–4)**: proofs that `cuboidMajorant c x y ≤ 1024` for all
   `(c, x, y) ∈ [0, 2] × [0, 1] × [0, 1]`, together with explicit Case 2 (`x = 1`, `x = 0`,
   `c = 0`), Case 3 (`c = 2`, `c = 0`, `x = 0`, `x = 1`, `y = 0`, `y = 1`), and Case 4 vertex
   evaluations (including `256 * Real.sqrt 6` on the edge `c = 0, y = 0`).

## Main declarations

- `Papers.arxiv_2307_02746.hankelInvPoly_def`, `Papers.arxiv_2307_02746.hankelDirPoly_def`,
  `Papers.arxiv_2307_02746.g₁Inv`, `Papers.arxiv_2307_02746.g₁Inv_def`,
  `Papers.arxiv_2307_02746.g₁Dir`, `Papers.arxiv_2307_02746.g₁Dir_def`,
  `Papers.arxiv_2307_02746.g₂Param`, `Papers.arxiv_2307_02746.g₂Param_def`,
  `Papers.arxiv_2307_02746.g₃Param`, `Papers.arxiv_2307_02746.g₃Param_def`,
  `Papers.arxiv_2307_02746.vParam`, `Papers.arxiv_2307_02746.vParam_def`
- `Papers.arxiv_2307_02746.hankelInvPoly_eq_param`,
  `Papers.arxiv_2307_02746.hankelDirPoly_eq_param`
- `Papers.arxiv_2307_02746.cuboidMajorant`, `Papers.arxiv_2307_02746.cuboidMajorant_def`,
  `Papers.arxiv_2307_02746.cuboidBoundInv`, `Papers.arxiv_2307_02746.cuboidBoundInv_def`,
  `Papers.arxiv_2307_02746.norm_hankelInvPoly_le_cuboidMajorant`,
  `Papers.arxiv_2307_02746.norm_hankelDirPoly_le_cuboidMajorant`
- `Papers.arxiv_2307_02746.cuboidMajorant_le_1024`,
  `Papers.arxiv_2307_02746.cuboidMajorant_zero_zero_one`,
  `Papers.arxiv_2307_02746.cuboidBoundInv_edge_x_one_le`,
  `Papers.arxiv_2307_02746.cuboidMajorant_edge_c_zero_y_zero_le`

## Source correspondence

In `main.tex` (`arXiv:2307.02746v1`):

- `\label{e-2.15}`: `Papers.arxiv_2307_02746.g₁Inv`, `Papers.arxiv_2307_02746.g₁Dir`,
  `Papers.arxiv_2307_02746.g₂Param`, `Papers.arxiv_2307_02746.g₃Param`,
  `Papers.arxiv_2307_02746.vParam`, `Papers.arxiv_2307_02746.hankelInvPoly_eq_param`,
  `Papers.arxiv_2307_02746.hankelDirPoly_eq_param`.
- `\label{e-2.17}` and Cases 1–4 (`main.tex:372-509`):
  `Papers.arxiv_2307_02746.cuboidMajorant`,
  `Papers.arxiv_2307_02746.norm_hankelInvPoly_le_cuboidMajorant`,
  `Papers.arxiv_2307_02746.norm_hankelDirPoly_le_cuboidMajorant`,
  `Papers.arxiv_2307_02746.cuboidMajorant_le_1024`,
  `Papers.arxiv_2307_02746.cuboidBoundInv_edge_x_one_le`,
  `Papers.arxiv_2307_02746.cuboidMajorant_edge_c_zero_y_zero_le`,
  `Papers.arxiv_2307_02746.cuboidMajorant_zero_zero_one`.

## Formalization notes

See `Papers/arxiv_2307_02746/README.md` (`## Formalization Notes`) for the misplaced `+ 2 c² δ²`
term in `\label{e-2.15}`, the missing `|·|` around `36 - 13 c²` in `h₁`, and the algebraic repairs
in Cases 2.1, 3.2, and 3.4.
-/

public section

open Complex

namespace Papers.arxiv_2307_02746

/-! ### Parameterized complex polynomials -/

section ParameterizedPolynomials

/-- Inverse-coefficient polynomial `17 c₁⁶ - ... - 256 c₃²` representing `9216 * H₃(1)(f⁻¹)`. -/
noncomputable def hankelInvPoly (c₁ c₂ c₃ c₄ : ℂ) : ℂ :=
  17 * c₁ ^ 6 - 102 * c₁ ^ 4 * c₂ + 32 * c₁ ^ 3 * c₃ + 180 * c₁ ^ 2 * c₂ ^ 2 -
    144 * c₁ ^ 2 * c₄ + 192 * c₁ * c₂ * c₃ - 216 * c₂ ^ 3 + 288 * c₂ * c₄ - 256 * c₃ ^ 2

/-- Direct-coefficient polynomial `-c₁⁶ + ... - 256 c₃²` representing `9216 * H₃(1)(f)`. -/
noncomputable def hankelDirPoly (c₁ c₂ c₃ c₄ : ℂ) : ℂ :=
  -(c₁ ^ 6) + 6 * c₁ ^ 4 * c₂ + 32 * c₁ ^ 3 * c₃ - 36 * c₁ ^ 2 * c₂ ^ 2 -
    144 * c₁ ^ 2 * c₄ + 192 * c₁ * c₂ * c₃ - 72 * c₂ ^ 3 + 288 * c₂ * c₄ - 256 * c₃ ^ 2

/-- Leading `η`-free term `g₁(c, δ)` for `9216 * H₃(1)(f⁻¹)` (with the `2 c² δ²` term properly
factored inside `(4 - c²)²`, matching line 468 of `main.tex`). -/
noncomputable def g₁Inv (c : ℝ) (δ : ℂ) : ℂ :=
  δ ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 *
    (2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ + 2 * (c : ℂ) ^ 2 * δ ^ 2)

/-- Leading `η`-free term for `9216 * H₃(1)(f)`. -/
noncomputable def g₁Dir (c : ℝ) (δ : ℂ) : ℂ :=
  δ ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 *
    (2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ + 2 * (c : ℂ) ^ 2 * δ ^ 2)

/-- Linear `η` coefficient `g₂(c, δ)` in `\label{e-2.15}`. -/
noncomputable def g₂Param (c : ℝ) (δ : ℂ) : ℂ :=
  -8 * (c : ℂ) * δ * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * (1 + δ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ)

/-- Quadratic `η²` coefficient `g₃(c, δ)` in `\label{e-2.15}`. -/
noncomputable def g₃Param (c : ℝ) (δ : ℂ) : ℂ :=
  -8 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * (8 + ((‖δ‖ ^ 2 : ℝ) : ℂ)) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ)

/-- Linear `ρ` coefficient `v(c, δ, η)` in `\label{e-2.15}`. -/
noncomputable def vParam (c : ℝ) (δ η : ℂ) : ℂ :=
  72 * δ * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `hankelInvPoly`. -/
theorem hankelInvPoly_def (c₁ c₂ c₃ c₄ : ℂ) :
    hankelInvPoly c₁ c₂ c₃ c₄ =
      17 * c₁ ^ 6 - 102 * c₁ ^ 4 * c₂ + 32 * c₁ ^ 3 * c₃ + 180 * c₁ ^ 2 * c₂ ^ 2 -
        144 * c₁ ^ 2 * c₄ + 192 * c₁ * c₂ * c₃ - 216 * c₂ ^ 3 + 288 * c₂ * c₄ - 256 * c₃ ^ 2 := by
  rw [hankelInvPoly]

/-- Definitional formula for `hankelDirPoly`. -/
theorem hankelDirPoly_def (c₁ c₂ c₃ c₄ : ℂ) :
    hankelDirPoly c₁ c₂ c₃ c₄ =
      -(c₁ ^ 6) + 6 * c₁ ^ 4 * c₂ + 32 * c₁ ^ 3 * c₃ - 36 * c₁ ^ 2 * c₂ ^ 2 -
        144 * c₁ ^ 2 * c₄ + 192 * c₁ * c₂ * c₃ - 72 * c₂ ^ 3 + 288 * c₂ * c₄ - 256 * c₃ ^ 2 := by
  rw [hankelDirPoly]

/-- Definitional formula for `g₁Inv`. -/
theorem g₁Inv_def (c : ℝ) (δ : ℂ) :
    g₁Inv c δ = δ ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 *
      (2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ + 2 * (c : ℂ) ^ 2 * δ ^ 2) := by
  rw [g₁Inv]

/-- Definitional formula for `g₁Dir`. -/
theorem g₁Dir_def (c : ℝ) (δ : ℂ) :
    g₁Dir c δ = δ ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 *
      (2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ + 2 * (c : ℂ) ^ 2 * δ ^ 2) := by
  rw [g₁Dir]

/-- Definitional formula for `g₂Param`. -/
theorem g₂Param_def (c : ℝ) (δ : ℂ) :
    g₂Param c δ =
      -8 * (c : ℂ) * δ * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * (1 + δ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) := by
  rw [g₂Param]

/-- Definitional formula for `g₃Param`. -/
theorem g₃Param_def (c : ℝ) (δ : ℂ) :
    g₃Param c δ =
      -8 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * (8 + ((‖δ‖ ^ 2 : ℝ) : ℂ)) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) := by
  rw [g₃Param]

/-- Definitional formula for `vParam`. -/
theorem vParam_def (c : ℝ) (δ η : ℂ) :
    vParam c δ η =
      72 * δ * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) := by
  rw [vParam]

/-- Exact substitution identity `\label{e-2.15}` for `hankelInvPoly` under the fourth-order
Carathéodory parameterization. -/
theorem hankelInvPoly_eq_param {c : ℝ} {c₂ c₃ c₄ δ η ρ : ℂ}
    (hc₂ : 2 * c₂ = (c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ))
    (hc₃ : 4 * c₃ = (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
      2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η)
    (hc₄ : 8 * c₄ = (c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
      4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
        ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) :
    hankelInvPoly (c : ℂ) c₂ c₃ c₄ =
      g₁Inv c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ := by
  have hc₂' : c₂ = ((c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ)) / 2 := by linear_combination hc₂ / 2
  have hc₃' : c₃ = ((c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
      2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η) / 4 := by
    linear_combination hc₃ / 4
  have hc₄' : c₄ = ((c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
      4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
        ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) / 8 := by
    linear_combination hc₄ / 8
  have hconj : ((‖δ‖ : ℂ) ^ 2) = δ * starRingEnd ℂ δ := by
    rw [mul_comm δ, conj_mul']
  rw [hankelInvPoly_def, hc₂', hc₃', hc₄']
  simp only [g₁Inv, g₂Param, g₃Param, vParam]
  push_cast
  rw [hconj]
  ring

/-- Exact substitution identity for `hankelDirPoly` under the fourth-order Carathéodory
parameterization. -/
theorem hankelDirPoly_eq_param {c : ℝ} {c₂ c₃ c₄ δ η ρ : ℂ}
    (hc₂ : 2 * c₂ = (c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ))
    (hc₃ : 4 * c₃ = (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
      2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η)
    (hc₄ : 8 * c₄ = (c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
      4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
        ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) :
    hankelDirPoly (c : ℂ) c₂ c₃ c₄ =
      g₁Dir c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ := by
  have hc₂' : c₂ = ((c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ)) / 2 := by linear_combination hc₂ / 2
  have hc₃' : c₃ = ((c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
      2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η) / 4 := by
    linear_combination hc₃ / 4
  have hc₄' : c₄ = ((c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
      4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
        ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) / 8 := by
    linear_combination hc₄ / 8
  have hconj : ((‖δ‖ : ℂ) ^ 2) = δ * starRingEnd ℂ δ := by
    rw [mul_comm δ, conj_mul']
  rw [hankelDirPoly_def, hc₂', hc₃', hc₄']
  simp only [g₁Dir, g₂Param, g₃Param, vParam]
  push_cast
  rw [hconj]
  ring

end ParameterizedPolynomials

/-! ### Triangle-inequality reduction and unified cuboid majorant -/

section CuboidMajorant

/-- Repaired real cuboid upper majorant function, using the non-negative
absolute bound `36 + 13 c²` dominating both `|36 - 13 c²|` (inverse determinant) and
`36 - 5 c²` (direct determinant) across all `c ∈ [0, 2]`. -/
def cuboidMajorant (c x y : ℝ) : ℝ :=
  x ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + (36 + 13 * c ^ 2) * x + 2 * c ^ 2 * x ^ 2) +
    8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) * y +
    8 * (4 - c ^ 2) ^ 2 * (8 + x ^ 2) * (1 - x ^ 2) * y ^ 2 +
    72 * x * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2)

/-- Repaired exact triangle-inequality majorant `M_inv(c, x, y)` for `‖hankelInvPoly‖`
(with `|36 - 13 c²|` replacing `36 - 13 c²`). -/
def cuboidBoundInv (c x y : ℝ) : ℝ :=
  x ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + |36 - 13 * c ^ 2| * x + 2 * c ^ 2 * x ^ 2) +
    8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) * y +
    8 * (4 - c ^ 2) ^ 2 * (8 + x ^ 2) * (1 - x ^ 2) * y ^ 2 +
    72 * x * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2)

/-- Definitional formula for `cuboidMajorant`. -/
theorem cuboidMajorant_def (c x y : ℝ) :
    cuboidMajorant c x y =
      x ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + (36 + 13 * c ^ 2) * x + 2 * c ^ 2 * x ^ 2) +
        8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) * y +
        8 * (4 - c ^ 2) ^ 2 * (8 + x ^ 2) * (1 - x ^ 2) * y ^ 2 +
        72 * x * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2) := by
  rw [cuboidMajorant]

/-- Definitional formula for `cuboidBoundInv`. -/
theorem cuboidBoundInv_def (c x y : ℝ) :
    cuboidBoundInv c x y =
      x ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + |36 - 13 * c ^ 2| * x + 2 * c ^ 2 * x ^ 2) +
        8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) * y +
        8 * (4 - c ^ 2) ^ 2 * (8 + x ^ 2) * (1 - x ^ 2) * y ^ 2 +
        72 * x * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2) := by
  rw [cuboidBoundInv]

/-- `cuboidBoundInv c x y ≤ cuboidMajorant c x y` whenever `0 ≤ x`. -/
theorem cuboidBoundInv_le_cuboidMajorant {c x y : ℝ} (hx : 0 ≤ x) :
    cuboidBoundInv c x y ≤ cuboidMajorant c x y := by
  have habs : |36 - 13 * c ^ 2| ≤ 36 + 13 * c ^ 2 := by
    calc |36 - 13 * c ^ 2| ≤ |36| + |13 * c ^ 2| := abs_sub 36 (13 * c ^ 2)
      _ = 36 + 13 * c ^ 2 := by
          rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
  unfold cuboidBoundInv cuboidMajorant
  gcongr

private lemma norm_g2_g3_v_bounds {c : ℝ} (hc : 0 ≤ c) {δ η ρ : ℂ}
    (hδ : ‖δ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1) :
    ‖g₂Param c δ * η‖ ≤
        8 * c * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 + ‖δ‖) * (1 - ‖δ‖ ^ 2) * ‖η‖ ∧
      ‖g₃Param c δ * η ^ 2‖ ≤
        8 * (4 - c ^ 2) ^ 2 * (8 + ‖δ‖ ^ 2) * (1 - ‖δ‖ ^ 2) * ‖η‖ ^ 2 ∧
      ‖vParam c δ η * ρ‖ ≤
        72 * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 - ‖δ‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
  have h1δ : 0 ≤ 1 - ‖δ‖ ^ 2 := by nlinarith [norm_nonneg δ]
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  have hg2 : ‖g₂Param c δ * η‖ ≤
      8 * c * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 + ‖δ‖) * (1 - ‖δ‖ ^ 2) * ‖η‖ := by
    rw [g₂Param]
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg hc, Real.norm_of_nonneg h1δ, Real.norm_eq_abs, sq_abs]
    have h1d : ‖1 + δ‖ ≤ 1 + ‖δ‖ := (norm_add_le 1 δ).trans_eq (by rw [norm_one])
    gcongr
  have hg3 : ‖g₃Param c δ * η ^ 2‖ ≤
      8 * (4 - c ^ 2) ^ 2 * (8 + ‖δ‖ ^ 2) * (1 - ‖δ‖ ^ 2) * ‖η‖ ^ 2 := by
    rw [g₃Param, show (8 : ℂ) + ((‖δ‖ ^ 2 : ℝ) : ℂ) = ((8 + ‖δ‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg (by positivity : 0 ≤ 8 + ‖δ‖ ^ 2),
      Real.norm_of_nonneg h1δ, Real.norm_eq_abs, sq_abs]
    exact le_rfl
  have hv : ‖vParam c δ η * ρ‖ ≤
      72 * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 - ‖δ‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
    rw [vParam]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_pow,
      Real.norm_of_nonneg h1δ, Real.norm_of_nonneg h1η, Real.norm_eq_abs, sq_abs]
    have hpref : 0 ≤ 72 * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 - ‖δ‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
      positivity
    calc 72 * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 - ‖δ‖ ^ 2) * (1 - ‖η‖ ^ 2) * ‖ρ‖
        ≤ 72 * ‖δ‖ * (4 - c ^ 2) ^ 2 * (1 - ‖δ‖ ^ 2) * (1 - ‖η‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hρ hpref
      _ = _ := mul_one _
  exact ⟨hg2, hg3, hv⟩

/-- Triangle-inequality bound `\label{e-2.17}` for `hankelInvPoly` in terms of `cuboidBoundInv`
and `cuboidMajorant`. -/
theorem norm_hankelInvPoly_le_cuboidMajorant {c : ℝ} (hc : 0 ≤ c) {c₂ c₃ c₄ δ η ρ : ℂ}
    (hδ : ‖δ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1)
    (hc₂ : 2 * c₂ = (c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ))
    (hc₃ : 4 * c₃ = (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
      2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η)
    (hc₄ : 8 * c₄ = (c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
      4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
        ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) :
    ‖hankelInvPoly (c : ℂ) c₂ c₃ c₄‖ ≤ cuboidBoundInv c ‖δ‖ ‖η‖ ∧
      ‖hankelInvPoly (c : ℂ) c₂ c₃ c₄‖ ≤ cuboidMajorant c ‖δ‖ ‖η‖ := by
  rw [hankelInvPoly_eq_param hc₂ hc₃ hc₄]
  obtain ⟨hg2, hg3, hv⟩ := norm_g2_g3_v_bounds hc hδ hη hρ
  have hg1 : ‖g₁Inv c δ‖ ≤
      ‖δ‖ ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + |36 - 13 * c ^ 2| * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2) := by
    rw [g₁Inv, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hinner : ‖2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ +
        2 * (c : ℂ) ^ 2 * δ ^ 2‖ ≤
        2 * c ^ 2 + |36 - 13 * c ^ 2| * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2 := by
      have h1 : ‖2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ‖ ≤
          2 * c ^ 2 + |36 - 13 * c ^ 2| * ‖δ‖ := by
        calc ‖2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ‖
            ≤ ‖2 * (c : ℂ) ^ 2‖ + ‖((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ‖ := norm_sub_le _ _
          _ = 2 * c ^ 2 + |36 - 13 * c ^ 2| * ‖δ‖ := by
              rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ + 2 * (c : ℂ) ^ 2 * δ ^ 2‖
          ≤ ‖2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ‖ +
              ‖2 * (c : ℂ) ^ 2 * δ ^ 2‖ := norm_add_le _ _
        _ ≤ 2 * c ^ 2 + |36 - 13 * c ^ 2| * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2 := by
            gcongr
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
              Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have htri : ‖g₁Inv c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ‖ ≤
      ‖g₁Inv c δ‖ + ‖g₂Param c δ * η‖ + ‖g₃Param c δ * η ^ 2‖ + ‖vParam c δ η * ρ‖ := by
    calc ‖g₁Inv c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ‖
        ≤ ‖g₁Inv c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2‖ + ‖vParam c δ η * ρ‖ :=
          norm_add_le _ _
      _ ≤ (‖g₁Inv c δ + g₂Param c δ * η‖ + ‖g₃Param c δ * η ^ 2‖) + ‖vParam c δ η * ρ‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖g₁Inv c δ‖ + ‖g₂Param c δ * η‖ + ‖g₃Param c δ * η ^ 2‖ + ‖vParam c δ η * ρ‖ := by
          gcongr; exact norm_add_le _ _
  have hinv : ‖g₁Inv c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ‖ ≤
      cuboidBoundInv c ‖δ‖ ‖η‖ := by
    unfold cuboidBoundInv
    linarith
  exact ⟨hinv, hinv.trans (cuboidBoundInv_le_cuboidMajorant (norm_nonneg δ))⟩

/-- Triangle-inequality bound for `hankelDirPoly` in terms of `cuboidMajorant`. -/
theorem norm_hankelDirPoly_le_cuboidMajorant {c : ℝ} (hc : 0 ≤ c) (hc₂_le : c ≤ 2)
    {c₂ c₃ c₄ δ η ρ : ℂ} (hδ : ‖δ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1)
    (hc₂ : 2 * c₂ = (c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ))
    (hc₃ : 4 * c₃ = (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
      2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η)
    (hc₄ : 8 * c₄ = (c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
      4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
        ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 - ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) :
    ‖hankelDirPoly (c : ℂ) c₂ c₃ c₄‖ ≤ cuboidMajorant c ‖δ‖ ‖η‖ := by
  rw [hankelDirPoly_eq_param hc₂ hc₃ hc₄]
  obtain ⟨hg2, hg3, hv⟩ := norm_g2_g3_v_bounds hc hδ hη hρ
  have h36 : 0 ≤ 36 - 5 * c ^ 2 := by nlinarith
  have hg1 : ‖g₁Dir c δ‖ ≤
      ‖δ‖ ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + (36 + 13 * c ^ 2) * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2) := by
    rw [g₁Dir, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hinner : ‖2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ +
        2 * (c : ℂ) ^ 2 * δ ^ 2‖ ≤
        2 * c ^ 2 + (36 + 13 * c ^ 2) * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2 := by
      have h1 : ‖2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ‖ ≤
          2 * c ^ 2 + (36 - 5 * c ^ 2) * ‖δ‖ := by
        calc ‖2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ‖
            ≤ ‖2 * (c : ℂ) ^ 2‖ + ‖((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ‖ := norm_add_le _ _
          _ = 2 * c ^ 2 + (36 - 5 * c ^ 2) * ‖δ‖ := by
              rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg h36]
      calc ‖2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ + 2 * (c : ℂ) ^ 2 * δ ^ 2‖
          ≤ ‖2 * (c : ℂ) ^ 2 + ((36 - 5 * c ^ 2 : ℝ) : ℂ) * δ‖ +
              ‖2 * (c : ℂ) ^ 2 * δ ^ 2‖ := norm_add_le _ _
        _ ≤ 2 * c ^ 2 + (36 - 5 * c ^ 2) * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2 := by
            gcongr
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
              Complex.norm_real, Real.norm_of_nonneg hc]
        _ ≤ 2 * c ^ 2 + (36 + 13 * c ^ 2) * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2 := by
            have hle : (36 - 5 * c ^ 2) * ‖δ‖ ≤ (36 + 13 * c ^ 2) * ‖δ‖ :=
              mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg δ)
            linarith
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have htri : ‖g₁Dir c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ‖ ≤
      ‖g₁Dir c δ‖ + ‖g₂Param c δ * η‖ + ‖g₃Param c δ * η ^ 2‖ + ‖vParam c δ η * ρ‖ := by
    calc ‖g₁Dir c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2 + vParam c δ η * ρ‖
        ≤ ‖g₁Dir c δ + g₂Param c δ * η + g₃Param c δ * η ^ 2‖ + ‖vParam c δ η * ρ‖ :=
          norm_add_le _ _
      _ ≤ (‖g₁Dir c δ + g₂Param c δ * η‖ + ‖g₃Param c δ * η ^ 2‖) + ‖vParam c δ η * ρ‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖g₁Dir c δ‖ + ‖g₂Param c δ * η‖ + ‖g₃Param c δ * η ^ 2‖ + ‖vParam c δ η * ρ‖ := by
          gcongr; exact norm_add_le _ _
  unfold cuboidMajorant
  linarith

end CuboidMajorant

/-! ### Closed-cuboid optimization on $\Omega = [0, 2] \times [0, 1] \times [0, 1]$ (Cases 1–4) -/

section CuboidOptimization

/-- Monotonicity in `y ∈ [0, 1]`: for all `(c, x, y) ∈ [0, 2] × [0, 1] × [0, 1]`,
`cuboidMajorant c x y ≤ cuboidMajorant c x 1`. -/
theorem cuboidMajorant_le_at_y_one {c x y : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    cuboidMajorant c x y ≤ cuboidMajorant c x 1 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hpref : 0 ≤ (4 - c ^ 2) ^ 2 := by positivity
  have hlin : 0 ≤ 8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) := by
    have : 0 ≤ c := hc.1
    have : 0 ≤ x := hx.1
    positivity
  have hy_term : 8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) * y ≤
      8 * c * x * (4 - c ^ 2) ^ 2 * (1 + x) * (1 - x ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hy.2 hlin
  have hdiff : (8 * (4 - c ^ 2) ^ 2 * (8 + x ^ 2) * (1 - x ^ 2) * 1 ^ 2 +
      72 * x * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - 1 ^ 2)) -
      (8 * (4 - c ^ 2) ^ 2 * (8 + x ^ 2) * (1 - x ^ 2) * y ^ 2 +
      72 * x * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2)) =
      8 * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2) * ((8 - x) * (1 - x)) := by ring
  have hnn : 0 ≤ 8 * (4 - c ^ 2) ^ 2 * (1 - x ^ 2) * (1 - y ^ 2) * ((8 - x) * (1 - x)) := by
    have h8x : 0 ≤ 8 - x := by linarith [hx.2]
    have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
    positivity
  unfold cuboidMajorant
  linarith

/-- Global maximum on the cuboid `Ω = [0, 2] × [0, 1] × [0, 1]`:
`cuboidMajorant c x y ≤ 1024` for all `(c, x, y) ∈ [0, 2] × [0, 1] × [0, 1]`. -/
theorem cuboidMajorant_le_1024 {c x y : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    cuboidMajorant c x y ≤ 1024 := by
  have hy1 := cuboidMajorant_le_at_y_one hc hx hy
  have hfact : cuboidMajorant c x 1 =
      (4 - c ^ 2) ^ 2 *
        (x ^ 2 * (2 * c ^ 2 + (36 + 13 * c ^ 2) * x + 2 * c ^ 2 * x ^ 2) +
          8 * c * x * (1 + x) * (1 - x ^ 2) + 8 * (8 + x ^ 2) * (1 - x ^ 2)) := by
    unfold cuboidMajorant
    ring
  have hprod_le : (1 + x) * (1 - x ^ 2) ≤ 5 / 4 := by
    have hid : 5 / 4 - (1 + x) * (1 - x ^ 2) = (x - 1 / 2) ^ 2 + x ^ 3 := by ring
    have hnn : 0 ≤ (x - 1 / 2) ^ 2 + x ^ 3 := by
      have hx0 : 0 ≤ x := hx.1
      positivity
    linarith
  have hcx : 8 * c * x * (1 + x) * (1 - x ^ 2) ≤ 10 * c * x := by
    have hcx_nonneg : 0 ≤ 8 * c * x := mul_nonneg (mul_nonneg (by norm_num) hc.1) hx.1
    nlinarith
  have hamgm : 10 * c * x ≤ c ^ 2 + 25 * x ^ 2 := by nlinarith [sq_nonneg (c - 5 * x)]
  have hc2_coef : 0 ≤ c ^ 2 * (31 - 2 * x ^ 2 - 13 * x ^ 3 - 2 * x ^ 4) := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hx3 : x ^ 3 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hx4 : x ^ 4 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hpol : 0 ≤ 31 - 2 * x ^ 2 - 13 * x ^ 3 - 2 * x ^ 4 := by linarith
    exact mul_nonneg (sq_nonneg c) hpol
  have hx_poly : 0 ≤ x ^ 2 * (31 - 36 * x + 8 * x ^ 2) := by
    have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hid : 31 - 36 * x + 8 * x ^ 2 = 3 + 20 * (1 - x) + 8 * (1 - x) ^ 2 := by ring
    rw [hid]
    have hpos : 0 ≤ 3 + 20 * (1 - x) + 8 * (1 - x) ^ 2 := by positivity
    exact mul_nonneg (sq_nonneg x) hpos
  have hbr : x ^ 2 * (2 * c ^ 2 + (36 + 13 * c ^ 2) * x + 2 * c ^ 2 * x ^ 2) +
      8 * c * x * (1 + x) * (1 - x ^ 2) + 8 * (8 + x ^ 2) * (1 - x ^ 2) ≤
      64 + 32 * c ^ 2 := by
    have hdiff : (64 + 32 * c ^ 2) -
        (x ^ 2 * (2 * c ^ 2 + (36 + 13 * c ^ 2) * x + 2 * c ^ 2 * x ^ 2) +
          10 * c * x + 8 * (8 + x ^ 2) * (1 - x ^ 2)) =
        c ^ 2 * (31 - 2 * x ^ 2 - 13 * x ^ 3 - 2 * x ^ 4) +
          x ^ 2 * (31 - 36 * x + 8 * x ^ 2) + (c ^ 2 + 25 * x ^ 2 - 10 * c * x) := by
      ring
    linarith
  have houter : (4 - c ^ 2) ^ 2 * (64 + 32 * c ^ 2) ≤ 1024 := by
    have hc2_le : c ^ 2 ≤ 4 := by nlinarith [hc.1, hc.2]
    have h6c : 0 ≤ 6 - c ^ 2 := by linarith
    have hsub : 1024 - (4 - c ^ 2) ^ 2 * (64 + 32 * c ^ 2) = 32 * c ^ 4 * (6 - c ^ 2) := by ring
    have hnn : 0 ≤ 32 * c ^ 4 * (6 - c ^ 2) := by positivity
    linarith
  have hstep : cuboidMajorant c x 1 ≤ (4 - c ^ 2) ^ 2 * (64 + 32 * c ^ 2) := by
    rw [hfact]
    exact mul_le_mul_of_nonneg_left hbr (sq_nonneg _)
  linarith

/-- Explicit boundary evaluation (Case 4): `cuboidMajorant 0 0 1 = 1024`. -/
theorem cuboidMajorant_zero_zero_one : cuboidMajorant 0 0 1 = 1024 := by
  unfold cuboidMajorant
  norm_num

/-- Explicit edge bound (Case 2.1 / Case 3.4, corrected): on `x = 1`, `cuboidBoundInv c 1 y ≤ 576`
for every `c ∈ [0, 2]` and `y ∈ ℝ`. -/
theorem cuboidBoundInv_edge_x_one_le {c y : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2) :
    cuboidBoundInv c 1 y ≤ 576 := by
  unfold cuboidBoundInv
  have hc2 : c ^ 2 ≤ 4 := by nlinarith [hc.1, hc.2]
  have hsimp : 1 ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + |36 - 13 * c ^ 2| * 1 + 2 * c ^ 2 * 1 ^ 2) +
      8 * c * 1 * (4 - c ^ 2) ^ 2 * (1 + 1) * (1 - 1 ^ 2) * y +
      8 * (4 - c ^ 2) ^ 2 * (8 + 1 ^ 2) * (1 - 1 ^ 2) * y ^ 2 +
      72 * 1 * (4 - c ^ 2) ^ 2 * (1 - 1 ^ 2) * (1 - y ^ 2) =
      (4 - c ^ 2) ^ 2 * (4 * c ^ 2 + |36 - 13 * c ^ 2|) := by
    ring
  rw [hsimp]
  rcases le_or_gt (13 * c ^ 2) 36 with hle | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have h4c0 : 0 ≤ 4 - c ^ 2 := by linarith
    have h4c4 : 4 - c ^ 2 ≤ 4 := by linarith [sq_nonneg c]
    have hfac : (4 - c ^ 2) ^ 2 * (4 * c ^ 2 + (36 - 13 * c ^ 2)) = 9 * (4 - c ^ 2) ^ 3 := by ring
    rw [hfac]
    have hcube : (4 - c ^ 2) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ h4c0 h4c4 3
    linarith
  · rw [abs_of_neg (sub_neg.mpr hgt)]
    have h4c : 4 - c ^ 2 ≤ 16 / 13 := by linarith
    have h4c0 : 0 ≤ 4 - c ^ 2 := by linarith
    have hsq : (4 - c ^ 2) ^ 2 ≤ (16 / 13) ^ 2 := by nlinarith
    have hlin : 4 * c ^ 2 + -(36 - 13 * c ^ 2) ≤ 32 := by nlinarith
    nlinarith

/-- Explicit edge bound (Case 2.3): on `c = 0, y = 0` for `x ∈ [0, 1]`,
`cuboidMajorant 0 x 0 = 1152 * x - 576 * x ^ 3 ≤ 256 * Real.sqrt 6`. -/
theorem cuboidMajorant_edge_c_zero_y_zero_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cuboidMajorant 0 x 0 = 1152 * x - 576 * x ^ 3 ∧
      cuboidMajorant 0 x 0 ≤ 256 * Real.sqrt 6 := by
  have heq : cuboidMajorant 0 x 0 = 1152 * x - 576 * x ^ 3 := by
    unfold cuboidMajorant
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnonneg : 0 ≤ 1152 * x - 576 * x ^ 3 := by
    have : 1152 * x - 576 * x ^ 3 = 576 * x * (2 - x ^ 2) := by ring
    rw [this]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [hx.1]
  have hsq : (1152 * x - 576 * x ^ 3) ^ 2 ≤ (256 * Real.sqrt 6) ^ 2 := by
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hdiff : (256 * Real.sqrt 6) ^ 2 - (1152 * x - 576 * x ^ 3) ^ 2 =
        65536 * 6 - (1152 * x - 576 * x ^ 3) ^ 2 := by
      rw [mul_pow, h6]
      norm_num
    have hfac : 65536 * 6 - (1152 * x - 576 * x ^ 3) ^ 2 =
        12288 * (3 * x ^ 2 - 2) ^ 2 * (8 - 3 * x ^ 2) := by ring
    have h83 : 0 ≤ 8 - 3 * x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [← sub_nonneg, hdiff, hfac]
    positivity
  have hrhs : 0 ≤ 256 * Real.sqrt 6 := by positivity
  nlinarith

end CuboidOptimization

end Papers.arxiv_2307_02746
