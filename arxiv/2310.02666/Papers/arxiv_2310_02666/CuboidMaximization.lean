module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Rath, K. Sanjay Kumar, D. Vamshee
   Krishna, "The sharp bound of the third order Hankel determinant for inverse of Ozaki
   close-to-convex functions", arXiv:2310.02666, https://arxiv.org/abs/2310.02666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2310_02666.BivariateBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cuboid Maximization of $\vartheta(c, x, y)$ on $[0, 2] \times [0, 1] \times [0, 1]$

Establishes the sharp global upper bound $\vartheta(c, x, y) \le 320$ and supremum
$\sup_{\Omega} \vartheta = 320$ on the closed cuboid $\Omega = [0, 2] \times [0, 1] \times [0, 1]$
by analyzing the eight vertices, twelve edges, six faces, and open interior of $\Omega$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02666.vartheta_zero_zero_zero`, `vartheta_zero_zero_one`,
  `vartheta_zero_one_zero`, `vartheta_zero_one_one`, `vartheta_two_eq_80`,
  `vartheta_two_zero_zero_ne_zero`: exact vertex evaluations and the $c = 2$ face evaluation.
- `Papers.arxiv_2310_02666.vartheta_edge_c0_x0`, `vartheta_edge_c0_x1`, `vartheta_edge_c0_y0`,
  `vartheta_edge_c0_y1`, `vartheta_edge_x0_y0`, `vartheta_edge_x0_y1`, `vartheta_edge_x1`:
  edge bounds on the twelve edges of $[0, 2] \times [0, 1] \times [0, 1]$.
- `Papers.arxiv_2310_02666.vartheta_face_c2`, `vartheta_face_c0`, `vartheta_face_x0`,
  `vartheta_face_y0`: face bounds on the remaining boundary faces of $\Omega$ (complementing
  `vartheta_edge_x1` for $x = 1$ and `vartheta_le_320_of_y_eq_one` for $y = 1$).
- `Papers.arxiv_2310_02666.deriv_vartheta_y`, `criticalPointY`, `deriv_vartheta_y_eq_zero_iff`,
  `exists_pos_deriv_vartheta_y_eq_zero_iff`, `criticalPointY_sign_iff`,
  `deriv_vartheta_y_ne_zero_of_le_four_div_sqrt_seven`, `vartheta_interior_lt_320`: partial
  derivative in $y$, critical-point sign characterization, and strict interior bound
  $\vartheta(c, x, y) < 320$ on $(0, 2) \times (0, 1) \times (0, 1)$.
- `Papers.arxiv_2310_02666.vartheta_le_320`, `sSup_vartheta_cuboid`: global upper bound
  $\vartheta(c, x, y) \le 320$ and exact supremum $\sup_{\Omega} \vartheta = 320$.

## Source correspondence

In `main.tex` (`arXiv:2310.02666`):
- Section 2, Case A (`main.tex` lines 411–416): `vartheta_zero_zero_zero`,
  `vartheta_zero_zero_one`, `vartheta_zero_one_zero`, `vartheta_zero_one_one`,
  `vartheta_two_eq_80`, `vartheta_two_zero_zero_ne_zero`.
- Section 2, Case B (i)–(viii) (`main.tex` lines 417–484): `vartheta_edge_c0_x0`,
  `vartheta_edge_c0_x1`, `vartheta_edge_c0_y0`, `vartheta_edge_c0_y1`, `vartheta_edge_x0_y0`,
  `vartheta_edge_x0_y1`, `vartheta_edge_x1`, `vartheta_two_eq_80`.
- Section 2, Case C (i)–(v) (`main.tex` lines 485–533): `vartheta_face_c2`, `vartheta_face_c0`,
  `vartheta_face_x0`, `vartheta_edge_x1`, `vartheta_face_y0`.
- Section 2, Case D, Eqs. (2.12)–(2.13), Cases D1–D2 (`main.tex` lines 622–687):
  `deriv_vartheta_y`, `criticalPointY`, `deriv_vartheta_y_eq_zero_iff`,
  `exists_pos_deriv_vartheta_y_eq_zero_iff`, `criticalPointY_sign_iff`,
  `deriv_vartheta_y_ne_zero_of_le_four_div_sqrt_seven`, `vartheta_interior_lt_320`.
- Eq. (2.14) (`main.tex` lines 688–691): `vartheta_le_320`, `sSup_vartheta_cuboid`.

## Formalization Notes

In `main.tex` (`arXiv:2310.02666`, lines 414, 483, and 487),
Cases A, B(viii), and C(i) write $\vartheta(2, 0, 0) = \vartheta(2, 1, 0) = \vartheta(2, 1, 1) = 0$
and $\vartheta(2, x, y) = 0$, omitting the leading term $\frac{5}{4} c^6$ outside $(4 - c^2)$ in
Eq. (2.11), which evaluates at $c = 2$ to $\frac{5}{4} \cdot 2^6 = 80$ (consistent with Case B(v)
on line 458, $\vartheta(c, 0, 0) = 48 c^2 - 12 c^4 + \frac{5}{4} c^6 \le 80$). We prove the exact
identity `vartheta_two_eq_80` ($\vartheta(2, x, y) = 80$) and the domain witness
`vartheta_two_zero_zero_ne_zero` ($\vartheta(2, 0, 0) \ne 0$). Because $80 \le 320$, the global
cuboid maximum $\max_{\Omega} \vartheta = 320$ is unaffected.
-/

public section

namespace Papers.arxiv_2310_02666

noncomputable section

private theorem four_sub_sq_nonneg {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2) : 0 ≤ 4 - c ^ 2 := by
  linarith [show (2 - c) * (2 + c) = 4 - c ^ 2 by ring,
    mul_nonneg (sub_nonneg.mpr hc.2) (show 0 ≤ 2 + c by linarith [hc.1])]

private theorem four_sub_sq_pos {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 2) : 0 < 4 - c ^ 2 := by
  linarith [show (2 - c) * (2 + c) = 4 - c ^ 2 by ring,
    mul_pos (sub_pos.mpr hc.2) (show 0 < 2 + c by linarith [hc.1])]

private theorem one_sub_sq_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring,
    mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + x by linarith [hx.1])]

/-! ### Case A: Vertices and the $c = 2$ slice -/

/-- Evaluation $\vartheta(0, 0, 0) = 0$ at the origin vertex of the cuboid. -/
theorem vartheta_zero_zero_zero : vartheta 0 0 0 = 0 := by rw [vartheta_def]; norm_num

/-- Evaluation $\vartheta(0, 0, 1) = 320$ attaining the maximum 320 at $(0, 0, 1)$. -/
theorem vartheta_zero_zero_one : vartheta 0 0 1 = 320 := by rw [vartheta_def]; norm_num

/-- Evaluation $\vartheta(0, 1, 0) = 320$ attaining the maximum 320 at $(0, 1, 0)$. -/
theorem vartheta_zero_one_zero : vartheta 0 1 0 = 320 := by rw [vartheta_def]; norm_num

/-- Evaluation $\vartheta(0, 1, 1) = 320$ attaining the maximum 320 at $(0, 1, 1)$. -/
theorem vartheta_zero_one_one : vartheta 0 1 1 = 320 := by rw [vartheta_def]; norm_num

/-- On the entire plane $c = 2$, the factor $4 - c^2$ vanishes and $\vartheta(2, x, y) = 80$. -/
theorem vartheta_two_eq_80 (x y : ℝ) : vartheta 2 x y = 80 := by rw [vartheta_def]; ring

/-- Counterexample witness on $[0, 2] \times [0, 1] \times [0, 1]$ showing
$\vartheta(2, 0, 0) \ne 0$. -/
theorem vartheta_two_zero_zero_ne_zero : vartheta 2 0 0 ≠ 0 := by rw [vartheta_two_eq_80]; norm_num

/-! ### Case B: Twelve edges of $[0, 2] \times [0, 1] \times [0, 1]$ -/

/-- Edge bound $\vartheta(0, 0, y) \le 320$ for $y \in [0, 1]$. -/
theorem vartheta_edge_c0_x0 {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : vartheta 0 0 y ≤ 320 := by
  have h1my : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1py : 0 ≤ 1 + y := by linarith [hy.1]
  have hprod : 0 ≤ 320 * (1 - y) * (1 + y) := by positivity
  linarith [show vartheta 0 0 y = 320 - 320 * (1 - y) * (1 + y) by rw [vartheta_def]; ring]

/-- Along the line $c = 0, x = 1$, $\vartheta(0, 1, y) = 320$ for all $y \in \mathbb{R}$. -/
theorem vartheta_edge_c0_x1 (y : ℝ) : vartheta 0 1 y = 320 := by rw [vartheta_def]; ring

/-- Edge bound $\vartheta(0, x, 0) \le 320$ for $x \in [0, 1]$. -/
theorem vartheta_edge_c0_y0 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : vartheta 0 x 0 ≤ 320 := by
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h5 : 0 ≤ 5 - x - x * x := by
    linarith [hx.1, hx.2, mul_nonneg h1mx hx.1]
  have hpos : 0 ≤ 64 * (1 - x) * (5 - x - x * x) := by positivity
  linarith [show 320 - vartheta 0 x 0 = 64 * (1 - x) * (5 - x - x * x) by
    rw [vartheta_def]; ring]

/-- Edge bound $\vartheta(0, x, 1) \le 320$ for $x \in [0, 1]$. -/
theorem vartheta_edge_c0_y1 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : vartheta 0 x 1 ≤ 320 := by
  have h4mx : 0 ≤ 4 - x := by linarith [hx.2]
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hprod : 0 ≤ 64 * (4 - x) * (1 - x) * x ^ 2 := by positivity
  linarith [show vartheta 0 x 1 = 320 - 64 * (4 - x) * (1 - x) * x ^ 2 by rw [vartheta_def]; ring]

/-- Sharp edge bound $\vartheta(c, 0, 0) \le 80$ for $c \in [0, 2]$. -/
theorem vartheta_edge_x0_y0 {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2) : vartheta c 0 0 ≤ 80 := by
  have h4c2 : 0 ≤ 4 - c ^ 2 := four_sub_sq_nonneg hc
  have hpos : 0 ≤ 1 / 4 * (4 - c ^ 2) * (5 * (c ^ 2 - 14 / 5) ^ 2 + 204 / 5) := by positivity
  linarith [show 80 - vartheta c 0 0 =
    1 / 4 * (4 - c ^ 2) * (5 * (c ^ 2 - 14 / 5) ^ 2 + 204 / 5) by rw [vartheta_def]; ring]

/-- Edge bound $\vartheta(c, 0, 1) \le 320$ for $c \in [0, 2]$. -/
theorem vartheta_edge_x0_y1 {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2) : vartheta c 0 1 ≤ 320 := by
  linarith [psi1_nonpos c hc,
    show vartheta c 0 1 = 320 + psi1 c by rw [vartheta_one_eq_Psi, Psi_def]; ring]

/-- Bound $\vartheta(c, 1, y) \le 320$ on the entire $x = 1$ face for $c \in [0, 2]$ and arbitrary
$y \in \mathbb{R}$. -/
theorem vartheta_edge_x1 {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 2) (y : ℝ) :
    vartheta c 1 y ≤ 320 := by
  have hpos : 0 ≤ 4 * c * c * ((c ^ 2 - 2) ^ 2 + 11) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.1) hc.1) (by positivity)
  linarith [show vartheta c 1 y = 320 - 4 * c * c * ((c ^ 2 - 2) ^ 2 + 11) by
    rw [vartheta_def]; ring]

/-! ### Case C: Six faces of $[0, 2] \times [0, 1] \times [0, 1]$ -/

/-- Face bound $\vartheta(2, x, y) \le 320$ on the face $c = 2$. -/
theorem vartheta_face_c2 (x y : ℝ) : vartheta 2 x y ≤ 320 := by rw [vartheta_two_eq_80]; norm_num

/-- Face bound $\vartheta(0, x, y) \le 320$ on the face $c = 0$ for $x, y \in [0, 1]$. -/
theorem vartheta_face_c0 {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    vartheta 0 x y ≤ 320 := by
  have h5mx : 0 ≤ 5 - x := by linarith [hx.2]
  have h1px : 0 ≤ 1 + x := by linarith [hx.1]
  have h1my : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1py : 0 ≤ 1 + y := by linarith [hy.1]
  have hnonneg : 0 ≤ 64 * (5 - x) * (1 - x) ^ 2 * (1 + x) * (1 - y) * (1 + y) := by positivity
  linarith [vartheta_edge_c0_y1 hx, show vartheta 0 x 1 - vartheta 0 x y =
    64 * (5 - x) * (1 - x) ^ 2 * (1 + x) * (1 - y) * (1 + y) by
      rw [vartheta_def, vartheta_def]; ring]

/-- Face bound $\vartheta(c, 0, y) \le 320$ on the face $x = 0$ for $c \in [0, 2]$ and
$y \in [0, 1]$. -/
theorem vartheta_face_x0 {c y : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    vartheta c 0 y ≤ 320 := by
  have hc0 : 0 ≤ c := hc.1
  have h2mc : 0 ≤ 2 - c := sub_nonneg.mpr hc.2
  have h4c2 : 0 ≤ 4 - c ^ 2 := four_sub_sq_nonneg hc
  have h1my : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1my2 : 0 ≤ 1 - y ^ 2 := by
    linarith [show (1 - y) * (1 + y) = 1 - y ^ 2 by ring,
      mul_nonneg h1my (show 0 ≤ 1 + y by linarith [hy.1])]
  have hinner : 0 ≤ (4 - c ^ 2) *
      (4 * c ^ 3 * (1 - y) + 80 * (1 - y ^ 2) + 32 * c ^ 2 * y ^ 2) := by positivity
  have hpos2 : 0 ≤ c ^ 2 / 4 *
      (5 * c ^ 2 * (4 - c ^ 2) + 28 * c ^ 2 + 16 * c ^ 3 + 64 * (2 - c)) := by positivity
  linarith [show 5 / 4 * c ^ 6 + (4 - c ^ 2) * (4 * c ^ 3 + 80 + 12 * c ^ 2) - vartheta c 0 y =
      (4 - c ^ 2) * (4 * c ^ 3 * (1 - y) + 80 * (1 - y ^ 2) + 32 * c ^ 2 * y ^ 2) by
        rw [vartheta_def]; ring,
    show 320 - (5 / 4 * c ^ 6 + (4 - c ^ 2) * (4 * c ^ 3 + 80 + 12 * c ^ 2)) =
      c ^ 2 / 4 * (5 * c ^ 2 * (4 - c ^ 2) + 28 * c ^ 2 + 16 * c ^ 3 + 64 * (2 - c)) by ring]

/-- Face bound $\vartheta(c, x, 0) \le 320$ on the face $y = 0$ for $c \in [0, 2]$ and
$x \in [0, 1]$. -/
theorem vartheta_face_y0 {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    vartheta c x 0 ≤ 320 := by
  have h4c2 : 0 ≤ 4 - c ^ 2 := four_sub_sq_nonneg hc
  have hx0 : 0 ≤ x := hx.1
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hb1 : 96 * x - 16 * x ^ 3 ≤ 80 := by
    have hf1 : 0 ≤ 5 - x - x ^ 2 := by
      have hx2_le : x ^ 2 ≤ 1 := by
        linarith [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
          mul_nonneg h1mx (show 0 ≤ 1 + x by linarith)]
      linarith
    have hp1 : 0 ≤ 16 * (1 - x) * (5 - x - x ^ 2) := by positivity
    linarith [show 80 - (96 * x - 16 * x ^ 3) = 16 * (1 - x) * (5 - x - x ^ 2) by ring]
  have hb2 : 13 / 2 * x - 29 / 4 * x ^ 2 + 7 * x ^ 3 - x ^ 4 ≤ 21 / 4 := by
    have hf2 : 0 ≤ 21 - 5 * x + 4 * x ^ 2 * (6 - x) := by
      have h6mx : 0 ≤ 6 - x := by linarith
      have h21 : 0 ≤ 21 - 5 * x := by linarith
      positivity
    have hp2 : 0 ≤ 1 / 4 * (1 - x) * (21 - 5 * x + 4 * x ^ 2 * (6 - x)) := by positivity
    linarith [show 21 / 4 - (13 / 2 * x - 29 / 4 * x ^ 2 + 7 * x ^ 3 - x ^ 4) =
      1 / 4 * (1 - x) * (21 - 5 * x + 4 * x ^ 2 * (6 - x)) by ring]
  have hb3 : 12 - 24 * x + 25 * x ^ 2 - 12 * x ^ 3 + 4 * x ^ 4 ≤ 12 := by
    have hp3 : 0 ≤ x * (7 + (1 - x) * ((2 * x - 2) ^ 2 + 13)) := by positivity
    linarith [show 12 - (12 - 24 * x + 25 * x ^ 2 - 12 * x ^ 3 + 4 * x ^ 4) =
      x * (7 + (1 - x) * ((2 * x - 2) ^ 2 + 13)) by ring]
  have hinner : 96 * x - 16 * x ^ 3 +
      c ^ 4 * (13 / 2 * x - 29 / 4 * x ^ 2 + 7 * x ^ 3 - x ^ 4) +
      c ^ 2 * (12 - 24 * x + 25 * x ^ 2 - 12 * x ^ 3 + 4 * x ^ 4) ≤
      80 + 21 / 4 * c ^ 4 + 12 * c ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hb2 (show 0 ≤ c ^ 4 by positivity),
      mul_le_mul_of_nonneg_left hb3 (sq_nonneg c)]
  have hstep1 :
      vartheta c x 0 ≤ 5 / 4 * c ^ 6 + (4 - c ^ 2) * (80 + 21 / 4 * c ^ 4 + 12 * c ^ 2) := by
    have hid : vartheta c x 0 = 5 / 4 * c ^ 6 + (4 - c ^ 2) *
        (96 * x - 16 * x ^ 3 +
          c ^ 4 * (13 / 2 * x - 29 / 4 * x ^ 2 + 7 * x ^ 3 - x ^ 4) +
          c ^ 2 * (12 - 24 * x + 25 * x ^ 2 - 12 * x ^ 3 + 4 * x ^ 4)) := by
      rw [vartheta_def]; ring
    rw [hid]
    linarith [mul_le_mul_of_nonneg_left hinner h4c2]
  have hpos : 0 ≤ c ^ 2 * ((2 * c ^ 2 - 9 / 4) ^ 2 + 431 / 16) := by positivity
  linarith [show 320 - (5 / 4 * c ^ 6 + (4 - c ^ 2) * (80 + 21 / 4 * c ^ 4 + 12 * c ^ 2)) =
    c ^ 2 * ((2 * c ^ 2 - 9 / 4) ^ 2 + 431 / 16) by ring]

/-! ### Case D: Open interior $(0, 2) \times (0, 1) \times (0, 1)$ -/

private def coeffY1 (c x : ℝ) : ℝ :=
  (4 - c ^ 2) * (1 - x ^ 2) * (2 * c * (4 - c ^ 2) * (1 + 2 * x) * x + 4 * c ^ 3 * (1 + 3 * x))

private def coeffY2 (c x : ℝ) : ℝ :=
  4 * (4 - c ^ 2) * (1 - x) * (1 - x ^ 2) * (c ^ 2 * (x - 8) - 4 * (x - 5))

private theorem vartheta_decomp_y (c x y : ℝ) :
    vartheta c x y = vartheta c x 0 + coeffY1 c x * y + coeffY2 c x * y ^ 2 := by
  dsimp only [coeffY1, coeffY2]; rw [vartheta_def, vartheta_def]; ring

private theorem coeffY1_pos {c x : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < coeffY1 c x := by
  dsimp only [coeffY1]
  have hc0 : 0 < c := hc.1
  have hx0 : 0 < x := hx.1
  have h4c2 : 0 < 4 - c ^ 2 := four_sub_sq_pos hc
  have h1x2 : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  positivity

/-- Partial derivative $\frac{\partial \vartheta}{\partial y}(c, x, y)$ of $\vartheta$ with respect
to $y$. -/
theorem deriv_vartheta_y (c x y : ℝ) :
    deriv (vartheta c x) y =
      (4 - c ^ 2) *
        ((1 - x ^ 2) * (2 * c * (4 - c ^ 2) * x * (1 + 2 * x) + 4 * c ^ 3 * (1 + 3 * x)) -
          24 * (c ^ 2 + 2 * (4 - c ^ 2) * x) * (1 - x ^ 2) * y +
          8 * (1 - x ^ 2) * (3 * c ^ 2 * x + (4 - c ^ 2) * (5 + x ^ 2)) * y) := by
  have hfun : vartheta c x = fun t ↦ vartheta c x 0 + coeffY1 c x * t + coeffY2 c x * t ^ 2 := by
    ext t; exact vartheta_decomp_y c x t
  have hd : HasDerivAt (vartheta c x)
      (0 + coeffY1 c x + coeffY2 c x * ((2 : ℝ) * y ^ (2 - 1))) y := by
    rw [hfun]
    exact ((hasDerivAt_const y (vartheta c x 0)).add
      (hasDerivAt_const_mul (coeffY1 c x))).add
      ((hasDerivAt_pow 2 y).const_mul (coeffY2 c x))
  rw [hd.deriv]; dsimp only [coeffY1, coeffY2]; norm_num; ring

/-- Stationary point formula
$y_1(c, x) = \frac{4 c x (1 + 2 x) + c^3 (2 + (5 - 2 x) x)}{4 (c^2 (x - 8) - 4 (x - 5)) (x - 1)}$
for $\frac{\partial \vartheta}{\partial y}(c, x, y) = 0$. -/
def criticalPointY (c x : ℝ) : ℝ :=
  (4 * c * x * (1 + 2 * x) + c ^ 3 * (2 + (5 - 2 * x) * x)) /
    (4 * (c ^ 2 * (x - 8) - 4 * (x - 5)) * (x - 1))

/-- Definitional formula for `criticalPointY`. -/
theorem criticalPointY_def (c x : ℝ) :
    criticalPointY c x =
      (4 * c * x * (1 + 2 * x) + c ^ 3 * (2 + (5 - 2 * x) * x)) /
        (4 * (c ^ 2 * (x - 8) - 4 * (x - 5)) * (x - 1)) := by
  rw [criticalPointY]

/-- On $(c, x) \in (0, 2) \times (0, 1)$ with $c^2 (x - 8) - 4 (x - 5) \ne 0$, the partial
derivative $\frac{\partial \vartheta}{\partial y}(c, x, y)$ vanishes if and only if
$y = \mathrm{criticalPointY}(c, x)$. -/
theorem deriv_vartheta_y_eq_zero_iff {c x y : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hden : c ^ 2 * (x - 8) - 4 * (x - 5) ≠ 0) :
    deriv (vartheta c x) y = 0 ↔ y = criticalPointY c x := by
  have h4c2_ne : 4 - c ^ 2 ≠ 0 := ne_of_gt (four_sub_sq_pos hc)
  have h1x2_ne : 1 - x ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos hx)
  have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx.2)
  have hd_lin : deriv (vartheta c x) y = coeffY1 c x + 2 * coeffY2 c x * y := by
    rw [deriv_vartheta_y]; dsimp only [coeffY1, coeffY2]; ring
  have hrel : 2 * coeffY2 c x * criticalPointY c x = -coeffY1 c x := by
    rw [criticalPointY_def]; dsimp only [coeffY1, coeffY2]; field_simp [hden, hx1_ne]; ring
  have hc2_ne : 2 * coeffY2 c x ≠ 0 := by
    dsimp only [coeffY2]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) h4c2_ne) (sub_ne_zero.mpr (ne_of_lt hx.2).symm)) h1x2_ne) hden)
  rw [hd_lin]
  exact ⟨fun h0 ↦ mul_left_cancel₀ hc2_ne (by linarith), fun hy ↦ by rw [hy]; linarith⟩

/-- On $(c, x) \in (0, 2) \times (0, 1)$, there exists $y > 0$ with
$\frac{\partial \vartheta}{\partial y}(c, x, y) = 0$ if and only if
$c^2 (x - 8) - 4 (x - 5) < 0$. -/
theorem exists_pos_deriv_vartheta_y_eq_zero_iff {c x : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ y > 0, deriv (vartheta c x) y = 0) ↔ c ^ 2 * (x - 8) - 4 * (x - 5) < 0 := by
  have hd_lin : ∀ y : ℝ, deriv (vartheta c x) y = coeffY1 c x + 2 * coeffY2 c x * y := fun y ↦ by
    rw [deriv_vartheta_y]; dsimp only [coeffY1, coeffY2]; ring
  have hK1 : 0 < coeffY1 c x := coeffY1_pos hc hx
  have hfac_pos : 0 < 4 * (4 - c ^ 2) * (1 - x) * (1 - x ^ 2) := by
    have h4c2 : 0 < 4 - c ^ 2 := four_sub_sq_pos hc
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x2 : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
    positivity
  constructor
  · rintro ⟨y, hy_pos, hy0⟩
    rw [hd_lin y] at hy0
    have hK2_neg : coeffY2 c x < 0 := by
      by_contra hK2; push Not at hK2
      have hnonneg : 0 ≤ 2 * coeffY2 c x * y := by positivity
      linarith
    dsimp only [coeffY2] at hK2_neg
    by_contra hge; push Not at hge
    linarith [mul_nonneg (le_of_lt hfac_pos) hge]
  · intro hlt
    have hK2_neg : coeffY2 c x < 0 := mul_neg_of_pos_of_neg hfac_pos hlt
    refine ⟨-coeffY1 c x / (2 * coeffY2 c x),
      div_pos_of_neg_of_neg (neg_neg_of_pos hK1) (by linarith), ?_⟩
    rw [hd_lin]; field_simp [show coeffY2 c x ≠ 0 by linarith]; ring

/-- Explicit characterization of the critical-point positivity condition
$c^2 (x - 8) - 4 (x - 5) < 0$ on $(c, x) \in (0, 2) \times (0, 1)$ in terms of the two subregions
$\frac{4}{\sqrt{7}} < c \le \sqrt{\frac{5}{2}}$ and $\sqrt{\frac{5}{2}} < c < 2$. -/
theorem criticalPointY_sign_iff {c x : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    c ^ 2 * (x - 8) - 4 * (x - 5) < 0 ↔
      (4 / Real.sqrt 7 < c ∧ c ≤ Real.sqrt (5 / 2) ∧ (8 * c ^ 2 - 20) / (c ^ 2 - 4) < x) ∨
        (Real.sqrt (5 / 2) < c ∧ c < 2) := by
  have hc0 : 0 < c := hc.1
  have h4c2 : 0 < 4 - c ^ 2 := four_sub_sq_pos hc
  have hquot_eq : (8 * c ^ 2 - 20) / (c ^ 2 - 4) = (20 - 8 * c ^ 2) / (4 - c ^ 2) := by
    field_simp [show c ^ 2 - 4 ≠ 0 by linarith, show 4 - c ^ 2 ≠ 0 by linarith]; ring
  have hsqrt7_pos : 0 < Real.sqrt 7 := by positivity
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hc_gt_iff : 4 / Real.sqrt 7 < c ↔ 16 / 7 < c ^ 2 := by
    rw [div_lt_iff₀ hsqrt7_pos]
    constructor
    · intro h4
      have hsq : 16 < (c * Real.sqrt 7) ^ 2 := by
        linarith [show (c * Real.sqrt 7) ^ 2 - 16 =
          (c * Real.sqrt 7 - 4) * (4 + c * Real.sqrt 7) by ring,
          mul_pos (sub_pos.mpr h4) (show 0 < 4 + c * Real.sqrt 7 by positivity)]
      linarith [show (c * Real.sqrt 7) ^ 2 = 7 * c ^ 2 by rw [mul_pow, hsq7]; ring]
    · intro h16
      have h7c2 : 16 < (c * Real.sqrt 7) ^ 2 := by rw [mul_pow, hsq7]; linarith
      by_contra hle; push Not at hle
      linarith [show 16 - (c * Real.sqrt 7) ^ 2 =
        (4 - c * Real.sqrt 7) * (4 + c * Real.sqrt 7) by ring,
        mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 4 + c * Real.sqrt 7 by positivity)]
  rw [hc_gt_iff, Real.le_sqrt (le_of_lt hc0) (by norm_num),
    Real.sqrt_lt (by norm_num) (le_of_lt hc0), hquot_eq, div_lt_iff₀ h4c2]
  constructor
  · intro hlt
    have hlin : 20 - 8 * c ^ 2 < x * (4 - c ^ 2) := by linarith
    have h16 : 16 / 7 < c ^ 2 := by
      linarith [mul_pos (sub_pos.mpr hx.2) h4c2,
        show (1 - x) * (4 - c ^ 2) = 4 - c ^ 2 - x * (4 - c ^ 2) by ring]
    rcases le_or_gt (c ^ 2) (5 / 2) with h52 | h52
    · exact Or.inl ⟨h16, h52, hlin⟩
    · exact Or.inr ⟨h52, hc.2⟩
  · rintro (⟨_, _, hlin⟩ | ⟨h52, _⟩)
    · linarith
    · linarith [mul_pos hx.1 h4c2]

/-- On $(0, 4 / \sqrt{7}] \times (0, 1) \times (0, 1)$, the partial derivative
$\frac{\partial \vartheta}{\partial y}(c, x, y)$ never vanishes. -/
theorem deriv_vartheta_y_ne_zero_of_le_four_div_sqrt_seven {c x y : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) (4 / Real.sqrt 7)) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (vartheta c x) y ≠ 0 := by
  intro h0
  have hc_lt2 : c < 2 := by
    have hs7 : (2 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h4s7 : 4 / Real.sqrt 7 < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith [hc.2]
  rcases (criticalPointY_sign_iff ⟨hc.1, hc_lt2⟩ hx).mp
    ((exists_pos_deriv_vartheta_y_eq_zero_iff ⟨hc.1, hc_lt2⟩ hx).mp ⟨y, hy.1, h0⟩) with
    ⟨hgt, _, _⟩ | ⟨hgt52, _⟩
  · linarith [hc.2]
  · have hlt52 : 4 / Real.sqrt 7 < Real.sqrt (5 / 2) := by
      rw [div_lt_iff₀ (by positivity)]
      have hsq : (16 : ℝ) < (Real.sqrt (5 / 2) * Real.sqrt 7) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      by_contra hle; push Not at hle
      linarith [show 16 - (Real.sqrt (5 / 2) * Real.sqrt 7) ^ 2 =
        (4 - Real.sqrt (5 / 2) * Real.sqrt 7) * (4 + Real.sqrt (5 / 2) * Real.sqrt 7) by ring,
        mul_nonneg (sub_nonneg.mpr hle)
          (show 0 ≤ 4 + Real.sqrt (5 / 2) * Real.sqrt 7 by positivity)]
    linarith [hc.2]

private theorem poly_nonpos_of_bernstein6 {a b c P B₀ B₁ B₂ B₃ B₄ B₅ B₆ : ℝ}
    (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hB₀ : B₀ ≤ 0) (hB₁ : B₁ ≤ 0) (hB₂ : B₂ ≤ 0) (hB₃ : B₃ ≤ 0)
    (hB₄ : B₄ ≤ 0) (hB₅ : B₅ ≤ 0) (hB₆ : B₆ ≤ 0)
    (hid : (b - a) ^ 6 * P =
      B₀ * (b - c) ^ 6 + B₁ * (c - a) * (b - c) ^ 5 + B₂ * (c - a) ^ 2 * (b - c) ^ 4 +
      B₃ * (c - a) ^ 3 * (b - c) ^ 3 + B₄ * (c - a) ^ 4 * (b - c) ^ 2 +
      B₅ * (c - a) ^ 5 * (b - c) + B₆ * (c - a) ^ 6) :
    P ≤ 0 := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hc.1
  have hbc : 0 ≤ b - c := sub_nonneg.mpr hc.2
  have hba : 0 < (b - a) ^ 6 := pow_pos (sub_pos.mpr hab) 6
  have ht₀ : B₀ * (b - c) ^ 6 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₀ (by positivity)
  have ht₁ : B₁ * (c - a) * (b - c) ^ 5 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₁ (by positivity)
  have ht₂ : B₂ * (c - a) ^ 2 * (b - c) ^ 4 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₂ (by positivity)
  have ht₃ : B₃ * (c - a) ^ 3 * (b - c) ^ 3 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₃ (by positivity)
  have ht₄ : B₄ * (c - a) ^ 4 * (b - c) ^ 2 ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₄ (by positivity)
  have ht₅ : B₅ * (c - a) ^ 5 * (b - c) ≤ 0 := by
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hB₅ (by positivity)
  have ht₆ : B₆ * (c - a) ^ 6 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB₆ (by positivity)
  by_contra hP; push Not at hP; linarith [mul_pos hba hP]

private def interiorBoundH (c x : ℝ) : ℝ :=
  (384 + 32 * c - 21 / 4 * c ^ 6 - 14 * c ^ 5 + 38 * c ^ 4 + 48 * c ^ 3 - 144 * c ^ 2) +
    (29 / 4 * c ^ 6 + 8 * c ^ 5 - 54 * c ^ 4 - 48 * c ^ 3 + 100 * c ^ 2 + 64 * c) * x ^ 2 +
    (-7 * c ^ 6 + 10 * c ^ 5 + 40 * c ^ 4 - 32 * c ^ 3 - 32 * c ^ 2 - 32 * c - 64) * x ^ 3 +
    (c ^ 6 - 4 * c ^ 5 - 8 * c ^ 4 + 32 * c ^ 3 + 16 * c ^ 2 - 64 * c) * x ^ 4

private theorem interiorBoundH_lt_300 {c x : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hc16 : 16 / 7 < c ^ 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    interiorBoundH c x < 300 := by
  have hx0 : 0 < x := hx.1
  rcases le_or_gt (c ^ 2) (5 / 2) with h52 | h52
  · have hc_low : 1511 / 1000 ≤ c := by
      by_contra hlt; push Not at hlt
      linarith [show (1511 / 1000) ^ 2 - c ^ 2 = (1511 / 1000 - c) * (1511 / 1000 + c) by ring,
        mul_nonneg (le_of_lt (sub_pos.mpr hlt)) (show 0 ≤ 1511 / 1000 + c by linarith [hc.1])]
    have hc_high : c ≤ 791 / 500 := by
      by_contra hgt; push Not at hgt
      linarith [show c ^ 2 - (791 / 500) ^ 2 = (c - 791 / 500) * (c + 791 / 500) by ring,
        mul_pos (sub_pos.mpr hgt) (show 0 < c + 791 / 500 by linarith [hc.1])]
    have hcI : c ∈ Set.Icc (1511 / 1000 : ℝ) (791 / 500) := ⟨hc_low, hc_high⟩
    have hk0 : 384 + 32 * c - 21 / 4 * c ^ 6 - 14 * c ^ 5 + 38 * c ^ 4 +
        48 * c ^ 3 - 144 * c ^ 2 - 295 ≤ 0 :=
      poly_nonpos_of_bernstein6
        (B₀ := -1983178356091447781 / 4000000000000000000)
        (B₁ := -14549045954324355983 / 1000000000000000000)
        (B₂ := -13363448050812675823 / 200000000000000000)
        (B₃ := -3295976463851319621 / 25000000000000000)
        (B₄ := -6633678295413741103 / 50000000000000000)
        (B₅ := -4208035379210838543 / 62500000000000000)
        (B₆ := -858129406057249061 / 62500000000000000)
        (by norm_num) hcI (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hk2 : 29 / 4 * c ^ 6 + 8 * c ^ 5 - 54 * c ^ 4 - 48 * c ^ 3 +
        100 * c ^ 2 + 64 * c - 28 ≤ 0 :=
      poly_nonpos_of_bernstein6
        (B₀ := -3053674859497931731 / 4000000000000000000)
        (B₁ := -15699151807525837833 / 1000000000000000000)
        (B₂ := -13423470982777147673 / 200000000000000000)
        (B₃ := -3165896561367993571 / 25000000000000000)
        (B₄ := -6136861106525472953 / 50000000000000000)
        (B₅ := -3757556048806040393 / 62500000000000000)
        (B₆ := -739869647196593011 / 62500000000000000)
        (by norm_num) hcI (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hk3 : -7 * c ^ 6 + 10 * c ^ 5 + 40 * c ^ 4 - 32 * c ^ 3 -
        32 * c ^ 2 - 32 * c - 64 + 81 ≤ 0 :=
      poly_nonpos_of_bernstein6
        (B₀ := -10844304420769353927 / 1000000000000000000)
        (B₁ := -13889533948012948161 / 250000000000000000)
        (B₂ := -5713823798258416941 / 50000000000000000)
        (B₃ := -740166901967206707 / 6250000000000000)
        (B₄ := -781765054080669701 / 12500000000000000)
        (B₅ := -221616306115437681 / 15625000000000000)
        (B₆ := -7910935664118687 / 15625000000000000)
        (by norm_num) hcI (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hk4 : c ^ 6 - 4 * c ^ 5 - 8 * c ^ 4 + 32 * c ^ 3 + 16 * c ^ 2 - 64 * c + 8 ≤ 0 :=
      poly_nonpos_of_bernstein6
        (B₀ := -3085843367417223439 / 1000000000000000000)
        (B₁ := -3987224542615989477 / 250000000000000000)
        (B₂ := -1674943110574065437 / 50000000000000000)
        (B₃ := -226482367609987399 / 6250000000000000)
        (B₄ := -261497441782463757 / 12500000000000000)
        (B₅ := -92094738910674117 / 15625000000000000)
        (B₆ := -8994362949205759 / 15625000000000000)
        (by norm_num) hcI (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hx_quad : 28 * x ^ 2 - 81 * x ^ 3 - 8 * x ^ 4 < 1 := by
      have hx4 : 0 ≤ 8 * x ^ 4 := by positivity
      have hsos : 0 ≤ (9 * x - 56 / 27) ^ 2 * (x + 28 / 243) := by positivity
      linarith [show 1 - (28 * x ^ 2 - 81 * x ^ 3) =
        (9 * x - 56 / 27) ^ 2 * (x + 28 / 243) + 89339 / 177147 by ring]
    dsimp only [interiorBoundH]
    linarith [mul_nonpos_of_nonpos_of_nonneg hk2 (sq_nonneg x),
      mul_nonpos_of_nonpos_of_nonneg hk3 (show 0 ≤ x ^ 3 by positivity),
      mul_nonpos_of_nonpos_of_nonneg hk4 (show 0 ≤ x ^ 4 by positivity)]
  · have hc_low : 79 / 50 ≤ c := by
      by_contra hlt; push Not at hlt
      linarith [show (79 / 50) ^ 2 - c ^ 2 = (79 / 50 - c) * (79 / 50 + c) by ring,
        mul_nonneg (le_of_lt (sub_pos.mpr hlt)) (show 0 ≤ 79 / 50 + c by linarith [hc.1])]
    have hcI : c ∈ Set.Icc (79 / 50 : ℝ) 2 := ⟨hc_low, le_of_lt hc.2⟩
    have hk0 : 384 + 32 * c - 21 / 4 * c ^ 6 - 14 * c ^ 5 + 38 * c ^ 4 +
        48 * c ^ 3 - 144 * c ^ 2 - 282 ≤ 0 :=
      poly_nonpos_of_bernstein6 (B₀ := -19227703141 / 62500000000)
        (B₁ := -28195921923 / 312500000) (B₂ := -3221029377 / 6250000) (B₃ := -18758909 / 15625)
        (B₄ := -884721 / 625) (B₅ := -4212 / 5) (B₆ := -202) (by norm_num) hcI
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by ring)
    have hk2 : 29 / 4 * c ^ 6 + 8 * c ^ 5 - 54 * c ^ 4 - 48 * c ^ 3 +
        100 * c ^ 2 + 64 * c - 17 ≤ 0 :=
      poly_nonpos_of_bernstein6 (B₀ := -33153291491 / 62500000000)
        (B₁ := -4237383099 / 62500000) (B₂ := -2006204259 / 6250000) (B₃ := -367669 / 625)
        (B₄ := -312591 / 625) (B₅ := -4566 / 25) (B₆ := -17) (by norm_num) hcI
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by ring)
    have hk3 : -7 * c ^ 6 + 10 * c ^ 5 + 40 * c ^ 4 - 32 * c ^ 3 -
        32 * c ^ 2 - 32 * c - 64 ≤ 0 :=
      poly_nonpos_of_bernstein6 (B₀ := -1278431889147 / 15625000000)
        (B₁ := -66444802263 / 156250000) (B₂ := -136172547 / 156250) (B₃ := -13687506 / 15625)
        (B₄ := -267876 / 625) (B₅ := -2016 / 25) (B₆ := 0) (by norm_num) hcI
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by ring)
    have hk4 : c ^ 6 - 4 * c ^ 5 - 8 * c ^ 4 + 32 * c ^ 3 + 16 * c ^ 2 - 64 * c - 1 ≤ 0 :=
      poly_nonpos_of_bernstein6 (B₀ := -150694444279 / 15625000000)
        (B₁ := -1695456951 / 39062500) (B₂ := -117580857 / 1562500) (B₃ := -981056 / 15625)
        (B₄ := -16431 / 625) (B₅ := -6) (B₆ := -1) (by norm_num) hcI
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by ring)
    have hx2_lt1 : x ^ 2 < 1 := by linarith [one_sub_sq_pos hx]
    have hx4_lt1 : x ^ 4 < 1 := by
      linarith [show 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) by ring,
        mul_pos (sub_pos.mpr hx2_lt1) (show 0 < 1 + x ^ 2 by positivity)]
    dsimp only [interiorBoundH]
    linarith [mul_nonpos_of_nonpos_of_nonneg hk2 (sq_nonneg x),
      mul_nonpos_of_nonpos_of_nonneg hk3 (show 0 ≤ x ^ 3 by positivity),
      mul_nonpos_of_nonpos_of_nonneg hk4 (show 0 ≤ x ^ 4 by positivity)]

/-- Strict upper bound $\vartheta(c, x, y) < 320$ on the open cuboid interior
$(0, 2) \times (0, 1) \times (0, 1)$. -/
theorem vartheta_interior_lt_320 {c x y : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    vartheta c x y < 320 := by
  have hK1 : 0 < coeffY1 c x := coeffY1_pos hc hx
  have h1my : 0 < 1 - y := sub_pos.mpr hy.2
  have h4c2 : 0 < 4 - c ^ 2 := four_sub_sq_pos hc
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x2 : 0 < 1 - x ^ 2 := one_sub_sq_pos hx
  have hfac_pos : 0 < 4 * (4 - c ^ 2) * (1 - x) * (1 - x ^ 2) := by positivity
  rcases le_or_gt 0 (c ^ 2 * (x - 8) - 4 * (x - 5)) with hD1 | hD2
  · have hK2_nonneg : 0 ≤ coeffY2 c x := mul_nonneg (le_of_lt hfac_pos) hD1
    have h1my2 : 0 ≤ 1 - y ^ 2 := le_of_lt (one_sub_sq_pos hy)
    linarith [mul_pos hK1 h1my, mul_nonneg hK2_nonneg h1my2,
      vartheta_le_320_of_y_eq_one ⟨le_of_lt hc.1, le_of_lt hc.2⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩,
      show vartheta c x 1 - vartheta c x y =
        coeffY1 c x * (1 - y) + coeffY2 c x * (1 - y ^ 2) by
          rw [vartheta_decomp_y c x 1, vartheta_decomp_y c x y]; ring]
  · have hK2_neg : coeffY2 c x < 0 := mul_neg_of_pos_of_neg hfac_pos hD2
    have hy0 : 0 < y := hy.1
    have hK2_term : coeffY2 c x * y ^ 2 < 0 := mul_neg_of_neg_of_pos hK2_neg (by positivity)
    have hstep_y : vartheta c x y < vartheta c x 0 + coeffY1 c x := by
      rw [vartheta_decomp_y]; linarith [mul_pos hK1 h1my]
    have hc0 : 0 < c := hc.1
    have hL1_pos : 0 < (4 - c ^ 2) *
        (6 * (c ^ 2 - 2) ^ 2 + 72 + 1 / 2 * c ^ 4 + 8 * c + 10 * c ^ 3) := by positivity
    have hstep_x : vartheta c x 0 + coeffY1 c x < interiorBoundH c x := by
      linarith [mul_pos hL1_pos h1mx,
        show interiorBoundH c x - (vartheta c x 0 + coeffY1 c x) =
          (4 - c ^ 2) * (6 * (c ^ 2 - 2) ^ 2 + 72 + 1 / 2 * c ^ 4 + 8 * c + 10 * c ^ 3) *
            (1 - x) by dsimp only [interiorBoundH, coeffY1]; rw [vartheta_def]; ring]
    have hc16 : 16 / 7 < c ^ 2 := by
      linarith [mul_pos h1mx h4c2,
        show (1 - x) * (4 - c ^ 2) = 4 - c ^ 2 - x * (4 - c ^ 2) by ring]
    linarith [interiorBoundH_lt_300 hc hc16 hx]

/-! ### Global cuboid maximum -/

/-- Global upper bound $\vartheta(c, x, y) \le 320$ on $[0, 2] \times [0, 1] \times [0, 1]$. -/
theorem vartheta_le_320 {c x y : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    vartheta c x y ≤ 320 := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · exact vartheta_face_c0 hx hy
  rcases eq_or_lt_of_le hc.2 with rfl | hc2
  · exact vartheta_face_c2 x y
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact vartheta_face_x0 hc hy
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · exact vartheta_edge_x1 hc y
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact vartheta_face_y0 hc hx
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · exact vartheta_le_320_of_y_eq_one hc hx
  exact le_of_lt (vartheta_interior_lt_320 ⟨hc0, hc2⟩ ⟨hx0, hx1⟩ ⟨hy0, hy1⟩)

/-- Exact supremum $\sup_{\Omega} \vartheta = 320$ on the closed cuboid
$\Omega = [0, 2] \times [0, 1] \times [0, 1]$. -/
theorem sSup_vartheta_cuboid :
    sSup ((fun p : ℝ × ℝ × ℝ ↦ vartheta p.1 p.2.1 p.2.2) ''
      (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 320 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · exact ⟨(0, 0, 1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩, vartheta_zero_zero_one⟩
  · rintro _ ⟨⟨c, x, y⟩, ⟨hc, hx, hy⟩, rfl⟩
    exact vartheta_le_320 hc hx hy

end

end Papers.arxiv_2310_02666
