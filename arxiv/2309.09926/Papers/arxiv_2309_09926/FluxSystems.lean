module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2309_09926.TripleIntegralsHaar

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linear Systems, Exact Flux Coefficients, Scaling, and Appendix B (Erratum 6)

Formalization of the $7 \times 7$ global stencil system (`Appendix:B`) and $5 \times 5$
substencil systems (`A_m X_m = B_m`), factorization into evaluation matrices times basis
averaging transforms, non-singularity, numerical flux coefficient vectors `fluxCoeffs7` and
`fluxCoeffs5`, exact reproduction on `gamma7`/`gamma5`, zero-sum partition of unity, scale
invariance, and Erratum 6 (`arXiv:2309.09926`).

## Main declarations

- Stencils & collocation matrices: `Papers.arxiv_2309_09926.nodes7`,
  `Papers.arxiv_2309_09926.nodes5`, `Papers.arxiv_2309_09926.fluxMatrix7`,
  `Papers.arxiv_2309_09926.fluxMatrix5`, `Papers.arxiv_2309_09926.appendixBMatrix`,
  `Papers.arxiv_2309_09926.repairedAppendixBMatrix`,
  `Papers.arxiv_2309_09926.repairedAppendixBMatrix_eq_fluxMatrix7`,
  `Papers.arxiv_2309_09926.appendixBMatrix_erratum6`,
  `Papers.arxiv_2309_09926.printedSubMatrix5`,
  `Papers.arxiv_2309_09926.printedSubMatrix5_eq_fluxMatrix5`.
- Factorization & non-singularity: `Papers.arxiv_2309_09926.avgFactorExp`,
  `Papers.arxiv_2309_09926.avgFactorTrig`,
  `Papers.arxiv_2309_09926.basisAvgTransform7`,
  `Papers.arxiv_2309_09926.basisAvgTransform5`,
  `Papers.arxiv_2309_09926.fluxMatrix7_eq_evalMatrix_mul`,
  `Papers.arxiv_2309_09926.fluxMatrix5_eq_evalMatrix_mul`,
  `Papers.arxiv_2309_09926.det_fluxMatrix5_ne_zero`,
  `Papers.arxiv_2309_09926.det_fluxMatrix7_ne_zero`.
- Flux coefficients & exactness: `Papers.arxiv_2309_09926.fluxEval7`,
  `Papers.arxiv_2309_09926.fluxEval5`, `Papers.arxiv_2309_09926.fluxCoeffs7`,
  `Papers.arxiv_2309_09926.fluxCoeffs5`,
  `Papers.arxiv_2309_09926.fluxMatrix7_transpose_mulVec_fluxCoeffs7`,
  `Papers.arxiv_2309_09926.fluxMatrix5_transpose_mulVec_fluxCoeffs5`,
  `Papers.arxiv_2309_09926.exact_fluxCoeffs7_gamma7`,
  `Papers.arxiv_2309_09926.exact_fluxCoeffs5_gamma5`,
  `Papers.arxiv_2309_09926.sum_fluxCoeffs7`,
  `Papers.arxiv_2309_09926.sum_fluxCoeffs5`,
  `Papers.arxiv_2309_09926.fluxCoeffs7_scale`,
  `Papers.arxiv_2309_09926.fluxCoeffs5_scale`.

## Source correspondence

`Dispersive_LR.tex`:
`\label{eqn:11}`–`\label{eqn:G_half}` (lines 267–283),
`\label{eqn:11b}`–`\label{eqn:21}` (lines 366–436), and Appendix B (lines 1394–1411).

## Formalization Notes

**Erratum 6 (`line 1401`, Appendix B row 5, column 4)**:
For row $x = 2\Delta x$, the printed entry writes
$-\frac{4 e^{2\lambda\Delta x}\sinh(2\lambda\Delta x / 2)}{\lambda^3\Delta x^3}
+ \frac{4 e^{2\lambda\Delta x}\cosh(2\lambda\Delta x)\sinh(\lambda\Delta x/2)}
{\lambda^3\Delta x^3}$
instead of $\sinh(\lambda\Delta x / 2)$ and $\cosh(\lambda\Delta x)$ as dictated by
`\label{eqn:11}` (`appendixBMatrix_erratum6`). Repairing those two arguments yields
`repairedAppendixBMatrix_eq_fluxMatrix7`.
-/

public section

namespace Papers.arxiv_2309_09926

open Matrix Set
open scoped Matrix

/-! ### 1. Stencil Nodes, Collocation Matrices, Appendix B, and Erratum 6 -/

section CollocationMatrices

/-- Relative stencil nodes `{-2Δx, -Δx, 0, Δx, 2Δx, 3Δx, 4Δx}` for the 7-point stencil $S_7$. -/
def nodes7 (Δx : ℝ) : Fin 7 → ℝ := fun k ↦ ((k : ℝ) - 2) * Δx

theorem nodes7_def (Δx : ℝ) : nodes7 Δx = fun k : Fin 7 ↦ ((k : ℝ) - 2) * Δx := by rfl

@[simp, grind =] theorem nodes7_apply (Δx : ℝ) (k : Fin 7) :
    nodes7 Δx k = ((k : ℝ) - 2) * Δx := by rfl

/-- Relative stencil nodes `S_m = {(m-2)Δx, ..., (m+2)Δx}` for substencil `m : Fin 3`. -/
def nodes5 (m : Fin 3) (Δx : ℝ) : Fin 5 → ℝ := fun k ↦ ((m : ℝ) + (k : ℝ) - 2) * Δx

theorem nodes5_def (m : Fin 3) (Δx : ℝ) :
    nodes5 m Δx = fun k : Fin 5 ↦ ((m : ℝ) + (k : ℝ) - 2) * Δx := by rfl

@[simp, grind =] theorem nodes5_apply (m : Fin 3) (Δx : ℝ) (k : Fin 5) :
    nodes5 m Δx k = ((m : ℝ) + (k : ℝ) - 2) * Δx := by rfl

theorem nodes7_strictMono {Δx : ℝ} (hΔx : 0 < Δx) : StrictMono (nodes7 Δx) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hij) 2) hΔx

theorem nodes7_strictAnti {Δx : ℝ} (hΔx : Δx < 0) : StrictAnti (nodes7 Δx) :=
  fun _ _ hij ↦ mul_lt_mul_of_neg_right (sub_lt_sub_right (Nat.cast_lt.mpr hij) 2) hΔx

theorem nodes5_strictMono (m : Fin 3) {Δx : ℝ} (hΔx : 0 < Δx) : StrictMono (nodes5 m Δx) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr hij]) hΔx

theorem nodes5_strictAnti (m : Fin 3) {Δx : ℝ} (hΔx : Δx < 0) : StrictAnti (nodes5 m Δx) :=
  fun _ _ hij ↦ mul_lt_mul_of_neg_right (by linarith [Nat.cast_lt (α := ℝ).mpr hij]) hΔx

/-- The $7 \times 7$ triple-sliding-average collocation matrix
$A_{i, j} = \mathrm{tripleAvg}_{\Delta x}(\Phi_j)(x_i)$ on `S_7`. -/
noncomputable def fluxMatrix7 (lam Δx : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ tripleAvg Δx (expBasis7 lam j) (nodes7 Δx i)

theorem fluxMatrix7_def (lam Δx : ℝ) :
    fluxMatrix7 lam Δx =
      Matrix.of fun i j ↦ tripleAvg Δx (expBasis7 lam j) (nodes7 Δx i) := by rfl

@[simp, grind =] theorem fluxMatrix7_apply (lam Δx : ℝ) (i j : Fin 7) :
    fluxMatrix7 lam Δx i j = tripleAvg Δx (expBasis7 lam j) (nodes7 Δx i) := by rfl

/-- The $5 \times 5$ triple-sliding-average collocation matrix
$(A_m)_{i, j} = \mathrm{tripleAvg}_{\Delta x}(\Phi_j)((m + i - 2)\Delta x)$ on `S_m`. -/
noncomputable def fluxMatrix5 (m : Fin 3) (lam Δx : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ tripleAvg Δx (expBasis5 lam j) (nodes5 m Δx i)

theorem fluxMatrix5_def (m : Fin 3) (lam Δx : ℝ) :
    fluxMatrix5 m lam Δx =
      Matrix.of fun i j ↦ tripleAvg Δx (expBasis5 lam j) (nodes5 m Δx i) := by rfl

@[simp, grind =] theorem fluxMatrix5_apply (m : Fin 3) (lam Δx : ℝ) (i j : Fin 5) :
    fluxMatrix5 m lam Δx i j = tripleAvg Δx (expBasis5 lam j) (nodes5 m Δx i) := by rfl

/-- Exponential triple-average scaling factor `8 * sinh (z / 2) ^ 3 / z ^ 3`. -/
noncomputable def avgFactorExp (z : ℝ) : ℝ := 8 * Real.sinh (z / 2) ^ 3 / z ^ 3

/-- Trigonometric triple-average scaling factor `8 * sin (z / 2) ^ 3 / z ^ 3`. -/
noncomputable def avgFactorTrig (z : ℝ) : ℝ := 8 * Real.sin (z / 2) ^ 3 / z ^ 3

theorem avgFactorExp_def (z : ℝ) :
    avgFactorExp z = 8 * Real.sinh (z / 2) ^ 3 / z ^ 3 := by rfl

theorem avgFactorTrig_def (z : ℝ) :
    avgFactorTrig z = 8 * Real.sin (z / 2) ^ 3 / z ^ 3 := by rfl

private lemma expBasis7_fun_eq (lam : ℝ) : ∀ j : Fin 7,
    expBasis7 lam j = match j with
      | 0 => fun _ ↦ 1 | 1 => id | 2 => (· ^ 2)
      | 3 => fun t ↦ Real.exp (lam * t) | 4 => fun t ↦ Real.exp (-lam * t)
      | 5 => fun t ↦ Real.cos (lam * t) | 6 => fun t ↦ Real.sin (lam * t)
  | 0 => funext (expBasis7_zero lam) | 1 => funext (expBasis7_one lam)
  | 2 => funext (expBasis7_two lam) | 3 => funext (expBasis7_three lam)
  | 4 => funext (expBasis7_four lam) | 5 => funext (expBasis7_five lam)
  | 6 => funext (expBasis7_six lam)

private lemma expBasis5_fun_eq (lam : ℝ) : ∀ j : Fin 5,
    expBasis5 lam j = match j with
      | 0 => fun _ ↦ 1 | 1 => id | 2 => (· ^ 2)
      | 3 => fun t ↦ Real.exp (lam * t) | 4 => fun t ↦ Real.exp (-lam * t)
  | 0 => funext (expBasis5_zero lam) | 1 => funext (expBasis5_one lam)
  | 2 => funext (expBasis5_two lam) | 3 => funext (expBasis5_three lam)
  | 4 => funext (expBasis5_four lam)

private lemma tripleAvg_expBasis7_eq {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) (x : ℝ) :
    ∀ j : Fin 7, tripleAvg Δx (expBasis7 lam j) x = match j with
      | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
      | 3 => avgFactorExp (lam * Δx) * Real.exp (lam * x)
      | 4 => avgFactorExp (lam * Δx) * Real.exp (-lam * x)
      | 5 => avgFactorTrig (lam * Δx) * Real.cos (lam * x)
      | 6 => avgFactorTrig (lam * Δx) * Real.sin (lam * x)
  | 0 => by rw [expBasis7_fun_eq, tripleAvg_one hΔx]
  | 1 => by rw [expBasis7_fun_eq, tripleAvg_id hΔx]
  | 2 => by rw [expBasis7_fun_eq, tripleAvg_sq hΔx]
  | 3 => by rw [expBasis7_fun_eq, tripleAvg_exp_mul hΔx hlam, avgFactorExp_def]; ring
  | 4 => by rw [expBasis7_fun_eq, tripleAvg_exp_neg_mul hΔx hlam, avgFactorExp_def]; ring
  | 5 => by rw [expBasis7_fun_eq, tripleAvg_cos_mul hΔx hlam, avgFactorTrig_def]; ring
  | 6 => by rw [expBasis7_fun_eq, tripleAvg_sin_mul hΔx hlam, avgFactorTrig_def]; ring

private lemma tripleAvg_expBasis5_eq {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) (x : ℝ) :
    ∀ j : Fin 5, tripleAvg Δx (expBasis5 lam j) x = match j with
      | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
      | 3 => avgFactorExp (lam * Δx) * Real.exp (lam * x)
      | 4 => avgFactorExp (lam * Δx) * Real.exp (-lam * x)
  | 0 => by rw [expBasis5_fun_eq, tripleAvg_one hΔx]
  | 1 => by rw [expBasis5_fun_eq, tripleAvg_id hΔx]
  | 2 => by rw [expBasis5_fun_eq, tripleAvg_sq hΔx]
  | 3 => by rw [expBasis5_fun_eq, tripleAvg_exp_mul hΔx hlam, avgFactorExp_def]; ring
  | 4 => by rw [expBasis5_fun_eq, tripleAvg_exp_neg_mul hΔx hlam, avgFactorExp_def]; ring

/-- Literal printed $7 \times 7$ matrix $A$ from Appendix B (`lines 1397–1403`), including the
typographical `2\lambda\Delta x` factors in row 5 (`i = 4`), column 4 (`j = 3`). -/
noncomputable def appendixBMatrix (lam Δx : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    let x := nodes7 Δx i; let z := lam * Δx
    match j with
    | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
    | 3 =>
      if i = 4 then
        -(4 * Real.exp (2 * z) * Real.sinh (2 * z / 2)) / z ^ 3 +
          4 * Real.exp (2 * z) * Real.cosh (2 * z) * Real.sinh (z / 2) / z ^ 3
      else
        -(4 * Real.exp (lam * x) * Real.sinh (z / 2)) / z ^ 3 +
          4 * Real.exp (lam * x) * Real.cosh z * Real.sinh (z / 2) / z ^ 3
    | 4 =>
      Real.exp (lam / 2 * (Δx - 2 * x)) * (-1 + Real.exp z) / z ^ 3 +
        Real.exp (-3 * z / 2 - lam * x) * (-1 + Real.exp z) / z ^ 3 -
        4 * Real.exp (-lam * x) * Real.sinh (z / 2) / z ^ 3
    | 5 => 8 * Real.cos (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3
    | 6 => 8 * Real.sin (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3

/-- Repaired $7 \times 7$ Appendix B matrix matching `eqn:11` on all rows, including row 5. -/
noncomputable def repairedAppendixBMatrix (lam Δx : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    let x := nodes7 Δx i; let z := lam * Δx
    match j with
    | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
    | 3 =>
      -(4 * Real.exp (lam * x) * Real.sinh (z / 2)) / z ^ 3 +
        4 * Real.exp (lam * x) * Real.cosh z * Real.sinh (z / 2) / z ^ 3
    | 4 =>
      Real.exp (lam / 2 * (Δx - 2 * x)) * (-1 + Real.exp z) / z ^ 3 +
        Real.exp (-3 * z / 2 - lam * x) * (-1 + Real.exp z) / z ^ 3 -
        4 * Real.exp (-lam * x) * Real.sinh (z / 2) / z ^ 3
    | 5 => 8 * Real.cos (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3
    | 6 => 8 * Real.sin (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3

theorem appendixBMatrix_def (lam Δx : ℝ) :
    appendixBMatrix lam Δx = Matrix.of (fun i j ↦
      let x := nodes7 Δx i; let z := lam * Δx
      match j with
      | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
      | 3 =>
        if i = 4 then
          -(4 * Real.exp (2 * z) * Real.sinh (2 * z / 2)) / z ^ 3 +
            4 * Real.exp (2 * z) * Real.cosh (2 * z) * Real.sinh (z / 2) / z ^ 3
        else
          -(4 * Real.exp (lam * x) * Real.sinh (z / 2)) / z ^ 3 +
            4 * Real.exp (lam * x) * Real.cosh z * Real.sinh (z / 2) / z ^ 3
      | 4 =>
        Real.exp (lam / 2 * (Δx - 2 * x)) * (-1 + Real.exp z) / z ^ 3 +
          Real.exp (-3 * z / 2 - lam * x) * (-1 + Real.exp z) / z ^ 3 -
          4 * Real.exp (-lam * x) * Real.sinh (z / 2) / z ^ 3
      | 5 => 8 * Real.cos (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3
      | 6 => 8 * Real.sin (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3) := by rfl

theorem repairedAppendixBMatrix_def (lam Δx : ℝ) :
    repairedAppendixBMatrix lam Δx = Matrix.of (fun i j ↦
      let x := nodes7 Δx i; let z := lam * Δx
      match j with
      | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
      | 3 =>
        -(4 * Real.exp (lam * x) * Real.sinh (z / 2)) / z ^ 3 +
          4 * Real.exp (lam * x) * Real.cosh z * Real.sinh (z / 2) / z ^ 3
      | 4 =>
        Real.exp (lam / 2 * (Δx - 2 * x)) * (-1 + Real.exp z) / z ^ 3 +
          Real.exp (-3 * z / 2 - lam * x) * (-1 + Real.exp z) / z ^ 3 -
          4 * Real.exp (-lam * x) * Real.sinh (z / 2) / z ^ 3
      | 5 => 8 * Real.cos (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3
      | 6 => 8 * Real.sin (lam * x) * Real.sin (z / 2) ^ 3 / z ^ 3) := by rfl

/-- The repaired Appendix B matrix equals `fluxMatrix7 lam Δx` for all `lam ≠ 0` and `Δx ≠ 0`. -/
theorem repairedAppendixBMatrix_eq_fluxMatrix7 {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    repairedAppendixBMatrix lam Δx = fluxMatrix7 lam Δx := by
  ext i j
  rw [repairedAppendixBMatrix_def, fluxMatrix7_apply, Matrix.of_apply]
  have hz : lam ^ 3 * Δx ^ 3 = (lam * Δx) ^ 3 := by ring
  have h4 : ∀ i : Fin 7, -3 * (lam * Δx) / 2 - lam * nodes7 Δx i =
      -3 * lam * Δx / 2 - lam * nodes7 Δx i := fun _ ↦ by ring
  fin_cases j
  · rw [expBasis7_fun_eq, tripleAvg_one hΔx]
  · rw [expBasis7_fun_eq, tripleAvg_id hΔx]
  · rw [expBasis7_fun_eq, tripleAvg_sq hΔx]
  · rw [expBasis7_fun_eq, tripleAvg_exp_mul_eq_printed_seven hΔx hlam, hz]
  · rw [expBasis7_fun_eq, tripleAvg_exp_neg_mul_eq_printed_seven hΔx hlam]; dsimp; rw [h4 i, hz]
  · rw [expBasis7_fun_eq, tripleAvg_cos_mul hΔx hlam, hz]
  · rw [expBasis7_fun_eq, tripleAvg_sin_mul hΔx hlam, hz]

/-- **Erratum 6 (`line 1401`)**: at `lam = 2 * log 2` and `Δx = 1`, the printed Appendix B matrix
differs from `fluxMatrix7` on row `4` (`x = 2Δx`), column `3`, whereas `repairedAppendixBMatrix`
agrees with `fluxMatrix7` everywhere. -/
theorem appendixBMatrix_erratum6 :
    let lam : ℝ := 2 * Real.log 2
    appendixBMatrix lam 1 ≠ fluxMatrix7 lam 1 ∧
      appendixBMatrix lam 1 4 3 = (531 / 2 : ℝ) / lam ^ 3 ∧
      fluxMatrix7 lam 1 4 3 = (54 : ℝ) / lam ^ 3 ∧
      repairedAppendixBMatrix lam 1 = fluxMatrix7 lam 1 := by
  dsimp only
  set lam : ℝ := 2 * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam : lam ≠ 0 := (mul_pos two_pos hlog).ne'
  have hhalf : Real.exp (lam / 2) = 2 := by
    rw [show lam / 2 = Real.log 2 by dsimp [lam]; ring, Real.exp_log two_pos]
  have he1 : Real.exp lam = 4 := by
    rw [show lam = Real.log 2 + Real.log 2 by dsimp [lam]; ring, Real.exp_add,
      Real.exp_log two_pos]; norm_num
  have he2 : Real.exp (2 * lam) = 16 := by
    rw [show 2 * lam = lam + lam by ring, Real.exp_add, he1]; norm_num
  have hen1 : Real.exp (-lam) = 1 / 4 := by rw [Real.exp_neg, he1]; norm_num
  have hen2 : Real.exp (-(2 * lam)) = 1 / 16 := by rw [Real.exp_neg, he2]; norm_num
  have henh : Real.exp (-(lam / 2)) = 1 / 2 := by rw [Real.exp_neg, hhalf]; norm_num
  have hsh_half : Real.sinh (lam / 2) = 3 / 4 := by rw [Real.sinh_eq, hhalf, henh]; norm_num
  have hsh_full : Real.sinh (2 * lam / 2) = 15 / 8 := by
    rw [show 2 * lam / 2 = lam by ring, Real.sinh_eq, he1, hen1]; norm_num
  have hch_two : Real.cosh (2 * lam) = 257 / 32 := by rw [Real.cosh_eq, he2, hen2]; norm_num
  have hrep := repairedAppendixBMatrix_eq_fluxMatrix7 hlam one_ne_zero
  have happ : appendixBMatrix lam 1 4 3 = (531 / 2 : ℝ) / lam ^ 3 := by
    rw [appendixBMatrix_def]; dsimp; rw [mul_one, hsh_full, hch_two, hsh_half, he2]; ring
  have htrue : fluxMatrix7 lam 1 4 3 = (54 : ℝ) / lam ^ 3 := by
    rw [fluxMatrix7_apply, expBasis7_fun_eq, nodes7_apply, tripleAvg_exp_mul one_ne_zero hlam,
      one_pow, mul_one, mul_one, show lam * ((4 : Fin 7).1 - 2 : ℝ) = 2 * lam by norm_num; ring,
      he2, hsh_half]; ring
  have hne : appendixBMatrix lam 1 ≠ fluxMatrix7 lam 1 := by
    intro h
    have h43 := congrArg (fun M ↦ M 4 3) h
    rw [happ, htrue, div_left_inj₀ (pow_ne_zero 3 hlam)] at h43
    norm_num at h43
  exact ⟨hne, happ, htrue, hrep⟩

/-- Literal printed $5 \times 5$ substencil matrices `A_0, A_1, A_2` (`lines 382–420`). -/
noncomputable def printedSubMatrix5 (m : Fin 3) (lam Δx : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    let x := nodes5 m Δx i
    let z := lam * Δx
    match j with
    | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
    | 3 => Real.exp (-3 * z / 2 + x * lam) * (-1 + Real.exp z) ^ 3 / z ^ 3
    | 4 => Real.exp (-3 * z / 2 - lam * x) * (-1 + Real.exp z) ^ 3 / z ^ 3

theorem printedSubMatrix5_def (m : Fin 3) (lam Δx : ℝ) :
    printedSubMatrix5 m lam Δx = Matrix.of (fun i j ↦
      let x := nodes5 m Δx i
      let z := lam * Δx
      match j with
      | 0 => 1 | 1 => x | 2 => Δx ^ 2 / 4 + x ^ 2
      | 3 => Real.exp (-3 * z / 2 + x * lam) * (-1 + Real.exp z) ^ 3 / z ^ 3
      | 4 => Real.exp (-3 * z / 2 - lam * x) * (-1 + Real.exp z) ^ 3 / z ^ 3) := by rfl

/-- `printedSubMatrix5 m lam Δx` equals `fluxMatrix5 m lam Δx` for all `lam ≠ 0` and `Δx ≠ 0`. -/
theorem printedSubMatrix5_eq_fluxMatrix5 (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0)
    (hΔx : Δx ≠ 0) : printedSubMatrix5 m lam Δx = fluxMatrix5 m lam Δx := by
  ext i j
  rw [printedSubMatrix5_def, fluxMatrix5_apply, Matrix.of_apply]
  have h1 : -3 * (lam * Δx) / 2 + nodes5 m Δx i * lam =
      -3 * lam * Δx / 2 + nodes5 m Δx i * lam := by ring
  have h2 : -3 * (lam * Δx) / 2 - lam * nodes5 m Δx i =
      -3 * lam * Δx / 2 - lam * nodes5 m Δx i := by ring
  have hz : lam ^ 3 * Δx ^ 3 = (lam * Δx) ^ 3 := by ring
  fin_cases j
  · rw [expBasis5_fun_eq, tripleAvg_one hΔx]
  · rw [expBasis5_fun_eq, tripleAvg_id hΔx]
  · rw [expBasis5_fun_eq, tripleAvg_sq hΔx]
  · rw [expBasis5_fun_eq, tripleAvg_exp_mul_eq_printed_five hΔx hlam]; dsimp; rw [h1, hz]
  · rw [expBasis5_fun_eq, tripleAvg_exp_neg_mul_eq_printed_five hΔx hlam]; dsimp; rw [h2, hz]

end CollocationMatrices

/-! ### 2. Matrix Factorization and Non-Singularity -/

section NonSingularity

/-- Nonvanishing of `avgFactorExp z` for every `z ≠ 0`. -/
theorem avgFactorExp_ne_zero {z : ℝ} (hz : z ≠ 0) : avgFactorExp z ≠ 0 := by
  rw [avgFactorExp_def]
  have hsinh : Real.sinh (z / 2) ≠ 0 := by
    rw [Real.sinh_eq, div_ne_zero_iff]
    refine ⟨sub_ne_zero.mpr fun h ↦ ?_, two_ne_zero⟩
    have harg := Real.exp_injective h
    exact hz (by linarith)
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsinh)) (pow_ne_zero 3 hz)

/-- Nonvanishing of `avgFactorTrig z` for `z ≠ 0` with `|z| ≤ Real.pi / 6`. -/
theorem avgFactorTrig_ne_zero {z : ℝ} (hz : z ≠ 0) (hspan : |z| ≤ Real.pi / 6) :
    avgFactorTrig z ≠ 0 := by
  rw [avgFactorTrig_def]
  have habs : |z / 2| < Real.pi := by rw [abs_div, abs_two]; linarith [Real.pi_pos]
  have hbounds := abs_lt.mp habs
  have hsin : Real.sin (z / 2) ≠ 0 := by
    rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt hbounds.1 hbounds.2]
    exact div_ne_zero hz two_ne_zero
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsin)) (pow_ne_zero 3 hz)

/-- Upper-triangular $7 \times 7$ basis-averaging change-of-coordinates matrix `T_7`. -/
noncomputable def basisAvgTransform7 (lam Δx : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    if i = j then match i with
      | 0 | 1 | 2 => 1 | 3 | 4 => avgFactorExp (lam * Δx) | 5 | 6 => avgFactorTrig (lam * Δx)
    else if i = 0 ∧ j = 2 then Δx ^ 2 / 4 else 0

/-- Upper-triangular $5 \times 5$ basis-averaging change-of-coordinates matrix `T_5`. -/
noncomputable def basisAvgTransform5 (lam Δx : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = j then match i with
      | 0 | 1 | 2 => 1 | 3 | 4 => avgFactorExp (lam * Δx)
    else if i = 0 ∧ j = 2 then Δx ^ 2 / 4 else 0

theorem basisAvgTransform7_def (lam Δx : ℝ) :
    basisAvgTransform7 lam Δx = Matrix.of (fun i j ↦
      if i = j then match i with
        | 0 | 1 | 2 => 1 | 3 | 4 => avgFactorExp (lam * Δx) | 5 | 6 => avgFactorTrig (lam * Δx)
      else if i = 0 ∧ j = 2 then Δx ^ 2 / 4 else 0) := by rfl

theorem basisAvgTransform5_def (lam Δx : ℝ) :
    basisAvgTransform5 lam Δx = Matrix.of (fun i j ↦
      if i = j then match i with
        | 0 | 1 | 2 => 1 | 3 | 4 => avgFactorExp (lam * Δx)
      else if i = 0 ∧ j = 2 then Δx ^ 2 / 4 else 0) := by rfl

/-- Factorization `fluxMatrix7 = evalMatrix * basisAvgTransform7` for `lam ≠ 0`, `Δx ≠ 0`. -/
theorem fluxMatrix7_eq_evalMatrix_mul {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    fluxMatrix7 lam Δx = evalMatrix (expBasis7 lam) (nodes7 Δx) * basisAvgTransform7 lam Δx := by
  ext i j
  rw [fluxMatrix7_apply, Matrix.mul_apply, Fin.sum_univ_seven, tripleAvg_expBasis7_eq hlam hΔx]
  simp only [evalMatrix_apply, basisAvgTransform7_def, Matrix.of_apply]
  fin_cases j <;> simp [expBasis7_zero, expBasis7_one, expBasis7_two, expBasis7_three,
    expBasis7_four, expBasis7_five, expBasis7_six, mul_comm]

/-- Factorization `fluxMatrix5 = evalMatrix * basisAvgTransform5` for `lam ≠ 0`, `Δx ≠ 0`. -/
theorem fluxMatrix5_eq_evalMatrix_mul (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0)
    (hΔx : Δx ≠ 0) :
    fluxMatrix5 m lam Δx =
      evalMatrix (expBasis5 lam) (nodes5 m Δx) * basisAvgTransform5 lam Δx := by
  ext i j
  rw [fluxMatrix5_apply, Matrix.mul_apply, Fin.sum_univ_five, tripleAvg_expBasis5_eq hlam hΔx]
  simp only [evalMatrix_apply, basisAvgTransform5_def, Matrix.of_apply]
  fin_cases j <;> simp [expBasis5_zero, expBasis5_one, expBasis5_two, expBasis5_three,
    expBasis5_four, mul_comm]

/-- Exact determinant of `basisAvgTransform7`. -/
theorem det_basisAvgTransform7 (lam Δx : ℝ) :
    (basisAvgTransform7 lam Δx).det =
      avgFactorExp (lam * Δx) ^ 2 * avgFactorTrig (lam * Δx) ^ 2 := by
  have hut : (basisAvgTransform7 lam Δx).IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_gt hij
    have hne0 : ¬ (i = 0 ∧ j = 2) := fun ⟨h0, _⟩ ↦ by
      subst h0; exact absurd hij (not_lt_of_ge j.zero_le)
    simp [basisAvgTransform7_def, hne, hne0]
  rw [Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_seven]
  simp only [basisAvgTransform7_def, Matrix.of_apply, ↓reduceIte]; ring

/-- Exact determinant of `basisAvgTransform5`. -/
theorem det_basisAvgTransform5 (lam Δx : ℝ) :
    (basisAvgTransform5 lam Δx).det = avgFactorExp (lam * Δx) ^ 2 := by
  have hut : (basisAvgTransform5 lam Δx).IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_gt hij
    have hne0 : ¬ (i = 0 ∧ j = 2) := fun ⟨h0, _⟩ ↦ by
      subst h0; exact absurd hij (not_lt_of_ge j.zero_le)
    simp [basisAvgTransform5_def, hne, hne0]
  rw [Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_five]
  simp only [basisAvgTransform5_def, Matrix.of_apply, ↓reduceIte]; ring

private lemma det_evalMatrix_submatrix_rev {n : ℕ} (b : Fin n → ℝ → ℝ) (s : Fin n → ℝ) :
    (evalMatrix b (s ∘ Fin.rev)).det =
      (Equiv.Perm.sign (@Fin.revPerm n) : ℝ) * (evalMatrix b s).det := by
  have hsub : evalMatrix b (s ∘ Fin.rev) = (evalMatrix b s).submatrix (@Fin.revPerm n) id := by
    ext i j; simp [evalMatrix_apply]
  rw [hsub, Matrix.det_permute (@Fin.revPerm n)]

/-- Non-singularity of the $5 \times 5$ substencil matrix `fluxMatrix5 m lam Δx` for every
`lam ≠ 0` and `Δx ≠ 0`. -/
theorem det_fluxMatrix5_ne_zero (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    (fluxMatrix5 m lam Δx).det ≠ 0 := by
  rw [fluxMatrix5_eq_evalMatrix_mul m hlam hΔx, Matrix.det_mul, det_basisAvgTransform5]
  have heval : (evalMatrix (expBasis5 lam) (nodes5 m Δx)).det ≠ 0 := by
    rcases lt_or_gt_of_ne hΔx with hneg | hpos
    · have hmono : StrictMono (nodes5 m Δx ∘ Fin.rev) := fun i j hij ↦
        nodes5_strictAnti m hneg (Fin.rev_lt_rev.mpr hij)
      have hdet := det_evalMatrix_expBasis5_ne_zero hlam hmono
      rw [det_evalMatrix_submatrix_rev] at hdet
      exact right_ne_zero_of_mul hdet
    · exact det_evalMatrix_expBasis5_ne_zero hlam (nodes5_strictMono m hpos)
  exact mul_ne_zero heval (pow_ne_zero 2 (avgFactorExp_ne_zero (mul_ne_zero hlam hΔx)))

/-- Non-singularity of the $7 \times 7$ global stencil matrix `fluxMatrix7 lam Δx` for
`lam ≠ 0`, `Δx ≠ 0`, and `|lam * Δx| ≤ Real.pi / 6`. -/
theorem det_fluxMatrix7_ne_zero {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) : (fluxMatrix7 lam Δx).det ≠ 0 := by
  rw [fluxMatrix7_eq_evalMatrix_mul hlam hΔx, Matrix.det_mul, det_basisAvgTransform7]
  have hz : lam * Δx ≠ 0 := mul_ne_zero hlam hΔx
  have heval : (evalMatrix (expBasis7 lam) (nodes7 Δx)).det ≠ 0 := by
    rcases lt_or_gt_of_ne hΔx with hneg | hpos
    · have hmono : StrictMono (nodes7 Δx ∘ Fin.rev) := fun i j hij ↦
        nodes7_strictAnti hneg (Fin.rev_lt_rev.mpr hij)
      have hs : |lam| * ((nodes7 Δx ∘ Fin.rev) 6 - (nodes7 Δx ∘ Fin.rev) 0) ≤ Real.pi := by
        simp only [Function.comp_apply]
        have heq : nodes7 Δx (Fin.rev 6) - nodes7 Δx (Fin.rev 0) = 6 * (-Δx) := by
          simp only [nodes7_apply]; norm_num; ring
        rw [heq, show |lam| * (6 * -Δx) = 6 * |lam * Δx| by
          rw [abs_mul, abs_of_neg hneg]; ring]
        linarith
      have hdet := det_evalMatrix_expBasis7_ne_zero hlam hmono hs
      rw [det_evalMatrix_submatrix_rev] at hdet
      exact right_ne_zero_of_mul hdet
    · have hs : |lam| * (nodes7 Δx 6 - nodes7 Δx 0) ≤ Real.pi := by
        have heq : nodes7 Δx 6 - nodes7 Δx 0 = 6 * Δx := by
          simp only [nodes7_apply, Fin.val_zero]; norm_num; ring
        rw [heq, show |lam| * (6 * Δx) = 6 * |lam * Δx| by
          rw [abs_mul, abs_of_pos hpos]; ring]
        linarith
      exact det_evalMatrix_expBasis7_ne_zero hlam (nodes7_strictMono hpos) hs
  exact mul_ne_zero heval (mul_ne_zero (pow_ne_zero 2 (avgFactorExp_ne_zero hz))
    (pow_ne_zero 2 (avgFactorTrig_ne_zero hz hspan)))

end NonSingularity

/-! ### 3. Numerical Flux Coefficients, Exact Reconstruction, and Scaling -/

section FluxCoefficients

/-- Right-hand-side vector `G(Δx / 2) = q(3Δx / 2) - 2 q(Δx / 2) + q(-Δx / 2)` for the
7-point basis `expBasis7 lam`. -/
noncomputable def fluxEval7 (lam Δx : ℝ) : Fin 7 → ℝ :=
  fun j ↦ secondCentralDiff Δx (expBasis7 lam j) (Δx / 2)

/-- Right-hand-side vector `G(Δx / 2)` for the 5-point basis `expBasis5 lam`. -/
noncomputable def fluxEval5 (lam Δx : ℝ) : Fin 5 → ℝ :=
  fun j ↦ secondCentralDiff Δx (expBasis5 lam j) (Δx / 2)

theorem fluxEval7_def (lam Δx : ℝ) :
    fluxEval7 lam Δx = fun j ↦ secondCentralDiff Δx (expBasis7 lam j) (Δx / 2) := by rfl

theorem fluxEval5_def (lam Δx : ℝ) :
    fluxEval5 lam Δx = fun j ↦ secondCentralDiff Δx (expBasis5 lam j) (Δx / 2) := by rfl

@[simp, grind =] theorem fluxEval7_apply (lam Δx : ℝ) (j : Fin 7) :
    fluxEval7 lam Δx j = secondCentralDiff Δx (expBasis7 lam j) (Δx / 2) := by rfl

@[simp, grind =] theorem fluxEval5_apply (lam Δx : ℝ) (j : Fin 5) :
    fluxEval5 lam Δx j = secondCentralDiff Δx (expBasis5 lam j) (Δx / 2) := by rfl

/-- Seven-point numerical flux coefficient vector `(C_0, ..., C_6)` (`eqn:G_half`). -/
noncomputable def fluxCoeffs7 (lam Δx : ℝ) : Fin 7 → ℝ :=
  (fluxMatrix7 lam Δx)ᵀ⁻¹ *ᵥ fluxEval7 lam Δx

/-- Five-point numerical flux coefficient vector `(C_0^m, ..., C_4^m)` (`eqn:21`). -/
noncomputable def fluxCoeffs5 (m : Fin 3) (lam Δx : ℝ) : Fin 5 → ℝ :=
  (fluxMatrix5 m lam Δx)ᵀ⁻¹ *ᵥ fluxEval5 lam Δx

theorem fluxCoeffs7_def (lam Δx : ℝ) :
    fluxCoeffs7 lam Δx = (fluxMatrix7 lam Δx)ᵀ⁻¹ *ᵥ fluxEval7 lam Δx := by rfl

theorem fluxCoeffs5_def (m : Fin 3) (lam Δx : ℝ) :
    fluxCoeffs5 m lam Δx = (fluxMatrix5 m lam Δx)ᵀ⁻¹ *ᵥ fluxEval5 lam Δx := by rfl

/-- Defining linear system `(fluxMatrix7 lam Δx)ᵀ *ᵥ fluxCoeffs7 lam Δx = fluxEval7 lam Δx`. -/
theorem fluxMatrix7_transpose_mulVec_fluxCoeffs7 {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) :
    (fluxMatrix7 lam Δx)ᵀ *ᵥ fluxCoeffs7 lam Δx = fluxEval7 lam Δx := by
  have hdet : IsUnit (fluxMatrix7 lam Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix7_ne_zero hlam hΔx hspan)
  rw [fluxCoeffs7_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Defining linear system
`(fluxMatrix5 m lam Δx)ᵀ *ᵥ fluxCoeffs5 m lam Δx = fluxEval5 lam Δx`. -/
theorem fluxMatrix5_transpose_mulVec_fluxCoeffs5 (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0)
    (hΔx : Δx ≠ 0) :
    (fluxMatrix5 m lam Δx)ᵀ *ᵥ fluxCoeffs5 m lam Δx = fluxEval5 lam Δx := by
  have hdet : IsUnit (fluxMatrix5 m lam Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix5_ne_zero m hlam hΔx)
  rw [fluxCoeffs5_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma tripleAvg_shift {Δx : ℝ} (hΔx : Δx ≠ 0) (f : ℝ → ℝ) (x₀ y : ℝ) :
    tripleAvg Δx f (x₀ + y) = tripleAvg Δx (fun t ↦ f (x₀ + t)) y := by
  have heq : tripleAvg Δx f (x₀ + y) = tripleAvg Δx f (x₀ + (y / Δx) * Δx) := by
    congr 1; field_simp [hΔx]
  rw [heq, tripleAvg_scale hΔx f x₀ (y / Δx)]
  have heq2 : tripleAvg Δx (fun t ↦ f (x₀ + t)) y =
      tripleAvg Δx (fun t ↦ f (x₀ + t)) (0 + (y / Δx) * Δx) := by
    congr 1; field_simp [hΔx]; ring
  rw [heq2, tripleAvg_scale hΔx (fun t ↦ f (x₀ + t)) 0 (y / Δx)]
  congr 1; ext u; ring_nf

private lemma exact_fluxCoeffs7_shift_zero {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) {g : ℝ → ℝ} (hg : g ∈ gamma7 lam) :
    ∑ j : Fin 7, fluxCoeffs7 lam Δx j * tripleAvg Δx g (nodes7 Δx j) =
      secondCentralDiff Δx g (Δx / 2) := by
  rw [gamma7_def, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, rfl⟩ := hg
  have hcomb : ∀ x : ℝ, tripleAvg Δx (∑ k : Fin 7, c k • expBasis7 lam k) x =
      ∑ k : Fin 7, c k * tripleAvg Δx (expBasis7 lam k) x := fun x ↦ by
    have hfun : (∑ k : Fin 7, c k • expBasis7 lam k) =
        fun t ↦ ∑ k : Fin 7, c k * expBasis7 lam k t :=
      funext fun t ↦ by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, tripleAvg_sum Finset.univ (f := fun k t ↦ c k * expBasis7 lam k t)
      fun k _ ↦ continuous_const.mul (continuous_expBasis7 lam k)]
    simp_rw [tripleAvg_smul]
  have hscd : secondCentralDiff Δx (∑ k : Fin 7, c k • expBasis7 lam k) (Δx / 2) =
      ∑ k : Fin 7, c k * secondCentralDiff Δx (expBasis7 lam k) (Δx / 2) := by
    simp only [secondCentralDiff_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcomb, hscd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (fluxMatrix7_transpose_mulVec_fluxCoeffs7 hlam hΔx hspan) k
  rw [Matrix.mulVec, dotProduct] at hk
  calc ∑ j : Fin 7, fluxCoeffs7 lam Δx j * (c k * tripleAvg Δx (expBasis7 lam k) (nodes7 Δx j))
      = c k * ∑ j : Fin 7, (fluxMatrix7 lam Δx)ᵀ k j * fluxCoeffs7 lam Δx j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.transpose_apply, fluxMatrix7_apply]; ring
    _ = c k * secondCentralDiff Δx (expBasis7 lam k) (Δx / 2) := by rw [hk, fluxEval7_apply]

/-- Exact reconstruction of `secondCentralDiff Δx f (x₀ + Δx / 2)` from `tripleAvg Δx f` via
`fluxCoeffs7` for every `f ∈ gamma7 lam` and arbitrary basepoint `x₀ : ℝ`. -/
theorem exact_fluxCoeffs7_gamma7 {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) {f : ℝ → ℝ} (hf : f ∈ gamma7 lam) (x₀ : ℝ) :
    ∑ j : Fin 7, fluxCoeffs7 lam Δx j * tripleAvg Δx f (x₀ + ((j : ℝ) - 2) * Δx) =
      secondCentralDiff Δx f (x₀ + Δx / 2) := by
  have hshift : (fun t ↦ f (x₀ + t)) ∈ gamma7 lam := by
    simpa [sub_neg_eq_add, add_comm] using shift_mem_gamma7 hf (-x₀)
  have h0 := exact_fluxCoeffs7_shift_zero hlam hΔx hspan hshift
  have hsum : ∑ j : Fin 7, fluxCoeffs7 lam Δx j * tripleAvg Δx f (x₀ + ((j : ℝ) - 2) * Δx) =
      ∑ j : Fin 7, fluxCoeffs7 lam Δx j *
        tripleAvg Δx (fun t ↦ f (x₀ + t)) (nodes7 Δx j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [nodes7_apply, tripleAvg_shift hΔx f x₀]
  rw [hsum, h0, secondCentralDiff_apply, secondCentralDiff_apply,
    show x₀ + (Δx / 2 + Δx) = x₀ + Δx / 2 + Δx by ring,
    show x₀ + (Δx / 2 - Δx) = x₀ + Δx / 2 - Δx by ring]

private lemma exact_fluxCoeffs5_shift_zero (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0)
    (hΔx : Δx ≠ 0) {g : ℝ → ℝ} (hg : g ∈ gamma5 lam) :
    ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * tripleAvg Δx g (nodes5 m Δx j) =
      secondCentralDiff Δx g (Δx / 2) := by
  rw [gamma5_def, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c, rfl⟩ := hg
  have hcomb : ∀ x : ℝ, tripleAvg Δx (∑ k : Fin 5, c k • expBasis5 lam k) x =
      ∑ k : Fin 5, c k * tripleAvg Δx (expBasis5 lam k) x := fun x ↦ by
    have hfun : (∑ k : Fin 5, c k • expBasis5 lam k) =
        fun t ↦ ∑ k : Fin 5, c k * expBasis5 lam k t :=
      funext fun t ↦ by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, tripleAvg_sum Finset.univ (f := fun k t ↦ c k * expBasis5 lam k t)
      fun k _ ↦ continuous_const.mul (continuous_expBasis5 lam k)]
    simp_rw [tripleAvg_smul]
  have hscd : secondCentralDiff Δx (∑ k : Fin 5, c k • expBasis5 lam k) (Δx / 2) =
      ∑ k : Fin 5, c k * secondCentralDiff Δx (expBasis5 lam k) (Δx / 2) := by
    simp only [secondCentralDiff_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcomb, hscd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (fluxMatrix5_transpose_mulVec_fluxCoeffs5 m hlam hΔx) k
  rw [Matrix.mulVec, dotProduct] at hk
  calc ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * (c k * tripleAvg Δx (expBasis5 lam k) (nodes5 m Δx j))
      = c k * ∑ j : Fin 5, (fluxMatrix5 m lam Δx)ᵀ k j * fluxCoeffs5 m lam Δx j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.transpose_apply, fluxMatrix5_apply]; ring
    _ = c k * secondCentralDiff Δx (expBasis5 lam k) (Δx / 2) := by rw [hk, fluxEval5_apply]

/-- Exact reconstruction of `secondCentralDiff Δx f (x₀ + Δx / 2)` from `tripleAvg Δx f` via
`fluxCoeffs5 m` for every `f ∈ gamma5 lam` and arbitrary basepoint `x₀ : ℝ`. -/
theorem exact_fluxCoeffs5_gamma5 (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    {f : ℝ → ℝ} (hf : f ∈ gamma5 lam) (x₀ : ℝ) :
    ∑ j : Fin 5, fluxCoeffs5 m lam Δx j * tripleAvg Δx f (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) =
      secondCentralDiff Δx f (x₀ + Δx / 2) := by
  have hshift : (fun t ↦ f (x₀ + t)) ∈ gamma5 lam := by
    simpa [sub_neg_eq_add, add_comm] using shift_mem_gamma5 hf (-x₀)
  have h0 := exact_fluxCoeffs5_shift_zero m hlam hΔx hshift
  have hsum : ∑ j : Fin 5, fluxCoeffs5 m lam Δx j *
        tripleAvg Δx f (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx) =
      ∑ j : Fin 5, fluxCoeffs5 m lam Δx j *
        tripleAvg Δx (fun t ↦ f (x₀ + t)) (nodes5 m Δx j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [nodes5_apply, tripleAvg_shift hΔx f x₀]
  rw [hsum, h0, secondCentralDiff_apply, secondCentralDiff_apply,
    show x₀ + (Δx / 2 + Δx) = x₀ + Δx / 2 + Δx by ring,
    show x₀ + (Δx / 2 - Δx) = x₀ + Δx / 2 - Δx by ring]

/-- Conservation / zero-sum property of `fluxCoeffs7`: `∑ j, fluxCoeffs7 lam Δx j = 0`. -/
theorem sum_fluxCoeffs7 {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) : ∑ j : Fin 7, fluxCoeffs7 lam Δx j = 0 := by
  have h := congrFun (fluxMatrix7_transpose_mulVec_fluxCoeffs7 hlam hΔx hspan) 0
  rw [Matrix.mulVec, dotProduct] at h
  simp only [Matrix.transpose_apply, fluxMatrix7_apply, fluxEval7_apply,
    expBasis7_fun_eq, tripleAvg_one hΔx, one_mul, secondCentralDiff_const] at h
  exact h

/-- Conservation / zero-sum property of `fluxCoeffs5 m`: `∑ j, fluxCoeffs5 m lam Δx j = 0`. -/
theorem sum_fluxCoeffs5 (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    ∑ j : Fin 5, fluxCoeffs5 m lam Δx j = 0 := by
  have h := congrFun (fluxMatrix5_transpose_mulVec_fluxCoeffs5 m hlam hΔx) 0
  rw [Matrix.mulVec, dotProduct] at h
  simp only [Matrix.transpose_apply, fluxMatrix5_apply, fluxEval5_apply,
    expBasis5_fun_eq, tripleAvg_one hΔx, one_mul, secondCentralDiff_const] at h
  exact h

private lemma secondCentralDiff_scale_trig_exp (a Δx : ℝ) :
    (secondCentralDiff Δx (fun t ↦ Real.exp (a * t)) (Δx / 2) =
      secondCentralDiff 1 (fun t ↦ Real.exp (a * Δx * t)) (1 / 2)) ∧
      (secondCentralDiff Δx (fun t ↦ Real.cos (a * t)) (Δx / 2) =
        secondCentralDiff 1 (fun t ↦ Real.cos (a * Δx * t)) (1 / 2)) ∧
      (secondCentralDiff Δx (fun t ↦ Real.sin (a * t)) (Δx / 2) =
        secondCentralDiff 1 (fun t ↦ Real.sin (a * Δx * t)) (1 / 2)) := by
  simp only [secondCentralDiff_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [show a * (Δx / 2 + Δx) = a * Δx * (1 / 2 + 1) by ring,
      show a * (Δx / 2) = a * Δx * (1 / 2) by ring,
      show a * (Δx / 2 - Δx) = a * Δx * (1 / 2 - 1) by ring]

/-- Exact scale invariance: `fluxCoeffs7 lam Δx = fluxCoeffs7 (lam * Δx) 1`, reducing the
two-parameter `(lam, Δx)` flux weights to the single dimensionless variable `z = lam * Δx`. -/
theorem fluxCoeffs7_scale {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0)
    (hspan : |lam * Δx| ≤ Real.pi / 6) :
    fluxCoeffs7 lam Δx = fluxCoeffs7 (lam * Δx) 1 := by
  have hz : lam * Δx ≠ 0 := mul_ne_zero hlam hΔx
  have hspan1 : |(lam * Δx) * 1| ≤ Real.pi / 6 := by simpa using hspan
  let s : Fin 7 → ℝ := ![1, Δx, Δx ^ 2, 1, 1, 1, 1]
  have hD : ∀ k : Fin 7,
      ((fluxMatrix7 lam Δx)ᵀ *ᵥ fluxCoeffs7 (lam * Δx) 1) k = fluxEval7 lam Δx k := by
    intro k
    have hk1 := congrFun (fluxMatrix7_transpose_mulVec_fluxCoeffs7 hz one_ne_zero hspan1) k
    rw [Matrix.mulVec, dotProduct] at hk1 ⊢
    have hmatch : ∀ j : Fin 7,
        (fluxMatrix7 lam Δx)ᵀ k j = s k * (fluxMatrix7 (lam * Δx) 1)ᵀ k j := fun j ↦ by
      rw [Matrix.transpose_apply, Matrix.transpose_apply, fluxMatrix7_apply, fluxMatrix7_apply,
        tripleAvg_expBasis7_eq hlam hΔx, tripleAvg_expBasis7_eq hz one_ne_zero]
      fin_cases k <;> dsimp [s] <;> simp only [nodes7_apply, mul_one, one_mul]
      · ring
      · ring
      · rw [show lam * (((j : ℝ) - 2) * Δx) = lam * Δx * ((j : ℝ) - 2) by ring]
      · rw [show -lam * (((j : ℝ) - 2) * Δx) = -(lam * Δx) * ((j : ℝ) - 2) by ring]
      · rw [show lam * (((j : ℝ) - 2) * Δx) = lam * Δx * ((j : ℝ) - 2) by ring]
      · rw [show lam * (((j : ℝ) - 2) * Δx) = lam * Δx * ((j : ℝ) - 2) by ring]
    simp_rw [hmatch, mul_assoc, ← Finset.mul_sum]
    rw [hk1, fluxEval7_apply, fluxEval7_apply, expBasis7_fun_eq, expBasis7_fun_eq]
    fin_cases k <;> dsimp [s]
    · simp
    · simp; ring
    · simp; ring
    · rw [one_mul, (secondCentralDiff_scale_trig_exp lam Δx).1]
    · rw [one_mul, show (fun t ↦ Real.exp (-lam * t)) = fun t ↦ Real.exp ((-lam) * t) from rfl,
        show (fun t ↦ Real.exp (-(lam * Δx) * t)) = fun t ↦ Real.exp ((-lam) * Δx * t) from
          by ext t; ring_nf, (secondCentralDiff_scale_trig_exp (-lam) Δx).1]
    · rw [one_mul, (secondCentralDiff_scale_trig_exp lam Δx).2.1]
    · rw [one_mul, (secondCentralDiff_scale_trig_exp lam Δx).2.2]
  have heq : (fluxMatrix7 lam Δx)ᵀ *ᵥ fluxCoeffs7 (lam * Δx) 1 = fluxEval7 lam Δx := funext hD
  have hdet : IsUnit (fluxMatrix7 lam Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix7_ne_zero hlam hΔx hspan)
  calc fluxCoeffs7 lam Δx
      = (fluxMatrix7 lam Δx)ᵀ⁻¹ *ᵥ ((fluxMatrix7 lam Δx)ᵀ *ᵥ fluxCoeffs7 (lam * Δx) 1) := by
        rw [fluxCoeffs7_def, heq]
    _ = fluxCoeffs7 (lam * Δx) 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact scale invariance: `fluxCoeffs5 m lam Δx = fluxCoeffs5 m (lam * Δx) 1`. -/
theorem fluxCoeffs5_scale (m : Fin 3) {lam Δx : ℝ} (hlam : lam ≠ 0) (hΔx : Δx ≠ 0) :
    fluxCoeffs5 m lam Δx = fluxCoeffs5 m (lam * Δx) 1 := by
  have hz : lam * Δx ≠ 0 := mul_ne_zero hlam hΔx
  let s : Fin 5 → ℝ := ![1, Δx, Δx ^ 2, 1, 1]
  have hD : ∀ k : Fin 5,
      ((fluxMatrix5 m lam Δx)ᵀ *ᵥ fluxCoeffs5 m (lam * Δx) 1) k = fluxEval5 lam Δx k := by
    intro k
    have hk1 := congrFun (fluxMatrix5_transpose_mulVec_fluxCoeffs5 m hz one_ne_zero) k
    rw [Matrix.mulVec, dotProduct] at hk1 ⊢
    have hmatch : ∀ j : Fin 5,
        (fluxMatrix5 m lam Δx)ᵀ k j = s k * (fluxMatrix5 m (lam * Δx) 1)ᵀ k j := fun j ↦ by
      rw [Matrix.transpose_apply, Matrix.transpose_apply, fluxMatrix5_apply, fluxMatrix5_apply,
        tripleAvg_expBasis5_eq hlam hΔx, tripleAvg_expBasis5_eq hz one_ne_zero]
      fin_cases k <;> dsimp [s] <;> simp only [nodes5_apply, mul_one, one_mul]
      · ring
      · ring
      · rw [show lam * (((m : ℝ) + (j : ℝ) - 2) * Δx) = lam * Δx * ((m : ℝ) + (j : ℝ) - 2) by
          ring]
      · rw [show -lam * (((m : ℝ) + (j : ℝ) - 2) * Δx) =
          -(lam * Δx) * ((m : ℝ) + (j : ℝ) - 2) by ring]
    simp_rw [hmatch, mul_assoc, ← Finset.mul_sum]
    rw [hk1, fluxEval5_apply, fluxEval5_apply, expBasis5_fun_eq, expBasis5_fun_eq]
    fin_cases k <;> dsimp [s]
    · simp
    · simp; ring
    · simp; ring
    · rw [one_mul, (secondCentralDiff_scale_trig_exp lam Δx).1]
    · rw [one_mul, show (fun t ↦ Real.exp (-lam * t)) = fun t ↦ Real.exp ((-lam) * t) from rfl,
        show (fun t ↦ Real.exp (-(lam * Δx) * t)) = fun t ↦ Real.exp ((-lam) * Δx * t) from
          by ext t; ring_nf, (secondCentralDiff_scale_trig_exp (-lam) Δx).1]
  have heq : (fluxMatrix5 m lam Δx)ᵀ *ᵥ fluxCoeffs5 m (lam * Δx) 1 = fluxEval5 lam Δx := funext hD
  have hdet : IsUnit (fluxMatrix5 m lam Δx)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_fluxMatrix5_ne_zero m hlam hΔx)
  calc fluxCoeffs5 m lam Δx
      = (fluxMatrix5 m lam Δx)ᵀ⁻¹ *ᵥ ((fluxMatrix5 m lam Δx)ᵀ *ᵥ fluxCoeffs5 m (lam * Δx) 1) := by
        rw [fluxCoeffs5_def, heq]
    _ = fluxCoeffs5 m (lam * Δx) 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end FluxCoefficients

end Papers.arxiv_2309_09926
