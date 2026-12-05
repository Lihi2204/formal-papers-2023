module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, Dae Won Yoon,
   "Timelike General Rotational Surfaces in Minkowski 4-Space with Density", arXiv:2305.18237
   (v1), https://arxiv.org/abs/2305.18237. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18237.SurfaceGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extrinsic Curvatures of Timelike General Rotational Surfaces in Minkowski 4-Space

This module formalizes the second fundamental forms, mean curvature vector, $j$-th mean
curvatures, Gaussian curvature, and Gauss-equation bridge of Section 2 of *Timelike General
Rotational Surfaces in Minkowski 4-Space with Density* (`arXiv:2305.18237v1`, Kazan, Altın, and
Yoon, 2023) on canonical pseudo-Euclidean carriers (`PseudoEuclidean.secondFundForm`, `shapeOp`,
`meanCurv`, `gaussCurv`, `surfaceGaussianCurvature`, `SatisfiesGaussEq`), under standard Lean
axioms.

## Main declarations

- `meanCurvVec`, `surfaceGaussCurv`: mean curvature vector $\overrightarrow{H} = H_1 N_1 + H_2 N_2$
  and Gaussian curvature $K = K_{N_1} + K_{N_2}$ of a surface in $\mathbb{E}_1^4$.
- `secondFundForm_rotNormal1`, `secondFundForm_rotNormal2`: second fundamental form matrices of
  `rotSurface` along `rotNormal1` and `rotNormal2`.
- `rotMeanCurvExpr`, `meanCurv_rotNormal_rotSurface`, `meanCurvVec_rotSurface`: repaired
  $j$-th mean curvatures (`(s10)`) and mean curvature vector (`(s9)`) of `rotSurface`.
- `rotGaussCurvExpr`, `surfaceGaussCurv_rotSurface`, `rotSecondFFCoeff`,
  `surfaceGaussCurv_eq_surfaceGaussianCurvature`: Gaussian curvature formula (`(s11)`) and
  intrinsic Gauss-equation identification.

## Source correspondence

- Equation `(s9)`: `meanCurvVec_rotSurface` (repaired for $\mathcal{S}_1$ by factor `k.sign`).
- Equation `(s10)`: `meanCurv_rotNormal_rotSurface` (repaired for $\mathcal{S}_1$ by factor
  `k.sign`).
- Equation `(s11)`: `surfaceGaussCurv_rotSurface`.

## Formalization notes

- In equations `(s9)` and `(s10)`, the source omits the factor `(-1)^i` (`k.sign`), producing
  the negated mean curvature vector and first mean curvature for $\mathcal{S}_1$ ($i = 1$) while
  matching the true mean curvature for $\mathcal{S}_2$ ($i = 2$). `meanCurvVec_rotSurface` and
  `meanCurv_rotNormal_rotSurface` state and prove the repaired formulas.
-/

@[expose] public section

open PseudoEuclidean Real Matrix

namespace Papers.arxiv_2305_18237

noncomputable section

/-! ### 1. Mean Curvature Vector and Surface Gaussian Curvature -/

/-- Mean curvature vector $\overrightarrow{H} = H_1 N_1 + H_2 N_2$ of a surface `X` in
$\mathbb{E}_1^4$ with respect to an orthonormal spacelike normal frame `(N₁, N₂)`. -/
def meanCurvVec (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  meanCurv minkowski31Sign X N₁ p • N₁ p + meanCurv minkowski31Sign X N₂ p • N₂ p

/-- Gaussian curvature $K = K_{N_1} + K_{N_2}$ of a surface `X` in $\mathbb{E}_1^4$ with
respect to an orthonormal spacelike normal frame `(N₁, N₂)`. -/
def surfaceGaussCurv (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  gaussCurv minkowski31Sign X N₁ p + gaussCurv minkowski31Sign X N₂ p

lemma meanCurvVec_def (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ) (p : Fin 2 → ℝ) :
    meanCurvVec X N₁ N₂ p =
      meanCurv minkowski31Sign X N₁ p • N₁ p + meanCurv minkowski31Sign X N₂ p • N₂ p := rfl

lemma surfaceGaussCurv_def (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ) (p : Fin 2 → ℝ) :
    surfaceGaussCurv X N₁ N₂ p =
      gaussCurv minkowski31Sign X N₁ p + gaussCurv minkowski31Sign X N₂ p := rfl

/-! ### 2. Second Fundamental Form Matrices of `rotSurface` -/

private lemma secondFundForm_rotNormal1_entries {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal1 k α β f g) ![u, v] 0 0 =
      (match k with
      | .first => (deriv (deriv f) u * deriv g u - deriv (deriv g) u * deriv f u) /
          Real.sqrt (speedFactor .first f g u)
      | .second => 0) ∧
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal1 k α β f g) ![u, v] 0 1 =
      (match k with
      | .first => 0
      | .second => α * β * (f u * deriv g u - g u * deriv f u) /
          Real.sqrt (radiusFactor .second α β f g u)) ∧
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal1 k α β f g) ![u, v] 1 0 =
      (match k with
      | .first => 0
      | .second => α * β * (f u * deriv g u - g u * deriv f u) /
          Real.sqrt (radiusFactor .second α β f g u)) ∧
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal1 k α β f g) ![u, v] 1 1 =
      (match k with
      | .first => -(α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) /
          Real.sqrt (speedFactor .first f g u)
      | .second => 0) := by
  have hf2 := hreg.contDiffAt_fst
  have hg2 := hreg.contDiffAt_snd
  have hf := hf2.differentiableAt (by norm_num)
  have hg := hg2.differentiableAt (by norm_num)
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases k <;> simp only [secondFundForm_apply, secondPartial_zero_zero_rotSurface hf2 hg2,
      rotNormal1_first, rotNormal1_second, ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · linear_combination (deriv (deriv f) u * deriv g u) * htrig /
          Real.sqrt (speedFactor .first f g u) -
        (deriv (deriv g) u * deriv f u) * hhyp / Real.sqrt (speedFactor .first f g u)
    · ring
  · cases k <;> simp only [secondFundForm_apply, secondPartial_zero_one_rotSurface α β hf hg,
      rotNormal1_first, rotNormal1_second, ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · ring
    · linear_combination -(α * β * deriv f u * g u) * htrig /
          Real.sqrt (radiusFactor .second α β f g u) +
        (α * β * f u * deriv g u) * hhyp / Real.sqrt (radiusFactor .second α β f g u)
  · cases k <;> simp only [secondFundForm_apply, secondPartial_one_zero_rotSurface α β hf hg,
      secondPartial_zero_one_rotSurface α β hf hg, rotNormal1_first, rotNormal1_second,
      ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · ring
    · linear_combination -(α * β * deriv f u * g u) * htrig /
          Real.sqrt (radiusFactor .second α β f g u) +
        (α * β * f u * deriv g u) * hhyp / Real.sqrt (radiusFactor .second α β f g u)
  · cases k <;> simp only [secondFundForm_apply, secondPartial_one_one_rotSurface,
      rotNormal1_first, rotNormal1_second, ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · linear_combination -(α ^ 2 * f u * deriv g u) * htrig /
          Real.sqrt (speedFactor .first f g u) -
        (β ^ 2 * g u * deriv f u) * hhyp / Real.sqrt (speedFactor .first f g u)
    · ring

/-- Second fundamental form matrix of `rotSurface` along normal field `n₁`. -/
theorem secondFundForm_rotNormal1 {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal1 k α β f g) ![u, v] =
      match k with
      | .first => Matrix.of
          ![![(deriv (deriv f) u * deriv g u - deriv (deriv g) u * deriv f u) /
                Real.sqrt (speedFactor .first f g u), 0],
            ![0, -(α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) /
                Real.sqrt (speedFactor .first f g u)]]
      | .second => Matrix.of
          ![![0, α * β * (f u * deriv g u - g u * deriv f u) /
                Real.sqrt (radiusFactor .second α β f g u)],
            ![α * β * (f u * deriv g u - g u * deriv f u) /
                Real.sqrt (radiusFactor .second α β f g u), 0]] := by
  rcases secondFundForm_rotNormal1_entries (v := v) hreg with ⟨h00, h01, h10, h11⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11] <;>
    cases k <;> rfl

private lemma secondFundForm_rotNormal2_entries {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal2 k α β f g) ![u, v] 0 0 =
      (match k with
      | .first => 0
      | .second => (deriv (deriv f) u * deriv g u - deriv (deriv g) u * deriv f u) /
          Real.sqrt (speedFactor .second f g u)) ∧
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal2 k α β f g) ![u, v] 0 1 =
      (match k with
      | .first => α * β * (g u * deriv f u - f u * deriv g u) /
          Real.sqrt (radiusFactor .first α β f g u)
      | .second => 0) ∧
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal2 k α β f g) ![u, v] 1 0 =
      (match k with
      | .first => α * β * (g u * deriv f u - f u * deriv g u) /
          Real.sqrt (radiusFactor .first α β f g u)
      | .second => 0) ∧
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal2 k α β f g) ![u, v] 1 1 =
      (match k with
      | .first => 0
      | .second => -(α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) /
          Real.sqrt (speedFactor .second f g u)) := by
  have hf2 := hreg.contDiffAt_fst
  have hg2 := hreg.contDiffAt_snd
  have hf := hf2.differentiableAt (by norm_num)
  have hg := hg2.differentiableAt (by norm_num)
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases k <;> simp only [secondFundForm_apply, secondPartial_zero_zero_rotSurface hf2 hg2,
      rotNormal2_first, rotNormal2_second, ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · ring
    · linear_combination (deriv (deriv f) u * deriv g u) * htrig /
          Real.sqrt (speedFactor .second f g u) -
        (deriv (deriv g) u * deriv f u) * hhyp / Real.sqrt (speedFactor .second f g u)
  · cases k <;> simp only [secondFundForm_apply, secondPartial_zero_one_rotSurface α β hf hg,
      rotNormal2_first, rotNormal2_second, ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · linear_combination (α * β * g u * deriv f u) * htrig /
          Real.sqrt (radiusFactor .first α β f g u) -
        (α * β * f u * deriv g u) * hhyp / Real.sqrt (radiusFactor .first α β f g u)
    · ring
  · cases k <;> simp only [secondFundForm_apply, secondPartial_one_zero_rotSurface α β hf hg,
      secondPartial_zero_one_rotSurface α β hf hg, rotNormal2_first, rotNormal2_second,
      ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · linear_combination (α * β * g u * deriv f u) * htrig /
          Real.sqrt (radiusFactor .first α β f g u) -
        (α * β * f u * deriv g u) * hhyp / Real.sqrt (radiusFactor .first α β f g u)
    · ring
  · cases k <;> simp only [secondFundForm_apply, secondPartial_one_one_rotSurface,
      rotNormal2_first, rotNormal2_second, ← minkowski31Inner_def,
      minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.smul_apply, smul_eq_mul, one_div]
    · ring
    · linear_combination -(α ^ 2 * f u * deriv g u) * htrig /
          Real.sqrt (speedFactor .second f g u) -
        (β ^ 2 * g u * deriv f u) * hhyp / Real.sqrt (speedFactor .second f g u)

/-- Second fundamental form matrix of `rotSurface` along normal field `n₂`. -/
theorem secondFundForm_rotNormal2 {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    secondFundForm minkowski31Sign (rotSurface k α β f g) (rotNormal2 k α β f g) ![u, v] =
      match k with
      | .first => Matrix.of
          ![![0, α * β * (g u * deriv f u - f u * deriv g u) /
                Real.sqrt (radiusFactor .first α β f g u)],
            ![α * β * (g u * deriv f u - f u * deriv g u) /
                Real.sqrt (radiusFactor .first α β f g u), 0]]
      | .second => Matrix.of
          ![![(deriv (deriv f) u * deriv g u - deriv (deriv g) u * deriv f u) /
                Real.sqrt (speedFactor .second f g u), 0],
            ![0, -(α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) /
                Real.sqrt (speedFactor .second f g u)]] := by
  rcases secondFundForm_rotNormal2_entries (v := v) hreg with ⟨h00, h01, h10, h11⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11] <;>
    cases k <;> rfl

/-! ### 3. Mean Curvature Vector (`(s9)`–`(s10)`) and Gaussian Curvature (`(s11)`) -/

private lemma inv_diag_two (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.of ![![a, (0 : ℝ)], ![0, b]])⁻¹ = Matrix.of ![![a⁻¹, 0], ![0, b⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

private lemma meanCurv_eq_trace_diag (X N : (Fin 2 → ℝ) → Fin 4 → ℝ) (p : Fin 2 → ℝ)
    (hNs : minkowski31Inner (N p) (N p) = 1)
    {E G h00 h01 h10 h11 : ℝ} (hE : E ≠ 0) (hG : G ≠ 0)
    (hg : firstFundForm minkowski31Sign X p = Matrix.of ![![E, 0], ![0, G]])
    (hh : secondFundForm minkowski31Sign X N p = Matrix.of ![![h00, h01], ![h10, h11]]) :
    meanCurv minkowski31Sign X N p = (h00 / E + h11 / G) / 2 := by
  rw [meanCurv_def, shapeOp_def, hg, hh, inv_diag_two E G hE hG]
  change minkowski31Inner (N p) (N p) *
      (Matrix.of ![![E⁻¹, 0], ![0, G⁻¹]] * Matrix.of ![![h00, h01], ![h10, h11]]).trace /
      (2 : ℝ) = _
  rw [hNs, one_mul, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, div_eq_mul_inv]; ring

/-- Closed-form expression for the $j$-th mean curvature $H_j^{\mathcal{S}_i}$ (`(s10)`,
repaired for $\mathcal{S}_1$ by including the sign factor `k.sign = (-1)^i`). -/
def rotMeanCurvExpr (k j : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  if k = j then
    k.sign *
      ((deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u) *
          (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) -
        k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2)) /
        (2 * (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) *
          (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)))
  else 0

lemma rotMeanCurvExpr_def (k j : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotMeanCurvExpr k j α β f g u =
      if k = j then
        k.sign *
          ((deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u) *
              (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) -
            k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
              (-k.sign * deriv f u ^ 2 + deriv g u ^ 2)) /
            (2 * (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) *
              (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)))
      else 0 := rfl

lemma rotMeanCurvExpr_eq_of_eq {k : RotType} (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotMeanCurvExpr k k α β f g u =
      k.sign *
        ((deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u) *
            (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) -
          k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
            (-k.sign * deriv f u ^ 2 + deriv g u ^ 2)) /
          (2 * (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) *
            (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2))) := by
  simp [rotMeanCurvExpr]

lemma rotMeanCurvExpr_eq_zero_of_ne {k j : RotType} (hkj : k ≠ j) (α β : ℝ) (f g : ℝ → ℝ)
    (u : ℝ) : rotMeanCurvExpr k j α β f g u = 0 := by
  simp [rotMeanCurvExpr, hkj]

lemma rotMeanCurvExpr_eq_paper_style (k j : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotMeanCurvExpr k j α β f g u =
      -((1 + (-1 : ℝ) ^ (k.toNat + j.toNat)) *
          ((α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
              (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) -
            k.sign * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
              (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u))) /
        (4 * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ)) := by
  cases k <;> cases j
  · simp only [rotMeanCurvExpr, RotType.sign_first, RotType.toNat_first, ↓reduceIte]
    have h4 : (4 : ℝ) * (α ^ 2 * f u ^ 2 + -1 * (β ^ 2 * g u ^ 2)) *
        (- -1 * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
        2 * (2 * (- -1 * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) *
          (α ^ 2 * f u ^ 2 + -1 * (β ^ 2 * g u ^ 2))) := by ring
    rw [h4, show (1 + (-1 : ℝ) ^ (1 + 1)) = 2 by norm_num,
      neg_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · simp [rotMeanCurvExpr]; norm_num
  · simp [rotMeanCurvExpr]; norm_num
  · simp only [rotMeanCurvExpr, RotType.sign_second, RotType.toNat_second, ↓reduceIte]
    have h4 : (4 : ℝ) * (α ^ 2 * f u ^ 2 + 1 * (β ^ 2 * g u ^ 2)) *
        (-1 * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
        2 * (2 * (-1 * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) *
          (α ^ 2 * f u ^ 2 + 1 * (β ^ 2 * g u ^ 2))) := by ring
    rw [h4, show (1 + (-1 : ℝ) ^ (2 + 2)) = 2 by norm_num,
      neg_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add_of_nonneg hx (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]
  norm_num

/-- **Repaired equation `(s10)`**: $j$-th mean curvature $H_j^{\mathcal{S}_i}$ of `rotSurface`.
For $i = j = 1$ ($\mathcal{S}_1$), the true curvature includes the sign factor $(-1)^i = -1$
omitted in `(s10)`; for $i = j = 2$ ($\mathcal{S}_2$) and for $i \neq j$, it agrees identically
with `(s10)`. -/
theorem meanCurv_rotNormal_rotSurface {k j : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    meanCurv minkowski31Sign (rotSurface k α β f g) (rotNormal k j α β f g) ![u, v] =
      rotMeanCurvExpr k j α β f g u := by
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hs_ne : Real.sqrt (speedFactor k f g u) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
  have hrpow : speedFactor k f g u ^ (3 / 2 : ℝ) =
      speedFactor k f g u * Real.sqrt (speedFactor k f g u) :=
    rpow_three_halves_eq_mul_sqrt hsp.le
  have hE := hreg.firstCoeffE_ne_zero
  have hG := hreg.firstCoeffG_ne_zero
  have hg := firstFundForm_rotSurface (v := v) hreg
  have hn1s : minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) =
      1 := by
    have := hfr.signedInner_self 2
    rw [← minkowski31Inner_def] at this
    cases k <;> simpa using this
  have hn2s : minkowski31Inner (rotNormal2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) =
      1 := by
    have := hfr.signedInner_self 3
    rw [← minkowski31Inner_def] at this
    cases k <;> simpa using this
  cases k <;> cases j
  · rw [rotNormal_first,
      meanCurv_eq_trace_diag _ _ _ hn1s hE hG hg (secondFundForm_rotNormal1 (v := v) hreg),
      rotMeanCurvExpr_eq_of_eq]
    simp only [firstCoeffE_first, firstCoeffG_first, speedFactor_first, RotType.sign_first] at *
    have hneg1 : - -1 * deriv f u ^ 2 + deriv g u ^ 2 = deriv f u ^ 2 + deriv g u ^ 2 := by ring
    rw [hneg1, hrpow]
    have hE_pos : deriv f u ^ 2 + deriv g u ^ 2 ≠ 0 := hsp.ne'
    have hG_ne : α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2 ≠ 0 := by
      simpa [firstCoeffG_first] using hG
    rw [show α ^ 2 * f u ^ 2 + -1 * (β ^ 2 * g u ^ 2) = α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2 by ring]
    field_simp [hs_ne, hE_pos, hG_ne]
    ring
  · rw [rotNormal_second,
      meanCurv_eq_trace_diag _ _ _ hn2s hE hG hg (secondFundForm_rotNormal2 (v := v) hreg),
      rotMeanCurvExpr_eq_zero_of_ne (by decide)]
    ring
  · rw [rotNormal_first,
      meanCurv_eq_trace_diag _ _ _ hn1s hE hG hg (secondFundForm_rotNormal1 (v := v) hreg),
      rotMeanCurvExpr_eq_zero_of_ne (by decide)]
    ring
  · rw [rotNormal_second,
      meanCurv_eq_trace_diag _ _ _ hn2s hE hG hg (secondFundForm_rotNormal2 (v := v) hreg),
      rotMeanCurvExpr_eq_of_eq]
    simp only [firstCoeffE_second, firstCoeffG_second, speedFactor_second, RotType.sign_second] at *
    have hneg2 : -1 * deriv f u ^ 2 + deriv g u ^ 2 = -deriv f u ^ 2 + deriv g u ^ 2 := by ring
    rw [hneg2, hrpow]
    have hsp_ne : -deriv f u ^ 2 + deriv g u ^ 2 ≠ 0 := hsp.ne'
    have hG_ne : α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 ≠ 0 := by simpa [firstCoeffG_second] using hG
    rw [show deriv f u ^ 2 - deriv g u ^ 2 = -(-deriv f u ^ 2 + deriv g u ^ 2) by ring,
      show α ^ 2 * f u ^ 2 + 1 * (β ^ 2 * g u ^ 2) = α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 by ring]
    field_simp [hs_ne, hsp_ne, hG_ne]
    ring

/-- **Repaired equation `(s9)`**: mean curvature vector $\overrightarrow{H^{\mathcal{S}_i}}$
of `rotSurface` equals `rotMeanCurvExpr k k α β f g u • rotNormal k k α β f g ![u, v]`. -/
theorem meanCurvVec_rotSurface {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    meanCurvVec (rotSurface k α β f g) (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] =
      rotMeanCurvExpr k k α β f g u • rotNormal k k α β f g ![u, v] := by
  rw [meanCurvVec_def]
  have h1 := meanCurv_rotNormal_rotSurface (j := .first) (v := v) hreg
  have h2 := meanCurv_rotNormal_rotSurface (j := .second) (v := v) hreg
  cases k
  · simp only [rotNormal_first, rotNormal_second] at h1 h2
    rw [rotMeanCurvExpr_eq_zero_of_ne (by decide)] at h2
    rw [h1, h2, zero_smul, add_zero, rotNormal_first]
  · simp only [rotNormal_first, rotNormal_second] at h1 h2
    rw [rotMeanCurvExpr_eq_zero_of_ne (by decide)] at h1
    rw [h1, h2, zero_smul, zero_add, rotNormal_second]

private lemma gaussCurv_eq_det_diag (X N : (Fin 2 → ℝ) → Fin 4 → ℝ) (p : Fin 2 → ℝ)
    (hNs : minkowski31Inner (N p) (N p) = 1)
    {E G h00 h01 h10 h11 : ℝ}
    (hg : firstFundForm minkowski31Sign X p = Matrix.of ![![E, 0], ![0, G]])
    (hh : secondFundForm minkowski31Sign X N p = Matrix.of ![![h00, h01], ![h10, h11]]) :
    gaussCurv minkowski31Sign X N p = (h00 * h11 - h01 * h10) / (E * G) := by
  rw [gaussCurv_def, hg, hh, Matrix.det_fin_two, Matrix.det_fin_two]
  change minkowski31Inner (N p) (N p) * (h00 * h11 - h01 * h10) / (E * G - 0 * 0) = _
  rw [hNs]; ring

/-- Closed-form expression for the Gaussian curvature $K^{\mathcal{S}_i}$ (`(s11)`). -/
def rotGaussCurvExpr (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
      (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
        (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
        (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u)) /
    ((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2)

lemma rotGaussCurvExpr_def (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotGaussCurvExpr k α β f g u =
      (α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
            (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
          (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
            (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
            (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u)) /
        ((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2) := rfl

/-- **Equation `(s11)`**: Gaussian curvature $K^{\mathcal{S}_i}$ of `rotSurface`. -/
theorem surfaceGaussCurv_rotSurface {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    surfaceGaussCurv (rotSurface k α β f g) (rotNormal1 k α β f g)
        (rotNormal2 k α β f g) ![u, v] =
      rotGaussCurvExpr k α β f g u := by
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hrd : 0 < radiusFactor k α β f g u := hreg.radiusFactor_pos
  have hs_ne : Real.sqrt (speedFactor k f g u) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
  have hr_ne : Real.sqrt (radiusFactor k α β f g u) ≠ 0 := (Real.sqrt_pos.mpr hrd).ne'
  have hsq_s : Real.sqrt (speedFactor k f g u) ^ 2 = speedFactor k f g u := Real.sq_sqrt hsp.le
  have hsq_r : Real.sqrt (radiusFactor k α β f g u) ^ 2 = radiusFactor k α β f g u :=
    Real.sq_sqrt hrd.le
  have hg := firstFundForm_rotSurface (v := v) hreg
  have hn1s : minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) =
      1 := by
    have := hfr.signedInner_self 2
    rw [← minkowski31Inner_def] at this
    cases k <;> simpa using this
  have hn2s : minkowski31Inner (rotNormal2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) =
      1 := by
    have := hfr.signedInner_self 3
    rw [← minkowski31Inner_def] at this
    cases k <;> simpa using this
  have hsff1 := secondFundForm_rotNormal1 (v := v) hreg
  have hsff2 := secondFundForm_rotNormal2 (v := v) hreg
  cases k
  · rw [surfaceGaussCurv_def, gaussCurv_eq_det_diag _ _ _ hn1s hg hsff1,
      gaussCurv_eq_det_diag _ _ _ hn2s hg hsff2, rotGaussCurvExpr_def]
    simp only [firstCoeffE_first, firstCoeffG_first, speedFactor_first, radiusFactor_first,
      RotType.sign_first] at hsq_s hsq_r hs_ne hr_ne hsp hrd ⊢
    have hE_ne : deriv f u ^ 2 + deriv g u ^ 2 ≠ 0 := hsp.ne'
    have hG_ne : α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2 ≠ 0 := by linarith
    have hrd_eq : -(α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2 =
        -(α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2) := by ring
    have hG_rhs : (α ^ 2 * f u ^ 2 + -1 * (β ^ 2 * g u ^ 2)) ^ 2 =
        (α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2) ^ 2 := by ring
    rw [hrd_eq] at hrd ⊢
    rw [hG_rhs]
    simp only [div_mul_div_comm, Real.mul_self_sqrt hsp.le, Real.mul_self_sqrt hrd.le]
    field_simp [hE_ne, hG_ne]
    ring
  · rw [surfaceGaussCurv_def, gaussCurv_eq_det_diag _ _ _ hn1s hg hsff1,
      gaussCurv_eq_det_diag _ _ _ hn2s hg hsff2, rotGaussCurvExpr_def]
    simp only [firstCoeffE_second, firstCoeffG_second, speedFactor_second, radiusFactor_second,
      RotType.sign_second] at hsp hrd ⊢
    have hE_ne : deriv f u ^ 2 - deriv g u ^ 2 ≠ 0 := by linarith
    have hsp_ne : -deriv f u ^ 2 + deriv g u ^ 2 ≠ 0 := hsp.ne'
    have hG_ne : α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 ≠ 0 := hrd.ne'
    simp only [div_mul_div_comm, Real.mul_self_sqrt hsp.le, Real.mul_self_sqrt hrd.le]
    field_simp [hE_ne, hsp_ne, hG_ne]
    ring

/-- Adapted orthonormal-frame second fundamental form coefficients of `rotSurface` in the
frame `rotFrame k α β f g ![u, v]`. -/
def rotSecondFFCoeff (k : RotType) (α β : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, r =>
    secondFundForm minkowski31Sign (rotSurface k α β f g)
      (fun p ↦ rotFrame k α β f g p (Fin.natAdd 2 r)) ![u, v] 0 0 /
        speedFactor k f g u
  | 0, 1, r =>
    secondFundForm minkowski31Sign (rotSurface k α β f g)
      (fun p ↦ rotFrame k α β f g p (Fin.natAdd 2 r)) ![u, v] 0 1 /
        (Real.sqrt (speedFactor k f g u) * Real.sqrt (radiusFactor k α β f g u))
  | 1, 0, r =>
    secondFundForm minkowski31Sign (rotSurface k α β f g)
      (fun p ↦ rotFrame k α β f g p (Fin.natAdd 2 r)) ![u, v] 1 0 /
        (Real.sqrt (speedFactor k f g u) * Real.sqrt (radiusFactor k α β f g u))
  | 1, 1, r =>
    secondFundForm minkowski31Sign (rotSurface k α β f g)
      (fun p ↦ rotFrame k α β f g p (Fin.natAdd 2 r)) ![u, v] 1 1 /
        radiusFactor k α β f g u

lemma isSymmetricSecondFF_rotSecondFFCoeff {k : RotType} {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hreg : IsRotRegularAt k α β f g u) :
    IsSymmetricSecondFF (rotSecondFFCoeff k α β f g u v) := by
  intro i j r
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp only [rotSecondFFCoeff]
    congr 1
    simp only [secondFundForm_apply,
      secondPartial_one_zero_rotSurface α β (hreg.contDiffAt_fst.differentiableAt (by norm_num))
        (hreg.contDiffAt_snd.differentiableAt (by norm_num))]

/-- Bridge to `PseudoEuclidean.surfaceGaussianCurvature`: for any intrinsic curvature tensor
satisfying the Gauss equation with the adapted frame `rotFrame` and coefficients
`rotSecondFFCoeff`, `surfaceGaussCurv` coincides with `surfaceGaussianCurvature`. -/
theorem surfaceGaussCurv_eq_surfaceGaussianCurvature {k : RotType} {α β : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ} (hreg : IsRotRegularAt k α β f g u)
    {curv : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {h : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hgauss : SatisfiesGaussEq (signedInner minkowski31Sign) (signedInner minkowski31Sign)
      curv h)
    (hh : ∀ i j : Fin 2,
      h (rotFrame k α β f g ![u, v] (Fin.castAdd 2 i))
          (rotFrame k α β f g ![u, v] (Fin.castAdd 2 j)) =
        secondFFVec (rotFrameSign k) (rotFrame k α β f g ![u, v])
          (rotSecondFFCoeff k α β f g u v) i j) :
    surfaceGaussCurv (rotSurface k α β f g) (rotNormal1 k α β f g)
        (rotNormal2 k α β f g) ![u, v] =
      surfaceGaussianCurvature (signedInner minkowski31Sign) curv
        (rotFrameSign k 0) (rotFrameSign k 1)
        (rotFrame k α β f g ![u, v] 0) (rotFrame k α β f g ![u, v] 1) := by
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have hsym := isSymmetricSecondFF_rotSecondFFCoeff (v := v) hreg
  have hsg := surfaceGaussianCurvature_secondFFVec_fin2 hfr hgauss hsym hh
  change _ = surfaceGaussianCurvature (signedInner minkowski31Sign) curv
    (rotFrameSign k (Fin.castAdd 2 0)) (rotFrameSign k (Fin.castAdd 2 1))
    (rotFrame k α β f g ![u, v] (Fin.castAdd 2 0))
    (rotFrame k α β f g ![u, v] (Fin.castAdd 2 1))
  rw [hsg]
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hrd : 0 < radiusFactor k α β f g u := hreg.radiusFactor_pos
  have hsq_s : Real.sqrt (speedFactor k f g u) ^ 2 = speedFactor k f g u := Real.sq_sqrt hsp.le
  have hsq_r : Real.sqrt (radiusFactor k α β f g u) ^ 2 = radiusFactor k α β f g u :=
    Real.sq_sqrt hrd.le
  have hfr_n1 : (fun p ↦ rotFrame k α β f g p (Fin.natAdd 2 (0 : Fin 2))) =
      rotNormal1 k α β f g := by
    ext p; simp
  have hfr_n2 : (fun p ↦ rotFrame k α β f g p (Fin.natAdd 2 (1 : Fin 2))) =
      rotNormal2 k α β f g := by
    ext p; simp
  have hfr1s : minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) =
      1 := by
    have := hfr.signedInner_self 2
    rw [← minkowski31Inner_def] at this
    cases k <;> simpa using this
  have hfr2s : minkowski31Inner (rotNormal2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) =
      1 := by
    have := hfr.signedInner_self 3
    rw [← minkowski31Inner_def] at this
    cases k <;> simpa using this
  have hmat : ∀ N : (Fin 2 → ℝ) → Fin 4 → ℝ,
      secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] =
        Matrix.of ![![secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] 0 0,
            secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] 0 1],
          ![secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] 1 0,
            secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] 1 1]] := fun N ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hg := firstFundForm_rotSurface (v := v) hreg
  rw [surfaceGaussCurv_def,
    gaussCurv_eq_det_diag _ _ _ hfr1s hg (hmat _),
    gaussCurv_eq_det_diag _ _ _ hfr2s hg (hmat _)]
  rw [Fin.sum_univ_two]
  simp only [rotSecondFFCoeff, hfr_n1, hfr_n2]
  have hsym01 : ∀ N : (Fin 2 → ℝ) → Fin 4 → ℝ,
      secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] 1 0 =
        secondFundForm minkowski31Sign (rotSurface k α β f g) N ![u, v] 0 1 := fun N ↦ by
    simp only [secondFundForm_apply,
      secondPartial_one_zero_rotSurface α β (hreg.contDiffAt_fst.differentiableAt (by norm_num))
        (hreg.contDiffAt_snd.differentiableAt (by norm_num))]
  rw [hsym01 (rotNormal1 k α β f g), hsym01 (rotNormal2 k α β f g)]
  have hprod_sr : (Real.sqrt (speedFactor k f g u) * Real.sqrt (radiusFactor k α β f g u)) ^ 2 =
      speedFactor k f g u * radiusFactor k α β f g u := by
    rw [mul_pow, hsq_s, hsq_r]
  have hEG_prod : firstCoeffE k f g u * firstCoeffG k α β f g u =
      -(speedFactor k f g u * radiusFactor k α β f g u) := by
    rw [firstCoeffE_eq_neg_sign_mul_speedFactor, firstCoeffG_eq_sign_mul_radiusFactor]
    have : (-k.sign * speedFactor k f g u) * (k.sign * radiusFactor k α β f g u) =
        -(k.sign * k.sign) * (speedFactor k f g u * radiusFactor k α β f g u) := by ring
    rw [this, k.sign_mul_self]; ring
  have hsign01 : rotFrameSign k (Fin.castAdd 2 0) * rotFrameSign k (Fin.castAdd 2 1) = -1 := by
    cases k <;> norm_num
  have hsign2 : rotFrameSign k (Fin.natAdd 2 (0 : Fin 2)) = 1 := by cases k <;> norm_num
  have hsign3 : rotFrameSign k (Fin.natAdd 2 (1 : Fin 2)) = 1 := by cases k <;> norm_num
  rw [hsign01, hsign2, hsign3, hEG_prod]
  have hs0 : speedFactor k f g u ≠ 0 := hsp.ne'
  have hr0 : radiusFactor k α β f g u ≠ 0 := hrd.ne'
  rw [div_pow, hprod_sr]
  field_simp [hs0, hr0]
  rw [hsq_s, hsq_r]
  ring

end

end Papers.arxiv_2305_18237
