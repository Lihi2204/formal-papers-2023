module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.LowerBound098Part1
public import Papers.arxiv_2301_08298.LowerBound098Part2
public import Papers.arxiv_2301_08298.LowerBound098Part3
public import Papers.arxiv_2301_08298.LowerBound098Part4
public import Papers.arxiv_2301_08298.LowerBound098Part5

/-!
# Tightened Unconditional Lower Bound $0.98 \le C^s(S)$ and Example 16 Enclosure

This module combines `LowerBound098Part1`–`LowerBound098Part5` to establish the tightened
unconditional lower bound on the centred Hausdorff measure of the Sierpinski gasket and the
corresponding Example 16 restricted measure lower bounds:

1. `centeredHausdorffMeasure_sierpinskiGasket_ge_098`:
   $0.98 \le C^s(S)$.
2. `centeredHausdorffMeasure_sierpinskiGasket_ge_ofReal_098`:
   `ENNReal.ofReal (98 / 100) ≤ centeredHausdorffMeasure sierpinskiDim sierpinskiGasket`.
3. `centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge_098`:
   $0.535260 \le C^s\lfloor_S(B(x_b, D_{14}))$.
4. `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge_098`:
   $0.535260 \le C^s\lfloor_S(B(x_b, 0.3108))$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section TightenedUnconditionalLowerBounds

private lemma csCert098_sound : CsBoundBary 98 100 20000 2 1 0 2165 4331 :=
  csBary_rad 3248
    (csBary_spc
      (csBary_rad 2706 csBound098_3_2_0_left csBound098_3_2_0_right)
      csBound098_3_3_0
      (csBary_rad 2706 csBound098_3_2_1_left csBound098_3_2_1_right))
    csBound098_2_1_0_hi

/-- Tightened unconditional certified lower bound on the centered Hausdorff measure of the
Sierpinski gasket: $0.98 \le C^s(S)$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_ge_098 :
    (98 / 100 : ℝ) ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal := by
  obtain ⟨x_star, d_star, hx_star, hd_star, _, hCs_eq⟩ :=
    exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket
  rw [hCs_eq]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hd_lo : ((2165 : ℕ) : ℝ) / 20000 ≤ d_star := by
    have := hd_star.1; norm_num at this ⊢; linarith
  have hd_hi : d_star ≤ ((4331 : ℕ) : ℝ) / 20000 := by
    have := hd_star.2; norm_num at this ⊢; linarith
  have hwc : wordCoord [0, 1] = (1, 0) := rfl
  have hlen : ([0, 1] : Word (Fin 3)).length = 2 := rfl
  have h98 := csBoundBary_elim csCert098_sound [0, 1] x_star d_star hlen hwc hx_star hd_lo hd_hi
  linarith

/-- `ENNReal` form of `centeredHausdorffMeasure_sierpinskiGasket_ge_098`:
$0.98 \le C^s(S)$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_ge_ofReal_098 :
    ENNReal.ofReal (98 / 100) ≤ centeredHausdorffMeasure sierpinskiDim sierpinskiGasket := by
  have hne_top : centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≠ ⊤ :=
    centeredHausdorffMeasure_sierpinskiGasket_pos_and_lt_top.2.ne
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal centeredHausdorffMeasure_sierpinskiGasket_ge_098

/-- Tightened unconditional Example 16 lower bound at exact $D_{14}$:
$0.535260 \le C^s\lfloor_S(B(x_b, D_{14}))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge_098 :
    (535260 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim
        (sierpinskiGasket ∩
          Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hCs := centeredHausdorffMeasure_sierpinskiGasket_ge_098
  have hμ := sierpinskiMeasure_closedBall_barycenter_D14_bounds.1
  calc (535260 / 1000000 : ℝ)
      ≤ (98 / 100 : ℝ) * (546184 / 1000000 : ℝ) := by norm_num
    _ ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
            barySphericalRadius14)).toReal :=
        mul_le_mul hCs hμ (by positivity) ENNReal.toReal_nonneg

/-- Tightened unconditional Example 16 lower bound at the rounded radius $0.3108$:
$0.535260 \le C^s\lfloor_S(B(x_b, 0.3108))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge_098 :
    (535260 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim
        (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hCs := centeredHausdorffMeasure_sierpinskiGasket_ge_098
  have hμ := sierpinskiMeasure_closedBall_barycenter_03108_bounds.1
  calc (535260 / 1000000 : ℝ)
      ≤ (98 / 100 : ℝ) * (546184 / 1000000 : ℝ) := by norm_num
    _ ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal :=
        mul_le_mul hCs hμ (by positivity) ENNReal.toReal_nonneg

end TightenedUnconditionalLowerBounds

end Papers.arxiv_2301_08298
