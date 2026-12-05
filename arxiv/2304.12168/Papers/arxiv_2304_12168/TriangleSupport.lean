module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_12168.MinNormBounds
public import Papers.arxiv_2304_12168.TriangleDuality

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ellipsoid Support Optimization, Witness Lower Bounds, and Infeasibility Duality

This module formalizes Corollary 1, Theorem 5, and Theorem 6 of Section 4.1 (`\label{sec2.1}`,
*"Technical Foundation of TA"*) of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel
Class of Linear System Solvers and Comparison with State-of-The-Art Algorithms"*
(`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Ellipsoid linear support optimization (`taSupportDir`, `taExtremePreimage`,
   `taExtremePoint`)**: normal-equation and infeasibility consequences when `c = Aᵀ (b - b') = 0`,
   closed-form maximization of `⟪c, x⟫_ℝ` and `⟪b - b', v⟫_ℝ` when `c ≠ 0`, and exact threshold
   characterizations of pivots, strict pivots, and witnesses.
2. **Minimum-norm witness lower bounds (Corollary 1)**: `2 × 2` consistent positive definite and
   inconsistent positive semidefinite counterexamples to the literal strict inequality
   `⟪b - b', b⟫_ℝ / ‖Aᵀ (b - b')‖ < ‖A.pinv.toEuclideanLin b‖`, sharp solvable lower bounds
   (`⟪b - b', b⟫_ℝ / ‖c‖ ≤ ‖x_*‖` and `(‖b‖ ^ 2 - ‖b'‖ ^ 2) / (2 ‖c‖) < ‖x_*‖`), general
   residual-adjusted bounds, and unconditional open-ellipsoid exclusion
   `b ∉ openEllipsoid A (⟪b - b', b⟫_ℝ / ‖c‖)`.
3. **Infeasibility duality (Theorem 6)**: `A x = b` is unsolvable if and only if for every `0 < ρ`
   there exists an ellipsoid witness `b' ∈ ellipsoid A ρ` with
   `ρ * ‖taSupportDir A b b'‖ < ⟪b - b', b⟫_ℝ`.

## Main declarations

- `Papers.arxiv_2304_12168.taSupportDir`, `Papers.arxiv_2304_12168.taExtremePreimage`,
  `Papers.arxiv_2304_12168.taExtremePoint`,
  `Papers.arxiv_2304_12168.isLeastSquaresSol_and_witness_of_taSupportDir_eq_zero`,
  `Papers.arxiv_2304_12168.inner_sub_le_of_mem_ellipsoid`,
  `Papers.arxiv_2304_12168.isStrictEllipsoidPivot_taExtremePoint_iff`,
  `Papers.arxiv_2304_12168.isStrictPivotWitness_iff_taSupportDir`,
  `Papers.arxiv_2304_12168.isEllipsoidWitness_iff_taSupportDir`.
- `Papers.arxiv_2304_12168.exists_witness_div_norm_eq_norm_pinv_posDef`,
  `Papers.arxiv_2304_12168.exists_witness_norm_pinv_lt_div_norm_inconsistent`,
  `Papers.arxiv_2304_12168.IsStrictPivotWitness.lt_div_norm_le_norm_pinv_of_exists_eq`,
  `Papers.arxiv_2304_12168.IsEllipsoidWitness.sub_norm_sq_div_two_mul_lt_norm_pinv_of_exists_eq`,
  `Papers.arxiv_2304_12168.sub_norm_residual_sq_div_norm_taSupportDir_le_norm_pinv`,
  `Papers.arxiv_2304_12168.not_mem_openEllipsoid_div_norm_taSupportDir`.
- `Papers.arxiv_2304_12168.not_exists_toEuclideanLin_eq_iff_forall_pos_exists_witness`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec2.1}`:
  - Corollary 1 (`\label{cor1}`, eq. 23, lines 595–599):
    `exists_witness_div_norm_eq_norm_pinv_posDef`,
    `exists_witness_norm_pinv_lt_div_norm_inconsistent`,
    `IsStrictPivotWitness.lt_div_norm_le_norm_pinv_of_exists_eq`,
    `IsEllipsoidWitness.lt_div_norm_le_norm_pinv_of_exists_eq`,
    `IsEllipsoidWitness.sub_norm_sq_div_two_mul_lt_norm_pinv_of_exists_eq`,
    `sub_norm_residual_sq_div_norm_taSupportDir_le_norm_pinv`,
    `not_mem_openEllipsoid_div_norm_taSupportDir`.
  - Theorem 5 (`\label{prop0TA}`, eqs. 24–26, Figure 3 `\label{AAD}`, lines 601–685):
    `taSupportDir`, `taExtremePreimage`, `taExtremePoint`,
    `isLeastSquaresSol_and_witness_of_taSupportDir_eq_zero`, `inner_taSupportDir_le_of_norm_le`,
    `inner_sub_le_of_mem_ellipsoid`, `isStrictEllipsoidPivot_taExtremePoint_iff`,
    `isStrictPivotWitness_iff_taSupportDir`.
  - Theorem 6 (`\label{newTA}`, eq. 27, lines 690–694):
    `not_exists_toEuclideanLin_eq_iff_forall_pos_exists_witness`.

## Formalization notes

- **Statement discrepancy in `\label{cor1}` (Section 4.1, lines 595–599)**: Given `0 < ρ` and an
  ellipsoid witness `b' ∈ ellipsoid A ρ` for `b`, the claimed strict lower bound
  `⟪b - b', b⟫_ℝ / ‖Aᵀ (b - b')‖ < ‖A.pinv.toEuclideanLin b‖` need not hold strictly on solvable
  positive definite systems (`A = 1`, `b = (2, 0)`, `ρ = 1/2`, `b' = 0` achieves equality `2 = 2`
  in `exists_witness_div_norm_eq_norm_pinv_posDef`), and even the non-strict inequality `≤` need
  not hold on inconsistent systems with `Aᵀ (b - b') ≠ 0` (`A = diag(1, 0)`, `b = (1, 10)`,
  `ρ = 1/2`, `b' = 0` gives `101 > 1` in `exists_witness_norm_pinv_lt_div_norm_inconsistent`). When
  `A x = b` is solvable, every strict-pivot witness (and hence every ellipsoid witness) satisfies
  `c = Aᵀ (b - b') ≠ 0` and `ρ < ⟪b - b', b⟫_ℝ / ‖c‖ ≤ ‖A.pinv.toEuclideanLin b‖`
  (`IsStrictPivotWitness.lt_div_norm_le_norm_pinv_of_exists_eq`), while the ordinary-pivot threshold
  satisfies `(‖b‖ ^ 2 - ‖b'‖ ^ 2) / (2 * ‖c‖) < ‖A.pinv.toEuclideanLin b‖`
  (`IsEllipsoidWitness.sub_norm_sq_div_two_mul_lt_norm_pinv_of_exists_eq`). For general systems
  with `c ≠ 0` and `b' ∈ ellipsoid A ρ`,
  `(⟪b - b', b⟫_ℝ - ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2) / ‖c‖ ≤
  ‖A.pinv.toEuclideanLin b‖` (`sub_norm_residual_sq_div_norm_taSupportDir_le_norm_pinv`), and
  `b ∉ openEllipsoid A (⟪b - b', b⟫_ℝ / ‖c‖)` holds unconditionally
  (`not_mem_openEllipsoid_div_norm_taSupportDir`).
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Support optimization over `ellipsoid A ρ` and pivot threshold tests -/

section SupportDirDef
variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- The Triangle Algorithm support direction `c = Aᵀ (b - b')` in `EuclideanSpace ℝ n`. -/
noncomputable def taSupportDir (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  Aᵀ.toEuclideanLin (b - b')
/-- Definitional expansion of `taSupportDir`. -/
theorem taSupportDir_def (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m) :
    taSupportDir A b b' = Aᵀ.toEuclideanLin (b - b') := rfl
@[simp, grind =]
theorem ofLp_taSupportDir (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m) :
    (taSupportDir A b b').ofLp = Aᵀ *ᵥ (b.ofLp - b'.ofLp) := rfl
@[simp, grind =]
theorem taSupportDir_self (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    taSupportDir A b b = 0 := by simp [taSupportDir_def]
@[simp, grind =]
theorem taSupportDir_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    taSupportDir A b 0 = Aᵀ.toEuclideanLin b := by simp [taSupportDir_def]
@[simp, grind =]
theorem taSupportDir_zero_matrix (b b' : EuclideanSpace ℝ m) :
    taSupportDir (0 : Matrix m n ℝ) b b' = 0 := by simp [taSupportDir_def]

end SupportDirDef

section ExtremePreimageDef
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The primal ball maximizer `x_ρ = (ρ / ‖c‖) • c` in `EuclideanSpace ℝ n` for
`c = Aᵀ (b - b')`. -/
noncomputable def taExtremePreimage (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  (ρ / ‖taSupportDir A b b'‖) • taSupportDir A b b'
/-- Definitional expansion of `taExtremePreimage`. -/
theorem taExtremePreimage_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    taExtremePreimage A ρ b b' = (ρ / ‖taSupportDir A b b'‖) • taSupportDir A b b' := rfl
@[simp, grind =]
theorem taExtremePreimage_zero_radius (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m) :
    taExtremePreimage A 0 b b' = 0 := by simp [taExtremePreimage_def]
@[simp, grind =]
theorem taExtremePreimage_self (A : Matrix m n ℝ) (ρ : ℝ) (b : EuclideanSpace ℝ m) :
    taExtremePreimage A ρ b b = 0 := by simp [taExtremePreimage_def]
/-- When `0 ≤ ρ` and `taSupportDir A b b' ≠ 0`, `‖taExtremePreimage A ρ b b'‖ = ρ`. -/
theorem norm_taExtremePreimage_eq {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (hρ : 0 ≤ ρ) (hc : taSupportDir A b b' ≠ 0) :
    ‖taExtremePreimage A ρ b b'‖ = ρ := by
  have hpos : 0 < ‖taSupportDir A b b'‖ := norm_pos_iff.mpr hc
  rw [taExtremePreimage_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hpos.le),
    div_mul_cancel₀ _ hpos.ne']
/-- When `0 ≤ ρ` and `taSupportDir A b b' ≠ 0`, `taExtremePreimage A ρ b b'` lies in
`Metric.closedBall 0 ρ`. -/
theorem taExtremePreimage_mem_closedBall {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (hρ : 0 ≤ ρ) (hc : taSupportDir A b b' ≠ 0) :
    taExtremePreimage A ρ b b' ∈ Metric.closedBall 0 ρ := by
  simp [Metric.mem_closedBall, dist_zero_right, norm_taExtremePreimage_eq hρ hc]
/-- When `taSupportDir A b b' ≠ 0`, `⟪c, taExtremePreimage A ρ b b'⟫_ℝ = ρ * ‖c‖`. -/
theorem inner_taSupportDir_taExtremePreimage {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hc : taSupportDir A b b' ≠ 0) :
    ⟪taSupportDir A b b', taExtremePreimage A ρ b b'⟫_ℝ = ρ * ‖taSupportDir A b b'‖ := by
  have hne : ‖taSupportDir A b b'‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [taExtremePreimage_def, inner_smul_right, real_inner_self_eq_norm_sq, sq,
    div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hne]
/-- **Support bound on `Metric.closedBall 0 ρ`**: every `x` with `‖x‖ ≤ ρ` satisfies
`⟪taSupportDir A b b', x⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖`. -/
theorem inner_taSupportDir_le_of_norm_le {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ ρ) :
    ⟪taSupportDir A b b', x⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖ := by
  calc ⟪taSupportDir A b b', x⟫_ℝ ≤ ‖taSupportDir A b b'‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖taSupportDir A b b'‖ * ρ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = ρ * ‖taSupportDir A b b'‖ := mul_comm _ _

end ExtremePreimageDef

section SupportOptimization
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The ellipsoid support point `v_ρ = (ρ / ‖c‖) • A c` on the boundary of `ellipsoid A ρ`
maximizing `⟪b - b', v⟫_ℝ`. -/
noncomputable def taExtremePoint (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  (ρ / ‖taSupportDir A b b'‖) • A.toEuclideanLin (taSupportDir A b b')
/-- Definitional expansion of `taExtremePoint`. -/
theorem taExtremePoint_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    taExtremePoint A ρ b b' =
      (ρ / ‖taSupportDir A b b'‖) • A.toEuclideanLin (taSupportDir A b b') := rfl
@[simp, grind =]
theorem toEuclideanLin_taExtremePreimage (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    A.toEuclideanLin (taExtremePreimage A ρ b b') = taExtremePoint A ρ b b' := by
  rw [taExtremePreimage_def, taExtremePoint_def, map_smul]
@[simp, grind =]
theorem taExtremePoint_zero_radius (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m) :
    taExtremePoint A 0 b b' = 0 := by simp [taExtremePoint_def]
@[simp, grind =]
theorem taExtremePoint_self (A : Matrix m n ℝ) (ρ : ℝ) (b : EuclideanSpace ℝ m) :
    taExtremePoint A ρ b b = 0 := by simp [taExtremePoint_def]
/-- For `b' = A x'`, `taSupportDir A b (A.toEuclideanLin x')` coincides with
`leastSquaresResidual A b x'`. -/
@[simp, grind =]
theorem taSupportDir_toEuclideanLin (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x' : EuclideanSpace ℝ n) :
    taSupportDir A b (A.toEuclideanLin x') = leastSquaresResidual A b x' :=
  WithLp.ofLp_injective 2 (by simp [toLpLin_apply])
/-- Adjoint identity `⟪taSupportDir A b b', x⟫_ℝ = ⟪b - b', A.toEuclideanLin x⟫_ℝ`. -/
theorem inner_taSupportDir_right (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    ⟪taSupportDir A b b', x⟫_ℝ = ⟪b - b', A.toEuclideanLin x⟫_ℝ := by
  rw [taSupportDir_def, ← conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
/-- Symmetric adjoint identity `⟪x, taSupportDir A b b'⟫_ℝ = ⟪A.toEuclideanLin x, b - b'⟫_ℝ`. -/
theorem inner_taSupportDir_left (A : Matrix m n ℝ) (b b' : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    ⟪x, taSupportDir A b b'⟫_ℝ = ⟪A.toEuclideanLin x, b - b'⟫_ℝ := by
  rw [real_inner_comm, inner_taSupportDir_right, real_inner_comm]

/-- **Normal-equation optimality at zero support direction**: if `b' = A x'` and
`taSupportDir A b b' = 0`, then `(Aᵀ * A).toEuclideanLin x' = Aᵀ.toEuclideanLin b` and
`A.IsLeastSquaresSol b x'`. -/
theorem isLeastSquaresSol_of_taSupportDir_eq_zero {A : Matrix m n ℝ} {b b' : EuclideanSpace ℝ m}
    {x' : EuclideanSpace ℝ n} (hb' : A.toEuclideanLin x' = b') (hc : taSupportDir A b b' = 0) :
    (Aᵀ * A).toEuclideanLin x' = Aᵀ.toEuclideanLin b ∧ A.IsLeastSquaresSol b x' := by
  subst hb'
  rw [taSupportDir_toEuclideanLin, leastSquaresResidual_eq_zero_iff_isLeastSquaresSol] at hc
  exact ⟨isLeastSquaresSol_iff_transpose_normal_eq.mp hc, hc⟩
/-- **Infeasibility at zero support direction**: if `b' = A x'`, `b' ≠ b`, and
`taSupportDir A b b' = 0`, then `A x = b` has no solution. -/
theorem not_exists_toEuclideanLin_eq_of_taSupportDir_eq_zero {A : Matrix m n ℝ}
    {b b' : EuclideanSpace ℝ m} {x' : EuclideanSpace ℝ n} (hb' : A.toEuclideanLin x' = b')
    (hne : b' ≠ b) (hc : taSupportDir A b b' = 0) :
    ¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b := by
  rintro ⟨x, hx⟩
  have hsq : ‖b - b'‖ ^ 2 = 0 := by
    calc ‖b - b'‖ ^ 2 = ⟪b - b', A.toEuclideanLin (x - x')⟫_ℝ := by
            rw [map_sub, hx, hb', real_inner_self_eq_norm_sq]
      _ = ⟪taSupportDir A b b', x - x'⟫_ℝ := (inner_taSupportDir_right A b b' (x - x')).symm
      _ = 0 := by rw [hc, inner_zero_left]
  exact hne.symm (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
/-- **Ellipsoid witness at zero support direction**: if `‖x'‖ ≤ ρ`, `b' = A x'`, `b' ≠ b`, and
`taSupportDir A b b' = 0`, then `b'` is an ellipsoid witness for `b`. -/
theorem isEllipsoidWitness_of_taSupportDir_eq_zero {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} {x' : EuclideanSpace ℝ n} (hx' : ‖x'‖ ≤ ρ)
    (hb' : A.toEuclideanLin x' = b') (hne : b' ≠ b) (hc : taSupportDir A b b' = 0) :
    IsEllipsoidWitness A ρ b b' := by
  refine isEllipsoidWitness_iff_forall_inner_lt.mpr
    ⟨hb' ▸ toEuclideanLin_mem_ellipsoid_of_norm_le hx', hne, fun v hv ↦ ?_⟩
  obtain ⟨x, _, rfl⟩ := mem_ellipsoid_iff.mp hv
  rw [← inner_taSupportDir_right, hc, inner_zero_left]
  have horth : ⟪b - b', b'⟫_ℝ = 0 := by
    nth_rw 2 [← hb']; rw [← inner_taSupportDir_right, hc, inner_zero_left]
  have hpyth : ‖b‖ ^ 2 - ‖b'‖ ^ 2 = ‖b - b'‖ ^ 2 := by
    have hsplit : b = (b - b') + b' := by abel
    nth_rw 1 [hsplit]; rw [norm_add_sq_real, horth]; ring
  rw [hpyth]
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm))
/-- **Zero support direction characterization**: given `‖x'‖ ≤ ρ`, `b' = A x'`, `b' ≠ b`, and
`taSupportDir A b b' = 0`, `x'` solves the normal equation, `A x = b` is unsolvable, `b'` is an
ellipsoid witness, and `b ∉ ellipsoid A ρ`. -/
theorem isLeastSquaresSol_and_witness_of_taSupportDir_eq_zero {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} {x' : EuclideanSpace ℝ n} (hx' : ‖x'‖ ≤ ρ)
    (hb' : A.toEuclideanLin x' = b') (hne : b' ≠ b) (hc : taSupportDir A b b' = 0) :
    (Aᵀ * A).toEuclideanLin x' = Aᵀ.toEuclideanLin b ∧
      A.IsLeastSquaresSol b x' ∧
      (¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) ∧
      IsEllipsoidWitness A ρ b b' ∧
      b ∉ ellipsoid A ρ := by
  obtain ⟨hnorm, hls⟩ := isLeastSquaresSol_of_taSupportDir_eq_zero hb' hc
  have hw := isEllipsoidWitness_of_taSupportDir_eq_zero hx' hb' hne hc
  exact ⟨hnorm, hls, not_exists_toEuclideanLin_eq_of_taSupportDir_eq_zero hb' hne hc,
    hw, hw.not_mem_ellipsoid⟩

/-- When `0 ≤ ρ` and `taSupportDir A b b' ≠ 0`, `taExtremePoint A ρ b b' ∈ ellipsoid A ρ`. -/
theorem taExtremePoint_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (hρ : 0 ≤ ρ) (hc : taSupportDir A b b' ≠ 0) :
    taExtremePoint A ρ b b' ∈ ellipsoid A ρ :=
  ⟨taExtremePreimage A ρ b b', (norm_taExtremePreimage_eq hρ hc).le,
    toEuclideanLin_taExtremePreimage A ρ b b'⟩
/-- **Support value at `taExtremePoint`**: when `taSupportDir A b b' ≠ 0`,
`⟪b - b', taExtremePoint A ρ b b'⟫_ℝ = ρ * ‖taSupportDir A b b'‖`. -/
theorem inner_sub_taExtremePoint {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (hc : taSupportDir A b b' ≠ 0) :
    ⟪b - b', taExtremePoint A ρ b b'⟫_ℝ = ρ * ‖taSupportDir A b b'‖ := by
  rw [← toEuclideanLin_taExtremePreimage, ← inner_taSupportDir_right,
    inner_taSupportDir_taExtremePreimage hc]
/-- **Support bound over `{x : A x ∈ ellipsoid A ρ}`**: every `x` with
`A.toEuclideanLin x ∈ ellipsoid A ρ` satisfies
`⟪taSupportDir A b b', x⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖`. -/
theorem inner_taSupportDir_le_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hx : A.toEuclideanLin x ∈ ellipsoid A ρ) :
    ⟪taSupportDir A b b', x⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖ := by
  obtain ⟨z, hz, hAz⟩ := mem_ellipsoid_iff.mp hx
  rw [inner_taSupportDir_right, ← hAz, ← inner_taSupportDir_right]
  exact inner_taSupportDir_le_of_norm_le hz
/-- **Ellipsoid support bound**: every `v ∈ ellipsoid A ρ` satisfies
`⟪b - b', v⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖`. -/
theorem inner_sub_le_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (hv : v ∈ ellipsoid A ρ) :
    ⟪b - b', v⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖ := by
  obtain ⟨x, hx, rfl⟩ := mem_ellipsoid_iff.mp hv
  rw [← inner_taSupportDir_right]; exact inner_taSupportDir_le_of_norm_le hx
/-- **Support optimality of `taExtremePoint`**: when `taSupportDir A b b' ≠ 0`, every
`v ∈ ellipsoid A ρ` satisfies `⟪b - b', v⟫_ℝ ≤ ⟪b - b', taExtremePoint A ρ b b'⟫_ℝ`. -/
theorem le_inner_taExtremePoint_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (hc : taSupportDir A b b' ≠ 0) (hv : v ∈ ellipsoid A ρ) :
    ⟪b - b', v⟫_ℝ ≤ ⟪b - b', taExtremePoint A ρ b b'⟫_ℝ := by
  rw [inner_sub_taExtremePoint hc]; exact inner_sub_le_of_mem_ellipsoid hv
/-- **Strict-pivot threshold for `taExtremePoint`**: for `0 ≤ ρ` and `taSupportDir A b b' ≠ 0`,
`taExtremePoint A ρ b b'` is a strict ellipsoid pivot if and only if
`⟪b - b', b⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖`. -/
theorem isStrictEllipsoidPivot_taExtremePoint_iff {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) (hc : taSupportDir A b b' ≠ 0) :
    IsStrictEllipsoidPivot A ρ b b' (taExtremePoint A ρ b b') ↔
      ⟪b - b', b⟫_ℝ ≤ ρ * ‖taSupportDir A b b'‖ := by
  rw [isStrictEllipsoidPivot_iff_inner_le, inner_sub_taExtremePoint hc]
  exact ⟨And.right, fun h ↦ ⟨taExtremePoint_mem_ellipsoid hρ hc, h⟩⟩
/-- **Ordinary-pivot threshold for `taExtremePoint`**: for `0 ≤ ρ` and `taSupportDir A b b' ≠ 0`,
`taExtremePoint A ρ b b'` is an ellipsoid pivot if and only if
`(1 / 2) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) ≤ ρ * ‖taSupportDir A b b'‖`. -/
theorem isEllipsoidPivot_taExtremePoint_iff {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) (hc : taSupportDir A b b' ≠ 0) :
    IsEllipsoidPivot A ρ b b' (taExtremePoint A ρ b b') ↔
      (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) ≤ ρ * ‖taSupportDir A b b'‖ := by
  rw [isEllipsoidPivot_iff_inner, inner_sub_taExtremePoint hc]
  exact ⟨And.right, fun h ↦ ⟨taExtremePoint_mem_ellipsoid hρ hc, h⟩⟩
/-- **Strict-pivot witness threshold**: `b'` is a strict-pivot witness over `ellipsoid A ρ` if and
only if `b' ∈ ellipsoid A ρ`, `b' ≠ b`, and `ρ * ‖taSupportDir A b b'‖ < ⟪b - b', b⟫_ℝ`. -/
theorem isStrictPivotWitness_iff_taSupportDir {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} :
    IsStrictPivotWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ρ * ‖taSupportDir A b b'‖ < ⟪b - b', b⟫_ℝ := by
  refine ⟨fun hw ↦ ⟨hw.mem_ellipsoid, hw.ne, ?_⟩, fun ⟨hb', hne, hlt⟩ ↦ ?_⟩
  · rcases eq_or_ne (taSupportDir A b b') 0 with hc | hc
    · obtain ⟨x', _, hb'_eq⟩ := mem_ellipsoid_iff.mp hw.mem_ellipsoid
      have hzero : ⟪b - b', b'⟫_ℝ = 0 := by
        nth_rw 2 [← hb'_eq]; rw [← inner_taSupportDir_right, hc, inner_zero_left]
      have hsplit : b = (b - b') + b' := by abel
      have hval : ⟪b - b', b⟫_ℝ = ‖b - b'‖ ^ 2 := by
        nth_rw 2 [hsplit]; rw [inner_add_right, real_inner_self_eq_norm_sq, hzero, add_zero]
      rw [hc, norm_zero, mul_zero, hval]
      exact sq_pos_of_pos (norm_sub_pos_iff.mpr hw.ne.symm)
    · exact lt_of_not_ge fun hge ↦ hw.not_exists_strictPivot ⟨taExtremePoint A ρ b b',
        (isStrictEllipsoidPivot_taExtremePoint_iff hw.radius_nonneg hc).mpr hge⟩
  · exact isStrictPivotWitness_iff_forall_inner_lt.mpr ⟨hb', hne,
      fun v hv ↦ (inner_sub_le_of_mem_ellipsoid hv).trans_lt hlt⟩
/-- **Ellipsoid-witness threshold**: `b'` is an ellipsoid witness over `ellipsoid A ρ` if and only
if `b' ∈ ellipsoid A ρ`, `b' ≠ b`, and
`ρ * ‖taSupportDir A b b'‖ < (1 / 2) * (‖b‖ ^ 2 - ‖b'‖ ^ 2)`. -/
theorem isEllipsoidWitness_iff_taSupportDir {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} :
    IsEllipsoidWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧
        ρ * ‖taSupportDir A b b'‖ < (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) := by
  refine ⟨fun hw ↦ ⟨hw.mem_ellipsoid, hw.ne, ?_⟩, fun ⟨hb', hne, hlt⟩ ↦ ?_⟩
  · rcases eq_or_ne (taSupportDir A b b') 0 with hc | hc
    · obtain ⟨x', _, hb'_eq⟩ := mem_ellipsoid_iff.mp hw.mem_ellipsoid
      have hzero : ⟪b - b', b'⟫_ℝ = 0 := by
        nth_rw 2 [← hb'_eq]; rw [← inner_taSupportDir_right, hc, inner_zero_left]
      have hlt' := hw.inner_lt hw.mem_ellipsoid
      rw [hzero] at hlt'; simpa [hc] using hlt'
    · exact lt_of_not_ge fun hge ↦ hw.not_exists_pivot ⟨taExtremePoint A ρ b b',
        (isEllipsoidPivot_taExtremePoint_iff hw.radius_nonneg hc).mpr hge⟩
  · exact isEllipsoidWitness_iff_forall_inner_lt.mpr ⟨hb', hne,
      fun v hv ↦ (inner_sub_le_of_mem_ellipsoid hv).trans_lt hlt⟩

end SupportOptimization

/-! ### Minimum-norm witness lower bounds and counterexamples -/

section WitnessMinNormBounds
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- When `A x = b` is solvable, every strict-pivot witness `b'` has nonzero support direction
`taSupportDir A b b' ≠ 0`. -/
theorem IsStrictPivotWitness.taSupportDir_ne_zero_of_exists_eq {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hw : IsStrictPivotWitness A ρ b b')
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    taSupportDir A b b' ≠ 0 := by
  intro hc
  obtain ⟨x', _, hb'⟩ := mem_ellipsoid_iff.mp hw.mem_ellipsoid
  exact not_exists_toEuclideanLin_eq_of_taSupportDir_eq_zero hb' hw.ne hc hsol
/-- When `A x = b` is solvable, every ellipsoid witness `b'` has `taSupportDir A b b' ≠ 0`. -/
theorem IsEllipsoidWitness.taSupportDir_ne_zero_of_exists_eq {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hw : IsEllipsoidWitness A ρ b b')
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    taSupportDir A b b' ≠ 0 :=
  hw.isStrictPivotWitness.taSupportDir_ne_zero_of_exists_eq hsol
/-- Radius expansion inequality `ρ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖` for any strict-pivot
witness with `taSupportDir A b b' ≠ 0`. -/
theorem IsStrictPivotWitness.lt_div_norm_taSupportDir {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hw : IsStrictPivotWitness A ρ b b')
    (hc : taSupportDir A b b' ≠ 0) :
    ρ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ :=
  (lt_div_iff₀ (norm_pos_iff.mpr hc)).mpr (isStrictPivotWitness_iff_taSupportDir.mp hw).2.2
/-- **Solvable minimum-norm upper bound**: when `A x = b` is solvable and
`taSupportDir A b b' ≠ 0`, `⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ≤ ‖A.pinv.toEuclideanLin b‖`. -/
theorem div_norm_taSupportDir_le_norm_pinv_of_exists_eq {A : Matrix m n ℝ}
    {b b' : EuclideanSpace ℝ m} (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b)
    (hc : taSupportDir A b b' ≠ 0) :
    ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ≤ ‖A.pinv.toEuclideanLin b‖ := by
  rw [div_le_iff₀ (norm_pos_iff.mpr hc)]
  have hAx : A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := toEuclideanLin_pinv_of_exists_eq hsol
  calc ⟪b - b', b⟫_ℝ = ⟪b - b', A.toEuclideanLin (A.pinv.toEuclideanLin b)⟫_ℝ := by rw [hAx]
    _ = ⟪taSupportDir A b b', A.pinv.toEuclideanLin b⟫_ℝ :=
          (inner_taSupportDir_right A b b' _).symm
    _ ≤ ‖taSupportDir A b b'‖ * ‖A.pinv.toEuclideanLin b‖ := real_inner_le_norm _ _
    _ = ‖A.pinv.toEuclideanLin b‖ * ‖taSupportDir A b b'‖ := mul_comm _ _
/-- **Solvable strict-pivot witness lower-bound chain**: for any solvable system `A x = b` and
strict-pivot witness `b'` over `ellipsoid A ρ`, `c = taSupportDir A b b' ≠ 0` and
`ρ < ⟪b - b', b⟫_ℝ / ‖c‖ ≤ ‖A.pinv.toEuclideanLin b‖`. -/
theorem IsStrictPivotWitness.lt_div_norm_le_norm_pinv_of_exists_eq {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hw : IsStrictPivotWitness A ρ b b')
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    taSupportDir A b b' ≠ 0 ∧
      ρ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ∧
      ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ≤ ‖A.pinv.toEuclideanLin b‖ := by
  have hc := hw.taSupportDir_ne_zero_of_exists_eq hsol
  exact ⟨hc, hw.lt_div_norm_taSupportDir hc,
    div_norm_taSupportDir_le_norm_pinv_of_exists_eq hsol hc⟩
/-- **Solvable ellipsoid-witness lower-bound chain**: for any solvable system `A x = b` and
ellipsoid witness `b'` over `ellipsoid A ρ`, `c = taSupportDir A b b' ≠ 0` and
`ρ < ⟪b - b', b⟫_ℝ / ‖c‖ ≤ ‖A.pinv.toEuclideanLin b‖`. -/
theorem IsEllipsoidWitness.lt_div_norm_le_norm_pinv_of_exists_eq {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hw : IsEllipsoidWitness A ρ b b')
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    taSupportDir A b b' ≠ 0 ∧
      ρ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ∧
      ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ≤ ‖A.pinv.toEuclideanLin b‖ :=
  hw.isStrictPivotWitness.lt_div_norm_le_norm_pinv_of_exists_eq hsol

omit [DecidableEq m] in
private lemma inner_sub_right_sub_half_norm_sq_diff (b b' : EuclideanSpace ℝ m) :
    ⟪b - b', b⟫_ℝ - (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) = (1 / 2 : ℝ) * ‖b - b'‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b' b]; ring

/-- **Strict ordinary-pivot threshold lower bound**: for a solvable system `A x = b` and any
ellipsoid witness `b'` over `ellipsoid A ρ`,
`ρ < (‖b‖ ^ 2 - ‖b'‖ ^ 2) / (2 * ‖c‖) < ‖A.pinv.toEuclideanLin b‖` (`c = taSupportDir A b b'`). -/
theorem IsEllipsoidWitness.sub_norm_sq_div_two_mul_lt_norm_pinv_of_exists_eq {A : Matrix m n ℝ}
    {ρ : ℝ} {b b' : EuclideanSpace ℝ m} (hw : IsEllipsoidWitness A ρ b b')
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) :
    ρ < (‖b‖ ^ 2 - ‖b'‖ ^ 2) / (2 * ‖taSupportDir A b b'‖) ∧
      (‖b‖ ^ 2 - ‖b'‖ ^ 2) / (2 * ‖taSupportDir A b b'‖) < ‖A.pinv.toEuclideanLin b‖ := by
  have hc := hw.taSupportDir_ne_zero_of_exists_eq hsol
  have hc_pos : 0 < ‖taSupportDir A b b'‖ := norm_pos_iff.mpr hc
  have h2c_pos : 0 < 2 * ‖taSupportDir A b b'‖ := mul_pos two_pos hc_pos
  have hw_lt := (isEllipsoidWitness_iff_taSupportDir.mp hw).2.2
  refine ⟨(lt_div_iff₀ h2c_pos).mpr (by linarith), (div_lt_iff₀ h2c_pos).mpr ?_⟩
  have hAx : A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := toEuclideanLin_pinv_of_exists_eq hsol
  have hcs : ⟪b - b', b⟫_ℝ ≤ ‖taSupportDir A b b'‖ * ‖A.pinv.toEuclideanLin b‖ := by
    calc ⟪b - b', b⟫_ℝ = ⟪b - b', A.toEuclideanLin (A.pinv.toEuclideanLin b)⟫_ℝ := by rw [hAx]
      _ = ⟪taSupportDir A b b', A.pinv.toEuclideanLin b⟫_ℝ :=
            (inner_taSupportDir_right A b b' _).symm
      _ ≤ ‖taSupportDir A b b'‖ * ‖A.pinv.toEuclideanLin b‖ := real_inner_le_norm _ _
  have hid := inner_sub_right_sub_half_norm_sq_diff b b'
  have hpos : 0 < ‖b - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hw.ne.symm)
  linarith

/-- Least-squares projection decomposition of `⟪b - b', b⟫_ℝ` whenever `b' ∈ ellipsoid A ρ`:
`⟪b - b', b⟫_ℝ = ⟪taSupportDir A b b', A.pinv.toEuclideanLin b⟫_ℝ +
‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2`. -/
theorem inner_sub_right_eq_inner_pinv_add_norm_sub_sq {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hb' : b' ∈ ellipsoid A ρ) :
    ⟪b - b', b⟫_ℝ =
      ⟪taSupportDir A b b', A.pinv.toEuclideanLin b⟫_ℝ +
        ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2 := by
  obtain ⟨x', _, rfl⟩ := mem_ellipsoid_iff.mp hb'
  set xStar := A.pinv.toEuclideanLin b
  have hnormal : (Aᵀ * A).toEuclideanLin xStar = Aᵀ.toEuclideanLin b :=
    isLeastSquaresSol_iff_transpose_normal_eq.mp (isLeastSquaresSol_pinv A b)
  have horth : ∀ z : EuclideanSpace ℝ n,
      ⟪A.toEuclideanLin z, b - A.toEuclideanLin xStar⟫_ℝ = 0 := by
    intro z
    rw [← inner_taSupportDir_left, taSupportDir_def, map_sub,
      show Aᵀ.toEuclideanLin (A.toEuclideanLin xStar) = (Aᵀ * A).toEuclideanLin xStar by
        simp [toEuclideanLin, toLpLin_mul_same],
      hnormal, sub_self, inner_zero_right]
  have hsplit_b : b = A.toEuclideanLin xStar + (b - A.toEuclideanLin xStar) := by abel
  have hsplit_l : b - A.toEuclideanLin x' =
      (b - A.toEuclideanLin xStar) + A.toEuclideanLin (xStar - x') := by rw [map_sub]; abel
  calc ⟪b - A.toEuclideanLin x', b⟫_ℝ
      = ⟪b - A.toEuclideanLin x', A.toEuclideanLin xStar⟫_ℝ +
          ⟪b - A.toEuclideanLin x', b - A.toEuclideanLin xStar⟫_ℝ := by
            nth_rw 2 [hsplit_b]; rw [inner_add_right]
    _ = ⟪taSupportDir A b (A.toEuclideanLin x'), xStar⟫_ℝ +
          ‖b - A.toEuclideanLin xStar‖ ^ 2 := by
            rw [← inner_taSupportDir_right]; congr 1
            rw [hsplit_l, inner_add_left, real_inner_self_eq_norm_sq, horth (xStar - x'), add_zero]
/-- **General residual-adjusted witness bound**: for any `b' ∈ ellipsoid A ρ` with
`c = taSupportDir A b b' ≠ 0`,
`(⟪b - b', b⟫_ℝ - ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2) / ‖c‖ ≤
‖A.pinv.toEuclideanLin b‖`. -/
theorem sub_norm_residual_sq_div_norm_taSupportDir_le_norm_pinv {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (hb' : b' ∈ ellipsoid A ρ) (hc : taSupportDir A b b' ≠ 0) :
    (⟪b - b', b⟫_ℝ - ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ ^ 2) /
      ‖taSupportDir A b b'‖ ≤ ‖A.pinv.toEuclideanLin b‖ := by
  rw [div_le_iff₀ (norm_pos_iff.mpr hc), inner_sub_right_eq_inner_pinv_add_norm_sub_sq hb',
    add_sub_cancel_right]
  exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)
/-- **Unconditional open-ellipsoid exclusion**: whenever `c = taSupportDir A b b' ≠ 0`,
`b ∉ openEllipsoid A (⟪b - b', b⟫_ℝ / ‖c‖)`. -/
theorem not_mem_openEllipsoid_div_norm_taSupportDir {A : Matrix m n ℝ}
    {b b' : EuclideanSpace ℝ m} (hc : taSupportDir A b b' ≠ 0) :
    b ∉ openEllipsoid A (⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖) := by
  rw [not_mem_openEllipsoid_iff]
  intro x hx
  rw [div_le_iff₀ (norm_pos_iff.mpr hc), ← hx, ← inner_taSupportDir_right]
  exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)

end WitnessMinNormBounds

section WitnessMinNormCounterexamples
private lemma norm_sq_toLp_fin_two (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq := (norm_sq_toLp_fin_two u v).trans h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]


private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])

private lemma isMoorePenroseInverse_diagonal_fin_two {a₀ a₁ g₀ g₁ : ℝ}
    (ha₀ : a₀ * g₀ * a₀ = a₀) (ha₁ : a₁ * g₁ * a₁ = a₁)
    (hg₀ : g₀ * a₀ * g₀ = g₀) (hg₁ : g₁ * a₁ * g₁ = g₁) :
    IsMoorePenroseInverse (diagonal ![a₀, a₁]) (diagonal ![g₀, g₁]) := by
  refine ⟨?_, ?_, IsHermitian.ext fun i j ↦ ?_, IsHermitian.ext fun i j ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal, ha₀, ha₁]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal, hg₀, hg₁]
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp

/-- **Consistent positive definite equality witness**: on `Fin 2` with `A = 1`, `b = (2, 0)`,
`ρ = 1/2`, and `b' = 0`, `A` is positive definite, `A x = b` is solvable, `b'` is an ellipsoid
witness with `taSupportDir A b b' ≠ 0`, and
`⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ = ‖A.pinv.toEuclideanLin b‖` (attaining equality). -/
theorem exists_witness_div_norm_eq_norm_pinv_posDef :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ (∃ x, A.toEuclideanLin x = b) ∧ 0 < ρ ∧
        IsEllipsoidWitness A ρ b b' ∧ taSupportDir A b b' ≠ 0 ∧
        ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ = ‖A.pinv.toEuclideanLin b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let b' : EuclideanSpace ℝ (Fin 2) := 0
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin w = w :=
    fun w ↦ by simp [A, toEuclideanLin]
  have hb_norm : ‖b‖ = 2 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hne : b' ≠ b := fun h ↦ by
    have h0 : (0 : ℝ) = 2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  have hc_norm : ‖taSupportDir A b b'‖ = 2 := by
    have hc_eq : taSupportDir A b b' = b := by simp [A, b', toEuclideanLin]
    rw [hc_eq, hb_norm]
  have hpinv : A.pinv = 1 := (IsUnit.pinv_eq_inv isUnit_one).trans inv_one
  have hw : IsEllipsoidWitness A (1 / 2) b b' := by
    rw [isEllipsoidWitness_iff_taSupportDir]
    refine ⟨zero_mem_ellipsoid A (by norm_num), hne, ?_⟩
    have hb'_norm : ‖b'‖ = 0 := by simp [b']
    rw [hc_norm, hb_norm, hb'_norm]; norm_num
  refine ⟨A, 1 / 2, b, b', Matrix.PosDef.one, ⟨b, h1 b⟩, by norm_num, hw, ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
  · have hinner : ⟪b - b', b⟫_ℝ = 4 := by
      rw [sub_zero, real_inner_self_eq_norm_sq, hb_norm]; norm_num
    rw [hinner, hc_norm, hpinv, h1, hb_norm]; norm_num

/-- **Inconsistent rank-1 witness exceeding `‖A.pinv.toEuclideanLin b‖`**: on `Fin 2` with
`A = diag(1, 0)`, `b = (1, 10)`, `ρ = 1/2`, and `b' = 0`, `A` is positive semidefinite, `A x = b`
is unsolvable, `b'` is an ellipsoid witness with `taSupportDir A b b' ≠ 0`, yet
`‖A.pinv.toEuclideanLin b‖ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖` (`1 < 101`). -/
theorem exists_witness_norm_pinv_lt_div_norm_inconsistent :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ (Fin 2)),
      A.PosSemidef ∧ (¬ ∃ x, A.toEuclideanLin x = b) ∧ 0 < ρ ∧
        IsEllipsoidWitness A ρ b b' ∧ taSupportDir A b b' ≠ 0 ∧
        ‖A.pinv.toEuclideanLin b‖ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 10]
  let b' : EuclideanSpace ℝ (Fin 2) := 0
  have hPSD : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hpinvA : A.pinv = A := pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_diagonal_fin_two (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 0] := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 10
  have hc_norm : ‖taSupportDir A b b'‖ = 1 := by
    rw [show taSupportDir A b b' = WithLp.toLp 2 ![1, 0] by rw [taSupportDir_zero_right, hAT, hAb]]
    exact norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hb_norm_sq : ‖b‖ ^ 2 = 101 := by rw [norm_sq_toLp_fin_two]; norm_num
  have hne : b' ≠ b := fun h ↦ by
    have h0 : (0 : ℝ) = 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  have hunsol : ¬ ∃ x, A.toEuclideanLin x = b := by
    rintro ⟨x, hx⟩
    have h1 : (0 : ℝ) = 10 := by
      simpa [A, b, toLpLin_apply, mulVec_diagonal] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hx
    norm_num at h1
  have hw : IsEllipsoidWitness A (1 / 2) b b' := by
    rw [isEllipsoidWitness_iff_taSupportDir]
    refine ⟨zero_mem_ellipsoid A (by norm_num), hne, ?_⟩
    have hb'_norm : ‖b'‖ = 0 := by simp [b']
    rw [hc_norm, hb_norm_sq, hb'_norm]; norm_num
  refine ⟨A, 1 / 2, b, b', hPSD, hunsol, by norm_num, hw, ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
  · have hinner : ⟪b - b', b⟫_ℝ = 101 := by
      rw [sub_zero, real_inner_self_eq_norm_sq, hb_norm_sq]
    have hpinvb_norm : ‖A.pinv.toEuclideanLin b‖ = 1 := by
      rw [hpinvA, hAb]; exact norm_toLp_fin_two_eq (by norm_num) (by norm_num)
    rw [hinner, hc_norm, hpinvb_norm]; norm_num

end WitnessMinNormCounterexamples

/-! ### Infeasibility characterization via ellipsoid witnesses -/

section InfeasibilityDuality
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Infeasibility duality via ellipsoid witnesses**: the linear system `A x = b` is unsolvable if
and only if for every `0 < ρ` there exists an ellipsoid witness `b' ∈ ellipsoid A ρ` satisfying
`ρ * ‖taSupportDir A b b'‖ < ⟪b - b', b⟫_ℝ`. -/
theorem not_exists_toEuclideanLin_eq_iff_forall_pos_exists_witness
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} :
    (¬ ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) ↔
      ∀ ρ : ℝ, 0 < ρ →
        ∃ b', IsEllipsoidWitness A ρ b b' ∧ ρ * ‖taSupportDir A b b'‖ < ⟪b - b', b⟫_ℝ := by
  refine ⟨fun hunsol ρ hρ ↦ ?_, fun hall ⟨x, hx⟩ ↦ ?_⟩
  · have hb_not : b ∉ ellipsoid A ρ := fun hb ↦ by
      obtain ⟨x, _, hx⟩ := mem_ellipsoid_iff.mp hb
      exact hunsol ⟨x, hx⟩
    obtain ⟨b', hw⟩ := (not_mem_ellipsoid_iff_exists_witness hρ.le).mp hb_not
    exact ⟨b', hw, (isStrictPivotWitness_iff_taSupportDir.mp hw.isStrictPivotWitness).2.2⟩
  · let ρ : ℝ := max 1 ‖x‖
    have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
    obtain ⟨b', hw, _⟩ := hall ρ hρ
    exact hw.not_mem_ellipsoid ⟨x, le_max_right 1 ‖x‖, hx⟩

end InfeasibilityDuality


end Papers.arxiv_2304_12168
