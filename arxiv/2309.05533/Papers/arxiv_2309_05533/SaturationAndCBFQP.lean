module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Autenrieb, Anuradha M. Annaswamy,
   "Safe and Stable Adaptive Control for a Class of Dynamic Systems", arXiv:2309.05533 (v1),
   https://arxiv.org/abs/2309.05533v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vector Magnitude Saturation, Continuous Lyapunov Solver, and CBF-QP Safety Filter

This module formalizes the input saturation operator from Section II.B (`Problem_Formulation.tex`)
and the reference-model Lyapunov, Moore–Penrose pseudoinverse, and Control Barrier Function
Quadratic Program (CBF-QP) safety filter infrastructure from Sections III and IV (`Safe_OMRAC.tex`,
`Safe_CCRM.tex`) of Johannes Autenrieb and Anuradha M. Annaswamy, *Safe and Stable Adaptive Control
for a Class of Dynamic Systems* (`arXiv:2309.05533v1`), under standard Lean axioms:

1. **Vector magnitude saturation and saturation residual** (`vecSat`, `satResidual`): radial
   Euclidean-ball saturation $R_{u_0}$ on $\mathbb{R}^m$ and disturbance
   $\Delta u = R_{u_0}(u) - u$, establishing norm bounds, positive radial scaling, residual norm
   identity, and Lipschitz continuity.
2. **Constructive continuous Lyapunov solver** (`solveLyapunov`): explicit positive-definite
   symmetric solution $P = \int_0^\infty e^{s A_m^\top} Q e^{s A_m}\,ds$ to
   $A_m^\top P + P A_m = -Q$ for Hurwitz-stable $A_m$ and positive-definite $Q$.
3. **Full-column-rank Moore–Penrose left inverse and affine CBF-QP safety filter**
   (`leftMoorePenrose`, `nominalRefInput`, `IsAffineCBFQPFeasible`, `IsAffineCBFQPPrimalOpt`,
   `IsAffineCBFQPKKT`, `IsCBFQPFeasible`, `IsCBFQPPrimalOpt`, `IsCBFQPKKT`): invertibility of
   $B_m^\top B_m$, left-inverse identity $B_m^+ B_m = I_m$, nominal command recovery, strict
   convexity and unique solvability of both the open-loop and calibrated closed-loop CBF-QP
   safety filters, equivalence with first-order KKT conditions, and an active boundary projection
   benchmark witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `vecSat`, `vecSat_of_le`, `vecSat_of_gt`, `norm_vecSat_eq_min`, `norm_vecSat_le`,
  `vecSat_eq_smul`, `lipschitzWith_vecSat`, `continuous_vecSat`, `satResidual`,
  `satResidual_of_le`, `norm_satResidual_eq`, `vecSat_eq_add_satResidual`.
- `solveLyapunov`, `solveLyapunov_isSymm`, `solveLyapunov_eq`, `solveLyapunov_posDef`,
  `solveLyapunov_spec`.
- `posDef_transpose_mul_self_of_rank_eq`, `leftMoorePenrose`, `leftMoorePenrose_mul_self`,
  `nominalRefInput`, `add_toEuclideanLin_nominalRefInput`.
- `IsAffineCBFQPFeasible`, `IsAffineCBFQPPrimalOpt`, `IsAffineCBFQPKKT`,
  `isAffineCBFQPPrimalOpt_iff_exists_isAffineCBFQPKKT`, `existsUnique_affineCbfQP_of_feasible`,
  `zcbf_ineq_of_isAffineCBFQPPrimalOpt`.
- `IsCBFQPFeasible`, `IsCBFQPPrimalOpt`, `IsCBFQPKKT`,
  `isCBFQPPrimalOpt_iff_exists_isCBFQPKKT`, `existsUnique_cbfQP_of_feasible`,
  `zcbf_ineq_of_isCBFQPPrimalOpt`, `exists_cbfQP_active_witness_fin2`.

## Source correspondence

- `Problem_Formulation.tex` (Section II.B):
  - Eq. `(13)`: `vecSat`, `vecSat_of_le`, `vecSat_of_gt`,
    `norm_vecSat_le`, `vecSat_eq_smul`, `lipschitzWith_vecSat`.
- `Safe_OMRAC.tex` (Section III):
  - Eq. `(15)`: `leftMoorePenrose`, `nominalRefInput`,
    `add_toEuclideanLin_nominalRefInput`.
  - Eq. `(16)`: `cbfQPObj`, `IsCBFQPFeasible`, `IsCBFQPPrimalOpt`,
    `existsUnique_cbfQP_of_feasible`.
  - Eqs. `(17a)`–`(17c)`: `IsCBFQPKKT`,
    `isCBFQPPrimalOpt_iff_exists_isCBFQPKKT`.
  - Eq. `(28)`: `zcbf_ineq_of_isCBFQPPrimalOpt`.
  - Lyapunov equation $A_m^T P + P A_m = -Q$: `solveLyapunov`, `solveLyapunov_spec`.
- `Safe_CCRM.tex` (Section IV):
  - Saturation disturbance $\Delta u = R_{u_0}(u) - u$: `satResidual`.
  - Modified CBF-QP safety filter and KKT conditions (Eqs. `(41)`–`(43c)`):
    `IsAffineCBFQPFeasible`, `IsAffineCBFQPPrimalOpt`, `IsAffineCBFQPKKT`,
    `isAffineCBFQPPrimalOpt_iff_exists_isAffineCBFQPKKT`, `existsUnique_affineCbfQP_of_feasible`.

## Formalization Notes

None in the operators and QP optimality equivalences formalized in this module.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2309_05533

/-! ### 1. Vector Magnitude Saturation and Residual -/

section VectorSaturation

/-- Radial vector magnitude saturation `R_{u₀}(u)` on `EuclideanSpace ℝ (Fin m)`. -/
def vecSat {m : ℕ} (u₀ : ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if ‖u‖ ≤ u₀ then u else (u₀ / ‖u‖) • u

/-- Definitional unfolding of `vecSat`. -/
theorem vecSat_def {m : ℕ} (u₀ : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    vecSat u₀ u = if ‖u‖ ≤ u₀ then u else (u₀ / ‖u‖) • u := rfl

/-- Inside the closed ball `‖u‖ ≤ u₀`, `vecSat u₀ u` acts as the identity. -/
@[simp, grind =]
theorem vecSat_of_le {m : ℕ} {u₀ : ℝ} {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ u₀) :
    vecSat u₀ u = u := by
  rw [vecSat_def]; split_ifs; rfl

/-- Outside the closed ball `u₀ < ‖u‖`, `vecSat u₀ u` radially projects onto radius `u₀`. -/
theorem vecSat_of_gt {m : ℕ} {u₀ : ℝ} {u : EuclideanSpace ℝ (Fin m)} (hu : u₀ < ‖u‖) :
    vecSat u₀ u = (u₀ / ‖u‖) • u := by
  rw [vecSat_def]; split_ifs with hle
  · exact (not_le_of_gt hu hle).elim
  · rfl

/-- At the origin, `vecSat u₀ 0 = 0` whenever `0 ≤ u₀`. -/
@[grind =]
theorem vecSat_zero {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    vecSat u₀ (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  vecSat_of_le (by simpa using hu₀)

/-- Exact Euclidean norm of `vecSat u₀ u` for `0 ≤ u₀`: `‖vecSat u₀ u‖ = min ‖u‖ u₀`. -/
theorem norm_vecSat_eq_min {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (u : EuclideanSpace ℝ (Fin m)) :
    ‖vecSat u₀ u‖ = min ‖u‖ u₀ := by
  by_cases hle : ‖u‖ ≤ u₀
  · rw [vecSat_of_le hle, min_eq_left hle]
  · push Not at hle
    have hnorm_pos : 0 < ‖u‖ := lt_of_le_of_lt hu₀ hle
    rw [vecSat_of_gt hle, norm_smul, Real.norm_of_nonneg (div_nonneg hu₀ hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne', min_eq_right hle.le]

/-- For `0 ≤ u₀`, `‖vecSat u₀ u‖ ≤ u₀`. -/
theorem norm_vecSat_le {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (u : EuclideanSpace ℝ (Fin m)) :
    ‖vecSat u₀ u‖ ≤ u₀ :=
  (norm_vecSat_eq_min hu₀ u).trans_le (min_le_right _ _)

/-- For `0 ≤ u₀`, `‖vecSat u₀ u‖ ≤ ‖u‖`. -/
theorem norm_vecSat_le_norm {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (u : EuclideanSpace ℝ (Fin m)) :
    ‖vecSat u₀ u‖ ≤ ‖u‖ :=
  (norm_vecSat_eq_min hu₀ u).trans_le (min_le_left _ _)

/-- For `0 < u₀`, `vecSat u₀ u` equals `α • u` for some scalar `α ∈ (0, 1]`. -/
theorem vecSat_eq_smul {m : ℕ} {u₀ : ℝ} (hu₀ : 0 < u₀) (u : EuclideanSpace ℝ (Fin m)) :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1, vecSat u₀ u = α • u := by
  by_cases hle : ‖u‖ ≤ u₀
  · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, by rw [vecSat_of_le hle, one_smul]⟩
  · push Not at hle
    have hnorm_pos : 0 < ‖u‖ := lt_trans hu₀ hle
    exact ⟨u₀ / ‖u‖, ⟨div_pos hu₀ hnorm_pos, (div_le_one hnorm_pos).mpr hle.le⟩,
      vecSat_of_gt hle⟩

/-- Norm of the saturation residual `vecSat u₀ u - u` for `0 ≤ u₀`. -/
theorem norm_sub_vecSat_eq {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (u : EuclideanSpace ℝ (Fin m)) :
    ‖vecSat u₀ u - u‖ = max 0 (‖u‖ - u₀) := by
  by_cases hle : ‖u‖ ≤ u₀
  · rw [vecSat_of_le hle, sub_self, norm_zero, max_eq_left (sub_nonpos.mpr hle)]
  · push Not at hle
    have hnorm_pos : 0 < ‖u‖ := lt_of_le_of_lt hu₀ hle
    have hdiff : (u₀ / ‖u‖) • u - u = (-(1 - u₀ / ‖u‖)) • u := by
      calc (u₀ / ‖u‖) • u - u = (u₀ / ‖u‖) • u - (1 : ℝ) • u := by rw [one_smul]
        _ = (u₀ / ‖u‖ - 1) • u := (sub_smul _ _ _).symm
        _ = (-(1 - u₀ / ‖u‖)) • u := by congr 1; ring
    have hcoeff_nn : 0 ≤ 1 - u₀ / ‖u‖ := sub_nonneg.mpr ((div_le_one hnorm_pos).mpr hle.le)
    rw [vecSat_of_gt hle, hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hcoeff_nn,
      sub_mul, one_mul, div_mul_cancel₀ _ hnorm_pos.ne', max_eq_right (sub_nonneg.mpr hle.le)]

private lemma inner_sub_vecSat_le_zero {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀)
    (u w : EuclideanSpace ℝ (Fin m)) (hw : ‖w‖ ≤ u₀) :
    ⟪u - vecSat u₀ u, w - vecSat u₀ u⟫_ℝ ≤ 0 := by
  by_cases hle : ‖u‖ ≤ u₀
  · rw [vecSat_of_le hle, sub_self, inner_zero_left]
  · push Not at hle
    have hnorm_pos : 0 < ‖u‖ := lt_of_le_of_lt hu₀ hle
    have hvec : u - vecSat u₀ u = (1 - u₀ / ‖u‖) • u := by rw [vecSat_of_gt hle, sub_smul, one_smul]
    have hcoeff_nn : 0 ≤ 1 - u₀ / ‖u‖ := sub_nonneg.mpr ((div_le_one hnorm_pos).mpr hle.le)
    have hinner : ⟪u, w - (u₀ / ‖u‖) • u⟫_ℝ ≤ 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs : ⟪u, w⟫_ℝ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
      have hmul : (u₀ / ‖u‖) * ‖u‖ ^ 2 = u₀ * ‖u‖ := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hnorm_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg u)]
    rw [hvec, vecSat_of_gt hle, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hinner

/-- For `0 ≤ u₀`, radial vector saturation `vecSat u₀` is `1`-Lipschitz on
`EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_vecSat {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    LipschitzWith 1 (vecSat u₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v; rw [NNReal.coe_one, one_mul]
  set pu := vecSat u₀ u; set pv := vecSat u₀ v
  have h1 := inner_sub_vecSat_le_zero hu₀ u pv (norm_vecSat_le hu₀ v)
  have h2 := inner_sub_vecSat_le_zero hu₀ v pu (norm_vecSat_le hu₀ u)
  have hdiff_sq : ‖pu - pv‖ ^ 2 ≤ ⟪u - v, pu - pv⟫_ℝ := by
    have h2' : ⟪pv - v, pv - pu⟫_ℝ ≤ 0 := by
      have hpv : pv - v = -(v - pv) := (neg_sub v pv).symm
      have hpu : pv - pu = -(pu - pv) := (neg_sub pu pv).symm
      rw [hpv, hpu, inner_neg_left, inner_neg_right, neg_neg]; exact h2
    have hsum : ⟪(u - v) - (pu - pv), pv - pu⟫_ℝ ≤ 0 := by
      have hsplit : (u - v) - (pu - pv) = (u - pu) + (pv - v) := by abel
      rw [hsplit, inner_add_left]; linarith
    have hneg : 0 ≤ ⟪(u - v) - (pu - pv), pu - pv⟫_ℝ := by
      have hpu : pv - pu = -(pu - pv) := (neg_sub pu pv).symm
      rw [hpu, inner_neg_right] at hsum; linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hneg; linarith
  have hcs : ⟪u - v, pu - pv⟫_ℝ ≤ ‖u - v‖ * ‖pu - pv‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (pu - pv)) with hzero | hpos
  · rw [← hzero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith [sq (‖pu - pv‖)]) hpos

/-- For `0 ≤ u₀`, `vecSat u₀` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_vecSat {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    Continuous (vecSat u₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
  (lipschitzWith_vecSat hu₀).continuous

/-- Saturation disturbance `Δu = R_{u₀}(u) - u` on `EuclideanSpace ℝ (Fin m)`. -/
def satResidual {m : ℕ} (u₀ : ℝ) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  vecSat u₀ u - u

/-- Definitional unfolding of `satResidual`. -/
theorem satResidual_def {m : ℕ} (u₀ : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    satResidual u₀ u = vecSat u₀ u - u := rfl

/-- Inside the closed ball `‖u‖ ≤ u₀`, the saturation disturbance `satResidual u₀ u` vanishes. -/
@[simp, grind =]
theorem satResidual_of_le {m : ℕ} {u₀ : ℝ} {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ u₀) :
    satResidual u₀ u = 0 := by
  rw [satResidual_def, vecSat_of_le hu, sub_self]

/-- Decomposition `vecSat u₀ u = u + satResidual u₀ u`. -/
theorem vecSat_eq_add_satResidual {m : ℕ} (u₀ : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    vecSat u₀ u = u + satResidual u₀ u := by
  rw [satResidual_def]; abel

/-- Exact Euclidean norm of `satResidual u₀ u` for `0 ≤ u₀`. -/
theorem norm_satResidual_eq {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (u : EuclideanSpace ℝ (Fin m)) :
    ‖satResidual u₀ u‖ = max 0 (‖u‖ - u₀) :=
  norm_sub_vecSat_eq hu₀ u

/-- For `0 ≤ u₀`, `satResidual u₀` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_satResidual {m : ℕ} {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    Continuous (satResidual u₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
  (continuous_vecSat hu₀).sub continuous_id

end VectorSaturation

/-! ### 2. Constructive Continuous Lyapunov Solver -/

section LyapunovSolver

/-- Constructive solution `P = infiniteControllabilityGramian A_mᵀ (CFC.sqrt Q)` to
`A_mᵀ * P + P * A_m = -Q`. -/
def solveLyapunov {n : ℕ} (A_m Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.infiniteControllabilityGramian A_mᵀ (CFC.sqrt Q)

/-- Definitional unfolding of `solveLyapunov`. -/
theorem solveLyapunov_def {n : ℕ} (A_m Q : Matrix (Fin n) (Fin n) ℝ) :
    solveLyapunov A_m Q = Matrix.infiniteControllabilityGramian A_mᵀ (CFC.sqrt Q) := rfl

/-- `solveLyapunov A_m Q` is always symmetric. -/
theorem solveLyapunov_isSymm {n : ℕ} (A_m Q : Matrix (Fin n) (Fin n) ℝ) :
    (solveLyapunov A_m Q).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian A_mᵀ (CFC.sqrt Q)

/-- For Hurwitz-stable `A_m` and positive-definite `Q`, `solveLyapunov A_m Q` satisfies
`A_mᵀ * P + P * A_m = -Q`. -/
theorem solveLyapunov_eq {n : ℕ} {A_m Q : Matrix (Fin n) (Fin n) ℝ}
    (hAm : A_m.IsHurwitzStable) (hQ : Q.PosDef) :
    A_mᵀ * solveLyapunov A_m Q + solveLyapunov A_m Q * A_m = -Q := by
  have h1 := hAm.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (CFC.sqrt Q)
  rw [Matrix.transpose_transpose, hQ.posSemidef.sqrt_mul_transpose_sqrt] at h1
  exact h1

/-- For Hurwitz-stable `A_m` and positive-definite `Q`, `solveLyapunov A_m Q` is positive
definite. -/
theorem solveLyapunov_posDef {n : ℕ} {A_m Q : Matrix (Fin n) (Fin n) ℝ}
    (hAm : A_m.IsHurwitzStable) (hQ : Q.PosDef) :
    (solveLyapunov A_m Q).PosDef := by
  refine hAm.transpose.posDef_infiniteControllabilityGramian ?_
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have hv0 : (CFC.sqrt Q)ᵀ *ᵥ v = 0 := by
    have h := hv 0; rwa [pow_zero, Matrix.mul_one] at h
  have hdet_mul : (CFC.sqrt Q).det * (CFC.sqrt Q)ᵀ.det ≠ 0 := by
    rw [← Matrix.det_mul, hQ.posSemidef.sqrt_mul_transpose_sqrt]; exact hQ.det_pos.ne'
  have hdetT : IsUnit (CFC.sqrt Q)ᵀ.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_mul)
  calc v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((CFC.sqrt Q)ᵀ⁻¹ * (CFC.sqrt Q)ᵀ) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdetT]
    _ = (CFC.sqrt Q)ᵀ⁻¹ *ᵥ ((CFC.sqrt Q)ᵀ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv0, Matrix.mulVec_zero]

/-- Combined specification for `solveLyapunov A_m Q`: symmetry, positive definiteness, and the
continuous Lyapunov equation `A_mᵀ * P + P * A_m = -Q`. -/
theorem solveLyapunov_spec {n : ℕ} {A_m Q : Matrix (Fin n) (Fin n) ℝ}
    (hAm : A_m.IsHurwitzStable) (hQ : Q.PosDef) :
    (solveLyapunov A_m Q).IsSymm ∧ (solveLyapunov A_m Q).PosDef ∧
      A_mᵀ * solveLyapunov A_m Q + solveLyapunov A_m Q * A_m = -Q :=
  ⟨solveLyapunov_isSymm A_m Q, solveLyapunov_posDef hAm hQ, solveLyapunov_eq hAm hQ⟩

end LyapunovSolver

/-! ### 3. Full-Column-Rank Moore–Penrose Left Inverse and CBF-QP Safety Filter -/

section MoorePenroseAndCBFQP

/-- Full column rank `B_m.rank = m` implies `(B_mᵀ * B_m).PosDef`. -/
theorem posDef_transpose_mul_self_of_rank_eq {n m : ℕ} {B_m : Matrix (Fin n) (Fin m) ℝ}
    (hBm : B_m.rank = m) : (B_mᵀ * B_m).PosDef := by
  have hinj : Function.Injective B_m.mulVec := by
    have hker : LinearMap.ker B_m.mulVecLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      have hsum := LinearMap.finrank_range_add_finrank_ker B_m.mulVecLin
      have hrange : Module.finrank ℝ (LinearMap.range B_m.mulVecLin) = m := hBm
      have hdom : Module.finrank ℝ (Fin m → ℝ) = m := by simp
      omega
    intro x y hxy
    have hsub : B_m *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hmem : x - y ∈ LinearMap.ker B_m.mulVecLin := hsub
    rw [hker, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self B_m hinj

private lemma isUnit_transpose_mul_self_of_rank_eq {n m : ℕ} {B_m : Matrix (Fin n) (Fin m) ℝ}
    (hBm : B_m.rank = m) : IsUnit (B_mᵀ * B_m) :=
  (posDef_transpose_mul_self_of_rank_eq hBm).isUnit

/-- Left Moore–Penrose pseudoinverse `B_m⁺ = (B_mᵀ * B_m)⁻¹ * B_mᵀ` for full-column-rank `B_m`. -/
def leftMoorePenrose {n m : ℕ} (B_m : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (B_mᵀ * B_m)⁻¹ * B_mᵀ

/-- Definitional unfolding of `leftMoorePenrose`. -/
theorem leftMoorePenrose_def {n m : ℕ} (B_m : Matrix (Fin n) (Fin m) ℝ) :
    leftMoorePenrose B_m = (B_mᵀ * B_m)⁻¹ * B_mᵀ := rfl

/-- Left-inverse identity `leftMoorePenrose B_m * B_m = 1` when `B_m` has full column rank `m`. -/
theorem leftMoorePenrose_mul_self {n m : ℕ} {B_m : Matrix (Fin n) (Fin m) ℝ}
    (hBm : B_m.rank = m) : leftMoorePenrose B_m * B_m = 1 := by
  have hdet : IsUnit (B_mᵀ * B_m).det :=
    isUnit_iff_ne_zero.mpr (posDef_transpose_mul_self_of_rank_eq hBm).det_pos.ne'
  rw [leftMoorePenrose_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Nominal feedforward-feedback reference input `r^* = B_m⁺ (ẋ_d - A_m x_d)`. -/
def nominalRefInput {n m : ℕ} (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_d x_d_dot : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (leftMoorePenrose B_m).toEuclideanLin (x_d_dot - A_m.toEuclideanLin x_d)

/-- Definitional unfolding of `nominalRefInput`. -/
theorem nominalRefInput_def {n m : ℕ} (A_m : Matrix (Fin n) (Fin n) ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) (x_d x_d_dot : EuclideanSpace ℝ (Fin n)) :
    nominalRefInput A_m B_m x_d x_d_dot =
      (leftMoorePenrose B_m).toEuclideanLin (x_d_dot - A_m.toEuclideanLin x_d) := rfl

/-- When `ẋ_d - A_m x_d` lies in the column space of a full-column-rank `B_m`, `nominalRefInput`
achieves exact reference matching `A_m x_d + B_m r^* = ẋ_d`. -/
theorem add_toEuclideanLin_nominalRefInput {n m : ℕ} {A_m : Matrix (Fin n) (Fin n) ℝ}
    {B_m : Matrix (Fin n) (Fin m) ℝ} (hBm : B_m.rank = m)
    (x_d x_d_dot : EuclideanSpace ℝ (Fin n))
    (hrange : ∃ r₀ : EuclideanSpace ℝ (Fin m),
      A_m.toEuclideanLin x_d + B_m.toEuclideanLin r₀ = x_d_dot) :
    A_m.toEuclideanLin x_d + B_m.toEuclideanLin (nominalRefInput A_m B_m x_d x_d_dot) =
      x_d_dot := by
  obtain ⟨r₀, hr₀⟩ := hrange
  have hdiff : x_d_dot - A_m.toEuclideanLin x_d = B_m.toEuclideanLin r₀ := by
    rw [← hr₀, add_sub_cancel_left]
  have hmp : nominalRefInput A_m B_m x_d x_d_dot = r₀ := by
    rw [nominalRefInput_def, hdiff]; ext i
    change ((leftMoorePenrose B_m) *ᵥ (B_m *ᵥ r₀.ofLp)) i = r₀.ofLp i
    rw [Matrix.mulVec_mulVec, leftMoorePenrose_mul_self hBm, Matrix.one_mulVec]
  rw [hmp, hr₀]

/-- Row vector `L_{B_m} h(x_m)` representing the directional derivative of `h` at `x_m` along the
columns of `B_m`. -/
def cbfLieRow {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) : Fin m → ℝ :=
  fun j ↦ dh (B_m.toEuclideanLin (EuclideanSpace.single j 1))

/-- Definitional unfolding of `cbfLieRow`. -/
theorem cbfLieRow_def {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) :
    cbfLieRow dh B_m = fun j ↦ dh (B_m.toEuclideanLin (EuclideanSpace.single j 1)) := rfl

private lemma apply_toEuclideanLin_eq_dotProduct_cbfLieRow {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    dh (B_m.toEuclideanLin r) = cbfLieRow dh B_m ⬝ᵥ r.ofLp := by
  have hr : r = ∑ j : Fin m, r.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hr, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, cbfLieRow_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `1 × m` Jacobian matrix `J` for the CBF-QP linear inequality `0 ≤ c + J *ᵥ r`. -/
def cbfConstraintMat {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (B_m : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin 1) (Fin m) ℝ :=
  Matrix.of fun _ j ↦ cbfLieRow dh B_m j

/-- Constant offset `c` for the affine CBF-QP linear inequality
`-α_h + Δ ≤ dh (v_drift + B_m r)`. -/
def affineCbfConstraintRhs {n : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (α_h Δ : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ dh v_drift + α_h - Δ

/-- Quadratic objective `Optimization.qpObj (2 • 1) (-2 • r_star.ofLp) r.ofLp` representing
`‖r - r_star‖ ^ 2 - ‖r_star‖ ^ 2`. -/
def cbfQPObj {m : ℕ} (r_star r : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Optimization.qpObj ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) ((-2 : ℝ) • r_star.ofLp) r.ofLp

/-- Definitional unfolding of `cbfQPObj`. -/
theorem cbfQPObj_def {m : ℕ} (r_star r : EuclideanSpace ℝ (Fin m)) :
    cbfQPObj r_star r =
      Optimization.qpObj ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-2 : ℝ) • r_star.ofLp) r.ofLp := rfl

/-- Exact identity `‖r - r_star‖ ^ 2 = ‖r_star‖ ^ 2 + cbfQPObj r_star r`. -/
theorem norm_sub_sq_eq_cbfQPObj {m : ℕ} (r_star r : EuclideanSpace ℝ (Fin m)) :
    ‖r - r_star‖ ^ 2 = ‖r_star‖ ^ 2 + cbfQPObj r_star r := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    cbfQPObj_def, Optimization.qpObj_def]
  have h1 : ((-2 : ℝ) • r_star.ofLp) ⬝ᵥ r.ofLp = -2 * ⟪r, r_star⟫_ℝ := by
    rw [smul_dotProduct, smul_eq_mul, real_inner_comm]
    congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : r.ofLp ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ r.ofLp) = 2 * ‖r‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    congr 1; simp [dotProduct, sq]
  rw [h1, h2, real_inner_comm r_star r]; ring

/-- Primal feasibility predicate for an affine-drift CBF-QP safety filter
`-α_h + Δ ≤ dh (v_drift + B_m r)`, unifying the open-loop and calibrated closed-loop filters. -/
def IsAffineCBFQPFeasible {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (α_h Δ : ℝ) (r : EuclideanSpace ℝ (Fin m)) : Prop :=
  -α_h + Δ ≤ dh (v_drift + B_m.toEuclideanLin r)

/-- Definitional unfolding of `IsAffineCBFQPFeasible`. -/
theorem isAffineCBFQPFeasible_def {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (α_h Δ : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r =
      (-α_h + Δ ≤ dh (v_drift + B_m.toEuclideanLin r)) := rfl

/-- Characterization of `IsAffineCBFQPFeasible`. -/
@[simp, grind =]
theorem isAffineCBFQPFeasible_iff {n m : ℕ} {dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {v_drift : EuclideanSpace ℝ (Fin n)} {B_m : Matrix (Fin n) (Fin m) ℝ}
    {α_h Δ : ℝ} {r : EuclideanSpace ℝ (Fin m)} :
    IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r ↔
      -α_h + Δ ≤ dh (v_drift + B_m.toEuclideanLin r) := Iff.rfl

/-- Equivalence between `IsAffineCBFQPFeasible` and `Optimization.IsQPFeasible`. -/
theorem isAffineCBFQPFeasible_iff_isQPFeasible {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v_drift : EuclideanSpace ℝ (Fin n))
    (B_m : Matrix (Fin n) (Fin m) ℝ) (α_h Δ : ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r ↔
      Optimization.IsQPFeasible (-cbfConstraintMat dh B_m)
        (affineCbfConstraintRhs dh v_drift α_h Δ) r.ofLp := by
  rw [isAffineCBFQPFeasible_iff, Optimization.isQPFeasible_neg_iff, map_add,
    apply_toEuclideanLin_eq_dotProduct_cbfLieRow dh B_m r]
  constructor
  · intro hle i; rw [Subsingleton.elim i 0]
    change 0 ≤ (dh v_drift + α_h - Δ) + (cbfLieRow dh B_m ⬝ᵥ r.ofLp); linarith
  · intro h0; have h00 := h0 0
    change 0 ≤ (dh v_drift + α_h - Δ) + (cbfLieRow dh B_m ⬝ᵥ r.ofLp) at h00; linarith

/-- Primal optimality predicate for the general affine-drift CBF-QP safety filter. -/
def IsAffineCBFQPPrimalOpt {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (r_star : EuclideanSpace ℝ (Fin m)) (α_h Δ : ℝ)
    (r_s : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r_s ∧
    ∀ r : EuclideanSpace ℝ (Fin m), IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r →
      ‖r_s - r_star‖ ^ 2 ≤ ‖r - r_star‖ ^ 2

/-- Definitional unfolding of `IsAffineCBFQPPrimalOpt`. -/
theorem isAffineCBFQPPrimalOpt_def {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (r_star : EuclideanSpace ℝ (Fin m)) (α_h Δ : ℝ)
    (r_s : EuclideanSpace ℝ (Fin m)) :
    IsAffineCBFQPPrimalOpt dh v_drift B_m r_star α_h Δ r_s =
      (IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r_s ∧
        ∀ r : EuclideanSpace ℝ (Fin m), IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r →
          ‖r_s - r_star‖ ^ 2 ≤ ‖r - r_star‖ ^ 2) := rfl

/-- Equivalence between `IsAffineCBFQPPrimalOpt` and Euclidean norm minimization. -/
theorem isAffineCBFQPPrimalOpt_iff_norm_le {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v_drift : EuclideanSpace ℝ (Fin n))
    (B_m : Matrix (Fin n) (Fin m) ℝ) (r_star : EuclideanSpace ℝ (Fin m))
    (α_h Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsAffineCBFQPPrimalOpt dh v_drift B_m r_star α_h Δ r_s ↔
      IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r_s ∧
        ∀ r : EuclideanSpace ℝ (Fin m), IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r →
          ‖r_s - r_star‖ ≤ ‖r - r_star‖ := by
  rw [isAffineCBFQPPrimalOpt_def]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Equivalence between `IsAffineCBFQPPrimalOpt` and `Optimization.IsQPPrimalOpt`. -/
theorem isAffineCBFQPPrimalOpt_iff_isQPPrimalOpt {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v_drift : EuclideanSpace ℝ (Fin n))
    (B_m : Matrix (Fin n) (Fin m) ℝ) (r_star : EuclideanSpace ℝ (Fin m))
    (α_h Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsAffineCBFQPPrimalOpt dh v_drift B_m r_star α_h Δ r_s ↔
      Optimization.IsQPPrimalOpt ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-2 : ℝ) • r_star.ofLp) (-cbfConstraintMat dh B_m)
        (affineCbfConstraintRhs dh v_drift α_h Δ) r_s.ofLp := by
  rw [isAffineCBFQPPrimalOpt_def, Optimization.isQPPrimalOpt_iff,
    ← isAffineCBFQPFeasible_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun hmin q hq ↦ ?_, fun hmin r hr ↦ ?_⟩
  · have hle := hmin (WithLp.toLp 2 q)
      ((isAffineCBFQPFeasible_iff_isQPFeasible dh v_drift B_m α_h Δ (WithLp.toLp 2 q)).mpr hq)
    rw [norm_sub_sq_eq_cbfQPObj, norm_sub_sq_eq_cbfQPObj] at hle
    exact le_of_add_le_add_left hle
  · have hle := hmin r.ofLp
      ((isAffineCBFQPFeasible_iff_isQPFeasible dh v_drift B_m α_h Δ r).mp hr)
    rw [norm_sub_sq_eq_cbfQPObj, norm_sub_sq_eq_cbfQPObj]
    exact add_le_add_right hle _

/-- First-order Karush–Kuhn–Tucker optimality conditions for the affine-drift CBF-QP safety
filter with Lagrange multiplier `lam : ℝ`. -/
def IsAffineCBFQPKKT {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (r_star : EuclideanSpace ℝ (Fin m)) (α_h Δ : ℝ)
    (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : Prop :=
  (∀ j : Fin m, r_s.ofLp j - r_star.ofLp j - cbfLieRow dh B_m j * lam = 0) ∧
    0 ≤ lam ∧
    lam * (-dh v_drift - cbfLieRow dh B_m ⬝ᵥ r_s.ofLp - α_h + Δ) = 0 ∧
    -dh v_drift - cbfLieRow dh B_m ⬝ᵥ r_s.ofLp - α_h + Δ ≤ 0

/-- Definitional unfolding of `IsAffineCBFQPKKT`. -/
theorem isAffineCBFQPKKT_def {n m : ℕ} (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v_drift : EuclideanSpace ℝ (Fin n)) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (r_star : EuclideanSpace ℝ (Fin m)) (α_h Δ : ℝ)
    (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    IsAffineCBFQPKKT dh v_drift B_m r_star α_h Δ r_s lam =
      ((∀ j : Fin m, r_s.ofLp j - r_star.ofLp j - cbfLieRow dh B_m j * lam = 0) ∧
        0 ≤ lam ∧
        lam * (-dh v_drift - cbfLieRow dh B_m ⬝ᵥ r_s.ofLp - α_h + Δ) = 0 ∧
        -dh v_drift - cbfLieRow dh B_m ⬝ᵥ r_s.ofLp - α_h + Δ ≤ 0) := rfl

/-- Equivalence between `IsAffineCBFQPKKT` (with multiplier `lam`) and `Optimization.IsQPKKT`
(with multiplier `fun _ ↦ 2 * lam`). -/
theorem isAffineCBFQPKKT_iff_isQPKKT {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v_drift : EuclideanSpace ℝ (Fin n))
    (B_m : Matrix (Fin n) (Fin m) ℝ) (r_star : EuclideanSpace ℝ (Fin m))
    (α_h Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    IsAffineCBFQPKKT dh v_drift B_m r_star α_h Δ r_s lam ↔
      Optimization.IsQPKKT ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((-2 : ℝ) • r_star.ofLp) (-cbfConstraintMat dh B_m)
        (affineCbfConstraintRhs dh v_drift α_h Δ) r_s.ofLp
        (fun _ : Fin 1 ↦ 2 * lam) := by
  rw [isAffineCBFQPKKT_def, Optimization.isQPKKT_neg_iff]
  have hc_val : (affineCbfConstraintRhs dh v_drift α_h Δ 0 +
      (cbfConstraintMat dh B_m *ᵥ r_s.ofLp) 0) =
      -(-dh v_drift - cbfLieRow dh B_m ⬝ᵥ r_s.ofLp - α_h + Δ) := by
    change (dh v_drift + α_h - Δ) + (cbfLieRow dh B_m ⬝ᵥ r_s.ofLp) = _; ring
  have hstat_iff : (∀ j : Fin m, r_s.ofLp j - r_star.ofLp j - cbfLieRow dh B_m j * lam = 0) ↔
      (-2 : ℝ) • r_star.ofLp + ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ r_s.ofLp -
        (cbfConstraintMat dh B_m)ᵀ *ᵥ (fun _ : Fin 1 ↦ 2 * lam) = 0 := by
    rw [funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hj : ((-2 : ℝ) • r_star.ofLp + ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ r_s.ofLp -
        (cbfConstraintMat dh B_m)ᵀ *ᵥ (fun _ : Fin 1 ↦ 2 * lam)) j =
        2 * (r_s.ofLp j - r_star.ofLp j - cbfLieRow dh B_m j * lam) := by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
        cbfConstraintMat, Matrix.of_apply]; ring
    rw [hj, Pi.zero_apply]
    exact ⟨fun h0 ↦ by rw [h0, mul_zero], fun h0 ↦ (mul_eq_zero.mp h0).resolve_left two_ne_zero⟩
  constructor
  · rintro ⟨hstat, hlam, hcomp, hfeas⟩
    refine ⟨fun i ↦ ?_, fun _ ↦ by linarith, fun i ↦ ?_, hstat_iff.mp hstat⟩
    · rw [Subsingleton.elim i 0, hc_val]; linarith
    · rw [Subsingleton.elim i 0, hc_val]; linear_combination -2 * hcomp
  · rintro ⟨hfeas, hlam, hcomp, hstat⟩
    have hfeas0 := hfeas 0; rw [hc_val] at hfeas0
    have hlam0 := hlam 0
    have hcomp0 := hcomp 0; rw [hc_val] at hcomp0
    refine ⟨hstat_iff.mpr hstat, by linarith, ?_, by linarith⟩
    have h2 : 2 * (lam * (-dh v_drift - cbfLieRow dh B_m ⬝ᵥ r_s.ofLp - α_h + Δ)) = 0 := by
      linear_combination -hcomp0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Exact KKT characterization of affine-drift CBF-QP primal optimality. -/
theorem isAffineCBFQPPrimalOpt_iff_exists_isAffineCBFQPKKT {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v_drift : EuclideanSpace ℝ (Fin n))
    (B_m : Matrix (Fin n) (Fin m) ℝ) (r_star : EuclideanSpace ℝ (Fin m))
    (α_h Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsAffineCBFQPPrimalOpt dh v_drift B_m r_star α_h Δ r_s ↔
      ∃ lam : ℝ, IsAffineCBFQPKKT dh v_drift B_m r_star α_h Δ r_s lam := by
  have hH_psd : ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)
  rw [isAffineCBFQPPrimalOpt_iff_isQPPrimalOpt,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT hH_psd]
  refine ⟨fun ⟨lam_vec, hkkt⟩ ↦ ?_, fun ⟨lam, hkkt⟩ ↦ ?_⟩
  · refine ⟨lam_vec 0 / 2,
      (isAffineCBFQPKKT_iff_isQPKKT dh v_drift B_m r_star α_h Δ r_s _).mpr ?_⟩
    have heq : (fun _ : Fin 1 ↦ 2 * (lam_vec 0 / 2)) = lam_vec := by
      ext i; rw [Subsingleton.elim i 0]; ring
    rwa [heq]
  · exact ⟨fun _ ↦ 2 * lam,
      (isAffineCBFQPKKT_iff_isQPKKT dh v_drift B_m r_star α_h Δ r_s lam).mp hkkt⟩

/-- Existence and uniqueness of the affine-drift CBF-QP safety filter solution whenever feasible. -/
theorem existsUnique_affineCbfQP_of_feasible {n m : ℕ}
    (dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v_drift : EuclideanSpace ℝ (Fin n))
    (B_m : Matrix (Fin n) (Fin m) ℝ) (r_star : EuclideanSpace ℝ (Fin m))
    (α_h Δ : ℝ)
    (hfeas : ∃ r₀ : EuclideanSpace ℝ (Fin m), IsAffineCBFQPFeasible dh v_drift B_m α_h Δ r₀) :
    ∃! r_s : EuclideanSpace ℝ (Fin m), IsAffineCBFQPPrimalOpt dh v_drift B_m r_star α_h Δ r_s := by
  have hH_posDef : ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  obtain ⟨r₀, hr₀⟩ := hfeas
  obtain ⟨p_s, hp_s, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef hH_posDef
    ((-2 : ℝ) • r_star.ofLp) (-cbfConstraintMat dh B_m)
    (affineCbfConstraintRhs dh v_drift α_h Δ)
    ⟨r₀.ofLp, (isAffineCBFQPFeasible_iff_isQPFeasible dh v_drift B_m α_h Δ r₀).mp hr₀⟩
  refine ⟨WithLp.toLp 2 p_s,
    (isAffineCBFQPPrimalOpt_iff_isQPPrimalOpt dh v_drift B_m r_star α_h Δ _).mpr hp_s,
    fun r hr ↦ ?_⟩
  have heq : r.ofLp = p_s :=
    huniq r.ofLp ((isAffineCBFQPPrimalOpt_iff_isQPPrimalOpt dh v_drift B_m r_star α_h Δ r).mp hr)
  ext i; exact congrFun heq i

/-- Any affine-drift CBF-QP optimal solution enforces the ZCBF inequality. -/
theorem zcbf_ineq_of_isAffineCBFQPPrimalOpt {n m : ℕ}
    {dh : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {v_drift : EuclideanSpace ℝ (Fin n)}
    {B_m : Matrix (Fin n) (Fin m) ℝ} {r_star : EuclideanSpace ℝ (Fin m)}
    {α_h Δ : ℝ} {r_s : EuclideanSpace ℝ (Fin m)}
    (hopt : IsAffineCBFQPPrimalOpt dh v_drift B_m r_star α_h Δ r_s) :
    -α_h + Δ ≤ dh (v_drift + B_m.toEuclideanLin r_s) :=
  hopt.1

/-- Primal feasibility predicate for the open-loop reference model CBF-QP safety filter. -/
def IsCBFQPFeasible {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (α : ℝ → ℝ) (Δ : ℝ)
    (r : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAffineCBFQPFeasible (fderiv ℝ h x_m) (A_m.toEuclideanLin x_m) B_m (α (h x_m)) Δ r

/-- Definitional unfolding of `IsCBFQPFeasible`. -/
theorem isCBFQPFeasible_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (α : ℝ → ℝ) (Δ : ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    IsCBFQPFeasible h A_m B_m x_m α Δ r =
      (-α (h x_m) + Δ ≤ fderiv ℝ h x_m (A_m.toEuclideanLin x_m + B_m.toEuclideanLin r)) := rfl

/-- Characterization of `IsCBFQPFeasible`. -/
@[simp, grind =]
theorem isCBFQPFeasible_iff {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A_m : Matrix (Fin n) (Fin n) ℝ} {B_m : Matrix (Fin n) (Fin m) ℝ}
    {x_m : EuclideanSpace ℝ (Fin n)} {α : ℝ → ℝ} {Δ : ℝ}
    {r : EuclideanSpace ℝ (Fin m)} :
    IsCBFQPFeasible h A_m B_m x_m α Δ r ↔
      -α (h x_m) + Δ ≤ fderiv ℝ h x_m (A_m.toEuclideanLin x_m + B_m.toEuclideanLin r) := Iff.rfl

/-- Primal optimality predicate for the open-loop reference model CBF-QP safety filter. -/
def IsCBFQPPrimalOpt {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAffineCBFQPPrimalOpt (fderiv ℝ h x_m) (A_m.toEuclideanLin x_m) B_m r_star (α (h x_m)) Δ r_s

/-- Definitional unfolding of `IsCBFQPPrimalOpt`. -/
theorem isCBFQPPrimalOpt_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s =
      (IsCBFQPFeasible h A_m B_m x_m α Δ r_s ∧
        ∀ r : EuclideanSpace ℝ (Fin m), IsCBFQPFeasible h A_m B_m x_m α Δ r →
          ‖r_s - r_star‖ ^ 2 ≤ ‖r - r_star‖ ^ 2) := rfl

/-- Equivalence between `IsCBFQPPrimalOpt` and Euclidean norm minimization
`‖r_s - r_star‖ ≤ ‖r - r_star‖`. -/
theorem isCBFQPPrimalOpt_iff_norm_le {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s ↔
      IsCBFQPFeasible h A_m B_m x_m α Δ r_s ∧
        ∀ r : EuclideanSpace ℝ (Fin m), IsCBFQPFeasible h A_m B_m x_m α Δ r →
          ‖r_s - r_star‖ ≤ ‖r - r_star‖ :=
  isAffineCBFQPPrimalOpt_iff_norm_le (fderiv ℝ h x_m) (A_m.toEuclideanLin x_m) B_m r_star
    (α (h x_m)) Δ r_s

/-- First-order Karush–Kuhn–Tucker optimality conditions for the open-loop CBF-QP safety
filter. -/
def IsCBFQPKKT {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : Prop :=
  IsAffineCBFQPKKT (fderiv ℝ h x_m) (A_m.toEuclideanLin x_m) B_m r_star (α (h x_m)) Δ r_s lam

/-- Definitional unfolding of `IsCBFQPKKT`. -/
theorem isCBFQPKKT_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    IsCBFQPKKT h A_m B_m x_m r_star α Δ r_s lam =
      ((∀ j : Fin m, r_s.ofLp j - r_star.ofLp j - cbfLieRow (fderiv ℝ h x_m) B_m j * lam = 0) ∧
        0 ≤ lam ∧
        lam * (-fderiv ℝ h x_m (A_m.toEuclideanLin x_m) -
          cbfLieRow (fderiv ℝ h x_m) B_m ⬝ᵥ r_s.ofLp - α (h x_m) + Δ) = 0 ∧
        -fderiv ℝ h x_m (A_m.toEuclideanLin x_m) -
          cbfLieRow (fderiv ℝ h x_m) B_m ⬝ᵥ r_s.ofLp - α (h x_m) + Δ ≤ 0) := rfl

/-- Exact KKT characterization of open-loop CBF-QP primal optimality. -/
theorem isCBFQPPrimalOpt_iff_exists_isCBFQPKKT {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ) (r_s : EuclideanSpace ℝ (Fin m)) :
    IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s ↔
      ∃ lam : ℝ, IsCBFQPKKT h A_m B_m x_m r_star α Δ r_s lam :=
  isAffineCBFQPPrimalOpt_iff_exists_isAffineCBFQPKKT (fderiv ℝ h x_m) (A_m.toEuclideanLin x_m) B_m
    r_star (α (h x_m)) Δ r_s

/-- Existence and uniqueness of the open-loop CBF-QP safety filter solution `r_s` whenever
feasible. -/
theorem existsUnique_cbfQP_of_feasible {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_m : Matrix (Fin n) (Fin n) ℝ) (B_m : Matrix (Fin n) (Fin m) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n)) (r_star : EuclideanSpace ℝ (Fin m))
    (α : ℝ → ℝ) (Δ : ℝ)
    (hfeas : ∃ r₀ : EuclideanSpace ℝ (Fin m), IsCBFQPFeasible h A_m B_m x_m α Δ r₀) :
    ∃! r_s : EuclideanSpace ℝ (Fin m), IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s :=
  existsUnique_affineCbfQP_of_feasible (fderiv ℝ h x_m) (A_m.toEuclideanLin x_m) B_m r_star
    (α (h x_m)) Δ hfeas

/-- Any open-loop CBF-QP optimal solution `r_s` enforces the ZCBF inequality along the reference
model. -/
theorem zcbf_ineq_of_isCBFQPPrimalOpt {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A_m : Matrix (Fin n) (Fin n) ℝ} {B_m : Matrix (Fin n) (Fin m) ℝ}
    {x_m : EuclideanSpace ℝ (Fin n)} {r_star : EuclideanSpace ℝ (Fin m)}
    {α : ℝ → ℝ} {Δ : ℝ} {r_s : EuclideanSpace ℝ (Fin m)}
    (hopt : IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s) :
    -α (h x_m) + Δ ≤ fderiv ℝ h x_m (A_m.toEuclideanLin x_m + B_m.toEuclideanLin r_s) :=
  hopt.1

/-- Active CBF-QP benchmark witness on `ℝ²` (`m = 1`): nominal command `r^* = !₂[-2]` violates
the ZCBF condition on the boundary `h(x_m) = x_{m,0} = 0`, while the unique optimal filter output
`r_s = !₂[1]` satisfies KKT with positive multiplier `λ = 3` and enforces the ZCBF inequality with
equality. -/
theorem exists_cbfQP_active_witness_fin2 :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let A_m : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let B_m : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let x_m : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let r_star : EuclideanSpace ℝ (Fin 1) := !₂[-2]
    let α : ℝ → ℝ := fun s ↦ s
    let Δ : ℝ := 1
    ¬ IsCBFQPFeasible h A_m B_m x_m α Δ r_star ∧
      ∃ r_s : EuclideanSpace ℝ (Fin 1),
        r_s = !₂[1] ∧
        IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s ∧
        IsCBFQPKKT h A_m B_m x_m r_star α Δ r_s 3 ∧
        (∀ r : EuclideanSpace ℝ (Fin 1),
          IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r → r = r_s) := by
  dsimp only
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hh_eq : h = proj₀ := rfl
  let A_m : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
  let B_m : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let x_m : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let r_star : EuclideanSpace ℝ (Fin 1) := !₂[-2]
  let α : ℝ → ℝ := fun s ↦ s
  let Δ : ℝ := 1
  have hfderiv : fderiv ℝ h x_m = proj₀ := by rw [hh_eq]; exact proj₀.fderiv
  have hAm_xm : (A_m.toEuclideanLin x_m) 0 = 0 := by
    simp [A_m, x_m, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hBm_single : (B_m.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))) 0 = 1 := by
    simp [B_m, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hBm_rstar : (B_m.toEuclideanLin r_star) 0 = -2 := by
    simp [B_m, r_star, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hnot_feas : ¬ IsCBFQPFeasible h A_m B_m x_m α Δ r_star := by
    rw [isCBFQPFeasible_iff, hfderiv, map_add]
    change ¬ (-x_m 0 + Δ ≤ (A_m.toEuclideanLin x_m) 0 + (B_m.toEuclideanLin r_star) 0)
    rw [hAm_xm, hBm_rstar]
    have hx0 : x_m 0 = 0 := rfl
    rw [hx0]; dsimp only [Δ]; norm_num
  let r_s : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hkkt : IsCBFQPKKT h A_m B_m x_m r_star α Δ r_s 3 := by
    rw [isCBFQPKKT_def]
    have hlie : cbfLieRow (fderiv ℝ h x_m) B_m 0 = 1 := by
      rw [cbfLieRow_def, hfderiv]; exact hBm_single
    have hdh_Ax : fderiv ℝ h x_m (A_m.toEuclideanLin x_m) = 0 := by rw [hfderiv]; exact hAm_xm
    have hdot : cbfLieRow (fderiv ℝ h x_m) B_m ⬝ᵥ r_s.ofLp = 1 := by simp [dotProduct, hlie, r_s]
    have hx0 : α (h x_m) = 0 := rfl
    refine ⟨fun j ↦ ?_, by norm_num, ?_, ?_⟩
    · rw [Subsingleton.elim j 0, hlie]; change (1 : ℝ) - (-2) - 1 * 3 = 0; norm_num
    · rw [hdh_Ax, hdot, hx0]; dsimp only [Δ]; norm_num
    · rw [hdh_Ax, hdot, hx0]; dsimp only [Δ]; norm_num
  have hopt : IsCBFQPPrimalOpt h A_m B_m x_m r_star α Δ r_s :=
    (isCBFQPPrimalOpt_iff_exists_isCBFQPKKT h A_m B_m x_m r_star α Δ r_s).mpr ⟨3, hkkt⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_cbfQP_of_feasible h A_m B_m x_m r_star α Δ ⟨r_s, hopt.1⟩
  refine ⟨hnot_feas, r_s, rfl, hopt, hkkt, fun r hr ↦ ?_⟩
  exact (huniq r hr).trans (huniq r_s hopt).symm

end MoorePenroseAndCBFQP

end Papers.arxiv_2309_05533

end
