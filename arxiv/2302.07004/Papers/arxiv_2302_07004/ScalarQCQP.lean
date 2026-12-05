module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola, "On
   global solvability of a class of possibly nonconvex QCQP problems in Hilbert spaces",
   arXiv:2302.07004 (v1), https://arxiv.org/abs/2302.07004. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2302_07004.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2302_07004.GeneralQCQP
import Papers.arxiv_2302_07004.ScalarConvexity

/-!
# Global Minima Characterization for Scalar and Weighted-Scalar QCQP Problems

This module formalizes the Fritz-John and Karush-Kuhn-Tucker (KKT) characterizations of global
minima for possibly nonconvex scalar and weighted-scalar quadratically constrained quadratic
programming (QCQP) problems on real Hilbert spaces from Section 4 of Bednarczuk and Bruccola
(`arXiv:2302.07004v1`) under standard Lean axioms, together with concrete intended-domain
witnesses on both infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ and finite-dimensional
$\mathbb{R}^3$.

First, for scalar QCQP problems `S : ScalarQCQPProblem H m`, we establish the equivalence between
the explicit scalar KKT multiplier conditions (`ScalarQCQPProblem.IsScalarKKTMultiplier`,
`ScalarQCQPProblem.IsScalarKKTPoint`) and the operator-level KKT conditions on `S.toQCQP`
(`ScalarQCQPProblem.isScalarKKTMultiplier_iff_isKKTMultiplier`,
`ScalarQCQPProblem.isScalarKKTPoint_iff_isKKTPoint`), as well as unconditional sufficiency of the
scalar KKT conditions on arbitrary Hilbert spaces
(`ScalarQCQPProblem.isGlobalMin_of_isScalarKKTPoint`).

Second, combining convexity of the generalized image set `Ω₀` under `S.RankCondition` with the
general QCQP optimality theory, we derive necessity of the Fritz-John conditions
(`ScalarQCQPProblem.isFritzJohnPoint_of_isGlobalMin`), necessity and equivalence of the scalar KKT
conditions under Slater's condition (`ScalarQCQPProblem.isScalarKKTPoint_of_isGlobalMin`,
`ScalarQCQPProblem.isGlobalMin_iff_isScalarKKTPoint`,
`ScalarQCQPProblem.exists_isGlobalMin_and_isScalarKKTPoint`), and automatic nontriviality `γ ≠ 0`
of scalar KKT multipliers when the objective quadratic coefficient is negative
(`ScalarQCQPProblem.ne_zero_of_isScalarKKTMultiplier_of_quadCoeffObj_neg`). We also construct a
three-dimensional counterexample (`exists_sqcqp_globalMin_violating_literal_kkt2_stationarity`)
satisfying all hypotheses of the scalar global optimality theorem whose unique global minimizer
violates the unscaled stationarity formula literally printed in `\eqref{kkt2}` `(i)`.

Third, for weighted-scalar QCQP problems `W : WeightedScalarQCQPProblem H m` whose base self-adjoint
operator defines a positive definite quadratic form, we introduce explicit weighted KKT multiplier
predicates (`WeightedScalarQCQPProblem.IsWeightedKKTMultiplier`,
`WeightedScalarQCQPProblem.IsWeightedKKTPoint`) and prove the corresponding Fritz-John necessity and
weighted KKT global optimality characterizations
(`WeightedScalarQCQPProblem.isFritzJohnPoint_of_isGlobalMin`,
`WeightedScalarQCQPProblem.isWeightedKKTMultiplier_iff_isKKTMultiplier`,
`WeightedScalarQCQPProblem.isGlobalMin_iff_isWeightedKKTPoint`,
`WeightedScalarQCQPProblem.exists_isGlobalMin_and_isWeightedKKTPoint`).

Finally, we construct joint non-vacuity witnesses for genuinely nonconvex problems in both regimes:
an infinite-dimensional nonconvex scalar QCQP on `lp (fun _ : ℕ ↦ ℝ) 2` with an active quadratic
constraint and an inactive linear constraint
(`not_finiteDimensional_lp_nat_two`, `exists_infiniteDim_nonconvex_sqcqp_globalMin_and_kkt`), a
finite-dimensional nonconvex scalar QCQP on `EuclideanSpace ℝ (Fin 3)` satisfying the submaximal
span dimension bound (`exists_finiteDim_nonconvex_sqcqp_globalMin_and_kkt`), and a non-identity
weighted-scalar nonconvex QCQP on `EuclideanSpace ℝ (Fin 3)`
(`exists_weighted_nonconvex_sqcqp_globalMin_and_kkt`).

## Main declarations

* Scalar KKT equivalence and sufficiency:
  `ScalarQCQPProblem.isKKTMultiplier_of_isScalarKKTMultiplier`,
  `ScalarQCQPProblem.isScalarKKTMultiplier_iff_isKKTMultiplier`,
  `ScalarQCQPProblem.isScalarKKTPoint_iff_isKKTPoint`,
  `ScalarQCQPProblem.isGlobalMin_of_isScalarKKTPoint`.
* Global optimality characterization for `(S-QCQP)`:
  `ScalarQCQPProblem.isFritzJohnPoint_of_isGlobalMin`,
  `ScalarQCQPProblem.isScalarKKTPoint_of_isGlobalMin`,
  `ScalarQCQPProblem.isGlobalMin_iff_isScalarKKTPoint`,
  `ScalarQCQPProblem.exists_isGlobalMin_and_isScalarKKTPoint`,
  `ScalarQCQPProblem.ne_zero_of_isScalarKKTMultiplier_of_quadCoeffObj_neg`.
* Counterexample to the literal printed stationarity equation in `\eqref{kkt2}` `(i)`:
  `exists_sqcqp_globalMin_violating_literal_kkt2_stationarity`.
* Weighted-scalar KKT predicates and global optimality characterization:
  `isNonnegQuadForm_smul_iff_of_isPosDefQuadForm`,
  `WeightedScalarQCQPProblem.gradient_toQCQP_lagrangian`,
  `WeightedScalarQCQPProblem.IsWeightedKKTMultiplier`,
  `WeightedScalarQCQPProblem.isWeightedKKTMultiplier_def`,
  `WeightedScalarQCQPProblem.isWeightedKKTMultiplier_iff`,
  `WeightedScalarQCQPProblem.IsWeightedKKTPoint`,
  `WeightedScalarQCQPProblem.isWeightedKKTPoint_def`,
  `WeightedScalarQCQPProblem.isWeightedKKTPoint_iff`,
  `WeightedScalarQCQPProblem.isKKTMultiplier_of_isWeightedKKTMultiplier`,
  `WeightedScalarQCQPProblem.isWeightedKKTMultiplier_iff_isKKTMultiplier`,
  `WeightedScalarQCQPProblem.isWeightedKKTPoint_iff_isKKTPoint`,
  `WeightedScalarQCQPProblem.isGlobalMin_of_isWeightedKKTPoint`,
  `WeightedScalarQCQPProblem.isFritzJohnPoint_of_isGlobalMin`,
  `WeightedScalarQCQPProblem.isWeightedKKTPoint_of_isGlobalMin`,
  `WeightedScalarQCQPProblem.isGlobalMin_iff_isWeightedKKTPoint`,
  `WeightedScalarQCQPProblem.exists_isGlobalMin_and_isWeightedKKTPoint`,
  `WeightedScalarQCQPProblem.ne_zero_of_isWeightedKKTMultiplier_of_quadCoeffObj_neg`.
* Infinite-dimensional and finite-dimensional nonconvex joint non-vacuity witnesses:
  `not_finiteDimensional_lp_nat_two`,
  `exists_infiniteDim_nonconvex_sqcqp_globalMin_and_kkt`,
  `exists_finiteDim_nonconvex_sqcqp_globalMin_and_kkt`,
  `exists_weighted_nonconvex_sqcqp_globalMin_and_kkt`.

## Source correspondence

* Theorem 12 and Equation `\eqref{kkt2}` (Section 4, lines 966–999):
  `ScalarQCQPProblem.isScalarKKTMultiplier_iff_isKKTMultiplier`,
  `ScalarQCQPProblem.isScalarKKTPoint_iff_isKKTPoint`,
  `ScalarQCQPProblem.isGlobalMin_of_isScalarKKTPoint`,
  `ScalarQCQPProblem.isFritzJohnPoint_of_isGlobalMin`,
  `ScalarQCQPProblem.isScalarKKTPoint_of_isGlobalMin`,
  `ScalarQCQPProblem.isGlobalMin_iff_isScalarKKTPoint`,
  `ScalarQCQPProblem.exists_isGlobalMin_and_isScalarKKTPoint`,
  `ScalarQCQPProblem.ne_zero_of_isScalarKKTMultiplier_of_quadCoeffObj_neg`.
* Remark 5 and Assumption 3 (`\label{assumaI1}`, Section 4, lines 1002–1012):
  `isNonnegQuadForm_smul_iff_of_isPosDefQuadForm`,
  `WeightedScalarQCQPProblem.IsWeightedKKTMultiplier`,
  `WeightedScalarQCQPProblem.IsWeightedKKTPoint`,
  `WeightedScalarQCQPProblem.isFritzJohnPoint_of_isGlobalMin`,
  `WeightedScalarQCQPProblem.isWeightedKKTMultiplier_iff_isKKTMultiplier`,
  `WeightedScalarQCQPProblem.isGlobalMin_iff_isWeightedKKTPoint`,
  `WeightedScalarQCQPProblem.exists_isGlobalMin_and_isWeightedKKTPoint`.

## Formalization Notes

* **Theorem 12, Equation `\eqref{kkt2}` `(i)`, `arXiv:2302.07004v1`
  (Section 4, line 984)**: Equation `\eqref{kkt2}` `(i)` prints the Lagrangian stationarity
  condition as `2 a_J x^* + b_J + 2 ∑_{k=1}^m 2 a_k x^* + b_k = 0`, omitting the factor `2` on the
  linear coefficient vectors `b_J, b_k` (recall `J(x) = a_J ‖x‖^2 + 2 ⟪b_J, x⟫ + c_J` and
  `f_k(x) = a_k ‖x‖^2 + 2 ⟪b_k, x⟫ + c_k` in `\eqref{QCQP2}`) and omitting the Lagrange multipliers
  `γ_k` inside the sum. Theorem `exists_sqcqp_globalMin_violating_literal_kkt2_stationarity`
  exhibits a concrete scalar QCQP on `EuclideanSpace ℝ (Fin 3)` satisfying `RankCondition`,
  `PreliminaryAssumption`, and `HasSlaterPoint` whose global minimizer `xStar` admits a nonzero
  scalar KKT multiplier `γ` while the literal expression in `\eqref{kkt2}` `(i)` evaluates to
  `(-3 : ℝ) • e₀ ≠ 0`. Using the exact gradient `(2 * a_J) • x^* + 2 • b_J +
  ∑ k, γ_k • ((2 * a_k) • x^* + 2 • b_k) = 0` (`ScalarQCQPProblem.IsScalarKKTMultiplier`) restores
  equivalence with `\eqref{kkt}`.
* **Theorem 12, Equation `\eqref{kkt2}`, `arXiv:2302.07004v1`
  (Section 4, line 978)**: As in Theorem 8, line 978 writes `γ ∈ ℝ^m_+ \ {0}`,
  whereas `\eqref{kkt0}` allows `γ = 0` when an unconstrained global minimizer is strictly feasible
  (note that the counterexample `exists_qcqp_globalMin_slater_no_nonzero_kkt` in `GeneralQCQP.lean`
  has operators `A_J = I` and `A_1 = I` with `m + 1 = 2 < 3`, so it is itself a scalar QCQP
  instance). `ScalarQCQPProblem.IsScalarKKTMultiplier` permits `γ = 0`, while
  `ScalarQCQPProblem.ne_zero_of_isScalarKKTMultiplier_of_quadCoeffObj_neg` proves `γ ≠ 0` whenever
  `a_J < 0`.
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2302_07004

/-! ### Equivalence of explicit scalar KKT and operator KKT conditions -/

namespace ScalarQCQPProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

private theorem toQCQP_combined_quadOp (S : ScalarQCQPProblem H m)
    (γ : EuclideanSpace ℝ (Fin m)) :
    (S.toQCQP.quadObj : H →L[ℝ] H) +
        ∑ k : Fin m, γ k • (S.toQCQP.quadConstr k : H →L[ℝ] H) =
      (S.quadCoeffObj + ∑ k : Fin m, γ k * S.quadCoeffConstr k) • ContinuousLinearMap.id ℝ H := by
  ext x
  rw [S.toQCQP_quadObj]
  simp only [S.toQCQP_quadConstr, selfAdjoint.val_smul, selfAdjoint.val_one,
    add_apply, sum_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.id_apply, add_smul,
    Finset.sum_smul, mul_smul]

/-- Every scalar KKT multiplier `γ` at `xStar` for `S` is an operator-level KKT multiplier for
`S.toQCQP` (valid on every Hilbert space `H`, without requiring `Nontrivial H`). -/
theorem isKKTMultiplier_of_isScalarKKTMultiplier (S : ScalarQCQPProblem H m) {xStar : H}
    {γ : EuclideanSpace ℝ (Fin m)} (hKKT : S.IsScalarKKTMultiplier xStar γ) :
    S.toQCQP.IsKKTMultiplier xStar γ := by
  obtain ⟨hγ, hGrad, hComp, hCoeff⟩ := S.isScalarKKTMultiplier_iff.mp hKKT
  rw [S.toQCQP.isKKTMultiplier_iff, S.gradient_toQCQP_lagrangian γ xStar,
    S.toQCQP_combined_quadOp γ, isNonnegQuadForm_iff]
  refine ⟨hγ, hGrad, hComp, fun x ↦ ?_⟩
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
  exact mul_nonneg hCoeff real_inner_self_nonneg

/-- On a nontrivial real Hilbert space `H`, `γ` satisfies the explicit scalar KKT multiplier
conditions `S.IsScalarKKTMultiplier xStar γ` if and only if `γ` satisfies the operator-level KKT
multiplier conditions `S.toQCQP.IsKKTMultiplier xStar γ`. -/
theorem isScalarKKTMultiplier_iff_isKKTMultiplier [Nontrivial H] (S : ScalarQCQPProblem H m)
    (xStar : H) (γ : EuclideanSpace ℝ (Fin m)) :
    S.IsScalarKKTMultiplier xStar γ ↔ S.toQCQP.IsKKTMultiplier xStar γ := by
  rw [S.isScalarKKTMultiplier_iff, S.toQCQP.isKKTMultiplier_iff,
    S.gradient_toQCQP_lagrangian γ xStar, S.toQCQP_combined_quadOp γ, isNonnegQuadForm_smul_id_iff]

/-- On a nontrivial real Hilbert space `H`, `xStar` is an explicit scalar KKT point of `S` if and
only if `xStar` is an operator-level KKT point of `S.toQCQP`. -/
theorem isScalarKKTPoint_iff_isKKTPoint [Nontrivial H] (S : ScalarQCQPProblem H m) (xStar : H) :
    S.IsScalarKKTPoint xStar ↔ S.toQCQP.IsKKTPoint xStar := by
  rw [S.isScalarKKTPoint_iff, S.toQCQP.isKKTPoint_iff]
  exact exists_congr fun γ ↦ S.isScalarKKTMultiplier_iff_isKKTMultiplier xStar γ

/-- Sufficiency of scalar KKT conditions: any feasible point `xStar` of `S.toQCQP` satisfying
`S.IsScalarKKTPoint xStar` is a global minimizer of `S.toQCQP` (valid on every Hilbert space `H`,
without requiring `Nontrivial H`, `S.RankCondition`, or Slater's condition). -/
theorem isGlobalMin_of_isScalarKKTPoint (S : ScalarQCQPProblem H m) {xStar : H}
    (hFeas : S.toQCQP.IsFeasible xStar) (hKKT : S.IsScalarKKTPoint xStar) :
    S.toQCQP.IsGlobalMin xStar := by
  obtain ⟨γ, hMult⟩ := S.isScalarKKTPoint_iff.mp hKKT
  exact S.toQCQP.isGlobalMin_of_isKKTPoint hFeas
    (S.toQCQP.isKKTPoint_iff.mpr ⟨γ, S.isKKTMultiplier_of_isScalarKKTMultiplier hMult⟩)

/-! ### Global minima characterization for scalar QCQP problems -/

/-- Fritz-John necessary global optimality condition for scalar QCQP: under `S.RankCondition`,
every global minimizer `xStar` of `S.toQCQP` satisfies `S.toQCQP.IsFritzJohnPoint xStar`. -/
theorem isFritzJohnPoint_of_isGlobalMin (S : ScalarQCQPProblem H m) {xStar : H}
    (hRank : S.RankCondition) (hMin : S.toQCQP.IsGlobalMin xStar) :
    S.toQCQP.IsFritzJohnPoint xStar :=
  S.toQCQP.isFritzJohnPoint_of_isGlobalMin hMin (S.convex_omega0 hRank xStar)

/-- Scalar KKT necessary global optimality condition: under `S.RankCondition` and Slater's strict
feasibility condition `S.toQCQP.HasSlaterPoint`, every global minimizer `xStar` of `S.toQCQP`
satisfies `S.IsScalarKKTPoint xStar`. -/
theorem isScalarKKTPoint_of_isGlobalMin (S : ScalarQCQPProblem H m) {xStar : H}
    (hRank : S.RankCondition) (hMin : S.toQCQP.IsGlobalMin xStar)
    (hSlater : S.toQCQP.HasSlaterPoint) :
    S.IsScalarKKTPoint xStar := by
  have : Nontrivial H := S.nontrivial_of_rankCondition hRank
  exact (S.isScalarKKTPoint_iff_isKKTPoint xStar).mpr
    (S.toQCQP.isKKTPoint_of_isGlobalMin hMin (S.convex_omega0 hRank xStar) hSlater)

/-- Necessary and sufficient scalar KKT characterization of global optimality: under
`S.RankCondition` and `S.toQCQP.HasSlaterPoint`, a feasible point `xStar` of `S.toQCQP` is a global
minimizer if and only if `S.IsScalarKKTPoint xStar`. -/
theorem isGlobalMin_iff_isScalarKKTPoint (S : ScalarQCQPProblem H m) {xStar : H}
    (hRank : S.RankCondition) (hFeas : S.toQCQP.IsFeasible xStar)
    (hSlater : S.toQCQP.HasSlaterPoint) :
    S.toQCQP.IsGlobalMin xStar ↔ S.IsScalarKKTPoint xStar :=
  ⟨fun hMin ↦ S.isScalarKKTPoint_of_isGlobalMin hRank hMin hSlater,
   fun hKKT ↦ S.isGlobalMin_of_isScalarKKTPoint hFeas hKKT⟩

/-- Existence of a global minimizer satisfying the scalar KKT conditions under `S.RankCondition`,
`S.toQCQP.PreliminaryAssumption`, and `S.toQCQP.HasSlaterPoint`. -/
theorem exists_isGlobalMin_and_isScalarKKTPoint (S : ScalarQCQPProblem H m)
    (hRank : S.RankCondition) (hPrelim : S.toQCQP.PreliminaryAssumption)
    (hSlater : S.toQCQP.HasSlaterPoint) :
    ∃ xStar : H, S.toQCQP.IsGlobalMin xStar ∧ S.IsScalarKKTPoint xStar := by
  obtain ⟨⟨xStar, hMin⟩, -⟩ := S.toQCQP.preliminaryAssumption_iff.mp hPrelim
  exact ⟨xStar, hMin, S.isScalarKKTPoint_of_isGlobalMin hRank hMin hSlater⟩

/-- When the objective quadratic coefficient `S.quadCoeffObj` is strictly negative (so the scalar
objective functional is nonconvex on nontrivial spaces), every scalar KKT multiplier vector `γ` at
`xStar` is automatically nonzero. -/
theorem ne_zero_of_isScalarKKTMultiplier_of_quadCoeffObj_neg (S : ScalarQCQPProblem H m)
    {xStar : H} {γ : EuclideanSpace ℝ (Fin m)}
    (hKKT : S.IsScalarKKTMultiplier xStar γ) (hNeg : S.quadCoeffObj < 0) :
    γ ≠ 0 := by
  rintro rfl
  obtain ⟨-, -, -, hCoeff⟩ := S.isScalarKKTMultiplier_iff.mp hKKT
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hCoeff
  linarith

end ScalarQCQPProblem

/-! ### Counterexample to the unscaled stationarity formula in scalar KKT -/

private def r3UnitBallScalarQCQP (aJ : ℝ) :
    ScalarQCQPProblem (EuclideanSpace ℝ (Fin 3)) 1 where
  quadCoeffObj := aJ
  linObj := EuclideanSpace.single 0 1
  constObj := 0
  quadCoeffConstr := fun _ ↦ 1
  linConstr := fun _ ↦ 0
  constConstr := fun _ ↦ -1

private lemma r3UnitBallScalarQCQP_props {aJ : ℝ} (haJ : aJ < 1) :
    let S := r3UnitBallScalarQCQP aJ
    let xStar : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 0 1
    let γ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 - aJ]
    Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      S.RankCondition ∧
      S.toQCQP.PreliminaryAssumption ∧
      S.toQCQP.HasSlaterPoint ∧
      Convex ℝ (S.toQCQP.omega0 xStar) ∧
      S.toQCQP.IsGlobalMin xStar ∧
      γ ≠ 0 ∧
      S.IsScalarKKTMultiplier xStar γ := by
  intro S xStar γ
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hDimLt :
      Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    calc
      Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) ≤
          Fintype.card (Fin 2) := finrank_range_le_card S.linearCoeffFamily
      _ < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [show xStar = -e₀ from rfl, norm_neg, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_left]
    simp [e₀]
  have hRank : S.RankCondition := S.rankCondition_iff.mpr (Or.inr ⟨inferInstance, hDimLt⟩)
  have hConv : Convex ℝ (S.toQCQP.omega0 xStar) := S.convex_omega0 hRank xStar
  have hSlater : S.toQCQP.HasSlaterPoint :=
    S.toQCQP.hasSlaterPoint_iff.mpr ⟨0, fun k ↦ by
      rw [S.toQCQP_constraint k 0]
      simp [S, r3UnitBallScalarQCQP]⟩
  have hFeas : S.toQCQP.IsFeasible xStar :=
    S.toQCQP.isFeasible_iff.mpr fun k ↦ by
      rw [S.toQCQP_constraint k xStar, hxStar_norm_sq]
      simp [S, r3UnitBallScalarQCQP]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hval : 1 - aJ = 0 := by
      simpa [γ] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    linarith
  have hKKTMult : S.IsScalarKKTMultiplier xStar γ := by
    rw [S.isScalarKKTMultiplier_iff]
    refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
    · rw [Subsingleton.elim k 0]
      change 0 ≤ 1 - aJ
      linarith
    · rw [Fin.sum_univ_one]
      change (2 * aJ) • -e₀ + (2 : ℝ) • e₀ +
          (1 - aJ) • ((2 * (1 : ℝ)) • -e₀ + (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3))) = 0
      module
    · rw [Subsingleton.elim k 0, S.toQCQP_constraint 0 xStar, hxStar_norm_sq]
      simp [S, r3UnitBallScalarQCQP]
    · rw [Fin.sum_univ_one]
      change 0 ≤ aJ + (1 - aJ) * 1
      linarith
  have hMin : S.toQCQP.IsGlobalMin xStar :=
    S.isGlobalMin_of_isScalarKKTPoint hFeas (S.isScalarKKTPoint_iff.mpr ⟨γ, hKKTMult⟩)
  have hPrelim : S.toQCQP.PreliminaryAssumption := by
    rw [S.toQCQP.preliminaryAssumption_iff]
    refine ⟨⟨xStar, hMin⟩, γ, ⟨mem_posOrthant_iff.mpr fun k ↦ ?_, hγ_ne⟩, ?_⟩
    · rw [Subsingleton.elim k 0]
      change 0 ≤ 1 - aJ
      linarith
    · exact (S.toQCQP.isKKTMultiplier_iff.mp
        (S.isKKTMultiplier_of_isScalarKKTMultiplier hKKTMult)).2.2.2
  exact ⟨hDimLt, hRank, hPrelim, hSlater, hConv, hMin, hγ_ne, hKKTMult⟩

/-- Concrete scalar QCQP problem on `EuclideanSpace ℝ (Fin 3)` with `m = 1`
(`J(x) = 2 x₀`, `f₁(x) = ‖x‖^2 - 1 ≤ 0`, global minimizer `xStar = -e₀`) satisfying
`S.RankCondition`, `S.toQCQP.PreliminaryAssumption`, and `S.toQCQP.HasSlaterPoint`, for which
`xStar` admits a nonzero scalar KKT multiplier `γ` (`γ 0 = 1`), whereas the unscaled vector
`(2 * a_J) • xStar + b_J + 2 • ∑ k, ((2 * a_k) • xStar + b_k)` is nonzero. -/
theorem exists_sqcqp_globalMin_violating_literal_kkt2_stationarity :
    ∃ (S : ScalarQCQPProblem (EuclideanSpace ℝ (Fin 3)) 1)
      (xStar : EuclideanSpace ℝ (Fin 3)),
      S.RankCondition ∧
      S.toQCQP.PreliminaryAssumption ∧
      S.toQCQP.HasSlaterPoint ∧
      S.toQCQP.IsGlobalMin xStar ∧
      (∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ S.IsScalarKKTMultiplier xStar γ) ∧
      (2 * S.quadCoeffObj) • xStar + S.linObj +
        (2 : ℝ) • ∑ k : Fin 1, ((2 * S.quadCoeffConstr k) • xStar + S.linConstr k) ≠ 0 := by
  obtain ⟨-, hRank, hPrelim, hSlater, -, hMin, hγ_ne, hKKTMult⟩ :=
    r3UnitBallScalarQCQP_props (aJ := 0) zero_lt_one
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine ⟨r3UnitBallScalarQCQP 0, -e₀, hRank, hPrelim, hSlater, hMin,
    ⟨WithLp.toLp 2 ![1 - 0], hγ_ne, hKKTMult⟩, ?_⟩
  rw [Fin.sum_univ_one]
  change (2 * (0 : ℝ)) • -e₀ + e₀ + (2 : ℝ) • ((2 * (1 : ℝ)) • -e₀ + 0) ≠ 0
  have hVec :
      (2 * (0 : ℝ)) • -e₀ + e₀ + (2 : ℝ) • ((2 * (1 : ℝ)) • -e₀ + 0) = (-3 : ℝ) • e₀ := by
    module
  rw [hVec]
  intro h0
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  simp [e₀] at hval

/-! ### Weighted-scalar QCQP KKT characterization under positive definiteness -/

/-- On a nontrivial real inner product space `H`, for any operator `A : H →L[ℝ] H` with positive
definite quadratic form, `a • A` has a nonnegative quadratic form if and only if `0 ≤ a`. -/
theorem isNonnegQuadForm_smul_iff_of_isPosDefQuadForm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {A : H →L[ℝ] H}
    (hPosDef : IsPosDefQuadForm A) (a : ℝ) :
    IsNonnegQuadForm (a • A) ↔ 0 ≤ a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ hPosDef.isNonnegQuadForm.smul ha⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ⟪x, A x⟫_ℝ := isPosQuadForm_iff.mp hPosDef.isPosQuadForm x hx
  have hx_nn : 0 ≤ a * ⟪x, A x⟫_ℝ := by
    simpa only [smul_apply, inner_smul_right] using
      isNonnegQuadForm_iff.mp h x
  exact nonneg_of_mul_nonneg_left hx_nn hx_pos

namespace WeightedScalarQCQPProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

private theorem toQCQP_combined_quadOp (W : WeightedScalarQCQPProblem H m)
    (γ : EuclideanSpace ℝ (Fin m)) :
    (W.toQCQP.quadObj : H →L[ℝ] H) +
        ∑ k : Fin m, γ k • (W.toQCQP.quadConstr k : H →L[ℝ] H) =
      (W.quadCoeffObj + ∑ k : Fin m, γ k * W.quadCoeffConstr k) • (W.baseOp : H →L[ℝ] H) := by
  ext x
  rw [W.toQCQP_quadObj]
  simp only [W.toQCQP_quadConstr, selfAdjoint.val_smul, add_apply, sum_apply, smul_apply,
    add_smul, Finset.sum_smul, mul_smul]

/-- Explicit gradient of the Lagrangian `x ↦ W.toQCQP.lagrangian x γ` at `xStar` for a
weighted-scalar QCQP problem. -/
theorem gradient_toQCQP_lagrangian (W : WeightedScalarQCQPProblem H m)
    (γ : EuclideanSpace ℝ (Fin m)) (xStar : H) :
    gradient (fun x ↦ W.toQCQP.lagrangian x γ) xStar =
      (2 * W.quadCoeffObj) • (W.baseOp : H →L[ℝ] H) xStar + (2 : ℝ) • W.linObj +
        ∑ k : Fin m,
          γ k • ((2 * W.quadCoeffConstr k) • (W.baseOp : H →L[ℝ] H) xStar +
            (2 : ℝ) • W.linConstr k) := by
  rw [W.toQCQP.gradient_lagrangian γ xStar, W.toQCQP_quadObj, W.toQCQP_linObj]
  simp only [W.toQCQP_quadConstr, W.toQCQP_linConstr, selfAdjoint.val_smul,
    add_apply, sum_apply, smul_apply]
  rw [smul_add, smul_smul, smul_add, Finset.smul_sum, Finset.smul_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  module

/-- Explicit weighted KKT multiplier conditions at `xStar` with multiplier vector `γ` for a
weighted-scalar QCQP problem `W`: nonnegativity of `γ`, weighted Lagrangian stationarity,
complementarity, and `0 ≤ a_J + ∑ k, γ_k * a_k`. -/
@[expose]
def IsWeightedKKTMultiplier (W : WeightedScalarQCQPProblem H m) (xStar : H)
    (γ : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin m, 0 ≤ γ k) ∧
    ((2 * W.quadCoeffObj) • (W.baseOp : H →L[ℝ] H) xStar + (2 : ℝ) • W.linObj +
        ∑ k : Fin m,
          γ k • ((2 * W.quadCoeffConstr k) • (W.baseOp : H →L[ℝ] H) xStar +
            (2 : ℝ) • W.linConstr k) = 0) ∧
    (∀ k : Fin m, γ k * W.toQCQP.constraint k xStar = 0) ∧
    0 ≤ W.quadCoeffObj + ∑ k : Fin m, γ k * W.quadCoeffConstr k

/-- Definitional unfolding of `WeightedScalarQCQPProblem.IsWeightedKKTMultiplier`. -/
theorem isWeightedKKTMultiplier_def (W : WeightedScalarQCQPProblem H m) (xStar : H)
    (γ : EuclideanSpace ℝ (Fin m)) :
    W.IsWeightedKKTMultiplier xStar γ =
      ((∀ k : Fin m, 0 ≤ γ k) ∧
        ((2 * W.quadCoeffObj) • (W.baseOp : H →L[ℝ] H) xStar + (2 : ℝ) • W.linObj +
            ∑ k : Fin m,
              γ k • ((2 * W.quadCoeffConstr k) • (W.baseOp : H →L[ℝ] H) xStar +
                (2 : ℝ) • W.linConstr k) = 0) ∧
        (∀ k : Fin m, γ k * W.toQCQP.constraint k xStar = 0) ∧
        0 ≤ W.quadCoeffObj + ∑ k : Fin m, γ k * W.quadCoeffConstr k) :=
  rfl

/-- Characterization of `WeightedScalarQCQPProblem.IsWeightedKKTMultiplier`. -/
@[simp, grind =]
theorem isWeightedKKTMultiplier_iff (W : WeightedScalarQCQPProblem H m) {xStar : H}
    {γ : EuclideanSpace ℝ (Fin m)} :
    W.IsWeightedKKTMultiplier xStar γ ↔
      (∀ k : Fin m, 0 ≤ γ k) ∧
        ((2 * W.quadCoeffObj) • (W.baseOp : H →L[ℝ] H) xStar + (2 : ℝ) • W.linObj +
            ∑ k : Fin m,
              γ k • ((2 * W.quadCoeffConstr k) • (W.baseOp : H →L[ℝ] H) xStar +
                (2 : ℝ) • W.linConstr k) = 0) ∧
        (∀ k : Fin m, γ k * W.toQCQP.constraint k xStar = 0) ∧
        0 ≤ W.quadCoeffObj + ∑ k : Fin m, γ k * W.quadCoeffConstr k :=
  Iff.rfl

/-- `xStar` satisfies the weighted KKT conditions for `W` if there exists `γ` satisfying
`W.IsWeightedKKTMultiplier xStar γ`. -/
@[expose]
def IsWeightedKKTPoint (W : WeightedScalarQCQPProblem H m) (xStar : H) : Prop :=
  ∃ γ : EuclideanSpace ℝ (Fin m), W.IsWeightedKKTMultiplier xStar γ

/-- Definitional unfolding of `WeightedScalarQCQPProblem.IsWeightedKKTPoint`. -/
theorem isWeightedKKTPoint_def (W : WeightedScalarQCQPProblem H m) (xStar : H) :
    W.IsWeightedKKTPoint xStar =
      ∃ γ : EuclideanSpace ℝ (Fin m), W.IsWeightedKKTMultiplier xStar γ :=
  rfl

/-- Characterization of `WeightedScalarQCQPProblem.IsWeightedKKTPoint`. -/
@[simp, grind =]
theorem isWeightedKKTPoint_iff (W : WeightedScalarQCQPProblem H m) {xStar : H} :
    W.IsWeightedKKTPoint xStar ↔
      ∃ γ : EuclideanSpace ℝ (Fin m), W.IsWeightedKKTMultiplier xStar γ :=
  Iff.rfl

/-- Whenever `W.baseOp` has a nonnegative quadratic form, every weighted KKT multiplier `γ` at
`xStar` is an operator-level KKT multiplier for `W.toQCQP`. -/
theorem isKKTMultiplier_of_isWeightedKKTMultiplier (W : WeightedScalarQCQPProblem H m)
    (hNonneg : IsNonnegQuadForm (W.baseOp : H →L[ℝ] H)) {xStar : H}
    {γ : EuclideanSpace ℝ (Fin m)} (hKKT : W.IsWeightedKKTMultiplier xStar γ) :
    W.toQCQP.IsKKTMultiplier xStar γ := by
  obtain ⟨hγ, hGrad, hComp, hCoeff⟩ := W.isWeightedKKTMultiplier_iff.mp hKKT
  rw [W.toQCQP.isKKTMultiplier_iff, W.gradient_toQCQP_lagrangian γ xStar,
    W.toQCQP_combined_quadOp γ]
  exact ⟨hγ, hGrad, hComp, hNonneg.smul hCoeff⟩

/-- On a nontrivial real Hilbert space `H`, when `W.baseOp` defines a positive definite quadratic
form, `γ` satisfies `W.IsWeightedKKTMultiplier xStar γ` if and only if `γ` satisfies
`W.toQCQP.IsKKTMultiplier xStar γ`. -/
theorem isWeightedKKTMultiplier_iff_isKKTMultiplier [Nontrivial H]
    (W : WeightedScalarQCQPProblem H m)
    (hPosDef : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H))
    (xStar : H) (γ : EuclideanSpace ℝ (Fin m)) :
    W.IsWeightedKKTMultiplier xStar γ ↔ W.toQCQP.IsKKTMultiplier xStar γ := by
  rw [W.isWeightedKKTMultiplier_iff, W.toQCQP.isKKTMultiplier_iff,
    W.gradient_toQCQP_lagrangian γ xStar, W.toQCQP_combined_quadOp γ,
    isNonnegQuadForm_smul_iff_of_isPosDefQuadForm hPosDef]

/-- On a nontrivial real Hilbert space `H`, when `W.baseOp` defines a positive definite quadratic
form, `W.IsWeightedKKTPoint xStar` holds if and only if `W.toQCQP.IsKKTPoint xStar` holds. -/
theorem isWeightedKKTPoint_iff_isKKTPoint [Nontrivial H] (W : WeightedScalarQCQPProblem H m)
    (hPosDef : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H)) (xStar : H) :
    W.IsWeightedKKTPoint xStar ↔ W.toQCQP.IsKKTPoint xStar := by
  rw [W.isWeightedKKTPoint_iff, W.toQCQP.isKKTPoint_iff]
  exact exists_congr fun γ ↦ W.isWeightedKKTMultiplier_iff_isKKTMultiplier hPosDef xStar γ

/-- Sufficiency of weighted KKT conditions: when `W.baseOp` has a nonnegative quadratic form, every
feasible point `xStar` satisfying `W.IsWeightedKKTPoint xStar` is a global minimizer of
`W.toQCQP`. -/
theorem isGlobalMin_of_isWeightedKKTPoint (W : WeightedScalarQCQPProblem H m) {xStar : H}
    (hNonneg : IsNonnegQuadForm (W.baseOp : H →L[ℝ] H))
    (hFeas : W.toQCQP.IsFeasible xStar) (hKKT : W.IsWeightedKKTPoint xStar) :
    W.toQCQP.IsGlobalMin xStar := by
  obtain ⟨γ, hMult⟩ := W.isWeightedKKTPoint_iff.mp hKKT
  exact W.toQCQP.isGlobalMin_of_isKKTPoint hFeas
    (W.toQCQP.isKKTPoint_iff.mpr ⟨γ, W.isKKTMultiplier_of_isWeightedKKTMultiplier hNonneg hMult⟩)

/-- Fritz-John necessary global optimality condition for weighted-scalar QCQP: when `W.baseOp`
defines a positive definite quadratic form and `W.RankCondition` holds, every global minimizer
`xStar` of `W.toQCQP` satisfies `W.toQCQP.IsFritzJohnPoint xStar`. -/
theorem isFritzJohnPoint_of_isGlobalMin (W : WeightedScalarQCQPProblem H m) {xStar : H}
    (hPosDef : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H))
    (hRank : W.RankCondition) (hMin : W.toQCQP.IsGlobalMin xStar) :
    W.toQCQP.IsFritzJohnPoint xStar :=
  W.toQCQP.isFritzJohnPoint_of_isGlobalMin hMin (W.convex_omega0 hPosDef hRank xStar)

/-- Weighted KKT necessary global optimality condition: under `IsPosDefQuadForm` of `W.baseOp`,
`W.RankCondition`, and `W.toQCQP.HasSlaterPoint`, every global minimizer `xStar` of `W.toQCQP`
satisfies `W.IsWeightedKKTPoint xStar`. -/
theorem isWeightedKKTPoint_of_isGlobalMin (W : WeightedScalarQCQPProblem H m) {xStar : H}
    (hPosDef : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H))
    (hRank : W.RankCondition) (hMin : W.toQCQP.IsGlobalMin xStar)
    (hSlater : W.toQCQP.HasSlaterPoint) :
    W.IsWeightedKKTPoint xStar := by
  have : Nontrivial H := W.nontrivial_of_rankCondition hRank
  exact (W.isWeightedKKTPoint_iff_isKKTPoint hPosDef xStar).mpr
    (W.toQCQP.isKKTPoint_of_isGlobalMin hMin (W.convex_omega0 hPosDef hRank xStar) hSlater)

/-- Necessary and sufficient weighted KKT characterization of global optimality: when `W.baseOp`
defines a positive definite quadratic form, `W.RankCondition` holds, and `W.toQCQP.HasSlaterPoint`
holds, a feasible point `xStar` of `W.toQCQP` is a global minimizer if and only if
`W.IsWeightedKKTPoint xStar`. -/
theorem isGlobalMin_iff_isWeightedKKTPoint (W : WeightedScalarQCQPProblem H m) {xStar : H}
    (hPosDef : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H))
    (hRank : W.RankCondition) (hFeas : W.toQCQP.IsFeasible xStar)
    (hSlater : W.toQCQP.HasSlaterPoint) :
    W.toQCQP.IsGlobalMin xStar ↔ W.IsWeightedKKTPoint xStar :=
  ⟨fun hMin ↦ W.isWeightedKKTPoint_of_isGlobalMin hPosDef hRank hMin hSlater,
   fun hKKT ↦ W.isGlobalMin_of_isWeightedKKTPoint hPosDef.isNonnegQuadForm hFeas hKKT⟩

/-- Existence of a global minimizer satisfying the weighted KKT conditions under positive
definiteness of `W.baseOp`, `W.RankCondition`, `W.toQCQP.PreliminaryAssumption`, and
`W.toQCQP.HasSlaterPoint`. -/
theorem exists_isGlobalMin_and_isWeightedKKTPoint (W : WeightedScalarQCQPProblem H m)
    (hPosDef : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H))
    (hRank : W.RankCondition) (hPrelim : W.toQCQP.PreliminaryAssumption)
    (hSlater : W.toQCQP.HasSlaterPoint) :
    ∃ xStar : H, W.toQCQP.IsGlobalMin xStar ∧ W.IsWeightedKKTPoint xStar := by
  obtain ⟨⟨xStar, hMin⟩, -⟩ := W.toQCQP.preliminaryAssumption_iff.mp hPrelim
  exact ⟨xStar, hMin, W.isWeightedKKTPoint_of_isGlobalMin hPosDef hRank hMin hSlater⟩

/-- When the weighted objective quadratic coefficient `W.quadCoeffObj` is strictly negative, every
weighted KKT multiplier vector `γ` at `xStar` is automatically nonzero. -/
theorem ne_zero_of_isWeightedKKTMultiplier_of_quadCoeffObj_neg
    (W : WeightedScalarQCQPProblem H m) {xStar : H} {γ : EuclideanSpace ℝ (Fin m)}
    (hKKT : W.IsWeightedKKTMultiplier xStar γ) (hNeg : W.quadCoeffObj < 0) :
    γ ≠ 0 := by
  rintro rfl
  obtain ⟨-, -, -, hCoeff⟩ := W.isWeightedKKTMultiplier_iff.mp hKKT
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hCoeff
  linarith

end WeightedScalarQCQPProblem

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · dsimp only [v]
      rw [lp.norm_single (by norm_num), norm_one]
    · dsimp only [v]
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]
  have hli : LinearIndependent ℝ v := hv_ortho.linearIndependent
  intro hFin
  have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := hFin
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- Infinite-dimensional nonconvex intended-domain witness on `lp (fun _ : ℕ ↦ ℝ) 2` (`m = 2`):
there exist a scalar QCQP problem `S` with strictly nonconvex objective
`J(x) = -‖x‖^2 + 2 x₀` (`a_J = -1 < 0`), active quadratic constraint `f₀(x) = ‖x‖^2 - 1 ≤ 0`, and
inactive affine constraint `f₁(x) = 2 x₁ - 2 ≤ 0`, together with `xStar = -lp.single 2 0 1`,
jointly satisfying infinite-dimensionality, objective nonconvexity, `S.RankCondition`,
`S.toQCQP.PreliminaryAssumption`, `S.toQCQP.HasSlaterPoint`, convexity of `S.toQCQP.omega0 xStar`,
global optimality `S.toQCQP.IsGlobalMin xStar`, and existence of a nonzero scalar KKT multiplier. -/
theorem exists_infiniteDim_nonconvex_sqcqp_globalMin_and_kkt :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (S : ScalarQCQPProblem (lp (fun _ : ℕ ↦ ℝ) 2) 2)
      (xStar : lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ IsNonnegQuadForm
          (S.toQCQP.quadObj : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      S.RankCondition ∧
      S.toQCQP.PreliminaryAssumption ∧
      S.toQCQP.HasSlaterPoint ∧
      Convex ℝ (S.toQCQP.omega0 xStar) ∧
      S.toQCQP.IsGlobalMin xStar ∧
      ∃ γ : EuclideanSpace ℝ (Fin 2), γ ≠ 0 ∧ S.IsScalarKKTMultiplier xStar γ := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  let e₁ : H := lp.single 2 1 (1 : ℝ)
  let xStar : H := -e₀
  let S : ScalarQCQPProblem H 2 :=
    { quadCoeffObj := -1
      linObj := e₀
      constObj := 0
      quadCoeffConstr := ![1, 0]
      linConstr := ![0, e₁]
      constConstr := ![-1, -2] }
  have hInf : ¬ FiniteDimensional ℝ H := not_finiteDimensional_lp_nat_two
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (by norm_num), norm_one]
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [show xStar = -e₀ from rfl, norm_neg, he₀_norm]
    norm_num
  have hinner_e₀ (x : H) : ⟪e₀, x⟫_ℝ = x 0 := by
    dsimp only [e₀]
    rw [lp.inner_single_left]
    simp
  have hinner_e₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by
    dsimp only [e₁, e₀]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)]
    simp
  have hNonconv : ¬ IsNonnegQuadForm (S.toQCQP.quadObj : H →L[ℝ] H) := by
    intro hnn
    have h0 := isNonnegQuadForm_iff.mp hnn e₀
    rw [S.toQCQP_quadObj, selfAdjoint.val_smul, selfAdjoint.val_one, smul_apply,
      one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm,
      show S.quadCoeffObj = -1 from rfl] at h0
    norm_num at h0
  have hRank : S.RankCondition := S.rankCondition_of_infiniteDimensional hInf
  have hConv : Convex ℝ (S.toQCQP.omega0 xStar) := S.convex_omega0 hRank xStar
  have hSlater : S.toQCQP.HasSlaterPoint := by
    rw [S.toQCQP.hasSlaterPoint_iff]
    refine ⟨0, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [S.toQCQP_constraint 0 0, show S.quadCoeffConstr 0 = 1 from rfl,
        show S.linConstr 0 = 0 from rfl, show S.constConstr 0 = -1 from rfl]
      simp
    · rw [S.toQCQP_constraint 1 0, show S.quadCoeffConstr 1 = 0 from rfl,
        show S.linConstr 1 = e₁ from rfl, show S.constConstr 1 = -2 from rfl]
      simp
  have hFeas : S.toQCQP.IsFeasible xStar := by
    rw [S.toQCQP.isFeasible_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [S.toQCQP_constraint 0 xStar, show S.quadCoeffConstr 0 = 1 from rfl,
        show S.linConstr 0 = 0 from rfl, show S.constConstr 0 = -1 from rfl, hxStar_norm_sq,
        inner_zero_left]
      norm_num
    · rw [S.toQCQP_constraint 1 xStar, show S.quadCoeffConstr 1 = 0 from rfl,
        show S.linConstr 1 = e₁ from rfl, show S.constConstr 1 = -2 from rfl,
        show xStar = -e₀ from rfl, inner_neg_right, hinner_e₁_e₀]
      norm_num
  have hMin : S.toQCQP.IsGlobalMin xStar := by
    rw [S.toQCQP.isGlobalMin_iff]
    refine ⟨hFeas, fun x hxFeas ↦ ?_⟩
    have hc0 := S.toQCQP.isFeasible_iff.mp hxFeas 0
    rw [S.toQCQP_constraint 0 x, show S.quadCoeffConstr 0 = 1 from rfl,
      show S.linConstr 0 = 0 from rfl, show S.constConstr 0 = -1 from rfl,
      inner_zero_left] at hc0
    have hnorm_le : ‖x‖ ^ 2 ≤ 1 := by linarith
    have hx0_abs : ‖x 0‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0
    have hx0_sq : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hsq : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (x 0)) hx0_abs 2
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hObjStar : S.toQCQP.objective xStar = -3 := by
      rw [S.toQCQP_objective xStar, show S.quadCoeffObj = -1 from rfl,
        show S.linObj = e₀ from rfl, show S.constObj = 0 from rfl, hxStar_norm_sq,
        hinner_e₀ xStar]
      have hxStar0 : xStar 0 = -1 := by
        simp [xStar, e₀]
      rw [hxStar0]
      norm_num
    have hObjX : S.toQCQP.objective x = -‖x‖ ^ 2 + 2 * x 0 := by
      rw [S.toQCQP_objective x, show S.quadCoeffObj = -1 from rfl,
        show S.linObj = e₀ from rfl, show S.constObj = 0 from rfl, hinner_e₀ x]
      ring
    rw [hObjStar, hObjX]
    have hdecomp :
        -‖x‖ ^ 2 + 2 * x 0 - (-3) =
          2 * (1 - ‖x‖ ^ 2) + (‖x‖ ^ 2 - (x 0) ^ 2) + (x 0 + 1) ^ 2 := by
      ring
    nlinarith [sq_nonneg (x 0 + 1)]
  let γ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [γ] at hval
  have hKKTMult : S.IsScalarKKTMultiplier xStar γ := by
    rw [S.isScalarKKTMultiplier_iff]
    refine ⟨?_, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.forall_fin_two]
      simp [γ]
    · rw [Fin.sum_univ_two, show S.quadCoeffObj = -1 from rfl, show S.linObj = e₀ from rfl,
        show S.quadCoeffConstr 0 = 1 from rfl, show S.linConstr 0 = 0 from rfl,
        show S.quadCoeffConstr 1 = 0 from rfl, show S.linConstr 1 = e₁ from rfl,
        show γ 0 = 2 from rfl, show γ 1 = 0 from rfl, show xStar = -e₀ from rfl]
      module
    · rw [S.toQCQP_constraint 0 xStar, show S.quadCoeffConstr 0 = 1 from rfl,
        show S.linConstr 0 = 0 from rfl, show S.constConstr 0 = -1 from rfl, hxStar_norm_sq,
        inner_zero_left]
      norm_num
    · rw [show γ 1 = 0 from rfl, zero_mul]
    · rw [Fin.sum_univ_two, show S.quadCoeffObj = -1 from rfl,
        show S.quadCoeffConstr 0 = 1 from rfl, show S.quadCoeffConstr 1 = 0 from rfl,
        show γ 0 = 2 from rfl, show γ 1 = 0 from rfl]
      norm_num
  have hPrelim : S.toQCQP.PreliminaryAssumption := by
    rw [S.toQCQP.preliminaryAssumption_iff]
    refine ⟨⟨xStar, hMin⟩, γ, ⟨?_, hγ_ne⟩, ?_⟩
    · rw [mem_posOrthant_iff, Fin.forall_fin_two]
      simp [γ]
    · obtain ⟨-, -, -, hQuad⟩ := S.toQCQP.isKKTMultiplier_iff.mp
        (S.isKKTMultiplier_of_isScalarKKTMultiplier hKKTMult)
      exact hQuad
  exact ⟨hInf, S, xStar, hNonconv, hRank, hPrelim, hSlater, hConv, hMin, ⟨γ, hγ_ne, hKKTMult⟩⟩

/-- Finite-dimensional nonconvex intended-domain witness on `EuclideanSpace ℝ (Fin 3)` (`m = 1`):
there exist a scalar QCQP problem `S` with strictly nonconvex objective `J(x) = -‖x‖^2 + 2 x₀`
(`a_J = -1 < 0`) and constraint `f₀(x) = ‖x‖^2 - 1 ≤ 0`, together with `xStar = -e₀`, jointly
satisfying the strict span dimension inequality
`Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) <
Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))`, objective nonconvexity, `S.RankCondition`,
`S.toQCQP.PreliminaryAssumption`, `S.toQCQP.HasSlaterPoint`, convexity of `S.toQCQP.omega0 xStar`,
global optimality `S.toQCQP.IsGlobalMin xStar`, and existence of a nonzero scalar KKT multiplier. -/
theorem exists_finiteDim_nonconvex_sqcqp_globalMin_and_kkt :
    ∃ (S : ScalarQCQPProblem (EuclideanSpace ℝ (Fin 3)) 1)
      (xStar : EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      ¬ IsNonnegQuadForm (S.toQCQP.quadObj :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      S.RankCondition ∧
      S.toQCQP.PreliminaryAssumption ∧
      S.toQCQP.HasSlaterPoint ∧
      Convex ℝ (S.toQCQP.omega0 xStar) ∧
      S.toQCQP.IsGlobalMin xStar ∧
      ∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ S.IsScalarKKTMultiplier xStar γ := by
  obtain ⟨hDimLt, hRank, hPrelim, hSlater, hConv, hMin, hγ_ne, hKKTMult⟩ :=
    r3UnitBallScalarQCQP_props (aJ := -1) (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hNonconv :
      ¬ IsNonnegQuadForm ((r3UnitBallScalarQCQP (-1)).toQCQP.quadObj :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    intro hnn
    have h0 := isNonnegQuadForm_iff.mp hnn e₀
    rw [(r3UnitBallScalarQCQP (-1)).toQCQP_quadObj, selfAdjoint.val_smul, selfAdjoint.val_one,
      smul_apply, one_apply_eq_self, inner_smul_right,
      show (r3UnitBallScalarQCQP (-1)).quadCoeffObj = -1 from rfl] at h0
    have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
      dsimp only [e₀]
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [he₀_inner] at h0
    norm_num at h0
  exact ⟨r3UnitBallScalarQCQP (-1), -e₀, hDimLt, hNonconv, hRank, hPrelim, hSlater, hConv, hMin,
    ⟨WithLp.toLp 2 ![1 - (-1)], hγ_ne, hKKTMult⟩⟩

/-- Non-identity weighted-scalar nonconvex intended-domain witness on `EuclideanSpace ℝ (Fin 3)`:
there exist a `WeightedScalarQCQPProblem` `W` with anisotropic self-adjoint positive definite base
operator `W.baseOp ≠ 1` (`A x = x + ⟪e₁, x⟫_ℝ • e₁`), nonconvex objective (`a_J = -1 < 0`), and
ellipsoid constraint `⟪x, A x⟫_ℝ - 1 ≤ 0`, together with `xStar = -e₀`, jointly satisfying
`IsPosDefQuadForm`, `W.baseOp ≠ 1`, objective nonconvexity, `W.RankCondition`,
`W.toQCQP.PreliminaryAssumption`, `W.toQCQP.HasSlaterPoint`, convexity of `W.toQCQP.omega0 xStar`,
global optimality `W.toQCQP.IsGlobalMin xStar`, and existence of a nonzero weighted KKT
multiplier. -/
theorem exists_weighted_nonconvex_sqcqp_globalMin_and_kkt :
    ∃ (W : WeightedScalarQCQPProblem (EuclideanSpace ℝ (Fin 3)) 1)
      (xStar : EuclideanSpace ℝ (Fin 3)),
      IsPosDefQuadForm
        (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      W.baseOp ≠ 1 ∧
      ¬ IsNonnegQuadForm
        (W.toQCQP.quadObj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      W.RankCondition ∧
      W.toQCQP.PreliminaryAssumption ∧
      W.toQCQP.HasSlaterPoint ∧
      Convex ℝ (W.toQCQP.omega0 xStar) ∧
      W.toQCQP.IsGlobalMin xStar ∧
      ∃ γ : EuclideanSpace ℝ (Fin 1), γ ≠ 0 ∧ W.IsWeightedKKTMultiplier xStar γ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let xStar : EuclideanSpace ℝ (Fin 3) := -e₀
  let P₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.toSpanSingleton ℝ e₁).comp (innerSL ℝ e₁)
  have hP₁_sa : IsSelfAdjoint P₁ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [P₁, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_innerSL_apply,
      ContinuousLinearMap.adjoint_toSpanSingleton]
  let A : selfAdjoint (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    1 + ⟨P₁, hP₁_sa⟩
  let W : WeightedScalarQCQPProblem (EuclideanSpace ℝ (Fin 3)) 1 :=
    { baseOp := A
      quadCoeffObj := -1
      linObj := e₀
      constObj := 0
      quadCoeffConstr := fun _ ↦ 1
      linConstr := fun _ ↦ 0
      constConstr := fun _ ↦ -1 }
  have hA_apply (x : EuclideanSpace ℝ (Fin 3)) :
      (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x =
        x + ⟪e₁, x⟫_ℝ • e₁ := by
    change ((1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) + P₁) x =
      x + ⟪e₁, x⟫_ℝ • e₁
    simp [P₁]
  have hPosDef :
      IsPosDefQuadForm (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [isPosDefQuadForm_iff]
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [hA_apply x, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right,
      real_inner_comm x e₁, one_mul]
    nlinarith [sq_nonneg ⟪e₁, x⟫_ℝ]
  have hBaseNeOne : W.baseOp ≠ 1 := by
    intro h1
    have hval :
        (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) e₁ =
          (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) e₁ :=
      congrArg
        (fun T : selfAdjoint (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ↦
          (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) e₁) h1
    rw [hA_apply e₁] at hval
    have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
      dsimp only [e₁]
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [he₁_inner, one_smul, one_apply_eq_self] at hval
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hval
    simp [e₁] at hc1
  have he₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by
    dsimp only [e₁, e₀]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hA_e₀ : (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) e₀ = e₀ := by
    rw [hA_apply e₀, he₁_e₀, zero_smul, add_zero]
  have hA_xStar :
      (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) xStar = xStar := by
    rw [show xStar = -e₀ from rfl, map_neg, hA_e₀]
  have he₀_norm_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
    dsimp only [e₀]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hxStar_quad :
      ⟪xStar, (W.baseOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) xStar⟫_ℝ =
        1 := by
    rw [hA_xStar, show xStar = -e₀ from rfl, inner_neg_left, inner_neg_right, neg_neg, he₀_norm_sq]
  have hNonconv :
      ¬ IsNonnegQuadForm
        (W.toQCQP.quadObj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    intro hnn
    have h0 := isNonnegQuadForm_iff.mp hnn e₀
    rw [W.toQCQP_quadObj, selfAdjoint.val_smul, smul_apply, inner_smul_right, hA_e₀, he₀_norm_sq,
      show W.quadCoeffObj = -1 from rfl] at h0
    norm_num at h0
  have hRank : W.RankCondition := by
    apply W.rankCondition_of_add_one_lt_finrank
    simp
  have hConv : Convex ℝ (W.toQCQP.omega0 xStar) := W.convex_omega0 hPosDef hRank xStar
  have hSlater : W.toQCQP.HasSlaterPoint := by
    rw [W.toQCQP.hasSlaterPoint_iff]
    refine ⟨0, fun k ↦ ?_⟩
    rw [W.toQCQP_constraint k 0, show W.quadCoeffConstr k = 1 from rfl,
      show W.linConstr k = 0 from rfl, show W.constConstr k = -1 from rfl]
    simp
  have hFeas : W.toQCQP.IsFeasible xStar := by
    rw [W.toQCQP.isFeasible_iff]
    intro k
    rw [W.toQCQP_constraint k xStar, show W.quadCoeffConstr k = 1 from rfl,
      show W.linConstr k = 0 from rfl, show W.constConstr k = -1 from rfl, hxStar_quad,
      inner_zero_left]
    norm_num
  let γ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [γ] at hval
  have hKKTMult : W.IsWeightedKKTMultiplier xStar γ := by
    rw [W.isWeightedKKTMultiplier_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rw [Subsingleton.elim k 0]
      simp [γ]
    · rw [Fin.sum_univ_one, hA_xStar, show W.quadCoeffObj = -1 from rfl,
        show W.linObj = e₀ from rfl, show W.quadCoeffConstr 0 = 1 from rfl,
        show W.linConstr 0 = 0 from rfl, show γ 0 = 2 from rfl, show xStar = -e₀ from rfl]
      module
    · intro k
      rw [Subsingleton.elim k 0, W.toQCQP_constraint 0 xStar,
        show W.quadCoeffConstr 0 = 1 from rfl, show W.linConstr 0 = 0 from rfl,
        show W.constConstr 0 = -1 from rfl, hxStar_quad, inner_zero_left]
      norm_num
    · rw [Fin.sum_univ_one, show W.quadCoeffObj = -1 from rfl,
        show W.quadCoeffConstr 0 = 1 from rfl, show γ 0 = 2 from rfl]
      norm_num
  have hMin : W.toQCQP.IsGlobalMin xStar :=
    (W.isGlobalMin_iff_isWeightedKKTPoint hPosDef hRank hFeas hSlater).mpr
      (W.isWeightedKKTPoint_iff.mpr ⟨γ, hKKTMult⟩)
  have hPrelim : W.toQCQP.PreliminaryAssumption := by
    rw [W.toQCQP.preliminaryAssumption_iff]
    refine ⟨⟨xStar, hMin⟩, γ, ⟨?_, hγ_ne⟩, ?_⟩
    · rw [mem_posOrthant_iff]
      intro k
      rw [Subsingleton.elim k 0]
      simp [γ]
    · obtain ⟨-, -, -, hQuad⟩ := W.toQCQP.isKKTMultiplier_iff.mp
        (W.isKKTMultiplier_of_isWeightedKKTMultiplier hPosDef.isNonnegQuadForm hKKTMult)
      exact hQuad
  exact ⟨W, xStar, hPosDef, hBaseNeOne, hNonconv, hRank, hPrelim, hSlater, hConv, hMin,
    ⟨γ, hγ_ne, hKKTMult⟩⟩

end Papers.arxiv_2302_07004
