module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2305_03922.VariationalPrelim

/-!
# Single-Block Penalty Dual-Primal Augmented Lagrangian Method

This module formalizes the single-block penalty dual-primal augmented Lagrangian method (PDP-ALM),
its Euclidean proximal subproblem reformulations, and its complete variational convergence and
$O(1/t)$ ergodic rate theory under standard Lean axioms for `arXiv:2305.03922v1`:

- **Algorithmic updates, trajectories, and well-posedness**: `pdpEqDualUpdate`, `pdpDualUpdate`,
  `pdpPrimalObj`, `pdpPrimalObj_eq_combined_quadForm`, `IsPDPALMStep`, `IsPDPALMTraj`,
  `IsEqPDPALMStep`, `IsEqPDPALMTraj`, `existsUnique_pdpPrimalStep`, `pdpPrimalStep`, `pdpStep`,
  `pdpIter`, `pdpEqStep`, and `pdpEqIter`.
- **Proximal subproblem reformulations**: positive definiteness and proximal-center equivalence for
  `pdpProxMatrixOne` (`Q = τ I - β Aᵀ A`, `τ > β ‖Aᵀ A‖`) and `pdpProxMatrixTwo`
  (`Q = β (τ I - Aᵀ A)`, `τ > ‖Aᵀ A‖`).
- **Metric matrix, contraction, convergence, and $O(1/t)$ ergodic rate**: `pdpMetricMatrix`,
  `quadForm_pdpMetricMatrix`, `posDef_pdpMetricMatrix`, `pdp_step_variational_ineq`,
  `pdp_three_point_ineq`, `pdp_fejer_contraction`, `pdp_isMetricQuasiFejer`,
  `pdp_tendsto_viSolutionSet`, `pdpIter_tendsto_viSolutionSet`, `pdpEqIter_tendsto_viSolutionSet`,
  and `pdp_ergodic_rate`.
- **Counterexamples for source discrepancies**: `erratum_pdpProxTwo_center_counterexample`,
  `erratum_pdpEqIter_ineq_counterexample`, and `erratum_pdpEqIter_not_euclidean_fejer`.

## Main declarations

- `Papers.arxiv_2305_03922.pdpEqDualUpdate`, `Papers.arxiv_2305_03922.pdpDualUpdate`,
  `Papers.arxiv_2305_03922.pdpPrimalObj`, `Papers.arxiv_2305_03922.IsPDPALMTraj`,
  `Papers.arxiv_2305_03922.IsEqPDPALMTraj`,
  `Papers.arxiv_2305_03922.existsUnique_pdpPrimalStep`,
  `Papers.arxiv_2305_03922.pdpIter`, `Papers.arxiv_2305_03922.pdpEqIter`.
- `Papers.arxiv_2305_03922.pdpProxMatrixOne`, `Papers.arxiv_2305_03922.posDef_pdpProxMatrixOne`,
  `Papers.arxiv_2305_03922.isMinOn_pdpPrimalObj_proxOne_iff`,
  `Papers.arxiv_2305_03922.pdpProxMatrixTwo`, `Papers.arxiv_2305_03922.posDef_pdpProxMatrixTwo`,
  `Papers.arxiv_2305_03922.isMinOn_pdpPrimalObj_proxTwo_iff`.
- `Papers.arxiv_2305_03922.pdpMetricMatrix`, `Papers.arxiv_2305_03922.quadForm_pdpMetricMatrix`,
  `Papers.arxiv_2305_03922.posDef_pdpMetricMatrix`,
  `Papers.arxiv_2305_03922.pdp_step_variational_ineq`,
  `Papers.arxiv_2305_03922.pdp_three_point_ineq`,
  `Papers.arxiv_2305_03922.pdp_fejer_contraction`,
  `Papers.arxiv_2305_03922.pdp_isMetricQuasiFejer`,
  `Papers.arxiv_2305_03922.pdp_tendsto_viSolutionSet`,
  `Papers.arxiv_2305_03922.pdpIter_tendsto_viSolutionSet`,
  `Papers.arxiv_2305_03922.pdpEqIter_tendsto_viSolutionSet`,
  `Papers.arxiv_2305_03922.pdp_ergodic_rate`,
  `Papers.arxiv_2305_03922.pdpEq_ergodic_rate`.
- `Papers.arxiv_2305_03922.erratum_pdpProxTwo_center_counterexample`,
  `Papers.arxiv_2305_03922.erratum_pdpEqIter_ineq_counterexample`,
  `Papers.arxiv_2305_03922.erratum_pdpEqIter_not_euclidean_fejer`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`):
- Algorithm 1 (`\label{1.6}`, lines 139–156): `pdpEqDualUpdate`, `pdpDualUpdate`, `pdpPrimalObj`,
  `pdpPrimalObj_eq_combined_quadForm`, `IsPDPALMStep`, `IsPDPALMTraj`, `IsEqPDPALMStep`,
  `IsEqPDPALMTraj`, `existsUnique_pdpPrimalStep`, `pdpIter`, `pdpEqIter`.
- Section 1 proximal reformulations (lines 158–164): `pdpProxMatrixOne`, `posDef_pdpProxMatrixOne`,
  `isMinOn_pdpPrimalObj_proxOne_iff`, `pdpProxMatrixTwo`, `posDef_pdpProxMatrixTwo`,
  `isMinOn_pdpPrimalObj_proxTwo_iff`.
- Lemma 3.1 (`\label{lem3.1}`, `\label{3.1}`, `\label{3.2}`): `pdpMetricMatrix`,
  `pdp_step_variational_ineq`, `pdpEq_step_variational_ineq`.
- Proposition 3.1 (`\label{pro3.1}`): `quadForm_pdpMetricMatrix`, `posDef_pdpMetricMatrix`.
- Lemma 3.2 (`\label{lem3.2}`, `\label{3.5}`): `pdp_three_point_ineq`, `pdpEq_three_point_ineq`.
- Lemma 3.3 (`\label{thm3.1}`, `\label{3.8}`): `pdp_fejer_contraction`, `pdpEq_fejer_contraction`.
- Theorem 3.1 (`\label{plusthe1}`): `pdp_isMetricQuasiFejer`, `pdpEq_isMetricQuasiFejer`.
- Theorem 3.2 (`\label{thm3.2}`): `pdp_tendsto_viSolutionSet`, `pdpEq_tendsto_viSolutionSet`,
  `pdpIter_tendsto_viSolutionSet`, `pdpIter_eqDualCone_tendsto_viSolutionSet`,
  `pdpIter_ineqDualCone_tendsto_viSolutionSet`, `pdpEqIter_tendsto_viSolutionSet`.
- Theorem 3.3 (`\label{3.12}`): `pdp_ergodic_rate`, `pdpEq_ergodic_rate`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_03922

/-! ### 1. Single-Block Dual-Primal ALM Updates, Trajectories, and Well-Posedness -/

section Algorithm

private lemma quadForm_gram_ofLp {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) v.ofLp = ‖Matrix.toEuclideanLin A v‖ ^ 2 := by
  have hmul : (Aᵀ * A).mulVec v.ofLp = Aᵀ.mulVec (Matrix.toEuclideanLin A v).ofLp := by
    change (Aᵀ * A) *ᵥ v.ofLp = Aᵀ *ᵥ (A *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec]
  rw [quadForm_def, hmul, ← inner_toEuclideanLin_right, ← inner_toEuclideanLin_transpose,
    real_inner_self_eq_norm_sq]

/-- Positive definiteness of the `n × n` real identity matrix `(1 : Matrix (Fin n) (Fin n) ℝ)`. -/
theorem posDef_pdpIdentity (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun hu0 ↦ hx (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp) hu0)
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  rw [hstar, hux, ← quadForm_def, quadForm_one_ofLp]
  exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)

private lemma isSymm_pdpPrimalMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (β : ℝ) (hQ : Q.IsSymm) :
    (β • (Aᵀ * A) + Q).IsSymm := by
  rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hQ.eq]

private lemma posSemidef_pdpPrimalMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hβ : 0 ≤ β) (hQ : Q.PosSemidef) :
    (β • (Aᵀ * A) + Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_pdpPrimalMatrix A β (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian))) fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  rw [hstar, hux, ← quadForm_def, quadForm_add_matrix, quadForm_smul_matrix, quadForm_gram_ofLp]
  exact add_nonneg (mul_nonneg hβ (sq_nonneg _)) (quadForm_nonneg_of_posSemidef hQ u.ofLp)

/-- Positive definiteness of `β • (Aᵀ * A) + Q` whenever `0 < β` and `Q` is positive definite. -/
theorem posDef_pdpPrimalMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hβ : 0 < β) (hQ : Q.PosDef) :
    (β • (Aᵀ * A) + Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_pdpPrimalMatrix A β (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)))
    fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  rw [hstar, hux, ← quadForm_def, quadForm_add_matrix, quadForm_smul_matrix, quadForm_gram_ofLp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (sq_nonneg _)) (quadForm_pos_of_posDef hQ hx)

section Updates

variable {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)

/-- Unprojected equality-constraint dual update `λ - β • (A x - b)`. -/
noncomputable def pdpEqDualUpdate (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  lam - β • (Matrix.toEuclideanLin A x - b)

/-- Definitional unfolding of `pdpEqDualUpdate`. -/
theorem pdpEqDualUpdate_def (lam : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    pdpEqDualUpdate A b β lam x = lam - β • (Matrix.toEuclideanLin A x - b) := rfl

end Updates

section ProjDualUpdates

variable {n m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
  (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
  (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
  (lam : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- General `Λ`-projected dual update `P_Λ(λ - β • (A x - b))`. -/
noncomputable def pdpDualUpdate : EuclideanSpace ℝ (Fin m) :=
  projDualCone Λ hΛne hΛcl hΛcv (lam - β • (Matrix.toEuclideanLin A x - b))

/-- Definitional unfolding of `pdpDualUpdate`. -/
theorem pdpDualUpdate_def : pdpDualUpdate Λ hΛne hΛcl hΛcv A b β lam x =
    projDualCone Λ hΛne hΛcl hΛcv (lam - β • (Matrix.toEuclideanLin A x - b)) := rfl

/-- Membership `pdpDualUpdate Λ ... lam x ∈ Λ` in the dual constraint cone. -/
theorem pdpDualUpdate_mem : pdpDualUpdate Λ hΛne hΛcl hΛcv A b β lam x ∈ Λ :=
  projDualCone_mem Λ hΛne hΛcl hΛcv _

end ProjDualUpdates

/-- On `eqDualCone m`, `pdpDualUpdate` coincides with `pdpEqDualUpdate`. -/
@[simp, grind =]
theorem pdpDualUpdate_eqDualCone {n m : ℕ} (hne : (eqDualCone m).Nonempty)
    (hcl : IsClosed (eqDualCone m)) (hcv : Convex ℝ (eqDualCone m))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    pdpDualUpdate (eqDualCone m) hne hcl hcv A b β lam x = pdpEqDualUpdate A b β lam x :=
  projDualCone_eqDualCone hne hcl hcv _

/-- Coordinatewise nonnegative-orthant formula for `pdpDualUpdate` on `ineqDualCone m`. -/
@[simp, grind =]
theorem pdpDualUpdate_ineqDualCone_apply {n m : ℕ} (hne : (ineqDualCone m).Nonempty)
    (hcl : IsClosed (ineqDualCone m)) (hcv : Convex ℝ (ineqDualCone m))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (pdpDualUpdate (ineqDualCone m) hne hcl hcv A b β lam x).ofLp j =
      max ((pdpEqDualUpdate A b β lam x).ofLp j) 0 :=
  projDualCone_ineqDualCone_apply hne hcl hcv _ j

section PrimalObj

variable {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
  (xk : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
  (x : EuclideanSpace ℝ (Fin n))

/-- Primal subproblem objective
`θ(x) - ⟪2 • λ^{k+1} - λ^k, A x - b⟫_ℝ + (β / 2) * ‖A(x - x^k)‖ ^ 2 + (1 / 2) * ‖x - x^k‖_Q^2`. -/
noncomputable def pdpPrimalObj : ℝ :=
  θ x - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin A x - b⟫_ℝ +
    (β / 2) * ‖Matrix.toEuclideanLin A (x - xk)‖ ^ 2 + (1 / 2) * quadForm Q (x - xk).ofLp

/-- Definitional unfolding of `pdpPrimalObj`. -/
theorem pdpPrimalObj_def : pdpPrimalObj θ A b Q β xk lam lamNext x =
    θ x - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin A x - b⟫_ℝ +
      (β / 2) * ‖Matrix.toEuclideanLin A (x - xk)‖ ^ 2 + (1 / 2) * quadForm Q (x - xk).ofLp := rfl

/-- Combined-matrix representation of `pdpPrimalObj` via `quadForm (β • (Aᵀ * A) + Q)`. -/
theorem pdpPrimalObj_eq_combined_quadForm : pdpPrimalObj θ A b Q β xk lam lamNext x =
    θ x - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin A x - b⟫_ℝ +
      (1 / 2) * quadForm (β • (Aᵀ * A) + Q) (x - xk).ofLp := by
  rw [pdpPrimalObj_def, quadForm_add_matrix, quadForm_smul_matrix, quadForm_gram_ofLp]; ring

/-- Decomposition of `pdpPrimalObj` as `θ + quadRegTerm`. -/
theorem pdpPrimalObj_eq_add_quadRegTerm : pdpPrimalObj θ A b Q β xk lam lamNext x =
    θ x + quadRegTerm (Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam))
      ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ (β • (Aᵀ * A) + Q) xk x := by
  rw [pdpPrimalObj_eq_combined_quadForm, quadRegTerm_def, inner_sub_right]
  have hadj : ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin A x⟫_ℝ =
      ⟪Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam), x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hadj]; ring

end PrimalObj

section StepRelations

variable {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
  (Λ : Set (EuclideanSpace ℝ (Fin m))) (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ)
  (hΛcv : Convex ℝ Λ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)

/-- Single-step relation of the `Λ`-projected single-block penalty dual-primal ALM. -/
def IsPDPALMStep (ω ωNext : PrimalDual n m) : Prop :=
  ωNext.snd = pdpDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
    ωNext.fst ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β ω.fst ω.snd ωNext.snd) X ωNext.fst

/-- Definitional unfolding of `IsPDPALMStep`. -/
theorem isPDPALMStep_def (ω ωNext : PrimalDual n m) :
    IsPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β ω ωNext =
      (ωNext.snd = pdpDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
        ωNext.fst ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β ω.fst ω.snd ωNext.snd) X ωNext.fst) := rfl

/-- Trajectory predicate for the `Λ`-projected single-block penalty dual-primal ALM. -/
def IsPDPALMTraj (ω : ℕ → PrimalDual n m) : Prop :=
  ∀ k : ℕ, IsPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1))

/-- Definitional unfolding of `IsPDPALMTraj`. -/
theorem isPDPALMTraj_def (ω : ℕ → PrimalDual n m) :
    IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω =
      ∀ k : ℕ, IsPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1)) := rfl

/-- Single-step relation of the unprojected equality-constraint penalty dual-primal ALM. -/
def IsEqPDPALMStep (ω ωNext : PrimalDual n m) : Prop :=
  ωNext.snd = pdpEqDualUpdate A b β ω.snd ω.fst ∧
    ωNext.fst ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β ω.fst ω.snd ωNext.snd) X ωNext.fst

/-- Definitional unfolding of `IsEqPDPALMStep`. -/
theorem isEqPDPALMStep_def (ω ωNext : PrimalDual n m) : IsEqPDPALMStep θ X A b Q β ω ωNext =
    (ωNext.snd = pdpEqDualUpdate A b β ω.snd ω.fst ∧
      ωNext.fst ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β ω.fst ω.snd ωNext.snd) X ωNext.fst) := rfl

/-- Trajectory predicate for the unprojected equality-constraint penalty dual-primal ALM. -/
def IsEqPDPALMTraj (ω : ℕ → PrimalDual n m) : Prop :=
  ∀ k : ℕ, IsEqPDPALMStep θ X A b Q β (ω k) (ω (k + 1))

/-- Definitional unfolding of `IsEqPDPALMTraj`. -/
theorem isEqPDPALMTraj_def (ω : ℕ → PrimalDual n m) :
    IsEqPDPALMTraj θ X A b Q β ω = ∀ k : ℕ, IsEqPDPALMStep θ X A b Q β (ω k) (ω (k + 1)) := rfl

end StepRelations

section StepIffs

variable {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {Λ : Set (EuclideanSpace ℝ (Fin m))} {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ}
  {hΛcv : Convex ℝ Λ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}

@[simp, grind =]
theorem isPDPALMStep_iff {ω ωNext : PrimalDual n m} :
    IsPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β ω ωNext ↔
      ωNext.snd = pdpDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
        ωNext.fst ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β ω.fst ω.snd ωNext.snd) X ωNext.fst :=
  Iff.rfl

@[simp, grind =]
theorem isPDPALMTraj_iff {ω : ℕ → PrimalDual n m} :
    IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω ↔
      ∀ k : ℕ, IsPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1)) := Iff.rfl

@[simp, grind =]
theorem isEqPDPALMStep_iff {ω ωNext : PrimalDual n m} :
    IsEqPDPALMStep θ X A b Q β ω ωNext ↔
      ωNext.snd = pdpEqDualUpdate A b β ω.snd ω.fst ∧
        ωNext.fst ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β ω.fst ω.snd ωNext.snd) X ωNext.fst :=
  Iff.rfl

@[simp, grind =]
theorem isEqPDPALMTraj_iff {ω : ℕ → PrimalDual n m} :
    IsEqPDPALMTraj θ X A b Q β ω ↔ ∀ k : ℕ, IsEqPDPALMStep θ X A b Q β (ω k) (ω (k + 1)) := Iff.rfl

/-- Equivalence between `IsPDPALMStep` on `eqDualCone m` and `IsEqPDPALMStep`. -/
theorem isPDPALMStep_eqDualCone_iff_isEqPDPALMStep (hne : (eqDualCone m).Nonempty)
    (hcl : IsClosed (eqDualCone m)) (hcv : Convex ℝ (eqDualCone m)) {ω ωNext : PrimalDual n m} :
    IsPDPALMStep θ X (eqDualCone m) hne hcl hcv A b Q β ω ωNext ↔
      IsEqPDPALMStep θ X A b Q β ω ωNext := by
  simp [isPDPALMStep_iff, isEqPDPALMStep_iff]

/-- Equivalence between `IsPDPALMTraj` on `eqDualCone m` and `IsEqPDPALMTraj`. -/
theorem isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (hne : (eqDualCone m).Nonempty)
    (hcl : IsClosed (eqDualCone m)) (hcv : Convex ℝ (eqDualCone m)) {ω : ℕ → PrimalDual n m} :
    IsPDPALMTraj θ X (eqDualCone m) hne hcl hcv A b Q β ω ↔ IsEqPDPALMTraj θ X A b Q β ω := by
  simp [isPDPALMTraj_iff, isEqPDPALMTraj_iff]

end StepIffs

/-- Unique solvability of the primal subproblem minimizing `pdpPrimalObj` over `X`. -/
theorem existsUnique_pdpPrimalStep {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXne : X.Nonempty) (hXcl : IsClosed X)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hβ : 0 < β) (hQ : Q.PosDef) (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    ∃! xNext : EuclideanSpace ℝ (Fin n),
      xNext ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β xk lam lamNext) X xNext := by
  have heq : pdpPrimalObj θ A b Q β xk lam lamNext =
      fun x ↦ θ x + quadRegTerm (Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam))
        ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ (β • (Aᵀ * A) + Q) xk x := by
    ext x; exact pdpPrimalObj_eq_add_quadRegTerm θ A b Q β xk lam lamNext x
  rw [heq]
  exact existsUnique_quadRegMinOn hXne hXcl hθ hθ_lsc _ _ (posDef_pdpPrimalMatrix A hβ hQ) xk

/-- Unique primal minimizer operator selecting the solution of `pdpPrimalObj` on `X`. -/
noncomputable def pdpPrimalStep {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hXne : X.Nonempty) (hXcl : IsClosed X)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (hβ : 0 < β) (hQ : Q.PosDef) (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (existsUnique_pdpPrimalStep hXne hXcl hθ hθ_lsc A b hβ hQ xk lam lamNext).choose

/-- Deterministic single-step operator of the `Λ`-projected penalty dual-primal ALM. -/
noncomputable def pdpStep {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hXne : X.Nonempty) (hXcl : IsClosed X)
    (Λ : Set (EuclideanSpace ℝ (Fin m))) (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ)
    (hΛcv : Convex ℝ Λ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (hβ : 0 < β) (hQ : Q.PosDef) (ω : PrimalDual n m) : PrimalDual n m :=
  let lamNext := pdpDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst
  mkPrimalDual (pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω.fst ω.snd lamNext) lamNext

/-- Concrete iterate sequence generated by `pdpStep` from initial iterate `ω₀`. -/
noncomputable def pdpIter {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hXne : X.Nonempty) (hXcl : IsClosed X)
    (Λ : Set (EuclideanSpace ℝ (Fin m))) (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ)
    (hΛcv : Convex ℝ Λ) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (hβ : 0 < β) (hQ : Q.PosDef) (ω₀ : PrimalDual n m) : ℕ → PrimalDual n m
  | 0 => ω₀
  | k + 1 => pdpStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ
      (pdpIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ k)

/-- Deterministic single-step operator of the unprojected equality-constraint ALM. -/
noncomputable def pdpEqStep {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hXne : X.Nonempty) (hXcl : IsClosed X)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (hβ : 0 < β) (hQ : Q.PosDef) (ω : PrimalDual n m) : PrimalDual n m :=
  let lamNext := pdpEqDualUpdate A b β ω.snd ω.fst
  mkPrimalDual (pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω.fst ω.snd lamNext) lamNext

/-- Concrete iterate sequence generated by `pdpEqStep` from initial iterate `ω₀`. -/
noncomputable def pdpEqIter {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hXne : X.Nonempty) (hXcl : IsClosed X)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (hβ : 0 < β) (hQ : Q.PosDef) (ω₀ : PrimalDual n m) : ℕ → PrimalDual n m
  | 0 => ω₀
  | k + 1 => pdpEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ
      (pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ k)

section IterProps

variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hXne : X.Nonempty) (hXcl : IsClosed X)
  {Λ : Set (EuclideanSpace ℝ (Fin m))} (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
  {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ConvexOn ℝ X θ) (hθ_lsc : LowerSemicontinuousOn θ X)
  {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hβ : 0 < β) (hQ : Q.PosDef)

/-- Membership `pdpPrimalStep ... ∈ X`. -/
theorem pdpPrimalStep_mem (xk : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ xk lam lamNext ∈ X :=
  (existsUnique_pdpPrimalStep hXne hXcl hθ hθ_lsc A b hβ hQ xk lam lamNext).choose_spec.1.1

/-- Optimality `IsMinOn (pdpPrimalObj ...) X (pdpPrimalStep ...)`. -/
theorem pdpPrimalStep_isMinOn (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (pdpPrimalObj θ A b Q β xk lam lamNext) X
      (pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ xk lam lamNext) :=
  (existsUnique_pdpPrimalStep hXne hXcl hθ hθ_lsc A b hβ hQ xk lam lamNext).choose_spec.1.2

/-- Unique characterization of `pdpPrimalStep`. -/
theorem pdpPrimalStep_eq_iff (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ xk lam lamNext = y ↔
      y ∈ X ∧ IsMinOn (pdpPrimalObj θ A b Q β xk lam lamNext) X y := by
  have hex := existsUnique_pdpPrimalStep hXne hXcl hθ hθ_lsc A b hβ hQ xk lam lamNext
  exact ⟨fun h ↦ h ▸ hex.choose_spec.1, fun hy ↦ (hex.choose_spec.2 y hy).symm⟩

/-- Definitional unfolding of `pdpStep`. -/
theorem pdpStep_def (ω : PrimalDual n m) :
    pdpStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω =
      mkPrimalDual (pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω.fst ω.snd
        (pdpDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst))
        (pdpDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst) := rfl

/-- `pdpStep` satisfies `IsPDPALMStep`. -/
theorem isPDPALMStep_pdpStep (ω : PrimalDual n m) :
    IsPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β ω
      (pdpStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω) :=
  ⟨rfl, (existsUnique_pdpPrimalStep hXne hXcl hθ hθ_lsc A b hβ hQ ω.fst ω.snd _).choose_spec.1⟩

@[simp, grind =]
theorem pdpIter_zero (ω₀ : PrimalDual n m) :
    pdpIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ 0 = ω₀ := rfl

@[simp, grind =]
theorem pdpIter_succ (ω₀ : PrimalDual n m) (k : ℕ) :
    pdpIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ (k + 1) =
      pdpStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ
        (pdpIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ k) := rfl

/-- Every `pdpIter` sequence is a valid `IsPDPALMTraj` trajectory. -/
theorem isPDPALMTraj_pdpIter (ω₀ : PrimalDual n m) :
    IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β
      (pdpIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀) :=
  fun _ ↦ isPDPALMStep_pdpStep hXne hXcl hΛne hΛcl hΛcv hθ hθ_lsc hβ hQ _

/-- Definitional unfolding of `pdpEqStep`. -/
theorem pdpEqStep_def (ω : PrimalDual n m) :
    pdpEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω =
      mkPrimalDual (pdpPrimalStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω.fst ω.snd
        (pdpEqDualUpdate A b β ω.snd ω.fst)) (pdpEqDualUpdate A b β ω.snd ω.fst) := rfl

/-- On `eqDualCone m`, `pdpStep` coincides with `pdpEqStep`. -/
@[simp, grind =]
theorem pdpStep_eqDualCone (hne : (eqDualCone m).Nonempty)
    (hcl : IsClosed (eqDualCone m)) (hcv : Convex ℝ (eqDualCone m)) (ω : PrimalDual n m) :
    pdpStep X hXne hXcl (eqDualCone m) hne hcl hcv θ hθ hθ_lsc A b Q β hβ hQ ω =
      pdpEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω := by simp [pdpStep_def, pdpEqStep_def]

/-- `pdpEqStep` satisfies `IsEqPDPALMStep`. -/
theorem isEqPDPALMStep_pdpEqStep (ω : PrimalDual n m) :
    IsEqPDPALMStep θ X A b Q β ω (pdpEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω) :=
  ⟨rfl, (existsUnique_pdpPrimalStep hXne hXcl hθ hθ_lsc A b hβ hQ ω.fst ω.snd _).choose_spec.1⟩

@[simp, grind =]
theorem pdpEqIter_zero (ω₀ : PrimalDual n m) :
    pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ 0 = ω₀ := rfl

@[simp, grind =]
theorem pdpEqIter_succ (ω₀ : PrimalDual n m) (k : ℕ) :
    pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ (k + 1) =
      pdpEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ
        (pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ k) := rfl

/-- On `eqDualCone m`, `pdpIter` coincides with `pdpEqIter` at every step. -/
@[simp, grind =]
theorem pdpIter_eqDualCone (hne : (eqDualCone m).Nonempty)
    (hcl : IsClosed (eqDualCone m)) (hcv : Convex ℝ (eqDualCone m))
    (ω₀ : PrimalDual n m) (k : ℕ) :
    pdpIter X hXne hXcl (eqDualCone m) hne hcl hcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ k =
      pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Every `pdpEqIter` sequence is a valid `IsEqPDPALMTraj` trajectory. -/
theorem isEqPDPALMTraj_pdpEqIter (ω₀ : PrimalDual n m) :
    IsEqPDPALMTraj θ X A b Q β (pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀) :=
  fun _ ↦ isEqPDPALMStep_pdpEqStep hXne hXcl hθ hθ_lsc hβ hQ _

end IterProps

end Algorithm

/-! ### 2. Proximal Subproblem Reformulations and Center-Scaling Counterexample -/

section ProximalReformulation

private lemma norm_toEuclideanLin_sq_le_opNorm_gram {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A u‖ ^ 2 ≤ ‖Aᵀ * A‖ * ‖u‖ ^ 2 := by
  have hmul : ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec u
  have hsq : ‖Matrix.toEuclideanLin A u‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmul 2
  have hgram : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self]
  calc ‖Matrix.toEuclideanLin A u‖ ^ 2
      ≤ (‖A‖ * ‖u‖) ^ 2 := hsq
    _ = (‖A‖ * ‖A‖) * ‖u‖ ^ 2 := by ring
    _ = ‖Aᵀ * A‖ * ‖u‖ ^ 2 := by rw [hgram]

/-- First proximal matrix choice `Q = τ I - β Aᵀ A` decoupling the primal subproblem into a
Euclidean proximal mapping. -/
def pdpProxMatrixOne {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  τ • (1 : Matrix (Fin n) (Fin n) ℝ) - β • (Aᵀ * A)

/-- Definitional unfolding of `pdpProxMatrixOne`. -/
theorem pdpProxMatrixOne_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β τ : ℝ) :
    pdpProxMatrixOne A β τ = τ • (1 : Matrix (Fin n) (Fin n) ℝ) - β • (Aᵀ * A) := rfl

/-- Positive definiteness of `pdpProxMatrixOne A β τ` when `0 < β` and `β * ‖Aᵀ * A‖ < τ`. -/
theorem posDef_pdpProxMatrixOne {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) :
    (pdpProxMatrixOne A β τ).PosDef := by
  have hsymm : (pdpProxMatrixOne A β τ).IsSymm := by
    rw [Matrix.IsSymm, pdpProxMatrixOne_def, transpose_sub, transpose_smul, transpose_one,
      transpose_smul, transpose_mul, transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hu_ne : u ≠ 0 := fun hu0 ↦ hx (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp) hu0)
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  have hsub_eq : pdpProxMatrixOne A β τ =
      τ • (1 : Matrix (Fin n) (Fin n) ℝ) + (-β) • (Aᵀ * A) := by
    rw [pdpProxMatrixOne_def, sub_eq_add_neg, neg_smul]
  rw [hstar, hux, ← quadForm_def, hsub_eq, quadForm_add_matrix, quadForm_smul_matrix,
    quadForm_smul_matrix, quadForm_one_ofLp, quadForm_gram_ofLp]
  have hbound := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_sq_le_opNorm_gram A u) hβ.le
  have hdiff_pos : 0 < (τ - β * ‖Aᵀ * A‖) * ‖u‖ ^ 2 := mul_pos (sub_pos.mpr hτ) hu_sq_pos
  linarith

/-- Constant-offset identity rewriting `pdpPrimalObj` at `Q = pdpProxMatrixOne A β τ` into a
Euclidean proximal objective whenever `τ ≠ 0`. -/
theorem pdpPrimalObj_proxOne_eq {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    let g := Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)
    pdpPrimalObj θ A b (pdpProxMatrixOne A β τ) β xk lam lamNext x =
      (θ x + (τ / 2) * ‖x - xk - τ⁻¹ • g‖ ^ 2) +
        (-⟪g, xk⟫_ℝ + ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ - (τ / 2) * ‖τ⁻¹ • g‖ ^ 2) := by
  intro g
  have hmat : β • (Aᵀ * A) + pdpProxMatrixOne A β τ = τ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [pdpProxMatrixOne_def, add_sub_cancel]
  rw [pdpPrimalObj_eq_combined_quadForm, hmat, quadForm_smul_matrix, quadForm_one_ofLp]
  have hlin : ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin A x - b⟫_ℝ =
      ⟪x - xk, g⟫_ℝ + ⟪g, xk⟫_ℝ - ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ := by
    have hadj : ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin A x⟫_ℝ = ⟪x, g⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose]
    have hx_split : ⟪x, g⟫_ℝ = ⟪x - xk, g⟫_ℝ + ⟪g, xk⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm g xk]
      ring
    rw [inner_sub_right, hadj, hx_split]
  rw [hlin, norm_sub_sq_real (x - xk) (τ⁻¹ • g), real_inner_smul_right]
  have hcancel : (τ / 2) * (2 * (τ⁻¹ * ⟪x - xk, g⟫_ℝ)) = ⟪x - xk, g⟫_ℝ := by field_simp [hτ]
  linarith

/-- Equivalence between minimizing `pdpPrimalObj` with `Q = pdpProxMatrixOne A β τ` over `X` and
minimizing `x ↦ θ x + (τ / 2) * ‖x - xk - τ⁻¹ • Aᵀ (2 • lamNext - lam)‖ ^ 2` when `0 < β` and
`β * ‖Aᵀ * A‖ < τ`. -/
theorem isMinOn_pdpPrimalObj_proxOne_iff {n m : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (pdpPrimalObj θ A b (pdpProxMatrixOne A β τ) β xk lam lamNext) X xStar ↔
      IsMinOn (fun x ↦ θ x + (τ / 2) *
        ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)‖ ^ 2) X xStar := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg hβ.le (norm_nonneg _)) hτ
  let g := Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)
  have hid := pdpPrimalObj_proxOne_eq θ A b β hτ_pos.ne' xk lam lamNext
  constructor <;> intro hmin x hx
  · have h := hmin hx
    change pdpPrimalObj θ A b (pdpProxMatrixOne A β τ) β xk lam lamNext xStar ≤
      pdpPrimalObj θ A b (pdpProxMatrixOne A β τ) β xk lam lamNext x at h
    rw [hid xStar, hid x] at h
    change θ xStar + (τ / 2) * ‖xStar - xk - τ⁻¹ • g‖ ^ 2 ≤
      θ x + (τ / 2) * ‖x - xk - τ⁻¹ • g‖ ^ 2
    linarith
  · have h := hmin hx
    change θ xStar + (τ / 2) * ‖xStar - xk - τ⁻¹ • g‖ ^ 2 ≤
      θ x + (τ / 2) * ‖x - xk - τ⁻¹ • g‖ ^ 2 at h
    change pdpPrimalObj θ A b (pdpProxMatrixOne A β τ) β xk lam lamNext xStar ≤
      pdpPrimalObj θ A b (pdpProxMatrixOne A β τ) β xk lam lamNext x
    rw [hid xStar, hid x]
    linarith

/-- Second proximal matrix choice `Q = β (τ I - Aᵀ A)` decoupling the primal subproblem into a
Euclidean proximal mapping with weight `τ * β`. -/
def pdpProxMatrixTwo {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  β • (τ • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A)

/-- Definitional unfolding of `pdpProxMatrixTwo`. -/
theorem pdpProxMatrixTwo_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β τ : ℝ) :
    pdpProxMatrixTwo A β τ = β • (τ • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A) := rfl

/-- Scaling relation `pdpProxMatrixTwo A β τ = pdpProxMatrixOne A β (τ * β)`. -/
theorem pdpProxMatrixTwo_eq_pdpProxMatrixOne {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (β τ : ℝ) : pdpProxMatrixTwo A β τ = pdpProxMatrixOne A β (τ * β) := by
  rw [pdpProxMatrixTwo_def, pdpProxMatrixOne_def, smul_sub, smul_smul, mul_comm β τ]

/-- Positive definiteness of `pdpProxMatrixTwo A β τ` when `0 < β` and `‖Aᵀ * A‖ < τ`. -/
theorem posDef_pdpProxMatrixTwo {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {β τ : ℝ} (hβ : 0 < β) (hτ : ‖Aᵀ * A‖ < τ) :
    (pdpProxMatrixTwo A β τ).PosDef := by
  rw [pdpProxMatrixTwo_eq_pdpProxMatrixOne]
  exact posDef_pdpProxMatrixOne A hβ (by simpa [mul_comm] using mul_lt_mul_of_pos_left hτ hβ)

/-- Sharp proximal reformulation for `Q = pdpProxMatrixTwo A β τ` when `0 < β` and
`‖Aᵀ * A‖ < τ`, with center `xk + (τ * β)⁻¹ • Aᵀ (2 • lamNext - lam)`. -/
theorem isMinOn_pdpPrimalObj_proxTwo_iff {n m : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : ‖Aᵀ * A‖ < τ) (xk : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (pdpPrimalObj θ A b (pdpProxMatrixTwo A β τ) β xk lam lamNext) X xStar ↔
      IsMinOn (fun x ↦ θ x + (τ * β / 2) *
        ‖x - (xk + (τ * β)⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam))‖ ^ 2)
        X xStar := by
  rw [pdpProxMatrixTwo_eq_pdpProxMatrixOne]
  have hτβ : β * ‖Aᵀ * A‖ < τ * β := by simpa [mul_comm] using mul_lt_mul_of_pos_left hτ hβ
  rw [isMinOn_pdpPrimalObj_proxOne_iff θ X A b hβ hτβ xk lam lamNext xStar]
  have hfn : (fun x ↦ θ x + (τ * β / 2) *
      ‖x - xk - (τ * β)⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)‖ ^ 2) =
      (fun x ↦ θ x + (τ * β / 2) *
        ‖x - (xk + (τ * β)⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam))‖ ^ 2) := by
    ext x
    rw [sub_sub]
  rw [hfn]

/-- Counterexample on `1`-dimensional Euclidean carriers satisfying all standing assumptions
(`X = Set.univ`, `θ = 0`, `A = 1`, `b = 0`, `β = 2`, `τ = 2 > ‖Aᵀ * A‖`): minimizing `pdpPrimalObj`
with `Q = pdpProxMatrixTwo A β τ` has unique minimizer `0`, whereas the unscaled `τ⁻¹` shift
formula does not attain its minimum at `0`. -/
theorem erratum_pdpProxTwo_center_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let β : ℝ := 2
    let τ : ℝ := 2
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let lam : EuclideanSpace ℝ (Fin 1) := 0
    let lamNext : EuclideanSpace ℝ (Fin 1) := pdpEqDualUpdate A b β lam xk
    0 < β ∧ ‖Aᵀ * A‖ < τ ∧ (pdpProxMatrixTwo A β τ).PosDef ∧
      (viSolutionSet θ X (eqDualCone 1) A b).Nonempty ∧
      IsMinOn (pdpPrimalObj θ A b (pdpProxMatrixTwo A β τ) β xk lam lamNext) X 0 ∧
      ¬ IsMinOn (fun x ↦ θ x + (τ * β / 2) *
        ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)‖ ^ 2) X 0 := by
  intro X θ A b β τ xk lam lamNext
  have hβ : 0 < β := by norm_num [β]
  have hnormA : ‖Aᵀ * A‖ < τ := by
    have hdiag : Aᵀ * A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      simp [A, Matrix.diagonal_one]
    rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_const (1 : ℝ)]
    norm_num [τ]
  have hposDef : (pdpProxMatrixTwo A β τ).PosDef := posDef_pdpProxMatrixTwo A hβ hnormA
  have hsol : (viSolutionSet θ X (eqDualCone 1) A b).Nonempty := by
    refine ⟨0, mem_viSolutionSet_iff.mpr ⟨⟨trivial, mem_eqDualCone _⟩, fun ω _ ↦ ?_⟩⟩
    rw [WithLp.prod_inner_apply]
    simp [θ, b]
  have hcenter_true :
      xk + (τ * β)⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam) = 0 := by
    ext i; fin_cases i; simp [xk, lam, lamNext, pdpEqDualUpdate_def, A, b, β, τ]; norm_num
  have hmin_true :
      IsMinOn (pdpPrimalObj θ A b (pdpProxMatrixTwo A β τ) β xk lam lamNext) X 0 := by
    rw [isMinOn_pdpPrimalObj_proxTwo_iff θ X A b hβ hnormA xk lam lamNext 0, hcenter_true]
    intro x _
    have hnn : 0 ≤ (τ * β / 2) * ‖x - 0‖ ^ 2 := by positivity
    change θ 0 + (τ * β / 2) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 ≤
      θ x + (τ * β / 2) * ‖x - 0‖ ^ 2
    simp only [θ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    exact hnn
  have hnot_min_lit : ¬ IsMinOn (fun x ↦ θ x + (τ * β / 2) *
      ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)‖ ^ 2) X 0 := by
    intro hmin_lit
    let xLit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
    have hle := hmin_lit (show xLit ∈ X from trivial)
    change θ 0 + (τ * β / 2) *
        ‖(0 : EuclideanSpace ℝ (Fin 1)) - xk -
          τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)‖ ^ 2 ≤
      θ xLit + (τ * β / 2) *
        ‖xLit - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)‖ ^ 2 at hle
    have hzero_vec :
        xLit - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam) = 0 := by
      ext i; fin_cases i; simp [xLit, xk, lam, lamNext, pdpEqDualUpdate_def, A, b, β, τ]; norm_num
    have hone_vec :
        (0 : EuclideanSpace ℝ (Fin 1)) - xk -
          τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam) = xk := by
      ext i; fin_cases i; simp [xk, lam, lamNext, pdpEqDualUpdate_def, A, b, β, τ]; norm_num
    have hxk_sq : ‖xk‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [xk]
    rw [hzero_vec, hone_vec, norm_zero, hxk_sq] at hle
    norm_num [θ, τ, β] at hle
  exact ⟨hβ, hnormA, hposDef, hsol, hmin_true, hnot_min_lit⟩

end ProximalReformulation

/-! ### 3. Block Metric Matrix, Contraction, Convergence, and Ergodic Rate -/

section Convergence

/-- Block metric matrix `H = [[β Aᵀ A + Q, -Aᵀ], [-A, β⁻¹ I]]`. -/
noncomputable def pdpMetricMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (β • (Aᵀ * A) + Q) (-Aᵀ) (-A) (β⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional unfolding of `pdpMetricMatrix`. -/
theorem pdpMetricMatrix_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    pdpMetricMatrix A Q β =
      Matrix.fromBlocks (β • (Aᵀ * A) + Q) (-Aᵀ) (-A) (β⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl

/-- Symmetry of `pdpMetricMatrix A Q β` whenever `Q` is symmetric. -/
theorem isSymm_pdpMetricMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (β : ℝ) (hQ : Q.IsSymm) :
    (pdpMetricMatrix A Q β).IsSymm := by
  simp only [Matrix.IsSymm, pdpMetricMatrix_def, Matrix.fromBlocks_transpose,
    (isSymm_pdpPrimalMatrix A β hQ).eq, transpose_neg, transpose_transpose,
    transpose_smul, transpose_one]

private lemma dotProduct_pdpMetricMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (u v : PrimalDual n m) :
    dotProduct (primalDualEquiv n m u).ofLp
        ((pdpMetricMatrix A Q β).mulVec (primalDualEquiv n m v).ofLp) =
      ⟪u.fst, Matrix.toEuclideanLin (β • (Aᵀ * A) + Q) v.fst -
          Matrix.toEuclideanLin Aᵀ v.snd⟫_ℝ +
        ⟪u.snd, -(Matrix.toEuclideanLin A v.fst) + β⁻¹ • v.snd⟫_ℝ := by
  have hsum_dot : ∀ (a₁ b₁ : Fin n → ℝ) (a₂ b₂ : Fin m → ℝ),
      dotProduct (Sum.elim a₁ a₂) (Sum.elim b₁ b₂) = dotProduct a₁ b₁ + dotProduct a₂ b₂ :=
    fun _ _ _ _ ↦ by simp [dotProduct, Fintype.sum_sum_type]
  have hdot_id : dotProduct u.snd.ofLp v.snd.ofLp = ⟪u.snd, v.snd⟫_ℝ := by
    have hid := (inner_toEuclideanLin_right (1 : Matrix (Fin m) (Fin m) ℝ) u.snd v.snd).symm
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) v.snd = v.snd := by
      ext j; simp
    rwa [one_mulVec, hone] at hid
  rw [ofLp_primalDualEquiv, ofLp_primalDualEquiv, pdpMetricMatrix_def,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hsum_dot]
  congr 1
  · rw [inner_sub_right, inner_toEuclideanLin_right, inner_toEuclideanLin_right,
      dotProduct_add, neg_mulVec, dotProduct_neg, sub_eq_add_neg]
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, inner_toEuclideanLin_right,
      dotProduct_add, neg_mulVec, dotProduct_neg, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, hdot_id]

/-- Explicit sum-of-squares decomposition of `quadForm (pdpMetricMatrix A Q β)` for `0 < β`. -/
theorem quadForm_pdpMetricMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) (ω : PrimalDual n m) :
    quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m ω).ofLp =
      ‖(Real.sqrt β)⁻¹ • ω.snd - Real.sqrt β • Matrix.toEuclideanLin A ω.fst‖ ^ 2 +
        quadForm Q ω.fst.ofLp := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsq_sqrt : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  rw [quadForm_def, dotProduct_pdpMetricMatrix]
  rw [inner_sub_right, inner_toEuclideanLin_right, ← quadForm_def, quadForm_add_matrix,
    quadForm_smul_matrix, quadForm_gram_ofLp, ← inner_toEuclideanLin_transpose,
    inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm ω.snd (Matrix.toEuclideanLin A ω.fst)]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsβ.le),
    Real.norm_of_nonneg hsβ.le, mul_pow, mul_pow, inv_pow, hsq_sqrt,
    real_inner_smul_left, real_inner_smul_right]
  have hcancel : (Real.sqrt β)⁻¹ * (Real.sqrt β * ⟪ω.snd, Matrix.toEuclideanLin A ω.fst⟫_ℝ) =
      ⟪ω.snd, Matrix.toEuclideanLin A ω.fst⟫_ℝ := by
    rw [← mul_assoc, inv_mul_cancel₀ hsβ.ne', one_mul]
  rw [hcancel]
  ring

/-- Positive definiteness of `pdpMetricMatrix A Q β` when `0 < β` and `Q` is positive definite. -/
theorem posDef_pdpMetricMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hβ : 0 < β) (hQ : Q.PosDef) :
    (pdpMetricMatrix A Q β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_pdpMetricMatrix A β (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)))
    fun v hv ↦ ?_
  let u : EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 v
  let ω : PrimalDual n m := (primalDualEquiv n m).symm u
  have hω_ofLp : (primalDualEquiv n m ω).ofLp = v := by simp [ω, u]
  have hstar : star v = (primalDualEquiv n m ω).ofLp := by rw [hω_ofLp]; rfl
  rw [hstar, ← hω_ofLp, ← quadForm_def, quadForm_pdpMetricMatrix A Q hβ ω]
  by_cases hfst : ω.fst = 0
  · have hsnd : ω.snd ≠ 0 := by
      intro hsnd0
      apply hv
      have hω0 : ω = 0 := by rw [← mkPrimalDual_fst_snd ω, hfst, hsnd0, mkPrimalDual_zero]
      rw [← hω_ofLp, hω0, map_zero]; rfl
    have hsβ_inv : 0 < (Real.sqrt β)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hβ)
    have hsmul_ne : (Real.sqrt β)⁻¹ • ω.snd ≠ 0 := smul_ne_zero hsβ_inv.ne' hsnd
    rw [hfst, map_zero, smul_zero, sub_zero]
    have hzfst : (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 := rfl
    rw [hzfst, quadForm_zero, add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hsmul_ne)
  · have hfst_ofLp : ω.fst.ofLp ≠ 0 := fun h0 ↦ hfst (WithLp.ofLp_injective 2 h0)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (quadForm_pos_of_posDef hQ hfst_ofLp)

section Trajectories

variable {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
variable {Λ : Set (EuclideanSpace ℝ (Fin m))}
  {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
variable {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
variable {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}

/-- Step variational inequality for any trajectory `ω` of the `Λ`-projected single-block penalty
dual-primal ALM. -/
theorem pdp_step_variational_ineq (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ omegaSet X Λ ∧
      ∀ ωRef ∈ omegaSet X Λ,
        dotProduct (primalDualEquiv n m (ωRef - ω (k + 1))).ofLp
            ((pdpMetricMatrix A Q β).mulVec (primalDualEquiv n m (ω k - ω (k + 1))).ofLp) ≤
          θ ωRef.fst - θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), saddleOperator A b (ω (k + 1))⟫_ℝ := by
  obtain ⟨hlam_eq, hx_mem, hx_min⟩ := hω k
  have hlam_mem : (ω (k + 1)).snd ∈ Λ := hlam_eq ▸ pdpDualUpdate_mem Λ hΛne hΛcl hΛcv A b β _ _
  refine ⟨⟨hx_mem, hlam_mem⟩, fun ωRef ⟨hxRef, hlamRef⟩ ↦ ?_⟩
  have hM_psd : (β • (Aᵀ * A) + Q).PosSemidef :=
    posSemidef_pdpPrimalMatrix A hβ.le hQ.posSemidef
  have hmin_reg : IsMinOn (fun x ↦ θ x +
      quadRegTerm (Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • (ω (k + 1)).snd - (ω k).snd))
        ⟪(2 : ℝ) • (ω (k + 1)).snd - (ω k).snd, b⟫_ℝ (β • (Aᵀ * A) + Q) (ω k).fst x)
      X (ω (k + 1)).fst := by
    intro x hx
    have h := hx_min hx
    change pdpPrimalObj θ A b Q β (ω k).fst (ω k).snd (ω (k + 1)).snd (ω (k + 1)).fst ≤
      pdpPrimalObj θ A b Q β (ω k).fst (ω k).snd (ω (k + 1)).snd x at h
    rwa [pdpPrimalObj_eq_add_quadRegTerm, pdpPrimalObj_eq_add_quadRegTerm] at h
  have hprimal_vi := ((isMinOn_add_quadRegTerm_iff hθ _ _ hM_psd (ω k).fst).mp
    ⟨hx_mem, hmin_reg⟩).2 ωRef.fst hxRef
  have hprimal_vec :
      -(Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • (ω (k + 1)).snd - (ω k).snd)) +
        Matrix.toEuclideanLin (β • (Aᵀ * A) + Q) ((ω (k + 1)).fst - (ω k).fst) =
      -(Matrix.toEuclideanLin Aᵀ (ω (k + 1)).snd) -
        (Matrix.toEuclideanLin (β • (Aᵀ * A) + Q) ((ω k).fst - (ω (k + 1)).fst) -
          Matrix.toEuclideanLin Aᵀ ((ω k).snd - (ω (k + 1)).snd)) := by
    have htwo : (2 : ℝ) • (ω (k + 1)).snd - (ω k).snd =
        (ω (k + 1)).snd - ((ω k).snd - (ω (k + 1)).snd) := by rw [two_smul]; abel
    have hrev : (ω (k + 1)).fst - (ω k).fst = -((ω k).fst - (ω (k + 1)).fst) :=
      (neg_sub (ω k).fst (ω (k + 1)).fst).symm
    rw [htwo, hrev, map_sub, map_neg]; abel
  rw [hprimal_vec, inner_sub_right] at hprimal_vi
  have hdual_raw := inner_sub_projDualCone_dual_step_nonneg Λ hΛne hΛcl hΛcv
    (ω k).snd (Matrix.toEuclideanLin A (ω k).fst - b) hβ hlamRef
  dsimp only at hdual_raw
  rw [← pdpDualUpdate_def, ← hlam_eq] at hdual_raw
  have hdual_vec :
      (Matrix.toEuclideanLin A (ω k).fst - b) + β⁻¹ • ((ω (k + 1)).snd - (ω k).snd) =
      (Matrix.toEuclideanLin A (ω (k + 1)).fst - b) -
        (-(Matrix.toEuclideanLin A ((ω k).fst - (ω (k + 1)).fst)) +
          β⁻¹ • ((ω k).snd - (ω (k + 1)).snd)) := by
    have hrev : (ω (k + 1)).snd - (ω k).snd = -((ω k).snd - (ω (k + 1)).snd) :=
      (neg_sub (ω k).snd (ω (k + 1)).snd).symm
    rw [hrev, smul_neg, map_sub]; abel
  rw [hdual_vec, inner_sub_right] at hdual_raw
  rw [dotProduct_pdpMetricMatrix, WithLp.prod_inner_apply]
  change ⟪ωRef.fst - (ω (k + 1)).fst,
      Matrix.toEuclideanLin (β • (Aᵀ * A) + Q) ((ω k).fst - (ω (k + 1)).fst) -
        Matrix.toEuclideanLin Aᵀ ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ +
    ⟪ωRef.snd - (ω (k + 1)).snd,
      -(Matrix.toEuclideanLin A ((ω k).fst - (ω (k + 1)).fst)) +
        β⁻¹ • ((ω k).snd - (ω (k + 1)).snd)⟫_ℝ ≤
    θ ωRef.fst - θ (ω (k + 1)).fst +
      (⟪ωRef.fst - (ω (k + 1)).fst, -(Matrix.toEuclideanLin Aᵀ (ω (k + 1)).snd)⟫_ℝ +
        ⟪ωRef.snd - (ω (k + 1)).snd, Matrix.toEuclideanLin A (ω (k + 1)).fst - b⟫_ℝ)
  linarith

/-- Specialization of `pdp_step_variational_ineq` to `IsEqPDPALMTraj` on `eqDualCone m`. -/
theorem pdpEq_step_variational_ineq (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsEqPDPALMTraj θ X A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ omegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ omegaSet X (eqDualCone m),
        dotProduct (primalDualEquiv n m (ωRef - ω (k + 1))).ofLp
            ((pdpMetricMatrix A Q β).mulVec (primalDualEquiv n m (ω k - ω (k + 1))).ofLp) ≤
          θ ωRef.fst - θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), saddleOperator A b (ω (k + 1))⟫_ℝ :=
  pdp_step_variational_ineq hθ hβ hQ
    ((isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) k

/-- Three-point variational inequality for any trajectory `ω` of the `Λ`-projected single-block
penalty dual-primal ALM. -/
theorem pdp_three_point_ineq (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ omegaSet X Λ ∧
      ∀ ωRef ∈ omegaSet X Λ,
        (1 / 2) *
            (quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ωRef - ω (k + 1))).ofLp -
              quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ωRef - ω k)).ofLp) +
          (1 / 2) *
            quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω k - ω (k + 1))).ofLp ≤
          θ ωRef.fst - θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), saddleOperator A b ωRef⟫_ℝ := by
  obtain ⟨hmem, hvi⟩ := pdp_step_variational_ineq hθ hβ hQ hω k
  have hH_symm : (pdpMetricMatrix A Q β).IsSymm :=
    isSymm_pdpMetricMatrix A β (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
  refine ⟨hmem, fun ωRef hωRef ↦ ?_⟩
  have hstep := hvi ωRef hωRef
  rw [inner_saddleOperator_eq A b ωRef (ω (k + 1))] at hstep
  have hpol := quadForm_polarization_three hH_symm (primalDualEquiv n m ωRef).ofLp
    (primalDualEquiv n m (ω k)).ofLp (primalDualEquiv n m (ω (k + 1))).ofLp
  have hsub : ∀ p q : PrimalDual n m,
      (primalDualEquiv n m p).ofLp - (primalDualEquiv n m q).ofLp =
        (primalDualEquiv n m (p - q)).ofLp := by
    intro p q; rw [← WithLp.ofLp_sub, ← map_sub]
  rw [hsub, hsub, hsub] at hpol
  linarith

/-- Specialization of `pdp_three_point_ineq` to `IsEqPDPALMTraj` on `eqDualCone m`. -/
theorem pdpEq_three_point_ineq (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsEqPDPALMTraj θ X A b Q β ω) (k : ℕ) :
    ω (k + 1) ∈ omegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ omegaSet X (eqDualCone m),
        (1 / 2) *
            (quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ωRef - ω (k + 1))).ofLp -
              quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ωRef - ω k)).ofLp) +
          (1 / 2) *
            quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω k - ω (k + 1))).ofLp ≤
          θ ωRef.fst - θ (ω (k + 1)).fst +
            ⟪ωRef - ω (k + 1), saddleOperator A b ωRef⟫_ℝ :=
  pdp_three_point_ineq hθ hβ hQ
    ((isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) k

/-- Strict `H`-weighted Fejér contraction inequality for `IsPDPALMTraj` on `viSolutionSet`. -/
theorem pdp_fejer_contraction (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω)
    {ωStar : PrimalDual n m} (hωStar : ωStar ∈ viSolutionSet θ X Λ A b) (k : ℕ) :
    quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω (k + 1) - ωStar)).ofLp ≤
      quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω k - ωStar)).ofLp -
        quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω k - ω (k + 1))).ofLp := by
  obtain ⟨hStar_mem, hStar_vi⟩ := mem_viSolutionSet_iff.mp hωStar
  obtain ⟨hk_mem, h3pt⟩ := pdp_three_point_ineq hθ hβ hQ hω k
  have hineq := h3pt ωStar hStar_mem
  have hopt := hStar_vi (ω (k + 1)) hk_mem
  have hneg_inner : ⟪ωStar - ω (k + 1), saddleOperator A b ωStar⟫_ℝ =
      -⟪ω (k + 1) - ωStar, saddleOperator A b ωStar⟫_ℝ := by
    rw [← neg_sub (ω (k + 1)) ωStar, inner_neg_left]
  have hrev : ∀ p q : PrimalDual n m,
      quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (p - q)).ofLp =
        quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (q - p)).ofLp := by
    intro p q; rw [← neg_sub q p, map_neg]; exact quadForm_neg _ _
  rw [hneg_inner, hrev ωStar (ω (k + 1)), hrev ωStar (ω k)] at hineq
  linarith

/-- Specialization of `pdp_fejer_contraction` to `IsEqPDPALMTraj` on `eqDualCone m`. -/
theorem pdpEq_fejer_contraction (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsEqPDPALMTraj θ X A b Q β ω)
    {ωStar : PrimalDual n m} (hωStar : ωStar ∈ viSolutionSet θ X (eqDualCone m) A b) (k : ℕ) :
    quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω (k + 1) - ωStar)).ofLp ≤
      quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω k - ωStar)).ofLp -
        quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ω k - ω (k + 1))).ofLp :=
  pdp_fejer_contraction hθ hβ hQ
    ((isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of any `IsPDPALMTraj` trajectory. -/
theorem pdp_isMetricQuasiFejer (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) :
    IsMetricQuasiFejer (pdpMetricMatrix A Q β)
      (primalDualEquiv n m '' viSolutionSet θ X Λ A b)
      (fun k ↦ primalDualEquiv n m (ω k)) := by
  refine isMetricQuasiFejer_of_contraction (posDef_pdpMetricMatrix A hβ hQ).posSemidef ?_
  rintro _ ⟨ωStar, hωStar, rfl⟩ k
  simp only [← map_sub]
  exact pdp_fejer_contraction hθ hβ hQ hω hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of any `IsEqPDPALMTraj` trajectory on `eqDualCone m`. -/
theorem pdpEq_isMetricQuasiFejer (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsEqPDPALMTraj θ X A b Q β ω) :
    IsMetricQuasiFejer (pdpMetricMatrix A Q β)
      (primalDualEquiv n m '' viSolutionSet θ X (eqDualCone m) A b)
      (fun k ↦ primalDualEquiv n m (ω k)) :=
  pdp_isMetricQuasiFejer hθ hβ hQ
    ((isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω)

/-- Global iterate convergence of the `Λ`-projected single-block penalty dual-primal ALM to a
variational inequality saddle point `ωBar ∈ viSolutionSet θ X Λ A b`. -/
theorem pdp_tendsto_viSolutionSet (hXcl : IsClosed X) (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ)
    (hΛcv : Convex ℝ Λ) (hθ : ConvexOn ℝ X θ) (hθ_lsc : LowerSemicontinuousOn θ X)
    (hβ : 0 < β) (hQ : Q.PosDef) (hsol : (viSolutionSet θ X Λ A b).Nonempty)
    {ω : ℕ → PrimalDual n m} (hω : IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) :
    ∃ ωBar ∈ viSolutionSet θ X Λ A b, Tendsto ω atTop (𝓝 ωBar) := by
  let M := pdpMetricMatrix A Q β
  have hM : M.PosDef := posDef_pdpMetricMatrix A hβ hQ
  let U : Set (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
    primalDualEquiv n m '' viSolutionSet θ X Λ A b
  let u : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin m) := fun k ↦ primalDualEquiv n m (ω k)
  have hU : U.Nonempty := hsol.image _
  have hcontr : ∀ z ∈ U, ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤
      quadForm M (u k - z).ofLp - quadForm M (u k - u (k + 1)).ofLp := by
    rintro _ ⟨ωStar, hωStar, rfl⟩ k
    simp only [u, ← map_sub]
    exact pdp_fejer_contraction hθ hβ hQ hω hωStar k
  obtain ⟨-, -, -, hdiff_zero, hlim_of_subseq⟩ := tendsto_of_metric_fejer_contraction hM hU hcontr
  obtain ⟨uLim, ⟨ωLim, hωLim, rfl⟩, huLim⟩ := hlim_of_subseq fun uBar φ hφ hsub ↦ by
    let ωBar : PrimalDual n m := (primalDualEquiv n m).symm uBar
    have huBar_eq : primalDualEquiv n m ωBar = uBar :=
      (primalDualEquiv n m).apply_symm_apply uBar
    have hsub_ω : Tendsto (fun j ↦ ω (φ j + 1)) atTop (𝓝 ωBar) := by
      have h := ((primalDualEquiv n m).symm.continuous.tendsto uBar).comp hsub
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, u] using h
    have hmem_each : ∀ j : ℕ, ω (φ j + 1) ∈ omegaSet X Λ :=
      fun j ↦ (pdp_step_variational_ineq hθ hβ hQ hω (φ j)).1
    have hωBar_mem : ωBar ∈ omegaSet X Λ :=
      (isClosed_omegaSet hXcl hΛcl).mem_of_tendsto hsub_ω (Eventually.of_forall hmem_each)
    have hωBar_vi : ωBar ∈ viSolutionSet θ X Λ A b := by
      rw [mem_viSolutionSet_iff]
      refine ⟨hωBar_mem, fun ωRef hωRef ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      set δ : ℝ := -(θ ωRef.fst - θ ωBar.fst + ⟪ωRef - ωBar, saddleOperator A b ωBar⟫_ℝ)
      have hδ_pos : 0 < δ := neg_pos.mpr hlt
      have hsub_fst : Tendsto (fun j ↦ (ω (φ j + 1)).fst) atTop (𝓝 ωBar.fst) :=
        ((WithLp.fstL 2 ℝ _ _).continuous.tendsto ωBar).comp hsub_ω
      have hsub_fst_X : Tendsto (fun j ↦ (ω (φ j + 1)).fst) atTop (𝓝[X] ωBar.fst) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsub_fst, Eventually.of_forall fun j ↦ (hmem_each j).1⟩
      have hev_lsc : ∀ᶠ j in atTop, θ ωBar.fst - δ / 3 < θ (ω (φ j + 1)).fst :=
        hsub_fst_X.eventually (hθ_lsc ωBar.fst hωBar_mem.1 (θ ωBar.fst - δ / 3) (by linarith))
      have hcont_F : Tendsto
          (fun j ↦ ⟪ωRef - ω (φ j + 1), saddleOperator A b (ω (φ j + 1))⟫_ℝ)
          atTop (𝓝 ⟪ωRef - ωBar, saddleOperator A b ωBar⟫_ℝ) :=
        (tendsto_const_nhds.sub hsub_ω).inner
          (((continuous_saddleOperator A b).tendsto ωBar).comp hsub_ω)
      have hstep_sub : Tendsto (fun j ↦ u (φ j) - u (φ j + 1)) atTop (𝓝 0) :=
        hdiff_zero.comp hφ.tendsto_atTop
      let LM : EuclideanSpace ℝ (Fin n ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
        (Matrix.toEuclideanLin M).toContinuousLinearMap
      have hM_zero : Tendsto (fun j ↦
          ⟪primalDualEquiv n m (ωRef - ω (φ j + 1)), LM (u (φ j) - u (φ j + 1))⟫_ℝ)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ primalDualEquiv n m (ωRef - ω (φ j + 1))) atTop
            (𝓝 (primalDualEquiv n m (ωRef - ωBar))) :=
          ((primalDualEquiv n m).continuous.tendsto (ωRef - ωBar)).comp
            (tendsto_const_nhds.sub hsub_ω)
        have h2 : Tendsto (fun j ↦ LM (u (φ j) - u (φ j + 1))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, map_zero] using (LM.continuous.tendsto 0).comp hstep_sub
        simpa only [inner_zero_right] using h1.inner h2
      have hev_F : ∀ᶠ j in atTop,
          ⟪ωRef - ω (φ j + 1), saddleOperator A b (ω (φ j + 1))⟫_ℝ <
            ⟪ωRef - ωBar, saddleOperator A b ωBar⟫_ℝ + δ / 3 :=
        hcont_F.eventually (gt_mem_nhds (by linarith))
      have hev_M : ∀ᶠ j in atTop,
          -(δ / 3) < ⟪primalDualEquiv n m (ωRef - ω (φ j + 1)),
            LM (u (φ j) - u (φ j + 1))⟫_ℝ :=
        hM_zero.eventually (lt_mem_nhds (by linarith))
      obtain ⟨j, ⟨hj_lsc, hj_F⟩, hj_M⟩ := ((hev_lsc.and hev_F).and hev_M).exists
      have hstep_j := (pdp_step_variational_ineq hθ hβ hQ hω (φ j)).2 ωRef hωRef
      have hdot_eq : dotProduct (primalDualEquiv n m (ωRef - ω (φ j + 1))).ofLp
          (M.mulVec (primalDualEquiv n m (ω (φ j) - ω (φ j + 1))).ofLp) =
          ⟪primalDualEquiv n m (ωRef - ω (φ j + 1)), LM (u (φ j) - u (φ j + 1))⟫_ℝ := by
        have hu_sub : primalDualEquiv n m (ω (φ j) - ω (φ j + 1)) = u (φ j) - u (φ j + 1) :=
          map_sub _ _ _
        rw [hu_sub, ← inner_toEuclideanLin_right]; rfl
      change dotProduct (primalDualEquiv n m (ωRef - ω (φ j + 1))).ofLp
        (M.mulVec (primalDualEquiv n m (ω (φ j) - ω (φ j + 1))).ofLp) ≤
        θ ωRef.fst - θ (ω (φ j + 1)).fst +
          ⟪ωRef - ω (φ j + 1), saddleOperator A b (ω (φ j + 1))⟫_ℝ at hstep_j
      rw [hdot_eq] at hstep_j
      linarith
    exact ⟨ωBar, hωBar_vi, huBar_eq⟩
  refine ⟨ωLim, hωLim, ?_⟩
  have h := ((primalDualEquiv n m).symm.continuous.tendsto (primalDualEquiv n m ωLim)).comp huLim
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply, u] using h

/-- Specialization of `pdp_tendsto_viSolutionSet` to `IsEqPDPALMTraj` on `eqDualCone m`. -/
theorem pdpEq_tendsto_viSolutionSet (hXcl : IsClosed X) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (hβ : 0 < β) (hQ : Q.PosDef)
    (hsol : (viSolutionSet θ X (eqDualCone m) A b).Nonempty)
    {ω : ℕ → PrimalDual n m} (hω : IsEqPDPALMTraj θ X A b Q β ω) :
    ∃ ωBar ∈ viSolutionSet θ X (eqDualCone m) A b, Tendsto ω atTop (𝓝 ωBar) :=
  pdp_tendsto_viSolutionSet hXcl (eqDualCone_nonempty m) (isClosed_eqDualCone m)
    (convex_eqDualCone m) hθ hθ_lsc hβ hQ hsol
    ((isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω)

/-- Worst-case $O(1/t)$ ergodic variational convergence rate for `IsPDPALMTraj`. -/
theorem pdp_ergodic_rate (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω) (t : ℕ) :
    ADMM.ergodicAvg ω (t + 1) ∈ omegaSet X Λ ∧
      ∀ ωRef ∈ omegaSet X Λ,
        θ (ADMM.ergodicAvg ω (t + 1)).fst - θ ωRef.fst +
          ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ωRef - ω 0)).ofLp := by
  have hN_pos : 0 < t + 1 := Nat.succ_pos t
  have hmem_each : ∀ k : ℕ, ω (k + 1) ∈ omegaSet X Λ :=
    fun k ↦ (pdp_three_point_ineq hθ hβ hQ hω k).1
  refine ⟨ADMM.ergodicAvg_mem_of_convex (convex_omegaSet hθ.1 hΛcv) hN_pos fun k _ ↦ hmem_each k,
    fun ωRef hωRef ↦ ?_⟩
  let H := pdpMetricMatrix A Q β
  have hH_psd : H.PosSemidef := (posDef_pdpMetricMatrix A hβ hQ).posSemidef
  let d : ℕ → ℝ := fun k ↦ (1 / 2) * quadForm H (primalDualEquiv n m (ωRef - ω k)).ofLp
  have hstep_le : ∀ k : ℕ,
      θ (ω (k + 1)).fst - θ ωRef.fst +
        ⟪ω (k + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ ≤ d k - d (k + 1) := by
    intro k
    have h3pt := (pdp_three_point_ineq hθ hβ hQ hω k).2 ωRef hωRef
    have hnn : 0 ≤ (1 / 2) * quadForm H (primalDualEquiv n m (ω k - ω (k + 1))).ofLp :=
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posSemidef hH_psd _)
    have hneg_in : ⟪ωRef - ω (k + 1), saddleOperator A b ωRef⟫_ℝ =
        -⟪ω (k + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ := by
      rw [← neg_sub (ω (k + 1)) ωRef, inner_neg_left]
    have hd_sub : (1 / 2) * (quadForm H (primalDualEquiv n m (ωRef - ω (k + 1))).ofLp -
        quadForm H (primalDualEquiv n m (ωRef - ω k)).ofLp) = d (k + 1) - d k := by
      dsimp only [d, H]; ring
    change (1 / 2) * (quadForm H (primalDualEquiv n m (ωRef - ω (k + 1))).ofLp -
        quadForm H (primalDualEquiv n m (ωRef - ω k)).ofLp) +
      (1 / 2) * quadForm H (primalDualEquiv n m (ω k - ω (k + 1))).ofLp ≤
      θ ωRef.fst - θ (ω (k + 1)).fst + ⟪ωRef - ω (k + 1), saddleOperator A b ωRef⟫_ℝ at h3pt
    rw [hd_sub, hneg_in] at h3pt; linarith
  have hsum_le : (∑ k ∈ Finset.range (t + 1),
      (θ (ω (k + 1)).fst - θ ωRef.fst + ⟪ω (k + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ)) ≤ d 0 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (t + 1)) ↦ hstep_le k
    rw [Finset.sum_range_sub' d (t + 1)] at h1
    have hd_nn : 0 ≤ d (t + 1) :=
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posSemidef hH_psd _)
    linarith
  have hjensen : θ (ADMM.ergodicAvg ω (t + 1)).fst ≤
      ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1), θ (ω (k + 1)).fst := by
    rw [fst_ergodicAvg_primalDual]
    exact ADMM.convexOn_eval_ergodicAvg hθ hN_pos fun k _ ↦ (hmem_each k).1
  have hcast_pos : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hcast_eq : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := Nat.cast_succ t
  have hsum_expand : (∑ k ∈ Finset.range (t + 1),
      (θ (ω (k + 1)).fst - θ ωRef.fst + ⟪ω (k + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ)) =
      (∑ k ∈ Finset.range (t + 1), θ (ω (k + 1)).fst) - ((t + 1 : ℕ) : ℝ) * θ ωRef.fst +
        ((t + 1 : ℕ) : ℝ) * ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    congr 1
    rw [← sum_inner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have herg_sum : ∑ k ∈ Finset.range (t + 1), ω (k + 1) =
        ((t + 1 : ℕ) : ℝ) • ADMM.ergodicAvg ω (t + 1) := by
      rw [ADMM.ergodicAvg_def, smul_smul, mul_inv_cancel₀ hcast_pos.ne', one_smul]
    rw [herg_sum, ← smul_sub, real_inner_smul_left]
  rw [hsum_expand] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcast_pos.le)
  have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := hcast_pos.ne'
  have hne' : (t : ℝ) + 1 ≠ 0 := hcast_eq ▸ hne
  have hdiv_lhs : ((t + 1 : ℕ) : ℝ)⁻¹ *
      ((∑ k ∈ Finset.range (t + 1), θ (ω (k + 1)).fst) - ((t + 1 : ℕ) : ℝ) * θ ωRef.fst +
        ((t + 1 : ℕ) : ℝ) * ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ) =
      ((t + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (t + 1), θ (ω (k + 1)).fst) - θ ωRef.fst +
        ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ := by field_simp [hne]
  have hdiv_rhs : ((t + 1 : ℕ) : ℝ)⁻¹ * d 0 =
      (1 / (2 * ((t : ℝ) + 1))) * quadForm H (primalDualEquiv n m (ωRef - ω 0)).ofLp := by
    dsimp only [d]; rw [hcast_eq]; field_simp [hne']
  rw [hdiv_lhs, hdiv_rhs] at hmul; linarith

/-- Specialization of `pdp_ergodic_rate` to `IsEqPDPALMTraj` on `eqDualCone m`. -/
theorem pdpEq_ergodic_rate (hθ : ConvexOn ℝ X θ) (hβ : 0 < β) (hQ : Q.PosDef)
    {ω : ℕ → PrimalDual n m} (hω : IsEqPDPALMTraj θ X A b Q β ω) (t : ℕ) :
    ADMM.ergodicAvg ω (t + 1) ∈ omegaSet X (eqDualCone m) ∧
      ∀ ωRef ∈ omegaSet X (eqDualCone m),
        θ (ADMM.ergodicAvg ω (t + 1)).fst - θ ωRef.fst +
          ⟪ADMM.ergodicAvg ω (t + 1) - ωRef, saddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (pdpMetricMatrix A Q β) (primalDualEquiv n m (ωRef - ω 0)).ofLp :=
  pdp_ergodic_rate hθ hβ hQ
    ((isPDPALMTraj_eqDualCone_iff_isEqPDPALMTraj (eqDualCone_nonempty m)
      (isClosed_eqDualCone m) (convex_eqDualCone m)).mpr hω) t

end Trajectories

section ConcreteIterConvergence

variable {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (hXne : X.Nonempty) (hXcl : IsClosed X)

/-- Global convergence of `pdpIter` on a general closed convex dual cone `Λ`. -/
theorem pdpIter_tendsto_viSolutionSet (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (hβ : 0 < β) (hQ : Q.PosDef) (hsol : (viSolutionSet θ X Λ A b).Nonempty)
    (ω₀ : PrimalDual n m) :
    ∃ ωBar ∈ viSolutionSet θ X Λ A b,
      Tendsto (pdpIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀)
        atTop (𝓝 ωBar) :=
  pdp_tendsto_viSolutionSet hXcl hΛne hΛcl hΛcv hθ hθ_lsc hβ hQ hsol
    (isPDPALMTraj_pdpIter hXne hXcl hΛne hΛcl hΛcv hθ hθ_lsc hβ hQ ω₀)

section ConeSpecializations

variable (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ConvexOn ℝ X θ)
  (hθ_lsc : LowerSemicontinuousOn θ X) (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
  (hβ : 0 < β) (hQ : Q.PosDef)

/-- Global convergence and primal optimality of `pdpIter` on `Λ = eqDualCone m`. -/
theorem pdpIter_eqDualCone_tendsto_viSolutionSet
    (hsol : (viSolutionSet θ X (eqDualCone m) A b).Nonempty) (ω₀ : PrimalDual n m) :
    ∃ ωBar ∈ viSolutionSet θ X (eqDualCone m) A b,
      (ωBar.fst ∈ eqFeasibleSet X A b ∧ IsMinOn θ (eqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (pdpIter X hXne hXcl (eqDualCone m) (eqDualCone_nonempty m)
        (isClosed_eqDualCone m) (convex_eqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ ω₀)
        atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := pdpIter_tendsto_viSolutionSet X hXne hXcl (eqDualCone m)
    (eqDualCone_nonempty m) (isClosed_eqDualCone m) (convex_eqDualCone m) θ hθ hθ_lsc
    A b Q β hβ hQ hsol ω₀
  exact ⟨ωBar, hωBar, (mem_viSolutionSet_iff_isSaddlePoint.mp hωBar).eqFeasible_and_isMinOn, hlim⟩

/-- Global convergence, complementary slackness, and primal optimality of `pdpIter` on
`Λ = ineqDualCone m` (`A x ≥ b`). -/
theorem pdpIter_ineqDualCone_tendsto_viSolutionSet
    (hsol : (viSolutionSet θ X (ineqDualCone m) A b).Nonempty) (ω₀ : PrimalDual n m) :
    ∃ ωBar ∈ viSolutionSet θ X (ineqDualCone m) A b,
      (ωBar.fst ∈ ineqFeasibleSet X A b ∧
        ⟪ωBar.snd, Matrix.toEuclideanLin A ωBar.fst - b⟫_ℝ = 0 ∧
        IsMinOn θ (ineqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (pdpIter X hXne hXcl (ineqDualCone m) (ineqDualCone_nonempty m)
        (isClosed_ineqDualCone m) (convex_ineqDualCone m) θ hθ hθ_lsc A b Q β hβ hQ ω₀)
        atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := pdpIter_tendsto_viSolutionSet X hXne hXcl (ineqDualCone m)
    (ineqDualCone_nonempty m) (isClosed_ineqDualCone m) (convex_ineqDualCone m) θ hθ hθ_lsc
    A b Q β hβ hQ hsol ω₀
  exact ⟨ωBar, hωBar,
    (mem_viSolutionSet_iff_isSaddlePoint.mp hωBar).ineqFeasible_and_isMinOn, hlim⟩

/-- Global convergence and primal optimality of `pdpEqIter`. -/
theorem pdpEqIter_tendsto_viSolutionSet
    (hsol : (viSolutionSet θ X (eqDualCone m) A b).Nonempty) (ω₀ : PrimalDual n m) :
    ∃ ωBar ∈ viSolutionSet θ X (eqDualCone m) A b,
      (ωBar.fst ∈ eqFeasibleSet X A b ∧ IsMinOn θ (eqFeasibleSet X A b) ωBar.fst) ∧
      Tendsto (pdpEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀) atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := pdpEq_tendsto_viSolutionSet hXcl hθ hθ_lsc hβ hQ hsol
    (isEqPDPALMTraj_pdpEqIter hXne hXcl hθ hθ_lsc hβ hQ ω₀)
  exact ⟨ωBar, hωBar, (mem_viSolutionSet_iff_isSaddlePoint.mp hωBar).eqFeasible_and_isMinOn, hlim⟩

end ConeSpecializations

end ConcreteIterConvergence

end Convergence

/-! ### 4. Convergence Analysis Counterexamples -/

section Counterexamples

/-- Counterexample showing that for the inequality-constrained convex program
`min { (1/2) ‖x‖^2 | x ≥ -1, x ∈ ℝ }` (`Λ = ineqDualCone 1`, unique saddle point `0`), the
unprojected dual-primal iteration `pdpEqIter` starting from `ω₀ = 0` leaves `omegaSet X Λ` at
step `1` (`λ^1 = -1 < 0`) and fails to converge to any point of `viSolutionSet`. -/
theorem erratum_pdpEqIter_ineq_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 1
    let hQ : Q.PosDef := posDef_pdpIdentity 1
    let hθ_eq : θ = quadRegTerm 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
      ext x; simp [θ, quadRegTerm_def]
    let hθ : ConvexOn ℝ X θ := by
      rw [hθ_eq]; exact convexOn_quadRegTerm convex_univ 0 0 hQ.posSemidef 0
    let hθ_lsc : LowerSemicontinuousOn θ X := by
      rw [hθ_eq]
      exact (differentiable_quadRegTerm 0 0 1 0).continuous.continuousOn.lowerSemicontinuousOn
    let ωSeq := pdpEqIter X univ_nonempty isClosed_univ θ hθ hθ_lsc A b Q β zero_lt_one hQ 0
    viSolutionSet θ X (ineqDualCone 1) A b = {0} ∧
      ωSeq 1 ∉ omegaSet X (ineqDualCone 1) ∧
      ¬ ∃ ωBar ∈ viSolutionSet θ X (ineqDualCone 1) A b, Tendsto ωSeq atTop (𝓝 ωBar) := by
  intro X θ A b Q β hQ hθ_eq hθ hθ_lsc ωSeq
  have hsol_ineq : viSolutionSet θ X (ineqDualCone 1) A b = {0} := by
    ext ωStar
    rw [Set.mem_singleton_iff, mem_viSolutionSet_iff_isSaddlePoint,
      isSaddlePoint_iff_decoupled_vi]
    constructor
    · rintro ⟨-, hlam_nn, hprimal, hdual⟩
      let x₀ : ℝ := ωStar.fst.ofLp 0
      let l₀ : ℝ := ωStar.snd.ofLp 0
      have hl₀_nn : 0 ≤ l₀ := hlam_nn 0
      have hx_eq_l : x₀ = l₀ := by
        have hp := hprimal (WithLp.toLp 2 fun _ ↦ l₀) trivial
        dsimp only [θ, A] at hp
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply] at hp
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, transpose_one,
          toLpLin_one, LinearMap.id_coe, id_eq, PiLp.neg_apply, RCLike.inner_apply, conj_trivial,
          neg_mul] at hp
        have hp' : 0 ≤ (1 / 2 : ℝ) * l₀ ^ 2 - (1 / 2 : ℝ) * x₀ ^ 2 - l₀ * (l₀ - x₀) := by
          dsimp only [x₀, l₀]; linarith
        have hsq : (x₀ - l₀) ^ 2 ≤ 0 := by nlinarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (x₀ - l₀))))
      have hl₀_zero : l₀ = 0 := by
        have hd := hdual 0 (fun _ ↦ le_rfl)
        dsimp only [A, b] at hd
        rw [PiLp.inner_apply] at hd
        simp only [Fin.sum_univ_one, zero_sub, PiLp.neg_apply, toLpLin_one, LinearMap.id_coe, id_eq,
          PiLp.sub_apply, sub_neg_eq_add, RCLike.inner_apply, conj_trivial] at hd
        have hd' : 0 ≤ (x₀ + 1) * (-l₀) := by dsimp only [x₀, l₀]; linarith
        nlinarith
      apply WithLp.ofLp_injective 2
      refine Prod.ext (by ext i; fin_cases i; exact hx_eq_l.trans hl₀_zero)
        (by ext i; fin_cases i; exact hl₀_zero)
    · rintro rfl
      refine ⟨trivial, fun _ ↦ le_rfl, fun x _ ↦ ?_, fun lam hlam ↦ ?_⟩
      · have hnn : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
        change 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
          ⟪x - 0, -(Matrix.toEuclideanLin Aᵀ (0 : EuclideanSpace ℝ (Fin 1)))⟫_ℝ
        simp only [norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, map_zero, neg_zero,
          inner_zero_right, add_zero]
        exact hnn
      · have hl0 : 0 ≤ lam.ofLp 0 := hlam 0
        dsimp only [A, b]; rw [PiLp.inner_apply]
        have hf0 : (0 : PrimalDual 1 1).fst = 0 := rfl
        have hs0 : (0 : PrimalDual 1 1).snd = 0 := rfl
        rw [hf0, hs0]
        simp only [Fin.sum_univ_one, sub_zero, toLpLin_one, LinearMap.id_coe, id_eq, zero_sub,
          PiLp.neg_apply, neg_neg, RCLike.inner_apply, conj_trivial, one_mul]
        exact hl0
  have hnot_omega : ωSeq 1 ∉ omegaSet X (ineqDualCone 1) := by
    intro hmem
    have hsnd := hmem.2 0
    have hval : (ωSeq 1).snd.ofLp 0 = -1 := by
      simp [ωSeq, pdpEqStep_def, pdpEqDualUpdate_def, b, β]
    linarith
  have hnot_tendsto :
      ¬ ∃ ωBar ∈ viSolutionSet θ X (ineqDualCone 1) A b, Tendsto ωSeq atTop (𝓝 ωBar) := by
    rintro ⟨ωBar, hωBar_mem, hBar_lim⟩
    rw [hsol_ineq, Set.mem_singleton_iff] at hωBar_mem
    subst hωBar_mem
    let ωEqStar : PrimalDual 1 1 := mkPrimalDual b b
    have hEq_sol : (viSolutionSet θ X (eqDualCone 1) A b).Nonempty := by
      refine ⟨ωEqStar, mem_viSolutionSet_iff_isSaddlePoint.mpr ?_⟩
      rw [isSaddlePoint_iff_decoupled_vi]
      refine ⟨trivial, mem_eqDualCone _, fun x _ ↦ ?_, fun lam _ ↦ ?_⟩
      · dsimp only [θ, ωEqStar, b, A]
        rw [fst_mkPrimalDual, snd_mkPrimalDual, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
        simp; nlinarith [sq_nonneg (x.ofLp 0 + 1)]
      · simp [ωEqStar, A, b]
    obtain ⟨ωLim, -, ⟨hfeas, -⟩, hLim⟩ := pdpEqIter_tendsto_viSolutionSet X univ_nonempty
      isClosed_univ θ hθ hθ_lsc A b Q β zero_lt_one hQ hEq_sol 0
    have hLim_eq_zero : ωLim = 0 := tendsto_nhds_unique hLim hBar_lim
    have hfeas_eq := hfeas.2
    rw [hLim_eq_zero] at hfeas_eq
    have hf0 : (0 : PrimalDual 1 1).fst = 0 := rfl
    rw [hf0, map_zero] at hfeas_eq
    have hb0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = b.ofLp 0 :=
      congrArg (fun v ↦ v.ofLp 0) hfeas_eq
    simp [b] at hb0
  exact ⟨hsol_ineq, hnot_omega, hnot_tendsto⟩

/-- Counterexample showing that the unweighted Euclidean distance `‖ω^k - ωStar‖ ^ 2` can strictly
increase on step `1` of `pdpEqIter` (`1 = ‖ω₀ - 0‖ ^ 2 < ‖ω₁ - 0‖ ^ 2`), even though `0` is a
saddle-point solution and the `H`-weighted quadratic distance strictly contracts. -/
theorem erratum_pdpEqIter_not_euclidean_fejer :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 4
    let hQ : Q.PosDef := posDef_pdpIdentity 1
    let hθ : ConvexOn ℝ X θ := convexOn_const 0 convex_univ
    let hθ_lsc : LowerSemicontinuousOn θ X := continuousOn_const.lowerSemicontinuousOn
    let ω₀ : PrimalDual 1 1 := mkPrimalDual (WithLp.toLp 2 (fun _ ↦ 1)) 0
    let ωSeq := pdpEqIter X univ_nonempty isClosed_univ θ hθ hθ_lsc A b Q β (by norm_num) hQ ω₀
    (0 : PrimalDual 1 1) ∈ viSolutionSet θ X (eqDualCone 1) A b ∧
      ‖ω₀ - 0‖ ^ 2 < ‖ωSeq 1 - 0‖ ^ 2 := by
  intro X θ A b Q β hQ hθ hθ_lsc ω₀ ωSeq
  have h0_sol : (0 : PrimalDual 1 1) ∈ viSolutionSet θ X (eqDualCone 1) A b := by
    rw [mem_viSolutionSet_iff]
    refine ⟨⟨trivial, mem_eqDualCone _⟩, fun ω _ ↦ ?_⟩
    rw [WithLp.prod_inner_apply]
    simp [θ, b]
  have hnorm0 : ‖ω₀ - 0‖ ^ 2 = 1 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp [ω₀]
  have hnorm1 : 16 ≤ ‖ωSeq 1 - 0‖ ^ 2 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    have hsnd_sq : ‖(ωSeq 1).snd‖ ^ 2 = 16 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ωSeq, pdpEqStep_def, pdpEqDualUpdate_def, ω₀, A, b, β]
      norm_num
    have hfst_nn : 0 ≤ ‖(ωSeq 1).fst‖ ^ 2 := sq_nonneg _
    linarith
  exact ⟨h0_sol, by linarith⟩

end Counterexamples

end Papers.arxiv_2305_03922
