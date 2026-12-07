module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Baike She, Matthew Hale, Evan
   Patterson, Matthew Klawonn, James Fairbanks, "Modeling Model Predictive Control: A Category
   Theoretic Framework for Multistage Control Problems", arXiv:2305.03820,
   https://arxiv.org/abs/2305.03820v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_03820.MpcInParaConv

/-!
# Constrained Finite-Horizon LQR in `Para(Conv)`

This module formalizes the running constrained linear-quadratic regulator (LQR) moving-horizon
model predictive control problem and its concrete numerical instantiation from Sections 2.1 and
6 of Hanks et al. (`arXiv:2305.03820v2`), specializing the categorical `Para(Conv)`
representation of convex multistage control problems to linear dynamics, positive semidefinite
quadratic stage costs, and coordinatewise box constraints.

Given state dimension `n`, control dimension `m`, dynamics matrices `A ∈ ℝ^{n×n}` and
`B ∈ ℝ^{n×m}`, positive semidefinite cost matrices `Q ∈ ℝ^{n×n}` and `R ∈ ℝ^{m×m}`, and
operational bounds `x_min, x_max ∈ ℝ^n` and `u_min, u_max ∈ ℝ^m`, the single-stage LQR data
define an endomorphism `lqrOneStepParaHom` of `ℝ^n` in `Para(Conv)` whose `N`-fold categorical
power recovers the moving-horizon constrained LQR optimal value `lqrMovingHorizonValue`. We
also instantiate the two-state, single-input, horizon-`10` system from the implementation
section and prove strict two-sided extended-real bounds on its optimal value via an explicit
deadbeat control trajectory. All results in this module are proved under standard Lean axioms.

## Main declarations

- `lqrDynamicsLin`, `lqrDynamics`: linear and affine discrete-time state transition maps
  `(x, u) ↦ A x + B u` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`.
- `lqrStageCost`, `convexOn_quadForm_of_posSemidef`, `convexOn_lqrStageCost`,
  `lqrStageCost_nonneg`: quadratic stage cost `xᵀ Q x + uᵀ R u`, its nonnegativity, and its
  joint convexity when `Q` and `R` are positive semidefinite.
- `lqrBoxConstraint`, `convexOn_lqrBoxConstraint`, `lqrBoxConstraint_nonpos_iff`: affine vector
  constraint encoding `x_min ≤ x ≤ x_max` and `u_min ≤ u ≤ u_max` via `0`-sublevel
  nonpositivity.
- `lqrMovingHorizonFeasible`, `lqrMovingHorizonValue`,
  `lqrMovingHorizonValue_eq_movingHorizonValue`, `lqrOneStepParaHom`,
  `lqrParaPow_represents_movingHorizon`, `lqrParaPow_controls_represents_movingHorizon`:
  moving-horizon constrained LQR problem, agreement with `movingHorizonValue`, one-step
  `Para(Conv)` endomorphism, and exact `N`-fold categorical power value recovery.
- `listingA`, `listingB`, `listingQ`, `listingR`, `listingX0`, `listingXMin`, `listingXMax`,
  `listingUMin`, `listingUMax`, `listingOneStepParaHom`, `listingDeadbeatControl`,
  `listingDeadbeat_exists_lqrMovingHorizonFeasible`, `listingLqr_horizon10_bounds`: concrete
  `n = 2`, `m = 1`, `N = 10` constrained LQR instance with explicit deadbeat feasibility,
  exact rollout cost `55003 / 1000`, and strict finiteness bounds `50 ≤ V ≤ 55003 / 1000`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.03820v2`,
`\label{sec:motivation}` and `\label{sec:Impl}`):

- `\label{ex:running}` (`main.tex:391-412`): `lqrDynamicsLin`, `lqrDynamics`, `lqrStageCost`,
  `convexOn_quadForm_of_posSemidef`, `convexOn_lqrStageCost`, `lqrBoxConstraint`,
  `convexOn_lqrBoxConstraint`, `lqrBoxConstraint_nonpos_iff`, `lqrMovingHorizonFeasible`,
  `lqrMovingHorizonValue`, `lqrMovingHorizonValue_eq_movingHorizonValue`.
- `\label{l:good_impl}` and implementation example (`main.tex:1115-1190`): `lqrOneStepParaHom`,
  `lqrParaPow_represents_movingHorizon`, `lqrParaPow_controls_represents_movingHorizon`,
  `listingA`, `listingB`, `listingQ`, `listingR`, `listingX0`, `listingXMin`, `listingXMax`,
  `listingUMin`, `listingUMax`, `listingQ_posSemidef`, `listingR_posSemidef`,
  `listingOneStepParaHom`, `listingDeadbeatControl`, `listingDeadbeatRollout_eq`,
  `listingDeadbeatControl_feasible`, `listingDeadbeatControl_objective`,
  `listingDeadbeat_exists_lqrMovingHorizonFeasible`, `listingLqr_horizon10_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03820

open CategoryTheory MonoidalCategory Optimization

/-! ### General constrained finite-horizon LQR -/

section GeneralLqr

/-- Linear discrete-time state transition map `(x, u) ↦ A x + B u` on Euclidean state-control
pairs. -/
noncomputable def lqrDynamicsLin {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin A).coprod (Matrix.toEuclideanLin B)

/-- Unapplied definitional unfolding of `lqrDynamicsLin`. -/
theorem lqrDynamicsLin_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    lqrDynamicsLin A B = (Matrix.toEuclideanLin A).coprod (Matrix.toEuclideanLin B) := by
  rfl

/-- Pointwise evaluation of `lqrDynamicsLin` in terms of matrix-vector multiplication. -/
@[simp]
theorem lqrDynamicsLin_apply {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    lqrDynamicsLin A B xu = WithLp.toLp 2 (A.mulVec xu.1.ofLp + B.mulVec xu.2.ofLp) := by
  rw [lqrDynamicsLin_def, LinearMap.coprod_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.toLpLin_apply]
  rfl

/-- Affine discrete-time state transition map `(x, u) ↦ A x + B u` associated with linear
dynamics matrices `A` and `B`. -/
noncomputable def lqrDynamics {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (lqrDynamicsLin A B).toAffineMap

/-- Unapplied definitional unfolding of `lqrDynamics`. -/
theorem lqrDynamics_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    lqrDynamics A B = (lqrDynamicsLin A B).toAffineMap := by
  rfl

/-- Pointwise evaluation of `lqrDynamics` in terms of matrix-vector multiplication. -/
@[simp]
theorem lqrDynamics_apply {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    lqrDynamics A B xu = WithLp.toLp 2 (A.mulVec xu.1.ofLp + B.mulVec xu.2.ofLp) := by
  rw [lqrDynamics_def, LinearMap.coe_toAffineMap, lqrDynamicsLin_apply]

/-- Quadratic LQR stage cost `xᵀ Q x + uᵀ R u` on Euclidean state-control pairs. -/
def lqrStageCost {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
  fun xu ↦ dotProduct xu.1.ofLp (Q.mulVec xu.1.ofLp) + dotProduct xu.2.ofLp (R.mulVec xu.2.ofLp)

/-- Unapplied definitional unfolding of `lqrStageCost`. -/
theorem lqrStageCost_def {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    lqrStageCost Q R = fun xu ↦
      dotProduct xu.1.ofLp (Q.mulVec xu.1.ofLp) +
        dotProduct xu.2.ofLp (R.mulVec xu.2.ofLp) := by
  rfl

/-- Pointwise evaluation of `lqrStageCost`. -/
@[simp]
theorem lqrStageCost_apply {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    lqrStageCost Q R xu =
      dotProduct xu.1.ofLp (Q.mulVec xu.1.ofLp) +
        dotProduct xu.2.ofLp (R.mulVec xu.2.ofLp) := by
  rfl

private lemma quadForm_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ dotProduct v (M.mulVec v) := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
  simpa using h

private lemma quadForm_symm_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (x y : Fin d → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  have hHerm : M.IsHermitian := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).1
  have hTrans : M.transpose = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hHerm.eq
  calc
    dotProduct x (M.mulVec y) = dotProduct (Matrix.vecMul x M) y :=
      Matrix.dotProduct_mulVec x M y
    _ = dotProduct (Matrix.vecMul x M.transpose.transpose) y := by
      rw [Matrix.transpose_transpose]
    _ = dotProduct (M.transpose.mulVec x) y := by rw [Matrix.vecMul_transpose]
    _ = dotProduct (M.mulVec x) y := by rw [hTrans]
    _ = dotProduct y (M.mulVec x) := dotProduct_comm (M.mulVec x) y

/-- When `Q` and `R` are positive semidefinite, the quadratic stage cost `lqrStageCost Q R` is
everywhere nonnegative. -/
theorem lqrStageCost_nonneg {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    0 ≤ lqrStageCost Q R xu := by
  rw [lqrStageCost_apply]
  exact add_nonneg (quadForm_nonneg_of_posSemidef hQ xu.1.ofLp)
    (quadForm_nonneg_of_posSemidef hR xu.2.ofLp)

/-- For any positive semidefinite real matrix `M`, the quadratic form `v ↦ vᵀ M v` is convex on
`EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_quadForm_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (Fin d) ↦ dotProduct v.ofLp (M.mulVec v.ofLp)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let xv : Fin d → ℝ := x.ofLp
  let yv : Fin d → ℝ := y.ofLp
  have hsymm : dotProduct xv (M.mulVec yv) = dotProduct yv (M.mulVec xv) :=
    quadForm_symm_of_posSemidef hM xv yv
  have hdiff_nonneg : 0 ≤ dotProduct (xv - yv) (M.mulVec (xv - yv)) :=
    quadForm_nonneg_of_posSemidef hM (xv - yv)
  have hdiff_expand :
      dotProduct (xv - yv) (M.mulVec (xv - yv)) =
        dotProduct xv (M.mulVec xv) - 2 * dotProduct xv (M.mulVec yv) +
          dotProduct yv (M.mulVec yv) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]
    ring
  have hcomb_expand :
      dotProduct (a • x + b • y).ofLp (M.mulVec (a • x + b • y).ofLp) =
        a ^ 2 * dotProduct xv (M.mulVec xv) + 2 * a * b * dotProduct xv (M.mulVec yv) +
          b ^ 2 * dotProduct yv (M.mulVec yv) := by
    change dotProduct (a • xv + b • yv) (M.mulVec (a • xv + b • yv)) = _
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm]
    ring
  have hprod_nonneg : 0 ≤ a * b * dotProduct (xv - yv) (M.mulVec (xv - yv)) :=
    mul_nonneg (mul_nonneg ha hb) hdiff_nonneg
  have hgap :
      a * dotProduct xv (M.mulVec xv) + b * dotProduct yv (M.mulVec yv) -
          dotProduct (a • x + b • y).ofLp (M.mulVec (a • x + b • y).ofLp) =
        a * b * dotProduct (xv - yv) (M.mulVec (xv - yv)) := by
    rw [hcomb_expand, hdiff_expand]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    ring
  dsimp only [smul_eq_mul]
  change dotProduct (a • x + b • y).ofLp (M.mulVec (a • x + b • y).ofLp) ≤
    a * dotProduct xv (M.mulVec xv) + b * dotProduct yv (M.mulVec yv)
  linarith

/-- When `Q` and `R` are positive semidefinite, the quadratic stage cost `lqrStageCost Q R` is
jointly convex on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
theorem convexOn_lqrStageCost {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    ConvexOn ℝ Set.univ (lqrStageCost Q R) := by
  rw [lqrStageCost_def]
  have h1 : ConvexOn ℝ Set.univ
      (fun xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        dotProduct xu.1.ofLp (Q.mulVec xu.1.ofLp)) :=
    (convexOn_quadForm_of_posSemidef hQ).comp_linearMap
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
  have h2 : ConvexOn ℝ Set.univ
      (fun xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        dotProduct xu.2.ofLp (R.mulVec xu.2.ofLp)) :=
    (convexOn_quadForm_of_posSemidef hR).comp_linearMap
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
  exact h1.add h2

/-- Operational box-constraint map encoding `x_min ≤ x ≤ x_max` and `u_min ≤ u ≤ u_max` as the
`0`-sublevel condition `g (x, u) ≤ 0` by concatenating `(x - x_max, x_min - x)` and
`(u - u_max, u_min - u)`. -/
noncomputable def lqrBoxConstraint {n m : ℕ}
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin ((n + n) + (m + m))) :=
  fun xu ↦
    euclideanDirectSumEquiv (n + n) (m + m)
      (euclideanDirectSumEquiv n n (xu.1 - x_max, x_min - xu.1),
        euclideanDirectSumEquiv m m (xu.2 - u_max, u_min - xu.2))

/-- Unapplied definitional unfolding of `lqrBoxConstraint`. -/
theorem lqrBoxConstraint_def {n m : ℕ}
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    lqrBoxConstraint x_min x_max u_min u_max = fun xu ↦
      euclideanDirectSumEquiv (n + n) (m + m)
        (euclideanDirectSumEquiv n n (xu.1 - x_max, x_min - xu.1),
          euclideanDirectSumEquiv m m (xu.2 - u_max, u_min - xu.2)) := by
  rfl

/-- Pointwise evaluation of `lqrBoxConstraint`. -/
theorem lqrBoxConstraint_apply {n m : ℕ}
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    lqrBoxConstraint x_min x_max u_min u_max xu =
      euclideanDirectSumEquiv (n + n) (m + m)
        (euclideanDirectSumEquiv n n (xu.1 - x_max, x_min - xu.1),
          euclideanDirectSumEquiv m m (xu.2 - u_max, u_min - xu.2)) := by
  rfl

private lemma affine_sub_right_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v₁ v₂ c : V) {a b : ℝ} (hab : a + b = 1) :
    (a • v₁ + b • v₂) - c = a • (v₁ - c) + b • (v₂ - c) := by
  calc
    (a • v₁ + b • v₂) - c = (a • v₁ + b • v₂) - (1 : ℝ) • c := by rw [one_smul]
    _ = (a • v₁ + b • v₂) - (a + b) • c := by rw [hab]
    _ = a • (v₁ - c) + b • (v₂ - c) := by
      rw [add_smul, smul_sub, smul_sub]
      abel

private lemma affine_sub_left_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c v₁ v₂ : V) {a b : ℝ} (hab : a + b = 1) :
    c - (a • v₁ + b • v₂) = a • (c - v₁) + b • (c - v₂) := by
  calc
    c - (a • v₁ + b • v₂) = (1 : ℝ) • c - (a • v₁ + b • v₂) := by rw [one_smul]
    _ = (a + b) • c - (a • v₁ + b • v₂) := by rw [hab]
    _ = a • (c - v₁) + b • (c - v₂) := by
      rw [add_smul, smul_sub, smul_sub]
      abel

private lemma prod_affine_comb {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [Module ℝ α] [Module ℝ β] (a b : ℝ) (x₁ x₂ : α) (y₁ y₂ : β) :
    (a • x₁ + b • x₂, a • y₁ + b • y₂) = a • (x₁, y₁) + b • (x₂, y₂) :=
  rfl

/-- The operational box-constraint map `lqrBoxConstraint` is convex (indeed affine) on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
theorem convexOn_lqrBoxConstraint {n m : ℕ}
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (lqrBoxConstraint x_min x_max u_min u_max) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [lqrBoxConstraint_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    affine_sub_right_comb _ _ _ hab, affine_sub_left_comb _ _ _ hab, prod_affine_comb, map_add,
    map_smul]

private lemma euclideanDirectSumEquiv_nonpos_iff {m p : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    euclideanDirectSumEquiv m p (u, v) ≤ 0 ↔ u ≤ 0 ∧ v ≤ 0 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [euclideanDirectSumEquiv_apply_castAdd] using h (Fin.castAdd p i)
    · simpa [euclideanDirectSumEquiv_apply_natAdd] using h (Fin.natAdd m j)
  · rintro ⟨hu, hv⟩ k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [finSumFinEquiv_apply_left, euclideanDirectSumEquiv_apply_castAdd] using hu i
    · simpa [finSumFinEquiv_apply_right, euclideanDirectSumEquiv_apply_natAdd] using hv j

private lemma euclideanSpace_sub_nonpos_iff {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    x - y ≤ 0 ↔ x ≤ y := by
  constructor <;> intro h i
  · exact sub_nonpos.mp (h i)
  · exact sub_nonpos.mpr (h i)

/-- Coordinatewise nonpositivity of `lqrBoxConstraint` is equivalent to the operational state
and control box bounds `x_min ≤ x ≤ x_max` and `u_min ≤ u ≤ u_max`. -/
@[simp]
theorem lqrBoxConstraint_nonpos_iff {n m : ℕ}
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    lqrBoxConstraint x_min x_max u_min u_max (x, u) ≤ 0 ↔
      x_min ≤ x ∧ x ≤ x_max ∧ u_min ≤ u ∧ u ≤ u_max := by
  rw [lqrBoxConstraint_apply, euclideanDirectSumEquiv_nonpos_iff,
    euclideanDirectSumEquiv_nonpos_iff, euclideanDirectSumEquiv_nonpos_iff,
    euclideanSpace_sub_nonpos_iff, euclideanSpace_sub_nonpos_iff,
    euclideanSpace_sub_nonpos_iff, euclideanSpace_sub_nonpos_iff]
  tauto

/-- Feasibility predicate for the moving-horizon constrained LQR problem over timesteps
`k, ..., k + N - 1`, requiring initial condition `x k = x_init`, linear state updates
`x (i + 1) = A (x i) + B (u i)`, and operational bounds `x_min ≤ x i ≤ x_max`,
`u_min ≤ u i ≤ u_max`. -/
def lqrMovingHorizonFeasible {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  x k = x_init ∧ ∀ i ∈ Finset.Ico k (k + N),
    x (i + 1) = WithLp.toLp 2 (A.mulVec (x i).ofLp + B.mulVec (u i).ofLp) ∧
      x_min ≤ x i ∧ x i ≤ x_max ∧ u_min ≤ u i ∧ u i ≤ u_max

/-- Unapplied definitional unfolding of `lqrMovingHorizonFeasible`. -/
theorem lqrMovingHorizonFeasible_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    lqrMovingHorizonFeasible A B x_min x_max u_min u_max k N x_init = fun x u ↦
      x k = x_init ∧ ∀ i ∈ Finset.Ico k (k + N),
        x (i + 1) = WithLp.toLp 2 (A.mulVec (x i).ofLp + B.mulVec (u i).ofLp) ∧
          x_min ≤ x i ∧ x i ≤ x_max ∧ u_min ≤ u i ∧ u i ≤ u_max := by
  rfl

/-- Characterization of `lqrMovingHorizonFeasible` in simp-normal form. -/
@[simp]
theorem lqrMovingHorizonFeasible_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    lqrMovingHorizonFeasible A B x_min x_max u_min u_max k N x_init x u ↔
      x k = x_init ∧ ∀ i, k ≤ i → i < k + N →
        x (i + 1) = WithLp.toLp 2 (A.mulVec (x i).ofLp + B.mulVec (u i).ofLp) ∧
          x_min ≤ x i ∧ x i ≤ x_max ∧ u_min ≤ u i ∧ u i ≤ u_max := by
  simp [lqrMovingHorizonFeasible]

/-- Equivalence between `lqrMovingHorizonFeasible` and the general `movingHorizonFeasible`
instantiated with `lqrDynamics` and `lqrBoxConstraint`. -/
theorem lqrMovingHorizonFeasible_iff_movingHorizonFeasible {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    lqrMovingHorizonFeasible A B x_min x_max u_min u_max k N x_init x u ↔
      movingHorizonFeasible (⇑(lqrDynamics A B))
        (lqrBoxConstraint x_min x_max u_min u_max) k N x_init x u := by
  simp [lqrMovingHorizonFeasible_iff, movingHorizonFeasible_iff]

/-- Extended-real optimal value of the moving-horizon constrained LQR optimization problem over
timesteps `k, ..., k + N - 1`, minimizing `∑_{i = k}^{k + N - 1} (x_iᵀ Q x_i + u_iᵀ R u_i)`
subject to `lqrMovingHorizonFeasible`. -/
noncomputable def lqrMovingHorizonValue {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (_ : lqrMovingHorizonFeasible A B x_min x_max u_min u_max k N x_init x u),
    (((∑ i ∈ Finset.Ico k (k + N),
      (dotProduct (x i).ofLp (Q.mulVec (x i).ofLp) +
        dotProduct (u i).ofLp (R.mulVec (u i).ofLp))) : ℝ) : EReal)

/-- Unapplied definitional unfolding of `lqrMovingHorizonValue`. -/
theorem lqrMovingHorizonValue_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) (k N : ℕ) :
    lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N = fun x_init ↦
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (_ : lqrMovingHorizonFeasible A B x_min x_max u_min u_max k N x_init x u),
        (((∑ i ∈ Finset.Ico k (k + N),
          (dotProduct (x i).ofLp (Q.mulVec (x i).ofLp) +
            dotProduct (u i).ofLp (R.mulVec (u i).ofLp))) : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation of `lqrMovingHorizonValue`. -/
theorem lqrMovingHorizonValue_apply {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N x_init =
      ⨅ (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (_ : lqrMovingHorizonFeasible A B x_min x_max u_min u_max k N x_init x u),
        (((∑ i ∈ Finset.Ico k (k + N),
          (dotProduct (x i).ofLp (Q.mulVec (x i).ofLp) +
            dotProduct (u i).ofLp (R.mulVec (u i).ofLp))) : ℝ) : EReal) := by
  rfl

/-- Exact agreement between `lqrMovingHorizonValue` and the general `movingHorizonValue`
instantiated with `lqrDynamics`, `lqrStageCost`, and `lqrBoxConstraint`. -/
theorem lqrMovingHorizonValue_eq_movingHorizonValue {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N x_init =
      movingHorizonValue (⇑(lqrDynamics A B)) (lqrStageCost Q R)
        (lqrBoxConstraint x_min x_max u_min u_max) k N x_init := by
  rw [lqrMovingHorizonValue_apply, movingHorizonValue_apply]
  refine iInf_congr fun x ↦ iInf_congr fun u ↦ le_antisymm ?_ ?_
  · refine le_iInf fun h ↦ ?_
    have h' := (lqrMovingHorizonFeasible_iff_movingHorizonFeasible A B
      x_min x_max u_min u_max k N x_init x u).mpr h
    exact iInf_le_of_le h' (by simp)
  · refine le_iInf fun h ↦ ?_
    have h' := (lqrMovingHorizonFeasible_iff_movingHorizonFeasible A B
      x_min x_max u_min u_max k N x_init x u).mp h
    exact iInf_le_of_le h' (by simp)

/-- Exact agreement between `lqrMovingHorizonValue` and the `Fin`-indexed finite-horizon value
`mpcHorizonValue`. -/
theorem lqrMovingHorizonValue_eq_mpcHorizonValue {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N x_init =
      mpcHorizonValue (⇑(lqrDynamics A B)) (lqrStageCost Q R)
        (lqrBoxConstraint x_min x_max u_min u_max) N x_init :=
  (lqrMovingHorizonValue_eq_movingHorizonValue A B Q R x_min x_max u_min u_max k N x_init).trans
    (movingHorizonValue_eq_mpcHorizonValue (⇑(lqrDynamics A B)) (lqrStageCost Q R)
      (lqrBoxConstraint x_min x_max u_min u_max) k N x_init)

/-- When `Q` and `R` are positive semidefinite, `lqrMovingHorizonValue` is nonnegative in
`EReal`. -/
theorem lqrMovingHorizonValue_nonneg {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N x_init := by
  rw [lqrMovingHorizonValue_apply]
  refine le_iInf fun x ↦ le_iInf fun u ↦ le_iInf fun _ ↦ ?_
  refine EReal.coe_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ ?_)
  exact lqrStageCost_nonneg hQ hR (x i, u i)

/-- Single-stage constrained LQR endomorphism `(U, G) : ℝ^n ⟶ ℝ^n` in `Para(Conv)` constructed
from `lqrDynamics`, `lqrStageCost`, and `lqrBoxConstraint` when `Q` and `R` are positive
semidefinite. -/
noncomputable def lqrOneStepParaHom {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    paraConvObj n ⟶ paraConvObj n :=
  oneStepParaHom (lqrDynamics A B) (lqrStageCost Q R) (convexOn_lqrStageCost hQ hR)
    (lqrBoxConstraint x_min x_max u_min u_max)
    (convexOn_lqrBoxConstraint x_min x_max u_min u_max)

/-- Unapplied definitional unfolding of `lqrOneStepParaHom`. -/
theorem lqrOneStepParaHom_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max =
      oneStepParaHom (lqrDynamics A B) (lqrStageCost Q R) (convexOn_lqrStageCost hQ hR)
        (lqrBoxConstraint x_min x_max u_min u_max)
        (convexOn_lqrBoxConstraint x_min x_max u_min u_max) := by
  rfl

/-- Parameter object of `lqrOneStepParaHom` is the control space `⟨m⟩`. -/
@[simp]
theorem lqrOneStepParaHom_param {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    (lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max).param = ⟨m⟩ := by
  rfl

/-- Minimizing the `N`-fold categorical endomorphism power of `lqrOneStepParaHom` in
`Para(Conv)` over its iterated control parameter space and terminal state recovers the exact
moving-horizon constrained LQR optimal value `lqrMovingHorizonValue`. -/
theorem lqrParaPow_represents_movingHorizon {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (p : ((End.of (lqrOneStepParaHom A B Q hQ R hR
          x_min x_max u_min u_max) ^ N).asHom).param.space)
        (x_N : EuclideanSpace ℝ (Fin n)),
      ((End.of (lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max) ^ N).asHom).hom
        (euclideanDirectSumEquiv
          ((End.of (lqrOneStepParaHom A B Q hQ R hR
            x_min x_max u_min u_max) ^ N).asHom).param.dim
          n (p, x_init), x_N)) =
      lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N x_init := by
  have hPow :
      (End.of (lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max) ^ N).asHom =
        mpcParaPow (lqrDynamics A B) (lqrStageCost Q R) (convexOn_lqrStageCost hQ hR)
          (lqrBoxConstraint x_min x_max u_min u_max)
          (convexOn_lqrBoxConstraint x_min x_max u_min u_max) N := by
    rw [lqrOneStepParaHom_def, ← mpcParaPow_def]
  refine (congrArg
    (fun M : paraConvObj n ⟶ paraConvObj n ↦
      ⨅ (p : M.param.space) (x_N : EuclideanSpace ℝ (Fin n)),
        M.hom (euclideanDirectSumEquiv M.param.dim n (p, x_init), x_N)) hPow).trans ?_
  exact (iInf_mpcParaPow_param_eq_movingHorizonValue (lqrDynamics A B) (lqrStageCost Q R)
    (convexOn_lqrStageCost hQ hR) (lqrBoxConstraint x_min x_max u_min u_max)
    (convexOn_lqrBoxConstraint x_min x_max u_min u_max) k N x_init).trans
    (lqrMovingHorizonValue_eq_movingHorizonValue A B Q R x_min x_max u_min u_max
      k N x_init).symm

/-- Linear equivalence encoding `Fin N → ℝ^m` control sequences into the parameter space of the
`N`-fold categorical power `(End.of (lqrOneStepParaHom ...) ^ N).asHom`. -/
noncomputable def lqrParaPowParamEquiv {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      ((End.of (lqrOneStepParaHom A B Q hQ R hR
        x_min x_max u_min u_max) ^ N).asHom).param.space :=
  (iterParamEquiv m N).trans
    (euclideanCastEquiv
      (congrArg ConvObj.dim
        ((Para.pow_param (lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max) N).trans
          (congrArg (fun P ↦ Para.iterParam P N)
            (lqrOneStepParaHom_param A B Q hQ R hR x_min x_max u_min u_max))).symm))

/-- Unapplied definitional unfolding of `lqrParaPowParamEquiv`. -/
theorem lqrParaPowParamEquiv_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    lqrParaPowParamEquiv A B Q hQ R hR x_min x_max u_min u_max N =
      (iterParamEquiv m N).trans
        (euclideanCastEquiv
          (congrArg ConvObj.dim
            ((Para.pow_param (lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max) N).trans
              (congrArg (fun P ↦ Para.iterParam P N)
                (lqrOneStepParaHom_param A B Q hQ R hR x_min x_max u_min u_max))).symm)) := by
  rfl

/-- Minimizing the `N`-fold categorical endomorphism power of `lqrOneStepParaHom` over control
sequences `u : Fin N → ℝ^m` and terminal state `x_N ∈ ℝ^n` recovers `lqrMovingHorizonValue`. -/
theorem lqrParaPow_controls_represents_movingHorizon {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) (x_init : EuclideanSpace ℝ (Fin n)) :
    (⨅ (u : Fin N → EuclideanSpace ℝ (Fin m)) (x_N : EuclideanSpace ℝ (Fin n)),
      ((End.of (lqrOneStepParaHom A B Q hQ R hR x_min x_max u_min u_max) ^ N).asHom).hom
        (euclideanDirectSumEquiv
          ((End.of (lqrOneStepParaHom A B Q hQ R hR
            x_min x_max u_min u_max) ^ N).asHom).param.dim
          n (lqrParaPowParamEquiv A B Q hQ R hR x_min x_max u_min u_max N u, x_init),
          x_N)) =
      lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N x_init :=
  ((lqrParaPowParamEquiv A B Q hQ R hR x_min x_max u_min u_max N).toEquiv.iInf_congr
    fun _ ↦ rfl).trans
    (lqrParaPow_represents_movingHorizon A B Q hQ R hR x_min x_max u_min u_max k N x_init)

/-- When `Q` and `R` are positive semidefinite, the optimal value function
`lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N` has convex epigraph as a function of
the initial state. -/
theorem convex_epigraph_lqrMovingHorizonValue {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosSemidef)
    (x_min x_max : EuclideanSpace ℝ (Fin n))
    (u_min u_max : EuclideanSpace ℝ (Fin m))
    (k N : ℕ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      lqrMovingHorizonValue A B Q R x_min x_max u_min u_max k N q.1 ≤ (q.2 : EReal)} := by
  simp_rw [lqrMovingHorizonValue_eq_movingHorizonValue]
  exact convex_epigraph_movingHorizonValue (lqrDynamics A B) (lqrStageCost Q R)
    (convexOn_lqrStageCost hQ hR) (lqrBoxConstraint x_min x_max u_min u_max)
    (convexOn_lqrBoxConstraint x_min x_max u_min u_max) k N

end GeneralLqr

/-! ### Concrete horizon-`10` constrained LQR instance -/

section ListingInstance

/-- Concrete `2 × 2` state transition matrix `A = [0, 1; 1/100, 0]`. -/
noncomputable def listingA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then (1 / 100 : ℝ) else 0)

/-- Unapplied definitional unfolding of `listingA`. -/
theorem listingA_def :
    listingA = Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then (1 / 100 : ℝ) else 0) := by
  rfl

/-- Entrywise evaluation of `listingA`. -/
@[simp]
theorem listingA_apply (i j : Fin 2) :
    listingA i j =
      if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then (1 / 100 : ℝ) else 0) := by
  rfl

/-- Concrete `2 × 1` input matrix `B = [0; 1]`. -/
def listingB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

/-- Unapplied definitional unfolding of `listingB`. -/
theorem listingB_def :
    listingB = Matrix.of fun i _ ↦ if i = 0 then 0 else 1 := by
  rfl

/-- Entrywise evaluation of `listingB`. -/
@[simp]
theorem listingB_apply (i : Fin 2) (j : Fin 1) :
    listingB i j = if i = 0 then 0 else 1 := by
  rfl

/-- Concrete `2 × 2` state cost matrix `Q = 5 I₂`. -/
def listingQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Unapplied definitional unfolding of `listingQ`. -/
theorem listingQ_def :
    listingQ = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Concrete `1 × 1` control cost matrix `R = 3 I₁`. -/
def listingR : Matrix (Fin 1) (Fin 1) ℝ :=
  (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Unapplied definitional unfolding of `listingR`. -/
theorem listingR_def :
    listingR = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

/-- Concrete initial state `x₀ = (3, 1)` in `ℝ²`. -/
noncomputable def listingX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 1

/-- Unapplied definitional unfolding of `listingX0`. -/
theorem listingX0_def :
    listingX0 = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 1 := by
  rfl

/-- Coordinate evaluation of `listingX0`. -/
@[simp]
theorem listingX0_ofLp (i : Fin 2) :
    listingX0.ofLp i = if i = 0 then (3 : ℝ) else 1 := by
  rfl

/-- Concrete lower state bound `x_min = (-3, -2)` in `ℝ²`. -/
noncomputable def listingXMin : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-3 : ℝ) else -2

/-- Unapplied definitional unfolding of `listingXMin`. -/
theorem listingXMin_def :
    listingXMin = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-3 : ℝ) else -2 := by
  rfl

/-- Coordinate evaluation of `listingXMin`. -/
@[simp]
theorem listingXMin_ofLp (i : Fin 2) :
    listingXMin.ofLp i = if i = 0 then (-3 : ℝ) else -2 := by
  rfl

/-- Concrete upper state bound `x_max = (3, 2)` in `ℝ²`. -/
noncomputable def listingXMax : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 2

/-- Unapplied definitional unfolding of `listingXMax`. -/
theorem listingXMax_def :
    listingXMax = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 2 := by
  rfl

/-- Coordinate evaluation of `listingXMax`. -/
@[simp]
theorem listingXMax_ofLp (i : Fin 2) :
    listingXMax.ofLp i = if i = 0 then (3 : ℝ) else 2 := by
  rfl

/-- Concrete lower control bound `u_min = (-1)` in `ℝ¹`. -/
noncomputable def listingUMin : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)

/-- Unapplied definitional unfolding of `listingUMin`. -/
theorem listingUMin_def :
    listingUMin = WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `listingUMin`. -/
@[simp]
theorem listingUMin_ofLp (i : Fin 1) :
    listingUMin.ofLp i = -1 := by
  rfl

/-- Concrete upper control bound `u_max = (1)` in `ℝ¹`. -/
noncomputable def listingUMax : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)

/-- Unapplied definitional unfolding of `listingUMax`. -/
theorem listingUMax_def :
    listingUMax = WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `listingUMax`. -/
@[simp]
theorem listingUMax_ofLp (i : Fin 1) :
    listingUMax.ofLp i = 1 := by
  rfl

/-- Positive semidefiniteness of `listingQ = 5 I₂`. -/
theorem listingQ_posSemidef : listingQ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [listingQ_def]
  · simp only [listingQ_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, Pi.star_apply, star_trivial, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Positive semidefiniteness of `listingR = 3 I₁`. -/
theorem listingR_posSemidef : listingR.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j; simp [listingR_def]
  · simp only [listingR_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_one, Pi.star_apply, star_trivial, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x 0)]

/-- Single-stage `Para(Conv)` endomorphism for the concrete two-state constrained LQR system. -/
noncomputable def listingOneStepParaHom : paraConvObj 2 ⟶ paraConvObj 2 :=
  lqrOneStepParaHom listingA listingB listingQ listingQ_posSemidef listingR listingR_posSemidef
    listingXMin listingXMax listingUMin listingUMax

/-- Unapplied definitional unfolding of `listingOneStepParaHom`. -/
theorem listingOneStepParaHom_def :
    listingOneStepParaHom =
      lqrOneStepParaHom listingA listingB listingQ listingQ_posSemidef listingR
        listingR_posSemidef listingXMin listingXMax listingUMin listingUMax := by
  rfl

/-- Explicit deadbeat horizon-`10` control sequence steering `x₀ = (3, 1)` to `(1, 0)` at step
`1` and to `(0, 0)` for all steps `2 ≤ i ≤ 10`, via `u₀ = -3/100`, `u₁ = -1/100`, and `uᵢ = 0`
for `i ≥ 2`. -/
noncomputable def listingDeadbeatControl : Fin 10 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦
    if i.val = 0 then WithLp.toLp 2 fun _ ↦ (-3 / 100 : ℝ)
    else if i.val = 1 then WithLp.toLp 2 fun _ ↦ (-1 / 100 : ℝ)
    else 0

/-- Unapplied definitional unfolding of `listingDeadbeatControl`. -/
theorem listingDeadbeatControl_def :
    listingDeadbeatControl = fun i : Fin 10 ↦
      if i.val = 0 then WithLp.toLp 2 fun _ ↦ (-3 / 100 : ℝ)
      else if i.val = 1 then WithLp.toLp 2 fun _ ↦ (-1 / 100 : ℝ)
      else 0 := by
  rfl

/-- Pointwise evaluation of `listingDeadbeatControl` at step `i : Fin 10`. -/
@[simp]
theorem listingDeadbeatControl_apply (i : Fin 10) :
    listingDeadbeatControl i =
      if i.val = 0 then WithLp.toLp 2 fun _ ↦ (-3 / 100 : ℝ)
      else if i.val = 1 then WithLp.toLp 2 fun _ ↦ (-1 / 100 : ℝ)
      else 0 := by
  rfl

private lemma listingStep_apply (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    lqrDynamics listingA listingB (x, u) =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then x.ofLp 1 else (1 / 100 : ℝ) * x.ofLp 0 + u.ofLp 0 := by
  ext i
  rw [lqrDynamics_apply]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

private lemma listingCost_apply (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    lqrStageCost listingQ listingR (x, u) =
      5 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + 3 * u.ofLp 0 ^ 2 := by
  rw [lqrStageCost_apply, listingQ_def, listingR_def]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- Closed-form rolled-out state trajectory under `listingDeadbeatControl` over `i : Fin 11`:
`x 0 = (3, 1)`, `x 1 = (1, 0)`, and `x i = (0, 0)` for `2 ≤ i.val`. -/
theorem listingDeadbeatRollout_eq (i : Fin 11) :
    rolloutState (⇑(lqrDynamics listingA listingB)) listingX0 listingDeadbeatControl i =
      if i.val = 0 then listingX0
      else if i.val = 1 then WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
      else 0 := by
  induction i using Fin.induction with
  | zero =>
    simp [rolloutState_zero]
  | succ k ih =>
    rw [rolloutState_succ, ih, listingStep_apply]
    rcases k with ⟨kval, hk⟩
    interval_cases kval
    · ext j
      fin_cases j
      · simp
      · simp
        norm_num
    · ext j
      fin_cases j
      · simp
      · simp
        norm_num
    all_goals
      ext j
      fin_cases j <;> simp

/-- Operational box constraints hold at every step `i : Fin 10` along
`listingDeadbeatControl`. -/
theorem listingDeadbeatControl_feasible (i : Fin 10) :
    lqrBoxConstraint listingXMin listingXMax listingUMin listingUMax
      (rolloutState (⇑(lqrDynamics listingA listingB)) listingX0
        listingDeadbeatControl i.castSucc, listingDeadbeatControl i) ≤ 0 := by
  rw [lqrBoxConstraint_nonpos_iff, listingDeadbeatRollout_eq]
  rcases i with ⟨ival, hi⟩
  interval_cases ival
  all_goals
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;>
      simp <;>
      norm_num

/-- Exact finite-horizon quadratic cost `55003 / 1000` achieved by `listingDeadbeatControl`. -/
theorem listingDeadbeatControl_objective :
    mpcHorizonObjective (lqrStageCost listingQ listingR) 10
      (rolloutState (⇑(lqrDynamics listingA listingB)) listingX0 listingDeadbeatControl)
      listingDeadbeatControl = 55003 / 1000 := by
  rw [mpcHorizonObjective_apply]
  have hterm : ∀ i : Fin 10,
      lqrStageCost listingQ listingR
        (rolloutState (⇑(lqrDynamics listingA listingB)) listingX0
          listingDeadbeatControl i.castSucc, listingDeadbeatControl i) =
        if i.val = 0 then (500027 / 10000 : ℝ)
        else if i.val = 1 then (50003 / 10000 : ℝ)
        else 0 := by
    intro i
    rw [listingCost_apply, listingDeadbeatRollout_eq]
    rcases i with ⟨ival, hi⟩
    interval_cases ival <;> simp <;> norm_num
  simp_rw [hterm]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  norm_num

/-- Explicit existence of `ℕ`-indexed state and control sequences satisfying
`lqrMovingHorizonFeasible` at `k = 0`, `N = 10`, `x_init = listingX0` with exact objective
`55003 / 1000`. -/
theorem listingDeadbeat_exists_lqrMovingHorizonFeasible :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 1)),
      lqrMovingHorizonFeasible listingA listingB listingXMin listingXMax listingUMin listingUMax
        0 10 listingX0 x u ∧
      (∑ i ∈ Finset.Ico 0 (0 + 10),
        (dotProduct (x i).ofLp (listingQ.mulVec (x i).ofLp) +
          dotProduct (u i).ofLp (listingR.mulVec (u i).ofLp))) = 55003 / 1000 := by
  let xNat : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if hi : i < 11 then
      rolloutState (⇑(lqrDynamics listingA listingB)) listingX0 listingDeadbeatControl ⟨i, hi⟩
    else 0
  let uNat : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦
    if hi : i < 10 then listingDeadbeatControl ⟨i, hi⟩ else 0
  refine ⟨xNat, uNat, ?_, ?_⟩
  · rw [lqrMovingHorizonFeasible_iff_movingHorizonFeasible, movingHorizonFeasible_iff]
    refine ⟨by simp [xNat, rolloutState_zero], fun i _ hi ↦ ?_⟩
    have hi10 : i < 10 := by omega
    have hi11 : i < 11 := by omega
    have hisucc : i + 1 < 11 := by omega
    have hx_i : xNat i =
        rolloutState (⇑(lqrDynamics listingA listingB)) listingX0
          listingDeadbeatControl (⟨i, hi10⟩ : Fin 10).castSucc := by
      simp [xNat, hi11, Fin.castSucc_mk]
    have hx_succ : xNat (i + 1) =
        rolloutState (⇑(lqrDynamics listingA listingB)) listingX0
          listingDeadbeatControl (⟨i, hi10⟩ : Fin 10).succ := by
      simp [xNat, hisucc, Fin.succ_mk]
    have hu_i : uNat i = listingDeadbeatControl ⟨i, hi10⟩ := by
      simp [uNat, hi10]
    rw [hx_i, hx_succ, hu_i]
    exact ⟨rolloutState_succ _ _ _ _, listingDeadbeatControl_feasible ⟨i, hi10⟩⟩
  · have hsum :
        (∑ i ∈ Finset.Ico 0 (0 + 10),
          (dotProduct (xNat i).ofLp (listingQ.mulVec (xNat i).ofLp) +
            dotProduct (uNat i).ofLp (listingR.mulVec (uNat i).ofLp))) =
        ∑ i : Fin 10, lqrStageCost listingQ listingR
          (rolloutState (⇑(lqrDynamics listingA listingB)) listingX0
            listingDeadbeatControl i.castSucc, listingDeadbeatControl i) := by
      rw [Nat.zero_add, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi11 : i.val < 11 := by omega
      have hfin : (⟨i.val, hi11⟩ : Fin 11) = i.castSucc := rfl
      simp [xNat, uNat, i.isLt, hi11, hfin]
    rw [hsum, ← mpcHorizonObjective_apply, listingDeadbeatControl_objective]

/-- Categorical `Para(Conv)` value representation and strict two-sided extended-real bounds for
the concrete `n = 2`, `m = 1`, `N = 10` constrained LQR problem starting from
`listingX0 = (3, 1)`. -/
theorem listingLqr_horizon10_bounds :
    let V := lqrMovingHorizonValue listingA listingB listingQ listingR
      listingXMin listingXMax listingUMin listingUMax 0 10 listingX0
    V = (⨅ (p : ((End.of listingOneStepParaHom ^ 10).asHom).param.space)
          (x_N : EuclideanSpace ℝ (Fin 2)),
        ((End.of listingOneStepParaHom ^ 10).asHom).hom
          (euclideanDirectSumEquiv
            ((End.of listingOneStepParaHom ^ 10).asHom).param.dim 2 (p, listingX0),
            x_N)) ∧
      ((50 : ℝ) : EReal) ≤ V ∧
      V ≤ ((55003 / 1000 : ℝ) : EReal) ∧
      V ≠ ⊥ ∧
      V ≠ ⊤ := by
  dsimp only
  let V := lqrMovingHorizonValue listingA listingB listingQ listingR
    listingXMin listingXMax listingUMin listingUMax 0 10 listingX0
  have hRep :
      V = ⨅ (p : ((End.of listingOneStepParaHom ^ 10).asHom).param.space)
            (x_N : EuclideanSpace ℝ (Fin 2)),
          ((End.of listingOneStepParaHom ^ 10).asHom).hom
            (euclideanDirectSumEquiv
              ((End.of listingOneStepParaHom ^ 10).asHom).param.dim 2 (p, listingX0),
              x_N) := by
    dsimp only [V]
    rw [listingOneStepParaHom_def]
    exact (lqrParaPow_represents_movingHorizon listingA listingB listingQ listingQ_posSemidef
      listingR listingR_posSemidef listingXMin listingXMax listingUMin listingUMax 0 10
      listingX0).symm
  have hLower : ((50 : ℝ) : EReal) ≤ V := by
    dsimp only [V]
    rw [lqrMovingHorizonValue_apply]
    refine le_iInf fun x ↦ le_iInf fun u ↦ le_iInf fun hfeas ↦ ?_
    refine EReal.coe_le_coe_iff.mpr ?_
    have hx0 : x 0 = listingX0 := hfeas.1
    have h0mem : (0 : ℕ) ∈ Finset.Ico 0 (0 + 10) := by simp
    have hsum_ge :
        lqrStageCost listingQ listingR (x 0, u 0) ≤
          ∑ i ∈ Finset.Ico 0 (0 + 10),
            (dotProduct (x i).ofLp (listingQ.mulVec (x i).ofLp) +
              dotProduct (u i).ofLp (listingR.mulVec (u i).ofLp)) := by
      refine Finset.single_le_sum
        (fun i _ ↦ lqrStageCost_nonneg listingQ_posSemidef listingR_posSemidef (x i, u i)) h0mem
    have hstage0 : (50 : ℝ) ≤ lqrStageCost listingQ listingR (x 0, u 0) := by
      rw [hx0, listingCost_apply]
      simp only [listingX0_ofLp, Fin.isValue, ↓reduceIte, one_ne_zero]
      have hsq : 0 ≤ (u 0).ofLp 0 ^ 2 := sq_nonneg _
      linarith
    exact hstage0.trans hsum_ge
  have hUpper : V ≤ ((55003 / 1000 : ℝ) : EReal) := by
    dsimp only [V]
    rw [lqrMovingHorizonValue_eq_mpcHorizonValue, mpcHorizonValue_eq_iInf_controls,
      ← listingDeadbeatControl_objective]
    exact iInf_le_of_le listingDeadbeatControl (iInf_le _ listingDeadbeatControl_feasible)
  have hNeBot : V ≠ ⊥ := by
    intro hBot
    rw [hBot] at hLower
    exact not_le_of_gt (EReal.bot_lt_coe 50) hLower
  have hNeTop : V ≠ ⊤ := by
    intro hTop
    rw [hTop] at hUpper
    exact not_le_of_gt (EReal.coe_lt_top (55003 / 1000)) hUpper
  exact ⟨hRep, hLower, hUpper, hNeBot, hNeTop⟩

end ListingInstance

end Papers.arxiv_2305_03820
