module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wei Kang, Liang Xu, and Hong Zhou, "A Surrogate Data Assimilation Model for the Estimation of
Dynamical System in a Limited Area", arXiv:2307.07178 (v1), https://arxiv.org/abs/2307.07178v1.
Original paper copyright (c) 2023 Wei Kang, Liang Xu, and Hong Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Gramian
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Quantitative Observability and Spectral Gramian Formulas for Linear Discrete-Time Systems
Formalizes Sections 2.1–2.2 and the Section 4 linear predictability remark of Wei Kang, Liang Xu,
and Hong Zhou, *A Surrogate Data Assimilation Model for the Estimation of Dynamical System in a
Limited Area* (`arXiv:2307.07178v1`):
1. **Linear trajectories & $\epsilon$-indistinguishability**: unforced orbits
   `IsLinearOrbitUpTo` and `IsLinearOrbit`, sensor indistinguishability
   `AreEpsIndistinguishable`, scalar readouts `scalarReadout`, estimate/error sets
   `indistinguishableEstimates` and `indistinguishableErrorSqSet`, and strong
   observability `IsStronglyObservable`.
2. **Window Gramian & QCQP reduction**: inclusive $(K + 1)$-step observability Gramian
   `windowObsGramian`, PSD full-rank equivalences, QCQP objective sets
   `qcqpObjectiveSet` and `qcqpSublevelObjectiveSet`, and trajectory-to-boundary QCQP
   equivalence under $H \neq 0$ and $\epsilon > 0$.
3. **Spectral closed form & repeated-eigenvalue analysis**: `IsUnitEigenvectorMatrix`,
   `IsOrthonormalEigenbasis`, orthogonality for distinct eigenvalues, closed-form positive
   definite QCQP maximum and KKT optimizer, $M G^{-1} M^\top$ basis invariance, and a `Fin 2`
   repeated-eigenvalue witness for non-orthogonal unit eigenvectors.
4. **Singular Gramians & primary QCQP**: unbounded initial perturbations in $\ker G$
   (`zero_eigenvector_unbounded_indistinguishable`), clamped eigenvalues `modifiedEigenvalue`,
   regularized Gramians `modifiedGramianOfBasis` and `modifiedGramian` with eigenbasis invariance,
   `clampedInvWeight`, primary QCQP closed form, canonical radii `primaryQcqpRadius`,
   `linearPrimaryObsRadius`, and `linearPredictabilityRadius`, and `Fin 3` full-rank and partially
   observable witnesses.
## Main declarations
- `IsLinearOrbitUpTo`, `IsLinearOrbit`, `AreEpsIndistinguishable`,
  `scalarReadout`, `indistinguishableEstimates`,
  `indistinguishableErrorSqSet`, `IsStronglyObservable`,
  `abs_sub_lt_of_isStronglyObservable`, `windowObsGramian`,
  `posSemidef_rank_eq_card_iff_posDef`, `posSemidef_posDef_iff_isUnit_det`.
- `qcqpObjectiveSet`, `qcqpSublevelObjectiveSet`,
  `isGreatest_indistinguishableErrorSqSet_iff_qcqp`,
  `iSup_indistinguishableErrorSqSet_eq_qcqp`, `bddAbove_qcqpObjectiveSet_iff_ker_le`.
- `IsUnitEigenvectorMatrix`, `IsOrthonormalEigenbasis`,
  `isOrthonormalEigenbasis_of_injective`, `isGreatest_qcqpObjectiveSet_of_posDef`,
  `exists_kkt_optimizer_qcqpObjectiveSet`, `sum_sq_div_eq_quad_inv`,
  `isGreatest_qcqp_windowObsGramian`, `isGreatest_indistinguishableErrorSqSet_thm1`,
  `isGreatest_qcqp_windowObsGramian_of_injective`,
  `isGreatest_qcqp_windowObsGramian_spectral`,
  `thm1_nonorthogonal_unit_eigenvectors_counterexample`.
- `zero_eigenvector_unbounded_indistinguishable`, `modifiedEigenvalue`,
  `modifiedGramianOfBasis`, `modifiedGramian`,
  `modifiedGramianOfBasis_eq_of_isOrthonormalEigenbasis`, `clampedInvWeight`,
  `isGreatest_primary_qcqp`, `isGreatest_window_primary_qcqp`,
  `primaryQcqpRadius`, `linearPrimaryObsRadius`,
  `linearPredictabilityRadius`, `fin3_coupled_chain_full_rank_obs_witness`,
  `fin3_partially_observable_unbounded_vs_primary_witness`.
## Source correspondence
- Section 2.1: `\label{sec_obs}`, `\label{eq_unobs_formular}`–`\label{eq_exp2}`.
- Section 2.2 & Section 4: `\label{sec_singularG}`, lines 700–702.
## Formalization Notes
- In `\label{thm1}` and `\label{corollary1}`, $T$ has unit eigenvectors of $G$ as columns and the
  derivation uses $T^\top = T^{-1}$. Orthogonal columns hold automatically when all eigenvalues are
  distinct (`isOrthonormalEigenbasis_of_injective`), whereas for repeated eigenvalues
  non-orthogonal unit eigenvectors can make the stated sums differ from the true QCQP maxima
  (`thm1_nonorthogonal_unit_eigenvectors_counterexample`,
  `corollary1_nonorthogonal_unit_eigenvectors_counterexample`). Formulating the spectral
  basis via `IsOrthonormalEigenbasis` gives the exact basis-independent formulas.
- In `\label{eq_tilderho}`, $\min\{\epsilon^2 / \sigma_i, \delta^2\}$ is written for $\sigma_i \ge
  0$ including $\sigma_i = 0$; `clampedInvWeight` formalizes this via `ℝ≥0∞` so that it
  equals $\epsilon^2 / \max\{\sigma_i, \epsilon^2 / \delta^2\}$ for all $\sigma_i \ge 0$.
-/

@[expose] public section

open Matrix WithLp
open scoped Matrix ENNReal

namespace Papers.arxiv_2307_07178

/-! ### Linear discrete-time trajectories -/

section LinearOrbits
variable {n m : Type*} [Fintype n]
/-- A state sequence $u : \mathbb{N} \to \mathbb{R}^n$ satisfies $u(k + 1) = A u(k)$ for $k < K$. -/
def IsLinearOrbitUpTo (A : Matrix n n ℝ) (K : ℕ) (u : ℕ → n → ℝ) : Prop :=
  ∀ k < K, u (k + 1) = A *ᵥ u k
theorem isLinearOrbitUpTo_def (A : Matrix n n ℝ) (K : ℕ) (u : ℕ → n → ℝ) :
    IsLinearOrbitUpTo A K u = (∀ k < K, u (k + 1) = A *ᵥ u k) := rfl
@[simp] lemma isLinearOrbitUpTo_iff {A : Matrix n n ℝ} {K : ℕ} {u : ℕ → n → ℝ} :
    IsLinearOrbitUpTo A K u ↔ ∀ k < K, u (k + 1) = A *ᵥ u k := Iff.rfl
/-- Every state sequence vacuously satisfies the linear transition condition on horizon `0`. -/
lemma isLinearOrbitUpTo_zero (A : Matrix n n ℝ) (u : ℕ → n → ℝ) :
    IsLinearOrbitUpTo A 0 u := by simp
/-- A state sequence $u : \mathbb{N} \to \mathbb{R}^n$ satisfies $u(k + 1) = A u(k)$ for all $k$. -/
def IsLinearOrbit (A : Matrix n n ℝ) (u : ℕ → n → ℝ) : Prop := ∀ k : ℕ, u (k + 1) = A *ᵥ u k
theorem isLinearOrbit_def (A : Matrix n n ℝ) (u : ℕ → n → ℝ) :
    IsLinearOrbit A u = (∀ k : ℕ, u (k + 1) = A *ᵥ u k) := rfl
@[simp] lemma isLinearOrbit_iff {A : Matrix n n ℝ} {u : ℕ → n → ℝ} :
    IsLinearOrbit A u ↔ ∀ k : ℕ, u (k + 1) = A *ᵥ u k := Iff.rfl
/-- Every infinite-horizon linear orbit restricts to a finite-horizon linear orbit on $[0, K]$. -/
theorem IsLinearOrbit.isLinearOrbitUpTo {A : Matrix n n ℝ} {u : ℕ → n → ℝ}
    (hu : IsLinearOrbit A u) (K : ℕ) : IsLinearOrbitUpTo A K u := fun k _ ↦ hu k
/-- Monotonicity of `Matrix.IsLinearOrbitUpTo` when shrinking the horizon. -/
theorem IsLinearOrbitUpTo.mono {A : Matrix n n ℝ} {K₁ K₂ : ℕ} {u : ℕ → n → ℝ}
    (hu : IsLinearOrbitUpTo A K₂ u) (hK : K₁ ≤ K₂) : IsLinearOrbitUpTo A K₁ u :=
  fun k hk ↦ hu k (lt_of_lt_of_le hk hK)
/-- `Matrix.controlTrajectory A 0 x₀ 0` is an infinite-horizon linear orbit starting at $x_0$. -/
theorem isLinearOrbit_controlTrajectory_zero (A : Matrix n n ℝ) (x₀ : n → ℝ) :
    IsLinearOrbit A (controlTrajectory A (0 : Matrix n (Fin 0) ℝ) x₀ 0) := fun _ ↦ by simp
/-- Power-iteration sequence $k \mapsto A^k x_0$ forms an infinite-horizon linear orbit. -/
theorem isLinearOrbit_pow_mulVec [DecidableEq n] (A : Matrix n n ℝ) (x₀ : n → ℝ) :
    IsLinearOrbit A (fun k ↦ (A ^ k) *ᵥ x₀) := fun _ ↦ by
  dsimp only; rw [pow_succ', mulVec_mulVec]
/-- Unforced linear orbit formula up to step $K$: $u(k) = A^k u(0)$ for every $k \le K$. -/
theorem IsLinearOrbitUpTo.eq_pow_mulVec [DecidableEq n] {A : Matrix n n ℝ} {K : ℕ}
    {u : ℕ → n → ℝ} (hu : IsLinearOrbitUpTo A K u) {k : ℕ} (hk : k ≤ K) :
    u k = (A ^ k) *ᵥ u 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hu k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), pow_succ', mulVec_mulVec]
/-- Bridge from `Matrix.IsLinearOrbitUpTo` to `Matrix.controlTrajectory` with zero input matrix. -/
theorem IsLinearOrbitUpTo.eq_controlTrajectory_zero {A : Matrix n n ℝ} {K : ℕ}
    {u : ℕ → n → ℝ} (hu : IsLinearOrbitUpTo A K u) {k : ℕ} (hk : k ≤ K) :
    u k = controlTrajectory A (0 : Matrix n (Fin 0) ℝ) (u 0) 0 k := by
  classical
  rw [hu.eq_pow_mulVec hk, controlTrajectory_zero_control]
/-- Sensor output propagation along a finite-horizon linear orbit: $H u(k) = (H A^k) u(0)$. -/
theorem IsLinearOrbitUpTo.mulVec_eq_mul_pow_mulVec [DecidableEq n] {A : Matrix n n ℝ}
    {K : ℕ} {u : ℕ → n → ℝ} (hu : IsLinearOrbitUpTo A K u) (H : Matrix m n ℝ)
    {k : ℕ} (hk : k ≤ K) : H *ᵥ u k = (H * A ^ k) *ᵥ u 0 := by
  rw [hu.eq_pow_mulVec hk, mulVec_mulVec]
/-- Every infinite-horizon linear orbit equals `controlTrajectory A 0 (u 0) 0`. -/
theorem isLinearOrbit_iff_eq_controlTrajectory_zero {A : Matrix n n ℝ} {u : ℕ → n → ℝ} :
    IsLinearOrbit A u ↔ u = controlTrajectory A (0 : Matrix n (Fin 0) ℝ) (u 0) 0 := by
  refine ⟨fun hu ↦ funext fun k ↦ (hu.isLinearOrbitUpTo k).eq_controlTrajectory_zero le_rfl,
    fun h k ↦ ?_⟩
  conv_lhs => rw [h]
  conv_rhs => rw [h]
  simp

end LinearOrbits

/-! ### Indistinguishability, scalar readouts, and strong observability -/

section Indistinguishability
variable {n m : Type*} [Fintype n] [Fintype m]
/-- Two trajectories $u, \hat u$ are $\epsilon$-indistinguishable under $H$ over $[0, K]$ if
$\sum_{k=0}^K \|H \hat u(k) - H u(k)\|_2^2 \le \epsilon^2$. -/
def AreEpsIndistinguishable (H : Matrix m n ℝ) (K : ℕ) (ε : ℝ) (u uHat : ℕ → n → ℝ) : Prop :=
  ∑ k ∈ Finset.range (K + 1), ‖toLp 2 (H *ᵥ uHat k - H *ᵥ u k)‖ ^ 2 ≤ ε ^ 2
theorem areEpsIndistinguishable_def (H : Matrix m n ℝ) (K : ℕ) (ε : ℝ) (u uHat : ℕ → n → ℝ) :
    AreEpsIndistinguishable H K ε u uHat =
      (∑ k ∈ Finset.range (K + 1), ‖toLp 2 (H *ᵥ uHat k - H *ᵥ u k)‖ ^ 2 ≤ ε ^ 2) := rfl
@[simp, grind =]
lemma areEpsIndistinguishable_iff {H : Matrix m n ℝ} {K : ℕ} {ε : ℝ} {u uHat : ℕ → n → ℝ} :
    AreEpsIndistinguishable H K ε u uHat ↔
      ∑ k ∈ Finset.range (K + 1), ‖toLp 2 (H *ᵥ uHat k - H *ᵥ u k)‖ ^ 2 ≤ ε ^ 2 := Iff.rfl
/-- Symmetry of $\epsilon$-indistinguishability in $(u, \hat u)$. -/
theorem AreEpsIndistinguishable.symm {H : Matrix m n ℝ} {K : ℕ} {ε : ℝ} {u uHat : ℕ → n → ℝ}
    (h : AreEpsIndistinguishable H K ε u uHat) : AreEpsIndistinguishable H K ε uHat u := by
  rw [areEpsIndistinguishable_iff] at h ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h
  rw [← neg_sub (H *ᵥ uHat k) (H *ᵥ u k), toLp_neg, norm_neg]
/-- Symmetric equivalence for `Matrix.AreEpsIndistinguishable`. -/
theorem areEpsIndistinguishable_comm {H : Matrix m n ℝ} {K : ℕ} {ε : ℝ} {u uHat : ℕ → n → ℝ} :
    AreEpsIndistinguishable H K ε u uHat ↔ AreEpsIndistinguishable H K ε uHat u :=
  ⟨AreEpsIndistinguishable.symm, AreEpsIndistinguishable.symm⟩
/-- Reflexivity of $\epsilon$-indistinguishability for every $\epsilon \in \mathbb{R}$. -/
theorem areEpsIndistinguishable_refl (H : Matrix m n ℝ) (K : ℕ) (ε : ℝ) (u : ℕ → n → ℝ) :
    AreEpsIndistinguishable H K ε u u := by rw [areEpsIndistinguishable_iff]; simp [sq_nonneg ε]
private lemma euclidean_norm_sq_eq_dotProduct {p : Type*} [Fintype p] (v : p → ℝ) :
    ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
private lemma norm_toLp_eq_one_iff {p : Type*} [Fintype p] {v : p → ℝ} :
    ‖toLp 2 v‖ = 1 ↔ v ⬝ᵥ v = 1 := by
  rw [← euclidean_norm_sq_eq_dotProduct]
  exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by have := norm_nonneg (toLp 2 v); nlinarith⟩
/-- Dot-product characterization of `Matrix.AreEpsIndistinguishable`. -/
theorem areEpsIndistinguishable_iff_sum_dotProduct {H : Matrix m n ℝ} {K : ℕ} {ε : ℝ}
    {u uHat : ℕ → n → ℝ} :
    AreEpsIndistinguishable H K ε u uHat ↔
      ∑ k ∈ Finset.range (K + 1),
        (H *ᵥ (uHat k - u k)) ⬝ᵥ (H *ᵥ (uHat k - u k)) ≤ ε ^ 2 := by
  rw [areEpsIndistinguishable_iff]
  have hsum : (∑ k ∈ Finset.range (K + 1), ‖toLp 2 (H *ᵥ uHat k - H *ᵥ u k)‖ ^ 2) =
      ∑ k ∈ Finset.range (K + 1), (H *ᵥ (uHat k - u k)) ⬝ᵥ (H *ᵥ (uHat k - u k)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← mulVec_sub, euclidean_norm_sq_eq_dotProduct]
  rw [hsum]
/-- Scalar readout functional $z = (W x)_0 \in \mathbb{R}$ for $W \in \mathbb{R}^{1 \times n}$. -/
def scalarReadout (W : Matrix (Fin 1) n ℝ) (x : n → ℝ) : ℝ := (W *ᵥ x) 0
theorem scalarReadout_def (W : Matrix (Fin 1) n ℝ) (x : n → ℝ) :
    scalarReadout W x = (W *ᵥ x) 0 := rfl
@[simp, grind =] lemma scalarReadout_apply (W : Matrix (Fin 1) n ℝ) (x : n → ℝ) :
    scalarReadout W x = (W *ᵥ x) 0 := rfl
/-- Additivity of `Matrix.scalarReadout`. -/
theorem scalarReadout_add (W : Matrix (Fin 1) n ℝ) (x y : n → ℝ) :
    scalarReadout W (x + y) = scalarReadout W x + scalarReadout W y := by simp [mulVec_add]
/-- Subtraction preservation for `Matrix.scalarReadout`. -/
theorem scalarReadout_sub (W : Matrix (Fin 1) n ℝ) (x y : n → ℝ) :
    scalarReadout W (x - y) = scalarReadout W x - scalarReadout W y := by simp [mulVec_sub]
/-- Scalar homogeneity of `Matrix.scalarReadout`. -/
theorem scalarReadout_smul (W : Matrix (Fin 1) n ℝ) (c : ℝ) (x : n → ℝ) :
    scalarReadout W (c • x) = c * scalarReadout W x := by simp [mulVec_smul]
private lemma sq_mulVec_zero_eq_dotProduct (W : Matrix (Fin 1) n ℝ) (x : n → ℝ) :
    ((W *ᵥ x) 0) ^ 2 = x ⬝ᵥ ((Wᵀ * W) *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]; simp [dotProduct, sq]
/-- Rank-one quadratic form identity `(scalarReadout W x) ^ 2 = x ⬝ᵥ ((Wᵀ * W) *ᵥ x)`. -/
theorem sq_scalarReadout_eq_dotProduct (W : Matrix (Fin 1) n ℝ) (x : n → ℝ) :
    (scalarReadout W x) ^ 2 = x ⬝ᵥ ((Wᵀ * W) *ᵥ x) := sq_mulVec_zero_eq_dotProduct W x
/-- Set of indistinguishable scalar estimates $\hat z = (W \hat u(K))_0$ of $z(K) = (W u(K))_0$. -/
def indistinguishableEstimates (A : Matrix n n ℝ) (H : Matrix m n ℝ) (W : Matrix (Fin 1) n ℝ)
    (K : ℕ) (ε : ℝ) (u : ℕ → n → ℝ) : Set ℝ :=
  { zHat | ∃ uHat : ℕ → n → ℝ,
    IsLinearOrbitUpTo A K uHat ∧ AreEpsIndistinguishable H K ε u uHat ∧ zHat = (W *ᵥ uHat K) 0 }
theorem indistinguishableEstimates_def (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K : ℕ) (ε : ℝ) (u : ℕ → n → ℝ) :
    indistinguishableEstimates A H W K ε u =
      { zHat | ∃ uHat : ℕ → n → ℝ, IsLinearOrbitUpTo A K uHat ∧
        AreEpsIndistinguishable H K ε u uHat ∧ zHat = (W *ᵥ uHat K) 0 } := rfl
@[simp, grind =] lemma mem_indistinguishableEstimates_iff {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε : ℝ} {u : ℕ → n → ℝ} {zHat : ℝ} :
    zHat ∈ indistinguishableEstimates A H W K ε u ↔
      ∃ uHat : ℕ → n → ℝ, IsLinearOrbitUpTo A K uHat ∧
        AreEpsIndistinguishable H K ε u uHat ∧ zHat = (W *ᵥ uHat K) 0 := Iff.rfl
/-- Set of squared estimation errors $((W \hat u(K))_0 - (W u(K))_0)^2$ over all linear orbits
$\hat u$ on $[0, K]$ that are $\epsilon$-indistinguishable from $u$. -/
def indistinguishableErrorSqSet (A : Matrix n n ℝ) (H : Matrix m n ℝ) (W : Matrix (Fin 1) n ℝ)
    (K : ℕ) (ε : ℝ) (u : ℕ → n → ℝ) : Set ℝ :=
  { val | ∃ uHat : ℕ → n → ℝ,
    IsLinearOrbitUpTo A K uHat ∧ AreEpsIndistinguishable H K ε u uHat ∧
      val = ((W *ᵥ uHat K) 0 - (W *ᵥ u K) 0) ^ 2 }
theorem indistinguishableErrorSqSet_def (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K : ℕ) (ε : ℝ) (u : ℕ → n → ℝ) :
    indistinguishableErrorSqSet A H W K ε u =
      { val | ∃ uHat : ℕ → n → ℝ, IsLinearOrbitUpTo A K uHat ∧
        AreEpsIndistinguishable H K ε u uHat ∧
          val = ((W *ᵥ uHat K) 0 - (W *ᵥ u K) 0) ^ 2 } := rfl
@[simp, grind =] lemma mem_indistinguishableErrorSqSet_iff {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε : ℝ} {u : ℕ → n → ℝ} {val : ℝ} :
    val ∈ indistinguishableErrorSqSet A H W K ε u ↔
      ∃ uHat : ℕ → n → ℝ, IsLinearOrbitUpTo A K uHat ∧
        AreEpsIndistinguishable H K ε u uHat ∧
          val = ((W *ᵥ uHat K) 0 - (W *ᵥ u K) 0) ^ 2 := Iff.rfl
/-- When $u$ is a linear orbit on $[0, K]$, $0 \in \mathrm{indistinguishableErrorSqSet}$. -/
theorem zero_mem_indistinguishableErrorSqSet {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε : ℝ} {u : ℕ → n → ℝ} (hu : IsLinearOrbitUpTo A K u) :
    0 ∈ indistinguishableErrorSqSet A H W K ε u :=
  ⟨u, hu, areEpsIndistinguishable_refl H K ε u, by simp⟩
/-- Strong observability criterion: $\rho < \mathrm{tol}$. -/
def IsStronglyObservable (ρ tol : ℝ) : Prop := ρ < tol
theorem isStronglyObservable_def (ρ tol : ℝ) : IsStronglyObservable ρ tol = (ρ < tol) := rfl
@[simp, grind =]
lemma isStronglyObservable_iff {ρ tol : ℝ} : IsStronglyObservable ρ tol ↔ ρ < tol := Iff.rfl
/-- Worst-case error bound $|\hat z - (W u(K))_0| \le \rho$ for indistinguishable estimates. -/
theorem abs_sub_le_of_indistinguishableEstimates {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε ρ : ℝ} {u : ℕ → n → ℝ} (hρ : 0 ≤ ρ)
    (hbound : ∀ x ∈ indistinguishableErrorSqSet A H W K ε u, x ≤ ρ ^ 2)
    {zHat : ℝ} (hz : zHat ∈ indistinguishableEstimates A H W K ε u) :
    |zHat - (W *ᵥ u K) 0| ≤ ρ := by
  rcases hz with ⟨uHat, huHat, hind, rfl⟩
  simpa [abs_of_nonneg hρ] using sq_le_sq.mp (hbound _ ⟨uHat, huHat, hind, rfl⟩)
/-- Under strong observability ($\rho < \mathrm{tol}$ with $\rho \ge 0$), every indistinguishable
estimate lies strictly within the $\mathrm{tol}$-neighborhood of $z(K) = (W u(K))_0$. -/
theorem abs_sub_lt_of_isStronglyObservable {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε ρ tol : ℝ} {u : ℕ → n → ℝ}
    (hρ : 0 ≤ ρ) (hobs : IsStronglyObservable ρ tol)
    (hbound : ∀ x ∈ indistinguishableErrorSqSet A H W K ε u, x ≤ ρ ^ 2)
    {zHat : ℝ} (hz : zHat ∈ indistinguishableEstimates A H W K ε u) :
    |zHat - (W *ᵥ u K) 0| < tol :=
  lt_of_le_of_lt (abs_sub_le_of_indistinguishableEstimates hρ hbound hz) hobs
/-- Specialization of `Matrix.abs_sub_lt_of_isStronglyObservable` when $\rho^2$ is greatest. -/
theorem IsGreatest.abs_sub_lt_of_isStronglyObservable {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε ρ tol : ℝ} {u : ℕ → n → ℝ}
    (hmax : IsGreatest (indistinguishableErrorSqSet A H W K ε u) (ρ ^ 2))
    (hρ : 0 ≤ ρ) (hobs : IsStronglyObservable ρ tol)
    {zHat : ℝ} (hz : zHat ∈ indistinguishableEstimates A H W K ε u) :
    |zHat - (W *ᵥ u K) 0| < tol :=
  Papers.arxiv_2307_07178.abs_sub_lt_of_isStronglyObservable hρ hobs (fun _ hx ↦ hmax.2 hx) hz

end Indistinguishability

/-! ### Window observability Gramian, PSD rank equivalences, and QCQP sets -/

section WindowGramian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
/-- Inclusive $[0, K]$ window observability Gramian $G = \sum_{k=0}^K (A^\top)^k H^\top H A^k =
W_o(A, H, K + 1) \in M_n(\mathbb{R})$. -/
def windowObsGramian (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ) : Matrix n n ℝ :=
  observabilityGramian A H (K + 1)
theorem windowObsGramian_def (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ) :
    windowObsGramian A H K = observabilityGramian A H (K + 1) := rfl
/-- Explicit transpose-power sum formula $G = \sum_{k=0}^K (A^\top)^k H^\top H A^k$. -/
theorem windowObsGramian_eq_sum (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ) :
    windowObsGramian A H K = ∑ k ∈ Finset.range (K + 1), (Aᵀ ^ k) * Hᵀ * H * A ^ k := by
  rw [windowObsGramian_def, observabilityGramian_eq_sum_transpose_pow_mul]
@[simp] lemma transpose_windowObsGramian (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ) :
    (windowObsGramian A H K)ᵀ = windowObsGramian A H K := by
  rw [windowObsGramian_def, transpose_observabilityGramian]
/-- The window observability Gramian $G$ is symmetric. -/
theorem isSymm_windowObsGramian (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ) :
    (windowObsGramian A H K).IsSymm := transpose_windowObsGramian A H K
/-- The window observability Gramian $G$ is positive semidefinite. -/
theorem posSemidef_windowObsGramian (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ) :
    (windowObsGramian A H K).PosSemidef := posSemidef_observabilityGramian A H (K + 1)
/-- Quadratic form identity $\Delta u_0 \cdot (G \Delta u_0) = \sum_{k=0}^K \|H A^k \Delta
u_0\|_2^2$. -/
theorem dotProduct_windowObsGramian_mulVec (A : Matrix n n ℝ) (H : Matrix m n ℝ) (K : ℕ)
    (Δu₀ : n → ℝ) :
    Δu₀ ⬝ᵥ (windowObsGramian A H K *ᵥ Δu₀) =
      ∑ k ∈ Finset.range (K + 1), ‖toLp 2 (H *ᵥ ((A ^ k) *ᵥ Δu₀))‖ ^ 2 := by
  rw [windowObsGramian_def, dotProduct_observabilityGramian_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mulVec_mulVec, euclidean_norm_sq_eq_dotProduct]
/-- When $H \neq 0$, there exists an initial perturbation $v$ with $v \cdot (G v) > 0$. -/
theorem exists_dotProduct_windowObsGramian_pos {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    (hH : H ≠ 0) (K : ℕ) : ∃ v : n → ℝ, 0 < v ⬝ᵥ (windowObsGramian A H K *ᵥ v) := by
  by_contra! hle
  have hzero_vec : ∀ v : n → ℝ, (H * A ^ 0) *ᵥ v = 0 := fun v ↦ by
    have hnn : 0 ≤ v ⬝ᵥ (windowObsGramian A H K *ᵥ v) := by
      simpa using (posSemidef_windowObsGramian A H K).re_dotProduct_nonneg v
    have hsum0 : v ⬝ᵥ (windowObsGramian A H K *ᵥ v) = 0 := le_antisymm (hle v) hnn
    rw [windowObsGramian_def, dotProduct_observabilityGramian_mulVec] at hsum0
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dotProduct_self_nonneg _).mp hsum0
      0 (Finset.mem_range.mpr (Nat.zero_lt_succ K))
    exact dotProduct_self_eq_zero.mp h0
  apply hH; ext i j
  have hcol := congrFun (hzero_vec (Pi.single j 1)) i
  rwa [pow_zero, Matrix.mul_one, mulVec_single_one, col_apply] at hcol
/-- Whenever $H \neq 0$, `windowObsGramian A H K` is nonzero for every horizon $K$. -/
theorem windowObsGramian_ne_zero_of_ne_zero {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    (hH : H ≠ 0) (K : ℕ) : windowObsGramian A H K ≠ 0 := by
  intro hG; rcases exists_dotProduct_windowObsGramian_pos hH K with ⟨v, hv⟩
  rw [hG, zero_mulVec, dotProduct_zero] at hv; exact lt_irrefl 0 hv

end WindowGramian

section PosSemidefAndQCQP
variable {n : Type*} [Fintype n]
/-- A real PSD $n \times n$ matrix has full rank $|n|$ if and only if it is positive definite. -/
theorem posSemidef_rank_eq_card_iff_posDef {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    G.rank = Fintype.card n ↔ G.PosDef := by
  classical
  rw [hG.isHermitian.rank_eq_card_non_zero_eigs, hG.isHermitian.posDef_iff_eigenvalues_pos]
  refine ⟨fun hcard i ↦ ?_, fun hpos ↦ ?_⟩
  · have hne : hG.isHermitian.eigenvalues i ≠ 0 := fun h0 ↦ by
      have hlt : Fintype.card { j // hG.isHermitian.eigenvalues j ≠ 0 } < Fintype.card n := by
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          (Finset.mem_filter.mp (hsub (Finset.mem_univ i))).2 h0⟩
      omega
    exact lt_of_le_of_ne (hG.eigenvalues_nonneg i) hne.symm
  · rw [Fintype.card_subtype, show Finset.univ.filter (fun i ↦ hG.isHermitian.eigenvalues i ≠ 0) =
      Finset.univ by ext i; simp [(hpos i).ne'], Finset.card_univ]
/-- A real PSD $n \times n$ matrix is positive definite iff its determinant is a unit. -/
theorem posSemidef_posDef_iff_isUnit_det [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    G.PosDef ↔ IsUnit G.det := by
  rw [isUnit_iff_ne_zero, hG.isHermitian.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff,
    hG.isHermitian.posDef_iff_eigenvalues_pos]
  exact ⟨fun h i _ ↦ (h i).ne', fun h i ↦
    lt_of_le_of_ne (hG.eigenvalues_nonneg i) (h i (Finset.mem_univ i)).symm⟩
/-- Equality-constrained QCQP objective set $\{\Delta u_0 \cdot (M^\top M \Delta u_0) \mid \Delta
u_0 \cdot (G \Delta u_0) = \epsilon^2\}$. -/
def qcqpObjectiveSet (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ) (ε : ℝ) : Set ℝ :=
  { val | ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) = ε ^ 2 ∧ val = Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) }
theorem qcqpObjectiveSet_def (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ) (ε : ℝ) :
    qcqpObjectiveSet M G ε =
      { val | ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) = ε ^ 2 ∧ val = Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) } := rfl
@[simp, grind =]
lemma mem_qcqpObjectiveSet_iff {M : Matrix (Fin 1) n ℝ} {G : Matrix n n ℝ} {ε val : ℝ} :
    val ∈ qcqpObjectiveSet M G ε ↔
      ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) = ε ^ 2 ∧ val = Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) := Iff.rfl
/-- Inequality-constrained (sublevel) QCQP objective set $\{\Delta u_0 \cdot (M^\top M \Delta u_0)
\mid \Delta u_0 \cdot (G \Delta u_0) \le \epsilon^2\}$. -/
def qcqpSublevelObjectiveSet (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ) (ε : ℝ) : Set ℝ :=
  { val | ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) ≤ ε ^ 2 ∧ val = Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) }
theorem qcqpSublevelObjectiveSet_def (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ) (ε : ℝ) :
    qcqpSublevelObjectiveSet M G ε =
      { val | ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) ≤ ε ^ 2 ∧ val = Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) } := rfl
@[simp, grind =]
lemma mem_qcqpSublevelObjectiveSet_iff {M : Matrix (Fin 1) n ℝ} {G : Matrix n n ℝ} {ε val : ℝ} :
    val ∈ qcqpSublevelObjectiveSet M G ε ↔
      ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) ≤ ε ^ 2 ∧ val = Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) := Iff.rfl
/-- Every equality-constrained QCQP value lies in the corresponding sublevel QCQP set. -/
theorem qcqpObjectiveSet_subset_sublevel (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ) (ε : ℝ) :
    qcqpObjectiveSet M G ε ⊆ qcqpSublevelObjectiveSet M G ε := by
  rintro _ ⟨x, hEq, rfl⟩; exact ⟨x, hEq.le, rfl⟩
/-- Every element of `Matrix.qcqpSublevelObjectiveSet` is nonnegative. -/
theorem nonneg_of_mem_qcqpSublevelObjectiveSet {M : Matrix (Fin 1) n ℝ} {G : Matrix n n ℝ}
    {ε val : ℝ} (h : val ∈ qcqpSublevelObjectiveSet M G ε) : 0 ≤ val := by
  rcases h with ⟨Δu₀, -, rfl⟩; rw [← sq_mulVec_zero_eq_dotProduct]; exact sq_nonneg _
private lemma exists_dotProduct_eq_eps_sq_of_posSemidef {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (hne : G ≠ 0) (ε : ℝ) : ∃ v : n → ℝ, v ⬝ᵥ (G *ᵥ v) = ε ^ 2 := by
  obtain ⟨w, t, ht, hw, heig⟩ := hG.isHermitian.exists_eigenvector_of_ne_zero hne
  have hwnorm : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dotProduct_self_nonneg w)
    (fun h0 ↦ hw (dotProduct_self_eq_zero.mp h0.symm))
  have hquad : w ⬝ᵥ (G *ᵥ w) = t * (w ⬝ᵥ w) := by rw [heig, dotProduct_smul, smul_eq_mul]
  have hnonneg : 0 ≤ w ⬝ᵥ (G *ᵥ w) := by simpa using hG.re_dotProduct_nonneg w
  have htpos : 0 < t := (lt_or_gt_of_ne ht).resolve_left fun hlt ↦ by
    linarith [mul_neg_of_neg_of_pos hlt hwnorm]
  have hw_pos : 0 < w ⬝ᵥ (G *ᵥ w) := by linarith [mul_pos htpos hwnorm]
  let c : ℝ := ε / Real.sqrt (w ⬝ᵥ (G *ᵥ w))
  refine ⟨c • w, ?_⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show c * (c * (w ⬝ᵥ (G *ᵥ w))) = c ^ 2 * (w ⬝ᵥ (G *ᵥ w)) by ring]
  dsimp [c]; rw [div_pow, Real.sq_sqrt hw_pos.le, div_mul_cancel₀ _ hw_pos.ne']
private lemma comb_dotProduct_eq_of_ker {G : Matrix n n ℝ} (hG : G.PosSemidef)
    {v z : n → ℝ} {c : ℝ} (hv : v ⬝ᵥ (G *ᵥ v) = c) (hz : G *ᵥ z = 0) (s : ℝ) :
    (v + s • z) ⬝ᵥ (G *ᵥ (v + s • z)) = c := by
  have hsymm : Gᵀ = G := by simpa using hG.isHermitian.eq
  have hzG : z ⬝ᵥ (G *ᵥ v) = 0 := by rw [← dotProduct_transpose_mulVec, hsymm, hz, dotProduct_zero]
  rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hz, dotProduct_zero, smul_zero, hv, hzG,
    smul_zero]
  simp
private lemma exists_boundary_ge_of_sublevel (M : Matrix (Fin 1) n ℝ) {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (hne : G ≠ 0) {ε : ℝ} (hε : 0 < ε) {x : n → ℝ}
    (hx : x ⬝ᵥ (G *ᵥ x) ≤ ε ^ 2) :
    ∃ y : n → ℝ, y ⬝ᵥ (G *ᵥ y) = ε ^ 2 ∧ x ⬝ᵥ ((Mᵀ * M) *ᵥ x) ≤ y ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
  have hx_nonneg : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by simpa using hG.re_dotProduct_nonneg x
  rcases eq_or_lt_of_le hx_nonneg with hx0 | hxpos
  · obtain ⟨v, hv⟩ := exists_dotProduct_eq_eps_sq_of_posSemidef hG hne ε
    have hGx : G *ᵥ x = 0 := hG.dotProduct_mulVec_zero_iff.mp (by simpa using hx0.symm)
    let a : ℝ := (M *ᵥ v) 0; let b : ℝ := (M *ᵥ x) 0
    by_cases hab : 0 ≤ a * b
    · refine ⟨v + (1 : ℝ) • x, comb_dotProduct_eq_of_ker hG hv hGx 1, ?_⟩
      rw [← sq_mulVec_zero_eq_dotProduct, ← sq_mulVec_zero_eq_dotProduct, mulVec_add, one_smul,
        Pi.add_apply]
      change b ^ 2 ≤ (a + b) ^ 2; nlinarith [sq_nonneg a]
    · push Not at hab
      refine ⟨v + (-1 : ℝ) • x, comb_dotProduct_eq_of_ker hG hv hGx (-1), ?_⟩
      rw [← sq_mulVec_zero_eq_dotProduct, ← sq_mulVec_zero_eq_dotProduct, mulVec_add,
        mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change b ^ 2 ≤ (a + -1 * b) ^ 2; nlinarith [sq_nonneg a]
  · let t : ℝ := ε / Real.sqrt (x ⬝ᵥ (G *ᵥ x))
    have ht_ge : 1 ≤ t := (one_le_div (Real.sqrt_pos.mpr hxpos)).mpr
      (by simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hx)
    refine ⟨t • x, ?_, ?_⟩
    · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show t * (t * (x ⬝ᵥ (G *ᵥ x))) = t ^ 2 * (x ⬝ᵥ (G *ᵥ x)) by ring]
      dsimp [t]; rw [div_pow, Real.sq_sqrt hxpos.le, div_mul_cancel₀ _ hxpos.ne']
    · rw [← sq_mulVec_zero_eq_dotProduct, ← sq_mulVec_zero_eq_dotProduct, mulVec_smul,
        Pi.smul_apply, smul_eq_mul, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
/-- For any nonzero PSD matrix $G$ and $\epsilon > 0$, the sublevel QCQP and equality-constrained
boundary QCQP share the exact same greatest elements. -/
theorem isGreatest_qcqpSublevelObjectiveSet_iff (M : Matrix (Fin 1) n ℝ) {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (hne : G ≠ 0) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    IsGreatest (qcqpSublevelObjectiveSet M G ε) r ↔ IsGreatest (qcqpObjectiveSet M G ε) r := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    obtain ⟨y, hy, hxy⟩ := exists_boundary_ge_of_sublevel M hG hne hε hx
    exact ⟨⟨y, hy, le_antisymm hxy (hmax ⟨y, hy.le, rfl⟩)⟩,
      fun z hz ↦ hmax (qcqpObjectiveSet_subset_sublevel M G ε hz)⟩
  · rintro ⟨hr_mem, hmax⟩
    refine ⟨qcqpObjectiveSet_subset_sublevel M G ε hr_mem, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := exists_boundary_ge_of_sublevel M hG hne hε hx
    exact le_trans hxy (hmax ⟨y, hy, rfl⟩)

end PosSemidefAndQCQP

/-! ### Reduction of trajectory indistinguishability to boundary QCQP -/

section TrajectoryToQCQP
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
/-- Exact reformulation of `indistinguishableErrorSqSet` as `qcqpSublevelObjectiveSet` for $W(K) =
W A^K$ and $G = \mathrm{windowObsGramian}(A, H, K)$. -/
theorem indistinguishableErrorSqSet_eq_qcqpSublevelObjectiveSet {A : Matrix n n ℝ}
    {H : Matrix m n ℝ} {W : Matrix (Fin 1) n ℝ} {K : ℕ} {ε : ℝ} {u : ℕ → n → ℝ}
    (hu : IsLinearOrbitUpTo A K u) :
    indistinguishableErrorSqSet A H W K ε u =
      qcqpSublevelObjectiveSet (W * A ^ K) (windowObsGramian A H K) ε := by
  ext val; simp only [mem_indistinguishableErrorSqSet_iff, mem_qcqpSublevelObjectiveSet_iff]
  constructor
  · rintro ⟨uHat, huHat, hind, rfl⟩
    refine ⟨uHat 0 - u 0, ?_, ?_⟩
    · rw [dotProduct_windowObsGramian_mulVec]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_))
        (areEpsIndistinguishable_iff.mp hind)
      have hkK : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mulVec_sub, huHat.eq_pow_mulVec hkK, hu.eq_pow_mulVec hkK, mulVec_sub]
    · rw [← sq_mulVec_zero_eq_dotProduct, ← mulVec_mulVec, mulVec_sub,
        huHat.eq_pow_mulVec le_rfl, hu.eq_pow_mulVec le_rfl, mulVec_sub, Pi.sub_apply]
  · rintro ⟨Δu₀, hle, rfl⟩
    let uHat : ℕ → n → ℝ := fun k ↦ (A ^ k) *ᵥ (u 0 + Δu₀)
    refine ⟨uHat, (isLinearOrbit_pow_mulVec A (u 0 + Δu₀)).isLinearOrbitUpTo K, ?_, ?_⟩
    · rw [areEpsIndistinguishable_iff]; rw [dotProduct_windowObsGramian_mulVec] at hle
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)) hle
      have hkK : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simp only [uHat, hu.eq_pow_mulVec hkK, mulVec_add, add_sub_cancel_left]
    · rw [← sq_mulVec_zero_eq_dotProduct, ← mulVec_mulVec]
      simp only [uHat, hu.eq_pow_mulVec le_rfl, mulVec_add, Pi.add_apply, add_sub_cancel_left]
/-- Equivalence between maximizing squared estimation error over $\epsilon$-indistinguishable
linear orbits and solving the boundary-constrained QCQP under $H \neq 0$ and $\epsilon > 0$. -/
theorem isGreatest_indistinguishableErrorSqSet_iff_qcqp {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    (W : Matrix (Fin 1) n ℝ) {K : ℕ} {ε : ℝ} {u : ℕ → n → ℝ}
    (hH : H ≠ 0) (hε : 0 < ε) (hu : IsLinearOrbitUpTo A K u) (r : ℝ) :
    IsGreatest (indistinguishableErrorSqSet A H W K ε u) r ↔
      IsGreatest (qcqpObjectiveSet (W * A ^ K) (windowObsGramian A H K) ε) r := by
  rw [indistinguishableErrorSqSet_eq_qcqpSublevelObjectiveSet hu]
  exact isGreatest_qcqpSublevelObjectiveSet_iff (W * A ^ K)
    (posSemidef_windowObsGramian A H K) (windowObsGramian_ne_zero_of_ne_zero hH K) hε r
/-- Unconditional extended-nonnegative-real supremum identity between `indistinguishableErrorSqSet`
and `qcqpObjectiveSet` when $H \neq 0$ and $\epsilon > 0$. -/
theorem iSup_indistinguishableErrorSqSet_eq_qcqp {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    (W : Matrix (Fin 1) n ℝ) {K : ℕ} {ε : ℝ} {u : ℕ → n → ℝ}
    (hH : H ≠ 0) (hε : 0 < ε) (hu : IsLinearOrbitUpTo A K u) :
    (⨆ x ∈ indistinguishableErrorSqSet A H W K ε u, ENNReal.ofReal x) =
      (⨆ x ∈ qcqpObjectiveSet (W * A ^ K) (windowObsGramian A H K) ε, ENNReal.ofReal x) := by
  rw [indistinguishableErrorSqSet_eq_qcqpSublevelObjectiveSet hu]
  refine le_antisymm (iSup₂_le fun val ⟨x, hx, hval⟩ ↦ ?_)
    (biSup_mono (qcqpObjectiveSet_subset_sublevel (W * A ^ K) (windowObsGramian A H K) ε))
  subst hval
  obtain ⟨y, hy, hxy⟩ := exists_boundary_ge_of_sublevel (W * A ^ K)
    (posSemidef_windowObsGramian A H K) (windowObsGramian_ne_zero_of_ne_zero hH K) hε hx
  exact le_trans (ENNReal.ofReal_le_ofReal hxy) (le_biSup (fun z ↦ ENNReal.ofReal z) ⟨y, hy, rfl⟩)

end TrajectoryToQCQP

/-! ### Unit eigenvector matrices, orthonormal eigenbases, and spectral QCQP closed form -/

section SpectralEigenbasis
variable {n : Type*} [Fintype n]
/-- $T \in M_n(\mathbb{R})$ has unit eigenvectors of $G$ with eigenvalues $\sigma$ as columns. -/
def IsUnitEigenvectorMatrix (G : Matrix n n ℝ) (σ : n → ℝ) (T : Matrix n n ℝ) : Prop :=
  (∀ i : n, ‖toLp 2 (T.col i)‖ = 1) ∧ ∀ i : n, G *ᵥ T.col i = σ i • T.col i
theorem isUnitEigenvectorMatrix_def (G : Matrix n n ℝ) (σ : n → ℝ) (T : Matrix n n ℝ) :
    IsUnitEigenvectorMatrix G σ T =
      ((∀ i : n, ‖toLp 2 (T.col i)‖ = 1) ∧ ∀ i : n, G *ᵥ T.col i = σ i • T.col i) := rfl
@[simp] lemma isUnitEigenvectorMatrix_iff {G : Matrix n n ℝ} {σ : n → ℝ} {T : Matrix n n ℝ} :
    IsUnitEigenvectorMatrix G σ T ↔
      (∀ i : n, ‖toLp 2 (T.col i)‖ = 1) ∧ ∀ i : n, G *ᵥ T.col i = σ i • T.col i := Iff.rfl
/-- Matrix-product form of the column eigenvector equation: $G T = T \mathrm{diag}(\sigma)$. -/
theorem IsUnitEigenvectorMatrix.mul_eq_mul_diagonal [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsUnitEigenvectorMatrix G σ T) :
    G * T = T * diagonal σ := by
  ext k i
  have heig := congrFun (hT.2 i) k
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, col_apply] at heig
  rw [Matrix.mul_apply, mul_diagonal, mul_comm]; exact heig
/-- An orthogonal matrix $T \in O(n)$ forms an orthonormal eigenbasis of $G$ with eigenvalues
$\sigma$ if $G T = T \mathrm{diag}(\sigma)$. -/
def IsOrthonormalEigenbasis [DecidableEq n] (G : Matrix n n ℝ) (σ : n → ℝ)
    (T : Matrix n n ℝ) : Prop := T ∈ Matrix.orthogonalGroup n ℝ ∧ G * T = T * diagonal σ
theorem isOrthonormalEigenbasis_def [DecidableEq n] (G : Matrix n n ℝ) (σ : n → ℝ)
    (T : Matrix n n ℝ) :
    IsOrthonormalEigenbasis G σ T =
      (T ∈ Matrix.orthogonalGroup n ℝ ∧ G * T = T * diagonal σ) := rfl
@[simp, grind =] lemma isOrthonormalEigenbasis_iff [DecidableEq n] {G : Matrix n n ℝ} {σ : n → ℝ}
    {T : Matrix n n ℝ} :
    IsOrthonormalEigenbasis G σ T ↔
      T ∈ Matrix.orthogonalGroup n ℝ ∧ G * T = T * diagonal σ := Iff.rfl
/-- Right-orthogonality $T T^\top = I$ for an orthonormal eigenbasis matrix. -/
theorem IsOrthonormalEigenbasis.mul_transpose_self [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) : T * Tᵀ = 1 :=
  (mem_orthogonalGroup_iff n ℝ).mp hT.1
/-- Left-orthogonality $T^\top T = I$ for an orthonormal eigenbasis matrix. -/
theorem IsOrthonormalEigenbasis.transpose_mul_self [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) : Tᵀ * T = 1 :=
  (mem_orthogonalGroup_iff' n ℝ).mp hT.1
/-- Orthogonal diagonalization identity $T^\top G T = \mathrm{diag}(\sigma)$. -/
theorem IsOrthonormalEigenbasis.transpose_mul_mul [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) :
    Tᵀ * G * T = diagonal σ := by
  rw [Matrix.mul_assoc, hT.2, ← Matrix.mul_assoc, hT.transpose_mul_self, Matrix.one_mul]
/-- Spectral reconstruction identity $G = T \mathrm{diag}(\sigma) T^\top$. -/
theorem IsOrthonormalEigenbasis.eq_mul_diagonal_mul_transpose [DecidableEq n]
    {G : Matrix n n ℝ} {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) :
    G = T * diagonal σ * Tᵀ := by
  rw [← hT.2, Matrix.mul_assoc, hT.mul_transpose_self, Matrix.mul_one]
/-- Any matrix admitting an orthonormal eigenbasis over $\mathbb{R}$ is symmetric. -/
theorem IsOrthonormalEigenbasis.isSymm [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) : G.IsSymm := by
  rw [IsSymm, hT.eq_mul_diagonal_mul_transpose, transpose_mul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
/-- Every orthonormal eigenbasis matrix is a matrix of unit eigenvectors. -/
theorem IsOrthonormalEigenbasis.isUnitEigenvectorMatrix [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) :
    IsUnitEigenvectorMatrix G σ T := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [norm_toLp_eq_one_iff]
    have h1 := congrFun (congrFun hT.transpose_mul_self i) i
    rw [Matrix.mul_apply, one_apply_eq] at h1; simpa [dotProduct, col_apply] using h1
  · ext k
    have h2 := congrFun (congrFun hT.2 k) i
    rw [Matrix.mul_apply, mul_diagonal, mul_comm] at h2
    simpa [mulVec, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul] using h2
/-- Canonical spectral theorem bridge: `hG.eigenvalues` and `hG.eigenvectorUnitary` form an
orthonormal eigenbasis for any real Hermitian matrix $G$. -/
theorem isOrthonormalEigenbasis_eigenvectorUnitary [DecidableEq n] {G : Matrix n n ℝ}
    (hG : G.IsHermitian) :
    IsOrthonormalEigenbasis G hG.eigenvalues (hG.eigenvectorUnitary : Matrix n n ℝ) := by
  refine ⟨(mem_orthogonalGroup_iff n ℝ).mpr ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · ext i j
    have heig := congrFun (hG.mulVec_eigenvectorBasis j) i
    simp only [← hG.eigenvectorUnitary_col_eq, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      col_apply] at heig
    rw [Matrix.mul_apply, mul_diagonal, mul_comm]; exact heig
/-- Automatic orthogonality for simple spectra: if $G$ is symmetric, $T$ has unit eigenvectors of
$G$ associated with $\sigma$, and $\sigma$ is injective, then $T$ is an orthonormal eigenbasis. -/
theorem isOrthonormalEigenbasis_of_injective [DecidableEq n] {G : Matrix n n ℝ} {σ : n → ℝ}
    {T : Matrix n n ℝ} (hG : G.IsSymm) (hU : IsUnitEigenvectorMatrix G σ T)
    (hinj : Function.Injective σ) : IsOrthonormalEigenbasis G σ T := by
  refine ⟨(mem_orthogonalGroup_iff' n ℝ).mpr ?_, hU.mul_eq_mul_diagonal⟩
  ext i j
  have hcol_dot : (Tᵀ * T) i j = T.col i ⬝ᵥ T.col j := by
    rw [Matrix.mul_apply]; simp [dotProduct, col_apply]
  rw [hcol_dot]
  by_cases hij : i = j
  · subst hij; rw [one_apply_eq]; exact norm_toLp_eq_one_iff.mp (hU.1 i)
  · rw [one_apply_ne hij]
    have hq : (G *ᵥ T.col i) ⬝ᵥ T.col j = T.col i ⬝ᵥ (G *ᵥ T.col j) := by
      rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hG.eq, dotProduct_comm]
    rw [hU.2 i, hU.2 j, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hq
    exact (mul_eq_zero.mp (show (σ i - σ j) * (T.col i ⬝ᵥ T.col j) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr (hinj.ne hij))
private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec (T : Matrix n n ℝ)
    (y z : n → ℝ) : (T *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Tᵀ *ᵥ z) := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm]
/-- Diagonal quadratic-form expansion $x \cdot (G x) = \sum_i \sigma_i ((T^\top x)_i)^2$. -/
theorem IsOrthonormalEigenbasis.dotProduct_mulVec_eq [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) (x : n → ℝ) :
    x ⬝ᵥ (G *ᵥ x) = ∑ i : n, σ i * ((Tᵀ *ᵥ x) i) ^ 2 := by
  let y : n → ℝ := Tᵀ *ᵥ x
  have hx : x = T *ᵥ y := by dsimp [y]; rw [mulVec_mulVec, hT.mul_transpose_self, one_mulVec]
  calc
    x ⬝ᵥ (G *ᵥ x) = (T *ᵥ y) ⬝ᵥ (G *ᵥ (T *ᵥ y)) := by conv_lhs => rw [hx]
    _ = y ⬝ᵥ (Tᵀ *ᵥ (G *ᵥ (T *ᵥ y))) := mulVec_dotProduct_eq_dotProduct_transpose_mulVec _ _ _
    _ = y ⬝ᵥ (diagonal σ *ᵥ y) := by rw [mulVec_mulVec, mulVec_mulVec, hT.transpose_mul_mul]
    _ = ∑ i : n, σ i * (y i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_diagonal]; ring
/-- Every eigenvalue in an orthonormal eigenbasis of a PSD matrix is nonnegative. -/
theorem IsOrthonormalEigenbasis.eigenvalue_nonneg [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hG : G.PosSemidef) (hT : IsOrthonormalEigenbasis G σ T)
    (i : n) : 0 ≤ σ i := by
  have hunit := norm_toLp_eq_one_iff.mp (hT.isUnitEigenvectorMatrix.1 i)
  have hnn : 0 ≤ T.col i ⬝ᵥ (G *ᵥ T.col i) := by simpa using hG.re_dotProduct_nonneg (T.col i)
  rwa [hT.isUnitEigenvectorMatrix.2 i, dotProduct_smul, smul_eq_mul, hunit, mul_one] at hnn
/-- Every eigenvalue in an orthonormal eigenbasis of a positive-definite matrix is positive. -/
theorem IsOrthonormalEigenbasis.eigenvalue_pos [DecidableEq n] {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hG : G.PosDef) (hT : IsOrthonormalEigenbasis G σ T)
    (i : n) : 0 < σ i := by
  have hunit := norm_toLp_eq_one_iff.mp (hT.isUnitEigenvectorMatrix.1 i)
  have hne : T.col i ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hunit; norm_num at hunit
  have hpos : 0 < T.col i ⬝ᵥ (G *ᵥ T.col i) := by simpa using hG.re_dotProduct_pos hne
  rwa [hT.isUnitEigenvectorMatrix.2 i, dotProduct_smul, smul_eq_mul, hunit, mul_one] at hpos
private lemma sq_sum_mul_le_sum_div_mul_sum {ι : Type*} (s : Finset ι) (w y σ : ι → ℝ)
    (hσ : ∀ i ∈ s, 0 < σ i) :
    (∑ i ∈ s, w i * y i) ^ 2 ≤
      (∑ i ∈ s, (w i) ^ 2 / σ i) * (∑ i ∈ s, σ i * (y i) ^ 2) := by
  have hrew : ∑ i ∈ s, w i * y i =
      ∑ i ∈ s, (w i / Real.sqrt (σ i)) * (Real.sqrt (σ i) * y i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hne : Real.sqrt (σ i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i hi)).ne'
      field_simp [hne]
  rw [hrew]
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq s _ _) (le_of_eq ?_)
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [div_pow, Real.sq_sqrt (hσ i hi).le]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hσ i hi).le]
/-- Necessary and sufficient kernel condition for boundedness above of `Matrix.qcqpObjectiveSet`:
for a nonzero PSD matrix $G$, `qcqpObjectiveSet M G ε` is bounded above iff $\ker G \le \ker M$. -/
theorem bddAbove_qcqpObjectiveSet_iff_ker_le {M : Matrix (Fin 1) n ℝ} {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (hne : G ≠ 0) (ε : ℝ) :
    BddAbove (qcqpObjectiveSet M G ε) ↔ LinearMap.ker G.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
  constructor
  · rintro ⟨B, hB⟩ z hz
    rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
    ext i; fin_cases i; simp only [Pi.zero_apply]
    by_contra hMz
    obtain ⟨v, hv⟩ := exists_dotProduct_eq_eps_sq_of_posSemidef hG hne ε
    let a : ℝ := (M *ᵥ v) 0; let b : ℝ := (M *ᵥ z) 0
    have hb : b ≠ 0 := hMz
    let s : ℝ := (max 0 B + 1 - a) / b
    have hle : ((M *ᵥ (v + s • z)) 0) ^ 2 ≤ B := by
      rw [sq_mulVec_zero_eq_dotProduct]
      exact hB ⟨v + s • z, comb_dotProduct_eq_of_ker hG hv hz s, rfl⟩
    have heval : (M *ᵥ (v + s • z)) 0 = max 0 B + 1 := by
      rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change a + s * b = max 0 B + 1; dsimp [s]; rw [div_mul_cancel₀ _ hb]; ring
    rw [heval] at hle
    nlinarith [le_max_left 0 B, le_max_right 0 B]
  · intro hker
    classical
    let U : Matrix n n ℝ := hG.isHermitian.eigenvectorUnitary
    let σ : n → ℝ := hG.isHermitian.eigenvalues
    have hU : IsOrthonormalEigenbasis G σ U :=
      isOrthonormalEigenbasis_eigenvectorUnitary hG.isHermitian
    let posSet : Finset n := Finset.univ.filter (fun i ↦ 0 < σ i)
    refine ⟨ε ^ 2 * ∑ i ∈ posSet, ((M * U) 0 i) ^ 2 / σ i, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    let y : n → ℝ := Uᵀ *ᵥ x
    have hxU : x = U *ᵥ y := by dsimp [y]; rw [mulVec_mulVec, hU.mul_transpose_self, one_mulVec]
    have hMx : (M *ᵥ x) 0 = ∑ i ∈ posSet, (M * U) 0 i * y i := by
      rw [hxU, mulVec_mulVec]
      change (∑ i : n, (M * U) 0 i * y i) = ∑ i ∈ posSet, (M * U) 0 i * y i
      rw [← Finset.sum_subset (Finset.subset_univ posSet)]
      intro i _ hi
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hσ0 : σ i = 0 := le_antisymm hi (hU.eigenvalue_nonneg hG i)
      have hGi : G *ᵥ U.col i = 0 := by rw [hU.isUnitEigenvectorMatrix.2 i, hσ0, zero_smul]
      have hMi : M *ᵥ U.col i = 0 := hker hGi
      change (M *ᵥ U.col i) 0 * y i = 0; rw [hMi, Pi.zero_apply, zero_mul]
    have hGx : ∑ i ∈ posSet, σ i * (y i) ^ 2 = ε ^ 2 := by
      rw [← hx, hU.dotProduct_mulVec_eq x]
      change (∑ i ∈ posSet, σ i * (y i) ^ 2) = ∑ i : n, σ i * (y i) ^ 2
      refine Finset.sum_subset (Finset.subset_univ posSet) fun i _ hi ↦ ?_
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [le_antisymm hi (hU.eigenvalue_nonneg hG i), zero_mul]
    rw [← sq_mulVec_zero_eq_dotProduct, hMx]
    have hcs := sq_sum_mul_le_sum_div_mul_sum posSet (fun i ↦ (M * U) 0 i) y σ
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    rwa [hGx, mul_comm _ (ε ^ 2)] at hcs

end SpectralEigenbasis

section PositiveDefiniteQCQP
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
/-- Inverse spectral decomposition $G^{-1} = T \mathrm{diag}(\sigma_i^{-1}) T^\top$. -/
theorem IsOrthonormalEigenbasis.inv_eq_mul_diagonal_inv_mul_transpose {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hG : G.PosDef) (hT : IsOrthonormalEigenbasis G σ T) :
    G⁻¹ = T * diagonal (fun i ↦ (σ i)⁻¹) * Tᵀ := by
  refine inv_eq_right_inv ?_
  have hdiag_inv : diagonal σ * diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [(hT.eigenvalue_pos hG i).ne']
    · rw [diagonal_apply_ne _ hij, one_apply_ne hij]
  calc
    G * (T * diagonal (fun i ↦ (σ i)⁻¹) * Tᵀ)
        = T * (diagonal σ * ((Tᵀ * T) * diagonal (fun i ↦ (σ i)⁻¹))) * Tᵀ := by
          nth_rw 1 [hT.eq_mul_diagonal_mul_transpose]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hT.transpose_mul_self, Matrix.one_mul, hdiag_inv, Matrix.mul_one,
      hT.mul_transpose_self]
/-- Basis-independence identity: $\epsilon^2 \sum_i ((M T)_{0, i})^2 / \sigma_i = \epsilon^2 (M
G^{-1} M^\top)_{0, 0}$. -/
theorem sum_sq_div_eq_quad_inv (M : Matrix (Fin 1) n ℝ) {G : Matrix n n ℝ} {σ : n → ℝ}
    {T : Matrix n n ℝ} (hG : G.PosDef) (hT : IsOrthonormalEigenbasis G σ T) (ε : ℝ) :
    ε ^ 2 * ∑ i : n, ((M * T) 0 i) ^ 2 / σ i = ε ^ 2 * ((M * G⁻¹ * Mᵀ) 0 0) := by
  congr 1
  rw [hT.inv_eq_mul_diagonal_inv_mul_transpose hG,
    show M * (T * diagonal (fun i ↦ (σ i)⁻¹) * Tᵀ) * Mᵀ =
      ((M * T) * diagonal (fun i ↦ (σ i)⁻¹)) * (M * T)ᵀ by
      rw [transpose_mul]; simp only [Matrix.mul_assoc], Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_diagonal, transpose_apply]; ring
/-- Explicit Lagrange-multiplier optimizer for the positive-definite QCQP satisfying both $\Delta
u_0^\ast \cdot (G \Delta u_0^\ast) = \epsilon^2$ and the KKT equation $(M^\top M) \Delta u_0^\ast =
(\rho^2 / \epsilon^2) G \Delta u_0^\ast$. -/
theorem exists_kkt_optimizer_qcqpObjectiveSet [Nonempty n] (M : Matrix (Fin 1) n ℝ)
    {G : Matrix n n ℝ} {σ : n → ℝ} {T : Matrix n n ℝ} (hG : G.PosDef)
    (hT : IsOrthonormalEigenbasis G σ T) {ε : ℝ} (hε : 0 < ε) :
    let ρSq := ε ^ 2 * ∑ i : n, ((M * T) 0 i) ^ 2 / σ i
    ∃ Δu₀ : n → ℝ, Δu₀ ⬝ᵥ (G *ᵥ Δu₀) = ε ^ 2 ∧
      Δu₀ ⬝ᵥ ((Mᵀ * M) *ᵥ Δu₀) = ρSq ∧ (Mᵀ * M) *ᵥ Δu₀ = (ρSq / ε ^ 2) • (G *ᵥ Δu₀) := by
  dsimp only
  let w : n → ℝ := fun i ↦ (M * T) 0 i
  let S : ℝ := ∑ i : n, (w i) ^ 2 / σ i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (hT.eigenvalue_pos hG i).le
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hw0 : ∀ i : n, w i = 0 := fun i ↦ by
      have hle := Finset.single_le_sum
        (fun j _ ↦ div_nonneg (sq_nonneg (w j)) (hT.eigenvalue_pos hG j).le) (Finset.mem_univ i)
      have ht0 : (w i) ^ 2 / σ i = 0 := by
        linarith [div_nonneg (sq_nonneg (w i)) (hT.eigenvalue_pos hG i).le]
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ht0).resolve_right (hT.eigenvalue_pos hG i).ne')
    have hMT : M * T = 0 := by ext r i; fin_cases r; exact hw0 i
    have hM0 : M = 0 := by
      rw [← Matrix.mul_one M, ← hT.mul_transpose_self, ← Matrix.mul_assoc, hMT, Matrix.zero_mul]
    let i₀ : n := Classical.arbitrary n
    let y : n → ℝ := fun i ↦ if i = i₀ then ε / Real.sqrt (σ i₀) else 0
    refine ⟨T *ᵥ y, ?_, ?_, ?_⟩
    · rw [hT.dotProduct_mulVec_eq (T *ᵥ y), mulVec_mulVec, hT.transpose_mul_self, one_mulVec]
      simp only [y, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hp := hT.eigenvalue_pos hG i₀
      rw [div_pow, Real.sq_sqrt hp.le, mul_div_cancel₀ _ hp.ne']
    · change (T *ᵥ y) ⬝ᵥ ((Mᵀ * M) *ᵥ (T *ᵥ y)) = ε ^ 2 * S; rw [hM0, ← hS0]; simp
    · change (Mᵀ * M) *ᵥ (T *ᵥ y) = ((ε ^ 2 * S) / ε ^ 2) • (G *ᵥ (T *ᵥ y))
      rw [hM0, ← hS0]; simp
  · let y : n → ℝ := fun i ↦ (ε / Real.sqrt S) * (w i / σ i)
    have hSs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have hS_eq : S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hSpos.le).symm
    have hMy : (M *ᵥ (T *ᵥ y)) 0 = ε * Real.sqrt S := by
      rw [mulVec_mulVec]
      have hsum : (∑ i : n, w i * y i) = (ε / Real.sqrt S) * S := by
        dsimp [y, S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change (∑ i : n, w i * y i) = ε * Real.sqrt S; rw [hsum]
      calc (ε / Real.sqrt S) * S = ((ε / Real.sqrt S) * Real.sqrt S) * Real.sqrt S := by
            nth_rw 2 [hS_eq]; ring
        _ = ε * Real.sqrt S := by rw [div_mul_cancel₀ _ hSs.ne']
    refine ⟨T *ᵥ y, ?_, ?_, ?_⟩
    · rw [hT.dotProduct_mulVec_eq (T *ᵥ y), mulVec_mulVec, hT.transpose_mul_self, one_mulVec]
      have hsum : (∑ i : n, σ i * (y i) ^ 2) = (ε / Real.sqrt S) ^ 2 * S := by
        dsimp [y, S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hp := (hT.eigenvalue_pos hG i).ne'; field_simp [hp]
      rw [hsum, div_pow, Real.sq_sqrt hSpos.le, div_mul_cancel₀ _ hSpos.ne']
    · rw [← sq_mulVec_zero_eq_dotProduct, hMy, mul_pow, Real.sq_sqrt hSpos.le]
    · change (Mᵀ * M) *ᵥ (T *ᵥ y) = ((ε ^ 2 * S) / ε ^ 2) • (G *ᵥ (T *ᵥ y))
      rw [mul_div_cancel_left₀ S (pow_ne_zero 2 hε.ne')]
      have hGTy : G *ᵥ (T *ᵥ y) = T *ᵥ (fun i ↦ (ε / Real.sqrt S) * w i) := by
        rw [mulVec_mulVec, hT.2, ← mulVec_mulVec]; congr 1; ext i; rw [mulVec_diagonal]
        dsimp [y]; have hp := (hT.eigenvalue_pos hG i).ne'; field_simp [hp]
      have hMTM : (Mᵀ * M) *ᵥ (T *ᵥ y) = T *ᵥ (fun i ↦ (ε * Real.sqrt S) * w i) := by
        have hTMT : Mᵀ = T * (M * T)ᵀ := by
          rw [transpose_mul, ← Matrix.mul_assoc, hT.mul_transpose_self, Matrix.one_mul]
        rw [← mulVec_mulVec, hTMT, ← mulVec_mulVec]; congr 1; ext i
        change (∑ r : Fin 1, (M * T)ᵀ i r * (M *ᵥ (T *ᵥ y)) r) = (ε * Real.sqrt S) * w i
        rw [Fin.sum_univ_one, transpose_apply, hMy]; dsimp [w]; ring
      rw [hGTy, hMTM, ← mulVec_smul]; congr 1; ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      calc (ε * Real.sqrt S) * w i
          = (Real.sqrt S * ((ε / Real.sqrt S) * Real.sqrt S)) * w i := by
            rw [div_mul_cancel₀ _ hSs.ne']; ring
        _ = ((Real.sqrt S * Real.sqrt S) * (ε / Real.sqrt S)) * w i := by ring
        _ = S * (ε / Real.sqrt S * w i) := by rw [← hS_eq]; ring
/-- Closed-form maximum of the equality-constrained QCQP for any positive-definite matrix $G$ and
orthonormal eigenbasis $(T, \sigma)$ when $n$ is nonempty and $\epsilon > 0$. -/
theorem isGreatest_qcqpObjectiveSet_of_posDef [Nonempty n] (M : Matrix (Fin 1) n ℝ)
    {G : Matrix n n ℝ} {σ : n → ℝ} {T : Matrix n n ℝ} (hG : G.PosDef)
    (hT : IsOrthonormalEigenbasis G σ T) {ε : ℝ} (hε : 0 < ε) :
    IsGreatest (qcqpObjectiveSet M G ε) (ε ^ 2 * ∑ i : n, ((M * T) 0 i) ^ 2 / σ i) := by
  refine ⟨?_, fun _ ⟨x, hx, hval⟩ ↦ ?_⟩
  · obtain ⟨Δu₀, hEq, hval, -⟩ := exists_kkt_optimizer_qcqpObjectiveSet M hG hT hε
    exact ⟨Δu₀, hEq, hval.symm⟩
  · subst hval
    let y : n → ℝ := Tᵀ *ᵥ x
    have hxT : x = T *ᵥ y := by dsimp [y]; rw [mulVec_mulVec, hT.mul_transpose_self, one_mulVec]
    have hMx : (M *ᵥ x) 0 = ∑ i : n, (M * T) 0 i * y i := by rw [hxT, mulVec_mulVec]; rfl
    have hGx : ∑ i : n, σ i * (y i) ^ 2 = ε ^ 2 := by rw [← hT.dotProduct_mulVec_eq x, hx]
    rw [← sq_mulVec_zero_eq_dotProduct, hMx]
    have hcs := sq_sum_mul_le_sum_div_mul_sum Finset.univ (fun i ↦ (M * T) 0 i) y σ
      (fun i _ ↦ hT.eigenvalue_pos hG i)
    rwa [hGx, mul_comm _ (ε ^ 2)] at hcs
/-- Closed-form spectral solution of the linear observability QCQP when `windowObsGramian A H K`
has full rank $|n|$ and $(T, \sigma)$ is an orthonormal eigenbasis. -/
theorem isGreatest_qcqp_windowObsGramian [Nonempty n] {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    (W : Matrix (Fin 1) n ℝ) {K : ℕ} {σ : n → ℝ} {T : Matrix n n ℝ} {ε : ℝ}
    (hRank : (windowObsGramian A H K).rank = Fintype.card n)
    (hT : IsOrthonormalEigenbasis (windowObsGramian A H K) σ T) (hε : 0 < ε) :
    IsGreatest (qcqpObjectiveSet (W * A ^ K) (windowObsGramian A H K) ε)
      (ε ^ 2 * ∑ i : n, (((W * A ^ K) * T) 0 i) ^ 2 / σ i) :=
  isGreatest_qcqpObjectiveSet_of_posDef (W * A ^ K)
    ((posSemidef_rank_eq_card_iff_posDef (posSemidef_windowObsGramian A H K)).mp hRank) hT hε
/-- End-to-end closed-form worst-case squared estimation error over all
$\epsilon$-indistinguishable linear trajectories when `windowObsGramian A H K` has full rank $|n|$.
-/
theorem isGreatest_indistinguishableErrorSqSet_thm1 [Nonempty n] {A : Matrix n n ℝ}
    {H : Matrix m n ℝ} (W : Matrix (Fin 1) n ℝ) {K : ℕ} {σ : n → ℝ} {T : Matrix n n ℝ}
    {ε : ℝ} {u : ℕ → n → ℝ} (hH : H ≠ 0)
    (hRank : (windowObsGramian A H K).rank = Fintype.card n)
    (hT : IsOrthonormalEigenbasis (windowObsGramian A H K) σ T) (hε : 0 < ε)
    (hu : IsLinearOrbitUpTo A K u) :
    IsGreatest (indistinguishableErrorSqSet A H W K ε u)
      (ε ^ 2 * ∑ i : n, (((W * A ^ K) * T) 0 i) ^ 2 / σ i) :=
  (isGreatest_indistinguishableErrorSqSet_iff_qcqp W hH hε hu _).mpr
    (isGreatest_qcqp_windowObsGramian W hRank hT hε)
/-- Full-rank linear observability QCQP formula under unit-eigenvector columns and distinct
eigenvalues ($\sigma$ injective). -/
theorem isGreatest_qcqp_windowObsGramian_of_injective [Nonempty n] {A : Matrix n n ℝ}
    {H : Matrix m n ℝ} (W : Matrix (Fin 1) n ℝ) {K : ℕ} {σ : n → ℝ} {T : Matrix n n ℝ}
    {ε : ℝ} (hRank : (windowObsGramian A H K).rank = Fintype.card n)
    (hU : IsUnitEigenvectorMatrix (windowObsGramian A H K) σ T) (hinj : Function.Injective σ)
    (hε : 0 < ε) :
    IsGreatest (qcqpObjectiveSet (W * A ^ K) (windowObsGramian A H K) ε)
      (ε ^ 2 * ∑ i : n, (((W * A ^ K) * T) 0 i) ^ 2 / σ i) :=
  isGreatest_qcqp_windowObsGramian W hRank
    (isOrthonormalEigenbasis_of_injective (isSymm_windowObsGramian A H K) hU hinj) hε
/-- Parameter-free spectral closed form for the full-rank linear observability QCQP. -/
theorem isGreatest_qcqp_windowObsGramian_spectral [Nonempty n] {A : Matrix n n ℝ}
    {H : Matrix m n ℝ} (W : Matrix (Fin 1) n ℝ) {K : ℕ} {ε : ℝ}
    (hRank : (windowObsGramian A H K).rank = Fintype.card n) (hε : 0 < ε) :
    let hHerm := (posSemidef_windowObsGramian A H K).isHermitian
    IsGreatest (qcqpObjectiveSet (W * A ^ K) (windowObsGramian A H K) ε)
      (ε ^ 2 * ∑ i : n,
        (((W * A ^ K) * (hHerm.eigenvectorUnitary : Matrix n n ℝ)) 0 i) ^ 2 /
          hHerm.eigenvalues i) := by
  intro hHerm
  exact isGreatest_qcqp_windowObsGramian W hRank
    (isOrthonormalEigenbasis_eigenvectorUnitary hHerm) hε
/-- Explicit `Fin 2` witness with repeated eigenvalues ($\sigma_1 = \sigma_2 = 2$) showing that
non-orthogonal unit eigenvectors give $17 / 25 \neq 1 / 2$ vs. the true QCQP maximum $1 / 2$. -/
theorem thm1_nonorthogonal_unit_eigenvectors_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := windowObsGramian A H 1
    let σ : Fin 2 → ℝ := fun _ ↦ 2
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 3 / 5 else 4 / 5)
    H ≠ 0 ∧ G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    G.rank = Fintype.card (Fin 2) ∧ G.charpoly = (Polynomial.X - 2) ^ 2 ∧
    IsUnit T.det ∧ IsUnitEigenvectorMatrix G σ T ∧
    IsGreatest (qcqpObjectiveSet (W * A ^ 1) G 1) (1 / 2) ∧
    (1 : ℝ) ^ 2 *
      ∑ i : Fin 2, (((W * A ^ 1) * T : Matrix (Fin 1) (Fin 2) ℝ) 0 i) ^ 2 / σ i = 17 / 25 ∧
    (17 / 25 : ℝ) ≠ 1 / 2 := by
  intro A H W G σ T
  have hH : H ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; norm_num [H] at h00
  have hG_eq : G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [G, A, H]; rw [windowObsGramian_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hG_diag : G = diagonal σ := by
    rw [hG_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [σ]
  have hT_orth_id : IsOrthonormalEigenbasis G σ 1 :=
    ⟨(mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by simp),
      by rw [hG_diag, Matrix.mul_one, Matrix.one_mul]⟩
  have hG_pd : G.PosDef := by rw [hG_diag, posDef_diagonal_iff]; intro; norm_num [σ]
  have hRank : G.rank = Fintype.card (Fin 2) :=
    (posSemidef_rank_eq_card_iff_posDef (posSemidef_windowObsGramian A H 1)).mpr hG_pd
  have hChar : G.charpoly = (Polynomial.X - 2) ^ 2 := by
    rw [hG_diag, charpoly_diagonal, Fin.prod_univ_two, sq]
    simp [σ, (Polynomial.C_ofNat 2 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) = 2)]
  have hTdet : IsUnit T.det := by rw [isUnit_iff_ne_zero, det_fin_two]; norm_num [T]
  have hUnitEig : IsUnitEigenvectorMatrix G σ T := by
    refine ⟨fun j ↦ ?_, fun _ ↦ by rw [hG_eq, smul_mulVec, one_mulVec]⟩
    rw [norm_toLp_eq_one_iff]
    fin_cases j <;> simp only [T, dotProduct, Fin.sum_univ_two, col_apply, of_apply] <;> norm_num
  have hWA : W * A ^ 1 = W := by simp [A]
  have hTrueMax : IsGreatest (qcqpObjectiveSet (W * A ^ 1) G 1) (1 / 2) := by
    have hmax := isGreatest_qcqpObjectiveSet_of_posDef (W * A ^ 1) hG_pd hT_orth_id zero_lt_one
    rw [hWA] at hmax ⊢; rw [Matrix.mul_one, Fin.sum_univ_two] at hmax
    rwa [show (1 : ℝ) ^ 2 * (W 0 0 ^ 2 / σ 0 + W 0 1 ^ 2 / σ 1) = 1 / 2 by simp [W, σ]] at hmax
  have hBadSum : (1 : ℝ) ^ 2 *
      ∑ i : Fin 2, (((W * A ^ 1) * T : Matrix (Fin 1) (Fin 2) ℝ) 0 i) ^ 2 / σ i = 17 / 25 := by
    rw [hWA, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [W, T, σ, of_apply]; norm_num
  exact ⟨hH, hG_eq, hRank, hChar, hTdet, hUnitEig, hTrueMax, hBadSum, by norm_num⟩

end PositiveDefiniteQCQP

/-! ### Singular Gramians, modified Gramian $G_\delta$, primary QCQP, and predictability -/

section SingularAndModifiedGramian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
/-- Zero-eigenvalue unbounded indistinguishability: if $(T, \sigma)$ is an orthonormal eigenbasis
of `windowObsGramian A H K` with $\sigma_i = 0$ and $\epsilon > 0$, then for every $c \in
\mathbb{R}$, $\Delta u_0 = c T_{\cdot, i}$ has norm $|c|$, satisfies $\Delta u_0 \cdot (G \Delta
u_0) = 0 < \epsilon^2$, and yields an $\epsilon$-indistinguishable perturbed orbit. -/
theorem zero_eigenvalue_indistinguishable_unbounded {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    {K : ℕ} {σ : n → ℝ} {T : Matrix n n ℝ} {i : n} {ε : ℝ} {u : ℕ → n → ℝ}
    (hT : IsOrthonormalEigenbasis (windowObsGramian A H K) σ T) (hσi : σ i = 0)
    (hε : 0 < ε) (hu : IsLinearOrbitUpTo A K u) (c : ℝ) :
    let Δu₀ : n → ℝ := c • T.col i
    let uHat : ℕ → n → ℝ := fun k ↦ (A ^ k) *ᵥ (u 0 + Δu₀)
    Δu₀ ⬝ᵥ (windowObsGramian A H K *ᵥ Δu₀) = 0 ∧
    Δu₀ ⬝ᵥ (windowObsGramian A H K *ᵥ Δu₀) < ε ^ 2 ∧ ‖toLp 2 Δu₀‖ = |c| ∧
    IsLinearOrbitUpTo A K uHat ∧ AreEpsIndistinguishable H K ε u uHat := by
  dsimp only
  have hunit := hT.isUnitEigenvectorMatrix
  have hq0 : (c • T.col i) ⬝ᵥ (windowObsGramian A H K *ᵥ (c • T.col i)) = 0 := by
    rw [mulVec_smul, hunit.2 i, hσi, zero_smul, smul_zero, dotProduct_zero]
  have hlt : (c • T.col i) ⬝ᵥ (windowObsGramian A H K *ᵥ (c • T.col i)) < ε ^ 2 :=
    hq0 ▸ sq_pos_of_pos hε
  refine ⟨hq0, hlt, by rw [toLp_smul, norm_smul, Real.norm_eq_abs, hunit.1 i, mul_one],
    (isLinearOrbit_pow_mulVec A (u 0 + c • T.col i)).isLinearOrbitUpTo K, ?_⟩
  rw [areEpsIndistinguishable_iff]
  have hsum_eq : (∑ k ∈ Finset.range (K + 1),
      ‖toLp 2 (H *ᵥ ((A ^ k) *ᵥ (u 0 + c • T.col i)) - H *ᵥ u k)‖ ^ 2) =
      (c • T.col i) ⬝ᵥ (windowObsGramian A H K *ᵥ (c • T.col i)) := by
    rw [dotProduct_windowObsGramian_mulVec]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hu.eq_pow_mulVec (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
      mulVec_add, mulVec_add, add_sub_cancel_left]
  rw [hsum_eq]; exact hlt.le

end SingularAndModifiedGramian

section ModifiedEigenvalueAndWeight

/-- Prior-regularized eigenvalue $\tilde\sigma = \max\{s, \epsilon^2 / \delta^2\}$. -/
noncomputable def modifiedEigenvalue (ε δ s : ℝ) : ℝ := max s (ε ^ 2 / δ ^ 2)
theorem modifiedEigenvalue_def (ε δ s : ℝ) :
    modifiedEigenvalue ε δ s = max s (ε ^ 2 / δ ^ 2) := rfl
@[simp, grind =] lemma modifiedEigenvalue_apply (ε δ s : ℝ) :
    modifiedEigenvalue ε δ s = max s (ε ^ 2 / δ ^ 2) := rfl
/-- Uniform lower bound $\epsilon^2 / \delta^2 \le \tilde\sigma$ for every modified eigenvalue. -/
theorem div_sq_le_modifiedEigenvalue (ε δ s : ℝ) :
    ε ^ 2 / δ ^ 2 ≤ modifiedEigenvalue ε δ s := le_max_right _ _
/-- Strict positivity of `modifiedEigenvalue ε δ s` whenever $\epsilon > 0$ and $\delta > 0$. -/
theorem modifiedEigenvalue_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (s : ℝ) :
    0 < modifiedEigenvalue ε δ s :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos hε) (sq_pos_of_pos hδ)) (le_max_right _ _)
/-- Extended-nonnegative-real clamped inverse weight guarding $\min\{\epsilon^2 / \sigma_i,
\delta^2\}$ against division by zero at $\sigma_i = 0$. -/
noncomputable def clampedInvWeight (ε δ s : ℝ) : ℝ :=
  (min (ENNReal.ofReal (ε ^ 2) / ENNReal.ofReal s) (ENNReal.ofReal (δ ^ 2))).toReal
theorem clampedInvWeight_def (ε δ s : ℝ) :
    clampedInvWeight ε δ s =
      (min (ENNReal.ofReal (ε ^ 2) / ENNReal.ofReal s) (ENNReal.ofReal (δ ^ 2))).toReal := rfl
/-- Nonnegativity of `Matrix.clampedInvWeight`. -/
theorem clampedInvWeight_nonneg (ε δ s : ℝ) : 0 ≤ clampedInvWeight ε δ s := ENNReal.toReal_nonneg
/-- At $s = 0$ with $\epsilon > 0$, `clampedInvWeight ε δ 0` evaluates to $\delta^2$. -/
theorem clampedInvWeight_zero {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    clampedInvWeight ε δ 0 = δ ^ 2 := by
  rw [clampedInvWeight_def, ENNReal.ofReal_zero,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne', min_top_left,
    ENNReal.toReal_ofReal (sq_nonneg δ)]
/-- For $s > 0$, `clampedInvWeight ε δ s` equals $\min\{\epsilon^2 / s, \delta^2\}$. -/
theorem clampedInvWeight_of_pos (ε δ : ℝ) {s : ℝ} (hs : 0 < s) :
    clampedInvWeight ε δ s = min (ε ^ 2 / s) (δ ^ 2) := by
  rw [clampedInvWeight_def, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min (div_nonneg (sq_nonneg ε) hs.le) (sq_nonneg δ))]
/-- Case-split representation of `Matrix.clampedInvWeight` for $s \ge 0$ and $\epsilon > 0$. -/
theorem clampedInvWeight_eq_ite {ε : ℝ} (hε : 0 < ε) (δ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    clampedInvWeight ε δ s = if s = 0 then δ ^ 2 else min (ε ^ 2 / s) (δ ^ 2) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [clampedInvWeight_zero hε δ]
  · simp [hpos.ne', clampedInvWeight_of_pos ε δ hpos]
/-- Reciprocity identity $\mathrm{clampedInvWeight}(\epsilon, \delta, s) = \epsilon^2 / \max\{s,
\epsilon^2 / \delta^2\}$ for $\epsilon > 0$, $\delta > 0$, and $s \ge 0$. -/
theorem clampedInvWeight_eq_div_modifiedEigenvalue {ε δ s : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hs : 0 ≤ s) :
    clampedInvWeight ε δ s = ε ^ 2 / modifiedEigenvalue ε δ s := by
  rw [clampedInvWeight_eq_ite hε δ hs, modifiedEigenvalue_apply]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp only [↓reduceIte, max_eq_right (div_nonneg hε2.le hδ2.le)]; field_simp [hε2.ne', hδ2.ne']
  · simp only [hpos.ne', ↓reduceIte]
    by_cases hle : s ≤ ε ^ 2 / δ ^ 2
    · rw [max_eq_right hle]
      have hge : δ ^ 2 ≤ ε ^ 2 / s := by
        rw [le_div_iff₀ hpos, mul_comm]; exact (le_div_iff₀ hδ2).mp hle
      rw [min_eq_right hge]; field_simp [hε2.ne', hδ2.ne']
    · push Not at hle
      rw [max_eq_left hle.le]
      have hlt : ε ^ 2 / s ≤ δ ^ 2 := by
        rw [div_le_iff₀ hpos, mul_comm]; exact (div_le_iff₀ hδ2).mp hle.le
      rw [min_eq_left hlt]

end ModifiedEigenvalueAndWeight

section PrimaryQCQP
variable {n m : Type*} [Fintype n] [DecidableEq n]
/-- Modified Gramian $G_\delta = T \mathrm{diag}(\tilde\sigma_1, \dots, \tilde\sigma_n) T^\top$. -/
noncomputable def modifiedGramianOfBasis (ε δ : ℝ) (σ : n → ℝ) (T : Matrix n n ℝ) :
    Matrix n n ℝ := T * diagonal (fun i ↦ modifiedEigenvalue ε δ (σ i)) * Tᵀ
theorem modifiedGramianOfBasis_def (ε δ : ℝ) (σ : n → ℝ) (T : Matrix n n ℝ) :
    modifiedGramianOfBasis ε δ σ T =
      T * diagonal (fun i ↦ modifiedEigenvalue ε δ (σ i)) * Tᵀ := rfl
/-- Canonical basis-free modified Gramian $G_\delta$ via the spectral theorem. -/
noncomputable def modifiedGramian (ε δ : ℝ) (G : Matrix n n ℝ) (hG : G.IsHermitian) :
    Matrix n n ℝ := modifiedGramianOfBasis ε δ hG.eigenvalues (hG.eigenvectorUnitary : Matrix n n ℝ)
theorem modifiedGramian_def (ε δ : ℝ) (G : Matrix n n ℝ) (hG : G.IsHermitian) :
    modifiedGramian ε δ G hG =
      modifiedGramianOfBasis ε δ hG.eigenvalues (hG.eigenvectorUnitary : Matrix n n ℝ) := rfl
/-- Any $T \in O(n)$ forms an orthonormal eigenbasis of `modifiedGramianOfBasis ε δ σ T`. -/
theorem isOrthonormalEigenbasis_modifiedGramianOfBasis {ε δ : ℝ} {σ : n → ℝ} {T : Matrix n n ℝ}
    (hT : T ∈ Matrix.orthogonalGroup n ℝ) :
    IsOrthonormalEigenbasis (modifiedGramianOfBasis ε δ σ T)
      (fun i ↦ modifiedEigenvalue ε δ (σ i)) T :=
  ⟨hT, by rw [modifiedGramianOfBasis_def, Matrix.mul_assoc,
    (mem_orthogonalGroup_iff' n ℝ).mp hT, Matrix.mul_one]⟩
/-- Symmetry of `modifiedGramianOfBasis ε δ σ T` for every matrix $T$. -/
theorem isSymm_modifiedGramianOfBasis (ε δ : ℝ) (σ : n → ℝ) (T : Matrix n n ℝ) :
    (modifiedGramianOfBasis ε δ σ T).IsSymm := by
  rw [IsSymm, modifiedGramianOfBasis_def, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]
/-- Positive definiteness of `modifiedGramianOfBasis ε δ σ T` for $T \in O(n)$, $\epsilon > 0$, and
$\delta > 0$. -/
theorem posDef_modifiedGramianOfBasis {ε δ : ℝ} {σ : n → ℝ} {T : Matrix n n ℝ}
    (hT : T ∈ Matrix.orthogonalGroup n ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (modifiedGramianOfBasis ε δ σ T).PosDef := by
  have hOrth := isOrthonormalEigenbasis_modifiedGramianOfBasis (ε := ε) (δ := δ) (σ := σ) hT
  have hHerm : (modifiedGramianOfBasis ε δ σ T).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_modifiedGramianOfBasis ε δ σ T
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun {x} hx ↦ ?_
  rw [star_trivial, hOrth.dotProduct_mulVec_eq x]
  have hy_ne : Tᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    rw [← one_mulVec x, ← (mem_orthogonalGroup_iff n ℝ).mp hT, ← mulVec_mulVec, h0, mulVec_zero])
  obtain ⟨i, hi⟩ : ∃ i : n, (Tᵀ *ᵥ x) i ≠ 0 := by
    by_contra! hall; exact hy_ne (funext hall)
  exact lt_of_lt_of_le (mul_pos (modifiedEigenvalue_pos hε hδ (σ i)) (sq_pos_of_ne_zero hi))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (modifiedEigenvalue_pos hε hδ (σ j)).le
      (sq_nonneg _)) (Finset.mem_univ i))
/-- Eigenbasis invariance of `modifiedGramianOfBasis` across orthonormal eigenbases of $G$. -/
theorem modifiedGramianOfBasis_eq_of_isOrthonormalEigenbasis (ε δ : ℝ) {G : Matrix n n ℝ}
    {σ₁ σ₂ : n → ℝ} {T₁ T₂ : Matrix n n ℝ}
    (h₁ : IsOrthonormalEigenbasis G σ₁ T₁) (h₂ : IsOrthonormalEigenbasis G σ₂ T₂) :
    modifiedGramianOfBasis ε δ σ₁ T₁ = modifiedGramianOfBasis ε δ σ₂ T₂ := by
  let Q : Matrix n n ℝ := T₁ᵀ * T₂
  have hinter : diagonal σ₁ * Q = Q * diagonal σ₂ := by
    dsimp [Q]
    calc diagonal σ₁ * (T₁ᵀ * T₂) = T₁ᵀ * G * (T₁ * T₁ᵀ) * T₂ := by
          rw [← h₁.transpose_mul_mul]; simp only [Matrix.mul_assoc]
      _ = (T₁ᵀ * T₂) * diagonal σ₂ := by
          rw [h₁.mul_transpose_self, Matrix.mul_one, Matrix.mul_assoc, h₂.2, Matrix.mul_assoc]
  have hinter_mod : diagonal (fun i ↦ modifiedEigenvalue ε δ (σ₁ i)) * Q =
      Q * diagonal (fun j ↦ modifiedEigenvalue ε δ (σ₂ j)) := by
    ext i j; rw [diagonal_mul, mul_diagonal]
    have hij := congrFun (congrFun hinter i) j
    rw [diagonal_mul, mul_diagonal] at hij
    by_cases hQ : Q i j = 0
    · simp [hQ]
    · have hσ : σ₁ i = σ₂ j := mul_right_cancel₀ hQ (by linarith)
      rw [hσ, mul_comm]
  let D₁ := diagonal (fun i ↦ modifiedEigenvalue ε δ (σ₁ i))
  let D₂ := diagonal (fun j ↦ modifiedEigenvalue ε δ (σ₂ j))
  calc modifiedGramianOfBasis ε δ σ₁ T₁ = (T₁ * D₁ * T₁ᵀ) * (T₂ * T₂ᵀ) := by
        rw [modifiedGramianOfBasis_def, h₂.mul_transpose_self, Matrix.mul_one]
    _ = T₁ * (D₁ * Q) * T₂ᵀ := by dsimp [Q]; simp only [Matrix.mul_assoc]
    _ = T₁ * (Q * D₂) * T₂ᵀ := by rw [hinter_mod]
    _ = (T₁ * T₁ᵀ) * (T₂ * D₂ * T₂ᵀ) := by dsimp [Q]; simp only [Matrix.mul_assoc]
    _ = modifiedGramianOfBasis ε δ σ₂ T₂ := by
        rw [h₁.mul_transpose_self, Matrix.one_mul, modifiedGramianOfBasis_def]
/-- Evaluation of `Matrix.modifiedGramian` on any orthonormal eigenbasis $(T, \sigma)$ of $G$. -/
theorem modifiedGramian_eq_modifiedGramianOfBasis (ε δ : ℝ) {G : Matrix n n ℝ}
    (hG : G.IsHermitian) {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T) :
    modifiedGramian ε δ G hG = modifiedGramianOfBasis ε δ σ T :=
  modifiedGramianOfBasis_eq_of_isOrthonormalEigenbasis ε δ
    (isOrthonormalEigenbasis_eigenvectorUnitary hG) hT
private lemma div_sq_mul_norm_sq_le_modifiedGramian {ε δ : ℝ} {σ : n → ℝ} {T : Matrix n n ℝ}
    (hT : T ∈ Matrix.orthogonalGroup n ℝ) (Δu₀ : n → ℝ) :
    (ε ^ 2 / δ ^ 2) * ‖toLp 2 Δu₀‖ ^ 2 ≤ Δu₀ ⬝ᵥ (modifiedGramianOfBasis ε δ σ T *ᵥ Δu₀) := by
  have hOrth := isOrthonormalEigenbasis_modifiedGramianOfBasis (ε := ε) (δ := δ) (σ := σ) hT
  have hnorm : ‖toLp 2 Δu₀‖ ^ 2 = ∑ i : n, ((Tᵀ *ᵥ Δu₀) i) ^ 2 := by
    rw [euclidean_norm_sq_eq_dotProduct]
    have hx : Δu₀ = T *ᵥ (Tᵀ *ᵥ Δu₀) := by
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff n ℝ).mp hT, one_mulVec]
    calc Δu₀ ⬝ᵥ Δu₀ = (T *ᵥ (Tᵀ *ᵥ Δu₀)) ⬝ᵥ Δu₀ := by nth_rw 1 [hx]
      _ = (Tᵀ *ᵥ Δu₀) ⬝ᵥ (Tᵀ *ᵥ Δu₀) := mulVec_dotProduct_eq_dotProduct_transpose_mulVec T _ _
      _ = ∑ i : n, ((Tᵀ *ᵥ Δu₀) i) ^ 2 := by simp [dotProduct, sq]
  rw [hOrth.dotProduct_mulVec_eq Δu₀, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (div_sq_le_modifiedEigenvalue ε δ (σ i)) (sq_nonneg _)
/-- Prior-radius sublevel bound: $\Delta u_0 \cdot (G_\delta \Delta u_0) \le \epsilon^2 \implies
\|\Delta u_0\|_2 \le \delta$ when $T \in O(n)$, $\epsilon > 0$, $\delta > 0$. -/
theorem norm_le_of_dotProduct_modifiedGramianOfBasis_le {ε δ : ℝ} {σ : n → ℝ}
    {T : Matrix n n ℝ} (hT : T ∈ Matrix.orthogonalGroup n ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    {Δu₀ : n → ℝ} (hquad : Δu₀ ⬝ᵥ (modifiedGramianOfBasis ε δ σ T *ᵥ Δu₀) ≤ ε ^ 2) :
    ‖toLp 2 Δu₀‖ ≤ δ := by
  have hle := le_trans (div_sq_mul_norm_sq_le_modifiedGramian hT Δu₀) hquad
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε; have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h1 := (mul_le_mul_iff_of_pos_right hδ2).mpr hle
  have h2 : ε ^ 2 / δ ^ 2 * ‖toLp 2 Δu₀‖ ^ 2 * δ ^ 2 = ε ^ 2 * ‖toLp 2 Δu₀‖ ^ 2 := by
    field_simp [hδ2.ne']
  have hsq : ‖toLp 2 Δu₀‖ ^ 2 ≤ δ ^ 2 := le_of_mul_le_mul_left (by linarith) hε2
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ] using sq_le_sq.mp hsq
/-- Strict prior-radius bound: $\Delta u_0 \cdot (G_\delta \Delta u_0) < \epsilon^2 \implies
\|\Delta u_0\|_2 < \delta$ when $T \in O(n)$, $\epsilon > 0$, $\delta > 0$. -/
theorem norm_lt_of_dotProduct_modifiedGramianOfBasis_lt {ε δ : ℝ} {σ : n → ℝ}
    {T : Matrix n n ℝ} (hT : T ∈ Matrix.orthogonalGroup n ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    {Δu₀ : n → ℝ} (hquad : Δu₀ ⬝ᵥ (modifiedGramianOfBasis ε δ σ T *ᵥ Δu₀) < ε ^ 2) :
    ‖toLp 2 Δu₀‖ < δ := by
  have hlt := lt_of_le_of_lt (div_sq_mul_norm_sq_le_modifiedGramian hT Δu₀) hquad
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε; have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h1 := (mul_lt_mul_iff_of_pos_right hδ2).mpr hlt
  have h2 : ε ^ 2 / δ ^ 2 * ‖toLp 2 Δu₀‖ ^ 2 * δ ^ 2 = ε ^ 2 * ‖toLp 2 Δu₀‖ ^ 2 := by
    field_simp [hδ2.ne']
  have hsq : ‖toLp 2 Δu₀‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left (by linarith) hε2.le
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ] using sq_lt_sq.mp hsq
/-- Eigendirection quadratic-form and prior-radius bound for $\Delta u_0 = c T_{\cdot, i}$. -/
theorem col_smul_modifiedGramianOfBasis_lt_imp_norm_lt {ε δ : ℝ} {σ : n → ℝ}
    {T : Matrix n n ℝ} (hT : T ∈ Matrix.orthogonalGroup n ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (i : n) (c : ℝ) :
    let Δu₀ : n → ℝ := c • T.col i
    Δu₀ ⬝ᵥ (modifiedGramianOfBasis ε δ σ T *ᵥ Δu₀) =
      modifiedEigenvalue ε δ (σ i) * (Δu₀ ⬝ᵥ Δu₀) ∧
    (Δu₀ ⬝ᵥ (modifiedGramianOfBasis ε δ σ T *ᵥ Δu₀) < ε ^ 2 → ‖toLp 2 Δu₀‖ < δ) := by
  dsimp only
  have hOrth := isOrthonormalEigenbasis_modifiedGramianOfBasis (ε := ε) (δ := δ) (σ := σ) hT
  refine ⟨?_, norm_lt_of_dotProduct_modifiedGramianOfBasis_lt hT hε hδ⟩
  rw [mulVec_smul, hOrth.isUnitEigenvectorMatrix.2 i, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]; ring
/-- Closed-form maximum of the primary QCQP for any PSD matrix $G$ and orthonormal eigenbasis $(T,
\sigma)$ when $n$ is nonempty, $\epsilon > 0$, and $\delta > 0$. -/
theorem isGreatest_primary_qcqp [Nonempty n] (M : Matrix (Fin 1) n ℝ) {G : Matrix n n ℝ}
    {σ : n → ℝ} {T : Matrix n n ℝ} (hG : G.PosSemidef) (hT : IsOrthonormalEigenbasis G σ T)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest (qcqpObjectiveSet M (modifiedGramianOfBasis ε δ σ T) ε)
      (∑ i : n, ((M * T) 0 i) ^ 2 * clampedInvWeight ε δ (σ i)) := by
  have hPD := posDef_modifiedGramianOfBasis (ε := ε) (δ := δ) (σ := σ) hT.1 hε hδ
  have hOrth := isOrthonormalEigenbasis_modifiedGramianOfBasis (ε := ε) (δ := δ) (σ := σ) hT.1
  have hmax := isGreatest_qcqpObjectiveSet_of_posDef M hPD hOrth hε
  have hval : ε ^ 2 * ∑ i : n, ((M * T) 0 i) ^ 2 / modifiedEigenvalue ε δ (σ i) =
      ∑ i : n, ((M * T) 0 i) ^ 2 * clampedInvWeight ε δ (σ i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clampedInvWeight_eq_div_modifiedEigenvalue hε hδ (hT.eigenvalue_nonneg hG i)]; ring
  rwa [hval] at hmax
/-- Specialization of `Matrix.isGreatest_primary_qcqp` to $M = W A^K$ and $G =
\mathrm{windowObsGramian}(A, H, K)$. -/
theorem isGreatest_window_primary_qcqp [Nonempty n] [Fintype m] {A : Matrix n n ℝ}
    {H : Matrix m n ℝ} (W : Matrix (Fin 1) n ℝ) {K : ℕ} {σ : n → ℝ} {T : Matrix n n ℝ}
    (hT : IsOrthonormalEigenbasis (windowObsGramian A H K) σ T) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest (qcqpObjectiveSet (W * A ^ K) (modifiedGramianOfBasis ε δ σ T) ε)
      (∑ i : n, (((W * A ^ K) * T) 0 i) ^ 2 * clampedInvWeight ε δ (σ i)) :=
  isGreatest_primary_qcqp (W * A ^ K) (posSemidef_windowObsGramian A H K) hT hε hδ
/-- Basis-invariance of the primary QCQP closed-form sum across any two orthonormal eigenbases. -/
theorem sum_primary_qcqp_eq_of_isOrthonormalEigenbasis (M : Matrix (Fin 1) n ℝ)
    {G : Matrix n n ℝ} {σ₁ σ₂ : n → ℝ} {T₁ T₂ : Matrix n n ℝ} (hG : G.PosSemidef)
    (h₁ : IsOrthonormalEigenbasis G σ₁ T₁) (h₂ : IsOrthonormalEigenbasis G σ₂ T₂)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∑ i : n, ((M * T₁) 0 i) ^ 2 * clampedInvWeight ε δ (σ₁ i)) =
      ∑ i : n, ((M * T₂) 0 i) ^ 2 * clampedInvWeight ε δ (σ₂ i) := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · have hmax₁ := isGreatest_primary_qcqp M hG h₁ hε hδ
    rw [modifiedGramianOfBasis_eq_of_isOrthonormalEigenbasis ε δ h₁ h₂] at hmax₁
    exact hmax₁.unique (isGreatest_primary_qcqp M hG h₂ hε hδ)
/-- Canonical basis-free primary QCQP observability radius $\rho$ for a PSD matrix $G$. -/
noncomputable def primaryQcqpRadius (ε δ : ℝ) (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ)
    (hG : G.PosSemidef) : ℝ :=
  Real.sqrt (∑ i : n,
    ((M * (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) 0 i) ^ 2 *
      clampedInvWeight ε δ (hG.isHermitian.eigenvalues i))
theorem primaryQcqpRadius_def (ε δ : ℝ) (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ)
    (hG : G.PosSemidef) :
    primaryQcqpRadius ε δ M G hG =
      Real.sqrt (∑ i : n,
        ((M * (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) 0 i) ^ 2 *
          clampedInvWeight ε δ (hG.isHermitian.eigenvalues i)) := rfl
/-- Nonnegativity of `Matrix.primaryQcqpRadius`. -/
theorem primaryQcqpRadius_nonneg (ε δ : ℝ) (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ)
    (hG : G.PosSemidef) : 0 ≤ primaryQcqpRadius ε δ M G hG := Real.sqrt_nonneg _
/-- Squared formula for `Matrix.primaryQcqpRadius`. -/
theorem sq_primaryQcqpRadius (ε δ : ℝ) (M : Matrix (Fin 1) n ℝ) (G : Matrix n n ℝ)
    (hG : G.PosSemidef) :
    (primaryQcqpRadius ε δ M G hG) ^ 2 =
      ∑ i : n,
        ((M * (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ)) 0 i) ^ 2 *
          clampedInvWeight ε δ (hG.isHermitian.eigenvalues i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (clampedInvWeight_nonneg ε δ _))
/-- Evaluation of `(primaryQcqpRadius ε δ M G hG) ^ 2` in any orthonormal eigenbasis of $G$. -/
theorem sq_primaryQcqpRadius_eq_sum {ε δ : ℝ} (M : Matrix (Fin 1) n ℝ) {G : Matrix n n ℝ}
    (hG : G.PosSemidef) {σ : n → ℝ} {T : Matrix n n ℝ} (hT : IsOrthonormalEigenbasis G σ T)
    (hε : 0 < ε) (hδ : 0 < δ) :
    (primaryQcqpRadius ε δ M G hG) ^ 2 =
      ∑ i : n, ((M * T) 0 i) ^ 2 * clampedInvWeight ε δ (σ i) := by
  rw [sq_primaryQcqpRadius]
  exact sum_primary_qcqp_eq_of_isOrthonormalEigenbasis M hG
    (isOrthonormalEigenbasis_eigenvectorUnitary hG.isHermitian) hT hε hδ
/-- `primaryQcqpRadius` achieves the greatest value of the canonical primary QCQP. -/
theorem isGreatest_qcqpObjectiveSet_modifiedGramian [Nonempty n] {ε δ : ℝ}
    (M : Matrix (Fin 1) n ℝ) {G : Matrix n n ℝ} (hG : G.PosSemidef)
    (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest (qcqpObjectiveSet M (modifiedGramian ε δ G hG.isHermitian) ε)
      ((primaryQcqpRadius ε δ M G hG) ^ 2) := by
  rw [modifiedGramian_def, sq_primaryQcqpRadius]
  exact isGreatest_primary_qcqp M hG
    (isOrthonormalEigenbasis_eigenvectorUnitary hG.isHermitian) hε hδ
/-- Sublevel readout error bound $|(M \Delta u_0)_0| \le \mathrm{primaryQcqpRadius}$ whenever
$\Delta u_0 \cdot (G_\delta \Delta u_0) \le \epsilon^2$. -/
theorem abs_mulVec_le_primaryQcqpRadius [Nonempty n] {ε δ : ℝ} (M : Matrix (Fin 1) n ℝ)
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (hε : 0 < ε) (hδ : 0 < δ) {Δu₀ : n → ℝ}
    (hsub : Δu₀ ⬝ᵥ (modifiedGramian ε δ G hG.isHermitian *ᵥ Δu₀) ≤ ε ^ 2) :
    |(M *ᵥ Δu₀) 0| ≤ primaryQcqpRadius ε δ M G hG := by
  have hPD : (modifiedGramian ε δ G hG.isHermitian).PosDef := by
    rw [modifiedGramian_def]
    exact posDef_modifiedGramianOfBasis
      (isOrthonormalEigenbasis_eigenvectorUnitary hG.isHermitian).1 hε hδ
  have hne : modifiedGramian ε δ G hG.isHermitian ≠ 0 := fun h0 ↦ by
    let i₀ : n := Classical.arbitrary n
    have hpos := hPD.re_dotProduct_pos (x := Pi.single i₀ 1)
      (Pi.single_ne_zero_iff.mpr one_ne_zero)
    rw [h0, zero_mulVec, dotProduct_zero] at hpos; simp at hpos
  have hmax_sub := (isGreatest_qcqpSublevelObjectiveSet_iff M hPD.posSemidef hne hε
    ((primaryQcqpRadius ε δ M G hG) ^ 2)).mpr
    (isGreatest_qcqpObjectiveSet_modifiedGramian M hG hε hδ)
  have hsq : ((M *ᵥ Δu₀) 0) ^ 2 ≤ (primaryQcqpRadius ε δ M G hG) ^ 2 := by
    rw [sq_mulVec_zero_eq_dotProduct]; exact hmax_sub.2 ⟨Δu₀, hsub, rfl⟩
  simpa [abs_of_nonneg (primaryQcqpRadius_nonneg ε δ M G hG)] using sq_le_sq.mp hsq
/-- Canonical basis-free primary observability radius $\rho$ for $(A, H, W)$ at horizon $K$. -/
noncomputable def linearPrimaryObsRadius [Fintype m] (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K : ℕ) (ε δ : ℝ) : ℝ :=
  primaryQcqpRadius ε δ (W * A ^ K) (windowObsGramian A H K) (posSemidef_windowObsGramian A H K)
theorem linearPrimaryObsRadius_def [Fintype m] (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K : ℕ) (ε δ : ℝ) :
    linearPrimaryObsRadius A H W K ε δ =
      primaryQcqpRadius ε δ (W * A ^ K) (windowObsGramian A H K)
        (posSemidef_windowObsGramian A H K) := rfl
/-- Nonnegativity of `Matrix.linearPrimaryObsRadius`. -/
theorem linearPrimaryObsRadius_nonneg [Fintype m] (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K : ℕ) (ε δ : ℝ) :
    0 ≤ linearPrimaryObsRadius A H W K ε δ := primaryQcqpRadius_nonneg _ _ _ _ _
/-- Evaluation of `(linearPrimaryObsRadius A H W K ε δ) ^ 2` in any orthonormal eigenbasis. -/
theorem sq_linearPrimaryObsRadius_eq_sum [Fintype m] {A : Matrix n n ℝ} {H : Matrix m n ℝ}
    (W : Matrix (Fin 1) n ℝ) {K : ℕ} {σ : n → ℝ} {T : Matrix n n ℝ}
    (hT : IsOrthonormalEigenbasis (windowObsGramian A H K) σ T) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    (linearPrimaryObsRadius A H W K ε δ) ^ 2 =
      ∑ i : n, (((W * A ^ K) * T) 0 i) ^ 2 * clampedInvWeight ε δ (σ i) :=
  sq_primaryQcqpRadius_eq_sum (W * A ^ K) (posSemidef_windowObsGramian A H K) hT hε hδ
/-- Canonical linear predictability radius $\rho$ at future lead time $K + \Delta K$ given
observations over $[0, K]$. -/
noncomputable def linearPredictabilityRadius [Fintype m] (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K ΔK : ℕ) (ε δ : ℝ) : ℝ :=
  primaryQcqpRadius ε δ (W * A ^ (K + ΔK)) (windowObsGramian A H K)
    (posSemidef_windowObsGramian A H K)
theorem linearPredictabilityRadius_def [Fintype m] (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K ΔK : ℕ) (ε δ : ℝ) :
    linearPredictabilityRadius A H W K ΔK ε δ =
      primaryQcqpRadius ε δ (W * A ^ (K + ΔK)) (windowObsGramian A H K)
        (posSemidef_windowObsGramian A H K) := rfl
@[simp, grind =]
lemma linearPredictabilityRadius_zero [Fintype m] (A : Matrix n n ℝ) (H : Matrix m n ℝ)
    (W : Matrix (Fin 1) n ℝ) (K : ℕ) (ε δ : ℝ) :
    linearPredictabilityRadius A H W K 0 ε δ = linearPrimaryObsRadius A H W K ε δ := by
  simp [linearPredictabilityRadius_def, linearPrimaryObsRadius_def]
/-- `linearPredictabilityRadius` achieves the maximum of the predictability primary QCQP at lead
time $K + \Delta K$. -/
theorem isGreatest_predictability_primary_qcqp [Nonempty n] [Fintype m] {A : Matrix n n ℝ}
    {H : Matrix m n ℝ} (W : Matrix (Fin 1) n ℝ) (K ΔK : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    IsGreatest
      (qcqpObjectiveSet (W * A ^ (K + ΔK))
        (modifiedGramian ε δ (windowObsGramian A H K)
          (posSemidef_windowObsGramian A H K).isHermitian) ε)
      ((linearPredictabilityRadius A H W K ΔK ε δ) ^ 2) :=
  isGreatest_qcqpObjectiveSet_modifiedGramian (W * A ^ (K + ΔK))
    (posSemidef_windowObsGramian A H K) hε hδ
/-- Explicit `Fin 2` witness with repeated eigenvalues ($\sigma_1 = \sigma_2 = 2$, $\epsilon = 1$,
$\delta = 1$) showing that non-orthogonal unit eigenvectors in $T$ also cause the primary QCQP sum
to evaluate to $17 / 25$ instead of the canonical primary QCQP maximum $1 / 2$. -/
theorem corollary1_nonorthogonal_unit_eigenvectors_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := windowObsGramian A H 1
    let σ : Fin 2 → ℝ := fun _ ↦ 2
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 3 / 5 else 4 / 5)
    IsUnitEigenvectorMatrix G σ T ∧ (linearPrimaryObsRadius A H W 1 1 1) ^ 2 = 1 / 2 ∧
    ∑ i : Fin 2, (((W * A ^ 1) * T : Matrix (Fin 1) (Fin 2) ℝ) 0 i) ^ 2 *
      clampedInvWeight 1 1 (σ i) = 17 / 25 ∧
    (17 / 25 : ℝ) ≠ 1 / 2 := by
  intro A H W G σ T
  obtain ⟨-, hG_eq, -, -, -, hUnitEig, -, -, -⟩ :=
    thm1_nonorthogonal_unit_eigenvectors_counterexample
  have hT_orth_id : IsOrthonormalEigenbasis G σ 1 := by
    refine ⟨(mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by simp), ?_⟩
    dsimp [G, A, H]; rw [hG_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [σ]
  have hwt : clampedInvWeight 1 1 (2 : ℝ) = 1 / 2 := by
    rw [clampedInvWeight_of_pos 1 1 (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hWA : W * A ^ 1 = W := by simp [A]
  have hRad : (linearPrimaryObsRadius A H W 1 1 1) ^ 2 = 1 / 2 := by
    rw [sq_linearPrimaryObsRadius_eq_sum W hT_orth_id zero_lt_one zero_lt_one, hWA,
      Matrix.mul_one, Fin.sum_univ_two]
    simp [W, σ, hwt]
  have hBad : ∑ i : Fin 2, (((W * A ^ 1) * T : Matrix (Fin 1) (Fin 2) ℝ) 0 i) ^ 2 *
      clampedInvWeight 1 1 (σ i) = 17 / 25 := by
    rw [hWA, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [W, T, σ, of_apply, hwt]; norm_num
  exact ⟨hUnitEig, hRad, hBad, by norm_num⟩

end PrimaryQCQP

/-! ### Non-degenerate 3-state intended-domain witnesses (`Fin 3`) -/

section IntendedDomainWitnesses

/-- Coupled 3-state cyclic shift chain on `Fin 3` observed solely at boundary sensor $0$
($m = \mathrm{Fin}\;1$, $H \neq 0$) while estimating unmeasured interior state $u_2(K)$ at $K = 2$:
`windowObsGramian A H 2 = 1` has full rank $3$ and worst-case squared error $\rho^2 = 1$. -/
theorem fin3_coupled_chain_full_rank_obs_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
    let H : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let W : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let u : ℕ → Fin 3 → ℝ := fun _ _ ↦ 0
    H ≠ 0 ∧ windowObsGramian A H 2 = 1 ∧
    (windowObsGramian A H 2).rank = Fintype.card (Fin 3) ∧
    IsLinearOrbitUpTo A 2 u ∧ IsGreatest (indistinguishableErrorSqSet A H W 2 1 u) 1 := by
  intro A H W u
  have hH : H ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; norm_num [H] at h00
  have hG : windowObsGramian A H 2 = 1 := by
    rw [windowObsGramian_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, sq, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
        Fin.sum_univ_one, Matrix.one_mul, A, H, of_apply] <;> norm_num
  have hRank : (windowObsGramian A H 2).rank = Fintype.card (Fin 3) := by rw [hG, rank_one]
  have hu : IsLinearOrbitUpTo A 2 u := fun _ _ ↦ by ext i; simp [u, mulVec]
  have hOrth : IsOrthonormalEigenbasis (windowObsGramian A H 2) (fun _ ↦ 1) 1 :=
    ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simp), by rw [hG, diagonal_one, Matrix.mul_one]⟩
  have hMax := isGreatest_indistinguishableErrorSqSet_thm1 W hH hRank hOrth zero_lt_one hu
  let W₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hWA2 : (W * A ^ 2 : Matrix (Fin 1) (Fin 3) ℝ) = W₁ := by
    rw [sq, ← Matrix.mul_assoc]; ext r j; fin_cases r
    fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_three, W, A, W₁, of_apply]; norm_num)
  rw [Matrix.mul_one, hWA2, Fin.sum_univ_three,
    show (1 : ℝ) ^ 2 * (W₁ 0 0 ^ 2 / 1 + W₁ 0 1 ^ 2 / 1 + W₁ 0 2 ^ 2 / 1) = 1 by
      norm_num [W₁]] at hMax
  exact ⟨hH, hG, hRank, hu, hMax⟩
/-- Partially observable 3-state system on `Fin 3` ($0 < \mathrm{rank}(G) = 2 < 3$) where the
unregularized observability QCQP objective set is unbounded above while the regularized primary
QCQP with $G_\delta$ ($\epsilon = 1$, $\delta = 2$) has finite maximum $\rho^2 = 4$. -/
theorem fin3_partially_observable_unbounded_vs_primary_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let H : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let W : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let G : Matrix (Fin 3) (Fin 3) ℝ := windowObsGramian A H 1
    H ≠ 0 ∧ 0 < G.rank ∧ G.rank < Fintype.card (Fin 3) ∧
    ¬ BddAbove (qcqpObjectiveSet W G 1) ∧
    (primaryQcqpRadius 1 2 W G (posSemidef_windowObsGramian A H 1)) ^ 2 = 4 ∧
    IsGreatest
      (qcqpObjectiveSet W (modifiedGramian 1 2 G (posSemidef_windowObsGramian A H 1).isHermitian) 1)
      4 := by
  intro A H W G
  let σ : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1
  have hH : H ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; norm_num [H] at h00
  have hG_diag : G = diagonal σ := by
    dsimp [G]; rw [windowObsGramian_eq_sum, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
        Fin.sum_univ_one, Matrix.one_mul, A, H, σ, of_apply, diagonal] <;> norm_num
  have hRank2 : G.rank = 2 := by
    rw [hG_diag, rank_diagonal, Fintype.card_subtype,
      show Finset.univ.filter (fun i : Fin 3 ↦ σ i ≠ 0) = {0, 1} by ext i; fin_cases i <;> simp [σ]]
    decide
  have hUnbdd : ¬ BddAbove (qcqpObjectiveSet W G 1) := by
    rw [bddAbove_qcqpObjectiveSet_iff_ker_le (posSemidef_windowObsGramian A H 1)
      (windowObsGramian_ne_zero_of_ne_zero hH 1) 1]
    intro hle
    let e₂ : Fin 3 → ℝ := fun j ↦ if j = 2 then 1 else 0
    have he₂_kerG : e₂ ∈ LinearMap.ker G.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, hG_diag]
      ext i; rw [mulVec_diagonal]; fin_cases i <;> norm_num [σ, e₂]
    have he₂_kerW := congrFun (hle he₂_kerG) 0
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_three, W, e₂, of_apply,
      Pi.zero_apply] at he₂_kerW
    norm_num at he₂_kerW
  have hOrth : IsOrthonormalEigenbasis G σ 1 :=
    ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simp),
      by rw [hG_diag, Matrix.mul_one, Matrix.one_mul]⟩
  have hRadSq : (primaryQcqpRadius 1 2 W G (posSemidef_windowObsGramian A H 1)) ^ 2 = 4 := by
    rw [sq_primaryQcqpRadius_eq_sum W (posSemidef_windowObsGramian A H 1) hOrth
      zero_lt_one (by norm_num : (0 : ℝ) < 2), Matrix.mul_one, Fin.sum_univ_three]
    have hw0 : clampedInvWeight 1 2 0 = 4 := by rw [clampedInvWeight_zero zero_lt_one 2]; norm_num
    simp [W, σ, hw0]
  have hPrimMax : IsGreatest
      (qcqpObjectiveSet W
        (modifiedGramian 1 2 G (posSemidef_windowObsGramian A H 1).isHermitian) 1) 4 := by
    have hm := isGreatest_qcqpObjectiveSet_modifiedGramian W
      (posSemidef_windowObsGramian A H 1) zero_lt_one (by norm_num : (0 : ℝ) < 2)
    rwa [hRadSq] at hm
  exact ⟨hH, by rw [hRank2]; omega, by rw [hRank2, Fintype.card_fin]; omega, hUnbdd, hRadSq,
    hPrimMax⟩

end IntendedDomainWitnesses

section ZeroEigenvectorPerturbation
variable {n : Type*} [Fintype n]

/-- Zero-eigenvalue kernel direction: if $G v = 0$ with $\|v\|_2 = 1$, then for
every scalar $c \in \mathbb{R}$, $\Delta u_0 = c v$ satisfies $\Delta u_0 \cdot (G \Delta u_0) = 0$
(so $\Delta u_0 \cdot (G \Delta u_0) < \epsilon^2$ for every $\epsilon > 0$), while
$\|\Delta u_0\|_2 = |c|$ can exceed any bound $R > 0$. -/
theorem zero_eigenvector_unbounded_indistinguishable {G : Matrix n n ℝ} {v : n → ℝ}
    (hv_norm : ‖toLp 2 v‖ = 1) (hv_ker : G *ᵥ v = 0) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ c : ℝ,
      let Δu₀ : n → ℝ := c • v
      Δu₀ ⬝ᵥ (G *ᵥ Δu₀) = 0 ∧ Δu₀ ⬝ᵥ (G *ᵥ Δu₀) < ε ^ 2 ∧ R < ‖toLp 2 Δu₀‖ := by
  refine ⟨max R 0 + 1, ?_⟩
  dsimp only
  have hc_pos : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
  have hquad : ((max R 0 + 1) • v) ⬝ᵥ (G *ᵥ ((max R 0 + 1) • v)) = 0 := by
    rw [mulVec_smul, hv_ker, smul_zero, dotProduct_zero]
  have hnorm : ‖toLp 2 ((max R 0 + 1) • v)‖ = max R 0 + 1 := by
    rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hv_norm, mul_one]
  exact ⟨hquad, by rw [hquad]; exact sq_pos_of_pos hε, by rw [hnorm]; linarith [le_max_left R 0]⟩

end ZeroEigenvectorPerturbation

end Papers.arxiv_2307_07178
