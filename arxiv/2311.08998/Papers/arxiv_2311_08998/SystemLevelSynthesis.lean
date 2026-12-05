module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Jakob Nylof, Jing Shuang
   Li, Necmiye Ozay, "A Low Rank Approach to Minimize Sensor-to-Actuator Communication in Finite
   Horizon Output Feedback", arXiv:2311.08998 (v1), https://arxiv.org/abs/2311.08998v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08998.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# System Level Synthesis, Youla Rank Equivalence, and Safety Containment

This module formalizes Sections 3.2–3.4 of Aspeel, Nylof, Li, and Ozay (*A Low Rank Approach to
Minimize Sensor-to-Actuator Communication in Finite Horizon Output Feedback*,
`arXiv:2311.08998v1`) under standard Lean axioms:

1. **Lifted horizon matrices (`Section 3.2`)**: `blockDownshift` ($Z$), `LtvPlant.liftedA`
   ($\mathcal{A}$), `LtvPlant.liftedB` ($\mathcal{B}$), `LtvPlant.liftedC` ($\mathcal{C}$),
   `stackInitialAndNoise` ($\mathbf{w}$), and `LtvPlant.isDynamicsTrajectory_iff_lifted`.
2. **System responses and Proposition 1 (`\eqref{eq:system_response}`, `\eqref{eq:SLP}`,
   `Proposition \ref{thm:slp}`)**: `SystemResponse`, `SystemResponse.IsBlockLowerTriangular`,
   `SystemResponse.SatisfiesSLP`, `LtvPlant.systemResponseOfController`,
   `SystemResponse.controllerOfResponse`, `LtvPlant.proposition_slp_part1`,
   `LtvPlant.proposition_slp_part2`, and `LtvPlant.proposition_slp`.
3. **Theorem 2 (`Theorem \ref{thm:rank_youla}`) & Quadratic Invariance (`Remark 4`)**:
   `LtvPlant.rank_youla_eq_rank_controller`, `IsQuadraticallyInvariant`,
   `rank_le_isQuadraticallyInvariant`, and `exists_not_rank_eq_isQuadraticallyInvariant`.
4. **Polyhedral safety containment (`\eqref{eq:polytope_containment}`) and Corollary 2
   (`Corollary \ref{thm:min_rank_youla}`, `\eqref{eq:min_rank_phi}`)**:
   `SystemResponse.truncatedMap`, `packDisturbance`, `packConstrainedTraj`,
   `slpSafetyMatrixContainment_iff`, `isSafeLinearController_iff_polytope_containment`,
   `corollary_min_rank_youla_iff`, and `corollary_min_rank_youla`.
5. **Numerical approximation, multi-sensor/actuator extensions (`Sections 3.3–3.4`), & witness**:
   `approxFactorization_valid_response`, `SystemResponse.youlaChannelSubmatrix`,
   `SystemResponse.IsSensorDecoupled`, `SystemResponse.youlaChannelSubmatrix_isLowerTriangular`,
   and `exists_nontrivial_slp_rank_witness`.

## Main declarations

- `Papers.arxiv_2311_08998.blockDownshift`,
  `Papers.arxiv_2311_08998.isStrictBlockLowerTriangular_blockDownshift`,
  `Papers.arxiv_2311_08998.LtvPlant.liftedA`,
  `Papers.arxiv_2311_08998.LtvPlant.liftedB`,
  `Papers.arxiv_2311_08998.LtvPlant.liftedC`,
  `Papers.arxiv_2311_08998.stackInitialAndNoise`,
  `Papers.arxiv_2311_08998.LtvPlant.isDynamicsTrajectory_iff_lifted`.
- `Papers.arxiv_2311_08998.SystemResponse`,
  `Papers.arxiv_2311_08998.SystemResponse.IsBlockLowerTriangular`,
  `Papers.arxiv_2311_08998.SystemResponse.SatisfiesSLP`,
  `Papers.arxiv_2311_08998.LtvPlant.systemResponseOfController`,
  `Papers.arxiv_2311_08998.SystemResponse.controllerOfResponse`,
  `Papers.arxiv_2311_08998.LtvPlant.proposition_slp_part1`,
  `Papers.arxiv_2311_08998.LtvPlant.proposition_slp_part2`,
  `Papers.arxiv_2311_08998.LtvPlant.proposition_slp`.
- `Papers.arxiv_2311_08998.LtvPlant.rank_youla_eq_rank_controller`,
  `Papers.arxiv_2311_08998.IsQuadraticallyInvariant`,
  `Papers.arxiv_2311_08998.rank_le_isQuadraticallyInvariant`,
  `Papers.arxiv_2311_08998.exists_not_rank_eq_isQuadraticallyInvariant`.
- `Papers.arxiv_2311_08998.SystemResponse.truncatedMap`,
  `Papers.arxiv_2311_08998.packDisturbance`,
  `Papers.arxiv_2311_08998.packConstrainedTraj`,
  `Papers.arxiv_2311_08998.slpSafetyMatrixContainment_iff`,
  `Papers.arxiv_2311_08998.isSafeLinearController_iff_polytope_containment`,
  `Papers.arxiv_2311_08998.corollary_min_rank_youla_iff`,
  `Papers.arxiv_2311_08998.corollary_min_rank_youla`.
- `Papers.arxiv_2311_08998.approxFactorization_valid_response`,
  `Papers.arxiv_2311_08998.SystemResponse.youlaChannelSubmatrix`,
  `Papers.arxiv_2311_08998.SystemResponse.IsSensorDecoupled`,
  `Papers.arxiv_2311_08998.SystemResponse.youlaChannelSubmatrix_isLowerTriangular`,
  `Papers.arxiv_2311_08998.exists_nontrivial_slp_rank_witness`.

## Source correspondence

Corresponds to `root_arxiv.tex` (`arXiv:2311.08998v1`), Section 3.2
(`\eqref{eq:system_response}`, `Proposition \ref{thm:slp}`, `\eqref{eq:SLP}`,
`\eqref{eq:polytope_containment}`, `Theorem \ref{thm:rank_youla}`, `Remark 4`,
`Corollary \ref{thm:min_rank_youla}`, `\eqref{eq:min_rank_phi}`), Section 3.3
(`sec:numerical_considerations`), and Section 3.4 (`sec:multi_sensors_actuators`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_08998

open Matrix

/-! ### Private matrix algebra helpers -/

section Helpers

private lemma isBlockLowerTriangular_blockDiagMatrixSeq {T m n : ℕ}
    (Y : Fin T → Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.blockDiagMatrixSeq Y).IsBlockLowerTriangular := by
  intro t τ i j hlt
  simp [ne_of_lt hlt]

private lemma mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hU : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hU)

private lemma inv_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hU : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hU)

private lemma isUnit_right_of_mul_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L R : Matrix ι ι ℝ} (hLR : IsUnit (L * R)) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det] at hLR ⊢
  rw [Matrix.det_mul] at hLR
  exact isUnit_of_mul_isUnit_right hLR

private lemma inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L R : Matrix ι ι ℝ} (hLR : L * R = 1) : L⁻¹ = R := by
  have hU : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr
    (by
      rw [isUnit_iff_exists_inv]
      exact ⟨R.det, by rw [← Matrix.det_mul, hLR, Matrix.det_one]⟩)
  calc
    L⁻¹ = L⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = L⁻¹ * (L * R) := by rw [hLR]
    _ = (L⁻¹ * L) * R := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * R := by rw [inv_mul_of_isUnit hU]
    _ = R := Matrix.one_mul _

end Helpers

/-! ### 1. Lifted horizon matrices (`Section 3.2`) -/

section LiftedHorizon

variable {T n_x n_u n_y : ℕ}

/-- Block downshift matrix $Z \in \mathbb{R}^{(T + 1)n \times (T + 1)n}$ with identity blocks on the
first sub-diagonal ($t = \tau + 1$) and zeros elsewhere (`Section 3.2`). -/
@[expose] def blockDownshift (T n : ℕ) :
    Matrix (Fin (T + 1) × Fin n) (Fin (T + 1) × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0

lemma blockDownshift_def (T n : ℕ) :
    blockDownshift T n =
      Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

@[simp, grind =]
lemma blockDownshift_apply (T n : ℕ) (p q : Fin (T + 1) × Fin n) :
    blockDownshift T n p q = if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

/-- `blockDownshift T n` is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_blockDownshift (T n : ℕ) :
    (blockDownshift T n).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  have hval : t.val ≤ τ.val := Fin.le_def.mp hle
  have hne : t.val ≠ τ.val + 1 := by omega
  simp [hne]

/-- `blockDownshift T n` is block lower triangular. -/
theorem isBlockLowerTriangular_blockDownshift (T n : ℕ) :
    (blockDownshift T n).IsBlockLowerTriangular :=
  (isStrictBlockLowerTriangular_blockDownshift T n).isBlockLowerTriangular

private lemma blockDownshift_mulVec_zero {n : ℕ} (x : Fin (T + 1) → Fin n → ℝ) (i : Fin n) :
    (blockDownshift T n *ᵥ stackVec x) (0, i) = 0 := by
  simp only [mulVec, dotProduct, blockDownshift_apply, stackVec_apply, Fin.val_zero,
    Nat.zero_ne_add_one, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private lemma blockDownshift_mulVec_succ {n : ℕ} (x : Fin (T + 1) → Fin n → ℝ)
    (t : Fin T) (i : Fin n) :
    (blockDownshift T n *ᵥ stackVec x) (t.succ, i) = x t.castSucc i := by
  simp only [mulVec, dotProduct, blockDownshift_apply, stackVec_apply, Fintype.sum_prod_type,
    Fin.val_succ, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single t.castSucc]
  · simp [Fin.val_castSucc]
  · intro τ _ hτ
    have hval : t.val ≠ τ.val := fun h ↦
      hτ (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
    simp [hval]
  · intro ht
    exact False.elim (ht (Finset.mem_univ _))

/-- Lifted state-transition matrix $\mathcal{A} = \mathrm{blkdiag}(A_0, \dots, A_{T-1}, 0)$
(`Section 3.2`). -/
@[expose] def LtvPlant.liftedA (sys : LtvPlant T n_x n_u n_y) :
    Matrix (Fin (T + 1) × Fin n_x) (Fin (T + 1) × Fin n_x) ℝ :=
  Matrix.blockDiagMatrixSeq (Fin.snoc sys.A 0)

lemma LtvPlant.liftedA_def (sys : LtvPlant T n_x n_u n_y) :
    sys.liftedA = Matrix.blockDiagMatrixSeq (Fin.snoc sys.A 0) :=
  rfl

@[simp, grind =]
lemma LtvPlant.liftedA_apply (sys : LtvPlant T n_x n_u n_y)
    (p q : Fin (T + 1) × Fin n_x) :
    sys.liftedA p q =
      if p.1 = q.1 then
        (Fin.snoc (α := fun _ ↦ Matrix (Fin n_x) (Fin n_x) ℝ) sys.A 0 p.1) p.2 q.2
      else 0 :=
  rfl

/-- Lifted input matrix $\mathcal{B} = \mathrm{blkdiag}(B_0, \dots, B_{T-1}, 0)$
(`Section 3.2`). -/
@[expose] def LtvPlant.liftedB (sys : LtvPlant T n_x n_u n_y) :
    Matrix (Fin (T + 1) × Fin n_x) (Fin (T + 1) × Fin n_u) ℝ :=
  Matrix.blockDiagMatrixSeq (Fin.snoc sys.B 0)

lemma LtvPlant.liftedB_def (sys : LtvPlant T n_x n_u n_y) :
    sys.liftedB = Matrix.blockDiagMatrixSeq (Fin.snoc sys.B 0) :=
  rfl

@[simp, grind =]
lemma LtvPlant.liftedB_apply (sys : LtvPlant T n_x n_u n_y)
    (p : Fin (T + 1) × Fin n_x) (q : Fin (T + 1) × Fin n_u) :
    sys.liftedB p q =
      if p.1 = q.1 then
        (Fin.snoc (α := fun _ ↦ Matrix (Fin n_x) (Fin n_u) ℝ) sys.B 0 p.1) p.2 q.2
      else 0 :=
  rfl

/-- Lifted output matrix $\mathcal{C} = \mathrm{blkdiag}(C_0, \dots, C_T)$
(`Section 3.2`). -/
@[expose] def LtvPlant.liftedC (sys : LtvPlant T n_x n_u n_y) :
    Matrix (Fin (T + 1) × Fin n_y) (Fin (T + 1) × Fin n_x) ℝ :=
  Matrix.blockDiagMatrixSeq sys.C

lemma LtvPlant.liftedC_def (sys : LtvPlant T n_x n_u n_y) :
    sys.liftedC = Matrix.blockDiagMatrixSeq sys.C :=
  rfl

@[simp, grind =]
lemma LtvPlant.liftedC_apply (sys : LtvPlant T n_x n_u n_y)
    (p : Fin (T + 1) × Fin n_y) (q : Fin (T + 1) × Fin n_x) :
    sys.liftedC p q = if p.1 = q.1 then sys.C p.1 p.2 q.2 else 0 :=
  rfl

/-- `sys.liftedA` is block lower triangular. -/
theorem LtvPlant.isBlockLowerTriangular_liftedA (sys : LtvPlant T n_x n_u n_y) :
    sys.liftedA.IsBlockLowerTriangular :=
  isBlockLowerTriangular_blockDiagMatrixSeq _

/-- `sys.liftedB` is block lower triangular. -/
theorem LtvPlant.isBlockLowerTriangular_liftedB (sys : LtvPlant T n_x n_u n_y) :
    sys.liftedB.IsBlockLowerTriangular :=
  isBlockLowerTriangular_blockDiagMatrixSeq _

/-- `sys.liftedC` is block lower triangular. -/
theorem LtvPlant.isBlockLowerTriangular_liftedC (sys : LtvPlant T n_x n_u n_y) :
    sys.liftedC.IsBlockLowerTriangular :=
  isBlockLowerTriangular_blockDiagMatrixSeq _

/-- `blockDownshift T n_x * sys.liftedA` is strictly block lower triangular. -/
theorem LtvPlant.isStrictBlockLowerTriangular_blockDownshift_mul_liftedA
    (sys : LtvPlant T n_x n_u n_y) :
    (blockDownshift T n_x * sys.liftedA).IsStrictBlockLowerTriangular :=
  (isStrictBlockLowerTriangular_blockDownshift T n_x).mul_left sys.isBlockLowerTriangular_liftedA

/-- `blockDownshift T n_x * sys.liftedB` is strictly block lower triangular. -/
theorem LtvPlant.isStrictBlockLowerTriangular_blockDownshift_mul_liftedB
    (sys : LtvPlant T n_x n_u n_y) :
    (blockDownshift T n_x * sys.liftedB).IsStrictBlockLowerTriangular :=
  (isStrictBlockLowerTriangular_blockDownshift T n_x).mul_left sys.isBlockLowerTriangular_liftedB

/-- Stacked initial state and process noise vector
$\mathbf{w} = [x_0^\top, w_0^\top, \dots, w_{T-1}^\top]^\top$ (`Section 3.2`). -/
@[expose] def stackInitialAndNoise (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) :
    Fin (T + 1) × Fin n_x → ℝ :=
  stackVec (Fin.cons x₀ w)

lemma stackInitialAndNoise_def (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) :
    stackInitialAndNoise x₀ w = stackVec (Fin.cons x₀ w) :=
  rfl

@[simp, grind =]
lemma stackInitialAndNoise_apply (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (p : Fin (T + 1) × Fin n_x) :
    stackInitialAndNoise x₀ w p =
      (Fin.cons (α := fun _ ↦ Fin n_x → ℝ) x₀ w p.1) p.2 :=
  rfl

lemma stackInitialAndNoise_zero (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (i : Fin n_x) :
    stackInitialAndNoise x₀ w (0, i) = x₀ i :=
  rfl

lemma stackInitialAndNoise_succ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (t : Fin T) (i : Fin n_x) :
    stackInitialAndNoise x₀ w (t.succ, i) = w t i :=
  rfl

/-- Equivalence between open-loop time-domain dynamics `\eqref{eq:dynamics}` and the lifted
equations $\mathbf{x} = Z\mathcal{A}\mathbf{x} + Z\mathcal{B}\mathbf{u} + \mathbf{w}$ and
$\mathbf{y} = \mathcal{C}\mathbf{x} + \mathbf{v}$ (`Section 3.2`). -/
theorem LtvPlant.isDynamicsTrajectory_iff_lifted (sys : LtvPlant T n_x n_u n_y)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    (x : Fin (T + 1) → Fin n_x → ℝ) (y : Fin (T + 1) → Fin n_y → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ) :
    sys.IsDynamicsTrajectory x₀ w v x y u ↔
      stackVec x =
        (blockDownshift T n_x * sys.liftedA) *ᵥ stackVec x +
          (blockDownshift T n_x * sys.liftedB) *ᵥ stackVec u +
          stackInitialAndNoise x₀ w ∧
      stackVec y = sys.liftedC *ᵥ stackVec x + stackVec v := by
  have hA : (blockDownshift T n_x * sys.liftedA) *ᵥ stackVec x =
      blockDownshift T n_x *ᵥ stackVec fun t ↦
        (Fin.snoc (α := fun _ ↦ Matrix (Fin n_x) (Fin n_x) ℝ) sys.A 0 t) *ᵥ x t := by
    rw [← mulVec_mulVec, LtvPlant.liftedA_def, blockDiagMatrixSeq_mulVec_stackVec]
  have hB : (blockDownshift T n_x * sys.liftedB) *ᵥ stackVec u =
      blockDownshift T n_x *ᵥ stackVec fun t ↦
        (Fin.snoc (α := fun _ ↦ Matrix (Fin n_x) (Fin n_u) ℝ) sys.B 0 t) *ᵥ u t := by
    rw [← mulVec_mulVec, LtvPlant.liftedB_def, blockDiagMatrixSeq_mulVec_stackVec]
  have hC : sys.liftedC *ᵥ stackVec x = stackVec fun t ↦ sys.C t *ᵥ x t := by
    rw [LtvPlant.liftedC_def, blockDiagMatrixSeq_mulVec_stackVec]
  rw [LtvPlant.isDynamicsTrajectory_def, hA, hB, hC]
  constructor
  · rintro ⟨hx0, hstep, hy⟩
    refine ⟨?_, ?_⟩
    · ext ⟨t, i⟩
      refine Fin.cases ?_ (fun s ↦ ?_) t
      · simp [blockDownshift_mulVec_zero, hx0]
      · simp [blockDownshift_mulVec_succ, hstep s]
    · ext ⟨t, j⟩
      simp [hy t]
  · rintro ⟨hx, hy⟩
    refine ⟨?_, fun s ↦ ?_, fun t ↦ ?_⟩
    · ext i
      simpa [blockDownshift_mulVec_zero] using congrFun hx (0, i)
    · ext i
      simpa [blockDownshift_mulVec_succ] using congrFun hx (s.succ, i)
    · ext j
      simpa using congrFun hy (t, j)

end LiftedHorizon

/-! ### 2. System responses and Proposition 1 (`thm:slp`, `\eqref{eq:SLP}`) -/

section SystemResponse

variable {T n_x n_u n_y : ℕ}

/-- Finite-horizon output-feedback system response
$\mathbf{\Phi} = \begin{bmatrix} \mathbf{\Phi}_{xx} & \mathbf{\Phi}_{xy} \\
\mathbf{\Phi}_{ux} & \mathbf{\Phi}_{uy} \end{bmatrix}$ (`\eqref{eq:system_response}`). -/
@[ext]
structure SystemResponse (T n_x n_u n_y : ℕ) where
  /-- Disturbance-to-state response $\mathbf{\Phi}_{xx}$. -/
  xx : Matrix (Fin (T + 1) × Fin n_x) (Fin (T + 1) × Fin n_x) ℝ
  /-- Measurement-noise-to-state response $\mathbf{\Phi}_{xy}$. -/
  xy : Matrix (Fin (T + 1) × Fin n_x) (Fin (T + 1) × Fin n_y) ℝ
  /-- Disturbance-to-input response $\mathbf{\Phi}_{ux}$. -/
  ux : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_x) ℝ
  /-- Measurement-noise-to-input response $\mathbf{\Phi}_{uy}$. -/
  uy : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ

/-- Causality condition requiring all four blocks of `Φ` to be block lower triangular. -/
@[expose] def SystemResponse.IsBlockLowerTriangular (Φ : SystemResponse T n_x n_u n_y) : Prop :=
  Φ.xx.IsBlockLowerTriangular ∧ Φ.xy.IsBlockLowerTriangular ∧
    Φ.ux.IsBlockLowerTriangular ∧ Φ.uy.IsBlockLowerTriangular

lemma SystemResponse.isBlockLowerTriangular_def (Φ : SystemResponse T n_x n_u n_y) :
    Φ.IsBlockLowerTriangular =
      (Φ.xx.IsBlockLowerTriangular ∧ Φ.xy.IsBlockLowerTriangular ∧
        Φ.ux.IsBlockLowerTriangular ∧ Φ.uy.IsBlockLowerTriangular) :=
  rfl

@[simp, grind =]
lemma SystemResponse.isBlockLowerTriangular_iff {Φ : SystemResponse T n_x n_u n_y} :
    Φ.IsBlockLowerTriangular ↔
      Φ.xx.IsBlockLowerTriangular ∧ Φ.xy.IsBlockLowerTriangular ∧
        Φ.ux.IsBlockLowerTriangular ∧ Φ.uy.IsBlockLowerTriangular :=
  Iff.rfl

/-- System-level achievability constraints `\eqref{eq:SLP}`:
$[I - Z\mathcal{A},\; -Z\mathcal{B}]\mathbf{\Phi} = [I,\; 0]$ and
$\mathbf{\Phi}\begin{bmatrix} I - Z\mathcal{A} \\ -\mathcal{C} \end{bmatrix} =
\begin{bmatrix} I \\ 0 \end{bmatrix}$. -/
@[expose] def SystemResponse.SatisfiesSLP (sys : LtvPlant T n_x n_u n_y)
    (Φ : SystemResponse T n_x n_u n_y) : Prop :=
  (1 - blockDownshift T n_x * sys.liftedA) * Φ.xx -
      (blockDownshift T n_x * sys.liftedB) * Φ.ux = 1 ∧
    (1 - blockDownshift T n_x * sys.liftedA) * Φ.xy -
      (blockDownshift T n_x * sys.liftedB) * Φ.uy = 0 ∧
    Φ.xx * (1 - blockDownshift T n_x * sys.liftedA) - Φ.xy * sys.liftedC = 1 ∧
    Φ.ux * (1 - blockDownshift T n_x * sys.liftedA) - Φ.uy * sys.liftedC = 0

lemma SystemResponse.satisfiesSLP_def (sys : LtvPlant T n_x n_u n_y)
    (Φ : SystemResponse T n_x n_u n_y) :
    Φ.SatisfiesSLP sys =
      ((1 - blockDownshift T n_x * sys.liftedA) * Φ.xx -
          (blockDownshift T n_x * sys.liftedB) * Φ.ux = 1 ∧
        (1 - blockDownshift T n_x * sys.liftedA) * Φ.xy -
          (blockDownshift T n_x * sys.liftedB) * Φ.uy = 0 ∧
        Φ.xx * (1 - blockDownshift T n_x * sys.liftedA) - Φ.xy * sys.liftedC = 1 ∧
        Φ.ux * (1 - blockDownshift T n_x * sys.liftedA) - Φ.uy * sys.liftedC = 0) :=
  rfl

@[simp, grind =]
lemma SystemResponse.satisfiesSLP_iff {sys : LtvPlant T n_x n_u n_y}
    {Φ : SystemResponse T n_x n_u n_y} :
    Φ.SatisfiesSLP sys ↔
      (1 - blockDownshift T n_x * sys.liftedA) * Φ.xx -
          (blockDownshift T n_x * sys.liftedB) * Φ.ux = 1 ∧
        (1 - blockDownshift T n_x * sys.liftedA) * Φ.xy -
          (blockDownshift T n_x * sys.liftedB) * Φ.uy = 0 ∧
        Φ.xx * (1 - blockDownshift T n_x * sys.liftedA) - Φ.xy * sys.liftedC = 1 ∧
        Φ.ux * (1 - blockDownshift T n_x * sys.liftedA) - Φ.uy * sys.liftedC = 0 :=
  Iff.rfl

/-- Closed-loop system response `\eqref{eq:system_response}` induced by a feedback controller
`K`. -/
@[expose] noncomputable def LtvPlant.systemResponseOfController (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    SystemResponse T n_x n_u n_y where
  xx := (1 - blockDownshift T n_x * sys.liftedA -
    blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹
  xy := (1 - blockDownshift T n_x * sys.liftedA -
    blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹ *
    (blockDownshift T n_x * sys.liftedB * K)
  ux := K * sys.liftedC * (1 - blockDownshift T n_x * sys.liftedA -
    blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹
  uy := K + K * sys.liftedC * (1 - blockDownshift T n_x * sys.liftedA -
    blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹ *
    (blockDownshift T n_x * sys.liftedB * K)

lemma LtvPlant.systemResponseOfController_def (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    sys.systemResponseOfController K =
      { xx := (1 - blockDownshift T n_x * sys.liftedA -
          blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹,
        xy := (1 - blockDownshift T n_x * sys.liftedA -
          blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹ *
          (blockDownshift T n_x * sys.liftedB * K),
        ux := K * sys.liftedC * (1 - blockDownshift T n_x * sys.liftedA -
          blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹,
        uy := K + K * sys.liftedC * (1 - blockDownshift T n_x * sys.liftedA -
          blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹ *
          (blockDownshift T n_x * sys.liftedB * K) } :=
  rfl

@[simp, grind =]
lemma LtvPlant.systemResponseOfController_xx (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (sys.systemResponseOfController K).xx =
      (1 - blockDownshift T n_x * sys.liftedA -
        blockDownshift T n_x * sys.liftedB * K * sys.liftedC)⁻¹ :=
  rfl

@[simp, grind =]
lemma LtvPlant.systemResponseOfController_xy (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (sys.systemResponseOfController K).xy =
      (sys.systemResponseOfController K).xx * (blockDownshift T n_x * sys.liftedB * K) :=
  rfl

@[simp, grind =]
lemma LtvPlant.systemResponseOfController_ux (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (sys.systemResponseOfController K).ux =
      K * sys.liftedC * (sys.systemResponseOfController K).xx :=
  rfl

@[simp, grind =]
lemma LtvPlant.systemResponseOfController_uy (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (sys.systemResponseOfController K).uy =
      K + K * sys.liftedC * (sys.systemResponseOfController K).xx *
        (blockDownshift T n_x * sys.liftedB * K) :=
  rfl

/-- Output-feedback gain matrix $\mathbf{K} = \mathbf{\Phi}_{uy} - \mathbf{\Phi}_{ux}
\mathbf{\Phi}_{xx}^{-1} \mathbf{\Phi}_{xy}$ recovered from a system response
(`Proposition \ref{thm:slp}`). -/
@[expose] noncomputable def SystemResponse.controllerOfResponse (Φ : SystemResponse T n_x n_u n_y) :
    Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ :=
  Φ.uy - Φ.ux * Φ.xx⁻¹ * Φ.xy

lemma SystemResponse.controllerOfResponse_def (Φ : SystemResponse T n_x n_u n_y) :
    Φ.controllerOfResponse = Φ.uy - Φ.ux * Φ.xx⁻¹ * Φ.xy :=
  rfl

@[simp, grind =]
lemma SystemResponse.controllerOfResponse_apply (Φ : SystemResponse T n_x n_u n_y) :
    Φ.controllerOfResponse = Φ.uy - Φ.ux * Φ.xx⁻¹ * Φ.xy :=
  rfl

private lemma isStrictBlockLowerTriangular_closedLoopLoop (sys : LtvPlant T n_x n_u n_y)
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    (blockDownshift T n_x * sys.liftedA +
      blockDownshift T n_x * sys.liftedB * K * sys.liftedC).IsStrictBlockLowerTriangular :=
  Matrix.IsStrictBlockLowerTriangular.add
    sys.isStrictBlockLowerTriangular_blockDownshift_mul_liftedA
    (Matrix.IsStrictBlockLowerTriangular.mul_left
      (Matrix.IsStrictBlockLowerTriangular.mul_left
        sys.isStrictBlockLowerTriangular_blockDownshift_mul_liftedB hK)
      sys.isBlockLowerTriangular_liftedC)

private lemma isUnit_closedLoopResolvent (sys : LtvPlant T n_x n_u n_y)
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    IsUnit (1 - blockDownshift T n_x * sys.liftedA -
      blockDownshift T n_x * sys.liftedB * K * sys.liftedC) := by
  rw [sub_sub]
  exact (isStrictBlockLowerTriangular_closedLoopLoop sys hK).isUnit_one_sub

/-- **Proposition 1, Part 1 (`Proposition \ref{thm:slp}`)**: for any block-lower-triangular
controller `K`, `Φ := sys.systemResponseOfController K` is block lower triangular, satisfies
`\eqref{eq:SLP}`, and realizes the closed-loop state and control trajectories. -/
theorem LtvPlant.proposition_slp_part1 (sys : LtvPlant T n_x n_u n_y)
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    let Φ := sys.systemResponseOfController K
    Φ.IsBlockLowerTriangular ∧
      Φ.SatisfiesSLP sys ∧
      ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ),
        stackVec (sys.closedLoopState K x₀ w v) =
          Φ.xx *ᵥ stackInitialAndNoise x₀ w + Φ.xy *ᵥ stackVec v ∧
        stackVec (sys.closedLoopInput K x₀ w v) =
          Φ.ux *ᵥ stackInitialAndNoise x₀ w + Φ.uy *ᵥ stackVec v := by
  intro Φ
  set Z := blockDownshift T n_x
  set A := sys.liftedA
  set B := sys.liftedB
  set C := sys.liftedC
  set M := 1 - Z * A - Z * B * K * C
  have hM_unit : IsUnit M := isUnit_closedLoopResolvent sys hK
  have hM_left : M * Φ.xx = 1 := mul_inv_of_isUnit hM_unit
  have hM_right : Φ.xx * M = 1 := inv_mul_of_isUnit hM_unit
  have hxx_blt : Φ.xx.IsBlockLowerTriangular := by
    have hsub : M = 1 - (Z * A + Z * B * K * C) := by simp only [M, sub_sub]
    rw [systemResponseOfController_xx]
    change M⁻¹.IsBlockLowerTriangular
    rw [hsub]
    exact (isStrictBlockLowerTriangular_closedLoopLoop sys hK).isBlockLowerTriangular_one_sub_inv
  have hZBK_blt : (Z * B * K).IsBlockLowerTriangular :=
    (sys.isStrictBlockLowerTriangular_blockDownshift_mul_liftedB.isBlockLowerTriangular).mul hK
  have hxy_blt : Φ.xy.IsBlockLowerTriangular := hxx_blt.mul hZBK_blt
  have hux_blt : Φ.ux.IsBlockLowerTriangular :=
    (hK.mul sys.isBlockLowerTriangular_liftedC).mul hxx_blt
  have huy_blt : Φ.uy.IsBlockLowerTriangular := hK.add (hux_blt.mul hZBK_blt)
  have hslp1 : (1 - Z * A) * Φ.xx - (Z * B) * Φ.ux = 1 := by
    calc
      (1 - Z * A) * Φ.xx - (Z * B) * (K * C * Φ.xx)
        = (1 - Z * A - Z * B * K * C) * Φ.xx := by
            simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = 1 := hM_left
  have hslp2 : (1 - Z * A) * Φ.xy - (Z * B) * Φ.uy = 0 := by
    have hstep : (1 - Z * A) * (Φ.xx * (Z * B * K)) -
        (Z * B) * (K + K * C * Φ.xx * (Z * B * K)) =
        ((1 - Z * A) * Φ.xx - (Z * B) * (K * C * Φ.xx)) * (Z * B * K) - Z * B * K := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    change (1 - Z * A) * (Φ.xx * (Z * B * K)) -
        (Z * B) * (K + K * C * Φ.xx * (Z * B * K)) = 0
    rw [hstep, ← LtvPlant.systemResponseOfController_ux, hslp1, Matrix.one_mul, sub_self]
  have hslp3 : Φ.xx * (1 - Z * A) - Φ.xy * C = 1 := by
    calc
      Φ.xx * (1 - Z * A) - (Φ.xx * (Z * B * K)) * C
        = Φ.xx * (1 - Z * A - Z * B * K * C) := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 1 := hM_right
  have hslp4 : Φ.ux * (1 - Z * A) - Φ.uy * C = 0 := by
    have hstep : (K * C * Φ.xx) * (1 - Z * A) -
        (K + K * C * Φ.xx * (Z * B * K)) * C =
        (K * C) * (Φ.xx * (1 - Z * A) - (Φ.xx * (Z * B * K)) * C) - K * C := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    change (K * C * Φ.xx) * (1 - Z * A) -
        (K + K * C * Φ.xx * (Z * B * K)) * C = 0
    rw [hstep, ← LtvPlant.systemResponseOfController_xy, hslp3, Matrix.mul_one, sub_self]
  refine ⟨⟨hxx_blt, hxy_blt, hux_blt, huy_blt⟩, ⟨hslp1, hslp2, hslp3, hslp4⟩, ?_⟩
  intro x₀ w v
  have hspec := sys.closedLoop_spec hK x₀ w v
  have hdyn := (sys.isDynamicsTrajectory_iff_lifted x₀ w v _ _ _).mp hspec.1
  have hu_eq : stackVec (sys.closedLoopInput K x₀ w v) =
      (K * C) *ᵥ stackVec (sys.closedLoopState K x₀ w v) + K *ᵥ stackVec v := by
    rw [hspec.2, stackVec_linearControlInput, hdyn.2, mulVec_add, mulVec_mulVec]
  have hMx : M *ᵥ stackVec (sys.closedLoopState K x₀ w v) =
      stackInitialAndNoise x₀ w + (Z * B * K) *ᵥ stackVec v := by
    have hx_sub : stackVec (sys.closedLoopState K x₀ w v) -
        (Z * A) *ᵥ stackVec (sys.closedLoopState K x₀ w v) -
        (Z * B) *ᵥ stackVec (sys.closedLoopInput K x₀ w v) =
        stackInitialAndNoise x₀ w := by
      nth_rw 1 [hdyn.1]
      abel
    calc
      M *ᵥ stackVec (sys.closedLoopState K x₀ w v)
        = stackVec (sys.closedLoopState K x₀ w v) -
            (Z * A) *ᵥ stackVec (sys.closedLoopState K x₀ w v) -
            (Z * B * K * C) *ᵥ stackVec (sys.closedLoopState K x₀ w v) := by
              simp only [M, sub_mulVec, one_mulVec]
      _ = (stackVec (sys.closedLoopState K x₀ w v) -
            (Z * A) *ᵥ stackVec (sys.closedLoopState K x₀ w v) -
            (Z * B) *ᵥ ((K * C) *ᵥ stackVec (sys.closedLoopState K x₀ w v) + K *ᵥ stackVec v)) +
            (Z * B * K) *ᵥ stackVec v := by
              simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
              abel
      _ = stackInitialAndNoise x₀ w + (Z * B * K) *ᵥ stackVec v := by
              rw [← hu_eq, hx_sub]
  have hx_sol : stackVec (sys.closedLoopState K x₀ w v) =
      Φ.xx *ᵥ stackInitialAndNoise x₀ w + Φ.xy *ᵥ stackVec v := by
    calc
      stackVec (sys.closedLoopState K x₀ w v)
        = (Φ.xx * M) *ᵥ stackVec (sys.closedLoopState K x₀ w v) := by
            rw [hM_right, one_mulVec]
      _ = Φ.xx *ᵥ (stackInitialAndNoise x₀ w + (Z * B * K) *ᵥ stackVec v) := by
            rw [← mulVec_mulVec, hMx]
      _ = Φ.xx *ᵥ stackInitialAndNoise x₀ w + Φ.xy *ᵥ stackVec v := by
            rw [mulVec_add, mulVec_mulVec, LtvPlant.systemResponseOfController_xy]
  refine ⟨hx_sol, ?_⟩
  rw [hu_eq, hx_sol, mulVec_add, mulVec_mulVec, LtvPlant.systemResponseOfController_xy,
    ← LtvPlant.systemResponseOfController_ux, LtvPlant.systemResponseOfController_uy,
    add_mulVec, mulVec_mulVec]
  dsimp only [Φ, Z, C, B]
  simp only [Matrix.mul_assoc]
  abel

/-- **Proposition 1, Part 2 (`Proposition \ref{thm:slp}`)**: for any block-lower-triangular
system response `Φ` satisfying `\eqref{eq:SLP}`, `Φ.xx` is invertible, `K :=
Φ.controllerOfResponse` is block lower triangular, `sys.systemResponseOfController K = Φ`, and `K`
achieves the closed-loop response `Φ`. -/
theorem LtvPlant.proposition_slp_part2 (sys : LtvPlant T n_x n_u n_y)
    {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys) :
    let K := Φ.controllerOfResponse
    IsUnit Φ.xx ∧
      K.IsBlockLowerTriangular ∧
      sys.systemResponseOfController K = Φ ∧
      ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ),
        stackVec (sys.closedLoopState K x₀ w v) =
          Φ.xx *ᵥ stackInitialAndNoise x₀ w + Φ.xy *ᵥ stackVec v ∧
        stackVec (sys.closedLoopInput K x₀ w v) =
          Φ.ux *ᵥ stackInitialAndNoise x₀ w + Φ.uy *ᵥ stackVec v := by
  intro K
  set Z := blockDownshift T n_x
  set A := sys.liftedA
  set B := sys.liftedB
  set C := sys.liftedC
  rcases hΦ with ⟨hxx_blt, hxy_blt, hux_blt, huy_blt⟩
  rcases hslp with ⟨hslp1, hslp2, hslp3, hslp4⟩
  have hZBx_strict : ((Z * B) * Φ.ux).IsStrictBlockLowerTriangular :=
    Matrix.IsStrictBlockLowerTriangular.mul_left
      sys.isStrictBlockLowerTriangular_blockDownshift_mul_liftedB hux_blt
  have h1ZBx_unit : IsUnit (1 + (Z * B) * Φ.ux) := hZBx_strict.isUnit_one_add
  have h1ZA_xx : (1 - Z * A) * Φ.xx = 1 + (Z * B) * Φ.ux := by
    dsimp only [Z, A, B]
    exact eq_add_of_sub_eq hslp1
  have hxx_unit : IsUnit Φ.xx :=
    isUnit_right_of_mul_isUnit (h1ZA_xx.symm ▸ h1ZBx_unit)
  have hxx_mul_inv : Φ.xx * Φ.xx⁻¹ = 1 := mul_inv_of_isUnit hxx_unit
  have hxx_inv_mul : Φ.xx⁻¹ * Φ.xx = 1 := inv_mul_of_isUnit hxx_unit
  have hxx_inv_eq : Φ.xx⁻¹ = (1 + (Z * B) * Φ.ux)⁻¹ * (1 - Z * A) := by
    calc
      Φ.xx⁻¹ = ((1 + (Z * B) * Φ.ux)⁻¹ * (1 + (Z * B) * Φ.ux)) * Φ.xx⁻¹ := by
            rw [inv_mul_of_isUnit h1ZBx_unit, Matrix.one_mul]
      _ = (1 + (Z * B) * Φ.ux)⁻¹ * ((1 - Z * A) * Φ.xx) * Φ.xx⁻¹ := by rw [← h1ZA_xx]
      _ = (1 + (Z * B) * Φ.ux)⁻¹ * (1 - Z * A) := by
            simp only [Matrix.mul_assoc, hxx_mul_inv, Matrix.mul_one]
  have h1ZA_blt : (1 - Z * A).IsBlockLowerTriangular :=
    isBlockLowerTriangular_one.add
      sys.isStrictBlockLowerTriangular_blockDownshift_mul_liftedA.isBlockLowerTriangular.neg
  have hxx_inv_blt : Φ.xx⁻¹.IsBlockLowerTriangular := by
    rw [hxx_inv_eq]
    exact hZBx_strict.isBlockLowerTriangular_one_add_inv.mul h1ZA_blt
  have hK_blt : K.IsBlockLowerTriangular :=
    huy_blt.add ((hux_blt.mul hxx_inv_blt).mul hxy_blt).neg
  have hux_inv_eq : Φ.ux * Φ.xx⁻¹ = K * C := by
    have h1 : Φ.xx * (1 - Z * A) = 1 + Φ.xy * C := by
      dsimp only [Z, A, C]
      exact eq_add_of_sub_eq hslp3
    have h2 : Φ.ux * (1 - Z * A) = Φ.uy * C := sub_eq_zero.mp hslp4
    have h3 : 1 - Z * A = Φ.xx⁻¹ + Φ.xx⁻¹ * Φ.xy * C := by
      calc
        1 - Z * A = (Φ.xx⁻¹ * Φ.xx) * (1 - Z * A) := by rw [hxx_inv_mul, Matrix.one_mul]
        _ = Φ.xx⁻¹ * (1 + Φ.xy * C) := by rw [Matrix.mul_assoc, h1]
        _ = Φ.xx⁻¹ + Φ.xx⁻¹ * Φ.xy * C := by
              rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    have h4 : Φ.ux * Φ.xx⁻¹ + Φ.ux * Φ.xx⁻¹ * Φ.xy * C = Φ.uy * C := by
      calc
        Φ.ux * Φ.xx⁻¹ + Φ.ux * Φ.xx⁻¹ * Φ.xy * C
          = Φ.ux * (Φ.xx⁻¹ + Φ.xx⁻¹ * Φ.xy * C) := by
              simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = Φ.uy * C := by rw [← h3, h2]
    calc
      Φ.ux * Φ.xx⁻¹ = (Φ.ux * Φ.xx⁻¹ + Φ.ux * Φ.xx⁻¹ * Φ.xy * C) -
          Φ.ux * Φ.xx⁻¹ * Φ.xy * C := by abel
      _ = K * C := by
            rw [h4]
            simp only [K, SystemResponse.controllerOfResponse, Matrix.sub_mul]
  have hux_rec : Φ.ux = K * C * Φ.xx := by
    calc
      Φ.ux = (Φ.ux * Φ.xx⁻¹) * Φ.xx := by rw [Matrix.mul_assoc, hxx_inv_mul, Matrix.mul_one]
      _ = K * C * Φ.xx := by rw [hux_inv_eq]
  have hinv_xy_eq : Φ.xx⁻¹ * Φ.xy = Z * B * K := by
    have h2 : (1 - Z * A) * Φ.xy = (Z * B) * Φ.uy := sub_eq_zero.mp hslp2
    have h3 : 1 - Z * A = Φ.xx⁻¹ + (Z * B) * Φ.ux * Φ.xx⁻¹ := by
      calc
        1 - Z * A = ((1 - Z * A) * Φ.xx) * Φ.xx⁻¹ := by
              rw [Matrix.mul_assoc, hxx_mul_inv, Matrix.mul_one]
        _ = Φ.xx⁻¹ + (Z * B) * Φ.ux * Φ.xx⁻¹ := by
              rw [h1ZA_xx, Matrix.add_mul, Matrix.one_mul]
    have h4 : Φ.xx⁻¹ * Φ.xy + (Z * B) * (Φ.ux * Φ.xx⁻¹ * Φ.xy) = (Z * B) * Φ.uy := by
      calc
        Φ.xx⁻¹ * Φ.xy + (Z * B) * (Φ.ux * Φ.xx⁻¹ * Φ.xy)
          = (Φ.xx⁻¹ + (Z * B) * Φ.ux * Φ.xx⁻¹) * Φ.xy := by
              simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = (Z * B) * Φ.uy := by rw [← h3, h2]
    calc
      Φ.xx⁻¹ * Φ.xy = (Φ.xx⁻¹ * Φ.xy + (Z * B) * (Φ.ux * Φ.xx⁻¹ * Φ.xy)) -
          (Z * B) * (Φ.ux * Φ.xx⁻¹ * Φ.xy) := by abel
      _ = Z * B * K := by
            rw [h4]
            simp only [K, SystemResponse.controllerOfResponse, Matrix.mul_sub, Matrix.mul_assoc]
  have hxy_rec : Φ.xy = Φ.xx * (Z * B * K) := by
    calc
      Φ.xy = Φ.xx * (Φ.xx⁻¹ * Φ.xy) := by rw [← Matrix.mul_assoc, hxx_mul_inv, Matrix.one_mul]
      _ = Φ.xx * (Z * B * K) := by rw [hinv_xy_eq]
  have hxx_rec : (1 - Z * A - Z * B * K * C)⁻¹ = Φ.xx := by
    refine inv_eq_of_mul_eq_one ?_
    calc
      (1 - Z * A - Z * B * K * C) * Φ.xx
        = (1 - Z * A) * Φ.xx - (Z * B) * (K * C * Φ.xx) := by
            simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hux_rec, hslp1]
  have huy_rec : K + K * C * Φ.xx * (Z * B * K) = Φ.uy := by
    have hterm : K * C * Φ.xx * (Z * B * K) = (Φ.ux * Φ.xx⁻¹) * Φ.xy := by
      rw [← hux_inv_eq, Matrix.mul_assoc, ← hxy_rec]
    calc
      K + K * C * Φ.xx * (Z * B * K)
        = (Φ.uy - Φ.ux * Φ.xx⁻¹ * Φ.xy) + (Φ.ux * Φ.xx⁻¹) * Φ.xy := by
            rw [hterm]
            rfl
      _ = Φ.uy := by abel
  dsimp only [Z, A, B, C] at hxx_rec hxy_rec hux_rec huy_rec
  have hresp : sys.systemResponseOfController K = Φ := by
    refine SystemResponse.ext hxx_rec ?_ ?_ ?_
    · rw [LtvPlant.systemResponseOfController_xy, LtvPlant.systemResponseOfController_xx,
        hxx_rec, ← hxy_rec]
    · rw [LtvPlant.systemResponseOfController_ux, LtvPlant.systemResponseOfController_xx,
        hxx_rec, ← hux_rec]
    · rw [LtvPlant.systemResponseOfController_uy, LtvPlant.systemResponseOfController_xx,
        hxx_rec, huy_rec]
  refine ⟨hxx_unit, hK_blt, hresp, ?_⟩
  have hpart1 := (sys.proposition_slp_part1 hK_blt).2.2
  rw [hresp] at hpart1
  exact hpart1

/-- **Proposition 1 (`Proposition \ref{thm:slp}`)**: complete equivalence between
block-lower-triangular controllers `K` and block-lower-triangular system responses `Φ`
satisfying `\eqref{eq:SLP}`. -/
theorem LtvPlant.proposition_slp (sys : LtvPlant T n_x n_u n_y) :
    (∀ K, K.IsBlockLowerTriangular →
      (sys.systemResponseOfController K).IsBlockLowerTriangular ∧
      (sys.systemResponseOfController K).SatisfiesSLP sys ∧
      (sys.systemResponseOfController K).controllerOfResponse = K) ∧
    (∀ Φ : SystemResponse T n_x n_u n_y,
      Φ.IsBlockLowerTriangular → Φ.SatisfiesSLP sys →
      IsUnit Φ.xx ∧
      Φ.controllerOfResponse.IsBlockLowerTriangular ∧
      sys.systemResponseOfController Φ.controllerOfResponse = Φ) := by
  refine ⟨fun K hK ↦ ?_, fun Φ hΦ hslp ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ := sys.proposition_slp_part1 hK
    set M := 1 - blockDownshift T n_x * sys.liftedA -
      blockDownshift T n_x * sys.liftedB * K * sys.liftedC
    have hM : IsUnit M := isUnit_closedLoopResolvent sys hK
    have hMinv : IsUnit M⁻¹ :=
      ⟨⟨M⁻¹, M, inv_mul_of_isUnit hM, mul_inv_of_isUnit hM⟩, rfl⟩
    have hK_eq : (sys.systemResponseOfController K).controllerOfResponse = K := by
      calc
        (sys.systemResponseOfController K).controllerOfResponse
          = (K + K * sys.liftedC * M⁻¹ * (blockDownshift T n_x * sys.liftedB * K)) -
              K * sys.liftedC * (M⁻¹ * ((M⁻¹)⁻¹ * M⁻¹)) *
                (blockDownshift T n_x * sys.liftedB * K) := by
              simp only [SystemResponse.controllerOfResponse_apply,
                LtvPlant.systemResponseOfController_uy, LtvPlant.systemResponseOfController_ux,
                LtvPlant.systemResponseOfController_xy, LtvPlant.systemResponseOfController_xx, M,
                Matrix.mul_assoc]
        _ = (K + K * sys.liftedC * M⁻¹ * (blockDownshift T n_x * sys.liftedB * K)) -
              K * sys.liftedC * M⁻¹ * (blockDownshift T n_x * sys.liftedB * K) := by
              rw [inv_mul_of_isUnit hMinv, Matrix.mul_one]
        _ = K := by abel
    exact ⟨h1, h2, hK_eq⟩
  · obtain ⟨h1, h2, h3, _⟩ := sys.proposition_slp_part2 hΦ hslp
    exact ⟨h1, h2, h3⟩

end SystemResponse

/-! ### 3. Theorem 2 (`thm:rank_youla`) and Quadratic Invariance (`Remark 4`) -/

section RankYoulaAndQI

variable {T n_x n_u n_y : ℕ}

/-- Factorization $\mathbf{\Phi}_{uy} = (I + \mathbf{\Phi}_{ux} Z \mathcal{B})\mathbf{K}$
(`Theorem \ref{thm:rank_youla}`). -/
theorem LtvPlant.youla_eq_one_add_mul_controller (sys : LtvPlant T n_x n_u n_y)
    {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys) :
    Φ.uy = (1 + Φ.ux * blockDownshift T n_x * sys.liftedB) * Φ.controllerOfResponse := by
  have hresp := (sys.proposition_slp_part2 hΦ hslp).2.2.1
  set K := Φ.controllerOfResponse
  have huy : Φ.uy = K + K * sys.liftedC * Φ.xx * (blockDownshift T n_x * sys.liftedB * K) := by
    rw [← hresp]
    rfl
  have hux : Φ.ux = K * sys.liftedC * Φ.xx := by
    rw [← hresp]
    rfl
  calc
    Φ.uy = K + (K * sys.liftedC * Φ.xx) * (blockDownshift T n_x * sys.liftedB * K) := huy
    _ = (1 + Φ.ux * blockDownshift T n_x * sys.liftedB) * K := by
          rw [← hux]
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- Invertibility of $I + \mathbf{\Phi}_{ux} Z \mathcal{B}$ for block-lower-triangular `Φ`
(`Theorem \ref{thm:rank_youla}`). -/
theorem LtvPlant.isUnit_one_add_ux_mul_blockDownshift_mul_liftedB
    (sys : LtvPlant T n_x n_u n_y) {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) :
    IsUnit (1 + Φ.ux * blockDownshift T n_x * sys.liftedB) := by
  have hux_blt : Φ.ux.IsBlockLowerTriangular := fun t τ i j hlt ↦ hΦ.2.2.1 t τ i j hlt
  have hstrict : (Φ.ux * blockDownshift T n_x * sys.liftedB).IsStrictBlockLowerTriangular :=
    Matrix.IsStrictBlockLowerTriangular.mul_left
      (Matrix.IsStrictBlockLowerTriangular.mul_right hux_blt
        (isStrictBlockLowerTriangular_blockDownshift T n_x))
      sys.isBlockLowerTriangular_liftedB
  exact hstrict.isUnit_one_add

/-- **Theorem 2 (`Theorem \ref{thm:rank_youla}`)**: for any block-lower-triangular system
response `Φ` satisfying `\eqref{eq:SLP}`, the Youla parameter $\mathbf{\Phi}_{uy}$ and the
controller gain $\mathbf{K} = \mathbf{\Phi}_{uy} - \mathbf{\Phi}_{ux}\mathbf{\Phi}_{xx}^{-1}
\mathbf{\Phi}_{xy}$ have the exact same rank. -/
theorem LtvPlant.rank_youla_eq_rank_controller (sys : LtvPlant T n_x n_u n_y)
    {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys) :
    Φ.uy.rank = Φ.controllerOfResponse.rank := by
  rw [sys.youla_eq_one_add_mul_controller hΦ hslp]
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (sys.isUnit_one_add_ux_mul_blockDownshift_mul_liftedB hΦ))

/-- Quadratic invariance (`Remark 4`): a controller constraint set $\Omega$ is quadratically
invariant with respect to $P_{22}$ if $\mathbf{K} P_{22} \mathbf{K} \in \Omega$ for all
$\mathbf{K} \in \Omega$. -/
@[expose] def IsQuadraticallyInvariant {m n : ℕ} (P₂₂ : Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∀ K ∈ Ω, K * P₂₂ * K ∈ Ω

lemma isQuadraticallyInvariant_def {m n : ℕ} (P₂₂ : Matrix (Fin n) (Fin m) ℝ)
    (Ω : Set (Matrix (Fin m) (Fin n) ℝ)) :
    IsQuadraticallyInvariant P₂₂ Ω = ∀ K ∈ Ω, K * P₂₂ * K ∈ Ω :=
  rfl

@[simp, grind =]
lemma isQuadraticallyInvariant_iff {m n : ℕ} {P₂₂ : Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (Matrix (Fin m) (Fin n) ℝ)} :
    IsQuadraticallyInvariant P₂₂ Ω ↔ ∀ K ∈ Ω, K * P₂₂ * K ∈ Ω :=
  Iff.rfl

/-- **Remark 4**: the bounded-rank set $\{\mathbf{K} \mid \mathrm{rank}\mathbf{K} \le r\}$
is quadratically invariant with respect to every plant transfer matrix $P_{22}$. -/
theorem rank_le_isQuadraticallyInvariant {m n : ℕ} (P₂₂ : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) :
    IsQuadraticallyInvariant P₂₂ {K : Matrix (Fin m) (Fin n) ℝ | K.rank ≤ r} := by
  intro K hK
  change (K * P₂₂ * K).rank ≤ r
  exact (Matrix.rank_mul_le_right (K * P₂₂) K).trans hK

/-- **Remark 4**: the exact-rank set $\{\mathbf{K} \mid \mathrm{rank}\mathbf{K} = 1\}$ is
not quadratically invariant in general (e.g., for $P_{22} = 0$ and $\mathbf{K} = I_1$). -/
theorem exists_not_rank_eq_isQuadraticallyInvariant :
    ∃ (P₂₂ : Matrix (Fin 1) (Fin 1) ℝ),
      ¬ IsQuadraticallyInvariant P₂₂ {K : Matrix (Fin 1) (Fin 1) ℝ | K.rank = 1} := by
  refine ⟨0, fun hqi ↦ ?_⟩
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by simp
  have h0 := hqi 1 h1
  simp at h0

end RankYoulaAndQI

/-! ### 4. Polyhedral safety containment (`\eqref{eq:polytope_containment}`) and Corollary 2 -/

section PolytopeContainmentAndCorollary2

variable {T n_x n_u n_y : ℕ}

/-- Truncated response map $\tilde{\mathbf{\Phi}}$ (`\eqref{eq:polytope_containment}`) mapping
$[x_0^\top, w_0^\top, \dots, w_{T-1}^\top, v_0^\top, \dots, v_{T-1}^\top]^\top$ to
$[x_1^\top, \dots, x_T^\top, u_0^\top, \dots, u_{T-1}^\top]^\top$. -/
@[expose] def SystemResponse.truncatedMap (Φ : SystemResponse T n_x n_u n_y) :
    Matrix ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u))
           ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ :=
  Matrix.fromBlocks
    (Φ.xx.submatrix (fun p ↦ (p.1.succ, p.2)) id)
    (Φ.xy.submatrix (fun p ↦ (p.1.succ, p.2)) (fun q ↦ (q.1.castSucc, q.2)))
    (Φ.ux.submatrix (fun p ↦ (p.1.castSucc, p.2)) id)
    (Φ.uy.submatrix (fun p ↦ (p.1.castSucc, p.2)) (fun q ↦ (q.1.castSucc, q.2)))

lemma SystemResponse.truncatedMap_def (Φ : SystemResponse T n_x n_u n_y) :
    Φ.truncatedMap =
      Matrix.fromBlocks
        (Φ.xx.submatrix (fun p ↦ (p.1.succ, p.2)) id)
        (Φ.xy.submatrix (fun p ↦ (p.1.succ, p.2)) (fun q ↦ (q.1.castSucc, q.2)))
        (Φ.ux.submatrix (fun p ↦ (p.1.castSucc, p.2)) id)
        (Φ.uy.submatrix (fun p ↦ (p.1.castSucc, p.2)) (fun q ↦ (q.1.castSucc, q.2))) :=
  rfl

@[simp, grind =]
lemma SystemResponse.truncatedMap_apply (Φ : SystemResponse T n_x n_u n_y)
    (r : (Fin T × Fin n_x) ⊕ (Fin T × Fin n_u))
    (c : (Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) :
    Φ.truncatedMap r c =
      Matrix.fromBlocks
        (Φ.xx.submatrix (fun p ↦ (p.1.succ, p.2)) id)
        (Φ.xy.submatrix (fun p ↦ (p.1.succ, p.2)) (fun q ↦ (q.1.castSucc, q.2)))
        (Φ.ux.submatrix (fun p ↦ (p.1.castSucc, p.2)) id)
        (Φ.uy.submatrix (fun p ↦ (p.1.castSucc, p.2)) (fun q ↦ (q.1.castSucc, q.2))) r c :=
  rfl

/-- Packed disturbance vector $(x_0, w_0, \dots, w_{T-1}, v_0, \dots, v_{T-1}) \in \mathcal{N}$
(`Section 3.2`). -/
@[expose] def packDisturbance (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (v : Fin T → Fin n_y → ℝ) :
    (Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y) → ℝ :=
  Sum.elim (stackInitialAndNoise x₀ w) (stackVec v)

lemma packDisturbance_def (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (v : Fin T → Fin n_y → ℝ) :
    packDisturbance x₀ w v = Sum.elim (stackInitialAndNoise x₀ w) (stackVec v) :=
  rfl

@[simp, grind =]
lemma packDisturbance_apply (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (v : Fin T → Fin n_y → ℝ)
    (c : (Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) :
    packDisturbance x₀ w v c = Sum.elim (stackInitialAndNoise x₀ w) (stackVec v) c :=
  rfl

/-- Packed safety-constrained trajectory vector $(x_1, \dots, x_T, u_0, \dots, u_{T-1}) \in
\mathcal{S}$ (`Section 3.2`). -/
@[expose] def packConstrainedTraj (x : Fin (T + 1) → Fin n_x → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ) :
    (Fin T × Fin n_x) ⊕ (Fin T × Fin n_u) → ℝ :=
  Sum.elim (stackVec fun t : Fin T ↦ x t.succ) (stackVec fun t : Fin T ↦ u t.castSucc)

lemma packConstrainedTraj_def (x : Fin (T + 1) → Fin n_x → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ) :
    packConstrainedTraj x u =
      Sum.elim (stackVec fun t : Fin T ↦ x t.succ) (stackVec fun t : Fin T ↦ u t.castSucc) :=
  rfl

@[simp, grind =]
lemma packConstrainedTraj_apply (x : Fin (T + 1) → Fin n_x → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ)
    (r : (Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) :
    packConstrainedTraj x u r =
      Sum.elim (stackVec fun t : Fin T ↦ x t.succ) (stackVec fun t : Fin T ↦ u t.castSucc) r :=
  rfl

private lemma fromBlocks_mulVec_elim {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) (C : Matrix β γ ℝ) (D : Matrix β δ ℝ)
    (x : γ → ℝ) (y : δ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  ext (i | i) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma isStrictBlockLowerTriangular_xy_of_slp (sys : LtvPlant T n_x n_u n_y)
    {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys) :
    Φ.xy.IsStrictBlockLowerTriangular := by
  obtain ⟨_, hK_blt, hresp, _⟩ := sys.proposition_slp_part2 hΦ hslp
  have hxx_blt :
      (sys.systemResponseOfController Φ.controllerOfResponse).xx.IsBlockLowerTriangular := by
    rw [hresp]
    exact fun t τ i j hlt ↦ hΦ.1 t τ i j hlt
  rw [← hresp]
  exact Matrix.IsStrictBlockLowerTriangular.mul_right hxx_blt
    (Matrix.IsStrictBlockLowerTriangular.mul_left
      sys.isStrictBlockLowerTriangular_blockDownshift_mul_liftedB hK_blt)

private lemma truncatedMap_mulVec_packDisturbance (sys : LtvPlant T n_x n_u n_y)
    {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    Φ.truncatedMap *ᵥ packDisturbance x₀ w (fun t : Fin T ↦ v t.castSucc) =
      packConstrainedTraj
        (sys.closedLoopState Φ.controllerOfResponse x₀ w v)
        (sys.closedLoopInput Φ.controllerOfResponse x₀ w v) := by
  have hxy_strict := isStrictBlockLowerTriangular_xy_of_slp sys hΦ hslp
  have htraj := (sys.proposition_slp_part2 hΦ hslp).2.2.2 x₀ w v
  rw [SystemResponse.truncatedMap_def, packDisturbance_def, fromBlocks_mulVec_elim]
  ext (⟨t, i⟩ | ⟨t, i⟩)
  · simp only [Sum.elim_inl, Pi.add_apply, packConstrainedTraj_apply, stackVec_apply]
    have hx_ti := congrFun htraj.1 (t.succ, i)
    simp only [stackVec_apply, Pi.add_apply] at hx_ti
    rw [hx_ti]
    congr 1
    simp only [mulVec, dotProduct, submatrix_apply, stackVec_apply, Fintype.sum_prod_type]
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin n_y, Φ.xy (t.succ, i) (Fin.last T, j) * v (Fin.last T) j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hxy_strict t.succ (Fin.last T) i j (Fin.le_last _), zero_mul]
    rw [hlast, add_zero]
  · simp only [Sum.elim_inr, Pi.add_apply, packConstrainedTraj_apply, stackVec_apply]
    have hu_ti := congrFun htraj.2 (t.castSucc, i)
    simp only [stackVec_apply, Pi.add_apply] at hu_ti
    rw [hu_ti]
    congr 1
    simp only [mulVec, dotProduct, submatrix_apply, stackVec_apply, Fintype.sum_prod_type]
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin n_y, Φ.uy (t.castSucc, i) (Fin.last T, j) * v (Fin.last T) j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hΦ.2.2.2 t.castSucc (Fin.last T) i j (Fin.castSucc_lt_last t), zero_mul]
    rw [hlast, add_zero]

/-- **Hennet polyhedral containment characterization (`\eqref{eq:polytope_containment}`)**: when
$\mathcal{N} = \{p \mid H_{\mathcal{N}} p \le h_{\mathcal{N}}\}$ is nonempty,
$\tilde{\mathbf{\Phi}}\mathcal{N} \subseteq \mathcal{S} = \{s \mid H_{\mathcal{S}} s \le
h_{\mathcal{S}}\}$ holds if and only if there exists $\Lambda \ge 0$ with
$\Lambda H_{\mathcal{N}} = H_{\mathcal{S}} \tilde{\mathbf{\Phi}}$ and
$\Lambda h_{\mathcal{N}} \le h_{\mathcal{S}}$. -/
theorem slpSafetyMatrixContainment_iff {m_N m_S : ℕ}
    {H_N : Matrix (Fin m_N) ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ}
    {h_N : Fin m_N → ℝ}
    (hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty)
    (H_S : Matrix (Fin m_S) ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) ℝ)
    (h_S : Fin m_S → ℝ)
    (Φ : SystemResponse T n_x n_u n_y) :
    (∀ p ∈ Matrix.matrixPolyhedron H_N h_N,
        Φ.truncatedMap *ᵥ p ∈ Matrix.matrixPolyhedron H_S h_S) ↔
      ∃ Λ : Matrix (Fin m_S) (Fin m_N) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_N = H_S * Φ.truncatedMap ∧ Λ *ᵥ h_N ≤ h_S := by
  have hsub :
      (∀ p ∈ Matrix.matrixPolyhedron H_N h_N,
          Φ.truncatedMap *ᵥ p ∈ Matrix.matrixPolyhedron H_S h_S) ↔
        Matrix.matrixPolyhedron H_N h_N ⊆
          Matrix.matrixPolyhedron (H_S * Φ.truncatedMap) h_S := by
    simp only [Set.subset_def, Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec_mulVec]
  rw [hsub, Matrix.matrixPolyhedron_subset_iff hne (H_S * Φ.truncatedMap) h_S]

/-- Equivalence between time-domain closed-loop safety `IsSafeLinearController` for
$\mathbf{K} = \mathbf{\Phi}_{uy} - \mathbf{\Phi}_{ux}\mathbf{\Phi}_{xx}^{-1}\mathbf{\Phi}_{xy}$
and the linear polyhedral containment certificate `\eqref{eq:polytope_containment}`. -/
theorem isSafeLinearController_iff_polytope_containment
    (sys : LtvPlant T n_x n_u n_y)
    {X : Fin (T + 1) → Set (Fin n_x → ℝ)} {W : Fin T → Set (Fin n_x → ℝ)}
    {V : Fin T → Set (Fin n_y → ℝ)} {U : Fin T → Set (Fin n_u → ℝ)}
    {m_N m_S : ℕ}
    {H_N : Matrix (Fin m_N) ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ}
    {h_N : Fin m_N → ℝ}
    {H_S : Matrix (Fin m_S) ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) ℝ}
    {h_S : Fin m_S → ℝ}
    (hN_rep : ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      (x₀ ∈ X 0 ∧ (∀ t : Fin T, w t ∈ W t) ∧ (∀ t : Fin T, v t ∈ V t)) ↔
        packDisturbance x₀ w v ∈ Matrix.matrixPolyhedron H_N h_N)
    (hS_rep : ∀ (x : Fin (T + 1) → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ),
      ((∀ t : Fin T, x t.succ ∈ X t.succ) ∧ (∀ t : Fin T, u t.castSucc ∈ U t)) ↔
        packConstrainedTraj x u ∈ Matrix.matrixPolyhedron H_S h_S)
    (hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty)
    {Φ : SystemResponse T n_x n_u n_y}
    (hΦ : Φ.IsBlockLowerTriangular) (hslp : Φ.SatisfiesSLP sys) :
    IsSafeLinearController sys X W V U Φ.controllerOfResponse ↔
      ∃ Λ : Matrix (Fin m_S) (Fin m_N) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_N = H_S * Φ.truncatedMap ∧ Λ *ᵥ h_N ≤ h_S := by
  rw [← slpSafetyMatrixContainment_iff hne H_S h_S Φ]
  constructor
  · intro hsafe p hp
    let x₀ : Fin n_x → ℝ := fun i ↦ p (Sum.inl (0, i))
    let w : Fin T → Fin n_x → ℝ := fun t i ↦ p (Sum.inl (t.succ, i))
    let vTrunc : Fin T → Fin n_y → ℝ := fun t j ↦ p (Sum.inr (t, j))
    have hp_eq : packDisturbance x₀ w vTrunc = p := by
      ext (⟨t, i⟩ | ⟨t, j⟩)
      · refine Fin.cases rfl (fun _ ↦ rfl) t
      · rfl
    have hdist : x₀ ∈ X 0 ∧ (∀ t : Fin T, w t ∈ W t) ∧ (∀ t : Fin T, vTrunc t ∈ V t) :=
      (hN_rep x₀ w vTrunc).mpr (hp_eq.symm ▸ hp)
    let v : Fin (T + 1) → Fin n_y → ℝ := Fin.snoc vTrunc 0
    have hv : ∀ t : Fin T, v t.castSucc ∈ V t := fun t ↦ by simpa [v] using hdist.2.2 t
    have hstep := hsafe x₀ w v hdist.1 hdist.2.1 hv
    have hmemS := (hS_rep _ _).mp ⟨fun t ↦ (hstep t).2, fun t ↦ (hstep t).1⟩
    have hv_trunc : (fun t : Fin T ↦ v t.castSucc) = vTrunc := funext fun t ↦ by simp [v]
    rw [← hp_eq, ← hv_trunc, truncatedMap_mulVec_packDisturbance sys hΦ hslp x₀ w v]
    exact hmemS
  · intro hpoly x₀ w v hx0 hw hv
    let vTrunc : Fin T → Fin n_y → ℝ := fun t ↦ v t.castSucc
    have hp : packDisturbance x₀ w vTrunc ∈ Matrix.matrixPolyhedron H_N h_N :=
      (hN_rep x₀ w vTrunc).mp ⟨hx0, hw, hv⟩
    have hmemS : packConstrainedTraj
        (sys.closedLoopState Φ.controllerOfResponse x₀ w v)
        (sys.closedLoopInput Φ.controllerOfResponse x₀ w v) ∈
        Matrix.matrixPolyhedron H_S h_S := by
      rw [← truncatedMap_mulVec_packDisturbance sys hΦ hslp x₀ w v]
      exact hpoly _ hp
    have hboth := (hS_rep _ _).mpr hmemS
    exact fun t ↦ ⟨hboth.2 t, hboth.1 t⟩

/-- **Corollary 2 (`Corollary \ref{thm:min_rank_youla}`)**: explicit forward and backward solution
correspondence between `AdmitsSafeLinearController` and `(Φ, Λ)` via
$\mathbf{K}^* = \mathbf{\Phi}_{uy}^* - \mathbf{\Phi}_{ux}^* (\mathbf{\Phi}_{xx}^*)^{-1}
\mathbf{\Phi}_{xy}^*$. -/
theorem corollary_min_rank_youla
    (sys : LtvPlant T n_x n_u n_y)
    {X : Fin (T + 1) → Set (Fin n_x → ℝ)} {W : Fin T → Set (Fin n_x → ℝ)}
    {V : Fin T → Set (Fin n_y → ℝ)} {U : Fin T → Set (Fin n_u → ℝ)}
    {m_N m_S : ℕ}
    {H_N : Matrix (Fin m_N) ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ}
    {h_N : Fin m_N → ℝ}
    {H_S : Matrix (Fin m_S) ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) ℝ}
    {h_S : Fin m_S → ℝ}
    (hN_rep : ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      (x₀ ∈ X 0 ∧ (∀ t : Fin T, w t ∈ W t) ∧ (∀ t : Fin T, v t ∈ V t)) ↔
        packDisturbance x₀ w v ∈ Matrix.matrixPolyhedron H_N h_N)
    (hS_rep : ∀ (x : Fin (T + 1) → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ),
      ((∀ t : Fin T, x t.succ ∈ X t.succ) ∧ (∀ t : Fin T, u t.castSucc ∈ U t)) ↔
        packConstrainedTraj x u ∈ Matrix.matrixPolyhedron H_S h_S)
    (hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty) :
    (∀ K, AdmitsSafeLinearController sys X W V U K →
      let Φ := sys.systemResponseOfController K
      Φ.IsBlockLowerTriangular ∧ Φ.SatisfiesSLP sys ∧ Φ.controllerOfResponse = K ∧
        Φ.uy.rank = K.rank ∧
        ∃ Λ : Matrix (Fin m_S) (Fin m_N) ℝ,
          (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_N = H_S * Φ.truncatedMap ∧ Λ *ᵥ h_N ≤ h_S) ∧
    (∀ (Φ : SystemResponse T n_x n_u n_y) (Λ : Matrix (Fin m_S) (Fin m_N) ℝ),
      Φ.IsBlockLowerTriangular → Φ.SatisfiesSLP sys →
      (∀ i j, 0 ≤ Λ i j) → Λ * H_N = H_S * Φ.truncatedMap → Λ *ᵥ h_N ≤ h_S →
      AdmitsSafeLinearController sys X W V U Φ.controllerOfResponse ∧
        sys.systemResponseOfController Φ.controllerOfResponse = Φ ∧
        Φ.controllerOfResponse.rank = Φ.uy.rank) := by
  refine ⟨fun K ⟨hK, hsafe⟩ ↦ ?_, fun Φ Λ hΦ hslp hΛ0 hΛH hΛh ↦ ?_⟩
  · obtain ⟨hΦ, hslp, hK_eq⟩ := (sys.proposition_slp).1 K hK
    have hsafe' : IsSafeLinearController sys X W V U
        (sys.systemResponseOfController K).controllerOfResponse := by
      rwa [hK_eq]
    have hcert :=
      (isSafeLinearController_iff_polytope_containment sys hN_rep hS_rep hne hΦ hslp).mp hsafe'
    have hrank : (sys.systemResponseOfController K).uy.rank = K.rank := by
      rw [sys.rank_youla_eq_rank_controller hΦ hslp, hK_eq]
    exact ⟨hΦ, hslp, hK_eq, hrank, hcert⟩
  · obtain ⟨_, hK_blt, hresp, _⟩ := sys.proposition_slp_part2 hΦ hslp
    have hsafe :=
      (isSafeLinearController_iff_polytope_containment sys hN_rep hS_rep hne hΦ hslp).mpr
        ⟨Λ, hΛ0, hΛH, hΛh⟩
    exact ⟨⟨hK_blt, hsafe⟩, hresp, (sys.rank_youla_eq_rank_controller hΦ hslp).symm⟩

/-- **Corollary 2 (`Corollary \ref{thm:min_rank_youla}`, `\eqref{eq:min_rank_phi}`)**: existence
of a safe block-lower-triangular controller `K` of rank `r` is equivalent to existence of a
block-lower-triangular system response `Φ` and nonnegative matrix `Λ` satisfying `\eqref{eq:SLP}`,
`\eqref{eq:polytope_containment}`, and $\mathrm{rank}\mathbf{\Phi}_{uy} = r$. -/
theorem corollary_min_rank_youla_iff
    (sys : LtvPlant T n_x n_u n_y)
    {X : Fin (T + 1) → Set (Fin n_x → ℝ)} {W : Fin T → Set (Fin n_x → ℝ)}
    {V : Fin T → Set (Fin n_y → ℝ)} {U : Fin T → Set (Fin n_u → ℝ)}
    {m_N m_S : ℕ}
    {H_N : Matrix (Fin m_N) ((Fin (T + 1) × Fin n_x) ⊕ (Fin T × Fin n_y)) ℝ}
    {h_N : Fin m_N → ℝ}
    {H_S : Matrix (Fin m_S) ((Fin T × Fin n_x) ⊕ (Fin T × Fin n_u)) ℝ}
    {h_S : Fin m_S → ℝ}
    (hN_rep : ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin T → Fin n_y → ℝ),
      (x₀ ∈ X 0 ∧ (∀ t : Fin T, w t ∈ W t) ∧ (∀ t : Fin T, v t ∈ V t)) ↔
        packDisturbance x₀ w v ∈ Matrix.matrixPolyhedron H_N h_N)
    (hS_rep : ∀ (x : Fin (T + 1) → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ),
      ((∀ t : Fin T, x t.succ ∈ X t.succ) ∧ (∀ t : Fin T, u t.castSucc ∈ U t)) ↔
        packConstrainedTraj x u ∈ Matrix.matrixPolyhedron H_S h_S)
    (hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty)
    (r : ℕ) :
    (∃ K, AdmitsSafeLinearController sys X W V U K ∧ K.rank = r) ↔
      ∃ (Φ : SystemResponse T n_x n_u n_y) (Λ : Matrix (Fin m_S) (Fin m_N) ℝ),
        Φ.IsBlockLowerTriangular ∧ Φ.SatisfiesSLP sys ∧
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_N = H_S * Φ.truncatedMap ∧ Λ *ᵥ h_N ≤ h_S ∧
        Φ.uy.rank = r := by
  have hcor := corollary_min_rank_youla sys hN_rep hS_rep hne
  constructor
  · rintro ⟨K, hadm, hrank⟩
    obtain ⟨hΦ, hslp, _, huy_rank, Λ, hΛ0, hΛH, hΛh⟩ := hcor.1 K hadm
    exact ⟨sys.systemResponseOfController K, Λ, hΦ, hslp, hΛ0, hΛH, hΛh, huy_rank.trans hrank⟩
  · rintro ⟨Φ, Λ, hΦ, hslp, hΛ0, hΛH, hΛh, huy_rank⟩
    obtain ⟨hadm, _, hK_rank⟩ := hcor.2 Φ Λ hΦ hslp hΛ0 hΛH hΛh
    exact ⟨Φ.controllerOfResponse, hadm, hK_rank.trans huy_rank⟩

end PolytopeContainmentAndCorollary2

/-! ### 5. Numerical considerations (`Section 3.3`) and multi-sensor/actuator extension
(`Section 3.4`) -/

section Extensions

variable {T n_x n_u n_y : ℕ}

/-- **Section 3.3 (`sec:numerical_considerations`)**: for any causal encoder-decoder pair
$(\mathbf{D}_\varepsilon, \mathbf{E}_\varepsilon)$ with schedule $t$,
$\mathbf{K}_\varepsilon := \mathbf{D}_\varepsilon \mathbf{E}_\varepsilon$ is block lower
triangular and induces a valid block-lower-triangular system response satisfying
`\eqref{eq:SLP}`. -/
theorem approxFactorization_valid_response (sys : LtvPlant T n_x n_u n_y)
    {r : ℕ} {t : Fin r → Fin (T + 1)}
    {D_ε : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ}
    {E_ε : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ}
    (hcausal : IsCausalEncoderDecoder t D_ε E_ε) :
    (D_ε * E_ε).IsBlockLowerTriangular ∧
      (sys.systemResponseOfController (D_ε * E_ε)).IsBlockLowerTriangular ∧
      (sys.systemResponseOfController (D_ε * E_ε)).SatisfiesSLP sys := by
  have hK : (D_ε * E_ε).IsBlockLowerTriangular := isBlockLowerTriangular_mul_of_isCausal hcausal
  obtain ⟨hΦ, hslp, _⟩ := (sys.proposition_slp).1 (D_ε * E_ε) hK
  exact ⟨hK, hΦ, hslp⟩

/-- Single-channel Youla submatrix $\mathbf{\Phi}_{uy}^{(i, j)} \in \mathbb{R}^{(T + 1) \times
(T + 1)}$ with entries $[\mathbf{\Phi}_{uy}^{(i, j)}]_{t, \tau} =
[\mathbf{\Phi}_{uy}]_{(t, i), (\tau, j)}$ (`Section 3.4`). -/
@[expose] def SystemResponse.youlaChannelSubmatrix (Φ : SystemResponse T n_x n_u n_y)
    (i : Fin n_u) (j : Fin n_y) : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ :=
  Φ.uy.submatrix (fun t ↦ (t, i)) (fun τ ↦ (τ, j))

lemma SystemResponse.youlaChannelSubmatrix_def (Φ : SystemResponse T n_x n_u n_y)
    (i : Fin n_u) (j : Fin n_y) :
    Φ.youlaChannelSubmatrix i j = Φ.uy.submatrix (fun t ↦ (t, i)) (fun τ ↦ (τ, j)) :=
  rfl

@[simp, grind =]
lemma SystemResponse.youlaChannelSubmatrix_apply (Φ : SystemResponse T n_x n_u n_y)
    (i : Fin n_u) (j : Fin n_y) (t τ : Fin (T + 1)) :
    Φ.youlaChannelSubmatrix i j t τ = Φ.uy (t, i) (τ, j) :=
  rfl

/-- Sensor-decoupling sparsity constraint $[\mathcal{C}\mathbf{\Phi}_{xy}]_{(t, j_1), (\tau, j_2)}
= 0$ for all $t, \tau$ and distinct sensors $j_1 \ne j_2$ (`Section 3.4`). -/
@[expose] def SystemResponse.IsSensorDecoupled (sys : LtvPlant T n_x n_u n_y)
    (Φ : SystemResponse T n_x n_u n_y) : Prop :=
  ∀ (t τ : Fin (T + 1)) (j₁ j₂ : Fin n_y), j₁ ≠ j₂ → (sys.liftedC * Φ.xy) (t, j₁) (τ, j₂) = 0

lemma SystemResponse.isSensorDecoupled_def (sys : LtvPlant T n_x n_u n_y)
    (Φ : SystemResponse T n_x n_u n_y) :
    Φ.IsSensorDecoupled sys =
      ∀ (t τ : Fin (T + 1)) (j₁ j₂ : Fin n_y), j₁ ≠ j₂ → (sys.liftedC * Φ.xy) (t, j₁) (τ, j₂) = 0 :=
  rfl

@[simp, grind =]
lemma SystemResponse.isSensorDecoupled_iff {sys : LtvPlant T n_x n_u n_y}
    {Φ : SystemResponse T n_x n_u n_y} :
    Φ.IsSensorDecoupled sys ↔
      ∀ (t τ : Fin (T + 1)) (j₁ j₂ : Fin n_y), j₁ ≠ j₂ → (sys.liftedC * Φ.xy) (t, j₁) (τ, j₂) = 0 :=
  Iff.rfl

/-- **Section 3.4**: when `Φ` is block lower triangular, each sensor-to-actuator submatrix
$\mathbf{\Phi}_{uy}^{(i, j)}$ is lower triangular ($t < \tau \Rightarrow
[\mathbf{\Phi}_{uy}^{(i, j)}]_{t, \tau} = 0$) and has rank at most
$\mathrm{rank}\mathbf{\Phi}_{uy}$. -/
theorem SystemResponse.youlaChannelSubmatrix_isLowerTriangular
    {Φ : SystemResponse T n_x n_u n_y} (hΦ : Φ.IsBlockLowerTriangular)
    (i : Fin n_u) (j : Fin n_y) :
    (∀ t τ : Fin (T + 1), t < τ → Φ.youlaChannelSubmatrix i j t τ = 0) ∧
      (Φ.youlaChannelSubmatrix i j).rank ≤ Φ.uy.rank :=
  ⟨fun t τ hlt ↦ hΦ.2.2.2 t τ i j hlt, Matrix.rank_submatrix_le Φ.uy _ _⟩

end Extensions

/-! ### 6. Concrete non-vacuity witness -/

section NonVacuityWitness

/-- Concrete nontrivial horizon-$2$ witness ($T = 2$, $t = 0, 1, 2$, $n_x = n_u = n_y = 1$,
$A_t = B_t = C_t = 1$) with nonzero rank-$1$ controller $\mathbf{K}$ and nonempty polyhedral
safety sets $(X, W, V, U)$ jointly satisfying `\eqref{eq:SLP}`, `\eqref{eq:polytope_containment}`,
$\mathrm{rank}\mathbf{\Phi}_{uy} = \mathrm{rank}\mathbf{K} = 1$, and
`AdmitsSafeLinearController`. -/
theorem exists_nontrivial_slp_rank_witness :
    ∃ (sys : LtvPlant 2 1 1 1)
      (K : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ)
      (X : Fin 3 → Set (Fin 1 → ℝ))
      (W : Fin 2 → Set (Fin 1 → ℝ))
      (V : Fin 2 → Set (Fin 1 → ℝ))
      (U : Fin 2 → Set (Fin 1 → ℝ))
      (H_N : Matrix (Fin 10) ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ)
      (h_N : Fin 10 → ℝ)
      (H_S : Matrix (Fin 8) ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ)
      (h_S : Fin 8 → ℝ),
      let Φ := sys.systemResponseOfController K
      Φ.IsBlockLowerTriangular ∧
      Φ.SatisfiesSLP sys ∧
      Φ.uy.rank = 1 ∧
      K.rank = 1 ∧
      AdmitsSafeLinearController sys X W V U K ∧
      (Matrix.matrixPolyhedron H_N h_N).Nonempty ∧
      ∃ Λ : Matrix (Fin 8) (Fin 10) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H_N = H_S * Φ.truncatedMap ∧ Λ *ᵥ h_N ≤ h_S := by
  let sys : LtvPlant 2 1 1 1 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let K : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then -1 else 0
  have hK_blt : K.IsBlockLowerTriangular := by
    intro t τ i j hlt
    fin_cases t <;> fin_cases τ <;> simp [K] at hlt ⊢
  have hK_rank : K.rank = 1 := by
    have hle : K.rank ≤ 1 := by
      let D : Matrix (Fin 3 × Fin 1) (Fin 1) ℝ :=
        Matrix.of fun p _ ↦ if p.1 = 0 then -1 else 0
      let E : Matrix (Fin 1) (Fin 3 × Fin 1) ℝ :=
        Matrix.of fun _ q ↦ if q.1 = 0 then 1 else 0
      have hDE : K = D * E := by
        ext ⟨t, i⟩ ⟨τ, j⟩
        fin_cases i
        fin_cases j
        fin_cases t <;> fin_cases τ <;> simp [K, D, E, Matrix.mul_apply]
      rw [hDE]
      exact (Matrix.rank_mul_le_right D E).trans
        ((Matrix.rank_le_card_height E).trans (by simp))
    have hge : 1 ≤ K.rank := by
      let sub : Matrix (Fin 1) (Fin 1) ℝ :=
        K.submatrix (fun _ ↦ (0, 0)) (fun _ ↦ (0, 0))
      have hsub : sub = -1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [sub, K]
      have hunit : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
      have hsub_rank : sub.rank = 1 := by
        rw [hsub, ← Matrix.mul_one (-1 : Matrix (Fin 1) (Fin 1) ℝ),
          Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
          Matrix.rank_one]
        simp
      calc
        1 = sub.rank := hsub_rank.symm
        _ ≤ K.rank := Matrix.rank_submatrix_le K _ _
    exact le_antisymm hle hge
  let boundN : Fin 5 → ℝ := ![5, 1, 1, 1, 1]
  let idxN : Fin 5 → (Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1) :=
    ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inl (2, 0), Sum.inr (0, 0), Sum.inr (1, 0)]
  let H_N : Matrix (Fin 10) ((Fin 3 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ :=
    Matrix.of fun r c ↦
      if c = idxN ⟨r.val / 2, by omega⟩ then
        if r.val % 2 = 0 then 1 else -1
      else 0
  let h_N : Fin 10 → ℝ := fun r ↦ boundN ⟨r.val / 2, by omega⟩
  let boundS : Fin 4 → ℝ := ![2, 3, 6, 6]
  let idxS : Fin 4 → (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) :=
    ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr (0, 0), Sum.inr (1, 0)]
  let H_S : Matrix (Fin 8) ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ :=
    Matrix.of fun r c ↦
      if c = idxS ⟨r.val / 2, by omega⟩ then
        if r.val % 2 = 0 then 1 else -1
      else 0
  let h_S : Fin 8 → ℝ := fun r ↦ boundS ⟨r.val / 2, by omega⟩
  let X : Fin 3 → Set (Fin 1 → ℝ) :=
    ![{x | -5 ≤ x 0 ∧ x 0 ≤ 5}, {x | -2 ≤ x 0 ∧ x 0 ≤ 2}, {x | -3 ≤ x 0 ∧ x 0 ≤ 3}]
  let W : Fin 2 → Set (Fin 1 → ℝ) := fun _ ↦ {w | -1 ≤ w 0 ∧ w 0 ≤ 1}
  let V : Fin 2 → Set (Fin 1 → ℝ) := fun _ ↦ {v | -1 ≤ v 0 ∧ v 0 ≤ 1}
  let U : Fin 2 → Set (Fin 1 → ℝ) := fun _ ↦ {u | -6 ≤ u 0 ∧ u 0 ≤ 6}
  have hN_rep : ∀ (x₀ : Fin 1 → ℝ) (w : Fin 2 → Fin 1 → ℝ) (v : Fin 2 → Fin 1 → ℝ),
      (x₀ ∈ X 0 ∧ (∀ t : Fin 2, w t ∈ W t) ∧ (∀ t : Fin 2, v t ∈ V t)) ↔
        packDisturbance x₀ w v ∈ Matrix.matrixPolyhedron H_N h_N := by
    intro x₀ w v
    have hcons2 : (Fin.cons (α := fun _ ↦ Fin 1 → ℝ) x₀ w 2) = w 1 :=
      @Fin.cons_succ 2 (fun _ ↦ Fin 1 → ℝ) x₀ w 1
    rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    constructor
    · rintro ⟨hx0, hw, hv⟩ r
      have hx0' : -5 ≤ x₀ 0 ∧ x₀ 0 ≤ 5 := by simpa [X] using hx0
      have hw0' : -1 ≤ w 0 0 ∧ w 0 0 ≤ 1 := by simpa [W] using hw 0
      have hw1' : -1 ≤ w 1 0 ∧ w 1 0 ≤ 1 := by simpa [W] using hw 1
      have hv0' : -1 ≤ v 0 0 ∧ v 0 0 ≤ 1 := by simpa [V] using hv 0
      have hv1' : -1 ≤ v 1 0 ∧ v 1 0 ≤ 1 := by simpa [V] using hv 1
      fin_cases r <;>
        simp [mulVec, dotProduct, H_N, h_N, boundN, idxN, packDisturbance_apply,
          stackInitialAndNoise_apply, hcons2] <;>
        linarith
    · intro hpoly
      have h0 := hpoly 0; have h1 := hpoly 1; have h2 := hpoly 2; have h3 := hpoly 3
      have h4 := hpoly 4; have h5 := hpoly 5; have h6 := hpoly 6; have h7 := hpoly 7
      have h8 := hpoly 8; have h9 := hpoly 9
      simp [mulVec, dotProduct, H_N, h_N, boundN, idxN, packDisturbance_apply,
        stackInitialAndNoise_apply, hcons2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · simp only [X, Matrix.cons_val_zero, Set.mem_ofPred_eq]
        exact ⟨by linarith, by linarith⟩
      · fin_cases t <;>
          simp only [W, Fin.zero_eta, Fin.mk_one, Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith⟩
      · fin_cases t <;>
          simp only [V, Fin.zero_eta, Fin.mk_one, Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith⟩
  have hS_rep : ∀ (x : Fin 3 → Fin 1 → ℝ) (u : Fin 3 → Fin 1 → ℝ),
      ((∀ t : Fin 2, x t.succ ∈ X t.succ) ∧ (∀ t : Fin 2, u t.castSucc ∈ U t)) ↔
        packConstrainedTraj x u ∈ Matrix.matrixPolyhedron H_S h_S := by
    intro x u
    rw [Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    constructor
    · rintro ⟨hx, hu⟩ r
      have hx1' : -2 ≤ x 1 0 ∧ x 1 0 ≤ 2 := by simpa [X] using hx 0
      have hx2' : -3 ≤ x 2 0 ∧ x 2 0 ≤ 3 := by simpa [X] using hx 1
      have hu0' : -6 ≤ u 0 0 ∧ u 0 0 ≤ 6 := by simpa [U] using hu 0
      have hu1' : -6 ≤ u 1 0 ∧ u 1 0 ≤ 6 := by simpa [U] using hu 1
      fin_cases r <;>
        simp [mulVec, dotProduct, H_S, h_S, boundS, idxS, packConstrainedTraj_apply] <;>
        linarith
    · intro hpoly
      have h0 := hpoly 0; have h1 := hpoly 1; have h2 := hpoly 2; have h3 := hpoly 3
      have h4 := hpoly 4; have h5 := hpoly 5; have h6 := hpoly 6; have h7 := hpoly 7
      simp [mulVec, dotProduct, H_S, h_S, boundS, idxS,
        packConstrainedTraj_apply] at h0 h1 h2 h3 h4 h5 h6 h7
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · fin_cases t
        · simp only [X, Fin.zero_eta, Fin.succ_zero_eq_one, Matrix.cons_val_one]
          exact ⟨by linarith, by linarith⟩
        · simp only [X, Fin.mk_one, Fin.succ_one_eq_two, Matrix.cons_val_two]
          exact ⟨by linarith, by linarith⟩
      · fin_cases t <;>
          simp only [U, Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
            Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith⟩
  have hne : (Matrix.matrixPolyhedron H_N h_N).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Matrix.zero_mem_matrixPolyhedron_iff]
    intro r
    fin_cases r <;> simp [h_N, boundN]
  have hsafe : IsSafeLinearController sys X W V U K := by
    intro x₀ w v hx0 hw hv
    have hspec := sys.closedLoop_spec hK_blt x₀ w v
    rcases hspec with ⟨⟨hx_init, hx_step, hy_eq⟩, hu_eq⟩
    have hx0_val : sys.closedLoopState K x₀ w v 0 0 = x₀ 0 := congrFun hx_init 0
    have hy0_val : sys.closedLoopOutput K x₀ w v 0 0 = x₀ 0 + v 0 0 := by
      have h0 := congrFun (hy_eq 0) 0
      simpa [sys, mulVec, dotProduct, hx0_val] using h0
    have hu0_val : sys.closedLoopInput K x₀ w v 0 0 = -(x₀ 0 + v 0 0) := by
      have h0 : sys.closedLoopInput K x₀ w v 0 0 =
          (K *ᵥ stackVec (sys.closedLoopOutput K x₀ w v)) (0, 0) :=
        congrFun (congrFun hu_eq 0) 0
      simp [mulVec, dotProduct, stackVec_apply, Fintype.sum_prod_type, K] at h0
      linarith [h0, hy0_val]
    have hx1_val : sys.closedLoopState K x₀ w v 1 0 = w 0 0 - v 0 0 := by
      have h0 := congrFun (hx_step 0) 0
      simp only [sys, Fin.succ_zero_eq_one, Fin.castSucc_zero, mulVec, dotProduct,
        Fin.sum_univ_one, one_apply_eq, one_mul, Pi.add_apply] at h0
      linarith [h0, hx0_val, hu0_val]
    have hu1_val : sys.closedLoopInput K x₀ w v 1 0 = 0 := by
      have h1 : sys.closedLoopInput K x₀ w v 1 0 =
          (K *ᵥ stackVec (sys.closedLoopOutput K x₀ w v)) (1, 0) :=
        congrFun (congrFun hu_eq 1) 0
      simp only [mulVec, dotProduct, stackVec_apply, Fintype.sum_prod_type,
        Fin.sum_univ_succ, Fin.sum_univ_zero, K, of_apply, Fin.isValue, Fin.reduceEq,
        false_and, ↓reduceIte, zero_mul, add_zero] at h1
      exact h1
    have hx2_val : sys.closedLoopState K x₀ w v 2 0 = w 0 0 - v 0 0 + w 1 0 := by
      have h1 := congrFun (hx_step 1) 0
      simp only [sys, Fin.succ_one_eq_two, Fin.castSucc_one, mulVec, dotProduct,
        Fin.sum_univ_one, one_apply_eq, one_mul, Pi.add_apply] at h1
      linarith [h1, hx1_val, hu1_val]
    have hx0_b : -5 ≤ x₀ 0 ∧ x₀ 0 ≤ 5 := by simpa [X] using hx0
    have hw0_b : -1 ≤ w 0 0 ∧ w 0 0 ≤ 1 := by simpa [W] using hw 0
    have hw1_b : -1 ≤ w 1 0 ∧ w 1 0 ≤ 1 := by simpa [W] using hw 1
    have hv0_b : -1 ≤ v 0 0 ∧ v 0 0 ≤ 1 := by simpa [V] using hv 0
    intro t
    fin_cases t
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, U, X,
        Matrix.cons_val_one, Set.mem_ofPred_eq]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two, U, X,
        Matrix.cons_val_two, Set.mem_ofPred_eq]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hΦ_blt, hslp, hK_eq, huy_rank, hcert⟩ :=
    (corollary_min_rank_youla sys hN_rep hS_rep hne).1 K ⟨hK_blt, hsafe⟩
  rw [hK_rank] at huy_rank
  exact ⟨sys, K, X, W, V, U, H_N, h_N, H_S, h_S,
    hΦ_blt, hslp, huy_rank, hK_rank, ⟨hK_blt, hsafe⟩, hne, hcert⟩

end NonVacuityWitness

end Papers.arxiv_2311_08998
