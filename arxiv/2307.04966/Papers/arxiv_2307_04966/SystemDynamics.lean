module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Control.QParameterization
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Tactic.Abel

/-!
# System Dynamics, Lifted Toeplitz Operators, and Normalized LQR Cost

Formalizes Section II-B (`eq::ss`–`eq::LQRcost2`) of `arXiv:2307.04966v1`:
- Joint disturbance space $\mathbb{R}^{N(n+p)}$ (`JointIdx`, `RespIdx`, `DistSpace`) and
  projections (`jointVec`, `jointFst`, `jointSnd`, `norm_sq_jointVec`).
- Finite-horizon discrete-time LTI state-space dynamics (`eq::ss`) and strictly causal block
  Toeplitz operator representation (`eq::of`), together with their exact equivalence
  (`stateSpace_iff_operatorForm`).
- Positive-definite weighted LQR cost (`eq::LQRcost1`) and square-root normalization
  (`eq::LQRcost2`, `weightedLqrCost_eq_norm_sq`).

## Main declarations

- `JointIdx`, `RespIdx`, `DistSpace`, `jointVec`, `jointFst`, `jointSnd`, `norm_sq_jointVec`,
  `norm_sq_eq_jointFst_add_jointSnd`
- `stateDisturbanceOp`, `stateInputOp`, `measDisturbanceOp`, `measInputOp`,
  `isStrictBlockLowerTriangular_stateDisturbanceOp`,
  `isStrictBlockLowerTriangular_stateInputOp`, `isStrictBlockLowerTriangular_measDisturbanceOp`,
  `isStrictBlockLowerTriangular_measInputOp`, `blockDiagOutput`, `stateSpace_iff_operatorForm`
- `weightedLqrCost`, `weightedLqrCost_eq_norm_sq`

## Source correspondence

- `main.tex:88–93` (`eq::ss`), `main.tex:100–106` (`eq::of`): `stateDisturbanceOp`,
  `stateInputOp`, `measDisturbanceOp`, `measInputOp`, `stateSpace_iff_operatorForm`.
- `main.tex:109–115` (`eq::LQRcost1`, `eq::LQRcost2`): `weightedLqrCost`,
  `weightedLqrCost_eq_norm_sq`.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

/-! ### Index Spaces and Joint Disturbance Vectors -/

section IndexSpaces

/-- Joint disturbance index type `(Fin N × Fin n) ⊕ (Fin N × Fin p)` for `(w, v) ∈ ℝ^{N(n+p)}`.
-/
public abbrev JointIdx (N n p : ℕ) : Type :=
  (Fin N × Fin n) ⊕ (Fin N × Fin p)

/-- Closed-loop state-and-input index type `(Fin N × Fin n) ⊕ (Fin N × Fin m)`. -/
public abbrev RespIdx (N n m : ℕ) : Type :=
  (Fin N × Fin n) ⊕ (Fin N × Fin m)

/-- Euclidean space `ℝ^{N(n+p)}` carrying the joint process-and-measurement disturbance `(w, v)`.
-/
public abbrev DistSpace (N n p : ℕ) : Type :=
  EuclideanSpace ℝ (JointIdx N n p)

end IndexSpaces

@[expose] public section

section JointVec

variable {N n p : ℕ}

/-- Combine process noise `w : EuclideanSpace ℝ (Fin N × Fin n)` and measurement noise
`v : EuclideanSpace ℝ (Fin N × Fin p)` into `DistSpace N n p`. -/
def jointVec (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) : DistSpace N n p :=
  WithLp.toLp 2 (Sum.elim w.ofLp v.ofLp)

theorem jointVec_def (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    jointVec w v = WithLp.toLp 2 (Sum.elim w.ofLp v.ofLp) := rfl

@[simp]
theorem jointVec_apply_inl (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) (i : Fin N × Fin n) :
    jointVec w v (Sum.inl i) = w i := rfl

@[simp]
theorem jointVec_apply_inr (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) (j : Fin N × Fin p) :
    jointVec w v (Sum.inr j) = v j := rfl

/-- Extract the process-noise component `w` of a joint disturbance `z : DistSpace N n p`. -/
def jointFst (z : DistSpace N n p) : EuclideanSpace ℝ (Fin N × Fin n) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))

/-- Extract the measurement-noise component `v` of a joint disturbance `z : DistSpace N n p`. -/
def jointSnd (z : DistSpace N n p) : EuclideanSpace ℝ (Fin N × Fin p) :=
  WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))

@[simp]
theorem jointFst_apply (z : DistSpace N n p) (i : Fin N × Fin n) :
    jointFst z i = z (Sum.inl i) := rfl

@[simp]
theorem jointSnd_apply (z : DistSpace N n p) (j : Fin N × Fin p) :
    jointSnd z j = z (Sum.inr j) := rfl

@[simp]
theorem jointVec_jointFst_jointSnd (z : DistSpace N n p) :
    jointVec (jointFst z) (jointSnd z) = z := by
  ext (i | j) <;> rfl

@[simp]
theorem jointFst_jointVec (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) : jointFst (jointVec w v) = w := by
  ext i; rfl

@[simp]
theorem jointSnd_jointVec (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) : jointSnd (jointVec w v) = v := by
  ext j; rfl

/-- The squared Euclidean norm of `(w, v)` splits as `‖w‖² + ‖v‖²`. -/
@[simp]
theorem norm_sq_jointVec (w : EuclideanSpace ℝ (Fin N × Fin n))
    (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    ‖jointVec w v‖ ^ 2 = ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp

/-- Squared norm of any `z : DistSpace N n p` splits into `‖jointFst z‖² + ‖jointSnd z‖²`. -/
theorem norm_sq_eq_jointFst_add_jointSnd (z : DistSpace N n p) :
    ‖z‖ ^ 2 = ‖jointFst z‖ ^ 2 + ‖jointSnd z‖ ^ 2 := by
  conv_lhs => rw [← jointVec_jointFst_jointSnd z]
  exact norm_sq_jointVec (jointFst z) (jointSnd z)

end JointVec

/-! ### LTI State-Space Dynamics and Operator Form (`eq::ss`, `eq::of`) -/

section LtiOperators

variable {N n m p : ℕ}

/-- Lifted disturbance-to-state block Toeplitz matrix $G \in \mathbb{R}^{Nn \times Nn}$
with $(t, \tau)$-block $A^{t - 1 - \tau}$ for $\tau < t$ and $0$ otherwise. -/
def stateDisturbanceOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if τ.val < t.val then (A ^ (t.val - 1 - τ.val)) i j else 0

theorem stateDisturbanceOp_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    stateDisturbanceOp N A = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
      if τ.val < t.val then (A ^ (t.val - 1 - τ.val)) i j else 0 := rfl

@[simp, grind =]
theorem stateDisturbanceOp_apply (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (q r : Fin N × Fin n) :
    stateDisturbanceOp N A q r =
      if r.1.val < q.1.val then (A ^ (q.1.val - 1 - r.1.val)) q.2 r.2 else 0 := rfl

/-- Lifted input-to-state block Toeplitz matrix $F \in \mathbb{R}^{Nn \times Nm}$
with $(t, \tau)$-block $A^{t - 1 - \tau} B$ for $\tau < t$ and $0$ otherwise. -/
def stateInputOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
    if τ.val < t.val then (A ^ (t.val - 1 - τ.val) * B) i j else 0

theorem stateInputOp_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    stateInputOp N A B = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
      if τ.val < t.val then (A ^ (t.val - 1 - τ.val) * B) i j else 0 := rfl

@[simp, grind =]
theorem stateInputOp_apply (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (q : Fin N × Fin n) (r : Fin N × Fin m) :
    stateInputOp N A B q r =
      if r.1.val < q.1.val then (A ^ (q.1.val - 1 - r.1.val) * B) q.2 r.2 else 0 := rfl

/-- Lifted disturbance-to-measurement block Toeplitz matrix $L \in \mathbb{R}^{Np \times Nn}$
with $(t, \tau)$-block $C A^{t - 1 - \tau}$ for $\tau < t$ and $0$ otherwise. -/
def measDisturbanceOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
    if τ.val < t.val then (C * A ^ (t.val - 1 - τ.val)) i j else 0

theorem measDisturbanceOp_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    measDisturbanceOp N A C = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
      if τ.val < t.val then (C * A ^ (t.val - 1 - τ.val)) i j else 0 := rfl

@[simp, grind =]
theorem measDisturbanceOp_apply (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (q : Fin N × Fin p) (r : Fin N × Fin n) :
    measDisturbanceOp N A C q r =
      if r.1.val < q.1.val then (C * A ^ (q.1.val - 1 - r.1.val)) q.2 r.2 else 0 := rfl

/-- Lifted input-to-measurement block Toeplitz matrix $J \in \mathbb{R}^{Np \times Nm}$
with $(t, \tau)$-block $C A^{t - 1 - \tau} B$ for $\tau < t$ and $0$ otherwise. -/
def measInputOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
    if τ.val < t.val then (C * A ^ (t.val - 1 - τ.val) * B) i j else 0

theorem measInputOp_def (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    measInputOp N A B C = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦
      if τ.val < t.val then (C * A ^ (t.val - 1 - τ.val) * B) i j else 0 := rfl

@[simp, grind =]
theorem measInputOp_apply (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (q : Fin N × Fin p) (r : Fin N × Fin m) :
    measInputOp N A B C q r =
      if r.1.val < q.1.val then (C * A ^ (q.1.val - 1 - r.1.val) * B) q.2 r.2 else 0 := rfl

/-- $G = \mathrm{stateDisturbanceOp}\,N\,A$ is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_stateDisturbanceOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (stateDisturbanceOp N A).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [stateDisturbanceOp_apply]
  have hnot : ¬ τ.val < t.val := Nat.not_lt.mpr (Fin.le_def.mp hle)
  simp [hnot]

/-- $F = \mathrm{stateInputOp}\,N\,A\,B$ is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_stateInputOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (stateInputOp N A B).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [stateInputOp_apply]
  have hnot : ¬ τ.val < t.val := Nat.not_lt.mpr (Fin.le_def.mp hle)
  simp [hnot]

/-- $L = \mathrm{measDisturbanceOp}\,N\,A\,C$ is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_measDisturbanceOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (measDisturbanceOp N A C).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [measDisturbanceOp_apply]
  have hnot : ¬ τ.val < t.val := Nat.not_lt.mpr (Fin.le_def.mp hle)
  simp [hnot]

/-- $J = \mathrm{measInputOp}\,N\,A\,B\,C$ is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_measInputOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (measInputOp N A B C).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [measInputOp_apply]
  have hnot : ¬ τ.val < t.val := Nat.not_lt.mpr (Fin.le_def.mp hle)
  simp [hnot]

/-- Stacked block-diagonal readout matrix `I_N ⊗ C`. -/
def blockDiagOutput (N : ℕ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t = τ then C i j else 0

/-- Multiplying the stacked output matrix `I_N ⊗ C` by `stateDisturbanceOp N A` yields
`measDisturbanceOp N A C`. -/
theorem blockDiagOutput_mul_stateDisturbanceOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    blockDiagOutput N C * stateDisturbanceOp N A = measDisturbanceOp N A C := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiagOutput, Matrix.of_apply, stateDisturbanceOp_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte, measDisturbanceOp_apply]
    by_cases hlt : τ.val < t.val <;> simp [hlt, Matrix.mul_apply]
  · intro s _ hs
    simp [Ne.symm hs]
  · intro ht; exact False.elim (ht (Finset.mem_univ _))

/-- Multiplying the stacked output matrix `I_N ⊗ C` by `stateInputOp N A B` yields
`measInputOp N A B C`. -/
theorem blockDiagOutput_mul_stateInputOp (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    blockDiagOutput N C * stateInputOp N A B = measInputOp N A B C := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiagOutput, Matrix.of_apply, stateInputOp_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte, measInputOp_apply]
    by_cases hlt : τ.val < t.val
    · simp only [hlt, ↓reduceIte, Matrix.mul_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · simp [hlt]
  · intro s _ hs
    simp [Ne.symm hs]
  · intro ht; exact False.elim (ht (Finset.mem_univ _))

private lemma stateRec_iff_operatorForm_aux (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x w : Fin N → Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    ((∀ t : Fin N, t.val = 0 → x t = 0) ∧
      ∀ (t : Fin N) (ht : t.val + 1 < N),
        x ⟨t.val + 1, ht⟩ = A *ᵥ x t + B *ᵥ u t + w t) ↔
      Matrix.stackVec x = stateInputOp N A B *ᵥ Matrix.stackVec u +
        stateDisturbanceOp N A *ᵥ Matrix.stackVec w := by
  have hformula : ∀ (k : ℕ) (hk : k < N),
      (fun i ↦ (stateInputOp N A B *ᵥ Matrix.stackVec u +
        stateDisturbanceOp N A *ᵥ Matrix.stackVec w) (⟨k, hk⟩, i)) =
      ∑ τ : Fin N, if τ.val < k then
        (A ^ (k - 1 - τ.val) * B) *ᵥ u τ + (A ^ (k - 1 - τ.val)) *ᵥ w τ else 0 := by
    intro k hk
    ext i
    simp only [Pi.add_apply, mulVec, dotProduct, stateInputOp_apply, stateDisturbanceOp_apply,
      Matrix.stackVec_apply, Fintype.sum_prod_type, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hlt : τ.val < k <;> simp [hlt, mulVec, dotProduct]
  constructor
  · rintro ⟨hx0, hstep⟩
    have hrec : ∀ (k : ℕ) (hk : k < N),
        x ⟨k, hk⟩ = ∑ τ : Fin N, if τ.val < k then
          (A ^ (k - 1 - τ.val) * B) *ᵥ u τ + (A ^ (k - 1 - τ.val)) *ᵥ w τ else 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [hx0 ⟨0, hk⟩ rfl]
        symm
        exact Finset.sum_eq_zero fun τ _ ↦ by simp
      | succ k ih =>
        intro hk
        have hkN : k < N := Nat.lt_of_succ_lt hk
        rw [hstep ⟨k, hkN⟩ hk, ih hkN, mulVec_sum]
        have hmul : ∑ τ : Fin N, A *ᵥ (if τ.val < k then
              (A ^ (k - 1 - τ.val) * B) *ᵥ u τ + (A ^ (k - 1 - τ.val)) *ᵥ w τ else 0) =
            ∑ τ : Fin N, if τ.val < k then
              (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ else 0 := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hτ : τ.val < k
          · simp only [hτ, ↓reduceIte, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
            rw [show k - 1 - τ.val + 1 = k - τ.val by omega]
          · simp [hτ]
        rw [hmul]
        have hsplit : ∑ τ : Fin N, (if τ.val < k + 1 then
              (A ^ (k + 1 - 1 - τ.val) * B) *ᵥ u τ +
                (A ^ (k + 1 - 1 - τ.val)) *ᵥ w τ else 0) =
            (∑ τ : Fin N, if τ.val < k then
              (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ else 0) +
            (B *ᵥ u ⟨k, hkN⟩ + w ⟨k, hkN⟩) := by
          have hdecomp : ∀ τ : Fin N,
              (if τ.val < k + 1 then
                (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ else 0) =
              (if τ.val < k then
                (A ^ (k - τ.val) * B) *ᵥ u τ + (A ^ (k - τ.val)) *ᵥ w τ else 0) +
              (if τ = ⟨k, hkN⟩ then B *ᵥ u ⟨k, hkN⟩ + w ⟨k, hkN⟩ else 0) := by
            intro τ
            by_cases hτ : τ.val < k
            · have hne : τ ≠ ⟨k, hkN⟩ := fun h ↦ by simp [h] at hτ
              simp [hτ, Nat.lt_succ_of_lt hτ, hne]
            · by_cases heq : τ = ⟨k, hkN⟩
              · subst heq; simp
              · have hnot : ¬ τ.val < k + 1 := by
                  have hne : τ.val ≠ k := fun h ↦ heq (Fin.ext h)
                  omega
                simp [hτ, heq, hnot]
          simp only [Nat.add_sub_cancel]
          simp_rw [hdecomp, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit]
        abel
    ext ⟨t, i⟩
    have hti := congrFun (hrec t.val t.isLt) i
    have hft := congrFun (hformula t.val t.isLt) i
    simpa [Matrix.stackVec_apply, hft] using hti
  · intro heq
    have hx : ∀ t : Fin N, x t = (fun i ↦ (stateInputOp N A B *ᵥ Matrix.stackVec u +
        stateDisturbanceOp N A *ᵥ Matrix.stackVec w) (t, i)) := fun t ↦ by
      ext i
      exact congrFun heq (t, i)
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hN : 0 < N := ht ▸ t.isLt
      have h0 := hx t
      rw [show t = ⟨0, hN⟩ from Fin.ext ht, hformula 0 hN] at h0
      rw [show t = ⟨0, hN⟩ from Fin.ext ht]
      simpa using h0
    · have hk1 := hformula (t.val + 1) ht
      have hk0 := hformula t.val t.isLt
      rw [show (⟨t.val, t.isLt⟩ : Fin N) = t from Fin.ext rfl] at hk0
      rw [hx ⟨t.val + 1, ht⟩, hk1, hx t, hk0, mulVec_sum]
      have hmul : ∑ τ : Fin N, A *ᵥ (if τ.val < t.val then
            (A ^ (t.val - 1 - τ.val) * B) *ᵥ u τ + (A ^ (t.val - 1 - τ.val)) *ᵥ w τ else 0) =
          ∑ τ : Fin N, if τ.val < t.val then
            (A ^ (t.val - τ.val) * B) *ᵥ u τ + (A ^ (t.val - τ.val)) *ᵥ w τ else 0 := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases hτ : τ.val < t.val
        · simp only [hτ, ↓reduceIte, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
          rw [show t.val - 1 - τ.val + 1 = t.val - τ.val by omega]
        · simp [hτ]
      rw [hmul]
      have hdecomp : ∀ τ : Fin N,
          (if τ.val < t.val + 1 then
            (A ^ (t.val - τ.val) * B) *ᵥ u τ + (A ^ (t.val - τ.val)) *ᵥ w τ else 0) =
          (if τ.val < t.val then
            (A ^ (t.val - τ.val) * B) *ᵥ u τ + (A ^ (t.val - τ.val)) *ᵥ w τ else 0) +
          (if τ = t then B *ᵥ u t + w t else 0) := by
        intro τ
        by_cases hτ : τ.val < t.val
        · have hne : τ ≠ t := fun h ↦ by simp [h] at hτ
          simp [hτ, Nat.lt_succ_of_lt hτ, hne]
        · by_cases heq : τ = t
          · subst heq; simp
          · have hnot : ¬ τ.val < t.val + 1 := by
              have hne : τ.val ≠ t.val := fun h ↦ heq (Fin.ext h)
              omega
            simp [hτ, heq, hnot]
      simp only [Nat.add_sub_cancel]
      simp_rw [hdecomp, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      abel

/-- **Exact equivalence between state-space dynamics (`eq::ss`) and operator form (`eq::of`)**:
with $x_0 = 0$, the recursion $x_{t+1} = A x_t + B u_t + w_t$ and $y_t = C x_t + v_t$ holds if and
only if $x = F u + G w$ and $y = J u + L w + v$. -/
theorem stateSpace_iff_operatorForm (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (x w : Fin N → Fin n → ℝ) (u : Fin N → Fin m → ℝ) (y v : Fin N → Fin p → ℝ) :
    ((∀ t : Fin N, t.val = 0 → x t = 0) ∧
      (∀ (t : Fin N) (ht : t.val + 1 < N), x ⟨t.val + 1, ht⟩ = A *ᵥ x t + B *ᵥ u t + w t) ∧
      (∀ t : Fin N, y t = C *ᵥ x t + v t)) ↔
      (Matrix.stackVec x = stateInputOp N A B *ᵥ Matrix.stackVec u +
        stateDisturbanceOp N A *ᵥ Matrix.stackVec w ∧
      Matrix.stackVec y = measInputOp N A B C *ᵥ Matrix.stackVec u +
        measDisturbanceOp N A C *ᵥ Matrix.stackVec w + Matrix.stackVec v) := by
  have hdiag_apply : ∀ t : Fin N,
      (fun i ↦ (blockDiagOutput N C *ᵥ Matrix.stackVec x) (t, i)) = C *ᵥ x t := by
    intro t
    ext i
    simp only [mulVec, dotProduct, blockDiagOutput, Matrix.of_apply, Matrix.stackVec_apply,
      Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro ht; exact False.elim (ht (Finset.mem_univ _))
  have hy_diag : (∀ t : Fin N, y t = C *ᵥ x t + v t) ↔
      Matrix.stackVec y = blockDiagOutput N C *ᵥ Matrix.stackVec x + Matrix.stackVec v := by
    constructor
    · intro hy
      ext ⟨t, i⟩
      have h1 := congrFun (hdiag_apply t) i
      simpa [Matrix.stackVec_apply, h1] using congrFun (hy t) i
    · intro hy t
      ext i
      have h1 := congrFun (hdiag_apply t) i
      simpa [Matrix.stackVec_apply, h1] using congrFun hy (t, i)
  constructor
  · rintro ⟨hx0, hstep, hy⟩
    have hx := (stateRec_iff_operatorForm_aux N A B x w u).mp ⟨hx0, hstep⟩
    refine ⟨hx, ?_⟩
    rw [hy_diag.mp hy, hx, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      blockDiagOutput_mul_stateInputOp, blockDiagOutput_mul_stateDisturbanceOp]
  · rintro ⟨hx, hy⟩
    obtain ⟨hx0, hstep⟩ := (stateRec_iff_operatorForm_aux N A B x w u).mpr hx
    refine ⟨hx0, hstep, hy_diag.mpr ?_⟩
    rw [hy, hx, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      blockDiagOutput_mul_stateInputOp, blockDiagOutput_mul_stateDisturbanceOp]

end LtiOperators

/-! ### Weighted LQR Cost and Normalization (`eq::LQRcost1`, `eq::LQRcost2`) -/

section LqrCost

variable {N n m : ℕ}

/-- Weighted LQR quadratic cost $J = x^T Q x + u^T R u$ (`eq::LQRcost1`). -/
def weightedLqrCost (Q : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (R : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin n)) (u : EuclideanSpace ℝ (Fin N × Fin m)) : ℝ :=
  x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + u.ofLp ⬝ᵥ R *ᵥ u.ofLp

theorem weightedLqrCost_def (Q : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (R : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin n)) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    weightedLqrCost Q R x u = x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + u.ofLp ⬝ᵥ R *ᵥ u.ofLp := rfl

private lemma sqrt_mul_sqrt_eq_self (N k : ℕ) {M : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ}
    (hM : M.PosSemidef) : (CFC.sqrt M)ᵀ * CFC.sqrt M = M := by
  have hS : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hSt : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
  rw [hSt]
  exact CFC.sqrt_mul_sqrt_self M hM.nonneg

/-- Normalized LQR cost (`eq::LQRcost2`): for positive-definite (in fact PSD) $Q, R$,
$x^T Q x + u^T R u = \|Q^{1/2} x\|^2 + \|R^{1/2} u\|^2$. -/
theorem weightedLqrCost_eq_norm_sq {Q : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {R : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (x : EuclideanSpace ℝ (Fin N × Fin n)) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    weightedLqrCost Q R x u =
      ‖(CFC.sqrt Q).toEuclideanLin x‖ ^ 2 + ‖(CFC.sqrt R).toEuclideanLin u‖ ^ 2 := by
  rw [weightedLqrCost_def,
    ← Matrix.inner_transpose_mul_self_toEuclideanLin (CFC.sqrt Q) x,
    ← Matrix.inner_transpose_mul_self_toEuclideanLin (CFC.sqrt R) u,
    sqrt_mul_sqrt_eq_self N n hQ.posSemidef, sqrt_mul_sqrt_eq_self N m hR.posSemidef,
    Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct]

end LqrCost

end

end Papers.arxiv_2307_04966
