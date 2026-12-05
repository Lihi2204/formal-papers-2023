module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On Riccati
   contraction in time-varying linear-quadratic control", arXiv:2305.06003 (v1),
   https://arxiv.org/abs/2305.06003. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.NonlinearTracking
public import Papers.arxiv_2305_06003.RiccatiContraction

/-!
# Multi-Step Lifting of Time-Varying Linear-Quadratic Control Systems

This module formalizes Section 3 (`\label{sec:lifting}`, up to `\label{lemma:equivalence}`) of
`arXiv:2305.06003v1`:

- The $d$-step lifted state $\tilde{x}_t = x_{dt}$ and lifted input
  $\hat{u}_t = [u_{dt}^\top, \dots, u_{d(t+1)-1}^\top]^\top$ (`\eqref{eq:lifted_x}`,
  `\eqref{eq:lifted_u}`) on canonical `Matrix.ltvTrajectory` and `Matrix.ltvStateTransition`.
- Block lower unitriangular matrix $\hat{A}_t$ (`\eqref{eq:Ahat}`), its explicit closed-form
  inverse $\hat{A}_t^{-1}$, input matrix $\hat{B}_t$ (`\eqref{eq:Bhat}`), and the lifted transition
  and $d$-step controllability matrices $\Phi_t, \Gamma_t$ (`\eqref{eq:phi_compact}`,
  `\eqref{eq:gamma_compact}`), proving Lemma 2
  ($\tilde{x}_{t+1} = \Phi_t \tilde{x}_t + \Gamma_t \hat{u}_t$).
- Lifted output and control weight matrices $\hat{C}_t, \hat{R}_t$ (`\eqref{eq:ChatRhat}`) and
  $d$-step observability and input-output matrices $\Xi_t, \Delta_t$ (`\eqref{eq:XiDelta}`), proving
  Lemma 3 (`\label{lemma:new_cost}`, cost rewrite with cross-terms on `Matrix.ltvLqrCost`).
- LDU decomposition (`\eqref{eq:ldu_decomp}`) and lifted control change of variables
  $\tilde{u}_t = \tilde{R}_t^{-1} \Delta_t^\top \Xi_t \tilde{x}_t + \hat{u}_t$
  (`\eqref{eq:tilde_v}`), proving Lemma 4 (`\label{lemma:equivalence}`, equivalence to the
  standard lifted LQ problem with parameters $\tilde{Q}_t, \tilde{R}_t, \tilde{A}_t, \tilde{B}_t$).

## Main declarations

- `isUnit_ltvStateTransition`.
- `liftedState`, `liftedInput`, `liftedStackedState`, `liftedTopSelector`, `liftedBotSelector`,
  `liftedStateBlockMat`, `liftedStateBlockMatInv`, `liftedStateBlockMat_mul_inv`,
  `inv_liftedStateBlockMat_eq`, `liftedInputBlockMat`.
- `liftedPhi`, `liftedGamma`, `liftedPhi_eq_ltvStateTransition`, `liftedGamma_apply`,
  `liftedDynamics_shorthand`, `liftedTrajectory_succ`.
- `liftedOutputBlockMat`, `liftedControlCost`, `liftedXi`, `liftedDelta`,
  `liftedXi_apply`, `liftedDelta_apply`, `lqrTimeVaryingFiniteCost_mul_eq_cross`,
  `lqrLiftedCrossStageCost`, `lqrLiftedCrossStageCost_nonneg`,
  `lqrTimeVaryingInfiniteCost_eq_cross`.
- `liftedR`, `liftedQ`, `liftedA`, `liftedB`, `liftedInputTransform`, `liftedInputTransformInv`,
  `posDef_liftedR`, `lifted_ldu_decomp`, `liftedTrajectory_eq`,
  `lqrTimeVaryingFiniteCost_mul_eq_lifted`, `liftedInputMap`, `liftedInputMapInv`,
  `liftedInputEquiv`, `lqrTimeVaryingInfiniteCost_eq_lifted`,
  `iInf_lqrTimeVaryingInfiniteCost_eq_lifted`.

## Source correspondence

- `root.tex`, Section 3 (`\label{sec:lifting}`):
  - Lifted state/input (`\eqref{eq:lifted_x}`–`\eqref{eq:ABhat}`): `liftedState`, `liftedInput`,
    `liftedStateBlockMat`, `liftedInputBlockMat`.
  - Lifted dynamics lemma (`\eqref{eq:new_dynamics}`–`\eqref{eq:gamma_compact}`):
    `liftedTrajectory_succ`.
  - Lemma 3 (`\label{lemma:new_cost}`): `lqrTimeVaryingFiniteCost_mul_eq_cross`,
    `lqrTimeVaryingInfiniteCost_eq_cross`.
  - Lemma 4 (`\label{lemma:equivalence}`): `lifted_ldu_decomp`, `liftedTrajectory_eq`,
    `lqrTimeVaryingFiniteCost_mul_eq_lifted`, `liftedInputEquiv`,
    `lqrTimeVaryingInfiniteCost_eq_lifted`, `iInf_lqrTimeVaryingInfiniteCost_eq_lifted`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06003

open Finset Set
open scoped BigOperators Matrix MatrixOrder

/-! ### Forward State-Transition Invertibility -/

section StateTransition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Invertibility of `Matrix.ltvStateTransition A b a` when every $A_k$ is invertible. -/
theorem isUnit_ltvStateTransition (A : ℕ → Matrix n n ℝ)
    (hA : ∀ k, IsUnit (A k)) (b a : ℕ) :
    IsUnit (Matrix.ltvStateTransition A b a) := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp [Matrix.ltvStateTransition_self]
    | succ k ih =>
      have h1 : a ≤ a + k := Nat.le_add_right a k
      rw [show a + (k + 1) = (a + k) + 1 by ring, Matrix.ltvStateTransition_succ_left A h1]
      exact (hA (a + k)).mul (ih h1)
  · rw [Matrix.ltvStateTransition_of_le A (Nat.le_of_not_ge hab)]
    exact isUnit_one

end StateTransition

/-! ### Lifted System Matrices and Dynamics (Lemma 2) -/

section LiftedDynamics

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Lifted state $\tilde{x}_t := x_{dt}$ (`\eqref{eq:lifted_x}`). -/
def liftedState (x : ℕ → n → ℝ) (d t : ℕ) : n → ℝ :=
  x (d * t)

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Definitional unfolding of `liftedState`. -/
theorem liftedState_def (x : ℕ → n → ℝ) (d t : ℕ) :
    liftedState x d t = x (d * t) := by rfl

/-- Lifted control input $\hat{u}_t := [u_{dt}^\top, \dots, u_{d(t+1)-1}^\top]^\top$
(`\eqref{eq:lifted_u}`). -/
def liftedInput (u : ℕ → m → ℝ) (d t : ℕ) : Fin d × m → ℝ :=
  fun p ↦ u (d * t + p.1.val) p.2

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Definitional unfolding of `liftedInput`. -/
theorem liftedInput_def (u : ℕ → m → ℝ) (d t : ℕ) :
    liftedInput u d t = fun p ↦ u (d * t + p.1.val) p.2 := by rfl

/-- Stacked stage-state vector $[x_{dt}^\top, \dots, x_{d(t+1)}^\top]^\top \in \mathbb{R}^{n(d+1)}$
in `\eqref{eq:dynamics_shorthand}`. -/
def liftedStackedState (x : ℕ → n → ℝ) (d t : ℕ) : Fin (d + 1) × n → ℝ :=
  fun p ↦ x (d * t + p.1.val) p.2

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Definitional unfolding of `liftedStackedState`. -/
theorem liftedStackedState_def (x : ℕ → n → ℝ) (d t : ℕ) :
    liftedStackedState x d t = fun p ↦ x (d * t + p.1.val) p.2 := by rfl

/-- Top block selector $\begin{bmatrix} I_n & 0_{n, nd} \end{bmatrix}$. -/
def liftedTopSelector (d : ℕ) : Matrix n (Fin (d + 1) × n) ℝ :=
  Matrix.of fun r q ↦ if q.1.val = 0 ∧ r = q.2 then 1 else 0

omit [Fintype n] [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedTopSelector`. -/
theorem liftedTopSelector_def (d : ℕ) :
    (liftedTopSelector d : Matrix n (Fin (d + 1) × n) ℝ) =
      Matrix.of fun r q ↦ if q.1.val = 0 ∧ r = q.2 then 1 else 0 := by rfl

/-- Bottom block selector $\begin{bmatrix} 0_{n, nd} & I_n \end{bmatrix}$. -/
def liftedBotSelector (d : ℕ) : Matrix n (Fin (d + 1) × n) ℝ :=
  Matrix.of fun r q ↦ if q.1.val = d ∧ r = q.2 then 1 else 0

omit [Fintype n] [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedBotSelector`. -/
theorem liftedBotSelector_def (d : ℕ) :
    (liftedBotSelector d : Matrix n (Fin (d + 1) × n) ℝ) =
      Matrix.of fun r q ↦ if q.1.val = d ∧ r = q.2 then 1 else 0 := by rfl

/-- Block lower unitriangular matrix $\hat{A}_t$ in `\eqref{eq:Ahat}`. -/
def liftedStateBlockMat (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℝ :=
  1 - Matrix.of fun p q : Fin (d + 1) × n ↦
    if p.1.val = q.1.val + 1 then A (d * t + q.1.val) p.2 q.2 else 0

omit [Fintype n] [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedStateBlockMat`. -/
theorem liftedStateBlockMat_def (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedStateBlockMat A d t =
      1 - Matrix.of fun p q : Fin (d + 1) × n ↦
        if p.1.val = q.1.val + 1 then A (d * t + q.1.val) p.2 q.2 else 0 := by rfl

/-- Explicit closed-form inverse $\hat{A}_t^{-1}$ (Appendix C). -/
def liftedStateBlockMatInv (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℝ :=
  Matrix.of fun p q : Fin (d + 1) × n ↦
    if q.1 ≤ p.1 then
      Matrix.ltvStateTransition A (d * t + p.1.val) (d * t + q.1.val) p.2 q.2
    else 0

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedStateBlockMatInv`. -/
theorem liftedStateBlockMatInv_def (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedStateBlockMatInv A d t =
      Matrix.of fun p q : Fin (d + 1) × n ↦
        if q.1 ≤ p.1 then
          Matrix.ltvStateTransition A (d * t + p.1.val) (d * t + q.1.val) p.2 q.2
        else 0 := by rfl

/-- Right-inverse identity $\hat{A}_t \hat{A}_t^{-1} = I_{n(d+1)}$. -/
theorem liftedStateBlockMat_mul_inv (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedStateBlockMat A d t * liftedStateBlockMatInv A d t = 1 := by
  ext p q
  rcases p with ⟨i, r⟩; rcases q with ⟨j, c⟩
  simp only [Matrix.mul_apply, liftedStateBlockMat, liftedStateBlockMatInv, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  cases hi : i.val with
  | zero =>
    have hi0 : i = 0 := Fin.ext hi
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp only [hi0, Fin.val_zero, Nat.zero_ne_add_one, ↓reduceIte, sub_zero, Prod.mk.injEq,
        true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      by_cases hj : j = 0
      · subst hj
        simp [Matrix.one_apply, Matrix.ltvStateTransition_self]
      · have hnotle : ¬(j ≤ (0 : Fin (d + 1))) := by
          simp only [Fin.le_def, Fin.val_zero, not_le]
          exact Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
        simp [Ne.symm hj, hnotle]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      have hib : i ≠ b := fun h ↦ hb0 (by rw [← hi, h])
      have hib' : i.val ≠ b.val + 1 := by omega
      simp [hib]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k =>
    have hk_lt : k < d := by omega
    let k0 : Fin (d + 1) := ⟨k, by omega⟩
    let k1 : Fin (d + 1) := ⟨k + 1, by omega⟩
    have hi1 : i = k1 := Fin.ext hi
    simp only [hi1, Prod.mk.injEq]
    have hsplit : ∀ b : Fin (d + 1),
        (∑ x : n,
          ((if k1 = b ∧ r = x then (1 : ℝ) else 0) -
            if k1.val = b.val + 1 then A (d * t + b.val) r x else 0) *
            if j ≤ b then
              Matrix.ltvStateTransition A (d * t + b.val) (d * t + j.val) x c
            else 0) =
        (if b = k1 then
          if j ≤ k1 then
            Matrix.ltvStateTransition A (d * t + (k + 1)) (d * t + j.val) r c
          else 0
        else 0) -
        (if b = k0 then
          if j ≤ k0 then
            (A (d * t + k) * Matrix.ltvStateTransition A (d * t + k) (d * t + j.val)) r c
          else 0
        else 0) := by
      intro b
      by_cases hb1 : b = k1
      · subst hb1
        have hne : k1.val ≠ k1.val + 1 := by omega
        have hne0 : k1 ≠ k0 := by simp [k1, k0, Fin.ext_iff]
        simp only [hne, hne0, ↓reduceIte, sub_zero, true_and, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
        rfl
      · by_cases hb0 : b = k0
        · subst hb0
          have hne1 : k1 ≠ k0 := by simp [k1, k0, Fin.ext_iff]
          have heq0 : k1.val = k0.val + 1 := by simp [k1, k0]
          simp only [hne1, heq0, hb1, ↓reduceIte, false_and, zero_sub, neg_mul,
            Finset.sum_neg_distrib]
          by_cases hj : j ≤ k0
          · simp only [hj, ↓reduceIte, Matrix.mul_apply, k0]
          · simp [hj]
        · have hib : k1 ≠ b := Ne.symm hb1
          have hb0' : b.val ≠ k := fun h ↦ hb0 (Fin.ext h)
          have hib' : k1.val ≠ b.val + 1 := by simp only [k1]; omega
          simp [hib, hib', hb1, hb0]
    rw [Finset.sum_congr rfl fun b _ ↦ hsplit b]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj_eq : j = k1
    · subst hj_eq
      have hnotle : ¬(k1 ≤ k0) := by simp [k1, k0, Fin.le_def]
      simp [hnotle, k1, Matrix.one_apply, Matrix.ltvStateTransition_self]
    · by_cases hj_le : j ≤ k0
      · have hj_le1 : j ≤ k1 := le_trans hj_le (by simp [k0, k1, Fin.le_def])
        have hstep := Matrix.ltvStateTransition_succ_left A
          (show d * t + j.val ≤ d * t + k by
            have : j.val ≤ k := hj_le
            omega)
        have hidx : d * t + (k + 1) = (d * t + k) + 1 := by ring
        simp [hj_le1, hj_le, hidx, hstep, Ne.symm hj_eq]
      · have hj_not1 : ¬(j ≤ k1) := by
          simp only [k0, k1, Fin.le_def] at hj_le ⊢
          have hj_ne1 : j.val ≠ k + 1 := fun h ↦ hj_eq (Fin.ext h)
          omega
        simp [hj_le, hj_not1, Ne.symm hj_eq]

/-- Invertibility of $\hat{A}_t$ and equality $\hat{A}_t^{-1} = \text{liftedStateBlockMatInv}$. -/
theorem isUnit_liftedStateBlockMat (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    IsUnit (liftedStateBlockMat A d t) := by
  have hdet : IsUnit (liftedStateBlockMat A d t).det := by
    have h1 := congrArg Matrix.det (liftedStateBlockMat_mul_inv A d t)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

/-- Closed-form inverse formula $(\hat{A}_t)^{-1} = \text{liftedStateBlockMatInv A d t}$. -/
theorem inv_liftedStateBlockMat_eq (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    (liftedStateBlockMat A d t)⁻¹ = liftedStateBlockMatInv A d t :=
  Matrix.inv_eq_right_inv (liftedStateBlockMat_mul_inv A d t)

/-- Lifted input matrix $\hat{B}_t$ in `\eqref{eq:Bhat}`. -/
def liftedInputBlockMat (B : ℕ → Matrix n m ℝ) (d t : ℕ) :
    Matrix (Fin (d + 1) × n) (Fin d × m) ℝ :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 then B (d * t + q.1.val) p.2 q.2 else 0

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Definitional unfolding of `liftedInputBlockMat`. -/
theorem liftedInputBlockMat_def (B : ℕ → Matrix n m ℝ) (d t : ℕ) :
    liftedInputBlockMat B d t =
      Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 then B (d * t + q.1.val) p.2 q.2 else 0 := by rfl

omit [DecidableEq m] in
/-- Shorthand stage dynamics `\eqref{eq:dynamics_shorthand}`:
$\hat{A}_t \bar{x}_t = \hat{B}_t \hat{u}_t + [\tilde{x}_t^\top, 0_{1, nd}]^\top$. -/
theorem liftedDynamics_shorthand (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) (d t : ℕ) :
    (liftedStateBlockMat A d t).mulVec (liftedStackedState (Matrix.ltvTrajectory A B ξ u) d t) =
      (liftedInputBlockMat B d t).mulVec (liftedInput u d t) +
        (liftedTopSelector d)ᵀ.mulVec (liftedState (Matrix.ltvTrajectory A B ξ u) d t) := by
  ext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, liftedStateBlockMat, liftedStackedState,
    liftedInputBlockMat, liftedTopSelector, liftedInput, liftedState,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.transpose_apply,
    Pi.add_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Prod.mk.injEq]
  cases hi : i.val with
  | zero =>
    have hi0 : i = ⟨0, Nat.succ_pos d⟩ := Fin.ext hi
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩]
    · simp [hi0]
    · intro k _ hk
      have hk0 : (0 : Fin (d + 1)) ≠ k := fun h ↦ hk (h.symm.trans (Fin.zero_eta.symm))
      simp [hi0, hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k =>
    have hk_lt : k < d := by omega
    let k0 : Fin (d + 1) := ⟨k, by omega⟩
    let k1 : Fin (d + 1) := ⟨k + 1, by omega⟩
    have hi1 : i = k1 := Fin.ext hi
    simp only [hi1]
    have hsum1 :
        (∑ j : Fin (d + 1), ∑ c : n,
          ((if k1 = j ∧ r = c then (1 : ℝ) else 0) -
            if k1.val = j.val + 1 then A (d * t + j.val) r c else 0) *
            Matrix.ltvTrajectory A B ξ u (d * t + j.val) c) =
        Matrix.ltvTrajectory A B ξ u (d * t + (k + 1)) r -
          ∑ c : n, A (d * t + k) r c * Matrix.ltvTrajectory A B ξ u (d * t + k) c := by
      have hterm : ∀ j : Fin (d + 1),
          (∑ c : n,
            ((if k1 = j ∧ r = c then (1 : ℝ) else 0) -
              if k1.val = j.val + 1 then A (d * t + j.val) r c else 0) *
              Matrix.ltvTrajectory A B ξ u (d * t + j.val) c) =
          (if j = k1 then Matrix.ltvTrajectory A B ξ u (d * t + (k + 1)) r else 0) -
          (if j = k0 then
            ∑ c : n, A (d * t + k) r c * Matrix.ltvTrajectory A B ξ u (d * t + k) c
          else 0) := by
        intro j
        by_cases hj1 : j = k1
        · subst hj1
          have hne0 : k1 ≠ k0 := by simp [k1, k0, Fin.ext_iff]
          simp [hne0, k1]
        · by_cases hj0 : j = k0
          · subst hj0
            have hne1 : k1 ≠ k0 := by simp [k1, k0, Fin.ext_iff]
            have heq0 : k1.val = k0.val + 1 := by simp [k1, k0]
            simp only [hne1, heq0, hj1, ↓reduceIte, false_and, zero_sub, neg_mul,
              Finset.sum_neg_distrib, k0]
          · have hj1' : k1 ≠ j := Ne.symm hj1
            have hj0' : k1.val ≠ j.val + 1 := by
              have hj0'' : j.val ≠ k := fun h ↦ hj0 (Fin.ext h)
              simp only [k1]; omega
            simp [hj1, hj0, hj1', hj0']
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum2 :
        (∑ j : Fin d, ∑ c : m,
          (if k1.val = j.val + 1 then B (d * t + j.val) r c else 0) *
            u (d * t + j.val) c) =
        ∑ c : m, B (d * t + k) r c * u (d * t + k) c := by
      rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
      · simp [k1]
      · intro j _ hj
        have hjk : k1.val ≠ j.val + 1 := by
          have hjk' : j.val ≠ k := fun h ↦ hj (Fin.ext h)
          simp only [k1]; omega
        simp [hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2]
    have hstep := congrFun (Matrix.ltvTrajectory_succ A B ξ u (d * t + k)) r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hstep
    rw [show d * t + (k + 1) = (d * t + k) + 1 by ring, hstep]
    simp

/-- Lifted state-transition matrix $\Phi_t$ (`\eqref{eq:phi_compact}`). -/
def liftedPhi (A : ℕ → Matrix n n ℝ) (d t : ℕ) : Matrix n n ℝ :=
  liftedBotSelector d * (liftedStateBlockMat A d t)⁻¹ * (liftedTopSelector d)ᵀ

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedPhi`. -/
theorem liftedPhi_def (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedPhi A d t =
      liftedBotSelector d * (liftedStateBlockMat A d t)⁻¹ * (liftedTopSelector d)ᵀ := by rfl

/-- Lifted $d$-step controllability matrix $\Gamma_t$ (`\eqref{eq:gamma_compact}`). -/
def liftedGamma (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d t : ℕ) :
    Matrix n (Fin d × m) ℝ :=
  liftedBotSelector d * (liftedStateBlockMat A d t)⁻¹ * liftedInputBlockMat B d t

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedGamma`. -/
theorem liftedGamma_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d t : ℕ) :
    liftedGamma A B d t =
      liftedBotSelector d * (liftedStateBlockMat A d t)⁻¹ * liftedInputBlockMat B d t := by rfl

/-- Explicit product form
$\Phi_t = A_{d(t+1)-1} \cdots A_{dt} = \text{Matrix.ltvStateTransition } A (d(t+1)) (dt)$. -/
theorem liftedPhi_eq_ltvStateTransition (A : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedPhi A d t = Matrix.ltvStateTransition A (d * (t + 1)) (d * t) := by
  ext r c
  rw [liftedPhi, inv_liftedStateBlockMat_eq]
  simp only [Matrix.mul_apply, liftedBotSelector, liftedStateBlockMatInv, liftedTopSelector,
    Matrix.of_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩]
  · simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
    · simp only [Fin.zero_eta, zero_le, ↓reduceIte, true_and, add_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      rw [show d * t + d = d * (t + 1) by ring]
    · intro p _ hp
      have hpd : p.val ≠ d := fun h ↦ hp (Fin.ext h)
      simp [hpd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have hq0 : q.val ≠ 0 := fun h ↦ hq (Fin.ext h)
    simp [hq0]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype m] [DecidableEq m] in
/-- Entrywise formula for the $d$-step controllability matrix $\Gamma_t$:
block $j$ of $\Gamma_t$ equals $\Phi(d(t+1), dt + j + 1) B_{dt + j}$. -/
theorem liftedGamma_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d t : ℕ)
    (r : n) (q : Fin d × m) :
    liftedGamma A B d t r q =
      (Matrix.ltvStateTransition A (d * (t + 1)) (d * t + q.1.val + 1) *
        B (d * t + q.1.val)) r q.2 := by
  classical
  rw [liftedGamma, inv_liftedStateBlockMat_eq]
  simp only [Matrix.mul_apply, liftedBotSelector, liftedStateBlockMatInv, liftedInputBlockMat,
    Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    rw [Fintype.sum_prod_type]
    have hbot : ∀ p : Fin (d + 1),
        (∑ x : n,
          (if p.val = d ∧ r = x then (1 : ℝ) else 0) *
            if (⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩ : Fin (d + 1)) ≤ p then
              Matrix.ltvStateTransition A (d * t + p.val) (d * t + (q.1.val + 1)) x y
            else 0) =
        if p = ⟨d, Nat.lt_succ_self d⟩ then
          Matrix.ltvStateTransition A (d * t + d) (d * t + (q.1.val + 1)) r y
        else 0 := fun p ↦ by
      by_cases hp : p = ⟨d, Nat.lt_succ_self d⟩
      · subst hp
        have hle :
            (⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩ : Fin (d + 1)) ≤
              ⟨d, Nat.lt_succ_self d⟩ := by
          simp only [Fin.le_def]; omega
        simp [hle]
      · have hpd : p.val ≠ d := fun h ↦ hp (Fin.ext h)
        simp [hp, hpd]
    simp only [hbot, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show d * t + d = d * (t + 1) by ring,
      show d * t + (q.1.val + 1) = d * t + q.1.val + 1 by ring]
  · intro p _ hp
    have hpq : p.val ≠ q.1.val + 1 := fun h ↦ hp (Fin.ext h)
    simp [hpq]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq m] in
/-- **Lemma 2 (`\eqref{eq:new_dynamics}`)**: the lifted state evolves according to
$\tilde{x}_{t+1} = \Phi_t \tilde{x}_t + \Gamma_t \hat{u}_t$. -/
theorem liftedTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) (d t : ℕ) :
    liftedState (Matrix.ltvTrajectory A B ξ u) d (t + 1) =
      (liftedPhi A d t).mulVec (liftedState (Matrix.ltvTrajectory A B ξ u) d t) +
        (liftedGamma A B d t).mulVec (liftedInput u d t) := by
  classical
  have hdyn := liftedDynamics_shorthand A B ξ u d t
  have hinv_mul :
      liftedStackedState (Matrix.ltvTrajectory A B ξ u) d t =
        (liftedStateBlockMat A d t)⁻¹.mulVec
          ((liftedInputBlockMat B d t).mulVec (liftedInput u d t) +
            (liftedTopSelector d)ᵀ.mulVec (liftedState (Matrix.ltvTrajectory A B ξ u) d t)) := by
    rw [← hdyn, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_liftedStateBlockMat A d t)),
      Matrix.one_mulVec]
  have hbot_state :
      (liftedBotSelector d).mulVec (liftedStackedState (Matrix.ltvTrajectory A B ξ u) d t) =
        liftedState (Matrix.ltvTrajectory A B ξ u) d (t + 1) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, liftedBotSelector, liftedStackedState, liftedState,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last d)]
    · simp only [Fin.val_last, ↓reduceIte, true_and, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      rw [show d * t + d = d * (t + 1) by ring]
    · intro p _ hp
      have hpd : p.val ≠ d := fun h ↦ hp (Fin.ext h)
      simp [hpd]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hbot_state, hinv_mul, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change (liftedGamma A B d t).mulVec (liftedInput u d t) +
      (liftedPhi A d t).mulVec (liftedState (Matrix.ltvTrajectory A B ξ u) d t) = _
  exact add_comm _ _

end LiftedDynamics

/-! ### Lifted Cost Rewrite and LDU Equivalence (Lemmas 3 & 4) -/

section LiftedCostAndEquivalence

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Lifted output matrix
$\hat{C}_t := \begin{bmatrix} \bigoplus_{j=0}^{d-1} Q_{dt+j}^{1/2} & 0_{nd, n} \end{bmatrix}$
(`\eqref{eq:ChatRhat}`). -/
def liftedOutputBlockMat (Q : ℕ → Matrix n n ℝ) (d t : ℕ) :
    Matrix (Fin d × n) (Fin (d + 1) × n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.val = q.1.val then CFC.sqrt (Q (d * t + p.1.val)) p.2 q.2 else 0

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedOutputBlockMat`. -/
theorem liftedOutputBlockMat_def (Q : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedOutputBlockMat Q d t =
      Matrix.of fun p q ↦
        if p.1.val = q.1.val then CFC.sqrt (Q (d * t + p.1.val)) p.2 q.2 else 0 := by rfl

/-- Lifted input cost matrix $\hat{R}_t := \bigoplus_{j=0}^{d-1} R_{dt+j}$
(`\eqref{eq:ChatRhat}`). -/
def liftedControlCost (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    Matrix (Fin d × m) (Fin d × m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then R (d * t + p.1.val) p.2 q.2 else 0

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- Definitional unfolding of `liftedControlCost`. -/
theorem liftedControlCost_def (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedControlCost R d t =
      Matrix.of fun p q ↦ if p.1 = q.1 then R (d * t + p.1.val) p.2 q.2 else 0 := by rfl

/-- $d$-step observability matrix $\Xi_t := \hat{C}_t \hat{A}_t^{-1} [I_n^\top, 0]^\top$
(`\eqref{eq:xi_compact}`). -/
def liftedXi (A : ℕ → Matrix n n ℝ) (Q : ℕ → Matrix n n ℝ) (d t : ℕ) :
    Matrix (Fin d × n) n ℝ :=
  liftedOutputBlockMat Q d t * (liftedStateBlockMat A d t)⁻¹ * (liftedTopSelector d)ᵀ

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedXi`. -/
theorem liftedXi_def (A : ℕ → Matrix n n ℝ) (Q : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedXi A Q d t =
      liftedOutputBlockMat Q d t * (liftedStateBlockMat A d t)⁻¹ * (liftedTopSelector d)ᵀ := by rfl

/-- Input-to-output matrix $\Delta_t := \hat{C}_t \hat{A}_t^{-1} \hat{B}_t$
(`\eqref{eq:delta_compact}`). -/
def liftedDelta (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (d t : ℕ) :
    Matrix (Fin d × n) (Fin d × m) ℝ :=
  liftedOutputBlockMat Q d t * (liftedStateBlockMat A d t)⁻¹ * liftedInputBlockMat B d t

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedDelta`. -/
theorem liftedDelta_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (d t : ℕ) :
    liftedDelta A B Q d t =
      liftedOutputBlockMat Q d t * (liftedStateBlockMat A d t)⁻¹ *
        liftedInputBlockMat B d t := by rfl

/-- Block entry formula for $\Xi_t$ (`\eqref{eq:xi_def}`):
row block $j$ of $\Xi_t$ is $Q_{dt + j}^{1/2} \Phi(dt + j, dt)$. -/
theorem liftedXi_apply (A : ℕ → Matrix n n ℝ) (Q : ℕ → Matrix n n ℝ) (d t : ℕ)
    (p : Fin d × n) (c : n) :
    liftedXi A Q d t p c =
      (CFC.sqrt (Q (d * t + p.1.val)) *
        Matrix.ltvStateTransition A (d * t + p.1.val) (d * t)) p.2 c := by
  rw [liftedXi, inv_liftedStateBlockMat_eq]
  simp only [Matrix.mul_apply, liftedOutputBlockMat, liftedStateBlockMatInv, liftedTopSelector,
    Matrix.of_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp only [Fin.val_zero, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1.castSucc]
    · simp
    · intro q _ hq
      have hqp : p.1.val ≠ q.val := fun h ↦ hq (Fin.ext h.symm)
      simp [hqp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have hq0 : q.val ≠ 0 := fun h ↦ hq (Fin.ext h)
    simp [hq0]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype m] [DecidableEq m] in
/-- Block entry formula for $\Delta_t$:
for $i, j : \text{Fin } d$, block $(i, j)$ of $\Delta_t$ is
$Q_{dt+i}^{1/2} \Phi(dt + i, dt + j + 1) B_{dt + j}$ if $j < i$, and $0$ if $i \le j$. -/
theorem liftedDelta_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (d t : ℕ) (p : Fin d × n) (q : Fin d × m) :
    liftedDelta A B Q d t p q =
      if q.1 < p.1 then
        (CFC.sqrt (Q (d * t + p.1.val)) *
          Matrix.ltvStateTransition A (d * t + p.1.val) (d * t + q.1.val + 1) *
          B (d * t + q.1.val)) p.2 q.2
      else 0 := by
  classical
  rw [liftedDelta, inv_liftedStateBlockMat_eq]
  simp only [Matrix.mul_apply, liftedOutputBlockMat, liftedStateBlockMatInv, liftedInputBlockMat,
    Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩]
  · simp only [↓reduceIte, mul_ite, mul_zero]
    by_cases hqp : q.1 < p.1
    · simp only [hqp, ↓reduceIte]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine congrArg (fun z : ℝ ↦ z * B (d * t + q.1.val) y q.2) ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem p.1.castSucc (Finset.mem_univ _)]
      · have hcast : p.1.val = (p.1.castSucc).val := by rfl
        have hle :
            (⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩ : Fin (d + 1)) ≤ p.1.castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; exact hqp
        simp only [← hcast, hle, ↓reduceIte, Nat.add_assoc]
      · intro k _ hk
        have hkp : p.1.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [hkp]
    · simp only [hqp, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hzero :
          (∑ x : Fin (d + 1) × n,
            if (⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩ : Fin (d + 1)) ≤ x.1 then
              (if p.1.val = x.1.val then CFC.sqrt (Q (d * t + p.1.val)) p.2 x.2 else 0) *
                Matrix.ltvStateTransition A (d * t + x.1.val) (d * t + (q.1.val + 1)) x.2 y
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hle : (⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩ : Fin (d + 1)) ≤ x.1
        · have hne : p.1.val ≠ x.1.val := by simp only [Fin.le_def] at hle; omega
          simp [hle, hne]
        · simp [hle]
      rw [hzero, zero_mul]
  · intro k _ hk
    have hkq : k.val ≠ q.1.val + 1 := fun h ↦ hk (Fin.ext h)
    simp [hkq]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype m] [DecidableEq m] in
/-- Positive definiteness of $\hat{R}_t = \bigoplus_{j=0}^{d-1} R_{dt+j}$
when each $R_k \succ 0$. -/
theorem posDef_liftedControlCost [Finite m] (R : ℕ → Matrix m m ℝ)
    (hR : ∀ k, (R k).PosDef) (d t : ℕ) :
    (liftedControlCost R d t).PosDef := by
  classical
  have := Fintype.ofFinite m
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, liftedControlCost, Matrix.of_apply, RCLike.star_def]
    by_cases hpq : p.1 = q.1
    · simp only [hpq, ↓reduceIte]
      exact (hR _).isHermitian.isSymm.apply p.2 q.2
    · simp [hpq, Ne.symm hpq]
  · simp only [star_trivial]
    have hsum_eq : v ⬝ᵥ (liftedControlCost R d t).mulVec v =
        ∑ j : Fin d, (fun i ↦ v (j, i)) ⬝ᵥ (R (d * t + j.val)).mulVec (fun i ↦ v (j, i)) := by
      simp only [dotProduct, Matrix.mulVec, liftedControlCost, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [↓reduceIte]
      · intro k _ hk
        simp only [Ne.symm hk, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    have hne : ∃ j : Fin d, (fun i ↦ v (j, i)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext fun p ↦ congrFun (hall p.1) p.2)
    obtain ⟨j₀, hj₀⟩ := hne
    refine Finset.sum_pos' (fun j _ ↦ (hR _).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, ?_⟩
    have hq := (hR (d * t + j₀.val)).re_dotProduct_pos hj₀
    simpa using hq

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : α → ℝ) (w : β → ℝ) :
    v ⬝ᵥ M.mulVec w = Mᵀ.mulVec v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

omit [DecidableEq m] in
/-- **Lemma 3 (`\label{lemma:new_cost}`, finite-horizon form)**: for any horizon $d \cdot T$ and
$Q_k \succeq 0$, the finite-horizon LQ cost `\eqref{eq:opt_problem}` equals the lifted quadratic
cost with cross-terms `\eqref{eq:new_cost}`. -/
theorem lqrTimeVaryingFiniteCost_mul_eq_cross (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (hQ : ∀ k, (Q k).PosSemidef)
    (Pf : Matrix n n ℝ) (d T : ℕ) (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    Matrix.ltvLqrCost A B Q R Pf (d * T) ξ u =
      (∑ t ∈ Finset.range T,
        let xtilde := liftedState (Matrix.ltvTrajectory A B ξ u) d t
        let uhat := liftedInput u d t
        let Xi := liftedXi A Q d t
        let Delta := liftedDelta A B Q d t
        let Rhat := liftedControlCost R d t
        xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde +
          uhat ⬝ᵥ (Rhat + Deltaᵀ * Delta).mulVec uhat +
          xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat +
          uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde) +
        liftedState (Matrix.ltvTrajectory A B ξ u) d T ⬝ᵥ
          Pf.mulVec (liftedState (Matrix.ltvTrajectory A B ξ u) d T) := by
  classical
  rw [Matrix.ltvLqrCost_def]
  congr 1
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hrange : Finset.range (d * (T + 1)) =
        Finset.range (d * T) ∪ Finset.Ico (d * T) (d * (T + 1)) := by
      have hle : d * T ≤ d * (T + 1) := Nat.mul_le_mul_left d (Nat.le_succ T)
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (d * T)) (Finset.Ico (d * T) (d * (T + 1))) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hrange, Finset.sum_union hdisj]
    congr 1
    -- Stage `T` block sum over `k ∈ [d * T, d * (T + 1))`
    have hdT : d * (T + 1) = d * T + d := by ring
    have hIco : ∑ k ∈ Finset.Ico (d * T) (d * (T + 1)),
        (Matrix.ltvTrajectory A B ξ u k ⬝ᵥ (Q k).mulVec (Matrix.ltvTrajectory A B ξ u k) +
          u k ⬝ᵥ (R k).mulVec (u k)) =
        ∑ j : Fin d,
          (Matrix.ltvTrajectory A B ξ u (d * T + j.val) ⬝ᵥ
              (Q (d * T + j.val)).mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) +
            u (d * T + j.val) ⬝ᵥ (R (d * T + j.val)).mulVec (u (d * T + j.val))) := by
      refine (Finset.sum_bij (fun (j : Fin d) _ ↦ d * T + j.val) ?_ ?_ ?_ ?_).symm
      · intro j _; have hj := j.isLt; simp only [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt; exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨⟨k - d * T, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro _ _; rfl
    rw [hIco]
    let xbar := liftedStackedState (Matrix.ltvTrajectory A B ξ u) d T
    let xtilde := liftedState (Matrix.ltvTrajectory A B ξ u) d T
    let uhat := liftedInput u d T
    let Chat := liftedOutputBlockMat Q d T
    let Rhat := liftedControlCost R d T
    let Xi := liftedXi A Q d T
    let Delta := liftedDelta A B Q d T
    let w : Fin d × n → ℝ := Chat.mulVec xbar
    have hw_eq : w = Xi.mulVec xtilde + Delta.mulVec uhat := by
      have hdyn := liftedDynamics_shorthand A B ξ u d T
      have hxbar : xbar = (liftedStateBlockMat A d T)⁻¹.mulVec
          ((liftedInputBlockMat B d T).mulVec uhat + (liftedTopSelector d)ᵀ.mulVec xtilde) := by
        dsimp [xbar, uhat, xtilde]
        rw [← hdyn, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _
            ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_liftedStateBlockMat A d T)),
          Matrix.one_mulVec]
      dsimp [w, Xi, Delta]
      rw [hxbar, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      change (liftedDelta A B Q d T).mulVec uhat + (liftedXi A Q d T).mulVec xtilde = _
      exact add_comm _ _
    have hww : w ⬝ᵥ w = ∑ j : Fin d,
        Matrix.ltvTrajectory A B ξ u (d * T + j.val) ⬝ᵥ
          (Q (d * T + j.val)).mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) := by
      dsimp [w, dotProduct]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let Cj := CFC.sqrt (Q (d * T + j.val))
      have hCj_symm : Cj.IsSymm :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm
      have hCj_sq : Cj * Cj = Q (d * T + j.val) :=
        CFC.sqrt_mul_sqrt_self _ (hQ _).nonneg
      have hwi : ∀ r : n, Chat.mulVec xbar (j, r) =
          Cj.mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) r := fun r ↦ by
        simp only [Matrix.mulVec, dotProduct, Chat, liftedOutputBlockMat, xbar,
          liftedStackedState, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j.castSucc]
        · simp [Cj]
        · intro k _ hk
          have hjk : j.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
          simp [hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [hwi]
      calc (∑ r : n, Cj.mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) r *
              Cj.mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) r)
          = (Cj.mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val))) ⬝ᵥ
              (Cj.mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val))) := by rfl
        _ = Matrix.ltvTrajectory A B ξ u (d * T + j.val) ⬝ᵥ
              (Cjᵀ * Cj).mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) := by
              rw [dotProduct_mulVec_eq, dotProduct_comm, Matrix.mulVec_mulVec]
        _ = Matrix.ltvTrajectory A B ξ u (d * T + j.val) ⬝ᵥ
              (Q (d * T + j.val)).mulVec (Matrix.ltvTrajectory A B ξ u (d * T + j.val)) := by
              rw [hCj_symm.eq, hCj_sq]
    have huRu : uhat ⬝ᵥ Rhat.mulVec uhat =
        ∑ j : Fin d, u (d * T + j.val) ⬝ᵥ (R (d * T + j.val)).mulVec (u (d * T + j.val)) := by
      dsimp [uhat, Rhat, liftedInput, liftedControlCost, dotProduct]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [↓reduceIte]; rfl
      · intro k _ hk
        simp only [Ne.symm hk, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_add_distrib, ← hww, ← huRu, hw_eq]
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : (Xi.mulVec xtilde) ⬝ᵥ (Xi.mulVec xtilde) = xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde := by
      rw [dotProduct_mulVec_eq, dotProduct_comm, Matrix.mulVec_mulVec]
    have h2 : (Delta.mulVec uhat) ⬝ᵥ (Delta.mulVec uhat) =
        uhat ⬝ᵥ (Deltaᵀ * Delta).mulVec uhat := by
      rw [dotProduct_mulVec_eq, dotProduct_comm, Matrix.mulVec_mulVec]
    have h3 : (Xi.mulVec xtilde) ⬝ᵥ (Delta.mulVec uhat) =
        uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde := by
      rw [dotProduct_mulVec_eq, dotProduct_comm, Matrix.mulVec_mulVec]
    have h4 : (Delta.mulVec uhat) ⬝ᵥ (Xi.mulVec xtilde) =
        xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat := by
      rw [dotProduct_mulVec_eq, dotProduct_comm, Matrix.mulVec_mulVec]
    dsimp only
    rw [h1, h2, h3, h4, Matrix.add_mulVec, dotProduct_add]
    ring

/-- Lifted input cost matrix $\tilde{R}_t := \hat{R}_t + \Delta_t^\top \Delta_t$
(`\eqref{eq:tilde_r}`). -/
def liftedR (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    Matrix (Fin d × m) (Fin d × m) ℝ :=
  liftedControlCost R d t + (liftedDelta A B Q d t)ᵀ * liftedDelta A B Q d t

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedR`. -/
theorem liftedR_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedR A B Q R d t =
      liftedControlCost R d t + (liftedDelta A B Q d t)ᵀ * liftedDelta A B Q d t := by rfl

omit [Fintype m] [DecidableEq m] in
/-- Positive definiteness of $\tilde{R}_t$ when $R_k \succ 0$. -/
theorem posDef_liftedR [Finite m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (hR : ∀ k, (R k).PosDef) (d t : ℕ) :
    (liftedR A B Q R d t).PosDef := by
  classical
  have := Fintype.ofFinite m
  have hDtD : ((liftedDelta A B Q d t)ᵀ * liftedDelta A B Q d t).PosSemidef := by
    have heq : (liftedDelta A B Q d t)ᵀ * liftedDelta A B Q d t =
        (liftedDelta A B Q d t)ᴴ * liftedDelta A B Q d t := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact (posDef_liftedControlCost R hR d t).add_posSemidef hDtD

/-- Lifted state cost matrix
$\tilde{Q}_t := \Xi_t^\top \Xi_t - \Xi_t^\top \Delta_t \tilde{R}_t^{-1} \Delta_t^\top \Xi_t$
(`\eqref{eq:tilde_q}`). -/
def liftedQ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    Matrix n n ℝ :=
  let Xi := liftedXi A Q d t
  let Delta := liftedDelta A B Q d t
  let Rt := liftedR A B Q R d t
  Xiᵀ * Xi - Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi

/-- Definitional unfolding of `liftedQ`. -/
theorem liftedQ_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedQ A B Q R d t =
      (liftedXi A Q d t)ᵀ * liftedXi A Q d t -
        (liftedXi A Q d t)ᵀ * liftedDelta A B Q d t *
          (liftedR A B Q R d t)⁻¹ * (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t := by rfl

/-- Lifted state transition matrix
$\tilde{A}_t := \Phi_t - \Gamma_t \tilde{R}_t^{-1} \Delta_t^\top \Xi_t$
(`\eqref{eq:tilde_a}`). -/
def liftedA (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    Matrix n n ℝ :=
  liftedPhi A d t -
    liftedGamma A B d t * (liftedR A B Q R d t)⁻¹ * (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t

/-- Definitional unfolding of `liftedA`. -/
theorem liftedA_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ) :
    liftedA A B Q R d t =
      liftedPhi A d t -
        liftedGamma A B d t * (liftedR A B Q R d t)⁻¹ *
          (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t := by rfl

/-- Lifted input matrix $\tilde{B}_t := \Gamma_t$ (`\eqref{eq:tilde_b}`). -/
def liftedB (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d t : ℕ) :
    Matrix n (Fin d × m) ℝ :=
  liftedGamma A B d t

omit [Fintype m] [DecidableEq m] in
/-- Definitional unfolding of `liftedB`. -/
theorem liftedB_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (d t : ℕ) :
    liftedB A B d t = liftedGamma A B d t := by rfl

/-- Lifted control transformation
$\tilde{u}_t := \tilde{R}_t^{-1} \Delta_t^\top \Xi_t \tilde{x}_t + \hat{u}_t$
(`\eqref{eq:tilde_v}`). -/
def liftedInputTransform (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ)
    (xtilde : n → ℝ) (uhat : Fin d × m → ℝ) : Fin d × m → ℝ :=
  ((liftedR A B Q R d t)⁻¹ * (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t).mulVec xtilde + uhat

/-- Definitional unfolding of `liftedInputTransform`. -/
theorem liftedInputTransform_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ)
    (xtilde : n → ℝ) (uhat : Fin d × m → ℝ) :
    liftedInputTransform A B Q R d t xtilde uhat =
      ((liftedR A B Q R d t)⁻¹ * (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t).mulVec xtilde +
        uhat := by rfl

/-- Inverse lifted control transformation
$\hat{u}_t = \tilde{u}_t - \tilde{R}_t^{-1} \Delta_t^\top \Xi_t \tilde{x}_t$. -/
def liftedInputTransformInv (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ)
    (xtilde : n → ℝ) (utilde : Fin d × m → ℝ) : Fin d × m → ℝ :=
  utilde - ((liftedR A B Q R d t)⁻¹ * (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t).mulVec xtilde

/-- Definitional unfolding of `liftedInputTransformInv`. -/
theorem liftedInputTransformInv_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d t : ℕ)
    (xtilde : n → ℝ) (utilde : Fin d × m → ℝ) :
    liftedInputTransformInv A B Q R d t xtilde utilde =
      utilde -
        ((liftedR A B Q R d t)⁻¹ * (liftedDelta A B Q d t)ᵀ * liftedXi A Q d t).mulVec
          xtilde := by rfl

/-- Single-stage LDU quadratic completion-of-squares identity (`\eqref{eq:ldu_decomp}`):
for $R_k \succ 0$, the cross-term stage quadratic form equals
$\tilde{x}_t^\top \tilde{Q}_t \tilde{x}_t + \tilde{u}_t^\top \tilde{R}_t \tilde{u}_t$. -/
theorem lifted_ldu_decomp (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (hR : ∀ k, (R k).PosDef)
    (d t : ℕ) (xtilde : n → ℝ) (uhat : Fin d × m → ℝ) :
    let Xi := liftedXi A Q d t
    let Delta := liftedDelta A B Q d t
    let Rhat := liftedControlCost R d t
    let utilde := liftedInputTransform A B Q R d t xtilde uhat
    xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde +
        uhat ⬝ᵥ (Rhat + Deltaᵀ * Delta).mulVec uhat +
        xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat +
        uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde =
      xtilde ⬝ᵥ (liftedQ A B Q R d t).mulVec xtilde +
        utilde ⬝ᵥ (liftedR A B Q R d t).mulVec utilde := by
  intro Xi Delta Rhat utilde
  let Rt := liftedR A B Q R d t
  have hRt : Rt.PosDef := posDef_liftedR A B Q R hR d t
  have hRt_symm : Rt.IsSymm := hRt.isHermitian.isSymm
  have hRt_inv : Rt * Rt⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Rt ((Matrix.isUnit_iff_isUnit_det Rt).mp hRt.isUnit)
  let K : Matrix (Fin d × m) n ℝ := Rt⁻¹ * Deltaᵀ * Xi
  have hRtK : Rt * K = Deltaᵀ * Xi := by
    dsimp [K]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRt_inv, Matrix.one_mul]
  have hKtRtK : Kᵀ * Rt * K = Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi := by
    have hKt : Kᵀ = Xiᵀ * Delta * Rt⁻¹ := by
      dsimp [K]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hRt_symm.inv.eq, Matrix.mul_assoc]
    rw [hKt, Matrix.mul_assoc (Xiᵀ * Delta * Rt⁻¹) Rt K, hRtK]
    simp only [Matrix.mul_assoc]
  have hutilde_expand :
      utilde ⬝ᵥ Rt.mulVec utilde =
        uhat ⬝ᵥ Rt.mulVec uhat +
          uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde +
          xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat +
          xtilde ⬝ᵥ (Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi).mulVec xtilde := by
    dsimp [utilde, liftedInputTransform]
    change (K.mulVec xtilde + uhat) ⬝ᵥ Rt.mulVec (K.mulVec xtilde + uhat) = _
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : uhat ⬝ᵥ Rt.mulVec (K.mulVec xtilde) = uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde := by
      rw [Matrix.mulVec_mulVec, hRtK]
    have h2 : (K.mulVec xtilde) ⬝ᵥ Rt.mulVec uhat = xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat := by
      have hsym :
          (K.mulVec xtilde) ⬝ᵥ Rt.mulVec uhat = uhat ⬝ᵥ Rt.mulVec (K.mulVec xtilde) := by
        rw [dotProduct_mulVec_eq, hRt_symm.eq, dotProduct_comm]
      rw [hsym, h1, dotProduct_mulVec_eq, dotProduct_comm,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    have h3 : (K.mulVec xtilde) ⬝ᵥ Rt.mulVec (K.mulVec xtilde) =
        xtilde ⬝ᵥ (Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi).mulVec xtilde := by
      calc (K.mulVec xtilde) ⬝ᵥ Rt.mulVec (K.mulVec xtilde)
          = (Rt.mulVec (K.mulVec xtilde)) ⬝ᵥ (K.mulVec xtilde) := dotProduct_comm _ _
        _ = Kᵀ.mulVec (Rt.mulVec (K.mulVec xtilde)) ⬝ᵥ xtilde := dotProduct_mulVec_eq K _ xtilde
        _ = xtilde ⬝ᵥ Kᵀ.mulVec (Rt.mulVec (K.mulVec xtilde)) := dotProduct_comm _ _
        _ = xtilde ⬝ᵥ (Kᵀ * Rt * K).mulVec xtilde := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = xtilde ⬝ᵥ (Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi).mulVec xtilde := by
              rw [hKtRtK]
    rw [h1, h2, h3]; ring
  rw [hutilde_expand]
  dsimp [liftedQ, liftedR]
  rw [Matrix.sub_mulVec, dotProduct_sub]
  change xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde +
      uhat ⬝ᵥ Rt.mulVec uhat +
      xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat + uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde =
    (xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde -
        xtilde ⬝ᵥ (Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi).mulVec xtilde) +
      (uhat ⬝ᵥ Rt.mulVec uhat + uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde +
        xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat +
        (xtilde ⬝ᵥ (Xiᵀ * Delta * Rt⁻¹ * Deltaᵀ * Xi).mulVec xtilde))
  ring

/-- **Lemma 4 (`\label{lemma:equivalence}`, Part 1 — Lifted trajectory match)**:
under $\tilde{u}_t = \text{liftedInputTransform } x_{dt} \hat{u}_t$, the decimated trajectory
$t \mapsto x_{dt}$ coincides with $(\tilde{A}_t, \tilde{B}_t, \tilde{u}_t)$. -/
theorem liftedTrajectory_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    let utilde : ℕ → Fin d × m → ℝ := fun t ↦
      liftedInputTransform A B Q R d t
        (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t)
    ∀ t : ℕ,
      liftedState (Matrix.ltvTrajectory A B ξ u) d t =
        Matrix.ltvTrajectory (liftedA A B Q R d) (liftedB A B d) ξ utilde t := by
  intro utilde t
  induction t with
  | zero => simp [liftedState]
  | succ t ih =>
    rw [liftedTrajectory_succ, Matrix.ltvTrajectory_succ, ← ih]
    dsimp [liftedA, liftedB, utilde, liftedInputTransform]
    rw [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    abel

/-- **Lemma 4 (`\label{lemma:equivalence}`, Part 2 — Lifted cost equivalence)**:
for $Q_k \succeq 0$, $R_k \succ 0$, and any horizon $d \cdot T$, the original LQ cost equals
the transformed lifted LQ cost `\eqref{eq:final_cost}`. -/
theorem lqrTimeVaryingFiniteCost_mul_eq_lifted (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (Pf : Matrix n n ℝ) (d T : ℕ) (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    let utilde : ℕ → Fin d × m → ℝ := fun t ↦
      liftedInputTransform A B Q R d t
        (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t)
    Matrix.ltvLqrCost A B Q R Pf (d * T) ξ u =
      Matrix.ltvLqrCost (liftedA A B Q R d) (liftedB A B d)
        (liftedQ A B Q R d) (liftedR A B Q R d) Pf T ξ utilde := by
  intro utilde
  rw [lqrTimeVaryingFiniteCost_mul_eq_cross A B Q R hQ Pf d T ξ u, Matrix.ltvLqrCost_def]
  have htraj := liftedTrajectory_eq A B Q R d ξ u
  rw [htraj T]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← htraj t]
  exact lifted_ldu_decomp A B Q R hR d t
    (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t)

omit [DecidableEq m] in
/-- Single-stage lifted quadratic cost with cross-terms at lifted time step `t`:
$\tilde{x}_t^\top \Xi_t^\top \Xi_t \tilde{x}_t +
\hat{u}_t^\top (\hat{R}_t + \Delta_t^\top \Delta_t) \hat{u}_t +
\tilde{x}_t^\top \Xi_t^\top \Delta_t \hat{u}_t +
\hat{u}_t^\top \Delta_t^\top \Xi_t \tilde{x}_t$. -/
def lqrLiftedCrossStageCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : ℝ :=
  let xtilde := liftedState (Matrix.ltvTrajectory A B ξ u) d t
  let uhat := liftedInput u d t
  let Xi := liftedXi A Q d t
  let Delta := liftedDelta A B Q d t
  let Rhat := liftedControlCost R d t
  xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde +
    uhat ⬝ᵥ (Rhat + Deltaᵀ * Delta).mulVec uhat +
    xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat +
    uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde

omit [DecidableEq m] in
/-- Definitional unfolding of `lqrLiftedCrossStageCost`. -/
theorem lqrLiftedCrossStageCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    lqrLiftedCrossStageCost A B Q R d ξ u t =
      let xtilde := liftedState (Matrix.ltvTrajectory A B ξ u) d t
      let uhat := liftedInput u d t
      let Xi := liftedXi A Q d t
      let Delta := liftedDelta A B Q d t
      let Rhat := liftedControlCost R d t
      xtilde ⬝ᵥ (Xiᵀ * Xi).mulVec xtilde +
        uhat ⬝ᵥ (Rhat + Deltaᵀ * Delta).mulVec uhat +
        xtilde ⬝ᵥ (Xiᵀ * Delta).mulVec uhat +
        uhat ⬝ᵥ (Deltaᵀ * Xi).mulVec xtilde := by rfl

omit [DecidableEq m] in
/-- Nonnegativity of each lifted cross-term stage cost when $Q_k \succeq 0$ and $R_k \succ 0$. -/
theorem lqrLiftedCrossStageCost_nonneg (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (d : ℕ) (ξ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    0 ≤ lqrLiftedCrossStageCost A B Q R d ξ u t := by
  have h1 := lqrTimeVaryingFiniteCost_mul_eq_cross A B Q R hQ 0 d (t + 1) ξ u
  have h0 := lqrTimeVaryingFiniteCost_mul_eq_cross A B Q R hQ 0 d t ξ u
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero] at h1 h0
  rw [Finset.sum_range_succ] at h1
  have hdiff : lqrLiftedCrossStageCost A B Q R d ξ u t =
      Matrix.ltvLqrCost A B Q R 0 (d * (t + 1)) ξ u -
        Matrix.ltvLqrCost A B Q R 0 (d * t) ξ u := by
    rw [lqrLiftedCrossStageCost_def]
    linarith
  rw [hdiff, Matrix.ltvLqrCost_def, Matrix.ltvLqrCost_def]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
  have hle : d * t ≤ d * (t + 1) := Nat.mul_le_mul_left d (Nat.le_succ t)
  have hsub : (∑ k ∈ Finset.range (d * (t + 1)),
      (Matrix.ltvTrajectory A B ξ u k ⬝ᵥ (Q k).mulVec (Matrix.ltvTrajectory A B ξ u k) +
        u k ⬝ᵥ (R k).mulVec (u k))) -
      (∑ k ∈ Finset.range (d * t),
        (Matrix.ltvTrajectory A B ξ u k ⬝ᵥ (Q k).mulVec (Matrix.ltvTrajectory A B ξ u k) +
          u k ⬝ᵥ (R k).mulVec (u k))) =
      ∑ k ∈ Finset.Ico (d * t) (d * (t + 1)),
        (Matrix.ltvTrajectory A B ξ u k ⬝ᵥ (Q k).mulVec (Matrix.ltvTrajectory A B ξ u k) +
          u k ⬝ᵥ (R k).mulVec (u k)) := by
    have hrange : Finset.range (d * (t + 1)) =
        Finset.range (d * t) ∪ Finset.Ico (d * t) (d * (t + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (d * t)) (Finset.Ico (d * t) (d * (t + 1))) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hrange, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsub]
  exact Finset.sum_nonneg fun k _ ↦
    add_nonneg ((hQ k).dotProduct_mulVec_nonneg _) ((hR k).posSemidef.dotProduct_mulVec_nonneg _)

omit [DecidableEq m] in
/-- Infinite-horizon lifted cross-term cost identity: for $d > 0$, $Q_k \succeq 0$, and
$R_k \succ 0$, the infinite-horizon LQ cost equals the `ENNReal` series of lifted cross-term
stage costs `lqrLiftedCrossStageCost`. -/
theorem lqrTimeVaryingInfiniteCost_eq_cross (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (d : ℕ) (hd : 0 < d) (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrTimeVaryingInfiniteCost A B Q R ξ u =
      ∑' t : ℕ, ENNReal.ofReal (lqrLiftedCrossStageCost A B Q R d ξ u t) := by
  rw [lqrTimeVaryingInfiniteCost_eq_iSup_finiteCost A B Q R hQ hR ξ u, ENNReal.tsum_eq_iSup_nat]
  have hpart : ∀ T : ℕ,
      (∑ t ∈ Finset.range T, ENNReal.ofReal (lqrLiftedCrossStageCost A B Q R d ξ u t)) =
        ENNReal.ofReal (Matrix.ltvLqrCost A B Q R 0 (d * T) ξ u) := fun T ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun t _ ↦ lqrLiftedCrossStageCost_nonneg A B Q R hQ hR d ξ u t)]
    congr 1
    have hcr := lqrTimeVaryingFiniteCost_mul_eq_cross A B Q R hQ 0 d T ξ u
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero] at hcr
    exact hcr.symm
  simp_rw [hpart]
  apply le_antisymm
  · refine iSup_le fun N ↦ le_iSup_of_le N ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Matrix.ltvLqrCost_def, Matrix.ltvLqrCost_def]
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ ?_)
    · exact Finset.range_mono (Nat.le_mul_of_pos_left N hd)
    · exact add_nonneg ((hQ k).dotProduct_mulVec_nonneg _)
        ((hR k).posSemidef.dotProduct_mulVec_nonneg _)
  · exact iSup_le fun T ↦
      le_iSup (fun N ↦ ENNReal.ofReal (Matrix.ltvLqrCost A B Q R 0 N ξ u)) (d * T)

/-- Forward input sequence map sending an original control sequence `u : ℕ → m → ℝ` to the
transformed lifted control sequence `utilde : ℕ → Fin d × m → ℝ`. -/
def liftedInputMap (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → Fin d × m → ℝ :=
  fun t ↦ liftedInputTransform A B Q R d t
    (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t)

/-- Definitional unfolding of `liftedInputMap`. -/
theorem liftedInputMap_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    liftedInputMap A B Q R d ξ u = fun t ↦ liftedInputTransform A B Q R d t
      (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t) := by rfl

/-- Stage-wise evaluation of `liftedInputMap`. -/
@[simp, grind =]
lemma liftedInputMap_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    liftedInputMap A B Q R d ξ u t =
      liftedInputTransform A B Q R d t
        (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t) := by rfl

/-- Closed-form inverse input sequence map sending a lifted control sequence
`utilde : ℕ → Fin d × m → ℝ` back to an original control sequence `u : ℕ → m → ℝ` when `0 < d`. -/
def liftedInputMapInv (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (utilde : ℕ → Fin d × m → ℝ) : ℕ → m → ℝ :=
  fun k i ↦
    liftedInputTransformInv A B Q R d (k / d)
      (Matrix.ltvTrajectory (liftedA A B Q R d) (liftedB A B d) ξ utilde (k / d))
      (utilde (k / d)) (⟨k % d, Nat.mod_lt k hd⟩, i)

/-- Definitional unfolding of `liftedInputMapInv`. -/
theorem liftedInputMapInv_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (utilde : ℕ → Fin d × m → ℝ) :
    liftedInputMapInv A B Q R d hd ξ utilde = fun k i ↦
      liftedInputTransformInv A B Q R d (k / d)
        (Matrix.ltvTrajectory (liftedA A B Q R d) (liftedB A B d) ξ utilde (k / d))
        (utilde (k / d)) (⟨k % d, Nat.mod_lt k hd⟩, i) := by rfl

/-- Coordinate-wise evaluation of `liftedInputMapInv`. -/
@[simp, grind =]
lemma liftedInputMapInv_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (utilde : ℕ → Fin d × m → ℝ) (k : ℕ) (i : m) :
    liftedInputMapInv A B Q R d hd ξ utilde k i =
      liftedInputTransformInv A B Q R d (k / d)
        (Matrix.ltvTrajectory (liftedA A B Q R d) (liftedB A B d) ξ utilde (k / d))
        (utilde (k / d)) (⟨k % d, Nat.mod_lt k hd⟩, i) := by rfl

/-- Bijection between original control sequences `ℕ → m → ℝ` and transformed lifted control
sequences `ℕ → Fin d × m → ℝ` for any lifting factor `0 < d`. -/
def liftedInputEquiv (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) : (ℕ → m → ℝ) ≃ (ℕ → Fin d × m → ℝ) where
  toFun := liftedInputMap A B Q R d ξ
  invFun := liftedInputMapInv A B Q R d hd ξ
  left_inv := fun u ↦ by
    funext k i
    rw [liftedInputMapInv_apply, liftedInputMap_apply]
    have htraj := liftedTrajectory_eq A B Q R d ξ u (k / d)
    rw [← liftedInputMap_def] at htraj
    rw [← htraj, liftedInputTransformInv_def, liftedInputTransform_def, add_sub_cancel_left,
      liftedInput_def]
    simp only [Nat.div_add_mod]
  right_inv := fun utilde ↦ by
    let u : ℕ → m → ℝ := liftedInputMapInv A B Q R d hd ξ utilde
    have hu_stage : ∀ t : ℕ,
        liftedInput u d t =
          liftedInputTransformInv A B Q R d t
            (Matrix.ltvTrajectory (liftedA A B Q R d) (liftedB A B d) ξ utilde t)
            (utilde t) := fun t ↦ by
      funext ⟨j, i⟩
      rw [liftedInput_def]
      dsimp only [u]
      rw [liftedInputMapInv_apply]
      have hdiv : (d * t + j.val) / d = t := by
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (d * t + j.val) % d = j.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hfin : (⟨(d * t + j.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = j := Fin.ext hmod
      rw [hdiv, hfin]
    have htraj : ∀ t : ℕ,
        liftedState (Matrix.ltvTrajectory A B ξ u) d t =
          Matrix.ltvTrajectory (liftedA A B Q R d) (liftedB A B d) ξ utilde t := by
      intro t
      induction t with
      | zero => simp [liftedState]
      | succ t ih =>
        rw [liftedTrajectory_succ, Matrix.ltvTrajectory_succ, ih, hu_stage t]
        dsimp [liftedA, liftedB, liftedInputTransformInv]
        rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
        abel
    funext t
    rw [liftedInputMap_apply, htraj t, hu_stage t, liftedInputTransform_def,
      liftedInputTransformInv_def, add_sub_cancel]

/-- Forward evaluation of `liftedInputEquiv`. -/
@[simp, grind =]
lemma liftedInputEquiv_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    liftedInputEquiv A B Q R d hd ξ u = liftedInputMap A B Q R d ξ u := by rfl

/-- Inverse evaluation of `liftedInputEquiv`. -/
@[simp, grind =]
lemma liftedInputEquiv_symm_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (d : ℕ) (hd : 0 < d)
    (ξ : n → ℝ) (utilde : ℕ → Fin d × m → ℝ) :
    (liftedInputEquiv A B Q R d hd ξ).symm utilde =
      liftedInputMapInv A B Q R d hd ξ utilde := by rfl

/-- Infinite-horizon cost equivalence under the lifted control bijection: for $d > 0$,
$Q_k \succeq 0$, and $R_k \succ 0$, the original infinite-horizon LQ cost at control `u` equals
the transformed lifted infinite-horizon LQ cost at `liftedInputEquiv ... u`. -/
theorem lqrTimeVaryingInfiniteCost_eq_lifted (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (d : ℕ) (hd : 0 < d) (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrTimeVaryingInfiniteCost A B Q R ξ u =
      lqrTimeVaryingInfiniteCost (liftedA A B Q R d) (liftedB A B d)
        (liftedQ A B Q R d) (liftedR A B Q R d) ξ
        (liftedInputEquiv A B Q R d hd ξ u) := by
  rw [lqrTimeVaryingInfiniteCost_eq_cross A B Q R d hd hQ hR ξ u, lqrTimeVaryingInfiniteCost_def]
  refine tsum_congr fun t ↦ congrArg ENNReal.ofReal ?_
  have htraj := liftedTrajectory_eq A B Q R d ξ u t
  rw [← liftedInputMap_def] at htraj
  rw [liftedInputEquiv_apply, ← htraj, liftedInputMap_apply]
  exact lifted_ldu_decomp A B Q R hR d t
    (liftedState (Matrix.ltvTrajectory A B ξ u) d t) (liftedInput u d t)

/-- Infinite-horizon optimal value equivalence: for $d > 0$, $Q_k \succeq 0$, and $R_k \succ 0$,
the infimum of the original infinite-horizon LQ cost over all control sequences `u : ℕ → m → ℝ`
equals the infimum of the lifted infinite-horizon LQ cost over all lifted control sequences
`utilde : ℕ → Fin d × m → ℝ`. -/
theorem iInf_lqrTimeVaryingInfiniteCost_eq_lifted (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (d : ℕ) (hd : 0 < d) (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (ξ : n → ℝ) :
    (⨅ u : ℕ → m → ℝ, lqrTimeVaryingInfiniteCost A B Q R ξ u) =
      ⨅ utilde : ℕ → Fin d × m → ℝ,
        lqrTimeVaryingInfiniteCost (liftedA A B Q R d) (liftedB A B d)
          (liftedQ A B Q R d) (liftedR A B Q R d) ξ utilde :=
  (liftedInputEquiv A B Q R d hd ξ).iInf_congr fun u ↦
    (lqrTimeVaryingInfiniteCost_eq_lifted A B Q R d hd hQ hR ξ u).symm

end LiftedCostAndEquivalence

end Papers.arxiv_2305_06003
