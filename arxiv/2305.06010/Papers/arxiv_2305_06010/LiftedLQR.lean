/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On
   receding-horizon approximation in time-varying optimal control", arXiv:2305.06010 (v2),
   https://arxiv.org/abs/2305.06010. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianRayleigh
public import PaperLib.Optimization.Control.TimeVaryingLQR
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Lifted Reformulation of Time-Varying LQR (`arXiv:2305.06010`, Section 2)

Unlifted LTV LQR problem data, the four standing assumptions, the $d$-step lifted block operators
and problem data, and the exact 1-step lifted vs. $d$-step unlifted correspondence from Section 2
of Sun and Cantoni (`arXiv:2305.06010v2`).
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

private lemma mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma isSymm_transpose_mul_self' {α β : Type*} [Fintype α] (M : Matrix α β ℝ) :
    (Mᵀ * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma sum_norm_sq_eq_dotProduct_self {α : Type*} [Fintype α] (x : α → ℝ) :
    ∑ i : α, ‖x i‖ ^ 2 = x ⬝ᵥ x := by
  simp [dotProduct, Real.norm_eq_abs, sq]

/-! ### Unlifted Problem Data and Block Injection/Projection Matrices -/

/-- Discrete-time LTV LQR data $(A_k, B_k, Q_k, R_k)_{k \ge 0}$ with $Q_k \succeq 0$,
$R_k \succ 0$ (`\eqref{eq:opt_problem}`). -/
structure LtvSystemData (n m : Type*) [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] where
  /-- Time-varying state transition matrix $A_k \in \mathbb{R}^{n \times n}$. -/
  A : ℕ → Matrix n n ℝ
  /-- Time-varying input matrix $B_k \in \mathbb{R}^{n \times m}$. -/
  B : ℕ → Matrix n m ℝ
  /-- Time-varying state weight matrix $Q_k \in \mathbb{S}_+^n$. -/
  Q : ℕ → Matrix n n ℝ
  /-- Time-varying input weight matrix $R_k \in \mathbb{S}_{++}^m$. -/
  R : ℕ → Matrix m m ℝ
  /-- Positive semidefiniteness of every stage state weight $Q_k$. -/
  posSemidef_Q : ∀ k, (Q k).PosSemidef
  /-- Positive definiteness of every stage input weight $R_k$. -/
  posDef_R : ∀ k, (R k).PosDef

/-- Initial-block injection matrix $[I_n;\, 0_{nd, n}]$. -/
def injE (n : Type*) [DecidableEq n] (d : ℕ) : Matrix (Fin (d + 1) × n) n ℝ :=
  Matrix.of fun p j ↦ if p.1.val = 0 then (1 : Matrix n n ℝ) p.2 j else 0
@[simp] theorem injE_apply (n : Type*) [DecidableEq n] (d : ℕ) (p : Fin (d + 1) × n) (j : n) :
    injE n d p j = if p.1.val = 0 then (1 : Matrix n n ℝ) p.2 j else 0 := by rfl

/-- Terminal-block projection matrix $[0_{n, nd},\, I_n]$. -/
def projF (n : Type*) [DecidableEq n] (d : ℕ) : Matrix n (Fin (d + 1) × n) ℝ :=
  Matrix.of fun i q ↦ if q.1.val = d then (1 : Matrix n n ℝ) i q.2 else 0
@[simp] theorem projF_apply (n : Type*) [DecidableEq n] (d : ℕ) (i : n) (q : Fin (d + 1) × n) :
    projF n d i q = if q.1.val = d then (1 : Matrix n n ℝ) i q.2 else 0 := by rfl

section SystemData

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Stage Square Root, State Transition, Controllability and Observability -/

/-- Symmetric PSD square root $C_k := Q_k^{1/2}$ of the stage state weight. -/
def stageSqrtQ (sys : LtvSystemData n m) (k : ℕ) : Matrix n n ℝ := CFC.sqrt (sys.Q k)
theorem stageSqrtQ_def (sys : LtvSystemData n m) (k : ℕ) :
    stageSqrtQ sys k = CFC.sqrt (sys.Q k) := by rfl

theorem posSemidef_stageSqrtQ (sys : LtvSystemData n m) (k : ℕ) :
    (stageSqrtQ sys k).PosSemidef := by
  rw [stageSqrtQ_def, ← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg (sys.Q k)

theorem isSymm_stageSqrtQ (sys : LtvSystemData n m) (k : ℕ) : (stageSqrtQ sys k).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_stageSqrtQ sys k).isHermitian

theorem stageSqrtQ_mul_transpose_self (sys : LtvSystemData n m) (k : ℕ) :
    stageSqrtQ sys k * (stageSqrtQ sys k)ᵀ = sys.Q k := by
  rw [stageSqrtQ_def]; exact (sys.posSemidef_Q k).sqrt_mul_transpose_sqrt

theorem transpose_stageSqrtQ_mul_self (sys : LtvSystemData n m) (k : ℕ) :
    (stageSqrtQ sys k)ᵀ * stageSqrtQ sys k = sys.Q k := by
  rw [(isSymm_stageSqrtQ sys k).eq]
  simpa only [(isSymm_stageSqrtQ sys k).eq] using stageSqrtQ_mul_transpose_self sys k

/-- The $d$-step state transition matrix $\Theta_{k, d} := A_{k + d - 1} \cdots A_k$
(`eq:state_transition`). -/
def stateTransition (A : ℕ → Matrix n n ℝ) (k : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | d + 1 => A (k + d) * stateTransition A k d
@[simp] theorem stateTransition_zero (A : ℕ → Matrix n n ℝ) (k : ℕ) :
    stateTransition A k 0 = 1 := by rfl
@[simp] theorem stateTransition_succ (A : ℕ → Matrix n n ℝ) (k d : ℕ) :
    stateTransition A k (d + 1) = A (k + d) * stateTransition A k d := by rfl

/-- Cocycle property $\Theta_{k + d_1, d_2} \Theta_{k, d_1} = \Theta_{k, d_1 + d_2}$. -/
theorem stateTransition_add (A : ℕ → Matrix n n ℝ) (k d₁ d₂ : ℕ) :
    stateTransition A (k + d₁) d₂ * stateTransition A k d₁ = stateTransition A k (d₁ + d₂) := by
  induction d₂ with
  | zero => simp
  | succ d₂ ih =>
    rw [stateTransition_succ, Matrix.mul_assoc, ih, Nat.add_assoc, ← Nat.add_assoc d₁ d₂ 1,
      stateTransition_succ]

/-- The $d$-step controllability matrix $\mathcal{C}_{k, d}$ (`eq:ctr_matrix`). -/
def ctrlMatrix (sys : LtvSystemData n m) (k d : ℕ) : Matrix n (Fin d × m) ℝ :=
  Matrix.of fun i p ↦
    (stateTransition sys.A (k + p.1.val + 1) (d - 1 - p.1.val) * sys.B (k + p.1.val)) i p.2
@[simp] theorem ctrlMatrix_apply (sys : LtvSystemData n m) (k d : ℕ) (i : n) (p : Fin d × m) :
    ctrlMatrix sys k d i p =
      (stateTransition sys.A (k + p.1.val + 1) (d - 1 - p.1.val) * sys.B (k + p.1.val)) i p.2 := by
  rfl

/-- The $d$-step observability matrix $\mathcal{O}_{k, d}$ (`eq:obs_matrix`). -/
def obsMatrix (sys : LtvSystemData n m) (k d : ℕ) : Matrix (Fin (d + 1) × n) n ℝ :=
  Matrix.of fun p j ↦
    (stageSqrtQ sys (k + p.1.val) * stateTransition sys.A k p.1.val) p.2 j
@[simp] theorem obsMatrix_apply (sys : LtvSystemData n m) (k d : ℕ) (p : Fin (d + 1) × n) (j : n) :
    obsMatrix sys k d p j =
      (stageSqrtQ sys (k + p.1.val) * stateTransition sys.A k p.1.val) p.2 j := by rfl

/-! ### Lifted Block Operators and Lifted Problem Data -/

/-- Block-bidiagonal operator $\hat{A}_t$ (`eq:Ahat`). -/
def hatA (sys : LtvSystemData n m) (d t : ℕ) :
    Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.val = q.1.val then (1 : Matrix n n ℝ) p.2 q.2
    else if p.1.val = q.1.val + 1 then -(sys.A (d * t + q.1.val) p.2 q.2) else 0
@[simp] theorem hatA_apply (sys : LtvSystemData n m) (d t : ℕ) (p q : Fin (d + 1) × n) :
    hatA sys d t p q =
      if p.1.val = q.1.val then (1 : Matrix n n ℝ) p.2 q.2
      else if p.1.val = q.1.val + 1 then -(sys.A (d * t + q.1.val) p.2 q.2) else 0 := by rfl

/-- Explicit lower-triangular block inverse of $\hat{A}_t$. -/
def hatAInv (sys : LtvSystemData n m) (d t : ℕ) :
    Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℝ :=
  Matrix.of fun p q ↦
    if q.1.val ≤ p.1.val then
      stateTransition sys.A (d * t + q.1.val) (p.1.val - q.1.val) p.2 q.2
    else 0
@[simp] theorem hatAInv_apply (sys : LtvSystemData n m) (d t : ℕ) (p q : Fin (d + 1) × n) :
    hatAInv sys d t p q =
      if q.1.val ≤ p.1.val then
        stateTransition sys.A (d * t + q.1.val) (p.1.val - q.1.val) p.2 q.2
      else 0 := by rfl

/-- Right-inverse identity $\hat{A}_t \hat{A}_t^{-1} = I$. -/
theorem hatA_mul_hatAInv (sys : LtvSystemData n m) (d t : ℕ) :
    hatA sys d t * hatAInv sys d t = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin (d + 1),
      (∑ s : n, hatA sys d t (k, i) (r, s) * hatAInv sys d t (r, s) (l, j)) =
        if r.val = k.val then
          if l.val ≤ k.val then stateTransition sys.A (d * t + l.val) (k.val - l.val) i j else 0
        else if r.val + 1 = k.val then
          if l.val ≤ r.val then
            -(sys.A (d * t + r.val) *
              stateTransition sys.A (d * t + l.val) (r.val - l.val)) i j
          else 0
        else 0 := by
    intro r
    by_cases hrk : r.val = k.val
    · by_cases hlk : l.val ≤ k.val
      · simp only [hrk, hlk, ↓reduceIte, hatA_apply, hatAInv_apply]
        rw [← Matrix.mul_apply, Matrix.one_mul]
      · simp [hrk, hlk]
    · by_cases hrk1 : r.val + 1 = k.val
      · have hne : k.val ≠ r.val := by omega
        by_cases hlr : l.val ≤ r.val
        · simp only [hrk, hrk1, hlr, ↓reduceIte, hatA_apply, hatAInv_apply, hne, neg_mul,
            Finset.sum_neg_distrib, Matrix.mul_apply]
        · simp only [hrk, hrk1, hlr, ↓reduceIte, hatA_apply, hatAInv_apply, mul_zero,
            Finset.sum_const_zero]
      · simp [hrk, hrk1, show k.val ≠ r.val by omega, show k.val ≠ r.val + 1 by omega]
  simp_rw [hrow]
  by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k]
    · simp [Matrix.one_apply]
    · intro r _ hr
      have h1 : r.val ≠ k.val := fun h ↦ hr (Fin.ext h)
      by_cases h2 : r.val + 1 = k.val
      · simp [h1, h2, show ¬ k.val ≤ r.val by omega]
      · simp [h1, h2]
    · simp
  · rw [Matrix.one_apply_ne (show (k, i) ≠ (l, j) from fun h ↦ hkl (congrArg Prod.fst h))]
    have hkne : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
    by_cases hlk : l.val ≤ k.val
    · let kPred : Fin (d + 1) := ⟨k.val - 1, by omega⟩
      have hne_pred : k ≠ kPred := fun h ↦ by
        have := congrArg Fin.val h; dsimp [kPred] at this; omega
      rw [Finset.sum_eq_add k kPred hne_pred]
      · simp only [↓reduceIte, hlk, show kPred.val ≠ k.val by dsimp [kPred]; omega,
          show kPred.val + 1 = k.val by dsimp [kPred]; omega,
          show l.val ≤ kPred.val by dsimp [kPred]; omega]
        rw [show k.val - l.val = (kPred.val - l.val) + 1 by dsimp [kPred]; omega,
          stateTransition_succ,
          show d * t + l.val + (kPred.val - l.val) = d * t + kPred.val by dsimp [kPred]; omega,
          add_neg_cancel]
      · intro r _ ⟨hrk, hrp⟩
        simp [show r.val ≠ k.val from fun h ↦ hrk (Fin.ext h),
          show r.val + 1 ≠ k.val from fun h ↦ hrp (Fin.ext (by dsimp [kPred]; omega))]
      · simp
      · simp
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrk : r.val = k.val
      · simp [hrk, hlk]
      · by_cases hrk1 : r.val + 1 = k.val
        · simp [hrk, hrk1, show ¬ l.val ≤ r.val by omega]
        · simp [hrk, hrk1]

/-- Left-inverse identity $\hat{A}_t^{-1} \hat{A}_t = I$. -/
theorem hatAInv_mul_hatA (sys : LtvSystemData n m) (d t : ℕ) :
    hatAInv sys d t * hatA sys d t = 1 :=
  mul_eq_one_comm.mp (hatA_mul_hatAInv sys d t)

/-- Invertibility of $\hat{A}_t$. -/
theorem isUnit_hatA (sys : LtvSystemData n m) (d t : ℕ) : IsUnit (hatA sys d t) :=
  isUnit_iff_exists.mpr ⟨hatAInv sys d t, hatA_mul_hatAInv sys d t, hatAInv_mul_hatA sys d t⟩

/-- Closed-form matrix inverse $\hat{A}_t^{-1} = \mathrm{hatAInv}$. -/
theorem hatA_inv_eq_hatAInv (sys : LtvSystemData n m) (d t : ℕ) :
    (hatA sys d t)⁻¹ = hatAInv sys d t :=
  Matrix.inv_eq_right_inv (hatA_mul_hatAInv sys d t)

/-- Lifted input block matrix $\hat{B}_t$ (`eq:Bhat`). -/
def hatB (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin (d + 1) × n) (Fin d × m) ℝ :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 then sys.B (d * t + q.1.val) p.2 q.2 else 0
@[simp] theorem hatB_apply (sys : LtvSystemData n m) (d t : ℕ) (p : Fin (d + 1) × n)
    (q : Fin d × m) :
    hatB sys d t p q =
      if p.1.val = q.1.val + 1 then sys.B (d * t + q.1.val) p.2 q.2 else 0 := by rfl

/-- Lifted output block matrix $\hat{C}_t$ (`eq:ABhat`). -/
def hatC (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin d × n) (Fin (d + 1) × n) ℝ :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val then stageSqrtQ sys (d * t + p.1.val) p.2 q.2 else 0
@[simp] theorem hatC_apply (sys : LtvSystemData n m) (d t : ℕ) (p : Fin d × n)
    (q : Fin (d + 1) × n) :
    hatC sys d t p q =
      if p.1.val = q.1.val then stageSqrtQ sys (d * t + p.1.val) p.2 q.2 else 0 := by rfl

/-- Lifted free-evolution operator $\Phi_t$ (`eq:phi_compact`). -/
def liftedPhi (sys : LtvSystemData n m) (d t : ℕ) : Matrix n n ℝ :=
  projF n d * (hatA sys d t)⁻¹ * injE n d
theorem liftedPhi_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedPhi sys d t = projF n d * (hatA sys d t)⁻¹ * injE n d := by rfl

/-- Lifted forced-evolution operator $\Gamma_t$ (`eq:gamma_compact`). -/
def liftedGamma (sys : LtvSystemData n m) (d t : ℕ) : Matrix n (Fin d × m) ℝ :=
  projF n d * (hatA sys d t)⁻¹ * hatB sys d t
theorem liftedGamma_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedGamma sys d t = projF n d * (hatA sys d t)⁻¹ * hatB sys d t := by rfl

/-- Lifted state-to-output operator $\Xi_t$ (`eq:xi_compact`). -/
def liftedXi (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin d × n) n ℝ :=
  hatC sys d t * (hatA sys d t)⁻¹ * injE n d
theorem liftedXi_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedXi sys d t = hatC sys d t * (hatA sys d t)⁻¹ * injE n d := by rfl

/-- Lifted input-to-output operator $\Delta_t$ (`eq:delta_compact`). -/
def liftedDelta (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin d × n) (Fin d × m) ℝ :=
  hatC sys d t * (hatA sys d t)⁻¹ * hatB sys d t
theorem liftedDelta_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedDelta sys d t = hatC sys d t * (hatA sys d t)⁻¹ * hatB sys d t := by rfl

private lemma projF_mul_apply {α : Type*} {d : ℕ} (M : Matrix (Fin (d + 1) × n) α ℝ)
    (i : n) (j : α) : (projF n d * M) i j = M (⟨d, Nat.lt_succ_self d⟩, i) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
  · simp [Matrix.one_apply]
  · intro r _ hr; simp [show r.val ≠ d from fun h ↦ hr (Fin.ext h)]
  · simp

private lemma projF_mulVec_apply {d : ℕ} (z : Fin (d + 1) × n → ℝ) (i : n) :
    (projF n d *ᵥ z) i = z (⟨d, Nat.lt_succ_self d⟩, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
  · simp [Matrix.one_apply]
  · intro r _ hr; simp [show r.val ≠ d from fun h ↦ hr (Fin.ext h)]
  · simp

private lemma mul_injE_apply {α : Type*} {d : ℕ} (M : Matrix α (Fin (d + 1) × n) ℝ)
    (i : α) (j : n) : (M * injE n d) i j = M i (⟨0, Nat.zero_lt_succ d⟩, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
  · simp [Matrix.one_apply]
  · intro r _ hr; simp [show r.val ≠ 0 from fun h ↦ hr (Fin.ext h)]
  · simp

/-- Exact identity $\Phi_t = \Theta_{dt, d}$. -/
theorem liftedPhi_eq_stateTransition (sys : LtvSystemData n m) (d t : ℕ) :
    liftedPhi sys d t = stateTransition sys.A (d * t) d := by
  ext i j
  rw [liftedPhi_def, hatA_inv_eq_hatAInv, Matrix.mul_assoc, projF_mul_apply, mul_injE_apply]; simp

/-- Exact identity $\Gamma_t = \mathcal{C}_{dt, d}$. -/
theorem liftedGamma_eq_ctrlMatrix (sys : LtvSystemData n m) (d t : ℕ) :
    liftedGamma sys d t = ctrlMatrix sys (d * t) d := by
  ext i ⟨l, j⟩
  rw [liftedGamma_def, hatA_inv_eq_hatAInv, Matrix.mul_assoc, projF_mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  let lSucc : Fin (d + 1) := ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩
  rw [Finset.sum_eq_single lSucc]
  · simp only [hatAInv_apply, show lSucc.val ≤ d by dsimp [lSucc]; omega, ↓reduceIte, hatB_apply,
      ctrlMatrix_apply, Matrix.mul_apply, lSucc,
      show d - (l.val + 1) = d - 1 - l.val by omega, Nat.add_assoc]
  · intro r _ hr; simp [show r.val ≠ l.val + 1 from fun h ↦ hr (Fin.ext h)]
  · simp

/-- Block-diagonal input weight $\mathrm{diag}(R_{dt}, \dots, R_{dt + d - 1})$. -/
def liftedRBlk (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin d × m) (Fin d × m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then sys.R (d * t + p.1.val) p.2 q.2 else 0
@[simp] theorem liftedRBlk_apply (sys : LtvSystemData n m) (d t : ℕ) (p q : Fin d × m) :
    liftedRBlk sys d t p q =
      if p.1 = q.1 then sys.R (d * t + p.1.val) p.2 q.2 else 0 := by rfl

/-- Lifted input weight $\tilde{R}_t$ (`eq:tilde_r`). -/
def liftedR (sys : LtvSystemData n m) (d t : ℕ) : Matrix (Fin d × m) (Fin d × m) ℝ :=
  liftedRBlk sys d t + (liftedDelta sys d t)ᵀ * liftedDelta sys d t
theorem liftedR_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedR sys d t = liftedRBlk sys d t + (liftedDelta sys d t)ᵀ * liftedDelta sys d t := by rfl

/-- Lifted state weight $\tilde{Q}_t$ (`eq:tilde_q`). -/
def liftedQ (sys : LtvSystemData n m) (d t : ℕ) : Matrix n n ℝ :=
  (liftedXi sys d t)ᵀ * liftedXi sys d t -
    (liftedXi sys d t)ᵀ * liftedDelta sys d t * (liftedR sys d t)⁻¹ *
      (liftedDelta sys d t)ᵀ * liftedXi sys d t
theorem liftedQ_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedQ sys d t =
      (liftedXi sys d t)ᵀ * liftedXi sys d t -
        (liftedXi sys d t)ᵀ * liftedDelta sys d t * (liftedR sys d t)⁻¹ *
          (liftedDelta sys d t)ᵀ * liftedXi sys d t := by rfl

/-- Lifted state transition matrix $\tilde{A}_t$ (`eq:tilde_a`). -/
def liftedA (sys : LtvSystemData n m) (d t : ℕ) : Matrix n n ℝ :=
  liftedPhi sys d t -
    liftedGamma sys d t * (liftedR sys d t)⁻¹ * (liftedDelta sys d t)ᵀ * liftedXi sys d t
theorem liftedA_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedA sys d t =
      liftedPhi sys d t -
        liftedGamma sys d t * (liftedR sys d t)⁻¹ * (liftedDelta sys d t)ᵀ * liftedXi sys d t := by
  rfl

/-- Lifted input matrix $\tilde{B}_t := \Gamma_t$ (`eq:tilde_b`). -/
def liftedB (sys : LtvSystemData n m) (d t : ℕ) : Matrix n (Fin d × m) ℝ := liftedGamma sys d t
theorem liftedB_def (sys : LtvSystemData n m) (d t : ℕ) :
    liftedB sys d t = liftedGamma sys d t := by rfl

/-! ### Symmetry and Definiteness of Lifted Weight Matrices -/

theorem isSymm_liftedRBlk (sys : LtvSystemData n m) (d t : ℕ) : (liftedRBlk sys d t).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, liftedRBlk_apply]
  by_cases h : q.1 = p.1
  · have hsym := Matrix.isHermitian_iff_isSymm.mp (sys.posDef_R (d * t + p.1.val)).isHermitian
    simp only [h, ↓reduceIte]; exact congrFun (congrFun hsym p.2) q.2
  · simp [h, show p.1 ≠ q.1 from fun hpq ↦ h hpq.symm]

theorem isSymm_liftedR (sys : LtvSystemData n m) (d t : ℕ) : (liftedR sys d t).IsSymm := by
  rw [liftedR_def]; exact (isSymm_liftedRBlk sys d t).add (isSymm_transpose_mul_self' _)

theorem isSymm_liftedR_inv (sys : LtvSystemData n m) (d t : ℕ) : (liftedR sys d t)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_liftedR sys d t).eq]

theorem isSymm_liftedQ (sys : LtvSystemData n m) (d t : ℕ) : (liftedQ sys d t).IsSymm := by
  rw [liftedQ_def]; refine (isSymm_transpose_mul_self' _).sub ?_; rw [Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_liftedR_inv sys d t).eq, Matrix.mul_assoc]

theorem isSymm_liftedB_mul_transpose (sys : LtvSystemData n m) (d t : ℕ) :
    (liftedB sys d t * (liftedB sys d t)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem isSymm_liftedA_mul_transpose (sys : LtvSystemData n m) (d t : ℕ) :
    (liftedA sys d t * (liftedA sys d t)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Quadratic-form decomposition of `liftedRBlk` into a sum of $d$ stage input costs. -/
theorem dotProduct_liftedRBlk_mulVec (sys : LtvSystemData n m) (d t : ℕ) (w : Fin d × m → ℝ) :
    w ⬝ᵥ (liftedRBlk sys d t *ᵥ w) =
      ∑ r : Fin d, (fun j ↦ w (r, j)) ⬝ᵥ (sys.R (d * t + r.val) *ᵥ fun j ↦ w (r, j)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [hs.symm]
  · simp

/-- Positive definiteness of `liftedRBlk`. -/
theorem posDef_liftedRBlk (sys : LtvSystemData n m) (d t : ℕ) : (liftedRBlk sys d t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedRBlk sys d t), fun w hw ↦ ?_⟩
  simp only [star_trivial, dotProduct_liftedRBlk_mulVec]
  have hex : ∃ p : Fin d × m, w p ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨⟨r₀, j₀⟩, hj₀⟩ := hex
  have hwr₀ : (fun j ↦ w (r₀, j)) ≠ 0 := fun h0 ↦ hj₀ (congrFun h0 j₀)
  refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · simpa only [star_trivial] using
      (sys.posDef_R (d * t + r.val)).posSemidef.dotProduct_mulVec_nonneg (fun j ↦ w (r, j))
  · simpa only [star_trivial] using
      (sys.posDef_R (d * t + r₀.val)).dotProduct_mulVec_pos hwr₀

/-- Positive definiteness of $\tilde{R}_t$. -/
theorem posDef_liftedR (sys : LtvSystemData n m) (d t : ℕ) : (liftedR sys d t).PosDef := by
  rw [liftedR_def]
  exact (posDef_liftedRBlk sys d t).add_posSemidef
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (liftedDelta sys d t))

theorem isUnit_liftedR (sys : LtvSystemData n m) (d t : ℕ) : IsUnit (liftedR sys d t) :=
  (posDef_liftedR sys d t).isUnit

/-! ### Four Standing Assumptions and Minimum-Eigenvalue Equivalence -/

/-- Assumption 1 (`asm:bounded_data`): uniform operator-norm bounds on $(A_k, B_k, Q_k, R_k)$. -/
def HasBoundedData (sys : LtvSystemData n m) : Prop :=
  ∃ aBar bBar qBar rBar : ℝ, 0 < aBar ∧ 0 < bBar ∧ 0 < qBar ∧ 0 < rBar ∧
    ∀ k, ‖sys.A k‖ ≤ aBar ∧ ‖sys.B k‖ ≤ bBar ∧ ‖sys.Q k‖ ≤ qBar ∧ ‖sys.R k‖ ≤ rBar
theorem hasBoundedData_iff (sys : LtvSystemData n m) :
    HasBoundedData sys ↔
      ∃ aBar bBar qBar rBar : ℝ, 0 < aBar ∧ 0 < bBar ∧ 0 < qBar ∧ 0 < rBar ∧
        ∀ k, ‖sys.A k‖ ≤ aBar ∧ ‖sys.B k‖ ≤ bBar ∧ ‖sys.Q k‖ ≤ qBar ∧ ‖sys.R k‖ ≤ rBar := by rfl

/-- Assumption 2 (`asm:a_invertible`): $A_k$ is non-singular for all $k \in \mathbb{N}_0$. -/
def HasInvertibleStateMatrices (sys : LtvSystemData n m) : Prop := ∀ k, IsUnit (sys.A k)
theorem hasInvertibleStateMatrices_iff (sys : LtvSystemData n m) :
    HasInvertibleStateMatrices sys ↔ ∀ k, IsUnit (sys.A k) := by rfl

/-- Assumption 3 (`asm:uni_ctr_obs`): $d$-step controllability and observability at every step. -/
def IsUniformlyCtrlObs (sys : LtvSystemData n m) (d : ℕ) : Prop :=
  0 < d ∧ ∀ k, Function.Surjective (ctrlMatrix sys k d).mulVecLin ∧
    Function.Injective (obsMatrix sys k d).mulVecLin
theorem isUniformlyCtrlObs_iff (sys : LtvSystemData n m) (d : ℕ) :
    IsUniformlyCtrlObs sys d ↔
      0 < d ∧ ∀ k, Function.Surjective (ctrlMatrix sys k d).mulVecLin ∧
        Function.Injective (obsMatrix sys k d).mulVecLin := by rfl

/-- Assumption 4 (`asm:ctr_obs_uniform`): uniform positive definiteness of $\tilde{Q}_t$,
$\tilde{B}_t \tilde{B}_t^{\mathsf{T}}$, and $\tilde{A}_t \tilde{A}_t^{\mathsf{T}}$. -/
def HasUniformLiftedCtrlObs (sys : LtvSystemData n m) (d : ℕ) : Prop :=
  0 < d ∧
    (∃ qMin : ℝ, 0 < qMin ∧ ∀ t (x : n → ℝ), qMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (liftedQ sys d t *ᵥ x)) ∧
    (∃ bMin : ℝ, 0 < bMin ∧
      ∀ t (x : n → ℝ), bMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ) *ᵥ x)) ∧
    (∃ aMin : ℝ, 0 < aMin ∧
      ∀ t (x : n → ℝ), aMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((liftedA sys d t * (liftedA sys d t)ᵀ) *ᵥ x))
theorem hasUniformLiftedCtrlObs_iff (sys : LtvSystemData n m) (d : ℕ) :
    HasUniformLiftedCtrlObs sys d ↔
      0 < d ∧
        (∃ qMin : ℝ, 0 < qMin ∧ ∀ t (x : n → ℝ), qMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (liftedQ sys d t *ᵥ x)) ∧
        (∃ bMin : ℝ, 0 < bMin ∧ ∀ t (x : n → ℝ),
          bMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ) *ᵥ x)) ∧
        (∃ aMin : ℝ, 0 < aMin ∧ ∀ t (x : n → ℝ),
          aMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((liftedA sys d t * (liftedA sys d t)ᵀ) *ᵥ x)) := by rfl

/-- Bundle of the four standing assumptions (`asm:bounded_data`, `asm:a_invertible`,
`asm:uni_ctr_obs`, `asm:ctr_obs_uniform`). -/
structure StandingAssumptions (sys : LtvSystemData n m) (d : ℕ) : Prop where
  /-- Uniform operator-norm bounds on $(A_k, B_k, Q_k, R_k)$. -/
  bounded_data : HasBoundedData sys
  /-- Invertibility of every state matrix $A_k$. -/
  invertible_A : HasInvertibleStateMatrices sys
  /-- Full row rank of $\mathcal{C}_{k, d}$ and full column rank of $\mathcal{O}_{k, d}$. -/
  uniformly_ctrl_obs : IsUniformlyCtrlObs sys d
  /-- Uniform lower bounds on $\tilde{Q}_t$, $\tilde{B}_t\tilde{B}_t^{\mathsf{T}}$, and
  $\tilde{A}_t\tilde{A}_t^{\mathsf{T}}$. -/
  uniform_lifted_ctrl_obs : HasUniformLiftedCtrlObs sys d

private lemma exists_uniform_quad_lower_bound_iff_iInf_minEigenvalue_pos [Nonempty n]
    (M : ℕ → Matrix n n ℝ) (hM : ∀ t, (M t).IsHermitian) :
    (∃ c : ℝ, 0 < c ∧ ∀ t (x : n → ℝ), c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M t *ᵥ x)) ↔
      0 < ⨅ t, (hM t).minEigenvalue := by
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine lt_of_lt_of_le hc (le_ciInf fun t ↦ ?_)
    obtain ⟨i, hi⟩ := (hM t).isLeast_range_eigenvalues_minEigenvalue.1
    set v : n → ℝ := ((hM t).eigenvectorBasis i).ofLp
    have hnorm : v ⬝ᵥ v = 1 := by
      have h1 : ‖(hM t).eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [(hM t).eigenvectorBasis.norm_eq_one i, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, sum_norm_sq_eq_dotProduct_self] at h1
    have hle := hbound t v
    rwa [(hM t).mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hnorm, mul_one, mul_one,
      hi] at hle
  · intro hpos
    have hbdd : BddBelow (Set.range fun t ↦ (hM t).minEigenvalue) := by
      by_contra hnb; rw [iInf, Real.sInf_of_not_bddBelow hnb] at hpos; exact lt_irrefl 0 hpos
    refine ⟨⨅ t, (hM t).minEigenvalue, hpos, fun t x ↦ ?_⟩
    have hnonneg : 0 ≤ x ⬝ᵥ x := by
      rw [← sum_norm_sq_eq_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hray := (hM t).minEigenvalue_mul_sum_norm_sq_le x
    rw [sum_norm_sq_eq_dotProduct_self, star_trivial, RCLike.re_to_real] at hray
    exact (mul_le_mul_of_nonneg_right (ciInf_le hbdd t) hnonneg).trans hray

/-- Equivalence between `HasUniformLiftedCtrlObs` and positivity of the infima of minimum
eigenvalues (`asm:ctr_obs_uniform`) on any nonempty state index type. -/
theorem hasUniformLiftedCtrlObs_iff_iInf_minEigenvalue_pos [Nonempty n]
    (sys : LtvSystemData n m) (d : ℕ) :
    HasUniformLiftedCtrlObs sys d ↔
      0 < d ∧
        0 < ⨅ t, (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)).minEigenvalue ∧
        0 < ⨅ t, (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_liftedB_mul_transpose sys d t)).minEigenvalue ∧
        0 < ⨅ t, (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_liftedA_mul_transpose sys d t)).minEigenvalue := by
  rw [hasUniformLiftedCtrlObs_iff,
    exists_uniform_quad_lower_bound_iff_iInf_minEigenvalue_pos (liftedQ sys d)
      (fun t ↦ Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)),
    exists_uniform_quad_lower_bound_iff_iInf_minEigenvalue_pos
      (fun t ↦ liftedB sys d t * (liftedB sys d t)ᵀ)
      (fun t ↦ Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedB_mul_transpose sys d t)),
    exists_uniform_quad_lower_bound_iff_iInf_minEigenvalue_pos
      (fun t ↦ liftedA sys d t * (liftedA sys d t)ᵀ)
      (fun t ↦ Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedA_mul_transpose sys d t))]

/-! ### Exact 1-Step Lifted vs. $d$-Step Unlifted Correspondence -/

/-- Exact algebraic completion-of-squares identity for one lifted stage. -/
theorem liftedStageCost_eq_completion_of_squares (sys : LtvSystemData n m) (d t : ℕ)
    (χ : n → ℝ) (w : Fin d × m → ℝ) :
    (liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w) ⬝ᵥ
        (liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w) +
      w ⬝ᵥ (liftedRBlk sys d t *ᵥ w) =
      χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) +
        (w + (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ))) ⬝ᵥ
          (liftedR sys d t *ᵥ
            (w + (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)))) := by
  set Ξ := liftedXi sys d t; set Δ := liftedDelta sys d t
  set Rblk := liftedRBlk sys d t; set R := liftedR sys d t
  set g : Fin d × m → ℝ := Δᵀ *ᵥ (Ξ *ᵥ χ); set v : Fin d × m → ℝ := R⁻¹ *ᵥ g
  have hRv : R *ᵥ v = g := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp (isUnit_liftedR sys d t)),
      Matrix.one_mulVec]
  have hsymR : v ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ g := by
    rw [dotProduct_comm, mulVec_dotProduct, (isSymm_liftedR sys d t).eq, hRv]
  have hvg : v ⬝ᵥ g = χ ⬝ᵥ ((Ξᵀ * Δ * R⁻¹ * Δᵀ * Ξ) *ᵥ χ) := by
    rw [dotProduct_comm, mulVec_dotProduct, Matrix.transpose_transpose, mulVec_dotProduct]
    simp only [v, g, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hlhs : (Ξ *ᵥ χ + Δ *ᵥ w) ⬝ᵥ (Ξ *ᵥ χ + Δ *ᵥ w) + w ⬝ᵥ (Rblk *ᵥ w) =
      χ ⬝ᵥ ((Ξᵀ * Ξ) *ᵥ χ) + 2 * (w ⬝ᵥ g) + w ⬝ᵥ (R *ᵥ w) := by
    have h1 : (Ξ *ᵥ χ) ⬝ᵥ (Ξ *ᵥ χ) = χ ⬝ᵥ ((Ξᵀ * Ξ) *ᵥ χ) := by
      rw [mulVec_dotProduct, Matrix.mulVec_mulVec]
    have h2 : (Δ *ᵥ w) ⬝ᵥ (Ξ *ᵥ χ) = w ⬝ᵥ g := mulVec_dotProduct Δ w (Ξ *ᵥ χ)
    have h3 : (Ξ *ᵥ χ) ⬝ᵥ (Δ *ᵥ w) = w ⬝ᵥ g := by rw [dotProduct_comm, h2]
    have h4 : (Δ *ᵥ w) ⬝ᵥ (Δ *ᵥ w) = w ⬝ᵥ ((Δᵀ * Δ) *ᵥ w) := by
      rw [mulVec_dotProduct, Matrix.mulVec_mulVec]
    have h5 : w ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (Rblk *ᵥ w) + w ⬝ᵥ ((Δᵀ * Δ) *ᵥ w) := by
      rw [show R = Rblk + Δᵀ * Δ from liftedR_def sys d t, Matrix.add_mulVec, dotProduct_add]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, h3, h4]; linarith
  have hrhs : χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + (w + v) ⬝ᵥ (R *ᵥ (w + v)) =
      χ ⬝ᵥ ((Ξᵀ * Ξ) *ᵥ χ) + 2 * (w ⬝ᵥ g) + w ⬝ᵥ (R *ᵥ w) := by
    rw [liftedQ_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_add, add_dotProduct,
      dotProduct_add, dotProduct_add, hRv, hsymR, hvg]; ring
  rw [hlhs, hrhs]

/-- Positive semidefiniteness of $\tilde{Q}_t$. -/
theorem posSemidef_liftedQ (sys : LtvSystemData n m) (d t : ℕ) : (liftedQ sys d t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)) fun χ ↦ ?_
  set w : Fin d × m → ℝ :=
    -((liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)))
  have hcs := liftedStageCost_eq_completion_of_squares sys d t χ w
  rw [show w + (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)) = 0
    from neg_add_cancel _, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hcs
  rw [star_trivial, ← hcs]
  refine add_nonneg ?_ ?_
  · rw [← sum_norm_sq_eq_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · simpa only [star_trivial] using
      (posDef_liftedRBlk sys d t).posSemidef.dotProduct_mulVec_nonneg w

/-- The $d$-step lifted system packaged as an `LtvSystemData`. -/
def liftedData (sys : LtvSystemData n m) (d : ℕ) : LtvSystemData n (Fin d × m) where
  A := liftedA sys d
  B := liftedB sys d
  Q := liftedQ sys d
  R := liftedR sys d
  posSemidef_Q := posSemidef_liftedQ sys d
  posDef_R := posDef_liftedR sys d
@[simp] theorem liftedData_A (sys : LtvSystemData n m) (d : ℕ) :
    (liftedData sys d).A = liftedA sys d := by rfl
@[simp] theorem liftedData_B (sys : LtvSystemData n m) (d : ℕ) :
    (liftedData sys d).B = liftedB sys d := by rfl
@[simp] theorem liftedData_Q (sys : LtvSystemData n m) (d : ℕ) :
    (liftedData sys d).Q = liftedQ sys d := by rfl
@[simp] theorem liftedData_R (sys : LtvSystemData n m) (d : ℕ) :
    (liftedData sys d).R = liftedR sys d := by rfl

private lemma hatA_mulVec_trajectory (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (w : Fin d × m → ℝ) (u : ℕ → m → ℝ) (hu : ∀ r : Fin d, u r.val = fun j ↦ w (r, j)) :
    hatA sys d t *ᵥ
        (fun p : Fin (d + 1) × n ↦
          Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u
            p.1.val p.2) =
      injE n d *ᵥ χ + hatB sys d t *ᵥ w := by
  set x := Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u
  ext ⟨k, i⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  cases hk : k.val with
  | zero =>
    have h0 : k = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hk; subst h0
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
    · have hB0 : ∀ r : Fin d,
          ∑ j : m, hatB sys d t (⟨0, Nat.zero_lt_succ d⟩, i) (r, j) * w (r, j) = 0 := fun r ↦ by
        simp
      simp only [hB0, Finset.sum_const_zero, add_zero, hatA_apply, injE_apply, ↓reduceIte]; rfl
    · intro r _ hr; simp [show (0 : ℕ) ≠ r.val from fun h ↦ hr (Fin.ext h.symm)]
    · simp
  | succ r =>
    have hrd : r < d := by have := k.isLt; omega
    let rFin : Fin d := ⟨r, hrd⟩; let rFin1 : Fin (d + 1) := ⟨r, Nat.lt_succ_of_lt hrd⟩
    have hne : k ≠ rFin1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [rFin1] at this; omega
    rw [Finset.sum_eq_add k rFin1 hne]
    · have h1 : (∑ j : n, hatA sys d t (k, i) (k, j) * x k.val j) = x (r + 1) i := by
        simp only [hatA_apply, ↓reduceIte, hk]; exact congrFun (Matrix.one_mulVec (x (r + 1))) i
      have h2 : (∑ j : n, hatA sys d t (k, i) (rFin1, j) * x rFin1.val j) =
          -(sys.A (d * t + r) *ᵥ x r) i := by
        have hneq : k.val ≠ rFin1.val := by dsimp [rFin1]; omega
        have hsucc : k.val = rFin1.val + 1 := by dsimp [rFin1]; omega
        have hent : ∀ j : n, hatA sys d t (k, i) (rFin1, j) = -sys.A (d * t + r) i j := fun j ↦ by
          simp only [hatA_apply, hneq, ↓reduceIte]; simp only [hsucc, ↓reduceIte]; rfl
        simp only [hent, neg_mul, Finset.sum_neg_distrib]; rfl
      have hE0 : (∑ j : n, injE n d (k, i) j * χ j) = 0 := by simp [hk]
      rw [h1, h2, hE0, zero_add, Finset.sum_eq_single rFin]
      · simp only [hatB_apply, hk, rFin, ↓reduceIte]
        have hstep : x (r + 1) i + -(sys.A (d * t + r) *ᵥ x r) i =
            (sys.B (d * t + r) *ᵥ u r) i := by
          dsimp only [x]; rw [Matrix.ltvTrajectory_succ, Pi.add_apply]; ring
        rw [hstep, hu rFin]; rfl
      · intro s _ hs
        simp [show k.val ≠ s.val + 1 from fun h ↦ hs (Fin.ext (by dsimp [rFin]; omega))]
      · simp
    · intro s _ ⟨hsk, hsr⟩
      simp [show k.val ≠ s.val from fun h ↦ hsk (Fin.ext h.symm),
        show k.val ≠ s.val + 1 from fun h ↦ hsr (Fin.ext (by dsimp [rFin1]; omega))]
    · simp
    · simp

/-- Exact lifted state-stack recovery: applying $\hat{A}_t^{-1}$ to
$[I_n;\,0]\chi + \hat{B}_t w$ produces the unlifted $d$-step trajectory $(x_0, \dots, x_d)$. -/
theorem hatAInv_mulVec_eq_ltvTrajectory (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (w : Fin d × m → ℝ) (u : ℕ → m → ℝ) (hu : ∀ r : Fin d, u r.val = fun j ↦ w (r, j))
    (k : Fin (d + 1)) :
    (fun i ↦ (hatAInv sys d t *ᵥ (injE n d *ᵥ χ + hatB sys d t *ᵥ w)) (k, i)) =
      Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u k.val := by
  have h := congrArg (hatAInv sys d t *ᵥ ·) (hatA_mulVec_trajectory sys d t χ w u hu)
  rw [Matrix.mulVec_mulVec, hatAInv_mul_hatA, Matrix.one_mulVec] at h
  ext i; exact (congrFun h (k, i)).symm

/-- Terminal state identity $\Phi_t \chi + \Gamma_t w = x_d$. -/
theorem liftedPhi_add_liftedGamma_eq_ltvTrajectory (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (w : Fin d × m → ℝ) (u : ℕ → m → ℝ) (hu : ∀ r : Fin d, u r.val = fun j ↦ w (r, j)) :
    liftedPhi sys d t *ᵥ χ + liftedGamma sys d t *ᵥ w =
      Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u d := by
  have hstack := hatAInv_mulVec_eq_ltvTrajectory sys d t χ w u hu ⟨d, Nat.lt_succ_self d⟩
  rw [← hstack, liftedPhi_def, liftedGamma_def, hatA_inv_eq_hatAInv, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
    ← Matrix.mulVec_add]
  ext i; exact projF_mulVec_apply _ i

/-- Exact one-block cost identity linking the $d$-step unlifted stage cost to the lifted stage
cost and completion of squares. -/
theorem liftedStageCost_eq_unlifted_blockCost (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (w : Fin d × m → ℝ) (u : ℕ → m → ℝ) (hu : ∀ r : Fin d, u r.val = fun j ↦ w (r, j)) :
    let x := Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u
    (∑ r : Fin d,
        (x r.val ⬝ᵥ (sys.Q (d * t + r.val) *ᵥ x r.val) +
          u r.val ⬝ᵥ (sys.R (d * t + r.val) *ᵥ u r.val))) =
      χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) +
        (w + (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ))) ⬝ᵥ
          (liftedR sys d t *ᵥ
            (w + (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)))) := by
  intro x; rw [← liftedStageCost_eq_completion_of_squares sys d t χ w]
  set z : Fin (d + 1) × n → ℝ := hatAInv sys d t *ᵥ (injE n d *ᵥ χ + hatB sys d t *ᵥ w)
  have houtput : liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w = hatC sys d t *ᵥ z := by
    rw [liftedXi_def, liftedDelta_def, hatA_inv_eq_hatAInv, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, ← Matrix.mulVec_add]
  have hCz : ∀ (r : Fin d) (i : n),
      (hatC sys d t *ᵥ z) (r, i) = (stageSqrtQ sys (d * t + r.val) *ᵥ x r.val) i := by
    intro r i; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    let r1 : Fin (d + 1) := ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
    rw [Finset.sum_eq_single r1]
    · have hzr := hatAInv_mulVec_eq_ltvTrajectory sys d t χ w u hu r1
      have hrr : r.val = r1.val := rfl
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hatC_apply, hrr, ↓reduceIte]
      exact congrArg (stageSqrtQ sys (d * t + r1.val) i j * ·) (congrFun hzr j)
    · intro s _ hs; simp [show r.val ≠ s.val from fun h ↦ hs (Fin.ext h.symm)]
    · simp
  have hQsum : (liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w) ⬝ᵥ
        (liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w) =
      ∑ r : Fin d, x r.val ⬝ᵥ (sys.Q (d * t + r.val) *ᵥ x r.val) := by
    rw [houtput, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc ∑ i : n, (hatC sys d t *ᵥ z) (r, i) * (hatC sys d t *ᵥ z) (r, i)
        = (stageSqrtQ sys (d * t + r.val) *ᵥ x r.val) ⬝ᵥ
            (stageSqrtQ sys (d * t + r.val) *ᵥ x r.val) := by simp_rw [hCz r]; rfl
      _ = x r.val ⬝ᵥ (sys.Q (d * t + r.val) *ᵥ x r.val) := by
          rw [mulVec_dotProduct, Matrix.mulVec_mulVec, transpose_stageSqrtQ_mul_self]
  have hRsum : w ⬝ᵥ (liftedRBlk sys d t *ᵥ w) =
      ∑ r : Fin d, u r.val ⬝ᵥ (sys.R (d * t + r.val) *ᵥ u r.val) := by
    rw [dotProduct_liftedRBlk_mulVec]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hu r]
  rw [hQsum, hRsum, ← Finset.sum_add_distrib]

/-- Shifted-input state evolution identity (Remark following Lemma 6):
$u_{[dt:d(t+1)-1]} = \tilde{w} - \tilde{R}_t^{-1}\Delta_t^{\mathsf{T}}\Xi_t \chi$ gives
$x_d = \tilde{A}_t \chi + \tilde{B}_t \tilde{w}$. -/
theorem shiftedInput_ltvTrajectory_eq_lifted (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (wTilde : Fin d × m → ℝ) (u : ℕ → m → ℝ)
    (hu : ∀ r : Fin d, u r.val = fun j ↦ (wTilde -
      (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ))) (r, j)) :
    Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u d =
      liftedA sys d t *ᵥ χ + liftedB sys d t *ᵥ wTilde := by
  set w := wTilde - (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ))
  rw [← liftedPhi_add_liftedGamma_eq_ltvTrajectory sys d t χ w u hu,
    liftedA_def, liftedB_def, Matrix.sub_mulVec]
  simp only [w, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel

/-- Shifted-input stage cost identity (Remark following Lemma 6):
$u_{[dt:d(t+1)-1]} = \tilde{w} - \tilde{R}_t^{-1}\Delta_t^{\mathsf{T}}\Xi_t \chi$ yields
the $d$-step unlifted cost
$\chi^{\mathsf{T}}\tilde{Q}_t\chi + \tilde{w}^{\mathsf{T}}\tilde{R}_t\tilde{w}$. -/
theorem shiftedInput_unlifted_blockCost_eq_lifted (sys : LtvSystemData n m) (d t : ℕ) (χ : n → ℝ)
    (wTilde : Fin d × m → ℝ) (u : ℕ → m → ℝ)
    (hu : ∀ r : Fin d, u r.val = fun j ↦ (wTilde -
      (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ))) (r, j)) :
    let x := Matrix.ltvTrajectory (fun r ↦ sys.A (d * t + r)) (fun r ↦ sys.B (d * t + r)) χ u
    (∑ r : Fin d,
        (x r.val ⬝ᵥ (sys.Q (d * t + r.val) *ᵥ x r.val) +
          u r.val ⬝ᵥ (sys.R (d * t + r.val) *ᵥ u r.val))) =
      χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + wTilde ⬝ᵥ (liftedR sys d t *ᵥ wTilde) := by
  set w := wTilde - (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ))
  simpa only [w, sub_add_cancel] using liftedStageCost_eq_unlifted_blockCost sys d t χ w u hu

end SystemData

end

end Papers.arxiv_2305_06010

end
