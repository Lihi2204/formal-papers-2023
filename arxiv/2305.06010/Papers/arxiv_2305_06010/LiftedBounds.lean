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

public import Papers.arxiv_2305_06010.LiftedLQR

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lifted System Properties and Uniform Operator-Norm Bounds (`arXiv:2305.06010`, Section 2)

Proves `rem:lifted_props` (`root.tex:405-407`) for $\tilde{A}_t$ and $\tilde{B}_t$, exact entry
representations for $\Xi_t$ and $\Delta_t$, the determinant contraction
$|\det \tilde{A}_t| \le |\det \Phi_t|$ via the $d$-step LTV LQR factorization, uniform operator-norm
bounds on all lifted matrices $(\Phi_t, \Gamma_t, \Xi_t, \Delta_t, \tilde{Q}_t, \tilde{R}_t,
\tilde{B}_t, \tilde{A}_t)$ under `HasBoundedData` and `HasUniformLiftedCtrlObs` (without assuming
$\inf_k \lambda_{\min}(R_k) > 0$), and inverse-norm bounds from uniform quadratic lower bounds.
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section PrivateNormHelpers

private lemma dotProduct_self_eq_sum_sq {α : Type*} [Fintype α] (x : α → ℝ) :
    x ⬝ᵥ x = ∑ i : α, x i ^ 2 := by
  simp [dotProduct, sq]

private lemma sum_norm_sq_eq_dotProduct {α : Type*} [Fintype α] (x : α → ℝ) :
    ∑ i : α, ‖x i‖ ^ 2 = x ⬝ᵥ x := by
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_toLp_sq_eq_dotProduct {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq, sum_norm_sq_eq_dotProduct]

private lemma dotProduct_mulVec_self_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (x : β → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ ^ 2 * (x ⬝ᵥ x) := by
  have h := Matrix.l2_opNorm_mulVec (𝕜 := ℝ) M (WithLp.toLp 2 x)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hsq
  change ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 at hsq
  rwa [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct] at hsq

private lemma l2_opNorm_mul_transpose_self {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℝ) :
    ‖M * Mᵀ‖ = ‖M‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (𝕜 := ℝ) Mᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.l2_opNorm_transpose, ← sq] at h1
  exact h1

private lemma l2_opNorm_one_le {α : Type*} [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖WithLp.toLp 2 ((1 : Matrix α α ℝ) *ᵥ x.ofLp)‖ ≤ 1 * ‖x‖
  rw [Matrix.one_mulVec, one_mul]

private lemma l2_opNorm_le_of_entry_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖M‖ ≤ Real.sqrt ((Fintype.card α : ℝ) * Fintype.card β) * C := by
  rw [Matrix.l2_opNorm_def (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hlhs : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x‖ ^ 2 =
      ∑ i : α, (∑ j : β, M i j * x j) ^ 2 := by
    change ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hx_sq : ‖x‖ ^ 2 = ∑ j : β, x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_le : ∀ i : α, (∑ j : β, M i j * x j) ^ 2 ≤
      ((Fintype.card β : ℝ) * C ^ 2) * ∑ j : β, x j ^ 2 := fun i ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc ∑ j : β, M i j ^ 2 ≤ ∑ _j : β, C ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (M i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      _ = (Fintype.card β : ℝ) * C ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hlhs, mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), hx_sq]
  calc ∑ i : α, (∑ j : β, M i j * x j) ^ 2
      ≤ ∑ _i : α, ((Fintype.card β : ℝ) * C ^ 2) * ∑ j : β, x j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hsum_le i
    _ = (Fintype.card α : ℝ) * (((Fintype.card β : ℝ) * C ^ 2) * ∑ j : β, x j ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card α : ℝ) * Fintype.card β * C ^ 2 * ∑ j : β, x j ^ 2 := by ring

private lemma norm_entry_le_l2_opNorm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (i : α) (j : β) : |M i j| ≤ ‖M‖ := by
  simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (𝕜 := ℝ) M i j

end PrivateNormHelpers

section StateTransitionAndEntries

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Invertibility of `stateTransition sys.A k s` under `HasInvertibleStateMatrices sys`. -/
theorem stateTransition_isUnit (sys : LtvSystemData n m)
    (hA : HasInvertibleStateMatrices sys) (k s : ℕ) :
    IsUnit (stateTransition sys.A k s) := by
  induction s with
  | zero => simp [isUnit_one]
  | succ s ih =>
    rw [stateTransition_succ]
    exact ((hasInvertibleStateMatrices_iff sys).mp hA (k + s)).mul ih

/-- Operator-norm bound `‖Θ_{k, s}‖₂ ≤ aBar ^ s` when `‖A_j‖₂ ≤ aBar` for all `j`. -/
theorem stateTransition_l2_opNorm_le (sys : LtvSystemData n m) {aBar : ℝ} (ha : 0 ≤ aBar)
    (hA : ∀ j, ‖sys.A j‖ ≤ aBar) (k s : ℕ) :
    ‖stateTransition sys.A k s‖ ≤ aBar ^ s := by
  induction s with
  | zero => simpa only [stateTransition_zero, pow_zero] using l2_opNorm_one_le
  | succ s ih =>
    rw [stateTransition_succ, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hA (k + s)) ih (norm_nonneg _) ha)

/-- Operator-norm bound `‖C_k‖₂ ≤ √qBar` when `‖Q_k‖₂ ≤ qBar`. -/
theorem l2_opNorm_stageSqrtQ_le (sys : LtvSystemData n m) {qBar : ℝ}
    (hQ : ∀ j, ‖sys.Q j‖ ≤ qBar) (k : ℕ) :
    ‖stageSqrtQ sys k‖ ≤ Real.sqrt qBar := by
  have hsq : ‖stageSqrtQ sys k‖ ^ 2 ≤ qBar := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (𝕜 := ℝ) (stageSqrtQ sys k)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_stageSqrtQ_mul_self, ← sq] at h1
    rw [← h1]
    exact hQ k
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Entrywise formula for `liftedXi sys d t`: row block `r` equals `C_{dt + r} Θ_{dt, r}`. -/
theorem liftedXi_apply (sys : LtvSystemData n m) (d t : ℕ) (p : Fin d × n) (j : n) :
    liftedXi sys d t p j =
      (stageSqrtQ sys (d * t + p.1.val) * stateTransition sys.A (d * t) p.1.val) p.2 j := by
  rw [liftedXi_def, hatA_inv_eq_hatAInv, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  let p1 : Fin (d + 1) := ⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩
  have hp1 : p.1.val = p1.val := rfl
  rw [Finset.sum_eq_single p1]
  · simp only [hatC_apply, hp1, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (hatAInv sys d t * injE n d) (p1, k) j =
        stateTransition sys.A (d * t) p1.val k j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
      · simp [Matrix.one_apply, p1]
      · intro s _ hs; simp [show s.val ≠ 0 from fun h ↦ hs (Fin.ext h)]
      · simp
    exact congrArg (stageSqrtQ sys (d * t + p1.val) p.2 k * ·)
      (Matrix.mul_apply.symm.trans hmul)
  · intro s _ hs
    simp [show p.1.val ≠ s.val from fun h ↦ hs (Fin.ext h.symm)]
  · simp

/-- Entrywise formula for `liftedDelta sys d t`. -/
theorem liftedDelta_apply (sys : LtvSystemData n m) (d t : ℕ) (p : Fin d × n) (q : Fin d × m) :
    liftedDelta sys d t p q =
      if q.1.val < p.1.val then
        (stageSqrtQ sys (d * t + p.1.val) *
          stateTransition sys.A (d * t + q.1.val + 1) (p.1.val - 1 - q.1.val) *
          sys.B (d * t + q.1.val)) p.2 q.2
      else 0 := by
  rw [liftedDelta_def, hatA_inv_eq_hatAInv, Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type]
  let p1 : Fin (d + 1) := ⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩
  have hp1 : p.1.val = p1.val := rfl
  rw [Finset.sum_eq_single p1]
  · simp only [hatC_apply, hp1, ↓reduceIte]
    have hAB : ∀ k : n, (hatAInv sys d t * hatB sys d t) (p1, k) q =
        if q.1.val < p.1.val then
          (stateTransition sys.A (d * t + q.1.val + 1) (p.1.val - 1 - q.1.val) *
            sys.B (d * t + q.1.val)) k q.2
        else 0 := fun k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      let q1 : Fin (d + 1) := ⟨q.1.val + 1, Nat.succ_lt_succ q.1.isLt⟩
      rw [Finset.sum_eq_single q1]
      · by_cases hlt : q.1.val < p.1.val
        · have hle : q1.val ≤ p1.val := by dsimp [p1, q1]; omega
          simp only [hlt, ↓reduceIte, hatAInv_apply, hle, hatB_apply, q1,
            show p1.val - q1.val = p.1.val - 1 - q.1.val by dsimp [p1, q1]; omega,
            Nat.add_assoc, Matrix.mul_apply]
        · have hnle : ¬ q1.val ≤ p1.val := by dsimp [p1, q1]; omega
          simp [hlt, hnle]
      · intro s _ hs
        simp [show s.val ≠ q.1.val + 1 from fun h ↦ hs (Fin.ext h)]
      · simp
    dsimp only [p1]
    by_cases hlt : q.1.val < p.1.val
    · simp only [hlt, ↓reduceIte]
      have hLHS : (∑ k : n, stageSqrtQ sys (d * t + p.1.val) p.2 k *
            (hatAInv sys d t * hatB sys d t) (p1, k) q) =
          ∑ k : n, stageSqrtQ sys (d * t + p.1.val) p.2 k *
            ∑ x : n, stateTransition sys.A (d * t + q.1.val + 1)
              (p.1.val - 1 - q.1.val) k x * sys.B (d * t + q.1.val) x q.2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [hAB k, hlt, ↓reduceIte, Matrix.mul_apply]
      rw [hLHS, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hAB k]
      simp [hlt]
  · intro s _ hs
    simp [show p.1.val ≠ s.val from fun h ↦ hs (Fin.ext h.symm)]
  · simp

end StateTransitionAndEntries

section LiftedOperatorNormBounds

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Uniform operator-norm bound on `liftedPhi sys d t` under `HasBoundedData sys`. -/
theorem l2_opNorm_liftedPhi_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ cPhi : ℝ, 0 < cPhi ∧ ∀ t, ‖liftedPhi sys d t‖ ≤ cPhi := by
  obtain ⟨aBar, _, _, _, ha, _, _, _, hbd⟩ := (hasBoundedData_iff sys).mp hb
  refine ⟨aBar ^ d, pow_pos ha d, fun t ↦ ?_⟩
  rw [liftedPhi_eq_stateTransition]
  exact stateTransition_l2_opNorm_le sys ha.le (fun j ↦ (hbd j).1) (d * t) d

/-- Uniform operator-norm bound on `liftedB sys d t = liftedGamma sys d t` under
`HasBoundedData sys`. -/
theorem l2_opNorm_liftedB_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ cB : ℝ, 0 < cB ∧ ∀ t, ‖liftedB sys d t‖ ≤ cB := by
  obtain ⟨aBar, bBar, _, _, ha, hb0, _, _, hbd⟩ := (hasBoundedData_iff sys).mp hb
  let aMax := max aBar 1
  have ha1 : 1 ≤ aMax := le_max_right _ _
  let entryBd : ℝ := aMax ^ d * bBar
  let cardFactor : ℝ := max 1 (Real.sqrt ((Fintype.card n : ℝ) * Fintype.card (Fin d × m)))
  refine ⟨cardFactor * entryBd, by positivity, fun t ↦ ?_⟩
  have hentry : ∀ i (q : Fin d × m), |liftedB sys d t i q| ≤ entryBd := fun i q ↦ by
    rw [liftedB_def, liftedGamma_eq_ctrlMatrix, ctrlMatrix_apply]
    have hle1 := norm_entry_le_l2_opNorm
      (stateTransition sys.A (d * t + q.1.val + 1) (d - 1 - q.1.val) * sys.B (d * t + q.1.val))
      i q.2
    have hle2 : ‖stateTransition sys.A (d * t + q.1.val + 1) (d - 1 - q.1.val) *
        sys.B (d * t + q.1.val)‖ ≤ aBar ^ (d - 1 - q.1.val) * bBar :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        (stateTransition_l2_opNorm_le sys ha.le (fun j ↦ (hbd j).1) _ _) (hbd _).2.1
        (norm_nonneg _) (pow_nonneg ha.le _))
    have hpow : aBar ^ (d - 1 - q.1.val) ≤ aMax ^ d :=
      (pow_le_pow_left₀ ha.le (le_max_left _ _) _).trans
        (pow_le_pow_right₀ ha1 (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _)))
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right hpow hb0.le))
  refine (l2_opNorm_le_of_entry_le (liftedB sys d t) (by positivity) hentry).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform operator-norm bound on `liftedXi sys d t` under `HasBoundedData sys`. -/
theorem l2_opNorm_liftedXi_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ cXi : ℝ, 0 < cXi ∧ ∀ t, ‖liftedXi sys d t‖ ≤ cXi := by
  obtain ⟨aBar, _, qBar, _, ha, _, hq, _, hbd⟩ := (hasBoundedData_iff sys).mp hb
  let aMax := max aBar 1
  have ha1 : 1 ≤ aMax := le_max_right _ _
  let entryBd : ℝ := Real.sqrt qBar * aMax ^ d
  let cardFactor : ℝ := max 1 (Real.sqrt ((Fintype.card (Fin d × n) : ℝ) * Fintype.card n))
  refine ⟨cardFactor * entryBd, by positivity, fun t ↦ ?_⟩
  have hentry : ∀ (p : Fin d × n) (j : n), |liftedXi sys d t p j| ≤ entryBd := fun p j ↦ by
    rw [liftedXi_apply]
    have hle1 := norm_entry_le_l2_opNorm
      (stageSqrtQ sys (d * t + p.1.val) * stateTransition sys.A (d * t) p.1.val) p.2 j
    have hle2 : ‖stageSqrtQ sys (d * t + p.1.val) * stateTransition sys.A (d * t) p.1.val‖ ≤
        Real.sqrt qBar * aBar ^ p.1.val :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        (l2_opNorm_stageSqrtQ_le sys (fun k ↦ (hbd k).2.2.1) _)
        (stateTransition_l2_opNorm_le sys ha.le (fun k ↦ (hbd k).1) _ _)
        (norm_nonneg _) (Real.sqrt_nonneg _))
    have hpow : aBar ^ p.1.val ≤ aMax ^ d :=
      (pow_le_pow_left₀ ha.le (le_max_left _ _) _).trans
        (pow_le_pow_right₀ ha1 p.1.isLt.le)
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)))
  refine (l2_opNorm_le_of_entry_le (liftedXi sys d t) (by positivity) hentry).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform operator-norm bound on `liftedDelta sys d t` under `HasBoundedData sys`. -/
theorem l2_opNorm_liftedDelta_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ cDelta : ℝ, 0 < cDelta ∧ ∀ t, ‖liftedDelta sys d t‖ ≤ cDelta := by
  obtain ⟨aBar, bBar, qBar, _, ha, hb0, hq, _, hbd⟩ := (hasBoundedData_iff sys).mp hb
  let aMax := max aBar 1
  have ha1 : 1 ≤ aMax := le_max_right _ _
  let entryBd : ℝ := Real.sqrt qBar * aMax ^ d * bBar
  let cardFactor : ℝ :=
    max 1 (Real.sqrt ((Fintype.card (Fin d × n) : ℝ) * Fintype.card (Fin d × m)))
  refine ⟨cardFactor * entryBd, by positivity, fun t ↦ ?_⟩
  have hentry : ∀ (p : Fin d × n) (q : Fin d × m), |liftedDelta sys d t p q| ≤ entryBd :=
    fun p q ↦ by
      rw [liftedDelta_apply]
      split_ifs with hlt
      · have hle1 := norm_entry_le_l2_opNorm
          (stageSqrtQ sys (d * t + p.1.val) *
            stateTransition sys.A (d * t + q.1.val + 1) (p.1.val - 1 - q.1.val) *
            sys.B (d * t + q.1.val)) p.2 q.2
        have hle2 : ‖stageSqrtQ sys (d * t + p.1.val) *
            stateTransition sys.A (d * t + q.1.val + 1) (p.1.val - 1 - q.1.val) *
            sys.B (d * t + q.1.val)‖ ≤ Real.sqrt qBar * aBar ^ (p.1.val - 1 - q.1.val) * bBar :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
              (l2_opNorm_stageSqrtQ_le sys (fun k ↦ (hbd k).2.2.1) _)
              (stateTransition_l2_opNorm_le sys ha.le (fun k ↦ (hbd k).1) _ _)
              (norm_nonneg _) (Real.sqrt_nonneg _)))
            (hbd _).2.1 (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg ha.le _)))
        have hpow : aBar ^ (p.1.val - 1 - q.1.val) ≤ aMax ^ d :=
          (pow_le_pow_left₀ ha.le (le_max_left _ _) _).trans
            (pow_le_pow_right₀ ha1 (by omega))
        exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)) hb0.le))
      · simpa only [abs_zero] using show 0 ≤ entryBd by positivity
  refine (l2_opNorm_le_of_entry_le (liftedDelta sys d t) (by positivity) hentry).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform operator-norm bound on `liftedRBlk sys d t` under `HasBoundedData sys`. -/
theorem l2_opNorm_liftedRBlk_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ rBlkBar : ℝ, 0 < rBlkBar ∧ ∀ t, ‖liftedRBlk sys d t‖ ≤ rBlkBar := by
  obtain ⟨_, _, _, rBar, _, _, _, hr, hbd⟩ := (hasBoundedData_iff sys).mp hb
  let cardFactor : ℝ :=
    max 1 (Real.sqrt ((Fintype.card (Fin d × m) : ℝ) * Fintype.card (Fin d × m)))
  refine ⟨cardFactor * rBar, by positivity, fun t ↦ ?_⟩
  have hentry : ∀ p q : Fin d × m, |liftedRBlk sys d t p q| ≤ rBar := fun p q ↦ by
    rw [liftedRBlk_apply]
    split_ifs with hpq
    · exact (norm_entry_le_l2_opNorm (sys.R (d * t + p.1.val)) p.2 q.2).trans (hbd _).2.2.2
    · simpa only [abs_zero] using hr.le
  refine (l2_opNorm_le_of_entry_le (liftedRBlk sys d t) hr.le hentry).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

/-- Uniform operator-norm bound on `liftedR sys d t` under `HasBoundedData sys`. -/
theorem l2_opNorm_liftedR_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ rTildeBar : ℝ, 0 < rTildeBar ∧ ∀ t, ‖liftedR sys d t‖ ≤ rTildeBar := by
  obtain ⟨rBlkBar, hrBlk, hRblk⟩ := l2_opNorm_liftedRBlk_le sys d hb
  obtain ⟨cDelta, _, hDelta⟩ := l2_opNorm_liftedDelta_le sys d hb
  refine ⟨rBlkBar + cDelta ^ 2, by positivity, fun t ↦ ?_⟩
  rw [liftedR_def]
  refine (norm_add_le _ _).trans (add_le_add (hRblk t) ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_transpose, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hDelta t) 2

/-- Loewner upper bound `liftedQ sys d t ≤ (liftedXi sys d t)ᵀ * liftedXi sys d t`. -/
theorem liftedQ_le_transpose_liftedXi_mul_self (sys : LtvSystemData n m) (d t : ℕ) :
    liftedQ sys d t ≤ (liftedXi sys d t)ᵀ * liftedXi sys d t := by
  rw [Matrix.le_iff, liftedQ_def, sub_sub_cancel]
  have hRinv_psd : (liftedR sys d t)⁻¹.PosSemidef := (posDef_liftedR sys d t).inv.posSemidef
  have hmul := hRinv_psd.conjTranspose_mul_mul_same ((liftedDelta sys d t)ᵀ * liftedXi sys d t)
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc] using hmul

/-- Uniform operator-norm bound on `liftedQ sys d t` under `HasBoundedData sys`. -/
theorem l2_opNorm_liftedQ_le (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) :
    ∃ qTildeBar : ℝ, 0 < qTildeBar ∧ ∀ t, ‖liftedQ sys d t‖ ≤ qTildeBar := by
  obtain ⟨cXi, hcXi, hXi⟩ := l2_opNorm_liftedXi_le sys d hb
  refine ⟨cXi ^ 2, sq_pos_of_pos hcXi, fun t ↦ ?_⟩
  by_cases hne : IsEmpty n
  · have h0 : liftedQ sys d t = 0 := by ext i; exact hne.elim i
    rw [h0, norm_zero]
    positivity
  rw [not_isEmpty_iff] at hne
  have hQ_psd := posSemidef_liftedQ sys d t
  rw [hQ_psd.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hQ_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  set v : n → ℝ := (hQ_psd.isHermitian.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hQ_psd.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hQ_psd.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dotProduct] at h1
  have hv_quad : v ⬝ᵥ (liftedQ sys d t *ᵥ v) = hQ_psd.isHermitian.maxEigenvalue := by
    rw [← hi, hQ_psd.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      hv_norm, mul_one]
  have hle_diff : 0 ≤ v ⬝ᵥ (((liftedXi sys d t)ᵀ * liftedXi sys d t - liftedQ sys d t) *ᵥ v) := by
    simpa only [star_trivial] using
      (Matrix.le_iff.mp (liftedQ_le_transpose_liftedXi_mul_self sys d t)).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, hv_quad] at hle_diff
  have hxi_quad : v ⬝ᵥ (((liftedXi sys d t)ᵀ * liftedXi sys d t) *ᵥ v) =
      (liftedXi sys d t *ᵥ v) ⬝ᵥ (liftedXi sys d t *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hxi_quad] at hle_diff
  have hbd1 : (liftedXi sys d t *ᵥ v) ⬝ᵥ (liftedXi sys d t *ᵥ v) ≤ ‖liftedXi sys d t‖ ^ 2 := by
    simpa only [hv_norm, mul_one] using dotProduct_mulVec_self_le (liftedXi sys d t) v
  exact hle_diff.trans (hbd1.trans (pow_le_pow_left₀ (norm_nonneg _) (hXi t) 2))

end LiftedOperatorNormBounds

section LiftedAFactorizationAndBounds

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma det_one_add_mul_posSemidef_ge_one {U P : Matrix n n ℝ}
    (hU : U.PosSemidef) (hP : P.PosSemidef) :
    1 ≤ (1 + U * P).det := by
  let S : Matrix n n ℝ := CFC.sqrt U
  have hS_sq : S * S = U := CFC.sqrt_mul_sqrt_self U hU.nonneg
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg U)).isHermitian
  have hdet_eq : (1 + U * P).det = (1 + S * P * S).det := by
    rw [← hS_sq, Matrix.mul_assoc S S P, Matrix.det_one_add_mul_comm S (S * P), Matrix.mul_assoc]
  have hSPS : (S * P * S).PosSemidef := by
    simpa only [hS_herm.eq] using hP.conjTranspose_mul_mul_same S
  let M : Matrix n n ℝ := 1 + S * P * S
  have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef hSPS
  let W : Matrix n n ℝ := hM.isHermitian.eigenvectorUnitary
  let eig : n → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = W * diagonal eig * Wᴴ := by
    simpa [W, eig, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hWW : (W * Wᴴ).det = 1 := by
    have h1 : W * Wᴴ = 1 := by
      simpa only [W, Unitary.coe_star, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    rw [h1, det_one]
  have hM_det : M.det = ∏ i : n, eig i := by
    rw [hspec, det_mul, det_mul, mul_right_comm, ← det_mul, hWW, one_mul, det_diagonal]
  have heig_ge_one : ∀ i : n, 1 ≤ eig i := fun i ↦ by
    set v : n → ℝ := (hM.isHermitian.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hM.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hM.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
      rwa [norm_toLp_sq_eq_dotProduct] at h1
    have hquad : v ⬝ᵥ (M *ᵥ v) = eig i := by
      rw [hM.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    have hquad_sps : 0 ≤ v ⬝ᵥ ((S * P * S) *ᵥ v) := by
      simpa only [star_trivial] using hSPS.dotProduct_mulVec_nonneg v
    rw [← hquad]
    change 1 ≤ v ⬝ᵥ ((1 + S * P * S) *ᵥ v)
    rw [add_mulVec, one_mulVec, dotProduct_add, hv_norm]
    linarith
  rw [hdet_eq]
  change 1 ≤ M.det
  rw [hM_det]
  simpa only [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ heig_ge_one i

private lemma one_add_mul_posSemidef_closedLoop_eq
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) :
    (1 + B * R⁻¹ * Bᵀ * P) * (A - B * lqrGain A B R P) = A := by
  set K := lqrGain A B R P
  set H := lqrControlHessian B R P
  have hH_unit : IsUnit H := isUnit_lqrControlHessian B hR hP
  have hHK : H * K = Bᵀ * P * A := lqrControlHessian_mul_lqrGain A B hH_unit
  have hRK : R * K = Bᵀ * P * (A - B * K) := by
    have hH_def : H * K = R * K + Bᵀ * P * (B * K) := by
      dsimp only [H]
      rw [lqrControlHessian_def, Matrix.add_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, ← hHK, hH_def]
    abel
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hBRK : B * R⁻¹ * Bᵀ * P * (A - B * K) = B * K := by
    calc B * R⁻¹ * Bᵀ * P * (A - B * K)
        = B * (R⁻¹ * (Bᵀ * P * (A - B * K))) := by simp only [Matrix.mul_assoc]
      _ = B * (R⁻¹ * (R * K)) := by rw [hRK]
      _ = B * ((R⁻¹ * R) * K) := by simp only [Matrix.mul_assoc]
      _ = B * K := by rw [Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul]
  rw [add_mul, one_mul, hBRK]
  abel

private def closedLoopTransitionProduct (M : ℕ → Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | k + 1 => M k * closedLoopTransitionProduct M k

private lemma closedLoopTransitionProduct_mulVec (M : ℕ → Matrix n n ℝ) (z : ℕ → n → ℝ)
    {H : ℕ} (hz : ∀ k < H, z (k + 1) = M k *ᵥ z k) :
    ∀ k ≤ H, z k = closedLoopTransitionProduct M k *ᵥ z 0 := by
  intro k hk
  induction k with
  | zero => simp [closedLoopTransitionProduct]
  | succ k ih =>
    have hk' : k < H := Nat.lt_of_succ_le hk
    rw [hz k hk', ih hk'.le, closedLoopTransitionProduct, ← Matrix.mulVec_mulVec]

private lemma stateTransition_shift (A : ℕ → Matrix n n ℝ) (k d : ℕ) :
    stateTransition (fun r ↦ A (k + r)) 0 d = stateTransition A k d := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [stateTransition_succ, Nat.zero_add]
    rw [ih]

private lemma liftedA_eq_closedLoopTransitionProduct (sys : LtvSystemData n m) (d t : ℕ) :
    let A' : ℕ → Matrix n n ℝ := fun r ↦ sys.A (d * t + r)
    let B' : ℕ → Matrix n m ℝ := fun r ↦ sys.B (d * t + r)
    let Q' : ℕ → Matrix n n ℝ := fun r ↦ sys.Q (d * t + r)
    let R' : ℕ → Matrix m m ℝ := fun r ↦ sys.R (d * t + r)
    let M : ℕ → Matrix n n ℝ := fun r ↦ A' r - B' r * Matrix.ltvLqrGain A' B' Q' R' 0 d r
    liftedA sys d t = closedLoopTransitionProduct M d := by
  intro A' B' Q' R' M
  have hQ'_psd : ∀ r < d, (Q' r).PosSemidef := fun r _ ↦ sys.posSemidef_Q (d * t + r)
  have hR'_pos : ∀ r < d, (R' r).PosDef := fun r _ ↦ sys.posDef_R (d * t + r)
  ext i j
  let χ : n → ℝ := Pi.single j 1
  let uOpt := Matrix.ltvLqrOptimalControl A' B' Q' R' 0 d χ
  let wOpt : Fin d × m → ℝ := fun p ↦ uOpt p.1.val p.2
  let w0 : Fin d × m → ℝ :=
    -((liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)))
  let u0 : ℕ → m → ℝ := fun r ↦ if h : r < d then fun l ↦ w0 (⟨r, h⟩, l) else 0
  have hcost_opt : Matrix.ltvLqrCost A' B' Q' R' 0 d χ uOpt =
      χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) +
        (wOpt - w0) ⬝ᵥ (liftedR sys d t *ᵥ (wOpt - w0)) := by
    have hc := liftedStageCost_eq_unlifted_blockCost sys d t χ wOpt uOpt (fun _ ↦ rfl)
    rw [Matrix.ltvLqrCost_def, Matrix.zero_mulVec, dotProduct_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ Matrix.ltvTrajectory A' B' χ uOpt r ⬝ᵥ
        (Q' r *ᵥ Matrix.ltvTrajectory A' B' χ uOpt r) + uOpt r ⬝ᵥ (R' r *ᵥ uOpt r))]
    rw [hc]
    simp only [w0, sub_eq_add_neg, neg_neg]
  have hcost_u0 : Matrix.ltvLqrCost A' B' Q' R' 0 d χ u0 = χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) := by
    have hu0 : ∀ r : Fin d, u0 r.val = fun l ↦ w0 (r, l) := fun r ↦ by
      simp [u0, r.isLt]
    have hc := shiftedInput_unlifted_blockCost_eq_lifted sys d t χ 0 u0 (by
      intro r; simpa only [zero_sub] using hu0 r)
    rw [Matrix.ltvLqrCost_def, Matrix.zero_mulVec, dotProduct_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ Matrix.ltvTrajectory A' B' χ u0 r ⬝ᵥ
        (Q' r *ᵥ Matrix.ltvTrajectory A' B' χ u0 r) + u0 r ⬝ᵥ (R' r *ᵥ u0 r))]
    simpa only [Matrix.mulVec_zero, dotProduct_zero, add_zero] using hc
  have hle : Matrix.ltvLqrCost A' B' Q' R' 0 d χ uOpt ≤
      Matrix.ltvLqrCost A' B' Q' R' 0 d χ u0 :=
    Matrix.ltvLqrCost_ltvLqrOptimalControl_le A' B' hQ'_psd hR'_pos Matrix.PosSemidef.zero χ u0
  rw [hcost_opt, hcost_u0, add_le_iff_nonpos_right] at hle
  have hnn : 0 ≤ (wOpt - w0) ⬝ᵥ (liftedR sys d t *ᵥ (wOpt - w0)) := by
    simpa only [star_trivial] using
      (posDef_liftedR sys d t).posSemidef.dotProduct_mulVec_nonneg (wOpt - w0)
  have h0 : (wOpt - w0) ⬝ᵥ (liftedR sys d t *ᵥ (wOpt - w0)) = 0 := le_antisymm hle hnn
  have hw_eq : wOpt = w0 := sub_eq_zero.mp <|
    (posDef_liftedR sys d t).mulVec_injective <| by
      simpa only [Matrix.mulVec_zero] using
        (posDef_liftedR sys d t).posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h0)
  have hu_eq : ∀ r : Fin d, uOpt r.val = fun l ↦ w0 (r, l) := fun r ↦ by
    rw [← hw_eq]
  have htraj_lifted : Matrix.ltvTrajectory A' B' χ uOpt d = liftedA sys d t *ᵥ χ := by
    simpa only [zero_sub, Matrix.mulVec_zero, add_zero] using
      shiftedInput_ltvTrajectory_eq_lifted sys d t χ 0 uOpt
        (by intro r; simpa only [zero_sub] using hu_eq r)
  have hrec : ∀ k < d, Matrix.ltvTrajectory A' B' χ uOpt (k + 1) =
      M k *ᵥ Matrix.ltvTrajectory A' B' χ uOpt k := fun k hk ↦ by
    dsimp only [uOpt, M]
    rw [Matrix.ltvTrajectory_succ, Matrix.ltvLqrOptimalControl_of_lt _ _ _ _ _ _ _ hk,
      Matrix.ltvTrajectory_ltvLqrOptimalControl, Matrix.mulVec_neg, sub_mulVec,
      Matrix.mulVec_mulVec, ← sub_eq_add_neg]
  have htraj_prod := closedLoopTransitionProduct_mulVec M (Matrix.ltvTrajectory A' B' χ uOpt)
    hrec d le_rfl
  have hzero : Matrix.ltvTrajectory A' B' χ uOpt 0 = χ := Matrix.ltvTrajectory_zero A' B' χ uOpt
  have heq_vec : liftedA sys d t *ᵥ χ = closedLoopTransitionProduct M d *ᵥ χ := by
    rw [← htraj_lifted, htraj_prod, hzero]
  have hcol := congrFun heq_vec i
  simpa only [χ, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcol

/-- Unconditional lifted-factorization theorem: `liftedA sys d t` is a finite product of
closed-loop factors `M_r` satisfying `(1 + B_{dt+r} R_{dt+r}⁻¹ B_{dt+r}ᵀ S_{r+1}) M_r = A_{dt+r}`
for PSD matrices `S_{r+1}`, whence `|(liftedA sys d t).det| ≤ |(liftedPhi sys d t).det|`. -/
theorem abs_det_liftedA_le_abs_det_liftedPhi (sys : LtvSystemData n m) (d t : ℕ) :
    |(liftedA sys d t).det| ≤ |(liftedPhi sys d t).det| := by
  let A' : ℕ → Matrix n n ℝ := fun r ↦ sys.A (d * t + r)
  let B' : ℕ → Matrix n m ℝ := fun r ↦ sys.B (d * t + r)
  let Q' : ℕ → Matrix n n ℝ := fun r ↦ sys.Q (d * t + r)
  let R' : ℕ → Matrix m m ℝ := fun r ↦ sys.R (d * t + r)
  let S : ℕ → Matrix n n ℝ := Matrix.ltvRiccatiValue A' B' Q' R' 0 d
  let M : ℕ → Matrix n n ℝ := fun r ↦ A' r - B' r * Matrix.ltvLqrGain A' B' Q' R' 0 d r
  have hQ'_psd : ∀ r < d, (Q' r).PosSemidef := fun r _ ↦ sys.posSemidef_Q (d * t + r)
  have hR'_pos : ∀ r < d, (R' r).PosDef := fun r _ ↦ sys.posDef_R (d * t + r)
  have hS_psd : ∀ r, (S r).PosSemidef :=
    Matrix.posSemidef_ltvRiccatiValue A' B' hQ'_psd hR'_pos Matrix.PosSemidef.zero
  have hprod_eq : liftedA sys d t = closedLoopTransitionProduct M d :=
    liftedA_eq_closedLoopTransitionProduct sys d t
  have hstep_det : ∀ r < d, |(M r).det| ≤ |(A' r).det| := fun r hr ↦ by
    let U : Matrix n n ℝ := B' r * (R' r)⁻¹ * (B' r)ᵀ
    have hU : U.PosSemidef := by
      simpa only [U, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hR'_pos r hr).inv.posSemidef.mul_mul_conjTranspose_same (B' r)
    have hN_ge : 1 ≤ (1 + U * S (r + 1)).det :=
      det_one_add_mul_posSemidef_ge_one hU (hS_psd (r + 1))
    have hfac := congrArg Matrix.det (one_add_mul_posSemidef_closedLoop_eq
      (A' r) (B' r) (hR'_pos r hr) (hS_psd (r + 1)))
    rw [Matrix.det_mul] at hfac
    have hN_abs : 1 ≤ |(1 + U * S (r + 1)).det| := hN_ge.trans (le_abs_self _)
    have hprod_le : 1 * |(M r).det| ≤ |(1 + U * S (r + 1)).det| * |(M r).det| :=
      mul_le_mul_of_nonneg_right hN_abs (abs_nonneg _)
    rw [one_mul, ← abs_mul] at hprod_le
    dsimp only [U, M] at hprod_le
    rw [Matrix.ltvLqrGain_def] at hprod_le
    rwa [hfac] at hprod_le
  have hprod_det : ∀ k ≤ d,
      |(closedLoopTransitionProduct M k).det| ≤ |(stateTransition A' 0 k).det| := by
    intro k hk
    induction k with
    | zero => simp [closedLoopTransitionProduct]
    | succ k ih =>
      rw [closedLoopTransitionProduct, stateTransition_succ, Matrix.det_mul, Matrix.det_mul,
        abs_mul, abs_mul, Nat.zero_add]
      exact mul_le_mul (hstep_det k (Nat.lt_of_succ_le hk)) (ih (Nat.le_of_lt hk))
        (abs_nonneg _) (abs_nonneg _)
  rw [hprod_eq, liftedPhi_eq_stateTransition, ← stateTransition_shift sys.A (d * t) d]
  exact hprod_det d le_rfl

/-- `Remark` (`rem:lifted_props`, part 1, `root.tex:405-407`): under
`HasInvertibleStateMatrices sys`, `liftedA sys d t` is nonsingular (`IsUnit`) for every `t`. -/
theorem isUnit_liftedA (sys : LtvSystemData n m) (d : ℕ)
    (hA : HasInvertibleStateMatrices sys) (t : ℕ) :
    IsUnit (liftedA sys d t) := by
  let A' : ℕ → Matrix n n ℝ := fun r ↦ sys.A (d * t + r)
  let B' : ℕ → Matrix n m ℝ := fun r ↦ sys.B (d * t + r)
  let Q' : ℕ → Matrix n n ℝ := fun r ↦ sys.Q (d * t + r)
  let R' : ℕ → Matrix m m ℝ := fun r ↦ sys.R (d * t + r)
  let S : ℕ → Matrix n n ℝ := Matrix.ltvRiccatiValue A' B' Q' R' 0 d
  let M : ℕ → Matrix n n ℝ := fun r ↦ A' r - B' r * Matrix.ltvLqrGain A' B' Q' R' 0 d r
  have hQ'_psd : ∀ r < d, (Q' r).PosSemidef := fun r _ ↦ sys.posSemidef_Q (d * t + r)
  have hR'_pos : ∀ r < d, (R' r).PosDef := fun r _ ↦ sys.posDef_R (d * t + r)
  have hS_psd : ∀ r, (S r).PosSemidef :=
    Matrix.posSemidef_ltvRiccatiValue A' B' hQ'_psd hR'_pos Matrix.PosSemidef.zero
  have hM_unit : ∀ r < d, IsUnit (M r) := fun r hr ↦ by
    have hfac := congrArg Matrix.det (one_add_mul_posSemidef_closedLoop_eq
      (A' r) (B' r) (hR'_pos r hr) (hS_psd (r + 1)))
    rw [Matrix.det_mul] at hfac
    have hAr_det : IsUnit (A' r).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ((hasInvertibleStateMatrices_iff sys).mp hA (d * t + r))
    have hMr_ne : (M r).det ≠ 0 := by
      intro h0
      dsimp only [M] at h0
      rw [Matrix.ltvLqrGain_def] at h0
      have : (A' r).det = 0 := by rw [← hfac, h0, mul_zero]
      exact hAr_det.ne_zero this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hMr_ne)
  have hprod_eq : liftedA sys d t = closedLoopTransitionProduct M d :=
    liftedA_eq_closedLoopTransitionProduct sys d t
  rw [hprod_eq]
  have hprod_unit : ∀ k ≤ d, IsUnit (closedLoopTransitionProduct M k) := fun k hk ↦ by
    induction k with
    | zero => simp [closedLoopTransitionProduct, isUnit_one]
    | succ k ih =>
      rw [closedLoopTransitionProduct]
      exact (hM_unit k (Nat.lt_of_succ_le hk)).mul (ih (Nat.le_of_lt hk))
  exact hprod_unit d le_rfl

/-- `Remark` (`rem:lifted_props`, part 2, `root.tex:405-407`): under `IsUniformlyCtrlObs sys d`,
`liftedB sys d t` has full row rank (`Function.Surjective (liftedB sys d t).mulVecLin`) for every
`t`. -/
theorem surjective_liftedB_mulVecLin (sys : LtvSystemData n m) (d : ℕ)
    (hco : IsUniformlyCtrlObs sys d) (t : ℕ) :
    Function.Surjective (liftedB sys d t).mulVecLin := by
  rw [liftedB_def, liftedGamma_eq_ctrlMatrix]
  exact (((isUniformlyCtrlObs_iff sys d).mp hco).2 (d * t)).1

/-- Uniform operator-norm bound `sup_t ‖Ã_t‖₂ < ∞` proved from `HasBoundedData sys`,
`HasUniformLiftedCtrlObs sys d`, and `|det Ã_t| ≤ |det Φ_t|` (without assuming
`inf_k λ_min(R_k) > 0`). -/
theorem l2_opNorm_liftedA_le [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ aTildeBar : ℝ, 0 < aTildeBar ∧ ∀ t, ‖liftedA sys d t‖ ≤ aTildeBar := by
  obtain ⟨cPhi, hcPhi, hPhi⟩ := l2_opNorm_liftedPhi_le sys d hb
  obtain ⟨_, _, _, aMin, haMin, hA_lb⟩ := (hasUniformLiftedCtrlObs_iff sys d).mp hu
  let N : ℕ := Fintype.card n
  let aTildeBar : ℝ := Real.sqrt (cPhi ^ (2 * N) / aMin ^ (N - 1))
  have hN_pos : 0 < N := Fintype.card_pos
  have haBar_pos : 0 < aTildeBar := by positivity
  refine ⟨aTildeBar, haBar_pos, fun t ↦ ?_⟩
  let M : Matrix n n ℝ := liftedA sys d t * (liftedA sys d t)ᵀ
  have hM_herm : M.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedA_mul_transpose sys d t)
  have hM_psd : M.PosSemidef := by
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self (liftedA sys d t)ᵀ
  have heig_ge : ∀ i : n, aMin ≤ hM_herm.eigenvalues i := fun i ↦ by
    set v : n → ℝ := (hM_herm.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hM_herm.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hM_herm.eigenvectorBasis.norm_eq_one i, one_pow]
      rwa [norm_toLp_sq_eq_dotProduct] at h1
    have h1 := hA_lb t v
    rw [hM_herm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
      mul_one] at h1
    exact h1
  obtain ⟨i₀, hi₀⟩ := hM_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hnorm_sq : ‖liftedA sys d t‖ ^ 2 = hM_herm.eigenvalues i₀ := by
    rw [hi₀, ← hM_psd.l2_opNorm_eq_maxEigenvalue, ← l2_opNorm_mul_transpose_self]
  let W : Matrix n n ℝ := hM_herm.eigenvectorUnitary
  have hWW : (W * Wᴴ).det = 1 := by
    have h1 : W * Wᴴ = 1 := by
      simpa only [W, Unitary.coe_star, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    rw [h1, det_one]
  have hM_spec : M = W * diagonal hM_herm.eigenvalues * Wᴴ := by
    simpa [W, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM_herm.spectral_theorem
  have hM_det : M.det = ∏ i : n, hM_herm.eigenvalues i := by
    conv_lhs => rw [hM_spec]
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hWW, one_mul, det_diagonal]
  have hdet_lb : ‖liftedA sys d t‖ ^ 2 * aMin ^ (N - 1) ≤ M.det := by
    rw [hM_det, hnorm_sq,
      ← Finset.mul_prod_erase Finset.univ hM_herm.eigenvalues (Finset.mem_univ i₀)]
    refine mul_le_mul_of_nonneg_left ?_ (haMin.le.trans (heig_ge i₀))
    have hcard : (Finset.univ.erase i₀ : Finset n).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    calc aMin ^ (N - 1)
        = ∏ _i ∈ Finset.univ.erase i₀, aMin := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.univ.erase i₀, hM_herm.eigenvalues i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ haMin.le) fun i _ ↦ heig_ge i
  let P : Matrix n n ℝ := liftedPhi sys d t * (liftedPhi sys d t)ᵀ
  have hP_herm : P.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hP_psd : P.PosSemidef := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self (liftedPhi sys d t)ᵀ
  have hP_spec : P = (hP_herm.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal hP_herm.eigenvalues * (hP_herm.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hP_herm.spectral_theorem
  have hP_UU : ((hP_herm.eigenvectorUnitary : Matrix n n ℝ) *
      (hP_herm.eigenvectorUnitary : Matrix n n ℝ)ᴴ).det = 1 := by
    have h1 : (hP_herm.eigenvectorUnitary : Matrix n n ℝ) *
        (hP_herm.eigenvectorUnitary : Matrix n n ℝ)ᴴ = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hP_herm.eigenvectorUnitary
    rw [h1, det_one]
  have hP_det : P.det = ∏ i : n, hP_herm.eigenvalues i := by
    conv_lhs => rw [hP_spec]
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hP_UU, one_mul, det_diagonal]
  have hP_eig_bd : ∀ i : n, 0 ≤ hP_herm.eigenvalues i ∧ hP_herm.eigenvalues i ≤ cPhi ^ 2 :=
    fun i ↦ by
      refine ⟨hP_psd.eigenvalues_nonneg i, ?_⟩
      have h1 : hP_herm.eigenvalues i ≤ hP_herm.maxEigenvalue :=
        hP_herm.eigenvalues_le_maxEigenvalue i
      rw [← hP_psd.l2_opNorm_eq_maxEigenvalue] at h1
      have h2 : ‖P‖ = ‖liftedPhi sys d t‖ ^ 2 := l2_opNorm_mul_transpose_self (liftedPhi sys d t)
      exact h1.trans (h2 ▸ pow_le_pow_left₀ (norm_nonneg _) (hPhi t) 2)
  have hP_det_ub : P.det ≤ cPhi ^ (2 * N) := by
    rw [hP_det, pow_mul]
    calc ∏ i : n, hP_herm.eigenvalues i
        ≤ ∏ _i : n, cPhi ^ 2 := Finset.prod_le_prod₀ (fun i _ ↦ (hP_eig_bd i).1)
          fun i _ ↦ (hP_eig_bd i).2
      _ = (cPhi ^ 2) ^ N := by rw [Finset.prod_const, Finset.card_univ]
  have hdet_le : M.det ≤ P.det := by
    have hM_d : M.det = (liftedA sys d t).det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    have hP_d : P.det = (liftedPhi sys d t).det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hM_d, hP_d, ← sq_abs (liftedA sys d t).det, ← sq_abs (liftedPhi sys d t).det]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_det_liftedA_le_abs_det_liftedPhi sys d t) 2
  have hsq_le : ‖liftedA sys d t‖ ^ 2 ≤ cPhi ^ (2 * N) / aMin ^ (N - 1) := by
    rw [le_div_iff₀ (pow_pos haMin _)]
    exact hdet_lb.trans (hdet_le.trans hP_det_ub)
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _)] at hrt

end LiftedAFactorizationAndBounds

section UniformInverseAndQuadraticBounds

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m]

/-- From a uniform quadratic lower bound `c (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)` (`c > 0`) on a symmetric
matrix `M`, deduce `M.PosDef`, `IsUnit M`, `c ≤ M.minEigenvalue`, and `‖M⁻¹‖ ≤ c⁻¹`. -/
theorem posDef_and_inv_l2_opNorm_le_of_quad_lower_bound {M : Matrix n n ℝ} (hM : M.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hquad : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosDef ∧ IsUnit M ∧ c ≤ hM.minEigenvalue ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  have hmin : c ≤ hM.minEigenvalue := by
    obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    set v : n → ℝ := (hM.eigenvectorBasis i).ofLp
    have hv : v ⬝ᵥ v = 1 := by
      have h1 : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hM.eigenvectorBasis.norm_eq_one i, one_pow]
      rwa [norm_toLp_sq_eq_dotProduct] at h1
    have hq := hquad v
    rwa [hM.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv, mul_one, mul_one, hi] at hq
  have hpos : M.PosDef := hM.posDef_iff_minEigenvalue_pos.mpr (hc.trans_le hmin)
  have hnorm : ‖M⁻¹‖ ≤ c⁻¹ := by
    rw [hpos.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ hc hmin
  exact ⟨hpos, hpos.isUnit, hmin, hnorm⟩

/-- Under `HasUniformLiftedCtrlObs sys d`, `liftedQ sys d t` is positive definite with uniform
inverse bound `‖(liftedQ sys d t)⁻¹‖₂ ≤ qMin⁻¹`. -/
theorem liftedQ_posDef_and_inv_l2_opNorm_le (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ qMin : ℝ, 0 < qMin ∧ ∀ t,
      (liftedQ sys d t).PosDef ∧
        qMin ≤ (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)).minEigenvalue ∧
        ‖(liftedQ sys d t)⁻¹‖ ≤ qMin⁻¹ := by
  obtain ⟨_, ⟨qMin, hq, hbd⟩, _, _⟩ := (hasUniformLiftedCtrlObs_iff sys d).mp hu
  refine ⟨qMin, hq, fun t ↦ ?_⟩
  have hherm : (liftedQ sys d t).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)
  obtain ⟨hpos, _, hmin, hnorm⟩ :=
    posDef_and_inv_l2_opNorm_le_of_quad_lower_bound hherm hq (hbd t)
  exact ⟨hpos, hmin, hnorm⟩

/-- Under `HasUniformLiftedCtrlObs sys d`, `liftedB sys d t * (liftedB sys d t)ᵀ` is positive
definite with uniform inverse bound `‖(liftedB * liftedBᵀ)⁻¹‖₂ ≤ bMin⁻¹`. -/
theorem liftedBBt_posDef_and_inv_l2_opNorm_le (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ bMin : ℝ, 0 < bMin ∧ ∀ t,
      (liftedB sys d t * (liftedB sys d t)ᵀ).PosDef ∧
        bMin ≤ (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_liftedB_mul_transpose sys d t)).minEigenvalue ∧
        ‖(liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹‖ ≤ bMin⁻¹ := by
  obtain ⟨_, _, ⟨bMin, hb, hbd⟩, _⟩ := (hasUniformLiftedCtrlObs_iff sys d).mp hu
  refine ⟨bMin, hb, fun t ↦ ?_⟩
  have hherm : (liftedB sys d t * (liftedB sys d t)ᵀ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedB_mul_transpose sys d t)
  obtain ⟨hpos, _, hmin, hnorm⟩ :=
    posDef_and_inv_l2_opNorm_le_of_quad_lower_bound hherm hb (hbd t)
  exact ⟨hpos, hmin, hnorm⟩

/-- Under `HasUniformLiftedCtrlObs sys d`, `liftedA sys d t * (liftedA sys d t)ᵀ` is positive
definite, `liftedA sys d t` is invertible (`IsUnit`), and `‖(liftedA sys d t)⁻¹‖₂ ≤ (√aMin)⁻¹`. -/
theorem liftedA_isUnit_and_inv_l2_opNorm_le (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ aMin : ℝ, 0 < aMin ∧ ∀ t,
      (liftedA sys d t * (liftedA sys d t)ᵀ).PosDef ∧
        IsUnit (liftedA sys d t) ∧
        aMin ≤ (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_liftedA_mul_transpose sys d t)).minEigenvalue ∧
        ‖(liftedA sys d t)⁻¹‖ ≤ (Real.sqrt aMin)⁻¹ := by
  obtain ⟨_, _, _, ⟨aMin, ha, hbd⟩⟩ := (hasUniformLiftedCtrlObs_iff sys d).mp hu
  refine ⟨aMin, ha, fun t ↦ ?_⟩
  have hherm : (liftedA sys d t * (liftedA sys d t)ᵀ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedA_mul_transpose sys d t)
  obtain ⟨hpos, hM_unit, hmin, hnorm⟩ :=
    posDef_and_inv_l2_opNorm_le_of_quad_lower_bound hherm ha (hbd t)
  have hA_det : IsUnit (liftedA sys d t).det := by
    have hdet2 : IsUnit ((liftedA sys d t).det * (liftedA sys d t).det) := by
      simpa only [Matrix.det_mul, Matrix.det_transpose] using
        (Matrix.isUnit_iff_isUnit_det _).mp hM_unit
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet2.ne_zero)
  have hA_unit : IsUnit (liftedA sys d t) := (Matrix.isUnit_iff_isUnit_det _).mpr hA_det
  have hAtr_det : IsUnit (liftedA sys d t)ᵀ.det := by rwa [Matrix.det_transpose]
  have hinv_eq : (liftedA sys d t * (liftedA sys d t)ᵀ)⁻¹ =
      (liftedA sys d t)⁻¹ᴴ * (liftedA sys d t)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    refine Matrix.inv_eq_right_inv ?_
    calc (liftedA sys d t * (liftedA sys d t)ᵀ) * ((liftedA sys d t)ᵀ⁻¹ * (liftedA sys d t)⁻¹)
        = liftedA sys d t * ((liftedA sys d t)ᵀ * (liftedA sys d t)ᵀ⁻¹) *
            (liftedA sys d t)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hAtr_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hA_det]
  have hsq : ‖(liftedA sys d t)⁻¹‖ ^ 2 ≤ aMin⁻¹ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (𝕜 := ℝ), ← hinv_eq]
    exact hnorm
  have hAinv_norm : ‖(liftedA sys d t)⁻¹‖ ≤ (Real.sqrt aMin)⁻¹ := by
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at hrt
  exact ⟨hpos, hA_unit, hmin, hAinv_norm⟩

end UniformInverseAndQuadraticBounds

end

end Papers.arxiv_2305_06010

end
