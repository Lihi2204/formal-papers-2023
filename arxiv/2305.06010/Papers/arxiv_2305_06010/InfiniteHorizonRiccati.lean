/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On
   receding-horizon approximation in time-varying optimal control", arXiv:2305.06010 (v1),
   https://arxiv.org/abs/2305.06010. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06010.ForstnerContraction
public import Papers.arxiv_2305_06010.LiftedBounds

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Topology.Instances.Matrix

/-!
# Lifted Infinite-Horizon Riccati Recursion (`arXiv:2305.06010`, Section 2.2)

Develops the lifted discrete-time Riccati operator $\mathcal{R}_t$ (`\eqref{eq:ricc_def}`),
its finite compositions, the Woodbury/PSD representation (`rem:PDricc`, `root.tex:500-511`),
the uniform Riccati upper bound (`\eqref{eq:RiccBounded}`, `root.tex:1128-1145`), uniform
Förstner contraction bounds (`\eqref{eq:zeteps}`), and the existence, uniform boundedness,
strict positive definiteness, and uniqueness of the infinite-horizon bounded PSD solution
$(P_t)_{t \in \mathbb{N}_0}$ to `P_t = \mathcal{R}_t(P_{t+1})` (`\eqref{eq:recursion}`).
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open Filter Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Topology

section PrivateRiccatiHelpers

private lemma smul_one_inv' {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma norm_toLp_sq_eq_dot {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma mulVec_dot {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_self_nonneg' {α : Type*} [Fintype α] (x : α → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma posSemidef_l2_opNorm_le_of_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} {C : ℝ} (hM : M.PosSemidef)
    (hMC : M ≤ C • (1 : Matrix ι ι ℝ)) : ‖M‖ ≤ C := by
  rw [hM.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  set v : ι → ℝ := (hM.isHermitian.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hM.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hM.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dot] at h1
  have hle : 0 ≤ v ⬝ᵥ ((C • (1 : Matrix ι ι ℝ) - M) *ᵥ v) := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hMC).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    hv, mul_one, hM.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv,
    mul_one, hi, sub_nonneg] at hle
  exact hle

private lemma posDef_le_l2_opNorm_smul_one' {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M ≤ ‖M‖ • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hherm : (‖M‖ • (1 : Matrix ι ι ℝ) - M).IsHermitian := by
    have hsm : (‖M‖ • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
    exact hsm.sub hM.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg, hM.l2_opNorm_eq_maxEigenvalue]
  simpa only [mul_comm (x ⬝ᵥ x)] using hM.isHermitian.dotProduct_le_maxEigenvalue_mul x

private lemma smul_one_le_of_minEigenvalue_ge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : c ≤ hM.minEigenvalue) :
    c • (1 : Matrix ι ι ℝ) ≤ M := by
  rw [Matrix.le_iff]
  have hherm : (M - c • (1 : Matrix ι ι ℝ)).IsHermitian := by
    have hsm : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
    exact hM.sub hsm
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  exact (mul_le_mul_of_nonneg_right hc (dotProduct_self_nonneg' x)).trans
    (by simpa only [star_trivial, RCLike.re_to_real] using hM.minEigenvalue_mul_dotProduct_le x)

end PrivateRiccatiHelpers

section RiccatiOperatorAndUpperBound

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The lifted discrete-time Riccati operator $\mathcal{R}_t$ (`\eqref{eq:ricc_def}`). -/
def liftedRiccati (sys : LtvSystemData n m) (d t : ℕ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.riccatiStep (liftedA sys d t) (liftedB sys d t) (liftedQ sys d t) (liftedR sys d t) P

/-- Definitional unfolding of `liftedRiccati`. -/
theorem liftedRiccati_def (sys : LtvSystemData n m) (d t : ℕ) (P : Matrix n n ℝ) :
    liftedRiccati sys d t P =
      Matrix.riccatiStep (liftedA sys d t) (liftedB sys d t) (liftedQ sys d t)
        (liftedR sys d t) P := by
  rfl

/-- Explicit factored Riccati formula matching `\eqref{eq:ricc_def}` (`root.tex:455-456`). -/
theorem liftedRiccati_eq (sys : LtvSystemData n m) (d t : ℕ) (P : Matrix n n ℝ) :
    liftedRiccati sys d t P =
      liftedQ sys d t + (liftedA sys d t)ᵀ *
        (P - P * liftedB sys d t *
          (liftedR sys d t + (liftedB sys d t)ᵀ * P * liftedB sys d t)⁻¹ *
          (liftedB sys d t)ᵀ * P) * liftedA sys d t := by
  rw [liftedRiccati_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem isSymm_liftedRiccati (sys : LtvSystemData n m) (d t : ℕ) {P : Matrix n n ℝ}
    (hP : P.IsSymm) : (liftedRiccati sys d t P).IsSymm :=
  Matrix.isSymm_riccatiStep _ _ (isSymm_liftedQ sys d t) (isSymm_liftedR sys d t) hP

theorem posSemidef_liftedRiccati (sys : LtvSystemData n m) (d t : ℕ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : (liftedRiccati sys d t P).PosSemidef :=
  Matrix.posSemidef_riccatiStep _ _ (posSemidef_liftedQ sys d t) (posDef_liftedR sys d t) hP

theorem liftedRiccati_mono (sys : LtvSystemData n m) (d t : ℕ) {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : P₁.PosSemidef) (hP₁₂ : P₁ ≤ P₂) :
    liftedRiccati sys d t P₁ ≤ liftedRiccati sys d t P₂ :=
  Matrix.le_iff.mpr <| Matrix.posSemidef_riccatiStep_sub_riccatiStep _ _
    (posSemidef_liftedQ sys d t) (posDef_liftedR sys d t) hP₁ (Matrix.le_iff.mp hP₁₂)

/-- Finite-horizon composition $\mathcal{R}_t \circ \mathcal{R}_{t+1} \circ \cdots \circ
\mathcal{R}_{t + T - 1}(X)$ of the lifted Riccati operator. -/
def liftedRiccatiIter (sys : LtvSystemData n m) (d t : ℕ) :
    ℕ → Matrix n n ℝ → Matrix n n ℝ
  | 0, X => X
  | T + 1, X => liftedRiccati sys d t (liftedRiccatiIter sys d (t + 1) T X)

@[simp] theorem liftedRiccatiIter_zero (sys : LtvSystemData n m) (d t : ℕ)
    (X : Matrix n n ℝ) : liftedRiccatiIter sys d t 0 X = X := by rfl

@[simp] theorem liftedRiccatiIter_succ (sys : LtvSystemData n m) (d t T : ℕ)
    (X : Matrix n n ℝ) :
    liftedRiccatiIter sys d t (T + 1) X =
      liftedRiccati sys d t (liftedRiccatiIter sys d (t + 1) T X) := by rfl

theorem liftedRiccatiIter_one (sys : LtvSystemData n m) (d t : ℕ)
    (X : Matrix n n ℝ) :
    liftedRiccatiIter sys d t 1 X = liftedRiccati sys d t X := by rfl

/-- Semigroup splitting law for composed Riccati operators:
$\mathcal{R}_{t, T_1 + T_2}(X) = \mathcal{R}_{t, T_1}(\mathcal{R}_{t + T_1, T_2}(X))$. -/
theorem liftedRiccatiIter_add (sys : LtvSystemData n m) (d t T₁ T₂ : ℕ)
    (X : Matrix n n ℝ) :
    liftedRiccatiIter sys d t (T₁ + T₂) X =
      liftedRiccatiIter sys d t T₁ (liftedRiccatiIter sys d (t + T₁) T₂ X) := by
  induction T₁ generalizing t with
  | zero => simp
  | succ T₁ ih =>
    rw [Nat.succ_add, liftedRiccatiIter_succ, liftedRiccatiIter_succ, ih (t + 1), Nat.add_assoc,
      Nat.add_comm 1 T₁]

/-- Exact equality between `liftedRiccatiIter sys d t T X` and the backward LTV Riccati value
recursion `Matrix.ltvRiccatiValue` shifted to starting time `t`. -/
theorem liftedRiccatiIter_eq_ltvRiccatiValue (sys : LtvSystemData n m) (d t T : ℕ)
    (X : Matrix n n ℝ) :
    liftedRiccatiIter sys d t T X =
      Matrix.ltvRiccatiValue (fun k ↦ liftedA sys d (t + k))
        (fun k ↦ liftedB sys d (t + k)) (fun k ↦ liftedQ sys d (t + k))
        (fun k ↦ liftedR sys d (t + k)) X T 0 := by
  induction T generalizing t with
  | zero => simp
  | succ T ih =>
    rw [liftedRiccatiIter_succ, liftedRiccati_def,
      Matrix.ltvRiccatiValue_lt _ _ _ _ _ (Nat.succ_pos T), Nat.add_zero]
    congr 1
    rw [ih (t + 1)]
    let A₁ := fun k ↦ liftedA sys d (t + 1 + k)
    let B₁ := fun k ↦ liftedB sys d (t + 1 + k)
    let Q₁ := fun k ↦ liftedQ sys d (t + 1 + k)
    let R₁ := fun k ↦ liftedR sys d (t + 1 + k)
    let A₂ := fun k ↦ liftedA sys d (t + k)
    let B₂ := fun k ↦ liftedB sys d (t + k)
    let Q₂ := fun k ↦ liftedQ sys d (t + k)
    let R₂ := fun k ↦ liftedR sys d (t + k)
    have hshift : ∀ M : ℕ, M ≤ T →
        Matrix.ltvRiccatiValue A₁ B₁ Q₁ R₁ X T (T - M) =
          Matrix.ltvRiccatiValue A₂ B₂ Q₂ R₂ X (T + 1) (T + 1 - M) := by
      intro M hMT
      induction M with
      | zero => simp
      | succ M ihM =>
        have hk₁ : T - (M + 1) < T := by omega
        have hk₂ : T + 1 - (M + 1) < T + 1 := by omega
        rw [Matrix.ltvRiccatiValue_lt _ _ _ _ _ hk₁, Matrix.ltvRiccatiValue_lt _ _ _ _ _ hk₂]
        have hstep1 : T - (M + 1) + 1 = T - M := by omega
        have hstep2 : T + 1 - (M + 1) + 1 = T + 1 - M := by omega
        rw [hstep1, hstep2, ihM (Nat.le_of_lt (Nat.lt_of_succ_le hMT))]
        have hidx : t + 1 + (T - (M + 1)) = t + (T + 1 - (M + 1)) := by omega
        simp only [A₁, B₁, Q₁, R₁, A₂, B₂, Q₂, R₂, hidx]
    simpa only [Nat.sub_self, show T + 1 - T = 1 by omega] using hshift T le_rfl

theorem posSemidef_liftedRiccatiIter (sys : LtvSystemData n m) (d t T : ℕ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (liftedRiccatiIter sys d t T X).PosSemidef := by
  induction T generalizing t with
  | zero => exact hX
  | succ T ih => exact posSemidef_liftedRiccati sys d t (ih (t + 1))

theorem isSymm_liftedRiccatiIter (sys : LtvSystemData n m) (d t T : ℕ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (liftedRiccatiIter sys d t T X).IsSymm := by
  induction T generalizing t with
  | zero => exact hX
  | succ T ih => exact isSymm_liftedRiccati sys d t (ih (t + 1))

theorem liftedRiccatiIter_mono (sys : LtvSystemData n m) (d t T : ℕ)
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hXY : X ≤ Y) :
    liftedRiccatiIter sys d t T X ≤ liftedRiccatiIter sys d t T Y := by
  induction T generalizing t with
  | zero => exact hXY
  | succ T ih =>
    exact liftedRiccati_mono sys d t (posSemidef_liftedRiccatiIter sys d (t + 1) T hX)
      (ih (t + 1))

theorem liftedRiccatiIter_zero_mono (sys : LtvSystemData n m) (d t N : ℕ) :
    liftedRiccatiIter sys d t N 0 ≤ liftedRiccatiIter sys d t (N + 1) 0 := by
  rw [liftedRiccatiIter_add sys d t N 1 0]
  exact liftedRiccatiIter_mono sys d t N Matrix.PosSemidef.zero
    (Matrix.le_iff.mpr (by simpa only [liftedRiccatiIter_one, sub_zero] using
      posSemidef_liftedRiccati sys d (t + N) Matrix.PosSemidef.zero))

/-! ### `rem:PDricc`: Woodbury Form and Uniform Positive Definiteness -/

/-- Auxiliary matrix $D_t(P) := P - P \tilde{B}_t (\tilde{R}_t + \tilde{B}_t^{\mathsf{T}} P
\tilde{B}_t)^{-1} \tilde{B}_t^{\mathsf{T}} P$ (`rem:PDricc`, `root.tex:503-504`). -/
def liftedD (sys : LtvSystemData n m) (d t : ℕ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  P - P * liftedB sys d t * (liftedR sys d t + (liftedB sys d t)ᵀ * P * liftedB sys d t)⁻¹ *
    (liftedB sys d t)ᵀ * P

theorem liftedRiccati_eq_add_liftedD (sys : LtvSystemData n m) (d t : ℕ) (P : Matrix n n ℝ) :
    liftedRiccati sys d t P =
      liftedQ sys d t + (liftedA sys d t)ᵀ * liftedD sys d t P * liftedA sys d t := by
  rw [liftedRiccati_eq, liftedD]

/-- `Remark` (`rem:PDricc`, `root.tex:500-506`): for every $P \in \mathbb{S}_+^n$,
$D_t(P) = P^{1/2} (I + P^{1/2} \tilde{B}_t \tilde{R}_t^{-1} \tilde{B}_t^{\mathsf{T}}
P^{1/2})^{-1} P^{1/2} \in \mathbb{S}_+^n$. -/
theorem liftedD_eq_sqrt_woodbury (sys : LtvSystemData n m) (d t : ℕ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) :
    liftedD sys d t P =
      CFC.sqrt P *
        (1 + CFC.sqrt P * liftedB sys d t * (liftedR sys d t)⁻¹ *
          (liftedB sys d t)ᵀ * CFC.sqrt P)⁻¹ *
        CFC.sqrt P := by
  let S : Matrix n n ℝ := CFC.sqrt P
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hS_tr : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
  have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  let B := liftedB sys d t
  let R := liftedR sys d t
  have hR_pos : R.PosDef := posDef_liftedR sys d t
  have hRinv_inv : (R⁻¹)⁻¹ = R :=
    Matrix.nonsing_inv_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_pos.isUnit)
  have hw := PosDef.woodbury_inv_eq_sub' (Matrix.PosDef.one (n := n) (R := ℝ)) hR_pos.inv (S * B)
  have hSB_conj : (S * B)ᴴ = Bᵀ * S := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS_tr]
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, hRinv_inv, hSB_conj] at hw
  have hmid :
      (1 + S * B * R⁻¹ * Bᵀ * S)⁻¹ =
        1 - S * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * S := by
    have h2 : R + Bᵀ * (S * (S * B)) = R + Bᵀ * (P * B) := by
      rw [← Matrix.mul_assoc S S B, hS_sq]
    calc (1 + S * B * R⁻¹ * Bᵀ * S)⁻¹
        = (1 + S * B * R⁻¹ * (Bᵀ * S))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 - S * B * (R + Bᵀ * (S * (S * B)))⁻¹ * (Bᵀ * S) := by
            simpa only [Matrix.mul_assoc] using hw
      _ = 1 - S * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * S := by
            rw [h2]; simp only [Matrix.mul_assoc]
  calc liftedD sys d t P
      = P - P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P := by rfl
    _ = P - S * (S * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * S) * S := by
          simp only [Matrix.mul_assoc]
          have hL : S * (S * (B * ((R + Bᵀ * (P * B))⁻¹ * (Bᵀ * (S * S))))) =
              P * (B * ((R + Bᵀ * (P * B))⁻¹ * (Bᵀ * P))) := by
            rw [hS_sq, ← Matrix.mul_assoc S S, hS_sq]
          rw [← hL]
    _ = S * (1 - S * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * S) * S := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_sq]
    _ = S * (1 + S * B * R⁻¹ * Bᵀ * S)⁻¹ * S := by rw [← hmid]
    _ = CFC.sqrt P * (1 + CFC.sqrt P * liftedB sys d t * (liftedR sys d t)⁻¹ *
          (liftedB sys d t)ᵀ * CFC.sqrt P)⁻¹ * CFC.sqrt P := rfl

theorem posSemidef_liftedD (sys : LtvSystemData n m) (d t : ℕ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : (liftedD sys d t P).PosSemidef := by
  rw [liftedD_eq_sqrt_woodbury sys d t hP]
  let S : Matrix n n ℝ := CFC.sqrt P
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hS_tr : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
  have hmid : (1 + S * liftedB sys d t * (liftedR sys d t)⁻¹ * (liftedB sys d t)ᵀ * S).PosDef := by
    have h1 := PosDef.add_mul_posSemidef_mul_conjTranspose
      (Matrix.PosDef.one (n := n) (R := ℝ)) (posDef_liftedR sys d t).inv.posSemidef
      (S * liftedB sys d t)
    have hconj : (S * liftedB sys d t)ᴴ = (liftedB sys d t)ᵀ * S := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS_tr]
    simpa only [hconj, Matrix.mul_assoc] using h1
  simpa only [S, hS_herm.eq] using hmid.inv.posSemidef.mul_mul_conjTranspose_same S

/-- Monotonicity lower bound `Q̃_t ≤ ℛ_t(P)` for every `P ∈ 𝕊ⁿ_+` (`rem:PDricc`). -/
theorem liftedQ_le_liftedRiccati (sys : LtvSystemData n m) (d t : ℕ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : liftedQ sys d t ≤ liftedRiccati sys d t P := by
  rw [Matrix.le_iff, liftedRiccati_eq_add_liftedD, add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_liftedD sys d t hP).conjTranspose_mul_mul_same (liftedA sys d t)

/-- `Remark` (`rem:PDricc`, `root.tex:509-511`): under `HasUniformLiftedCtrlObs sys d`,
$\mathcal{R}_t(P) \in \mathbb{S}^n_{++}$ and $\lambda_{\min}(\mathcal{R}_t(P)) \ge
\lambda_{\min}(\tilde{Q}_t) \ge q_{\min} > 0$ for every $P \in \mathbb{S}_+^n$. -/
theorem posDef_liftedRiccati_of_posSemidef [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (liftedRiccati sys d t P).PosDef := by
  obtain ⟨_, _, hq⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  exact Matrix.posDef_of_posDef_of_posSemidef_sub (hq t).1
    (Matrix.le_iff.mp (liftedQ_le_liftedRiccati sys d t hP))

theorem minEigenvalue_liftedQ_le_liftedRiccati [Nonempty n] (sys : LtvSystemData n m)
    (d t : ℕ) {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)).minEigenvalue ≤
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_liftedRiccati sys d t hP.isHermitian.isSymm)).minEigenvalue := by
  let hR := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedRiccati sys d t hP.isHermitian.isSymm)
  let hQ := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)
  obtain ⟨i, hi⟩ := hR.isLeast_range_eigenvalues_minEigenvalue.1
  set v : n → ℝ := (hR.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hR.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hR.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dot] at h1
  have h1 := hQ.minEigenvalue_mul_dotProduct_le v
  rw [hv, mul_one] at h1
  have hdiff : 0 ≤ v ⬝ᵥ ((liftedRiccati sys d t P - liftedQ sys d t) *ᵥ v) := by
    simpa only [star_trivial] using
      (Matrix.le_iff.mp (liftedQ_le_liftedRiccati sys d t hP)).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, hR.mulVec_eigenvectorBasis i, dotProduct_smul,
    smul_eq_mul, hv, mul_one, hi] at hdiff
  exact h1.trans hdiff

/-- Explicit Riccati upper-bound matrix (`\eqref{eq:RiccBounded}`,
`\eqref{eq:terminal_candidate}`): $\tilde{Q}_t + \tilde{A}_t^{\mathsf{T}}
(\tilde{B}_t \tilde{B}_t^{\mathsf{T}})^{-1} \tilde{B}_t \tilde{R}_t
\tilde{B}_t^{\mathsf{T}} (\tilde{B}_t \tilde{B}_t^{\mathsf{T}})^{-1} \tilde{A}_t$. -/
def riccatiUpperBound (sys : LtvSystemData n m) (d t : ℕ) : Matrix n n ℝ :=
  liftedQ sys d t +
    (liftedA sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ * liftedB sys d t *
      liftedR sys d t * (liftedB sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ *
      liftedA sys d t

private lemma riccatiUpperBound_eq_add_quad (sys : LtvSystemData n m) (d t : ℕ) :
    let M : Matrix (Fin d × m) n ℝ :=
      (liftedB sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ * liftedA sys d t
    riccatiUpperBound sys d t = liftedQ sys d t + Mᵀ * liftedR sys d t * M := by
  intro M
  have hBB_sym : (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_liftedB_mul_transpose sys d t).eq]
  have hMtr : Mᵀ = (liftedA sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ *
      liftedB sys d t := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hBB_sym.eq, Matrix.transpose_transpose,
      ← Matrix.mul_assoc]
  rw [riccatiUpperBound, hMtr]
  dsimp only [M]
  simp only [Matrix.mul_assoc]

theorem isSymm_riccatiUpperBound (sys : LtvSystemData n m) (d t : ℕ) :
    (riccatiUpperBound sys d t).IsSymm := by
  rw [riccatiUpperBound_eq_add_quad]
  refine (isSymm_liftedQ sys d t).add ?_
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_liftedR sys d t).eq, Matrix.mul_assoc]

theorem posDef_riccatiUpperBound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    (riccatiUpperBound sys d t).PosDef := by
  rw [riccatiUpperBound_eq_add_quad]
  obtain ⟨_, _, hq⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  have hMRM := (posDef_liftedR sys d t).posSemidef.conjTranspose_mul_mul_same
    ((liftedB sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ * liftedA sys d t)
  simp only [conjTranspose_eq_transpose_of_trivial] at hMRM
  exact (hq t).1.add_posSemidef hMRM

/-- Inequality `\eqref{eq:RiccBounded}` (`root.tex:1138-1142`): for every $P \in \mathbb{S}_+^n$,
when $\tilde{B}_t \tilde{B}_t^{\mathsf{T}}$ is nonsingular, $\mathcal{R}_t(P) \preceq
\mathrm{riccatiUpperBound}_t$. -/
theorem liftedRiccati_le_riccatiUpperBound (sys : LtvSystemData n m) (d t : ℕ)
    (hBB : IsUnit (liftedB sys d t * (liftedB sys d t)ᵀ)) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) :
    liftedRiccati sys d t P ≤ riccatiUpperBound sys d t := by
  have hherm : (riccatiUpperBound sys d t - liftedRiccati sys d t P).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_riccatiUpperBound sys d t).sub (isSymm_liftedRiccati sys d t hP.isHermitian.isSymm))
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun χ ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
  let M : Matrix (Fin d × m) n ℝ :=
    (liftedB sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ * liftedA sys d t
  let w0 : Fin d × m → ℝ := -(M *ᵥ χ)
  have hzero : liftedA sys d t *ᵥ χ + liftedB sys d t *ᵥ w0 = 0 := by
    dsimp only [w0, M]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBB), Matrix.one_mul,
      add_neg_cancel]
  have hle := Matrix.le_lqr_step_cost (liftedA sys d t) (liftedB sys d t) (liftedQ sys d t)
    (posDef_liftedR sys d t) hP χ w0
  rw [hzero, Matrix.mulVec_zero, dotProduct_zero, add_zero, ← liftedRiccati_def] at hle
  have hrhs_eq :
      χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + w0 ⬝ᵥ (liftedR sys d t *ᵥ w0) =
        χ ⬝ᵥ (riccatiUpperBound sys d t *ᵥ χ) := by
    have hquad : w0 ⬝ᵥ (liftedR sys d t *ᵥ w0) =
        χ ⬝ᵥ ((Mᵀ * liftedR sys d t * M) *ᵥ χ) := by
      dsimp only [w0]
      rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_dot,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hquad, ← dotProduct_add, ← Matrix.add_mulVec, riccatiUpperBound_eq_add_quad]
  exact hle.trans_eq hrhs_eq

/-- Uniform operator-norm bound on `riccatiUpperBound sys d t` under `HasBoundedData` and
`HasUniformLiftedCtrlObs`. -/
theorem l2_opNorm_riccatiUpperBound_le [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ rubBar : ℝ, 0 < rubBar ∧ ∀ t, ‖riccatiUpperBound sys d t‖ ≤ rubBar := by
  obtain ⟨qBar, hqBar, hQ⟩ := l2_opNorm_liftedQ_le sys d hb
  obtain ⟨aBar, haBar, hA⟩ := l2_opNorm_liftedA_le sys d hb hu
  obtain ⟨bBar, hbBar, hB⟩ := l2_opNorm_liftedB_le sys d hb
  obtain ⟨rBar, hrBar, hR⟩ := l2_opNorm_liftedR_le sys d hb
  obtain ⟨bMin, hbMin, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  refine ⟨qBar + aBar ^ 2 * bMin⁻¹ ^ 2 * bBar ^ 2 * rBar, by positivity, fun t ↦ ?_⟩
  rw [riccatiUpperBound_eq_add_quad]
  refine (norm_add_le _ _).trans (add_le_add (hQ t) ?_)
  let M : Matrix (Fin d × m) n ℝ :=
    (liftedB sys d t)ᵀ * (liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ * liftedA sys d t
  have hM_norm : ‖M‖ ≤ bBar * bMin⁻¹ * aBar := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (hA t) (norm_nonneg _) (by positivity))
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (hBB t).2.2 (norm_nonneg _) hbBar.le)
    rw [Matrix.l2_opNorm_transpose]
    exact hB t
  have hMtr_norm : ‖Mᵀ‖ ≤ bBar * bMin⁻¹ * aBar := by rwa [Matrix.l2_opNorm_transpose]
  calc ‖Mᵀ * liftedR sys d t * M‖
      ≤ ‖Mᵀ * liftedR sys d t‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Mᵀ‖ * ‖liftedR sys d t‖) * ‖M‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((bBar * bMin⁻¹ * aBar) * rBar) * (bBar * bMin⁻¹ * aBar) :=
        mul_le_mul (mul_le_mul hMtr_norm (hR t) (norm_nonneg _) (by positivity)) hM_norm
          (norm_nonneg _) (by positivity)
    _ = aBar ^ 2 * bMin⁻¹ ^ 2 * bBar ^ 2 * rBar := by ring

/-- Uniform operator-norm and Loewner upper bound on `liftedRiccati sys d t P` over all `t : ℕ`
and all `P.PosSemidef`. -/
theorem liftedRiccati_uniform_upper_bound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ M : ℝ, 0 < M ∧ ∀ t (P : Matrix n n ℝ), P.PosSemidef →
      ‖liftedRiccati sys d t P‖ ≤ M ∧ liftedRiccati sys d t P ≤ M • (1 : Matrix n n ℝ) := by
  obtain ⟨M, hM_pos, hM⟩ := l2_opNorm_riccatiUpperBound_le sys d hb hu
  obtain ⟨_, _, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  refine ⟨M, hM_pos, fun t P hP ↦ ?_⟩
  have hle_ub : liftedRiccati sys d t P ≤ riccatiUpperBound sys d t :=
    liftedRiccati_le_riccatiUpperBound sys d t (hBB t).1.isUnit hP
  have hle_M : riccatiUpperBound sys d t ≤ M • (1 : Matrix n n ℝ) :=
    (posDef_le_l2_opNorm_smul_one' (posDef_riccatiUpperBound sys d hu t).posSemidef).trans
      (smul_le_smul_of_nonneg_right (hM t) Matrix.PosSemidef.one.nonneg)
  have hric_M : liftedRiccati sys d t P ≤ M • (1 : Matrix n n ℝ) := hle_ub.trans hle_M
  exact ⟨posSemidef_l2_opNorm_le_of_le_smul_one (posSemidef_liftedRiccati sys d t hP) hric_M,
    hric_M⟩

end RiccatiOperatorAndUpperBound

section RiccatiContractionAndExistence

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Contraction parameter $\zeta_t$ (`\eqref{eq:zeta_t}`, `root.tex:1590`). -/
def liftedZeta (sys : LtvSystemData n m) (d t : ℕ) : ℝ :=
  let F := (liftedA sys d t)⁻¹ * liftedB sys d t
  ‖(liftedQ sys d t + liftedQ sys d t * F * (liftedR sys d t)⁻¹ * Fᵀ * liftedQ sys d t)⁻¹‖

/-- Symmetric matrix $M_{\epsilon, t}$ whose minimum eigenvalue is $\epsilon_t$
(`\eqref{eq:eps_t}`, `root.tex:1591`). -/
def liftedMε (sys : LtvSystemData n m) (d t : ℕ) : Matrix n n ℝ :=
  let F := (liftedA sys d t)⁻¹ * liftedB sys d t
  F * (liftedR sys d t + Fᵀ * liftedQ sys d t * F)⁻¹ * Fᵀ

private lemma isSymm_transpose_mul_mul_inner {α β : Type*} [Fintype α]
    (F : Matrix α β ℝ) {Q : Matrix α α ℝ} (hQ : Q.IsSymm) : (Fᵀ * Q * F).IsSymm := by
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

private lemma isSymm_mul_mul_transpose_inner {α β : Type*} [Fintype β]
    (F : Matrix α β ℝ) {H : Matrix β β ℝ} (hH : H.IsSymm) : (F * H * Fᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

private lemma dotProduct_mul_mul_transpose {α β : Type*} [Fintype α] [Fintype β]
    (F : Matrix α β ℝ) (H : Matrix β β ℝ) (x : α → ℝ) :
    x ⬝ᵥ ((F * H * Fᵀ) *ᵥ x) = (Fᵀ *ᵥ x) ⬝ᵥ (H *ᵥ (Fᵀ *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
    mulVec_dot, dotProduct_comm]

theorem isSymm_liftedMε (sys : LtvSystemData n m) (d t : ℕ) :
    (liftedMε sys d t).IsSymm := by
  rw [liftedMε]
  have hden : (liftedR sys d t +
      ((liftedA sys d t)⁻¹ * liftedB sys d t)ᵀ * liftedQ sys d t *
        ((liftedA sys d t)⁻¹ * liftedB sys d t)).IsSymm :=
    (isSymm_liftedR sys d t).add
      (isSymm_transpose_mul_mul_inner _ (isSymm_liftedQ sys d t))
  have hden_inv : (liftedR sys d t +
      ((liftedA sys d t)⁻¹ * liftedB sys d t)ᵀ * liftedQ sys d t *
        ((liftedA sys d t)⁻¹ * liftedB sys d t))⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hden.eq]
  exact isSymm_mul_mul_transpose_inner _ hden_inv

/-- Contraction parameter $\epsilon_t$ (`\eqref{eq:eps_t}`, `root.tex:1591`). -/
def liftedEps [Nonempty n] (sys : LtvSystemData n m) (d t : ℕ) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedMε sys d t)).minEigenvalue

private lemma liftedB_mulVecLin_surjective (sys : LtvSystemData n m) (d t : ℕ)
    (hBB : (liftedB sys d t * (liftedB sys d t)ᵀ).PosDef) :
    Function.Surjective (liftedB sys d t).mulVecLin := fun y ↦ by
  refine ⟨(liftedB sys d t)ᵀ *ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ *ᵥ y), ?_⟩
  change liftedB sys d t *ᵥ
    ((liftedB sys d t)ᵀ *ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ *ᵥ y)) = y
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBB.isUnit),
    Matrix.one_mulVec]

theorem liftedRiccati_forstnerDist_le [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) {Y Z : Matrix n n ℝ} (hY : Y.PosDef)
    (hZ : Z.PosDef) :
    forstnerDist (liftedRiccati sys d t Y) (liftedRiccati sys d t Z) ≤
      (liftedZeta sys d t / (liftedZeta sys d t + liftedEps sys d t)) * forstnerDist Y Z := by
  obtain ⟨_, _, hq⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  obtain ⟨_, _, hA_all⟩ := liftedA_isUnit_and_inv_l2_opNorm_le sys d hu
  obtain ⟨_, _, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  simpa only [liftedRiccati_def, liftedZeta, liftedEps, liftedMε] using
    riccatiStep_forstnerDist_le (hA_all t).2.1 (liftedB_mulVecLin_surjective sys d t (hBB t).1)
      (hq t).1 (posDef_liftedR sys d t) hY hZ

private lemma liftedZeta_le_of_qMin [Nonempty n] (sys : LtvSystemData n m) (d t : ℕ)
    {qMin : ℝ} (hqMin : 0 < qMin) (hQ_pos : (liftedQ sys d t).PosDef)
    (hQ_min : qMin ≤ (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)).minEigenvalue) :
    liftedZeta sys d t ≤ qMin⁻¹ := by
  rw [liftedZeta]
  let F := (liftedA sys d t)⁻¹ * liftedB sys d t
  let Zden := liftedQ sys d t + liftedQ sys d t * F * (liftedR sys d t)⁻¹ * Fᵀ * liftedQ sys d t
  have hQFRFQ : (liftedQ sys d t * F * (liftedR sys d t)⁻¹ * Fᵀ * liftedQ sys d t).PosSemidef := by
    have hFRF : (F * (liftedR sys d t)⁻¹ * Fᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posDef_liftedR sys d t).inv.posSemidef.mul_mul_conjTranspose_same F
    have hQtr : (liftedQ sys d t)ᴴ = liftedQ sys d t := hQ_pos.isHermitian.eq
    have heq : liftedQ sys d t * F * (liftedR sys d t)⁻¹ * Fᵀ * liftedQ sys d t =
        (liftedQ sys d t)ᴴ * (F * (liftedR sys d t)⁻¹ * Fᵀ) * liftedQ sys d t := by
      rw [hQtr]; simp only [Matrix.mul_assoc]
    rw [heq]; exact hFRF.conjTranspose_mul_mul_same _
  have hq_le_Q : qMin • (1 : Matrix n n ℝ) ≤ liftedQ sys d t :=
    smul_one_le_of_minEigenvalue_ge _ hQ_min
  have hq_le_Z : qMin • (1 : Matrix n n ℝ) ≤ Zden :=
    hq_le_Q.trans (le_add_of_nonneg_right hQFRFQ.nonneg)
  have hZ_inv_le : Zden⁻¹ ≤ qMin⁻¹ • (1 : Matrix n n ℝ) := by
    rw [← smul_one_inv' hqMin.ne']
    exact (Matrix.PosDef.one.smul hqMin).inv_le_inv hq_le_Z
  have hZ_inv_pos : Zden⁻¹.PosDef := (hQ_pos.add_posSemidef hQFRFQ).inv
  exact posSemidef_l2_opNorm_le_of_le_smul_one hZ_inv_pos.posSemidef hZ_inv_le

private lemma liftedEps_ge_of_bounds [Nonempty n] (sys : LtvSystemData n m) (d t : ℕ)
    {bMin aMin aBar bBar qBar rBar : ℝ} (hbMin : 0 < bMin)
    (haMin : 0 < aMin) (haBar : 0 < aBar) (hbBar : 0 < bBar) (hqBar : 0 < qBar)
    (hrBar : 0 < rBar)
    (hQ_ub : ‖liftedQ sys d t‖ ≤ qBar) (hR_ub : ‖liftedR sys d t‖ ≤ rBar)
    (hB_ub : ‖liftedB sys d t‖ ≤ bBar)
    (hBB_pos : (liftedB sys d t * (liftedB sys d t)ᵀ).PosDef)
    (hBB_min : bMin ≤ (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_liftedB_mul_transpose sys d t)).minEigenvalue)
    (hA_unit : IsUnit (liftedA sys d t)) (hA_ub : ‖liftedA sys d t‖ ≤ aBar)
    (hAinv_ub : ‖(liftedA sys d t)⁻¹‖ ≤ (Real.sqrt aMin)⁻¹) :
    bMin / ((rBar + ((Real.sqrt aMin)⁻¹ * bBar) ^ 2 * qBar) * aBar ^ 2) ≤
      liftedEps sys d t := by
  let aInv : ℝ := (Real.sqrt aMin)⁻¹
  have haInv_pos : 0 < aInv := by positivity
  let hBar : ℝ := rBar + (aInv * bBar) ^ 2 * qBar
  have hhBar_pos : 0 < hBar := by positivity
  let εMin : ℝ := bMin / (hBar * aBar ^ 2)
  have hεMin_pos : 0 < εMin := by positivity
  let F := (liftedA sys d t)⁻¹ * liftedB sys d t
  let H := liftedR sys d t + Fᵀ * liftedQ sys d t * F
  have hH_pos : H.PosDef := by
    refine (posDef_liftedR sys d t).add_posSemidef ?_
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_liftedQ sys d t).conjTranspose_mul_mul_same F
  have hF_norm : ‖F‖ ≤ aInv * bBar :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hAinv_ub hB_ub (norm_nonneg _) haInv_pos.le)
  have hH_norm : ‖H‖ ≤ hBar := by
    refine (norm_add_le _ _).trans (add_le_add hR_ub ?_)
    have hFtr : ‖Fᵀ‖ ≤ aInv * bBar := by rwa [Matrix.l2_opNorm_transpose]
    calc ‖Fᵀ * liftedQ sys d t * F‖
        ≤ ‖Fᵀ * liftedQ sys d t‖ * ‖F‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Fᵀ‖ * ‖liftedQ sys d t‖) * ‖F‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((aInv * bBar) * qBar) * (aInv * bBar) :=
          mul_le_mul (mul_le_mul hFtr hQ_ub (norm_nonneg _) (by positivity)) hF_norm
            (norm_nonneg _) (by positivity)
      _ = (aInv * bBar) ^ 2 * qBar := by ring
  have : Nonempty (Fin d × m) := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    have hB0 : liftedB sys d t * (liftedB sys d t)ᵀ = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Fintype.sum_eq_zero _ fun k ↦ False.elim (hem.false k)
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hx : (Pi.single i₀ (1 : ℝ) : n → ℝ) ≠ 0 := fun h ↦
      one_ne_zero (α := ℝ) (by simpa using congrFun h i₀)
    have hpos := hBB_pos.dotProduct_mulVec_pos hx
    rw [hB0, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hH_le : H ≤ hBar • (1 : Matrix (Fin d × m) (Fin d × m) ℝ) :=
    (posDef_le_l2_opNorm_smul_one' hH_pos.posSemidef).trans
      (smul_le_smul_of_nonneg_right hH_norm Matrix.PosSemidef.one.nonneg)
  have hHinv_ge : hBar⁻¹ • (1 : Matrix (Fin d × m) (Fin d × m) ℝ) ≤ H⁻¹ := by
    rw [← smul_one_inv' hhBar_pos.ne']
    exact hH_pos.inv_le_inv hH_le
  have hquad : ∀ x : n → ℝ, εMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (liftedMε sys d t *ᵥ x) := fun x ↦ by
    let y : n → ℝ := ((liftedA sys d t)⁻¹)ᵀ *ᵥ x
    have hy_tr : x = (liftedA sys d t)ᵀ *ᵥ y := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit),
        Matrix.transpose_one, Matrix.one_mulVec]
    have hx_norm : x ⬝ᵥ x ≤ aBar ^ 2 * (y ⬝ᵥ y) := by
      have h1 : ‖WithLp.toLp 2 ((liftedA sys d t)ᵀ *ᵥ y)‖ ≤
          ‖(liftedA sys d t)ᵀ‖ * ‖WithLp.toLp 2 y‖ :=
        Matrix.l2_opNorm_mulVec (𝕜 := ℝ) (liftedA sys d t)ᵀ (WithLp.toLp 2 y)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot, Matrix.l2_opNorm_transpose, ← hy_tr]
        at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA_ub 2)
        (dotProduct_self_nonneg' y))
    have hBy : bMin * (y ⬝ᵥ y) ≤ (Fᵀ *ᵥ x) ⬝ᵥ (Fᵀ *ᵥ x) := by
      have hFy : Fᵀ *ᵥ x = (liftedB sys d t)ᵀ *ᵥ y := by
        dsimp only [F, y]; rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
      rw [hFy, mulVec_dot (liftedB sys d t)ᵀ y ((liftedB sys d t)ᵀ *ᵥ y),
        Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      have hray := (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_liftedB_mul_transpose sys d t)).minEigenvalue_mul_dotProduct_le y
      have hray' :
          (Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_liftedB_mul_transpose sys d t)).minEigenvalue * (y ⬝ᵥ y) ≤
            y ⬝ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ) *ᵥ y) := by
        simpa only [star_trivial, RCLike.re_to_real] using hray
      exact (mul_le_mul_of_nonneg_right hBB_min (dotProduct_self_nonneg' y)).trans hray'
    have hHlb : hBar⁻¹ * ((Fᵀ *ᵥ x) ⬝ᵥ (Fᵀ *ᵥ x)) ≤ (Fᵀ *ᵥ x) ⬝ᵥ (H⁻¹ *ᵥ (Fᵀ *ᵥ x)) := by
      have hsub : 0 ≤ (Fᵀ *ᵥ x) ⬝ᵥ ((H⁻¹ - hBar⁻¹ • 1) *ᵥ (Fᵀ *ᵥ x)) := by
        simpa only [star_trivial] using (Matrix.le_iff.mp hHinv_ge).dotProduct_mulVec_nonneg _
      rwa [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at hsub
    have hMe_eq : x ⬝ᵥ (liftedMε sys d t *ᵥ x) = (Fᵀ *ᵥ x) ⬝ᵥ (H⁻¹ *ᵥ (Fᵀ *ᵥ x)) :=
      dotProduct_mul_mul_transpose F H⁻¹ x
    rw [hMe_eq]
    calc εMin * (x ⬝ᵥ x)
        ≤ εMin * (aBar ^ 2 * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hx_norm hεMin_pos.le
      _ = hBar⁻¹ * (bMin * (y ⬝ᵥ y)) := by
          dsimp only [εMin]; field_simp [haBar.ne', hhBar_pos.ne']
      _ ≤ hBar⁻¹ * ((Fᵀ *ᵥ x) ⬝ᵥ (Fᵀ *ᵥ x)) := mul_le_mul_of_nonneg_left hBy (by positivity)
      _ ≤ (Fᵀ *ᵥ x) ⬝ᵥ (H⁻¹ *ᵥ (Fᵀ *ᵥ x)) := hHlb
  have hres := (posDef_and_inv_l2_opNorm_le_of_quad_lower_bound
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedMε sys d t)) hεMin_pos hquad).2.2.1
  simpa only [liftedEps] using hres

/-- Uniform contraction parameters $\overline{\zeta} < +\infty$ and $\underline{\epsilon} > 0$
and uniform Förstner contraction factor $\overline{\rho} = \overline{\zeta} /
(\overline{\zeta} + \underline{\epsilon}) < 1$ under `HasBoundedData` and
`HasUniformLiftedCtrlObs`. -/
theorem exists_uniform_riccati_contraction [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ ζBar εMin : ℝ, 0 < ζBar ∧ 0 < εMin ∧
      (∀ t, 0 < liftedZeta sys d t ∧ liftedZeta sys d t ≤ ζBar) ∧
      (∀ t, εMin ≤ liftedEps sys d t) ∧
      (∀ t {Y Z : Matrix n n ℝ}, Y.PosDef → Z.PosDef →
        forstnerDist (liftedRiccati sys d t Y) (liftedRiccati sys d t Z) ≤
          (ζBar / (ζBar + εMin)) * forstnerDist Y Z) := by
  obtain ⟨qMin, hqMin, hQ_lb⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  obtain ⟨bMin, hbMin, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  obtain ⟨aMin, haMin, hA_all⟩ := liftedA_isUnit_and_inv_l2_opNorm_le sys d hu
  obtain ⟨aBar, haBar, hA_ub⟩ := l2_opNorm_liftedA_le sys d hb hu
  obtain ⟨bBar, hbBar, hB_ub⟩ := l2_opNorm_liftedB_le sys d hb
  obtain ⟨qBar, hqBar, hQ_ub⟩ := l2_opNorm_liftedQ_le sys d hb
  obtain ⟨rBar, hrBar, hR_ub⟩ := l2_opNorm_liftedR_le sys d hb
  let εMin : ℝ := bMin / ((rBar + ((Real.sqrt aMin)⁻¹ * bBar) ^ 2 * qBar) * aBar ^ 2)
  have hεMin_pos : 0 < εMin := by positivity
  have hζ_le : ∀ t, 0 < liftedZeta sys d t ∧ liftedZeta sys d t ≤ qMin⁻¹ := fun t ↦ by
    have hparams := riccatiStep_contraction_params (hA_all t).2.1
      (liftedB_mulVecLin_surjective sys d t (hBB t).1) (hQ_lb t).1 (posDef_liftedR sys d t)
    exact ⟨hparams.1, liftedZeta_le_of_qMin sys d t hqMin (hQ_lb t).1 (hQ_lb t).2.1⟩
  have hε_ge : ∀ t, εMin ≤ liftedEps sys d t := fun t ↦
    liftedEps_ge_of_bounds sys d t hbMin haMin haBar hbBar hqBar hrBar
      (hQ_ub t) (hR_ub t) (hB_ub t) (hBB t).1 (hBB t).2.1 (hA_all t).2.1 (hA_ub t)
      (hA_all t).2.2.2
  refine ⟨qMin⁻¹, εMin, inv_pos.mpr hqMin, hεMin_pos, hζ_le, hε_ge, fun t {Y Z} hY hZ ↦ ?_⟩
  have h1 := liftedRiccati_forstnerDist_le sys d hu t hY hZ
  have hparams := riccatiStep_contraction_params (hA_all t).2.1
    (liftedB_mulVecLin_surjective sys d t (hBB t).1) (hQ_lb t).1 (posDef_liftedR sys d t)
  have hε_pos : 0 < liftedEps sys d t := by
    simpa only [liftedEps, liftedMε] using hparams.2.1
  have hfrac : liftedZeta sys d t / (liftedZeta sys d t + liftedEps sys d t) ≤
      qMin⁻¹ / (qMin⁻¹ + εMin) := by
    have hzl := (hζ_le t).2
    have hzp := (hζ_le t).1
    have heg := hε_ge t
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right hfrac (forstnerDist_nonneg Y Z))

/-- Continuity of $P \mapsto \mathcal{R}_t(P)$ at every $P \in \mathbb{S}_+^n$. -/
theorem liftedRiccati_continuousAt (sys : LtvSystemData n m) (d t : ℕ) {L : Matrix n n ℝ}
    (hL : L.PosSemidef) : ContinuousAt (liftedRiccati sys d t) L := by
  let S : Matrix n n ℝ → Matrix (Fin d × m) (Fin d × m) ℝ :=
    fun P ↦ liftedR sys d t + (liftedB sys d t)ᵀ * P * liftedB sys d t
  have hS_cont : Continuous S :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hSL_pos : (S L).PosDef :=
    Matrix.posDef_lqrControlHessian (liftedB sys d t) (posDef_liftedR sys d t) hL
  have hSinv_cont : ContinuousAt (fun P ↦ (S P)⁻¹) L :=
    ContinuousAt.matrix_inv hS_cont.continuousAt
      ((Matrix.isUnit_iff_isUnit_det _).mp hSL_pos.isUnit).ne_zero
  have hfun : liftedRiccati sys d t =
      fun P ↦ liftedQ sys d t + (liftedA sys d t)ᵀ * P * liftedA sys d t -
        (liftedA sys d t)ᵀ * P * liftedB sys d t * (S P)⁻¹ *
          ((liftedB sys d t)ᵀ * P * liftedA sys d t) := by
    ext P i j
    rw [liftedRiccati_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  rw [hfun]
  have hmain : ContinuousAt (fun P ↦ liftedQ sys d t + (liftedA sys d t)ᵀ * P * liftedA sys d t)
      L :=
    (continuous_const.add
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)).continuousAt
  have hB1 : ContinuousAt (fun P ↦ (liftedA sys d t)ᵀ * P * liftedB sys d t) L :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt
  have hB2 : ContinuousAt (fun P ↦ (liftedB sys d t)ᵀ * P * liftedA sys d t) L :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt
  have hB1S : ContinuousAt (fun P ↦ ((liftedA sys d t)ᵀ * P * liftedB sys d t) * (S P)⁻¹) L :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hB1.prodMk hSinv_cont)
  exact hmain.sub ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hB1S.prodMk hB2))

end RiccatiContractionAndExistence

section InfiniteHorizonRiccatiSolution

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The infinite-horizon Riccati solution $(P_t)_{t \in \mathbb{N}_0}$ (`\eqref{eq:recursion}`),
constructed as the Loewner monotone entrywise limit of the zero-terminal finite-horizon backward
Riccati iterates `liftedRiccatiIter sys d t N 0` as `N → ∞`. -/
def liftedInfRiccati (sys : LtvSystemData n m) (d t : ℕ) : Matrix n n ℝ :=
  Matrix.loewnerLim (fun N ↦ liftedRiccatiIter sys d t N 0)

theorem tendsto_liftedRiccatiIter_zero [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    Tendsto (fun N ↦ liftedRiccatiIter sys d t N 0) atTop (𝓝 (liftedInfRiccati sys d t)) := by
  obtain ⟨M, hM_pos, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  have hmono :
      ∀ N, (liftedRiccatiIter sys d t (N + 1) 0 - liftedRiccatiIter sys d t N 0).PosSemidef :=
    fun N ↦ Matrix.le_iff.mp (liftedRiccatiIter_zero_mono sys d t N)
  have hbdd : ∀ N, (M • (1 : Matrix n n ℝ) - liftedRiccatiIter sys d t N 0).PosSemidef := fun N ↦ by
    cases N with
    | zero =>
      simpa only [liftedRiccatiIter_zero, sub_zero] using
        Matrix.PosSemidef.one.smul hM_pos.le
    | succ N =>
      rw [liftedRiccatiIter_succ]
      exact Matrix.le_iff.mp
        (hM t _ (posSemidef_liftedRiccatiIter sys d (t + 1) N Matrix.PosSemidef.zero)).2
  exact Matrix.tendsto_loewnerLim hmono hbdd

theorem isSymm_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    (liftedInfRiccati sys d t).IsSymm := by
  obtain ⟨M, hM_pos, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  have hMsymm : (M • (1 : Matrix n n ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hmono :
      ∀ N, (liftedRiccatiIter sys d t (N + 1) 0 - liftedRiccatiIter sys d t N 0).PosSemidef :=
    fun N ↦ Matrix.le_iff.mp (liftedRiccatiIter_zero_mono sys d t N)
  have hbdd : ∀ N, (M • (1 : Matrix n n ℝ) - liftedRiccatiIter sys d t N 0).PosSemidef := fun N ↦ by
    cases N with
    | zero =>
      simpa only [liftedRiccatiIter_zero, sub_zero] using Matrix.PosSemidef.one.smul hM_pos.le
    | succ N =>
      rw [liftedRiccatiIter_succ]
      exact Matrix.le_iff.mp
        (hM t _ (posSemidef_liftedRiccatiIter sys d (t + 1) N Matrix.PosSemidef.zero)).2
  exact Matrix.isSymm_loewnerLim hMsymm hmono hbdd

theorem liftedRiccatiIter_zero_le_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t N : ℕ) :
    liftedRiccatiIter sys d t N 0 ≤ liftedInfRiccati sys d t := by
  obtain ⟨M, hM_pos, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  have hmono :
      ∀ k, (liftedRiccatiIter sys d t (k + 1) 0 - liftedRiccatiIter sys d t k 0).PosSemidef :=
    fun k ↦ Matrix.le_iff.mp (liftedRiccatiIter_zero_mono sys d t k)
  have hbdd : ∀ k, (M • (1 : Matrix n n ℝ) - liftedRiccatiIter sys d t k 0).PosSemidef := fun k ↦ by
    cases k with
    | zero =>
      simpa only [liftedRiccatiIter_zero, sub_zero] using Matrix.PosSemidef.one.smul hM_pos.le
    | succ k =>
      rw [liftedRiccatiIter_succ]
      exact Matrix.le_iff.mp
        (hM t _ (posSemidef_liftedRiccatiIter sys d (t + 1) k Matrix.PosSemidef.zero)).2
  exact Matrix.le_iff.mpr (Matrix.posSemidef_loewnerLim_sub hmono hbdd N)

theorem posSemidef_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    (liftedInfRiccati sys d t).PosSemidef := by
  simpa only [liftedRiccatiIter_zero, sub_zero] using
    Matrix.le_iff.mp (liftedRiccatiIter_zero_le_liftedInfRiccati sys d hb hu t 0)

/-- Backward recursion `\eqref{eq:recursion}` (`root.tex:449`):
$P_t = \mathcal{R}_t(P_{t+1})$ for all $t \in \mathbb{N}_0$. -/
theorem liftedInfRiccati_eq_riccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    liftedInfRiccati sys d t = liftedRiccati sys d t (liftedInfRiccati sys d (t + 1)) := by
  have hlim0 := tendsto_liftedRiccatiIter_zero sys d hb hu t
  have hlim_shift :
      Tendsto (fun N ↦ liftedRiccatiIter sys d t (N + 1) 0) atTop (𝓝 (liftedInfRiccati sys d t)) :=
    hlim0.comp (tendsto_add_atTop_nat 1)
  have hlim1 := tendsto_liftedRiccatiIter_zero sys d hb hu (t + 1)
  have hcont := liftedRiccati_continuousAt sys d t (posSemidef_liftedInfRiccati sys d hb hu (t + 1))
  have hlim_ric :
      Tendsto (fun N ↦ liftedRiccati sys d t (liftedRiccatiIter sys d (t + 1) N 0)) atTop
        (𝓝 (liftedRiccati sys d t (liftedInfRiccati sys d (t + 1)))) :=
    hcont.tendsto.comp hlim1
  simp only [← liftedRiccatiIter_succ] at hlim_ric
  exact tendsto_nhds_unique hlim_shift hlim_ric

/-- Multi-step backward recursion `P_t = ℛ_t ∘ ⋯ ∘ ℛ_{t+T-1}(P_{t+T})`. -/
theorem liftedInfRiccati_eq_riccatiIter [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t T : ℕ) :
    liftedInfRiccati sys d t = liftedRiccatiIter sys d t T (liftedInfRiccati sys d (t + T)) := by
  induction T generalizing t with
  | zero => simp
  | succ T ih =>
    rw [liftedRiccatiIter_succ, show t + (T + 1) = (t + 1) + T by omega, ← ih (t + 1)]
    exact liftedInfRiccati_eq_riccati sys d hb hu t

/-- `Remark` (`rem:PDricc`, `root.tex:509-511`): `P_t ∈ 𝕊ⁿ_{++}` and `Q̃_t ≤ P_t`. -/
theorem liftedQ_le_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    liftedQ sys d t ≤ liftedInfRiccati sys d t := by
  rw [liftedInfRiccati_eq_riccati sys d hb hu t]
  exact liftedQ_le_liftedRiccati sys d t (posSemidef_liftedInfRiccati sys d hb hu (t + 1))

theorem posDef_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    (liftedInfRiccati sys d t).PosDef := by
  rw [liftedInfRiccati_eq_riccati sys d hb hu t]
  exact posDef_liftedRiccati_of_posSemidef sys d hu t
    (posSemidef_liftedInfRiccati sys d hb hu (t + 1))

theorem liftedInfRiccati_le_riccatiUpperBound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    liftedInfRiccati sys d t ≤ riccatiUpperBound sys d t := by
  obtain ⟨_, _, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  rw [liftedInfRiccati_eq_riccati sys d hb hu t]
  exact liftedRiccati_le_riccatiUpperBound sys d t (hBB t).1.isUnit
    (posSemidef_liftedInfRiccati sys d hb hu (t + 1))

/-- Uniform boundedness `\eqref{eq:p_ub}` (`root.tex:1376`):
$\overline{\lambda} := \sup_{t \in \mathbb{N}_0} \|P_t\|_2 < +\infty$. -/
theorem l2_opNorm_liftedInfRiccati_le [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    ∃ pBar : ℝ, 0 < pBar ∧ ∀ t, ‖liftedInfRiccati sys d t‖ ≤ pBar ∧
      liftedInfRiccati sys d t ≤ pBar • (1 : Matrix n n ℝ) := by
  obtain ⟨M, hM_pos, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  refine ⟨M, hM_pos, fun t ↦ ?_⟩
  rw [liftedInfRiccati_eq_riccati sys d hb hu t]
  exact hM t _ (posSemidef_liftedInfRiccati sys d hb hu (t + 1))

private lemma forstnerDist_le_of_smul_one_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M)
    (hcA : c • (1 : Matrix ι ι ℝ) ≤ A) (hAM : A ≤ M • (1 : Matrix ι ι ℝ))
    (hcB : c • (1 : Matrix ι ι ℝ) ≤ B) (hBM : B ≤ M • (1 : Matrix ι ι ℝ)) :
    forstnerDist A B ≤ Real.sqrt (Fintype.card ι) * Real.log (M / c) := by
  have hM : 0 < M := hc.trans_le hcM
  have hA : A.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub
    (Matrix.PosDef.one.smul hc) (Matrix.le_iff.mp hcA)
  have hB : B.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub
    (Matrix.PosDef.one.smul hc) (Matrix.le_iff.mp hcB)
  have hBinv_lo : M⁻¹ • (1 : Matrix ι ι ℝ) ≤ B⁻¹ := by
    rw [← smul_one_inv' hM.ne']
    exact hB.inv_le_inv hBM
  have hBinv_hi : B⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [← smul_one_inv' hc.ne']
    exact (Matrix.PosDef.one.smul hc).inv_le_inv hcB
  let S : Matrix ι ι ℝ := (CFC.sqrt B)⁻¹
  have hS_herm : S.IsHermitian := by
    have hsq : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    rw [IsHermitian, conjTranspose_nonsing_inv, hsq.eq]
  have hS_sq : S * S = B⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h1 := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
    have hunit := hB.isStrictlyPositive.isUnit_cfcSqrt B
    have hm : CFC.sqrt B * S = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    calc B * (S * S) = CFC.sqrt B * (CFC.sqrt B * S) * S := by
          nth_rw 1 [← h1]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hm, Matrix.mul_one, hm]
  let H : Matrix ι ι ℝ := forstnerMiddle B A
  have hH_pos : H.PosDef := posDef_forstnerMiddle hB hA
  have hH_lo : (c / M) • (1 : Matrix ι ι ℝ) ≤ H := by
    have h1 : S * (c • (1 : Matrix ι ι ℝ)) * S ≤ S * A * S := by
      have hdiff : S * A * S - S * (c • (1 : Matrix ι ι ℝ)) * S =
          S * (A - c • (1 : Matrix ι ι ℝ)) * S := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [Matrix.le_iff, hdiff]
      simpa only [hS_herm.eq] using (Matrix.le_iff.mp hcA).mul_mul_conjTranspose_same S
    have h2 : S * (c • (1 : Matrix ι ι ℝ)) * S = c • B⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq]
    have h3 : (c / M) • (1 : Matrix ι ι ℝ) ≤ c • B⁻¹ := by
      simpa only [smul_smul, div_eq_mul_inv] using smul_le_smul_of_nonneg_left hBinv_lo hc.le
    exact h3.trans (h2 ▸ h1)
  have hH_hi : H ≤ (M / c) • (1 : Matrix ι ι ℝ) := by
    have h1 : S * A * S ≤ S * (M • (1 : Matrix ι ι ℝ)) * S := by
      have hdiff : S * (M • (1 : Matrix ι ι ℝ)) * S - S * A * S =
          S * (M • (1 : Matrix ι ι ℝ) - A) * S := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [Matrix.le_iff, hdiff]
      simpa only [hS_herm.eq] using (Matrix.le_iff.mp hAM).mul_mul_conjTranspose_same S
    have h2 : S * (M • (1 : Matrix ι ι ℝ)) * S = M • B⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS_sq]
    have h3 : M • B⁻¹ ≤ (M / c) • (1 : Matrix ι ι ℝ) := by
      simpa only [smul_smul, div_eq_mul_inv] using smul_le_smul_of_nonneg_left hBinv_hi hM.le
    exact (h1.trans (h2 ▸ le_rfl)).trans h3
  have heig :
      ∀ i : ι, |Real.log (hH_pos.isHermitian.eigenvalues i)| ≤ Real.log (M / c) := fun i ↦ by
    set v : ι → ℝ := (hH_pos.isHermitian.eigenvectorBasis i).ofLp
    have hv : v ⬝ᵥ v = 1 := by
      have h1 : ‖hH_pos.isHermitian.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hH_pos.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
      rwa [norm_toLp_sq_eq_dot] at h1
    have hquad : v ⬝ᵥ (H *ᵥ v) = hH_pos.isHermitian.eigenvalues i := by
      rw [hH_pos.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv, mul_one]
    have hlo_v : c / M ≤ hH_pos.isHermitian.eigenvalues i := by
      have hsub : 0 ≤ v ⬝ᵥ ((H - (c / M) • 1) *ᵥ v) := by
        simpa only [star_trivial] using (Matrix.le_iff.mp hH_lo).dotProduct_mulVec_nonneg v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hv,
        mul_one, hquad, sub_nonneg] at hsub
      exact hsub
    have hhi_v : hH_pos.isHermitian.eigenvalues i ≤ M / c := by
      have hsub : 0 ≤ v ⬝ᵥ (((M / c) • 1 - H) *ᵥ v) := by
        simpa only [star_trivial] using (Matrix.le_iff.mp hH_hi).dotProduct_mulVec_nonneg v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hv,
        mul_one, hquad, sub_nonneg] at hsub
      exact hsub
    have hlog_lo : -Real.log (M / c) ≤ Real.log (hH_pos.isHermitian.eigenvalues i) := by
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (div_pos hc hM) hlo_v
    have hlog_hi : Real.log (hH_pos.isHermitian.eigenvalues i) ≤ Real.log (M / c) :=
      Real.log_le_log (hH_pos.eigenvalues_pos i) hhi_v
    exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  have hlog_nn : 0 ≤ Real.log (M / c) := Real.log_nonneg ((one_le_div hc).mpr hcM)
  rw [forstnerDist_eq_sqrt_sum_sq_log_eigenvalues hA hB]
  have hsum : (∑ i : ι, (Real.log (hH_pos.isHermitian.eigenvalues i)) ^ 2) ≤
      (Fintype.card ι : ℝ) * (Real.log (M / c)) ^ 2 := by
    calc ∑ i : ι, (Real.log (hH_pos.isHermitian.eigenvalues i)) ^ 2
        ≤ ∑ _i : ι, (Real.log (M / c)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (Real.log _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
      _ = (Fintype.card ι : ℝ) * (Real.log (M / c)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc Real.sqrt (∑ i : ι, (Real.log (hH_pos.isHermitian.eigenvalues i)) ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * (Real.log (M / c)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι) * Real.log (M / c) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hlog_nn]

/-- Uniqueness of the infinite-horizon solution $(P_t)_{t \in \mathbb{N}_0}$ (`root.tex:444-460`):
any positive semidefinite sequence $(P'_t)_{t \in \mathbb{N}_0}$ solving $P'_t =
\mathcal{R}_t(P'_{t+1})$ for all $t$ equals `liftedInfRiccati sys d`. -/
theorem liftedInfRiccati_unique [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (P' : ℕ → Matrix n n ℝ) (hP'_psd : ∀ t, (P' t).PosSemidef)
    (hP'_rec : ∀ t, P' t = liftedRiccati sys d t (P' (t + 1))) (t : ℕ) :
    P' t = liftedInfRiccati sys d t := by
  obtain ⟨qMin, hqMin, hQ_lb⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  obtain ⟨M, hM_pos, hM_ub⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  obtain ⟨ζBar, εMin, hζBar, hεMin, _, _, hcontr⟩ := exists_uniform_riccati_contraction sys d hb hu
  let C := max qMin M
  have hqC : qMin ≤ C := le_max_left _ _
  have hP'_pos : ∀ k, (P' k).PosDef := fun k ↦ by
    rw [hP'_rec k]
    exact posDef_liftedRiccati_of_posSemidef sys d hu k (hP'_psd (k + 1))
  have hP_pos : ∀ k, (liftedInfRiccati sys d k).PosDef :=
    fun k ↦ posDef_liftedInfRiccati sys d hb hu k
  have hP'_lo : ∀ k, qMin • (1 : Matrix n n ℝ) ≤ P' k := fun k ↦ by
    have h1 := smul_one_le_of_minEigenvalue_ge _ (hQ_lb k).2.1
    rw [hP'_rec k]
    exact h1.trans (liftedQ_le_liftedRiccati sys d k (hP'_psd (k + 1)))
  have hP_lo : ∀ k, qMin • (1 : Matrix n n ℝ) ≤ liftedInfRiccati sys d k := fun k ↦ by
    have h1 := smul_one_le_of_minEigenvalue_ge _ (hQ_lb k).2.1
    exact h1.trans (liftedQ_le_liftedInfRiccati sys d hb hu k)
  have hP'_hi : ∀ k, P' k ≤ C • (1 : Matrix n n ℝ) := fun k ↦ by
    rw [hP'_rec k]
    exact (hM_ub k _ (hP'_psd (k + 1))).2.trans
      (smul_le_smul_of_nonneg_right (le_max_right _ _) Matrix.PosSemidef.one.nonneg)
  have hP_hi : ∀ k, liftedInfRiccati sys d k ≤ C • (1 : Matrix n n ℝ) := fun k ↦ by
    rw [liftedInfRiccati_eq_riccati sys d hb hu k]
    exact (hM_ub k _ (posSemidef_liftedInfRiccati sys d hb hu (k + 1))).2.trans
      (smul_le_smul_of_nonneg_right (le_max_right _ _) Matrix.PosSemidef.one.nonneg)
  let B := Real.sqrt (Fintype.card n) * Real.log (C / qMin)
  have hdist_ub : ∀ k, forstnerDist (P' k) (liftedInfRiccati sys d k) ≤ B := fun k ↦
    forstnerDist_le_of_smul_one_sandwich hqMin hqC (hP'_lo k) (hP'_hi k) (hP_lo k) (hP_hi k)
  let ρ := ζBar / (ζBar + εMin)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hP'_iter : ∀ k s, P' s = liftedRiccatiIter sys d s k (P' (s + k)) := fun k ↦ by
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [liftedRiccatiIter_succ, show s + (k + 1) = (s + 1) + k by omega, ← ih (s + 1)]
      exact hP'_rec s
  have hstep_iter : ∀ k s,
      forstnerDist (liftedRiccatiIter sys d s k (P' (s + k)))
        (liftedRiccatiIter sys d s k (liftedInfRiccati sys d (s + k))) ≤
        ρ ^ k * forstnerDist (P' (s + k)) (liftedInfRiccati sys d (s + k)) := fun k ↦ by
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [liftedRiccatiIter_succ, liftedRiccatiIter_succ, pow_succ', mul_assoc]
      have hpos1 : (liftedRiccatiIter sys d (s + 1) k (P' (s + (k + 1)))).PosDef := by
        rw [show s + (k + 1) = (s + 1) + k by omega, ← hP'_iter k (s + 1)]
        exact hP'_pos (s + 1)
      have hpos2 :
          (liftedRiccatiIter sys d (s + 1) k (liftedInfRiccati sys d (s + (k + 1)))).PosDef := by
        rw [show s + (k + 1) = (s + 1) + k by omega,
          ← liftedInfRiccati_eq_riccatiIter sys d hb hu (s + 1) k]
        exact hP_pos (s + 1)
      refine (hcontr s hpos1 hpos2).trans (mul_le_mul_of_nonneg_left ?_ hρ_nn)
      simpa only [show s + 1 + k = s + (k + 1) by omega] using ih (s + 1)
  have hdist_pow : ∀ k : ℕ, forstnerDist (P' t) (liftedInfRiccati sys d t) ≤ ρ ^ k * B := fun k ↦ by
    calc forstnerDist (P' t) (liftedInfRiccati sys d t)
        = forstnerDist (liftedRiccatiIter sys d t k (P' (t + k)))
            (liftedRiccatiIter sys d t k (liftedInfRiccati sys d (t + k))) := by
          rw [← hP'_iter k t, ← liftedInfRiccati_eq_riccatiIter sys d hb hu t k]
      _ ≤ ρ ^ k * forstnerDist (P' (t + k)) (liftedInfRiccati sys d (t + k)) := hstep_iter k t
      _ ≤ ρ ^ k * B := mul_le_mul_of_nonneg_left (hdist_ub (t + k)) (pow_nonneg hρ_nn k)
  have htend : Tendsto (fun k : ℕ ↦ ρ ^ k * B) atTop (𝓝 (0 * B)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const B
  rw [zero_mul] at htend
  have hle0 : forstnerDist (P' t) (liftedInfRiccati sys d t) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdist_pow
  have h0 : forstnerDist (P' t) (liftedInfRiccati sys d t) = 0 :=
    le_antisymm hle0 (forstnerDist_nonneg _ _)
  exact (forstnerDist_eq_zero_iff (hP'_pos t) (hP_pos t)).mp h0

end InfiniteHorizonRiccatiSolution

end

end Papers.arxiv_2305_06010

end
