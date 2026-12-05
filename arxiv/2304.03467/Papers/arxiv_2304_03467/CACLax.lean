module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v1), https://arxiv.org/abs/2304.03467v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2304_03467.CACSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lax Representation and Extended Affine Weyl Symmetry of the CAC System

Formalizes Section 2.2 (`main.tex:943-1012`) of Nakazono (`arXiv:2304.03467v1`):
- the Lax matrices `\eqref{eqns:Weyl_phi}` (`absLaxMatSpatial`, `absLaxMatZero`), their
  determinants, and exact compatibility equivalence with `\eqref{eqns:ABS_U}`;
- existence of the multiplicative factor $A_i(l)$ (`IsLaxFactorA`, `canonicalLaxFactorA`), the
  exact contravariant action `laxExtHom`/`laxAct` of $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$
  on `ABSLaxBundle K n`, and invariance of `\eqref{eqns:Weyl_phi}`;
- shift operators `laxShiftT` and simultaneous realization of $T_1, \dots, T_n$ on $(S, \phi, \mu)$
  (Remark `\label{remark:Ti_phi}`).
-/

public section

namespace Papers.arxiv_2304_03467

open Matrix

private lemma perm_apply_inv' {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x
private lemma perm_inv_apply' {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x
private lemma mat2_ext {K : Type*} {M N : Matrix (Fin 2) (Fin 2) K}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext r s; fin_cases r <;> fin_cases s
  · exact h00
  · exact h01
  · exact h10
  · exact h11
private lemma forall_prod_equiv {α β : Type*} (e : Equiv.Perm (α × β)) {P Q : α → β → Prop}
    (h : ∀ p : α × β, P p.1 p.2 ↔ Q (e p).1 (e p).2) :
    (∀ a b, P a b) ↔ (∀ a b, Q a b) :=
  ⟨fun hp a b ↦ by simpa using (h (e.symm (a, b))).mp (hp _ _),
   fun hq a b ↦ (h (a, b)).mpr (hq _ _)⟩

section LaxMatricesAndCompatibility
variable {K : Type*} [Field K] {n : ℕ}

/-- The $2 \times 2$ anti-diagonal swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def swapMat2 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r s ↦ if r = s then 0 else 1
@[simp] theorem swapMat2_00 : (swapMat2 : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := by rfl
@[simp] theorem swapMat2_01 : (swapMat2 : Matrix (Fin 2) (Fin 2) K) 0 1 = 1 := by rfl
@[simp] theorem swapMat2_10 : (swapMat2 : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by rfl
@[simp] theorem swapMat2_11 : (swapMat2 : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 := by rfl
@[simp] theorem swapMat2_mul_self : (swapMat2 : Matrix (Fin 2) (Fin 2) K) * swapMat2 = 1 := by
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem swapMat2_mulVec_0 (v : Fin 2 → K) : (swapMat2 *ᵥ v) 0 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem swapMat2_mulVec_1 (v : Fin 2 → K) : (swapMat2 *ᵥ v) 1 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp] theorem det_swapMat2 : (swapMat2 : Matrix (Fin 2) (Fin 2) K).det = -1 := by
  rw [Matrix.det_fin_two]; simp

/-- Spatial Lax matrix $L_i(x)$ of `\eqref{eqns:Weyl_phi}` (`main.tex:947-952`). -/
def absLaxMatSpatial (S : ABSState K n) (μ : K) (i : Fin n) (x : LatticeCoord n) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => μ * S.U (shiftSpatial i x) / (S.alpha i (x.1 i) * S.U x)
    | 0, 1 => -(S.U (shiftSpatial i x) ^ 2 / S.lam (coordSum x))
    | 1, 0 => S.lam (coordSum x) / S.U x ^ 2
    | 1, 1 => -(μ * S.U (shiftSpatial i x) / (S.alpha i (x.1 i) * S.U x))
@[simp] theorem absLaxMatSpatial_00 (S : ABSState K n) (μ : K) (i : Fin n) (x : LatticeCoord n) :
    absLaxMatSpatial S μ i x 0 0 = μ * S.U (shiftSpatial i x) / (S.alpha i (x.1 i) * S.U x) := by
  rfl
@[simp] theorem absLaxMatSpatial_01 (S : ABSState K n) (μ : K) (i : Fin n) (x : LatticeCoord n) :
    absLaxMatSpatial S μ i x 0 1 = -(S.U (shiftSpatial i x) ^ 2 / S.lam (coordSum x)) := by rfl
@[simp] theorem absLaxMatSpatial_10 (S : ABSState K n) (μ : K) (i : Fin n) (x : LatticeCoord n) :
    absLaxMatSpatial S μ i x 1 0 = S.lam (coordSum x) / S.U x ^ 2 := by rfl
@[simp] theorem absLaxMatSpatial_11 (S : ABSState K n) (μ : K) (i : Fin n) (x : LatticeCoord n) :
    absLaxMatSpatial S μ i x 1 1 = -(μ * S.U (shiftSpatial i x) / (S.alpha i (x.1 i) * S.U x)) := by
  rfl

/-- Determinant of the spatial Lax matrix `absLaxMatSpatial S μ i x`. -/
theorem det_absLaxMatSpatial (S : ABSState K n) (μ : K) (i : Fin n) (x : LatticeCoord n)
    (hlam : S.lam0 ≠ 0) (hα : S.alpha i (x.1 i) ≠ 0) (hu : S.U x ≠ 0) :
    (absLaxMatSpatial S μ i x).det =
      (S.U (shiftSpatial i x) / S.U x) ^ 2 *
        ((S.alpha i (x.1 i) ^ 2 - μ ^ 2) / S.alpha i (x.1 i) ^ 2) := by
  have hl := S.lam_ne_zero hlam (coordSum x)
  rw [Matrix.det_fin_two]; simp only [absLaxMatSpatial_00, absLaxMatSpatial_01, absLaxMatSpatial_10,
    absLaxMatSpatial_11]; field_simp; ring

/-- Zeroth-direction Lax matrix $L_0(x)$ of `\eqref{eqns:Weyl_phi}` (`main.tex:953-957`). -/
def absLaxMatZero (S : ABSState K n) (μ : K) (x : LatticeCoord n) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => -(μ * S.kappa x.2 * S.U (shiftZero x) / S.U x)
    | 0, 1 => -(S.lam (coordSum x) ^ 2 * S.U (shiftZero x) ^ 2)
    | 1, 0 => 1 / (S.lam (coordSum x) ^ 2 * S.U x ^ 2)
    | 1, 1 => 0
@[simp] theorem absLaxMatZero_00 (S : ABSState K n) (μ : K) (x : LatticeCoord n) :
    absLaxMatZero S μ x 0 0 = -(μ * S.kappa x.2 * S.U (shiftZero x) / S.U x) := by rfl
@[simp] theorem absLaxMatZero_01 (S : ABSState K n) (μ : K) (x : LatticeCoord n) :
    absLaxMatZero S μ x 0 1 = -(S.lam (coordSum x) ^ 2 * S.U (shiftZero x) ^ 2) := by rfl
@[simp] theorem absLaxMatZero_10 (S : ABSState K n) (μ : K) (x : LatticeCoord n) :
    absLaxMatZero S μ x 1 0 = 1 / (S.lam (coordSum x) ^ 2 * S.U x ^ 2) := by rfl
@[simp] theorem absLaxMatZero_11 (S : ABSState K n) (μ : K) (x : LatticeCoord n) :
    absLaxMatZero S μ x 1 1 = 0 := by rfl

/-- Determinant of the zeroth-direction Lax matrix `absLaxMatZero S μ x`. -/
theorem det_absLaxMatZero (S : ABSState K n) (μ : K) (x : LatticeCoord n)
    (hlam : S.lam0 ≠ 0) (hu : S.U x ≠ 0) :
    (absLaxMatZero S μ x).det = S.U (shiftZero x) ^ 2 / S.U x ^ 2 := by
  have hl := S.lam_ne_zero hlam (coordSum x)
  rw [Matrix.det_fin_two]; simp only [absLaxMatZero_00, absLaxMatZero_01, absLaxMatZero_10,
    absLaxMatZero_11]; field_simp; ring

/-- Spatial Lax compatibility $L_j(x_{\bar i}) L_i(x) = L_i(x_{\bar j}) L_j(x)$ is equivalent to
the $(i, j)$ spatial equation of `\eqref{eqns:ABS_U}` (`main.tex:964-969`). -/
theorem absLaxMat_spatial_comm_iff (S : ABSState K n) (μ : K) {i j : Fin n} (hij : i ≠ j)
    (x : LatticeCoord n) (hμ : μ ≠ 0) (hlam : S.lam0 ≠ 0)
    (hαi : S.alpha i (x.1 i) ≠ 0) (hαj : S.alpha j (x.1 j) ≠ 0)
    (hu : S.U x ≠ 0) (hui : S.U (shiftSpatial i x) ≠ 0) (huj : S.U (shiftSpatial j x) ≠ 0)
    (hden : S.alpha j (x.1 j) * S.U (shiftSpatial i x) -
      S.alpha i (x.1 i) * S.U (shiftSpatial j x) ≠ 0) :
    absLaxMatSpatial S μ j (shiftSpatial i x) * absLaxMatSpatial S μ i x =
      absLaxMatSpatial S μ i (shiftSpatial j x) * absLaxMatSpatial S μ j x ↔
    absSpatialEq S i j x := by
  have hl := S.lam_ne_zero hlam (coordSum x)
  have hxi : (shiftSpatial i x).1 j = x.1 j := by simp [shiftSpatial_fst, hij.symm]
  have hxj : (shiftSpatial j x).1 i = x.1 i := by simp [shiftSpatial_fst, hij]
  have hcomm : shiftSpatial j (shiftSpatial i x) = shiftSpatial i (shiftSpatial j x) :=
    shiftSpatial_comm j i x
  let E := S.lam (coordSum x) ^ 2 * S.U (shiftSpatial i (shiftSpatial j x)) *
      (S.alpha j (x.1 j) * S.U (shiftSpatial i x) - S.alpha i (x.1 i) * S.U (shiftSpatial j x)) -
    S.U x * (S.alpha i (x.1 i) * S.U (shiftSpatial i x) -
      S.alpha j (x.1 j) * S.U (shiftSpatial j x))
  rw [absSpatialEq_iff, mul_div_assoc', div_eq_div_iff hu hden, mul_comm _ (S.U x)]
  conv_rhs => rw [← sub_eq_zero]
  change _ ↔ E = 0
  have h10 : ((absLaxMatSpatial S μ j (shiftSpatial i x) * absLaxMatSpatial S μ i x) 1 0) -
      ((absLaxMatSpatial S μ i (shiftSpatial j x) * absLaxMatSpatial S μ j x) 1 0) =
      μ * E / (S.alpha i (x.1 i) * S.alpha j (x.1 j) * S.lam (coordSum x) *
        S.U (shiftSpatial i x) * S.U (shiftSpatial j x) * S.U x ^ 2) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatSpatial, Matrix.of_apply, hxi, hxj,
      hcomm, coordSum_shiftSpatial, ABSState.lam_add_one, E]
    field_simp [hl, hαi, hαj, hu, hui, huj]; ring
  constructor
  · intro hM
    have h0 : μ * E / (S.alpha i (x.1 i) * S.alpha j (x.1 j) * S.lam (coordSum x) *
        S.U (shiftSpatial i x) * S.U (shiftSpatial j x) * S.U x ^ 2) = 0 := by
      rw [← h10, hM, sub_self]
    have hden' : S.alpha i (x.1 i) * S.alpha j (x.1 j) * S.lam (coordSum x) *
        S.U (shiftSpatial i x) * S.U (shiftSpatial j x) * S.U x ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαi hαj) hl) hui) huj)
        (pow_ne_zero 2 hu)
    rcases div_eq_zero_iff.mp h0 with hnum | hbot
    · exact (mul_eq_zero.mp hnum).resolve_left hμ
    · exact absurd hbot hden'
  · intro hE
    apply mat2_ext
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatSpatial, Matrix.of_apply, hxi, hxj,
        hcomm, coordSum_shiftSpatial, ABSState.lam_add_one]; field_simp [hl, hαi, hαj, hu, hui, huj]
    · apply sub_eq_zero.mp
      have h01 : ((absLaxMatSpatial S μ j (shiftSpatial i x) * absLaxMatSpatial S μ i x) 0 1) -
          ((absLaxMatSpatial S μ i (shiftSpatial j x) * absLaxMatSpatial S μ j x) 0 1) =
          μ * S.U (shiftSpatial i (shiftSpatial j x)) * E /
            (S.alpha i (x.1 i) * S.alpha j (x.1 j) * S.lam (coordSum x) * S.U x) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatSpatial, Matrix.of_apply, hxi, hxj,
          hcomm, coordSum_shiftSpatial, ABSState.lam_add_one, E]
        field_simp [hl, hαi, hαj, hu, hui, huj]; ring
      rw [h01, hE]; simp
    · apply sub_eq_zero.mp; rw [h10, hE]; simp
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatSpatial, Matrix.of_apply, hxi, hxj,
        hcomm, coordSum_shiftSpatial, ABSState.lam_add_one]; field_simp [hl, hαi, hαj, hu, hui, huj]

/-- Zeroth-direction Lax compatibility $L_0(x_{\bar k}) L_k(x) = L_k(x_{\bar 0}) L_0(x)$ is
equivalent to the $0k$ equation of `\eqref{eqns:ABS_U}` (`main.tex:964-969`). -/
theorem absLaxMat_zero_comm_iff (S : ABSState K n) (μ : K) (k : Fin n) (x : LatticeCoord n)
    (hμ : μ ≠ 0) (hlam : S.lam0 ≠ 0) (hα : S.alpha k (x.1 k) ≠ 0)
    (hu : S.U x ≠ 0) (huk : S.U (shiftSpatial k x) ≠ 0) (hu0 : S.U (shiftZero x) ≠ 0) :
    absLaxMatZero S μ (shiftSpatial k x) * absLaxMatSpatial S μ k x =
      absLaxMatSpatial S μ k (shiftZero x) * absLaxMatZero S μ x ↔
    absZeroEq S k x := by
  have hl := S.lam_ne_zero hlam (coordSum x)
  have hcomm : shiftSpatial k (shiftZero x) = shiftZero (shiftSpatial k x) :=
    (shiftSpatial_shiftZero k x).symm
  let E := S.U (shiftZero (shiftSpatial k x)) * S.U (shiftSpatial k x) +
    S.lam (coordSum x) ^ 4 * S.U (shiftZero x) * S.U x +
    S.alpha k (x.1 k) * S.kappa x.2 * S.lam (coordSum x) * S.U x * S.U (shiftSpatial k x)
  rw [absZeroEq_iff, show S.U (shiftZero (shiftSpatial k x)) / S.U x +
      S.lam (coordSum x) ^ 4 * (S.U (shiftZero x) / S.U (shiftSpatial k x)) +
      S.alpha k (x.1 k) * S.kappa x.2 * S.lam (coordSum x) =
    E / (S.U x * S.U (shiftSpatial k x)) by dsimp only [E]; field_simp [hu, huk],
    div_eq_zero_iff, or_iff_left (mul_ne_zero hu huk)]
  have h10 : ((absLaxMatZero S μ (shiftSpatial k x) * absLaxMatSpatial S μ k x) 1 0) -
      ((absLaxMatSpatial S μ k (shiftZero x) * absLaxMatZero S μ x) 1 0) =
      μ * E / (S.alpha k (x.1 k) * S.lam (coordSum x) ^ 2 *
        S.U (shiftZero x) * S.U (shiftSpatial k x) * S.U x ^ 2) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatZero, absLaxMatSpatial, Matrix.of_apply,
      shiftSpatial_snd, shiftZero_fst, hcomm, coordSum_shiftSpatial, coordSum_shiftZero,
      ABSState.lam_add_one, E]
    field_simp [hl, hα, hu, huk, hu0]; ring
  constructor
  · intro hM
    have h0 : μ * E / (S.alpha k (x.1 k) * S.lam (coordSum x) ^ 2 *
        S.U (shiftZero x) * S.U (shiftSpatial k x) * S.U x ^ 2) = 0 := by
      rw [← h10, hM, sub_self]
    have hden' : S.alpha k (x.1 k) * S.lam (coordSum x) ^ 2 *
        S.U (shiftZero x) * S.U (shiftSpatial k x) * S.U x ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hl)) hu0) huk)
        (pow_ne_zero 2 hu)
    rcases div_eq_zero_iff.mp h0 with hnum | hbot
    · exact (mul_eq_zero.mp hnum).resolve_left hμ
    · exact absurd hbot hden'
  · intro hE
    apply mat2_ext
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatZero, absLaxMatSpatial,
        Matrix.of_apply, shiftSpatial_snd, shiftZero_fst, hcomm, coordSum_shiftSpatial,
        coordSum_shiftZero, ABSState.lam_add_one]; field_simp [hl, hα, hu, huk, hu0]
    · apply sub_eq_zero.mp
      have h01 : ((absLaxMatZero S μ (shiftSpatial k x) * absLaxMatSpatial S μ k x) 0 1) -
          ((absLaxMatSpatial S μ k (shiftZero x) * absLaxMatZero S μ x) 0 1) =
          μ * S.U (shiftZero (shiftSpatial k x)) * E /
            (S.alpha k (x.1 k) * S.lam (coordSum x) ^ 2 * S.U x) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatZero, absLaxMatSpatial,
          Matrix.of_apply, shiftSpatial_snd, shiftZero_fst, hcomm, coordSum_shiftSpatial,
          coordSum_shiftZero, ABSState.lam_add_one, E]
        field_simp [hl, hα, hu, huk, hu0]; ring
      rw [h01, hE]; simp
    · apply sub_eq_zero.mp; rw [h10, hE]; simp
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, absLaxMatZero, absLaxMatSpatial,
        Matrix.of_apply, shiftSpatial_snd, shiftZero_fst, hcomm, coordSum_shiftSpatial,
        coordSum_shiftZero, ABSState.lam_add_one]; field_simp [hl, hα, hu, huk, hu0]; ring

/-- Combined compatibility equivalence: for non-degenerate `S` and `μ ≠ 0`, `\eqref{eqns:ABS_U}`
holds iff all spatial and zeroth-direction Lax matrices commute (`main.tex:964-969`). -/
theorem isABSSolution_iff_absLaxMat_comm {S : ABSState K n} (hND : S.IsNonDegenerate)
    {μ : K} (hμ : μ ≠ 0) :
    IsABSSolution S ↔
      (∀ (i j : Fin n), i < j → ∀ x : LatticeCoord n,
        absLaxMatSpatial S μ j (shiftSpatial i x) * absLaxMatSpatial S μ i x =
          absLaxMatSpatial S μ i (shiftSpatial j x) * absLaxMatSpatial S μ j x) ∧
      (∀ (k : Fin n) (x : LatticeCoord n),
        absLaxMatZero S μ (shiftSpatial k x) * absLaxMatSpatial S μ k x =
          absLaxMatSpatial S μ k (shiftZero x) * absLaxMatZero S μ x) := by
  rw [isABSSolution_iff]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun hij ↦
      forall_congr' fun x ↦ (absLaxMat_spatial_comm_iff S μ (ne_of_lt hij) x hμ
        hND.lam0_ne_zero (hND.alpha_ne_zero i _) (hND.alpha_ne_zero j _) (hND.U_ne_zero _)
        (hND.U_ne_zero _) (hND.U_ne_zero _) (hND.denom_ne_zero x (ne_of_lt hij))).symm)
    (forall_congr' fun k ↦ forall_congr' fun x ↦ (absLaxMat_zero_comm_iff S μ k x hμ
      hND.lam0_ne_zero (hND.alpha_ne_zero k _) (hND.U_ne_zero _) (hND.U_ne_zero _)
      (hND.U_ne_zero _)).symm)

end LaxMatricesAndCompatibility

section LaxWeylInvariance
variable {K : Type*} [Field K] {n : ℕ}

/-- Linear Lax system `\eqref{eqns:Weyl_phi}` for a column vector $\phi : \mathbb{Z}^{n+1} \to K^2$.
-/
def IsABSLaxSolution (S : ABSState K n) (μ : K) (φ : LatticeCoord n → Fin 2 → K) : Prop :=
  (∀ (i : Fin n) (x : LatticeCoord n), φ (shiftSpatial i x) = absLaxMatSpatial S μ i x *ᵥ φ x) ∧
  (∀ x : LatticeCoord n, φ (shiftZero x) = absLaxMatZero S μ x *ᵥ φ x)
theorem isABSLaxSolution_iff (S : ABSState K n) (μ : K) (φ : LatticeCoord n → Fin 2 → K) :
    IsABSLaxSolution S μ φ ↔
      (∀ (i : Fin n) (x : LatticeCoord n), φ (shiftSpatial i x) = absLaxMatSpatial S μ i x *ᵥ φ x) ∧
      (∀ x : LatticeCoord n, φ (shiftZero x) = absLaxMatZero S μ x *ᵥ φ x) := by rfl

/-- Multiplicative factor condition $A_i(l + 1) / A_i(l) = \alpha^{(i)}(l)^2 /
(\alpha^{(i)}(l)^2 - \mu^2)$ (`main.tex:985-987`). -/
def IsLaxFactorA (S : ABSState K n) (μ : K) (A : Fin n → ℤ → K) : Prop :=
  (∀ i l, A i l ≠ 0) ∧
  (∀ i l, A i (l + 1) / A i l = S.alpha i l ^ 2 / (S.alpha i l ^ 2 - μ ^ 2))
theorem isLaxFactorA_iff (S : ABSState K n) (μ : K) (A : Fin n → ℤ → K) :
    IsLaxFactorA S μ A ↔ (∀ i l, A i l ≠ 0) ∧
      (∀ i l, A i (l + 1) / A i l = S.alpha i l ^ 2 / (S.alpha i l ^ 2 - μ ^ 2)) := by rfl

private def laxFactorPosRec (r : ℤ → K) : ℕ → K
  | 0 => 1
  | m + 1 => r m * laxFactorPosRec r m

private def laxFactorNegRec (r : ℤ → K) : ℕ → K
  | 0 => 1
  | m + 1 => (r (-(m + 1 : ℤ)))⁻¹ * laxFactorNegRec r m

/-- Constructive canonical solution of `IsLaxFactorA S μ A` normalized by $A_i(0) = 1$. -/
def canonicalLaxFactorA (S : ABSState K n) (μ : K) (i : Fin n) (l : ℤ) : K :=
  let r : ℤ → K := fun m ↦ S.alpha i m ^ 2 / (S.alpha i m ^ 2 - μ ^ 2)
  match l with
  | Int.ofNat m => laxFactorPosRec r m
  | Int.negSucc m => laxFactorNegRec r (m + 1)

theorem isLaxFactorA_canonicalLaxFactorA (S : ABSState K n) (μ : K)
    (hα : ∀ i l, S.alpha i l ≠ 0) (hμ : ∀ i l, S.alpha i l ^ 2 - μ ^ 2 ≠ 0) :
    IsLaxFactorA S μ (canonicalLaxFactorA S μ) := by
  let r (i : Fin n) (l : ℤ) : K := S.alpha i l ^ 2 / (S.alpha i l ^ 2 - μ ^ 2)
  have hr (i : Fin n) (m : ℤ) : r i m ≠ 0 := div_ne_zero (pow_ne_zero 2 (hα i m)) (hμ i m)
  have hpos (i : Fin n) (m : ℕ) : laxFactorPosRec (r i) m ≠ 0 := by
    induction m with
    | zero => exact one_ne_zero
    | succ m ih => exact mul_ne_zero (hr i m) ih
  have hneg (i : Fin n) (m : ℕ) : laxFactorNegRec (r i) m ≠ 0 := by
    induction m with
    | zero => exact one_ne_zero
    | succ m ih => exact mul_ne_zero (inv_ne_zero (hr i _)) ih
  refine ⟨fun i l ↦ ?_, fun i l ↦ ?_⟩
  · cases l with
    | ofNat m => exact hpos i m
    | negSucc m => exact hneg i (m + 1)
  · cases l with
    | ofNat m =>
      change laxFactorPosRec (r i) (m + 1) / laxFactorPosRec (r i) m = r i m
      exact mul_div_cancel_right₀ _ (hpos i m)
    | negSucc m =>
      cases m with
      | zero =>
        change (1 : K) / ((r i (-1))⁻¹ * 1) = r i (-1); rw [mul_one, one_div, inv_inv]
      | succ m =>
        have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
        rw [hstep]
        change laxFactorNegRec (r i) (m + 1) /
          ((r i (Int.negSucc (m + 1)))⁻¹ * laxFactorNegRec (r i) (m + 1)) =
          r i (Int.negSucc (m + 1))
        rw [div_mul_eq_div_div, div_right_comm, div_self (hneg i (m + 1)), one_div, inv_inv]

theorem exists_isLaxFactorA (S : ABSState K n) (μ : K)
    (hα : ∀ i l, S.alpha i l ≠ 0) (hμ : ∀ i l, S.alpha i l ^ 2 - μ ^ 2 ≠ 0) :
    ∃ A : Fin n → ℤ → K, IsLaxFactorA S μ A :=
  ⟨canonicalLaxFactorA S μ, isLaxFactorA_canonicalLaxFactorA S μ hα hμ⟩

/-- Action of $s_{k+1}$ on the Lax vector $\phi$ (`main.tex:978`). -/
def laxActS (hn : 2 ≤ n) (k : Fin (n - 1)) (φ : LatticeCoord n → Fin 2 → K)
    (x : LatticeCoord n) : Fin 2 → K := φ (latticeS hn k x)
/-- Action of $\pi$ on the Lax vector $\phi$ (`main.tex:980`). -/
def laxActPi (hn : 2 ≤ n) (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) : Fin 2 → K :=
  φ (latticePi hn x)
/-- Scalar prefactor $\frac{\prod_{k=1}^n A_k(-l_{n+1-k})}{U(w_1(x))^2}$ of $w_1(\phi)$
(`main.tex:981`). -/
def laxW1Scalar (hn : 2 ≤ n) (S : ABSState K n) (A : Fin n → ℤ → K) (x : LatticeCoord n) : K :=
  (∏ k : Fin n, A k (-x.1 (Fin.rev k))) / S.U (latticeW1 hn x) ^ 2
/-- Action of $w_1$ on the Lax vector $\phi$ (`main.tex:981`). -/
def laxActW1 (hn : 2 ≤ n) (S : ABSState K n) (A : Fin n → ℤ → K)
    (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) : Fin 2 → K :=
  laxW1Scalar hn S A x • (swapMat2 *ᵥ φ (latticeW1 hn x))
/-- Action of $s_{k+1}$ on the Lax factor $A_i(l)$. -/
def laxFactorActS (hn : 2 ≤ n) (k : Fin (n - 1)) (A : Fin n → ℤ → K) (j : Fin n) (l : ℤ) : K :=
  A (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j) l
/-- Action of $\pi$ on the Lax factor $A_i(l)$. -/
def laxFactorActPi (hn : 2 ≤ n) (A : Fin n → ℤ → K) (j : Fin n) (l : ℤ) : K :=
  if hj : j.1 + 1 < n then A ⟨j.1 + 1, hj⟩ l else A ⟨0, by omega⟩ (l + 1)
/-- Action of $w_1$ on the Lax factor $A_i(l)$: $(w_1 A)_j(l) = A_{n+1-j}(-l)^{-1}$. -/
def laxFactorActW1 (A : Fin n → ℤ → K) (j : Fin n) (l : ℤ) : K := (A (Fin.rev j) (-l))⁻¹

omit [Field K] in
@[simp] theorem laxActS_apply (hn : 2 ≤ n) (k : Fin (n - 1)) (φ : LatticeCoord n → Fin 2 → K)
    (x : LatticeCoord n) : laxActS hn k φ x = φ (latticeS hn k x) := by rfl
omit [Field K] in
@[simp] theorem laxActPi_apply (hn : 2 ≤ n) (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) :
    laxActPi hn φ x = φ (latticePi hn x) := by rfl
theorem laxW1Scalar_def (hn : 2 ≤ n) (S : ABSState K n) (A : Fin n → ℤ → K) (x : LatticeCoord n) :
    laxW1Scalar hn S A x = (∏ k : Fin n, A k (-x.1 (Fin.rev k))) / S.U (latticeW1 hn x) ^ 2 := by
  rfl
@[simp] theorem laxActW1_apply (hn : 2 ≤ n) (S : ABSState K n) (A : Fin n → ℤ → K)
    (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) :
    laxActW1 hn S A φ x = laxW1Scalar hn S A x • (swapMat2 *ᵥ φ (latticeW1 hn x)) := by rfl
omit [Field K] in
@[simp] theorem laxFactorActS_apply (hn : 2 ≤ n) (k : Fin (n - 1)) (A : Fin n → ℤ → K)
    (j : Fin n) (l : ℤ) :
    laxFactorActS hn k A j l = A (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ j) l := by rfl
omit [Field K] in
@[simp] theorem laxFactorActPi_apply (hn : 2 ≤ n) (A : Fin n → ℤ → K) (j : Fin n) (l : ℤ) :
    laxFactorActPi hn A j l =
      if hj : j.1 + 1 < n then A ⟨j.1 + 1, hj⟩ l else A ⟨0, by omega⟩ (l + 1) := by rfl
@[simp] theorem laxFactorActW1_apply (A : Fin n → ℤ → K) (j : Fin n) (l : ℤ) :
    laxFactorActW1 A j l = (A (Fin.rev j) (-l))⁻¹ := by rfl

theorem isLaxFactorA_laxFactorActS_iff (hn : 2 ≤ n) (k : Fin (n - 1)) (S : ABSState K n) (μ : K)
    (A : Fin n → ℤ → K) :
    IsLaxFactorA (stateActS hn k S) μ (laxFactorActS hn k A) ↔ IsLaxFactorA S μ A := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  rw [isLaxFactorA_iff, isLaxFactorA_iff]
  simp only [laxFactorActS_apply, stateActS_alpha]
  exact and_congr (Equiv.forall_congr σ fun _ ↦ Iff.rfl) (Equiv.forall_congr σ fun _ ↦ Iff.rfl)

theorem isLaxFactorA_laxFactorActPi_iff (hn : 2 ≤ n) (S : ABSState K n) (μ : K)
    (A : Fin n → ℤ → K) :
    IsLaxFactorA (stateActPi hn S) μ (laxFactorActPi hn A) ↔ IsLaxFactorA S μ A := by
  have hA (p : Fin n × ℤ) : laxFactorActPi hn A p.1 p.2 = A (piAlphaEquiv hn p).1
      (piAlphaEquiv hn p).2 := by
    simp only [laxFactorActPi_apply, piAlphaEquiv_apply]; split_ifs <;> rfl
  have hA1 (p : Fin n × ℤ) : laxFactorActPi hn A p.1 (p.2 + 1) = A (piAlphaEquiv hn p).1
      ((piAlphaEquiv hn p).2 + 1) := by
    simp only [laxFactorActPi_apply, piAlphaEquiv_apply]; split_ifs <;> rfl
  have hα (p : Fin n × ℤ) : (stateActPi hn S).alpha p.1 p.2 = S.alpha (piAlphaEquiv hn p).1
      (piAlphaEquiv hn p).2 := by
    simp only [stateActPi_alpha, piAlphaEquiv_apply]; split_ifs <;> rfl
  rw [isLaxFactorA_iff, isLaxFactorA_iff]
  exact and_congr (forall_prod_equiv (piAlphaEquiv hn) fun p ↦ by rw [hA])
    (forall_prod_equiv (piAlphaEquiv hn) fun p ↦ by rw [hA, hA1, hα])

theorem isLaxFactorA_laxFactorActW1_iff (hn : 2 ≤ n) (S : ABSState K n) (μ : K)
    (A : Fin n → ℤ → K) :
    IsLaxFactorA (stateActW1 hn S) μ (laxFactorActW1 A) ↔ IsLaxFactorA S μ A := by
  let e : Equiv.Perm (Fin n × ℤ) :=
    { toFun := fun p ↦ (Fin.rev p.1, -p.2 - 1), invFun := fun p ↦ (Fin.rev p.1, -p.2 - 1),
      left_inv := fun ⟨j, l⟩ ↦ Prod.ext (Fin.rev_rev j) (by ring),
      right_inv := fun ⟨j, l⟩ ↦ Prod.ext (Fin.rev_rev j) (by ring) }
  let e0 : Equiv.Perm (Fin n × ℤ) :=
    { toFun := fun p ↦ (Fin.rev p.1, -p.2), invFun := fun p ↦ (Fin.rev p.1, -p.2),
      left_inv := fun ⟨j, l⟩ ↦ Prod.ext (Fin.rev_rev j) (neg_neg l),
      right_inv := fun ⟨j, l⟩ ↦ Prod.ext (Fin.rev_rev j) (neg_neg l) }
  have he0 (p : Fin n × ℤ) : e0 p = (p.1.rev, -p.2) := by simp [e0]
  have he (p : Fin n × ℤ) : e p = (p.1.rev, -p.2 - 1) := by simp [e]
  rw [isLaxFactorA_iff, isLaxFactorA_iff]
  refine and_congr
    (forall_prod_equiv e0 fun p ↦ by simp only [laxFactorActW1_apply, he0, ne_eq, inv_eq_zero])
    (forall_prod_equiv e fun ⟨j, l⟩ ↦ ?_)
  simp only [laxFactorActW1_apply, stateActW1_alpha, inv_div_inv, he]
  rw [show -(l + 1) = -l - 1 by ring, sub_add_cancel]

/-- Spatial Lax matrix gauge identity under $w_1$:
$L'_i(x) \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} L_{n+1-i}(y) = \det(L_{n+1-i}(y))
\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ where $y = w_1(x_{\bar i})$. -/
theorem absLaxMatSpatial_stateActW1_mul_swapMat2_mul (hn : 2 ≤ n) (S : ABSState K n) (μ : K)
    (i : Fin n) (x : LatticeCoord n) (hlam : S.lam0 ≠ 0)
    (hα : S.alpha (Fin.rev i) (-x.1 i - 1) ≠ 0)
    (hu : S.U (latticeW1 hn (shiftSpatial i x)) ≠ 0) (hu1 : S.U (latticeW1 hn x) ≠ 0) :
    let y := latticeW1 hn (shiftSpatial i x)
    absLaxMatSpatial (stateActW1 hn S) μ i x * swapMat2 * absLaxMatSpatial S μ (Fin.rev i) y =
      (absLaxMatSpatial S μ (Fin.rev i) y).det • swapMat2 := by
  dsimp only
  have hyi : shiftSpatial (Fin.rev i) (latticeW1 hn (shiftSpatial i x)) = latticeW1 hn x :=
    latticeW1_shiftSpatial_rev hn i x
  have hyc : (latticeW1 hn (shiftSpatial i x)).1 (Fin.rev i) = -x.1 i - 1 := by
    have hi := i.2
    simp only [latticeW1_apply_fst, shiftSpatial_fst, Fin.ext_iff, Fin.val_rev]
    rw [ite_eq_left (by omega : n - 1 - (n - (i.1 + 1)) = i.1),
      show (⟨n - 1 - (n - (i.1 + 1)), by omega⟩ : Fin n) = i from Fin.ext (by dsimp only; omega)]
    ring
  have hlamy : S.lam (coordSum (latticeW1 hn (shiftSpatial i x))) = S.lam (coordSum x) := by
    simp only [coordSum_latticeW1, coordSum_shiftSpatial, ABSState.lam_def,
      show -(coordSum x + 1) - 1 = -coordSum x - 2 by ring, altLambda_sub_two, altLambda_neg]
  have hαy : S.alpha (Fin.rev i) ((latticeW1 hn (shiftSpatial i x)).1 (Fin.rev i)) ≠ 0 :=
    hyc.symm ▸ hα
  have hl := S.lam_ne_zero hlam (coordSum x)
  rw [det_absLaxMatSpatial S μ (Fin.rev i) (latticeW1 hn (shiftSpatial i x)) hlam hαy hu]
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, swapMat2_00,
      swapMat2_01, swapMat2_10, swapMat2_11, absLaxMatSpatial, Matrix.of_apply, stateActW1_U,
      stateActW1_alpha, stateActW1_lam, hyi, hyc, hlamy] <;> field_simp [hl, hα, hu, hu1] <;> ring

/-- Zeroth-direction Lax matrix gauge identity under $w_1$:
$L'_0(x) \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} L_0(y) = \det(L_0(y))
\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ where $y = w_1(x_{\bar 0})$. -/
theorem absLaxMatZero_stateActW1_mul_swapMat2_mul (hn : 2 ≤ n) (S : ABSState K n) (μ : K)
    (x : LatticeCoord n) (hlam : S.lam0 ≠ 0) (hu : S.U (latticeW1 hn (shiftZero x)) ≠ 0) :
    let y := latticeW1 hn (shiftZero x)
    absLaxMatZero (stateActW1 hn S) μ x * swapMat2 * absLaxMatZero S μ y =
      (absLaxMatZero S μ y).det • swapMat2 := by
  dsimp only
  have hy0 : shiftZero (latticeW1 hn (shiftZero x)) = latticeW1 hn x := latticeW1_shiftZero hn x
  have hy2 : (latticeW1 hn (shiftZero x)).2 = -x.2 - 2 := by
    simp only [latticeW1_apply_snd, shiftZero_snd]; ring
  have hlamy : S.lam (coordSum (latticeW1 hn (shiftZero x))) = S.lam (coordSum x) := by
    simp only [coordSum_latticeW1, coordSum_shiftZero, ABSState.lam_def,
      show -(coordSum x + 1) - 1 = -coordSum x - 2 by ring, altLambda_sub_two, altLambda_neg]
  have hl := S.lam_ne_zero hlam (coordSum x)
  rw [det_absLaxMatZero S μ (latticeW1 hn (shiftZero x)) hlam hu]
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, swapMat2_00,
      swapMat2_01, swapMat2_10, swapMat2_11, absLaxMatZero, Matrix.of_apply, stateActW1_U,
      stateActW1_kappa, stateActW1_lam, hy0, hy2, hlamy] <;> field_simp [hl, hu] <;> ring

/-- Scalar shift ratio of `laxW1Scalar` in a spatial direction equals `det (L_{rev i}(y))`. -/
theorem laxW1Scalar_shiftSpatial (hn : 2 ≤ n) {S : ABSState K n} {μ : K} {A : Fin n → ℤ → K}
    (hA : IsLaxFactorA S μ A) (hlam : S.lam0 ≠ 0) (i : Fin n) (x : LatticeCoord n)
    (hα : S.alpha (Fin.rev i) (-x.1 i - 1) ≠ 0)
    (hμ : S.alpha (Fin.rev i) (-x.1 i - 1) ^ 2 - μ ^ 2 ≠ 0)
    (hu : S.U (latticeW1 hn (shiftSpatial i x)) ≠ 0) (hu1 : S.U (latticeW1 hn x) ≠ 0) :
    laxW1Scalar hn S A (shiftSpatial i x) =
      (absLaxMatSpatial S μ (Fin.rev i) (latticeW1 hn (shiftSpatial i x))).det *
        laxW1Scalar hn S A x := by
  have hyi : shiftSpatial (Fin.rev i) (latticeW1 hn (shiftSpatial i x)) = latticeW1 hn x :=
    latticeW1_shiftSpatial_rev hn i x
  have hyc : (latticeW1 hn (shiftSpatial i x)).1 (Fin.rev i) = -x.1 i - 1 := by
    have hi := i.2
    simp only [latticeW1_apply_fst, shiftSpatial_fst, Fin.ext_iff, Fin.val_rev]
    rw [ite_eq_left (by omega : n - 1 - (n - (i.1 + 1)) = i.1),
      show (⟨n - 1 - (n - (i.1 + 1)), by omega⟩ : Fin n) = i from Fin.ext (by dsimp only; omega)]
    ring
  rw [det_absLaxMatSpatial S μ (Fin.rev i) (latticeW1 hn (shiftSpatial i x)) hlam (hyc.symm ▸ hα)
    hu, hyi, hyc, laxW1Scalar_def, laxW1Scalar_def]
  have hprod : (∏ k : Fin n, A k (-(shiftSpatial i x).1 (Fin.rev k))) =
      A (Fin.rev i) (-x.1 i - 1) *
        ∏ k ∈ Finset.univ.erase (Fin.rev i), A k (-x.1 (Fin.rev k)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.rev i)),
      shiftSpatial_fst, Fin.rev_rev, ite_eq_left rfl, show -(x.1 i + 1) = -x.1 i - 1 by ring]
    exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
      rw [shiftSpatial_fst, ite_eq_right fun h ↦ (Finset.mem_erase.mp hk).1
        (Fin.rev_injective (by simpa using h))])
  have hprod0 : (∏ k : Fin n, A k (-x.1 (Fin.rev k))) =
      A (Fin.rev i) (-x.1 i) *
        ∏ k ∈ Finset.univ.erase (Fin.rev i), A k (-x.1 (Fin.rev k)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.rev i)), Fin.rev_rev]
  have hrat := hA.2 (Fin.rev i) (-x.1 i - 1)
  rw [show -x.1 i - 1 + 1 = -x.1 i by ring] at hrat
  have hArel : A (Fin.rev i) (-x.1 i - 1) * S.alpha (Fin.rev i) (-x.1 i - 1) ^ 2 =
      A (Fin.rev i) (-x.1 i) * (S.alpha (Fin.rev i) (-x.1 i - 1) ^ 2 - μ ^ 2) := by
    rw [div_eq_div_iff (hA.1 (Fin.rev i) (-x.1 i - 1)) hμ] at hrat; linear_combination -hrat
  rw [hprod, hprod0]; field_simp [hu, hu1, hα]
  linear_combination
    (∏ k ∈ Finset.univ.erase (Fin.rev i), A k (-x.1 (Fin.rev k))) * hArel

/-- Scalar shift ratio of `laxW1Scalar` in the zeroth direction equals `det (L_0(y))`. -/
theorem laxW1Scalar_shiftZero (hn : 2 ≤ n) (S : ABSState K n) (μ : K) (A : Fin n → ℤ → K)
    (hlam : S.lam0 ≠ 0) (x : LatticeCoord n)
    (hu : S.U (latticeW1 hn (shiftZero x)) ≠ 0) (hu0 : S.U (latticeW1 hn x) ≠ 0) :
    laxW1Scalar hn S A (shiftZero x) =
      (absLaxMatZero S μ (latticeW1 hn (shiftZero x))).det * laxW1Scalar hn S A x := by
  rw [det_absLaxMatZero S μ (latticeW1 hn (shiftZero x)) hlam hu, latticeW1_shiftZero,
    laxW1Scalar_def, laxW1Scalar_def]; simp only [shiftZero_fst]; field_simp [hu, hu0]

/-- Invariance of `\eqref{eqns:Weyl_phi}` under $s_{k+1}$ (`main.tex:974-996`). -/
theorem isABSLaxSolution_laxActS_iff (hn : 2 ≤ n) (k : Fin (n - 1)) (S : ABSState K n) (μ : K)
    (φ : LatticeCoord n → Fin 2 → K) :
    IsABSLaxSolution (stateActS hn k S) μ (laxActS hn k φ) ↔ IsABSLaxSolution S μ φ := by
  rw [isABSLaxSolution_iff, isABSLaxSolution_iff]
  refine and_congr (Equiv.forall_congr (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) fun i ↦
      Equiv.forall_congr (latticeS hn k) fun x ↦ ?_)
    (Equiv.forall_congr (latticeS hn k) fun x ↦ ?_)
  · have hc : x.1 i =
        (latticeS hn k x).1 (Equiv.swap (⟨k.1, by omega⟩ : Fin n) ⟨k.1 + 1, by omega⟩ i) := by
      simp [latticeS_apply_fst]
    have hmat : absLaxMatSpatial (stateActS hn k S) μ i x =
        absLaxMatSpatial S μ (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ i)
          (latticeS hn k x) := by
      apply mat2_ext <;>
        simp only [absLaxMatSpatial_00, absLaxMatSpatial_01, absLaxMatSpatial_10,
          absLaxMatSpatial_11, stateActS_U, stateActS_alpha, stateActS_lam, latticeS_shiftSpatial,
          coordSum_latticeS, hc]
    simp only [laxActS_apply, latticeS_shiftSpatial, hmat]
  · have hmat : absLaxMatZero (stateActS hn k S) μ x = absLaxMatZero S μ (latticeS hn k x) := by
      apply mat2_ext <;>
        simp only [absLaxMatZero_00, absLaxMatZero_01, absLaxMatZero_10, absLaxMatZero_11,
          stateActS_U, stateActS_kappa, stateActS_lam, latticeS_shiftZero, coordSum_latticeS]; rfl
    simp only [laxActS_apply, latticeS_shiftZero, hmat]

/-- Invariance of `\eqref{eqns:Weyl_phi}` under $\pi$ (`main.tex:974-996`). -/
theorem isABSLaxSolution_laxActPi_iff (hn : 2 ≤ n) (S : ABSState K n) (μ : K)
    (φ : LatticeCoord n → Fin 2 → K) :
    IsABSLaxSolution (stateActPi hn S) μ (laxActPi hn φ) ↔ IsABSLaxSolution S μ φ := by
  have hlam (x : LatticeCoord n) : (stateActPi hn S).lam (coordSum x) =
      S.lam (coordSum (latticePi hn x)) := by
    rw [stateActPi_lam, coordSum_latticePi, ABSState.lam_add_one]
  rw [isABSLaxSolution_iff, isABSLaxSolution_iff]
  refine and_congr (Equiv.forall_congr (cycFin hn) fun i ↦
      Equiv.forall_congr (latticePi hn) fun x ↦ ?_)
    (Equiv.forall_congr (latticePi hn) fun x ↦ ?_)
  · have hmat : absLaxMatSpatial (stateActPi hn S) μ i x =
        absLaxMatSpatial S μ (cycFin hn i) (latticePi hn x) := by
      apply mat2_ext <;>
        simp only [absLaxMatSpatial_00, absLaxMatSpatial_01, absLaxMatSpatial_10,
          absLaxMatSpatial_11, stateActPi_U, stateActPi_alpha_coord, hlam, latticePi_shiftSpatial]
    simp only [laxActPi_apply, latticePi_shiftSpatial, hmat]
  · have hmat : absLaxMatZero (stateActPi hn S) μ x = absLaxMatZero S μ (latticePi hn x) := by
      apply mat2_ext <;> simp [hlam, latticePi_shiftZero]
    simp only [laxActPi_apply, latticePi_shiftZero, hmat]

private lemma laxActW1_involutive (hn : 2 ≤ n) {S : ABSState K n} {A : Fin n → ℤ → K}
    (hU : ∀ x, S.U x ≠ 0) (hA : ∀ i l, A i l ≠ 0) (φ : LatticeCoord n → Fin 2 → K) :
    laxActW1 hn (stateActW1 hn S) (laxFactorActW1 A) (laxActW1 hn S A φ) = φ := by
  funext x
  have hw2 : latticeW1 hn (latticeW1 hn x) = x := DFunLike.congr_fun (latticeW1_mul_self hn) x
  have hsc : laxW1Scalar hn (stateActW1 hn S) (laxFactorActW1 A) x *
      laxW1Scalar hn S A (latticeW1 hn x) = 1 := by
    simp only [laxW1Scalar_def, stateActW1_U, laxFactorActW1_apply, hw2, neg_neg]
    have h1 : (∏ k : Fin n, (A (Fin.rev k) (x.1 (Fin.rev k)))⁻¹) =
        (∏ j : Fin n, A j (x.1 j))⁻¹ := by
      rw [← Finset.prod_inv_distrib]; exact Equiv.prod_comp Fin.revPerm (fun j ↦ (A j (x.1 j))⁻¹)
    have h2 : (∏ k : Fin n, A k (-(latticeW1 hn x).1 (Fin.rev k))) =
        ∏ k : Fin n, A k (x.1 k) :=
      Finset.prod_congr rfl fun k _ ↦ by
        have hk := k.2; simp only [latticeW1_apply_fst, Fin.val_rev, neg_neg]
        exact congrArg (A k) (congrArg x.1 (Fin.ext (by dsimp only; omega)))
    have hP : (∏ j : Fin n, A j (x.1 j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j _
    have hUx := hU x
    rw [h1, h2]; field_simp
  simp only [laxActW1_apply, hw2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, swapMat2_mul_self,
    Matrix.one_mulVec, smul_smul, hsc, one_smul]

/-- Invariance of `\eqref{eqns:Weyl_phi}` under $w_1$ (`main.tex:974-996`). -/
theorem isABSLaxSolution_laxActW1_iff (hn : 2 ≤ n) {S : ABSState K n} {μ : K} {A : Fin n → ℤ → K}
    (hA : IsLaxFactorA S μ A) (hlam : S.lam0 ≠ 0) (hα : ∀ i l, S.alpha i l ≠ 0)
    (hμ : ∀ i l, S.alpha i l ^ 2 - μ ^ 2 ≠ 0) (hU : ∀ x, S.U x ≠ 0)
    (φ : LatticeCoord n → Fin 2 → K) :
    IsABSLaxSolution (stateActW1 hn S) μ (laxActW1 hn S A φ) ↔ IsABSLaxSolution S μ φ := by
  have himp (T : ABSState K n) (B : Fin n → ℤ → K) (ψ : LatticeCoord n → Fin 2 → K)
      (hB : IsLaxFactorA T μ B) (hTl : T.lam0 ≠ 0) (hTα : ∀ i l, T.alpha i l ≠ 0)
      (hTμ : ∀ i l, T.alpha i l ^ 2 - μ ^ 2 ≠ 0) (hTU : ∀ x, T.U x ≠ 0)
      (hψ : IsABSLaxSolution T μ ψ) :
      IsABSLaxSolution (stateActW1 hn T) μ (laxActW1 hn T B ψ) := by
    refine ⟨fun i x ↦ ?_, fun x ↦ ?_⟩
    · set y := latticeW1 hn (shiftSpatial i x)
      have hstep : ψ (latticeW1 hn x) = absLaxMatSpatial T μ (Fin.rev i) y *ᵥ ψ y := by
        rw [← latticeW1_shiftSpatial_rev hn i x]; exact hψ.1 (Fin.rev i) y
      rw [laxActW1_apply, laxActW1_apply, Matrix.mulVec_smul, hstep, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec,
        absLaxMatSpatial_stateActW1_mul_swapMat2_mul hn T μ i x hTl (hTα _ _) (hTU _) (hTU _),
        Matrix.smul_mulVec, smul_smul, mul_comm,
        ← laxW1Scalar_shiftSpatial hn hB hTl i x (hTα _ _) (hTμ _ _) (hTU _) (hTU _)]
    · set y := latticeW1 hn (shiftZero x)
      have hstep : ψ (latticeW1 hn x) = absLaxMatZero T μ y *ᵥ ψ y := by
        rw [← latticeW1_shiftZero hn x]; exact hψ.2 y
      rw [laxActW1_apply, laxActW1_apply, Matrix.mulVec_smul, hstep, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec,
        absLaxMatZero_stateActW1_mul_swapMat2_mul hn T μ x hTl (hTU _),
        Matrix.smul_mulVec, smul_smul, mul_comm,
        ← laxW1Scalar_shiftZero hn T μ B hTl x (hTU _) (hTU _)]
  refine ⟨fun h ↦ ?_, himp S A φ hA hlam hα hμ hU⟩
  have h' := himp (stateActW1 hn S) (laxFactorActW1 A) (laxActW1 hn S A φ)
    ((isLaxFactorA_laxFactorActW1_iff hn S μ A).mpr hA) (by simpa using inv_ne_zero hlam)
    (fun _ _ ↦ by simpa using hα _ _) (fun _ _ ↦ by simpa using hμ _ _)
    (fun _ ↦ by simpa using inv_ne_zero (hU _)) h
  have hS : stateActW1 hn (stateActW1 hn S) = S := DFunLike.congr_fun (stateActW1_mul_self hn) S
  rwa [hS, laxActW1_involutive hn hU hA.1 φ] at h'

/-- Bundled state, Lax vector, and factor $(S, \phi, A)$ carrying the exact contravariant action of
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$. -/
@[ext]
structure ABSLaxBundle (K : Type*) [Zero K] (n : ℕ) where
  /-- Underlying CAC state. -/
  S : ABSState K n
  /-- Column vector $\phi : \mathbb{Z}^{n+1} \to K^2$. -/
  φ : LatticeCoord n → Fin 2 → K
  /-- Multiplicative factor $A_i(l)$ for the $w_1$-action. -/
  A : Fin n → ℤ → K
  /-- Non-vanishing of $U(x)$. -/
  hU : ∀ x, S.U x ≠ 0
  /-- Non-vanishing of $A_i(l)$. -/
  hA : ∀ i l, A i l ≠ 0

/-- Reflection $s_{k+1}$ as an exact permutation of `ABSLaxBundle K n`. -/
def laxBundleActS (hn : 2 ≤ n) (k : Fin (n - 1)) : Equiv.Perm (ABSLaxBundle K n) :=
  Function.Involutive.toPerm
    (fun B ↦ ⟨stateActS hn k B.S, laxActS hn k B.φ, laxFactorActS hn k B.A,
      fun _ ↦ by simpa using B.hU _, fun _ _ ↦ by simpa using B.hA _ _⟩)
    (fun B ↦ ABSLaxBundle.ext (DFunLike.congr_fun (stateActS_mul_self hn k) B.S)
      (funext fun x ↦ congrArg B.φ (DFunLike.congr_fun (latticeS_mul_self hn k) x))
      (funext fun _ ↦ funext fun _ ↦ by simp))

/-- Cyclic shift $\pi$ as an exact permutation of `ABSLaxBundle K n`. -/
def laxBundleActPi (hn : 2 ≤ n) : Equiv.Perm (ABSLaxBundle K n) where
  toFun B := ⟨stateActPi hn B.S, laxActPi hn B.φ, laxFactorActPi hn B.A,
    fun _ ↦ by simpa using B.hU _,
    fun j l ↦ by dsimp only [laxFactorActPi]; split_ifs <;> exact B.hA _ _⟩
  invFun B := ⟨(stateActPi hn)⁻¹ B.S, fun x ↦ B.φ ((latticePi hn)⁻¹ x),
    fun j l ↦ if j.1 = 0 then B.A ⟨n - 1, by omega⟩ (l - 1) else B.A ⟨j.1 - 1, by omega⟩ l,
    fun x ↦ by rw [Equiv.Perm.inv_def, stateActPi_symm_U]; exact B.hU _,
    fun j l ↦ by split_ifs <;> exact B.hA _ _⟩
  left_inv B := ABSLaxBundle.ext (perm_inv_apply' (stateActPi hn) B.S)
    (funext fun x ↦ congrArg B.φ (perm_apply_inv' (latticePi hn) x))
    (funext fun j ↦ funext fun l ↦ by
      dsimp only [laxFactorActPi]; have := j.2; by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, dite_eq_right (by omega : ¬ (n - 1 + 1 < n)), sub_add_cancel]
        exact congrArg (fun m ↦ B.A m l) (Fin.ext hj0.symm)
      · rw [ite_eq_right hj0, dite_eq_left (by omega : j.1 - 1 + 1 < n)]
        exact congrArg (fun m ↦ B.A m l) (Fin.ext (by dsimp only; omega)))
  right_inv B := ABSLaxBundle.ext (perm_apply_inv' (stateActPi hn) B.S)
    (funext fun x ↦ congrArg B.φ (perm_inv_apply' (latticePi hn) x))
    (funext fun j ↦ funext fun l ↦ by
      dsimp only [laxFactorActPi]; have := j.2; by_cases hj : j.1 + 1 < n
      · rw [dite_eq_left hj, ite_eq_right (by omega : j.1 + 1 ≠ 0)]
        exact congrArg (fun m ↦ B.A m l) (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right hj, ite_eq_left rfl, add_sub_cancel_right]
        exact congrArg (fun m ↦ B.A m l) (Fin.ext (by dsimp only; omega)))

/-- Involution $w_1$ as an exact permutation of `ABSLaxBundle K n`. -/
def laxBundleActW1 (hn : 2 ≤ n) : Equiv.Perm (ABSLaxBundle K n) :=
  Function.Involutive.toPerm
    (fun B ↦ ⟨stateActW1 hn B.S, laxActW1 hn B.S B.A B.φ, laxFactorActW1 B.A,
      fun _ ↦ by simpa using inv_ne_zero (B.hU _),
      fun _ _ ↦ by simpa using inv_ne_zero (B.hA _ _)⟩)
    (fun B ↦ ABSLaxBundle.ext (DFunLike.congr_fun (stateActW1_mul_self hn) B.S)
      (laxActW1_involutive hn B.hU B.hA B.φ) (funext fun _ ↦ funext fun _ ↦ by simp))

@[simp] theorem laxBundleActS_S (hn : 2 ≤ n) (k : Fin (n - 1)) (B : ABSLaxBundle K n) :
    (laxBundleActS hn k B).S = stateActS hn k B.S := by rfl
@[simp] theorem laxBundleActS_φ (hn : 2 ≤ n) (k : Fin (n - 1)) (B : ABSLaxBundle K n) :
    (laxBundleActS hn k B).φ = laxActS hn k B.φ := by rfl
@[simp] theorem laxBundleActS_A (hn : 2 ≤ n) (k : Fin (n - 1)) (B : ABSLaxBundle K n) :
    (laxBundleActS hn k B).A = laxFactorActS hn k B.A := by rfl
@[simp] theorem laxBundleActPi_S (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    (laxBundleActPi hn B).S = stateActPi hn B.S := by rfl
@[simp] theorem laxBundleActPi_φ (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    (laxBundleActPi hn B).φ = laxActPi hn B.φ := by rfl
@[simp] theorem laxBundleActPi_A (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    (laxBundleActPi hn B).A = laxFactorActPi hn B.A := by rfl
@[simp] theorem laxBundleActW1_S (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    (laxBundleActW1 hn B).S = stateActW1 hn B.S := by rfl
@[simp] theorem laxBundleActW1_φ (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    (laxBundleActW1 hn B).φ = laxActW1 hn B.S B.A B.φ := by rfl
@[simp] theorem laxBundleActW1_A (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    (laxBundleActW1 hn B).A = laxFactorActW1 B.A := by rfl
@[simp] theorem laxBundleActW1_mul_self (hn : 2 ≤ n) :
    laxBundleActW1 (K := K) hn * laxBundleActW1 hn = 1 :=
  Equiv.ext fun B ↦ (laxBundleActW1 hn).left_inv B
@[simp] theorem laxBundleActW1_inv (hn : 2 ≤ n) :
    (laxBundleActW1 (K := K) hn)⁻¹ = laxBundleActW1 hn := by rfl

private def stateOfA (A : Fin n → ℤ → K) : ABSState K n :=
  { alpha := A, kappa := fun _ ↦ 0, lam0 := 1, U := fun _ ↦ 1 }

private lemma laxBundleActS_op_isLiftable (hn : 2 ≤ n) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (n - 1))
      (fun k ↦ MulOpposite.op (laxBundleActS (K := K) hn k)) := by
  have hpow (k k' : Fin (n - 1)) (m : ℕ) (B : ABSLaxBundle K n) :
      (((laxBundleActS (K := K) hn k' * laxBundleActS hn k) ^ m : Equiv.Perm _) B).S =
        (((stateActS (K := K) hn k' * stateActS hn k) ^ m : Equiv.Perm _) B.S) ∧
      (((laxBundleActS (K := K) hn k' * laxBundleActS hn k) ^ m : Equiv.Perm _) B).φ =
        (fun x ↦ B.φ (((latticeS hn k * latticeS hn k') ^ m) x)) ∧
      (((laxBundleActS (K := K) hn k' * laxBundleActS hn k) ^ m : Equiv.Perm _) B).A =
        (((stateActS (K := K) hn k' * stateActS hn k) ^ m : Equiv.Perm _)
          (stateOfA B.A)).alpha := by
    induction m generalizing B with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      rw [pow_succ, pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul,
        Function.comp_apply]
      obtain ⟨hS, hφ, hA⟩ := ih (laxBundleActS hn k' (laxBundleActS hn k B))
      have hstepA : (laxBundleActS hn k' (laxBundleActS hn k B)).A =
          (((stateActS (K := K) hn k' * stateActS hn k : Equiv.Perm _) (stateOfA B.A))).alpha :=
        funext fun j ↦ funext fun l ↦ by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, laxBundleActS_A,
            laxFactorActS_apply, stateActS_alpha, stateOfA]
      have hstate : stateOfA (((stateActS (K := K) hn k' * stateActS hn k : Equiv.Perm _)
          (stateOfA B.A))).alpha =
          (stateActS (K := K) hn k' * stateActS hn k : Equiv.Perm _) (stateOfA B.A) :=
        ABSState.ext rfl (funext fun _ ↦ by simp [stateOfA]) (by simp [stateOfA])
          (funext fun _ ↦ by simp [stateOfA])
      exact ⟨hS, by rw [hφ]; funext x; simp [pow_succ'],
        by rw [hA, hstepA, hstate]; simp only [Equiv.Perm.coe_mul, Function.comp_apply]⟩
  intro k k'; rw [← MulOpposite.op_mul, ← MulOpposite.op_pow]
  refine congrArg MulOpposite.op (Equiv.ext fun B ↦ ?_)
  obtain ⟨hS, hφ, hA⟩ := hpow k k' (CoxeterMatrix.A (n - 1) k k') B
  have hl := (latticeS_isLiftable hn) k k'
  have hS1 : ((stateActS (K := K) hn k' * stateActS hn k) ^ CoxeterMatrix.A (n - 1) k k') = 1 := by
    have h := stateActS_op_isLiftable (K := K) hn k k'
    rw [← MulOpposite.op_mul, ← MulOpposite.op_pow] at h
    exact MulOpposite.op_injective h
  exact ABSLaxBundle.ext (by rw [hS, hS1]; rfl) (by rw [hφ, hl]; rfl) (by rw [hA, hS1]; rfl)

private lemma laxBundleActW1_mul_laxBundleActS (hn : 2 ≤ n) (k : Fin (n - 1)) :
    laxBundleActW1 (K := K) hn * laxBundleActS hn k =
      laxBundleActS hn (Fin.rev k) * laxBundleActW1 hn := by
  have hk := k.2
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
  have hlat : latticeS hn k * latticeW1 hn = latticeW1 hn * latticeS hn (Fin.rev k) := by
    have h := latticeW1_mul_latticeS hn (Fin.rev k)
    rw [show (⟨n - 2 - (Fin.rev k).1, by omega⟩ : Fin (n - 1)) = k from
      Fin.ext (by simp only [Fin.val_rev]; omega)] at h
    exact h.symm
  refine Equiv.ext fun B ↦ ABSLaxBundle.ext
    (DFunLike.congr_fun (stateActW1_mul_stateActS hn k) B.S) (funext fun x ↦ ?_)
    (funext fun j ↦ funext fun l ↦ ?_)
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, laxBundleActW1_φ, laxBundleActS_φ,
      laxBundleActS_S, laxBundleActS_A, laxActW1_apply, laxActS_apply, laxW1Scalar_def, stateActS_U,
      laxFactorActS_apply]
    have hx : latticeS hn k (latticeW1 hn x) = latticeW1 hn (latticeS hn (Fin.rev k) x) :=
      DFunLike.congr_fun hlat x
    have hprod : (∏ m : Fin n, B.A (σ m) (-x.1 (Fin.rev m))) =
        ∏ m : Fin n, B.A m (-(latticeS hn (Fin.rev k) x).1 (Fin.rev m)) := by
      rw [← Equiv.prod_comp σ (fun m ↦ B.A m (-(latticeS hn (Fin.rev k) x).1 (Fin.rev m)))]
      refine Finset.prod_congr rfl fun m _ ↦ congrArg (B.A (σ m)) (congrArg Neg.neg ?_)
      have hm := m.2
      simp only [latticeS_apply_fst, σ, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> first | rfl |
        exact congrArg x.1 (Fin.ext (by simp only [Fin.val_rev] at *; omega))
    rw [hx, hprod]
  · have hj := j.2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, laxBundleActW1_A, laxBundleActS_A,
      laxFactorActW1_apply, laxFactorActS_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl |
      exact congrArg (fun m ↦ (B.A m (-l))⁻¹) (Fin.ext (by simp only [Fin.val_rev] at *; omega))

private lemma laxBundleActS_mul_laxBundleActPi (hn : 2 ≤ n) (k : Fin (n - 1))
    (hk : k.1 + 1 < n - 1) :
    laxBundleActS (K := K) hn k * laxBundleActPi hn =
      laxBundleActPi hn * laxBundleActS hn ⟨k.1 + 1, hk⟩ :=
  Equiv.ext fun B ↦ ABSLaxBundle.ext
    (DFunLike.congr_fun (stateActS_mul_stateActPi hn k hk) B.S)
    (funext fun x ↦ congrArg B.φ (DFunLike.congr_fun (latticePi_mul_latticeS hn k hk) x))
    (funext fun j ↦ funext fun l ↦ by
      have h := congrFun (congrFun (congrArg ABSState.alpha
        (DFunLike.congr_fun (stateActS_mul_stateActPi hn k hk) (stateOfA B.A))) j) l
      simpa only [Equiv.Perm.coe_mul, Function.comp_apply, laxBundleActS_A, laxBundleActPi_A,
        laxFactorActS_apply, laxFactorActPi_apply, stateActS_alpha, stateActPi_alpha, stateOfA]
        using h)

private lemma laxBundleActS_last_mul_laxBundleActPi_sq (hn : 2 ≤ n) :
    laxBundleActS (K := K) hn ⟨n - 2, by omega⟩ * laxBundleActPi hn ^ 2 =
      laxBundleActPi hn ^ 2 * laxBundleActS hn ⟨0, by omega⟩ :=
  Equiv.ext fun B ↦ ABSLaxBundle.ext
    (DFunLike.congr_fun (stateActS_last_mul_stateActPi_sq hn) B.S)
    (funext fun x ↦ by
      have h := latticePi_sq_mul_latticeS_last hn; rw [sq] at h
      simpa [sq] using congrArg B.φ (DFunLike.congr_fun h x))
    (funext fun j ↦ funext fun l ↦ by
      have h := congrFun (congrFun (congrArg ABSState.alpha
        (DFunLike.congr_fun (stateActS_last_mul_stateActPi_sq hn) (stateOfA B.A))) j) l
      simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply, laxBundleActS_A, laxBundleActPi_A,
        laxFactorActS_apply, laxFactorActPi_apply, stateActS_alpha, stateActPi_alpha, stateOfA]
        using h)

private lemma laxBundleActW1_mul_laxBundleActPi_sq (hn : 2 ≤ n) :
    (laxBundleActW1 (K := K) hn * laxBundleActPi hn) ^ 2 = 1 := by
  refine Equiv.ext fun B ↦ ABSLaxBundle.ext
    (DFunLike.congr_fun (stateActW1_mul_stateActPi_sq hn) B.S) (funext fun x ↦ ?_)
    (funext fun j ↦ funext fun l ↦ ?_)
  · have hr2 : latticePi hn (latticeW1 hn (latticePi hn (latticeW1 hn x))) = x :=
      DFunLike.congr_fun (latticeR_mul_self hn) x
    have hA1 : (∏ k : Fin n,
          (laxFactorActPi hn (laxFactorActW1 (laxFactorActPi hn B.A))) k (-x.1 (Fin.rev k))) =
        (∏ j : Fin n, B.A j (x.1 j))⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Equiv.prod_comp Fin.revPerm (fun j ↦ (B.A j (x.1 j))⁻¹)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk := k.2; simp only [laxFactorActPi_apply, laxFactorActW1_apply, Fin.revPerm_apply]
      by_cases hk1 : k.1 + 1 < n
      · rw [dite_eq_left hk1, dite_eq_left (by simp only [Fin.val_rev]; omega)]
        exact congrArg Inv.inv
          (congrArg₂ B.A (Fin.ext (by simp only [Fin.val_rev]; omega)) (by ring))
      · rw [dite_eq_right hk1, dite_eq_right (by simp only [Fin.val_rev]; omega)]
        exact congrArg Inv.inv
          (congrArg₂ B.A (Fin.ext (by simp only [Fin.val_rev]; omega)) (by ring))
    have hA2 : (∏ k : Fin n,
          (laxFactorActPi hn B.A) k (-(latticePi hn (latticeW1 hn x)).1 (Fin.rev k))) =
        ∏ j : Fin n, B.A j (x.1 j) := by
      rw [← Equiv.prod_comp (cycFin hn) (fun j ↦ B.A j (x.1 j))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk := k.2; simp only [laxFactorActPi_apply, latticePi_apply_fst, latticeW1_apply_fst]
      by_cases hk1 : k.1 + 1 < n
      · rw [dite_eq_left hk1, cycFin_eq_of_lt hn hk1,
          ite_eq_right (by simp only [Fin.val_rev]; omega), neg_neg]
        exact congrArg (B.A ⟨k.1 + 1, hk1⟩)
          (congrArg x.1 (Fin.ext (by simp only [Fin.val_rev]; omega)))
      · rw [dite_eq_right hk1, cycFin_last hn hk1,
          ite_eq_left (by simp only [Fin.val_rev]; omega)]
        congr 1
        rw [show (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp only; omega)]; ring
    have hP : (∏ j : Fin n, B.A j (x.1 j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ B.hA j _
    have hUx := B.hU x
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id,
      laxBundleActW1_φ, laxBundleActPi_φ, laxBundleActW1_S, laxBundleActPi_S, laxBundleActW1_A,
      laxBundleActPi_A, laxActW1_apply, laxActPi_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      swapMat2_mul_self, Matrix.one_mulVec, smul_smul, hr2]
    rw [show laxW1Scalar hn (stateActPi hn (stateActW1 hn (stateActPi hn B.S)))
          (laxFactorActPi hn (laxFactorActW1 (laxFactorActPi hn B.A))) x *
        laxW1Scalar hn (stateActPi hn B.S) (laxFactorActPi hn B.A) (latticePi hn (latticeW1 hn x)) =
      1 by
      simp only [laxW1Scalar_def, stateActPi_U, stateActW1_U, hr2, hA1, hA2]; field_simp, one_smul]
  · have hj := j.2
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id,
      laxBundleActW1_A, laxBundleActPi_A, laxFactorActW1_apply, laxFactorActPi_apply, Fin.val_rev]
    by_cases hj0 : j.1 = 0
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), inv_inv]
      congr 1; · exact Fin.ext hj0.symm
      · ring
    · rw [dite_eq_left (by omega), dite_eq_left (by omega), inv_inv]
      congr 1; · exact Fin.ext (by dsimp only; omega)
      · ring

/-- Contravariant homomorphism $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)}) \to^*
(\mathrm{Perm}(\mathrm{ABSLaxBundle}\, K\, n))^{\mathrm{op}}$ realizing `main.tex:977-989`. -/
def laxExtHom (hn : 2 ≤ n) :
    ExtendedAffineAnSemidirectA1Group n →* (Equiv.Perm (ABSLaxBundle K n))ᵐᵒᵖ :=
  liftFromReducedGens hn
    (fun k ↦ MulOpposite.op (laxBundleActS hn k)) (MulOpposite.op (laxBundleActW1 hn))
    (MulOpposite.op (laxBundleActPi hn)) (laxBundleActS_op_isLiftable hn)
    (by rw [sq, ← MulOpposite.op_mul, laxBundleActW1_mul_self]; rfl)
    (fun k ↦ by
      rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul, laxBundleActW1_inv,
        ← mul_assoc, laxBundleActW1_mul_laxBundleActS hn k, mul_assoc, laxBundleActW1_mul_self,
        mul_one])
    ⟨fun k hk ↦ by
      rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        laxBundleActS_mul_laxBundleActPi hn k hk, inv_mul_cancel_left],
     by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        laxBundleActS_last_mul_laxBundleActPi_sq hn, inv_mul_cancel_left]⟩
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_pow,
      laxBundleActW1_mul_laxBundleActPi_sq hn]; rfl)

/-- Action of $g \in \widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$ on `B : ABSLaxBundle K n`. -/
def laxAct (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n) (B : ABSLaxBundle K n) :
    ABSLaxBundle K n := (laxExtHom hn g).unop B
theorem laxAct_def (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n) (B : ABSLaxBundle K n) :
    laxAct hn g B = (laxExtHom hn g).unop B := by rfl
@[simp] theorem laxAct_one (hn : 2 ≤ n) (B : ABSLaxBundle K n) : laxAct hn 1 B = B := by
  simp [laxAct_def]
@[simp] theorem laxAct_mul (hn : 2 ≤ n) (g₁ g₂ : ExtendedAffineAnSemidirectA1Group n)
    (B : ABSLaxBundle K n) : laxAct hn (g₁ * g₂) B = laxAct hn g₂ (laxAct hn g₁ B) := by
  simp [laxAct_def, map_mul]
@[simp] theorem laxAct_sGen_succ (hn : 2 ≤ n) (k : Fin (n - 1)) (hk : k.1 + 1 < n)
    (B : ABSLaxBundle K n) : laxAct hn (sGen ⟨k.1 + 1, hk⟩) B = laxBundleActS hn k B := by
  rw [laxAct_def, laxExtHom, liftFromReducedGens_sGen_succ]; rfl
@[simp] theorem laxAct_wGen_one (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    laxAct hn (wGen 1) B = laxBundleActW1 hn B := by
  rw [laxAct_def, laxExtHom, liftFromReducedGens_wGen_one]; rfl
@[simp] theorem laxAct_piGen (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    laxAct hn (piGen n) B = laxBundleActPi hn B := by
  rw [laxAct_def, laxExtHom, liftFromReducedGens_piGen]; rfl
@[simp] theorem laxAct_sGen_zero (hn : 2 ≤ n) (h0 : 0 < n) (B : ABSLaxBundle K n) :
    laxAct hn (sGen ⟨0, h0⟩) B =
      laxBundleActPi hn (laxBundleActS hn ⟨0, by omega⟩ ((laxBundleActPi hn)⁻¹ B)) := by
  rw [laxAct_def, laxExtHom, liftFromReducedGens_sGen_zero]; rfl
@[simp] theorem laxAct_wGen_zero (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    laxAct hn (wGen 0) B = laxBundleActW1 hn (laxBundleActPi hn (laxBundleActPi hn B)) := by
  rw [laxAct_def, laxExtHom, liftFromReducedGens_wGen_zero, sq]; rfl
@[simp] theorem laxAct_rGen (hn : 2 ≤ n) (B : ABSLaxBundle K n) :
    laxAct hn (rGen n) B = laxBundleActW1 hn (laxBundleActPi hn B) := by
  rw [laxAct_def, laxExtHom, liftFromReducedGens_rGen]; rfl

/-- The `S`-component of `laxAct hn g B` coincides with `stateAct hn g B.S`. -/
@[simp] theorem laxAct_S (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n)
    (B : ABSLaxBundle K n) : (laxAct hn g B).S = stateAct hn g B.S := by
  have hmem : g ∈ Subgroup.closure
      (Set.range (fun k : Fin (n - 1) ↦ sGen (n := n) ⟨k.1 + 1, by omega⟩) ∪
        {wGen 1, piGen n}) := by rw [closure_reduced_gens hn]; trivial
  induction hmem using Subgroup.closure_induction generalizing B with
  | mem y hy => rcases hy with ⟨k, rfl⟩ | rfl | rfl <;> simp
  | one => simp
  | mul g₁ g₂ _ _ ih₁ ih₂ => rw [laxAct_mul, stateAct_mul, ih₂, ih₁]
  | inv g₁ _ ih =>
    have h := ih (laxAct hn g₁⁻¹ B)
    rw [← laxAct_mul, inv_mul_cancel, laxAct_one] at h
    have hs := congrArg (stateAct hn g₁⁻¹) h
    rw [← stateAct_mul, mul_inv_cancel, stateAct_one] at hs; exact hs.symm

/-- Full $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$-invariance of `IsLaxFactorA` and the
non-vanishing parameter hypotheses. -/
theorem isLaxFactorA_laxAct_iff (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n)
    (μ : K) (B : ABSLaxBundle K n) :
    (IsLaxFactorA (laxAct hn g B).S μ (laxAct hn g B).A ↔ IsLaxFactorA B.S μ B.A) ∧
    ((laxAct hn g B).S.lam0 ≠ 0 ↔ B.S.lam0 ≠ 0) ∧
    ((∀ i l, (laxAct hn g B).S.alpha i l ≠ 0) ↔ (∀ i l, B.S.alpha i l ≠ 0)) ∧
    ((∀ i l, (laxAct hn g B).S.alpha i l ^ 2 - μ ^ 2 ≠ 0) ↔
      (∀ i l, B.S.alpha i l ^ 2 - μ ^ 2 ≠ 0)) := by
  have hmem : g ∈ Subgroup.closure
      (Set.range (fun k : Fin (n - 1) ↦ sGen (n := n) ⟨k.1 + 1, by omega⟩) ∪
        {wGen 1, piGen n}) := by rw [closure_reduced_gens hn]; trivial
  induction hmem using Subgroup.closure_induction generalizing B with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩ | rfl | rfl
    · let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      simp only [laxAct_sGen_succ, laxBundleActS_S, laxBundleActS_A, stateActS_alpha]
      exact ⟨isLaxFactorA_laxFactorActS_iff hn k B.S μ B.A, by simp,
        Equiv.forall_congr σ fun _ ↦ Iff.rfl, Equiv.forall_congr σ fun _ ↦ Iff.rfl⟩
    · let e : Equiv.Perm (Fin n × ℤ) :=
        Function.Involutive.toPerm (fun p ↦ (Fin.rev p.1, -p.2 - 1)) fun ⟨j, l⟩ ↦
          Prod.ext (Fin.rev_rev j) (by ring)
      simp only [laxAct_wGen_one, laxBundleActW1_S, laxBundleActW1_A, stateActW1_lam0,
        stateActW1_alpha]
      exact ⟨isLaxFactorA_laxFactorActW1_iff hn B.S μ B.A, by simp,
        forall_prod_equiv e fun _ ↦ Iff.rfl, forall_prod_equiv e fun _ ↦ Iff.rfl⟩
    · have hαe (p : Fin n × ℤ) : (stateActPi hn B.S).alpha p.1 p.2 =
          B.S.alpha (piAlphaEquiv hn p).1 (piAlphaEquiv hn p).2 := by
        simp only [stateActPi_alpha, piAlphaEquiv_apply]; split_ifs <;> rfl
      simp only [laxAct_piGen, laxBundleActPi_S, laxBundleActPi_A, stateActPi_lam0]
      exact ⟨isLaxFactorA_laxFactorActPi_iff hn B.S μ B.A, by simp,
        forall_prod_equiv (piAlphaEquiv hn) fun p ↦ by rw [hαe p],
        forall_prod_equiv (piAlphaEquiv hn) fun p ↦ by rw [hαe p]⟩
  | one => exact ⟨by simp, by simp, by simp, by simp⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨a1, b1, c1, d1⟩ := ih₁ B; obtain ⟨a2, b2, c2, d2⟩ := ih₂ (laxAct hn g₁ B)
    exact ⟨by simpa using a2.trans a1, by simpa using b2.trans b1,
      by simpa using c2.trans c1, by simpa using d2.trans d1⟩
  | inv g₁ _ ih =>
    obtain ⟨a1, b1, c1, d1⟩ := ih (laxAct hn g₁⁻¹ B)
    have hB : laxAct hn g₁ (laxAct hn g₁⁻¹ B) = B := by
      rw [← laxAct_mul, inv_mul_cancel, laxAct_one]
    rw [hB] at a1 b1 c1 d1; exact ⟨a1.symm, b1.symm, c1.symm, d1.symm⟩

/-- Full $\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$-invariance of `\eqref{eqns:Weyl_phi}`
(`main.tex:974-996`, including $s_0, w_0, r$). -/
theorem isABSLaxSolution_laxAct_iff (hn : 2 ≤ n) (g : ExtendedAffineAnSemidirectA1Group n)
    (μ : K) (B : ABSLaxBundle K n) (hA : IsLaxFactorA B.S μ B.A) (hlam : B.S.lam0 ≠ 0)
    (hα : ∀ i l, B.S.alpha i l ≠ 0) (hμ : ∀ i l, B.S.alpha i l ^ 2 - μ ^ 2 ≠ 0) :
    IsABSLaxSolution (laxAct hn g B).S μ (laxAct hn g B).φ ↔ IsABSLaxSolution B.S μ B.φ := by
  have hmem : g ∈ Subgroup.closure
      (Set.range (fun k : Fin (n - 1) ↦ sGen (n := n) ⟨k.1 + 1, by omega⟩) ∪
        {wGen 1, piGen n}) := by rw [closure_reduced_gens hn]; trivial
  induction hmem using Subgroup.closure_induction generalizing B with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩ | rfl | rfl
    · simpa using isABSLaxSolution_laxActS_iff hn k B.S μ B.φ
    · simpa using isABSLaxSolution_laxActW1_iff hn hA hlam hα hμ B.hU B.φ
    · simpa using isABSLaxSolution_laxActPi_iff hn B.S μ B.φ
  | one => simp
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨hA1, hl1, hα1, hμ1⟩ := isLaxFactorA_laxAct_iff hn g₁ μ B
    rw [laxAct_mul]
    exact (ih₂ (laxAct hn g₁ B) (hA1.mpr hA) (hl1.mpr hlam) (hα1.mpr hα) (hμ1.mpr hμ)).trans
      (ih₁ B hA hlam hα hμ)
  | inv g₁ _ ih =>
    obtain ⟨hA1, hl1, hα1, hμ1⟩ := isLaxFactorA_laxAct_iff hn g₁⁻¹ μ B
    have h := ih (laxAct hn g₁⁻¹ B) (hA1.mpr hA) (hl1.mpr hlam) (hα1.mpr hα) (hμ1.mpr hμ)
    rw [← laxAct_mul, inv_mul_cancel, laxAct_one] at h; exact h.symm

end LaxWeylInvariance

section LaxShiftOperators
variable {K : Type*} {n : ℕ}

/-- Lattice shift operator $T_i(\phi)(x) = \phi(T_i(x))$. -/
def laxShiftT (i : Fin (n + 1)) (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) : Fin 2 → K :=
  φ (latticeT i x)
theorem laxShiftT_def (i : Fin (n + 1)) (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) :
    laxShiftT i φ x = φ (latticeT i x) := by rfl
@[simp] theorem laxShiftT_zero (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) :
    laxShiftT (0 : Fin (n + 1)) φ x = φ (shiftZero x) := by rfl
@[simp] theorem laxShiftT_succ (k : Fin n) (φ : LatticeCoord n → Fin 2 → K) (x : LatticeCoord n) :
    laxShiftT k.succ φ x = φ (shiftSpatial k x) := by rfl

variable [Field K]

/-- Invariance of `\eqref{eqns:Weyl_phi}` under every shift operator $T_0, \dots, T_n$. -/
theorem isABSLaxSolution_laxShiftT_iff (i : Fin (n + 1)) (S : ABSState K n) (μ : K)
    (φ : LatticeCoord n → Fin 2 → K) :
    IsABSLaxSolution (stateShiftT i S) μ (laxShiftT i φ) ↔ IsABSLaxSolution S μ φ := by
  rw [isABSLaxSolution_iff, isABSLaxSolution_iff]
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · have hlam (x : LatticeCoord n) : (stateShiftT 0 S).lam (coordSum x) =
        S.lam (coordSum (shiftZero x)) := by
      rw [stateShiftT_lam, coordSum_shiftZero, ABSState.lam_add_one]
    refine and_congr (forall_congr' fun a ↦
        Equiv.forall_congr (latticeT (0 : Fin (n + 1))) fun x ↦ ?_)
      (Equiv.forall_congr (latticeT (0 : Fin (n + 1))) fun x ↦ ?_)
    · have hmat : absLaxMatSpatial (stateShiftT 0 S) μ a x =
          absLaxMatSpatial S μ a (shiftZero x) := by
        apply mat2_ext <;> simp [hlam, ← shiftSpatial_shiftZero]
      simp only [laxShiftT_zero, latticeT_zero_apply, ← shiftSpatial_shiftZero, hmat]
    · have hmat : absLaxMatZero (stateShiftT 0 S) μ x = absLaxMatZero S μ (shiftZero x) := by
        apply mat2_ext <;> simp [hlam]
      simp only [laxShiftT_zero, latticeT_zero_apply, hmat]
  · have hlam (x : LatticeCoord n) : (stateShiftT m.succ S).lam (coordSum x) =
        S.lam (coordSum (shiftSpatial m x)) := by
      rw [stateShiftT_lam, coordSum_shiftSpatial, ABSState.lam_add_one]
    have halp (a : Fin n) (x : LatticeCoord n) :
        (stateShiftT m.succ S).alpha a (x.1 a) = S.alpha a ((shiftSpatial m x).1 a) := by
      simp only [stateShiftT_succ_alpha, shiftSpatial_fst]; split_ifs <;> rfl
    refine and_congr (forall_congr' fun a ↦ Equiv.forall_congr (latticeT m.succ) fun x ↦ ?_)
      (Equiv.forall_congr (latticeT m.succ) fun x ↦ ?_)
    · have hmat : absLaxMatSpatial (stateShiftT m.succ S) μ a x =
          absLaxMatSpatial S μ a (shiftSpatial m x) := by
        apply mat2_ext <;> simp [hlam, halp, shiftSpatial_comm m]
      simp only [laxShiftT_succ, latticeT_succ_apply, shiftSpatial_comm m, hmat]
    · have hmat : absLaxMatZero (stateShiftT m.succ S) μ x =
          absLaxMatZero S μ (shiftSpatial m x) := by
        apply mat2_ext <;> simp [hlam, shiftSpatial_shiftZero]
      simp only [laxShiftT_succ, latticeT_succ_apply, shiftSpatial_shiftZero, hmat]

/-- Remark `\label{remark:Ti_phi}` (state component): $T_1, \dots, T_n$ agree with `stateShiftT`. -/
theorem laxAct_tGen_S (hn : 2 ≤ n) (i : Fin n) (B : ABSLaxBundle K n) :
    (laxAct hn (tGen hn i) B).S = stateShiftT i.succ B.S := by
  rw [laxAct_S, stateAct_tGen_eq_stateShiftT]

/-- Remark `\label{remark:Ti_phi}` (Lax-vector component): $T_1, \dots, T_n$ in
$\widetilde{W}((A_{n-1} \rtimes A_1)^{(1)})$ agree with `laxShiftT i.succ` simultaneously with
`stateShiftT i.succ` on `(S, φ, μ)`. -/
theorem laxAct_tGen_phi (hn : 2 ≤ n) (i : Fin n) (B : ABSLaxBundle K n) :
    (laxAct hn (tGen hn i) B).φ = laxShiftT i.succ B.φ := by
  let H := Subgroup.closure
    (Set.range (fun k : Fin (n - 1) ↦ sGen (n := n) ⟨k.1 + 1, by omega⟩) ∪ {piGen n})
  have hpull (g : ExtendedAffineAnSemidirectA1Group n) (hg : g ∈ H) :
      ∀ (C : ABSLaxBundle K n) (x : LatticeCoord n),
        (laxAct hn g C).φ x = C.φ (latticeExtHom hn g x) := by
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩ | rfl
      · intro C x; simp [latticeExtHom_sGen, latticeSAll_succ]
      · intro C x; simp
    | one => intro C x; simp
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      intro C x; rw [laxAct_mul, ih₂, ih₁, map_mul]; rfl
    | inv g₁ _ ih =>
      intro C x
      have h := ih (laxAct hn g₁⁻¹ C) ((latticeExtHom hn g₁)⁻¹ x)
      rw [← laxAct_mul, inv_mul_cancel, laxAct_one, perm_apply_inv'] at h
      simpa [map_inv] using h.symm
  have htmem (j : Fin n) : tGen hn j ∈ H := by
    rcases j with ⟨k, hk⟩; induction k with
    | zero =>
      rw [tGen_zero]
      refine Subgroup.mul_mem H (Subgroup.subset_closure (Or.inr rfl)) ?_
      refine Subgroup.list_prod_mem H fun g hg ↦ ?_
      rw [List.mem_map] at hg; obtain ⟨r, hr, rfl⟩ := hg; rw [List.mem_range] at hr
      exact Subgroup.subset_closure (Or.inl ⟨⟨n - 2 - r, by omega⟩,
        congrArg sGen (Fin.ext (by dsimp only; omega))⟩)
    | succ k ih =>
      rw [tGen_succ hn k hk]
      exact Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.subset_closure (Or.inr rfl))
        (ih (by omega))) (Subgroup.inv_mem H (Subgroup.subset_closure (Or.inr rfl)))
  funext x; rw [hpull (tGen hn i) (htmem i) B x, latticeExtHom_tGen]; rfl

end LaxShiftOperators

end Papers.arxiv_2304_03467
