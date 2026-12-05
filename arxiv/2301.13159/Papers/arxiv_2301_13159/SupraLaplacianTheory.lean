module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Papers.arxiv_2301_13159.Defs

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Section 2 Theory: Multilayer Supra-Laplacians and Constant Block Jacobi Models

Formalization of all Section 2 theorems and algebraic/quadratic-form properties
from Kuncheva and Kounchev (`arXiv:2301.13159v1`) inside `Papers.arxiv_2301_13159`, covering
periodic block Jacobi operators and Fourier fibers, general multilayer normalized supra-Laplacians,
the `T`-dimensional nullspace of `supraNormLapMatrix G 0`, and the periodic constant block Jacobi
model. All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix

/-! ### Private Helpers -/

private lemma fin_one_ne_zero {T : ℕ} [NeZero T] (hT : 2 ≤ T) : (1 : Fin T) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_sub_one_ne_self {T : ℕ} [NeZero T] (hT : 2 ≤ T) (t : Fin T) : t - 1 ≠ t :=
  fun h ↦ fin_one_ne_zero hT (by simpa [sub_sub_cancel] using congrArg (fun x ↦ t - x) h)

private lemma fin_add_one_ne_self {T : ℕ} [NeZero T] (hT : 2 ≤ T) (t : Fin T) : t + 1 ≠ t :=
  fun h ↦ fin_one_ne_zero hT (by simpa using congrArg (fun x ↦ x - t) h)

private lemma fin_sub_one_ne_add_one {T : ℕ} [NeZero T] (hT : 3 ≤ T) (t : Fin T) :
    t - 1 ≠ t + 1 := by
  intro h
  have h2 : (1 : Fin T) + 1 = 0 := by calc (1 : Fin T) + 1 = (t + 1) - (t - 1) := by abel
    _ = 0 := by rw [← h, sub_self]
  have h1 : ((1 : Fin T) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_val_sub_one {T : ℕ} [NeZero T] {t : Fin T} (ht : 0 < (t : ℕ)) :
    ((t - 1 : Fin T) : ℕ) = (t : ℕ) - 1 := by
  have h1 : ((1 : Fin T) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_sub, h1, show T - 1 + (t : ℕ) = T + ((t : ℕ) - 1) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_add_one {T : ℕ} [NeZero T] {t : Fin T} (ht : (t : ℕ) + 1 < T) :
    ((t + 1 : Fin T) : ℕ) = (t : ℕ) + 1 := by
  have h1 : ((1 : Fin T) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt ht]

private lemma fin_last_add_one {T : ℕ} [NeZero T] (hT : 2 ≤ T) :
    (⟨T - 1, Nat.sub_one_lt (NeZero.ne T)⟩ : Fin T) + 1 = 0 := by
  have h1 : ((1 : Fin T) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  ext; rw [Fin.val_add, h1, Fin.val_zero, show T - 1 + 1 = T by omega, Nat.mod_self]

private lemma dotProduct_symm_mul_mul {Q : Type*} [Fintype Q] {S : Matrix Q Q ℝ} (hS : S.IsSymm)
    (M : Matrix Q Q ℝ) (u v : Q → ℝ) :
    dotProduct u ((S * M * S) *ᵥ v) = dotProduct (S *ᵥ u) (M *ᵥ (S *ᵥ v)) := by
  have hu : u ᵥ* S = S *ᵥ u := by rw [← Matrix.vecMul_transpose, hS.eq]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    hu]

private lemma dotProduct_symm_mul_self {Q : Type*} [Fintype Q] {S : Matrix Q Q ℝ} (hS : S.IsSymm)
    (u v : Q → ℝ) : dotProduct u ((S * S) *ᵥ v) = dotProduct (S *ᵥ u) (S *ᵥ v) := by
  have hu : u ᵥ* S = S *ᵥ u := by rw [← Matrix.vecMul_transpose, hS.eq]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hu]

private lemma diag_mul_mul_diag {Q : Type*} [Fintype Q] (D₁ M D₂ : Matrix Q Q ℝ)
    (hD₁ : ∀ q r, q ≠ r → D₁ q r = 0) (hD₂ : ∀ q r, q ≠ r → D₂ q r = 0) (q r : Q) :
    (D₁ * M * D₂) q r = D₁ q q * M q r * D₂ r r := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single r _ (by simp), Finset.sum_eq_single q _ (by simp)]
  · intro s _ hsq; rw [hD₁ q s hsq.symm, zero_mul]
  · intro s _ hsr; rw [hD₂ s r hsr, mul_zero]

private lemma invSqrtDiag_mul_diag_mul_invSqrtDiag {Q : Type*} [Fintype Q] [DecidableEq Q]
    {d : Q → ℝ} (hd : ∀ q, 0 < d q) : (Matrix.diagonal fun q ↦ (Real.sqrt (d q))⁻¹) *
      Matrix.diagonal d * (Matrix.diagonal fun q ↦ (Real.sqrt (d q))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext q
  rw [mul_assoc, mul_comm (d q), ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd q).le,
    inv_mul_cancel₀ (hd q).ne']

/-! ### 1. Periodic Block Jacobi Matrices and Fourier Fibers -/

section PeriodicBlockJacobi

variable {V R : Type*} [AddZeroClass R]

/-- For `3 ≤ T`, each diagonal `(t, t)` block of `periodicBlockJacobi T B C` equals `B`. -/
theorem periodicBlockJacobi_apply_self {T : ℕ} [NeZero T] (hT : 3 ≤ T) (B C : Matrix V V R)
    (t : Fin T) (u v : V) : periodicBlockJacobi T B C (t, u) (t, v) = B u v := by
  simp [(fin_sub_one_ne_self (by omega) t).symm, (fin_add_one_ne_self (by omega) t).symm]

/-- For `3 ≤ T`, each subdiagonal `(t, t - 1)` block of `periodicBlockJacobi T B C` equals `C`. -/
theorem periodicBlockJacobi_apply_sub_one {T : ℕ} [NeZero T] (hT : 3 ≤ T) (B C : Matrix V V R)
    (t : Fin T) (u v : V) : periodicBlockJacobi T B C (t, u) (t - 1, v) = C u v := by
  simp [fin_sub_one_ne_self (by omega) t, fin_sub_one_ne_add_one hT t]

/-- For `3 ≤ T`, each superdiagonal `(t, t + 1)` block of `periodicBlockJacobi T B C` equals `C`. -/
theorem periodicBlockJacobi_apply_add_one {T : ℕ} [NeZero T] (hT : 3 ≤ T) (B C : Matrix V V R)
    (t : Fin T) (u v : V) : periodicBlockJacobi T B C (t, u) (t + 1, v) = C u v := by
  simp [fin_add_one_ne_self (by omega) t, (fin_sub_one_ne_add_one hT t).symm]

/-- For `3 ≤ T`, the lower-left corner block `(T - 1, 0)` of `periodicBlockJacobi T B C` is `C`. -/
theorem periodicBlockJacobi_apply_last_zero {T : ℕ} [NeZero T] (hT : 3 ≤ T) (B C : Matrix V V R)
    (u v : V) : periodicBlockJacobi T B C (⟨T - 1, Nat.sub_one_lt (NeZero.ne T)⟩, u) (0, v) =
      C u v := by rw [← fin_last_add_one (by omega), periodicBlockJacobi_apply_add_one hT]

/-- For `3 ≤ T`, the upper-right corner block `(0, T - 1)` of `periodicBlockJacobi T B C` is `C`. -/
theorem periodicBlockJacobi_apply_zero_last {T : ℕ} [NeZero T] (hT : 3 ≤ T) (B C : Matrix V V R)
    (u v : V) : periodicBlockJacobi T B C (0, u) (⟨T - 1, Nat.sub_one_lt (NeZero.ne T)⟩, v) =
      C u v := by
  rw [show (⟨T - 1, Nat.sub_one_lt (NeZero.ne T)⟩ : Fin T) = (0 : Fin T) - 1 from by
    rw [← fin_last_add_one (by omega), add_sub_cancel_right], periodicBlockJacobi_apply_sub_one hT]

/-- Off-tridiagonal periodic blocks `(t, p)` of `periodicBlockJacobi T B C` vanish. -/
theorem periodicBlockJacobi_apply_of_ne {T : ℕ} [NeZero T] (B C : Matrix V V R) {t p : Fin T}
    (hp0 : p ≠ t) (hpm : p ≠ t - 1) (hpp : p ≠ t + 1) (u v : V) :
    periodicBlockJacobi T B C (t, u) (p, v) = 0 := by simp [hp0, hpm, hpp]

/-- At `C = 0`, `periodicBlockJacobi T B 0` reduces to uncoupled diagonal blocks `B`. -/
theorem periodicBlockJacobi_zero_right (T : ℕ) [NeZero T] (B : Matrix V V R) :
    periodicBlockJacobi T B 0 = Matrix.of fun q r ↦ if r.1 = q.1 then B q.2 r.2 else 0 := by
  ext q r; simp

/-- At `C = 0`, `periodicBlockJacobi T B 0` is the `Equiv.prodComm` reindexing of
`Matrix.blockDiagonal (fun _ : Fin T ↦ B)`. -/
theorem periodicBlockJacobi_zero_right_eq_reindex_blockDiagonal (T : ℕ) [NeZero T]
    (B : Matrix V V R) : periodicBlockJacobi T B 0 =
      (Matrix.blockDiagonal fun _ : Fin T ↦ B).reindex
      (Equiv.prodComm V (Fin T)) (Equiv.prodComm V (Fin T)) := by
  ext ⟨t, u⟩ ⟨p, v⟩; simp [Matrix.blockDiagonal_apply, eq_comm]

/-- `periodicBlockJacobi T B C` coincides with the canonical block circulant matrix generated by
`(if k = 0 then B else 0) + (if k = 1 then C else 0) + (if k = -1 then C else 0)` on `Fin T`. -/
theorem periodicBlockJacobi_eq_blockCirculant {T : ℕ} [NeZero T] {V R : Type*} [AddCommMonoid R]
    (B C : Matrix V V R) :
    periodicBlockJacobi T B C =
      Matrix.blockCirculant (fun k : Fin T ↦
        (if k = 0 then B else 0) + (if k = 1 then C else 0) + (if k = -1 then C else 0)) := by
  ext ⟨t, u⟩ ⟨p, v⟩
  rw [periodicBlockJacobi_apply, Matrix.blockCirculant_apply]
  have h0 : (p = t) ↔ (t - p = 0) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ (sub_eq_zero.mp h).symm⟩
  have h1 : (p = t - 1) ↔ (t - p = 1) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by rw [← sub_sub_cancel t p, h]⟩
  have h2 : (p = t + 1) ↔ (t - p = -1) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by rw [← sub_sub_cancel t p, h, sub_neg_eq_add]⟩
  simp only [Matrix.add_apply, h0, h1, h2]
  split_ifs <;> simp

end PeriodicBlockJacobi

/-- If `B` and `C` are symmetric, then `periodicBlockJacobi T B C` is symmetric. -/
theorem isSymm_periodicBlockJacobi {V R : Type*} [AddCommMonoid R] {T : ℕ} [NeZero T]
    {B C : Matrix V V R} (hB : B.IsSymm) (hC : C.IsSymm) : (periodicBlockJacobi T B C).IsSymm := by
  ext ⟨t, u⟩ ⟨p, v⟩
  have h1 : (t = p - 1) ↔ (p = t + 1) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  have h2 : (t = p + 1) ↔ (p = t - 1) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp only [Matrix.transpose_apply, periodicBlockJacobi_apply, hB.apply v u, hC.apply v u,
    eq_comm (a := t) (b := p), h1, h2]; ac_rfl

/-- If `B` and `C` are Hermitian, then `periodicBlockJacobi T B C` is Hermitian. -/
theorem isHermitian_periodicBlockJacobi {V R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    {T : ℕ} [NeZero T] {B C : Matrix V V R} (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (periodicBlockJacobi T B C).IsHermitian := by
  ext ⟨t, u⟩ ⟨p, v⟩
  have hBvu : star (B v u) = B u v := by simpa [Matrix.conjTranspose_apply] using congr_fun₂ hB u v
  have hCvu : star (C v u) = C u v := by simpa [Matrix.conjTranspose_apply] using congr_fun₂ hC u v
  have h1 : (t = p - 1) ↔ (p = t + 1) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  have h2 : (t = p + 1) ↔ (p = t - 1) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp only [Matrix.conjTranspose_apply, periodicBlockJacobi_apply, star_add, apply_ite star,
    star_zero, hBvu, hCvu, eq_comm (a := t) (b := p), h1, h2]; ac_rfl

/-- Periodic three-term block recurrence for `periodicBlockJacobi T B C *ᵥ ψ`. -/
theorem periodicBlockJacobi_mulVec_apply {V R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    (T : ℕ) [NeZero T] (B C : Matrix V V R) (ψ : Fin T × V → R) (j : Fin T) (u : V) :
    (periodicBlockJacobi T B C *ᵥ ψ) (j, u) =
      (C *ᵥ fun v ↦ ψ (j - 1, v)) u + (B *ᵥ fun v ↦ ψ (j, v)) u +
        (C *ᵥ fun v ↦ ψ (j + 1, v)) u := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, periodicBlockJacobi_apply]
  have hdistrib (p : Fin T) : ∑ v : V, ((if p = j then B u v else 0) +
      (if p = j - 1 then C u v else 0) + (if p = j + 1 then C u v else 0)) * ψ (p, v) =
      (if p = j then ∑ v : V, B u v * ψ (p, v) else 0) +
        (if p = j - 1 then ∑ v : V, C u v * ψ (p, v) else 0) +
        (if p = j + 1 then ∑ v : V, C u v * ψ (p, v) else 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1 <;> [congr 1; skip] <;> split_ifs <;> simp
  simp_rw [hdistrib]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ac_rfl

/-- At zero frequency `k = 0`, `jacobiFiber T B C 0` equals `B + 2 • C`. -/
theorem jacobiFiber_zero {V : Type*} (T : ℕ) [NeZero T] (B C : Matrix V V ℝ) :
    jacobiFiber T B C 0 = B + (2 : ℝ) • C := by simp [jacobiFiber_def]

/-- If `B` and `C` are symmetric, then `jacobiFiber T B C k` is symmetric. -/
theorem isSymm_jacobiFiber {V : Type*} {T : ℕ} {B C : Matrix V V ℝ} (hB : B.IsSymm)
    (hC : C.IsSymm) (k : Fin T) : (jacobiFiber T B C k).IsSymm := hB.add (hC.smul _)

/-- If `B` and `C` are Hermitian, then `jacobiFiber T B C k` is Hermitian. -/
theorem isHermitian_jacobiFiber {V : Type*} {T : ℕ} {B C : Matrix V V ℝ} (hB : B.IsHermitian)
    (hC : C.IsHermitian) (k : Fin T) : (jacobiFiber T B C k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_jacobiFiber hB hC k)

/-! ### 2. Multilayer Temporal Networks and Normalized Supra-Laplacian -/

/-- The identically zero inter-layer coupling satisfies `IsOrdinalCoupling`. -/
theorem isOrdinalCoupling_zero {T : ℕ} {V : Type*} :
    IsOrdinalCoupling (0 : Fin T → Fin T → V → ℝ) := fun _ _ _ _ ↦ rfl

/-- When `ω` is symmetric (`ω t p i = ω p t i`), `supraAdjMatrix G ω` is symmetric. -/
theorem isSymm_supraAdjMatrix {T : ℕ} {V : Type*} [DecidableEq V] (G : Fin T → SimpleGraph V)
    [∀ t, DecidableRel (G t).Adj] {ω : Fin T → Fin T → V → ℝ} (hω : ∀ t p i, ω t p i = ω p t i) :
    (supraAdjMatrix G ω).IsSymm := by
  ext ⟨t, u⟩ ⟨p, v⟩; simp only [Matrix.transpose_apply]
  rcases eq_or_ne t p with rfl | htp
  · simp [(G t).adj_comm]
  · rw [supraAdjMatrix_apply_diff_layer G ω htp.symm v u,
    supraAdjMatrix_apply_diff_layer G ω htp u v]
    rcases eq_or_ne u v with rfl | huv
    · simp [hω t p u]
    · simp [huv, huv.symm]

/-- When `ω` is symmetric (`ω t p i = ω p t i`), `supraAdjMatrix G ω` is Hermitian. -/
theorem isHermitian_supraAdjMatrix {T : ℕ} {V : Type*} [DecidableEq V]
    (G : Fin T → SimpleGraph V) [∀ t, DecidableRel (G t).Adj] {ω : Fin T → Fin T → V → ℝ}
    (hω : ∀ t p i, ω t p i = ω p t i) : (supraAdjMatrix G ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_supraAdjMatrix G hω)

section SupraDegAndLaplacian

variable {T : ℕ} {V : Type*} [Fintype V] (G : Fin T → SimpleGraph V)
  [∀ t, DecidableRel (G t).Adj]

/-- Summing row `(t, i)` of `supraAdjMatrix G ω` over `Fin T × V` yields `supraDeg G ω t i`. -/
theorem sum_supraAdjMatrix_eq_supraDeg [DecidableEq V] (ω : Fin T → Fin T → V → ℝ) (t : Fin T)
    (i : V) : ∑ q : Fin T × V, supraAdjMatrix G ω (t, i) q = supraDeg G ω t i := by
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), supraDeg_def]
  congr 1
  · simp [(G t).degree_eq_sum_if_adj]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp_rw [supraAdjMatrix_apply_diff_layer G ω (Finset.ne_of_mem_erase hp).symm]
    simp [Matrix.diagonal]

/-- If `G t` is connected on a nontrivial vertex type and `∀ p ≠ t, 0 ≤ ω t p i`, then
`0 < supraDeg G ω t i`. -/
theorem supraDeg_pos [Nontrivial V] {ω : Fin T → Fin T → V → ℝ} {t : Fin T} {i : V}
    (hconn : (G t).Connected) (hω : ∀ p, p ≠ t → 0 ≤ ω t p i) : 0 < supraDeg G ω t i := by
  rw [supraDeg_def]
  have hdeg : (0 : ℝ) < (G t).degree i :=
    Nat.cast_pos.mpr (hconn.preconnected.degree_pos_of_nontrivial i)
  have hsum : 0 ≤ ∑ p ∈ Finset.univ.erase t, ω t p i :=
    Finset.sum_nonneg fun p hp ↦ hω p (Finset.ne_of_mem_erase hp)
  linarith

/-- Under `IsOrdinalCoupling ω`, `supraDeg G ω t i` equals `(G t).degree i` plus the `t - 1` and
`t + 1` neighbour coupling weights when those neighbours lie in `0, …, T - 1`. -/
theorem supraDeg_eq_of_isOrdinalCoupling [NeZero T] {ω : Fin T → Fin T → V → ℝ}
    (hω : IsOrdinalCoupling ω) (t : Fin T) (i : V) :
    supraDeg G ω t i = (G t).degree i + (if 0 < (t : ℕ) then ω t (t - 1) i else 0) +
      (if (t : ℕ) + 1 < T then ω t (t + 1) i else 0) := by
  have hm_iff (p : Fin T) : (p : ℕ) + 1 = (t : ℕ) ↔ 0 < (t : ℕ) ∧ p = t - 1 :=
    ⟨fun h ↦ ⟨by omega, Fin.ext (by rw [fin_val_sub_one (by omega)]; omega)⟩,
      fun ⟨ht0, h⟩ ↦ h ▸ by rw [fin_val_sub_one ht0]; omega⟩
  have hp_iff (p : Fin T) : (t : ℕ) + 1 = (p : ℕ) ↔ (t : ℕ) + 1 < T ∧ p = t + 1 :=
    ⟨fun h ↦ ⟨by omega, Fin.ext (by rw [fin_val_add_one (by omega)]; omega)⟩,
      fun ⟨htT, h⟩ ↦ h ▸ (fin_val_add_one htT).symm⟩
  have herase : ∑ p ∈ Finset.univ.erase t, ω t p i = ∑ p : Fin T, if p = t then 0 else ω t p i := by
    rw [← Finset.add_sum_erase _ (fun p ↦ if p = t then 0 else ω t p i) (Finset.mem_univ t)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [Finset.ne_of_mem_erase hp]
  have hterm (p : Fin T) : (if p = t then 0 else ω t p i) =
      (if 0 < (t : ℕ) ∧ p = t - 1 then ω t (t - 1) i else 0) +
        (if (t : ℕ) + 1 < T ∧ p = t + 1 then ω t (t + 1) i else 0) := by
    by_cases hpt : p = t
    · subst hpt
      have h1 : ¬(0 < (p : ℕ) ∧ p = p - 1) :=
        fun ⟨_, h⟩ ↦ fin_sub_one_ne_self (by omega) p h.symm
      have h2 : ¬((p : ℕ) + 1 < T ∧ p = p + 1) :=
        fun ⟨_, h⟩ ↦ fin_add_one_ne_self (by omega) p h.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hpt h).elim)]
      by_cases h1 : (p : ℕ) + 1 = (t : ℕ)
      · rcases (hm_iff p).mp h1 with ⟨ht0, rfl⟩
        have hnot : ¬((t : ℕ) + 1 < T ∧ t - 1 = t + 1) := fun h ↦ by
          have := (hp_iff (t - 1)).mpr h; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨ht0, rfl⟩).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero]
      · by_cases h2 : (t : ℕ) + 1 = (p : ℕ)
        · rcases (hp_iff p).mp h2 with ⟨htT, rfl⟩
          have hnot : ¬(0 < (t : ℕ) ∧ t + 1 = t - 1) := fun h ↦ by
            have := (hm_iff (t + 1)).mpr h; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨htT, rfl⟩).elim), zero_add]
        · have hnot1 : ¬(0 < (t : ℕ) ∧ p = t - 1) := fun h ↦ h1 ((hm_iff p).mpr h)
          have hnot2 : ¬((t : ℕ) + 1 < T ∧ p = t + 1) := fun h ↦ h2 ((hp_iff p).mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim),
            congrFun (hω t p h2 h1) i, Pi.zero_apply, add_zero]
  rw [supraDeg_def, add_assoc, herase]; simp_rw [hterm, Finset.sum_add_distrib]
  congr 1; congr 1
  · by_cases ht0 : 0 < (t : ℕ) <;>
      simp only [ht0, true_and, false_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero]
  · by_cases htT : (t : ℕ) + 1 < T <;>
      simp only [htT, true_and, false_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero]

/-- At any interior layer (`0 < (t : ℕ)` and `(t : ℕ) + 1 < T`), `IsOrdinalCoupling` gives
`supraDeg G ω t i = (G t).degree i + ω t (t - 1) i + ω t (t + 1) i`. -/
theorem supraDeg_eq_of_interior [NeZero T] {ω : Fin T → Fin T → V → ℝ}
    (hω : IsOrdinalCoupling ω) {t : Fin T} (ht0 : 0 < (t : ℕ)) (htT : (t : ℕ) + 1 < T) (i : V) :
    supraDeg G ω t i = (G t).degree i + ω t (t - 1) i + ω t (t + 1) i := by
  rw [supraDeg_eq_of_isOrdinalCoupling G hω t i]; simp only [ht0, htT, ↓reduceIte]

variable [DecidableEq V]

/-- When `ω` is symmetric (`ω t p i = ω p t i`), `supraNormLapMatrix G ω` is symmetric. -/
theorem isSymm_supraNormLapMatrix {ω : Fin T → Fin T → V → ℝ}
    (hω : ∀ t p i, ω t p i = ω p t i) : (supraNormLapMatrix G ω).IsSymm := by
  have hD : (supraDegMatrix G ω).IsSymm := Matrix.isSymm_diagonal _
  have hS : (invSqrtSupraDegMatrix G ω).IsSymm := Matrix.isSymm_diagonal _
  rw [Matrix.IsSymm, supraNormLapMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_sub, hS.eq, hD.eq, (isSymm_supraAdjMatrix G hω).eq, Matrix.mul_assoc]

/-- When `ω` is symmetric (`ω t p i = ω p t i`), `supraNormLapMatrix G ω` is Hermitian. -/
theorem isHermitian_supraNormLapMatrix {ω : Fin T → Fin T → V → ℝ}
    (hω : ∀ t p i, ω t p i = ω p t i) : (supraNormLapMatrix G ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_supraNormLapMatrix G hω)

/-- Whenever all multilayer degrees are positive, `supraNormLapMatrix G ω` equals
`1 - 𝒟^{-1/2} 𝒜 𝒟^{-1/2}`. -/
theorem supraNormLapMatrix_eq_one_sub {ω : Fin T → Fin T → V → ℝ}
    (hpos : ∀ t i, 0 < supraDeg G ω t i) : supraNormLapMatrix G ω =
      1 - invSqrtSupraDegMatrix G ω * supraAdjMatrix G ω * invSqrtSupraDegMatrix G ω := by
  rw [supraNormLapMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
  congr 1; exact invSqrtDiag_mul_diag_mul_invSqrtDiag fun ⟨t, i⟩ ↦ hpos t i

private lemma dotProduct_diag_rowSum_sub_symm {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ) (hM : M.IsSymm) (x : Q → ℝ) :
    dotProduct x ((Matrix.diagonal (fun q ↦ ∑ r : Q, M q r) - M) *ᵥ x) =
      2⁻¹ * ∑ q : Q, ∑ r : Q, M q r * (x q - x r) ^ 2 := by
  have hswap : ∑ q : Q, ∑ r : Q, M q r * x r ^ 2 = ∑ q : Q, ∑ r : Q, M q r * x q ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hM.apply q r]
  have hexp : ∑ q : Q, ∑ r : Q, M q r * (x q - x r) ^ 2 =
      2 * (∑ q : Q, ∑ r : Q, M q r * x q ^ 2) - 2 * ∑ q : Q, ∑ r : Q, x q * M q r * x r := by
    have h1 : ∑ q : Q, ∑ r : Q, M q r * (x q - x r) ^ 2 = (∑ q : Q, ∑ r : Q, M q r * x q ^ 2) -
        2 * (∑ q : Q, ∑ r : Q, x q * M q r * x r) + ∑ q : Q, ∑ r : Q, M q r * x r ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hswap]; ring
  have hdiag : ∑ q : Q, ∑ r : Q, M q r * x q ^ 2 =
      dotProduct x (Matrix.diagonal (fun q ↦ ∑ r : Q, M q r) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, ← Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hoff : ∑ q : Q, ∑ r : Q, x q * M q r * x r = dotProduct x (M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hexp, hdiag, hoff]; ring

/-- Pairwise-difference quadratic-form identity for `supraNormLapMatrix G ω` when `ω` is
symmetric. -/
theorem dotProduct_supraNormLapMatrix_mulVec {ω : Fin T → Fin T → V → ℝ}
    (hω : ∀ t p i, ω t p i = ω p t i) (y : Fin T × V → ℝ) :
    dotProduct y (supraNormLapMatrix G ω *ᵥ y) =
      2⁻¹ * ∑ q : Fin T × V, ∑ r : Fin T × V, supraAdjMatrix G ω q r *
        (y q / Real.sqrt (supraDeg G ω q.1 q.2) - y r / Real.sqrt (supraDeg G ω r.1 r.2)) ^ 2 := by
  have hS : (invSqrtSupraDegMatrix G ω).IsSymm := Matrix.isSymm_diagonal _
  have hD : supraDegMatrix G ω = Matrix.diagonal fun q ↦ ∑ r, supraAdjMatrix G ω q r := by
    ext ⟨t, u⟩ ⟨p, v⟩; rcases eq_or_ne (t, u) (p, v) with h | h
    · cases h; simp [(sum_supraAdjMatrix_eq_supraDeg G ω t u).symm]
    · simp [h]
  rw [supraNormLapMatrix_def, dotProduct_symm_mul_mul hS, hD,
    dotProduct_diag_rowSum_sub_symm (supraAdjMatrix G ω) (isSymm_supraAdjMatrix G hω)]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [invSqrtSupraDegMatrix_mulVec_apply, div_eq_inv_mul]

/-- When `ω` is symmetric and nonnegative, `supraNormLapMatrix G ω` is positive semidefinite. -/
theorem posSemidef_supraNormLapMatrix {ω : Fin T → Fin T → V → ℝ}
    (hω_symm : ∀ t p i, ω t p i = ω p t i) (hω_nonneg : ∀ t p i, 0 ≤ ω t p i) :
    (supraNormLapMatrix G ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_supraNormLapMatrix G hω_symm) fun y ↦ ?_
  rw [star_trivial, dotProduct_supraNormLapMatrix_mulVec G hω_symm y]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ⟨t, u⟩ _ ↦
    Finset.sum_nonneg fun ⟨p, v⟩ _ ↦ mul_nonneg ?_ (sq_nonneg _))
  rcases eq_or_ne t p with rfl | htp
  · simp only [supraAdjMatrix_apply_same_layer, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  · rw [supraAdjMatrix_apply_diff_layer G ω htp]
    rcases eq_or_ne u v with rfl | huv
    · simpa using hω_nonneg t p u
    · simp [huv]

end SupraDegAndLaplacian

/-! ### 3. Uncoupled Supra-Laplacian `ℒ⁰` and `T`-Dimensional Zero Eigenspace -/

section UncoupledSupraLaplacian

variable {T : ℕ} {V : Type*} [DecidableEq V] (G : Fin T → SimpleGraph V)
  [∀ t, DecidableRel (G t).Adj]

/-- At `ω = 0`, `supraAdjMatrix G 0` has diagonal blocks `(G t).adjMatrix ℝ` and zero off-diagonal
blocks. -/
@[simp, grind =] theorem supraAdjMatrix_zero_apply (t p : Fin T) (u v : V) :
    supraAdjMatrix G 0 (t, u) (p, v) = if p = t then (G t).adjMatrix ℝ u v else 0 := by
  rcases eq_or_ne p t with rfl | hpt
  · simp
  · simp [supraAdjMatrix_apply_diff_layer G 0 hpt.symm, hpt]

/-- `supraAdjMatrix G 0` is the `Equiv.prodComm` reindexing of
`Matrix.blockDiagonal (fun t ↦ (G t).adjMatrix ℝ)`. -/
theorem supraAdjMatrix_zero_eq_reindex_blockDiagonal : supraAdjMatrix G 0 =
    (Matrix.blockDiagonal fun t ↦ (G t).adjMatrix ℝ).reindex
      (Equiv.prodComm V (Fin T)) (Equiv.prodComm V (Fin T)) := by
  ext ⟨t, u⟩ ⟨p, v⟩; rw [supraAdjMatrix_zero_apply]
  simp only [Matrix.reindex_apply, Equiv.prodComm_symm, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, eq_comm]

variable [Fintype V]

/-- At `ω = 0`, `supraNormLapMatrix G 0` has diagonal blocks `(G t).normLapMatrix` and zero
off-diagonal blocks. -/
@[simp, grind =] theorem supraNormLapMatrix_zero_apply (t p : Fin T) (u v : V) :
    supraNormLapMatrix G 0 (t, u) (p, v) = if p = t then (G t).normLapMatrix u v else 0 := by
  rw [supraNormLapMatrix_def, diag_mul_mul_diag _ _ _
    (fun _ _ h ↦ invSqrtSupraDegMatrix_apply_of_ne G 0 h)
    (fun _ _ h ↦ invSqrtSupraDegMatrix_apply_of_ne G 0 h)]
  rcases eq_or_ne p t with rfl | hpt
  · rw [(G p).normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul,
      diag_mul_mul_diag _ _ _ (fun _ _ h ↦ (G p).invSqrtDegMatrix_apply_of_ne h)
        (fun _ _ h ↦ (G p).invSqrtDegMatrix_apply_of_ne h)]
    rcases eq_or_ne u v with rfl | huv <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, *]
  · have hne : (t, u) ≠ (p, v) := fun h ↦ hpt (congrArg Prod.fst h).symm
    simp [hpt, supraDegMatrix_apply_of_ne G 0 hne]

/-- `supraNormLapMatrix G 0` is the `Equiv.prodComm` reindexing of
`Matrix.blockDiagonal (fun t ↦ (G t).normLapMatrix)`. -/
theorem supraNormLapMatrix_zero_eq_reindex_blockDiagonal : supraNormLapMatrix G 0 =
    (Matrix.blockDiagonal fun t ↦ (G t).normLapMatrix).reindex
      (Equiv.prodComm V (Fin T)) (Equiv.prodComm V (Fin T)) := by
  ext ⟨t, u⟩ ⟨p, v⟩; rw [supraNormLapMatrix_zero_apply]
  simp only [Matrix.reindex_apply, Equiv.prodComm_symm, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, eq_comm]

/-- Layerwise action of `supraNormLapMatrix G 0` on any vector `v : Fin T × V → ℝ`. -/
theorem supraNormLapMatrix_zero_mulVec_apply (v : Fin T × V → ℝ) (t : Fin T) (u : V) :
    (supraNormLapMatrix G 0 *ᵥ v) (t, u) = ((G t).normLapMatrix *ᵥ fun w ↦ v (t, w)) u := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hrest : ∑ p ∈ Finset.univ.erase t, ∑ w : V,
      supraNormLapMatrix G 0 (t, u) (p, w) * v (p, w) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun w _ ↦ by simp [Finset.ne_of_mem_erase hp]
  rw [hrest, add_zero]; simp [Matrix.mulVec, dotProduct]

end UncoupledSupraLaplacian

section SingleLayerAndUncoupledKernel

variable {V : Type*} [Fintype V]

/-- Every vertex of a connected simple graph on a nontrivial vertex type has positive degree. -/
theorem degree_pos_of_connected [Nontrivial V] {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    (hconn : G₀.Connected) (u : V) : 0 < G₀.degree u :=
  hconn.preconnected.degree_pos_of_nontrivial u

variable [DecidableEq V]

/-- On a connected simple graph over a nontrivial vertex type, `G₀.sqrtDegMatrix *ᵥ 1 ≠ 0`. -/
theorem sqrtDegMatrix_mulVec_one_ne_zero_of_connected [Nontrivial V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] (hconn : G₀.Connected) : G₀.sqrtDegMatrix *ᵥ 1 ≠ 0 := by
  intro hzero; let u₀ : V := hconn.nonempty.some
  have hu₀ := congrFun hzero u₀
  rw [G₀.sqrtDegMatrix_mulVec_apply, Pi.one_apply, mul_one, Pi.zero_apply] at hu₀
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hconn u₀))).ne' hu₀

/-- On a connected simple graph over a nontrivial vertex type, `G₀.normLapMatrix *ᵥ y = 0` iff `y`
is a scalar multiple of `G₀.sqrtDegMatrix *ᵥ 1`. -/
theorem normLapMatrix_mulVec_eq_zero_iff_of_connected [Nontrivial V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] (hconn : G₀.Connected) (y : V → ℝ) :
    G₀.normLapMatrix *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • (G₀.sqrtDegMatrix *ᵥ 1) := by
  constructor
  · intro hy; rw [G₀.normLapMatrix_mulVec_eq_zero_iff] at hy
    have hreach (u v : V) (h : G₀.Reachable u v) :
        y u / Real.sqrt (G₀.degree u) = y v / Real.sqrt (G₀.degree v) := by
      obtain ⟨w⟩ := h; induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hy _ _ hadj).trans ih
    let u₀ : V := hconn.nonempty.some
    refine ⟨y u₀ / Real.sqrt (G₀.degree u₀), ?_⟩; ext v
    have hpos : (0 : ℝ) < Real.sqrt (G₀.degree v) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hconn v))
    rw [Pi.smul_apply, G₀.sqrtDegMatrix_mulVec_apply, Pi.one_apply, mul_one, smul_eq_mul,
      ← hreach v u₀ (hconn v u₀), div_mul_cancel₀ _ hpos.ne']
  · rintro ⟨c, rfl⟩
    have hvec : G₀.sqrtDegMatrix *ᵥ (1 : V → ℝ) = fun v ↦ Real.sqrt (G₀.degree v) := by ext v; simp
    rw [Matrix.mulVec_smul, hvec, G₀.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero]

/-- On a connected simple graph over a nontrivial vertex type, the kernel of `G₀.normLapMatrix`
has real dimension `1`. -/
theorem finrank_ker_normLapMatrix_of_connected [Nontrivial V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] (hconn : G₀.Connected) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G₀.normLapMatrix)) = 1 := by
  have hker : LinearMap.ker (Matrix.toLin' G₀.normLapMatrix) =
      Submodule.span ℝ {G₀.sqrtDegMatrix *ᵥ 1} := by
    ext y; rw [LinearMap.mem_ker, Matrix.toLin'_apply,
      normLapMatrix_mulVec_eq_zero_iff_of_connected hconn, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [hker]; exact finrank_span_singleton (sqrtDegMatrix_mulVec_one_ne_zero_of_connected hconn)

variable {T : ℕ} (G : Fin T → SimpleGraph V) [∀ t, DecidableRel (G t).Adj]

/-- Each zero-padded layer vector `layerZeroVec G t` lies in `ker (supraNormLapMatrix G 0)`. -/
@[simp] theorem supraNormLapMatrix_zero_mulVec_layerZeroVec (t : Fin T) :
    supraNormLapMatrix G 0 *ᵥ layerZeroVec G t = 0 := by
  ext ⟨p, u⟩; rw [supraNormLapMatrix_zero_mulVec_apply, Pi.zero_apply]
  rcases eq_or_ne p t with rfl | hpt
  · have hslice : (fun w ↦ layerZeroVec G p (p, w)) = fun w ↦ Real.sqrt ((G p).degree w) := by
      ext w; simp
    rw [hslice, (G p).normLapMatrix_mulVec_sqrtDeg_eq_zero, Pi.zero_apply]
  · have hslice : (fun w ↦ layerZeroVec G t (p, w)) = 0 := by
      ext w; exact layerZeroVec_apply_of_ne G t hpt w
    rw [hslice, Matrix.mulVec_zero, Pi.zero_apply]

/-- Distinct layer vectors `layerZeroVec G s` and `layerZeroVec G t` (`s ≠ t`) are orthogonal. -/
theorem dotProduct_layerZeroVec_of_ne {s t : Fin T} (hst : s ≠ t) :
    dotProduct (layerZeroVec G s) (layerZeroVec G t) = 0 := by
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  rcases eq_or_ne p s with rfl | hps
  · rw [layerZeroVec_apply_of_ne G t hst u, mul_zero]
  · rw [layerZeroVec_apply_of_ne G s hps u, zero_mul]

/-- Squared Euclidean norm of `layerZeroVec G t`: `V^t ⬝ᵥ V^t = ∑ u, deg_{G t}(u)`. -/
theorem dotProduct_layerZeroVec_self (t : Fin T) :
    dotProduct (layerZeroVec G t) (layerZeroVec G t) = ∑ u : V, ((G t).degree u : ℝ) := by
  rw [dotProduct, Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hrest : ∑ p ∈ Finset.univ.erase t, ∑ u : V,
      layerZeroVec G t (p, u) * layerZeroVec G t (p, u) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun u _ ↦ by
      rw [layerZeroVec_apply_of_ne G t (Finset.ne_of_mem_erase hp) u, mul_zero]
  rw [hrest, add_zero]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [layerZeroVec_apply_same, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- If layer `G t` is connected on a nontrivial vertex type, `layerZeroVec G t ≠ 0`. -/
theorem layerZeroVec_ne_zero [Nontrivial V] {t : Fin T} (ht : (G t).Connected) :
    layerZeroVec G t ≠ 0 := by
  intro hzero; apply sqrtDegMatrix_mulVec_one_ne_zero_of_connected ht; ext u
  simpa [layerZeroVec_def] using congrFun hzero (t, u)

private lemma sum_smul_layerZeroVec_apply (α : Fin T → ℝ) (t : Fin T) (u : V) :
    (∑ s : Fin T, α s • layerZeroVec G s) (t, u) = α t * Real.sqrt ((G t).degree u) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hrest : ∑ s ∈ Finset.univ.erase t, α s * layerZeroVec G s (t, u) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [layerZeroVec_apply_of_ne G s (Finset.ne_of_mem_erase hs).symm u, mul_zero]
  rw [hrest, add_zero, layerZeroVec_apply_same]

/-- When all time layers are connected on a nontrivial vertex type, `layerZeroVec G` is linearly
independent over `ℝ`. -/
theorem linearIndependent_layerZeroVec [Nontrivial V] (hconn : ∀ t, (G t).Connected) :
    LinearIndependent ℝ (layerZeroVec G) := by
  rw [Fintype.linearIndependent_iff]; intro α hα t
  let u₀ : V := (hconn t).nonempty.some
  have eval_t := congrFun hα (t, u₀)
  rw [sum_smul_layerZeroVec_apply, Pi.zero_apply] at eval_t
  have hpos : (0 : ℝ) < Real.sqrt ((G t).degree u₀) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected (hconn t) u₀))
  exact (mul_eq_zero.mp eval_t).resolve_right hpos.ne'

/-- When all time layers are connected on a nontrivial vertex type,
`supraNormLapMatrix G 0 *ᵥ v = 0` iff `v = ∑ t, α t • layerZeroVec G t` for some `α : Fin T → ℝ`. -/
theorem supraNormLapMatrix_zero_mulVec_eq_zero_iff [Nontrivial V] (hconn : ∀ t, (G t).Connected)
    (v : Fin T × V → ℝ) : supraNormLapMatrix G 0 *ᵥ v = 0 ↔
      ∃ α : Fin T → ℝ, v = ∑ t : Fin T, α t • layerZeroVec G t := by
  constructor
  · intro hv
    have hlayer : ∀ t : Fin T, ∃ c : ℝ, (fun u ↦ v (t, u)) = c • ((G t).sqrtDegMatrix *ᵥ 1) := by
      intro t; rw [← normLapMatrix_mulVec_eq_zero_iff_of_connected (hconn t)]; ext u
      simpa [supraNormLapMatrix_zero_mulVec_apply] using congrFun hv (t, u)
    choose α hα using hlayer; refine ⟨α, ?_⟩; ext ⟨t, u⟩
    rw [sum_smul_layerZeroVec_apply]
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hα t) u
  · rintro ⟨α, rfl⟩; rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [Matrix.mulVec_smul, supraNormLapMatrix_zero_mulVec_layerZeroVec, smul_zero]

/-- When all time layers are connected on a nontrivial vertex type, the kernel of
`supraNormLapMatrix G 0` has real dimension `T`. -/
theorem finrank_ker_supraNormLapMatrix_zero [Nontrivial V] (hconn : ∀ t, (G t).Connected) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (supraNormLapMatrix G 0))) = T := by
  have hker : LinearMap.ker (Matrix.toLin' (supraNormLapMatrix G 0)) =
      Submodule.span ℝ (Set.range (layerZeroVec G)) := by
    ext v; rw [LinearMap.mem_ker, Matrix.toLin'_apply,
      supraNormLapMatrix_zero_mulVec_eq_zero_iff G hconn, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩
  rw [hker, finrank_span_eq_card (linearIndependent_layerZeroVec G hconn), Fintype.card_fin]

end SingleLayerAndUncoupledKernel

/-! ### 4. Periodic Constant Block Jacobi Supra-Laplacian -/

section ConstantBlockJacobi

section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For `3 ≤ T`, `supraAdjMatrix (fun _ ↦ G) (periodicConstCoupling T ω)` equals
`constBlockJacobiSupraAdj G T ω`. -/
theorem supraAdjMatrix_periodicConstCoupling {T : ℕ} [NeZero T] (hT : 3 ≤ T) (ω : ℝ) :
    supraAdjMatrix (fun _ : Fin T ↦ G) (periodicConstCoupling T ω) =
      constBlockJacobiSupraAdj G T ω := by
  have hadj : constBlockJacobiSupraAdj G T ω =
      periodicBlockJacobi T (G.adjMatrix ℝ) (Matrix.diagonal fun _ : V ↦ ω) := rfl
  ext ⟨t, u⟩ ⟨p, v⟩; rw [hadj]
  rcases eq_or_ne t p with rfl | htp
  · rw [supraAdjMatrix_apply_same_layer, periodicBlockJacobi_apply_self hT]
  · rw [supraAdjMatrix_apply_diff_layer _ _ htp]
    by_cases hpm : p = t - 1
    · subst hpm; rw [periodicBlockJacobi_apply_sub_one hT]
      rcases eq_or_ne u v with rfl | huv <;> simp [htp.symm, *]
    · by_cases hpp : p = t + 1
      · subst hpp; rw [periodicBlockJacobi_apply_add_one hT]
        rcases eq_or_ne u v with rfl | huv <;> simp [htp.symm, *]
      · rw [periodicBlockJacobi_apply_of_ne _ _ htp.symm hpm hpp]
        rcases eq_or_ne u v with rfl | huv
        · simp [htp.symm, hpm, hpp]
        · simp [huv]

end

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For `0 ≤ ω`, every perturbed degree `perturbedDeg G ω i` is nonnegative. -/
theorem perturbedDeg_nonneg {ω : ℝ} (hω : 0 ≤ ω) (i : V) : 0 ≤ perturbedDeg G ω i := by
  change 0 ≤ (G.degree i : ℝ) + 2 * ω; positivity

/-- For `0 < ω`, every perturbed degree `perturbedDeg G ω i` is strictly positive. -/
theorem perturbedDeg_pos_of_pos {ω : ℝ} (hω : 0 < ω) (i : V) : 0 < perturbedDeg G ω i := by
  change 0 < (G.degree i : ℝ) + 2 * ω; positivity

/-- For `3 ≤ T`, every layer of `fun _ ↦ G` under `periodicConstCoupling T ω` has multilayer degree
`perturbedDeg G ω i = d_i + 2ω`. -/
theorem supraDeg_periodicConstCoupling {T : ℕ} [NeZero T] (hT : 3 ≤ T) (ω : ℝ) (t : Fin T)
    (i : V) : supraDeg (fun _ : Fin T ↦ G) (periodicConstCoupling T ω) t i =
      perturbedDeg G ω i := by
  rw [supraDeg_def]; change (G.degree i : ℝ) + _ = (G.degree i : ℝ) + 2 * ω; congr 1
  have h1ne : t - 1 ≠ t := fin_sub_one_ne_self (by omega) t
  have h2ne : t + 1 ≠ t := fin_add_one_ne_self (by omega) t
  have h12ne : t - 1 ≠ t + 1 := fin_sub_one_ne_add_one hT t
  have hmem1 : t - 1 ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨h1ne, Finset.mem_univ _⟩
  have hmem2 : t + 1 ∈ (Finset.univ.erase t).erase (t - 1) :=
    Finset.mem_erase.mpr ⟨h12ne.symm, Finset.mem_erase.mpr ⟨h2ne, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
  have hrest : ∑ p ∈ ((Finset.univ.erase t).erase (t - 1)).erase (t + 1),
      periodicConstCoupling T ω t p i = 0 := Finset.sum_eq_zero fun p hp ↦ by
    simp [(Finset.mem_erase.mp hp).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1]
  rw [hrest, add_zero]
  simp only [periodicConstCoupling_apply, ne_eq, h1ne, h2ne, not_false_eq_true, true_and, true_or,
    or_true, ↓reduceIte]; ring

variable [DecidableEq V]

/-- At `ω = 0`, `sqrtPerturbedDegMatrix G 0` coincides with `G.sqrtDegMatrix`. -/
@[simp] theorem sqrtPerturbedDegMatrix_zero : sqrtPerturbedDegMatrix G 0 = G.sqrtDegMatrix := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- At `ω = 0`, `invSqrtPerturbedDegMatrix G 0` coincides with `G.invSqrtDegMatrix`. -/
@[simp] theorem invSqrtPerturbedDegMatrix_zero :
    invSqrtPerturbedDegMatrix G 0 = G.invSqrtDegMatrix := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- When all perturbed degrees are positive, `jacobiDiagBlock G ω` equals
`1 - (D + 2ω I)^{-1/2} A (D + 2ω I)^{-1/2}`. -/
theorem jacobiDiagBlock_eq_one_sub {ω : ℝ} (hpos : ∀ i, 0 < perturbedDeg G ω i) :
    jacobiDiagBlock G ω =
      1 - invSqrtPerturbedDegMatrix G ω * G.adjMatrix ℝ * invSqrtPerturbedDegMatrix G ω := by
  rw [jacobiDiagBlock_def, Matrix.mul_sub, Matrix.sub_mul]
  congr 1; exact invSqrtDiag_mul_diag_mul_invSqrtDiag hpos

/-- At `ω = 0`, `jacobiDiagBlock G 0` coincides with `G.normLapMatrix`. -/
@[simp] theorem jacobiDiagBlock_zero : jacobiDiagBlock G 0 = G.normLapMatrix := by
  have hlap : Matrix.diagonal (perturbedDeg G 0) - G.adjMatrix ℝ = G.lapMatrix ℝ := by
    ext u v; rcases eq_or_ne u v with rfl | huv <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, *]
  rw [jacobiDiagBlock_def, invSqrtPerturbedDegMatrix_zero, hlap,
    ← G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul]

/-- At `ω = 0`, `jacobiOffDiagBlock G 0` vanishes. -/
@[simp] theorem jacobiOffDiagBlock_zero : jacobiOffDiagBlock G 0 = 0 := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- At `ω = 0`, `constBlockJacobiSupraLap G T 0 = supraNormLapMatrix (fun _ ↦ G) 0`. -/
theorem constBlockJacobiSupraLap_zero (T : ℕ) [NeZero T] :
    constBlockJacobiSupraLap G T 0 = supraNormLapMatrix (fun _ : Fin T ↦ G) 0 := by
  ext ⟨t, u⟩ ⟨p, v⟩
  rw [constBlockJacobiSupraLap_def, jacobiDiagBlock_zero, jacobiOffDiagBlock_zero,
    periodicBlockJacobi_zero_right, supraNormLapMatrix_zero_apply]; rfl

/-- `jacobiDiagBlock G ω` is symmetric. -/
theorem isSymm_jacobiDiagBlock (ω : ℝ) : (jacobiDiagBlock G ω).IsSymm := by
  have hD : (Matrix.diagonal (perturbedDeg G ω)).IsSymm := Matrix.isSymm_diagonal _
  have hS : (invSqrtPerturbedDegMatrix G ω).IsSymm := Matrix.isSymm_diagonal _
  rw [Matrix.IsSymm, jacobiDiagBlock_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_sub, hS.eq, hD.eq, G.isSymm_adjMatrix.eq, Matrix.mul_assoc]

/-- `jacobiDiagBlock G ω` is Hermitian. -/
theorem isHermitian_jacobiDiagBlock (ω : ℝ) : (jacobiDiagBlock G ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_jacobiDiagBlock G ω)

/-- `jacobiOffDiagBlock G ω` is symmetric. -/
theorem isSymm_jacobiOffDiagBlock (ω : ℝ) : (jacobiOffDiagBlock G ω).IsSymm := by
  ext i j; rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [hij, hij.symm]

/-- `jacobiOffDiagBlock G ω` is Hermitian. -/
theorem isHermitian_jacobiOffDiagBlock (ω : ℝ) : (jacobiOffDiagBlock G ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_jacobiOffDiagBlock G ω)

/-- `constBlockJacobiSupraLap G T ω` is symmetric. -/
theorem isSymm_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    (constBlockJacobiSupraLap G T ω).IsSymm :=
  isSymm_periodicBlockJacobi (isSymm_jacobiDiagBlock G ω) (isSymm_jacobiOffDiagBlock G ω)

/-- `constBlockJacobiSupraLap G T ω` is Hermitian. -/
theorem isHermitian_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    (constBlockJacobiSupraLap G T ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_constBlockJacobiSupraLap G T ω)

/-- Every Fourier fiber `jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k` is
symmetric. -/
theorem isSymm_jacobiFiber_block (T : ℕ) (ω : ℝ) (k : Fin T) :
    (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).IsSymm :=
  isSymm_jacobiFiber (isSymm_jacobiDiagBlock G ω) (isSymm_jacobiOffDiagBlock G ω) k

/-- Every Fourier fiber `jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k` is
Hermitian. -/
theorem isHermitian_jacobiFiber_block (T : ℕ) (ω : ℝ) (k : Fin T) :
    (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_jacobiFiber_block G T ω k)

/-- For all `T` with `[NeZero T]` and strictly positive perturbed degrees `0 < perturbedDeg G ω i`
(including `T = 1` and `T = 2`), `constBlockJacobiSupraLap G T ω` equals
`D_per⁻¹/² * (D_per - constBlockJacobiSupraAdj G T ω) * D_per⁻¹/²` with
`D_per = Matrix.diagonal (fun q : Fin T × V ↦ perturbedDeg G ω q.2)`. -/
theorem constBlockJacobiSupraLap_eq_invSqrt_mul_sub (T : ℕ) [NeZero T] {ω : ℝ}
    (hpos : ∀ i, 0 < perturbedDeg G ω i) :
    let D_per : Matrix (Fin T × V) (Fin T × V) ℝ :=
      Matrix.diagonal fun q : Fin T × V ↦ perturbedDeg G ω q.2
    let S_per : Matrix (Fin T × V) (Fin T × V) ℝ :=
      Matrix.diagonal fun q : Fin T × V ↦ (Real.sqrt (perturbedDeg G ω q.2))⁻¹
    constBlockJacobiSupraLap G T ω =
      S_per * (D_per - constBlockJacobiSupraAdj G T ω) * S_per := by
  intro D_per S_per
  have hS_ne : ∀ q r : Fin T × V, q ≠ r → S_per q r = 0 := fun _ _ h ↦ Matrix.diagonal_apply_ne _ h
  have hS_diag : ∀ q : Fin T × V, S_per q q = (Real.sqrt (perturbedDeg G ω q.2))⁻¹ :=
    fun _ ↦ Matrix.diagonal_apply_eq _ _
  have hS_sq (u : V) :
      (Real.sqrt (perturbedDeg G ω u))⁻¹ * (Real.sqrt (perturbedDeg G ω u))⁻¹ =
        (perturbedDeg G ω u)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hpos u).le]
  have hoff_diag (u v : V) :
      (Real.sqrt (perturbedDeg G ω u))⁻¹ * (0 - (Matrix.diagonal fun _ : V ↦ ω) u v) *
          (Real.sqrt (perturbedDeg G ω v))⁻¹ =
        jacobiOffDiagBlock G ω u v := by
    rcases eq_or_ne u v with rfl | huv
    · simp only [Matrix.diagonal_apply_eq, jacobiOffDiagBlock_apply_self]
      calc (Real.sqrt (perturbedDeg G ω u))⁻¹ * (0 - ω) * (Real.sqrt (perturbedDeg G ω u))⁻¹
          = -ω * ((Real.sqrt (perturbedDeg G ω u))⁻¹ * (Real.sqrt (perturbedDeg G ω u))⁻¹) := by
            ring
        _ = -ω * (perturbedDeg G ω u)⁻¹ := by rw [hS_sq]
    · simp [huv]
  ext ⟨t, u⟩ ⟨p, v⟩
  rw [diag_mul_mul_diag S_per (D_per - constBlockJacobiSupraAdj G T ω) S_per hS_ne hS_ne,
    hS_diag, hS_diag, Matrix.sub_apply, constBlockJacobiSupraLap_def,
    constBlockJacobiSupraAdj_def]
  simp only [periodicBlockJacobi_apply]
  have hD_off : ∀ {q r : Fin T × V}, q ≠ r → D_per q r = 0 :=
    fun h ↦ Matrix.diagonal_apply_ne _ h
  have hdiag_block (a b : V) :
      (Real.sqrt (perturbedDeg G ω a))⁻¹ * (D_per (t, a) (t, b) - G.adjMatrix ℝ a b) *
          (Real.sqrt (perturbedDeg G ω b))⁻¹ =
        jacobiDiagBlock G ω a b := by
    rw [jacobiDiagBlock_def, diag_mul_mul_diag _ _ _
      (fun _ _ h ↦ invSqrtPerturbedDegMatrix_apply_of_ne G ω h)
      (fun _ _ h ↦ invSqrtPerturbedDegMatrix_apply_of_ne G ω h),
      invSqrtPerturbedDegMatrix_apply_self, invSqrtPerturbedDegMatrix_apply_self, Matrix.sub_apply]
    rcases eq_or_ne a b with rfl | hab
    · simp [D_per]
    · simp [D_per, show (t, a) ≠ (t, b) from fun h ↦ hab (congrArg Prod.snd h), hab]
  have hmul_add_distrib (x y z : ℝ) :
      (Real.sqrt (perturbedDeg G ω u))⁻¹ * (D_per (t, u) (p, v) - (x + y + z)) *
          (Real.sqrt (perturbedDeg G ω v))⁻¹ =
        ((Real.sqrt (perturbedDeg G ω u))⁻¹ * (D_per (t, u) (p, v) - x) *
            (Real.sqrt (perturbedDeg G ω v))⁻¹) +
          ((Real.sqrt (perturbedDeg G ω u))⁻¹ * (0 - y) *
            (Real.sqrt (perturbedDeg G ω v))⁻¹) +
          ((Real.sqrt (perturbedDeg G ω u))⁻¹ * (0 - z) *
            (Real.sqrt (perturbedDeg G ω v))⁻¹) := by ring
  rw [hmul_add_distrib]
  congr 1
  · congr 1
    · split_ifs with hpt
      · subst hpt; exact (hdiag_block u v).symm
      · rw [hD_off (fun h ↦ hpt (congrArg Prod.fst h).symm), sub_zero, mul_zero, zero_mul]
    · split_ifs with hpm
      · subst hpm; exact (hoff_diag u v).symm
      · rw [sub_zero, mul_zero, zero_mul]
  · split_ifs with hpp
    · subst hpp; exact (hoff_diag u v).symm
    · rw [sub_zero, mul_zero, zero_mul]

/-- For `3 ≤ T` and `0 ≤ ω`, `supraNormLapMatrix (fun _ ↦ G) (periodicConstCoupling T ω)` equals
`constBlockJacobiSupraLap G T ω`. -/
theorem supraNormLapMatrix_periodicConstCoupling {T : ℕ} [NeZero T] (hT : 3 ≤ T) {ω : ℝ}
    (hω : 0 ≤ ω) : supraNormLapMatrix (fun _ : Fin T ↦ G) (periodicConstCoupling T ω) =
      constBlockJacobiSupraLap G T ω := by
  have hadj : constBlockJacobiSupraAdj G T ω =
      periodicBlockJacobi T (G.adjMatrix ℝ) (Matrix.diagonal fun _ : V ↦ ω) := rfl
  have hoff (u v : V) : (Real.sqrt (perturbedDeg G ω u))⁻¹ *
      (0 - (Matrix.diagonal fun _ : V ↦ ω) u v) * (Real.sqrt (perturbedDeg G ω v))⁻¹ =
      jacobiOffDiagBlock G ω u v := by
    rcases eq_or_ne u v with rfl | huv
    · have hsq : (Real.sqrt (perturbedDeg G ω u))⁻¹ * (Real.sqrt (perturbedDeg G ω u))⁻¹ =
          (perturbedDeg G ω u)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (perturbedDeg_nonneg G hω u)]
      simp only [Matrix.diagonal_apply_eq, jacobiOffDiagBlock_apply_self]
      calc (Real.sqrt (perturbedDeg G ω u))⁻¹ * (0 - ω) * (Real.sqrt (perturbedDeg G ω u))⁻¹
          = -ω * ((Real.sqrt (perturbedDeg G ω u))⁻¹ * (Real.sqrt (perturbedDeg G ω u))⁻¹) := by
            ring
        _ = -ω * (perturbedDeg G ω u)⁻¹ := by rw [hsq]
    · simp [huv]
  ext ⟨t, u⟩ ⟨p, v⟩
  rw [supraNormLapMatrix_def, diag_mul_mul_diag _ _ _
    (fun _ _ h ↦ invSqrtSupraDegMatrix_apply_of_ne _ _ h)
    (fun _ _ h ↦ invSqrtSupraDegMatrix_apply_of_ne _ _ h)]
  simp only [invSqrtSupraDegMatrix_apply_self, supraDeg_periodicConstCoupling G hT ω,
    Matrix.sub_apply, supraAdjMatrix_periodicConstCoupling G hT ω, hadj,
    constBlockJacobiSupraLap_def]
  rcases eq_or_ne p t with rfl | hpt
  · rw [periodicBlockJacobi_apply_self hT, periodicBlockJacobi_apply_self hT, jacobiDiagBlock_def,
      diag_mul_mul_diag _ _ _ (fun _ _ h ↦ invSqrtPerturbedDegMatrix_apply_of_ne G ω h)
        (fun _ _ h ↦ invSqrtPerturbedDegMatrix_apply_of_ne G ω h)]
    rcases eq_or_ne u v with rfl | huv
    · simp [supraDeg_periodicConstCoupling G hT ω]
    · simp [show (p, u) ≠ (p, v) from fun h ↦ huv (congrArg Prod.snd h), huv]
  · rw [supraDegMatrix_apply_of_ne _ _ (fun h ↦ hpt (congrArg Prod.fst h).symm)]
    by_cases hpm : p = t - 1
    · subst hpm; rw [periodicBlockJacobi_apply_sub_one hT, periodicBlockJacobi_apply_sub_one hT,
        hoff u v]
    · by_cases hpp : p = t + 1
      · subst hpp; rw [periodicBlockJacobi_apply_add_one hT, periodicBlockJacobi_apply_add_one hT,
          hoff u v]
      · rw [periodicBlockJacobi_apply_of_ne _ _ hpt hpm hpp,
          periodicBlockJacobi_apply_of_ne _ _ hpt hpm hpp]; simp

private lemma invSqrtPerturbedDeg_mul_self_of_nonneg {ω : ℝ}
    (hdeg : ∀ i, 0 ≤ perturbedDeg G ω i) : invSqrtPerturbedDegMatrix G ω *
      invSqrtPerturbedDegMatrix G ω = Matrix.diagonal fun i ↦ (perturbedDeg G ω i)⁻¹ := by
  change (Matrix.diagonal fun i ↦ (Real.sqrt (perturbedDeg G ω i))⁻¹) *
    (Matrix.diagonal fun i ↦ (Real.sqrt (perturbedDeg G ω i))⁻¹) = _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; rw [← mul_inv, Real.mul_self_sqrt (hdeg i)]

private lemma jacobiDiagBlock_eq_congr_lapMatrix_add (ω : ℝ) :
    jacobiDiagBlock G ω =
      invSqrtPerturbedDegMatrix G ω * G.lapMatrix ℝ * invSqrtPerturbedDegMatrix G ω +
        (2 * ω) • (invSqrtPerturbedDegMatrix G ω * invSqrtPerturbedDegMatrix G ω) := by
  have hsub : Matrix.diagonal (perturbedDeg G ω) - G.adjMatrix ℝ = G.lapMatrix ℝ + (2 * ω) • 1 := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.add_apply,
        SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      change (G.degree i : ℝ) + 2 * ω - G.adjMatrix ℝ i i =
        (G.degree i : ℝ) - G.adjMatrix ℝ i i + 2 * ω; ring
    · simp [hij, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  rw [jacobiDiagBlock_def, hsub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]

private lemma jacobiFiber_eq_congr_lapMatrix_add (T : ℕ) {ω : ℝ}
    (hdeg : ∀ i, 0 ≤ perturbedDeg G ω i) (k : Fin T) :
    jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k =
      invSqrtPerturbedDegMatrix G ω * G.lapMatrix ℝ * invSqrtPerturbedDegMatrix G ω +
        (2 * ω * (1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))))) •
          (invSqrtPerturbedDegMatrix G ω * invSqrtPerturbedDegMatrix G ω) := by
  have hoff : jacobiOffDiagBlock G ω =
      (-ω) • (invSqrtPerturbedDegMatrix G ω * invSqrtPerturbedDegMatrix G ω) := by
    rw [invSqrtPerturbedDeg_mul_self_of_nonneg G hdeg]; rfl
  rw [jacobiFiber_def, jacobiDiagBlock_eq_congr_lapMatrix_add G ω, hoff, smul_smul, add_assoc,
    ← add_smul]
  congr 2; ring

/-- Quadratic-form decomposition of the `k`-th Fourier fiber for `0 ≤ ω`. -/
theorem dotProduct_jacobiFiber_mulVec (T : ℕ) {ω : ℝ} (hω : 0 ≤ ω) (k : Fin T) (y : V → ℝ) :
    dotProduct y (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k *ᵥ y) =
      dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y)
          (G.lapMatrix ℝ *ᵥ (invSqrtPerturbedDegMatrix G ω *ᵥ y)) +
        2 * ω * (1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ)))) *
          dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y) (invSqrtPerturbedDegMatrix G ω *ᵥ y) := by
  have hS : (invSqrtPerturbedDegMatrix G ω).IsSymm := Matrix.isSymm_diagonal _
  rw [jacobiFiber_eq_congr_lapMatrix_add G T (perturbedDeg_nonneg G hω) k, Matrix.add_mulVec,
    dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_symm_mul_mul hS, dotProduct_symm_mul_self hS]

/-- For `0 ≤ ω`, every Fourier fiber
`jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k` is positive semidefinite. -/
theorem posSemidef_jacobiFiber (T : ℕ) {ω : ℝ} (hω : 0 ≤ ω) (k : Fin T) :
    (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_jacobiFiber_block G T ω k) fun y ↦ ?_
  rw [star_trivial, dotProduct_jacobiFiber_mulVec G T hω k y,
    G.dotProduct_lapMatrix_mulVec_eq_half_sum]
  have hcos : 0 ≤ 1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have hnorm :
      0 ≤ dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y) (invSqrtPerturbedDegMatrix G ω *ᵥ y) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) hcos) hnorm)

/-- Exact quadratic-form decomposition of `constBlockJacobiSupraLap G T ω` for `0 ≤ ω`. -/
theorem dotProduct_constBlockJacobiSupraLap_mulVec (T : ℕ) [NeZero T] {ω : ℝ} (hω : 0 ≤ ω)
    (ψ : Fin T × V → ℝ) : dotProduct ψ (constBlockJacobiSupraLap G T ω *ᵥ ψ) =
      (∑ t : Fin T, dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ fun u ↦ ψ (t, u))
          (G.lapMatrix ℝ *ᵥ (invSqrtPerturbedDegMatrix G ω *ᵥ fun u ↦ ψ (t, u)))) +
        ω * ∑ t : Fin T, ∑ u : V, ((invSqrtPerturbedDegMatrix G ω *ᵥ fun v ↦ ψ (t, v)) u -
          (invSqrtPerturbedDegMatrix G ω *ᵥ fun v ↦ ψ (t + 1, v)) u) ^ 2 := by
  have hS : (invSqrtPerturbedDegMatrix G ω).IsSymm := Matrix.isSymm_diagonal _
  let φ : Fin T → V → ℝ := fun t ↦ invSqrtPerturbedDegMatrix G ω *ᵥ fun v ↦ ψ (t, v)
  have hoff_eq : jacobiOffDiagBlock G ω =
      (-ω) • (invSqrtPerturbedDegMatrix G ω * invSqrtPerturbedDegMatrix G ω) := by
    rw [invSqrtPerturbedDeg_mul_self_of_nonneg G (perturbedDeg_nonneg G hω)]; rfl
  have hW (t s : Fin T) : dotProduct (fun u ↦ ψ (t, u))
      (jacobiOffDiagBlock G ω *ᵥ fun v ↦ ψ (s, v)) = -ω * dotProduct (φ t) (φ s) := by
    rw [hoff_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_symm_mul_self hS]
  have hD (t : Fin T) : dotProduct (fun u ↦ ψ (t, u)) (jacobiDiagBlock G ω *ᵥ fun v ↦ ψ (t, v)) =
      dotProduct (φ t) (G.lapMatrix ℝ *ᵥ φ t) + 2 * ω * dotProduct (φ t) (φ t) := by
    rw [jacobiDiagBlock_eq_congr_lapMatrix_add G ω, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_symm_mul_mul hS,
      dotProduct_symm_mul_self hS]
  have hsum_lhs : dotProduct ψ (constBlockJacobiSupraLap G T ω *ᵥ ψ) = ∑ t : Fin T,
      (dotProduct (φ t) (G.lapMatrix ℝ *ᵥ φ t) + (-ω * dotProduct (φ t) (φ (t - 1)) +
        2 * ω * dotProduct (φ t) (φ t) - ω * dotProduct (φ t) (φ (t + 1)))) := by
    rw [dotProduct, Fintype.sum_prod_type, constBlockJacobiSupraLap_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [periodicBlockJacobi_mulVec_apply, mul_add, Finset.sum_add_distrib]
    change dotProduct (fun u ↦ ψ (t, u)) (jacobiOffDiagBlock G ω *ᵥ fun v ↦ ψ (t - 1, v)) +
        dotProduct (fun u ↦ ψ (t, u)) (jacobiDiagBlock G ω *ᵥ fun v ↦ ψ (t, v)) +
        dotProduct (fun u ↦ ψ (t, u)) (jacobiOffDiagBlock G ω *ᵥ fun v ↦ ψ (t + 1, v)) = _
    rw [hW t (t - 1), hD t, hW t (t + 1)]; ring
  rw [hsum_lhs, Finset.sum_add_distrib]; congr 1
  have hshift₁ : ∑ t : Fin T, dotProduct (φ t) (φ (t - 1)) =
      ∑ t : Fin T, dotProduct (φ t) (φ (t + 1)) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Fin T)) _ _ fun t ↦ by simp [dotProduct_comm]).symm
  have hshift₂ : ∑ t : Fin T, dotProduct (φ (t + 1)) (φ (t + 1)) =
      ∑ t : Fin T, dotProduct (φ t) (φ t) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin T)) _ _ fun _ ↦ rfl
  have hsq : ∑ t : Fin T, ∑ u : V, (φ t u - φ (t + 1) u) ^ 2 =
      (∑ t : Fin T, dotProduct (φ t) (φ t)) - 2 * (∑ t : Fin T, dotProduct (φ t) (φ (t + 1))) +
        ∑ t : Fin T, dotProduct (φ (t + 1)) (φ (t + 1)) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin : ∑ t : Fin T, (-ω * dotProduct (φ t) (φ (t - 1)) + 2 * ω * dotProduct (φ t) (φ t) -
      ω * dotProduct (φ t) (φ (t + 1))) = (-ω) * (∑ t : Fin T, dotProduct (φ t) (φ (t - 1))) +
        (2 * ω) * (∑ t : Fin T, dotProduct (φ t) (φ t)) -
        ω * (∑ t : Fin T, dotProduct (φ t) (φ (t + 1))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, hsq, hshift₁, hshift₂]; ring

/-- For `0 ≤ ω` and `[NeZero T]`, `constBlockJacobiSupraLap G T ω` is positive semidefinite. -/
theorem posSemidef_constBlockJacobiSupraLap (T : ℕ) [NeZero T] {ω : ℝ} (hω : 0 ≤ ω) :
    (constBlockJacobiSupraLap G T ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_constBlockJacobiSupraLap G T ω) fun ψ ↦ ?_
  rw [star_trivial, dotProduct_constBlockJacobiSupraLap_mulVec G T hω ψ]
  have hlap : 0 ≤ ∑ t : Fin T, dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ fun u ↦ ψ (t, u))
      (G.lapMatrix ℝ *ᵥ (invSqrtPerturbedDegMatrix G ω *ᵥ fun u ↦ ψ (t, u))) := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]; positivity
  exact add_nonneg hlap
    (mul_nonneg hω (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Exact evaluation of the `k`-th Fourier fiber on `sqrtPerturbedDegMatrix G ω *ᵥ 1` when all
perturbed degrees are positive. -/
theorem jacobiFiber_mulVec_sqrtPerturbedDeg (T : ℕ) {ω : ℝ} (hpos : ∀ i, 0 < perturbedDeg G ω i)
    (k : Fin T) : jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k *ᵥ
      (sqrtPerturbedDegMatrix G ω *ᵥ 1) =
      (2 * ω * (1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))))) •
        (invSqrtPerturbedDegMatrix G ω *ᵥ 1) := by
  have hinv_sqrt : invSqrtPerturbedDegMatrix G ω *ᵥ (sqrtPerturbedDegMatrix G ω *ᵥ 1) = 1 := by
    ext i; rw [invSqrtPerturbedDegMatrix_mulVec_apply, sqrtPerturbedDegMatrix_mulVec_apply,
      Pi.one_apply, mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne']
  have hlap_one : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = 0 := by
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]; intro _ _ _; rfl
  rw [jacobiFiber_eq_congr_lapMatrix_add G T (fun i ↦ (hpos i).le) k, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hinv_sqrt, hlap_one, Matrix.mulVec_zero, zero_add]

/-- At zero frequency `k = 0`, `sqrtPerturbedDegMatrix G ω *ᵥ 1` lies in the kernel of
`jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0` when all perturbed degrees are
positive. -/
theorem jacobiFiber_zero_mulVec_sqrtPerturbedDeg (T : ℕ) [NeZero T] {ω : ℝ}
    (hpos : ∀ i, 0 < perturbedDeg G ω i) :
    jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0 *ᵥ
        (sqrtPerturbedDegMatrix G ω *ᵥ 1) = 0 := by
  rw [jacobiFiber_mulVec_sqrtPerturbedDeg G T hpos 0]; simp

end

end ConstantBlockJacobi

section ConnectedConstantBlockJacobi

variable {V : Type*} [Fintype V]

/-- On a connected graph over a nontrivial vertex type, `0 < perturbedDeg G₀ ω i` for `0 ≤ ω`. -/
theorem perturbedDeg_pos_of_connected [Nontrivial V] {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω) (i : V) : 0 < perturbedDeg G₀ ω i := by
  change 0 < (G₀.degree i : ℝ) + 2 * ω; have := degree_pos_of_connected hconn i; positivity

variable [DecidableEq V]

/-- On a connected graph over a nontrivial finite vertex type with `0 ≤ ω`,
`sqrtPerturbedDegMatrix G₀ ω *ᵥ 1 ≠ 0`. -/
theorem Connected.sqrtPerturbedDeg_mulVec_one_ne_zero [Nontrivial V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω) :
    sqrtPerturbedDegMatrix G₀ ω *ᵥ 1 ≠ 0 := by
  intro hzero
  let u₀ : V := hconn.nonempty.some
  have hu₀ := congrFun hzero u₀
  rw [sqrtPerturbedDegMatrix_mulVec_apply, Pi.one_apply, mul_one, Pi.zero_apply] at hu₀
  exact (Real.sqrt_pos.mpr (perturbedDeg_pos_of_connected hconn hω u₀)).ne' hu₀

/-- On a connected graph over a nontrivial finite vertex type with `0 ≤ ω`, the kernel of the
zero-frequency Fourier fiber `jacobiFiber T (jacobiDiagBlock G₀ ω) (jacobiOffDiagBlock G₀ ω) 0`
is spanned by `sqrtPerturbedDegMatrix G₀ ω *ᵥ 1`. -/
theorem Connected.jacobiFiber_zero_mulVec_eq_zero_iff [Nontrivial V] {T : ℕ} [NeZero T]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω)
    (y : V → ℝ) :
    jacobiFiber T (jacobiDiagBlock G₀ ω) (jacobiOffDiagBlock G₀ ω) 0 *ᵥ y = 0 ↔
      ∃ c : ℝ, y = c • (sqrtPerturbedDegMatrix G₀ ω *ᵥ 1) := by
  constructor
  · intro hy
    have hquad :
        dotProduct y
          (jacobiFiber T (jacobiDiagBlock G₀ ω) (jacobiOffDiagBlock G₀ ω) 0 *ᵥ y) = 0 := by
      rw [hy, dotProduct_zero]
    rw [dotProduct_jacobiFiber_mulVec G₀ T hω 0 y] at hquad
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, Real.cos_zero, sub_self, mul_zero,
      add_zero] at hquad
    rw [G₀.dotProduct_lapMatrix_mulVec_eq_half_sum] at hquad
    have hadj_eq : ∀ u v : V, G₀.Adj u v →
        (invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) u =
          (invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) v := by
      intro u v hadj
      have hsum_zero : ∑ x : V, ∑ z : V,
          (if G₀.Adj x z then ((invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) x -
            (invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) z) ^ 2 else 0) = 0 := by linarith
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun z _ ↦ by split_ifs <;> positivity).mp hsum_zero u (Finset.mem_univ u)
      have hcell := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
        split_ifs <;> positivity).mp hrow v (Finset.mem_univ v)
      simp only [hadj, ↓reduceIte, sq_eq_zero_iff, sub_eq_zero] at hcell
      exact hcell
    have hreach : ∀ u v : V, G₀.Reachable u v →
        (invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) u = (invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) v := by
      intro u v ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    let u₀ : V := hconn.nonempty.some
    refine ⟨(invSqrtPerturbedDegMatrix G₀ ω *ᵥ y) u₀, ?_⟩
    ext v
    have hpos : 0 < Real.sqrt (perturbedDeg G₀ ω v) :=
      Real.sqrt_pos.mpr (perturbedDeg_pos_of_connected hconn hω v)
    have hv := hreach v u₀ (hconn v u₀)
    rw [invSqrtPerturbedDegMatrix_mulVec_apply] at hv
    rw [Pi.smul_apply, sqrtPerturbedDegMatrix_mulVec_apply, Pi.one_apply, mul_one, smul_eq_mul,
      ← hv, mul_comm, mul_inv_cancel_left₀ hpos.ne']
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, jacobiFiber_zero_mulVec_sqrtPerturbedDeg G₀ T
      (fun i ↦ perturbedDeg_pos_of_connected hconn hω i), smul_zero]

end ConnectedConstantBlockJacobi

end Papers.arxiv_2301_13159
