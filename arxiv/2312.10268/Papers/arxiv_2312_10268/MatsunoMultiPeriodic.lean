/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.PeriodicAndSolitary
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Matsuno Multi-Periodic Matrices and Conjugation Formula

This module formalizes Matsuno's multi-periodic matrices $F$ and $F'$ (Eqs. (23)–(24)),
interaction exponential factors $\exp(A_{jm})$, the Cauchy principal-minor conjugation formula
(Eq. (25)), and real-valued Hirota wave formula from Section 4 of Jinbing Chen and Dmitry E.
Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the traveling periodic
background* (`arXiv:2312.10268v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.matsunoInteractionExp`: multi-periodic phase-shift factor
  $\exp(A_{jm}) = \frac{(c_j - c_m)^2 - (k_j - k_m)^2}{(c_j - c_m)^2 - (k_j + k_m)^2}$.
- `Papers.arxiv_2312_10268.matsunoPeriodicMatF` and
  `Papers.arxiv_2312_10268.matsunoPeriodicMatF'`: Matsuno's $M \times M$ multi-periodic
  matrices.
- `Papers.arxiv_2312_10268.det_matsunoPeriodicMatF'_eq_conj`: exact conjugation formula
  $\det F' = \exp(\sum_a (i k_a \xi_a - \phi_a)) \overline{\det F}$.
- `Papers.arxiv_2312_10268.matsunoPeriodic_hirotaWaveC_eq_log_conj` and
  `Papers.arxiv_2312_10268.matsunoPeriodic_hirotaWaveC_im_eq_zero`: real-valued multi-periodic
  wave representation.

## Source correspondence

- `BObreathersRev.tex`, lines 437–461 (Section 4, Eqs. (23)–(26)
  and real-wave reduction).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

/-- Matsuno's interaction factor $\exp(A_{jm}) = \frac{(c_j - c_m)^2 - (k_j - k_m)^2}
{(c_j - c_m)^2 - (k_j + k_m)^2}$. -/
@[expose] noncomputable def matsunoInteractionExp (c_j c_m k_j k_m : ℝ) : ℝ :=
  ((c_j - c_m) ^ 2 - (k_j - k_m) ^ 2) / ((c_j - c_m) ^ 2 - (k_j + k_m) ^ 2)

/-- Definitional unfolding of `matsunoInteractionExp`. -/
theorem matsunoInteractionExp_def (c_j c_m k_j k_m : ℝ) :
    matsunoInteractionExp c_j c_m k_j k_m =
      ((c_j - c_m) ^ 2 - (k_j - k_m) ^ 2) / ((c_j - c_m) ^ 2 - (k_j + k_m) ^ 2) := rfl

/-- Symmetry `matsunoInteractionExp c_j c_m k_j k_m = matsunoInteractionExp c_m c_j k_m k_j`. -/
theorem matsunoInteractionExp_symm (c_j c_m k_j k_m : ℝ) :
    matsunoInteractionExp c_j c_m k_j k_m = matsunoInteractionExp c_m c_j k_m k_j := by
  rw [matsunoInteractionExp_def, matsunoInteractionExp_def]; ring

/-- Algebraic difference `matsunoInteractionExp c_j c_m k_j k_m - 1`. -/
theorem matsunoInteractionExp_sub_one {c_j c_m k_j k_m : ℝ}
    (hden : (c_j - c_m) ^ 2 - (k_j + k_m) ^ 2 ≠ 0) :
    matsunoInteractionExp c_j c_m k_j k_m - 1 =
      4 * k_j * k_m / ((c_j - c_m) ^ 2 - (k_j + k_m) ^ 2) := by
  rw [matsunoInteractionExp_def]; field_simp [hden]; ring

/-- Matsuno's unscaled $M \times M$ multi-periodic matrix $F$. -/
@[expose] noncomputable def matsunoPeriodicMatF {M : ℕ}
    (k_vec φ_vec x_vec : Fin M → ℝ) (x t : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  let c_vec : Fin M → ℝ := fun a ↦ c0 (k_vec a) (φ_vec a)
  Matrix.of fun a b ↦
    (if a = b then
      (1 / (k_vec a : ℂ)) *
        Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ) + (φ_vec a : ℂ)) *
        ∏ l ∈ Finset.univ.erase a,
          (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec l) (k_vec a) (k_vec l)) : ℂ)
    else 0) + (2 / (k_vec a + k_vec b + c_vec a - c_vec b) : ℝ)

/-- Definitional unfolding of `matsunoPeriodicMatF`. -/
theorem matsunoPeriodicMatF_def {M : ℕ} (k_vec φ_vec x_vec : Fin M → ℝ) (x t : ℝ) :
    matsunoPeriodicMatF k_vec φ_vec x_vec x t =
      let c_vec : Fin M → ℝ := fun a ↦ c0 (k_vec a) (φ_vec a)
      Matrix.of fun a b ↦
        (if a = b then
          (1 / (k_vec a : ℂ)) *
            Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ) +
              (φ_vec a : ℂ)) *
            ∏ l ∈ Finset.univ.erase a,
              (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec l) (k_vec a) (k_vec l)) : ℂ)
        else 0) + (2 / (k_vec a + k_vec b + c_vec a - c_vec b) : ℝ) := rfl

/-- Matsuno's unscaled $M \times M$ multi-periodic matrix $F'$. -/
@[expose] noncomputable def matsunoPeriodicMatF' {M : ℕ}
    (k_vec φ_vec x_vec : Fin M → ℝ) (x t : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  let c_vec : Fin M → ℝ := fun a ↦ c0 (k_vec a) (φ_vec a)
  Matrix.of fun a b ↦
    (if a = b then
      (1 / (k_vec a : ℂ)) *
        Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ) - (φ_vec a : ℂ)) *
        ∏ l ∈ Finset.univ.erase a,
          (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec l) (k_vec a) (k_vec l)) : ℂ)
    else 0) + (2 / (k_vec a + k_vec b + c_vec a - c_vec b) : ℝ)

/-- Definitional unfolding of `matsunoPeriodicMatF'`. -/
theorem matsunoPeriodicMatF'_def {M : ℕ} (k_vec φ_vec x_vec : Fin M → ℝ) (x t : ℝ) :
    matsunoPeriodicMatF' k_vec φ_vec x_vec x t =
      let c_vec : Fin M → ℝ := fun a ↦ c0 (k_vec a) (φ_vec a)
      Matrix.of fun a b ↦
        (if a = b then
          (1 / (k_vec a : ℂ)) *
            Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ) -
              (φ_vec a : ℂ)) *
            ∏ l ∈ Finset.univ.erase a,
              (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec l) (k_vec a) (k_vec l)) : ℂ)
        else 0) + (2 / (k_vec a + k_vec b + c_vec a - c_vec b) : ℝ) := rfl

/-! ### Private Cauchy and Diagonal-Perturbation Determinant Helpers -/

private theorem det_cauchyDiff_succ_step {n : ℕ} (x y : Fin (n + 1) → ℂ)
    (hxy : ∀ i j, x i - y j ≠ 0) :
    (Matrix.of fun i j ↦ (x i - y j)⁻¹).det =
      (x 0 - y 0)⁻¹ *
        (∏ r : Fin n, (x r.succ - x 0) / (x r.succ - y 0)) *
        (∏ s : Fin n, (y 0 - y s.succ) / (x 0 - y s.succ)) *
        (Matrix.of fun r s : Fin n ↦ ((x ∘ Fin.succ) r - (y ∘ Fin.succ) s)⁻¹).det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j ↦ (x i - y j)⁻¹
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun k j ↦ if k = j then 1 else if k = 0 then -((x 0 - y 0) / (x 0 - y j)) else 0
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij')
    simp [L, hij'.ne, hj0]
  have hU_tri : U.IsUpperTriangular := fun k j hkj ↦ by
    have hkj' : j < k := hkj
    have hk0 : k ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hkj')
    simp [U, hkj'.ne', hk0]
  have hL_det : L.det = 1 := by rw [Matrix.det_of_isLowerTriangular L hL_tri]; simp [L]
  have hU_det : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hU_tri]; simp [U]
  let A := L * M
  have hA0 : ∀ j, A 0 j = (x 0 - y j)⁻¹ := fun j ↦ by
    dsimp only [A]; rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [L, M]
    · intro k _ hk; simp [L, hk, hk.symm]
    · simp
  have hAs : ∀ (r : Fin n) (j : Fin (n + 1)), A r.succ j = (x r.succ - y j)⁻¹ - (x 0 - y j)⁻¹ := by
    intro r j; dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single r (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
    simp [L, M, Fin.succ_ne_zero]; ring
  let B := A * U
  have hB_det : B.det = M.det := by simp [B, A, Matrix.det_mul, hL_det, hU_det]
  have hB00 : B 0 0 = (x 0 - y 0)⁻¹ := by
    dsimp only [B]; rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [U, hA0]
    · intro k _ hk; simp [U, hk]
    · simp
  have hB0s : ∀ s : Fin n, B 0 s.succ = 0 := fun s ↦ by
    dsimp only [B]
    rw [Matrix.mul_apply, Fin.sum_univ_succ,
      Finset.sum_eq_single s (fun k _ hk ↦ by simp [U, Fin.succ_ne_zero, hk]) (by simp)]
    simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte, hA0, mul_one]
    have h00 := hxy 0 0; have h0s := hxy 0 s.succ
    field_simp; ring
  have hBss : ∀ r s : Fin n, B r.succ s.succ =
      ((x r.succ - x 0) / (x r.succ - y 0)) *
        (((y 0 - y s.succ) / (x 0 - y s.succ)) * ((x ∘ Fin.succ) r - (y ∘ Fin.succ) s)⁻¹) :=
    fun r s ↦ by
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_eq_single s (fun k _ hk ↦ by simp [U, Fin.succ_ne_zero, hk]) (by simp)]
      simp only [U, Matrix.of_apply, (Fin.succ_ne_zero s).symm, ↓reduceIte, hAs, mul_one,
        Function.comp_apply]
      have h00 := hxy 0 0; have h0s := hxy 0 s.succ
      have hr0 := hxy r.succ 0; have hrs := hxy r.succ s.succ
      field_simp; ring
  have hsub : B.submatrix Fin.succ Fin.succ =
      Matrix.of fun r s ↦ ((x r.succ - x 0) / (x r.succ - y 0)) *
        ((Matrix.of fun r s ↦ ((y 0 - y s.succ) / (x 0 - y s.succ)) *
          (Matrix.of fun r s : Fin n ↦ ((x ∘ Fin.succ) r - (y ∘ Fin.succ) s)⁻¹) r s) r s) := by
    ext r s; exact hBss r s
  have hdet_B : B.det = (x 0 - y 0)⁻¹ * (B.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp [hB00, Fin.succAbove_zero]
    · intro j _ hj; obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hj; simp [hB0s s]
    · simp
  rw [← hB_det, hdet_B, hsub, Matrix.det_mul_column, Matrix.det_mul_row]; ring

private theorem det_cauchyDiff {n : ℕ} {x y : Fin n → ℂ} (hxy : ∀ i j, x i - y j ≠ 0) :
    (Matrix.of fun i j ↦ (x i - y j)⁻¹).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y i - y j)) /
        (∏ i : Fin n, ∏ j : Fin n, (x i - y j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hih := ih (x := x ∘ Fin.succ) (y := y ∘ Fin.succ) (fun r s ↦ hxy r.succ s.succ)
    rw [det_cauchyDiff_succ_step x y hxy, hih]
    simp only [Function.comp_apply]
    have hnum : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) * (y i - y j)) =
        (∏ r : Fin n, (x r.succ - x 0)) * (∏ s : Fin n, (y 0 - y s.succ)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (x j.succ - x i.succ) * (y i.succ - y j.succ)) := by
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_mul_distrib]
      simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ, mul_assoc]
    have hden : (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (x i - y j)) =
        (x 0 - y 0) * (∏ r : Fin n, (x r.succ - y 0)) * (∏ s : Fin n, (x 0 - y s.succ)) *
          (∏ r : Fin n, ∏ s : Fin n, (x r.succ - y s.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ]; rw [Finset.prod_mul_distrib]; ring
    rw [hnum, hden, Finset.prod_div_distrib, Finset.prod_div_distrib]
    have h00 : x 0 - y 0 ≠ 0 := hxy 0 0
    have hr0 : (∏ r : Fin n, (x r.succ - y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ hxy r.succ 0
    have h0s : (∏ s : Fin n, (x 0 - y s.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ hxy 0 s.succ
    have hrs : (∏ r : Fin n, ∏ s : Fin n, (x r.succ - y s.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦
        hxy r.succ s.succ
    field_simp

private theorem det_diagonal_add_eq_sum {n : ℕ} (d : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.diagonal d + A).det =
      ∑ s : Finset (Fin n), (∏ i ∈ s, d i) * A.principalMinor sᶜ := by
  have h1 : (Matrix.diagonal d + A).det =
      ∑ σ : Equiv.Perm (Fin n), ∑ s : Finset (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ i ∈ s, Matrix.diagonal d (σ i) i) * (∏ i ∈ sᶜ, A (σ i) i)) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hfun : (∏ i : Fin n, (Matrix.diagonal d + A) (σ i) i) =
        ∏ i : Fin n, (Matrix.diagonal d (σ i) i + A (σ i) i) := rfl
    rw [hfun, Finset.prod_add (fun i ↦ Matrix.diagonal d (σ i) i) (fun i ↦ A (σ i) i) Finset.univ,
      Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : Finset.univ \ s = sᶜ := by ext x; simp
    rw [hs]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.principalMinor_def, Matrix.det_apply]
  simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  let p : Fin n → Prop := fun x ↦ x ∈ sᶜ
  let emb : Equiv.Perm (Subtype p) ↪ Equiv.Perm (Fin n) :=
    ⟨fun τ ↦ τ.extendDomain (Equiv.refl (Subtype p)), fun τ₁ τ₂ h ↦ by
      refine Equiv.ext fun x ↦ Subtype.ext ?_
      have hx := congrArg (fun ρ : Equiv.Perm (Fin n) ↦ ρ x.1) h
      have h1' := Equiv.Perm.extendDomain_apply_image τ₁ (Equiv.refl (Subtype p)) x
      have h2' := Equiv.Perm.extendDomain_apply_image τ₂ (Equiv.refl (Subtype p)) x
      dsimp only [Equiv.refl_apply] at h1' h2'
      rw [h1', h2'] at hx
      exact hx⟩
  have hemb_apply : ∀ τ x, (emb τ) x = (τ.extendDomain (Equiv.refl (Subtype p))) x :=
    fun _ _ ↦ rfl
  have hsub_eq : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ i ∈ s, Matrix.diagonal d (σ i) i) * (∏ i ∈ sᶜ, A (σ i) i)) =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Subtype p))).map emb,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ i ∈ s, Matrix.diagonal d (σ i) i) * (∏ i ∈ sᶜ, A (σ i) i)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    have hex : ∃ i ∈ s, σ i ≠ i := by
      by_contra hall; push Not at hall
      apply hnot; rw [Finset.mem_map]
      let τ : Equiv.Perm (Subtype p) :=
        { toFun := fun x ↦ ⟨σ x.1, by
            change σ x.1 ∈ sᶜ
            rw [Finset.mem_compl]; intro hmem
            have hfix : σ (σ x.1) = σ x.1 := hall (σ x.1) hmem
            exact (Finset.mem_compl.mp x.2) (σ.injective hfix ▸ hmem)⟩
          invFun := fun x ↦ ⟨σ.symm x.1, by
            change σ.symm x.1 ∈ sᶜ
            rw [Finset.mem_compl]; intro hmem
            have hfix : σ (σ.symm x.1) = σ.symm x.1 := hall (σ.symm x.1) hmem
            rw [σ.apply_symm_apply] at hfix
            exact (Finset.mem_compl.mp x.2) (hfix ▸ hmem)⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
      refine ⟨τ, Finset.mem_univ τ, ?_⟩
      ext x
      by_cases hx : p x
      · have h1' := Equiv.Perm.extendDomain_apply_image τ (Equiv.refl (Subtype p)) ⟨x, hx⟩
        dsimp only [Equiv.refl_apply] at h1'
        rw [hemb_apply, h1']; rfl
      · have hxs : x ∈ s := by simpa [p] using hx
        have h1' := Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl (Subtype p)) hx
        rw [hemb_apply, h1', hall x hxs]
    rcases hex with ⟨i, his, hne⟩
    have h0 : ∏ j ∈ s, Matrix.diagonal d (σ j) j = 0 :=
      Finset.prod_eq_zero his (Matrix.diagonal_apply_ne _ hne)
    rw [h0, zero_mul, mul_zero]
  rw [hsub_eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsign : Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ :=
    Equiv.Perm.sign_extendDomain τ (Equiv.refl (Subtype p))
  have hdiag : (∏ i ∈ s, Matrix.diagonal d ((emb τ) i) i) = ∏ i ∈ s, d i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnotp : ¬p i := by simpa [p] using hi
    have h1' := Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl (Subtype p)) hnotp
    rw [hemb_apply, h1', Matrix.diagonal_apply_eq]
  have hcomp : (∏ i ∈ sᶜ, A ((emb τ) i) i) = ∏ i : {x : Fin n // x ∈ sᶜ}, A (τ i).1 i.1 := by
    rw [← Finset.prod_coe_sort sᶜ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have him := Equiv.Perm.extendDomain_apply_image τ (Equiv.refl (Subtype p)) ⟨i.1, i.2⟩
    dsimp only [Equiv.refl_apply] at him
    rw [hemb_apply, him]
  rw [hsign, hdiag, hcomp]
  ring

private theorem det_matsunoPeriodicMatF'_eq_conj_helper {c₁ c₂ k₁ k₂ : ℝ}
    (hsep : (|k₁| + |k₂|) ^ 2 < (c₁ - c₂) ^ 2) :
    0 < matsunoInteractionExp c₁ c₂ k₁ k₂ := by
  rw [matsunoInteractionExp_def]
  have h1 : (k₁ - k₂) ^ 2 ≤ (|k₁| + |k₂|) ^ 2 := by
    rw [← sq_abs (k₁ - k₂)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub k₁ k₂) 2
  have h2 : (k₁ + k₂) ^ 2 ≤ (|k₁| + |k₂|) ^ 2 := by
    rw [← sq_abs (k₁ + k₂)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le k₁ k₂) 2
  exact div_pos (by linarith) (by linarith)

private theorem matsunoInteractionExp_eq_cauchy_ratio (c₁ c₂ k₁ k₂ : ℂ) :
    ((c₁ - c₂) ^ 2 - (k₁ - k₂) ^ 2) / ((c₁ - c₂) ^ 2 - (k₁ + k₂) ^ 2) =
      (((c₂ + k₂) - (c₁ + k₁)) * ((c₁ - k₁) - (c₂ - k₂))) /
        (((c₁ + k₁) - (c₂ - k₂)) * ((c₂ + k₂) - (c₁ - k₁))) := by
  have h1 : (c₁ - c₂) ^ 2 - (k₁ + k₂) ^ 2 =
      -(((c₁ + k₁) - (c₂ - k₂)) * ((c₂ + k₂) - (c₁ - k₁))) := by ring
  have h2 : (c₁ - c₂) ^ 2 - (k₁ - k₂) ^ 2 =
      -(((c₂ + k₂) - (c₁ + k₁)) * ((c₁ - k₁) - (c₂ - k₂))) := by ring
  rw [h2, h1, neg_div_neg_eq]

/-- Matsuno's conjugation formula: for $M \times M$ multi-periodic matrices with $k_a \phi_a > 0$
and pairwise separated bands $(|k_a| + |k_b|)^2 < (c_a - c_b)^2$,
$\det F' = \exp\bigl(\sum_a (i k_a \xi_a - \phi_a)\bigr) \overline{\det F}$. -/
theorem det_matsunoPeriodicMatF'_eq_conj {M : ℕ} (k_vec φ_vec x_vec : Fin M → ℝ)
    (hkφ : ∀ a : Fin M, 0 < k_vec a * φ_vec a)
    (hsep : ∀ a b : Fin M, a ≠ b →
      (|k_vec a| + |k_vec b|) ^ 2 < (c0 (k_vec a) (φ_vec a) - c0 (k_vec b) (φ_vec b)) ^ 2)
    (x t : ℝ) :
    (matsunoPeriodicMatF' k_vec φ_vec x_vec x t).det =
      Complex.exp (∑ a : Fin M,
        (I * (k_vec a : ℂ) * (twCoord (c0 (k_vec a) (φ_vec a)) (x_vec a) x t : ℂ) -
          (φ_vec a : ℂ))) *
        conj ((matsunoPeriodicMatF k_vec φ_vec x_vec x t).det) := by
  classical
  let c_vec : Fin M → ℝ := fun a ↦ c0 (k_vec a) (φ_vec a)
  have hk_ne : ∀ a : Fin M, k_vec a ≠ 0 := fun a h0 ↦ by
    have h := hkφ a; rw [h0, zero_mul] at h; exact lt_irrefl 0 h
  have hkC_ne : ∀ a : Fin M, (k_vec a : ℂ) ≠ 0 := fun a ↦ Complex.ofReal_ne_zero.mpr (hk_ne a)
  let u : Fin M → ℂ := fun a ↦ ((c_vec a + k_vec a : ℝ) : ℂ)
  let v : Fin M → ℂ := fun b ↦ ((c_vec b - k_vec b : ℝ) : ℂ)
  have huv_R : ∀ a b : Fin M, (c_vec a + k_vec a) - (c_vec b - k_vec b) ≠ 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [hk_ne a]
    · have hs := hsep a b hab
      have hle : (k_vec a + k_vec b) ^ 2 ≤ (|k_vec a| + |k_vec b|) ^ 2 := by
        rw [← sq_abs (k_vec a + k_vec b)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
      have hpos : 0 < (c_vec a - c_vec b) ^ 2 - (k_vec a + k_vec b) ^ 2 := by linarith
      intro h0
      have hsq : (c_vec a - c_vec b) ^ 2 - (k_vec a + k_vec b) ^ 2 =
          -((c_vec a + k_vec a) - (c_vec b - k_vec b)) *
            ((c_vec b + k_vec b) - (c_vec a - k_vec a)) := by ring
      rw [hsq, h0, neg_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have huv : ∀ a b : Fin M, u a - v b ≠ 0 := fun a b ↦ by
    have hR := huv_R a b; dsimp only [u, v]; exact_mod_cast hR
  let W : Fin M → ℂ := fun a ↦
    ∏ l ∈ Finset.univ.erase a,
      (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec l) (k_vec a) (k_vec l)) : ℂ)
  let E : Fin M → ℂ := fun a ↦
    Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ))
  let d : Fin M → ℂ := fun a ↦ (1 / (k_vec a : ℂ)) * (E a * Complex.exp (φ_vec a : ℂ)) * W a
  let d' : Fin M → ℂ := fun a ↦ (1 / (k_vec a : ℂ)) * (E a * Complex.exp (-(φ_vec a : ℂ))) * W a
  let A : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun a b ↦ 2 * (u a - v b)⁻¹
  have hcau : ∀ a b : Fin M,
      ((2 / (k_vec a + k_vec b + c_vec a - c_vec b) : ℝ) : ℂ) = 2 * (u a - v b)⁻¹ := fun a b ↦ by
    dsimp only [u, v]; push_cast; rw [div_eq_mul_inv]; congr 2; ring
  have hF : matsunoPeriodicMatF k_vec φ_vec x_vec x t = Matrix.diagonal d + A := by
    ext a b; dsimp only [A]
    rw [matsunoPeriodicMatF_def, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.of_apply]
    have hph : Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ) +
        (φ_vec a : ℂ)) = E a * Complex.exp (φ_vec a : ℂ) := Complex.exp_add _ _
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, d, W, c_vec, hph, hcau]
    · simp only [hab, ↓reduceIte, c_vec, hcau]
  have hF' : matsunoPeriodicMatF' k_vec φ_vec x_vec x t = Matrix.diagonal d' + A := by
    ext a b; dsimp only [A]
    rw [matsunoPeriodicMatF'_def, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.of_apply]
    have hph : Complex.exp (I * (k_vec a : ℂ) * (twCoord (c_vec a) (x_vec a) x t : ℂ) -
        (φ_vec a : ℂ)) = E a * Complex.exp (-(φ_vec a : ℂ)) := by
      rw [sub_eq_add_neg, Complex.exp_add]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, d', W, c_vec, hph, hcau]
    · simp only [hab, ↓reduceIte, c_vec, hcau]
  have hminor : ∀ t_s : Finset (Fin M),
      A.principalMinor t_s =
        (∏ a ∈ t_s, (1 / (k_vec a : ℂ))) *
          ∏ a ∈ t_s, ∏ b ∈ t_s.erase a,
            (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ) := by
    intro t_s; rw [Matrix.principalMinor_def]
    have hsub : A.submatrix (Subtype.val : {x : Fin M // x ∈ t_s} → Fin M) Subtype.val =
        (2 : ℂ) • Matrix.of fun (i j : {x : Fin M // x ∈ t_s}) ↦ (u i.1 - v j.1)⁻¹ := by
      ext i j; simp [A, smul_eq_mul]
    rw [hsub, Matrix.det_smul, Fintype.card_coe]
    let e : Fin t_s.card ≃ {x : Fin M // x ∈ t_s} := (Finset.equivFinOfCardEq rfl).symm
    let x' : Fin t_s.card → ℂ := fun i ↦ u (e i).1
    let y' : Fin t_s.card → ℂ := fun j ↦ v (e j).1
    have hsub_eq : (Matrix.of fun (i j : {x : Fin M // x ∈ t_s}) ↦ (u i.1 - v j.1)⁻¹).det =
        (Matrix.of fun i j ↦ (x' i - y' j)⁻¹).det := by
      rw [← Matrix.det_submatrix_equiv_self e]; rfl
    rw [hsub_eq, det_cauchyDiff (fun i j ↦ huv (e i).1 (e j).1)]
    have hprod_diag : (2 : ℂ) ^ t_s.card / ∏ i : Fin t_s.card, (x' i - y' i) =
        ∏ a ∈ t_s, (1 / (k_vec a : ℂ)) := by
      have h2pow : (2 : ℂ) ^ t_s.card = ∏ _ : Fin t_s.card, (2 : ℂ) := by simp
      rw [h2pow, ← Finset.prod_div_distrib]
      have hfin : ∏ i : Fin t_s.card, (2 : ℂ) / (x' i - y' i) =
          ∏ a : {x : Fin M // x ∈ t_s}, (1 / (k_vec a.1 : ℂ)) := by
        refine Fintype.prod_equiv e _ (fun a ↦ 1 / (k_vec a.1 : ℂ)) fun i ↦ ?_
        dsimp only [x', y', u, v]
        have heq : ((c_vec (e i).1 + k_vec (e i).1 : ℝ) : ℂ) -
            ((c_vec (e i).1 - k_vec (e i).1 : ℝ) : ℂ) = 2 * (k_vec (e i).1 : ℂ) := by
          push_cast; ring
        rw [heq]; field_simp [hkC_ne (e i).1]
      exact hfin.trans (Finset.prod_coe_sort t_s fun a ↦ 1 / (k_vec a : ℂ))
    have hsplit_den : ∏ i : Fin t_s.card, ∏ j : Fin t_s.card, (x' i - y' j) =
        (∏ i : Fin t_s.card, (x' i - y' i)) *
          (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, (x' i - y' j) * (x' j - y' i)) := by
      have h1 : ∀ i : Fin t_s.card, ∏ j : Fin t_s.card, (x' i - y' j) =
          (x' i - y' i) * (∏ j ∈ Finset.univ.erase i, (x' i - y' j)) := fun i ↦
        (Finset.mul_prod_erase Finset.univ (fun j ↦ x' i - y' j) (Finset.mem_univ i)).symm
      simp_rw [h1, Finset.prod_mul_distrib]; congr 1
      have hsplit2 : ∀ i : Fin t_s.card, ∏ j ∈ Finset.univ.erase i, (x' i - y' j) =
          (∏ j ∈ Finset.Ioi i, (x' i - y' j)) * (∏ j ∈ Finset.Iio i, (x' i - y' j)) := fun i ↦ by
        rw [← Finset.prod_union (Finset.disjoint_Ioi_Iio i)]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.symm.lt_or_gt, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
      simp_rw [hsplit2, Finset.prod_mul_distrib]; congr 1
      have hswap : ∏ i : Fin t_s.card, ∏ j ∈ Finset.Iio i, (x' i - y' j) =
          ∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, (x' j - y' i) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ by simpa [Finset.mem_sigma] using hp)
          (fun p _ q _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
          (fun p hp ↦ ⟨⟨p.2, p.1⟩, by simpa [Finset.mem_sigma] using hp, rfl⟩)
          (fun _ _ ↦ rfl)
      exact hswap
    let g : Fin M → Fin M → ℂ := fun a b ↦
      (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)
    have hsqrt_prod : (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i,
          ((x' j - x' i) * (y' i - y' j)) / ((x' i - y' j) * (x' j - y' i))) =
        ∏ a ∈ t_s, ∏ b ∈ t_s.erase a, g a b := by
      have hpair : ∀ i : Fin t_s.card, ∀ j ∈ Finset.Ioi i,
          ((x' j - x' i) * (y' i - y' j)) / ((x' i - y' j) * (x' j - y' i)) =
            g (e i).1 (e j).1 * g (e j).1 (e i).1 := by
        intro i j hij
        have hij_ne : (e i).1 ≠ (e j).1 := fun h ↦
          (Finset.mem_Ioi.mp hij).ne (e.injective (Subtype.ext h))
        have hpos := det_matsunoPeriodicMatF'_eq_conj_helper (hsep (e i).1 (e j).1 hij_ne)
        dsimp only [g]
        rw [matsunoInteractionExp_symm (c_vec (e j).1), ← Complex.ofReal_mul,
          Real.mul_self_sqrt hpos.le, matsunoInteractionExp_def, Complex.ofReal_div]
        have hcr := (matsunoInteractionExp_eq_cauchy_ratio (c_vec (e i).1) (c_vec (e j).1)
          (k_vec (e i).1) (k_vec (e j).1)).symm
        dsimp only [x', y', u, v]; push_cast at hcr ⊢; exact hcr
      rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hpair i j hj]
      have hsym_fin : ∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i,
            g (e i).1 (e j).1 * g (e j).1 (e i).1 =
          ∏ i : Fin t_s.card, ∏ j ∈ Finset.univ.erase i, g (e i).1 (e j).1 := by
        have hsplit_prod : (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i,
              g (e i).1 (e j).1 * g (e j).1 (e i).1) =
            (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, g (e i).1 (e j).1) *
              (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, g (e j).1 (e i).1) := by
          simp_rw [Finset.prod_mul_distrib]
        have hswap : ∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, g (e j).1 (e i).1 =
            ∏ i : Fin t_s.card, ∏ j ∈ Finset.Iio i, g (e i).1 (e j).1 := by
          rw [Finset.prod_sigma', Finset.prod_sigma']
          exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
            (fun p hp ↦ by simpa [Finset.mem_sigma] using hp)
            (fun p _ q _ h ↦ Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h)))
            (fun p hp ↦ ⟨⟨p.2, p.1⟩, by simpa [Finset.mem_sigma] using hp, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsplit_prod, hswap, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_union (Finset.disjoint_Ioi_Iio i)]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ h.symm.lt_or_gt⟩
      rw [hsym_fin]
      refine (Fintype.prod_equiv e
          (fun i : Fin t_s.card ↦ ∏ j ∈ Finset.univ.erase i, g (e i).1 (e j).1)
          (fun a : {x : Fin M // x ∈ t_s} ↦ ∏ b ∈ t_s.erase a.1, g a.1 b) fun i ↦ ?_).trans
        (Finset.prod_coe_sort t_s fun a ↦ ∏ b ∈ t_s.erase a, g a b)
      exact Finset.prod_bij (fun j _ ↦ (e j).1)
        (fun j hj ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (e.injective (Subtype.ext h)), (e j).2⟩)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
        (fun b hb ↦ ⟨e.symm ⟨b, (Finset.mem_erase.mp hb).2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (by simp [← h]),
            Finset.mem_univ _⟩, by simp⟩)
        (fun _ _ ↦ rfl)
    have hnum_split :
        (2 : ℂ) ^ t_s.card *
          ((∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, (x' j - x' i) * (y' i - y' j)) /
            ((∏ i : Fin t_s.card, (x' i - y' i)) *
              (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, (x' i - y' j) * (x' j - y' i)))) =
        ((2 : ℂ) ^ t_s.card / ∏ i : Fin t_s.card, (x' i - y' i)) *
          ((∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, (x' j - x' i) * (y' i - y' j)) /
            (∏ i : Fin t_s.card, ∏ j ∈ Finset.Ioi i, (x' i - y' j) * (x' j - y' i))) := by
      ring
    rw [hsplit_den, hnum_split, hprod_diag, ← hsqrt_prod]
    congr 1; rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_div_distrib (s := Finset.Ioi i)
      (f := fun j ↦ (x' j - x' i) * (y' i - y' j))
      (g := fun j ↦ (x' i - y' j) * (x' j - y' i))).symm
  rw [hF, hF', det_diagonal_add_eq_sum, det_diagonal_add_eq_sum]
  have hterm : ∀ s : Finset (Fin M),
      (∏ a ∈ s, d' a) * A.principalMinor sᶜ =
        (∏ a : Fin M, (E a * Complex.exp (-(φ_vec a : ℂ)))) *
          conj ((∏ a ∈ sᶜ, d a) * A.principalMinor (sᶜ)ᶜ) := by
    intro s
    have hW_conj : ∀ a : Fin M, conj (W a) = W a := fun a ↦ by
      simp only [W, map_prod, Complex.conj_ofReal]
    have hE_conj : ∀ a : Fin M, conj (E a) = (E a)⁻¹ := fun a ↦ by
      dsimp only [E]; rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hW_split : ∀ t_s : Finset (Fin M),
        (∏ a ∈ t_s, W a) =
          (∏ a ∈ t_s, ∏ b ∈ t_s.erase a,
            (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)) *
          (∏ a ∈ t_s, ∏ b ∈ t_sᶜ,
            (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)) := by
      intro t_s; dsimp only [W]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun b hb1 hb2 ↦
        (Finset.mem_compl.mp hb2) (Finset.mem_of_mem_erase hb1))]
      congr 1; ext b; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl,
        Finset.mem_univ, and_true]
      by_cases hba : b = a
      · subst hba; simp [ha]
      · simp [hba, em]
    have hcross : (∏ a ∈ s, ∏ b ∈ sᶜ,
          (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)) =
        ∏ a ∈ sᶜ, ∏ b ∈ s,
          (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ) := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ by
        rw [matsunoInteractionExp_symm (c_vec a)]
    rw [hminor sᶜ, hminor (sᶜ)ᶜ, compl_compl]
    simp only [d, d', map_mul, map_prod, map_div₀, map_one, Complex.conj_ofReal, hW_conj,
      hE_conj, Finset.prod_mul_distrib]
    rw [hW_split s, hW_split sᶜ, hcross, compl_compl]
    have hE_split : (∏ a : Fin M, E a) * (∏ a : Fin M, Complex.exp (-(φ_vec a : ℂ))) =
        ((∏ a ∈ s, E a) * (∏ a ∈ s, Complex.exp (-(φ_vec a : ℂ)))) *
          ((∏ a ∈ sᶜ, E a) * (∏ a ∈ sᶜ, Complex.exp (-(φ_vec a : ℂ)))) := by
      have h1 : (∏ a : Fin M, E a) = (∏ a ∈ s, E a) * (∏ a ∈ sᶜ, E a) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      have h2 : (∏ a : Fin M, Complex.exp (-(φ_vec a : ℂ))) =
          (∏ a ∈ s, Complex.exp (-(φ_vec a : ℂ))) * (∏ a ∈ sᶜ, Complex.exp (-(φ_vec a : ℂ))) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [h1, h2]; ring
    have hsc_inv : ((∏ a ∈ sᶜ, (E a)⁻¹) * (∏ a ∈ sᶜ, conj (Complex.exp (φ_vec a : ℂ)))) *
        ((∏ a ∈ sᶜ, E a) * (∏ a ∈ sᶜ, Complex.exp (-(φ_vec a : ℂ)))) = 1 := by
      have hc : ∀ a : Fin M, conj (Complex.exp (φ_vec a : ℂ)) = Complex.exp (φ_vec a : ℂ) :=
        fun a ↦ by rw [← Complex.exp_conj, Complex.conj_ofReal]
      simp_rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      have hE_inv : (E a)⁻¹ * Complex.exp (φ_vec a : ℂ) * (E a * Complex.exp (-(φ_vec a : ℂ))) =
          ((E a)⁻¹ * E a) * (Complex.exp (φ_vec a : ℂ) * Complex.exp (-(φ_vec a : ℂ))) := by ring
      rw [hE_inv, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero]
    rw [hE_split]
    let kS := ∏ x ∈ s, 1 / (k_vec x : ℂ)
    let kC := ∏ x ∈ sᶜ, 1 / (k_vec x : ℂ)
    let ES := (∏ x ∈ s, E x) * ∏ x ∈ s, Complex.exp (-(φ_vec x : ℂ))
    let EC := (∏ x ∈ sᶜ, E x) * ∏ x ∈ sᶜ, Complex.exp (-(φ_vec x : ℂ))
    let EC' := (∏ x ∈ sᶜ, (E x)⁻¹) * ∏ x ∈ sᶜ, conj (Complex.exp (φ_vec x : ℂ))
    let wS := ∏ a ∈ s, ∏ b ∈ s.erase a,
      (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)
    let wC := ∏ a ∈ sᶜ, ∏ b ∈ sᶜ.erase a,
      (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)
    let wSC := ∏ a ∈ sᶜ, ∏ b ∈ s,
      (Real.sqrt (matsunoInteractionExp (c_vec a) (c_vec b) (k_vec a) (k_vec b)) : ℂ)
    change kS * ES * (wS * wSC) * (kC * wC) = ES * EC * (kC * EC' * (wC * wSC) * (kS * wS))
    linear_combination -((ES * (kC * kS * wC * wS * wSC)) * hsc_inv)
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← map_sum]
  congr 1
  · have hEprod : (∏ a : Fin M, E a * Complex.exp (-(φ_vec a : ℂ))) =
        ∏ a : Fin M, Complex.exp (I * (k_vec a : ℂ) *
          (twCoord (c0 (k_vec a) (φ_vec a)) (x_vec a) x t : ℂ) - (φ_vec a : ℂ)) :=
      Finset.prod_congr rfl fun a _ ↦ by
        dsimp only [E, c_vec]; rw [sub_eq_add_neg, Complex.exp_add]
    rw [hEprod, ← Complex.exp_sum]
  · congr 1
    let complEquiv : Finset (Fin M) ≃ Finset (Fin M) :=
      { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
    exact Fintype.sum_equiv complEquiv
      (fun s : Finset (Fin M) ↦ (∏ a ∈ sᶜ, d a) * A.principalMinor (sᶜ)ᶜ)
      (fun s : Finset (Fin M) ↦ (∏ a ∈ s, d a) * A.principalMinor sᶜ) fun s ↦ by
        simp only [complEquiv, Equiv.coe_fn_mk, compl_compl]

/-- Differentiability of `x ↦ det (matsunoPeriodicMatF ... x t)` on `ℝ`. -/
theorem differentiableAt_det_matsunoPeriodicMatF_x {M : ℕ}
    (k_vec φ_vec x_vec : Fin M → ℝ) (x t : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ (matsunoPeriodicMatF k_vec φ_vec x_vec y t).det) x := by
  have hfun : (fun y : ℝ ↦ (matsunoPeriodicMatF k_vec φ_vec x_vec y t).det) =
      fun y : ℝ ↦ ∑ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ a : Fin M, matsunoPeriodicMatF k_vec φ_vec x_vec y t (σ a) a := by
    ext y; rw [Matrix.det_apply]; simp only [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_finsetProd fun a _ ↦ ?_
  by_cases ha : σ a = a
  · simp only [matsunoPeriodicMatF_def, Matrix.of_apply, ha, ↓reduceIte]
    have htw : DifferentiableAt ℝ
        (fun y : ℝ ↦ (twCoord (c0 (k_vec a) (φ_vec a)) (x_vec a) y t : ℂ)) x := by
      simpa only [twCoordC_ofReal] using (hasDerivAt_twCoordC_x _ _ x t).differentiableAt
    exact (((((htw.const_mul _).add_const _).cexp).const_mul _).mul_const _).add_const _
  · simp only [matsunoPeriodicMatF_def, Matrix.of_apply, ha, ↓reduceIte, zero_add]
    exact differentiableAt_const _

/-- Matsuno's multi-periodic Hirota wave identity and reality. -/
theorem matsunoPeriodic_hirotaWaveC_eq_log_conj {M : ℕ} (k_vec φ_vec x_vec : Fin M → ℝ)
    (hkφ : ∀ a : Fin M, 0 < k_vec a * φ_vec a)
    (hsep : ∀ a b : Fin M, a ≠ b →
      (|k_vec a| + |k_vec b|) ^ 2 < (c0 (k_vec a) (φ_vec a) - c0 (k_vec b) (φ_vec b)) ^ 2)
    {x t : ℝ} (hdet : (matsunoPeriodicMatF k_vec φ_vec x_vec x t).det ≠ 0) :
    hirotaWaveC
        (fun y τ ↦ (matsunoPeriodicMatF k_vec φ_vec x_vec y τ).det)
        (fun y τ ↦ (matsunoPeriodicMatF' k_vec φ_vec x_vec y τ).det) x t =
      (-(∑ a : Fin M, k_vec a) +
        2 * (deriv (fun y ↦ (matsunoPeriodicMatF k_vec φ_vec x_vec y t).det) x /
          (matsunoPeriodicMatF k_vec φ_vec x_vec x t).det).im : ℝ) := by
  let c₀t : ℝ → ℂ := fun τ ↦ Complex.exp (∑ a : Fin M,
    (-I * (k_vec a : ℂ) * ((c0 (k_vec a) (φ_vec a) * τ + x_vec a : ℝ) : ℂ) - (φ_vec a : ℂ)))
  refine hirotaWaveC_eq_of_conj_factor (c := c₀t)
    (differentiableAt_det_matsunoPeriodicMatF_x _ _ _ x t)
    hdet (Complex.exp_ne_zero _) fun y ↦ ?_
  rw [det_matsunoPeriodicMatF'_eq_conj k_vec φ_vec x_vec hkφ hsep y t]
  congr 1; dsimp only [c₀t]; rw [← Complex.exp_add]; congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [twCoord_def]; push_cast; ring

/-- Imaginary part vanishing for Matsuno's multi-periodic Hirota wave. -/
theorem matsunoPeriodic_hirotaWaveC_im_eq_zero {M : ℕ} (k_vec φ_vec x_vec : Fin M → ℝ)
    (hkφ : ∀ a : Fin M, 0 < k_vec a * φ_vec a)
    (hsep : ∀ a b : Fin M, a ≠ b →
      (|k_vec a| + |k_vec b|) ^ 2 < (c0 (k_vec a) (φ_vec a) - c0 (k_vec b) (φ_vec b)) ^ 2)
    {x t : ℝ} (hdet : (matsunoPeriodicMatF k_vec φ_vec x_vec x t).det ≠ 0) :
    (hirotaWaveC
      (fun y τ ↦ (matsunoPeriodicMatF k_vec φ_vec x_vec y τ).det)
      (fun y τ ↦ (matsunoPeriodicMatF' k_vec φ_vec x_vec y τ).det) x t).im = 0 := by
  rw [matsunoPeriodic_hirotaWaveC_eq_log_conj k_vec φ_vec x_vec hkφ hsep hdet, ofReal_im]

end Papers.arxiv_2312_10268

end
