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

public import Papers.arxiv_2312_10268.MultiBreatherLogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 1: Multi-Breather Hirota Bilinear Identity and Benjamin–Ono PDE Proof

This module proves Theorem 1 of Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers
of the Benjamin–Ono equation on the traveling periodic background* (`arXiv:2312.10268v1`),
establishing that the $(N + 1) \times (N + 1)$ multi-breather determinant pair `(multiBreatherF,
multiBreatherF')` satisfies the Hirota bilinear equation `IsHirotaBilinear` (Eq. (10)) and yields
a classical real bounded solution `IsBOSolution` of the Benjamin–Ono equation (Eq. (1)), under
standard Lean axioms. It also verifies that the $N = 0$ specialization reduces identically to the
traveling periodic wave `periodicWave`.

## Main declarations

- `Papers.arxiv_2312_10268.hasDerivAt_param_z_entries` and
  `Papers.arxiv_2312_10268.hasDerivAt_param_t_entries`: entrywise complex `z`- and real `t`-
  derivatives of the parametric unscaled matrix `multiBreatherUnscaledParamC`.
- `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherF'_t`,
  `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherF_t`,
  `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherF_x`, and
  `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherF'_x`: temporal and spatial derivatives of the
  multi-breather Hirota determinants via trace formulas.
- `Papers.arxiv_2312_10268.multiBreatherF_isHirotaBilinear`: proof of `IsHirotaBilinear` via
  Sylvester Identities I–III.
- `Papers.arxiv_2312_10268.multiBreather_isBOSolution` and
  `Papers.arxiv_2312_10268.theorem1_multiBreather`: Theorem 1 proof of `IsBOSolution`, reality,
  and global boundedness for all `N : ℕ` and all admissible distinct speeds `c j > 0` with
  `|c j - c0 k φ| > k`.
- `Papers.arxiv_2312_10268.multiBreather_zero_eq_periodicWave`: exact `N = 0` specialization to
  the traveling periodic wave `periodicWave`.

## Source correspondence

- `BObreathersRev.tex`, lines 157–187 (Theorem 1) and
  lines 507–517 (Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

/-! ### 1. Parametric Matrix Derivatives and Determinant Trace Formulas -/

private noncomputable def unscaledDerivZTParamC {N : ℕ} (k φ ξ₀ : ℝ) (s : ℝ) (z : ℂ)
    (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases
    ((k : ℂ) * (c0 k φ : ℂ) *
      Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
    (fun _ ↦ 0))

/-- Entrywise complex `z`-derivative of `multiBreatherUnscaledParamC`. -/
theorem hasDerivAt_param_z_entries {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (hk : 0 < k) (s : ℝ) (z : ℂ) (t : ℝ) (a b : Fin (N + 1)) :
    HasDerivAt (fun w : ℂ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ s w t a b)
      (unscaledDerivZParamC (N := N) k φ ξ₀ s z t a b) z := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simp only [multiBreatherUnscaledParamC_def, unscaledDerivZParamC_def, Matrix.of_apply,
      Matrix.diagonal_apply_eq, Fin.cases_zero]
    have hexp : HasDerivAt
        (fun w : ℂ ↦ Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ w t + (s * φ : ℂ)))
        (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
        z := by
      have h1 := ((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
        (s * φ : ℂ)
      simpa [mul_one, mul_comm] using h1.cexp
    refine ((hexp.const_add 1).div_const (k : ℂ)).congr_deriv ?_
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hk_ne]
  · simp only [multiBreatherUnscaledParamC_def, unscaledDerivZParamC_def, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero m).symm, Fin.cases_zero, Fin.cases_succ]
    exact hasDerivAt_const z _
  · simp only [multiBreatherUnscaledParamC_def, unscaledDerivZParamC_def, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j), Fin.cases_zero, Fin.cases_succ]
    exact hasDerivAt_const z _
  · by_cases hjm : j = m
    · subst hjm
      simp only [multiBreatherUnscaledParamC_def, unscaledDerivZParamC_def, Matrix.of_apply,
        Matrix.diagonal_apply_eq, Fin.cases_succ, ↓reduceIte]
      simpa using ((((hasDerivAt_twCoordC_z (c j) (x₀ j) z t).const_mul (-I)).sub_const
        ((s * (c j)⁻¹ : ℝ) : ℂ)).sub_const
        ((2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) : ℂ))
    · simp only [multiBreatherUnscaledParamC_def, unscaledDerivZParamC_def, Matrix.of_apply,
        Matrix.diagonal_apply_ne _ (Fin.succ_inj.not.mpr hjm), Fin.cases_succ, hjm, ↓reduceIte]
      exact hasDerivAt_const z _

private lemma hasDerivAt_param_x_entries {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (hk : 0 < k) (s : ℝ) (x t : ℝ) (a b : Fin (N + 1)) :
    HasDerivAt (fun y : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t a b)
      (unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t a b) x :=
  (hasDerivAt_param_z_entries ξ₀ c x₀ hk s (x : ℂ) t a b).comp_ofReal

/-- Entrywise real `t`-derivative of `multiBreatherUnscaledParamC`. -/
theorem hasDerivAt_param_t_entries {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (hk : 0 < k) (s : ℝ) (z : ℂ) (t : ℝ) (a b : Fin (N + 1)) :
    HasDerivAt (fun τ : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z τ a b)
      (unscaledDerivTParamC k φ ξ₀ c s z t a b) t := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simp only [multiBreatherUnscaledParamC_def, unscaledDerivTParamC_def, Matrix.of_apply,
      Matrix.diagonal_apply_eq, Fin.cases_zero]
    have hexp : HasDerivAt
        (fun τ : ℝ ↦ Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z τ + (s * φ : ℂ)))
        (-I * (k : ℂ) * (c0 k φ : ℂ) *
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ))) t := by
      have h1 := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
        (s * φ : ℂ)
      refine h1.cexp.congr_deriv ?_; ring
    refine ((hexp.const_add 1).div_const (k : ℂ)).congr_deriv ?_
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hk_ne]
  · simp only [multiBreatherUnscaledParamC_def, unscaledDerivTParamC_def, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero m).symm, Fin.cases_zero, Fin.cases_succ]
    exact hasDerivAt_const t _
  · simp only [multiBreatherUnscaledParamC_def, unscaledDerivTParamC_def, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j), Fin.cases_zero, Fin.cases_succ]
    exact hasDerivAt_const t _
  · by_cases hjm : j = m
    · subst hjm
      simp only [multiBreatherUnscaledParamC_def, unscaledDerivTParamC_def, Matrix.of_apply,
        Matrix.diagonal_apply_eq, Fin.cases_succ, ↓reduceIte]
      have h1 := (((hasDerivAt_twCoordC_t (c j) (x₀ j) z t).const_mul (-I)).sub_const
        ((s * (c j)⁻¹ : ℝ) : ℂ)).sub_const ((2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) : ℂ)
      refine h1.congr_deriv ?_; ring
    · simp only [multiBreatherUnscaledParamC_def, unscaledDerivTParamC_def, Matrix.of_apply,
        Matrix.diagonal_apply_ne _ (Fin.succ_inj.not.mpr hjm), Fin.cases_succ, hjm, ↓reduceIte]
      exact hasDerivAt_const t _

private lemma hasDerivAt_derivTParamC_x_entries {N : ℕ} (k φ ξ₀ : ℝ) (c : Fin N → ℝ)
    (s x t : ℝ) (a b : Fin (N + 1)) :
    HasDerivAt (fun y : ℝ ↦ unscaledDerivTParamC k φ ξ₀ c s (y : ℂ) t a b)
      (unscaledDerivZTParamC k φ ξ₀ s (x : ℂ) t a b) x := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simp only [unscaledDerivTParamC_def, unscaledDerivZTParamC, Matrix.diagonal_apply_eq,
      Fin.cases_zero]
    have h1 := (((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ (x : ℂ) t).comp_ofReal.const_mul
      (I * (k : ℂ))).add_const (s * φ : ℂ)).cexp.const_mul (-I * (c0 k φ : ℂ))
    refine h1.congr_deriv ?_
    ring_nf; rw [I_sq]; ring
  · simp only [unscaledDerivTParamC_def, unscaledDerivZTParamC,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero m).symm]
    exact hasDerivAt_const x _
  · simp only [unscaledDerivTParamC_def, unscaledDerivZTParamC,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)]
    exact hasDerivAt_const x _
  · by_cases hjm : j = m
    · subst hjm
      simp only [unscaledDerivTParamC_def, unscaledDerivZTParamC, Matrix.diagonal_apply_eq,
        Fin.cases_succ]
      exact hasDerivAt_const x _
    · simp only [unscaledDerivTParamC_def, unscaledDerivZTParamC,
        Matrix.diagonal_apply_ne _ (Fin.succ_inj.not.mpr hjm)]
      exact hasDerivAt_const x _

private lemma hasDerivAt_derivZParamC_t_entries {N : ℕ} (k φ ξ₀ : ℝ) (s : ℝ) (z : ℂ) (t : ℝ)
    (a b : Fin (N + 1)) :
    HasDerivAt (fun τ : ℝ ↦ unscaledDerivZParamC (N := N) k φ ξ₀ s z τ a b)
      (unscaledDerivZTParamC k φ ξ₀ s z t a b) t := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simp only [unscaledDerivZParamC_def, unscaledDerivZTParamC, Matrix.diagonal_apply_eq,
      Fin.cases_zero]
    have h1 := (((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
      (s * φ : ℂ)).cexp.const_mul I
    refine h1.congr_deriv ?_
    have hI : I * I = (-1 : ℂ) := I_mul_I
    linear_combination -(k : ℂ) * (c0 k φ : ℂ) *
      Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)) * hI
  · simp only [unscaledDerivZParamC_def, unscaledDerivZTParamC,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero m).symm]
    exact hasDerivAt_const t _
  · simp only [unscaledDerivZParamC_def, unscaledDerivZTParamC,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)]
    exact hasDerivAt_const t _
  · by_cases hjm : j = m
    · subst hjm
      simp only [unscaledDerivZParamC_def, unscaledDerivZTParamC, Matrix.diagonal_apply_eq,
        Fin.cases_succ]
      exact hasDerivAt_const t _
    · simp only [unscaledDerivZParamC_def, unscaledDerivZTParamC,
        Matrix.diagonal_apply_ne _ (Fin.succ_inj.not.mpr hjm)]
      exact hasDerivAt_const t _

private lemma hasDerivAt_inv_mul_trace {m : ℕ}
    {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {A' B' : Matrix (Fin m) (Fin m) ℂ} {z : ℝ} (hU : IsUnit (A z))
    (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (A' i j) z)
    (hB : ∀ i j, HasDerivAt (fun w ↦ B w i j) (B' i j) z) :
    HasDerivAt (fun w ↦ ((A w)⁻¹ * B w).trace)
      ((-(A z)⁻¹ * A' * (A z)⁻¹ * B z + (A z)⁻¹ * B').trace) z := by
  have hfun : (fun w ↦ ((A w)⁻¹ * B w).trace) =
      fun w ↦ ∑ i : Fin m, ∑ j : Fin m, (A w)⁻¹ i j * B w j i := by
    ext w; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hfun]
  refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_inv_apply_of_entries hU hA i j).mul (hB j i)).congr_deriv ?_
  have h1 : ∀ i : Fin m, (-(A z)⁻¹ * A' * (A z)⁻¹ * B z) i i =
      ∑ j : Fin m, (-(A z)⁻¹ * A' * (A z)⁻¹) i j * B z j i :=
    fun i ↦ by rw [Matrix.mul_apply]
  have h2 : ∀ i : Fin m, ((A z)⁻¹ * B') i i = ∑ j : Fin m, (A z)⁻¹ i j * B' j i :=
    fun i ↦ by rw [Matrix.mul_apply]
  change ∑ i : Fin m, ∑ j : Fin m,
      ((-(A z)⁻¹ * A' * (A z)⁻¹) i j * B z j i + (A z)⁻¹ i j * B' j i) =
    ∑ i : Fin m, ((-(A z)⁻¹ * A' * (A z)⁻¹ * B z) i i + ((A z)⁻¹ * B') i i)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h1 i, h2 i, Finset.sum_add_distrib]

/-- Real `t`-derivative of `multiBreatherF'` via `Tr((M')⁻¹ ∂_t M')`. -/
theorem hasDerivAt_multiBreatherF'_t {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ x τ)
      (multiBreatherF' k φ ξ₀ c x₀ x t *
        ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t)⁻¹ *
          unscaledDerivTParamC k φ ξ₀ c (-1) (x : ℂ) t).trace) t := by
  have hfun : (fun τ : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ x τ) =
      fun τ ↦ (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) τ).det :=
    funext fun τ ↦ multiBreatherF'_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos x τ
  rw [hfun]
  have hU := isUnit_multiBreatherUnscaledMatM'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
    (z := (x : ℂ)) le_rfl t
  have hdet := hasDerivAt_det_of_entries_isUnit (𝕜' := ℝ) (𝕜 := ℂ)
    (A := fun τ : ℝ ↦ multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) τ) hU
    (hasDerivAt_param_t_entries ξ₀ c x₀ hk (-1) (x : ℂ) t)
  refine (hdet.const_mul ((k : ℂ) * (∏ j : Fin N, (c j : ℂ)))).congr_deriv ?_
  rw [multiBreatherF'_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos x t]; ring

/-- Real `t`-derivative of `multiBreatherF` via `Tr(M⁻¹ ∂_t M)`. -/
theorem hasDerivAt_multiBreatherF_t {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ multiBreatherF k φ ξ₀ c x₀ x τ)
      (multiBreatherF k φ ξ₀ c x₀ x t *
        ((multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t)⁻¹ *
          unscaledDerivTParamC k φ ξ₀ c 1 (x : ℂ) t).trace) t := by
  have hfun : (fun τ : ℝ ↦ multiBreatherF k φ ξ₀ c x₀ x τ) =
      fun τ ↦ (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) τ).det :=
    funext fun τ ↦ multiBreatherF_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos x τ
  rw [hfun]
  have hU := isUnit_multiBreatherUnscaledMatMC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
    (z := (x : ℂ)) le_rfl t
  have hdet := hasDerivAt_det_of_entries_isUnit (𝕜' := ℝ) (𝕜 := ℂ)
    (A := fun τ : ℝ ↦ multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) τ) hU
    (hasDerivAt_param_t_entries ξ₀ c x₀ hk 1 (x : ℂ) t)
  refine (hdet.const_mul ((k : ℂ) * (∏ j : Fin N, (c j : ℂ)))).congr_deriv ?_
  rw [multiBreatherF_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos x t]; ring

/-- Real `x`-derivative of `multiBreatherF` via `Tr(M⁻¹ ∂_x M)`. -/
theorem hasDerivAt_multiBreatherF_x {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ multiBreatherF k φ ξ₀ c x₀ y t)
      (multiBreatherF k φ ξ₀ c x₀ x t *
        ((multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t)⁻¹ *
          unscaledDerivZParamC k φ ξ₀ 1 (x : ℂ) t).trace) x := by
  have hfun : (fun y : ℝ ↦ multiBreatherF k φ ξ₀ c x₀ y t) =
      fun y : ℝ ↦ (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (y : ℂ) t).det :=
    funext fun y ↦ multiBreatherF_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos y t
  rw [hfun]
  have hU := isUnit_multiBreatherUnscaledMatMC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
    (z := (x : ℂ)) le_rfl t
  have hdet := hasDerivAt_det_of_entries_isUnit (𝕜' := ℝ) (𝕜 := ℂ)
    (A := fun y : ℝ ↦ multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (y : ℂ) t) hU
    (hasDerivAt_param_x_entries ξ₀ c x₀ hk 1 x t)
  refine (hdet.const_mul ((k : ℂ) * (∏ j : Fin N, (c j : ℂ)))).congr_deriv ?_
  rw [multiBreatherF_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos x t]; ring

/-- Real `x`-derivative of `multiBreatherF'` via `Tr((M')⁻¹ ∂_x M')`. -/
theorem hasDerivAt_multiBreatherF'_x {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t)
      (multiBreatherF' k φ ξ₀ c x₀ x t *
        ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t)⁻¹ *
          unscaledDerivZParamC k φ ξ₀ (-1) (x : ℂ) t).trace) x := by
  have h1 := (hasDerivAt_multiBreatherF'C_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
    (z := (x : ℂ)) le_rfl t).comp_ofReal
  simpa only [multiBreatherF'_def, multiBreatherMatF'_def, multiBreatherF'C_def,
    multiBreatherLogDerivC_def] using h1

/-! ### 2. Sylvester Trace Reduction and Theorem 1 Proof -/

private lemma isUnit_multiBreatherUnscaledParamC_real {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ)
    {c : Fin N → ℝ} (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (x t : ℝ) :
    IsUnit (multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t) := by
  rcases hs with rfl | rfl
  · exact isUnit_multiBreatherUnscaledMatMC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj le_rfl t
  · exact isUnit_multiBreatherUnscaledMatM'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj le_rfl t

private lemma trace_sylvesterDiagL_sub_R {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) :
    (sylvesterDiagL k φ c - sylvesterDiagR k φ c).trace = 2 * (k : ℂ) := by
  rw [Matrix.trace, Fin.sum_univ_succ]
  have h0 : sylvesterDiagL k φ c 0 0 - sylvesterDiagR k φ c 0 0 = 2 * (k : ℂ) := by
    have hL : sylvesterDiagL k φ c 0 0 = ((c0 k φ + k : ℝ) : ℂ) := by
      change Matrix.diagonal (Fin.cases ((c0 k φ + k : ℝ) : ℂ) (fun j ↦ (c j : ℂ))) 0 0 = _
      rw [Matrix.diagonal_apply_eq, Fin.cases_zero]
    have hR : sylvesterDiagR k φ c 0 0 = ((c0 k φ - k : ℝ) : ℂ) := by
      change Matrix.diagonal (Fin.cases ((c0 k φ - k : ℝ) : ℂ) (fun j ↦ (c j : ℂ))) 0 0 = _
      rw [Matrix.diagonal_apply_eq, Fin.cases_zero]
    rw [hL, hR]; push_cast; ring
  have hs : ∀ j : Fin N, sylvesterDiagL k φ c j.succ j.succ -
      sylvesterDiagR k φ c j.succ j.succ = 0 := fun j ↦ by
    have hL : sylvesterDiagL k φ c j.succ j.succ = (c j : ℂ) := by
      change Matrix.diagonal (Fin.cases ((c0 k φ + k : ℝ) : ℂ) (fun m ↦ (c m : ℂ)))
        j.succ j.succ = _
      rw [Matrix.diagonal_apply_eq, Fin.cases_succ]
    have hR : sylvesterDiagR k φ c j.succ j.succ = (c j : ℂ) := by
      change Matrix.diagonal (Fin.cases ((c0 k φ - k : ℝ) : ℂ) (fun m ↦ (c m : ℂ)))
        j.succ j.succ = _
      rw [Matrix.diagonal_apply_eq, Fin.cases_succ]
    rw [hL, hR, sub_self]
  change (sylvesterDiagL k φ c 0 0 - sylvesterDiagR k φ c 0 0) +
      ∑ j : Fin N, (sylvesterDiagL k φ c j.succ j.succ -
        sylvesterDiagR k φ c j.succ j.succ) = 2 * (k : ℂ)
  rw [h0]
  simp only [hs, Finset.sum_const_zero, add_zero]

private lemma trace_inv_mul_derivZ_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (x t : ℝ) :
    ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t)⁻¹ *
        unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t).trace =
      I * ((k : ℂ) - ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t)⁻¹ *
        allOnesMat (N + 1)).trace) := by
  let M := multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t
  let R := M⁻¹
  let DL := sylvesterDiagL k φ c
  let DR := sylvesterDiagR k φ c
  let J := allOnesMat (N + 1)
  let Mz := unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t
  have hU := isUnit_multiBreatherUnscaledParamC_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hs x t
  have hUdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hU
  have hRM : R * M = 1 := Matrix.nonsing_inv_mul M hUdet
  have hMR : M * R = 1 := Matrix.mul_nonsing_inv M hUdet
  have hsylv := congrArg (R * ·) (sylvester_deriv_z_param ξ₀ x₀ hk hc_gap hc_inj s (x : ℂ) t)
  have hLHS : R * (DL * M - M * DR - (2 : ℂ) • J) = R * DL * M - DR - (2 : ℂ) • (R * J) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hRM, Matrix.one_mul]
  have hRHS : R * ((-2 * I) • Mz) = (-2 * I) • (R * Mz) := Matrix.mul_smul _ _ _
  rw [hLHS, hRHS] at hsylv
  have htr := congrArg Matrix.trace hsylv
  have htr_conj : (R * DL * M).trace = DL.trace := by
    rw [Matrix.trace_mul_comm (R * DL) M, ← Matrix.mul_assoc, hMR, Matrix.one_mul]
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, htr_conj, ← Matrix.trace_sub, trace_sylvesterDiagL_sub_R] at htr
  have hI : I * (-2 * I) = (2 : ℂ) := by ring_nf; rw [I_sq]; ring
  calc (R * Mz).trace = I * ((-2 * I) * (R * Mz).trace) / 2 := by
        rw [← mul_assoc, hI]; ring
    _ = I * (2 * (k : ℂ) - 2 * (R * J).trace) / 2 := by rw [htr]
    _ = I * ((k : ℂ) - (R * J).trace) := by ring

private lemma two_mul_deriv_logDerivZ_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (x t : ℝ) :
    let R := (multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t)⁻¹
    let DL := sylvesterDiagL k φ c
    let DR := sylvesterDiagR k φ c
    let J := allOnesMat (N + 1)
    2 * deriv (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)⁻¹ *
        unscaledDerivZParamC (N := N) k φ ξ₀ s (y : ℂ) t).trace) x =
      -(R * DL * J).trace + (DR * R * J).trace + 2 * (R * J).trace ^ 2 := by
  intro R DL DR J
  have hU := isUnit_multiBreatherUnscaledParamC_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hs x t
  have hUdet : IsUnit (multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hRM : R * multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t = 1 :=
    Matrix.nonsing_inv_mul _ hUdet
  have hMR : multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t * R = 1 :=
    Matrix.mul_nonsing_inv _ hUdet
  have hRJ_d : HasDerivAt
      (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)⁻¹ * J).trace)
      ((-(R * unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t * R * J) + R * 0).trace) x := by
    refine (hasDerivAt_inv_mul_trace
      (A := fun y : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)
      (B := fun _ : ℝ ↦ J) hU (hasDerivAt_param_x_entries ξ₀ c x₀ hk s x t)
      (fun i j ↦ hasDerivAt_const x _)).congr_deriv ?_
    congr 1
    simp only [Matrix.neg_mul]
    rfl
  have hfun : (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)⁻¹ *
        unscaledDerivZParamC (N := N) k φ ξ₀ s (y : ℂ) t).trace) =
      fun y : ℝ ↦ I * ((k : ℂ) -
        ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)⁻¹ * J).trace) :=
    funext fun y ↦ trace_inv_mul_derivZ_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hs y t
  have hlog_d : HasDerivAt
      (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)⁻¹ *
        unscaledDerivZParamC (N := N) k φ ξ₀ s (y : ℂ) t).trace)
      (I * (R * unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t * R * J).trace) x := by
    rw [hfun]
    have hd := (hRJ_d.const_sub (k : ℂ)).const_mul I
    refine hd.congr_deriv ?_
    simp only [Matrix.mul_zero, add_zero, Matrix.trace_neg]
    ring
  rw [hlog_d.deriv]
  let M := multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t
  let Mz := unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t
  have hsylv := congrArg (fun X ↦ R * X * (R * J))
    (sylvester_deriv_z_param ξ₀ x₀ hk hc_gap hc_inj s (x : ℂ) t)
  have hLHS : R * (DL * M - M * DR - (2 : ℂ) • J) * (R * J) =
      R * DL * J - DR * R * J - (2 : ℂ) • (R * J * R * J) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : R * (DL * M) * (R * J) = R * DL * J := by
      calc R * (DL * M) * (R * J) = R * DL * (M * R) * J := by simp only [Matrix.mul_assoc]
        _ = R * DL * J := by rw [hMR, Matrix.mul_one]
    have h2 : R * (M * DR) * (R * J) = DR * R * J := by
      calc R * (M * DR) * (R * J) = (R * M) * DR * R * J := by simp only [Matrix.mul_assoc]
        _ = DR * R * J := by rw [hRM, Matrix.one_mul]
    have h3 : R * J * (R * J) = R * J * R * J := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h3]
  have hRHS : R * ((-2 * I) • Mz) * (R * J) = (-2 * I) • (R * Mz * R * J) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hLHS, hRHS] at hsylv
  have htr := congrArg Matrix.trace hsylv
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, trace_mul_allOnesMat_mul_allOnesMat R R] at htr
  change 2 * (I * (R * Mz * R * J).trace) =
    -(R * DL * J).trace + (DR * R * J).trace + 2 * (R * J).trace ^ 2
  linear_combination htr

private lemma two_mul_I_sub_logDerivT_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    let R := (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t)⁻¹
    let R' := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t)⁻¹
    let DL := sylvesterDiagL k φ c
    let DR := sylvesterDiagR k φ c
    let J := allOnesMat (N + 1)
    2 * I * (((R' * unscaledDerivTParamC k φ ξ₀ c (-1) (x : ℂ) t).trace) -
        ((R * unscaledDerivTParamC k φ ξ₀ c 1 (x : ℂ) t).trace)) =
      (R * DL * J).trace + (DR * R * J).trace -
        ((R' * DL * J).trace + (DR * R' * J).trace) := by
  intro R R' DL DR J
  have hstep : ∀ {s : ℝ}, (s = 1 ∨ s = -1) →
      let Ms := multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t
      let Rs := Ms⁻¹
      (DL ^ 2).trace - (DR ^ 2).trace -
        2 * ((Rs * DL * J).trace + (DR * Rs * J).trace) =
        (4 * I) * (Rs * unscaledDerivTParamC k φ ξ₀ c s (x : ℂ) t).trace := fun {s} hs ↦ by
    intro Ms Rs
    have hU := isUnit_multiBreatherUnscaledParamC_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hs x t
    have hUdet : IsUnit Ms.det := (Matrix.isUnit_iff_isUnit_det Ms).mp hU
    have hRM : Rs * Ms = 1 := Matrix.nonsing_inv_mul Ms hUdet
    have hMR : Ms * Rs = 1 := Matrix.mul_nonsing_inv Ms hUdet
    have hsylv := congrArg (Rs * ·) (sylvester_deriv_t_param ξ₀ x₀ hk hc_gap hc_inj s (x : ℂ) t)
    have hLHS : Rs * (DL ^ 2 * Ms - Ms * DR ^ 2 - (2 : ℂ) • (DL * J + J * DR)) =
        Rs * DL ^ 2 * Ms - DR ^ 2 - (2 : ℂ) • (Rs * DL * J + Rs * J * DR) := by
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hRM,
        Matrix.one_mul]
    have hRHS : Rs * ((4 * I) • unscaledDerivTParamC k φ ξ₀ c s (x : ℂ) t) =
        (4 * I) • (Rs * unscaledDerivTParamC k φ ξ₀ c s (x : ℂ) t) := Matrix.mul_smul _ _ _
    rw [hLHS, hRHS] at hsylv
    have htr := congrArg Matrix.trace hsylv
    have htr1 : (Rs * DL ^ 2 * Ms).trace = (DL ^ 2).trace := by
      rw [Matrix.trace_mul_comm (Rs * DL ^ 2) Ms, ← Matrix.mul_assoc, hMR, Matrix.one_mul]
    have htr2 : (Rs * J * DR).trace = (DR * Rs * J).trace := by
      rw [Matrix.trace_mul_comm (Rs * J) DR, Matrix.mul_assoc]
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr1, htr2] at htr
    exact htr
  have h1 := hstep (Or.inl rfl)
  have h2 := hstep (Or.inr rfl)
  dsimp only [R, R', DL, DR, J] at h1 h2 ⊢
  rw [multiBreatherUnscaledMatMC_eq_param, multiBreatherUnscaledMatM'C_eq_param]
  linear_combination (h1 - h2) / 2

private lemma sylvester_one_trace_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    let R := (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t)⁻¹
    let R' := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t)⁻¹
    let DL := sylvesterDiagL k φ c
    let DR := sylvesterDiagR k φ c
    let J := allOnesMat (N + 1)
    (R * DL * J).trace - (DR * R' * J).trace = 2 * (R * J).trace * (R' * J).trace := by
  intro R R' DL DR J
  let M := multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t
  let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t
  have hUM := isUnit_multiBreatherUnscaledMatMC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (z := (x : ℂ))
    le_rfl t
  have hUM' := isUnit_multiBreatherUnscaledMatM'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (z := (x : ℂ))
    le_rfl t
  have hRM : R * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hUM)
  have hM'R' : M' * R' = 1 := Matrix.mul_nonsing_inv M' ((Matrix.isUnit_iff_isUnit_det M').mp hUM')
  have hsylv := congrArg (fun X ↦ R * X * (R' * J))
    (sylvester_unscaled_diff ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (x : ℂ) t)
  have hLHS : R * (DL * M' - M * DR) * (R' * J) = R * DL * J - DR * R' * J := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : R * (DL * M') * (R' * J) = R * DL * J := by
      calc R * (DL * M') * (R' * J) = R * DL * (M' * R') * J := by simp only [Matrix.mul_assoc]
        _ = R * DL * J := by rw [hM'R', Matrix.mul_one]
    have h2 : R * (M * DR) * (R' * J) = DR * R' * J := by
      calc R * (M * DR) * (R' * J) = (R * M) * DR * R' * J := by simp only [Matrix.mul_assoc]
        _ = DR * R' * J := by rw [hRM, Matrix.one_mul]
    rw [h1, h2]
  have hRHS : R * ((2 : ℂ) • J) * (R' * J) = (2 : ℂ) • (R * J * R' * J) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hLHS, hRHS] at hsylv
  have htr := congrArg Matrix.trace hsylv
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_mul_allOnesMat_mul_allOnesMat R R'] at htr
  linear_combination htr

/-- **Hirota Bilinear Identity for Multi-Breathers (Theorem 1)**:
for all `N : ℕ`, `k > 0`, `φ > 0`, `ξ₀ : ℝ`, `x₀ : Fin N → ℝ`, and all admissible distinct speeds
`c : Fin N → ℝ` with `c j > 0` and `|c j - c0 k φ| > k`, the determinant pair
`(multiBreatherF, multiBreatherF')` satisfies the Benjamin–Ono Hirota bilinear equation
(Eq. (10)). -/
theorem multiBreatherF_isHirotaBilinear {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    IsHirotaBilinear (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) := by
  have hf_dt : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ multiBreatherF k φ ξ₀ c x₀ x τ) t :=
    fun x t ↦ (hasDerivAt_multiBreatherF_t ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t).differentiableAt
  have hf'_dt : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ multiBreatherF' k φ ξ₀ c x₀ x τ) t :=
    fun x t ↦ (hasDerivAt_multiBreatherF'_t ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t).differentiableAt
  have hf_dx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ multiBreatherF k φ ξ₀ c x₀ y t) x :=
    fun x t ↦ (hasDerivAt_multiBreatherF_x ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t).differentiableAt
  have hf'_dx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ multiBreatherF' k φ ξ₀ c x₀ y t) x :=
    fun x t ↦ (hasDerivAt_multiBreatherF'_x ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t).differentiableAt
  have hgf_eq : ∀ y t : ℝ,
      deriv (fun z ↦ multiBreatherF k φ ξ₀ c x₀ z t) y / multiBreatherF k φ ξ₀ c x₀ y t =
        ((multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (y : ℂ) t)⁻¹ *
          unscaledDerivZParamC k φ ξ₀ 1 (y : ℂ) t).trace := fun y t ↦ by
    rw [(hasDerivAt_multiBreatherF_x ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t).deriv,
      mul_div_cancel_left₀ _ (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t)]
  have hgf'_eq : ∀ y t : ℝ,
      deriv (fun z ↦ multiBreatherF' k φ ξ₀ c x₀ z t) y / multiBreatherF' k φ ξ₀ c x₀ y t =
        ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (y : ℂ) t)⁻¹ *
          unscaledDerivZParamC k φ ξ₀ (-1) (y : ℂ) t).trace := fun y t ↦ by
    rw [← multiBreatherLogDerivC_def,
      ← multiBreatherLogDerivC_eq_deriv_div_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t]
  have hf_dxx : ∀ x t : ℝ,
      DifferentiableAt ℝ (deriv (fun y ↦ multiBreatherF k φ ξ₀ c x₀ y t)) x := fun x t ↦ by
    have hfun : deriv (fun y ↦ multiBreatherF k φ ξ₀ c x₀ y t) = fun y ↦
        multiBreatherF k φ ξ₀ c x₀ y t *
          (I * (k : ℂ) + conj (multiBreatherLogDerivC k φ ξ₀ c x₀ (y : ℂ) t)) := funext fun y ↦ by
      rw [← multiBreatherF_deriv_div_eq_conj_logDerivC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t,
        mul_div_cancel₀ _ (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t)]
    rw [hfun]
    have hgC : DifferentiableAt ℝ (fun y : ℝ ↦ multiBreatherLogDerivC k φ ξ₀ c x₀ (y : ℂ) t) x :=
      (hasDerivAt_multiBreatherLogDerivC_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
        (z := (x : ℂ)) le_rfl t).comp_ofReal.differentiableAt
    have hconj : DifferentiableAt ℝ
        (fun y : ℝ ↦ I * (k : ℂ) + conj (multiBreatherLogDerivC k φ ξ₀ c x₀ (y : ℂ) t)) x :=
      (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x hgC).const_add _
    exact (hf_dx x t).mul hconj
  have hf'_dxx : ∀ x t : ℝ,
      DifferentiableAt ℝ (deriv (fun y ↦ multiBreatherF' k φ ξ₀ c x₀ y t)) x := fun x t ↦ by
    have hfun : deriv (fun y ↦ multiBreatherF' k φ ξ₀ c x₀ y t) = fun y ↦
        multiBreatherF' k φ ξ₀ c x₀ y t * multiBreatherLogDerivC k φ ξ₀ c x₀ (y : ℂ) t :=
      funext fun y ↦ by
        rw [multiBreatherLogDerivC_eq_deriv_div_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t,
          mul_div_cancel₀ _ (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t)]
    rw [hfun]
    have hgC : DifferentiableAt ℝ (fun y : ℝ ↦ multiBreatherLogDerivC k φ ξ₀ c x₀ (y : ℂ) t) x :=
      (hasDerivAt_multiBreatherLogDerivC_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
        (z := (x : ℂ)) le_rfl t).comp_ofReal.differentiableAt
    exact (hf'_dx x t).mul hgC
  refine isHirotaBilinear_of_log_quotient_eq hf_dt hf'_dt hf_dx hf'_dx hf_dxx hf'_dxx
    (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj)
    (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj) fun x t ↦ ?_
  have hgt_eq : deriv (fun τ ↦ multiBreatherF' k φ ξ₀ c x₀ x τ) t /
      multiBreatherF' k φ ξ₀ c x₀ x t =
      ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t)⁻¹ *
        unscaledDerivTParamC k φ ξ₀ c (-1) (x : ℂ) t).trace := by
    rw [(hasDerivAt_multiBreatherF'_t ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t).deriv,
      mul_div_cancel_left₀ _ (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t)]
  have hht_eq : deriv (fun τ ↦ multiBreatherF k φ ξ₀ c x₀ x τ) t /
      multiBreatherF k φ ξ₀ c x₀ x t =
      ((multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t)⁻¹ *
        unscaledDerivTParamC k φ ξ₀ c 1 (x : ℂ) t).trace := by
    rw [(hasDerivAt_multiBreatherF_t ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t).deriv,
      mul_div_cancel_left₀ _ (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t)]
  rw [hgt_eq, hht_eq, hirotaWaveC_def, funext fun y ↦ hgf'_eq y t, funext fun y ↦ hgf_eq y t,
    hgf'_eq x t, hgf_eq x t]
  let R := (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t)⁻¹
  let R' := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t)⁻¹
  let DL := sylvesterDiagL k φ c
  let DR := sylvesterDiagR k φ c
  let J := allOnesMat (N + 1)
  have hdx_g := two_mul_deriv_logDerivZ_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (Or.inr rfl) x t
  have hdx_h := two_mul_deriv_logDerivZ_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (Or.inl rfl) x t
  have hdt := two_mul_I_sub_logDerivT_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t
  have hs1 := sylvester_one_trace_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t
  have hg_p := trace_inv_mul_derivZ_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (Or.inr rfl) x t
  have hh_p := trace_inv_mul_derivZ_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (Or.inl rfl) x t
  dsimp only [R, R', DL, DR, J] at hdx_g hdx_h hdt hs1 ⊢
  simp_rw [multiBreatherUnscaledMatMC_eq_param, multiBreatherUnscaledMatM'C_eq_param] at hdt hs1 ⊢
  have hsq :
      (I * (((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (x : ℂ) t)⁻¹ *
            unscaledDerivZParamC (N := N) k φ ξ₀ (-1) (x : ℂ) t).trace -
          ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (x : ℂ) t)⁻¹ *
            unscaledDerivZParamC (N := N) k φ ξ₀ 1 (x : ℂ) t).trace)) ^ 2 =
      (((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (x : ℂ) t)⁻¹ *
          allOnesMat (N + 1)).trace -
        ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (x : ℂ) t)⁻¹ *
          allOnesMat (N + 1)).trace) ^ 2 := by
    rw [hg_p, hh_p]
    have hI2 : I * I = (-1 : ℂ) := I_mul_I
    calc (I * (I * ((k : ℂ) - ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (x : ℂ) t)⁻¹ *
              allOnesMat (N + 1)).trace) -
            I * ((k : ℂ) - ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (x : ℂ) t)⁻¹ *
              allOnesMat (N + 1)).trace))) ^ 2
        = ((I * I) * (((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (x : ℂ) t)⁻¹ *
              allOnesMat (N + 1)).trace -
            ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (x : ℂ) t)⁻¹ *
              allOnesMat (N + 1)).trace)) ^ 2 := by ring
      _ = _ := by rw [hI2]; ring
  rw [hsq]
  linear_combination (hdt - hdx_g - hdx_h + 2 * hs1) / 2

/-- **Theorem 1 (Multi-Breather Solution of the Benjamin–Ono Equation)**:
for every `N : ℕ`, `k > 0`, `φ > 0`, `ξ₀ : ℝ`, `x₀ : Fin N → ℝ`, and admissible distinct speeds
`c : Fin N → ℝ` with `c j > 0` and `|c j - c0 k φ| > k`, the real Hirota determinant wave
`hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀)` is a classical real
bounded solution of the Benjamin–Ono equation (`IsBOSolution`). -/
theorem multiBreather_isBOSolution {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    IsBOSolution (hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀)) := by
  let gC : ℝ → ℂ → ℂ := fun t z ↦ multiBreatherLogDerivC k φ ξ₀ c x₀ z t
  let G₁ : ℝ → ℂ → ℂ := fun t z ↦ multiBreatherLogDeriv1C k φ ξ₀ c x₀ z t
  let G₂ : ℝ → ℂ → ℂ := fun t z ↦ multiBreatherLogDeriv2C k φ ξ₀ c x₀ z t
  let hC : ℝ → ℂ → ℂ := fun t z ↦ I * (k : ℂ) + conj (gC t (conj z))
  let H₁ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₁ t (conj z))
  let H₂ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₂ t (conj z))
  have hgC_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (gC t) (G₁ t z) z := fun t z hz ↦
    hasDerivAt_multiBreatherLogDerivC_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
  have hG₁_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (G₁ t) (G₂ t z) z := fun t z hz ↦
    hasDerivAt_multiBreatherLogDeriv1C_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
  have hG₂_holo : ∀ t z, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z := fun t z hz ↦
    differentiableAt_multiBreatherLogDeriv2C_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
  have hhC_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (hC t) (H₁ t z) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [hC, H₁, Function.comp_def] using
      (hgC_holo t (conj z) hz').conj_conj.const_add (I * (k : ℂ))
  have hH₁_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (H₁ t) (H₂ t z) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [Function.comp_def] using (hG₁_holo t (conj z) hz').conj_conj
  have hH₂_holo : ∀ t z, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [H₂, Function.comp_def] using
      (hG₂_holo t (conj z) hz').hasDerivAt.conj_conj.differentiableAt
  have hg_fun : ∀ t : ℝ,
      (fun y : ℝ ↦ deriv (fun z ↦ multiBreatherF' k φ ξ₀ c x₀ z t) y /
        multiBreatherF' k φ ξ₀ c x₀ y t) = fun y : ℝ ↦ gC t (y : ℂ) := fun t ↦
    funext fun y ↦
      (multiBreatherLogDerivC_eq_deriv_div_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t).symm
  have hh_fun : ∀ t : ℝ,
      (fun y : ℝ ↦ deriv (fun z ↦ multiBreatherF k φ ξ₀ c x₀ z t) y /
        multiBreatherF k φ ξ₀ c x₀ y t) = fun y : ℝ ↦ hC t (y : ℂ) := fun t ↦
    funext fun y ↦ by
      simpa only [hC, gC, Complex.conj_ofReal] using
        multiBreatherF_deriv_div_eq_conj_logDerivC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t
  have hg1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ gC t (y : ℂ)) (G₁ t (x : ℂ)) x :=
    fun x t ↦ (hgC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ hC t (y : ℂ)) (H₁ t (x : ℂ)) x :=
    fun x t ↦ (hhC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hg2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ gC t (y : ℂ))) (G₂ t (x : ℂ)) x :=
    fun x t ↦ by
      rw [show deriv (fun y : ℝ ↦ gC t (y : ℂ)) = fun y : ℝ ↦ G₁ t (y : ℂ) from
        funext fun y ↦ (hg1_deriv y t).deriv]
      exact (hG₁_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ hC t (y : ℂ))) (H₂ t (x : ℂ)) x :=
    fun x t ↦ by
      rw [show deriv (fun y : ℝ ↦ hC t (y : ℂ)) = fun y : ℝ ↦ H₁ t (y : ℂ) from
        funext fun y ↦ (hh1_deriv y t).deriv]
      exact (hH₁_holo t (x : ℂ) (by simp)).comp_ofReal
  obtain ⟨C, hC_nn, hG₂_decay⟩ :=
    multiBreatherLogDeriv2C_uniform_decay (ξ₀ := ξ₀) (x₀ := x₀) hk hφ hc_pos hc_gap hc_inj
  have hH₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C / (1 + y) :=
    fun t u y hy ↦ by
      dsimp only [H₂]
      have hcz : conj ((u : ℂ) - (y : ℂ) * I) = (u : ℂ) + (y : ℂ) * I := by
        simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hcz, Complex.norm_conj]; exact hG₂_decay t u y hy
  have h_mixed : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ x t : ℝ,
      HasDerivAt (fun τ : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) τ)⁻¹ *
          unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) τ).trace)
        (deriv (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)⁻¹ *
          unscaledDerivTParamC k φ ξ₀ c s (y : ℂ) t).trace) x) t := fun {s} hs x t ↦ by
    have hU := isUnit_multiBreatherUnscaledParamC_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hs x t
    have hdt := hasDerivAt_inv_mul_trace
      (A := fun τ : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) τ)
      (B := fun τ : ℝ ↦ unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) τ) hU
      (hasDerivAt_param_t_entries ξ₀ c x₀ hk s (x : ℂ) t)
      (hasDerivAt_derivZParamC_t_entries k φ ξ₀ s (x : ℂ) t)
    have hdx := hasDerivAt_inv_mul_trace
      (A := fun y : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (y : ℂ) t)
      (B := fun y : ℝ ↦ unscaledDerivTParamC k φ ξ₀ c s (y : ℂ) t) hU
      (hasDerivAt_param_x_entries ξ₀ c x₀ hk s x t)
      (hasDerivAt_derivTParamC_x_entries k φ ξ₀ c s x t)
    rw [hdx.deriv]
    refine hdt.congr_deriv ?_
    let R := (multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t)⁻¹
    let B := unscaledDerivTParamC k φ ξ₀ c s (x : ℂ) t
    let C' := unscaledDerivZParamC (N := N) k φ ξ₀ s (x : ℂ) t
    let D := unscaledDerivZTParamC (N := N) k φ ξ₀ s (x : ℂ) t
    change (-R * B * R * C' + R * D).trace = (-R * C' * R * B + R * D).trace
    rw [Matrix.trace_add, Matrix.trace_add]
    congr 1
    simp only [Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    rw [show R * B * R * C' = (R * B) * (R * C') by simp only [Matrix.mul_assoc],
      show R * C' * R * B = (R * C') * (R * B) by simp only [Matrix.mul_assoc]]
    exact Matrix.trace_mul_comm (R * B) (R * C')
  have hu_dt : ∀ x t : ℝ, HasDerivAt
      (fun τ ↦ hirotaWaveC (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ multiBreatherF' k φ ξ₀ c x₀ y τ) t /
          multiBreatherF' k φ ξ₀ c x₀ y t -
        deriv (fun τ ↦ multiBreatherF k φ ξ₀ c x₀ y τ) t /
          multiBreatherF k φ ξ₀ c x₀ y t) x) t := fun x t ↦ by
    have hu_fun : (fun τ ↦ hirotaWaveC (multiBreatherF k φ ξ₀ c x₀)
          (multiBreatherF' k φ ξ₀ c x₀) x τ) =
        fun τ ↦ I * (((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (x : ℂ) τ)⁻¹ *
            unscaledDerivZParamC k φ ξ₀ (-1) (x : ℂ) τ).trace -
          ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (x : ℂ) τ)⁻¹ *
            unscaledDerivZParamC k φ ξ₀ 1 (x : ℂ) τ).trace) := funext fun τ ↦ by
      rw [hirotaWaveC_def,
        (hasDerivAt_multiBreatherF'_x ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x τ).deriv,
        mul_div_cancel_left₀ _ (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x τ),
        (hasDerivAt_multiBreatherF_x ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x τ).deriv,
        mul_div_cancel_left₀ _ (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x τ),
        multiBreatherUnscaledMatM'C_eq_param, multiBreatherUnscaledMatMC_eq_param]
    have hqt_fun : (fun y : ℝ ↦ deriv (fun τ ↦ multiBreatherF' k φ ξ₀ c x₀ y τ) t /
          multiBreatherF' k φ ξ₀ c x₀ y t -
        deriv (fun τ ↦ multiBreatherF k φ ξ₀ c x₀ y τ) t /
          multiBreatherF k φ ξ₀ c x₀ y t) =
        fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (y : ℂ) t)⁻¹ *
            unscaledDerivTParamC k φ ξ₀ c (-1) (y : ℂ) t).trace -
          ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (y : ℂ) t)⁻¹ *
            unscaledDerivTParamC k φ ξ₀ c 1 (y : ℂ) t).trace := funext fun y ↦ by
      rw [(hasDerivAt_multiBreatherF'_t ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t).deriv,
        mul_div_cancel_left₀ _ (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t),
        (hasDerivAt_multiBreatherF_t ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t).deriv,
        mul_div_cancel_left₀ _ (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj y t),
        multiBreatherUnscaledMatM'C_eq_param, multiBreatherUnscaledMatMC_eq_param]
    have hsub_d : HasDerivAt
        (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (y : ℂ) t)⁻¹ *
            unscaledDerivTParamC k φ ξ₀ c (-1) (y : ℂ) t).trace -
          ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (y : ℂ) t)⁻¹ *
            unscaledDerivTParamC k φ ξ₀ c 1 (y : ℂ) t).trace)
        (deriv (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (y : ℂ) t)⁻¹ *
            unscaledDerivTParamC k φ ξ₀ c (-1) (y : ℂ) t).trace) x -
          deriv (fun y : ℝ ↦ ((multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (y : ℂ) t)⁻¹ *
            unscaledDerivTParamC k φ ξ₀ c 1 (y : ℂ) t).trace) x) x := by
      have hm1 := hasDerivAt_inv_mul_trace
        (A := fun y : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) (y : ℂ) t)
        (B := fun y : ℝ ↦ unscaledDerivTParamC k φ ξ₀ c (-1) (y : ℂ) t)
        (isUnit_multiBreatherUnscaledParamC_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (Or.inr rfl)
          x t)
        (hasDerivAt_param_x_entries ξ₀ c x₀ hk (-1) x t)
        (hasDerivAt_derivTParamC_x_entries k φ ξ₀ c (-1) x t)
      have hp1 := hasDerivAt_inv_mul_trace
        (A := fun y : ℝ ↦ multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 (y : ℂ) t)
        (B := fun y : ℝ ↦ unscaledDerivTParamC k φ ξ₀ c 1 (y : ℂ) t)
        (isUnit_multiBreatherUnscaledParamC_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (Or.inl rfl)
          x t)
        (hasDerivAt_param_x_entries ξ₀ c x₀ hk 1 x t)
        (hasDerivAt_derivTParamC_x_entries k φ ξ₀ c 1 x t)
      exact hm1.differentiableAt.hasDerivAt.sub hp1.differentiableAt.hasDerivAt
    rw [hu_fun, hqt_fun, hsub_d.deriv]
    exact ((h_mixed (Or.inr rfl) x t).sub (h_mixed (Or.inl rfl) x t)).const_mul I
  refine isBOSolution_of_hirotaBilinear
    (multiBreatherF_isHirotaBilinear ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj)
    (multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj)
    (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj)
    (fun x t ↦ by rw [hg_fun t]; exact (hg1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hg_fun t]; exact (hg2_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh2_deriv x t).differentiableAt)
    (fun x t ↦ ?_) (fun x t ↦ ?_) hu_dt G₂ H₂ (fun _ ↦ C) (fun x t ↦ ?_) (fun x t ↦ ?_)
    hG₂_holo hH₂_holo (fun _ ↦ hC_nn) hG₂_decay hH₂_decay
    (fun x t ↦ by rw [hirotaWaveC_multiBreather_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t,
      ofReal_im])
  · rw [hg_fun t, show deriv (deriv (fun y : ℝ ↦ gC t (y : ℂ))) = fun y : ℝ ↦ G₂ t (y : ℂ) from
      funext fun y ↦ (hg2_deriv y t).deriv]
    exact (hG₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hh_fun t, show deriv (deriv (fun y : ℝ ↦ hC t (y : ℂ))) = fun y : ℝ ↦ H₂ t (y : ℂ) from
      funext fun y ↦ (hh2_deriv y t).deriv]
    exact (hH₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hg_fun t, (hg2_deriv x t).deriv]
  · rw [hh_fun t, (hh2_deriv x t).deriv]

/-- Combined **Theorem 1** statement (`BObreathersRev.tex`, lines 157–187):
for every `N : ℕ`, `k > 0`, `φ > 0`, `ξ₀ : ℝ`, `x₀ : Fin N → ℝ`, and admissible distinct speeds
`c : Fin N → ℝ` with `c j > 0` and `|c j - c0 k φ| > k`:
1. `det F(x, t)` and `det F'(x, t)` never vanish on `ℝ × ℝ`,
2. `hirotaWaveC (multiBreatherF ...) (multiBreatherF' ...)` is everywhere real-valued,
3. `hirotaWave (multiBreatherF ...) (multiBreatherF' ...)` is globally bounded on `ℝ × ℝ`, and
4. `hirotaWave (multiBreatherF ...) (multiBreatherF' ...)` is a classical solution of the
   Benjamin–Ono equation (`IsBOSolution`). -/
theorem theorem1_multiBreather {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    (∀ x t : ℝ, multiBreatherF k φ ξ₀ c x₀ x t ≠ 0 ∧
      multiBreatherF' k φ ξ₀ c x₀ x t ≠ 0) ∧
    (∀ x t : ℝ,
      (hirotaWaveC (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) x t).im = 0) ∧
    (∃ B : ℝ, ∀ x t : ℝ,
      |hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) x t| ≤ B) ∧
    IsBOSolution (hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀)) :=
  ⟨fun x t ↦ ⟨multiBreatherF_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t,
      multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t⟩,
    fun x t ↦ by
      rw [hirotaWaveC_multiBreather_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t, ofReal_im],
    multiBreather_bounded ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj,
    multiBreather_isBOSolution ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj⟩

/-- Exact `N = 0` specialization of Theorem 1 to the traveling periodic wave `periodicWave`. -/
theorem multiBreather_zero_eq_periodicWave {k φ : ℝ} (ξ₀ : ℝ) (c x₀ : Fin 0 → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (x t : ℝ) :
    multiBreatherF k φ ξ₀ c x₀ x t = periodicF k φ ξ₀ x t ∧
    multiBreatherF' k φ ξ₀ c x₀ x t = periodicF' k φ ξ₀ x t ∧
    hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) x t =
      periodicWave k φ ξ₀ x t := by
  have hF : ∀ y τ : ℝ, multiBreatherF k φ ξ₀ c x₀ y τ = periodicF k φ ξ₀ y τ := fun y τ ↦ by
    rw [multiBreatherF_def, Matrix.det_fin_one, multiBreatherMatF_def, multiBreatherMatFC_def,
      periodicF_def, periodicFC_def]
    simp only [Matrix.of_apply, Fin.cases_zero, twCoordC_ofReal]
  have hF' : ∀ y τ : ℝ, multiBreatherF' k φ ξ₀ c x₀ y τ = periodicF' k φ ξ₀ y τ := fun y τ ↦ by
    rw [multiBreatherF'_def, Matrix.det_fin_one, multiBreatherMatF'_def, multiBreatherMatF'C_def,
      periodicF'_def, periodicF'C_def]
    simp only [Matrix.of_apply, Fin.cases_zero, twCoordC_ofReal]
  refine ⟨hF x t, hF' x t, ?_⟩
  have hfun : hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) =
      hirotaWave (periodicF k φ ξ₀) (periodicF' k φ ξ₀) := by
    ext y τ; rw [hirotaWave_def, hirotaWaveC_def,
      show (fun z ↦ multiBreatherF' k φ ξ₀ c x₀ z τ) = fun z ↦ periodicF' k φ ξ₀ z τ from
        funext fun z ↦ hF' z τ,
      show (fun z ↦ multiBreatherF k φ ξ₀ c x₀ z τ) = fun z ↦ periodicF k φ ξ₀ z τ from
        funext fun z ↦ hF z τ,
      hF' y τ, hF y τ]; rfl
  rw [hfun, periodicWave_eq_hirotaWave_real hk hφ x t]

end Papers.arxiv_2312_10268

end
