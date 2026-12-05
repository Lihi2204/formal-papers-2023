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

public import Papers.arxiv_2312_10268.MultiBreatherLyapunov
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Matrix Calculus, Holomorphic Logarithmic Derivatives, and Boundedness for Multi-Breathers

This module formalizes Jacobi's determinant derivative formula, entrywise matrix-inverse
differentiation, complex `z`-holomorphicity and uniform $O((1 + \mathrm{Im}\, z)^{-1})$ decay of the
multi-breather logarithmic derivative $g(z, t) = \partial_z f'(z, t) / f'(z, t)$ and its first two
derivatives, reality, and global boundedness of the Theorem 1 multi-breather wave profile $u(x, t)$
from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation
on the traveling periodic background* (`arXiv:2312.10268v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.hasDerivAt_det_of_entries`,
  `Papers.arxiv_2312_10268.hasDerivAt_det_of_entries_isUnit`,
  `Papers.arxiv_2312_10268.hasDerivAt_inv_apply_of_entries`: matrix determinant and inverse
  differentiation formulas.
- `Papers.arxiv_2312_10268.unscaledDerivZZMat`,
  `Papers.arxiv_2312_10268.unscaledDerivZZZMat`,
  `Papers.arxiv_2312_10268.multiBreatherLogDerivC`,
  `Papers.arxiv_2312_10268.multiBreatherLogDeriv1C`,
  `Papers.arxiv_2312_10268.multiBreatherLogDeriv2C`: logarithmic derivative $g$ and its first two
  complex `z`-derivatives on $\mathrm{Im}\, z \ge 0$.
- `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherF'C_z`,
  `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherLogDerivC_z`,
  `Papers.arxiv_2312_10268.hasDerivAt_multiBreatherLogDeriv1C_z`,
  `Papers.arxiv_2312_10268.differentiableAt_multiBreatherLogDeriv2C_z`,
  `Papers.arxiv_2312_10268.multiBreatherLogDerivC_uniform_decay`,
  `Papers.arxiv_2312_10268.multiBreatherLogDeriv2C_uniform_decay`,
  `Papers.arxiv_2312_10268.hirotaWaveC_multiBreather_eq`,
  `Papers.arxiv_2312_10268.multiBreather_bounded`: holomorphic derivatives, uniform
  $O((1 + y)^{-1})$ decay, exact real-axis formula, and global boundedness of $u(x, t)$.

## Source correspondence

- `BObreathersRev.tex`, lines 157–187 (Theorem 1) and
  lines 507–517 (real-axis formula and boundedness of $u(x, t)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

/-! ### 1. Matrix Calculus: Jacobi Determinant Formula and Inverse Derivative -/

section MatrixCalculus

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_of_entries {m : ℕ} {𝕜' 𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {A : 𝕜' → Matrix (Fin m) (Fin m) 𝕜} {A' : Matrix (Fin m) (Fin m) 𝕜} {z : 𝕜'}
    (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (A' i j) z) : HasDerivAt A A' z := by
  let toMat : (Fin m → Fin m → 𝕜) →L[𝕜'] Matrix (Fin m) (Fin m) 𝕜 :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.matrixOf }
  have h_pi : HasFDerivAt (fun w i j ↦ A w i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        (1 : 𝕜' →L[𝕜'] 𝕜').smulRight (A' i j)) z :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hA i j).hasFDerivAt
  refine (toMat.hasFDerivAt.comp z h_pi).hasDerivAt.congr_deriv ?_
  ext i j; simp [toMat]; rfl

/-- **Jacobi's determinant derivative formula** from entrywise differentiability. -/
theorem hasDerivAt_det_of_entries {m : ℕ} {𝕜' 𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {A : 𝕜' → Matrix (Fin m) (Fin m) 𝕜} {A' : Matrix (Fin m) (Fin m) 𝕜} {z : 𝕜'}
    (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (A' i j) z) :
    HasDerivAt (fun w ↦ (A w).det) (((A z).adjugate * A').trace) z := by
  have hdet := ((Matrix.differentiable_det (𝕜 := 𝕜) (A z)).hasFDerivAt.restrictScalars
    𝕜').comp_hasDerivAt z (hasDerivAt_matrix_of_entries hA)
  exact hdet.congr_deriv (Matrix.fderiv_det_apply_adjugate (A z) A')

/-- Inverse-trace form of Jacobi's determinant derivative formula at an invertible matrix. -/
theorem hasDerivAt_det_of_entries_isUnit {m : ℕ} {𝕜' 𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {A : 𝕜' → Matrix (Fin m) (Fin m) 𝕜} {A' : Matrix (Fin m) (Fin m) 𝕜} {z : 𝕜'}
    (hU : IsUnit (A z)) (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (A' i j) z) :
    HasDerivAt (fun w ↦ (A w).det) ((A z).det * ((A z)⁻¹ * A').trace) z := by
  have hU_det : IsUnit (A z).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hdet := ((Matrix.differentiable_det (𝕜 := 𝕜) (A z)).hasFDerivAt.restrictScalars
    𝕜').comp_hasDerivAt z (hasDerivAt_matrix_of_entries hA)
  exact hdet.congr_deriv (Matrix.fderiv_det_apply hU_det A')

private lemma hasDerivAt_inv_of_entries {m : ℕ} {𝕜' 𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    [CompleteSpace 𝕜]
    {A : 𝕜' → Matrix (Fin m) (Fin m) 𝕜} {A' : Matrix (Fin m) (Fin m) 𝕜} {z : 𝕜'}
    (hU : IsUnit (A z)) (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (A' i j) z) :
    HasDerivAt (fun w ↦ (A w)⁻¹) (-(A z)⁻¹ * A' * (A z)⁻¹) z := by
  let _ : CompleteSpace (Matrix (Fin m) (Fin m) 𝕜) := FiniteDimensional.completeSpace 𝕜 _
  obtain ⟨u, hu⟩ := hU
  have hinv := (hasFDerivAt_ringInverse (𝕜 := 𝕜') u).comp_hasDerivAt_of_eq z
    (hasDerivAt_matrix_of_entries hA) hu
  simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply,
    neg_mul] using! hinv

/-- Entrywise derivative of `A⁻¹` at an invertible matrix: `(A⁻¹)' = -A⁻¹ * A' * A⁻¹`. -/
theorem hasDerivAt_inv_apply_of_entries {m : ℕ} {𝕜' 𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    [CompleteSpace 𝕜]
    {A : 𝕜' → Matrix (Fin m) (Fin m) 𝕜} {A' : Matrix (Fin m) (Fin m) 𝕜} {z : 𝕜'}
    (hU : IsUnit (A z)) (hA : ∀ i j, HasDerivAt (fun w ↦ A w i j) (A' i j) z)
    (i j : Fin m) :
    HasDerivAt (fun w ↦ (A w)⁻¹ i j) ((-(A z)⁻¹ * A' * (A z)⁻¹) i j) z := by
  let entryCLM : Matrix (Fin m) (Fin m) 𝕜 →L[𝕜'] 𝕜 :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_id : Continuous (fun M : Matrix (Fin m) (Fin m) 𝕜 ↦
          (M : Fin m → Fin m → 𝕜)))) }
  exact entryCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_inv_of_entries hU hA)

end MatrixCalculus

/-! ### 2. Holomorphic Logarithmic Derivatives, Uniform Decay, and Boundedness -/

/-- Second complex `z`-derivative matrix `∂_z^2 M'(z, t)` (supported only at `(0, 0)`). -/
@[expose] noncomputable def unscaledDerivZZMat {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases
    (-(k : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
    (fun _ ↦ 0))

/-- Definitional unfolding of `unscaledDerivZZMat`. -/
theorem unscaledDerivZZMat_def {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    unscaledDerivZZMat (N := N) k φ ξ₀ z t =
      Matrix.diagonal (Fin.cases
        (-(k : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
        (fun _ ↦ 0)) := rfl

/-- Third complex `z`-derivative matrix `∂_z^3 M'(z, t)` (supported only at `(0, 0)`). -/
@[expose] noncomputable def unscaledDerivZZZMat {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases
    (-I * (k : ℂ) ^ 2 * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
    (fun _ ↦ 0))

/-- Definitional unfolding of `unscaledDerivZZZMat`. -/
theorem unscaledDerivZZZMat_def {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    unscaledDerivZZZMat (N := N) k φ ξ₀ z t =
      Matrix.diagonal (Fin.cases
        (-I * (k : ℂ) ^ 2 * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
        (fun _ ↦ 0)) := rfl

/-- Complex logarithmic derivative `g(z, t) = ∂_z f'(z, t) / f'(z, t) = Tr((M')⁻¹ ∂_z M')`. -/
@[expose] noncomputable def multiBreatherLogDerivC {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹ *
    unscaledDerivZParamC k φ ξ₀ (-1) z t).trace

/-- Definitional unfolding of `multiBreatherLogDerivC`. -/
theorem multiBreatherLogDerivC_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherLogDerivC k φ ξ₀ c x₀ z t =
      ((multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹ *
        unscaledDerivZParamC k φ ξ₀ (-1) z t).trace := rfl

/-- First `z`-derivative `G₁(z, t) = ∂_z g(z, t)`. -/
@[expose] noncomputable def multiBreatherLogDeriv1C {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  let R := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹
  let M₁ := unscaledDerivZParamC k φ ξ₀ (-1) z t
  let M₂ := unscaledDerivZZMat k φ ξ₀ z t
  (-(R * M₁ * R * M₁) + R * M₂).trace

/-- Definitional unfolding of `multiBreatherLogDeriv1C`. -/
theorem multiBreatherLogDeriv1C_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherLogDeriv1C k φ ξ₀ c x₀ z t =
      let R := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹
      let M₁ := unscaledDerivZParamC k φ ξ₀ (-1) z t
      let M₂ := unscaledDerivZZMat k φ ξ₀ z t
      (-(R * M₁ * R * M₁) + R * M₂).trace := rfl

/-- Second `z`-derivative `G₂(z, t) = ∂_z^2 g(z, t)`. -/
@[expose] noncomputable def multiBreatherLogDeriv2C {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  let R := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹
  let P := R * unscaledDerivZParamC k φ ξ₀ (-1) z t
  let Q := R * unscaledDerivZZMat k φ ξ₀ z t
  let M₃ := unscaledDerivZZZMat k φ ξ₀ z t
  ((2 : ℂ) • (P ^ 3) - Q * P - (2 : ℂ) • (P * Q) + R * M₃).trace

/-- Definitional unfolding of `multiBreatherLogDeriv2C`. -/
theorem multiBreatherLogDeriv2C_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherLogDeriv2C k φ ξ₀ c x₀ z t =
      let R := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹
      let P := R * unscaledDerivZParamC k φ ξ₀ (-1) z t
      let Q := R * unscaledDerivZZMat k φ ξ₀ z t
      let M₃ := unscaledDerivZZZMat k φ ξ₀ z t
      ((2 : ℂ) • (P ^ 3) - Q * P - (2 : ℂ) • (P * Q) + R * M₃).trace := rfl

private lemma hasDerivAt_w'_z (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ w t - (φ : ℂ)))
      (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) z := by
  have h1 := ((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).sub_const (φ : ℂ)
  simpa [mul_one, mul_comm] using h1.cexp

private lemma hasDerivAt_diagonal_finCases {N : ℕ} {f : ℂ → ℂ} {f' c0_const z : ℂ}
    (hf : HasDerivAt f f' z) :
    ∀ a b : Fin (N + 1),
      HasDerivAt (fun w ↦ Matrix.diagonal (Fin.cases (f w) (fun _ ↦ c0_const)) a b)
        (Matrix.diagonal (Fin.cases f' (fun _ ↦ 0)) a b) z := fun a b ↦ by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simpa only [Matrix.diagonal_apply_eq, Fin.cases_zero] using hf
  · simp only [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero m).symm]
    exact hasDerivAt_const z (0 : ℂ)
  · simp only [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)]
    exact hasDerivAt_const z (0 : ℂ)
  · by_cases hjm : j = m
    · subst hjm; simp only [Matrix.diagonal_apply_eq, Fin.cases_succ]; exact hasDerivAt_const z _
    · simp only [Matrix.diagonal_apply_ne _ (Fin.succ_inj.not.mpr hjm)]
      exact hasDerivAt_const z (0 : ℂ)

private lemma hasDerivAt_m'C_entries {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (hk : 0 < k) (z : ℂ) (t : ℝ) :
    ∀ a b : Fin (N + 1),
      HasDerivAt (fun w ↦ multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ w t a b)
        (unscaledDerivZParamC k φ ξ₀ (-1) z t a b) z := fun a b ↦ by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
  · simp_rw [m'00_eq]
    simp only [unscaledDerivZParamC_def, Matrix.diagonal_apply_eq, Fin.cases_zero]
    refine (((hasDerivAt_w'_z k φ ξ₀ z t).const_add 1).div_const (k : ℂ)).congr_deriv ?_
    have hmul : I * ↑k * twCoordC (c0 k φ) ξ₀ z t + ↑(-1 : ℝ) * ↑φ =
        I * ↑k * twCoordC (c0 k φ) ξ₀ z t - ↑φ := by push_cast; ring
    rw [hmul]; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  · simp_rw [m'0r_eq]
    simp only [unscaledDerivZParamC_def, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero m).symm]
    exact hasDerivAt_const z _
  · simp_rw [m's0_eq]
    simp only [unscaledDerivZParamC_def, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)]
    exact hasDerivAt_const z _
  · by_cases hjm : j = m
    · subst hjm; simp_rw [m'jj_eq]
      simp only [unscaledDerivZParamC_def, Matrix.diagonal_apply_eq, Fin.cases_succ]
      simpa using ((((hasDerivAt_twCoordC_z (c j) (x₀ j) z t).const_mul (-I)).add_const
        (((c j)⁻¹ : ℝ) : ℂ)).sub_const ((2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) : ℂ))
    · simp_rw [fun w ↦ m'jm_eq k φ ξ₀ c x₀ w t hjm]
      simp only [unscaledDerivZParamC_def, Matrix.diagonal_apply_ne _ (Fin.succ_inj.not.mpr hjm)]
      exact hasDerivAt_const z _

private lemma hasDerivAt_m'1C_entries {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    ∀ a b : Fin (N + 1),
      HasDerivAt (fun w ↦ unscaledDerivZParamC (N := N) k φ ξ₀ (-1) w t a b)
        (unscaledDerivZZMat k φ ξ₀ z t a b) z := fun a b ↦ by
  have hfun : ∀ w, unscaledDerivZParamC (N := N) k φ ξ₀ (-1) w t a b =
      Matrix.diagonal (Fin.cases
        (I * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ w t - (φ : ℂ))) (fun _ ↦ -I)) a b :=
    fun w ↦ by simp [unscaledDerivZParamC_def, sub_eq_add_neg]
  simp_rw [hfun]
  refine hasDerivAt_diagonal_finCases
    (((hasDerivAt_w'_z k φ ξ₀ z t).const_mul I).congr_deriv ?_) a b
  have hI : I * I = (-1 : ℂ) := I_mul_I
  linear_combination (k : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) * hI

private lemma hasDerivAt_m'2C_entries {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    ∀ a b : Fin (N + 1),
      HasDerivAt (fun w ↦ unscaledDerivZZMat (N := N) k φ ξ₀ w t a b)
        (unscaledDerivZZZMat k φ ξ₀ z t a b) z :=
  hasDerivAt_diagonal_finCases
    (((hasDerivAt_w'_z k φ ξ₀ z t).const_mul (-(k : ℂ))).congr_deriv (by ring))

private lemma differentiableAt_m'3C_entries {N : ℕ} (k φ ξ₀ : ℝ) (z : ℂ) (t : ℝ) :
    ∀ a b : Fin (N + 1),
      DifferentiableAt ℂ (fun w ↦ unscaledDerivZZZMat (N := N) k φ ξ₀ w t a b) z := fun a b ↦
  (hasDerivAt_diagonal_finCases ((hasDerivAt_w'_z k φ ξ₀ z t).const_mul (-I * (k : ℂ) ^ 2))
    a b).differentiableAt

/-- Complex `z`-differentiability of `multiBreatherF'C` on `0 ≤ z.im`:
`∂_z f'(z, t) = f'(z, t) * multiBreatherLogDerivC k φ ξ₀ c x₀ z t`. -/
theorem hasDerivAt_multiBreatherF'C_z {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    HasDerivAt (fun w ↦ multiBreatherF'C k φ ξ₀ c x₀ w t)
      (multiBreatherF'C k φ ξ₀ c x₀ z t * multiBreatherLogDerivC k φ ξ₀ c x₀ z t) z := by
  have hfun : (fun w ↦ multiBreatherF'C k φ ξ₀ c x₀ w t) =
      fun w ↦ (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ w t).det :=
    funext fun w ↦ multiBreatherF'C_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos w t
  rw [hfun]
  have hU := isUnit_multiBreatherUnscaledMatM'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
  have hdet := hasDerivAt_det_of_entries_isUnit (𝕜' := ℂ) (𝕜 := ℂ)
    (A := fun w : ℂ ↦ multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ w t) hU
    (hasDerivAt_m'C_entries ξ₀ c x₀ hk z t)
  refine (hdet.const_mul ((k : ℂ) * (∏ j : Fin N, (c j : ℂ)))).congr_deriv ?_
  rw [multiBreatherF'C_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos z t, multiBreatherLogDerivC_def]; ring

/-- Real-axis identification `g(x, t) = ∂_x f'(x, t) / f'(x, t)`. -/
theorem multiBreatherLogDerivC_eq_deriv_div_real {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t =
      deriv (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t) x /
        multiBreatherF' k φ ξ₀ c x₀ x t := by
  have hx : HasDerivAt (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t)
      (multiBreatherF' k φ ξ₀ c x₀ x t *
        multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t) x := by
    have h1 := (hasDerivAt_multiBreatherF'C_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
      (z := (x : ℂ)) le_rfl t).comp_ofReal
    simpa only [multiBreatherF'_def, multiBreatherMatF'_def, multiBreatherF'C_def] using h1
  rw [hx.deriv]
  exact (mul_div_cancel_left₀ _
    (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t)).symm

section LogDerivCalculus

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_multiBreatherLogDerivC_aux {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    HasDerivAt (fun w ↦ multiBreatherLogDerivC k φ ξ₀ c x₀ w t)
      (multiBreatherLogDeriv1C k φ ξ₀ c x₀ z t) z ∧
    HasDerivAt (fun w ↦ multiBreatherLogDeriv1C k φ ξ₀ c x₀ w t)
      (multiBreatherLogDeriv2C k φ ξ₀ c x₀ z t) z ∧
    DifferentiableAt ℂ (fun w ↦ multiBreatherLogDeriv2C k φ ξ₀ c x₀ w t) z := by
  let Rfn : ℂ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun w ↦ (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ w t)⁻¹
  let M₁fn : ℂ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun w ↦ unscaledDerivZParamC (N := N) k φ ξ₀ (-1) w t
  let M₂fn : ℂ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun w ↦ unscaledDerivZZMat (N := N) k φ ξ₀ w t
  let M₃fn : ℂ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun w ↦ unscaledDerivZZZMat (N := N) k φ ξ₀ w t
  have hU := isUnit_multiBreatherUnscaledMatM'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t
  have hR : HasDerivAt Rfn (-(Rfn z * M₁fn z * Rfn z)) z := by
    have h0 := hasDerivAt_inv_of_entries (𝕜' := ℂ) (𝕜 := ℂ) hU
      (hasDerivAt_m'C_entries ξ₀ c x₀ hk z t)
    simpa only [Rfn, M₁fn, neg_mul] using h0
  have hM₁ : HasDerivAt M₁fn (M₂fn z) z :=
    hasDerivAt_matrix_of_entries (hasDerivAt_m'1C_entries (N := N) k φ ξ₀ z t)
  have hM₂ : HasDerivAt M₂fn (M₃fn z) z :=
    hasDerivAt_matrix_of_entries (hasDerivAt_m'2C_entries (N := N) k φ ξ₀ z t)
  have hM₃ : DifferentiableAt ℂ M₃fn z := by
    let toMat : (Fin (N + 1) → Fin (N + 1) → ℂ) →L[ℂ] Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_id.matrixOf }
    exact toMat.differentiableAt.comp z (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr
      fun j ↦ differentiableAt_m'3C_entries (N := N) k φ ξ₀ z t i j)
  let trCLM : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ →L[ℂ] ℂ :=
    ⟨Matrix.traceLinearMap (Fin (N + 1)) ℂ ℂ, continuous_id.matrix_trace⟩
  have hP : HasDerivAt (fun w ↦ Rfn w * M₁fn w)
      (-(Rfn z * M₁fn z * Rfn z * M₁fn z) + Rfn z * M₂fn z) z :=
    (hR.mul hM₁).congr_deriv (by simp only [neg_mul])
  have hQ : HasDerivAt (fun w ↦ Rfn w * M₂fn w)
      (-(Rfn z * M₁fn z * Rfn z * M₂fn z) + Rfn z * M₃fn z) z :=
    (hR.mul hM₂).congr_deriv (by simp only [neg_mul])
  have hg : HasDerivAt (fun w ↦ multiBreatherLogDerivC k φ ξ₀ c x₀ w t)
      (multiBreatherLogDeriv1C k φ ξ₀ c x₀ z t) z := trCLM.hasFDerivAt.comp_hasDerivAt z hP
  have hG₁ : HasDerivAt (fun w ↦ multiBreatherLogDeriv1C k φ ξ₀ c x₀ w t)
      (multiBreatherLogDeriv2C k φ ξ₀ c x₀ z t) z := by
    have hfun : (fun w ↦ multiBreatherLogDeriv1C k φ ξ₀ c x₀ w t) =
        fun w ↦ trCLM (-((Rfn w * M₁fn w) * (Rfn w * M₁fn w)) + Rfn w * M₂fn w) :=
      funext fun w ↦ by
        change (-(Rfn w * M₁fn w * Rfn w * M₁fn w) + Rfn w * M₂fn w).trace = _
        simp only [Matrix.mul_assoc]; rfl
    rw [hfun]
    refine (trCLM.hasFDerivAt.comp_hasDerivAt z ((hP.mul hP).neg.add hQ)).congr_deriv ?_
    change (-((-(Rfn z * M₁fn z * Rfn z * M₁fn z) + Rfn z * M₂fn z) * (Rfn z * M₁fn z) +
        (Rfn z * M₁fn z) * (-(Rfn z * M₁fn z * Rfn z * M₁fn z) + Rfn z * M₂fn z)) +
        (-(Rfn z * M₁fn z * Rfn z * M₂fn z) + Rfn z * M₃fn z)).trace =
      ((2 : ℂ) • ((Rfn z * M₁fn z) ^ 3) - (Rfn z * M₂fn z) * (Rfn z * M₁fn z) -
        (2 : ℂ) • ((Rfn z * M₁fn z) * (Rfn z * M₂fn z)) + Rfn z * M₃fn z).trace
    congr 1; simp only [pow_succ, pow_zero, one_mul, two_smul, Matrix.mul_assoc]; noncomm_ring
  have hG₂ : DifferentiableAt ℂ (fun w ↦ multiBreatherLogDeriv2C k φ ξ₀ c x₀ w t) z :=
    trCLM.differentiableAt.comp z (((((hP.differentiableAt.pow 3).const_smul (2 : ℂ)).sub
      (hQ.differentiableAt.mul hP.differentiableAt)).sub
        ((hP.differentiableAt.mul hQ.differentiableAt).const_smul (2 : ℂ))).add
          (hR.differentiableAt.mul hM₃))
  exact ⟨hg, hG₁, hG₂⟩

end LogDerivCalculus

/-- Complex `z`-derivative of `multiBreatherLogDerivC` on `0 ≤ z.im`. -/
theorem hasDerivAt_multiBreatherLogDerivC_z {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    HasDerivAt (fun w ↦ multiBreatherLogDerivC k φ ξ₀ c x₀ w t)
      (multiBreatherLogDeriv1C k φ ξ₀ c x₀ z t) z :=
  (hasDerivAt_multiBreatherLogDerivC_aux ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t).1

/-- Complex `z`-derivative of `multiBreatherLogDeriv1C` on `0 ≤ z.im`. -/
theorem hasDerivAt_multiBreatherLogDeriv1C_z {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    HasDerivAt (fun w ↦ multiBreatherLogDeriv1C k φ ξ₀ c x₀ w t)
      (multiBreatherLogDeriv2C k φ ξ₀ c x₀ z t) z :=
  (hasDerivAt_multiBreatherLogDerivC_aux ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t).2.1

/-- Complex differentiability of `multiBreatherLogDeriv2C` on `0 ≤ z.im`. -/
theorem differentiableAt_multiBreatherLogDeriv2C_z {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    DifferentiableAt ℂ (fun w ↦ multiBreatherLogDeriv2C k φ ξ₀ c x₀ w t) z :=
  (hasDerivAt_multiBreatherLogDerivC_aux ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz t).2.2

private lemma exp_neg_mul_le_div {k y : ℝ} (hk : 0 < k) (hy : 0 ≤ y) :
    Real.exp (-k * y) ≤ max 1 k⁻¹ / (1 + y) := by
  have h_inv : Real.exp (-k * y) ≤ (1 + k * y)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (k * y)])
  have h1 : 1 ≤ max 1 k⁻¹ := le_max_left 1 k⁻¹
  have h2 : 1 ≤ max 1 k⁻¹ * k :=
    (inv_mul_cancel₀ hk.ne').symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 k⁻¹) hk.le)
  refine h_inv.trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma P_Q_M3_entry_bounds {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (t u y : ℝ) (hy : 0 ≤ y) :
    let Mk := max 1 k⁻¹
    let B_mat := m'InvEntryBound k φ c
    let C_P := max (B_mat * Real.exp (-φ) * Mk) (m'InvDecayBound k φ c)
    let C_Q := B_mat * k * Real.exp (-φ) * Mk
    let C_3 := B_mat * k ^ 2 * Real.exp (-φ) * Mk
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    let R := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹
    (∀ a b, ‖(R * unscaledDerivZParamC (N := N) k φ ξ₀ (-1) z t) a b‖ ≤ C_P / (1 + y)) ∧
    (∀ a b, ‖(R * unscaledDerivZZMat (N := N) k φ ξ₀ z t) a b‖ ≤ C_Q / (1 + y)) ∧
    (∀ a b, ‖(R * unscaledDerivZZZMat (N := N) k φ ξ₀ z t) a b‖ ≤ C_3 / (1 + y)) := by
  dsimp only
  let Mk := max 1 k⁻¹
  let B_mat := m'InvEntryBound k φ c
  have hBmat_nn : 0 ≤ B_mat := m'InvEntryBound_nonneg hk hc_gap
  let z : ℂ := (u : ℂ) + (y : ℂ) * I
  have hz_im : z.im = y := by simp [z]
  have hz_ge : 0 ≤ z.im := by rw [hz_im]; exact hy
  let w' : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  have hw'_norm : ‖w'‖ ≤ Real.exp (-φ) * (Mk / (1 + y)) := by
    have h1 : ‖w'‖ = Real.exp (-φ) * Real.exp (-k * y) := by
      dsimp only [w']; rw [w'_norm_eq, hz_im, ← Real.exp_add]; ring_nf
    rw [h1]; exact mul_le_mul_of_nonneg_left (exp_neg_mul_le_div hk hy) (Real.exp_pos _).le
  have hR_le := norm_m'C_inv_apply_le (c := c) (x₀ := x₀) ξ₀ hk hφ hc_pos hc_gap hc_inj hz_ge t
  have hR_dec := fun a b (hab : a ≠ 0 ∨ b ≠ 0) ↦
    norm_m'C_inv_offZeroZero_le ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz_ge t hab
  rw [hz_im] at hR_dec
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [unscaledDerivZParamC_def, Matrix.mul_diagonal]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
    · simp only [Fin.cases_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc _ ≤ B_mat * (Real.exp (-φ) * (Mk / (1 + y))) :=
            mul_le_mul (hR_le a 0) hw'_norm (norm_nonneg _) hBmat_nn
        _ ≤ _ := by
            rw [show B_mat * (Real.exp (-φ) * (Mk / (1 + y))) =
              (B_mat * Real.exp (-φ) * Mk) / (1 + y) by ring]
            exact div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
    · simp only [Fin.cases_succ, norm_mul, norm_neg, Complex.norm_I, mul_one]
      exact (hR_dec a m.succ (Or.inr (Fin.succ_ne_zero m))).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith))
  · dsimp only [unscaledDerivZZMat]; rw [Matrix.mul_diagonal]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
    · simp only [Fin.cases_zero, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hk.le]
      calc _ ≤ B_mat * (k * (Real.exp (-φ) * (Mk / (1 + y)))) :=
            mul_le_mul (hR_le a 0) (mul_le_mul_of_nonneg_left hw'_norm hk.le) (by positivity)
              hBmat_nn
        _ = (B_mat * k * Real.exp (-φ) * Mk) / (1 + y) := by ring
    · simp only [Fin.cases_succ, mul_zero, norm_zero]; positivity
  · dsimp only [unscaledDerivZZZMat]; rw [Matrix.mul_diagonal]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨m, rfl⟩
    · simp only [Fin.cases_zero, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hk.le]
      calc _ ≤ B_mat * (k ^ 2 * (Real.exp (-φ) * (Mk / (1 + y)))) :=
            mul_le_mul (hR_le a 0) (mul_le_mul_of_nonneg_left hw'_norm (sq_nonneg k))
              (by positivity) hBmat_nn
        _ = (B_mat * k ^ 2 * Real.exp (-φ) * Mk) / (1 + y) := by ring
    · simp only [Fin.cases_succ, mul_zero, norm_zero]; positivity

/-- Uniform `O((1 + y)⁻¹)` bound for `multiBreatherLogDerivC` on `0 ≤ z.im`. -/
theorem multiBreatherLogDerivC_uniform_decay {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u y : ℝ), 0 ≤ y →
      ‖multiBreatherLogDerivC k φ ξ₀ c x₀ ((u : ℂ) + (y : ℂ) * I) t‖ ≤ C / (1 + y) := by
  let C_P := max (m'InvEntryBound k φ c * Real.exp (-φ) * max 1 k⁻¹) (m'InvDecayBound k φ c)
  have hCP_nn : 0 ≤ C_P := le_max_of_le_right (m'InvDecayBound_nonneg hk hc_gap)
  refine ⟨((N : ℝ) + 1) * C_P, by positivity, fun t u y hy ↦ ?_⟩
  obtain ⟨hP, _, _⟩ := P_Q_M3_entry_bounds ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj t u y hy
  rw [multiBreatherLogDerivC_def, Matrix.trace]
  calc ‖∑ a : Fin (N + 1), Matrix.diag _ a‖
      ≤ ∑ a : Fin (N + 1), ‖Matrix.diag _ a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (N + 1), C_P / (1 + y) := Finset.sum_le_sum fun a _ ↦ hP a a
    _ = ((N : ℝ) + 1) * C_P / (1 + y) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring

/-- Uniform `O((1 + y)⁻¹)` bound for `multiBreatherLogDeriv2C` on `0 ≤ z.im`. -/
theorem multiBreatherLogDeriv2C_uniform_decay {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u y : ℝ), 0 ≤ y →
      ‖multiBreatherLogDeriv2C k φ ξ₀ c x₀ ((u : ℂ) + (y : ℂ) * I) t‖ ≤ C / (1 + y) := by
  let C_P := max (m'InvEntryBound k φ c * Real.exp (-φ) * max 1 k⁻¹) (m'InvDecayBound k φ c)
  let C_Q := m'InvEntryBound k φ c * k * Real.exp (-φ) * max 1 k⁻¹
  let C_3 := m'InvEntryBound k φ c * k ^ 2 * Real.exp (-φ) * max 1 k⁻¹
  let n : ℝ := (N : ℝ) + 1
  let C := n * (2 * n ^ 2 * C_P ^ 3 + 3 * n * C_P * C_Q + C_3)
  have hBmat_nn := m'InvEntryBound_nonneg hk hc_gap
  have hCP_nn : 0 ≤ C_P := le_max_of_le_right (m'InvDecayBound_nonneg hk hc_gap)
  have hCQ_nn : 0 ≤ C_Q := by positivity
  have hn_nn : 0 ≤ n := by positivity
  refine ⟨C, by positivity, fun t u y hy ↦ ?_⟩
  obtain ⟨hP_div, hQ_div, h3_div⟩ := P_Q_M3_entry_bounds ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj t u y hy
  have hy1 : 1 ≤ 1 + y := by linarith
  let z : ℂ := (u : ℂ) + (y : ℂ) * I
  let R := (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t)⁻¹
  let P := R * unscaledDerivZParamC (N := N) k φ ξ₀ (-1) z t
  let Q := R * unscaledDerivZZMat (N := N) k φ ξ₀ z t
  let R3 := R * unscaledDerivZZZMat (N := N) k φ ξ₀ z t
  have hP_c : ∀ a b, ‖P a b‖ ≤ C_P := fun a b ↦ (hP_div a b).trans (div_le_self hCP_nn hy1)
  have hQ_c : ∀ a b, ‖Q a b‖ ≤ C_Q := fun a b ↦ (hQ_div a b).trans (div_le_self hCQ_nn hy1)
  have h_mul_bound : ∀ (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (C_A C_B : ℝ),
      0 ≤ C_A → 0 ≤ C_B → (∀ a b, ‖A a b‖ ≤ C_A) → (∀ a b, ‖B a b‖ ≤ C_B / (1 + y)) →
      ∀ a b, ‖(A * B) a b‖ ≤ n * C_A * C_B / (1 + y) := fun A B C_A C_B hCA _ hA hB a b ↦ by
    rw [Matrix.mul_apply]
    calc ‖∑ r : Fin (N + 1), A a r * B r b‖
        ≤ ∑ r : Fin (N + 1), ‖A a r‖ * ‖B r b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ _ : Fin (N + 1), C_A * (C_B / (1 + y)) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul (hA a r) (hB r b) (norm_nonneg _) hCA
      _ = n * C_A * C_B / (1 + y) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n,
            Nat.cast_add, Nat.cast_one]; ring
  have hP2_c : ∀ a b, ‖(P ^ 2) a b‖ ≤ n * C_P ^ 2 := fun a b ↦ by
    rw [sq, Matrix.mul_apply]
    calc ‖∑ r : Fin (N + 1), P a r * P r b‖
        ≤ ∑ _ : Fin (N + 1), C_P * C_P := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun r _ ↦ by
            rw [norm_mul]; exact mul_le_mul (hP_c a r) (hP_c r b) (norm_nonneg _) hCP_nn)
      _ = n * C_P ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n,
            Nat.cast_add, Nat.cast_one]; ring
  have hP3_div : ∀ a b, ‖(P ^ 3) a b‖ ≤ n ^ 2 * C_P ^ 3 / (1 + y) := fun a b ↦ by
    rw [pow_succ]; exact (h_mul_bound (P ^ 2) P (n * C_P ^ 2) C_P (by positivity) hCP_nn
      hP2_c hP_div a b).trans_eq (by ring)
  have hQP_div := h_mul_bound Q P C_Q C_P hCQ_nn hCP_nn hQ_c hP_div
  have hPQ_div := h_mul_bound P Q C_P C_Q hCP_nn hCQ_nn hP_c hQ_div
  have hdiag_le : ∀ a : Fin (N + 1),
      ‖((2 : ℂ) • (P ^ 3) - Q * P - (2 : ℂ) • (P * Q) + R3) a a‖ ≤
        (2 * n ^ 2 * C_P ^ 3 + 3 * n * C_P * C_Q + C_3) / (1 + y) := fun a ↦ by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have htri : ‖2 * (P ^ 3) a a - (Q * P) a a - 2 * (P * Q) a a + R3 a a‖ ≤
        2 * ‖(P ^ 3) a a‖ + ‖(Q * P) a a‖ + 2 * ‖(P * Q) a a‖ + ‖R3 a a‖ := by
      calc _ ≤ ‖2 * (P ^ 3) a a - (Q * P) a a - 2 * (P * Q) a a‖ + ‖R3 a a‖ := norm_add_le _ _
        _ ≤ ‖2 * (P ^ 3) a a - (Q * P) a a‖ + ‖2 * (P * Q) a a‖ + ‖R3 a a‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖2 * (P ^ 3) a a‖ + ‖(Q * P) a a‖ + ‖2 * (P * Q) a a‖ + ‖R3 a a‖ :=
            add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ = _ := by rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc _ ≤ 2 * ‖(P ^ 3) a a‖ + ‖(Q * P) a a‖ + 2 * ‖(P * Q) a a‖ + ‖R3 a a‖ := htri
      _ ≤ 2 * (n ^ 2 * C_P ^ 3 / (1 + y)) + n * C_Q * C_P / (1 + y) +
          2 * (n * C_P * C_Q / (1 + y)) + C_3 / (1 + y) := by
            gcongr; exacts [hP3_div a a, hQP_div a a, hPQ_div a a, h3_div a a]
      _ = _ := by ring
  change ‖((2 : ℂ) • (P ^ 3) - Q * P - (2 : ℂ) • (P * Q) + R3).trace‖ ≤ C / (1 + y)
  rw [Matrix.trace]
  calc ‖∑ a : Fin (N + 1), Matrix.diag _ a‖
      ≤ ∑ a : Fin (N + 1), ‖Matrix.diag _ a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (N + 1), (2 * n ^ 2 * C_P ^ 3 + 3 * n * C_P * C_Q + C_3) / (1 + y) :=
        Finset.sum_le_sum fun a _ ↦ hdiag_le a
    _ = C / (1 + y) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C, n,
          Nat.cast_add, Nat.cast_one]; ring

/-- Real-axis logarithmic derivative identity for `multiBreatherF`:
`∂_x f(x, t) / f(x, t) = i k + conj(multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t)`. -/
theorem multiBreatherF_deriv_div_eq_conj_logDerivC {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ)
    {c : Fin N → ℝ} (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    deriv (fun y : ℝ ↦ multiBreatherF k φ ξ₀ c x₀ y t) x /
        multiBreatherF k φ ξ₀ c x₀ x t =
      I * (k : ℂ) + conj (multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t) := by
  let d : ℂ := (-1 : ℂ) ^ N *
    Complex.exp ((φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ))
  have hrel : ∀ y : ℝ, multiBreatherF k φ ξ₀ c x₀ y t =
      d * Complex.exp (I * (k : ℂ) * (y : ℂ)) * conj (multiBreatherF' k φ ξ₀ c x₀ y t) := by
    intro y
    rw [multiBreatherF_def, multiBreatherMatF_def, ← multiBreatherFC_def,
      multiBreatherF'_def, multiBreatherMatF'_def, ← multiBreatherF'C_def,
      multiBreatherFC_eq_conj_F'C ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (z := (y : ℂ)) le_rfl t,
      Complex.conj_ofReal]
    have hexp_eq : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (y : ℂ) t + (φ : ℂ)) =
        Complex.exp ((φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ)) *
          Complex.exp (I * (k : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [twCoordC_ofReal, twCoord_def]; push_cast; ring
    rw [hexp_eq]; dsimp only [d]; ring
  have hd_ne : d ≠ 0 := mul_ne_zero (pow_ne_zero N (by norm_num)) (Complex.exp_ne_zero _)
  have hexp_ne : Complex.exp (I * (k : ℂ) * (x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hconj_ne : conj (multiBreatherF' k φ ξ₀ c x₀ x t) ≠ 0 :=
    star_ne_zero.mpr (multiBreatherF'_ne_zero ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t)
  have hf'_dx : HasDerivAt (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t)
      (deriv (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t) x) x := by
    have h1 := (hasDerivAt_multiBreatherF'C_z ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj
      (z := (x : ℂ)) le_rfl t).comp_ofReal
    have h2 : (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t) =
        fun y : ℝ ↦ multiBreatherF'C k φ ξ₀ c x₀ (y : ℂ) t := rfl
    rw [h2]; exact h1.differentiableAt.hasDerivAt
  have h_exp_d : HasDerivAt (fun y : ℝ ↦ Complex.exp (I * (k : ℂ) * (y : ℂ)))
      (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ))) x := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
      (I * (k : ℂ))
    simpa [mul_comm] using h1.cexp
  have h_conj_d := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf'_dx
  have hf_d : HasDerivAt (fun y : ℝ ↦ multiBreatherF k φ ξ₀ c x₀ y t)
      (d * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)) *
          conj (multiBreatherF' k φ ξ₀ c x₀ x t) +
        Complex.exp (I * (k : ℂ) * (x : ℂ)) *
          conj (deriv (fun y : ℝ ↦ multiBreatherF' k φ ξ₀ c x₀ y t) x))) x := by
    rw [funext hrel]; simpa [d, mul_assoc, mul_add] using (h_exp_d.mul h_conj_d).const_mul d
  rw [hf_d.deriv, hrel x,
    multiBreatherLogDerivC_eq_deriv_div_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t, map_div₀]
  field_simp [hd_ne, hexp_ne, hconj_ne]

/-- Exact real-axis formula for the multi-breather Hirota wave:
`hirotaWaveC multiBreatherF multiBreatherF' x t = k - 2 * Im(g(x, t))`. -/
theorem hirotaWaveC_multiBreather_eq {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    hirotaWaveC (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) x t =
      ((k - 2 * (multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t).im : ℝ) : ℂ) := by
  rw [hirotaWaveC_def,
    ← multiBreatherLogDerivC_eq_deriv_div_real ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t,
    multiBreatherF_deriv_div_eq_conj_logDerivC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t]
  let g := multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t
  change I * (g - (I * (k : ℂ) + conj g)) = ((k - 2 * g.im : ℝ) : ℂ)
  apply Complex.ext
  · simp [mul_re, mul_im]; ring
  · simp [mul_re, mul_im]

/-- Global boundedness of the Theorem 1 multi-breather wave on `ℝ × ℝ`. -/
theorem multiBreather_bounded {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ} (x₀ : Fin N → ℝ)
    (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) :
    ∃ B : ℝ, ∀ x t : ℝ,
      |hirotaWave (multiBreatherF k φ ξ₀ c x₀) (multiBreatherF' k φ ξ₀ c x₀) x t| ≤ B := by
  obtain ⟨C, _, hC⟩ :=
    multiBreatherLogDerivC_uniform_decay (ξ₀ := ξ₀) (x₀ := x₀) hk hφ hc_pos hc_gap hc_inj
  refine ⟨k + 2 * C, fun x t ↦ ?_⟩
  rw [hirotaWave_def, hirotaWaveC_multiBreather_eq ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj x t,
    Complex.ofReal_re]
  have hg_norm : ‖multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t‖ ≤ C := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, div_one] using hC t x 0 le_rfl
  have him_le : |(multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t).im| ≤ C :=
    (Complex.abs_im_le_norm _).trans hg_norm
  have htri : |k - 2 * (multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t).im| ≤
      k + 2 * |(multiBreatherLogDerivC k φ ξ₀ c x₀ (x : ℂ) t).im| :=
    (abs_sub _ _).trans_eq
      (by rw [abs_of_pos hk, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  linarith

end Papers.arxiv_2312_10268

end
