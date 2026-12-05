module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.Stereographic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Euclidean.Inversion

/-!
# GJMS Nonlinearity Weight and Kelvin Inversion Identities

This module formalizes the exponent `cAlpha`, the Euclidean GJMS nonlinear right-hand side
`gjmsNonlinearRHS`, and the Kelvin inversion covariance and change-of-variables identities on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2307_05401.cAlpha`, `Papers.arxiv_2307_05401.cAlpha_def`,
  `Papers.arxiv_2307_05401.cAlpha_nonpos`, `Papers.arxiv_2307_05401.cAlpha_neg`,
  `Papers.arxiv_2307_05401.two_mul_add_cAlpha`,
  `Papers.arxiv_2307_05401.cAlpha_add_identity`, `Papers.arxiv_2307_05401.neg_cAlpha_eq`.
* `Papers.arxiv_2307_05401.gjmsNonlinearRHS`, `Papers.arxiv_2307_05401.gjmsNonlinearRHS_def`,
  `Papers.arxiv_2307_05401.gjmsNonlinearRHS_pos`.
* `Papers.arxiv_2307_05401.norm_inv_sub_inv`,
  `Papers.arxiv_2307_05401.stereoConformalFactor_inv_smul`,
  `Papers.arxiv_2307_05401.gjmsNonlinearRHS_inversion`,
  `Papers.arxiv_2307_05401.setIntegral_image_inversion`,
  `Papers.arxiv_2307_05401.integral_comp_inversion`,
  `Papers.arxiv_2307_05401.setIntegral_compl_ball_eq_ball_inversion`,
  `Papers.arxiv_2307_05401.integral_gjmsNonlinearRHS_inversion`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Equation (1.7): `Papers.arxiv_2307_05401.gjmsNonlinearRHS`.
* Equation (2.3): `Papers.arxiv_2307_05401.cAlpha`.
* Lemma 2.4: `Papers.arxiv_2307_05401.norm_inv_sub_inv`,
  `Papers.arxiv_2307_05401.gjmsNonlinearRHS_inversion`,
  `Papers.arxiv_2307_05401.integral_comp_inversion`,
  `Papers.arxiv_2307_05401.integral_gjmsNonlinearRHS_inversion`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open EuclideanGeometry Filter MeasureTheory Metric PaperLib Set TauCeti Topology
open scoped InnerProductSpace

/-! ### Section 1: The Exponent `cAlpha` and the Euclidean GJMS Nonlinearity -/

/-- The critical exponent `c_α = α (2m - n) / 2 - (2m + n) / 2` appearing in the
Pohozaev-type identity and the stereographic weight of the GJMS nonlinearity. -/
def cAlpha (m n : ℕ) (α : ℝ) : ℝ :=
  α * (((2 * m : ℝ) - n) / 2) - ((2 * m : ℝ) + n) / 2

/-- Definitional unfolding of `cAlpha`. -/
theorem cAlpha_def (m n : ℕ) (α : ℝ) :
    cAlpha m n α = α * (((2 * m : ℝ) - n) / 2) - ((2 * m : ℝ) + n) / 2 := (rfl)

/-- `cAlpha m n α ≤ 0` when `n < 2m` and `α ≤ (n + 2m) / (2m - n)`. -/
theorem cAlpha_nonpos {m n : ℕ} {α : ℝ} (hnm : n < 2 * m)
    (hα : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    cAlpha m n α ≤ 0 := by
  have hpos : (0 : ℝ) < (2 * m : ℝ) - n := by
    have hn : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hmul : α * ((2 * m : ℝ) - n) ≤ (n : ℝ) + 2 * m := (le_div_iff₀ hpos).mp hα
  rw [cAlpha_def]
  linarith

/-- `cAlpha m n α < 0` when `n < 2m` and `α < (n + 2m) / (2m - n)`. -/
theorem cAlpha_neg {m n : ℕ} {α : ℝ} (hnm : n < 2 * m)
    (hα : α < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    cAlpha m n α < 0 := by
  have hpos : (0 : ℝ) < (2 * m : ℝ) - n := by
    have hn : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hmul : α * ((2 * m : ℝ) - n) < (n : ℝ) + 2 * m := (lt_div_iff₀ hpos).mp hα
  rw [cAlpha_def]
  linarith

/-- Algebraic identity `2m + c_α = (2m - n) (1 + α) / 2`. -/
theorem two_mul_add_cAlpha (m n : ℕ) (α : ℝ) :
    (2 * m : ℝ) + cAlpha m n α = ((2 * m : ℝ) - n) * ((1 + α) / 2) := by
  rw [cAlpha_def]; ring

/-- Algebraic identity `m (1 - α) + n (1 + α) / 2 + c_α = 0`. -/
theorem cAlpha_add_identity (m n : ℕ) (α : ℝ) :
    (m : ℝ) * (1 - α) + (n : ℝ) * ((1 + α) / 2) + cAlpha m n α = 0 := by
  rw [cAlpha_def]; ring

/-- Formula `-c_α = (n + 2m) / 2 + α (n - 2m) / 2`. -/
theorem neg_cAlpha_eq (m n : ℕ) (α : ℝ) :
    -cAlpha m n α = ((n : ℝ) + 2 * m) / 2 + α * (((n : ℝ) - 2 * m) / 2) := by
  rw [cAlpha_def]; ring

/-- The Euclidean GJMS nonlinear right-hand side
`F_{ε, u}(x) = ε (2 / (1 + ‖x‖²))^{2m} u(x) + (2 / (1 + ‖x‖²))^{-c_α} u(x)^{-α}`. -/
def gjmsNonlinearRHS (m n : ℕ) (ε α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ε * stereoConformalFactor x ^ (2 * m) * u x +
    stereoConformalFactor x ^ (-cAlpha m n α) * (u x) ^ (-α)

/-- Definitional unfolding of `gjmsNonlinearRHS`. -/
theorem gjmsNonlinearRHS_def (m n : ℕ) (ε α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gjmsNonlinearRHS m n ε α u x =
      ε * stereoConformalFactor x ^ (2 * m) * u x +
        stereoConformalFactor x ^ (-cAlpha m n α) * (u x) ^ (-α) := (rfl)

/-- Positivity of `gjmsNonlinearRHS` when `ε ≥ 0` and `u x > 0`. -/
theorem gjmsNonlinearRHS_pos {m n : ℕ} {ε α : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hu : 0 < u x) :
    0 < gjmsNonlinearRHS m n ε α u x := by
  rw [gjmsNonlinearRHS_def]
  have hf : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have h1 : 0 ≤ ε * stereoConformalFactor x ^ (2 * m) * u x := by positivity
  have h2 : 0 < stereoConformalFactor x ^ (-cAlpha m n α) * (u x) ^ (-α) := by positivity
  linarith

/-! ### Section 2: Kelvin Inversion Identities and Change of Variables -/

/-- Distance identity under unit-sphere inversion:
`‖‖x‖⁻² x - ‖z‖⁻² z‖ = ‖x - z‖ / (‖x‖ ‖z‖)` for `x ≠ 0` and `z ≠ 0`. -/
theorem norm_inv_sub_inv {n : ℕ} {x z : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hz : z ≠ 0) :
    ‖(‖x‖ ^ 2)⁻¹ • x - (‖z‖ ^ 2)⁻¹ • z‖ = ‖x - z‖ / (‖x‖ * ‖z‖) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖(‖x‖ ^ 2)⁻¹ • x - (‖z‖ ^ 2)⁻¹ • z‖ ^ 2 = (‖x - z‖ / (‖x‖ * ‖z‖)) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx0)),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hz0)),
      real_inner_smul_left, real_inner_smul_right, div_pow, norm_sub_sq_real]
    field_simp
    ring
  have h1 : 0 ≤ ‖(‖x‖ ^ 2)⁻¹ • x - (‖z‖ ^ 2)⁻¹ • z‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x - z‖ / (‖x‖ * ‖z‖) := div_nonneg (norm_nonneg _) (mul_nonneg hx0.le hz0.le)
  nlinarith

/-- Conformal factor under unit-sphere inversion:
`stereoConformalFactor ((‖x‖ ^ 2)⁻¹ • x) = ‖x‖ ^ 2 * stereoConformalFactor x` for `x ≠ 0`. -/
theorem stereoConformalFactor_inv_smul {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    stereoConformalFactor ((‖x‖ ^ 2)⁻¹ • x) = ‖x‖ ^ 2 * stereoConformalFactor x := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [stereoConformalFactor_def, stereoConformalFactor_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖))]
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Covariance of `gjmsNonlinearRHS` under Kelvin inversion:
if `uS x = ‖x‖ ^ (2m - n) * uN (‖x‖⁻² x)`, then
`gjmsNonlinearRHS m n ε α uN (‖x‖⁻² x) = ‖x‖ ^ (2m + n) * gjmsNonlinearRHS m n ε α uS x`. -/
theorem gjmsNonlinearRHS_inversion {m n : ℕ} {ε α : ℝ} {uN uS : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnm : n ≤ 2 * m) (hx : x ≠ 0)
    (huN : 0 < uN ((‖x‖ ^ 2)⁻¹ • x))
    (hrel : uS x = ‖x‖ ^ (2 * m - n : ℕ) * uN ((‖x‖ ^ 2)⁻¹ • x)) :
    gjmsNonlinearRHS m n ε α uN ((‖x‖ ^ 2)⁻¹ • x) =
      ‖x‖ ^ (2 * m + n : ℕ) * gjmsNonlinearRHS m n ε α uS x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf0 : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have hcast : ((2 * m - n : ℕ) : ℝ) = (2 * m : ℝ) - n := by
    rw [Nat.cast_sub hnm]; push_cast; ring
  rw [gjmsNonlinearRHS_def, gjmsNonlinearRHS_def, stereoConformalFactor_inv_smul hx, hrel]
  have hterm1 :
      ε * (‖x‖ ^ 2 * stereoConformalFactor x) ^ (2 * m) * uN ((‖x‖ ^ 2)⁻¹ • x) =
        ‖x‖ ^ (2 * m + n : ℕ) *
          (ε * stereoConformalFactor x ^ (2 * m) *
            (‖x‖ ^ (2 * m - n : ℕ) * uN ((‖x‖ ^ 2)⁻¹ • x))) := by
    rw [mul_pow, ← pow_mul]
    have hexp : 2 * (2 * m) = (2 * m + n) + (2 * m - n) := by omega
    calc
      ε * (‖x‖ ^ (2 * (2 * m)) * stereoConformalFactor x ^ (2 * m)) * uN ((‖x‖ ^ 2)⁻¹ • x)
          = ε * (‖x‖ ^ (2 * m + n) * ‖x‖ ^ (2 * m - n) * stereoConformalFactor x ^ (2 * m)) *
              uN ((‖x‖ ^ 2)⁻¹ • x) := by rw [← pow_add, ← hexp]
      _ = ‖x‖ ^ (2 * m + n) *
            (ε * stereoConformalFactor x ^ (2 * m) *
              (‖x‖ ^ (2 * m - n) * uN ((‖x‖ ^ 2)⁻¹ • x))) := by ring
  have hterm2 :
      (‖x‖ ^ 2 * stereoConformalFactor x) ^ (-cAlpha m n α) * uN ((‖x‖ ^ 2)⁻¹ • x) ^ (-α) =
        ‖x‖ ^ (2 * m + n : ℕ) *
          (stereoConformalFactor x ^ (-cAlpha m n α) *
            (‖x‖ ^ (2 * m - n : ℕ) * uN ((‖x‖ ^ 2)⁻¹ • x)) ^ (-α)) := by
    rw [Real.mul_rpow (sq_nonneg ‖x‖) hf0.le,
      Real.mul_rpow (pow_nonneg hx0.le _) huN.le,
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le,
      ← Real.rpow_natCast ‖x‖ (2 * m - n), ← Real.rpow_mul hx0.le,
      ← Real.rpow_natCast ‖x‖ (2 * m + n)]
    have hexp : ((2 : ℕ) : ℝ) * (-cAlpha m n α) =
        ((2 * m + n : ℕ) : ℝ) + ((2 * m - n : ℕ) : ℝ) * (-α) := by
      rw [hcast, cAlpha_def]; push_cast; ring
    rw [hexp, Real.rpow_add hx0]
    ring
  rw [mul_add, ← hterm1, ← hterm2]

private theorem inversion_zero_one_eq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    inversion (0 : EuclideanSpace ℝ (Fin n)) 1 z = (‖z‖ ^ 2)⁻¹ • z := by
  simp only [inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
    one_div, inv_pow]

/-- Change of variables under unit-sphere inversion on any measurable subset of `ℝⁿ \ {0}`
for `n ≥ 1`. -/
theorem setIntegral_image_inversion {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 1 ≤ n) {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ s) (g : EuclideanSpace ℝ (Fin n) → F) :
    ∫ y in (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) '' s, g y =
      ∫ z in s, ‖z‖ ^ (-2 * (n : ℝ)) • g ((‖z‖ ^ 2)⁻¹ • z) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let inv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := inversion 0 1
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) = inv :=
    funext fun z ↦ (inversion_zero_one_eq z).symm
  rw [hfun]
  have hderiv : ∀ z ∈ s, HasFDerivWithinAt inv (fderiv ℝ inv z) s z := fun z hz ↦ by
    have hf := hasFDerivAt_inversion (c := (0 : EuclideanSpace ℝ (Fin n))) (R := (1 : ℝ))
      (fun h ↦ h0 (h ▸ hz))
    rw [hf.fderiv]
    exact hf.hasFDerivWithinAt
  have hinj : Set.InjOn inv s := fun x hx y hy hxy ↦ by
    have h1 := congrArg inv hxy
    simpa only [inv, inversion_inversion (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] using h1
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv hinj g]
  refine setIntegral_congr_fun hs fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hdet : |(fderiv ℝ inv z).det| = ‖z‖ ^ (-2 * (n : ℝ)) := by
    rw [ContinuousLinearMap.det, det_fderiv_inversion, abs_neg, dist_zero_right,
      finrank_euclideanSpace_fin, one_div, inv_pow, abs_of_pos (by positivity),
      ← Real.rpow_natCast ‖z‖ (2 * n), ← Real.rpow_neg hzn.le]
    congr 1
    push_cast
    ring
  rw [hdet]
  dsimp only [inv]
  rw [inversion_zero_one_eq]

/-- Whole-space Kelvin inversion change of variables on `ℝⁿ` (`n ≥ 1`):
`∫ y, g y = ∫ z, ‖z‖ ^ (-2n) * g (‖z‖⁻² z)`. -/
theorem integral_comp_inversion {n : ℕ} (hn : 1 ≤ n) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y, g y = ∫ z, ‖z‖ ^ (-2 * (n : ℝ)) * g ((‖z‖ ^ 2)⁻¹ • z) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) :=
    (measurableSet_singleton 0).compl
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
    simp
  have himg : (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) ''
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) = {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      have hne : inversion (0 : EuclideanSpace ℝ (Fin n)) 1 z ≠ 0 :=
        (inversion_eq_center one_ne_zero).not.mpr hz
      rwa [inversion_zero_one_eq] at hne
    · intro hy
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      refine ⟨(‖y‖ ^ 2)⁻¹ • y, ?_, ?_⟩
      · simp only [mem_compl_iff, mem_singleton_iff]
        have hne : inversion (0 : EuclideanSpace ℝ (Fin n)) 1 y ≠ 0 :=
          (inversion_eq_center one_ne_zero).not.mpr hy
        rwa [inversion_zero_one_eq] at hne
      · dsimp only
        rw [← inversion_zero_one_eq, ← inversion_zero_one_eq,
          inversion_inversion (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
  have hμ : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) =ᵐ[volume] univ := by
    rw [ae_eq_univ, compl_compl]
    exact measure_singleton 0
  calc
    ∫ y, g y = ∫ y in ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), g y := by
      rw [setIntegral_congr_set hμ, setIntegral_univ]
    _ = ∫ y in (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) ''
          ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), g y := by rw [himg]
    _ = ∫ z in ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _),
          ‖z‖ ^ (-2 * (n : ℝ)) * g ((‖z‖ ^ 2)⁻¹ • z) := by
      simpa only [smul_eq_mul] using setIntegral_image_inversion hn hs h0 g
    _ = ∫ z, ‖z‖ ^ (-2 * (n : ℝ)) * g ((‖z‖ ^ 2)⁻¹ • z) := by
      rw [setIntegral_congr_set hμ, setIntegral_univ]

/-- Exterior-to-interior Kelvin inversion change of variables on `ℝⁿ` (`n ≥ 1`):
`∫ y in (ball 0 1)ᶜ, g y = ∫ z in ball 0 1, ‖z‖ ^ (-2n) * g (‖z‖⁻² z)`. -/
theorem setIntegral_compl_ball_eq_ball_inversion {n : ℕ} (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, g y =
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖z‖ ^ (-2 * (n : ℝ)) * g ((‖z‖ ^ 2)⁻¹ • z) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let s : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 \ {0}
  have hs : MeasurableSet s := measurableSet_ball.diff (measurableSet_singleton 0)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ s := fun h ↦ h.2 rfl
  have himg : (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) '' s =
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzb, hz0⟩, rfl⟩
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      have hz0' : z ≠ 0 := hz0
      rw [← inversion_zero_one_eq, ← dist_zero_right,
        TauCeti.lt_dist_inversion_center_iff zero_lt_one hz0', dist_zero_right]
      exact mem_ball_zero_iff.mp hzb
    · intro hy
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy; norm_num at hy
      refine ⟨(‖y‖ ^ 2)⁻¹ • y, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, ← inversion_zero_one_eq, ← dist_zero_right,
          TauCeti.dist_inversion_center_lt_iff zero_lt_one hy0, dist_zero_right]
        exact hy
      · simp only [mem_singleton_iff]
        have hne : inversion (0 : EuclideanSpace ℝ (Fin n)) 1 y ≠ 0 :=
          (inversion_eq_center one_ne_zero).not.mpr hy0
        rwa [inversion_zero_one_eq] at hne
      · dsimp only
        rw [← inversion_zero_one_eq, ← inversion_zero_one_eq,
          inversion_inversion (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
  have hs_ae : s =ᵐ[volume] ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : s \ ball (0 : EuclideanSpace ℝ (Fin n)) 1 = ∅ :=
        Set.sdiff_eq_empty.mpr Set.sdiff_subset
      rw [hsub, measure_empty]
    · have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ s ⊆ {0} := fun x hx ↦ by
        by_contra hne
        exact hx.2 ⟨hx.1, hne⟩
      exact measure_mono_null hsub (measure_singleton 0)
  have hcompl_ae : (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ =ᵐ[volume]
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ \
          (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_compl_iff, mem_closedBall, mem_ball, mem_empty_iff_false,
          iff_false, not_and, not_not]
        intro h
        exact not_lt.mpr (not_le.mp h).le
      rw [hsub, measure_empty]
    · have hsub : (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ \
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ⊆
            sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro x hx
        simp only [Set.mem_sdiff, mem_compl_iff, mem_ball, mem_closedBall, not_lt, not_not] at hx
        exact mem_sphere.mpr (le_antisymm hx.2 hx.1)
      exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 1)
  calc
    ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, g y
        = ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ, g y :=
          setIntegral_congr_set hcompl_ae.symm
    _ = ∫ y in (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) '' s, g y := by
          rw [himg]
    _ = ∫ z in s, ‖z‖ ^ (-2 * (n : ℝ)) * g ((‖z‖ ^ 2)⁻¹ • z) := by
          simpa only [smul_eq_mul] using setIntegral_image_inversion hn hs h0 g
    _ = ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖z‖ ^ (-2 * (n : ℝ)) * g ((‖z‖ ^ 2)⁻¹ • z) :=
          setIntegral_congr_set hs_ae

/-- Integral covariance of the polyharmonic Riesz potential of `gjmsNonlinearRHS` under unit-sphere
Kelvin inversion: if `1 ≤ n`, `n ≤ 2 * m`, `uN` is positive away from `0`, and
`uS z = ‖z‖ ^ (2m - n) * uN (‖z‖⁻² z)` for `z ≠ 0`, then for every `x ≠ 0`,
`‖x‖ ^ (2m - n) * ∫ y, ‖‖x‖⁻² x - y‖ ^ (2m - n) * gjmsNonlinearRHS m n ε α uN y`
`= ∫ z, ‖x - z‖ ^ (2m - n) * gjmsNonlinearRHS m n ε α uS z`. -/
theorem integral_gjmsNonlinearRHS_inversion {m n : ℕ} {ε α : ℝ}
    {uN uS : EuclideanSpace ℝ (Fin n) → ℝ} (hn : 1 ≤ n) (hnm : n ≤ 2 * m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (huN : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < uN z)
    (hrel : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      uS z = ‖z‖ ^ (2 * m - n : ℕ) * uN ((‖z‖ ^ 2)⁻¹ • z)) :
    ‖x‖ ^ (2 * m - n : ℕ) *
        ∫ y, ‖(‖x‖ ^ 2)⁻¹ • x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α uN y =
      ∫ z, ‖x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α uS z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [integral_comp_inversion hn, ← integral_const_mul]
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, z ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
  dsimp only
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hz_inv : (‖z‖ ^ 2)⁻¹ • z ≠ 0 :=
    smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hz0.ne')) hz
  rw [norm_inv_sub_inv hx hz,
    gjmsNonlinearRHS_inversion hnm hz (huN _ hz_inv) (hrel z hz), div_pow, mul_pow]
  have hcast : ((2 * m - n : ℕ) : ℝ) = (2 * m : ℝ) - n := by
    rw [Nat.cast_sub hnm]; push_cast; ring
  have hzpow : (‖z‖ ^ (2 * m - n : ℕ))⁻¹ * (‖z‖ ^ (-2 * (n : ℝ)) * ‖z‖ ^ (2 * m + n : ℕ)) =
      1 := by
    rw [← Real.rpow_natCast ‖z‖ (2 * m - n), ← Real.rpow_neg hz0.le,
      ← Real.rpow_natCast ‖z‖ (2 * m + n), ← Real.rpow_add hz0, ← Real.rpow_add hz0, hcast]
    have hexp : -((2 * m : ℝ) - n) + (-2 * (n : ℝ) + ((2 * m + n : ℕ) : ℝ)) = 0 := by
      push_cast; ring
    rw [hexp, Real.rpow_zero]
  have hxne : ‖x‖ ^ (2 * m - n : ℕ) ≠ 0 := pow_ne_zero _ hx0.ne'
  calc
    ‖x‖ ^ (2 * m - n : ℕ) *
        (‖z‖ ^ (-2 * (n : ℝ)) *
          ((‖x - z‖ ^ (2 * m - n : ℕ) /
              (‖x‖ ^ (2 * m - n : ℕ) * ‖z‖ ^ (2 * m - n : ℕ))) *
            (‖z‖ ^ (2 * m + n : ℕ) * gjmsNonlinearRHS m n ε α uS z)))
        = (‖x‖ ^ (2 * m - n : ℕ) * (‖x‖ ^ (2 * m - n : ℕ))⁻¹) *
            ((‖z‖ ^ (2 * m - n : ℕ))⁻¹ * (‖z‖ ^ (-2 * (n : ℝ)) * ‖z‖ ^ (2 * m + n : ℕ))) *
            (‖x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α uS z) := by
          rw [div_eq_mul_inv, mul_inv]; ring
    _ = ‖x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α uS z := by
          rw [mul_inv_cancel₀ hxne, hzpow, one_mul, one_mul]

end Papers.arxiv_2307_05401

end
