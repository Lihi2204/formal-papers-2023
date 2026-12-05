module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02269.U2Schwartz

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Strong `L²`-Differentiability of Bosonic Ladder Operators along `U₂` Orbits

Proves the polynomial `L²`-norm growth bound for continuous operators on `𝓢(ℝ, ℂ)` evaluated at
Hermite functions via nuclear seminorm bounds, differentiates the explicit Fock matrix coefficients
`u2CoeffA`–`D` of `U₂(t)`, and establishes strong `L²`-differentiability of any spin-boson tensor
operator `A ⊗ B` (in particular `I ⊗ a` and `I ⊗ a†`) along `coreU2Flow lam Δ t Φ`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_02269.exists_norm_toL2CLM_comp_hermiteSchwartzC_le`
- `Papers.arxiv_2301_02269.hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow`
- `Papers.arxiv_2301_02269.continuous_coreToHilbert_coreTensorOp_coreU2Flow`
- `Papers.arxiv_2301_02269.hasDerivAt_coreToHilbert_annihilCoreOp_coreU2Flow`
- `Papers.arxiv_2301_02269.hasDerivAt_coreToHilbert_createCoreOp_coreU2Flow`

## Source correspondence

Supports the integration-by-parts proof of Lemma `eqn:intparts1` in
`RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`, `lines 514–538`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology NNReal

/-! ### 1. Derivatives of `U₂(t)` Fock Matrix Elements -/

private theorem hasDerivAt_cexp_i_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (r : ℂ)))
      ((Complex.I * (r : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (r : ℂ))) t := by
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t))
  have ha : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (r : ℂ))
      (Complex.I * (r : ℂ)) t := by
    convert (hid.const_mul Complex.I).mul_const (r : ℂ) using 1; ring
  simpa [mul_comm] using ha.cexp

private theorem hasDerivAt_cexp_neg_i_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (s : ℂ) * (r : ℂ))))
      (-(Complex.I * (r : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (r : ℂ)))) t := by
  have h := hasDerivAt_cexp_i_mul (-r) t
  simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using h

private theorem hasDerivAt_u2CoeffA (lam Δ t : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ u2CoeffA lam Δ s n)
      (-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffA lam Δ t n +
        ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffB lam Δ t n)) t := by
  have heq : (fun s : ℝ ↦ u2CoeffA lam Δ s n) = fun s : ℝ ↦
      ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 *
          Complex.exp (-(Complex.I * (s : ℂ) * (jcEigRad lam Δ n : ℂ))) +
        ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 *
          Complex.exp (Complex.I * (s : ℂ) * (jcEigRad lam Δ n : ℂ)) :=
    funext fun s ↦ u2CoeffA_eq_jcBlock lam Δ s n
  rw [heq]
  convert ((hasDerivAt_cexp_neg_i_mul (jcEigRad lam Δ n) t).const_mul
      (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2)).add
    ((hasDerivAt_cexp_i_mul (jcEigRad lam Δ n) t).const_mul
      (((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2)) using 1
  have hnorm : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast jcBlockCoeff_norm_sq lam Δ n
  have hc1 : (jcEigRad lam Δ n : ℂ) *
      (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 - ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) =
      ((Δ / 2 : ℝ) : ℂ) := by exact_mod_cast jcBlockCoeff_sq_sub lam Δ n
  have hc2 : (jcEigRad lam Δ n : ℂ) *
      (2 * ((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ)) =
      ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
    exact_mod_cast jcBlockCoeff_two_mul lam Δ n
  rw [u2CoeffA_eq_jcBlock, u2CoeffB_eq_jcBlock, ← hc1, ← hc2]
  set c1 : ℂ := ((jcBlockCoeff lam Δ n).1 : ℂ)
  set c2 : ℂ := ((jcBlockCoeff lam Δ n).2 : ℂ)
  set r : ℂ := (jcEigRad lam Δ n : ℂ)
  set E1 := Complex.exp (-(Complex.I * (t : ℂ) * r))
  set E2 := Complex.exp (Complex.I * (t : ℂ) * r)
  have hmul : c1 ^ 2 * (-(Complex.I * r) * E1) + c2 ^ 2 * (Complex.I * r * E2) =
      (c1 ^ 2 * (-(Complex.I * r) * E1) + c2 ^ 2 * (Complex.I * r * E2)) *
        (c1 ^ 2 + c2 ^ 2) := by
    rw [hnorm, mul_one]
  rw [hmul]; ring

private theorem hasDerivAt_u2CoeffB (lam Δ t : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ u2CoeffB lam Δ s n)
      (-Complex.I * (((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffA lam Δ t n -
        ((Δ / 2 : ℝ) : ℂ) * u2CoeffB lam Δ t n)) t := by
  have heq : (fun s : ℝ ↦ u2CoeffB lam Δ s n) = fun s : ℝ ↦
      ((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ) *
        (Complex.exp (-(Complex.I * (s : ℂ) * (jcEigRad lam Δ n : ℂ))) -
          Complex.exp (Complex.I * (s : ℂ) * (jcEigRad lam Δ n : ℂ))) :=
    funext fun s ↦ u2CoeffB_eq_jcBlock lam Δ s n
  rw [heq]
  convert (((hasDerivAt_cexp_neg_i_mul (jcEigRad lam Δ n) t).sub
      (hasDerivAt_cexp_i_mul (jcEigRad lam Δ n) t)).const_mul
      (((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ))) using 1
  have hnorm : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast jcBlockCoeff_norm_sq lam Δ n
  have hc1 : (jcEigRad lam Δ n : ℂ) *
      (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 - ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) =
      ((Δ / 2 : ℝ) : ℂ) := by exact_mod_cast jcBlockCoeff_sq_sub lam Δ n
  have hc2 : (jcEigRad lam Δ n : ℂ) *
      (2 * ((jcBlockCoeff lam Δ n).1 : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ)) =
      ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
    exact_mod_cast jcBlockCoeff_two_mul lam Δ n
  rw [u2CoeffA_eq_jcBlock, u2CoeffB_eq_jcBlock, ← hc1, ← hc2]
  set c1 : ℂ := ((jcBlockCoeff lam Δ n).1 : ℂ)
  set c2 : ℂ := ((jcBlockCoeff lam Δ n).2 : ℂ)
  set r : ℂ := (jcEigRad lam Δ n : ℂ)
  set E1 := Complex.exp (-(Complex.I * (t : ℂ) * r))
  set E2 := Complex.exp (Complex.I * (t : ℂ) * r)
  have hmul : c1 * c2 * (-(Complex.I * r) * E1 - Complex.I * r * E2) =
      (c1 * c2 * (-(Complex.I * r) * E1 - Complex.I * r * E2)) * (c1 ^ 2 + c2 ^ 2) := by
    rw [hnorm, mul_one]
  rw [hmul]; ring

private theorem hasDerivAt_u2CoeffC (lam Δ t : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ u2CoeffC lam Δ s n)
      (-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffC lam Δ t n +
        ((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * u2CoeffD lam Δ t n)) t := by
  rcases n with _ | m
  · simp [u2CoeffC_zero, hasDerivAt_const]
  · have heq : (fun s : ℝ ↦ u2CoeffC lam Δ s (m + 1)) = fun s : ℝ ↦
        ((jcBlockCoeff lam Δ m).1 : ℂ) * ((jcBlockCoeff lam Δ m).2 : ℂ) *
          (Complex.exp (-(Complex.I * (s : ℂ) * (jcEigRad lam Δ m : ℂ))) -
            Complex.exp (Complex.I * (s : ℂ) * (jcEigRad lam Δ m : ℂ))) :=
      funext fun s ↦ (u2CoeffC_succ_eq_u2CoeffB lam Δ s m).trans (u2CoeffB_eq_jcBlock lam Δ s m)
    rw [heq]
    convert (((hasDerivAt_cexp_neg_i_mul (jcEigRad lam Δ m) t).sub
        (hasDerivAt_cexp_i_mul (jcEigRad lam Δ m) t)).const_mul
        (((jcBlockCoeff lam Δ m).1 : ℂ) * ((jcBlockCoeff lam Δ m).2 : ℂ))) using 1
    have hnorm : ((jcBlockCoeff lam Δ m).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ m).2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast jcBlockCoeff_norm_sq lam Δ m
    have hc1 : (jcEigRad lam Δ m : ℂ) *
        (((jcBlockCoeff lam Δ m).1 : ℂ) ^ 2 - ((jcBlockCoeff lam Δ m).2 : ℂ) ^ 2) =
        ((Δ / 2 : ℝ) : ℂ) := by exact_mod_cast jcBlockCoeff_sq_sub lam Δ m
    have hc2 : (jcEigRad lam Δ m : ℂ) *
        (2 * ((jcBlockCoeff lam Δ m).1 : ℂ) * ((jcBlockCoeff lam Δ m).2 : ℂ)) =
        ((lam * Real.sqrt (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_two_mul lam Δ m)
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one] using h
    rw [u2CoeffC_succ_eq_u2CoeffB, u2CoeffB_eq_jcBlock, u2CoeffD_succ_eq_jcBlock, ← hc1, ← hc2]
    set c1 : ℂ := ((jcBlockCoeff lam Δ m).1 : ℂ)
    set c2 : ℂ := ((jcBlockCoeff lam Δ m).2 : ℂ)
    set r : ℂ := (jcEigRad lam Δ m : ℂ)
    set E1 := Complex.exp (-(Complex.I * (t : ℂ) * r))
    set E2 := Complex.exp (Complex.I * (t : ℂ) * r)
    have hmul : c1 * c2 * (-(Complex.I * r) * E1 - Complex.I * r * E2) =
        (c1 * c2 * (-(Complex.I * r) * E1 - Complex.I * r * E2)) * (c1 ^ 2 + c2 ^ 2) := by
      rw [hnorm, mul_one]
    rw [hmul]; ring

private theorem hasDerivAt_u2CoeffD (lam Δ t : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ u2CoeffD lam Δ s n)
      (-Complex.I * (((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * u2CoeffC lam Δ t n -
        ((Δ / 2 : ℝ) : ℂ) * u2CoeffD lam Δ t n)) t := by
  rcases n with _ | m
  · have heq : (fun s : ℝ ↦ u2CoeffD lam Δ s 0) =
        fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * ((Δ / 2 : ℝ) : ℂ)) :=
      funext fun s ↦ u2CoeffD_zero_eq_exp Δ s lam
    rw [heq]
    convert hasDerivAt_cexp_i_mul (Δ / 2) t using 1
    rw [u2CoeffC_zero, u2CoeffD_zero_eq_exp]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Complex.ofReal_zero, zero_sub]
    ring
  · have heq : (fun s : ℝ ↦ u2CoeffD lam Δ s (m + 1)) = fun s : ℝ ↦
        ((jcBlockCoeff lam Δ m).2 : ℂ) ^ 2 *
            Complex.exp (-(Complex.I * (s : ℂ) * (jcEigRad lam Δ m : ℂ))) +
          ((jcBlockCoeff lam Δ m).1 : ℂ) ^ 2 *
            Complex.exp (Complex.I * (s : ℂ) * (jcEigRad lam Δ m : ℂ)) :=
      funext fun s ↦ u2CoeffD_succ_eq_jcBlock lam Δ s m
    rw [heq]
    convert ((hasDerivAt_cexp_neg_i_mul (jcEigRad lam Δ m) t).const_mul
        (((jcBlockCoeff lam Δ m).2 : ℂ) ^ 2)).add
      ((hasDerivAt_cexp_i_mul (jcEigRad lam Δ m) t).const_mul
        (((jcBlockCoeff lam Δ m).1 : ℂ) ^ 2)) using 1
    have hnorm : ((jcBlockCoeff lam Δ m).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ m).2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast jcBlockCoeff_norm_sq lam Δ m
    have hc1 : (jcEigRad lam Δ m : ℂ) *
        (((jcBlockCoeff lam Δ m).1 : ℂ) ^ 2 - ((jcBlockCoeff lam Δ m).2 : ℂ) ^ 2) =
        ((Δ / 2 : ℝ) : ℂ) := by exact_mod_cast jcBlockCoeff_sq_sub lam Δ m
    have hc2 : (jcEigRad lam Δ m : ℂ) *
        (2 * ((jcBlockCoeff lam Δ m).1 : ℂ) * ((jcBlockCoeff lam Δ m).2 : ℂ)) =
        ((lam * Real.sqrt (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_two_mul lam Δ m)
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one] using h
    rw [u2CoeffC_succ_eq_u2CoeffB, u2CoeffB_eq_jcBlock, u2CoeffD_succ_eq_jcBlock, ← hc1, ← hc2]
    set c1 : ℂ := ((jcBlockCoeff lam Δ m).1 : ℂ)
    set c2 : ℂ := ((jcBlockCoeff lam Δ m).2 : ℂ)
    set r : ℂ := (jcEigRad lam Δ m : ℂ)
    set E1 := Complex.exp (-(Complex.I * (t : ℂ) * r))
    set E2 := Complex.exp (Complex.I * (t : ℂ) * r)
    have hmul : c2 ^ 2 * (-(Complex.I * r) * E1) + c1 ^ 2 * (Complex.I * r * E2) =
        (c2 ^ 2 * (-(Complex.I * r) * E1) + c1 ^ 2 * (Complex.I * r * E2)) *
          (c1 ^ 2 + c2 ^ 2) := by
      rw [hnorm, mul_one]
    rw [hmul]; ring

/-! ### 2. Polynomial `L²`-Norm Bounds and Strong Differentiability along `U₂` Orbits -/

private noncomputable def u2EuclidFinOneLIE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    rfl

private noncomputable def u2OfFinOneSchwartz :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ u2EuclidFinOneLIE.toContinuousLinearEquiv.symm

private theorem u2OfFinOneSchwartz_hermitePiSchwartz (n : ℕ) :
    u2OfFinOneSchwartz (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n)) =
      hermiteSchwartzC n := by
  ext t
  rw [u2OfFinOneSchwartz, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.hermitePiSchwartz_apply, Fin.prod_univ_one, hermiteSchwartzC_apply]
  rfl

/-- Polynomial `L²`-norm growth bound for any continuous operator on Schwartz space:
`‖toL2CLM (B (hermiteSchwartzC n))‖ ≤ C (n + 1)^K`. -/
theorem exists_norm_toL2CLM_comp_hermiteSchwartzC_le (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ n : ℕ, ‖toL2CLM (B (hermiteSchwartzC n))‖ ≤ C * ((n : ℝ) + 1) ^ K := by
  let S : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] L2C :=
    (toL2CLM.comp B).comp u2OfFinOneSchwartz
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin 1)) ℂ)
    ((normSeminorm ℂ L2C).comp S.toLinearMap) (continuous_norm.comp S.continuous)
  choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦
    SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 p.1 p.2
  let K : ℕ := s.sup Np
  let C₁ : ℝ := ∑ p ∈ s, Cp p
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  refine ⟨(D : ℝ) * C₁ + 1, by positivity, K, fun n ↦ ?_⟩
  let α : Fin 1 → ℕ := fun _ ↦ n
  have hW : (1 : ℝ) + ∑ i : Fin 1, (α i : ℝ) = (n : ℝ) + 1 := by simp [α, add_comm]
  have hW1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
      (SchwartzMap.hermitePiSchwartz 1 α) ≤ C₁ * ((n : ℝ) + 1) ^ K :=
    Seminorm.finset_sup_apply_le (mul_nonneg hC₁ (by positivity)) fun p hp ↦
      ((hpp p α).trans_eq (by rw [hW])).trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)
  have hstep := hs (SchwartzMap.hermitePiSchwartz 1 α)
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, coe_normSeminorm, S,
    ContinuousLinearMap.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul] at hstep
  dsimp only [α] at hstep hsup
  rw [u2OfFinOneSchwartz_hermitePiSchwartz] at hstep
  nlinarith [hstep.trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg),
    one_le_pow₀ hW1 (n := K)]

private noncomputable def tmulLeftCLM (v : EuclideanSpace ℂ (Fin 2)) : L2C →L[ℂ] SpinBosonH :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ v ⊗ₜ[ℂ] f
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun _ _ ↦ TensorProduct.tmul_smul _ _ _ }
    ‖v‖ (fun f ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.norm_tmul])

private theorem tmulLeftCLM_apply (v : EuclideanSpace ℂ (Fin 2)) (f : L2C) :
    tmulLeftCLM v f = v ⊗ₜ[ℂ] f := rfl

private theorem summable_inv_add_one_sq :
    Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hp := Real.summable_nat_pow_inv.2 (show 1 < 2 by norm_num)
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1] at hp
  exact hp.congr fun n ↦ by simp

private theorem hasDerivAt_tsum_weighted_hermite
    (w w' : ℕ → ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw_bd : ∀ n s, ‖w n s‖ ≤ 1)
    (hw_deriv : ∀ n s, HasDerivAt (w n) (w' n s) s)
    (hw'_bd : ∀ n s, ‖w' n s‖ ≤ M * ((n : ℝ) + 1))
    (coeff : ℕ → ℂ)
    (hcoeff : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ‖coeff n‖ ≤ C)
    (v : ℕ → L2C) (hv : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ n : ℕ, ‖v n‖ ≤ C * ((n : ℝ) + 1) ^ K)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, (w n s * coeff n) • v n)
      (∑' n : ℕ, (w' n t * coeff n) • v n) t := by
  rcases hv with ⟨C, hC, K, hvbd⟩
  obtain ⟨D, hD⟩ := hcoeff (K + 3)
  let g : ℕ → ℝ → L2C := fun n s ↦ (w n s * coeff n) • v n
  let g' : ℕ → ℝ → L2C := fun n s ↦ (w' n s * coeff n) • v n
  let u : ℕ → ℝ := fun n ↦ M * C * max D 0 * (((n : ℝ) + 1) ^ 2)⁻¹
  have hu : Summable u := summable_inv_add_one_sq.mul_left _
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦
    ((hw_deriv n y).mul_const (coeff n)).smul_const (v n)
  have hg' : ∀ n y, ‖g' n y‖ ≤ u n := fun n y ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hD_le : ((n : ℝ) + 1) ^ (K + 3) * ‖coeff n‖ ≤ max D 0 := (hD n).trans (le_max_left _ _)
    calc ‖(w' n y * coeff n) • v n‖
        = ‖w' n y‖ * ‖coeff n‖ * ‖v n‖ := by rw [norm_smul, norm_mul]
      _ ≤ (M * ((n : ℝ) + 1)) * ‖coeff n‖ * (C * ((n : ℝ) + 1) ^ K) := by
          gcongr
          · exact hw'_bd n y
          · exact hvbd n
      _ = M * C * (((n : ℝ) + 1) ^ (K + 3) * ‖coeff n‖) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
          rw [show K + 3 = K + 1 + 2 by ring, pow_add, pow_add, pow_one]
          field_simp [hn1.ne']
      _ ≤ M * C * max D 0 * (((n : ℝ) + 1) ^ 2)⁻¹ := by gcongr
  have hg0 : Summable fun n ↦ g n 0 := by
    obtain ⟨D0, hD0⟩ := hcoeff (K + 2)
    refine Summable.of_norm_bounded (summable_inv_add_one_sq.mul_left (C * max D0 0)) fun n ↦ ?_
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hD0_le : ((n : ℝ) + 1) ^ (K + 2) * ‖coeff n‖ ≤ max D0 0 := (hD0 n).trans (le_max_left _ _)
    calc ‖(w n 0 * coeff n) • v n‖
        = ‖w n 0‖ * ‖coeff n‖ * ‖v n‖ := by rw [norm_smul, norm_mul]
      _ ≤ 1 * ‖coeff n‖ * (C * ((n : ℝ) + 1) ^ K) := by
          gcongr
          · exact hw_bd n 0
          · exact hvbd n
      _ = C * (((n : ℝ) + 1) ^ (K + 2) * ‖coeff n‖) * (((n : ℝ) + 1) ^ 2)⁻¹ := by
          rw [pow_add]; field_simp [hn1.ne']
      _ ≤ C * max D0 0 * (((n : ℝ) + 1) ^ 2)⁻¹ := by gcongr
  exact hasDerivAt_tsum hu hg hg' hg0 t

private theorem rapidDecay_inner_hermite (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤ C :=
  ⟨∑' k : ℕ, ((k : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM ψ⟫_ℂ‖,
    fun n ↦ (summable_nat_pow_mul_norm_inner_toL2CLM ψ m).le_tsum n (fun _ _ ↦ by positivity)⟩

private theorem rapidDecay_inner_hermite_succ (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ (n + 1), toL2CLM ψ⟫_ℂ‖ ≤ C := by
  obtain ⟨C, hC⟩ := rapidDecay_inner_hermite ψ m
  refine ⟨C, fun n ↦ ?_⟩
  have h1 : ((n : ℝ) + 1) ^ m ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ m :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hC (n + 1))

private theorem u2Coeff_deriv_norm_le (lam Δ s : ℝ) (n : ℕ) :
    let M : ℝ := |Δ / 2| + |lam|
    ‖-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffA lam Δ s n +
        ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffB lam Δ s n)‖ ≤ M * ((n : ℝ) + 1) ∧
    ‖-Complex.I * (((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffA lam Δ s n -
        ((Δ / 2 : ℝ) : ℂ) * u2CoeffB lam Δ s n)‖ ≤ M * ((n : ℝ) + 1) ∧
    ‖-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffC lam Δ s (n + 1) +
        ((lam * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * u2CoeffD lam Δ s (n + 1))‖ ≤
        M * ((n : ℝ) + 1) ∧
    ‖-Complex.I * (((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * u2CoeffC lam Δ s n -
        ((Δ / 2 : ℝ) : ℂ) * u2CoeffD lam Δ s n)‖ ≤ M * ((n : ℝ) + 1) := by
  have hsq1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq0 : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans hsq1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbd (a b c d : ℂ) (ha : ‖a‖ ≤ |Δ / 2|) (hb : ‖b‖ ≤ 1)
      (hc : ‖c‖ ≤ |lam| * ((n : ℝ) + 1)) (hd : ‖d‖ ≤ 1) :
      ‖-Complex.I * (a * b + c * d)‖ ≤ (|Δ / 2| + |lam|) * ((n : ℝ) + 1) := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖a * b + c * d‖ ≤ ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ |Δ / 2| * 1 + (|lam| * ((n : ℝ) + 1)) * 1 := by gcongr
      _ ≤ |Δ / 2| * ((n : ℝ) + 1) + |lam| * ((n : ℝ) + 1) := by
          nlinarith [abs_nonneg (Δ / 2)]
      _ = (|Δ / 2| + |lam|) * ((n : ℝ) + 1) := by ring
  have hΔ : ‖((Δ / 2 : ℝ) : ℂ)‖ ≤ |Δ / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hΔneg : ‖-(((Δ / 2 : ℝ) : ℂ))‖ ≤ |Δ / 2| := by rw [norm_neg]; exact hΔ
  have hc1 : ‖((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)‖ ≤ |lam| * ((n : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hsq1 (abs_nonneg lam)
  have hc0 : ‖((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ)‖ ≤ |lam| * ((n : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hsq0 (abs_nonneg lam)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hbd _ _ _ _ hΔ (norm_u2CoeffA_le_one lam Δ s n) hc1 (norm_u2CoeffB_le_one lam Δ s n)
  · rw [sub_eq_add_neg, ← neg_mul]
    simpa [add_comm] using hbd (-((Δ / 2 : ℝ) : ℂ)) (u2CoeffB lam Δ s n)
      ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) (u2CoeffA lam Δ s n)
      hΔneg (norm_u2CoeffB_le_one lam Δ s n) hc1 (norm_u2CoeffA_le_one lam Δ s n)
  · exact hbd _ _ _ _ hΔ (norm_u2CoeffC_le_one lam Δ s (n + 1))
      (by simpa only [Nat.cast_add, Nat.cast_one] using hc1)
      (norm_u2CoeffD_le_one lam Δ s (n + 1))
  · rw [sub_eq_add_neg, ← neg_mul]
    simpa [add_comm] using hbd (-((Δ / 2 : ℝ) : ℂ)) (u2CoeffD lam Δ s n)
      ((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) (u2CoeffC lam Δ s n)
      hΔneg (norm_u2CoeffD_le_one lam Δ s n) hc0 (norm_u2CoeffC_le_one lam Δ s n)

private theorem hasDerivAt_coreU2_e1 (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (lam Δ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₁ ⊗ₜ[ℂ] ψ))))
      (-(Complex.I) • coreToHilbert (coreTensorOp A B
        (H2Core lam Δ (coreU2Flow lam Δ t (e₁ ⊗ₜ[ℂ] ψ))))) t := by
  let T : 𝓢(ℝ, ℂ) →L[ℂ] L2C := toL2CLM.comp B
  let c : ℕ → ℂ := fun n ↦ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ
  let M : ℝ := |Δ / 2| + |lam|
  have hM : 0 ≤ M := by positivity
  obtain ⟨C, hC, K, hv⟩ := exists_norm_toL2CLM_comp_hermiteSchwartzC_le B
  have hv1 : ∃ C1 : ℝ, 0 < C1 ∧ ∃ K : ℕ, ∀ n : ℕ,
      ‖T (hermiteSchwartzC (n + 1))‖ ≤ C1 * ((n : ℝ) + 1) ^ K := by
    refine ⟨C * (2 : ℝ) ^ K, by positivity, K, fun n ↦ ?_⟩
    have hk : (((n + 1 : ℕ) : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ K * ((n : ℝ) + 1) ^ K := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) K
    exact (hv (n + 1)).trans (by calc C * (((n + 1 : ℕ) : ℝ) + 1) ^ K
        ≤ C * ((2 : ℝ) ^ K * ((n : ℝ) + 1) ^ K) := by gcongr
      _ = C * (2 : ℝ) ^ K * ((n : ℝ) + 1) ^ K := by ring)
  let m11 := fun s ↦ schwartzSeqMap (u2CoeffA lam Δ s) (norm_u2CoeffA_le_one lam Δ s) ψ
  let m21 := fun s ↦ schwartzShiftUpMap (u2CoeffB lam Δ s) (norm_u2CoeffB_le_one lam Δ s) ψ
  have heq :
      (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₁ ⊗ₜ[ℂ] ψ)))) =
        fun s ↦ tmulLeftCLM (A e₁) (T (m11 s)) + tmulLeftCLM (A e₂) (T (m21 s)) := by
    ext1 s
    rw [coreU2Flow_e1_tmul, map_add, map_add, coreTensorOp_tmul, coreTensorOp_tmul,
      coreToHilbert_tmul, coreToHilbert_tmul]
    rfl
  have hm11_sum : ∀ s,
      T (m11 s) = ∑' n : ℕ, (u2CoeffA lam Δ s n * c n) • T (hermiteSchwartzC n) := by
    intro s
    have h0 : HasSum (fun n : ℕ ↦ (u2CoeffA lam Δ s n * c n) • T (hermiteSchwartzC n))
        (T (m11 s)) := by
      have h := T.hasSum (hasSum_schwartzOfSeq
        (rapidDecay_u2Coeff_same (u2CoeffA lam Δ s) (norm_u2CoeffA_le_one lam Δ s) ψ))
      rw [← schwartzSeqMap_apply] at h
      exact h.congr_fun fun n ↦ by rw [map_smul]
    exact h0.tsum_eq.symm
  have hm21_sum : ∀ s,
      T (m21 s) = ∑' n : ℕ, (u2CoeffB lam Δ s n * c n) • T (hermiteSchwartzC (n + 1)) := by
    intro s
    have h0 := T.hasSum (hasSum_schwartzOfSeq (rapidDecay_u2Coeff_shiftUp (u2CoeffB lam Δ s)
      (norm_u2CoeffB_le_one lam Δ s) ψ))
    rw [← schwartzShiftUpMap_apply (hw := norm_u2CoeffB_le_one lam Δ s)] at h0
    have h1 := ((hasSum_nat_add_iff' 1).mpr h0)
    simp only [Finset.sum_range_one, ↓reduceIte, zero_smul, sub_zero, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, map_smul] at h1
    exact h1.tsum_eq.symm
  have hdA := hasDerivAt_tsum_weighted_hermite (fun n s ↦ u2CoeffA lam Δ s n)
    (fun n s ↦ -Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffA lam Δ s n +
      ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffB lam Δ s n))
    M hM (fun n s ↦ norm_u2CoeffA_le_one lam Δ s n) (fun n s ↦ hasDerivAt_u2CoeffA lam Δ s n)
    (fun n s ↦ (u2Coeff_deriv_norm_le lam Δ s n).1) c (rapidDecay_inner_hermite ψ)
    (fun n ↦ T (hermiteSchwartzC n)) ⟨C, hC, K, hv⟩ t
  have hdB := hasDerivAt_tsum_weighted_hermite (fun n s ↦ u2CoeffB lam Δ s n)
    (fun n s ↦ -Complex.I * (((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffA lam Δ s n -
      ((Δ / 2 : ℝ) : ℂ) * u2CoeffB lam Δ s n))
    M hM (fun n s ↦ norm_u2CoeffB_le_one lam Δ s n) (fun n s ↦ hasDerivAt_u2CoeffB lam Δ s n)
    (fun n s ↦ (u2Coeff_deriv_norm_le lam Δ s n).2.1) c (rapidDecay_inner_hermite ψ)
    (fun n ↦ T (hermiteSchwartzC (n + 1))) hv1 t
  simp_rw [← hm11_sum] at hdA
  simp_rw [← hm21_sum] at hdB
  have hRHS1 : ∑' n : ℕ, (-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffA lam Δ t n +
        ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffB lam Δ t n) * c n) •
        T (hermiteSchwartzC n) =
      (-Complex.I) • T (((Δ / 2 : ℝ) : ℂ) • m11 t + (lam : ℂ) • annihilCLM (m21 t)) := by
    have hs1 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (u2CoeffA lam Δ t n * c n)) • T (hermiteSchwartzC n))
        ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m11 t)) := by
      have h := (((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T).hasSum (hasSum_schwartzOfSeq
        (rapidDecay_u2Coeff_same (u2CoeffA lam Δ t) (norm_u2CoeffA_le_one lam Δ t) ψ)))
      rw [← schwartzSeqMap_apply] at h
      exact h.congr_fun fun n ↦ by simp only [smul_apply, map_smul, smul_smul, c]; ring_nf
    have hs2_raw := (hasSum_nat_add_iff' 1).mpr (hasSum_schwartzOfSeq
      (rapidDecay_u2Coeff_shiftUp (u2CoeffB lam Δ t) (norm_u2CoeffB_le_one lam Δ t) ψ))
    rw [← schwartzShiftUpMap_apply (hw := norm_u2CoeffB_le_one lam Δ t)] at hs2_raw
    simp only [Finset.sum_range_one, ↓reduceIte, zero_smul, sub_zero, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, one_ne_zero, and_false] at hs2_raw
    have hs2 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * (u2CoeffB lam Δ t n * c n)) •
          T (hermiteSchwartzC n))
        ((-Complex.I * (lam : ℂ)) • T (annihilCLM (m21 t))) := by
      have h := (((-Complex.I * (lam : ℂ)) • T).comp annihilCLM).hasSum hs2_raw
      refine h.congr_fun fun n ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, annihilCLM_hermiteSchwartzC,
        smul_smul, c]
      congr 1; push_cast; ring
    have hadd : HasSum (fun n : ℕ ↦
        (-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffA lam Δ t n +
          ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffB lam Δ t n) * c n) •
          T (hermiteSchwartzC n))
        ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m11 t) +
          (-Complex.I * (lam : ℂ)) • T (annihilCLM (m21 t))) :=
      (hs1.add hs2).congr_fun fun n ↦ by rw [← add_smul]; congr 1; ring
    rw [hadd.tsum_eq, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
  have hRHS2 : ∑' n : ℕ, (-Complex.I * (((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) *
        u2CoeffA lam Δ t n - ((Δ / 2 : ℝ) : ℂ) * u2CoeffB lam Δ t n) * c n) •
        T (hermiteSchwartzC (n + 1)) =
      (-Complex.I) • T ((lam : ℂ) • createCLM (m11 t) - ((Δ / 2 : ℝ) : ℂ) • m21 t) := by
    have hs1 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * (u2CoeffA lam Δ t n * c n)) •
          T (hermiteSchwartzC (n + 1)))
        ((-Complex.I * (lam : ℂ)) • T (createCLM (m11 t))) := by
      have h := (((-Complex.I * (lam : ℂ)) • T).comp createCLM).hasSum (hasSum_schwartzOfSeq
        (rapidDecay_u2Coeff_same (u2CoeffA lam Δ t) (norm_u2CoeffA_le_one lam Δ t) ψ))
      rw [← schwartzSeqMap_apply] at h
      refine h.congr_fun fun n ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, createCLM_hermiteSchwartzC,
        smul_smul, c]
      congr 1; push_cast; ring
    have hs2_raw := (hasSum_nat_add_iff' 1).mpr (hasSum_schwartzOfSeq
      (rapidDecay_u2Coeff_shiftUp (u2CoeffB lam Δ t) (norm_u2CoeffB_le_one lam Δ t) ψ))
    rw [← schwartzShiftUpMap_apply (hw := norm_u2CoeffB_le_one lam Δ t)] at hs2_raw
    simp only [Finset.sum_range_one, ↓reduceIte, zero_smul, sub_zero, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, one_ne_zero, and_false] at hs2_raw
    have hs2 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (u2CoeffB lam Δ t n * c n)) •
          T (hermiteSchwartzC (n + 1)))
        ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m21 t)) :=
      (((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T).hasSum hs2_raw).congr_fun fun n ↦ by
        simp only [smul_apply, map_smul, smul_smul, c]; ring_nf
    have hsub : HasSum (fun n : ℕ ↦
        (-Complex.I * (((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffA lam Δ t n -
          ((Δ / 2 : ℝ) : ℂ) * u2CoeffB lam Δ t n) * c n) • T (hermiteSchwartzC (n + 1)))
        ((-Complex.I * (lam : ℂ)) • T (createCLM (m11 t)) -
          (-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m21 t)) :=
      (hs1.sub hs2).congr_fun fun n ↦ by rw [← sub_smul]; congr 1; ring
    rw [hsub.tsum_eq, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
  have hd : HasDerivAt
      (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₁ ⊗ₜ[ℂ] ψ))))
      (((tmulLeftCLM (A e₁)).restrictScalars ℝ) (∑' n : ℕ, (-Complex.I * (((Δ / 2 : ℝ) : ℂ) *
          u2CoeffA lam Δ t n + ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) *
          u2CoeffB lam Δ t n) * c n) • T (hermiteSchwartzC n)) +
        ((tmulLeftCLM (A e₂)).restrictScalars ℝ) (∑' n : ℕ, (-Complex.I *
          (((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * u2CoeffA lam Δ t n -
            ((Δ / 2 : ℝ) : ℂ) * u2CoeffB lam Δ t n) * c n) • T (hermiteSchwartzC (n + 1)))) t :=
    ((((tmulLeftCLM (A e₁)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdA).add
      (((tmulLeftCLM (A e₂)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        hdB)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ congrFun heq s)
  convert hd using 1
  rw [coreU2Flow_e1_tmul, map_add, H2Core_tmul, H2Core_tmul, sigmaZ_e₁, sigmaPlus_e₁,
    sigmaMinus_e₁, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂, TensorProduct.zero_tmul,
    TensorProduct.zero_tmul, zero_add, add_zero, TensorProduct.neg_tmul, hRHS1, hRHS2]
  change _ = tmulLeftCLM (A e₁) _ + tmulLeftCLM (A e₂) _
  simp only [map_add, map_sub, map_smul, map_neg, coreTensorOp_tmul, coreToHilbert_tmul,
    tmulLeftCLM_apply, T, ContinuousLinearMap.comp_apply, m11, m21]
  module

private theorem hasDerivAt_coreU2_e2 (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (lam Δ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₂ ⊗ₜ[ℂ] ψ))))
      (-(Complex.I) • coreToHilbert (coreTensorOp A B
        (H2Core lam Δ (coreU2Flow lam Δ t (e₂ ⊗ₜ[ℂ] ψ))))) t := by
  let T : 𝓢(ℝ, ℂ) →L[ℂ] L2C := toL2CLM.comp B
  let c : ℕ → ℂ := fun n ↦ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ
  let M : ℝ := |Δ / 2| + |lam|
  have hM : 0 ≤ M := by positivity
  obtain ⟨C, hC, K, hv⟩ := exists_norm_toL2CLM_comp_hermiteSchwartzC_le B
  let m12 := fun s ↦ schwartzShiftDownMap (u2CoeffC lam Δ s) (norm_u2CoeffC_le_one lam Δ s) ψ
  let m22 := fun s ↦ schwartzSeqMap (u2CoeffD lam Δ s) (norm_u2CoeffD_le_one lam Δ s) ψ
  have heq :
      (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₂ ⊗ₜ[ℂ] ψ)))) =
        fun s ↦ tmulLeftCLM (A e₁) (T (m12 s)) + tmulLeftCLM (A e₂) (T (m22 s)) := by
    ext1 s
    rw [coreU2Flow_e2_tmul, map_add, map_add, coreTensorOp_tmul, coreTensorOp_tmul,
      coreToHilbert_tmul, coreToHilbert_tmul]
    rfl
  have hm12_sum : ∀ s, T (m12 s) =
      ∑' n : ℕ, (u2CoeffC lam Δ s (n + 1) * c (n + 1)) • T (hermiteSchwartzC n) := by
    intro s
    have h0 : HasSum (fun n : ℕ ↦ (u2CoeffC lam Δ s (n + 1) * c (n + 1)) • T (hermiteSchwartzC n))
        (T (m12 s)) := by
      have h := T.hasSum (hasSum_schwartzOfSeq (rapidDecay_u2Coeff_shiftDown (u2CoeffC lam Δ s)
        (norm_u2CoeffC_le_one lam Δ s) ψ))
      rw [← schwartzShiftDownMap_apply] at h
      exact h.congr_fun fun n ↦ by rw [map_smul]
    exact h0.tsum_eq.symm
  have hm22_sum : ∀ s,
      T (m22 s) = ∑' n : ℕ, (u2CoeffD lam Δ s n * c n) • T (hermiteSchwartzC n) := by
    intro s
    have h0 : HasSum (fun n : ℕ ↦ (u2CoeffD lam Δ s n * c n) • T (hermiteSchwartzC n))
        (T (m22 s)) := by
      have h := T.hasSum (hasSum_schwartzOfSeq (rapidDecay_u2Coeff_same (u2CoeffD lam Δ s)
        (norm_u2CoeffD_le_one lam Δ s) ψ))
      rw [← schwartzSeqMap_apply] at h
      exact h.congr_fun fun n ↦ by rw [map_smul]
    exact h0.tsum_eq.symm
  have hdC := hasDerivAt_tsum_weighted_hermite (fun n s ↦ u2CoeffC lam Δ s (n + 1))
    (fun n s ↦ -Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffC lam Δ s (n + 1) +
      ((lam * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * u2CoeffD lam Δ s (n + 1)))
    M hM (fun n s ↦ norm_u2CoeffC_le_one lam Δ s (n + 1))
    (fun n s ↦ hasDerivAt_u2CoeffC lam Δ s (n + 1))
    (fun n s ↦ (u2Coeff_deriv_norm_le lam Δ s n).2.2.1) (fun n ↦ c (n + 1))
    (rapidDecay_inner_hermite_succ ψ) (fun n ↦ T (hermiteSchwartzC n)) ⟨C, hC, K, hv⟩ t
  have hdD := hasDerivAt_tsum_weighted_hermite (fun n s ↦ u2CoeffD lam Δ s n)
    (fun n s ↦ -Complex.I * (((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * u2CoeffC lam Δ s n -
      ((Δ / 2 : ℝ) : ℂ) * u2CoeffD lam Δ s n))
    M hM (fun n s ↦ norm_u2CoeffD_le_one lam Δ s n) (fun n s ↦ hasDerivAt_u2CoeffD lam Δ s n)
    (fun n s ↦ (u2Coeff_deriv_norm_le lam Δ s n).2.2.2) c (rapidDecay_inner_hermite ψ)
    (fun n ↦ T (hermiteSchwartzC n)) ⟨C, hC, K, hv⟩ t
  simp_rw [← hm12_sum] at hdC
  simp_rw [← hm22_sum] at hdD
  have hRHS1 : ∑' n : ℕ, (-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffC lam Δ t (n + 1) +
        ((lam * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * u2CoeffD lam Δ t (n + 1)) * c (n + 1)) •
        T (hermiteSchwartzC n) =
      (-Complex.I) • T (((Δ / 2 : ℝ) : ℂ) • m12 t + (lam : ℂ) • annihilCLM (m22 t)) := by
    have hs1 : HasSum (fun n : ℕ ↦ (-Complex.I * ((Δ / 2 : ℝ) : ℂ) *
        (u2CoeffC lam Δ t (n + 1) * c (n + 1))) • T (hermiteSchwartzC n))
        ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m12 t)) := by
      have h := (((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T).hasSum (hasSum_schwartzOfSeq
        (rapidDecay_u2Coeff_shiftDown (u2CoeffC lam Δ t) (norm_u2CoeffC_le_one lam Δ t) ψ)))
      rw [← schwartzShiftDownMap_apply] at h
      exact h.congr_fun fun n ↦ by simp only [smul_apply, map_smul, smul_smul, c]; ring_nf
    have hs2_0 := (((-Complex.I * (lam : ℂ)) • T).comp annihilCLM).hasSum (hasSum_schwartzOfSeq
      (rapidDecay_u2Coeff_same (u2CoeffD lam Δ t) (norm_u2CoeffD_le_one lam Δ t) ψ))
    rw [← schwartzSeqMap_apply] at hs2_0
    have hs2 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((lam * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (u2CoeffD lam Δ t (n + 1) * c (n + 1))) • T (hermiteSchwartzC n))
        ((-Complex.I * (lam : ℂ)) • T (annihilCLM (m22 t))) := by
      have h := (hasSum_nat_add_iff' 1).mpr hs2_0
      simp only [Finset.sum_range_one, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        annihilCLM_hermiteSchwartzC, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero,
        zero_smul, smul_zero, sub_zero] at h
      refine h.congr_fun fun n ↦ ?_
      simp only [smul_smul, c]
      congr 1; push_cast; ring
    have hadd : HasSum (fun n : ℕ ↦
        (-Complex.I * (((Δ / 2 : ℝ) : ℂ) * u2CoeffC lam Δ t (n + 1) +
          ((lam * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * u2CoeffD lam Δ t (n + 1)) *
          c (n + 1)) • T (hermiteSchwartzC n))
        ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m12 t) +
          (-Complex.I * (lam : ℂ)) • T (annihilCLM (m22 t))) :=
      (hs1.add hs2).congr_fun fun n ↦ by rw [← add_smul]; congr 1; ring
    rw [hadd.tsum_eq, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
  have hRHS2 : ∑' n : ℕ, (-Complex.I * (((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        u2CoeffC lam Δ t n - ((Δ / 2 : ℝ) : ℂ) * u2CoeffD lam Δ t n) * c n) •
        T (hermiteSchwartzC n) =
      (-Complex.I) • T ((lam : ℂ) • createCLM (m12 t) - ((Δ / 2 : ℝ) : ℂ) • m22 t) := by
    have hs1_shift := (((-Complex.I * (lam : ℂ)) • T).comp createCLM).hasSum (hasSum_schwartzOfSeq
      (rapidDecay_u2Coeff_shiftDown (u2CoeffC lam Δ t) (norm_u2CoeffC_le_one lam Δ t) ψ))
    rw [← schwartzShiftDownMap_apply] at hs1_shift
    have hs1 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * (u2CoeffC lam Δ t n * c n)) •
          T (hermiteSchwartzC n))
        ((-Complex.I * (lam : ℂ)) • T (createCLM (m12 t))) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, Nat.cast_zero, Real.sqrt_zero, mul_zero,
        Complex.ofReal_zero, u2CoeffC_zero, zero_mul, zero_smul, sub_zero]
      exact hs1_shift.congr_fun fun n ↦ by
        simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, createCLM_hermiteSchwartzC,
          smul_smul, c]
        congr 1; push_cast; ring
    have hs2 : HasSum (fun n : ℕ ↦
        (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (u2CoeffD lam Δ t n * c n)) • T (hermiteSchwartzC n))
        ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m22 t)) := by
      have h := (((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T).hasSum (hasSum_schwartzOfSeq
        (rapidDecay_u2Coeff_same (u2CoeffD lam Δ t) (norm_u2CoeffD_le_one lam Δ t) ψ)))
      rw [← schwartzSeqMap_apply] at h
      exact h.congr_fun fun n ↦ by simp only [smul_apply, map_smul, smul_smul, c]; ring_nf
    have hsub : HasSum (fun n : ℕ ↦
        (-Complex.I * (((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * u2CoeffC lam Δ t n -
          ((Δ / 2 : ℝ) : ℂ) * u2CoeffD lam Δ t n) * c n) • T (hermiteSchwartzC n))
        ((-Complex.I * (lam : ℂ)) • T (createCLM (m12 t)) -
          (-Complex.I * ((Δ / 2 : ℝ) : ℂ)) • T (m22 t)) :=
      (hs1.sub hs2).congr_fun fun n ↦ by rw [← sub_smul]; congr 1; ring
    rw [hsub.tsum_eq, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
  have hd : HasDerivAt
      (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₂ ⊗ₜ[ℂ] ψ))))
      (((tmulLeftCLM (A e₁)).restrictScalars ℝ) (∑' n : ℕ, (-Complex.I * (((Δ / 2 : ℝ) : ℂ) *
          u2CoeffC lam Δ t (n + 1) + ((lam * Real.sqrt (((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          u2CoeffD lam Δ t (n + 1)) * c (n + 1)) • T (hermiteSchwartzC n)) +
        ((tmulLeftCLM (A e₂)).restrictScalars ℝ) (∑' n : ℕ, (-Complex.I *
          (((lam * Real.sqrt (n : ℝ) : ℝ) : ℂ) * u2CoeffC lam Δ t n -
            ((Δ / 2 : ℝ) : ℂ) * u2CoeffD lam Δ t n) * c n) • T (hermiteSchwartzC n))) t :=
    ((((tmulLeftCLM (A e₁)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdC).add
      (((tmulLeftCLM (A e₂)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        hdD)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ congrFun heq s)
  convert hd using 1
  rw [coreU2Flow_e2_tmul, map_add, H2Core_tmul, H2Core_tmul, sigmaZ_e₁, sigmaPlus_e₁,
    sigmaMinus_e₁, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂, TensorProduct.zero_tmul,
    TensorProduct.zero_tmul, add_zero, zero_add, TensorProduct.neg_tmul, hRHS1, hRHS2]
  change _ = tmulLeftCLM (A e₁) _ + tmulLeftCLM (A e₂) _
  simp only [map_add, map_sub, map_smul, map_neg, coreTensorOp_tmul, coreToHilbert_tmul,
    tmulLeftCLM_apply, T, ContinuousLinearMap.comp_apply, m12, m22]
  module

/-- Strong `L²`-differentiability of any spin-boson tensor operator `A ⊗ B` along a `coreU2Flow`
orbit `t ↦ coreU2Flow lam Δ t Φ`. -/
theorem hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (lam Δ : ℝ) (Φ : SpinBosonCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s Φ)))
      (-(Complex.I) • coreToHilbert (coreTensorOp A B (H2Core lam Δ (coreU2Flow lam Δ t Φ))))
      t := by
  have heq : (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s Φ))) =
      (fun s : ℝ ↦
        coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₁ ⊗ₜ[ℂ] (coreProdEquiv Φ).1)))) +
      (fun s : ℝ ↦
        coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s (e₂ ⊗ₜ[ℂ] (coreProdEquiv Φ).2)))) := by
    ext1 s
    conv_lhs => rw [spinBosonCore_decomp Φ, map_add, map_add, map_add]
    rfl
  have hd := (hasDerivAt_coreU2_e1 A B lam Δ (coreProdEquiv Φ).1 t).add
    (hasDerivAt_coreU2_e2 A B lam Δ (coreProdEquiv Φ).2 t)
  rw [← heq] at hd
  have hderiv :
      -(Complex.I) • coreToHilbert (coreTensorOp A B (H2Core lam Δ (coreU2Flow lam Δ t Φ))) =
        -(Complex.I) • coreToHilbert (coreTensorOp A B
            (H2Core lam Δ (coreU2Flow lam Δ t (e₁ ⊗ₜ[ℂ] (coreProdEquiv Φ).1)))) +
          -(Complex.I) • coreToHilbert (coreTensorOp A B
            (H2Core lam Δ (coreU2Flow lam Δ t (e₂ ⊗ₜ[ℂ] (coreProdEquiv Φ).2)))) := by
    conv_lhs => rw [spinBosonCore_decomp Φ, map_add, map_add, map_add, map_add, smul_add]
  exact hderiv ▸ hd

/-- Continuity in `t` of `t ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ t Φ))`. -/
theorem continuous_coreToHilbert_coreTensorOp_coreU2Flow
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (lam Δ : ℝ) (Φ : SpinBosonCore) :
    Continuous (fun s : ℝ ↦ coreToHilbert (coreTensorOp A B (coreU2Flow lam Δ s Φ))) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow A B lam Δ Φ t).continuousAt

/-- Strong `L²`-differentiability of `(I ⊗ a) U₂(t) Φ` for `Φ ∈ SpinBosonCore`. -/
theorem hasDerivAt_coreToHilbert_annihilCoreOp_coreU2Flow
    (lam Δ : ℝ) (Φ : SpinBosonCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coreToHilbert (annihilCoreOp (coreU2Flow lam Δ s Φ)))
      (-(Complex.I) • coreToHilbert (annihilCoreOp (H2Core lam Δ (coreU2Flow lam Δ t Φ)))) t := by
  simp_rw [annihilCoreOp_def]
  exact hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow (.id ℂ _) annihilCLM lam Δ Φ t

/-- Strong `L²`-differentiability of `(I ⊗ a†) U₂(t) Φ` for `Φ ∈ SpinBosonCore`. -/
theorem hasDerivAt_coreToHilbert_createCoreOp_coreU2Flow
    (lam Δ : ℝ) (Φ : SpinBosonCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coreToHilbert (createCoreOp (coreU2Flow lam Δ s Φ)))
      (-(Complex.I) • coreToHilbert (createCoreOp (H2Core lam Δ (coreU2Flow lam Δ t Φ)))) t := by
  simp_rw [createCoreOp_def]
  exact hasDerivAt_coreToHilbert_coreTensorOp_coreU2Flow (.id ℂ _) createCLM lam Δ Φ t

end Papers.arxiv_2301_02269
