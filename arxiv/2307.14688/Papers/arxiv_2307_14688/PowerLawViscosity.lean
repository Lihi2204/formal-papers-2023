module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14688.StrainInequalities

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularized Power-Law Viscosity, Weak p-Stokes Linearization, and Viscous Coercivity

Formalizes in Lean with standard axioms the constitutive power-law viscosity, viscous stress
tensor, Glen's flow law scaling, regularized Bingham comparison, weak `p`-Stokes variational
problem, Picard/Newton linearization, exact Gâteaux derivative of the nonlinear viscous form, and
two-sided quadratic-form bounds of Lemma 2 from `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`,
Sections 1, 2.1, 2.2, and 4):

1. **Regularized power-law viscosity (`powerLawViscosityScalar`, `powerLawViscosity`, `nuMax`)**:
   `ν(Du) = ν₀ (ε² + |Du|²)^{(p - 2) / 2}` for `p ∈ (1, 2]`, `ε > 0`, `ν₀ > 0`, achieving its
   maximum `ν_max = ν(0) = ν₀ ε^{p - 2}` at zero strain rate, bounded below almost everywhere by
   `ν₀ (ε² + ‖Du^k‖_{L^∞}²)^{(p - 2) / 2}` under `HasBoundedStrain u^k`, and having infimum `0`
   over `[0, ∞)` when `p < 2`.
2. **Viscous stress, Glen's flow law, and Bingham comparison (`viscousStressMatrix`,
   `glenStressMatrix`, `binghamPowerLawViscosity`)**:
   pointwise symmetric stress tensor `S(u) = ν(Du) Du`, exact scaling identity relating
   `S(u)` at `ε = 0` to Glen's ice-flow law `2 ν₀ D_{II}^{(p - 2) / 2} Du`, and uniform
   two-sided bounds `ν_min < ν_min + ν(Du^k) ≤ ν_min + ν_max` for the regularized Bingham viscosity.
3. **Weak `p`-Stokes system and Picard/Newton Gâteaux linearization (`nonlinearViscousForm`,
   `divPressureForm`, `IsWeakPowerLawStokesSolution`,
   `sobolevDivL_eq_zero_of_isWeakPowerLawStokesSolution`, `linearizedViscousForm`,
   `hasDerivAt_nonlinearViscousForm`, `IsLinearizedPowerLawStokesStep`,
   `sobolevDivL_add_eq_zero_of_isLinearizedPowerLawStokesStep`,
   `isLinearizedPowerLawStokesStep_zero_iff_isWeakPowerLawStokesSolution`)**:
   well-definedness and integrability on `H¹(Ω; ℝ^d)`, boundary divergence compatibility
   `∇ · u_g ∈ L²₀(Ω)`, weak solenoidality, bilinearity and symmetry of `a'(u^k)`, Picard
   (`γ = 0`) and Newton (`γ = 1`) specializations, the exact Gâteaux derivative
   `d/dt|_{t=0} a(u^k + t δu)(v) = a'(u^k)(δu, v)` at `γ = 1`, and fixed-point equivalence.
4. **Lemma 2 (`le_linearizedViscousForm_self`, `HasBoundedStrain.le_linearizedViscousForm_self`,
   `linearizedViscousForm_self_le_weightedStrainNormSq`,
   `linearizedViscousForm_self_le_nuMax_mul_norm_sq`, `linearizedViscousBilin_pos`)**:
   two-sided quadratic-form bounds for `a'(u^k)(u, u)` in terms of `‖ν_k^{1/2} Du‖²` and
   `‖Du‖²`, and strict coercivity on `H¹₀(Ω; ℝ^d)` on bounded domains.

## Main declarations

* Viscosity and stress: `Papers.«arxiv-2307.14688».nuMax`,
  `Papers.«arxiv-2307.14688».powerLawViscosityScalar`,
  `Papers.«arxiv-2307.14688».powerLawViscosity`,
  `Papers.«arxiv-2307.14688».powerLawViscosity_le_nuMax`,
  `Papers.«arxiv-2307.14688».HasBoundedStrain.ae_le_powerLawViscosity`,
  `Papers.«arxiv-2307.14688».sInf_image_Ici_powerLawViscosityScalar_eq_zero`,
  `Papers.«arxiv-2307.14688».viscousStressMatrix`, `Papers.«arxiv-2307.14688».glenStressMatrix`,
  `Papers.«arxiv-2307.14688».glenStressMatrix_eq_rpow_smul_viscousStressMatrix_zero`,
  `Papers.«arxiv-2307.14688».binghamPowerLawViscosity`.
* Weak `p`-Stokes and Gâteaux linearization:
  `Papers.«arxiv-2307.14688».nonlinearViscousForm`, `Papers.«arxiv-2307.14688».divPressureForm`,
  `Papers.«arxiv-2307.14688».divPressureBilin`,
  `Papers.«arxiv-2307.14688».IsWeakPowerLawStokesSolution`,
  `Papers.«arxiv-2307.14688».sobolevDivL_eq_zero_of_isWeakPowerLawStokesSolution`,
  `Papers.«arxiv-2307.14688».linearizedViscousForm`,
  `Papers.«arxiv-2307.14688».linearizedViscousBilin`,
  `Papers.«arxiv-2307.14688».hasDerivAt_nonlinearViscousForm`,
  `Papers.«arxiv-2307.14688».IsLinearizedPowerLawStokesStep`,
  `Papers.«arxiv-2307.14688».sobolevDivL_add_eq_zero_of_isLinearizedPowerLawStokesStep`,
  `Papers.«arxiv-2307.14688».isLinearizedPowerLawStokesStep_zero_iff_isWeakPowerLawStokesSolution`.
* Lemma 2 and coercivity: `Papers.«arxiv-2307.14688».le_linearizedViscousForm_self`,
  `Papers.«arxiv-2307.14688».HasBoundedStrain.le_linearizedViscousForm_self`,
  `Papers.«arxiv-2307.14688».linearizedViscousForm_self_le_weightedStrainNormSq`,
  `Papers.«arxiv-2307.14688».linearizedViscousForm_self_le_nuMax_mul_norm_sq`,
  `Papers.«arxiv-2307.14688».linearizedViscousBilin_pos`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 1 (`\label{eq:viscointro}`, `\label{eq:binghamvisco}`, lines 115--132) and Section 2.1
  (`\label{eq:pstokes}`, `\label{eq:stress}`, `\label{eq:viscosity}`, `\label{eq:weakStokes}`,
  Remark 1, lines 145--181): `nuMax`, `powerLawViscosityScalar`, `powerLawViscosity`,
  `viscousStressMatrix`, `glenStressMatrix`, `binghamPowerLawViscosity`,
  `IsWeakPowerLawStokesSolution`, `sobolevDivL_eq_zero_of_isWeakPowerLawStokesSolution`.
* Section 2.2 (`\label{sec:linearization}`, `\label{eq:gateaux}`, `\label{eq:linearStokes}`,
  lines 183--215): `nonlinearViscousForm`, `divPressureForm`, `linearizedViscousForm`,
  `linearizedViscousBilin`, `hasDerivAt_nonlinearViscousForm`,
  `IsLinearizedPowerLawStokesStep`, `sobolevDivL_add_eq_zero_of_isLinearizedPowerLawStokesStep`,
  `isLinearizedPowerLawStokesStep_zero_iff_isWeakPowerLawStokesSolution`.
* Section 4, Lemma 2 (`\label{lem:B}`, `\label{lem:B1}`, `\label{lem:B2}`, lines 365--400):
  `le_linearizedViscousForm_self`, `HasBoundedStrain.le_linearizedViscousForm_self`,
  `linearizedViscousForm_self_le_weightedStrainNormSq`,
  `linearizedViscousForm_self_le_nuMax_mul_norm_sq`, `linearizedViscousBilin_pos`.

## Formalization notes

* Lemma 2(ii) (`HelanowAhlkrona2023.tex`, line 396): the display proof omits the factor `ν₀` and
  writes `|Du^k|²` for `|Du|²`, whereas the stated inequality in Lemma 2(ii) (line 373) uses
  `ν_max = ν₀ ε^{p - 2}` and `‖Du‖²`; `linearizedViscousForm_self_le_nuMax_mul_norm_sq` proves
  the exact stated inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Regularized Power-Law Viscosity, Stress Tensor, and Glen's Flow Law -/

section PowerLawConstitutive

/-- Maximum regularized power-law viscosity `ν_max = ν(0) = ν₀ ε^{p - 2}` attained at vanishing
strain rate. -/
def nuMax (ν₀ ε p : ℝ) : ℝ :=
  ν₀ * ε ^ (p - 2)

theorem nuMax_def (ν₀ ε p : ℝ) : nuMax ν₀ ε p = ν₀ * ε ^ (p - 2) := by rfl

/-- Strict positivity `0 < ν_max` whenever `0 < ν₀` and `0 < ε`. -/
theorem nuMax_pos {ν₀ ε : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (p : ℝ) : 0 < nuMax ν₀ ε p :=
  mul_pos hν (Real.rpow_pos_of_pos hε _)

/-- Nonnegativity `0 ≤ ν_max` whenever `0 ≤ ν₀` and `0 < ε`. -/
theorem nuMax_nonneg {ν₀ ε : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (p : ℝ) : 0 ≤ nuMax ν₀ ε p :=
  mul_nonneg hν (Real.rpow_nonneg hε.le _)

/-- Scalar constitutive viscosity law `s ↦ ν₀ (ε² + s)^{(p - 2) / 2}` evaluated on squared
Frobenius strain rate `s = |Du|²`. -/
def powerLawViscosityScalar (ν₀ ε p s : ℝ) : ℝ :=
  ν₀ * (ε ^ 2 + s) ^ ((p - 2) / 2)

theorem powerLawViscosityScalar_def (ν₀ ε p s : ℝ) :
    powerLawViscosityScalar ν₀ ε p s = ν₀ * (ε ^ 2 + s) ^ ((p - 2) / 2) := by rfl

@[simp, grind =]
theorem powerLawViscosityScalar_apply (ν₀ ε p s : ℝ) :
    powerLawViscosityScalar ν₀ ε p s = ν₀ * (ε ^ 2 + s) ^ ((p - 2) / 2) := by rfl

/-- At `s = 0`, `powerLawViscosityScalar ν₀ ε p 0 = nuMax ν₀ ε p` for every `0 < ε`. -/
theorem powerLawViscosityScalar_zero (ν₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    powerLawViscosityScalar ν₀ ε p 0 = nuMax ν₀ ε p := by
  rw [powerLawViscosityScalar_apply, nuMax_def, add_zero, ← Real.rpow_natCast ε 2,
    ← Real.rpow_mul hε.le]
  congr 2
  ring

/-- Strict positivity `0 < powerLawViscosityScalar ν₀ ε p s` whenever `0 < ν₀`, `0 < ε`, and
`0 ≤ s`. -/
theorem powerLawViscosityScalar_pos {ν₀ ε s : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hs : 0 ≤ s)
    (p : ℝ) :
    0 < powerLawViscosityScalar ν₀ ε p s := by
  rw [powerLawViscosityScalar_apply]
  have hbase : 0 < ε ^ 2 + s := by positivity
  exact mul_pos hν (Real.rpow_pos_of_pos hbase _)

/-- Nonnegativity `0 ≤ powerLawViscosityScalar ν₀ ε p s` whenever `0 ≤ ν₀`, `0 < ε`, and
`0 ≤ s`. -/
theorem powerLawViscosityScalar_nonneg {ν₀ ε s : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hs : 0 ≤ s)
    (p : ℝ) :
    0 ≤ powerLawViscosityScalar ν₀ ε p s := by
  rw [powerLawViscosityScalar_apply]
  have hbase : 0 ≤ ε ^ 2 + s := by positivity
  exact mul_nonneg hν (Real.rpow_nonneg hbase _)

/-- Monotonicity (shear-thinning): for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, and `0 ≤ s₁ ≤ s₂`,
`powerLawViscosityScalar ν₀ ε p s₂ ≤ powerLawViscosityScalar ν₀ ε p s₁`. -/
theorem powerLawViscosityScalar_anti {ν₀ ε p s₁ s₂ : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp : p ≤ 2) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    powerLawViscosityScalar ν₀ ε p s₂ ≤ powerLawViscosityScalar ν₀ ε p s₁ := by
  rw [powerLawViscosityScalar_apply, powerLawViscosityScalar_apply]
  refine mul_le_mul_of_nonneg_left ?_ hν
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Upper bound `powerLawViscosityScalar ν₀ ε p s ≤ nuMax ν₀ ε p` for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`,
and `0 ≤ s`. -/
theorem powerLawViscosityScalar_le_nuMax {ν₀ ε p s : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp : p ≤ 2) (hs : 0 ≤ s) :
    powerLawViscosityScalar ν₀ ε p s ≤ nuMax ν₀ ε p := by
  rw [← powerLawViscosityScalar_zero ν₀ hε p]
  exact powerLawViscosityScalar_anti hν hε hp le_rfl hs

/-- In the shear-thinning regime `p < 2` with `0 < ν₀` and `0 < ε`, the regularized power-law
viscosity has infimum `0` over `[0, ∞)` (there is no positive lower bound independent of the
strain rate). -/
theorem sInf_image_Ici_powerLawViscosityScalar_eq_zero {ν₀ ε p : ℝ}
    (hν : 0 < ν₀) (hε : 0 < ε) (hp : p < 2) :
    sInf (powerLawViscosityScalar ν₀ ε p '' Set.Ici (0 : ℝ)) = 0 := by
  have hne : (powerLawViscosityScalar ν₀ ε p '' Set.Ici (0 : ℝ)).Nonempty :=
    ⟨powerLawViscosityScalar ν₀ ε p 0, 0, le_rfl, rfl⟩
  have hbelow : BddBelow (powerLawViscosityScalar ν₀ ε p '' Set.Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact powerLawViscosityScalar_nonneg hν.le hε hs p
  refine le_antisymm ?_ (le_csInf hne ?_)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let η : ℝ := min (δ / 2) (ε ^ (p - 2))
    have hη_pos : 0 < η := lt_min (half_pos hδ) (Real.rpow_pos_of_pos hε _)
    have hη_le_eps : η ≤ ε ^ (p - 2) := min_le_right _ _
    have hη_le_half : η ≤ δ / 2 := min_le_left _ _
    have hinv_neg : 2 / (p - 2) < 0 := div_neg_of_pos_of_neg two_pos (by linarith)
    have hpow_ge : ε ^ 2 ≤ η ^ (2 / (p - 2)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hη_pos hη_le_eps hinv_neg.le
      rw [← Real.rpow_mul hε.le] at h1
      have hexp : (p - 2) * (2 / (p - 2)) = 2 := by field_simp [sub_ne_zero.mpr hp.ne]
      rw [hexp, Real.rpow_two] at h1
      exact h1
    let s : ℝ := (min (η / ν₀) (ε ^ (p - 2))) ^ (2 / (p - 2)) - ε ^ 2
    let θ : ℝ := min (η / ν₀) (ε ^ (p - 2))
    have hθ_pos : 0 < θ := lt_min (div_pos hη_pos hν) (Real.rpow_pos_of_pos hε _)
    have hθ_le_eps : θ ≤ ε ^ (p - 2) := min_le_right _ _
    have hs_nonneg : 0 ≤ s := by
      have h1 := Real.rpow_le_rpow_of_nonpos hθ_pos hθ_le_eps hinv_neg.le
      rw [← Real.rpow_mul hε.le] at h1
      have hexp : (p - 2) * (2 / (p - 2)) = 2 := by field_simp [sub_ne_zero.mpr hp.ne]
      rw [hexp, Real.rpow_two] at h1
      change 0 ≤ θ ^ (2 / (p - 2)) - ε ^ 2
      linarith
    have hval : powerLawViscosityScalar ν₀ ε p s = ν₀ * θ := by
      rw [powerLawViscosityScalar_apply]
      have hsum : ε ^ 2 + s = θ ^ (2 / (p - 2)) := by
        change ε ^ 2 + (θ ^ (2 / (p - 2)) - ε ^ 2) = θ ^ (2 / (p - 2))
        ring
      rw [hsum, ← Real.rpow_mul hθ_pos.le]
      have hexp : (2 / (p - 2)) * ((p - 2) / 2) = 1 := by field_simp [sub_ne_zero.mpr hp.ne]
      rw [hexp, Real.rpow_one]
    have hle_δ : powerLawViscosityScalar ν₀ ε p s ≤ δ := by
      rw [hval]
      have hmul : ν₀ * θ ≤ ν₀ * (η / ν₀) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hν.le
      rw [mul_div_cancel₀ _ hν.ne'] at hmul
      linarith
    exact (csInf_le hbelow ⟨s, hs_nonneg, rfl⟩).trans hle_δ
  · rintro _ ⟨s, hs, rfl⟩
    exact powerLawViscosityScalar_nonneg hν.le hε hs p

section SpatialFields

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Regularized spatially variable power-law viscosity `ν(Du^k)(x) = ν₀ (ε² + |Du^k(x)|²)^{(p-2)/2}`
on `Ω` for `u^k ∈ H¹(Ω; ℝ^d)`. -/
def powerLawViscosity (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  powerLawViscosityScalar ν₀ ε p (strainNormSq u_k x)

theorem powerLawViscosity_def (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω) :
    powerLawViscosity ν₀ ε p u_k =
      fun x ↦ powerLawViscosityScalar ν₀ ε p (strainNormSq u_k x) := by rfl

@[simp, grind =]
theorem powerLawViscosity_apply (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    powerLawViscosity ν₀ ε p u_k x = powerLawViscosityScalar ν₀ ε p (strainNormSq u_k x) := by rfl

/-- Pointwise strict positivity `0 < ν(Du^k)(x)` whenever `0 < ν₀` and `0 < ε`. -/
theorem powerLawViscosity_pos {ν₀ ε : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (p : ℝ)
    (u_k : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 < powerLawViscosity ν₀ ε p u_k x :=
  powerLawViscosityScalar_pos hν hε (strainNormSq_nonneg u_k x) p

/-- Pointwise nonnegativity `0 ≤ ν(Du^k)(x)` whenever `0 ≤ ν₀` and `0 < ε`. -/
theorem powerLawViscosity_nonneg {ν₀ ε : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (p : ℝ)
    (u_k : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ powerLawViscosity ν₀ ε p u_k x :=
  powerLawViscosityScalar_nonneg hν hε (strainNormSq_nonneg u_k x) p

/-- Pointwise upper bound `ν(Du^k)(x) ≤ ν_max = ν₀ ε^{p - 2}` whenever `0 ≤ ν₀`, `0 < ε`, and
`p ≤ 2`. -/
theorem powerLawViscosity_le_nuMax {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    powerLawViscosity ν₀ ε p u_k x ≤ nuMax ν₀ ε p :=
  powerLawViscosityScalar_le_nuMax hν hε hp (strainNormSq_nonneg u_k x)

/-- At `u^k = 0`, the regularized viscosity equals `nuMax ν₀ ε p` almost everywhere on `Ω`. -/
theorem ae_powerLawViscosity_zero (ν₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    powerLawViscosity ν₀ ε p (0 : SobolevH1Vec Ω) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ nuMax ν₀ ε p := by
  filter_upwards [ae_strainNormSq_zero (Ω := Ω)] with x hx
  rw [powerLawViscosity_apply, hx, powerLawViscosityScalar_zero ν₀ hε p]

/-- Almost-everywhere strong measurability of `powerLawViscosity ν₀ ε p u_k` on `Ω`. -/
theorem aestronglyMeasurable_powerLawViscosity (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω) :
    AEStronglyMeasurable (powerLawViscosity ν₀ ε p u_k)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (((aemeasurable_const.add (aestronglyMeasurable_strainNormSq u_k).aemeasurable).pow_const
    ((p - 2) / 2)).const_mul ν₀).aestronglyMeasurable

/-- Under `HasBoundedStrain u_k` (`Ass:strainrate`), the regularized power-law viscosity is bounded
below almost everywhere on `Ω` by `ν₀ (ε² + ‖Du^k‖_{L^∞}²)^{(p - 2) / 2} > 0`. -/
theorem HasBoundedStrain.ae_le_powerLawViscosity {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp : p ≤ 2) {u_k : SobolevH1Vec Ω} (hu : HasBoundedStrain u_k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2) ≤
        powerLawViscosity ν₀ ε p u_k x := by
  filter_upwards [hu.ae_strainNormSq_le] with x hx
  exact powerLawViscosityScalar_anti hν hε hp (strainNormSq_nonneg u_k x) hx

/-- Pointwise viscous stress tensor `S(u)(x) = ν(Du)(x) Du(x)` of eq. (4). -/
def viscousStressMatrix (ν₀ ε p : ℝ) (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  powerLawViscosity ν₀ ε p u x • strainMatrix u x

theorem viscousStressMatrix_def (ν₀ ε p : ℝ) (u : SobolevH1Vec Ω) :
    viscousStressMatrix ν₀ ε p u =
      fun x ↦ powerLawViscosity ν₀ ε p u x • strainMatrix u x := by rfl

@[simp, grind =]
theorem viscousStressMatrix_apply (ν₀ ε p : ℝ) (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    viscousStressMatrix ν₀ ε p u x i j =
      powerLawViscosity ν₀ ε p u x * strainMatrix u x i j := by rfl

/-- Symmetry `(S(u)(x))ᵀ = S(u)(x)` of the pointwise viscous stress tensor. -/
theorem viscousStressMatrix_transpose (ν₀ ε p : ℝ) (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    (viscousStressMatrix ν₀ ε p u x)ᵀ = viscousStressMatrix ν₀ ε p u x := by
  rw [viscousStressMatrix_def, Matrix.transpose_smul, strainMatrix_transpose]

/-- Glen's flow law stress tensor `S_Glen(u)(x) = 2 ν₀ D_{II}(u)(x)^{(p - 2) / 2} Du(x)` of
Remark 1 (line 177), written in terms of the second strain-rate invariant
`D_{II} = (1 / 2) |Du|²`. -/
def glenStressMatrix (ν₀ p : ℝ) (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * ν₀ * (secondStrainInvariant u x) ^ ((p - 2) / 2)) • strainMatrix u x

theorem glenStressMatrix_def (ν₀ p : ℝ) (u : SobolevH1Vec Ω) :
    glenStressMatrix ν₀ p u =
      fun x ↦ (2 * ν₀ * (secondStrainInvariant u x) ^ ((p - 2) / 2)) • strainMatrix u x := by
  rfl

@[simp, grind =]
theorem glenStressMatrix_apply (ν₀ p : ℝ) (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    glenStressMatrix ν₀ p u x i j =
      (2 * ν₀ * (secondStrainInvariant u x) ^ ((p - 2) / 2)) * strainMatrix u x i j := by rfl

/-- Exact scaling relation `S_Glen(u)(x) = 2^{(4 - p) / 2} S(u)(x)` at `ε = 0` wherever
`0 < |Du(x)|²`, accounting for the factor `2` and `D_{II} = (1 / 2) |Du|²` in Glen's flow law. -/
theorem glenStressMatrix_eq_rpow_smul_viscousStressMatrix_zero (ν₀ p : ℝ) (u : SobolevH1Vec Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hs : 0 < strainNormSq u x) :
    glenStressMatrix ν₀ p u x = (2 : ℝ) ^ ((4 - p) / 2) • viscousStressMatrix ν₀ 0 p u x := by
  simp only [glenStressMatrix_def, viscousStressMatrix_def, smul_smul]
  congr 1
  rw [secondStrainInvariant_apply, powerLawViscosity_apply, powerLawViscosityScalar_apply,
    sq, mul_zero, zero_add, Real.mul_rpow (by positivity) hs.le]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  have hr1 : ((1 / 2 : ℝ)) ^ ((p - 2) / 2) = (2 : ℝ) ^ (-((p - 2) / 2)) := by
    rw [hhalf, ← Real.rpow_mul (by positivity),
      show (-1 : ℝ) * ((p - 2) / 2) = -((p - 2) / 2) by ring]
  have hr2 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
  rw [hr1]
  calc 2 * ν₀ * ((2 : ℝ) ^ (-((p - 2) / 2)) * strainNormSq u x ^ ((p - 2) / 2))
      = (2 * (2 : ℝ) ^ (-((p - 2) / 2))) *
          (ν₀ * strainNormSq u x ^ ((p - 2) / 2)) := by ring
    _ = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((p - 2) / 2))) *
          (ν₀ * strainNormSq u x ^ ((p - 2) / 2)) := by rw [← hr2]
    _ = (2 : ℝ) ^ ((4 - p) / 2) * (ν₀ * strainNormSq u x ^ ((p - 2) / 2)) := by
        rw [← Real.rpow_add two_pos,
          show (1 : ℝ) + -((p - 2) / 2) = (4 - p) / 2 by ring]

/-- Regularized Bingham / Carreau comparison viscosity `ν_min + ν(Du^k)(x)` of eq. (2)
(`\label{eq:binghamvisco}`). -/
def binghamPowerLawViscosity (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν_min + powerLawViscosity ν₀ ε p u_k x

theorem binghamPowerLawViscosity_def (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω) :
    binghamPowerLawViscosity ν_min ν₀ ε p u_k =
      fun x ↦ ν_min + powerLawViscosity ν₀ ε p u_k x := by rfl

@[simp, grind =]
theorem binghamPowerLawViscosity_apply (ν_min ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    binghamPowerLawViscosity ν_min ν₀ ε p u_k x =
      ν_min + powerLawViscosity ν₀ ε p u_k x := by rfl

/-- Uniform two-sided bounds `ν_min < ν_min + ν(Du^k)(x) ≤ ν_min + ν_max` when `0 < ν₀`,
`0 < ε`, and `p ≤ 2`. -/
theorem binghamPowerLawViscosity_bounds {ν_min ν₀ ε p : ℝ}
    (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ν_min < binghamPowerLawViscosity ν_min ν₀ ε p u_k x ∧
      binghamPowerLawViscosity ν_min ν₀ ε p u_k x ≤ ν_min + nuMax ν₀ ε p := by
  rw [binghamPowerLawViscosity_apply]
  refine ⟨lt_add_of_pos_right _ (powerLawViscosity_pos hν hε p u_k x), ?_⟩
  linarith [powerLawViscosity_le_nuMax hν.le hε hp u_k x]

end SpatialFields

end PowerLawConstitutive

/-! ### Section 2: Weak `p`-Stokes Problem and Picard / Newton Gâteaux Linearization -/

section WeakPowerLawStokesAndLinearization

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Nonlinear viscous form `a(u)(v) = (S(u), Dv)_Ω = ∫_Ω ν(Du)(x) (Du : Dv)(x) dx` of eq. (7)
(line 187). -/
def nonlinearViscousForm (ν₀ ε p : ℝ) (u v : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), powerLawViscosity ν₀ ε p u x * strainColon u v x

theorem nonlinearViscousForm_def (ν₀ ε p : ℝ) (u v : SobolevH1Vec Ω) :
    nonlinearViscousForm ν₀ ε p u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        powerLawViscosity ν₀ ε p u x * strainColon u v x := by rfl

/-- Integrability on `Ω` of the nonlinear viscous integrand `ν(Du)(x) (Du : Dv)(x)` for all
`u, v ∈ H¹(Ω; ℝ^d)` whenever `0 ≤ ν₀`, `0 < ε`, and `p ≤ 2`. -/
theorem integrable_nonlinearViscousForm {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ powerLawViscosity ν₀ ε p u x * strainColon u v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine (integrable_strainColon u v).bdd_mul (c := nuMax ν₀ ε p)
    (aestronglyMeasurable_powerLawViscosity ν₀ ε p u) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u x)]
  exact powerLawViscosity_le_nuMax hν hε hp u x

/-- Right additivity `a(u)(v₁ + v₂) = a(u)(v₁) + a(u)(v₂)` of the nonlinear viscous form. -/
theorem nonlinearViscousForm_add_right {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u v₁ v₂ : SobolevH1Vec Ω) :
    nonlinearViscousForm ν₀ ε p u (v₁ + v₂) =
      nonlinearViscousForm ν₀ ε p u v₁ + nonlinearViscousForm ν₀ ε p u v₂ := by
  rw [nonlinearViscousForm_def, nonlinearViscousForm_def, nonlinearViscousForm_def,
    ← integral_add (integrable_nonlinearViscousForm hν hε hp u v₁)
      (integrable_nonlinearViscousForm hν hε hp u v₂)]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_add_right u v₁ v₂] with x hx
  rw [hx, mul_add]

/-- Right scalar homogeneity `a(u)(c • v) = c * a(u)(v)` of the nonlinear viscous form. -/
theorem nonlinearViscousForm_smul_right (ν₀ ε p c : ℝ) (u v : SobolevH1Vec Ω) :
    nonlinearViscousForm ν₀ ε p u (c • v) = c * nonlinearViscousForm ν₀ ε p u v := by
  rw [nonlinearViscousForm_def, nonlinearViscousForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_smul_right c u v] with x hx
  rw [hx]
  ring

/-- Vanishing `a(u)(0) = 0` at zero test velocity. -/
@[simp]
theorem nonlinearViscousForm_zero_right (ν₀ ε p : ℝ) (u : SobolevH1Vec Ω) :
    nonlinearViscousForm ν₀ ε p u 0 = 0 := by
  simpa only [zero_smul, zero_mul] using nonlinearViscousForm_smul_right ν₀ ε p 0 u 0

/-- Divergence–pressure bilinear coupling `b(u, q) = -(∇ · u, q)_Ω` of Section 2.2 (line 202). -/
def divPressureForm (u : SobolevH1Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  -⟪sobolevDivL u, q⟫_ℝ

theorem divPressureForm_def (u : SobolevH1Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm u q = -⟪sobolevDivL u, q⟫_ℝ := by rfl

private def negL2InnerLeft
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] ℝ :=
  -(innerSL ℝ f).toLinearMap

/-- Bundled `ℝ`-bilinear divergence–pressure coupling
`b : H¹₀(Ω; ℝ^d) →ₗ[ℝ] L²(Ω) →ₗ[ℝ] ℝ` sending `(u, q) ↦ -⟪∇ · u, q⟫_{L²(Ω)}`. -/
def divPressureBilin (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] ℝ where
  toFun u := negL2InnerLeft (sobolevDivH10L u)
  map_add' u₁ u₂ := by
    ext q
    simp only [negL2InnerLeft, LinearMap.add_apply, LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, map_add, add_apply, innerSL_apply_apply, neg_add]
  map_smul' c u := by
    ext q
    simp only [negL2InnerLeft, LinearMap.smul_apply, LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, RingHom.id_apply, smul_eq_mul,
      map_smul, smul_apply, innerSL_apply_apply, mul_neg]

@[simp, grind =]
theorem divPressureBilin_apply (u : SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureBilin Ω u q = divPressureForm (sobolevH10VecInclL u) q := by
  simp only [divPressureBilin, negL2InnerLeft, divPressureForm_def, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, sobolevDivH10L_apply]

/-- Weak `p`-Stokes variational problem (`\label{eq:weakStokes}`, lines 155, 166) with Dirichlet
lift `u_g ∈ H¹(Ω; ℝ^d)` satisfying boundary divergence compatibility `∇ · u_g ∈ L²₀(Ω)`
(`\int_Γ g · n = 0`) and body force `f ∈ L²(Ω; ℝ^d)`: find `(u, π)` with `u - u_g ∈ H¹₀(Ω; ℝ^d)`
and `π ∈ L²₀(Ω)` such that `a(u)(v) + b(v, π) + b(u, q) = (f, v)_Ω` for all
`(v, q) ∈ H¹₀(Ω; ℝ^d) × L²₀(Ω)`. -/
def IsWeakPowerLawStokesSolution (ν₀ ε p : ℝ) (u_g : SobolevH1Vec Ω)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u : SobolevH1Vec Ω)
    (pi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  sobolevDivL u_g ∈ l2ZeroMeanSubmodule Ω ∧
    (u - u_g) ∈ Set.range (sobolevH10VecInclL (Ω := Ω)) ∧
    pi ∈ l2ZeroMeanSubmodule Ω ∧
    ∀ (v : SobolevH10Vec Ω)
      (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      q ∈ l2ZeroMeanSubmodule Ω →
      nonlinearViscousForm ν₀ ε p u (sobolevH10VecInclL v) +
        divPressureForm (sobolevH10VecInclL v) pi +
        divPressureForm u q =
        ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ

theorem isWeakPowerLawStokesSolution_def (ν₀ ε p : ℝ) (u_g : SobolevH1Vec Ω)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u : SobolevH1Vec Ω)
    (pi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsWeakPowerLawStokesSolution ν₀ ε p u_g f u pi =
      (sobolevDivL u_g ∈ l2ZeroMeanSubmodule Ω ∧
        (u - u_g) ∈ Set.range (sobolevH10VecInclL (Ω := Ω)) ∧
        pi ∈ l2ZeroMeanSubmodule Ω ∧
        ∀ (v : SobolevH10Vec Ω)
          (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          q ∈ l2ZeroMeanSubmodule Ω →
          nonlinearViscousForm ν₀ ε p u (sobolevH10VecInclL v) +
            divPressureForm (sobolevH10VecInclL v) pi +
            divPressureForm u q =
            ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ) := by rfl

@[simp, grind =]
theorem isWeakPowerLawStokesSolution_iff (ν₀ ε p : ℝ) (u_g : SobolevH1Vec Ω)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u : SobolevH1Vec Ω)
    (pi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsWeakPowerLawStokesSolution ν₀ ε p u_g f u pi ↔
      sobolevDivL u_g ∈ l2ZeroMeanSubmodule Ω ∧
        (u - u_g) ∈ Set.range (sobolevH10VecInclL (Ω := Ω)) ∧
        pi ∈ l2ZeroMeanSubmodule Ω ∧
        ∀ (v : SobolevH10Vec Ω)
          (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          q ∈ l2ZeroMeanSubmodule Ω →
          nonlinearViscousForm ν₀ ε p u (sobolevH10VecInclL v) +
            divPressureForm (sobolevH10VecInclL v) pi +
            divPressureForm u q =
            ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ := by rfl

/-- On a finite-measure open domain `Ω ⊆ ℝ^d`, every weak `p`-Stokes solution `(u, π)`
satisfying boundary divergence compatibility `∇ · u_g ∈ L²₀(Ω)` is weakly solenoidal:
`sobolevDivL u = 0`. -/
theorem sobolevDivL_eq_zero_of_isWeakPowerLawStokesSolution
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {ν₀ ε p : ℝ} {u_g : SobolevH1Vec Ω}
    {f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : SobolevH1Vec Ω}
    {pi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsWeakPowerLawStokesSolution ν₀ ε p u_g f u pi) :
    sobolevDivL u = 0 := by
  obtain ⟨hg_zm, ⟨w, hw⟩, _, heq⟩ := hsol
  have hu_eq : u = u_g + sobolevH10VecInclL w := eq_add_of_sub_eq' hw.symm
  have hdiv_zm : sobolevDivL u ∈ l2ZeroMeanSubmodule Ω := by
    rw [hu_eq, map_add, ← sobolevDivH10L_apply]
    exact Submodule.add_mem _ hg_zm (sobolevDivH10L_mem_l2ZeroMeanSubmodule hfin w)
  have h0 := heq 0 (sobolevDivL u) hdiv_zm
  rw [map_zero, nonlinearViscousForm_zero_right, divPressureForm_def, map_zero,
    inner_zero_left, neg_zero, map_zero, inner_zero_right, zero_add, zero_add,
    divPressureForm_def, neg_eq_zero, inner_self_eq_zero] at h0
  exact h0

/-- Pointwise integrand of the linearized viscous operator `a'(u^k)(δu, v)` (`\label{eq:gateaux}`,
lines 192--197) for parameter `γ ∈ ℝ` (`γ = 0` Picard, `γ = 1` Newton). -/
def linearizedViscousIntegrand (ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  powerLawViscosity ν₀ ε p u_k x * strainColon du v x +
    γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
      (strainColon u_k du x * strainColon u_k v x)

theorem linearizedViscousIntegrand_def (ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousIntegrand ν₀ ε p γ u_k du v =
      fun x ↦ powerLawViscosity ν₀ ε p u_k x * strainColon du v x +
        γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
          (strainColon u_k du x * strainColon u_k v x) := by rfl

@[simp, grind =]
theorem linearizedViscousIntegrand_apply (ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearizedViscousIntegrand ν₀ ε p γ u_k du v x =
      powerLawViscosity ν₀ ε p u_k x * strainColon du v x +
        γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
          (strainColon u_k du x * strainColon u_k v x) := by rfl

private theorem abs_newton_sec_term_le {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k du v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    |(ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
        (strainColon u_k du x * strainColon u_k v x)| ≤
      nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) := by
  have hbase : 0 < ε ^ 2 + strainNormSq u_k x := by
    have := strainNormSq_nonneg u_k x; positivity
  have hrpow_nn : 0 ≤ (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2) :=
    Real.rpow_nonneg hbase.le _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg hrpow_nn]
  have hcs1 : |strainColon u_k du x| ≤ strainFrobNorm u_k x * strainFrobNorm du x := by
    rw [strainFrobNorm_apply, strainFrobNorm_apply]; exact abs_strainColon_le_sqrt u_k du x
  have hcs2 : |strainColon u_k v x| ≤ strainFrobNorm u_k x * strainFrobNorm v x := by
    rw [strainFrobNorm_apply, strainFrobNorm_apply]; exact abs_strainColon_le_sqrt u_k v x
  have hprod : |strainColon u_k du x| * |strainColon u_k v x| ≤
      (ε ^ 2 + strainNormSq u_k x) * (strainFrobNorm du x * strainFrobNorm v x) := by
    calc |strainColon u_k du x| * |strainColon u_k v x|
        ≤ (strainFrobNorm u_k x * strainFrobNorm du x) *
            (strainFrobNorm u_k x * strainFrobNorm v x) :=
          mul_le_mul hcs1 hcs2 (abs_nonneg _)
            (mul_nonneg (strainFrobNorm_nonneg _ _) (strainFrobNorm_nonneg _ _))
      _ = (strainFrobNorm u_k x ^ 2) * (strainFrobNorm du x * strainFrobNorm v x) := by ring
      _ = strainNormSq u_k x * (strainFrobNorm du x * strainFrobNorm v x) := by
          rw [sq_strainFrobNorm]
      _ ≤ (ε ^ 2 + strainNormSq u_k x) * (strainFrobNorm du x * strainFrobNorm v x) := by
          refine mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) ?_
          exact mul_nonneg (strainFrobNorm_nonneg _ _) (strainFrobNorm_nonneg _ _)
  have hpow_id : (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2) * (ε ^ 2 + strainNormSq u_k x) =
      (ε ^ 2 + strainNormSq u_k x) ^ ((p - 2) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + strainNormSq u_k x)]
    rw [← Real.rpow_add hbase]
    congr 1
    ring
  calc ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2) *
        (|strainColon u_k du x| * |strainColon u_k v x|)
      ≤ ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2) *
          ((ε ^ 2 + strainNormSq u_k x) * (strainFrobNorm du x * strainFrobNorm v x)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hν hrpow_nn)
    _ = powerLawViscosity ν₀ ε p u_k x * (strainFrobNorm du x * strainFrobNorm v x) := by
        rw [powerLawViscosity_apply, powerLawViscosityScalar_apply, ← hpow_id]
        ring
    _ ≤ nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) :=
        mul_le_mul_of_nonneg_right (powerLawViscosity_le_nuMax hν hε hp u_k x)
          (mul_nonneg (strainFrobNorm_nonneg _ _) (strainFrobNorm_nonneg _ _))

private theorem integrable_strainFrobNorm_mul (du v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ strainFrobNorm du x * strainFrobNorm v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hdu : MemLp (strainFrobNorm du) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_strainFrobNorm du)).2
      ((integrable_strainNormSq du).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (strainFrobNorm_nonneg du x), sq_strainFrobNorm]))
  have hv : MemLp (strainFrobNorm v) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_strainFrobNorm v)).2
      ((integrable_strainNormSq v).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (strainFrobNorm_nonneg v x), sq_strainFrobNorm]))
  exact hdu.integrable_mul hv

/-- Integrability on `Ω` of `linearizedViscousIntegrand ν₀ ε p γ u_k du v` for all
`u_k, du, v ∈ H¹(Ω; ℝ^d)` whenever `0 ≤ ν₀`, `0 < ε`, and `p ≤ 2`. -/
theorem integrable_linearizedViscousIntegrand {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    Integrable (linearizedViscousIntegrand ν₀ ε p γ u_k du v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have h1' : Integrable (fun x ↦ powerLawViscosity ν₀ ε p u_k x * strainColon du v x) μ :=
    (integrable_strainColon du v).bdd_mul (c := nuMax ν₀ ε p)
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u_k x)]
        exact powerLawViscosity_le_nuMax hν hε hp u_k x)
  have hmeas2 : AEStronglyMeasurable
      (fun x ↦ (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
        (strainColon u_k du x * strainColon u_k v x)) μ := by
    have hm1 : AEStronglyMeasurable
        (fun x ↦ ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) μ :=
      (((aemeasurable_const.add (aestronglyMeasurable_strainNormSq u_k).aemeasurable).pow_const
        ((p - 4) / 2)).const_mul ν₀).aestronglyMeasurable
    exact hm1.mul ((integrable_strainColon u_k du).aestronglyMeasurable.mul
      (integrable_strainColon u_k v).aestronglyMeasurable)
  have h2 : Integrable
      (fun x ↦ (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
        (strainColon u_k du x * strainColon u_k v x)) μ :=
    ((integrable_strainFrobNorm_mul du v).const_mul (nuMax ν₀ ε p)).mono' hmeas2
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_newton_sec_term_le hν hε hp u_k du v x)
  have h2' : Integrable
      (fun x ↦ γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
        (strainColon u_k du x * strainColon u_k v x)) μ :=
    (h2.const_mul (γ * (p - 2))).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  exact h1'.add h2'

/-- Linearized viscous form `a'(u^k)(δu, v)` (`\label{eq:gateaux}`, lines 192--197) for Picard
(`γ = 0`) and Newton (`γ = 1`) iterations. -/
def linearizedViscousForm (ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    linearizedViscousIntegrand ν₀ ε p γ u_k du v x

theorem linearizedViscousForm_def (ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        linearizedViscousIntegrand ν₀ ε p γ u_k du v x := by rfl

/-- Symmetry `a'(u^k)(δu, v) = a'(u^k)(v, δu)` of the linearized viscous form. -/
theorem linearizedViscousForm_symm (ν₀ ε p γ : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du v = linearizedViscousForm ν₀ ε p γ u_k v du := by
  rw [linearizedViscousForm_def, linearizedViscousForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [linearizedViscousIntegrand_apply]
  rw [strainColon_comm du v x, mul_comm (strainColon u_k du x) (strainColon u_k v x)]

/-- Picard specialization (`γ = 0`): `a'(u^k)(δu, v) = ∫_Ω ν(Du^k)(x) (Dδu : Dv)(x) dx`. -/
@[simp]
theorem linearizedViscousForm_picard (ν₀ ε p : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p 0 u_k du v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        powerLawViscosity ν₀ ε p u_k x * strainColon du v x := by
  rw [linearizedViscousForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [linearizedViscousIntegrand_apply]

/-- Newton specialization (`γ = 1`) matching eq. (8). -/
theorem linearizedViscousForm_newton (ν₀ ε p : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p 1 u_k du v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (powerLawViscosity ν₀ ε p u_k x * strainColon du v x +
          (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
            (strainColon u_k du x * strainColon u_k v x)) := by
  rw [linearizedViscousForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [linearizedViscousIntegrand_apply]

/-- Additivity in the trial argument `δu` of `linearizedViscousForm`. -/
theorem linearizedViscousForm_add_left {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k du₁ du₂ v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k (du₁ + du₂) v =
      linearizedViscousForm ν₀ ε p γ u_k du₁ v + linearizedViscousForm ν₀ ε p γ u_k du₂ v := by
  rw [linearizedViscousForm_def, linearizedViscousForm_def, linearizedViscousForm_def,
    ← integral_add (integrable_linearizedViscousIntegrand hν hε hp γ u_k du₁ v)
      (integrable_linearizedViscousIntegrand hν hε hp γ u_k du₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_add_left du₁ du₂ v,
    ae_strainColon_add_right u_k du₁ du₂] with x h1 h2
  simp only [linearizedViscousIntegrand_apply, h1, h2]
  ring

/-- Scalar homogeneity in the trial argument `δu` of `linearizedViscousForm`. -/
theorem linearizedViscousForm_smul_left (ν₀ ε p γ c : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k (c • du) v =
      c * linearizedViscousForm ν₀ ε p γ u_k du v := by
  rw [linearizedViscousForm_def, linearizedViscousForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_smul_left c du v,
    ae_strainColon_smul_right c u_k du] with x h1 h2
  simp only [linearizedViscousIntegrand_apply, h1, h2]
  ring

private theorem linearizedViscousForm_add_right {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp : p ≤ 2) (γ : ℝ) (u_k du v₁ v₂ : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du (v₁ + v₂) =
      linearizedViscousForm ν₀ ε p γ u_k du v₁ + linearizedViscousForm ν₀ ε p γ u_k du v₂ := by
  rw [linearizedViscousForm_symm ν₀ ε p γ u_k du (v₁ + v₂),
    linearizedViscousForm_add_left hν hε hp γ u_k v₁ v₂ du,
    linearizedViscousForm_symm ν₀ ε p γ u_k v₁ du,
    linearizedViscousForm_symm ν₀ ε p γ u_k v₂ du]

private theorem linearizedViscousForm_smul_right (ν₀ ε p γ c : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du (c • v) =
      c * linearizedViscousForm ν₀ ε p γ u_k du v := by
  rw [linearizedViscousForm_symm ν₀ ε p γ u_k du (c • v),
    linearizedViscousForm_smul_left ν₀ ε p γ c u_k v du,
    linearizedViscousForm_symm ν₀ ε p γ u_k v du]

private theorem sobolevH10VecInclL_add (v₁ v₂ : SobolevH10Vec Ω) :
    sobolevH10VecInclL (v₁ + v₂) = sobolevH10VecInclL v₁ + sobolevH10VecInclL v₂ :=
  PiLp.ext fun i ↦ by
    simp only [sobolevH10VecInclL_apply, PiLp.add_apply]
    rfl

private theorem sobolevH10VecInclL_smul (c : ℝ) (v : SobolevH10Vec Ω) :
    sobolevH10VecInclL (c • v) = c • sobolevH10VecInclL v :=
  PiLp.ext fun i ↦ by
    simp only [sobolevH10VecInclL_apply, PiLp.smul_apply]
    rfl

private def linearizedViscousRight {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k : SobolevH1Vec Ω) (du : SobolevH10Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun v := linearizedViscousForm ν₀ ε p γ u_k
    (sobolevH10VecInclL du) (sobolevH10VecInclL v)
  map_add' v₁ v₂ :=
    (congrArg (linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL du))
      (sobolevH10VecInclL_add v₁ v₂)).trans
      (linearizedViscousForm_add_right hν hε hp γ u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v₁) (sobolevH10VecInclL v₂))
  map_smul' c v :=
    (congrArg (linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL du))
      (sobolevH10VecInclL_smul c v)).trans
      (linearizedViscousForm_smul_right ν₀ ε p γ c u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v))

private theorem linearizedViscousRight_add {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k : SobolevH1Vec Ω) (du₁ du₂ : SobolevH10Vec Ω) :
    linearizedViscousRight hν hε hp γ u_k (du₁ + du₂) =
      linearizedViscousRight hν hε hp γ u_k du₁ +
        linearizedViscousRight hν hε hp γ u_k du₂ :=
  LinearMap.ext fun v ↦
    (congrArg (fun w ↦ linearizedViscousForm ν₀ ε p γ u_k w (sobolevH10VecInclL v))
      (sobolevH10VecInclL_add du₁ du₂)).trans
      (linearizedViscousForm_add_left hν hε hp γ u_k
        (sobolevH10VecInclL du₁) (sobolevH10VecInclL du₂) (sobolevH10VecInclL v))

private theorem linearizedViscousRight_smul {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k : SobolevH1Vec Ω) (c : ℝ) (du : SobolevH10Vec Ω) :
    linearizedViscousRight hν hε hp γ u_k (c • du) =
      (RingHom.id ℝ) c • linearizedViscousRight hν hε hp γ u_k du :=
  LinearMap.ext fun v ↦ by
    change linearizedViscousForm ν₀ ε p γ u_k
      (sobolevH10VecInclL (c • du)) (sobolevH10VecInclL v) =
      c * linearizedViscousForm ν₀ ε p γ u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v)
    exact (congrArg (fun w ↦ linearizedViscousForm ν₀ ε p γ u_k w (sobolevH10VecInclL v))
      (sobolevH10VecInclL_smul c du)).trans
      (linearizedViscousForm_smul_left ν₀ ε p γ c u_k
        (sobolevH10VecInclL du) (sobolevH10VecInclL v))

/-- Bundled symmetric `ℝ`-bilinear linearized viscous form
`a'(u^k) : H¹₀(Ω; ℝ^d) →ₗ[ℝ] H¹₀(Ω; ℝ^d) →ₗ[ℝ] ℝ`. -/
def linearizedViscousBilin {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k : SobolevH1Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun := linearizedViscousRight hν hε hp γ u_k
  map_add' := linearizedViscousRight_add hν hε hp γ u_k
  map_smul' := linearizedViscousRight_smul hν hε hp γ u_k

@[simp, grind =]
theorem linearizedViscousBilin_apply {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k : SobolevH1Vec Ω) (du v : SobolevH10Vec Ω) :
    linearizedViscousBilin hν hε hp γ u_k du v =
      linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL du) (sobolevH10VecInclL v) := by
  rfl

/-- Symmetry of `linearizedViscousBilin`. -/
theorem linearizedViscousBilin_symm {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (γ : ℝ) (u_k : SobolevH1Vec Ω) (du v : SobolevH10Vec Ω) :
    linearizedViscousBilin hν hε hp γ u_k du v = linearizedViscousBilin hν hε hp γ u_k v du :=
  linearizedViscousForm_symm ν₀ ε p γ u_k _ _

private def gateauxPolyStrainSq (u_k du : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (sobolevSymmStrainL u_k i j x + t * sobolevSymmStrainL du i j x) ^ 2

private theorem gateauxPolyStrainSq_nonneg (u_k du : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ gateauxPolyStrainSq u_k du x t :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem gateauxPolyStrainSq_zero (u_k du : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    gateauxPolyStrainSq u_k du x 0 = strainNormSq u_k x := by
  simp [gateauxPolyStrainSq, strainNormSq_apply]

private theorem gateauxPolyStrainSq_eq_quad (u_k du : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    gateauxPolyStrainSq u_k du x =
      fun t : ℝ ↦ strainNormSq u_k x + t * (2 * strainColon u_k du x) +
        (t * t) * strainNormSq du x := by
  ext t
  simp only [gateauxPolyStrainSq, strainNormSq_apply, strainColon_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem hasDerivAt_gateauxPolyStrainSq (u_k du : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (gateauxPolyStrainSq u_k du x)
      (2 * (strainColon u_k du x + t * strainNormSq du x)) t := by
  rw [gateauxPolyStrainSq_eq_quad]
  have h0 : HasDerivAt (fun _ : ℝ ↦ strainNormSq u_k x) 0 t := hasDerivAt_const t _
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (2 * strainColon u_k du x))
      (1 * (2 * strainColon u_k du x)) t :=
    (hasDerivAt_id t).mul_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ (s * s) * strainNormSq du x)
      ((1 * t + t * 1) * strainNormSq du x) t :=
    ((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const _
  exact ((h0.add h1).add h2).congr_deriv (by ring)

private def gateauxPolyIntegrand (ν₀ ε p : ℝ) (u_k du v : SobolevH1Vec Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν₀ * (ε ^ 2 + gateauxPolyStrainSq u_k du x t) ^ ((p - 2) / 2) *
    (strainColon u_k v x + t * strainColon du v x)

private def gateauxPolyDerivIntegrand (ν₀ ε p : ℝ) (u_k du v : SobolevH1Vec Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ν₀ * (ε ^ 2 + gateauxPolyStrainSq u_k du x t) ^ ((p - 2) / 2) * strainColon du v x +
    (p - 2) * (ν₀ * (ε ^ 2 + gateauxPolyStrainSq u_k du x t) ^ ((p - 4) / 2)) *
      ((strainColon u_k du x + t * strainNormSq du x) *
        (strainColon u_k v x + t * strainColon du v x))

private theorem hasDerivAt_gateauxPolyIntegrand {ε : ℝ} (hε : 0 < ε) (ν₀ p : ℝ)
    (u_k du v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gateauxPolyIntegrand ν₀ ε p u_k du v s x)
      (gateauxPolyDerivIntegrand ν₀ ε p u_k du v t x) t := by
  have hbase_pos : 0 < ε ^ 2 + gateauxPolyStrainSq u_k du x t := by
    have := gateauxPolyStrainSq_nonneg u_k du x t; positivity
  have hbase : HasDerivAt (fun s : ℝ ↦ ε ^ 2 + gateauxPolyStrainSq u_k du x s)
      (2 * (strainColon u_k du x + t * strainNormSq du x)) t :=
    (hasDerivAt_gateauxPolyStrainSq u_k du x t).const_add (ε ^ 2)
  have hrpow : HasDerivAt (fun s : ℝ ↦ (ε ^ 2 + gateauxPolyStrainSq u_k du x s) ^ ((p - 2) / 2))
      (((p - 2) / 2) * (ε ^ 2 + gateauxPolyStrainSq u_k du x t) ^ ((p - 2) / 2 - 1) *
        (2 * (strainColon u_k du x + t * strainNormSq du x))) t :=
    (hbase.rpow_const (Or.inl hbase_pos.ne')).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s : ℝ ↦ strainColon u_k v x + s * strainColon du v x)
      (strainColon du v x) t := by
    simpa using ((hasDerivAt_id t).mul_const (strainColon du v x)).const_add (strainColon u_k v x)
  have hprod := (hrpow.const_mul ν₀).mul hlin
  refine hprod.congr_deriv ?_
  have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
  rw [hexp]
  simp only [gateauxPolyDerivIntegrand]
  ring

private theorem abs_gateauxPolyDerivIntegrand_le {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp : p ≤ 2) (u_k du v : SobolevH1Vec Ω) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |gateauxPolyDerivIntegrand ν₀ ε p u_k du v t x| ≤
      (1 + |p - 2|) * nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) := by
  set S : ℝ := gateauxPolyStrainSq u_k du x t
  have hS_nn : 0 ≤ S := gateauxPolyStrainSq_nonneg u_k du x t
  have hbase_pos : 0 < ε ^ 2 + S := by positivity
  have hvisc_le : ν₀ * (ε ^ 2 + S) ^ ((p - 2) / 2) ≤ nuMax ν₀ ε p := by
    simpa [powerLawViscosityScalar_apply] using powerLawViscosityScalar_le_nuMax hν hε hp hS_nn
  have hvisc_nn : 0 ≤ ν₀ * (ε ^ 2 + S) ^ ((p - 2) / 2) :=
    mul_nonneg hν (Real.rpow_nonneg hbase_pos.le _)
  have hcs_dv : |strainColon du v x| ≤ strainFrobNorm du x * strainFrobNorm v x := by
    rw [strainFrobNorm_apply, strainFrobNorm_apply]; exact abs_strainColon_le_sqrt du v x
  let a : Fin d × Fin d → ℝ := fun q ↦
    sobolevSymmStrainL u_k q.1 q.2 x + t * sobolevSymmStrainL du q.1 q.2 x
  have ha_sq : ∑ q : Fin d × Fin d, a q ^ 2 = S := by
    simp only [S, gateauxPolyStrainSq, a, Fintype.sum_prod_type]
  have hcs1 : |strainColon u_k du x + t * strainNormSq du x| ≤
      Real.sqrt S * strainFrobNorm du x := by
    have heq : strainColon u_k du x + t * strainNormSq du x =
        ∑ q : Fin d × Fin d, a q * sobolevSymmStrainL du q.1 q.2 x := by
      simp only [a, strainColon_apply, strainNormSq_apply, Fintype.sum_prod_type,
        Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq, ← Real.sqrt_sq_eq_abs, strainFrobNorm_apply, strainNormSq_apply,
      ← Real.sqrt_mul hS_nn, ← ha_sq, ← Fintype.sum_prod_type']
    exact Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun q ↦ sobolevSymmStrainL du q.1 q.2 x))
  have hcs2 : |strainColon u_k v x + t * strainColon du v x| ≤
      Real.sqrt S * strainFrobNorm v x := by
    have heq : strainColon u_k v x + t * strainColon du v x =
        ∑ q : Fin d × Fin d, a q * sobolevSymmStrainL v q.1 q.2 x := by
      simp only [a, strainColon_apply, Fintype.sum_prod_type, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq, ← Real.sqrt_sq_eq_abs, strainFrobNorm_apply, strainNormSq_apply,
      ← Real.sqrt_mul hS_nn, ← ha_sq, ← Fintype.sum_prod_type']
    exact Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun q ↦ sobolevSymmStrainL v q.1 q.2 x))
  have hprod : |strainColon u_k du x + t * strainNormSq du x| *
      |strainColon u_k v x + t * strainColon du v x| ≤
      (ε ^ 2 + S) * (strainFrobNorm du x * strainFrobNorm v x) := by
    calc |strainColon u_k du x + t * strainNormSq du x| *
          |strainColon u_k v x + t * strainColon du v x|
        ≤ (Real.sqrt S * strainFrobNorm du x) * (Real.sqrt S * strainFrobNorm v x) :=
          mul_le_mul hcs1 hcs2 (abs_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (strainFrobNorm_nonneg _ _))
      _ = (Real.sqrt S ^ 2) * (strainFrobNorm du x * strainFrobNorm v x) := by ring
      _ = S * (strainFrobNorm du x * strainFrobNorm v x) := by rw [Real.sq_sqrt hS_nn]
      _ ≤ (ε ^ 2 + S) * (strainFrobNorm du x * strainFrobNorm v x) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε])
            (mul_nonneg (strainFrobNorm_nonneg _ _) (strainFrobNorm_nonneg _ _))
  have hpow_id : (ε ^ 2 + S) ^ ((p - 4) / 2) * (ε ^ 2 + S) = (ε ^ 2 + S) ^ ((p - 2) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + S)]
    rw [← Real.rpow_add hbase_pos]
    congr 1
    ring
  have hrpow4_nn : 0 ≤ (ε ^ 2 + S) ^ ((p - 4) / 2) := Real.rpow_nonneg hbase_pos.le _
  have hterm1 : |ν₀ * (ε ^ 2 + S) ^ ((p - 2) / 2) * strainColon du v x| ≤
      nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) := by
    rw [abs_mul, abs_of_nonneg hvisc_nn]
    exact mul_le_mul hvisc_le hcs_dv (abs_nonneg _) (nuMax_nonneg hν hε p)
  have hterm2 : |(p - 2) * (ν₀ * (ε ^ 2 + S) ^ ((p - 4) / 2)) *
      ((strainColon u_k du x + t * strainNormSq du x) *
        (strainColon u_k v x + t * strainColon du v x))| ≤
      |p - 2| * nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg hrpow4_nn]
    calc |p - 2| * (ν₀ * (ε ^ 2 + S) ^ ((p - 4) / 2)) *
          (|strainColon u_k du x + t * strainNormSq du x| *
            |strainColon u_k v x + t * strainColon du v x|)
        ≤ |p - 2| * (ν₀ * (ε ^ 2 + S) ^ ((p - 4) / 2)) *
            ((ε ^ 2 + S) * (strainFrobNorm du x * strainFrobNorm v x)) :=
          mul_le_mul_of_nonneg_left hprod
            (mul_nonneg (abs_nonneg _) (mul_nonneg hν hrpow4_nn))
      _ = |p - 2| * (ν₀ * (ε ^ 2 + S) ^ ((p - 2) / 2)) *
            (strainFrobNorm du x * strainFrobNorm v x) := by
          rw [← hpow_id]; ring
      _ ≤ |p - 2| * nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvisc_le (abs_nonneg _)) ?_
          exact mul_nonneg (strainFrobNorm_nonneg _ _) (strainFrobNorm_nonneg _ _)
  simp only [gateauxPolyDerivIntegrand]
  calc |ν₀ * (ε ^ 2 + S) ^ ((p - 2) / 2) * strainColon du v x +
        (p - 2) * (ν₀ * (ε ^ 2 + S) ^ ((p - 4) / 2)) *
          ((strainColon u_k du x + t * strainNormSq du x) *
            (strainColon u_k v x + t * strainColon du v x))|
      ≤ |ν₀ * (ε ^ 2 + S) ^ ((p - 2) / 2) * strainColon du v x| +
          |(p - 2) * (ν₀ * (ε ^ 2 + S) ^ ((p - 4) / 2)) *
            ((strainColon u_k du x + t * strainNormSq du x) *
              (strainColon u_k v x + t * strainColon du v x))| := abs_add_le _ _
    _ ≤ nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) +
          |p - 2| * nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) :=
        add_le_add hterm1 hterm2
    _ = (1 + |p - 2|) * nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x) := by ring

private theorem ae_sobolevSymmStrainL_add_smul (u_k du : SobolevH1Vec Ω) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin d,
        sobolevSymmStrainL (u_k + t • du) i j x =
          sobolevSymmStrainL u_k i j x + t * sobolevSymmStrainL du i j x := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  have h1 : sobolevSymmStrainL (u_k + t • du) i j =
      sobolevSymmStrainL u_k i j + t • sobolevSymmStrainL du i j := by
    rw [map_add, map_smul]
    rfl
  rw [h1]
  filter_upwards [Lp.coeFn_add (sobolevSymmStrainL u_k i j) (t • sobolevSymmStrainL du i j),
    Lp.coeFn_smul t (sobolevSymmStrainL du i j)] with x hadd hsm
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]

private theorem nonlinearViscousForm_add_smul_eq_integral (ν₀ ε p : ℝ)
    (u_k du v : SobolevH1Vec Ω) (t : ℝ) :
    nonlinearViscousForm ν₀ ε p (u_k + t • du) v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        gateauxPolyIntegrand ν₀ ε p u_k du v t x := by
  rw [nonlinearViscousForm_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_sobolevSymmStrainL_add_smul u_k du t,
    ae_strainColon_add_left u_k (t • du) v,
    ae_strainColon_smul_left t du v] with x hpart hcol_add hcol_sm
  have hsq : strainNormSq (u_k + t • du) x = gateauxPolyStrainSq u_k du x t := by
    simp only [strainNormSq_apply, gateauxPolyStrainSq, hpart]
  simp only [powerLawViscosity_apply, powerLawViscosityScalar_apply, hsq, hcol_add, hcol_sm,
    gateauxPolyIntegrand]

/-- **Exact Gâteaux derivative of the nonlinear viscous form** (Section 2.2, line 200):
for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, and any `u_k, δu, v ∈ H¹(Ω; ℝ^d)`,
`d/dt|_{t = 0} a(u^k + t δu)(v) = a'(u^k)(δu, v)` with Newton parameter `γ = 1`. -/
theorem hasDerivAt_nonlinearViscousForm {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    (u_k du v : SobolevH1Vec Ω) :
    HasDerivAt (fun t : ℝ ↦ nonlinearViscousForm ν₀ ε p (u_k + t • du) v)
      (linearizedViscousForm ν₀ ε p 1 u_k du v) 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hfun : (fun t : ℝ ↦ nonlinearViscousForm ν₀ ε p (u_k + t • du) v) =
      fun t : ℝ ↦ ∫ x, gateauxPolyIntegrand ν₀ ε p u_k du v t x ∂μ :=
    funext (nonlinearViscousForm_add_smul_eq_integral ν₀ ε p u_k du v)
  rw [hfun]
  have hmeas_F (t : ℝ) : AEStronglyMeasurable (gateauxPolyIntegrand ν₀ ε p u_k du v t) μ := by
    have hsq_meas : AEStronglyMeasurable (fun x ↦ gateauxPolyStrainSq u_k du x t) μ := by
      have hae : (fun x ↦ gateauxPolyStrainSq u_k du x t) =ᵐ[μ] strainNormSq (u_k + t • du) := by
        filter_upwards [ae_sobolevSymmStrainL_add_smul u_k du t] with x hpart
        simp only [strainNormSq_apply, gateauxPolyStrainSq, hpart]
      exact (aestronglyMeasurable_strainNormSq (u_k + t • du)).congr hae.symm
    have hm1 : AEStronglyMeasurable
        (fun x ↦ ν₀ * (ε ^ 2 + gateauxPolyStrainSq u_k du x t) ^ ((p - 2) / 2)) μ :=
      (((aemeasurable_const.add hsq_meas.aemeasurable).pow_const ((p - 2) / 2)).const_mul
        ν₀).aestronglyMeasurable
    exact hm1.mul
      ((integrable_strainColon u_k v).aestronglyMeasurable.add
        ((integrable_strainColon du v).aestronglyMeasurable.const_mul t))
  have hint_0 : Integrable (gateauxPolyIntegrand ν₀ ε p u_k du v 0) μ := by
    have h0 : gateauxPolyIntegrand ν₀ ε p u_k du v 0 =
        fun x ↦ powerLawViscosity ν₀ ε p u_k x * strainColon u_k v x := by
      ext x
      simp [gateauxPolyIntegrand, gateauxPolyStrainSq_zero]
    rw [h0]
    exact integrable_nonlinearViscousForm hν hε hp u_k v
  have hmeas_F' : AEStronglyMeasurable (gateauxPolyDerivIntegrand ν₀ ε p u_k du v 0) μ := by
    have h0 : gateauxPolyDerivIntegrand ν₀ ε p u_k du v 0 =
        linearizedViscousIntegrand ν₀ ε p 1 u_k du v := by
      ext x
      simp [gateauxPolyDerivIntegrand, gateauxPolyStrainSq_zero, linearizedViscousIntegrand_apply]
    rw [h0]
    exact (integrable_linearizedViscousIntegrand hν hε hp 1 u_k du v).aestronglyMeasurable
  have hdom : Integrable
      (fun x ↦ (1 + |p - 2|) * nuMax ν₀ ε p * (strainFrobNorm du x * strainFrobNorm v x)) μ :=
    (integrable_strainFrobNorm_mul du v).const_mul ((1 + |p - 2|) * nuMax ν₀ ε p)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall hmeas_F) hint_0 hmeas_F'
    (Filter.Eventually.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_gateauxPolyDerivIntegrand_le hν hε hp u_k du v t x)
    hdom
    (Filter.Eventually.of_forall fun x t _ ↦ hasDerivAt_gateauxPolyIntegrand hε ν₀ p u_k du v x t)
  refine hd.2.congr_deriv ?_
  rw [linearizedViscousForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [gateauxPolyDerivIntegrand, gateauxPolyStrainSq_zero, linearizedViscousIntegrand_apply]

/-- Linearized continuous Stokes update problem (`\label{eq:linearStokes}`, lines 206--210):
given a compatible iterate `(u^k, π^k)` with `∇ · u^k ∈ L²₀(Ω)` and `f ∈ L²(Ω; ℝ^d)`, find
`(δu, δπ) ∈ H¹₀(Ω; ℝ^d) × L²₀(Ω)` such that
`a'(u^k)(δu, v) + b(v, δπ) + b(δu, q) = (f, v)_Ω - a(u^k)(v) - b(v, π^k) - b(u^k, q)`
for all `(v, q) ∈ H¹₀(Ω; ℝ^d) × L²₀(Ω)`. -/
def IsLinearizedPowerLawStokesStep (ν₀ ε p γ : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (du : SobolevH10Vec Ω)
    (dpi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ∧
    dpi ∈ l2ZeroMeanSubmodule Ω ∧
    ∀ (v : SobolevH10Vec Ω)
      (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      q ∈ l2ZeroMeanSubmodule Ω →
      linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL du) (sobolevH10VecInclL v) +
        divPressureForm (sobolevH10VecInclL v) dpi +
        divPressureForm (sobolevH10VecInclL du) q =
        ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
          nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
          divPressureForm (sobolevH10VecInclL v) pi_k -
          divPressureForm u_k q

theorem isLinearizedPowerLawStokesStep_def (ν₀ ε p γ : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (du : SobolevH10Vec Ω)
    (dpi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsLinearizedPowerLawStokesStep ν₀ ε p γ f u_k pi_k du dpi =
      (sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ∧
        dpi ∈ l2ZeroMeanSubmodule Ω ∧
        ∀ (v : SobolevH10Vec Ω)
          (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          q ∈ l2ZeroMeanSubmodule Ω →
          linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL du) (sobolevH10VecInclL v) +
            divPressureForm (sobolevH10VecInclL v) dpi +
            divPressureForm (sobolevH10VecInclL du) q =
            ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
              nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
              divPressureForm (sobolevH10VecInclL v) pi_k -
              divPressureForm u_k q) := by rfl

@[simp, grind =]
theorem isLinearizedPowerLawStokesStep_iff (ν₀ ε p γ : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (du : SobolevH10Vec Ω)
    (dpi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsLinearizedPowerLawStokesStep ν₀ ε p γ f u_k pi_k du dpi ↔
      sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ∧
        dpi ∈ l2ZeroMeanSubmodule Ω ∧
        ∀ (v : SobolevH10Vec Ω)
          (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          q ∈ l2ZeroMeanSubmodule Ω →
          linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL du) (sobolevH10VecInclL v) +
            divPressureForm (sobolevH10VecInclL v) dpi +
            divPressureForm (sobolevH10VecInclL du) q =
            ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
              nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
              divPressureForm (sobolevH10VecInclL v) pi_k -
              divPressureForm u_k q := by rfl

@[simp]
theorem linearizedViscousForm_zero_left (ν₀ ε p γ : ℝ) (u_k v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using linearizedViscousForm_smul_left ν₀ ε p γ 0 u_k 0 v

@[simp]
theorem linearizedViscousForm_zero_right (ν₀ ε p γ : ℝ) (u_k du : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du 0 = 0 :=
  (linearizedViscousForm_symm ν₀ ε p γ u_k du 0).trans
    (linearizedViscousForm_zero_left ν₀ ε p γ u_k du)

private lemma sobolevH10VecInclL_zero :
    sobolevH10VecInclL (0 : SobolevH10Vec Ω) = 0 :=
  map_zero _

private lemma divPressureForm_zero_left
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (0 : SobolevH1Vec Ω) q = 0 := by
  rw [divPressureForm_def, map_zero, inner_zero_left, neg_zero]

private lemma divPressureForm_zero_right (u : SobolevH1Vec Ω) :
    divPressureForm u (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = 0 := by
  rw [divPressureForm_def, inner_zero_right, neg_zero]

private lemma divPressureForm_add_left (u₁ u₂ : SobolevH1Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm u₁ q + divPressureForm u₂ q = divPressureForm (u₁ + u₂) q := by
  rw [divPressureForm_def, divPressureForm_def, divPressureForm_def, map_add, inner_add_left,
    neg_add]

private lemma add_add_eq_of_lhs_zero {L a b c r : ℝ} (hL : L = 0)
    (h : L = r - a - b - c) : a + b + c = r := by
  linarith

private lemma lhs_zero_eq_of_add_add_eq {L a b c r : ℝ} (hL : L = 0)
    (h : a + b + c = r) : L = r - a - b - c := by
  linarith

private lemma linearized_lhs_zero_eq {ν₀ ε p γ : ℝ} (u_k : SobolevH1Vec Ω)
    (v : SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    linearizedViscousForm ν₀ ε p γ u_k (sobolevH10VecInclL 0) (sobolevH10VecInclL v) +
      divPressureForm (sobolevH10VecInclL v) 0 +
      divPressureForm (sobolevH10VecInclL 0) q = 0 := by
  rw [sobolevH10VecInclL_zero, linearizedViscousForm_zero_left, divPressureForm_zero_right,
    divPressureForm_zero_left, add_zero, add_zero]

private lemma div_sum_eq_zero_of_zero_test {ν₀ ε p γ : ℝ}
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k udu z : SobolevH1Vec Ω) (hz : z = 0)
    (pi_k dpi q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q = sobolevDivL (u_k + udu))
    (h : linearizedViscousForm ν₀ ε p γ u_k udu z +
        divPressureForm z dpi + divPressureForm udu q =
      ⟪f, sobolevH1VecValueL z⟫_ℝ - nonlinearViscousForm ν₀ ε p u_k z -
        divPressureForm z pi_k - divPressureForm u_k q) :
    q = 0 := by
  subst hz
  rw [linearizedViscousForm_zero_right, divPressureForm_zero_left,
    ContinuousLinearMap.map_zero, inner_zero_right, nonlinearViscousForm_zero_right,
    divPressureForm_zero_left, zero_add, zero_add, sub_zero, sub_zero, zero_sub] at h
  have hsum : divPressureForm u_k q + divPressureForm udu q = 0 :=
    (add_comm _ _).trans (eq_neg_iff_add_eq_zero.mp h)
  have hdiv : divPressureForm (u_k + udu) q = 0 :=
    (divPressureForm_add_left u_k udu q).symm.trans hsum
  have hneg : -⟪q, q⟫_ℝ = 0 :=
    (congrArg (fun x ↦ -⟪x, q⟫_ℝ) hq).trans ((divPressureForm_def (u_k + udu) q).symm.trans hdiv)
  exact inner_self_eq_zero.mp (neg_eq_zero.mp hneg)

/-- On a finite-measure open domain `Ω ⊆ ℝ^d`, the updated velocity `u^{k+1} = u^k + δu`
produced by `IsLinearizedPowerLawStokesStep` is weakly solenoidal:
`sobolevDivL (u_k + sobolevH10VecInclL du) = 0`. -/
theorem sobolevDivL_add_eq_zero_of_isLinearizedPowerLawStokesStep
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {ν₀ ε p γ : ℝ}
    {f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {u_k : SobolevH1Vec Ω}
    {pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {du : SobolevH10Vec Ω}
    {dpi : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hstep : IsLinearizedPowerLawStokesStep ν₀ ε p γ f u_k pi_k du dpi) :
    sobolevDivL (u_k + sobolevH10VecInclL du) = 0 := by
  obtain ⟨huk_zm, _, heq⟩ := hstep
  have hsum_zm : sobolevDivL (u_k + sobolevH10VecInclL du) ∈ l2ZeroMeanSubmodule Ω := by
    rw [map_add, ← sobolevDivH10L_apply]
    exact Submodule.add_mem _ huk_zm (sobolevDivH10L_mem_l2ZeroMeanSubmodule hfin du)
  exact div_sum_eq_zero_of_zero_test f u_k (sobolevH10VecInclL du) (sobolevH10VecInclL 0)
    sobolevH10VecInclL_zero pi_k dpi (sobolevDivL (u_k + sobolevH10VecInclL du)) rfl
    (heq 0 (sobolevDivL (u_k + sobolevH10VecInclL du)) hsum_zm)

/-- **Fixed-point equivalence between linearized and nonlinear weak `p`-Stokes**: on a
finite-measure open domain `Ω ⊆ ℝ^d`, if `u^k - u_g ∈ H¹₀(Ω; ℝ^d)` and `π^k ∈ L²₀(Ω)`, then
`(δu, δπ) = (0, 0)` solves `IsLinearizedPowerLawStokesStep` at `(u^k, π^k)` if and only if
`(u^k, π^k)` solves `IsWeakPowerLawStokesSolution`. -/
theorem isLinearizedPowerLawStokesStep_zero_iff_isWeakPowerLawStokesSolution
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {ν₀ ε p γ : ℝ} {u_g : SobolevH1Vec Ω}
    {f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {u_k : SobolevH1Vec Ω}
    {pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hbc : (u_k - u_g) ∈ Set.range (sobolevH10VecInclL (Ω := Ω)))
    (hpi : pi_k ∈ l2ZeroMeanSubmodule Ω) :
    IsLinearizedPowerLawStokesStep ν₀ ε p γ f u_k pi_k 0 0 ↔
      IsWeakPowerLawStokesSolution ν₀ ε p u_g f u_k pi_k := by
  obtain ⟨w, hw⟩ := hbc
  have hu_eq : u_k = u_g + sobolevH10VecInclL w := eq_add_of_sub_eq' hw.symm
  have hw_zm : sobolevDivL (sobolevH10VecInclL w) ∈ l2ZeroMeanSubmodule Ω :=
    (sobolevDivH10L_apply w).symm ▸ sobolevDivH10L_mem_l2ZeroMeanSubmodule hfin w
  have hdiv_sum : sobolevDivL u_k = sobolevDivL u_g + sobolevDivL (sobolevH10VecInclL w) := by
    rw [hu_eq, map_add]
  have hdiv_iff : sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ↔
      sobolevDivL u_g ∈ l2ZeroMeanSubmodule Ω := by
    rw [hdiv_sum]
    exact ⟨fun h ↦ by simpa using Submodule.sub_mem _ h hw_zm,
      fun h ↦ Submodule.add_mem _ h hw_zm⟩
  dsimp only [IsLinearizedPowerLawStokesStep, IsWeakPowerLawStokesSolution]
  constructor
  · rintro ⟨huk_zm, _, heq⟩
    exact ⟨hdiv_iff.mp huk_zm, ⟨w, hw⟩, hpi, fun v q hq ↦
      add_add_eq_of_lhs_zero (linearized_lhs_zero_eq u_k v q) (heq v q hq)⟩
  · rintro ⟨hg_zm, _, _, heq⟩
    exact ⟨hdiv_iff.mpr hg_zm, (l2ZeroMeanSubmodule Ω).zero_mem, fun v q hq ↦
      lhs_zero_eq_of_add_add_eq (linearized_lhs_zero_eq u_k v q) (heq v q hq)⟩

end WeakPowerLawStokesAndLinearization

/-! ### Section 3: Two-Sided Viscous Quadratic Bounds (Lemma 2) and Coercivity -/

section LemmaTwoCoercivity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise quadratic-form sandwich of Lemma 2 (`\label{lem:B}`): for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`,
and `0 ≤ γ`,
`(1 + γ (p - 2)) ν_k(x) |Du(x)|² ≤ a'_x(u^k)(u, u) ≤ ν_k(x) |Du(x)|²`. -/
theorem pointwise_linearizedViscousIntegrand_bounds {ν₀ ε p γ : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (u_k u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (1 + γ * (p - 2)) * (powerLawViscosity ν₀ ε p u_k x * strainNormSq u x) ≤
        linearizedViscousIntegrand ν₀ ε p γ u_k u u x ∧
      linearizedViscousIntegrand ν₀ ε p γ u_k u u x ≤
        powerLawViscosity ν₀ ε p u_k x * strainNormSq u x := by
  have hbase : 0 < ε ^ 2 + strainNormSq u_k x := by
    have := strainNormSq_nonneg u_k x; positivity
  have hrpow4_nn : 0 ≤ (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2) :=
    Real.rpow_nonneg hbase.le _
  have hcoeff_nonpos : γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ (by linarith))
      (mul_nonneg hν hrpow4_nn)
  have hsq_nn : 0 ≤ strainColon u_k u x * strainColon u_k u x := mul_self_nonneg _
  have hcs : strainColon u_k u x * strainColon u_k u x ≤
      (ε ^ 2 + strainNormSq u_k x) * strainNormSq u x := by
    have h1 := sq_strainColon_le u_k u x
    have h2 : strainNormSq u_k x * strainNormSq u x ≤
        (ε ^ 2 + strainNormSq u_k x) * strainNormSq u x :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε]) (strainNormSq_nonneg u x)
    nlinarith [sq (strainColon u_k u x)]
  have hpow_id : (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2) * (ε ^ 2 + strainNormSq u_k x) =
      (ε ^ 2 + strainNormSq u_k x) ^ ((p - 2) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (ε ^ 2 + strainNormSq u_k x)]
    rw [← Real.rpow_add hbase]
    congr 1
    ring
  rw [linearizedViscousIntegrand_apply, ← strainNormSq_eq_strainColon_self u x]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonpos_left hcs hcoeff_nonpos
    have hrew : γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
        ((ε ^ 2 + strainNormSq u_k x) * strainNormSq u x) =
        γ * (p - 2) * (powerLawViscosity ν₀ ε p u_k x * strainNormSq u x) := by
      rw [powerLawViscosity_apply, powerLawViscosityScalar_apply, ← hpow_id]
      ring
    linarith
  · have hsec : γ * (p - 2) * (ν₀ * (ε ^ 2 + strainNormSq u_k x) ^ ((p - 4) / 2)) *
        (strainColon u_k u x * strainColon u_k u x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hsq_nn
    linarith

/-- **Lemma 2(i), first inequality (`\label{lem:B1}`, line 367)**:
`a'(u^k)(u, u) ≥ (1 + γ(p - 2)) ‖ν_k^{1/2} Du‖²` for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, and `0 ≤ γ`. -/
theorem le_linearizedViscousForm_self {ν₀ ε p γ : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (u_k u : SobolevH1Vec Ω) :
    (1 + γ * (p - 2)) * weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k) u ≤
      linearizedViscousForm ν₀ ε p γ u_k u u := by
  rw [weightedStrainNormSq_def, ← integral_const_mul, linearizedViscousForm_def]
  have hint1 : Integrable (fun x ↦ powerLawViscosity ν₀ ε p u_k x * strainNormSq u x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_mul_strainNormSq (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u_k x)]
        exact powerLawViscosity_le_nuMax hν hε hp u_k x) u
  exact integral_mono_ae (hint1.const_mul (1 + γ * (p - 2)))
    (integrable_linearizedViscousIntegrand hν hε hp γ u_k u u)
    (Filter.Eventually.of_forall fun x ↦
      (pointwise_linearizedViscousIntegrand_bounds hν hε hp hγ u_k u x).1)

/-- **Lemma 2(i), second inequality (`\label{lem:B1}`, line 371)**: under `HasBoundedStrain u^k`
(`Ass:strainrate`) and `0 ≤ 1 + γ(p - 2)`,
`a'(u^k)(u, u) ≥ (1 + γ(p - 2)) ν₀ (ε² + ‖Du^k‖_{L^∞}²)^{(p - 2) / 2} ‖Du‖²`. -/
theorem HasBoundedStrain.le_linearizedViscousForm_self {ν₀ ε p γ : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ) (hγp : 0 ≤ 1 + γ * (p - 2))
    {u_k : SobolevH1Vec Ω} (hu : HasBoundedStrain u_k) (u : SobolevH1Vec Ω) :
    (1 + γ * (p - 2)) * powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2) *
        ‖sobolevSymmStrainL u‖ ^ 2 ≤
      linearizedViscousForm ν₀ ε p γ u_k u u := by
  have hw := mul_norm_symmStrain_sq_le_weightedStrainNormSq
    (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
    (powerLawViscosityScalar_nonneg hν hε (sq_nonneg _) p)
    (hu.ae_le_powerLawViscosity hν hε hp)
    (Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν hε hp u_k)) u
  calc (1 + γ * (p - 2)) * powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2) *
        ‖sobolevSymmStrainL u‖ ^ 2
      = (1 + γ * (p - 2)) * (powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2) *
          ‖sobolevSymmStrainL u‖ ^ 2) := by ring
    _ ≤ (1 + γ * (p - 2)) * weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k) u :=
        mul_le_mul_of_nonneg_left hw hγp
    _ ≤ linearizedViscousForm ν₀ ε p γ u_k u u :=
        _root_.Papers.arxiv_2307_14688.le_linearizedViscousForm_self hν hε hp hγ u_k u

/-- **Lemma 2(ii), first inequality (`\label{lem:B2}`, line 373)**:
`a'(u^k)(u, u) ≤ ‖ν_k^{1/2} Du‖²` for `0 ≤ ν₀`, `0 < ε`, `p ≤ 2`, and `0 ≤ γ`. -/
theorem linearizedViscousForm_self_le_weightedStrainNormSq {ν₀ ε p γ : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (u_k u : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k u u ≤
      weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k) u := by
  rw [linearizedViscousForm_def, weightedStrainNormSq_def]
  have hint1 : Integrable (fun x ↦ powerLawViscosity ν₀ ε p u_k x * strainNormSq u x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_mul_strainNormSq (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u_k x)]
        exact powerLawViscosity_le_nuMax hν hε hp u_k x) u
  exact integral_mono_ae (integrable_linearizedViscousIntegrand hν hε hp γ u_k u u) hint1
    (Filter.Eventually.of_forall fun x ↦
      (pointwise_linearizedViscousIntegrand_bounds hν hε hp hγ u_k u x).2)

/-- **Lemma 2(ii), second inequality (`\label{lem:B2}`, line 373)**:
`a'(u^k)(u, u) ≤ ν_max ‖Du‖²` where `ν_max = ν₀ ε^{p - 2}`. -/
theorem linearizedViscousForm_self_le_nuMax_mul_norm_sq {ν₀ ε p γ : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (u_k u : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k u u ≤ nuMax ν₀ ε p * ‖sobolevSymmStrainL u‖ ^ 2 := by
  exact (linearizedViscousForm_self_le_weightedStrainNormSq hν hε hp hγ u_k u).trans
    (weightedStrainNormSq_le_mul_norm_symmStrain_sq
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (Filter.Eventually.of_forall (powerLawViscosity_nonneg hν hε p u_k))
      (Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν hε hp u_k)) u)

/-- **Strict coercivity of `linearizedViscousBilin` on `H¹₀(Ω; ℝ^d)`**: on a bounded open domain
`Ω ⊆ ℝ^d`, whenever `0 < ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, `0 < 1 + γ(p - 2)`, and
`HasBoundedStrain u_k`, every nonzero `u ∈ H¹₀(Ω; ℝ^d)` satisfies `0 < a'(u^k)(u, u)`. -/
theorem linearizedViscousBilin_pos
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {u : SobolevH10Vec Ω} (hu : u ≠ 0) :
    0 < linearizedViscousBilin hν.le hε hp γ u_k u u := by
  rw [linearizedViscousBilin_apply]
  have hstrain_ne : sobolevSymmStrainL (sobolevH10VecInclL u) ≠ 0 :=
    fun h0 ↦ hu (eq_zero_of_sobolevSymmStrainL_eq_zero hb h0)
  have hstrain_pos : 0 < ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hstrain_ne)
  have hc_pos : 0 < (1 + γ * (p - 2)) *
      powerLawViscosityScalar ν₀ ε p (strainLInftyNorm u_k ^ 2) :=
    mul_pos hγp (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
  exact lt_of_lt_of_le (mul_pos hc_pos hstrain_pos)
    (hu_k.le_linearizedViscousForm_self hν.le hε hp hγ hγp.le (sobolevH10VecInclL u))

end LemmaTwoCoercivity

end Papers.arxiv_2307_14688
