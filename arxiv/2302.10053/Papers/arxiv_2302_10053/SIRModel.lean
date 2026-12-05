module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes G. Borgqvist, Fredrik Ohlsson, Ruth E. Baker, "Energy translation symmetries and
dynamics of separable autonomous two-dimensional ODEs", arXiv:2302.10053 (v2),
https://arxiv.org/abs/2302.10053. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_10053.LieSymmetry
public import Papers.arxiv_2302_10053.PlanarODE
public import Papers.arxiv_2302_10053.SeparableSymmetries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetries and Dynamics of the SIR Epidemic Model

Section 3.3 and Figure 3 of Borgqvist, Ohlsson, and Baker (`arXiv:2302.10053v2`): dimensionless
$(S, I)$ epidemic ODEs (`eq:SIR`, `eq:SI_phase_plane`), conserved internal energy
$H_{\mathrm{SIR}} = I + S - \rho \ln S$, orthogonal phase-plane symmetries $Y_S^{\mathrm{SIR}}$
and $Y_I^{\mathrm{SIR}}$ (`eq:SIR_symmetries`), finite flows
$\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ and $\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}$
(`eq:Gamma_S_SIR`, `eq:Gamma_I_SIR`), observables $I_{\max}$, $S_{\min}$, $S_{\max}$, and
time-domain lifts $X_S^{\mathrm{SIR}}$, $X_I^{\mathrm{SIR}}$ under standard Lean axioms,
including the sign discrepancy disproof and repair for `eq:SIR_I_lift` (`sirLiftIPrinted` vs
`sirLiftI`).

## Main declarations

* `Papers.«arxiv-2302.10053».sirFs`, `Papers.«arxiv-2302.10053».sirGs`,
  `Papers.«arxiv-2302.10053».sirFi`, `Papers.«arxiv-2302.10053».sirGi`,
  `Papers.«arxiv-2302.10053».sirOmegaS`, `Papers.«arxiv-2302.10053».sirOmegaI`: separable SIR
  reaction terms and phase-plane reduction.
* `Papers.«arxiv-2302.10053».sirSs`, `Papers.«arxiv-2302.10053».sirSi`,
  `Papers.«arxiv-2302.10053».sirEnergy`: canonical coordinates and conserved internal energy
  $H_{\mathrm{SIR}}$.
* `Papers.«arxiv-2302.10053».sirGeneratorS`, `Papers.«arxiv-2302.10053».sirGeneratorI`,
  `Papers.«arxiv-2302.10053».sirFlowS`, `Papers.«arxiv-2302.10053».sirFlowI`: orthogonal
  phase-plane symmetries and finite energy-translation point transformations.
* `Papers.«arxiv-2302.10053».sirIMax`, `Papers.«arxiv-2302.10053».sirSMin`,
  `Papers.«arxiv-2302.10053».sirSMax`: peak infected and extremal susceptible levels.
* `Papers.«arxiv-2302.10053».sirLiftS`, `Papers.«arxiv-2302.10053».sirLiftIPrinted`,
  `Papers.«arxiv-2302.10053».sirLiftI`: time-domain lifts and `eq:SIR_I_lift` sign discrepancy
  disproof/repair with Figure 3 witnesses.

## Source correspondence

* `eq:SIR`, `eq:SI_phase_plane` -> `sirOmegaS`, `sirOmegaI`, `phasePlaneSlope_sirOmega`,
  `isPhasePlaneSolAt_sirOmega_iff`, `sirSs`, `sirSi`, `sirEnergy`, `sirEnergy_ge_min`,
  `sirEnergy_gt_min`, `hasDerivAt_sirEnergy_autSol_eq_zero`, `hasDerivAt_sirEnergy_phaseSol_eq_zero`
* `eq:SIR_symmetries` -> `sirGeneratorS`, `sirGeneratorI`, `isPhasePlaneSymmetryAt_sirGeneratorS`,
  `isPhasePlaneSymmetryAt_sirGeneratorI`, `sirGeneratorS_inner_sirGeneratorI_eq_zero`,
  `isCanonicalCoordAt_sirGeneratorS`, `isCanonicalCoordAt_sirGeneratorI`
* `eq:Gamma_S_SIR`, `eq:Gamma_I_SIR` -> `sirFlowS`, `sirFlowI`, `sirFlowS_lambertW_add`,
  `sirFlowS_lambertWNeg_add`, `sirFlowI_add`, `sirEnergy_sirFlowS_lambertW`,
  `sirEnergy_sirFlowS_lambertWNeg`, `sirEnergy_sirFlowI`
* SIR observables (`Input/applications.tex:165-173`) -> `sirIMax`, `sirSMin`, `sirSMax`,
  `le_sirIMax_of_sirEnergy_eq`, `sirSMin_le_and_le_sirSMax`, `sirSMin_strictAnti_H`,
  `sirSMax_strictMono_H`
* `eq:SIR_I_lift` and $X_S^{\mathrm{SIR}}$ -> `sirLiftS`, `isLiftingSolutionAt_sirLiftS`,
  `isTimeDomainSymmetryAt_sirLiftS`, `sirLiftIPrinted`, `sirLiftI`,
  `isLiftingSolutionAt_sirLiftI_lambertW`, `isLiftingSolutionAt_sirLiftI_lambertWNeg`,
  `not_isLiftingSolutionAt_sirLiftIPrinted_lambertW`,
  `not_isLiftingSolutionAt_sirLiftIPrinted_lambertWNeg`
* `fig:SIR` -> `fig3_phase_and_flow_witnesses`, `fig3_lift_and_erratum_witnesses`

## Formalization notes

In `eq:SIR_I_lift` (`Input/applications.tex:178`), the printed integrand for $\xi_I^{\mathrm{SIR}}$
carries an extraneous minus sign (`sirLiftIPrinted`), yielding $+1/I$ instead of $-1/I$ in the
lifting PDE; `sirLiftI` supplies the repaired positive integral and
`Papers/arxiv-2302.10053/README.md` (`## Formalization Notes`) logs the counterexample.
-/

public section

namespace Papers.arxiv_2302_10053

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Separable SIR Model and Phase-Plane Reduction -/

/-- Separable factor $f_S(S) = -S$ for the susceptible rate in the SIR model. -/
def sirFs (S : ℝ) : ℝ := -S
theorem sirFs_def : sirFs = fun S ↦ -S := by rfl
@[simp, grind =] theorem sirFs_apply (S : ℝ) : sirFs S = -S := by rfl
/-- Separable factor $g_S(I) = I$ for the susceptible rate in the SIR model. -/
def sirGs (I : ℝ) : ℝ := I
theorem sirGs_def : sirGs = fun I ↦ I := by rfl
@[simp, grind =] theorem sirGs_apply (I : ℝ) : sirGs I = I := by rfl
/-- Separable factor $f_I(\rho, S) = S - \rho$ for the infected rate in the SIR model. -/
def sirFi (ρ S : ℝ) : ℝ := S - ρ
theorem sirFi_def (ρ : ℝ) : sirFi ρ = fun S ↦ S - ρ := by rfl
@[simp, grind =] theorem sirFi_apply (ρ S : ℝ) : sirFi ρ S = S - ρ := by rfl
/-- Separable factor $g_I(I) = I$ for the infected rate in the SIR model. -/
def sirGi (I : ℝ) : ℝ := I
theorem sirGi_def : sirGi = fun I ↦ I := by rfl
@[simp, grind =] theorem sirGi_apply (I : ℝ) : sirGi I = I := by rfl
/-- Susceptible reaction term $\omega_S(S, I) = -S I$ of the dimensionless SIR model. -/
def sirOmegaS (S I : ℝ) : ℝ := -S * I
theorem sirOmegaS_def : sirOmegaS = fun S I ↦ -S * I := by rfl
@[simp, grind =] theorem sirOmegaS_apply (S I : ℝ) : sirOmegaS S I = -S * I := by rfl
/-- Infected reaction term $\omega_I(\rho, S, I) = I(S - \rho)$ of the dimensionless SIR model. -/
def sirOmegaI (ρ S I : ℝ) : ℝ := I * (S - ρ)
theorem sirOmegaI_def (ρ : ℝ) : sirOmegaI ρ = fun S I ↦ I * (S - ρ) := by rfl
@[simp, grind =] theorem sirOmegaI_apply (ρ S I : ℝ) : sirOmegaI ρ S I = I * (S - ρ) := by rfl
private theorem sirOmegaS_ne_zero {S I : ℝ} (hS : S ≠ 0) (hI : I ≠ 0) : sirOmegaS S I ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hS) hI

/-- Representation of `sirOmegaS` as `sepOmegaU` with $h = 1$. -/
theorem sirOmegaS_eq_sepOmegaU : sirOmegaS = sepOmegaU sirFs sirGs (fun _ _ ↦ 1) := by ext; simp
/-- Representation of `sirOmegaI` as `sepOmegaV` with $h = 1$. -/
theorem sirOmegaI_eq_sepOmegaV (ρ : ℝ) :
    sirOmegaI ρ = sepOmegaV (sirFi ρ) sirGi (fun _ _ ↦ 1) := by ext; simp [mul_comm]
/-- Phase-plane slope $\mathrm{d}I / \mathrm{d}S = (\rho - S) / S$ when $S \neq 0$, $I \neq 0$. -/
theorem phasePlaneSlope_sirOmega {ρ S I : ℝ} (hS : S ≠ 0) (hI : I ≠ 0) :
    phasePlaneSlope sirOmegaS (sirOmegaI ρ) S I = (ρ - S) / S := by
  simp only [phasePlaneSlope_apply, sirOmegaS_apply, sirOmegaI_apply]; field_simp [hS, hI]; ring
/-- Pointwise characterization of the SIR phase-plane ODE $I'(S) = (\rho - S) / S$. -/
theorem isPhasePlaneSolAt_sirOmega_iff {ρ : ℝ} {V : ℝ → ℝ} {S : ℝ} :
    IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ) V S ↔
      S ≠ 0 ∧ V S ≠ 0 ∧ HasDerivAt V ((ρ - S) / S) S := by
  rw [isPhasePlaneSolAt_iff, sirOmegaS_apply]
  refine ⟨fun ⟨hω, hV⟩ ↦ ?_, fun ⟨hS, hI, hV⟩ ↦ ⟨mul_ne_zero (neg_ne_zero.mpr hS) hI, ?_⟩⟩
  · have hS : S ≠ 0 := fun h0 ↦ hω (by simp [h0])
    have hI : V S ≠ 0 := fun h0 ↦ hω (by simp [h0])
    exact ⟨hS, hI, by rwa [phasePlaneSlope_sirOmega hS hI] at hV⟩
  · rwa [phasePlaneSlope_sirOmega hS hI]

/-! ### 2. Canonical Coordinates, Internal Energy, and Conservation -/

/-- Canonical coordinate $s_S(\rho, S) = \rho \ln S - S$ associated with $Y_S^{\mathrm{SIR}}$. -/
noncomputable def sirSs (ρ S : ℝ) : ℝ := ρ * Real.log S - S
theorem sirSs_def (ρ : ℝ) : sirSs ρ = fun S ↦ ρ * Real.log S - S := by rfl
@[simp, grind =] theorem sirSs_apply (ρ S : ℝ) : sirSs ρ S = ρ * Real.log S - S := by rfl
/-- Canonical coordinate $s_I(I) = I$ associated with $Y_I^{\mathrm{SIR}}$. -/
def sirSi (I : ℝ) : ℝ := I
theorem sirSi_def : sirSi = fun I ↦ I := by rfl
@[simp, grind =] theorem sirSi_apply (I : ℝ) : sirSi I = I := by rfl
/-- Conserved internal energy $H_{\mathrm{SIR}}(\rho, S, I) = I + S - \rho \ln S$. -/
noncomputable def sirEnergy (ρ S I : ℝ) : ℝ := I + S - ρ * Real.log S
theorem sirEnergy_def (ρ : ℝ) : sirEnergy ρ = fun S I ↦ I + S - ρ * Real.log S := by rfl
@[simp, grind =] theorem sirEnergy_apply (ρ S I : ℝ) :
    sirEnergy ρ S I = I + S - ρ * Real.log S := by rfl
/-- `sirEnergy` agrees identically with `sepInternalEnergy (sirSs ρ) sirSi`. -/
theorem sirEnergy_eq_sepInternalEnergy (ρ : ℝ) :
    sirEnergy ρ = sepInternalEnergy (sirSs ρ) sirSi := by
  ext S I; simp only [sirEnergy_apply, sepInternalEnergy_apply, sirSi_apply, sirSs_apply]; ring
/-- Derivative $s_S'(S) = f_I(\rho, S) / f_S(S)$ for $S \neq 0$. -/
theorem hasDerivAt_sirSs {ρ S : ℝ} (hS : S ≠ 0) :
    HasDerivAt (sirSs ρ) (sirFi ρ S / sirFs S) S := by
  refine (((Real.hasDerivAt_log hS).const_mul ρ).fun_sub (hasDerivAt_id S)).congr_deriv ?_
  simp only [sirFi_apply, sirFs_apply]; field_simp [hS]; ring
/-- Derivative $s_I'(I) = g_S(I) / g_I(I)$ for $I \neq 0$. -/
theorem hasDerivAt_sirSi {I : ℝ} (hI : I ≠ 0) : HasDerivAt sirSi (sirGs I / sirGi I) I := by
  rw [sirGs_apply, sirGi_apply, div_self hI]; exact hasDerivAt_id' I

private theorem sub_mul_log_gt_self_of_ne {ρ S : ℝ} (hρ : 0 < ρ) (hS : 0 < S) (hne : S ≠ ρ) :
    ρ - ρ * Real.log ρ < S - ρ * Real.log S := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hS hρ)
    (fun h1 ↦ hne ((div_eq_one_iff_eq hρ.ne').mp h1))
  rw [Real.log_div hS.ne' hρ.ne'] at hlog
  have hrhs : ρ * (S / ρ - 1) = S - ρ := by field_simp [hρ.ne']
  linarith [mul_lt_mul_of_pos_left hlog hρ]
private theorem sub_mul_log_ge_self {ρ S : ℝ} (hρ : 0 < ρ) (hS : 0 < S) :
    ρ - ρ * Real.log ρ ≤ S - ρ * Real.log S := by
  rcases eq_or_ne S ρ with rfl | hne; · exact le_rfl
  exact (sub_mul_log_gt_self_of_ne hρ hS hne).le
private theorem sub_mul_log_eq_self_iff {ρ S : ℝ} (hρ : 0 < ρ) (hS : 0 < S) :
    S - ρ * Real.log S = ρ - ρ * Real.log ρ ↔ S = ρ :=
  ⟨fun heq ↦ by by_contra hne; linarith [sub_mul_log_gt_self_of_ne hρ hS hne], fun h ↦ h ▸ rfl⟩

/-- Physical lower bound $H_{\mathrm{SIR}}(\rho, S, I) \ge \rho - \rho \ln \rho$ on $I \ge 0$. -/
theorem sirEnergy_ge_min {ρ S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S) (hI : 0 ≤ I) :
    ρ - ρ * Real.log ρ ≤ sirEnergy ρ S I := by
  simp only [sirEnergy_apply]; linarith [sub_mul_log_ge_self hρ hS]
/-- Strict lower bound $H_{\mathrm{SIR}}(\rho, S, I) > \rho - \rho \ln \rho$ when $I > 0$. -/
theorem sirEnergy_gt_min {ρ S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S) (hI : 0 < I) :
    ρ - ρ * Real.log ρ < sirEnergy ρ S I := by
  simp only [sirEnergy_apply]; linarith [sub_mul_log_ge_self hρ hS]
/-- Conservation of $H_{\mathrm{SIR}}$ along time-domain SIR trajectories. -/
theorem hasDerivAt_sirEnergy_autSol_eq_zero {ρ : ℝ} {S I : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt sirOmegaS (sirOmegaI ρ) S I t) (hS : S t ≠ 0) (hI : I t ≠ 0) :
    HasDerivAt (fun τ ↦ sirEnergy ρ (S τ) (I τ)) 0 t := by
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV] at hsol
  simpa only [sirEnergy_eq_sepInternalEnergy] using hasDerivAt_sepInternalEnergy_autSol_eq_zero
    hsol (neg_ne_zero.mpr hS) hI (hasDerivAt_sirSs hS) (hasDerivAt_sirSi hI)
/-- Conservation of $H_{\mathrm{SIR}}$ along phase-plane SIR trajectories. -/
theorem hasDerivAt_sirEnergy_phaseSol_eq_zero {ρ : ℝ} {V : ℝ → ℝ} {S : ℝ}
    (hsol : IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ) V S) :
    HasDerivAt (fun x ↦ sirEnergy ρ x (V x)) 0 S := by
  rcases isPhasePlaneSolAt_sirOmega_iff.mp hsol with ⟨hS, hI, _⟩
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV] at hsol
  simpa only [sirEnergy_eq_sepInternalEnergy] using hasDerivAt_sepInternalEnergy_phaseSol_eq_zero
    hsol hI (hasDerivAt_sirSs hS) (hasDerivAt_sirSi hI)
/-- Constancy of $H_{\mathrm{SIR}}$ along any phase-plane solution curve on $[a, b]$. -/
theorem sirEnergy_const_of_isPhasePlaneSolOn {ρ : ℝ} {V : ℝ → ℝ} {a b : ℝ}
    (hsol : IsPhasePlaneSolOn sirOmegaS (sirOmegaI ρ) V (Icc a b)) :
    ∀ x ∈ Icc a b, sirEnergy ρ x (V x) = sirEnergy ρ a (V a) := by
  have hsol' := (isPhasePlaneSolOn_iff _ _ _ _).mp hsol
  have hI : ∀ x ∈ Icc a b, sirGi (V x) ≠ 0 :=
    fun x hx ↦ (isPhasePlaneSolAt_sirOmega_iff.mp (hsol' x hx)).2.1
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV] at hsol
  simpa only [sirEnergy_eq_sepInternalEnergy] using sepInternalEnergy_const_of_isPhasePlaneSolOn
    hsol hI (fun x hx ↦ hasDerivAt_sirSs (isPhasePlaneSolAt_sirOmega_iff.mp (hsol' x hx)).1)
    (fun x hx ↦ hasDerivAt_sirSi (hI x hx))

/-! ### 3. Orthogonal Phase-Plane Symmetry Generators -/

/-- Infinitesimal component $\zeta_S(\rho, S) = S / (\rho - S)$ of $Y_S^{\mathrm{SIR}}$. -/
noncomputable def sirZetaS (ρ S : ℝ) : ℝ := S / (ρ - S)
theorem sirZetaS_def (ρ : ℝ) : sirZetaS ρ = fun S ↦ S / (ρ - S) := by rfl
@[simp, grind =] theorem sirZetaS_apply (ρ S : ℝ) : sirZetaS ρ S = S / (ρ - S) := by rfl
/-- Infinitesimal component $\zeta_I(I) = 1$ of $Y_I^{\mathrm{SIR}}$. -/
def sirZetaI (_ : ℝ) : ℝ := 1
theorem sirZetaI_def : sirZetaI = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem sirZetaI_apply (I : ℝ) : sirZetaI I = 1 := by rfl
/-- Phase-plane symmetry generator $Y_S^{\mathrm{SIR}} = (S / (\rho - S), 0)$. -/
noncomputable def sirGeneratorS (ρ S : ℝ) : ℝ × ℝ := (sirZetaS ρ S, 0)
theorem sirGeneratorS_def (ρ : ℝ) : sirGeneratorS ρ = fun S ↦ (sirZetaS ρ S, 0) := by rfl
@[simp, grind =] theorem sirGeneratorS_apply (ρ S : ℝ) :
    sirGeneratorS ρ S = (sirZetaS ρ S, 0) := by rfl
/-- Phase-plane symmetry generator $Y_I^{\mathrm{SIR}} = (0, 1)$. -/
def sirGeneratorI (I : ℝ) : ℝ × ℝ := (0, sirZetaI I)
theorem sirGeneratorI_def : sirGeneratorI = fun I ↦ (0, sirZetaI I) := by rfl
@[simp, grind =] theorem sirGeneratorI_apply (I : ℝ) : sirGeneratorI I = (0, sirZetaI I) := by rfl

/-- `sirZetaS` coincides identically with `sepZetaU sirFs (sirFi ρ)`. -/
theorem sirZetaS_eq_sepZetaU (ρ : ℝ) : sirZetaS ρ = sepZetaU sirFs (sirFi ρ) := by
  ext S; simp only [sirZetaS_apply, sepZetaU_apply, sirFs_apply, sirFi_apply]
  rw [show S - ρ = -(ρ - S) by ring, neg_div_neg_eq]
/-- For $I \neq 0$, `sirZetaI I = 1` agrees with `sepZetaV sirGs sirGi I = I / I`. -/
theorem sirZetaI_eq_sepZetaV {I : ℝ} (hI : I ≠ 0) : sirZetaI I = sepZetaV sirGs sirGi I := by
  simp [div_self hI]
/-- `sirGeneratorS` agrees identically with `sepGeneratorU sirFs (sirFi ρ)`. -/
theorem sirGeneratorS_eq_sepGeneratorU (ρ S : ℝ) :
    sirGeneratorS ρ S = sepGeneratorU sirFs (sirFi ρ) S := by
  rw [sirGeneratorS_apply, sepGeneratorU_apply, sirZetaS_eq_sepZetaU]
/-- For $I \neq 0$, `sirGeneratorI` agrees with `sepGeneratorV sirGs sirGi`. -/
theorem sirGeneratorI_eq_sepGeneratorV {I : ℝ} (hI : I ≠ 0) :
    sirGeneratorI I = sepGeneratorV sirGs sirGi I := by simp [div_self hI]
/-- $Y_S^{\mathrm{SIR}}$ is a phase-plane Lie symmetry away from $S = \rho$. -/
theorem isPhasePlaneSymmetryAt_sirGeneratorS {ρ S I : ℝ} (hSρ : S ≠ ρ) :
    IsPhasePlaneSymmetryAt sirOmegaS (sirOmegaI ρ) (fun x _ ↦ sirZetaS ρ x) (fun _ _ ↦ 0) S I := by
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV, sirZetaS_eq_sepZetaU]
  exact isPhasePlaneSymmetryAt_sepGeneratorU
    (hasDerivAt_id S).neg ((hasDerivAt_id S).sub_const ρ) (hasDerivAt_id I) (hasDerivAt_id I)
    (hasDerivAt_const S 1) (hasDerivAt_const I 1) (sub_ne_zero.mpr hSρ)
/-- $Y_I^{\mathrm{SIR}} = \partial_I$ is a phase-plane Lie symmetry on $\mathbb{R}^2$. -/
theorem isPhasePlaneSymmetryAt_sirGeneratorI (ρ S I : ℝ) :
    IsPhasePlaneSymmetryAt sirOmegaS (sirOmegaI ρ) (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) S I := by
  refine (isPhasePlaneSymmetryAt_iff ..).mpr ⟨0, 0, 0, 0, -I, -S, I, S - ρ,
    hasDerivAt_const S 0, hasDerivAt_const I 0, hasDerivAt_const S 1, hasDerivAt_const I 1,
    by simpa using ((hasDerivAt_id' S).fun_neg).mul_const I,
    by simpa using (hasDerivAt_id' I).const_mul (-S),
    by simpa using ((hasDerivAt_id' S).sub_const ρ).const_mul I,
    by simpa using (hasDerivAt_id' I).mul_const (S - ρ), ?_⟩
  rw [isPhaseSymmetryJet_iff]
  simp only [sirOmegaS_apply, sirOmegaI_apply, sirZetaI_apply]; ring
/-- Euclidean orthogonality $Y_S^{\mathrm{SIR}} \cdot Y_I^{\mathrm{SIR}} = 0$. -/
theorem sirGeneratorS_inner_sirGeneratorI_eq_zero (ρ S I : ℝ) :
    (sirGeneratorS ρ S).1 * (sirGeneratorI I).1 +
      (sirGeneratorS ρ S).2 * (sirGeneratorI I).2 = 0 := by simp
/-- Canonical coordinates $(s_S, r_S) = (\rho \ln S - S, I)$ for $Y_S^{\mathrm{SIR}}$. -/
theorem isCanonicalCoordAt_sirGeneratorS {ρ S I : ℝ} (hS : S ≠ 0) (hSρ : S ≠ ρ) :
    IsCanonicalCoordAt (fun x _ ↦ sirZetaS ρ x) (fun _ _ ↦ 0)
      (fun x _ ↦ sirSs ρ x) (fun _ y ↦ y) S I := by
  rw [sirZetaS_eq_sepZetaU]
  exact isCanonicalCoordAt_sepGeneratorU (neg_ne_zero.mpr hS) (sub_ne_zero.mpr hSρ)
    (hasDerivAt_sirSs hS)
/-- Canonical coordinates $(s_I, r_I) = (I, S)$ for $Y_I^{\mathrm{SIR}} = \partial_I$. -/
theorem isCanonicalCoordAt_sirGeneratorI (S I : ℝ) :
    IsCanonicalCoordAt (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y)
      (fun _ y ↦ sirSi y) (fun x _ ↦ x) S I :=
  (isCanonicalCoordAt_iff ..).mpr ⟨0, 1, 1, 0, hasDerivAt_const S I, hasDerivAt_id I,
    hasDerivAt_id S, hasDerivAt_const I S, by simp [isCanonicalCoordPair_iff]⟩
/-- Directional derivative $Y_S^{\mathrm{SIR}}(H_{\mathrm{SIR}}) = -1$ when $S \neq 0, \rho$. -/
theorem planarDirDeriv_sirGeneratorS_sirEnergy {ρ S I : ℝ} (hS : S ≠ 0) (hSρ : S ≠ ρ) :
    planarDirDeriv (sirZetaS ρ S) 0
      (deriv (fun x ↦ sirEnergy ρ x I) S) (deriv (fun y ↦ sirEnergy ρ S y) I) = -1 := by
  rw [sirZetaS_eq_sepZetaU, sirEnergy_eq_sepInternalEnergy]
  exact planarDirDeriv_sepGeneratorU_sepInternalEnergy _
    (neg_ne_zero.mpr hS) (sub_ne_zero.mpr hSρ) (hasDerivAt_sirSs hS)
/-- Directional derivative $Y_I^{\mathrm{SIR}}(H_{\mathrm{SIR}}) = 1$. -/
theorem planarDirDeriv_sirGeneratorI_sirEnergy (ρ S I : ℝ) :
    planarDirDeriv 0 (sirZetaI I)
      (deriv (fun x ↦ sirEnergy ρ x I) S) (deriv (fun y ↦ sirEnergy ρ S y) I) = 1 := by
  have hI : HasDerivAt (fun y ↦ sirEnergy ρ S y) 1 I :=
    ((hasDerivAt_id I).add_const (S - ρ * Real.log S)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [sirEnergy_apply]; ring)
  rw [hI.deriv]; simp

/-! ### 4. Finite Point Transformations in the Phase Plane -/

/-- Phase-plane point transformation $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ for branch $W$. -/
noncomputable def sirFlowS (W : ℝ → ℝ) (ρ ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-ρ * W (-(1 / ρ) * Real.exp ((1 / ρ) * (ε + ρ * Real.log p.1 - p.1))), p.2)
theorem sirFlowS_def (W : ℝ → ℝ) (ρ ε : ℝ) : sirFlowS W ρ ε =
    fun p ↦ (-ρ * W (-(1 / ρ) * Real.exp ((1 / ρ) * (ε + ρ * Real.log p.1 - p.1))), p.2) := by rfl
@[simp, grind =] theorem sirFlowS_apply (W : ℝ → ℝ) (ρ ε : ℝ) (p : ℝ × ℝ) : sirFlowS W ρ ε p =
    (-ρ * W (-(1 / ρ) * Real.exp ((1 / ρ) * (ε + ρ * Real.log p.1 - p.1))), p.2) := by rfl
/-- Phase-plane vertical translation $\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}(S, I) =
(S, I + \varepsilon)$. -/
def sirFlowI (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + ε)
theorem sirFlowI_def (ε : ℝ) : sirFlowI ε = fun p ↦ (p.1, p.2 + ε) := by rfl
@[simp, grind =] theorem sirFlowI_apply (ε : ℝ) (p : ℝ × ℝ) :
    sirFlowI ε p = (p.1, p.2 + ε) := by rfl

private noncomputable abbrev flowSArg (ρ ε S : ℝ) : ℝ :=
  -(1 / ρ) * Real.exp ((1 / ρ) * (ε + ρ * Real.log S - S))
private theorem exp_arg_neg {ρ A : ℝ} (hρ : 0 < ρ) : -(1 / ρ) * Real.exp A < 0 :=
  mul_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr hρ)) (Real.exp_pos A)
private theorem exp_rho_neg_one {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * Real.exp (-1) = Real.exp (Real.log ρ - 1) := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hρ]
private theorem neg_exp_neg_one_le_arg_iff {ρ A : ℝ} (hρ : 0 < ρ) :
    -Real.exp (-1) ≤ -(1 / ρ) * Real.exp ((1 / ρ) * A) ↔ A ≤ ρ * Real.log ρ - ρ := by
  rw [neg_mul, neg_le_neg_iff, one_div, inv_mul_le_iff₀ hρ, exp_rho_neg_one hρ, Real.exp_le_exp,
    inv_mul_le_iff₀ hρ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private theorem neg_exp_neg_one_lt_arg_iff {ρ A : ℝ} (hρ : 0 < ρ) :
    -Real.exp (-1) < -(1 / ρ) * Real.exp ((1 / ρ) * A) ↔ A < ρ * Real.log ρ - ρ := by
  rw [neg_mul, neg_lt_neg_iff, one_div, inv_mul_lt_iff₀ hρ, exp_rho_neg_one hρ, Real.exp_lt_exp,
    inv_mul_lt_iff₀ hρ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private theorem exp_sub_div_eq {ρ S : ℝ} (hρ : 0 < ρ) (hS : 0 < S) :
    -(1 / ρ) * Real.exp ((1 / ρ) * (ρ * Real.log S - S)) = (-S / ρ) * Real.exp (-S / ρ) := by
  rw [show (1 / ρ) * (ρ * Real.log S - S) = Real.log S + (-S / ρ) by field_simp [hρ.ne']; ring,
    Real.exp_add, Real.exp_log hS]; ring
private theorem mul_exp_neg_div_eq_iff {ρ S A : ℝ} (hρ : 0 < ρ) (hS : 0 < S) :
    (-S / ρ) * Real.exp (-S / ρ) = -(1 / ρ) * Real.exp ((1 / ρ) * A) ↔ ρ * Real.log S - S = A := by
  rw [← exp_sub_div_eq hρ hS, mul_right_inj' (neg_ne_zero.mpr (one_div_pos.mpr hρ).ne'),
    Real.exp_eq_exp, mul_right_inj' (one_div_pos.mpr hρ).ne']
private theorem mul_exp_neg_div_le_iff {ρ S A : ℝ} (hρ : 0 < ρ) (hS : 0 < S) :
    (-S / ρ) * Real.exp (-S / ρ) ≤ -(1 / ρ) * Real.exp ((1 / ρ) * A) ↔ A ≤ ρ * Real.log S - S := by
  rw [← exp_sub_div_eq hρ hS, mul_le_mul_left_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hρ)),
    Real.exp_le_exp, mul_le_mul_iff_of_pos_left (one_div_pos.mpr hρ)]
private theorem sirSs_of_mul_exp {W : ℝ → ℝ} {ρ ε S : ℝ} (hρ : 0 < ρ)
    (hW_neg : W (flowSArg ρ ε S) < 0)
    (hW_eq : W (flowSArg ρ ε S) * Real.exp (W (flowSArg ρ ε S)) = flowSArg ρ ε S) :
    sirSs ρ (-ρ * W (flowSArg ρ ε S)) = sirSs ρ S + ε := by
  have hpos : 0 < -ρ * W (flowSArg ρ ε S) := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hρ) hW_neg
  have hdiv : -(-ρ * W (flowSArg ρ ε S)) / ρ = W (flowSArg ρ ε S) := by field_simp [hρ.ne']
  have hss := (mul_exp_neg_div_eq_iff hρ hpos).mp (by rwa [hdiv] : _ = flowSArg ρ ε S)
  simp only [sirSs_apply]; linarith
private theorem lambertW_neg_of_ge_of_neg {x : ℝ} (hx1 : -Real.exp (-1) ≤ x) (hx2 : x < 0) :
    Real.lambertW x < 0 := by
  by_contra hnn; push Not at hnn
  linarith [mul_nonneg hnn (Real.exp_pos (Real.lambertW x)).le, Real.lambertW_mul_exp hx1]

/-- Identity $\Gamma_{2,0}^{\mathrm{SIR},S}(S, I) = (S, I)$ for $W_0$ on $0 < S \le \rho$. -/
theorem sirFlowS_lambertW_zero {ρ S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S) (hSρ : S ≤ ρ) :
    sirFlowS Real.lambertW ρ 0 (S, I) = (S, I) := by
  simp only [sirFlowS_apply, zero_add, exp_sub_div_eq hρ hS]
  rw [Real.lambertW_mul_exp_self (by rw [le_div_iff₀ hρ]; linarith)]
  ext <;> [field_simp [hρ.ne']; rfl]
/-- Identity $\Gamma_{2,0}^{\mathrm{SIR},S}(S, I) = (S, I)$ for $W_{-1}$ on $\rho \le S$. -/
theorem sirFlowS_lambertWNeg_zero {ρ S I : ℝ} (hρ : 0 < ρ) (hSρ : ρ ≤ S) :
    sirFlowS Real.lambertWNeg ρ 0 (S, I) = (S, I) := by
  simp only [sirFlowS_apply, zero_add, exp_sub_div_eq hρ (hρ.trans_le hSρ)]
  rw [Real.lambertWNeg_mul_exp_self (by rw [div_le_iff₀ hρ]; linarith)]
  ext <;> [field_simp [hρ.ne']; rfl]
/-- Canonical coordinate shift $s_S(\rho, \hat{S}) = s_S(\rho, S) + \varepsilon$ on $W_0$. -/
theorem sirSs_sirFlowS_lambertW {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirSs ρ (sirFlowS Real.lambertW ρ ε (S, I)).1 = sirSs ρ S + ε := by
  have hx1 := (neg_exp_neg_one_le_arg_iff hρ).mpr hdom
  exact sirSs_of_mul_exp hρ (lambertW_neg_of_ge_of_neg hx1 (exp_arg_neg hρ))
    (Real.lambertW_mul_exp hx1)
/-- Energy translation $H_{\mathrm{SIR}} \mapsto H_{\mathrm{SIR}} - \varepsilon$ on $W_0$. -/
theorem sirEnergy_sirFlowS_lambertW {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirEnergy ρ (sirFlowS Real.lambertW ρ ε (S, I)).1 (sirFlowS Real.lambertW ρ ε (S, I)).2 =
      sirEnergy ρ S I - ε := by
  simp only [sirEnergy_eq_sepInternalEnergy]
  exact sepInternalEnergy_of_canonicalShift_u (sirSs_sirFlowS_lambertW (I := I) hρ hdom) rfl
/-- Canonical coordinate shift $s_S(\rho, \hat{S}) = s_S(\rho, S) + \varepsilon$ on $W_{-1}$. -/
theorem sirSs_sirFlowS_lambertWNeg {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirSs ρ (sirFlowS Real.lambertWNeg ρ ε (S, I)).1 = sirSs ρ S + ε := by
  have hx1 := (neg_exp_neg_one_le_arg_iff hρ).mpr hdom
  have hx2 : flowSArg ρ ε S < 0 := exp_arg_neg hρ
  exact sirSs_of_mul_exp hρ (by linarith [Real.lambertWNeg_le_neg_one hx1 hx2])
    (Real.lambertWNeg_mul_exp hx1 hx2)
/-- Energy translation $H_{\mathrm{SIR}} \mapsto H_{\mathrm{SIR}} - \varepsilon$ on $W_{-1}$. -/
theorem sirEnergy_sirFlowS_lambertWNeg {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirEnergy ρ (sirFlowS Real.lambertWNeg ρ ε (S, I)).1
        (sirFlowS Real.lambertWNeg ρ ε (S, I)).2 = sirEnergy ρ S I - ε := by
  simp only [sirEnergy_eq_sepInternalEnergy]
  exact sepInternalEnergy_of_canonicalShift_u (sirSs_sirFlowS_lambertWNeg (I := I) hρ hdom) rfl

private theorem sirFlowS_comp_of_ss {W₁ W₂ : ℝ → ℝ} {ρ ε₁ ε₂ S I : ℝ}
    (hss : sirSs ρ (sirFlowS W₂ ρ ε₂ (S, I)).1 = sirSs ρ S + ε₂) :
    sirFlowS W₁ ρ ε₁ (sirFlowS W₂ ρ ε₂ (S, I)) = sirFlowS W₁ ρ (ε₁ + ε₂) (S, I) := by
  simp only [sirFlowS_apply]
  have heq : ε₁ + ρ * Real.log (-ρ * W₂ (flowSArg ρ ε₂ S)) -
      (-ρ * W₂ (flowSArg ρ ε₂ S)) = (ε₁ + ε₂) + ρ * Real.log S - S := by
    simp only [sirFlowS_apply, sirSs_apply] at hss
    linarith
  rw [heq]

/-- One-parameter composition law for $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $W_0$. -/
theorem sirFlowS_lambertW_add {ρ ε₁ ε₂ S I : ℝ} (hρ : 0 < ρ)
    (hdom₂ : ε₂ + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirFlowS Real.lambertW ρ ε₁ (sirFlowS Real.lambertW ρ ε₂ (S, I)) =
      sirFlowS Real.lambertW ρ (ε₁ + ε₂) (S, I) :=
  sirFlowS_comp_of_ss (sirSs_sirFlowS_lambertW hρ hdom₂)
/-- One-parameter composition law for $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $W_{-1}$. -/
theorem sirFlowS_lambertWNeg_add {ρ ε₁ ε₂ S I : ℝ} (hρ : 0 < ρ)
    (hdom₂ : ε₂ + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirFlowS Real.lambertWNeg ρ ε₁ (sirFlowS Real.lambertWNeg ρ ε₂ (S, I)) =
      sirFlowS Real.lambertWNeg ρ (ε₁ + ε₂) (S, I) :=
  sirFlowS_comp_of_ss (sirSs_sirFlowS_lambertWNeg hρ hdom₂)
/-- Inverse cancellation for $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $W_0$
($0 < S \le \rho$). -/
theorem sirFlowS_lambertW_neg_cancel {ρ ε S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S) (hSρ : S ≤ ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirFlowS Real.lambertW ρ (-ε) (sirFlowS Real.lambertW ρ ε (S, I)) = (S, I) := by
  rw [sirFlowS_lambertW_add hρ hdom, neg_add_cancel, sirFlowS_lambertW_zero hρ hS hSρ]
/-- Inverse cancellation for $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $W_{-1}$
($\rho \le S$). -/
theorem sirFlowS_lambertWNeg_neg_cancel {ρ ε S I : ℝ} (hρ : 0 < ρ) (hSρ : ρ ≤ S)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirFlowS Real.lambertWNeg ρ (-ε) (sirFlowS Real.lambertWNeg ρ ε (S, I)) = (S, I) := by
  rw [sirFlowS_lambertWNeg_add hρ hdom, neg_add_cancel, sirFlowS_lambertWNeg_zero hρ hSρ]

private theorem hasDerivAt_sirFlowS_of_branch {W : ℝ → ℝ} {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hW_der : HasDerivAt W
      (W (flowSArg ρ ε S) / (flowSArg ρ ε S * (1 + W (flowSArg ρ ε S)))) (flowSArg ρ ε S)) :
    HasDerivAt (fun e ↦ (sirFlowS W ρ e (S, I)).1) (sirZetaS ρ (sirFlowS W ρ ε (S, I)).1) ε := by
  set g : ℝ → ℝ := fun e ↦ flowSArg ρ e S
  have hlin : HasDerivAt (fun e ↦ (1 / ρ) * (e + ρ * Real.log S - S)) (1 / ρ) ε := by
    have h2 := ((hasDerivAt_id' ε).add_const (ρ * Real.log S - S)).const_mul (1 / ρ)
    rw [mul_one] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e ↦ by ring)
  have hg : HasDerivAt g (g ε * (1 / ρ)) ε :=
    (hlin.exp.const_mul (-(1 / ρ))).congr_deriv (by dsimp [g, flowSArg]; ring)
  have hcomp : HasDerivAt (fun e ↦ -ρ * W (g e))
      (-ρ * ((W (g ε) / (g ε * (1 + W (g ε)))) * (g ε * (1 / ρ)))) ε :=
    (hW_der.comp ε hg).const_mul (-ρ)
  refine hcomp.congr_deriv ?_
  change _ = sirZetaS ρ (-ρ * W (g ε))
  simp only [sirZetaS_apply, show ρ - -ρ * W (g ε) = ρ * (1 + W (g ε)) by ring]
  have hg_ne : g ε ≠ 0 := (exp_arg_neg hρ).ne
  field_simp [hρ.ne', hg_ne]

/-- Infinitesimal generator of $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $W_0$. -/
theorem hasDerivAt_sirFlowS_lambertW {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S < ρ * Real.log ρ - ρ) :
    HasDerivAt (fun e ↦ (sirFlowS Real.lambertW ρ e (S, I)).1)
      (sirZetaS ρ (sirFlowS Real.lambertW ρ ε (S, I)).1) ε :=
  hasDerivAt_sirFlowS_of_branch hρ
    (Real.hasDerivAt_lambertW_of_ne_zero ((neg_exp_neg_one_lt_arg_iff hρ).mpr hdom)
      (exp_arg_neg hρ).ne)
/-- Derivative $\zeta_S(\rho, S)$ at $\varepsilon = 0$ on $0 < S < \rho$ for $W_0$. -/
theorem hasDerivAt_sirFlowS_lambertW_zero {ρ S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S) (hSρ : S < ρ) :
    HasDerivAt (fun e ↦ (sirFlowS Real.lambertW ρ e (S, I)).1) (sirZetaS ρ S) 0 := by
  have h := hasDerivAt_sirFlowS_lambertW (ε := 0) (S := S) (I := I) hρ
    (by linarith [sub_mul_log_gt_self_of_ne hρ hS hSρ.ne])
  rwa [sirFlowS_lambertW_zero hρ hS hSρ.le] at h
/-- Infinitesimal generator of $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $W_{-1}$. -/
theorem hasDerivAt_sirFlowS_lambertWNeg {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S < ρ * Real.log ρ - ρ) :
    HasDerivAt (fun e ↦ (sirFlowS Real.lambertWNeg ρ e (S, I)).1)
      (sirZetaS ρ (sirFlowS Real.lambertWNeg ρ ε (S, I)).1) ε :=
  hasDerivAt_sirFlowS_of_branch hρ
    (Real.hasDerivAt_lambertWNeg_div ((neg_exp_neg_one_lt_arg_iff hρ).mpr hdom) (exp_arg_neg hρ))
/-- Derivative $\zeta_S(\rho, S)$ at $\varepsilon = 0$ on $\rho < S$ for $W_{-1}$. -/
theorem hasDerivAt_sirFlowS_lambertWNeg_zero {ρ S I : ℝ} (hρ : 0 < ρ) (hSρ : ρ < S) :
    HasDerivAt (fun e ↦ (sirFlowS Real.lambertWNeg ρ e (S, I)).1) (sirZetaS ρ S) 0 := by
  have h := hasDerivAt_sirFlowS_lambertWNeg (ε := 0) (S := S) (I := I) hρ
    (by linarith [sub_mul_log_gt_self_of_ne hρ (hρ.trans hSρ) hSρ.ne'])
  rwa [sirFlowS_lambertWNeg_zero hρ hSρ.le] at h

private theorem hasDerivAt_sirFlowS_x_of_branch {W : ℝ → ℝ} {ρ ε S : ℝ} (hρ : 0 < ρ) (hS : 0 < S)
    (hSρ : S ≠ ρ)
    (hW_der : HasDerivAt W
      (W (flowSArg ρ ε S) / (flowSArg ρ ε S * (1 + W (flowSArg ρ ε S)))) (flowSArg ρ ε S)) :
    HasDerivAt (fun x ↦ (sirFlowS W ρ ε (x, 0)).1)
      ((sirFs (sirFlowS W ρ ε (S, 0)).1 / sirFi ρ (sirFlowS W ρ ε (S, 0)).1) *
        (sirFi ρ S / sirFs S)) S := by
  set g : ℝ → ℝ := fun x ↦ flowSArg ρ ε x
  have harg : HasDerivAt (fun x ↦ (1 / ρ) * (ε + ρ * Real.log x - x))
      ((1 / ρ) * (ρ * S⁻¹ - 1)) S :=
    ((((Real.hasDerivAt_log hS.ne').const_mul ρ).const_add ε).sub (hasDerivAt_id' S)).const_mul
      (1 / ρ)
  have hg : HasDerivAt g (g S * ((1 / ρ) * (ρ * S⁻¹ - 1))) S :=
    (harg.exp.const_mul (-(1 / ρ))).congr_deriv (by dsimp [g, flowSArg]; ring)
  have hcomp : HasDerivAt (fun x ↦ -ρ * W (g x))
      (-ρ * ((W (g S) / (g S * (1 + W (g S)))) * (g S * ((1 / ρ) * (ρ * S⁻¹ - 1))))) S :=
    (hW_der.comp S hg).const_mul (-ρ)
  refine hcomp.congr_deriv ?_
  change _ = (sirFs (-ρ * W (g S)) / sirFi ρ (-ρ * W (g S))) * (sirFi ρ S / sirFs S)
  simp only [sirFs_apply, sirFi_apply, show -ρ * W (g S) - ρ = -(ρ * (1 + W (g S))) by ring]
  have hg_ne : g S ≠ 0 := (exp_arg_neg hρ).ne
  have hSρ' : S - ρ ≠ 0 := sub_ne_zero.mpr hSρ
  field_simp [hρ.ne', hS.ne', hSρ', hg_ne]
  ring

/-- Phase-plane solution invariance under $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on the $W_0$
branch (`0 < S < ρ`). -/
theorem isPhasePlaneSolAt_sirFlowS_lambertW {ρ ε S_hat : ℝ} {V : ℝ → ℝ} (hρ : 0 < ρ)
    (hS_hat : 0 < S_hat) (hSρ : S_hat ≠ ρ)
    (hdom : -ε + ρ * Real.log S_hat - S_hat < ρ * Real.log ρ - ρ)
    (hsol : IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ) V
      (sirFlowS Real.lambertW ρ (-ε) (S_hat, 0)).1) :
    IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ)
      (fun x ↦ V (sirFlowS Real.lambertW ρ (-ε) (x, 0)).1) S_hat := by
  have hx1 := (neg_exp_neg_one_lt_arg_iff hρ).mpr hdom
  have hW1 : 1 + Real.lambertW (flowSArg ρ (-ε) S_hat) ≠ 0 := by
    linarith [Real.lambertW_neg_one_lt hx1]
  have hψ := hasDerivAt_sirFlowS_x_of_branch hρ hS_hat hSρ
    (Real.hasDerivAt_lambertW_of_ne_zero hx1 (exp_arg_neg hρ).ne)
  have hfi_u : sirFi ρ (sirFlowS Real.lambertW ρ (-ε) (S_hat, 0)).1 ≠ 0 := by
    simp only [sirFi_apply, sirFlowS_apply]
    intro h0
    have hmul : -ρ * (1 + Real.lambertW (flowSArg ρ (-ε) S_hat)) = 0 := by
      dsimp only [flowSArg]; linarith
    exact hW1 ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hρ.ne'))
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV] at hsol ⊢
  exact isPhasePlaneSolAt_of_canonicalShift_u hsol hψ (neg_ne_zero.mpr hS_hat.ne') hfi_u
    one_ne_zero

/-- Phase-plane solution invariance under $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on the $W_{-1}$
branch (`ρ < S`). -/
theorem isPhasePlaneSolAt_sirFlowS_lambertWNeg {ρ ε S_hat : ℝ} {V : ℝ → ℝ} (hρ : 0 < ρ)
    (hS_hat : 0 < S_hat) (hSρ : S_hat ≠ ρ)
    (hdom : -ε + ρ * Real.log S_hat - S_hat < ρ * Real.log ρ - ρ)
    (hsol : IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ) V
      (sirFlowS Real.lambertWNeg ρ (-ε) (S_hat, 0)).1) :
    IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ)
      (fun x ↦ V (sirFlowS Real.lambertWNeg ρ (-ε) (x, 0)).1) S_hat := by
  have hx1 := (neg_exp_neg_one_lt_arg_iff hρ).mpr hdom
  have hx2 : flowSArg ρ (-ε) S_hat < 0 := exp_arg_neg hρ
  have hW1 : 1 + Real.lambertWNeg (flowSArg ρ (-ε) S_hat) ≠ 0 := by
    linarith [Real.lambertWNeg_lt_neg_one hx1 hx2]
  have hψ := hasDerivAt_sirFlowS_x_of_branch hρ hS_hat hSρ
    (Real.hasDerivAt_lambertWNeg_div hx1 hx2)
  have hfi_u : sirFi ρ (sirFlowS Real.lambertWNeg ρ (-ε) (S_hat, 0)).1 ≠ 0 := by
    simp only [sirFi_apply, sirFlowS_apply]
    intro h0
    have hmul : -ρ * (1 + Real.lambertWNeg (flowSArg ρ (-ε) S_hat)) = 0 := by
      dsimp only [flowSArg]; linarith
    exact hW1 ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hρ.ne'))
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV] at hsol ⊢
  exact isPhasePlaneSolAt_of_canonicalShift_u hsol hψ (neg_ne_zero.mpr hS_hat.ne') hfi_u
    one_ne_zero

/-- Domain breakdown past $S = \rho$: when $S - \rho \ln S - \varepsilon < \rho - \rho \ln \rho$,
no real $w$ solves $w e^w = x$. -/
theorem not_exists_mul_exp_sirFlowS_arg_of_lt {ρ ε S : ℝ} (hρ : 0 < ρ)
    (hlt : S - ρ * Real.log S - ε < ρ - ρ * Real.log ρ) :
    ¬ ∃ w : ℝ, w * Real.exp w = -(1 / ρ) * Real.exp ((1 / ρ) * (ε + ρ * Real.log S - S)) := by
  refine Real.not_exists_mul_exp_eq_of_lt ?_
  by_contra hge; push Not at hge; linarith [(neg_exp_neg_one_le_arg_iff hρ).mp hge]
/-- Identity property $\Gamma_{2,0}^{\mathrm{SIR},I}(S, I) = (S, I)$. -/
theorem sirFlowI_zero (p : ℝ × ℝ) : sirFlowI 0 p = p := by ext <;> simp
/-- Additive one-parameter group law for $\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}$. -/
theorem sirFlowI_add (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    sirFlowI (ε₁ + ε₂) p = sirFlowI ε₁ (sirFlowI ε₂ p) := by
  ext <;> simp [add_assoc, add_comm ε₁ ε₂]
/-- Infinitesimal generator $(0, 1) = Y_I^{\mathrm{SIR}}$ of
$\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}$. -/
theorem hasDerivAt_sirFlowI (ε S I : ℝ) :
    HasDerivAt (fun e ↦ sirFlowI e (S, I)) (sirGeneratorI (I + ε)) ε := by
  simp only [sirFlowI_apply, sirGeneratorI_apply, sirZetaI_apply]
  exact (hasDerivAt_const ε S).prodMk ((hasDerivAt_id ε).const_add I)
/-- Energy-raising translation $H_{\mathrm{SIR}} \mapsto H_{\mathrm{SIR}} + \varepsilon$ under
$\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}$. -/
theorem sirEnergy_sirFlowI (ρ ε S I : ℝ) :
    sirEnergy ρ (sirFlowI ε (S, I)).1 (sirFlowI ε (S, I)).2 = sirEnergy ρ S I + ε := by
  simp only [sirFlowI_apply, sirEnergy_apply]; ring
/-- Trajectory preservation under $\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}$ (`V ↦ V + ε`). -/
theorem isPhasePlaneSolAt_sirFlowI {ρ ε : ℝ} {V : ℝ → ℝ} {S : ℝ}
    (hsol : IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ) V S) (hIε : V S + ε ≠ 0) :
    IsPhasePlaneSolAt sirOmegaS (sirOmegaI ρ) (fun x ↦ V x + ε) S := by
  rcases isPhasePlaneSolAt_sirOmega_iff.mp hsol with ⟨hS, _, hV⟩
  exact isPhasePlaneSolAt_sirOmega_iff.mpr ⟨hS, hIε, hV.add_const ε⟩
/-- Physical positivity restriction $0 < I + \varepsilon \iff -I < \varepsilon$. -/
theorem sirFlowI_snd_pos_iff (ε S I : ℝ) : 0 < (sirFlowI ε (S, I)).2 ↔ -I < ε := by
  simp only [sirFlowI_apply]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 5. Epidemiological Observables $I_{\max}$, $S_{\min}$, and $S_{\max}$ -/

/-- Peak infected population $I_{\max}(\rho, H) = H - (\rho - \rho \ln \rho)$. -/
noncomputable def sirIMax (ρ H : ℝ) : ℝ := H - (ρ - ρ * Real.log ρ)
theorem sirIMax_def (ρ : ℝ) : sirIMax ρ = fun H ↦ H - (ρ - ρ * Real.log ρ) := by rfl
@[simp, grind =] theorem sirIMax_apply (ρ H : ℝ) :
    sirIMax ρ H = H - (ρ - ρ * Real.log ρ) := by rfl
/-- Minimum susceptible population $S_{\min}(\rho, H)$ at $I = 0$ via $W_0$. -/
noncomputable def sirSMin (ρ H : ℝ) : ℝ := -ρ * Real.lambertW (-(1 / ρ) * Real.exp (-H / ρ))
theorem sirSMin_def (ρ : ℝ) :
    sirSMin ρ = fun H ↦ -ρ * Real.lambertW (-(1 / ρ) * Real.exp (-H / ρ)) := by rfl
@[simp, grind =] theorem sirSMin_apply (ρ H : ℝ) :
    sirSMin ρ H = -ρ * Real.lambertW (-(1 / ρ) * Real.exp (-H / ρ)) := by rfl
/-- Maximum susceptible population $S_{\max}(\rho, H)$ at $I = 0$ via $W_{-1}$. -/
noncomputable def sirSMax (ρ H : ℝ) : ℝ := -ρ * Real.lambertWNeg (-(1 / ρ) * Real.exp (-H / ρ))
theorem sirSMax_def (ρ : ℝ) :
    sirSMax ρ = fun H ↦ -ρ * Real.lambertWNeg (-(1 / ρ) * Real.exp (-H / ρ)) := by rfl
@[simp, grind =] theorem sirSMax_apply (ρ H : ℝ) :
    sirSMax ρ H = -ρ * Real.lambertWNeg (-(1 / ρ) * Real.exp (-H / ρ)) := by rfl

/-- On $H_{\mathrm{SIR}}(\rho, S, I) = H$ ($\rho, S > 0$), $I \le I_{\max}(\rho, H)$. -/
theorem le_sirIMax_of_sirEnergy_eq {ρ S I H : ℝ} (hρ : 0 < ρ) (hS : 0 < S)
    (hH : sirEnergy ρ S I = H) : I ≤ sirIMax ρ H := by
  simp only [sirEnergy_apply] at hH; simp only [sirIMax_apply]
  linarith [sub_mul_log_ge_self hρ hS]
/-- On $H_{\mathrm{SIR}}(\rho, S, I) = H$, $I = I_{\max}(\rho, H) \iff S = \rho$. -/
theorem eq_sirIMax_iff_eq_rho {ρ S I H : ℝ} (hρ : 0 < ρ) (hS : 0 < S)
    (hH : sirEnergy ρ S I = H) : I = sirIMax ρ H ↔ S = ρ := by
  simp only [sirEnergy_apply] at hH; simp only [sirIMax_apply]
  have hiff := sub_mul_log_eq_self_iff hρ hS
  exact ⟨fun hI ↦ hiff.mp (by linarith), fun hSρ ↦ by linarith [hiff.mpr hSρ]⟩
/-- Lowering energy by $\varepsilon$ decreases $I_{\max}$ by $\varepsilon$. -/
theorem sirIMax_sub (ρ H ε : ℝ) : sirIMax ρ (H - ε) = sirIMax ρ H - ε := by
  simp only [sirIMax_apply]; ring
/-- Raising energy by $\varepsilon$ increases $I_{\max}$ by $\varepsilon$. -/
theorem sirIMax_add (ρ H ε : ℝ) : sirIMax ρ (H + ε) = sirIMax ρ H + ε := by
  simp only [sirIMax_apply]; ring
/-- Action of $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $I_{\max}$ ($W_0$ branch). -/
theorem sirIMax_sirFlowS_lambertW {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirIMax ρ (sirEnergy ρ (sirFlowS Real.lambertW ρ ε (S, I)).1
      (sirFlowS Real.lambertW ρ ε (S, I)).2) = sirIMax ρ (sirEnergy ρ S I) - ε := by
  rw [sirEnergy_sirFlowS_lambertW hρ hdom, sirIMax_sub ρ _ ε]
/-- Action of $\Gamma_{2,\varepsilon}^{\mathrm{SIR},S}$ on $I_{\max}$ ($W_{-1}$ branch). -/
theorem sirIMax_sirFlowS_lambertWNeg {ρ ε S I : ℝ} (hρ : 0 < ρ)
    (hdom : ε + ρ * Real.log S - S ≤ ρ * Real.log ρ - ρ) :
    sirIMax ρ (sirEnergy ρ (sirFlowS Real.lambertWNeg ρ ε (S, I)).1
      (sirFlowS Real.lambertWNeg ρ ε (S, I)).2) = sirIMax ρ (sirEnergy ρ S I) - ε := by
  rw [sirEnergy_sirFlowS_lambertWNeg hρ hdom, sirIMax_sub ρ _ ε]
/-- Action of $\Gamma_{2,\varepsilon}^{\mathrm{SIR},I}$ on $I_{\max}$. -/
theorem sirIMax_sirFlowI (ρ ε S I : ℝ) :
    sirIMax ρ (sirEnergy ρ (sirFlowI ε (S, I)).1 (sirFlowI ε (S, I)).2) =
      sirIMax ρ (sirEnergy ρ S I) + ε := by
  rw [sirEnergy_sirFlowI ρ ε S I, sirIMax_add ρ _ ε]

private theorem neg_div_eq_one_div_mul_neg (ρ H : ℝ) : -H / ρ = (1 / ρ) * (-H) := by ring
private theorem obs_arg_gt {ρ H : ℝ} (hρ : 0 < ρ) (hH : ρ - ρ * Real.log ρ < H) :
    -Real.exp (-1) < -(1 / ρ) * Real.exp (-H / ρ) := by
  rw [neg_div_eq_one_div_mul_neg]; exact (neg_exp_neg_one_lt_arg_iff hρ).mpr (by linarith)
private theorem obs_arg_ge_and_lt {ρ H₁ H₂ : ℝ} (hρ : 0 < ρ)
    (hH₁ : ρ - ρ * Real.log ρ ≤ H₁) (hH : H₁ < H₂) :
    -Real.exp (-1) ≤ -(1 / ρ) * Real.exp (-H₁ / ρ) ∧
      -(1 / ρ) * Real.exp (-H₁ / ρ) < -(1 / ρ) * Real.exp (-H₂ / ρ) :=
  ⟨by rw [neg_div_eq_one_div_mul_neg]; exact (neg_exp_neg_one_le_arg_iff hρ).mpr (by linarith),
    mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hρ))
      (neg_lt_zero.mpr (one_div_pos.mpr hρ))⟩

/-- Strict separation $0 < S_{\min}(\rho, H) < \rho < S_{\max}(\rho, H)$ for
$H > \rho - \rho \ln \rho$. -/
theorem sirSMin_pos_and_lt_rho_and_lt_sirSMax {ρ H : ℝ} (hρ : 0 < ρ)
    (hH : ρ - ρ * Real.log ρ < H) :
    0 < sirSMin ρ H ∧ sirSMin ρ H < ρ ∧ ρ < sirSMax ρ H := by
  simp only [sirSMin_apply, sirSMax_apply]
  have hx1 := obs_arg_gt hρ hH
  have hx2 : -(1 / ρ) * Real.exp (-H / ρ) < 0 := exp_arg_neg hρ
  have hW0_gt := Real.lambertW_neg_one_lt hx1
  have hW0_neg := lambertW_neg_of_ge_of_neg hx1.le hx2
  have hWm1_lt := Real.lambertWNeg_lt_neg_one hx1 hx2
  exact ⟨mul_pos_of_neg_of_neg (neg_lt_zero.mpr hρ) hW0_neg, by nlinarith, by nlinarith⟩
/-- At $I = 0$ ($S > 0$, $H > \rho - \rho \ln \rho$), $H_{\mathrm{SIR}}(\rho, S, 0) = H \iff
S = S_{\min}(\rho, H) \vee S = S_{\max}(\rho, H)$. -/
theorem sirEnergy_zero_eq_iff {ρ S H : ℝ} (hρ : 0 < ρ) (hH : ρ - ρ * Real.log ρ < H)
    (hS : 0 < S) : sirEnergy ρ S 0 = H ↔ S = sirSMin ρ H ∨ S = sirSMax ρ H := by
  have hx1 := obs_arg_gt hρ hH
  have hx2 : -(1 / ρ) * Real.exp (-H / ρ) < 0 := exp_arg_neg hρ
  have hE : sirEnergy ρ S 0 = H ↔ ρ * Real.log S - S = -H := by
    simp only [sirEnergy_apply, zero_add]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hE, ← mul_exp_neg_div_eq_iff hρ hS, ← neg_div_eq_one_div_mul_neg,
    Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hx1 hx2 (-S / ρ), sirSMin_apply, sirSMax_apply]
  have hm : ∀ b : ℝ, -S / ρ = b ↔ S = -ρ * b := fun b ↦
    ⟨fun h ↦ by rw [← h]; field_simp [hρ.ne'], fun h ↦ by rw [h]; field_simp [hρ.ne']⟩
  rw [hm, hm]
/-- On any physical state ($S > 0$, $I \ge 0$) with $H_{\mathrm{SIR}}(\rho, S, I) = H >
\rho - \rho \ln \rho$, we have $S_{\min}(\rho, H) \le S \le S_{\max}(\rho, H)$. -/
theorem sirSMin_le_and_le_sirSMax {ρ S I H : ℝ} (hρ : 0 < ρ) (hH : ρ - ρ * Real.log ρ < H)
    (hS : 0 < S) (hI : 0 ≤ I) (hE : sirEnergy ρ S I = H) :
    sirSMin ρ H ≤ S ∧ S ≤ sirSMax ρ H := by
  obtain ⟨_, hSMin_lt, hSMax_gt⟩ := sirSMin_pos_and_lt_rho_and_lt_sirSMax hρ hH
  have hx1 := obs_arg_gt hρ hH
  have hx2 : -(1 / ρ) * Real.exp (-H / ρ) < 0 := exp_arg_neg hρ
  have hw_le_x : (-S / ρ) * Real.exp (-S / ρ) ≤ -(1 / ρ) * Real.exp (-H / ρ) := by
    rw [neg_div_eq_one_div_mul_neg ρ H, mul_exp_neg_div_le_iff hρ hS]
    simp only [sirEnergy_apply] at hE; linarith
  rcases le_total S ρ with hSρ | hSρ
  · have hw : -1 ≤ -S / ρ := by rw [le_div_iff₀ hρ]; linarith
    have hW := (Real.le_lambertW_iff hx1.le hw).mpr hw_le_x
    rw [div_le_iff₀ hρ] at hW
    exact ⟨by rw [sirSMin_apply]; linarith, hSρ.trans hSMax_gt.le⟩
  · have hw : -S / ρ ≤ -1 := by rw [div_le_iff₀ hρ]; linarith
    have hW := Real.lambertWNeg_antiOn ⟨Real.neg_exp_neg_one_le_mul_exp _, hw_le_x.trans_lt hx2⟩
      ⟨hx1.le, hx2⟩ hw_le_x
    rw [Real.lambertWNeg_mul_exp_self hw, le_div_iff₀ hρ] at hW
    exact ⟨hSMin_lt.le.trans hSρ, by rw [sirSMax_apply]; linarith⟩
/-- Increasing internal energy $H_1 < H_2$ strictly decreases $S_{\min}(\rho, H)$. -/
theorem sirSMin_strictAnti_H {ρ H₁ H₂ : ℝ} (hρ : 0 < ρ)
    (hH₁ : ρ - ρ * Real.log ρ ≤ H₁) (hH : H₁ < H₂) : sirSMin ρ H₂ < sirSMin ρ H₁ := by
  obtain ⟨hx₁_ge, hx_lt⟩ := obs_arg_ge_and_lt hρ hH₁ hH
  have hW := Real.lambertW_strictMonoOn hx₁_ge (hx₁_ge.trans hx_lt.le) hx_lt
  simp only [sirSMin_apply]; nlinarith
/-- Increasing internal energy $H_1 < H_2$ strictly increases $S_{\max}(\rho, H)$. -/
theorem sirSMax_strictMono_H {ρ H₁ H₂ : ℝ} (hρ : 0 < ρ)
    (hH₁ : ρ - ρ * Real.log ρ ≤ H₁) (hH : H₁ < H₂) : sirSMax ρ H₁ < sirSMax ρ H₂ := by
  obtain ⟨hx₁_ge, hx_lt⟩ := obs_arg_ge_and_lt hρ hH₁ hH
  have hx₂_neg : -(1 / ρ) * Real.exp (-H₂ / ρ) < 0 := exp_arg_neg hρ
  have hW := Real.lambertWNeg_strictAntiOn ⟨hx₁_ge, hx_lt.trans hx₂_neg⟩
    ⟨hx₁_ge.trans hx_lt.le, hx₂_neg⟩ hx_lt
  simp only [sirSMax_apply]; nlinarith

/-! ### 6. Time-Domain Lifts $X_S^{\mathrm{SIR}}$, $X_I^{\mathrm{SIR}}$, and Sign Erratum -/

/-- Time-domain infinitesimal $\xi_S^{\mathrm{SIR}}$ for $X_S^{\mathrm{SIR}}$. -/
noncomputable def sirLiftS (ρ S₀ _ S I : ℝ) : ℝ :=
  -(∫ z in S₀..S, 1 / ((ρ - z) ^ 2 * (sirEnergy ρ S I - z + ρ * Real.log z)))
theorem sirLiftS_def (ρ S₀ : ℝ) : sirLiftS ρ S₀ = fun _ S I ↦
    -(∫ z in S₀..S, 1 / ((ρ - z) ^ 2 * (sirEnergy ρ S I - z + ρ * Real.log z))) := by rfl
@[simp, grind =] theorem sirLiftS_apply (ρ S₀ t S I : ℝ) : sirLiftS ρ S₀ t S I =
    -(∫ z in S₀..S, 1 / ((ρ - z) ^ 2 * (sirEnergy ρ S I - z + ρ * Real.log z))) := by rfl
/-- Verbatim printed time-domain infinitesimal $\xi_{I,\mathrm{printed}}^{\mathrm{SIR}}$ with an
extraneous outer minus sign. -/
noncomputable def sirLiftIPrinted (W : ℝ → ℝ) (ρ I₀ _ S I : ℝ) : ℝ :=
  -(∫ z in I₀..I,
    1 / (ρ * z ^ 2 * (1 + W (-(1 / ρ) * Real.exp ((1 / ρ) * (z - sirEnergy ρ S I))))))
theorem sirLiftIPrinted_def (W : ℝ → ℝ) (ρ I₀ : ℝ) : sirLiftIPrinted W ρ I₀ = fun _ S I ↦
    -(∫ z in I₀..I,
      1 / (ρ * z ^ 2 * (1 + W (-(1 / ρ) * Real.exp ((1 / ρ) * (z - sirEnergy ρ S I)))))) := by rfl
@[simp, grind =] theorem sirLiftIPrinted_apply (W : ℝ → ℝ) (ρ I₀ t S I : ℝ) :
    sirLiftIPrinted W ρ I₀ t S I = -(∫ z in I₀..I,
      1 / (ρ * z ^ 2 * (1 + W (-(1 / ρ) * Real.exp ((1 / ρ) * (z - sirEnergy ρ S I)))))) := by rfl
/-- Repaired time-domain infinitesimal $\xi_I^{\mathrm{SIR}}$ (without the outer minus sign). -/
noncomputable def sirLiftI (W : ℝ → ℝ) (ρ I₀ _ S I : ℝ) : ℝ :=
  ∫ z in I₀..I, 1 / (ρ * z ^ 2 * (1 + W (-(1 / ρ) * Real.exp ((1 / ρ) * (z - sirEnergy ρ S I)))))
theorem sirLiftI_def (W : ℝ → ℝ) (ρ I₀ : ℝ) : sirLiftI W ρ I₀ = fun _ S I ↦
    ∫ z in I₀..I,
      1 / (ρ * z ^ 2 * (1 + W (-(1 / ρ) * Real.exp ((1 / ρ) * (z - sirEnergy ρ S I))))) := by rfl
@[simp, grind =] theorem sirLiftI_apply (W : ℝ → ℝ) (ρ I₀ t S I : ℝ) :
    sirLiftI W ρ I₀ t S I = ∫ z in I₀..I,
      1 / (ρ * z ^ 2 * (1 + W (-(1 / ρ) * Real.exp ((1 / ρ) * (z - sirEnergy ρ S I))))) := by rfl

private theorem hasFDerivAt_parametric_inv_integral {D dD : ℝ → ℝ → ℝ} {u₀ u₁ c₁ : ℝ}
    {Uz Uc : Set ℝ} (hUz : IsOpen Uz) (hUc : IsOpen Uc) (hsub : uIcc u₀ u₁ ⊆ Uz) (hc₁ : c₁ ∈ Uc)
    (hD_ne : ∀ p ∈ Uz ×ˢ Uc, D p.1 p.2 ≠ 0)
    (hD : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Uz ×ˢ Uc))
    (hdD : ContinuousOn (fun p : ℝ × ℝ ↦ dD p.1 p.2) (Uz ×ˢ Uc))
    (hder : ∀ z ∈ Uz, ∀ c ∈ Uc, HasDerivAt (fun y ↦ D z y) (dD z c) c) :
    ∃ D₂ : ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ z in u₀..p.1, 1 / D z p.2)
      ((1 / D u₁ c₁) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u₁, c₁) := by
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / D p.1 p.2) (Uz ×ˢ Uc) :=
    continuousOn_const.div hD hD_ne
  have hgc : ContinuousOn (fun p : ℝ × ℝ ↦ -dD p.1 p.2 / (D p.1 p.2) ^ 2) (Uz ×ˢ Uc) :=
    hdD.neg.div (hD.pow 2) (fun p hp ↦ pow_ne_zero 2 (hD_ne p hp))
  have hswap : MapsTo Prod.swap (Uc ×ˢ uIcc u₀ u₁) (Uz ×ˢ Uc) := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
  have hF₁ : ContinuousOn (Function.uncurry fun c z ↦ 1 / D z c) (Uc ×ˢ uIcc u₀ u₁) :=
    hg.comp continuous_swap.continuousOn hswap
  have hF₂ : ∀ z ∈ uIcc u₀ u₁, DifferentiableOn ℝ (fun c ↦ 1 / D z c) Uc := fun z hz c hc ↦
    (hasDerivAt_one_div (hder z (hsub hz) c hc)
      (hD_ne (z, c) ⟨hsub hz, hc⟩)).differentiableAt.differentiableWithinAt
  have hbase : ContinuousOn (fun p : ℝ × ℝ ↦
      (-dD p.2 p.1 / (D p.2 p.1) ^ 2) • ContinuousLinearMap.id ℝ ℝ) (Uc ×ˢ uIcc u₀ u₁) :=
    (hgc.comp continuous_swap.continuousOn hswap).smul continuousOn_const
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ 1 / D p.2 y) p.1)
      (Uc ×ˢ uIcc u₀ u₁) := hbase.congr fun p hp ↦ by
    rw [(hasDerivAt_one_div (hder p.2 (hsub hp.2) p.1 hp.1)
      (hD_ne (p.2, p.1) ⟨hsub hp.2, hp.1⟩)).hasFDerivAt.fderiv]; ext; simp [mul_comm]
  exact ⟨_, hasFDerivAt_intervalIntegral_snd hUz hUc hsub hc₁ hg
    (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (hUc.mem_nhds hc₁) hF₁ hF₂
      hF₃).hasDerivAt⟩

/-- `sirLiftS` solves the lifting PDE (`IsLiftingSolutionAt`) for $Y_S^{\mathrm{SIR}}$. -/
theorem isLiftingSolutionAt_sirLiftS {ρ S₀ t S I : ℝ}
    (hz : ∀ z ∈ uIcc S₀ S, 0 < z ∧ z ≠ ρ ∧ 0 < sirEnergy ρ S I - z + ρ * Real.log z) :
    IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun x _ ↦ sirZetaS ρ x) (fun _ _ ↦ 0) (sirLiftS ρ S₀) t S I := by
  obtain ⟨hS_pos, hSρ, hI_expr⟩ := hz S right_mem_uIcc
  have hI_pos : 0 < I := by simp only [sirEnergy_apply] at hI_expr; linarith
  set H := sirEnergy ρ S I
  obtain ⟨zM, hzM_mem, hzM_max⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    (continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun z hz' ↦ (hz z hz').1.ne')))
  have hphi_lt : zM - ρ * Real.log zM < H := by linarith [(hz zM hzM_mem).2.2]
  set c₀ := (zM - ρ * Real.log zM + H) / 2
  set Uz : Set ℝ := (Ioi (0 : ℝ) ∩ {ρ}ᶜ) ∩ {z : ℝ | z - ρ * Real.log z < c₀}
  set Uc : Set ℝ := Ioi c₀
  have hUz : IsOpen Uz := (continuousOn_id.sub (continuousOn_const.mul
    (Real.continuousOn_log.mono fun _ (h : _ ∈ Ioi (0 : ℝ) ∩ {ρ}ᶜ) ↦
      h.1.ne'))).isOpen_inter_preimage (isOpen_Ioi.inter isOpen_compl_singleton) isOpen_Iio
  have hsub : uIcc S₀ S ⊆ Uz := fun z hz' ↦ by
    have hle : z - ρ * Real.log z ≤ zM - ρ * Real.log zM := hzM_max hz'
    exact ⟨⟨(hz z hz').1, (hz z hz').2.1⟩, show z - ρ * Real.log z < c₀ by dsimp [c₀]; linarith⟩
  have hc₁ : H ∈ Uc := show c₀ < H by dsimp [c₀]; linarith
  set D : ℝ → ℝ → ℝ := fun z c ↦ (ρ - z) ^ 2 * (c - z + ρ * Real.log z)
  have hD_ne : ∀ p ∈ Uz ×ˢ Uc, D p.1 p.2 ≠ 0 := by
    rintro ⟨z, c⟩ ⟨⟨⟨_, hzρ⟩, hzc₀⟩, hcc₀⟩
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (show z ≠ ρ from hzρ).symm))
      (by linarith [show z - ρ * Real.log z < c₀ from hzc₀, show c₀ < c from hcc₀])
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Uz ×ˢ Uc) :=
    ((continuous_const.sub continuous_fst).pow 2).continuousOn.mul
      ((continuous_snd.sub continuous_fst).continuousOn.add (continuousOn_const.mul
        (Real.continuousOn_log.comp continuous_fst.continuousOn fun _ hp ↦ hp.1.1.1.ne')))
  have hder : ∀ z ∈ Uz, ∀ c ∈ Uc, HasDerivAt (fun y ↦ D z y) ((ρ - z) ^ 2) c := fun z _ c _ ↦ by
    simpa [mul_one] using
      (((hasDerivAt_id' c).sub_const z).add_const (ρ * Real.log z)).const_mul ((ρ - z) ^ 2)
  obtain ⟨D₂, hFD⟩ := hasFDerivAt_parametric_inv_integral hUz isOpen_Ioi hsub hc₁ hD_ne hD_cont
    ((continuous_const.sub continuous_fst).pow 2).continuousOn hder
  have hFD_neg : HasFDerivAt (fun p : ℝ × ℝ ↦ -(∫ z in S₀..p.1, 1 / D z p.2))
      (-((1 / D S H) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (S, sepInternalEnergy (sirSs ρ) sirSi S I) := by
    rw [← sirEnergy_eq_sepInternalEnergy]; exact hFD.fun_neg
  have hL10 :
      (-((1 / D S H) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (1, 0) = -(1 / D S H) := by simp
  have hfS : HasDerivAt sirFs (-1) S := (hasDerivAt_id' S).fun_neg
  have hfI : HasDerivAt (sirFi ρ) 1 S := (hasDerivAt_id' S).sub_const ρ
  have hgS : HasDerivAt sirGs 1 I := hasDerivAt_id' I
  rw [sirOmegaS_eq_sepOmegaU, sirOmegaI_eq_sepOmegaV, sirZetaS_eq_sepZetaU]
  have hlift := isLiftingSolutionAt_sepGeneratorU_unit_h_of_comp
    (Φ := fun u c ↦ -(∫ z in S₀..u, 1 / D z c)) (g_v := sirGi) (t := t)
    hfS hfI hgS (neg_ne_zero.mpr hS_pos.ne') (sub_ne_zero.mpr hSρ) hI_pos.ne' hI_pos.ne'
    (hasDerivAt_sirSs hS_pos.ne') (hasDerivAt_sirSi hI_pos.ne') hFD_neg ?_
  · rwa [← sirEnergy_eq_sepInternalEnergy] at hlift
  · rw [hL10]; simp only [sepOmegaU_apply, sirFs_apply, sirGs_apply, sirFi_apply, D]
    rw [show H - S + ρ * Real.log S = I by simp only [H, sirEnergy_apply]; ring]
    field_simp [hI_pos.ne', sub_ne_zero.mpr hSρ.symm, sub_ne_zero.mpr hSρ]; ring

/-- $X_S^{\mathrm{SIR}} = \xi_S^{\mathrm{SIR}} \partial_t + Y_S^{\mathrm{SIR}}$ is a time-domain
Lie point symmetry (`IsTimeDomainSymmetryAt`). -/
theorem isTimeDomainSymmetryAt_sirLiftS {ρ S₀ t S I : ℝ}
    (hz : ∀ z ∈ uIcc S₀ S, 0 < z ∧ z ≠ ρ ∧ 0 < sirEnergy ρ S I - z + ρ * Real.log z) :
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI ρ) (sirLiftS ρ S₀)
      (fun _ x _ ↦ sirZetaS ρ x) (fun _ _ _ ↦ 0) t S I := by
  obtain ⟨hS_pos, hSρ, hI_expr⟩ := hz S right_mem_uIcc
  have hI_pos : 0 < I := by simp only [sirEnergy_apply] at hI_expr; linarith
  exact (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt
    (sirOmegaS_ne_zero hS_pos.ne' hI_pos.ne')
    (isPhasePlaneSymmetryAt_sirGeneratorS hSρ)).mpr (isLiftingSolutionAt_sirLiftS hz)

private theorem isLiftingSolutionAt_sirLiftI_of_branch {W : ℝ → ℝ} {ρ I₀ t S I : ℝ}
    (hρ : 0 < ρ) (hS : 0 < S) (hSρ : S ≠ ρ)
    (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I))
    (hW_cont : ContinuousOn W (Ioo (-Real.exp (-1)) 0))
    (hW_ne : ∀ x ∈ Ioo (-Real.exp (-1)) 0, 1 + W x ≠ 0)
    (hW_der : ∀ x ∈ Ioo (-Real.exp (-1)) 0, HasDerivAt W (W x / (x * (1 + W x))) x)
    (hW_at_S : W ((-S / ρ) * Real.exp (-S / ρ)) = -S / ρ) :
    IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftI W ρ I₀) t S I := by
  have hI_pos : 0 < I := (hz I right_mem_uIcc).1
  set H := sirEnergy ρ S I
  have hmin_pos : 0 < min I₀ I := (hz (min I₀ I) ⟨le_rfl, min_le_max⟩).1
  have hmax_lt : max I₀ I < sirIMax ρ H := (hz (max I₀ I) ⟨min_le_max, le_rfl⟩).2
  set b₀ := (max I₀ I + sirIMax ρ H) / 2
  set Uz : Set ℝ := Ioo 0 b₀
  set Uc : Set ℝ := Ioi (b₀ + (ρ - ρ * Real.log ρ))
  have hsub : uIcc I₀ I ⊆ Uz := fun z hz' ↦
    ⟨hmin_pos.trans_le hz'.1, hz'.2.trans_lt (by dsimp [b₀]; linarith)⟩
  have hc₁ : H ∈ Uc := by
    simp only [Uc, mem_Ioi, b₀]; simp only [sirIMax_apply] at hmax_lt ⊢; linarith
  set arg : ℝ → ℝ → ℝ := fun z c ↦ -(1 / ρ) * Real.exp ((1 / ρ) * (z - c))
  have harg_mem : ∀ p ∈ Uz ×ˢ Uc, arg p.1 p.2 ∈ Ioo (-Real.exp (-1)) 0 := by
    rintro ⟨z, c⟩ ⟨hzU, hcU⟩; simp only [Uz, Uc, mem_Ioo, mem_Ioi] at hzU hcU
    exact ⟨(neg_exp_neg_one_lt_arg_iff hρ).mpr (by linarith), exp_arg_neg hρ⟩
  have harg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ arg p.1 p.2) (Uz ×ˢ Uc) :=
    continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn
  set D : ℝ → ℝ → ℝ := fun z c ↦ ρ * z ^ 2 * (1 + W (arg z c))
  set dD : ℝ → ℝ → ℝ := fun z c ↦
    ρ * z ^ 2 * ((W (arg z c) / (arg z c * (1 + W (arg z c)))) * (arg z c * -(1 / ρ)))
  have hW_comp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W (arg p.1 p.2)) (Uz ×ˢ Uc) :=
    hW_cont.comp harg_cont harg_mem
  have hD_ne : ∀ p ∈ Uz ×ˢ Uc, D p.1 p.2 ≠ 0 := fun ⟨z, c⟩ hp ↦
    mul_ne_zero (mul_ne_zero hρ.ne' (pow_ne_zero 2 hp.1.1.ne')) (hW_ne _ (harg_mem (z, c) hp))
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1 p.2) (Uz ×ˢ Uc) :=
    (continuousOn_const.mul (continuous_fst.pow 2).continuousOn).mul
      (continuousOn_const.add hW_comp_cont)
  have hdD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dD p.1 p.2) (Uz ×ˢ Uc) :=
    (continuousOn_const.mul (continuous_fst.pow 2).continuousOn).mul
      ((hW_comp_cont.div (harg_cont.mul (continuousOn_const.add hW_comp_cont))
        (fun p hp ↦ mul_ne_zero (harg_mem p hp).2.ne (hW_ne _ (harg_mem p hp)))).mul
        (harg_cont.mul continuousOn_const))
  have hder : ∀ z ∈ Uz, ∀ c ∈ Uc, HasDerivAt (fun y ↦ D z y) (dD z c) c := fun z hzU c hcU ↦ by
    have hlin : HasDerivAt (fun y ↦ (1 / ρ) * (z - y)) (-(1 / ρ)) c := by
      simpa [zero_sub, mul_neg, mul_one] using
        ((hasDerivAt_const c z).fun_sub (hasDerivAt_id' c)).const_mul (1 / ρ)
    have harg_der : HasDerivAt (fun y ↦ arg z y) (arg z c * -(1 / ρ)) c :=
      (hlin.exp.const_mul (-(1 / ρ))).congr_deriv (by dsimp [arg]; ring)
    exact (((hW_der _ (harg_mem (z, c) ⟨hzU, hcU⟩)).comp c harg_der).const_add 1).const_mul
      (ρ * z ^ 2)
  obtain ⟨D₂, hFD⟩ := hasFDerivAt_parametric_inv_integral isOpen_Ioo isOpen_Ioi hsub hc₁ hD_ne
    hD_cont hdD_cont hder
  have hFD' : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ z in I₀..p.1, 1 / D z p.2)
      ((1 / D I H) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (I, sepInternalEnergy (sirSs ρ) sirSi S I) := by
    rw [← sirEnergy_eq_sepInternalEnergy]; exact hFD
  have hL10 :
      ((1 / D I H) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (1, 0) = 1 / D I H := by simp
  have hfS : HasDerivAt sirFs (-1) S := (hasDerivAt_id' S).fun_neg
  have hgS : HasDerivAt sirGs 1 I := hasDerivAt_id' I
  have hlift_sep := isLiftingSolutionAt_sepGeneratorV_unit_h_of_comp
    (Ψ := fun v c ↦ ∫ z in I₀..v, 1 / D z c) (f_v := sirFi ρ) (t := t)
    hfS hgS (neg_ne_zero.mpr hS.ne') hI_pos.ne' hI_pos.ne'
    (hasDerivAt_sirSs hS.ne') (hasDerivAt_sirSi hI_pos.ne') hFD' ?_
  · rw [← sirOmegaS_eq_sepOmegaU, ← sirOmegaI_eq_sepOmegaV, ← sirEnergy_eq_sepInternalEnergy]
      at hlift_sep
    rw [isLiftingSolutionAt_iff] at hlift_sep ⊢
    rcases hlift_sep with ⟨hωu_ne, dt_ξ, du_ξ, dv_ξ, du_ζu, dv_ζu, du_ωu, dv_ωu,
      h1, h2, h3, h4, h5, h6, h7, hsat⟩
    rw [← sirZetaI_eq_sepZetaV hI_pos.ne'] at hsat
    exact ⟨hωu_ne, dt_ξ, du_ξ, dv_ξ, du_ζu, dv_ζu, du_ωu, dv_ωu,
      h1, h2, h3, h4, h5, h6, h7, hsat⟩
  · rw [hL10]; simp only [sepOmegaV_apply, sirFi_apply, sirGi_apply, sirGs_apply, D]
    have harg_at : arg I H = (-S / ρ) * Real.exp (-S / ρ) := by
      dsimp [arg]
      rw [show I - H = ρ * Real.log S - S by simp only [H, sirEnergy_apply]; ring]
      exact exp_sub_div_eq hρ hS
    rw [harg_at, hW_at_S, show 1 + -S / ρ = (ρ - S) / ρ by field_simp [hρ.ne']; ring]
    field_simp [hρ.ne', hI_pos.ne', sub_ne_zero.mpr hSρ, sub_ne_zero.mpr hSρ.symm]; ring

private theorem isTimeDomainSymmetryAt_sirGeneratorI_iff {ξ : ℝ → ℝ → ℝ → ℝ} {ρ t S I : ℝ}
    (hS : S ≠ 0) (hI : I ≠ 0) :
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI ρ) ξ
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) t S I ↔
      IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ) (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) ξ t S I :=
  isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (sirOmegaS_ne_zero hS hI)
    (isPhasePlaneSymmetryAt_sirGeneratorI ρ S I)

/-- Repaired `sirLiftI` solves `IsLiftingSolutionAt` on $W_0$ ($0 < S < \rho$). -/
theorem isLiftingSolutionAt_sirLiftI_lambertW {ρ I₀ t S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S)
    (hSρ : S < ρ) (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftI Real.lambertW ρ I₀) t S I :=
  isLiftingSolutionAt_sirLiftI_of_branch hρ hS hSρ.ne hz
    (Real.continuousOn_lambertW.mono fun _ hx ↦ hx.1.le)
    (fun _ hx ↦ by linarith [Real.lambertW_neg_one_lt hx.1])
    (fun _ hx ↦ Real.hasDerivAt_lambertW_of_ne_zero hx.1 hx.2.ne)
    (Real.lambertW_mul_exp_self (by rw [le_div_iff₀ hρ]; linarith))
/-- Repaired $X_I^{\mathrm{SIR}}$ is a time-domain Lie symmetry on $W_0$ ($0 < S < \rho$). -/
theorem isTimeDomainSymmetryAt_sirLiftI_lambertW {ρ I₀ t S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S)
    (hSρ : S < ρ) (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI ρ) (sirLiftI Real.lambertW ρ I₀)
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) t S I :=
  (isTimeDomainSymmetryAt_sirGeneratorI_iff hS.ne' (hz I right_mem_uIcc).1.ne').mpr
    (isLiftingSolutionAt_sirLiftI_lambertW hρ hS hSρ hz)
/-- Repaired `sirLiftI` solves `IsLiftingSolutionAt` on $W_{-1}$ ($S > \rho$). -/
theorem isLiftingSolutionAt_sirLiftI_lambertWNeg {ρ I₀ t S I : ℝ} (hρ : 0 < ρ) (hSρ : ρ < S)
    (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftI Real.lambertWNeg ρ I₀) t S I :=
  isLiftingSolutionAt_sirLiftI_of_branch hρ (hρ.trans hSρ) hSρ.ne' hz
    (Real.continuousOn_lambertWNeg.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
    (fun _ hx ↦ by linarith [Real.lambertWNeg_lt_neg_one hx.1 hx.2])
    (fun _ hx ↦ Real.hasDerivAt_lambertWNeg_div hx.1 hx.2)
    (Real.lambertWNeg_mul_exp_self (by rw [div_le_iff₀ hρ]; linarith))
/-- Repaired $X_I^{\mathrm{SIR}}$ is a time-domain Lie symmetry on $W_{-1}$ ($S > \rho$). -/
theorem isTimeDomainSymmetryAt_sirLiftI_lambertWNeg {ρ I₀ t S I : ℝ} (hρ : 0 < ρ) (hSρ : ρ < S)
    (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI ρ) (sirLiftI Real.lambertWNeg ρ I₀)
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) t S I :=
  (isTimeDomainSymmetryAt_sirGeneratorI_iff (hρ.trans hSρ).ne' (hz I right_mem_uIcc).1.ne').mpr
    (isLiftingSolutionAt_sirLiftI_lambertWNeg hρ hSρ hz)
/-- Right-hand side of the lifting condition for $Y_I^{\mathrm{SIR}} = \partial_I$ is $-1 / I$. -/
theorem liftingRHS_sirGeneratorI {ρ S I : ℝ} (hS : S ≠ 0) (hI : I ≠ 0) :
    liftingRHS (sirOmegaS S I) (sirOmegaI ρ S I) 0 (sirZetaI I) 0 0 (-I) (-S) = -1 / I := by
  simp only [liftingRHS_apply, sirOmegaS_apply, sirOmegaI_apply, sirZetaI_apply]
  field_simp [hS, hI]; ring

private theorem not_isLiftingSolutionAt_neg_of_sirLiftI {W : ℝ → ℝ} {ρ I₀ t S I : ℝ}
    (hS : S ≠ 0) (hI : I ≠ 0)
    (hlift : IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftI W ρ I₀) t S I) :
    ¬ IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftIPrinted W ρ I₀) t S I := by
  intro hprinted; rw [isLiftingSolutionAt_iff] at hlift hprinted
  rcases hlift with ⟨_, dt₁, du₁, dv₁, dzu₁, dzv₁, dwu₁, dwv₁,
    hdt₁, hdu₁, hdv₁, hdzu₁, hdzv₁, hdwu₁, hdwv₁, hsat₁⟩
  rcases hprinted with ⟨_, dt₂, du₂, dv₂, dzu₂, dzv₂, dwu₂, dwv₂,
    hdt₂, hdu₂, hdv₂, hdzu₂, hdzv₂, hdwu₂, hdwv₂, hsat₂⟩
  have hdu_ωS : HasDerivAt (fun x ↦ sirOmegaS x I) (-I) S := by
    simpa using ((hasDerivAt_id' S).fun_neg).mul_const I
  have hdv_ωS : HasDerivAt (fun y ↦ sirOmegaS S y) (-S) I := by
    simpa using (hasDerivAt_id' I).const_mul (-S)
  rw [hdt₂.unique hdt₁.fun_neg, hdu₂.unique hdu₁.fun_neg, hdv₂.unique hdv₁.fun_neg,
    hdzu₂.unique (hasDerivAt_const S 0), hdzv₂.unique (hasDerivAt_const I 0),
    hdwu₂.unique hdu_ωS, hdwv₂.unique hdv_ωS] at hsat₂
  rw [hdzu₁.unique (hasDerivAt_const S 0), hdzv₁.unique (hasDerivAt_const I 0),
    hdwu₁.unique hdu_ωS, hdwv₁.unique hdv_ωS] at hsat₁
  rw [isLiftingJet_iff, liftingRHS_sirGeneratorI hS hI] at hsat₁ hsat₂
  exact div_ne_zero (by norm_num) hI (by linarith : -1 / I = 0)

/-- Sign erratum disproof on $W_0$: `sirLiftIPrinted` fails `IsLiftingSolutionAt`. -/
theorem not_isLiftingSolutionAt_sirLiftIPrinted_lambertW {ρ I₀ t S I : ℝ} (hρ : 0 < ρ) (hS : 0 < S)
    (hSρ : S < ρ) (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    ¬ IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftIPrinted Real.lambertW ρ I₀) t S I :=
  not_isLiftingSolutionAt_neg_of_sirLiftI hS.ne' (hz I right_mem_uIcc).1.ne'
    (isLiftingSolutionAt_sirLiftI_lambertW hρ hS hSρ hz)
/-- Sign erratum disproof on $W_0$: `sirLiftIPrinted` fails `IsTimeDomainSymmetryAt`. -/
theorem not_isTimeDomainSymmetryAt_sirLiftIPrinted_lambertW {ρ I₀ t S I : ℝ} (hρ : 0 < ρ)
    (hS : 0 < S) (hSρ : S < ρ) (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    ¬ IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI ρ) (sirLiftIPrinted Real.lambertW ρ I₀)
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) t S I :=
  mt (isTimeDomainSymmetryAt_sirGeneratorI_iff hS.ne' (hz I right_mem_uIcc).1.ne').mp
    (not_isLiftingSolutionAt_sirLiftIPrinted_lambertW hρ hS hSρ hz)
/-- Sign erratum disproof on $W_{-1}$: `sirLiftIPrinted` fails `IsLiftingSolutionAt`. -/
theorem not_isLiftingSolutionAt_sirLiftIPrinted_lambertWNeg {ρ I₀ t S I : ℝ} (hρ : 0 < ρ)
    (hSρ : ρ < S) (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    ¬ IsLiftingSolutionAt sirOmegaS (sirOmegaI ρ)
      (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) (sirLiftIPrinted Real.lambertWNeg ρ I₀) t S I :=
  not_isLiftingSolutionAt_neg_of_sirLiftI (hρ.trans hSρ).ne' (hz I right_mem_uIcc).1.ne'
    (isLiftingSolutionAt_sirLiftI_lambertWNeg hρ hSρ hz)
/-- Sign erratum disproof on $W_{-1}$: `sirLiftIPrinted` fails `IsTimeDomainSymmetryAt`. -/
theorem not_isTimeDomainSymmetryAt_sirLiftIPrinted_lambertWNeg {ρ I₀ t S I : ℝ} (hρ : 0 < ρ)
    (hSρ : ρ < S) (hz : ∀ z ∈ uIcc I₀ I, 0 < z ∧ z < sirIMax ρ (sirEnergy ρ S I)) :
    ¬ IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI ρ) (sirLiftIPrinted Real.lambertWNeg ρ I₀)
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) t S I :=
  mt (isTimeDomainSymmetryAt_sirGeneratorI_iff (hρ.trans hSρ).ne' (hz I right_mem_uIcc).1.ne').mp
    (not_isLiftingSolutionAt_sirLiftIPrinted_lambertWNeg hρ hSρ hz)

/-! ### 7. Figure 3 Concrete Witnesses ($\rho = 1$, $\varepsilon = 1/2$) and Non-Vacuity -/

/-- Concrete $\rho = 1$, $\varepsilon = 1/2$ phase-plane symmetry, flow, and singularity witnesses
on both Lambert-$W$ branches. -/
theorem fig3_phase_and_flow_witnesses :
    IsPhasePlaneSymmetryAt sirOmegaS (sirOmegaI 1) (fun x _ ↦ sirZetaS 1 x) (fun _ _ ↦ 0)
      (1 / 2) 1 ∧
    IsPhasePlaneSymmetryAt sirOmegaS (sirOmegaI 1) (fun x _ ↦ sirZetaS 1 x) (fun _ _ ↦ 0) 2 1 ∧
    IsPhasePlaneSymmetryAt sirOmegaS (sirOmegaI 1) (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y) 2 1 ∧
    sirEnergy 1 (sirFlowS Real.lambertW 1 (1 / 2) (1 / 8, 1)).1
      (sirFlowS Real.lambertW 1 (1 / 2) (1 / 8, 1)).2 = sirEnergy 1 (1 / 8) 1 - 1 / 2 ∧
    sirEnergy 1 (sirFlowS Real.lambertWNeg 1 (1 / 2) (4, 1)).1
      (sirFlowS Real.lambertWNeg 1 (1 / 2) (4, 1)).2 = sirEnergy 1 4 1 - 1 / 2 ∧
    (¬ ∃ w : ℝ, w * Real.exp w =
      -(1 / (1 : ℝ)) * Real.exp ((1 / (1 : ℝ)) * (1 / 2 + 1 * Real.log 2 - 2))) ∧
    sirEnergy 1 (sirFlowI (1 / 2) (2, 1)).1 (sirFlowI (1 / 2) (2, 1)).2 =
      sirEnergy 1 2 1 + 1 / 2 := by
  have hlog_half : Real.log (1 / 2 : ℝ) < -1 / 2 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hlog_half; linarith
  have hlog8 : Real.log (1 / 8 : ℝ) < -3 / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  exact ⟨isPhasePlaneSymmetryAt_sirGeneratorS (by norm_num),
    isPhasePlaneSymmetryAt_sirGeneratorS (by norm_num),
    isPhasePlaneSymmetryAt_sirGeneratorI 1 2 1,
    sirEnergy_sirFlowS_lambertW (by norm_num) (by rw [Real.log_one]; linarith),
    sirEnergy_sirFlowS_lambertWNeg (by norm_num) (by rw [Real.log_one]; linarith),
    not_exists_mul_exp_sirFlowS_arg_of_lt (by norm_num) (by rw [Real.log_one]; linarith),
    sirEnergy_sirFlowI 1 (1 / 2) 2 1⟩

/-- Concrete $\rho = 1$ time-domain lift and sign-erratum counterexample witnesses on both
branches with non-degenerate integration intervals ($S_0 \neq S$, $I_0 \neq I$). -/
theorem fig3_lift_and_erratum_witnesses :
    IsLiftingSolutionAt sirOmegaS (sirOmegaI 1) (fun x _ ↦ sirZetaS 1 x) (fun _ _ ↦ 0)
      (sirLiftS 1 (3 / 4)) 0 (1 / 2) 1 ∧
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI 1) (sirLiftS 1 (3 / 4))
      (fun _ x _ ↦ sirZetaS 1 x) (fun _ _ _ ↦ 0) 0 (1 / 2) 1 ∧
    IsLiftingSolutionAt sirOmegaS (sirOmegaI 1) (fun x _ ↦ sirZetaS 1 x) (fun _ _ ↦ 0)
      (sirLiftS 1 (5 / 2)) 0 2 1 ∧
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI 1) (sirLiftS 1 (5 / 2))
      (fun _ x _ ↦ sirZetaS 1 x) (fun _ _ _ ↦ 0) 0 2 1 ∧
    IsLiftingSolutionAt sirOmegaS (sirOmegaI 1) (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y)
      (sirLiftI Real.lambertW 1 (1 / 2)) 0 (1 / 2) 1 ∧
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI 1) (sirLiftI Real.lambertW 1 (1 / 2))
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) 0 (1 / 2) 1 ∧
    IsLiftingSolutionAt sirOmegaS (sirOmegaI 1) (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y)
      (sirLiftI Real.lambertWNeg 1 (1 / 2)) 0 2 1 ∧
    IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI 1) (sirLiftI Real.lambertWNeg 1 (1 / 2))
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) 0 2 1 ∧
    ¬ IsLiftingSolutionAt sirOmegaS (sirOmegaI 1) (fun _ _ ↦ 0) (fun _ y ↦ sirZetaI y)
      (sirLiftIPrinted Real.lambertWNeg 1 (1 / 2)) 0 2 1 ∧
    ¬ IsTimeDomainSymmetryAt sirOmegaS (sirOmegaI 1) (sirLiftIPrinted Real.lambertWNeg 1 (1 / 2))
      (fun _ _ _ ↦ 0) (fun _ _ y ↦ sirZetaI y) 0 2 1 := by
  have hzS {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (hab1 : a - b < 1) (hne : a < 1 ∨ 1 < b) :
      ∀ z ∈ uIcc a b, 0 < z ∧ z ≠ 1 ∧ 0 < sirEnergy 1 b 1 - z + 1 * Real.log z := fun z hz ↦ by
    rw [uIcc_of_ge hab] at hz
    refine ⟨by linarith [hz.1], by rcases hne with h | h <;> linarith [hz.1, hz.2], ?_⟩
    simp only [sirEnergy_apply]; linarith [hz.2, Real.log_le_log hb hz.1]
  have hzI {S : ℝ} (hS : 0 < S) (hne : S ≠ 1) :
      ∀ z ∈ uIcc (1 / 2 : ℝ) 1, 0 < z ∧ z < sirIMax 1 (sirEnergy 1 S 1) := fun z hz ↦ by
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hz
    simp only [sirIMax_apply, sirEnergy_apply]
    exact ⟨by linarith [hz.1],
      by linarith [hz.2, sub_mul_log_gt_self_of_ne (by norm_num : (0 : ℝ) < 1) hS hne]⟩
  have hzS0 := hzS (a := 3 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have hzS1 := hzS (a := 5 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num))
  have hzI0 := hzI (S := 1 / 2) (by norm_num) (by norm_num)
  have hzI1 := hzI (S := 2) (by norm_num) (by norm_num)
  exact ⟨isLiftingSolutionAt_sirLiftS hzS0, isTimeDomainSymmetryAt_sirLiftS hzS0,
    isLiftingSolutionAt_sirLiftS hzS1, isTimeDomainSymmetryAt_sirLiftS hzS1,
    isLiftingSolutionAt_sirLiftI_lambertW (by norm_num) (by norm_num) (by norm_num) hzI0,
    isTimeDomainSymmetryAt_sirLiftI_lambertW (by norm_num) (by norm_num) (by norm_num) hzI0,
    isLiftingSolutionAt_sirLiftI_lambertWNeg (by norm_num) (by norm_num) hzI1,
    isTimeDomainSymmetryAt_sirLiftI_lambertWNeg (by norm_num) (by norm_num) hzI1,
    not_isLiftingSolutionAt_sirLiftIPrinted_lambertWNeg (by norm_num) (by norm_num) hzI1,
    not_isTimeDomainSymmetryAt_sirLiftIPrinted_lambertWNeg (by norm_num) (by norm_num) hzI1⟩

end Papers.arxiv_2302_10053
