module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivangi Mittal, Yogesh M. Joshi, Sachin
   Shanbhag, "The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear",
   arXiv:2301.11131, https://arxiv.org/abs/2301.11131v1, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Single-Mode Giesekus Constitutive Model in Oscillatory Shear

Formalizes the single-mode Giesekus constitutive equation in homogeneous simple oscillatory shear
$\gamma(t) = \gamma_0 \sin(\omega t)$: $3 \times 3$ tensor formulation, componentwise ODEs,
$\sigma_{33}$ decoupling and periodic or transient analysis, harmonic-balance matrix splitting,
half-period flip symmetry, non-dimensionalization, exact UCM ($\alpha = 0$) periodic steady state,
normalized Lissajous coordinates, and discrete RMS ODE residual.

## Main declarations

- **Parameters & protocol**: `GiesekusParams`, `GiesekusParams.IsPhysical`,
  `GiesekusParams.IsZeroSolvent`, `GiesekusParams.benchmark`, `OscillatoryShear`,
  `OscillatoryShear.maosBenchmark`, `OscillatoryShear.laosBenchmark`, `OscillatoryShear.strain`,
  `OscillatoryShear.strain_div_strainAmp`, `OscillatoryShear.shearRate`,
  `OscillatoryShear.shearRate_div_max`, `OscillatoryShear.period`, `deborahNumber`,
  `weissenbergNumber`.
- **$3 \times 3$ tensor model**: `shearVelGrad`, `shearDeformRate`, `upperConvectedDeriv`,
  `shearStressMatrix`, `solventStress`, `totalStress`, `giesekusTensorResidual`,
  `normalStressDiff1`, `normalStressDiff2`, `giesekusTensorResidual_shearStressMatrix_eq_zero_iff`.
- **Componentwise ODEs, $\sigma_{33}$, splitting & symmetry**: `giesekusResidual11`,
  `giesekusResidual22`, `giesekusResidual33`, `giesekusResidual12`, `IsGiesekusShearSol`,
  `IsGiesekusReducedSol`, `isGiesekusShearSol_zero_s33_iff`, `s33_periodic_eq_zero_or_neg_div`,
  `s33_periodic_eq_zero`, `s33Exact`, `s33_exact_solution`, `s33_tendsto_zero`,
  `giesekusLinearMat`, `giesekusNonlinVec`, `giesekusForcingVec`,
  `giesekus_matrix_splitting_eq_zero_iff`, `IsGiesekusReducedSol.halfPeriodFlip`.
- **Non-dimensionalization, Lissajous & UCM steady state**: `dimShearRate`, `dimResidual11`,
  `dimResidual22`, `dimResidual12`, `nondimStress`,
  `isGiesekusReducedSol_iff_dimResiduals_eq_zero`, `storageModulus`, `lossModulus`,
  `saosShearStress`, `saosShearStress_lissajous_ellipse`, `ucmFirstNormalStress`,
  `ucmFirstNormalStressPrinted`, `ucm_periodic_solution`, `ucm_printed_eq_counterexample`.
- **Discrete RMS ODE residual**: `rmsResidual`, `rmsResidual_nonneg`, `rmsResidual_eq_zero_iff`.

## Source correspondence

Corresponds to `arXiv:2301.11131v1`: Eqs. `eq:totalStress`, `eq:tensor_form` (`totalStress`,
`giesekusTensorResidual`), Eqs. `eq:giesekus_eqn`, `eq:general_DE_form`, `eq: fnl`, `fex`
(`giesekusResidual*`, `s33_periodic_eq_zero_or_neg_div`, `s33_periodic_eq_zero`,
`giesekusLinearMat`, `giesekusNonlinVec`, `giesekusForcingVec`), Eq. `eq:dim_giesekus`
(`dimShearRate`, `dimResidual*`, `nondimStress`), Eqs. `eq:SAOS`, `eq:N1_ucm` and Section 3.1
(`GiesekusParams.benchmark`, `OscillatoryShear.maosBenchmark`, `OscillatoryShear.laosBenchmark`,
`OscillatoryShear.strain_div_strainAmp`, `OscillatoryShear.shearRate_div_max`, `saosShearStress`,
`saosShearStress_lissajous_ellipse`, `ucmFirstNormalStress`), and Eq. `eq:residual2`
(`rmsResidual`).

## Formalization notes

In Eq. `eq:N1_ucm` of `arXiv:2301.11131v1` (`giesekus.latex`, line 186), the $\cos(2\omega t)$
coefficient of $N_1^{\mathrm{SAOS}}(t)/\gamma_0^2$ is printed as $-G'(\omega) + G''(2\omega)/2$
instead of $-G'(\omega) + G'(2\omega)/2$ (cf. line 819). Here `ucmFirstNormalStress` gives the
repaired formula (`ucm_periodic_solution`), while `ucmFirstNormalStressPrinted` and
`ucm_printed_eq_counterexample` witness residual $-1/5 \ne 0$ at $t = 0$ for $G = \lambda =
\gamma_0 = \omega = 1$, $\alpha = \eta_s = 0$.
-/

public section

namespace Papers.arxiv_2301_11131
open Filter Matrix Topology

/-! ### 1. Model Parameters and Oscillatory Shear Protocol -/

/-- Parameters of the single-mode Giesekus constitutive model with Newtonian solvent. -/
@[ext] structure GiesekusParams where
  /-- Elastic modulus $G$. -/ modulus : ℝ
  /-- Polymer relaxation time $\lambda$. -/ relaxTime : ℝ
  /-- Mobility (anisotropy) parameter $\alpha$. -/ anisotropy : ℝ
  /-- Newtonian solvent viscosity $\eta_s$. -/ solventVisc : ℝ

namespace GiesekusParams
/-- Physical parameter regime: $G > 0$, $\lambda > 0$, $0 \le \alpha \le 1$, $\eta_s \ge 0$. -/
def IsPhysical (p : GiesekusParams) : Prop :=
  0 < p.modulus ∧ 0 < p.relaxTime ∧ 0 ≤ p.anisotropy ∧ p.anisotropy ≤ 1 ∧ 0 ≤ p.solventVisc
lemma isPhysical_iff (p : GiesekusParams) : p.IsPhysical ↔
    0 < p.modulus ∧ 0 < p.relaxTime ∧
      0 ≤ p.anisotropy ∧ p.anisotropy ≤ 1 ∧ 0 ≤ p.solventVisc := by rfl
/-- Condition that the Newtonian solvent viscosity vanishes ($\eta_s = 0$). -/
def IsZeroSolvent (p : GiesekusParams) : Prop := p.solventVisc = 0
@[simp] lemma isZeroSolvent_iff (p : GiesekusParams) :
    p.IsZeroSolvent ↔ p.solventVisc = 0 := by rfl
/-- Benchmark parameters $G = 1$, $\lambda = 1$, $\alpha = 3/10$, $\eta_s = 0$. -/
noncomputable def benchmark : GiesekusParams := ⟨1, 1, 3 / 10, 0⟩
@[simp] lemma benchmark_modulus : benchmark.modulus = 1 := by rfl
@[simp] lemma benchmark_relaxTime : benchmark.relaxTime = 1 := by rfl
@[simp] lemma benchmark_anisotropy : benchmark.anisotropy = 3 / 10 := by rfl
@[simp] lemma benchmark_solventVisc : benchmark.solventVisc = 0 := by rfl
/-- The benchmark parameter set lies in the physical regime. -/
theorem benchmark_isPhysical : benchmark.IsPhysical :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
/-- The benchmark parameter set has zero solvent viscosity. -/
theorem benchmark_isZeroSolvent : benchmark.IsZeroSolvent := by rfl
end GiesekusParams

/-- Sinusoidal oscillatory shear protocol $\gamma(t) = \gamma_0 \sin(\omega t)$. -/
@[ext] structure OscillatoryShear where
  /-- Shear strain amplitude $\gamma_0$. -/ strainAmp : ℝ
  /-- Angular oscillation frequency $\omega$. -/ angFreq : ℝ

namespace OscillatoryShear
/-- MAOS benchmark oscillatory shear protocol with $\gamma_0 = 1/10$ and $\omega = 1$. -/
noncomputable def maosBenchmark : OscillatoryShear := ⟨1 / 10, 1⟩
@[simp] lemma maosBenchmark_strainAmp : maosBenchmark.strainAmp = 1 / 10 := by rfl
@[simp] lemma maosBenchmark_angFreq : maosBenchmark.angFreq = 1 := by rfl
/-- LAOS benchmark oscillatory shear protocol with $\gamma_0 = 10$ and $\omega = 1$. -/
noncomputable def laosBenchmark : OscillatoryShear := ⟨10, 1⟩
@[simp] lemma laosBenchmark_strainAmp : laosBenchmark.strainAmp = 10 := by rfl
@[simp] lemma laosBenchmark_angFreq : laosBenchmark.angFreq = 1 := by rfl
/-- Imposed oscillatory shear strain $\gamma(t) = \gamma_0 \sin(\omega t)$. -/
noncomputable def strain (s : OscillatoryShear) (t : ℝ) : ℝ :=
  s.strainAmp * Real.sin (s.angFreq * t)
lemma strain_def (s : OscillatoryShear) (t : ℝ) :
    s.strain t = s.strainAmp * Real.sin (s.angFreq * t) := by rfl
@[simp] lemma strain_zero (s : OscillatoryShear) : s.strain 0 = 0 := by simp [strain_def s]
/-- Normalized shear strain $\gamma(t) / \gamma_0 = \sin(\omega t)$ when $\gamma_0 \ne 0$. -/
theorem strain_div_strainAmp {s : OscillatoryShear} (hγ : s.strainAmp ≠ 0) (t : ℝ) :
    s.strain t / s.strainAmp = Real.sin (s.angFreq * t) := by
  rw [strain_def, mul_div_right_comm, div_self hγ, one_mul]
/-- Imposed oscillatory shear rate $\dot{\gamma}(t) = \gamma_0 \omega \cos(\omega t)$. -/
noncomputable def shearRate (s : OscillatoryShear) (t : ℝ) : ℝ :=
  s.strainAmp * s.angFreq * Real.cos (s.angFreq * t)
lemma shearRate_def (s : OscillatoryShear) (t : ℝ) :
    s.shearRate t = s.strainAmp * s.angFreq * Real.cos (s.angFreq * t) := by rfl
@[simp] lemma shearRate_zero (s : OscillatoryShear) :
    s.shearRate 0 = s.strainAmp * s.angFreq := by simp [shearRate_def s]
/-- Normalized shear strain rate $\dot{\gamma}(t) / (\gamma_0 \omega) = \cos(\omega t)$ when
$\gamma_0 \ne 0$ and $\omega \ne 0$. -/
theorem shearRate_div_max {s : OscillatoryShear} (hγ : s.strainAmp ≠ 0) (hω : s.angFreq ≠ 0)
    (t : ℝ) : s.shearRate t / (s.strainAmp * s.angFreq) = Real.cos (s.angFreq * t) := by
  rw [shearRate_def, mul_div_right_comm, div_self (mul_ne_zero hγ hω), one_mul]
/-- The shear strain has derivative equal to the shear rate at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_strain (s : OscillatoryShear) (t : ℝ) :
    HasDerivAt s.strain (s.shearRate t) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ s.angFreq * x) s.angFreq t := by
    simpa using (hasDerivAt_id t).const_mul s.angFreq
  convert ((Real.hasDerivAt_sin (s.angFreq * t)).comp t hlin).const_mul s.strainAmp using 1
  · ext x; simp [strain_def]
  · rw [shearRate_def]; ring
/-- Pointwise time derivative of the oscillatory shear strain equals the shear rate. -/
@[simp] theorem deriv_strain (s : OscillatoryShear) (t : ℝ) : deriv s.strain t = s.shearRate t :=
  (s.hasDerivAt_strain t).deriv
/-- Fundamental oscillation period $T = 2\pi / \omega$. -/
noncomputable def period (s : OscillatoryShear) : ℝ := 2 * Real.pi / s.angFreq
lemma period_def (s : OscillatoryShear) : s.period = 2 * Real.pi / s.angFreq := by rfl
/-- Positivity of the fundamental oscillation period for $\omega > 0$. -/
lemma period_pos {s : OscillatoryShear} (hω : 0 < s.angFreq) : 0 < s.period := by
  rw [period_def]; positivity
/-- Identity $\omega T = 2\pi$ whenever $\omega \ne 0$. -/
lemma angFreq_mul_period {s : OscillatoryShear} (hω : s.angFreq ≠ 0) :
    s.angFreq * s.period = 2 * Real.pi := by rw [period_def]; field_simp [hω]
/-- The shear strain is $T$-periodic whenever $\omega \ne 0$. -/
theorem periodic_strain {s : OscillatoryShear} (hω : s.angFreq ≠ 0) :
    Function.Periodic s.strain s.period := fun t ↦ by
  rw [strain_def, strain_def, mul_add, angFreq_mul_period hω, Real.sin_add_two_pi]
/-- The shear rate is $T$-periodic whenever $\omega \ne 0$. -/
theorem periodic_shearRate {s : OscillatoryShear} (hω : s.angFreq ≠ 0) :
    Function.Periodic s.shearRate s.period := fun t ↦ by
  rw [shearRate_def, shearRate_def, mul_add, angFreq_mul_period hω, Real.cos_add_two_pi]
/-- Half-period anti-periodicity of the shear rate when $\omega \ne 0$. -/
theorem shearRate_add_half_period {s : OscillatoryShear} (hω : s.angFreq ≠ 0) (t : ℝ) :
    s.shearRate (t + s.period / 2) = -s.shearRate t := by
  rw [shearRate_def, shearRate_def]
  have harg : s.angFreq * (t + s.period / 2) = s.angFreq * t + Real.pi := by
    rw [period_def]; field_simp [hω]
  rw [harg, Real.cos_add_pi, mul_neg]
end OscillatoryShear

/-- Deborah number $\mathrm{De} = \lambda \omega$. -/
def deborahNumber (p : GiesekusParams) (s : OscillatoryShear) : ℝ := p.relaxTime * s.angFreq
lemma deborahNumber_def (p : GiesekusParams) (s : OscillatoryShear) :
    deborahNumber p s = p.relaxTime * s.angFreq := by rfl
/-- Weissenberg number $\mathrm{Wi} = \lambda \gamma_0 \omega$. -/
def weissenbergNumber (p : GiesekusParams) (s : OscillatoryShear) : ℝ :=
  p.relaxTime * s.strainAmp * s.angFreq
lemma weissenbergNumber_def (p : GiesekusParams) (s : OscillatoryShear) :
    weissenbergNumber p s = p.relaxTime * s.strainAmp * s.angFreq := by rfl
/-- Relation $\mathrm{Wi} = \gamma_0 \, \mathrm{De}$. -/
theorem weissenbergNumber_eq_strainAmp_mul_deborahNumber
    (p : GiesekusParams) (s : OscillatoryShear) :
    weissenbergNumber p s = s.strainAmp * deborahNumber p s := by
  rw [weissenbergNumber_def p s, deborahNumber_def p s]; ring

/-! ### 2. $3 \times 3$ Tensor Constitutive Equation and Componentwise Residuals -/

/-- Velocity gradient tensor $\nabla \bm{v}$ for homogeneous simple shear flow with entry $(1,0)$
equal to $\dot{\gamma}$ and $0$ elsewhere. -/
def shearVelGrad (gdot : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then gdot else 0
lemma shearVelGrad_apply (gdot : ℝ) (i j : Fin 3) :
    shearVelGrad gdot i j = if i = 1 ∧ j = 0 then gdot else 0 := by rfl
/-- Rate-of-deformation tensor $\dot{\bm{\gamma}} = \nabla \bm{v} + (\nabla \bm{v})^T$. -/
def shearDeformRate (gdot : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  shearVelGrad gdot + (shearVelGrad gdot)ᵀ
lemma shearDeformRate_def (gdot : ℝ) :
    shearDeformRate gdot = shearVelGrad gdot + (shearVelGrad gdot)ᵀ := by rfl
@[simp] lemma shearDeformRate_transpose (gdot : ℝ) :
    (shearDeformRate gdot)ᵀ = shearDeformRate gdot := by
  rw [shearDeformRate_def, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
/-- Homogeneous upper-convected time derivative $\partial_t \bm{\sigma} - L^T \bm{\sigma} -
\bm{\sigma} L$. -/
def upperConvectedDeriv (dσ σ L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dσ - Lᵀ * σ - σ * L
lemma upperConvectedDeriv_def (dσ σ L : Matrix (Fin 3) (Fin 3) ℝ) :
    upperConvectedDeriv dσ σ L = dσ - Lᵀ * σ - σ * L := by rfl

/-- Symmetric $3 \times 3$ stress tensor in simple shear flow with diagonal entries
$(\sigma_{11}, \sigma_{22}, \sigma_{33})$ and shear entry $\sigma_{12}$. -/
def shearStressMatrix (s11 s22 s33 s12 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => s11 | 1, 1 => s22 | 2, 2 => s33 | 0, 1 => s12 | 1, 0 => s12 | _, _ => 0
lemma shearStressMatrix_def (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => s11 | 1, 1 => s22 | 2, 2 => s33 | 0, 1 => s12 | 1, 0 => s12 | _, _ => 0 := by rfl
@[simp] lemma shearStressMatrix_00 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 0 0 = s11 := by rfl
@[simp] lemma shearStressMatrix_11 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 1 1 = s22 := by rfl
@[simp] lemma shearStressMatrix_22 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 2 2 = s33 := by rfl
@[simp] lemma shearStressMatrix_01 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 0 1 = s12 := by rfl
@[simp] lemma shearStressMatrix_10 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 1 0 = s12 := by rfl
@[simp] lemma shearStressMatrix_02 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 0 2 = 0 := by rfl
@[simp] lemma shearStressMatrix_20 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 2 0 = 0 := by rfl
@[simp] lemma shearStressMatrix_12 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 1 2 = 0 := by rfl
@[simp] lemma shearStressMatrix_21 (s11 s22 s33 s12 : ℝ) :
    shearStressMatrix s11 s22 s33 s12 2 1 = 0 := by rfl
@[simp] lemma shearStressMatrix_transpose (s11 s22 s33 s12 : ℝ) :
    (shearStressMatrix s11 s22 s33 s12)ᵀ = shearStressMatrix s11 s22 s33 s12 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Newtonian solvent stress tensor $\bm{\sigma}_s = \eta_s \dot{\bm{\gamma}}$. -/
def solventStress (p : GiesekusParams) (gdot : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.solventVisc • shearDeformRate gdot
lemma solventStress_def (p : GiesekusParams) (gdot : ℝ) :
    solventStress p gdot = p.solventVisc • shearDeformRate gdot := by rfl
/-- When $\eta_s = 0$, the Newtonian solvent stress tensor vanishes. -/
lemma solventStress_of_isZeroSolvent {p : GiesekusParams} (hp : p.IsZeroSolvent) (gdot : ℝ) :
    solventStress p gdot = 0 := by rw [solventStress_def, p.isZeroSolvent_iff.mp hp, zero_smul]
/-- Total extra stress tensor $\bm{\sigma} = \bm{\sigma}_p + \bm{\sigma}_s$. -/
def totalStress (p : GiesekusParams) (gdot : ℝ) (σp : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := σp + solventStress p gdot
lemma totalStress_def (p : GiesekusParams) (gdot : ℝ) (σp : Matrix (Fin 3) (Fin 3) ℝ) :
    totalStress p gdot σp = σp + solventStress p gdot := by rfl
/-- When $\eta_s = 0$, the total extra stress equals the polymer stress tensor. -/
theorem totalStress_of_isZeroSolvent {p : GiesekusParams} (hp : p.IsZeroSolvent)
    (gdot : ℝ) (σp : Matrix (Fin 3) (Fin 3) ℝ) : totalStress p gdot σp = σp := by
  rw [totalStress_def, solventStress_of_isZeroSolvent hp, add_zero]

/-- Residual of the $3 \times 3$ single-mode Giesekus tensor constitutive equation. -/
noncomputable def giesekusTensorResidual (p : GiesekusParams) (gdot : ℝ)
    (dσ σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.relaxTime⁻¹ • σ + upperConvectedDeriv dσ σ (shearVelGrad gdot) +
    (p.anisotropy / (p.relaxTime * p.modulus)) • (σ * σ) - p.modulus • shearDeformRate gdot
lemma giesekusTensorResidual_def (p : GiesekusParams) (gdot : ℝ)
    (dσ σ : Matrix (Fin 3) (Fin 3) ℝ) : giesekusTensorResidual p gdot dσ σ =
    p.relaxTime⁻¹ • σ + upperConvectedDeriv dσ σ (shearVelGrad gdot) +
      (p.anisotropy / (p.relaxTime * p.modulus)) • (σ * σ) -
      p.modulus • shearDeformRate gdot := by rfl

/-- First normal stress difference $N_1 = \sigma_{11} - \sigma_{22}$. -/
def normalStressDiff1 (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := σ 0 0 - σ 1 1
lemma normalStressDiff1_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    normalStressDiff1 σ = σ 0 0 - σ 1 1 := by rfl
@[simp] lemma normalStressDiff1_shearStressMatrix (s11 s22 s33 s12 : ℝ) :
    normalStressDiff1 (shearStressMatrix s11 s22 s33 s12) = s11 - s22 := by rfl
/-- Second normal stress difference $N_2 = \sigma_{22} - \sigma_{33}$. -/
def normalStressDiff2 (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := σ 1 1 - σ 2 2
lemma normalStressDiff2_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    normalStressDiff2 σ = σ 1 1 - σ 2 2 := by rfl
@[simp] lemma normalStressDiff2_shearStressMatrix (s11 s22 s33 s12 : ℝ) :
    normalStressDiff2 (shearStressMatrix s11 s22 s33 s12) = s22 - s33 := by rfl

/-- Componentwise $(1,1)$ residual of the Giesekus simple-shear ODE. -/
noncomputable def giesekusResidual11 (p : GiesekusParams) (gdot ds11 s11 s12 : ℝ) : ℝ :=
  ds11 + s11 / p.relaxTime +
    p.anisotropy / (p.relaxTime * p.modulus) * (s11 ^ 2 + s12 ^ 2) - 2 * gdot * s12
lemma giesekusResidual11_def (p : GiesekusParams) (gdot ds11 s11 s12 : ℝ) :
    giesekusResidual11 p gdot ds11 s11 s12 = ds11 + s11 / p.relaxTime +
      p.anisotropy / (p.relaxTime * p.modulus) * (s11 ^ 2 + s12 ^ 2) - 2 * gdot * s12 := by rfl
/-- Componentwise $(2,2)$ residual of the Giesekus simple-shear ODE. -/
noncomputable def giesekusResidual22 (p : GiesekusParams) (ds22 s22 s12 : ℝ) : ℝ :=
  ds22 + s22 / p.relaxTime + p.anisotropy / (p.relaxTime * p.modulus) * (s22 ^ 2 + s12 ^ 2)
lemma giesekusResidual22_def (p : GiesekusParams) (ds22 s22 s12 : ℝ) :
    giesekusResidual22 p ds22 s22 s12 = ds22 + s22 / p.relaxTime +
      p.anisotropy / (p.relaxTime * p.modulus) * (s22 ^ 2 + s12 ^ 2) := by rfl
/-- Componentwise $(3,3)$ residual of the decoupled $\sigma_{33}$ ODE. -/
noncomputable def giesekusResidual33 (p : GiesekusParams) (ds33 s33 : ℝ) : ℝ :=
  ds33 + s33 / p.relaxTime + p.anisotropy / (p.relaxTime * p.modulus) * s33 ^ 2
lemma giesekusResidual33_def (p : GiesekusParams) (ds33 s33 : ℝ) : giesekusResidual33 p ds33 s33 =
    ds33 + s33 / p.relaxTime + p.anisotropy / (p.relaxTime * p.modulus) * s33 ^ 2 := by rfl
/-- Componentwise $(1,2)$ shear-stress residual of the Giesekus simple-shear ODE. -/
noncomputable def giesekusResidual12 (p : GiesekusParams) (gdot ds12 s11 s22 s12 : ℝ) : ℝ :=
  ds12 + s12 / p.relaxTime +
    p.anisotropy / (p.relaxTime * p.modulus) * (s11 + s22) * s12 - s22 * gdot - p.modulus * gdot
lemma giesekusResidual12_def (p : GiesekusParams) (gdot ds12 s11 s22 s12 : ℝ) :
    giesekusResidual12 p gdot ds12 s11 s22 s12 = ds12 + s12 / p.relaxTime +
      p.anisotropy / (p.relaxTime * p.modulus) * (s11 + s22) * s12 -
      s22 * gdot - p.modulus * gdot := by rfl

section ShearStressMatrixEntries
variable (p : GiesekusParams) (gdot ds11 ds22 ds33 ds12 s11 s22 s33 s12 : ℝ)
private lemma tensorRes_apply (i j : Fin 3) :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) i j =
      p.relaxTime⁻¹ * shearStressMatrix s11 s22 s33 s12 i j +
        shearStressMatrix ds11 ds22 ds33 ds12 i j -
        ∑ k : Fin 3, shearVelGrad gdot k i * shearStressMatrix s11 s22 s33 s12 k j -
        ∑ k : Fin 3, shearStressMatrix s11 s22 s33 s12 i k * shearVelGrad gdot k j +
        p.anisotropy / (p.relaxTime * p.modulus) *
          ∑ k : Fin 3, shearStressMatrix s11 s22 s33 s12 i k *
            shearStressMatrix s11 s22 s33 s12 k j -
        p.modulus * (shearVelGrad gdot i j + shearVelGrad gdot j i) := by
  simp [giesekusTensorResidual_def, upperConvectedDeriv_def, shearDeformRate_def, Matrix.mul_apply]
  ring

/-- Entry $(0,0)$ of `giesekusTensorResidual` on symmetric shear stress. -/
theorem giesekusTensorResidual_shearStressMatrix_00 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 0 0 = giesekusResidual11 p gdot ds11 s11 s12 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply, giesekusResidual11_def,
    div_eq_mul_inv]; ring
/-- Entry $(1,1)$ of `giesekusTensorResidual` on symmetric shear stress. -/
theorem giesekusTensorResidual_shearStressMatrix_11 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 1 1 = giesekusResidual22 p ds22 s22 s12 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply, giesekusResidual22_def,
    div_eq_mul_inv]; ring
/-- Entry $(2,2)$ of `giesekusTensorResidual` on symmetric shear stress. -/
theorem giesekusTensorResidual_shearStressMatrix_22 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 2 2 = giesekusResidual33 p ds33 s33 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply, giesekusResidual33_def,
    div_eq_mul_inv]; ring
/-- Entry $(0,1)$ of `giesekusTensorResidual` on symmetric shear stress. -/
theorem giesekusTensorResidual_shearStressMatrix_01 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 0 1 = giesekusResidual12 p gdot ds12 s11 s22 s12 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply, giesekusResidual12_def,
    div_eq_mul_inv]; ring
/-- Entry $(1,0)$ of `giesekusTensorResidual` on symmetric shear stress. -/
theorem giesekusTensorResidual_shearStressMatrix_10 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 1 0 = giesekusResidual12 p gdot ds12 s11 s22 s12 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply, giesekusResidual12_def,
    div_eq_mul_inv]; ring
@[simp] lemma giesekusTensorResidual_shearStressMatrix_02 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 0 2 = 0 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply]
@[simp] lemma giesekusTensorResidual_shearStressMatrix_20 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 2 0 = 0 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply]
@[simp] lemma giesekusTensorResidual_shearStressMatrix_12 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 1 2 = 0 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply]
@[simp] lemma giesekusTensorResidual_shearStressMatrix_21 :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) 2 1 = 0 := by
  rw [tensorRes_apply]; simp [Fin.sum_univ_three, shearVelGrad_apply]
/-- Exact reduction of the $3 \times 3$ Giesekus tensor constitutive equation for symmetric
simple-shear stress tensors to the four scalar component ODE residuals. -/
theorem giesekusTensorResidual_shearStressMatrix_eq_zero_iff :
    giesekusTensorResidual p gdot (shearStressMatrix ds11 ds22 ds33 ds12)
      (shearStressMatrix s11 s22 s33 s12) = 0 ↔
      giesekusResidual11 p gdot ds11 s11 s12 = 0 ∧ giesekusResidual22 p ds22 s22 s12 = 0 ∧
      giesekusResidual33 p ds33 s33 = 0 ∧ giesekusResidual12 p gdot ds12 s11 s22 s12 = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h11, h22, h33, h12⟩ ↦ ?_⟩
  · rw [← giesekusTensorResidual_shearStressMatrix_00
      p gdot ds11 ds22 ds33 ds12 s11 s22 s33 s12, h]; rfl
  · rw [← giesekusTensorResidual_shearStressMatrix_11
      p gdot ds11 ds22 ds33 ds12 s11 s22 s33 s12, h]; rfl
  · rw [← giesekusTensorResidual_shearStressMatrix_22
      p gdot ds11 ds22 ds33 ds12 s11 s22 s33 s12, h]; rfl
  · rw [← giesekusTensorResidual_shearStressMatrix_01
      p gdot ds11 ds22 ds33 ds12 s11 s22 s33 s12, h]; rfl
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [giesekusTensorResidual_shearStressMatrix_00,
        giesekusTensorResidual_shearStressMatrix_01, giesekusTensorResidual_shearStressMatrix_10,
        giesekusTensorResidual_shearStressMatrix_11, giesekusTensorResidual_shearStressMatrix_22,
        h11, h22, h33, h12]
end ShearStressMatrixEntries

/-! ### 3. Solution Predicates, $\sigma_{33}$ Decoupling, Matrix Splitting, and Symmetry -/

/-- Globally differentiable four-component solution of the simple-shear Giesekus ODE system. -/
structure IsGiesekusShearSol (p : GiesekusParams) (gdot s11 s22 s33 s12 : ℝ → ℝ) : Prop where
  /-- Global differentiability of $\sigma_{11}$. -/ differentiable_s11 : Differentiable ℝ s11
  /-- Global differentiability of $\sigma_{22}$. -/ differentiable_s22 : Differentiable ℝ s22
  /-- Global differentiability of $\sigma_{33}$. -/ differentiable_s33 : Differentiable ℝ s33
  /-- Global differentiability of $\sigma_{12}$. -/ differentiable_s12 : Differentiable ℝ s12
  /-- Vanishing of $(1,1)$ residual. -/
  residual11_eq_zero : ∀ t, giesekusResidual11 p (gdot t) (deriv s11 t) (s11 t) (s12 t) = 0
  /-- Vanishing of $(2,2)$ residual. -/
  residual22_eq_zero : ∀ t, giesekusResidual22 p (deriv s22 t) (s22 t) (s12 t) = 0
  /-- Vanishing of $(3,3)$ residual. -/
  residual33_eq_zero : ∀ t, giesekusResidual33 p (deriv s33 t) (s33 t) = 0
  /-- Vanishing of $(1,2)$ residual. -/
  residual12_eq_zero : ∀ t, giesekusResidual12 p (gdot t) (deriv s12 t) (s11 t) (s22 t) (s12 t) = 0
lemma isGiesekusShearSol_iff (p : GiesekusParams) (gdot s11 s22 s33 s12 : ℝ → ℝ) :
    IsGiesekusShearSol p gdot s11 s22 s33 s12 ↔
      Differentiable ℝ s11 ∧ Differentiable ℝ s22 ∧ Differentiable ℝ s33 ∧ Differentiable ℝ s12 ∧
      (∀ t, giesekusResidual11 p (gdot t) (deriv s11 t) (s11 t) (s12 t) = 0) ∧
      (∀ t, giesekusResidual22 p (deriv s22 t) (s22 t) (s12 t) = 0) ∧
      (∀ t, giesekusResidual33 p (deriv s33 t) (s33 t) = 0) ∧
      (∀ t, giesekusResidual12 p (gdot t) (deriv s12 t) (s11 t) (s22 t) (s12 t) = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
/-- Globally differentiable three-component solution $(\sigma_{11}, \sigma_{22}, \sigma_{12})$
of the reduced Giesekus simple-shear ODE system ($\sigma_{33} \equiv 0$). -/
structure IsGiesekusReducedSol (p : GiesekusParams) (gdot s11 s22 s12 : ℝ → ℝ) : Prop where
  /-- Global differentiability of $\sigma_{11}$. -/ differentiable_s11 : Differentiable ℝ s11
  /-- Global differentiability of $\sigma_{22}$. -/ differentiable_s22 : Differentiable ℝ s22
  /-- Global differentiability of $\sigma_{12}$. -/ differentiable_s12 : Differentiable ℝ s12
  /-- Vanishing of $(1,1)$ residual. -/
  residual11_eq_zero : ∀ t, giesekusResidual11 p (gdot t) (deriv s11 t) (s11 t) (s12 t) = 0
  /-- Vanishing of $(2,2)$ residual. -/
  residual22_eq_zero : ∀ t, giesekusResidual22 p (deriv s22 t) (s22 t) (s12 t) = 0
  /-- Vanishing of $(1,2)$ residual. -/
  residual12_eq_zero : ∀ t, giesekusResidual12 p (gdot t) (deriv s12 t) (s11 t) (s22 t) (s12 t) = 0
lemma isGiesekusReducedSol_iff (p : GiesekusParams) (gdot s11 s22 s12 : ℝ → ℝ) :
    IsGiesekusReducedSol p gdot s11 s22 s12 ↔
      Differentiable ℝ s11 ∧ Differentiable ℝ s22 ∧ Differentiable ℝ s12 ∧
      (∀ t, giesekusResidual11 p (gdot t) (deriv s11 t) (s11 t) (s12 t) = 0) ∧
      (∀ t, giesekusResidual22 p (deriv s22 t) (s22 t) (s12 t) = 0) ∧
      (∀ t, giesekusResidual12 p (gdot t) (deriv s12 t) (s11 t) (s22 t) (s12 t) = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
private lemma IsGiesekusReducedSol.of_hasDerivAt {p : GiesekusParams}
    {gdot s11 s22 s12 ds11 ds22 ds12 : ℝ → ℝ}
    (hd11 : ∀ t, HasDerivAt s11 (ds11 t) t) (hd22 : ∀ t, HasDerivAt s22 (ds22 t) t)
    (hd12 : ∀ t, HasDerivAt s12 (ds12 t) t)
    (hr11 : ∀ t, giesekusResidual11 p (gdot t) (ds11 t) (s11 t) (s12 t) = 0)
    (hr22 : ∀ t, giesekusResidual22 p (ds22 t) (s22 t) (s12 t) = 0)
    (hr12 : ∀ t, giesekusResidual12 p (gdot t) (ds12 t) (s11 t) (s22 t) (s12 t) = 0) :
    IsGiesekusReducedSol p gdot s11 s22 s12 :=
  ⟨fun t ↦ (hd11 t).differentiableAt, fun t ↦ (hd22 t).differentiableAt,
    fun t ↦ (hd12 t).differentiableAt, fun t ↦ by rw [(hd11 t).deriv]; exact hr11 t,
    fun t ↦ by rw [(hd22 t).deriv]; exact hr22 t, fun t ↦ by rw [(hd12 t).deriv]; exact hr12 t⟩
/-- Equivalence between a four-component shear solution with $\sigma_{33} \equiv 0$ and a
three-component reduced solution. -/
theorem isGiesekusShearSol_zero_s33_iff (p : GiesekusParams) (gdot s11 s22 s12 : ℝ → ℝ) :
    IsGiesekusShearSol p gdot s11 s22 (fun _ ↦ 0) s12 ↔ IsGiesekusReducedSol p gdot s11 s22 s12 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.4, h.5, h.6, h.8⟩, fun h ↦
    ⟨h.1, h.2, differentiable_const 0, h.3, h.4, h.5,
      fun _ ↦ by simp [giesekusResidual33_def], h.6⟩⟩

/-- Any $T$-periodic ($T > 0$) globally differentiable solution of the decoupled $\sigma_{33}$ ODE
with $G > 0$ and $\lambda > 0$ is constant and equals either $0$ identically or (when
$\alpha \ne 0$) $-G / \alpha$ identically. -/
theorem s33_periodic_eq_zero_or_neg_div {p : GiesekusParams} {T : ℝ} {s33 : ℝ → ℝ}
    (hG : 0 < p.modulus) (hlam : 0 < p.relaxTime) (hT : 0 < T) (hper : Function.Periodic s33 T)
    (hdiff : Differentiable ℝ s33)
    (hode : ∀ t, giesekusResidual33 p (deriv s33 t) (s33 t) = 0) :
    (∀ t, s33 t = 0) ∨ (p.anisotropy ≠ 0 ∧ ∀ t, s33 t = -p.modulus / p.anisotropy) := by
  let Φ : ℝ → ℝ := fun t ↦
    s33 t ^ 2 / (2 * p.relaxTime) + p.anisotropy / (3 * p.relaxTime * p.modulus) * s33 t ^ 3
  have hΦ_deriv : ∀ t, HasDerivAt Φ (-(deriv s33 t ^ 2)) t := fun t ↦ by
    have hs := (hdiff t).hasDerivAt
    have hs2 : HasDerivAt (fun x ↦ s33 x ^ 2) (2 * s33 t * deriv s33 t) t := by
      convert hs.fun_mul hs using 1 <;> [ext x; skip] <;> ring
    have hs3 : HasDerivAt (fun x ↦ s33 x ^ 3) (3 * s33 t ^ 2 * deriv s33 t) t := by
      convert hs2.fun_mul hs using 1 <;> [ext x; skip] <;> ring
    refine ((hs2.div_const (2 * p.relaxTime)).add
      (hs3.const_mul (p.anisotropy / (3 * p.relaxTime * p.modulus)))).congr_deriv ?_
    have hres := hode t; rw [giesekusResidual33_def] at hres
    have hGne := hG.ne'; have hlamne := hlam.ne'
    have hsub : s33 t / p.relaxTime + p.anisotropy / (p.relaxTime * p.modulus) * s33 t ^ 2 =
        -deriv s33 t := by linarith
    calc 2 * s33 t * deriv s33 t / (2 * p.relaxTime) +
          p.anisotropy / (3 * p.relaxTime * p.modulus) * (3 * s33 t ^ 2 * deriv s33 t)
        = (s33 t / p.relaxTime + p.anisotropy / (p.relaxTime * p.modulus) * s33 t ^ 2) *
            deriv s33 t := by field_simp [hGne, hlamne]
      _ = -(deriv s33 t ^ 2) := by rw [hsub]; ring
  have hanti : Antitone Φ := antitone_of_deriv_nonpos (fun t ↦ (hΦ_deriv t).differentiableAt)
    fun t ↦ by rw [(hΦ_deriv t).deriv]; linarith [sq_nonneg (deriv s33 t)]
  have hΦ_per : Function.Periodic Φ T := fun t ↦ by dsimp only [Φ]; rw [hper t]
  have hΦ_le : ∀ {a b : ℝ}, a ≤ b → Φ b = Φ a := fun {a b} hab ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / T)
    have hbn : b ≤ a + n * T := by linarith [(div_le_iff₀ hT).mp hn]
    linarith [hanti hab, hanti hbn, hΦ_per.nat_mul n a]
  have hΦ_const : Φ = fun _ ↦ Φ 0 := funext fun t ↦
    (le_total 0 t).elim (fun h ↦ hΦ_le h) (fun h ↦ (hΦ_le h).symm)
  have hd_zero : ∀ t, deriv s33 t = 0 := fun t ↦ by
    have hd := (hΦ_deriv t).deriv; rw [hΦ_const, deriv_const] at hd
    exact sq_eq_zero_iff.mp (by linarith)
  have hconst := is_const_of_deriv_eq_zero hdiff hd_zero
  have h0 := hode 0; rw [giesekusResidual33_def, hd_zero 0, zero_add] at h0
  have hmul : s33 0 * (p.modulus + p.anisotropy * s33 0) = 0 := by
    have hGne := hG.ne'; have hlamne := hlam.ne'
    calc s33 0 * (p.modulus + p.anisotropy * s33 0)
        = (s33 0 / p.relaxTime + p.anisotropy / (p.relaxTime * p.modulus) * s33 0 ^ 2) *
            (p.relaxTime * p.modulus) := by field_simp [hGne, hlamne]
      _ = 0 := by rw [h0, zero_mul]
  rcases mul_eq_zero.mp hmul with hc0 | hlin
  · exact Or.inl fun t ↦ (hconst t 0).trans hc0
  · have hα : p.anisotropy ≠ 0 := fun hα ↦ by simp [hα, hG.ne'] at hlin
    exact Or.inr ⟨hα, fun t ↦ by rw [hconst t 0, eq_div_iff hα]; linarith⟩

/-- Any $T$-periodic ($T > 0$) globally differentiable solution of the decoupled $\sigma_{33}$ ODE
with $G > 0$, $\lambda > 0$, and positive initial mobility $G + \alpha \sigma_{33}(0) > 0$ vanishes
identically. -/
theorem s33_periodic_eq_zero {p : GiesekusParams} {T : ℝ} {s33 : ℝ → ℝ}
    (hG : 0 < p.modulus) (hlam : 0 < p.relaxTime) (hT : 0 < T) (hper : Function.Periodic s33 T)
    (hdiff : Differentiable ℝ s33)
    (hode : ∀ t, giesekusResidual33 p (deriv s33 t) (s33 t) = 0)
    (hpos : 0 < p.modulus + p.anisotropy * s33 0) : ∀ t, s33 t = 0 := by
  rcases s33_periodic_eq_zero_or_neg_div hG hlam hT hper hdiff hode with h0 | ⟨hα, hc⟩
  · exact h0
  · exfalso; refine hpos.ne' ?_; rw [hc 0, mul_div_cancel₀ _ hα]; ring

/-- Explicit Bernoulli solution of the decoupled $\sigma_{33}$ ODE with initial value $y_0$:
$y(t) = y_0 e^{-t/\lambda} / (1 + \frac{\alpha y_0}{G}(1 - e^{-t/\lambda}))$. -/
noncomputable def s33Exact (p : GiesekusParams) (y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (-(t / p.relaxTime)) /
    (1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(t / p.relaxTime))))
lemma s33Exact_def (p : GiesekusParams) (y₀ t : ℝ) :
    s33Exact p y₀ t = y₀ * Real.exp (-(t / p.relaxTime)) /
      (1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(t / p.relaxTime)))) := by rfl
@[simp] lemma s33Exact_zero (p : GiesekusParams) (y₀ : ℝ) : s33Exact p y₀ 0 = y₀ := by
  simp [s33Exact_def p]
/-- For $y_0 \ge 0$, $G > 0$, $\lambda > 0$, and $\alpha \ge 0$, `s33Exact p y₀` solves the
$\sigma_{33}$ ODE on $[0, \infty)$ with `s33Exact p y₀ 0 = y₀`. -/
theorem s33_exact_solution {p : GiesekusParams} {y₀ : ℝ}
    (hG : 0 < p.modulus) (hlam : 0 < p.relaxTime) (hα : 0 ≤ p.anisotropy) (hy₀ : 0 ≤ y₀) :
    s33Exact p y₀ 0 = y₀ ∧ ∀ t, 0 ≤ t → HasDerivAt (s33Exact p y₀)
      (-(s33Exact p y₀ t / p.relaxTime +
        p.anisotropy / (p.relaxTime * p.modulus) * s33Exact p y₀ t ^ 2)) t := by
  refine ⟨s33Exact_zero p y₀, fun t ht ↦ ?_⟩
  have hexp_le : Real.exp (-(t / p.relaxTime)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [div_nonneg ht hlam.le]
  have hden_pos :
      0 < 1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(t / p.relaxTime))) := by
    have h1 : 0 ≤ p.anisotropy * y₀ / p.modulus := div_nonneg (mul_nonneg hα hy₀) hG.le
    linarith [mul_nonneg h1 (sub_nonneg.mpr hexp_le)]
  have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (-(x / p.relaxTime)))
      (Real.exp (-(t / p.relaxTime)) * (-p.relaxTime⁻¹)) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x / p.relaxTime)) (-p.relaxTime⁻¹) t := by
      convert (hasDerivAt_id t).neg.div_const p.relaxTime using 1
      · ext x; simp [neg_div]
      · simp [neg_div, one_div]
    exact (Real.hasDerivAt_exp (-(t / p.relaxTime))).comp t hlin
  have hden : HasDerivAt
      (fun x ↦ 1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(x / p.relaxTime))))
      (p.anisotropy * y₀ / p.modulus * (-(Real.exp (-(t / p.relaxTime)) * (-p.relaxTime⁻¹)))) t :=
    by simpa using ((hexp_deriv.const_sub 1).const_mul (p.anisotropy * y₀ / p.modulus)).const_add 1
  have hq := (hexp_deriv.const_mul y₀).fun_div hden hden_pos.ne'
  have hfun : (fun x ↦ y₀ * Real.exp (-(x / p.relaxTime)) /
        (1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(x / p.relaxTime))))) =
      s33Exact p y₀ := by ext x; rw [s33Exact_def]
  rw [hfun] at hq; refine hq.congr_deriv ?_; rw [s33Exact_def]
  have hGne := hG.ne'; have hlamne := hlam.ne'; have hden_ne := hden_pos.ne'
  field_simp [hGne, hlamne, hden_ne]; ring
/-- For $y_0 \ge 0$, $G > 0$, $\lambda > 0$, and $\alpha \ge 0$, `s33Exact p y₀` tends to $0$ as
$t \to \infty$. -/
theorem s33_tendsto_zero {p : GiesekusParams} {y₀ : ℝ}
    (hG : 0 < p.modulus) (hlam : 0 < p.relaxTime) (hα : 0 ≤ p.anisotropy) (hy₀ : 0 ≤ y₀) :
    Tendsto (s33Exact p y₀) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun t ↦ Real.exp (-(t / p.relaxTime))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / p.relaxTime) atTop atTop := by
      simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hlam)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hden := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul
    (p.anisotropy * y₀ / p.modulus)).const_add 1
  have hlim_ne : 1 + p.anisotropy * y₀ / p.modulus * (1 - (0 : ℝ)) ≠ 0 := by
    have h1 : 0 ≤ p.anisotropy * y₀ / p.modulus := div_nonneg (mul_nonneg hα hy₀) hG.le; linarith
  have hquot : Tendsto (fun t ↦ y₀ * Real.exp (-(t / p.relaxTime)) /
      (1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(t / p.relaxTime)))))
      atTop (𝓝 ((y₀ * 0) / (1 + p.anisotropy * y₀ / p.modulus * (1 - 0)))) :=
    (hexp0.const_mul y₀).div hden hlim_ne
  have hfun : (fun t ↦ y₀ * Real.exp (-(t / p.relaxTime)) /
      (1 + p.anisotropy * y₀ / p.modulus * (1 - Real.exp (-(t / p.relaxTime))))) =
      s33Exact p y₀ := by ext t; rw [s33Exact_def]
  rw [hfun] at hquot; simpa only [zero_div, mul_zero] using hquot

/-- Linear relaxation matrix $\bm{K} = \lambda^{-1} \bm{I}_3$ in the harmonic-balance splitting. -/
noncomputable def giesekusLinearMat (p : GiesekusParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.relaxTime⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
lemma giesekusLinearMat_def (p : GiesekusParams) :
    giesekusLinearMat p = p.relaxTime⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Quadratic nonlinear vector $\bm{f}_{\mathrm{nl}}(\bm{y})$ for
$\bm{y} = [\sigma_{11}, \sigma_{22}, \sigma_{12}]^T$. -/
noncomputable def giesekusNonlinVec (p : GiesekusParams) (y : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => p.anisotropy / (p.relaxTime * p.modulus) * (y 0 ^ 2 + y 2 ^ 2)
  | 1 => p.anisotropy / (p.relaxTime * p.modulus) * (y 1 ^ 2 + y 2 ^ 2)
  | 2 => p.anisotropy / (p.relaxTime * p.modulus) * ((y 0 + y 1) * y 2)
@[simp] lemma giesekusNonlinVec_0 (p : GiesekusParams) (y : Fin 3 → ℝ) :
    giesekusNonlinVec p y 0 =
      p.anisotropy / (p.relaxTime * p.modulus) * (y 0 ^ 2 + y 2 ^ 2) := by rfl
@[simp] lemma giesekusNonlinVec_1 (p : GiesekusParams) (y : Fin 3 → ℝ) :
    giesekusNonlinVec p y 1 =
      p.anisotropy / (p.relaxTime * p.modulus) * (y 1 ^ 2 + y 2 ^ 2) := by rfl
@[simp] lemma giesekusNonlinVec_2 (p : GiesekusParams) (y : Fin 3 → ℝ) : giesekusNonlinVec p y 2 =
    p.anisotropy / (p.relaxTime * p.modulus) * ((y 0 + y 1) * y 2) := by rfl
/-- External oscillatory forcing vector $\bm{f}_{\mathrm{ex}}(\bm{y}, \dot{\gamma})$ for
$\bm{y} = [\sigma_{11}, \sigma_{22}, \sigma_{12}]^T$. -/
def giesekusForcingVec (p : GiesekusParams) (gdot : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => gdot * (2 * y 2) | 1 => 0 | 2 => gdot * (p.modulus + y 1)
@[simp] lemma giesekusForcingVec_0 (p : GiesekusParams) (gdot : ℝ) (y : Fin 3 → ℝ) :
    giesekusForcingVec p gdot y 0 = gdot * (2 * y 2) := by rfl
@[simp] lemma giesekusForcingVec_1 (p : GiesekusParams) (gdot : ℝ) (y : Fin 3 → ℝ) :
    giesekusForcingVec p gdot y 1 = 0 := by rfl
@[simp] lemma giesekusForcingVec_2 (p : GiesekusParams) (gdot : ℝ) (y : Fin 3 → ℝ) :
    giesekusForcingVec p gdot y 2 = gdot * (p.modulus + y 1) := by rfl
/-- Exact equivalence between the vector ODE splitting
$\dot{\bm{y}} + \bm{K}\bm{y} + \bm{f}_{\mathrm{nl}}(\bm{y}) - \bm{f}_{\mathrm{ex}}(\bm{y},
\dot{\gamma}) = \bm{0}$ and vanishing of the three reduced scalar Giesekus residuals. -/
theorem giesekus_matrix_splitting_eq_zero_iff (p : GiesekusParams) (gdot : ℝ) (dy y : Fin 3 → ℝ) :
    dy + giesekusLinearMat p *ᵥ y + giesekusNonlinVec p y - giesekusForcingVec p gdot y = 0 ↔
      giesekusResidual11 p gdot (dy 0) (y 0) (y 2) = 0 ∧
      giesekusResidual22 p (dy 1) (y 1) (y 2) = 0 ∧
      giesekusResidual12 p gdot (dy 2) (y 0) (y 1) (y 2) = 0 := by
  have hcomp :
      (dy + giesekusLinearMat p *ᵥ y + giesekusNonlinVec p y - giesekusForcingVec p gdot y) 0 =
        giesekusResidual11 p gdot (dy 0) (y 0) (y 2) ∧
      (dy + giesekusLinearMat p *ᵥ y + giesekusNonlinVec p y - giesekusForcingVec p gdot y) 1 =
        giesekusResidual22 p (dy 1) (y 1) (y 2) ∧
      (dy + giesekusLinearMat p *ᵥ y + giesekusNonlinVec p y - giesekusForcingVec p gdot y) 2 =
        giesekusResidual12 p gdot (dy 2) (y 0) (y 1) (y 2) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp [giesekusLinearMat_def, Matrix.smul_mulVec, giesekusResidual11_def,
        giesekusResidual22_def, giesekusResidual12_def, div_eq_mul_inv]; ring
  refine ⟨fun h ↦ ⟨by rw [← hcomp.1, h]; rfl, by rw [← hcomp.2.1, h]; rfl,
      by rw [← hcomp.2.2, h]; rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext i; fin_cases i
  · simpa [hcomp.1] using h0
  · simpa [hcomp.2.1] using h1
  · simpa [hcomp.2.2] using h2

/-- Half-period flip symmetry of the reduced Giesekus ODE system under sinusoidal shear:
shifting time by $T/2$ and negating $\sigma_{12}$ maps any solution to another solution. -/
theorem IsGiesekusReducedSol.halfPeriodFlip
    {p : GiesekusParams} {s : OscillatoryShear} {s11 s22 s12 : ℝ → ℝ}
    (hω : s.angFreq ≠ 0) (hsol : IsGiesekusReducedSol p s.shearRate s11 s22 s12) :
    IsGiesekusReducedSol p s.shearRate
      (fun t ↦ s11 (t + s.period / 2)) (fun t ↦ s22 (t + s.period / 2))
      (fun t ↦ -s12 (t + s.period / 2)) := by
  let c : ℝ := s.period / 2
  have hshift : ∀ (f : ℝ → ℝ), Differentiable ℝ f →
      ∀ t, HasDerivAt (fun x ↦ f (x + c)) (deriv f (t + c)) t := fun f hf t ↦ by
    convert (hf (t + c)).hasDerivAt.comp t ((hasDerivAt_id t).add_const c) using 1
    · ext x; simp
    · simp
  refine IsGiesekusReducedSol.of_hasDerivAt
    (ds11 := fun t ↦ deriv s11 (t + c)) (ds22 := fun t ↦ deriv s22 (t + c))
    (ds12 := fun t ↦ -deriv s12 (t + c))
    (hshift s11 hsol.differentiable_s11) (hshift s22 hsol.differentiable_s22)
    (fun t ↦ (hshift s12 hsol.differentiable_s12 t).fun_neg) ?_ ?_ ?_
  · intro t; have hg : s.shearRate t = -s.shearRate (t + c) := by
      rw [s.shearRate_add_half_period hω t, neg_neg]
    have hr := hsol.residual11_eq_zero (t + c)
    rw [giesekusResidual11_def] at hr ⊢; rw [hg]; dsimp only [c] at hr ⊢
    linarith [show (-s12 (t + s.period / 2)) ^ 2 = s12 (t + s.period / 2) ^ 2 by ring]
  · intro t; have hr := hsol.residual22_eq_zero (t + c)
    rw [giesekusResidual22_def] at hr ⊢; dsimp only [c] at hr ⊢
    linarith [show (-s12 (t + s.period / 2)) ^ 2 = s12 (t + s.period / 2) ^ 2 by ring]
  · intro t; have hg : s.shearRate t = -s.shearRate (t + c) := by
      rw [s.shearRate_add_half_period hω t, neg_neg]
    have hr := hsol.residual12_eq_zero (t + c)
    rw [giesekusResidual12_def] at hr ⊢; rw [hg]; dsimp only [c] at hr ⊢
    rw [← neg_zero, ← hr]; ring

/-! ### 4. Non-Dimensionalization and Exact UCM Periodic Steady State -/

/-- Dimensionless oscillatory shear rate $\tilde{\dot{\gamma}}(\tilde{t}) = \cos(\mathrm{De}\,
\tilde{t})$. -/
noncomputable def dimShearRate (De tTilde : ℝ) : ℝ := Real.cos (De * tTilde)
lemma dimShearRate_def (De tTilde : ℝ) : dimShearRate De tTilde = Real.cos (De * tTilde) := by rfl
/-- Dimensionless $(1,1)$ residual $r_{11}(\tilde{t})$ of the Giesekus ODE system. -/
def dimResidual11 (α Wi gdotTilde ds11 s11 s12 : ℝ) : ℝ :=
  ds11 + s11 + α * Wi * (s11 ^ 2 + s12 ^ 2) - 2 * gdotTilde * s12 * Wi
lemma dimResidual11_def (α Wi gdotTilde ds11 s11 s12 : ℝ) :
    dimResidual11 α Wi gdotTilde ds11 s11 s12 =
      ds11 + s11 + α * Wi * (s11 ^ 2 + s12 ^ 2) - 2 * gdotTilde * s12 * Wi := by rfl
/-- Dimensionless $(2,2)$ residual $r_{22}(\tilde{t})$ of the Giesekus ODE system. -/
def dimResidual22 (α Wi ds22 s22 s12 : ℝ) : ℝ := ds22 + s22 + α * Wi * (s22 ^ 2 + s12 ^ 2)
lemma dimResidual22_def (α Wi ds22 s22 s12 : ℝ) :
    dimResidual22 α Wi ds22 s22 s12 = ds22 + s22 + α * Wi * (s22 ^ 2 + s12 ^ 2) := by rfl
/-- Dimensionless $(1,2)$ residual $r_{12}(\tilde{t})$ of the Giesekus ODE system. -/
def dimResidual12 (α Wi gdotTilde ds12 s11 s22 s12 : ℝ) : ℝ :=
  ds12 + s12 + α * Wi * (s11 + s22) * s12 - gdotTilde - gdotTilde * s22 * Wi
lemma dimResidual12_def (α Wi gdotTilde ds12 s11 s22 s12 : ℝ) :
    dimResidual12 α Wi gdotTilde ds12 s11 s22 s12 =
      ds12 + s12 + α * Wi * (s11 + s22) * s12 - gdotTilde - gdotTilde * s22 * Wi := by rfl
/-- Non-dimensional stress component
$\tilde{\sigma}(\tilde{t}) = \sigma(\lambda \tilde{t}) / (G \, \mathrm{Wi})$. -/
noncomputable def nondimStress (p : GiesekusParams) (s : OscillatoryShear)
    (σ : ℝ → ℝ) (tTilde : ℝ) : ℝ :=
  σ (p.relaxTime * tTilde) / (p.modulus * weissenbergNumber p s)
lemma nondimStress_def (p : GiesekusParams) (s : OscillatoryShear) (σ : ℝ → ℝ) (tTilde : ℝ) :
    nondimStress p s σ tTilde =
      σ (p.relaxTime * tTilde) / (p.modulus * weissenbergNumber p s) := by rfl
private lemma differentiable_nondimStress_iff {p : GiesekusParams} {s : OscillatoryShear}
    {σ : ℝ → ℝ} (hG : p.modulus ≠ 0) (hlam : p.relaxTime ≠ 0)
    (hγ : s.strainAmp ≠ 0) (hω : s.angFreq ≠ 0) :
    Differentiable ℝ (nondimStress p s σ) ↔ Differentiable ℝ σ := by
  have hWi : weissenbergNumber p s ≠ 0 := by
    rw [weissenbergNumber_def]; exact mul_ne_zero (mul_ne_zero hlam hγ) hω
  have hS : p.modulus * weissenbergNumber p s ≠ 0 := mul_ne_zero hG hWi
  refine ⟨fun hnd t ↦ ?_, fun hσ tTilde ↦ ?_⟩
  · convert (((hnd (p.relaxTime⁻¹ * t)).comp t ((differentiableAt_id).const_mul
      p.relaxTime⁻¹)).mul_const (p.modulus * weissenbergNumber p s)) using 1
    ext x; simp [nondimStress_def, mul_inv_cancel_left₀ hlam, div_mul_cancel₀ _ hS]
  · convert (((hσ (p.relaxTime * tTilde)).comp tTilde (differentiableAt_id.const_mul
      p.relaxTime)).mul_const (p.modulus * weissenbergNumber p s)⁻¹) using 1
    ext x; simp [nondimStress_def, div_eq_mul_inv]
private lemma deriv_nondimStress {p : GiesekusParams} {s : OscillatoryShear}
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (tTilde : ℝ) :
    deriv (nondimStress p s σ) tTilde =
      deriv σ (p.relaxTime * tTilde) * p.relaxTime / (p.modulus * weissenbergNumber p s) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ p.relaxTime * x) p.relaxTime tTilde := by
    simpa using (hasDerivAt_id tTilde).const_mul p.relaxTime
  have hcomp' : HasDerivAt (nondimStress p s σ)
      (deriv σ (p.relaxTime * tTilde) * p.relaxTime / (p.modulus * weissenbergNumber p s))
      tTilde := by
    convert ((hσ (p.relaxTime * tTilde)).hasDerivAt.comp tTilde hlin).mul_const
      (p.modulus * weissenbergNumber p s)⁻¹ using 1
    · ext x; simp [nondimStress_def, div_eq_mul_inv]
    · rw [div_eq_mul_inv]
  exact hcomp'.deriv
private lemma dimResidual11_eq_scaled {p : GiesekusParams} {s : OscillatoryShear}
    {s11 s12 : ℝ → ℝ} (hG : p.modulus ≠ 0) (hlam : p.relaxTime ≠ 0)
    (hγ : s.strainAmp ≠ 0) (hω : s.angFreq ≠ 0) (hd11 : Differentiable ℝ s11) (tTilde : ℝ) :
    dimResidual11 p.anisotropy (weissenbergNumber p s)
      (dimShearRate (deborahNumber p s) tTilde) (deriv (nondimStress p s s11) tTilde)
      (nondimStress p s s11 tTilde) (nondimStress p s s12 tTilde) =
      p.relaxTime / (p.modulus * weissenbergNumber p s) *
        giesekusResidual11 p (s.shearRate (p.relaxTime * tTilde))
          (deriv s11 (p.relaxTime * tTilde)) (s11 (p.relaxTime * tTilde))
          (s12 (p.relaxTime * tTilde)) := by
  have hcos : Real.cos (s.angFreq * (p.relaxTime * tTilde)) =
      Real.cos (deborahNumber p s * tTilde) := by rw [deborahNumber_def]; ring_nf
  rw [dimResidual11_def, giesekusResidual11_def, dimShearRate_def,
    OscillatoryShear.shearRate_def, hcos, deriv_nondimStress hd11, nondimStress_def,
    nondimStress_def, weissenbergNumber_def]; field_simp [hG, hlam, hγ, hω]
private lemma dimResidual22_eq_scaled {p : GiesekusParams} {s : OscillatoryShear}
    {s22 s12 : ℝ → ℝ} (hG : p.modulus ≠ 0) (hlam : p.relaxTime ≠ 0)
    (hγ : s.strainAmp ≠ 0) (hω : s.angFreq ≠ 0) (hd22 : Differentiable ℝ s22) (tTilde : ℝ) :
    dimResidual22 p.anisotropy (weissenbergNumber p s)
      (deriv (nondimStress p s s22) tTilde) (nondimStress p s s22 tTilde)
      (nondimStress p s s12 tTilde) =
      p.relaxTime / (p.modulus * weissenbergNumber p s) *
        giesekusResidual22 p (deriv s22 (p.relaxTime * tTilde))
          (s22 (p.relaxTime * tTilde)) (s12 (p.relaxTime * tTilde)) := by
  rw [dimResidual22_def, giesekusResidual22_def, deriv_nondimStress hd22, nondimStress_def,
    nondimStress_def, weissenbergNumber_def]; field_simp [hG, hlam, hγ, hω]
private lemma dimResidual12_eq_scaled {p : GiesekusParams} {s : OscillatoryShear}
    {s11 s22 s12 : ℝ → ℝ} (hG : p.modulus ≠ 0) (hlam : p.relaxTime ≠ 0)
    (hγ : s.strainAmp ≠ 0) (hω : s.angFreq ≠ 0) (hd12 : Differentiable ℝ s12) (tTilde : ℝ) :
    dimResidual12 p.anisotropy (weissenbergNumber p s)
      (dimShearRate (deborahNumber p s) tTilde) (deriv (nondimStress p s s12) tTilde)
      (nondimStress p s s11 tTilde) (nondimStress p s s22 tTilde)
      (nondimStress p s s12 tTilde) =
      p.relaxTime / (p.modulus * weissenbergNumber p s) *
        giesekusResidual12 p (s.shearRate (p.relaxTime * tTilde))
          (deriv s12 (p.relaxTime * tTilde)) (s11 (p.relaxTime * tTilde))
          (s22 (p.relaxTime * tTilde)) (s12 (p.relaxTime * tTilde)) := by
  have hcos : Real.cos (s.angFreq * (p.relaxTime * tTilde)) =
      Real.cos (deborahNumber p s * tTilde) := by rw [deborahNumber_def]; ring_nf
  rw [dimResidual12_def, giesekusResidual12_def, dimShearRate_def,
    OscillatoryShear.shearRate_def, hcos, deriv_nondimStress hd12, nondimStress_def,
    nondimStress_def, nondimStress_def, weissenbergNumber_def]; field_simp [hG, hlam, hγ, hω]
  ring

/-- Exact equivalence between the dimensional reduced Giesekus ODE system and the dimensionless
ODE system under $\tilde{t} = t/\lambda$, $\tilde{\sigma} = \sigma/(G\,\mathrm{Wi})$,
$\mathrm{De} = \lambda\omega$, $\mathrm{Wi} = \lambda\gamma_0\omega$. -/
theorem isGiesekusReducedSol_iff_dimResiduals_eq_zero
    {p : GiesekusParams} {s : OscillatoryShear} {s11 s22 s12 : ℝ → ℝ}
    (hG : p.modulus ≠ 0) (hlam : p.relaxTime ≠ 0) (hγ : s.strainAmp ≠ 0) (hω : s.angFreq ≠ 0) :
    IsGiesekusReducedSol p s.shearRate s11 s22 s12 ↔
      Differentiable ℝ (nondimStress p s s11) ∧ Differentiable ℝ (nondimStress p s s22) ∧
      Differentiable ℝ (nondimStress p s s12) ∧
      (∀ tTilde, dimResidual11 p.anisotropy (weissenbergNumber p s)
        (dimShearRate (deborahNumber p s) tTilde) (deriv (nondimStress p s s11) tTilde)
        (nondimStress p s s11 tTilde) (nondimStress p s s12 tTilde) = 0) ∧
      (∀ tTilde, dimResidual22 p.anisotropy (weissenbergNumber p s)
        (deriv (nondimStress p s s22) tTilde) (nondimStress p s s22 tTilde)
        (nondimStress p s s12 tTilde) = 0) ∧
      (∀ tTilde, dimResidual12 p.anisotropy (weissenbergNumber p s)
        (dimShearRate (deborahNumber p s) tTilde) (deriv (nondimStress p s s12) tTilde)
        (nondimStress p s s11 tTilde) (nondimStress p s s22 tTilde)
        (nondimStress p s s12 tTilde) = 0) := by
  have hWi : weissenbergNumber p s ≠ 0 := by
    rw [weissenbergNumber_def]; exact mul_ne_zero (mul_ne_zero hlam hγ) hω
  have hfac : p.relaxTime / (p.modulus * weissenbergNumber p s) ≠ 0 :=
    div_ne_zero hlam (mul_ne_zero hG hWi)
  rw [isGiesekusReducedSol_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hd11, hd22, hd12, hr11, hr22, hr12⟩
    exact ⟨(differentiable_nondimStress_iff hG hlam hγ hω).mpr hd11,
      (differentiable_nondimStress_iff hG hlam hγ hω).mpr hd22,
      (differentiable_nondimStress_iff hG hlam hγ hω).mpr hd12,
      fun t ↦ by rw [dimResidual11_eq_scaled hG hlam hγ hω hd11, hr11, mul_zero],
      fun t ↦ by rw [dimResidual22_eq_scaled hG hlam hγ hω hd22, hr22, mul_zero],
      fun t ↦ by rw [dimResidual12_eq_scaled hG hlam hγ hω hd12, hr12, mul_zero]⟩
  · rintro ⟨hd11', hd22', hd12', hr11', hr22', hr12'⟩
    have hd11 := (differentiable_nondimStress_iff hG hlam hγ hω).mp hd11'
    have hd22 := (differentiable_nondimStress_iff hG hlam hγ hω).mp hd22'
    have hd12 := (differentiable_nondimStress_iff hG hlam hγ hω).mp hd12'
    refine ⟨hd11, hd22, hd12, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · have h0 := hr11' (t / p.relaxTime)
      rw [dimResidual11_eq_scaled hG hlam hγ hω hd11, mul_div_cancel₀ t hlam] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac
    · have h0 := hr22' (t / p.relaxTime)
      rw [dimResidual22_eq_scaled hG hlam hγ hω hd22, mul_div_cancel₀ t hlam] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac
    · have h0 := hr12' (t / p.relaxTime)
      rw [dimResidual12_eq_scaled hG hlam hγ hω hd12, mul_div_cancel₀ t hlam] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac

/-- Single-mode Maxwell storage modulus $G'(\omega) = G (\lambda \omega)^2 / (1 + (\lambda
\omega)^2)$. -/
noncomputable def storageModulus (G lam ω : ℝ) : ℝ := G * (lam * ω) ^ 2 / (1 + (lam * ω) ^ 2)
lemma storageModulus_def (G lam ω : ℝ) :
    storageModulus G lam ω = G * (lam * ω) ^ 2 / (1 + (lam * ω) ^ 2) := by rfl
/-- Single-mode Maxwell loss modulus $G''(\omega) = G (\lambda \omega) / (1 + (\lambda
\omega)^2)$. -/
noncomputable def lossModulus (G lam ω : ℝ) : ℝ := G * (lam * ω) / (1 + (lam * ω) ^ 2)
lemma lossModulus_def (G lam ω : ℝ) :
    lossModulus G lam ω = G * (lam * ω) / (1 + (lam * ω) ^ 2) := by rfl
/-- Linear viscoelastic (SAOS / UCM) steady-state shear stress
$\sigma_{12}^{\mathrm{SAOS}}(t) = \gamma_0 (G'(\omega)\sin(\omega t) + G''(\omega)\cos(\omega
t))$. -/
noncomputable def saosShearStress (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) : ℝ :=
  s.strainAmp * (storageModulus p.modulus p.relaxTime s.angFreq * Real.sin (s.angFreq * t) +
    lossModulus p.modulus p.relaxTime s.angFreq * Real.cos (s.angFreq * t))
lemma saosShearStress_def (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) :
    saosShearStress p s t = s.strainAmp *
      (storageModulus p.modulus p.relaxTime s.angFreq * Real.sin (s.angFreq * t) +
        lossModulus p.modulus p.relaxTime s.angFreq * Real.cos (s.angFreq * t)) := by rfl
/-- Elliptical elastic Lissajous identity for the linear viscoelastic shear stress
$\sigma_{12}^{\mathrm{SAOS}}(t)$ versus normalized strain $\gamma(t) / \gamma_0$ whenever
$\gamma_0 \ne 0$ and $G''(\omega) \ne 0$. -/
theorem saosShearStress_lissajous_ellipse {p : GiesekusParams} {s : OscillatoryShear}
    (hγ : s.strainAmp ≠ 0) (hloss : lossModulus p.modulus p.relaxTime s.angFreq ≠ 0) (t : ℝ) :
    ((saosShearStress p s t -
        s.strainAmp * storageModulus p.modulus p.relaxTime s.angFreq *
          Real.sin (s.angFreq * t)) /
      (s.strainAmp * lossModulus p.modulus p.relaxTime s.angFreq)) ^ 2 +
      (s.strain t / s.strainAmp) ^ 2 = 1 := by
  have hcos : (saosShearStress p s t -
      s.strainAmp * storageModulus p.modulus p.relaxTime s.angFreq * Real.sin (s.angFreq * t)) /
      (s.strainAmp * lossModulus p.modulus p.relaxTime s.angFreq) =
      Real.cos (s.angFreq * t) := by
    rw [saosShearStress_def, div_eq_iff (mul_ne_zero hγ hloss)]; ring
  rw [hcos, s.strain_div_strainAmp hγ t, Real.cos_sq_add_sin_sq]
/-- Exact periodic steady-state first normal stress ($\sigma_{11}$) for the UCM ($\alpha = 0$)
model with $-G'(\omega) + G'(2\omega)/2$ as the $\cos(2\omega t)$ coefficient. -/
noncomputable def ucmFirstNormalStress (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) : ℝ :=
  s.strainAmp ^ 2 * (storageModulus p.modulus p.relaxTime s.angFreq +
    (lossModulus p.modulus p.relaxTime s.angFreq -
      lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) * Real.sin (2 * s.angFreq * t) +
    (-storageModulus p.modulus p.relaxTime s.angFreq +
      storageModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) * Real.cos (2 * s.angFreq * t))
lemma ucmFirstNormalStress_def (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) :
    ucmFirstNormalStress p s t = s.strainAmp ^ 2 *
      (storageModulus p.modulus p.relaxTime s.angFreq +
        (lossModulus p.modulus p.relaxTime s.angFreq -
          lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) * Real.sin (2 * s.angFreq * t) +
        (-storageModulus p.modulus p.relaxTime s.angFreq +
          storageModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) *
          Real.cos (2 * s.angFreq * t)) := by rfl
/-- Literally printed variant of `ucmFirstNormalStress` with $G''(2\omega)/2$ in place of
$G'(2\omega)/2$ inside the $\cos(2\omega t)$ coefficient. -/
noncomputable def ucmFirstNormalStressPrinted
    (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) : ℝ :=
  s.strainAmp ^ 2 * (storageModulus p.modulus p.relaxTime s.angFreq +
    (lossModulus p.modulus p.relaxTime s.angFreq -
      lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) * Real.sin (2 * s.angFreq * t) +
    (-storageModulus p.modulus p.relaxTime s.angFreq +
      lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) * Real.cos (2 * s.angFreq * t))
lemma ucmFirstNormalStressPrinted_def (p : GiesekusParams) (s : OscillatoryShear) (t : ℝ) :
    ucmFirstNormalStressPrinted p s t = s.strainAmp ^ 2 *
      (storageModulus p.modulus p.relaxTime s.angFreq +
        (lossModulus p.modulus p.relaxTime s.angFreq -
          lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) * Real.sin (2 * s.angFreq * t) +
        (-storageModulus p.modulus p.relaxTime s.angFreq +
          lossModulus p.modulus p.relaxTime (2 * s.angFreq) / 2) *
          Real.cos (2 * s.angFreq * t)) := by rfl
private lemma hasDerivAt_trig_combo (s0 a b c k t : ℝ) :
    HasDerivAt (fun x ↦ s0 * (a + b * Real.sin (k * x) + c * Real.cos (k * x)))
      (s0 * (b * (Real.cos (k * t) * k) + c * (-(Real.sin (k * t) * k)))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ k * x) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hsin := (Real.hasDerivAt_sin (k * t)).comp t hlin
  have hcos : HasDerivAt (fun x ↦ Real.cos (k * x)) (-(Real.sin (k * t) * k)) t := by
    simpa [Function.comp_def, neg_mul] using (Real.hasDerivAt_cos (k * t)).comp t hlin
  exact (((hsin.const_mul b).const_add a).add (hcos.const_mul c)).const_mul s0

/-- In the upper-convected Maxwell limit ($\alpha = 0$, $\lambda \ne 0$),
`(ucmFirstNormalStress p s, 0, saosShearStress p s)` is an exact periodic solution of the reduced
Giesekus ODE system for arbitrary strain amplitude $\gamma_0$ and angular frequency $\omega$. -/
theorem ucm_periodic_solution {p : GiesekusParams} (s : OscillatoryShear)
    (hlam : p.relaxTime ≠ 0) (hα : p.anisotropy = 0) :
    IsGiesekusReducedSol p s.shearRate
      (ucmFirstNormalStress p s) (fun _ ↦ 0) (saosShearStress p s) := by
  let G'1 := storageModulus p.modulus p.relaxTime s.angFreq
  let G''1 := lossModulus p.modulus p.relaxTime s.angFreq
  let G'2 := storageModulus p.modulus p.relaxTime (2 * s.angFreq)
  let G''2 := lossModulus p.modulus p.relaxTime (2 * s.angFreq)
  have hd11 : ∀ t, HasDerivAt (ucmFirstNormalStress p s)
      (s.strainAmp ^ 2 * ((G''1 - G''2 / 2) * (Real.cos (2 * s.angFreq * t) * (2 * s.angFreq)) +
        (-G'1 + G'2 / 2) * (-(Real.sin (2 * s.angFreq * t) * (2 * s.angFreq))))) t := fun t ↦ by
    convert hasDerivAt_trig_combo (s.strainAmp ^ 2) G'1 (G''1 - G''2 / 2) (-G'1 + G'2 / 2)
      (2 * s.angFreq) t using 1
    ext x; simp [ucmFirstNormalStress_def, G'1, G''1, G'2, G''2]
  have hd12 : ∀ t, HasDerivAt (saosShearStress p s)
      (s.strainAmp * (G'1 * (Real.cos (s.angFreq * t) * s.angFreq) +
        G''1 * (-(Real.sin (s.angFreq * t) * s.angFreq)))) t := fun t ↦ by
    convert hasDerivAt_trig_combo s.strainAmp 0 G'1 G''1 s.angFreq t using 1
    ext x; simp [saosShearStress_def, G'1, G''1]
  refine IsGiesekusReducedSol.of_hasDerivAt hd11 (fun t ↦ hasDerivAt_const t 0) hd12 ?_ (fun _ ↦ by
    simp [giesekusResidual22_def, hα]) ?_
  · intro t
    rw [giesekusResidual11_def, ucmFirstNormalStress_def, saosShearStress_def,
      OscillatoryShear.shearRate_def, hα]
    have hsin2 : Real.sin (2 * s.angFreq * t) =
        2 * Real.sin (s.angFreq * t) * Real.cos (s.angFreq * t) := by
      rw [show 2 * s.angFreq * t = 2 * (s.angFreq * t) by ring, Real.sin_two_mul]
    have hcos2 : Real.cos (2 * s.angFreq * t) = 2 * Real.cos (s.angFreq * t) ^ 2 - 1 := by
      rw [show 2 * s.angFreq * t = 2 * (s.angFreq * t) by ring, Real.cos_two_mul]
    have hden1 : 1 + (p.relaxTime * s.angFreq) ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (p.relaxTime * (2 * s.angFreq)) ^ 2 ≠ 0 := by positivity
    dsimp only [G'1, G''1, G'2, G''2]
    rw [storageModulus_def, lossModulus_def, storageModulus_def, lossModulus_def, hsin2, hcos2]
    simp only [zero_div, zero_mul, add_zero]; field_simp [hlam, hden1, hden2]; ring
  · intro t
    rw [giesekusResidual12_def, saosShearStress_def, OscillatoryShear.shearRate_def, hα]
    have hden1 : 1 + (p.relaxTime * s.angFreq) ^ 2 ≠ 0 := by positivity
    dsimp only [G'1, G''1]; rw [storageModulus_def, lossModulus_def]
    simp only [zero_div, zero_mul, add_zero, sub_zero]; field_simp [hlam, hden1]; ring

/-- For $G = 1, \lambda = 1, \alpha = 0, \eta_s = 0$ and $\gamma_0 = 1, \omega = 1$,
`ucmFirstNormalStressPrinted` yields $\sigma_{11}$ residual $-1/5$ at $t = 0$. -/
theorem ucmFirstNormalStressPrinted_residual11_zero :
    let p : GiesekusParams := ⟨1, 1, 0, 0⟩
    let s : OscillatoryShear := ⟨1, 1⟩
    giesekusResidual11 p (s.shearRate 0)
      (deriv (ucmFirstNormalStressPrinted p s) 0)
      (ucmFirstNormalStressPrinted p s 0) (saosShearStress p s 0) = -(1 / 5) := by
  intro p s
  have hfun := funext (ucmFirstNormalStressPrinted_def p s)
  rw [hfun, (hasDerivAt_trig_combo _ _ _ _ _ 0).deriv, giesekusResidual11_def, saosShearStress_def,
    OscillatoryShear.shearRate_def]
  simp only [storageModulus_def, lossModulus_def]; norm_num [p, s]
/-- Counterexample showing `ucmFirstNormalStressPrinted` fails the reduced Giesekus ODE system
for $G = 1, \lambda = 1, \alpha = 0, \eta_s = 0$ and $\gamma_0 = 1, \omega = 1$. -/
theorem ucm_printed_eq_counterexample :
    let p : GiesekusParams := ⟨1, 1, 0, 0⟩
    let s : OscillatoryShear := ⟨1, 1⟩
    ¬ IsGiesekusReducedSol p s.shearRate
      (ucmFirstNormalStressPrinted p s) (fun _ ↦ 0) (saosShearStress p s) := by
  intro p s hsol
  have h0 := hsol.residual11_eq_zero 0; have hval := ucmFirstNormalStressPrinted_residual11_zero
  dsimp only [p, s] at h0 hval; linarith

/-! ### 5. Discrete RMS ODE Residual -/

/-- Discrete RMS ODE residual $\epsilon_r = \|\bm{r}\|_2 / (3 N_t)$. -/
noncomputable def rmsResidual (N : ℕ) (r11 r22 r12 : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (r11 i ^ 2 + r22 i ^ 2 + r12 i ^ 2)) / (3 * (N : ℝ))
lemma rmsResidual_def (N : ℕ) (r11 r22 r12 : Fin N → ℝ) : rmsResidual N r11 r22 r12 =
    Real.sqrt (∑ i : Fin N, (r11 i ^ 2 + r22 i ^ 2 + r12 i ^ 2)) / (3 * (N : ℝ)) := by rfl
/-- The discrete RMS ODE residual is always nonnegative. -/
theorem rmsResidual_nonneg (N : ℕ) (r11 r22 r12 : Fin N → ℝ) :
    0 ≤ rmsResidual N r11 r22 r12 := by rw [rmsResidual_def]; positivity
@[simp] lemma rmsResidual_zero_funcs (N : ℕ) : rmsResidual N 0 0 0 = 0 := by simp [rmsResidual_def]
/-- For $N > 0$, `rmsResidual` vanishes iff every component vanishes at every grid point. -/
theorem rmsResidual_eq_zero_iff {N : ℕ} (hN : 0 < N) (r11 r22 r12 : Fin N → ℝ) :
    rmsResidual N r11 r22 r12 = 0 ↔ ∀ i, r11 i = 0 ∧ r22 i = 0 ∧ r12 i = 0 := by
  have hden : (3 * (N : ℝ)) ≠ 0 := by positivity
  have hterm : ∀ i : Fin N, 0 ≤ r11 i ^ 2 + r22 i ^ 2 + r12 i ^ 2 := fun i ↦ by positivity
  rw [rmsResidual_def, div_eq_zero_iff, or_iff_left hden,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ hterm i),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm i)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have h1 := sq_nonneg (r11 i); have h2 := sq_nonneg (r22 i); have h3 := sq_nonneg (r12 i)
    exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
      sq_eq_zero_iff.mp (by linarith)⟩
  · rcases h i with ⟨h1, h2, h3⟩; simp [h1, h2, h3]

end Papers.arxiv_2301_11131
