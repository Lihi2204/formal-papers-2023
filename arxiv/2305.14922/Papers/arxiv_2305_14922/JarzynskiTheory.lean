module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Colangeli, Antonio Di Francesco,
   Lamberto Rondoni, "Finite reservoirs and irreversibility corrections to Hamiltonian systems
   statistics", arXiv:2305.14922 (v1), https://arxiv.org/abs/2305.14922v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LiouvilleFlow
public import PaperLib.Analysis.SpecialFunctions.GaussianTiltedIntegrals
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Jarzynski Equality and Truncated Canonical Ensembles

Formalizes Section 2 of Colangeli–Di Francesco–Rondoni (`arXiv:2305.14922v1`):

1. **System–environment Hamiltonian splitting**: `totalHamiltonian`, matching Equation (2.1)
   ($\mathcal{H}(x_S, v_S, x_E, v_E; \lambda) = H_S + H_E + h_I$).
2. **Canonical ensemble and partition function**: `canonicalPartition`, `canonicalWeight`,
   `canonicalAvg`, `freeEnergyDiff`, matching Equations (2.2) and (2.4).
3. **Jarzynski work and Liouville proof of the Jarzynski equality**:
   using `TauCeti.SymplecticForm.timeDependentHamiltonianFlow` on the standard symplectic phase
   space `(V × V, TauCeti.stdSymplecticForm)` (and any finite-dimensional symplectic space
   `(W, ω)`), we prove the work-rate identity
   $$W_J(\Gamma_0) = \int_0^\tau \partial_t H(t, \Gamma_t(\Gamma_0))\,\mathrm{d}t
     = H(\tau, \Gamma_\tau(\Gamma_0)) - H(0, \Gamma_0)$$
   (Equation (2.3)) and deduce the Jarzynski equality
   $$\langle e^{-\beta W_J} \rangle_0 = \frac{Z_\tau}{Z_0} = e^{-\beta \Delta F}$$
   (Equation (2.4)) directly from Liouville volume preservation
   (`ODE.measurePreserving_timeDependentHamiltonianFlow`).
4. **Truncated phase-space canonical ensemble** on $[-L, L] \times [-M, M]$:
   `truncatedOscillatorPartition`, `truncatedOscillatorWeight`, `truncatedOscillatorAvg`, and the
   exact closed-form partition function $Z_0(L, M) = \frac{2\pi}{\beta \omega}
   \mathrm{erf}(\sqrt{\beta k / 2}\,L)\,\mathrm{erf}(\sqrt{\beta / (2m)}\,M)$ of Equation (A.7).

## Source correspondence (`main_arxiv.tex`)

* `\label{s:TheJE}`, `\label{JEham}`: `totalHamiltonian`, `totalHamiltonian_apply`.
* `\label{CanEns}`: `canonicalWeight`, `canonicalPartition`, `canonicalAvg`.
* `\label{WJwork}`: `jarzynskiWork`, `jarzynskiWork_eq_integral_timeFDeriv`.
* `\label{JE}`: `jarzynskiEquality`, `jarzynskiEquality_eq_exp_neg_freeEnergyDiff`.
* `\label{P0xp}`, `\label{FinSiz}`: `truncatedOscillatorPartition`, `truncatedOscillatorWeight`,
  `truncatedOscillatorAvg`, `truncatedOscillatorPartition_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Real
open scoped NNReal Topology

namespace Papers.arxiv_2305_14922

/-! ### 1. System–Environment Hamiltonian Splitting (Eq. 2.1) -/

/-- Total Hamiltonian $\mathcal{H} = H_S + H_E + h_I$ for a driven system `S` coupled to an
environment `E` via interaction `h_I` under protocol parameter `lam`. -/
def totalHamiltonian {S E : Type*} (H_S : S → ℝ → ℝ) (H_E : E → ℝ) (h_I : S → E → ℝ)
    (lam : ℝ) (z : S × E) : ℝ :=
  H_S z.1 lam + H_E z.2 + h_I z.1 z.2

/-- Defining formula for `totalHamiltonian`. -/
@[simp, grind =]
theorem totalHamiltonian_apply {S E : Type*} (H_S : S → ℝ → ℝ) (H_E : E → ℝ) (h_I : S → E → ℝ)
    (lam : ℝ) (z : S × E) :
    totalHamiltonian H_S H_E h_I lam z = H_S z.1 lam + H_E z.2 + h_I z.1 z.2 := by rfl

/-! ### 2. Canonical Ensemble, Partition Function, and Free Energy (Eqs. 2.2, 2.4) -/

/-- Unnormalized canonical Boltzmann weight `exp (-β * H Γ)`. -/
def canonicalWeight {W : Type*} (β : ℝ) (H : W → ℝ) (Γ : W) : ℝ :=
  Real.exp (-β * H Γ)

/-- Defining equation for `canonicalWeight`. -/
@[simp, grind =]
theorem canonicalWeight_apply {W : Type*} (β : ℝ) (H : W → ℝ) (Γ : W) :
    canonicalWeight β H Γ = Real.exp (-β * H Γ) := by rfl

/-- Canonical partition function `Z = ∫ Γ, exp (-β * H Γ)` with respect to `μ`. -/
def canonicalPartition {W : Type*} [MeasurableSpace W] (μ : Measure W) (β : ℝ) (H : W → ℝ) : ℝ :=
  ∫ Γ, canonicalWeight β H Γ ∂μ

/-- Defining equation for `canonicalPartition`. -/
theorem canonicalPartition_def {W : Type*} [MeasurableSpace W] (μ : Measure W) (β : ℝ)
    (H : W → ℝ) :
    canonicalPartition μ β H = ∫ Γ, Real.exp (-β * H Γ) ∂μ := by rfl

/-- Canonical ensemble expectation `⟨f⟩_0 = (1 / Z_0) * ∫ Γ, f Γ * exp (-β * H_0 Γ)`. -/
def canonicalAvg {W : Type*} [MeasurableSpace W] (μ : Measure W) (β : ℝ) (H₀ : W → ℝ)
    (f : W → ℝ) : ℝ :=
  (canonicalPartition μ β H₀)⁻¹ * ∫ Γ, f Γ * canonicalWeight β H₀ Γ ∂μ

/-- Defining equation for `canonicalAvg`. -/
theorem canonicalAvg_def {W : Type*} [MeasurableSpace W] (μ : Measure W) (β : ℝ) (H₀ : W → ℝ)
    (f : W → ℝ) :
    canonicalAvg μ β H₀ f =
      (canonicalPartition μ β H₀)⁻¹ * ∫ Γ, f Γ * Real.exp (-β * H₀ Γ) ∂μ := by rfl

/-- Equilibrium free energy difference `ΔF = -β⁻¹ * log (Z_B / Z_A)` between states `A` and `B`. -/
def freeEnergyDiff {W : Type*} [MeasurableSpace W] (μ : Measure W) (β : ℝ) (H_A H_B : W → ℝ) :
    ℝ :=
  -(β⁻¹ * Real.log (canonicalPartition μ β H_B / canonicalPartition μ β H_A))

/-- Defining equation for `freeEnergyDiff`. -/
theorem freeEnergyDiff_def {W : Type*} [MeasurableSpace W] (μ : Measure W) (β : ℝ)
    (H_A H_B : W → ℝ) :
    freeEnergyDiff μ β H_A H_B =
      -(β⁻¹ * Real.log (canonicalPartition μ β H_B / canonicalPartition μ β H_A)) := by rfl

/-! ### 3. Jarzynski Work and Liouville Derivation of the Jarzynski Equality (Eqs. 2.3–2.4) -/

section HamiltonianJarzynski

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Deterministic Jarzynski work `W_J(Γ₀) = H(τ, Γ_τ(Γ₀)) - H(0, Γ₀)` along a time-dependent
Hamiltonian flow `ω.timeDependentHamiltonianFlow H hX 0 τ`. -/
def jarzynskiWork (ω : SymplecticForm W) (H : ℝ → W → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H)) (τ : ℝ) (Γ₀ : W) : ℝ :=
  H τ (ω.timeDependentHamiltonianFlow H hX 0 τ Γ₀) - H 0 Γ₀

/-- Defining equation for `jarzynskiWork`. -/
theorem jarzynskiWork_def (ω : SymplecticForm W) (H : ℝ → W → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H)) (τ : ℝ) (Γ₀ : W) :
    jarzynskiWork ω H hX τ Γ₀ =
      H τ (ω.timeDependentHamiltonianFlow H hX 0 τ Γ₀) - H 0 Γ₀ := by rfl

/-- **Integral work-rate identity (Equation 2.3)**: along the Hamiltonian trajectory `Γ_t(Γ₀)`,
the inclusive Jarzynski work equals the time integral of `∂_t H(t, Γ_t(Γ₀))`. -/
theorem jarzynskiWork_eq_integral_timeFDeriv (ω : SymplecticForm W) {H : ℝ → W → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 1 (Function.uncurry H)) (τ : ℝ) (Γ₀ : W) :
    jarzynskiWork ω H hX τ Γ₀ =
      ∫ t in (0 : ℝ)..τ,
        timeFDeriv (Function.uncurry H) t (ω.timeDependentHamiltonianFlow H hX 0 t Γ₀) := by
  let γ : ℝ → W := fun t ↦ ω.timeDependentHamiltonianFlow H hX 0 t Γ₀
  have hderiv : ∀ t ∈ Set.uIcc 0 τ,
      HasDerivAt (fun s ↦ H s (γ s)) (timeFDeriv (Function.uncurry H) t (γ t)) t := by
    intro t _
    exact ω.hasDerivAt_apply_of_hasDerivAt_hamiltonianVectorField_self
      ((hH.differentiable (by simp)) (t, γ t))
      (ω.hasDerivAt_timeDependentHamiltonianFlow H hX 0 t Γ₀)
  have hcont_flow : Continuous γ :=
    (ω.continuous_timeDependentHamiltonianFlow H hX).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hcont_tfd : Continuous (fun t ↦ timeFDeriv (Function.uncurry H) t (γ t)) := by
    have hfderiv : Continuous (fun p : ℝ × W ↦ fderiv ℝ (Function.uncurry H) p) :=
      (hH.continuous_fderiv (by simp))
    have hpair : Continuous (fun t : ℝ ↦ (t, γ t)) := continuous_id.prodMk hcont_flow
    have hcomp : Continuous (fun t : ℝ ↦
        fderiv ℝ (Function.uncurry H) (t, γ t) ((1 : ℝ), (0 : W))) :=
      (hfderiv.comp hpair).clm_apply continuous_const
    simpa only [timeFDeriv_apply] using hcomp
  have hint : IntervalIntegrable (fun t ↦ timeFDeriv (Function.uncurry H) t (γ t)) volume 0 τ :=
    hcont_tfd.intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, jarzynskiWork_def]
  simp [γ]

section MeasureSpace

variable [MeasurableSpace W] [BorelSpace W]

/-- **Jarzynski equality in partition-ratio form (Equation 2.4)**: for any `C²` time-dependent
Hamiltonian on `(W, ω)` with globally Lipschitz suspended vector field and Haar measure `μ`
(such as Lebesgue measure on phase space),
`⟨exp (-β W_J)⟩_0 = Z_τ / Z_0`. -/
theorem jarzynskiEquality (μ : Measure W) [μ.IsAddHaarMeasure] (ω : SymplecticForm W)
    {H : ℝ → W → ℝ} {K : ℝ≥0} (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) (β τ : ℝ) :
    canonicalAvg μ β (H 0) (fun Γ₀ ↦ Real.exp (-β * jarzynskiWork ω H hX τ Γ₀)) =
      canonicalPartition μ β (H τ) / canonicalPartition μ β (H 0) := by
  let Φ : W → W := ω.timeDependentHamiltonianFlow H hX 0 τ
  have hmp : MeasurePreserving Φ μ μ :=
    ODE.measurePreserving_timeDependentHamiltonianFlow μ ω hX hH 0 τ
  have hpt : ∀ Γ₀ : W,
      Real.exp (-β * jarzynskiWork ω H hX τ Γ₀) * Real.exp (-β * H 0 Γ₀) =
        Real.exp (-β * H τ (Φ Γ₀)) := fun Γ₀ ↦ by
    rw [jarzynskiWork_def, ← Real.exp_add]
    congr 1
    dsimp [Φ]
    ring
  have hint_eq : ∫ Γ₀, Real.exp (-β * jarzynskiWork ω H hX τ Γ₀) * Real.exp (-β * H 0 Γ₀) ∂μ =
      canonicalPartition μ β (H τ) := by
    simp_rw [hpt]
    rw [canonicalPartition_def]
    have hmeas : Measurable (fun Γ : W ↦ Real.exp (-β * H τ Γ)) := by
      have hHcont : Continuous (H τ) := (hH.comp (contDiff_prodMk_right τ)).continuous
      exact (Real.continuous_exp.comp (continuous_const.mul hHcont)).measurable
    calc ∫ Γ₀, Real.exp (-β * H τ (Φ Γ₀)) ∂μ
        = ∫ Γ, Real.exp (-β * H τ Γ) ∂(Measure.map Φ μ) :=
            (integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
      _ = ∫ Γ, Real.exp (-β * H τ Γ) ∂μ := by rw [hmp.map_eq]
  rw [canonicalAvg_def, hint_eq, div_eq_inv_mul]

/-- **Jarzynski equality in free-energy form (Equation 2.4)**: assuming positive finite initial
and final partition functions and `β ≠ 0`, `⟨exp (-β W_J)⟩_0 = exp (-β ΔF)`. -/
theorem jarzynskiEquality_eq_exp_neg_freeEnergyDiff (μ : Measure W) [μ.IsAddHaarMeasure]
    (ω : SymplecticForm W) {H : ℝ → W → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {β : ℝ} (hβ : β ≠ 0) (τ : ℝ)
    (hZ₀ : 0 < canonicalPartition μ β (H 0)) (hZτ : 0 < canonicalPartition μ β (H τ)) :
    canonicalAvg μ β (H 0) (fun Γ₀ ↦ Real.exp (-β * jarzynskiWork ω H hX τ Γ₀)) =
      Real.exp (-β * freeEnergyDiff μ β (H 0) (H τ)) := by
  rw [jarzynskiEquality μ ω hX hH β τ, freeEnergyDiff_def]
  have harg : -β * -(β⁻¹ * Real.log (canonicalPartition μ β (H τ) / canonicalPartition μ β (H 0))) =
      Real.log (canonicalPartition μ β (H τ) / canonicalPartition μ β (H 0)) := by
    field_simp [hβ]
  rw [harg, Real.exp_log (div_pos hZτ hZ₀)]

end MeasureSpace

end HamiltonianJarzynski

/-! ### 4. Truncated Canonical Ensemble on `[-L, L] × [-M, M]` (Eqs. 3.7 & A.7) -/

/-- Partition function `Z_0(L, M)` of the truncated harmonic oscillator canonical distribution on
`[-L, L] × [-M, M]`:
`Z_0(L, M) = (∫_{-L}^{L} exp (-β k x² / 2) dx) * (∫_{-M}^{M} exp (-β p² / (2m)) dp)`. -/
def truncatedOscillatorPartition (β k m L M : ℝ) : ℝ :=
  (∫ x in (-L)..L, Real.exp (-((β * k / 2) * x ^ 2))) *
    (∫ p in (-M)..M, Real.exp (-((β / (2 * m)) * p ^ 2)))

/-- Defining equation for `truncatedOscillatorPartition`. -/
theorem truncatedOscillatorPartition_def (β k m L M : ℝ) :
    truncatedOscillatorPartition β k m L M =
      (∫ x in (-L)..L, Real.exp (-((β * k / 2) * x ^ 2))) *
        (∫ p in (-M)..M, Real.exp (-((β / (2 * m)) * p ^ 2))) := by rfl

/-- Closed-form error-function evaluation of `Z_0(L, M)` (Equation A.7):
`Z_0(L, M) = (2 π / (β ω)) * erf(√(β k / 2) L) * erf(√(β / (2 m)) M)` where `ω = √(k / m)`. -/
theorem truncatedOscillatorPartition_eq {β k m L M : ℝ} (hβ : 0 < β) (hk : 0 < k) (hm : 0 < m) :
    let ω := Real.sqrt (k / m)
    truncatedOscillatorPartition β k m L M =
      2 * Real.pi / (β * ω) *
        (erf (Real.sqrt (β * k / 2) * L) * erf (Real.sqrt (β / (2 * m)) * M)) := by
  intro ω
  have hcx : 0 < β * k / 2 := by positivity
  have hcp : 0 < β / (2 * m) := by positivity
  have hx := Real.integral_Icc_exp_linear_sub_sq hcx 0 L
  have hp := Real.integral_Icc_exp_linear_sub_sq hcp 0 M
  simp only [zero_mul, zero_sub, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one,
    add_zero, sub_zero, ← two_mul] at hx hp
  have hcomb : (Real.sqrt (Real.pi / (β * k / 2)) / 2 * (2 * erf (Real.sqrt (β * k / 2) * L))) *
      (Real.sqrt (Real.pi / (β / (2 * m))) / 2 * (2 * erf (Real.sqrt (β / (2 * m)) * M))) =
      2 * Real.pi / (β * ω) *
        (erf (Real.sqrt (β * k / 2) * L) * erf (Real.sqrt (β / (2 * m)) * M)) := by
    have hsqrt_x : Real.sqrt (Real.pi / (β * k / 2)) =
        Real.sqrt (2 * Real.pi / (β * k)) := by
      congr 1; ring
    have hsqrt_p : Real.sqrt (Real.pi / (β / (2 * m))) =
        Real.sqrt (2 * Real.pi * m / β) := by
      congr 1; field_simp
    have hprod_sqrt : Real.sqrt (2 * Real.pi / (β * k)) * Real.sqrt (2 * Real.pi * m / β) =
        2 * Real.pi / (β * ω) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrad : 2 * Real.pi / (β * k) * (2 * Real.pi * m / β) =
          (2 * Real.pi / β) ^ 2 * (m / k) := by field_simp
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        show ω = Real.sqrt (k / m) from rfl, Real.sqrt_div hk.le, Real.sqrt_div hm.le]
      have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
      have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp
    calc (Real.sqrt (Real.pi / (β * k / 2)) / 2 * (2 * erf (Real.sqrt (β * k / 2) * L))) *
          (Real.sqrt (Real.pi / (β / (2 * m))) / 2 * (2 * erf (Real.sqrt (β / (2 * m)) * M)))
        = (Real.sqrt (2 * Real.pi / (β * k)) * Real.sqrt (2 * Real.pi * m / β)) *
            (erf (Real.sqrt (β * k / 2) * L) * erf (Real.sqrt (β / (2 * m)) * M)) := by
          rw [hsqrt_x, hsqrt_p]; ring
      _ = 2 * Real.pi / (β * ω) *
            (erf (Real.sqrt (β * k / 2) * L) * erf (Real.sqrt (β / (2 * m)) * M)) := by
          rw [hprod_sqrt]
  rw [truncatedOscillatorPartition_def, hx, hp]
  exact hcomb

/-- Truncated canonical probability density `P_0(x, p)` on `[-L, L] × [-M, M]` (Eq. 3.7 / A.6). -/
def truncatedOscillatorWeight (β k m L M x p : ℝ) : ℝ :=
  if |x| ≤ L ∧ |p| ≤ M then
    (truncatedOscillatorPartition β k m L M)⁻¹ * Real.exp (-β * (k * x ^ 2 + p ^ 2 / m) / 2)
  else 0

/-- Defining formula for `truncatedOscillatorWeight`. -/
theorem truncatedOscillatorWeight_def (β k m L M x p : ℝ) :
    truncatedOscillatorWeight β k m L M x p =
      if |x| ≤ L ∧ |p| ≤ M then
        (truncatedOscillatorPartition β k m L M)⁻¹ * Real.exp (-β * (k * x ^ 2 + p ^ 2 / m) / 2)
      else 0 := by rfl

/-- Truncated canonical expectation `⟨f⟩_{0;L,M}` over `[-L, L] × [-M, M]`. -/
def truncatedOscillatorAvg (β k m L M : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (truncatedOscillatorPartition β k m L M)⁻¹ *
    ∫ x in (-L)..L, ∫ p in (-M)..M,
      f x p * Real.exp (-β * (k * x ^ 2 + p ^ 2 / m) / 2)

/-- Defining formula for `truncatedOscillatorAvg`. -/
theorem truncatedOscillatorAvg_def (β k m L M : ℝ) (f : ℝ → ℝ → ℝ) :
    truncatedOscillatorAvg β k m L M f =
      (truncatedOscillatorPartition β k m L M)⁻¹ *
        ∫ x in (-L)..L, ∫ p in (-M)..M,
          f x p * Real.exp (-β * (k * x ^ 2 + p ^ 2 / m) / 2) := by rfl

end Papers.arxiv_2305_14922

end
