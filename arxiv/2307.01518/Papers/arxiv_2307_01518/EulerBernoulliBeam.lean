module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, "Exponential stability of
   Euler-Bernoulli beam under boundary controls in rotation and angular velocity",
   arXiv:2307.01518 (v1), https://arxiv.org/abs/2307.01518v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Non-Homogeneous Euler-Bernoulli Beam with Boundary Controls

This module defines the physical parameters, regular space-time solutions, energy functionals,
auxiliary Lyapunov functionals, and stability constants for the boundary-controlled non-homogeneous
Euler-Bernoulli beam studied in `arXiv:2307.01518v1`.

## Main declarations

* `Papers.arxiv_2307_01518.EulerBernoulliBeam`: beam geometry, spatially varying mass density
  `m(x)`, flexural rigidity `r(x)`, viscous external damping `μ(x) = γ m(x)`, and boundary
  torsional spring and damper controls `k_r⁻, k_a⁻, k_r⁺, k_a⁺`.
* `Papers.arxiv_2307_01518.IsBeamSolution`: predicate characterizing a `C⁴` regular solution of
  the initial-boundary value problem `(1)` on `[0, ℓ] × [0, T]`.
* `Papers.arxiv_2307_01518.totalEnergy`, `Papers.arxiv_2307_01518.initialEnergy`: total
  mechanical and boundary spring energy `ℰ(t)` and `ℰ(0)`.
* `Papers.arxiv_2307_01518.auxFunctional`: auxiliary damping functional `𝒥(t)`.
* `Papers.arxiv_2307_01518.lyapunovFunctional`: perturbed Lyapunov functional
  `ℒ(t) = ℰ(t) + λ 𝒥(t)`.
* `Papers.arxiv_2307_01518.betaZero`, `Papers.arxiv_2307_01518.betaOne`,
  `Papers.arxiv_2307_01518.decayAmplitude`, `Papers.arxiv_2307_01518.decayRate`: explicit
  stability constants `β₀`, `β₁`, `M`, and `σ`.

## Source correspondence

* Initial-boundary value problem `(1)` and standing parameter assumptions `(2)` in
  `AH-arXiv-Decay2023_F3_.tex`.
* Total energy `(4)`–`(5)`, auxiliary functional `(9)`, equivalence constants `(12)`, Lyapunov
  functional `(18)`, and exponential decay parameters `(21)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01518

open MeasureTheory Set Filter Function
open scoped Topology Interval

/-- Spatial partial derivative `u_x(x, t) = ∂_x u(x, t)`. -/
noncomputable def dx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u y t) x

lemma dx_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dx u x t = deriv (fun y ↦ u y t) x := rfl

/-- Second spatial partial derivative `u_{xx}(x, t) = ∂_x^2 u(x, t)`. -/
noncomputable def dxx (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ dx u y t) x

lemma dxx_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dxx u x t = deriv (fun y ↦ dx u y t) x := rfl

/-- Time partial derivative `u_t(x, t) = ∂_t u(x, t)`. -/
noncomputable def dt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t

lemma dt_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dt u x t = deriv (fun s ↦ u x s) t := rfl

/-- Second time partial derivative `u_{tt}(x, t) = ∂_t^2 u(x, t)`. -/
noncomputable def dtt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ dt u x s) t

lemma dtt_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dtt u x t = deriv (fun s ↦ dt u x s) t := rfl

/-- Mixed space-time partial derivative `u_{xt}(x, t) = ∂_t (∂_x u)(x, t)`. -/
noncomputable def dxt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ dx u x s) t

lemma dxt_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dxt u x t = deriv (fun s ↦ dx u x s) t := rfl

/-- Mixed third partial derivative `u_{xxt}(x, t) = ∂_t (∂_x^2 u)(x, t)`. -/
noncomputable def dxxt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ dxx u x s) t

lemma dxxt_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : dxxt u x t = deriv (fun s ↦ dxx u x s) t := rfl

/-- Bending moment `M(x, t) = -r(x) u_{xx}(x, t)` (with sign convention of `(1)`). -/
noncomputable def bendingMoment (r : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(r x * dxx u x t)

lemma bendingMoment_def (r : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bendingMoment r u x t = -(r x * dxx u x t) := rfl

/-- Physical and boundary-control specification of a non-homogeneous Euler-Bernoulli beam of
length `ℓ > 0` satisfying the basic conditions `(2)` and regularity `m, r, μ ∈ C²(ℝ)`. -/
@[ext]
structure EulerBernoulliBeam where
  /-- Length `ℓ > 0` of the beam. -/
  len : ℝ
  /-- Mass per unit length `m(x) = ρ(x) S(x)`. -/
  mass : ℝ → ℝ
  /-- Flexural rigidity (bending stiffness) `r(x) = E(x) I(x)`. -/
  rigidity : ℝ → ℝ
  /-- Viscous external damping coefficient `μ(x) = γ m(x)`. -/
  damping : ℝ → ℝ
  /-- Lower bound `m₀ > 0` on mass per unit length. -/
  massMin : ℝ
  /-- Upper bound `m₁` on mass per unit length. -/
  massMax : ℝ
  /-- Lower bound `r₀ > 0` on flexural rigidity. -/
  rigidityMin : ℝ
  /-- Upper bound `r₁` on flexural rigidity. -/
  rigidityMax : ℝ
  /-- Lower bound `μ₀ ≥ 0` on viscous external damping. -/
  dampingMin : ℝ
  /-- Upper bound `μ₁` on viscous external damping. -/
  dampingMax : ℝ
  /-- Viscous damping constant of proportionality `γ ≥ 0`. -/
  gamma : ℝ
  /-- Left torsional spring stiffness `k_r⁻ ≥ 0`. -/
  krLeft : ℝ
  /-- Left angular-velocity damper coefficient `k_a⁻ ≥ 0`. -/
  kaLeft : ℝ
  /-- Right torsional spring stiffness `k_r⁺ ≥ 0`. -/
  krRight : ℝ
  /-- Right angular-velocity damper coefficient `k_a⁺ ≥ 0`. -/
  kaRight : ℝ
  /-- Positivity of beam length `ℓ > 0`. -/
  len_pos : 0 < len
  /-- Smoothness `m ∈ C²(ℝ)` of the mass density coefficient. -/
  mass_contDiff : ContDiff ℝ 2 mass
  /-- Smoothness `r ∈ C²(ℝ)` of the flexural rigidity (`r ∈ H²(0, ℓ)`). -/
  rigidity_contDiff : ContDiff ℝ 2 rigidity
  /-- Smoothness `μ ∈ C²(ℝ)` of the viscous damping coefficient. -/
  damping_contDiff : ContDiff ℝ 2 damping
  /-- Positivity of lower mass bound `0 < m₀`. -/
  massMin_pos : 0 < massMin
  /-- Uniform bounds `m₀ ≤ m(x) ≤ m₁` on `[0, ℓ]`. -/
  mass_bounds : ∀ x ∈ Icc 0 len, massMin ≤ mass x ∧ mass x ≤ massMax
  /-- Positivity of lower flexural rigidity bound `0 < r₀`. -/
  rigidityMin_pos : 0 < rigidityMin
  /-- Uniform bounds `r₀ ≤ r(x) ≤ r₁` on `[0, ℓ]`. -/
  rigidity_bounds : ∀ x ∈ Icc 0 len, rigidityMin ≤ rigidity x ∧ rigidity x ≤ rigidityMax
  /-- Non-negativity of lower damping bound `0 ≤ μ₀`. -/
  dampingMin_nonneg : 0 ≤ dampingMin
  /-- Uniform bounds `μ₀ ≤ μ(x) ≤ μ₁` on `[0, ℓ]`. -/
  damping_bounds : ∀ x ∈ Icc 0 len, dampingMin ≤ damping x ∧ damping x ≤ dampingMax
  /-- Non-negativity of viscous proportionality constant `0 ≤ γ`. -/
  gamma_nonneg : 0 ≤ gamma
  /-- Proportionality relation `μ(x) = γ m(x)` on `[0, ℓ]`. -/
  damping_eq : ∀ x ∈ Icc 0 len, damping x = gamma * mass x
  /-- Lower bound proportionality `μ₀ = γ m₀`. -/
  dampingMin_eq : dampingMin = gamma * massMin
  /-- Non-negativity `0 ≤ k_r⁻`. -/
  krLeft_nonneg : 0 ≤ krLeft
  /-- Non-negativity `0 ≤ k_a⁻`. -/
  kaLeft_nonneg : 0 ≤ kaLeft
  /-- Non-negativity `0 ≤ k_r⁺`. -/
  krRight_nonneg : 0 ≤ krRight
  /-- Non-negativity `0 ≤ k_a⁺`. -/
  kaRight_nonneg : 0 ≤ kaRight
  /-- At least one damping or torsional control parameter is positive. -/
  control_pos : 0 < gamma + krLeft + kaLeft + krRight + kaRight

namespace EulerBernoulliBeam

/-- Upper mass bound `m₁` is strictly positive. -/
theorem massMax_pos (B : EulerBernoulliBeam) : 0 < B.massMax := by
  have h0 : (0 : ℝ) ∈ Icc 0 B.len := ⟨le_rfl, B.len_pos.le⟩
  exact B.massMin_pos.trans_le ((B.mass_bounds 0 h0).1.trans (B.mass_bounds 0 h0).2)

/-- Upper flexural rigidity bound `r₁` is strictly positive. -/
theorem rigidityMax_pos (B : EulerBernoulliBeam) : 0 < B.rigidityMax := by
  have h0 : (0 : ℝ) ∈ Icc 0 B.len := ⟨le_rfl, B.len_pos.le⟩
  exact B.rigidityMin_pos.trans_le
    ((B.rigidity_bounds 0 h0).1.trans (B.rigidity_bounds 0 h0).2)

/-- Upper damping bound `μ₁` is non-negative. -/
theorem dampingMax_nonneg (B : EulerBernoulliBeam) : 0 ≤ B.dampingMax := by
  have h0 : (0 : ℝ) ∈ Icc 0 B.len := ⟨le_rfl, B.len_pos.le⟩
  exact B.dampingMin_nonneg.trans ((B.damping_bounds 0 h0).1.trans (B.damping_bounds 0 h0).2)

/-- Mass density `m(x)` is non-negative on `[0, ℓ]`. -/
theorem mass_nonneg (B : EulerBernoulliBeam) {x : ℝ} (hx : x ∈ Icc 0 B.len) : 0 ≤ B.mass x :=
  B.massMin_pos.le.trans (B.mass_bounds x hx).1

/-- Flexural rigidity `r(x)` is non-negative on `[0, ℓ]`. -/
theorem rigidity_nonneg (B : EulerBernoulliBeam) {x : ℝ} (hx : x ∈ Icc 0 B.len) :
    0 ≤ B.rigidity x :=
  B.rigidityMin_pos.le.trans (B.rigidity_bounds x hx).1

/-- Viscous damping `μ(x)` is non-negative on `[0, ℓ]`. -/
theorem damping_nonneg (B : EulerBernoulliBeam) {x : ℝ} (hx : x ∈ Icc 0 B.len) :
    0 ≤ B.damping x :=
  B.dampingMin_nonneg.trans (B.damping_bounds x hx).1

end EulerBernoulliBeam

/-- Predicate stating that `u(x, t)` is a regular (`C⁴`) solution of the initial-boundary value
problem `(1)` on `[0, B.len] × [0, T]` with initial deflection `u₀` and initial velocity `u₁`. -/
def IsBeamSolution (B : EulerBernoulliBeam) (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
  ContDiff ℝ 4 (uncurry u) ∧
  ContDiff ℝ 2 u₀ ∧
  Continuous u₁ ∧
  (∀ x ∈ Icc 0 B.len, ∀ t ∈ Icc 0 T,
    B.mass x * dtt u x t + B.damping x * dt u x t +
      deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x = 0) ∧
  (∀ x ∈ Icc 0 B.len, u x 0 = u₀ x ∧ dt u x 0 = u₁ x) ∧
  (∀ t ∈ Icc 0 T,
    u 0 t = 0 ∧
    bendingMoment B.rigidity u 0 t = -B.krLeft * dx u 0 t - B.kaLeft * dxt u 0 t ∧
    u B.len t = 0 ∧
    bendingMoment B.rigidity u B.len t = B.krRight * dx u B.len t + B.kaRight * dxt u B.len t)

/-- Total energy `ℰ(t)` of the Euler-Bernoulli beam system `(1)` at time `t`, given by `(4)`. -/
noncomputable def totalEnergy (B : EulerBernoulliBeam) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len,
      (B.mass x * (dt u x t) ^ 2 + B.rigidity x * (dxx u x t) ^ 2)) +
    (1 / 2 : ℝ) * B.krLeft * (dx u 0 t) ^ 2 +
    (1 / 2 : ℝ) * B.krRight * (dx u B.len t) ^ 2

lemma totalEnergy_def (B : EulerBernoulliBeam) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergy B u t =
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len,
          (B.mass x * (dt u x t) ^ 2 + B.rigidity x * (dxx u x t) ^ 2)) +
        (1 / 2 : ℝ) * B.krLeft * (dx u 0 t) ^ 2 +
        (1 / 2 : ℝ) * B.krRight * (dx u B.len t) ^ 2 := rfl

/-- Initial total energy `ℰ(0)` expressed directly in terms of `(u₀, u₁)`, given by `(5)`. -/
noncomputable def initialEnergy (B : EulerBernoulliBeam) (u₀ u₁ : ℝ → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len,
      (B.mass x * (u₁ x) ^ 2 + B.rigidity x * (deriv (deriv u₀) x) ^ 2)) +
    (1 / 2 : ℝ) * B.krLeft * (deriv u₀ 0) ^ 2 +
    (1 / 2 : ℝ) * B.krRight * (deriv u₀ B.len) ^ 2

lemma initialEnergy_def (B : EulerBernoulliBeam) (u₀ u₁ : ℝ → ℝ) :
    initialEnergy B u₀ u₁ =
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len,
          (B.mass x * (u₁ x) ^ 2 + B.rigidity x * (deriv (deriv u₀) x) ^ 2)) +
        (1 / 2 : ℝ) * B.krLeft * (deriv u₀ 0) ^ 2 +
        (1 / 2 : ℝ) * B.krRight * (deriv u₀ B.len) ^ 2 := rfl

/-- Auxiliary functional `𝒥(t)` defined in `(9)`. -/
noncomputable def auxFunctional (B : EulerBernoulliBeam) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dt u x t) +
    ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len, B.damping x * (u x t) ^ 2) +
    (1 / 2 : ℝ) * B.kaLeft * (dx u 0 t) ^ 2 +
    (1 / 2 : ℝ) * B.kaRight * (dx u B.len t) ^ 2

lemma auxFunctional_def (B : EulerBernoulliBeam) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    auxFunctional B u t =
      (∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dt u x t) +
        ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len, B.damping x * (u x t) ^ 2) +
        (1 / 2 : ℝ) * B.kaLeft * (dx u 0 t) ^ 2 +
        (1 / 2 : ℝ) * B.kaRight * (dx u B.len t) ^ 2 := rfl

/-- Lower equivalence constant `β₀ = (ℓ² / 2) √(m₁ / r₀)` defined in `(12)`. -/
noncomputable def betaZero (B : EulerBernoulliBeam) : ℝ :=
  (B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin)

lemma betaZero_def (B : EulerBernoulliBeam) :
    betaZero B = (B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin) := rfl

/-- Upper equivalence constant `β₁` defined in `(12)`. -/
noncomputable def betaOne (B : EulerBernoulliBeam) : ℝ :=
  betaZero B * (1 + (1 / Real.sqrt (B.massMax * B.rigidityMin)) *
    (B.len ^ 2 * B.dampingMax + (2 / B.len) * (B.kaLeft + B.kaRight)))

lemma betaOne_def (B : EulerBernoulliBeam) :
    betaOne B = betaZero B * (1 + (1 / Real.sqrt (B.massMax * B.rigidityMin)) *
      (B.len ^ 2 * B.dampingMax + (2 / B.len) * (B.kaLeft + B.kaRight))) := rfl

/-- Perturbed Lyapunov functional `ℒ(t) = ℰ(t) + λ 𝒥(t)` defined in `(18)`. -/
noncomputable def lyapunovFunctional
    (B : EulerBernoulliBeam) (lam : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  totalEnergy B u t + lam * auxFunctional B u t

lemma lyapunovFunctional_def (B : EulerBernoulliBeam) (lam : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    lyapunovFunctional B lam u t = totalEnergy B u t + lam * auxFunctional B u t := rfl

/-- Exponential decay prefactor `M = (1 + β₁ λ) / (1 - β₀ λ)` defined in `(21)`. -/
noncomputable def decayAmplitude (B : EulerBernoulliBeam) (lam : ℝ) : ℝ :=
  (1 + betaOne B * lam) / (1 - betaZero B * lam)

lemma decayAmplitude_def (B : EulerBernoulliBeam) (lam : ℝ) :
    decayAmplitude B lam = (1 + betaOne B * lam) / (1 - betaZero B * lam) := rfl

/-- Exponential decay rate `σ = 2 λ / (1 + β₁ λ)` defined in `(21)`. -/
noncomputable def decayRate (B : EulerBernoulliBeam) (lam : ℝ) : ℝ :=
  (2 * lam) / (1 + betaOne B * lam)

lemma decayRate_def (B : EulerBernoulliBeam) (lam : ℝ) :
    decayRate B lam = (2 * lam) / (1 + betaOne B * lam) := rfl

/-- Lower equivalence constant `β₀` is strictly positive. -/
theorem betaZero_pos (B : EulerBernoulliBeam) : 0 < betaZero B := by
  unfold betaZero
  have hlen : 0 < B.len ^ 2 / 2 := by
    have := B.len_pos
    positivity
  have hsqrt : 0 < Real.sqrt (B.massMax / B.rigidityMin) :=
    Real.sqrt_pos.2 (div_pos B.massMax_pos B.rigidityMin_pos)
  exact mul_pos hlen hsqrt

/-- Upper equivalence constant `β₁` satisfies `β₀ ≤ β₁`. -/
theorem betaZero_le_betaOne (B : EulerBernoulliBeam) : betaZero B ≤ betaOne B := by
  unfold betaOne
  have hβ0 : 0 < betaZero B := betaZero_pos B
  have h1 : 0 ≤ (1 / Real.sqrt (B.massMax * B.rigidityMin)) *
      (B.len ^ 2 * B.dampingMax + (2 / B.len) * (B.kaLeft + B.kaRight)) := by
    have hlen := B.len_pos
    have hμ := B.dampingMax_nonneg
    have hkal := B.kaLeft_nonneg
    have hkar := B.kaRight_nonneg
    positivity
  nlinarith

/-- Upper equivalence constant `β₁` is strictly positive. -/
theorem betaOne_pos (B : EulerBernoulliBeam) : 0 < betaOne B :=
  (betaZero_pos B).trans_le (betaZero_le_betaOne B)

/-- Decay prefactor `M > 0` whenever `0 < λ < 1 / β₀`. -/
theorem decayAmplitude_pos (B : EulerBernoulliBeam) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / betaZero B) :
    0 < decayAmplitude B lam := by
  unfold decayAmplitude
  have hnum : 0 < 1 + betaOne B * lam := by
    have := betaOne_pos B
    positivity
  have hden : 0 < 1 - betaZero B * lam := by
    have hβ0 : 0 < betaZero B := betaZero_pos B
    have hmul : betaZero B * lam < 1 := by
      have := (lt_div_iff₀' hβ0).1 hlam_lt
      linarith
    linarith
  exact div_pos hnum hden

/-- Decay rate `σ > 0` whenever `0 < λ`. -/
theorem decayRate_pos (B : EulerBernoulliBeam) {lam : ℝ} (hlam_pos : 0 < lam) :
    0 < decayRate B lam := by
  unfold decayRate
  have hnum : 0 < 2 * lam := by positivity
  have hden : 0 < 1 + betaOne B * lam := by
    have := betaOne_pos B
    positivity
  exact div_pos hnum hden

/-- Total energy `ℰ(t)` is non-negative at every time `t`. -/
theorem totalEnergy_nonneg (B : EulerBernoulliBeam) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ totalEnergy B u t := by
  unfold totalEnergy
  have hint : 0 ≤ ∫ x in (0 : ℝ)..B.len,
      (B.mass x * (dt u x t) ^ 2 + B.rigidity x * (dxx u x t) ^ 2) := by
    apply intervalIntegral.integral_nonneg B.len_pos.le
    intro x hx
    have hm := B.mass_nonneg hx
    have hr := B.rigidity_nonneg hx
    positivity
  have hkl : 0 ≤ (1 / 2 : ℝ) * B.krLeft * (dx u 0 t) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) B.krLeft_nonneg) (sq_nonneg _)
  have hkr : 0 ≤ (1 / 2 : ℝ) * B.krRight * (dx u B.len t) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) B.krRight_nonneg) (sq_nonneg _)
  linarith

/-- Integration by parts for `C¹` functions on `[a, b]`. -/
theorem integral_mul_deriv_of_contDiff {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ x in a..b, f x * deriv g x =
      f b * g b - f a * g a - ∫ x in a..b, deriv f x * g x := by
  have hprod : ContDiffOn ℝ 1 (fun x ↦ f x * g x) (Icc a b) :=
    (hf.mul hg).contDiffOn
  have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hprod hab
  have hderiv : ∀ x, deriv (fun y ↦ f y * g y) x = deriv f x * g x + f x * deriv g x := fun x ↦
    deriv_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
  simp_rw [hderiv] at hftc
  have hi1 : IntervalIntegrable (fun x ↦ deriv f x * g x) volume a b :=
    ((hf.continuous_deriv le_rfl).mul hg.continuous).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x ↦ f x * deriv g x) volume a b :=
    (hf.continuous.mul (hg.continuous_deriv le_rfl)).intervalIntegrable a b
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  linarith

/-- Differentiating a parametric interval integral `t ↦ ∫ x in a..b, F x t` when `F` is `C²`. -/
theorem hasDerivAt_integral_of_contDiff {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContDiff ℝ 2 (uncurry F)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F x s)
      (∫ x in a..b, deriv (fun s ↦ F x s) t) t := by
  let Ft : ℝ → ℝ → ℝ := fun s x ↦ F x s
  let dFt : ℝ → ℝ → ℝ := fun s x ↦ deriv (fun τ ↦ F x τ) s
  have hFt_cont : Continuous (uncurry Ft) := by
    have : uncurry Ft = uncurry F ∘ Prod.swap := by ext ⟨s, x⟩; rfl
    rw [this]
    exact hF.continuous.comp continuous_swap
  have hdFt_eq : ∀ s x, dFt s x = fderiv ℝ (uncurry F) (x, s) (0, 1) := by
    intro s x
    have h1 : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    have h2 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (x, s)) (x, s) :=
      (hF.differentiable (by decide) (x, s)).hasFDerivAt
    exact (h2.comp_hasDerivAt s h1).deriv
  have hdFt_cont : Continuous (uncurry dFt) := by
    have heq : uncurry dFt = fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry F) (p.2, p.1) (0, 1) := by
      ext ⟨s, x⟩
      exact hdFt_eq s x
    rw [heq]
    have hfderiv : Continuous (fderiv ℝ (uncurry F)) :=
      hF.continuous_fderiv (by decide)
    exact (hfderiv.comp continuous_swap).clm_apply continuous_const
  have hcomp_set : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp_set.exists_bound_of_continuousOn hdFt_cont.continuousOn
  have hC_nn : 0 ≤ C := by
    have hmem : (t, a) ∈ Icc (t - 1) (t + 1) ×ˢ Icc a b :=
      ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hab⟩⟩
    exact (norm_nonneg _).trans (hC (t, a) hmem)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (x₀ := t) (s := Ioo (t - 1) (t + 1))
    (F := Ft) (F' := dFt) (bound := fun _ ↦ max C 1)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s ↦
      (hFt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hFt_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
    ((hdFt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
      have hmem : (s, x) ∈ Icc (t - 1) (t + 1) ×ˢ Icc a b :=
        ⟨⟨hs.1.le, hs.2.le⟩, Ioc_subset_Icc_self hx⟩
      exact (hC (s, x) hmem).trans (le_max_left C 1))
    (integrableOn_const (by simp) (by simp))
    (Filter.Eventually.of_forall fun x s _ ↦ by
      have h1 : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) s :=
        (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      have h2 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (x, s)) (x, s) :=
        (hF.differentiable (by decide) (x, s)).hasFDerivAt
      have hd := h2.comp_hasDerivAt s h1
      dsimp only [Ft, dFt]
      exact hd.deriv ▸ hd)
  simp_rw [intervalIntegral.integral_of_le hab]
  exact hmain.2

/-- Derivative of a `C²` univariate real function is `C¹`. -/
theorem contDiff_deriv_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have heq : deriv f = fun x ↦ fderiv ℝ f x 1 := by
    ext x
    exact (hf.differentiable (by decide) x).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- Spatial derivative `dx F` of a `C^{n+1}` bivariate function is `C^n`. -/
theorem contDiff_dx_of_contDiff {F : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) (uncurry F)) :
    ContDiff ℝ n (uncurry (dx F)) := by
  have heq : uncurry (dx F) = fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry F) p (1, 0) := by
    ext ⟨x, t⟩
    have h1 : HasDerivAt (fun y ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have h2 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (x, t)) (x, t) :=
      (hF.differentiable (by positivity) (x, t)).hasFDerivAt
    exact (h2.comp_hasDerivAt x h1).deriv
  rw [heq]
  exact (hF.fderiv_right le_rfl).clm_apply contDiff_const

/-- Time derivative `dt F` of a `C^{n+1}` bivariate function is `C^n`. -/
theorem contDiff_dt_of_contDiff {F : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) (uncurry F)) :
    ContDiff ℝ n (uncurry (dt F)) := by
  have heq : uncurry (dt F) = fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry F) p (0, 1) := by
    ext ⟨x, t⟩
    have h1 : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h2 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (x, t)) (x, t) :=
      (hF.differentiable (by positivity) (x, t)).hasFDerivAt
    exact (h2.comp_hasDerivAt t h1).deriv
  rw [heq]
  exact (hF.fderiv_right le_rfl).clm_apply contDiff_const

/-- Regularity `C³` of `dx u` for `C⁴` functions. -/
theorem contDiff_dx {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) :
    ContDiff ℝ 3 (uncurry (dx u)) :=
  contDiff_dx_of_contDiff hu

/-- Regularity `C²` of `dxx u` for `C⁴` functions. -/
theorem contDiff_dxx {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) :
    ContDiff ℝ 2 (uncurry (dxx u)) :=
  contDiff_dx_of_contDiff (contDiff_dx hu)

/-- Regularity `C³` of `dt u` for `C⁴` functions. -/
theorem contDiff_dt {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) :
    ContDiff ℝ 3 (uncurry (dt u)) :=
  contDiff_dt_of_contDiff hu

/-- Regularity `C²` of `dxt u` for `C⁴` functions. -/
theorem contDiff_dxt {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) :
    ContDiff ℝ 2 (uncurry (dxt u)) :=
  contDiff_dt_of_contDiff (contDiff_dx hu)

/-- Regularity `C¹` of `dxxt u` for `C⁴` functions. -/
theorem contDiff_dxxt {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) :
    ContDiff ℝ 1 (uncurry (dxxt u)) :=
  contDiff_dt_of_contDiff (contDiff_dxx hu)

/-- Regularity `C²` of `dtt u` for `C⁴` functions. -/
theorem contDiff_dtt {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) :
    ContDiff ℝ 2 (uncurry (dtt u)) :=
  contDiff_dt_of_contDiff (contDiff_dt hu)

/-- Fixing `t`, a `C^n` bivariate function is `C^n` in `x`. -/
theorem contDiff_left {F : ℝ → ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ n (uncurry F)) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ F x t) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

/-- Fixing `x`, a `C^n` bivariate function is `C^n` in `t`. -/
theorem contDiff_right {F : ℝ → ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ n (uncurry F)) (x : ℝ) :
    ContDiff ℝ n (fun t ↦ F x t) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- Schwarz's theorem: `∂_x (∂_t F) = ∂_t (∂_x F)` for `C²` bivariate functions. -/
theorem deriv_dt_comm {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 2 (uncurry F)) (x t : ℝ) :
    deriv (fun y ↦ dt F y t) x = deriv (fun s ↦ dx F x s) t := by
  have hdt_eq : ∀ y s, dt F y s = fderiv ℝ (uncurry F) (y, s) (0, 1) := by
    intro y s
    have h1 : HasDerivAt (fun τ ↦ (y, τ)) (0, 1) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    have h2 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (y, s)) (y, s) :=
      (hF.differentiable (by decide) (y, s)).hasFDerivAt
    exact (h2.comp_hasDerivAt s h1).deriv
  have hdx_eq : ∀ y s, dx F y s = fderiv ℝ (uncurry F) (y, s) (1, 0) := by
    intro y s
    have h1 : HasDerivAt (fun z ↦ (z, s)) (1, 0) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
    have h2 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (y, s)) (y, s) :=
      (hF.differentiable (by decide) (y, s)).hasFDerivAt
    exact (h2.comp_hasDerivAt y h1).deriv
  have hd1 : HasDerivAt (fun y ↦ dt F y t)
      (fderiv ℝ (fderiv ℝ (uncurry F)) (x, t) (1, 0) (0, 1)) x := by
    have heq : (fun y ↦ dt F y t) =
        (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) ∘ fderiv ℝ (uncurry F) ∘ fun y ↦ (y, t) := by
      ext y; exact hdt_eq y t
    rw [heq]
    have hA : HasDerivAt (fun y ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hB : HasFDerivAt (fderiv ℝ (uncurry F)) (fderiv ℝ (fderiv ℝ (uncurry F)) (x, t)) (x, t) :=
      ((hF.fderiv_right le_rfl).differentiable one_ne_zero (x, t)).hasFDerivAt
    have hC : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1))
        (ContinuousLinearMap.apply ℝ ℝ (0, 1)) (fderiv ℝ (uncurry F) (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt
    exact hC.comp_hasDerivAt x (hB.comp_hasDerivAt x hA)
  have hd2 : HasDerivAt (fun s ↦ dx F x s)
      (fderiv ℝ (fderiv ℝ (uncurry F)) (x, t) (0, 1) (1, 0)) t := by
    have heq : (fun s ↦ dx F x s) =
        (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) ∘ fderiv ℝ (uncurry F) ∘ fun s ↦ (x, s) := by
      ext s; exact hdx_eq x s
    rw [heq]
    have hA : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hB : HasFDerivAt (fderiv ℝ (uncurry F)) (fderiv ℝ (fderiv ℝ (uncurry F)) (x, t)) (x, t) :=
      ((hF.fderiv_right le_rfl).differentiable one_ne_zero (x, t)).hasFDerivAt
    have hC : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0))
        (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ (uncurry F) (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt
    exact hC.comp_hasDerivAt t (hB.comp_hasDerivAt t hA)
  have hsymm : IsSymmSndFDerivAt ℝ (uncurry F) (x, t) :=
    (hF.contDiffAt).isSymmSndFDerivAt (by simp)
  rw [hd1.deriv, hd2.deriv, hsymm.eq]

/-- `∂_x (u_t) = u_{xt}` for `C⁴` functions. -/
theorem deriv_dt_eq_dxt {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) (x t : ℝ) :
    deriv (fun y ↦ dt u y t) x = dxt u x t :=
  deriv_dt_comm (hu.of_le (by decide)) x t

/-- `∂_x (u_{xt}) = u_{xxt}` for `C⁴` functions. -/
theorem deriv_dxt_eq_dxxt {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (uncurry u)) (x t : ℝ) :
    deriv (fun y ↦ dxt u y t) x = dxxt u x t := by
  have h1 : ∀ y s, dxt u y s = dt (dx u) y s := fun _ _ ↦ rfl
  simp_rw [h1]
  exact deriv_dt_comm ((contDiff_dx hu).of_le (by decide)) x t

/-- If `f` is `C¹` and vanishes on `[0, T]` with `0 < T`, then `deriv f t = 0` on `[0, T]`. -/
theorem deriv_eq_zero_of_eq_zero_on_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ t ∈ Icc 0 T, f t = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv f t = 0 := by
  have hIoo : ∀ s ∈ Ioo 0 T, deriv f s = 0 := by
    intro s hs
    have hev : f =ᶠ[𝓝 s] 0 := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with τ hτ
      exact hf0 τ hτ
    rw [hev.deriv_eq]
    simp
  have hclos : t ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact ht
  exact Set.EqOn.closure hIoo (hf.continuous_deriv le_rfl) continuous_const hclos

end Papers.arxiv_2307_01518
