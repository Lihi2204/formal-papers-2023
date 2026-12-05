module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Multiplier Functionals and Exact Derivatives (`F₁`, `F₂`, `F₄`, `L`)

Multiplier functionals $F_1, F_2, I_1, I_2, I_3, F_3, F_4$, Lyapunov perturbation $\mathscr{K}$,
total Lyapunov functional $\mathscr{L}$, domain integration-by-parts identities, and exact
classical trajectory derivatives for $F_1$, $F_2$, and $F_4$ (`\eqref{20}`, `\eqref{24}`,
`Lemma \ref{40}`) for Ahmima and Fareh (`arXiv:2307.04697`, Section 4), formalized under standard
Lean axioms.

## Main declarations

* Multiplier and Lyapunov functionals: `functionalF1`, `functionalF2`, `functionalI1`,
  `functionalI2`, `functionalI3`, `functionalF3`, `functionalF4`, `lyapunovPerturbation`,
  `lyapunovFunctional`, plus integral representations `functionalF1_eq_integral` and
  `functionalI2_eq_integral`.
* Domain integration-by-parts identities: `gradientL_zeroMeanPrimitiveL_phi`,
  `inner_domUxx_primitive_phi`, `inner_H1ZeroMean_gradientL_primitive_phi`,
  `inner_domUxx_phi_gradientL`.
* Classical trajectory derivatives: `hasDerivWithinAt_functionalF1`, `hasDerivAt_functionalF1`,
  `hasDerivWithinAt_functionalF2`, `hasDerivAt_functionalF2`, `hasDerivWithinAt_functionalF4`,
  `hasDerivAt_functionalF4`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 4, Lemma `\ref{25}` (`\eqref{20}`): `functionalF1`, `functionalF1_eq_integral`,
  `hasDerivWithinAt_functionalF1`, `hasDerivAt_functionalF1`.
* Section 4, Lemma `\ref{30}` (`\eqref{24}`): `functionalF2`, `hasDerivWithinAt_functionalF2`,
  `hasDerivAt_functionalF2`.
* Section 4, Lemma `\ref{32a}` (`\eqref{32a}`): `functionalI1`, `functionalI2`,
  `functionalI2_eq_integral`, `functionalI3`, `functionalF3`.
* Section 4, Lemma `\ref{40}`: `functionalF4`, `hasDerivWithinAt_functionalF4`,
  `hasDerivAt_functionalF4`.
* Section 4 (Lyapunov construction): `lyapunovPerturbation`, `lyapunovFunctional`.

## Formalization Notes

* None in these definitions and exact derivative identities; the inequalities in `\eqref{30}` and
  `\eqref{40}` and the Lyapunov upper bound are treated in `MultiplierBounds` and `Stability`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: Multiplier and Lyapunov Functionals on `EnergySpace P K` -/

section MultiplierDefinitions

variable (P : PorousMedium) (K : MemoryKernel)

/-- First multiplier functional
$F_1(U) = -\frac{2c}{g(0)} \langle \theta, \int_0^\infty \kappa(s) \eta(s)\,ds \rangle_{L^2}$
(`Lemma \ref{25}`). -/
def functionalF1 (U : EnergySpace P K) : ℝ :=
  -(2 * P.c / K.gZero) * ⟪U.theta, DirichletH1.valueL (historyIntegralL K U.eta)⟫_ℝ

/-- Definitional formula for `functionalF1`. -/
theorem functionalF1_def (U : EnergySpace P K) :
    functionalF1 P K U =
      -(2 * P.c / K.gZero) * ⟪U.theta, DirichletH1.valueL (historyIntegralL K U.eta)⟫_ℝ := by
  rfl

/-- Integral representation of `functionalF1` matching the display in `Lemma \ref{25}`:
$F_1(U) = -\frac{2c}{g(0)} \int_0^\infty \kappa(s) \langle \theta, \eta(s) \rangle_{L^2}\,ds$. -/
theorem functionalF1_eq_integral (U : EnergySpace P K) :
    functionalF1 P K U =
      -(2 * P.c / K.gZero) *
        ∫ s in Ioi 0, K.κ s * ⟪U.theta, DirichletH1.valueL (U.eta s)⟫_ℝ := by
  rw [functionalF1_def, valueL_historyIntegralL_eq_integral]
  congr 1
  have hint0 := WeightedHistory.integrableOn_κ_smul_of_mem_weightedHistory
    K.toIsWeightedHistoryKernel U.eta
  have hint1 : IntegrableOn (fun s ↦ DirichletH1.valueL (K.κ s • U.eta s)) (Ioi 0) volume :=
    DirichletH1.valueL.integrable_comp hint0
  have hint : IntegrableOn (fun s ↦ K.κ s • DirichletH1.valueL (U.eta s)) (Ioi 0) volume :=
    hint1.congr_fun (fun s _ ↦ map_smul DirichletH1.valueL _ _) measurableSet_Ioi
  have hcomm := ((innerSL ℝ U.theta).integral_comp_comm hint).symm
  rw [innerSL_apply_apply] at hcomm
  rw [hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [innerSL_apply_apply, real_inner_smul_right]

/-- Second multiplier functional
$F_2(U) = -\frac{c J}{\beta} \langle \theta, \int_0^x \psi(y)\,dy \rangle_{L^2}$
(`Lemma \ref{30}`). -/
def functionalF2 (U : EnergySpace P K) : ℝ :=
  -(P.c * P.J / P.β) * ⟪U.theta, DirichletH1.valueL (zeroMeanPrimitiveL U.psi)⟫_ℝ

/-- Definitional formula for `functionalF2`. -/
theorem functionalF2_def (U : EnergySpace P K) :
    functionalF2 P K U =
      -(P.c * P.J / P.β) * ⟪U.theta, DirichletH1.valueL (zeroMeanPrimitiveL U.psi)⟫_ℝ := by
  rfl

/-- Auxiliary multiplier functional $I_1(U)$ in `Lemma \ref{32a}`:
$\frac{\alpha \rho}{b} \langle \phi_x, v \rangle + \frac{J \mu}{b} \langle \psi, u_x \rangle +
2 J \langle \phi, \psi \rangle - \frac{\rho \xi}{b} \langle v, \int_0^x \phi(y)\,dy \rangle$. -/
def functionalI1 (U : EnergySpace P K) : ℝ :=
  (P.α * P.ρ / P.b) * ⟪H1ZeroMean.gradientL U.phi, U.v⟫_ℝ +
    (P.J * P.μ / P.b) * ⟪(U.psi : L2ZeroPi), DirichletH1.gradientL U.u⟫_ℝ +
    2 * P.J * ⟪H1ZeroMean.valueL U.phi, (U.psi : L2ZeroPi)⟫_ℝ -
    (P.ρ * P.ξ / P.b) *
      ⟪U.v, DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))⟫_ℝ

/-- Definitional formula for `functionalI1`. -/
theorem functionalI1_def (U : EnergySpace P K) :
    functionalI1 P K U =
      (P.α * P.ρ / P.b) * ⟪H1ZeroMean.gradientL U.phi, U.v⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪(U.psi : L2ZeroPi), DirichletH1.gradientL U.u⟫_ℝ +
        2 * P.J * ⟪H1ZeroMean.valueL U.phi, (U.psi : L2ZeroPi)⟫_ℝ -
        (P.ρ * P.ξ / P.b) *
          ⟪U.v, DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))⟫_ℝ := by
  rfl

/-- Auxiliary multiplier functional $I_2(U)$ in `Lemma \ref{32a}`:
$-\frac{1}{\sqrt{\mu}} \langle \int_0^\infty \kappa(s) \eta_x(s)\,ds,
\sqrt{\mu}\,u_x + \frac{b}{\sqrt{\mu}}\,\phi \rangle_{L^2}$. -/
def functionalI2 (U : EnergySpace P K) : ℝ :=
  -(1 / Real.sqrt P.μ) *
    ⟪DirichletH1.gradientL (historyIntegralL K U.eta),
      Real.sqrt P.μ • DirichletH1.gradientL U.u +
        (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi⟫_ℝ

/-- Definitional formula for `functionalI2`. -/
theorem functionalI2_def (U : EnergySpace P K) :
    functionalI2 P K U =
      -(1 / Real.sqrt P.μ) *
        ⟪DirichletH1.gradientL (historyIntegralL K U.eta),
          Real.sqrt P.μ • DirichletH1.gradientL U.u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi⟫_ℝ := by
  rfl

/-- Integral representation of `functionalI2` matching the display in `Lemma \ref{32a}`. -/
theorem functionalI2_eq_integral (U : EnergySpace P K) :
    functionalI2 P K U =
      -(1 / Real.sqrt P.μ) *
        ∫ s in Ioi 0, K.κ s *
          ⟪DirichletH1.gradientL (U.eta s),
            Real.sqrt P.μ • DirichletH1.gradientL U.u +
              (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi⟫_ℝ := by
  let w : L2ZeroPi :=
    Real.sqrt P.μ • DirichletH1.gradientL U.u + (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi
  rw [functionalI2_def, gradientL_historyIntegralL_eq_integral]
  congr 1
  have hint0 := WeightedHistory.integrableOn_κ_smul_of_mem_weightedHistory
    K.toIsWeightedHistoryKernel U.eta
  have hint1 : IntegrableOn (fun s ↦ DirichletH1.gradientL (K.κ s • U.eta s)) (Ioi 0) volume :=
    DirichletH1.gradientL.integrable_comp hint0
  have hint : IntegrableOn (fun s ↦ K.κ s • DirichletH1.gradientL (U.eta s)) (Ioi 0) volume :=
    hint1.congr_fun (fun s _ ↦ map_smul DirichletH1.gradientL _ _) measurableSet_Ioi
  have hcomm := ((innerSL ℝ w).integral_comp_comm hint).symm
  rw [innerSL_apply_apply, real_inner_comm] at hcomm
  rw [hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]

/-- Auxiliary multiplier functional $I_3(U) = -\frac{\beta \rho}{b} \langle \theta, v \rangle_{L^2}$
in `Lemma \ref{32a}`. -/
def functionalI3 (U : EnergySpace P K) : ℝ :=
  -(P.β * P.ρ / P.b) * ⟪U.theta, U.v⟫_ℝ

/-- Definitional formula for `functionalI3`. -/
theorem functionalI3_def (U : EnergySpace P K) :
    functionalI3 P K U = -(P.β * P.ρ / P.b) * ⟪U.theta, U.v⟫_ℝ := by
  rfl

/-- Third combined multiplier functional (`\eqref{32a}`):
$F_3(U) = I_1(U) + \frac{\rho \beta \mu}{b \gamma_g} I_2(U) + \frac{\mu c}{\gamma_g} I_3(U)$. -/
def functionalF3 (U : EnergySpace P K) : ℝ :=
  functionalI1 P K U +
    (P.ρ * P.β * P.μ / (P.b * gammaG P K)) * functionalI2 P K U +
    (P.μ * P.c / gammaG P K) * functionalI3 P K U

/-- Definitional formula for `functionalF3`. -/
theorem functionalF3_def (U : EnergySpace P K) :
    functionalF3 P K U =
      functionalI1 P K U +
        (P.ρ * P.β * P.μ / (P.b * gammaG P K)) * functionalI2 P K U +
        (P.μ * P.c / gammaG P K) * functionalI3 P K U := by
  rfl

/-- Fourth multiplier functional (`Lemma \ref{40}`):
$F_4(U) = -\rho \langle v, u \rangle - \frac{b \rho}{\mu} \langle v, \int_0^x \phi(y)\,dy \rangle$.
-/
def functionalF4 (U : EnergySpace P K) : ℝ :=
  -P.ρ * ⟪U.v, DirichletH1.valueL U.u⟫_ℝ -
    (P.b * P.ρ / P.μ) *
      ⟪U.v, DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))⟫_ℝ

/-- Definitional formula for `functionalF4`. -/
theorem functionalF4_def (U : EnergySpace P K) :
    functionalF4 P K U =
      -P.ρ * ⟪U.v, DirichletH1.valueL U.u⟫_ℝ -
        (P.b * P.ρ / P.μ) *
          ⟪U.v, DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))⟫_ℝ := by
  rfl

/-- Lyapunov perturbation functional
$\mathscr{K}(U) = N_1 F_1(U) + \frac{1}{\varepsilon_2} F_2(U) +
\frac{\rho}{4 \varepsilon_3} F_3(U) + F_4(U)$. -/
def lyapunovPerturbation (N₁ ε₂ ε₃ : ℝ) (U : EnergySpace P K) : ℝ :=
  N₁ * functionalF1 P K U + (1 / ε₂) * functionalF2 P K U +
    (P.ρ / (4 * ε₃)) * functionalF3 P K U + functionalF4 P K U

/-- Definitional formula for `lyapunovPerturbation`. -/
theorem lyapunovPerturbation_def (N₁ ε₂ ε₃ : ℝ) (U : EnergySpace P K) :
    lyapunovPerturbation P K N₁ ε₂ ε₃ U =
      N₁ * functionalF1 P K U + (1 / ε₂) * functionalF2 P K U +
        (P.ρ / (4 * ε₃)) * functionalF3 P K U + functionalF4 P K U := by
  rfl

/-- Total Lyapunov functional $\mathscr{L}(U) = N E(U) + \mathscr{K}(U)$. -/
def lyapunovFunctional (N N₁ ε₂ ε₃ : ℝ) (U : EnergySpace P K) : ℝ :=
  N * energy U + lyapunovPerturbation P K N₁ ε₂ ε₃ U

/-- Definitional formula for `lyapunovFunctional`. -/
theorem lyapunovFunctional_def (N N₁ ε₂ ε₃ : ℝ) (U : EnergySpace P K) :
    lyapunovFunctional P K N N₁ ε₂ ε₃ U =
      N * energy U + lyapunovPerturbation P K N₁ ε₂ ε₃ U := by
  rfl

end MultiplierDefinitions

/-! ### Section 2: Domain Integration-by-Parts Identities and Exact Derivatives (`F₁`, `F₂`, `F₄`)
-/

section ExactDerivatives

variable (P : PorousMedium) (K : MemoryKernel)

private lemma inner_lincomb2_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ : ℝ) (x₁ x₂ y : E) :
    ⟪c₁ • x₁ + c₂ • x₂, y⟫_ℝ = c₁ * ⟪x₁, y⟫_ℝ + c₂ * ⟪x₂, y⟫_ℝ := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

private lemma inner_right_lincomb4_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (c₁ c₂ c₃ c₄ : ℝ) (x₁ x₂ x₃ x₄ : E) :
    ⟪y, c₁ • x₁ - c₂ • x₂ - c₃ • x₃ - c₄ • x₄⟫_ℝ =
      c₁ * ⟪y, x₁⟫_ℝ - c₂ * ⟪y, x₂⟫_ℝ - c₃ * ⟪y, x₃⟫_ℝ - c₄ * ⟪y, x₄⟫_ℝ := by
  rw [inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]

private lemma hasDerivWithinAt_of_eq {f g : ℝ → ℝ} {d₁ d₂ : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f d₁ s t) (hfg : ∀ τ, f τ = g τ) (hd : d₁ = d₂) :
    HasDerivWithinAt g d₂ s t := by
  have heq : f = g := funext hfg
  rwa [heq, hd] at hf

private lemma norm_psi_coe_sq {P : PorousMedium} {K : MemoryKernel} (U : EnergySpace P K) :
    ‖(U.psi : L2ZeroPi)‖ ^ 2 = ‖U.psi‖ ^ 2 := rfl

/-- Spatial derivative of the zero-mean primitive of `φ : H1ZeroMean` recovers
`H1ZeroMean.valueL φ`. -/
theorem gradientL_zeroMeanPrimitiveL_phi (φ : H1ZeroMean) :
    DirichletH1.gradientL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL φ)) =
      H1ZeroMean.valueL φ :=
  (gradientL_zeroMeanPrimitiveL _).trans (H1ZeroMean.coe_valueZeroMeanL φ)

/-- Integration by parts $\langle u_{xx}, \int_0^x \phi(y)\,dy \rangle =
-\langle \phi, u_x \rangle$ for $U \in D(\mathcal{A})$. -/
theorem inner_domUxx_primitive_phi (U : (systemOperator P K).domain) :
    ⟪domUxx P K U,
        DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.1.phi))⟫_ℝ =
      -⟪H1ZeroMean.valueL U.1.phi, DirichletH1.gradientL U.1.u⟫_ℝ :=
  (inner_domUxx_dirichlet P K U _).trans
    ((congrArg (⟪DirichletH1.gradientL U.1.u, ·⟫_ℝ)
      (gradientL_zeroMeanPrimitiveL_phi U.1.phi)).trans (real_inner_comm _ _) |> congrArg Neg.neg)

/-- Integration by parts $\langle \phi_x, \int_0^x \phi(y)\,dy \rangle = -\|\phi\|_{L^2}^2$ for
$\phi \in H_*^1(0, \pi)$. -/
theorem inner_H1ZeroMean_gradientL_primitive_phi (φ : H1ZeroMean) :
    ⟪H1ZeroMean.gradientL φ,
        DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL φ))⟫_ℝ =
      -‖H1ZeroMean.valueL φ‖ ^ 2 :=
  (H1ZeroMean.inner_gradient_dirichlet_eq_neg φ _).trans
    (congrArg Neg.neg
      ((congrArg (⟪H1ZeroMean.valueL φ, ·⟫_ℝ) (gradientL_zeroMeanPrimitiveL_phi φ)).trans
        (real_inner_self_eq_norm_sq _)))

/-- Integration by parts $\langle u_{xx}, \phi_x \rangle = -\langle u_x, \phi_{xx} \rangle$ for
$U \in D(\mathcal{A})$, using the homogeneous Neumann boundary condition
$\phi_x(0) = \phi_x(\pi) = 0$. -/
theorem inner_domUxx_phi_gradientL (U : (systemOperator P K).domain) :
    ⟪domUxx P K U, H1ZeroMean.gradientL U.1.phi⟫_ℝ =
      -⟪DirichletH1.gradientL U.1.u, domPhixx P K U⟫_ℝ := by
  let dΦ : H1ZeroPi := Wkp.derivW1pL 0 Real.pi 2 (domPhi2 P K U)
  have hdΦ_mem : dΦ ∈ w1p0Submodule volume domainZeroPi 2 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.pi_pos dΦ).2
      (domPhi2_trace P K U)
  let dΦ0 : DirichletH1 := ⟨⟨dΦ, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hdΦ_mem⟩⟩
  have hval : DirichletH1.valueL dΦ0 = H1ZeroMean.gradientL U.1.phi := by
    rw [DirichletH1.valueL_apply]
    change W1p.value (Wkp.derivW1pL 0 Real.pi 2 (domPhi2 P K U)) = H1ZeroMean.gradientL U.1.phi
    rw [Wkp.value_derivW1pL, domPhi2_lowerOrder, H1ZeroMean.toW1pL_apply,
      H1ZeroMean.gradientL_apply]
  have hgrad : DirichletH1.gradientL dΦ0 = domPhixx P K U := by
    rw [DirichletH1.gradientL_apply, domPhixx_def, secondDerivL_apply]
  exact (congrArg (⟪domUxx P K U, ·⟫_ℝ) hval.symm).trans
    ((inner_domUxx_dirichlet P K U dΦ0).trans
      (congrArg (fun z ↦ -⟪DirichletH1.gradientL U.1.u, z⟫_ℝ) hgrad))

/-- Exact time derivative of `functionalF1` along a classical solution (`\eqref{20}`). -/
theorem hasDerivWithinAt_functionalF1
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivWithinAt (fun τ ↦ functionalF1 P K (U τ))
      (-(2 * P.β / K.gZero) *
          ⟪((U t).psi : L2ZeroPi), DirichletH1.gradientL (historyIntegralL K (U t).eta)⟫_ℝ +
        (2 / K.gZero) * ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 -
        2 * P.c * ‖(U t).theta‖ ^ 2 -
        (2 * P.c / K.gZero) *
          ⟪(U t).theta, ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((U t).eta s)⟫_ℝ)
      (Ici 0) t := by
  intro U
  let Ut := solutionDomainElem P K hU₀ t
  have hd := ((hasDerivWithinAt_solution_theta P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_historyIntegral_valueL P K hU₀ ht)).const_mul (-(2 * P.c / K.gZero))
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalF1_def P K (U τ)).symm) ?_
  let W := historyIntegralL K (U t).eta
  have hW_dom : historyIntegralL K Ut.1.eta = W := by rw [coe_solutionDomainElem]
  have h1 : ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
      (1 / P.c) • domWxx P K Ut, DirichletH1.valueL W⟫_ℝ =
      (P.β / P.c) * ⟪((U t).psi : L2ZeroPi), DirichletH1.gradientL W⟫_ℝ -
        (1 / P.c) * ‖DirichletH1.gradientL W‖ ^ 2 := by
    rw [inner_lincomb2_add, H1ZeroMean.inner_gradient_dirichlet_eq_neg, domPsi1_valueL,
      coe_solutionDomainElem, inner_domWxx_dirichlet P K Ut W, hW_dom,
      real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪(U t).theta, K.gZero • (U t).theta +
      ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((U t).eta s)⟫_ℝ =
      K.gZero * ‖(U t).theta‖ ^ 2 +
        ⟪(U t).theta, ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((U t).eta s)⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change -(2 * P.c / K.gZero) *
    (⟪(U t).theta, K.gZero • (U t).theta +
        ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((U t).eta s)⟫_ℝ +
      ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
        (1 / P.c) • domWxx P K Ut, DirichletH1.valueL W⟫_ℝ) = _
  rw [h2, h1]
  field_simp [P.hc.ne', K.gZero_pos.ne']
  ring

/-- Two-sided derivative of `functionalF1` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalF1
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivAt (fun τ ↦ functionalF1 P K (U τ))
      (-(2 * P.β / K.gZero) *
          ⟪((U t).psi : L2ZeroPi), DirichletH1.gradientL (historyIntegralL K (U t).eta)⟫_ℝ +
        (2 / K.gZero) * ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 -
        2 * P.c * ‖(U t).theta‖ ^ 2 -
        (2 * P.c / K.gZero) *
          ⟪(U t).theta, ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((U t).eta s)⟫_ℝ) t :=
  (hasDerivWithinAt_functionalF1 P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma f2_algebra (c J α ξ b μ β : ℝ) (hc : c ≠ 0) (hJ : J ≠ 0) (hβ : β ≠ 0) (hμ : 0 < μ)
    (npsi iWpsi ithphix nth ithPphi ithu : ℝ) :
    -(c * J / β) *
      ((α / J * ithphix - ξ / J * ithPphi - b / J * ithu - β / J * nth) +
        (β / c * npsi - 1 / c * iWpsi)) =
      -J * npsi + (J / β) * iWpsi - (c * α / β) * ithphix + c * nth +
        (c * (ξ - b ^ 2 / μ) / β) * ithPphi +
        (c * b / (β * Real.sqrt μ)) * (Real.sqrt μ * ithu + (b / Real.sqrt μ) * ithPphi) := by
  have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  field_simp [hc, hJ, hβ, hμ.ne', hsqrt_ne]
  rw [hsq]
  ring

/-- Exact time derivative of `functionalF2` along a classical solution (`\eqref{24}`). -/
theorem hasDerivWithinAt_functionalF2
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivWithinAt (fun τ ↦ functionalF2 P K (U τ))
      (-P.J * ‖(U t).psi‖ ^ 2 +
        (P.J / P.β) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ -
        (P.c * P.α / P.β) * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ +
        P.c * ‖(U t).theta‖ ^ 2 +
        (P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) *
          ⟪(U t).theta,
            DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi))⟫_ℝ +
        (P.c * P.b / (P.β * Real.sqrt P.μ)) *
          ⟪(U t).theta,
            Real.sqrt P.μ • DirichletH1.valueL (U t).u +
              (P.b / Real.sqrt P.μ) •
                DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi))⟫_ℝ)
      (Ici 0) t := by
  intro U
  let Ut := solutionDomainElem P K hU₀ t
  have hd := ((hasDerivWithinAt_solution_theta P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_primitive_psi_valueL P K hU₀ ht)).const_mul (-(P.c * P.J / P.β))
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalF2_def P K (U τ)).symm) ?_
  let Pψ := zeroMeanPrimitiveL (U t).psi
  let Pφ := zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi)
  have h1a : ⟪H1ZeroMean.gradientL (domPsi1 P K Ut), DirichletH1.valueL Pψ⟫_ℝ =
      -‖(U t).psi‖ ^ 2 := by
    rw [H1ZeroMean.inner_gradient_dirichlet_eq_neg, domPsi1_valueL, coe_solutionDomainElem,
      gradientL_zeroMeanPrimitiveL, real_inner_self_eq_norm_sq, norm_psi_coe_sq]
  have h1b : ⟪domWxx P K Ut, DirichletH1.valueL Pψ⟫_ℝ =
      -⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ := by
    have hW_dom : historyIntegralL K Ut.1.eta = historyIntegralL K (U t).eta := by
      rw [coe_solutionDomainElem]
    rw [inner_domWxx_dirichlet P K Ut Pψ, hW_dom, gradientL_zeroMeanPrimitiveL]
  have h1 : ⟪-(P.β / P.c) • H1ZeroMean.gradientL (domPsi1 P K Ut) +
      (1 / P.c) • domWxx P K Ut, DirichletH1.valueL Pψ⟫_ℝ =
      (P.β / P.c) * ‖(U t).psi‖ ^ 2 -
        (1 / P.c) * ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta),
          ((U t).psi : L2ZeroPi)⟫_ℝ := by
    rw [inner_lincomb2_add, h1a, h1b]; ring
  have h2 : ⟪(U t).theta,
      (P.α / P.J) • H1ZeroMean.gradientL (U t).phi -
        (P.ξ / P.J) • DirichletH1.valueL Pφ -
        (P.b / P.J) • DirichletH1.valueL (U t).u -
        (P.β / P.J) • (U t).theta⟫_ℝ =
      (P.α / P.J) * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ -
        (P.ξ / P.J) * ⟪(U t).theta, DirichletH1.valueL Pφ⟫_ℝ -
        (P.b / P.J) * ⟪(U t).theta, DirichletH1.valueL (U t).u⟫_ℝ -
        (P.β / P.J) * ‖(U t).theta‖ ^ 2 := by
    rw [inner_right_lincomb4_sub, real_inner_self_eq_norm_sq]
  have hsplit : ⟪(U t).theta,
      Real.sqrt P.μ • DirichletH1.valueL (U t).u +
        (P.b / Real.sqrt P.μ) • DirichletH1.valueL Pφ⟫_ℝ =
      Real.sqrt P.μ * ⟪(U t).theta, DirichletH1.valueL (U t).u⟫_ℝ +
        (P.b / Real.sqrt P.μ) * ⟪(U t).theta, DirichletH1.valueL Pφ⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have halg := f2_algebra P.c P.J P.α P.ξ P.b P.μ P.β P.hc.ne' P.hJ.ne' P.hβ P.hμ
    (‖(U t).psi‖ ^ 2)
    ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ
    ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ (‖(U t).theta‖ ^ 2)
    ⟪(U t).theta, DirichletH1.valueL Pφ⟫_ℝ ⟪(U t).theta, DirichletH1.valueL (U t).u⟫_ℝ
  dsimp only [Pφ, Pψ] at h1 h2 hsplit halg
  linear_combination -(P.c * P.J / P.β) * (h2 + h1) + halg -
    (P.c * P.b / (P.β * Real.sqrt P.μ)) * hsplit

/-- Two-sided derivative of `functionalF2` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalF2
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivAt (fun τ ↦ functionalF2 P K (U τ))
      (-P.J * ‖(U t).psi‖ ^ 2 +
        (P.J / P.β) *
          ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ -
        (P.c * P.α / P.β) * ⟪(U t).theta, H1ZeroMean.gradientL (U t).phi⟫_ℝ +
        P.c * ‖(U t).theta‖ ^ 2 +
        (P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) *
          ⟪(U t).theta,
            DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi))⟫_ℝ +
        (P.c * P.b / (P.β * Real.sqrt P.μ)) *
          ⟪(U t).theta,
            Real.sqrt P.μ • DirichletH1.valueL (U t).u +
              (P.b / Real.sqrt P.μ) •
                DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi))⟫_ℝ)
      t :=
  (hasDerivWithinAt_functionalF2 P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma f4_algebra {ρ μ b ξ : ℝ} (hρ : ρ ≠ 0) (hμ : μ ≠ 0)
    (nv nux iphiux npv ivPpsi nS : ℝ)
    (hmech : μ * nux + ξ * npv + 2 * b * iphiux = nS + (ξ - b ^ 2 / μ) * npv) :
    -ρ * (nv + (-(μ / ρ) * nux - (b / ρ) * iphiux)) -
      (b * ρ / μ) * (ivPpsi + (-(μ / ρ) * iphiux - (b / ρ) * npv)) =
    -ρ * nv + nS - (b * ρ / μ) * ivPpsi := by
  have h1 : -ρ * (nv + (-(μ / ρ) * nux - (b / ρ) * iphiux)) -
      (b * ρ / μ) * (ivPpsi + (-(μ / ρ) * iphiux - (b / ρ) * npv)) =
    -ρ * nv + (μ * nux + ξ * npv + 2 * b * iphiux - (ξ - b ^ 2 / μ) * npv) -
      (b * ρ / μ) * ivPpsi := by
    field_simp [hρ, hμ]; ring
  linarith [h1, hmech]

/-- Exact time derivative of `functionalF4` along a classical solution (`Lemma \ref{40}`). -/
theorem hasDerivWithinAt_functionalF4
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 ≤ t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivWithinAt (fun τ ↦ functionalF4 P K (U τ))
      (-P.ρ * ‖(U t).v‖ ^ 2 +
        ‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
          (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        (P.b * P.ρ / P.μ) * ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ)
      (Ici 0) t := by
  intro U
  let Ut := solutionDomainElem P K hU₀ t
  have hd1 := ((hasDerivWithinAt_solution_v P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_u_valueL P K hU₀ ht)).const_mul (-P.ρ)
  have hd2 := ((hasDerivWithinAt_solution_v P K hU₀ ht).inner ℝ
    (hasDerivWithinAt_solution_primitive_phi_valueL P K hU₀ ht)).const_mul (P.b * P.ρ / P.μ)
  have hd := hd1.fun_sub hd2
  refine hasDerivWithinAt_of_eq hd (fun τ ↦ (functionalF4_def P K (U τ)).symm) ?_
  let ux : L2ZeroPi := DirichletH1.gradientL (U t).u
  let pv : L2ZeroPi := H1ZeroMean.valueL (U t).phi
  let pg : L2ZeroPi := H1ZeroMean.gradientL (U t).phi
  let Pφ := zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi)
  have hu : DirichletH1.gradientL Ut.1.u = ux := by rw [coe_solutionDomainElem]
  have h1 : ⟪(P.μ / P.ρ) • domUxx P K Ut + (P.b / P.ρ) • pg, DirichletH1.valueL (U t).u⟫_ℝ =
      -(P.μ / P.ρ) * ‖ux‖ ^ 2 - (P.b / P.ρ) * ⟪pv, ux⟫_ℝ := by
    have h1a : ⟪domUxx P K Ut, DirichletH1.valueL (U t).u⟫_ℝ = -‖ux‖ ^ 2 := by
      rw [inner_domUxx_dirichlet P K Ut (U t).u, hu, real_inner_self_eq_norm_sq]
    have h1b : ⟪pg, DirichletH1.valueL (U t).u⟫_ℝ = -⟪pv, ux⟫_ℝ :=
      H1ZeroMean.inner_gradient_dirichlet_eq_neg (U t).phi (U t).u
    rw [inner_lincomb2_add, h1a, h1b]; ring
  have h2 : ⟪(P.μ / P.ρ) • domUxx P K Ut + (P.b / P.ρ) • pg, DirichletH1.valueL Pφ⟫_ℝ =
      -(P.μ / P.ρ) * ⟪pv, ux⟫_ℝ - (P.b / P.ρ) * ‖pv‖ ^ 2 := by
    have h2a0 := inner_domUxx_primitive_phi P K Ut
    rw [coe_solutionDomainElem] at h2a0
    have h2a : ⟪domUxx P K Ut, DirichletH1.valueL Pφ⟫_ℝ = -⟪pv, ux⟫_ℝ := h2a0
    have h2b : ⟪pg, DirichletH1.valueL Pφ⟫_ℝ = -‖pv‖ ^ 2 :=
      inner_H1ZeroMean_gradientL_primitive_phi (U t).phi
    rw [inner_lincomb2_add, h2a, h2b]; ring
  have hv_sq : ⟪(U t).v, (U t).v⟫_ℝ = ‖(U t).v‖ ^ 2 := real_inner_self_eq_norm_sq _
  have halg := f4_algebra P.hρ.ne' P.hμ.ne' (‖(U t).v‖ ^ 2) (‖ux‖ ^ 2) ⟪pv, ux⟫_ℝ (‖pv‖ ^ 2)
    ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ
    (‖Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv‖ ^ 2) (mechanical_energy_identity P ux pv)
  dsimp only [ux, pv, pg, Pφ] at h1 h2 halg
  linear_combination -P.ρ * (hv_sq + h1) - (P.b * P.ρ / P.μ) * h2 + halg

/-- Two-sided derivative of `functionalF4` along a classical solution at $t > 0$. -/
theorem hasDerivAt_functionalF4
    {U₀ : EnergySpace P K} (hU₀ : U₀ ∈ (systemOperator P K).domain) {t : ℝ} (ht : 0 < t) :
    let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
    HasDerivAt (fun τ ↦ functionalF4 P K (U τ))
      (-P.ρ * ‖(U t).v‖ ^ 2 +
        ‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
          (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
        (P.b * P.ρ / P.μ) * ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ) t :=
  (hasDerivWithinAt_functionalF4 P K hU₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

end ExactDerivatives

end Papers.arxiv_2307_04697

end
