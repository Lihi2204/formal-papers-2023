module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Steady 2D Potential Euler Equations, Chaplygin Hodograph System, and Airfoil Flows

Formalization of Sections 2 and 3 (including Remark 2.1) of Yannis Angelopoulos,
*Supersonic flow past an airfoil* (`arXiv:2312.17408`,
`supersonic.tex`):

1. **2D steady Euler system, steady potential equation, and Mach classification** (Section 2,
   `\eqref{eq:euler}`, `\eqref{eq:phi}`):
   Steady mass and momentum residuals (`steadyEuler2DMassResidual`,
   `steadyEuler2DMomentumResidual`), the quasilinear steady potential operator `steadyPotentialOp`,
   automatic satisfaction of irrotationality and steady momentum conservation for $C^2$ potential
   flows, equivalence between mass conservation and `steadyPotentialOp eos φ p = 0`, principal
   discriminant `steadyPotentialDiscriminant`, and the elliptic/sonic/hyperbolic trichotomy.
2. **Stream function and Chaplygin's hodograph equation** (Remark 2.1, `\eqref{eq:psi_h}`):
   Automatic mass conservation from $C^2$ stream functions and derivation of Chaplygin's
   linear second-order hodograph equation `chaplyginHodographOp` from the first-order hodograph
   system.
3. **Airfoil uniform-flow benchmarks and slip boundary obstruction** (Section 3):
   Global solvability of uniform supersonic potentials `uniformSupersonicPotential_solves_globally`,
   obstruction to the slip boundary condition for any nonzero linear potential
   `not_satisfiesAirfoilSlipBC_linear_of_ne_zero`, and concrete supersonic/subsonic witnesses on
   `airBernoulliEOS` and `parabolicAirfoil`.

## Main declarations

- `Papers.arxiv_2312_17408.steadyEuler2DMassResidual`, `steadyEuler2DMomentumResidual`,
  `steadyPotentialOp`, `steadyEuler2DMomentumResidual_potential_eq_zero`,
  `steadyEuler2DMassResidual_eq_zero_iff_steadyPotentialOp`, `machNumber`,
  `steadyPotentialDiscriminant`, `steadyPotentialDiscriminant_eq`,
  `steadyPotentialDiscriminant_lt_zero_iff`, `steadyPotentialDiscriminant_eq_zero_iff`,
  `steadyPotentialDiscriminant_pos_iff`.
- `Papers.arxiv_2312_17408.steadyEuler2DMassResidual_stream_eq_zero`, `chaplyginHodographOp`,
  `chaplyginHodographOp_eq_zero_of_hodographSystem`.
- `Papers.arxiv_2312_17408.uniformSupersonicPotential_solves_globally`,
  `not_satisfiesAirfoilSlipBC_linear_of_ne_zero`, `airBernoulliEOS_supersonic_witness`,
  `airBernoulliEOS_subsonic_witness`.

## Source correspondence

Corresponds to `supersonic.tex` (`arXiv:2312.17408`):
- Section 2 (lines 168–197, `\eqref{eq:euler}`, `\eqref{eq:phi}`): `steadyEuler2DMassResidual`,
  `steadyEuler2DMomentumResidual`, `steadyPotentialOp`, `machNumber`,
  `steadyPotentialDiscriminant`, and Mach classification.
- Remark 2.1 (lines 198–221, `\eqref{eq:psi_h}`): `steadyEuler2DMassResidual_stream_eq_zero`,
  `chaplyginHodographOp`, and `chaplyginHodographOp_eq_zero_of_hodographSystem`.
- Section 3 (`\label{data}`, lines 226–249): `uniformSupersonicPotential_solves_globally`,
  `not_satisfiesAirfoilSlipBC_linear_of_ne_zero`, `airBernoulliEOS_supersonic_witness`,
  `airBernoulliEOS_subsonic_witness`.

## Formalization Notes

- In `supersonic.tex` line 176 (`\eqref{eq:euler}`), the Euler momentum equation is written with
  `- \frac{1}{\rho}\partial_{x_i} p = 0` rather than `+ \frac{1}{\rho}\partial_{x_i} p = 0`
  (and uses `u_j \cdot \nabla_{x_1, x_2} u_i` for the convective derivative
  $\sum_{j=1}^2 u_j \partial_{x_j} u_i$). Under Bernoulli's relation $dp/dq = -q\rho$ (line 216),
  steady potential flows satisfy
  $u_1 \partial_x u_i + u_2 \partial_y u_i + \rho^{-1}\partial_{x_i} p = 0$ with the plus sign.
- In `supersonic.tex` line 213, the left-hand side of the first derivative identity prints
  `\frac{\partial z}{\partial \vartheta}` twice instead of `\frac{\partial z}{\partial q}` for
  the first identity.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

/-! ### 1. Steady 2D Euler System, Potential Equation, and Mach Classification -/

section SteadyPotentialEuler

/-- Steady 2D Euler mass conservation residual $\partial_x (\rho u_1) + \partial_y (\rho u_2)$. -/
def steadyEuler2DMassResidual (ρ u₁ u₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (fun q ↦ ρ q * u₁ q) p + partialY (fun q ↦ ρ q * u₂ q) p

/-- Steady 2D Euler momentum conservation residual
$\bigl(u_1 \partial_x u_1 + u_2 \partial_y u_1 + \rho^{-1}\partial_x P,\;
u_1 \partial_x u_2 + u_2 \partial_y u_2 + \rho^{-1}\partial_y P\bigr)$. -/
def steadyEuler2DMomentumResidual (ρ u₁ u₂ P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (u₁ p * partialX u₁ p + u₂ p * partialY u₁ p + (1 / ρ p) * partialX P p,
   u₁ p * partialX u₂ p + u₂ p * partialY u₂ p + (1 / ρ p) * partialY P p)

/-- Steady 2D potential Euler quasilinear operator
$(1 - (\partial_x \varphi)^2 / c^2)\partial_{xx}^2\varphi -
(2\partial_x \varphi\,\partial_y\varphi / c^2)\partial_{xy}^2\varphi +
(1 - (\partial_y \varphi)^2 / c^2)\partial_{yy}^2\varphi$. -/
def steadyPotentialOp (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - partialX φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) * partialXX φ p -
    (2 * partialX φ p * partialY φ p / eos.soundSpeed (potentialSpeed φ p) ^ 2) * partialXY φ p +
    (1 - partialY φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) * partialYY φ p

/-- Local Mach number $M(p) = q(p) / c(q(p))$ of a potential flow $\varphi$. -/
def machNumber (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  potentialSpeed φ p / eos.soundSpeed (potentialSpeed φ p)

/-- Principal quadratic discriminant $B^2 - 4 A C$ of `steadyPotentialOp` at $p$. -/
def steadyPotentialDiscriminant (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-(2 * partialX φ p * partialY φ p / eos.soundSpeed (potentialSpeed φ p) ^ 2)) ^ 2 -
    4 * (1 - partialX φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) *
      (1 - partialY φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2)

theorem steadyEuler2DMassResidual_def (ρ u₁ u₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    steadyEuler2DMassResidual ρ u₁ u₂ p =
      partialX (fun q ↦ ρ q * u₁ q) p + partialY (fun q ↦ ρ q * u₂ q) p := rfl

theorem steadyEuler2DMomentumResidual_def (ρ u₁ u₂ P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    steadyEuler2DMomentumResidual ρ u₁ u₂ P p =
      (u₁ p * partialX u₁ p + u₂ p * partialY u₁ p + (1 / ρ p) * partialX P p,
       u₁ p * partialX u₂ p + u₂ p * partialY u₂ p + (1 / ρ p) * partialY P p) := rfl

@[simp, grind =]
theorem steadyEuler2DMomentumResidual_fst (ρ u₁ u₂ P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (steadyEuler2DMomentumResidual ρ u₁ u₂ P p).1 =
      u₁ p * partialX u₁ p + u₂ p * partialY u₁ p + (1 / ρ p) * partialX P p := rfl

@[simp, grind =]
theorem steadyEuler2DMomentumResidual_snd (ρ u₁ u₂ P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (steadyEuler2DMomentumResidual ρ u₁ u₂ P p).2 =
      u₁ p * partialX u₂ p + u₂ p * partialY u₂ p + (1 / ρ p) * partialY P p := rfl

theorem steadyPotentialOp_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    steadyPotentialOp eos φ p =
      (1 - partialX φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) * partialXX φ p -
        (2 * partialX φ p * partialY φ p / eos.soundSpeed (potentialSpeed φ p) ^ 2) *
          partialXY φ p +
        (1 - partialY φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) * partialYY φ p := rfl

theorem machNumber_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    machNumber eos φ p = potentialSpeed φ p / eos.soundSpeed (potentialSpeed φ p) := rfl

theorem steadyPotentialDiscriminant_def (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    steadyPotentialDiscriminant eos φ p =
      (-(2 * partialX φ p * partialY φ p / eos.soundSpeed (potentialSpeed φ p) ^ 2)) ^ 2 -
        4 * (1 - partialX φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) *
          (1 - partialY φ p ^ 2 / eos.soundSpeed (potentialSpeed φ p) ^ 2) := rfl

private lemma hasDerivAt_potentialSpeed_x {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) (hq : 0 < potentialSpeed φ p) :
    HasDerivAt (fun x ↦ potentialSpeed φ (x, p.2))
      ((partialX φ p * partialXX φ p + partialY φ p * partialXY φ p) / potentialSpeed φ p) p.1 := by
  have h1 := hasDerivAt_partialX_x hφ
  have h2 := hasDerivAt_partialY_x hφ
  have hsq : HasDerivAt (fun x ↦ partialX φ (x, p.2) ^ 2 + partialY φ (x, p.2) ^ 2)
      (2 * partialX φ p * partialXX φ p + 2 * partialY φ p * partialXY φ p) p.1 := by
    have hp1 : HasDerivAt (fun x ↦ partialX φ (x, p.2) ^ 2)
        (2 * partialX φ p * partialXX φ p) p.1 :=
      (h1.pow 2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x ↦ partialY φ (x, p.2) ^ 2)
        (2 * partialY φ p * partialXY φ p) p.1 :=
      (h2.pow 2).congr_deriv (by ring)
    exact (hp1.add hp2).congr_deriv (by ring)
  have hne : partialX φ p ^ 2 + partialY φ p ^ 2 ≠ 0 := by
    rw [← potentialSpeed_sq]; exact (sq_pos_of_pos hq).ne'
  refine (hsq.sqrt hne).congr_deriv ?_
  have hspd : Real.sqrt (partialX φ p ^ 2 + partialY φ p ^ 2) = potentialSpeed φ p := rfl
  rw [hspd]
  field_simp [hq.ne']

private lemma hasDerivAt_potentialSpeed_y {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) (hq : 0 < potentialSpeed φ p) :
    HasDerivAt (fun y ↦ potentialSpeed φ (p.1, y))
      ((partialX φ p * partialXY φ p + partialY φ p * partialYY φ p) / potentialSpeed φ p) p.2 := by
  have h1 := hasDerivAt_partialX_y hφ
  have h2 := hasDerivAt_partialY_y hφ
  have hsq : HasDerivAt (fun y ↦ partialX φ (p.1, y) ^ 2 + partialY φ (p.1, y) ^ 2)
      (2 * partialX φ p * partialYX φ p + 2 * partialY φ p * partialYY φ p) p.2 := by
    have hp1 : HasDerivAt (fun y ↦ partialX φ (p.1, y) ^ 2)
        (2 * partialX φ p * partialYX φ p) p.2 :=
      (h1.pow 2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun y ↦ partialY φ (p.1, y) ^ 2)
        (2 * partialY φ p * partialYY φ p) p.2 :=
      (h2.pow 2).congr_deriv (by ring)
    exact (hp1.add hp2).congr_deriv (by ring)
  have hne : partialX φ p ^ 2 + partialY φ p ^ 2 ≠ 0 := by
    rw [← potentialSpeed_sq]; exact (sq_pos_of_pos hq).ne'
  refine (hsq.sqrt hne).congr_deriv ?_
  have hspd : Real.sqrt (partialX φ p ^ 2 + partialY φ p ^ 2) = potentialSpeed φ p := rfl
  rw [hspd, partialYX_def, partialXY_def, partialYX_eq_partialXY hφ]
  field_simp [hq.ne']

private lemma hasDerivAt_comp_potentialSpeed_x {φ : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) (hq : 0 < potentialSpeed φ p)
    (hg : HasDerivAt g g' (potentialSpeed φ p)) :
    HasDerivAt (fun x ↦ g (potentialSpeed φ (x, p.2)))
      (g' * ((partialX φ p * partialXX φ p + partialY φ p * partialXY φ p) /
        potentialSpeed φ p)) p.1 :=
  hg.comp p.1 (hasDerivAt_potentialSpeed_x hφ hq)

private lemma hasDerivAt_comp_potentialSpeed_y {φ : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) (hq : 0 < potentialSpeed φ p)
    (hg : HasDerivAt g g' (potentialSpeed φ p)) :
    HasDerivAt (fun y ↦ g (potentialSpeed φ (p.1, y)))
      (g' * ((partialX φ p * partialXY φ p + partialY φ p * partialYY φ p) /
        potentialSpeed φ p)) p.2 :=
  hg.comp p.2 (hasDerivAt_potentialSpeed_y hφ hq)

/-- For a $C^2$ potential $\varphi$ on an open set $U$ with speed $q(p) \in (0, q_{\max})$,
the velocity $(u_1, u_2) = (\partial_x \varphi, \partial_y \varphi)$, density
$\rho = \rho(q)$, and pressure $P = p(q)$ satisfy both steady 2D Euler momentum equations
automatically at $p$. -/
theorem steadyEuler2DMomentumResidual_potential_eq_zero {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hq : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax) :
    steadyEuler2DMomentumResidual (eos.density ∘ potentialSpeed φ) (partialX φ) (partialY φ)
      (eos.pressureOfSpeed ∘ potentialSpeed φ) p = 0 := by
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hP_x := (hasDerivAt_comp_potentialSpeed_x hφ_at hq.1
    (eos.hasDerivAt_pressureOfSpeed _ hq)).deriv
  have hP_y := (hasDerivAt_comp_potentialSpeed_y hφ_at hq.1
    (eos.hasDerivAt_pressureOfSpeed _ hq)).deriv
  have hux_x := (hasDerivAt_partialX_x hφ_at).deriv
  have hux_y := (hasDerivAt_partialX_y hφ_at).deriv
  have huy_x := (hasDerivAt_partialY_x hφ_at).deriv
  have huy_y := (hasDerivAt_partialY_y hφ_at).deriv
  have hsymm : partialYX φ p = partialXY φ p := partialYX_eq_partialXY hφ_at
  have hρne : eos.density (potentialSpeed φ p) ≠ 0 := (eos.density_pos _ hq).ne'
  have hqne : potentialSpeed φ p ≠ 0 := hq.1.ne'
  rw [steadyEuler2DMomentumResidual_def]
  ext
  · change partialX φ p * partialX (partialX φ) p + partialY φ p * partialY (partialX φ) p +
        (1 / (eos.density ∘ potentialSpeed φ) p) *
          partialX (eos.pressureOfSpeed ∘ potentialSpeed φ) p = 0
    rw [partialX_def (partialX φ), hux_x, partialY_def (partialX φ), hux_y,
      partialX_def (eos.pressureOfSpeed ∘ potentialSpeed φ),
      show (fun x ↦ (eos.pressureOfSpeed ∘ potentialSpeed φ) (x, p.2)) =
        fun x ↦ eos.pressureOfSpeed (potentialSpeed φ (x, p.2)) from rfl, hP_x, hsymm]
    simp only [Function.comp_apply]
    field_simp [hρne, hqne]; ring
  · change partialX φ p * partialX (partialY φ) p + partialY φ p * partialY (partialY φ) p +
        (1 / (eos.density ∘ potentialSpeed φ) p) *
          partialY (eos.pressureOfSpeed ∘ potentialSpeed φ) p = 0
    rw [partialX_def (partialY φ), huy_x, partialY_def (partialY φ), huy_y,
      partialY_def (eos.pressureOfSpeed ∘ potentialSpeed φ),
      show (fun y ↦ (eos.pressureOfSpeed ∘ potentialSpeed φ) (p.1, y)) =
        fun y ↦ eos.pressureOfSpeed (potentialSpeed φ (p.1, y)) from rfl, hP_y]
    simp only [Function.comp_apply]
    field_simp [hρne, hqne]; ring

/-- Exact relation between the steady Euler mass residual and `steadyPotentialOp` for a $C^2$
potential $\varphi$ on an open set $U$ with speed $q(p) \in (0, q_{\max})$:
$\partial_x(\rho u_1) + \partial_y(\rho u_2) = \rho(q)\,\mathcal{Q}[\varphi]$. -/
theorem steadyEuler2DMassResidual_potential_eq {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hq : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax) :
    steadyEuler2DMassResidual (eos.density ∘ potentialSpeed φ) (partialX φ) (partialY φ) p =
      eos.density (potentialSpeed φ p) * steadyPotentialOp eos φ p := by
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hρ_x := hasDerivAt_comp_potentialSpeed_x hφ_at hq.1 (eos.hasDerivAt_density _ hq)
  have hρ_y := hasDerivAt_comp_potentialSpeed_y hφ_at hq.1 (eos.hasDerivAt_density _ hq)
  have hu₁_x := hasDerivAt_partialX_x hφ_at
  have hu₂_y := hasDerivAt_partialY_y hφ_at
  have hmx : HasDerivAt (fun x ↦ (eos.density ∘ potentialSpeed φ) (x, p.2) * partialX φ (x, p.2))
      ((-eos.density (potentialSpeed φ p) * potentialSpeed φ p /
        eos.soundSpeed (potentialSpeed φ p) ^ 2 *
        ((partialX φ p * partialXX φ p + partialY φ p * partialXY φ p) /
          potentialSpeed φ p)) * partialX φ p +
        eos.density (potentialSpeed φ p) * partialXX φ p) p.1 :=
    hρ_x.mul hu₁_x
  have hmy : HasDerivAt (fun y ↦ (eos.density ∘ potentialSpeed φ) (p.1, y) * partialY φ (p.1, y))
      ((-eos.density (potentialSpeed φ p) * potentialSpeed φ p /
        eos.soundSpeed (potentialSpeed φ p) ^ 2 *
        ((partialX φ p * partialXY φ p + partialY φ p * partialYY φ p) /
          potentialSpeed φ p)) * partialY φ p +
        eos.density (potentialSpeed φ p) * partialYY φ p) p.2 :=
    hρ_y.mul hu₂_y
  have hqne : potentialSpeed φ p ≠ 0 := hq.1.ne'
  have hcne : eos.soundSpeed (potentialSpeed φ p) ≠ 0 := (eos.soundSpeed_pos _ hq).ne'
  rw [steadyEuler2DMassResidual_def, partialX_def, partialY_def, hmx.deriv, hmy.deriv,
    steadyPotentialOp_def]
  field_simp [hqne, hcne]; ring

/-- **Equivalence between steady 2D Euler mass conservation and the steady potential equation**
`\eqref{eq:phi}` for a $C^2$ potential $\varphi$ on an open set $U$ with $q(p) \in (0, q_{\max})$.
-/
theorem steadyEuler2DMassResidual_eq_zero_iff_steadyPotentialOp {eos : BernoulliEOS}
    {φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hq : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax) :
    steadyEuler2DMassResidual (eos.density ∘ potentialSpeed φ) (partialX φ) (partialY φ) p = 0 ↔
      steadyPotentialOp eos φ p = 0 := by
  rw [steadyEuler2DMassResidual_potential_eq hU hp hφ hq,
    mul_eq_zero_iff_left (eos.density_pos _ hq).ne']

/-- Exact formula for the principal quadratic discriminant of `steadyPotentialOp`:
$\Delta(p) = 4(M(p)^2 - 1)$ whenever $c(q(p)) \ne 0$. -/
theorem steadyPotentialDiscriminant_eq (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0) :
    steadyPotentialDiscriminant eos φ p = 4 * (machNumber eos φ p ^ 2 - 1) := by
  rw [steadyPotentialDiscriminant_def, machNumber_def]
  have hq2 := potentialSpeed_sq φ p
  field_simp [hc]
  rw [hq2]
  ring

private lemma machNumber_nonneg (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hc : 0 ≤ eos.soundSpeed (potentialSpeed φ p)) : 0 ≤ machNumber eos φ p :=
  div_nonneg (potentialSpeed_nonneg φ p) hc

/-- Elliptic / subsonic equivalence at $q(p) \in (0, q_{\max})$:
$\Delta(p) < 0 \iff M(p) < 1 \iff q(p) < q_{\mathrm{cr}}$. -/
theorem steadyPotentialDiscriminant_lt_zero_iff {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hq : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax) :
    steadyPotentialDiscriminant eos φ p < 0 ↔
      machNumber eos φ p < 1 ∧ potentialSpeed φ p < eos.qCr := by
  have hc_pos := eos.soundSpeed_pos _ hq
  have hm_nn := machNumber_nonneg eos φ p hc_pos.le
  rw [steadyPotentialDiscriminant_eq eos φ p hc_pos.ne']
  have hsub := eos.subsonic_iff _ hq
  rw [← machNumber_def] at hsub
  have hm_lt : machNumber eos φ p ^ 2 - 1 < 0 ↔ machNumber eos φ p < 1 := by
    constructor
    · intro h; nlinarith [sq_nonneg (machNumber eos φ p - 1)]
    · intro h; nlinarith [mul_nonneg hm_nn (sub_nonneg.mpr h.le)]
  constructor
  · intro h
    have hm : machNumber eos φ p < 1 := hm_lt.mp (by linarith)
    exact ⟨hm, hsub.mp hm⟩
  · rintro ⟨hm, _⟩
    linarith [hm_lt.mpr hm]

/-- Sonic / parabolic degeneracy equivalence at $q(p) \in (0, q_{\max})$:
$\Delta(p) = 0 \iff M(p) = 1 \iff q(p) = q_{\mathrm{cr}}$. -/
theorem steadyPotentialDiscriminant_eq_zero_iff {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hq : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax) :
    steadyPotentialDiscriminant eos φ p = 0 ↔
      machNumber eos φ p = 1 ∧ potentialSpeed φ p = eos.qCr := by
  have hc_pos := eos.soundSpeed_pos _ hq
  have hm_nn := machNumber_nonneg eos φ p hc_pos.le
  rw [steadyPotentialDiscriminant_eq eos φ p hc_pos.ne']
  have hson := eos.sonic_iff hq
  rw [← machNumber_def] at hson
  have hm_eq : machNumber eos φ p ^ 2 - 1 = 0 ↔ machNumber eos φ p = 1 := by
    constructor
    · intro h
      have hsq : machNumber eos φ p ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · exact h1
      · linarith
    · intro h; rw [h]; norm_num
  constructor
  · intro h
    have hm : machNumber eos φ p = 1 := hm_eq.mp (by linarith)
    exact ⟨hm, hson.mp hm⟩
  · rintro ⟨hm, _⟩
    rw [hm_eq.mpr hm, mul_zero]

/-- Hyperbolic / supersonic equivalence at $q(p) \in (0, q_{\max})$:
$0 < \Delta(p) \iff 1 < M(p) \iff q_{\mathrm{cr}} < q(p)$. -/
theorem steadyPotentialDiscriminant_pos_iff {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hq : potentialSpeed φ p ∈ Set.Ioo 0 eos.qMax) :
    0 < steadyPotentialDiscriminant eos φ p ↔
      1 < machNumber eos φ p ∧ eos.qCr < potentialSpeed φ p := by
  have hc_pos := eos.soundSpeed_pos _ hq
  have hm_nn := machNumber_nonneg eos φ p hc_pos.le
  rw [steadyPotentialDiscriminant_eq eos φ p hc_pos.ne']
  have hsup := eos.supersonic_iff _ hq
  rw [← machNumber_def] at hsup
  have hm_gt : 0 < machNumber eos φ p ^ 2 - 1 ↔ 1 < machNumber eos φ p := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  constructor
  · intro h
    have hm : 1 < machNumber eos φ p := hm_gt.mp (by linarith)
    exact ⟨hm, hsup.mp hm⟩
  · rintro ⟨hm, _⟩
    linarith [hm_gt.mpr hm]

end SteadyPotentialEuler

/-! ### 2. Stream Function and Chaplygin's Hodograph Equation -/

section HodographChaplygin

/-- Hodograph $\vartheta$-partial derivative $\partial_\vartheta f(\vartheta, q)$. -/
def hodographPartialTheta (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialX f z

/-- Hodograph $q$-partial derivative $\partial_q f(\vartheta, q)$. -/
def hodographPartialQ (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialY f z

/-- Hodograph second $\vartheta$-partial derivative
$\partial_{\vartheta\vartheta}^2 f(\vartheta, q)$. -/
def hodographPartialThetaTheta (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialXX f z

/-- Hodograph mixed partial derivative $\partial_\vartheta (\partial_q f)(\vartheta, q)$. -/
def hodographPartialThetaQ (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialXY f z

/-- Hodograph mixed partial derivative $\partial_q (\partial_\vartheta f)(\vartheta, q)$. -/
def hodographPartialQTheta (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialYX f z

/-- Hodograph second $q$-partial derivative $\partial_{qq}^2 f(\vartheta, q)$. -/
def hodographPartialQQ (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialYY f z

/-- Chaplygin's linear second-order hodograph operator for the stream function $\psi(\vartheta, q)$:
$(1 - (q/c)^2)\,\partial_{\vartheta\vartheta}^2\psi + q^2 \partial_{qq}^2\psi +
q(1 + (q/c)^2)\,\partial_q\psi$. -/
def chaplyginHodographOp (eos : BernoulliEOS) (ψ : ℝ × ℝ → ℝ) (ϑ q : ℝ) : ℝ :=
  (1 - (q / eos.soundSpeed q) ^ 2) * hodographPartialThetaTheta ψ (ϑ, q) +
    q ^ 2 * hodographPartialQQ ψ (ϑ, q) +
    q * (1 + (q / eos.soundSpeed q) ^ 2) * hodographPartialQ ψ (ϑ, q)

theorem hodographPartialTheta_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hodographPartialTheta f z = partialX f z := rfl

theorem hodographPartialQ_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hodographPartialQ f z = partialY f z := rfl

theorem hodographPartialThetaTheta_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hodographPartialThetaTheta f z = partialXX f z := rfl

theorem hodographPartialThetaQ_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hodographPartialThetaQ f z = partialXY f z := rfl

theorem hodographPartialQTheta_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hodographPartialQTheta f z = partialYX f z := rfl

theorem hodographPartialQQ_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hodographPartialQQ f z = partialYY f z := rfl

theorem chaplyginHodographOp_def (eos : BernoulliEOS) (ψ : ℝ × ℝ → ℝ) (ϑ q : ℝ) :
    chaplyginHodographOp eos ψ ϑ q =
      (1 - (q / eos.soundSpeed q) ^ 2) * hodographPartialThetaTheta ψ (ϑ, q) +
        q ^ 2 * hodographPartialQQ ψ (ϑ, q) +
        q * (1 + (q / eos.soundSpeed q) ^ 2) * hodographPartialQ ψ (ϑ, q) := rfl

/-- If a $C^2$ stream function $\psi$ satisfies $\rho u_1 = \partial_y \psi$ and
$\rho u_2 = -\partial_x \psi$ near $p$, then steady mass conservation
$\partial_x(\rho u_1) + \partial_y(\rho u_2) = 0$ holds automatically at $p$. -/
theorem steadyEuler2DMassResidual_stream_eq_zero {ρ u₁ u₂ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ p)
    (h1 : ∀ᶠ z in nhds p, ρ z * u₁ z = partialY ψ z)
    (h2 : ∀ᶠ z in nhds p, ρ z * u₂ z = -partialX ψ z) :
    steadyEuler2DMassResidual ρ u₁ u₂ p = 0 := by
  have hx : Filter.EventuallyEq (nhds p.1) (fun x ↦ ρ (x, p.2) * u₁ (x, p.2))
      (fun x ↦ partialY ψ (x, p.2)) :=
    (show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually h1
  have hy : Filter.EventuallyEq (nhds p.2) (fun y ↦ ρ (p.1, y) * u₂ (p.1, y))
      (fun y ↦ -partialX ψ (p.1, y)) :=
    (show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually h2
  have hdx : partialX (fun z ↦ ρ z * u₁ z) p = partialXY ψ p := by
    rw [partialX_def, hx.deriv_eq, ← partialX_def, ← partialXY_def]
  have hdy : partialY (fun z ↦ ρ z * u₂ z) p = -partialYX ψ p := by
    have hdneg : HasDerivAt (fun y ↦ -partialX ψ (p.1, y)) (-partialYX ψ p) p.2 :=
      (hasDerivAt_partialX_y hψ).neg
    rw [partialY_def, hy.deriv_eq, hdneg.deriv]
  rw [steadyEuler2DMassResidual_def, hdx, hdy, partialYX_def, partialXY_def,
    partialYX_eq_partialXY hψ, add_neg_cancel]

private lemma deriv_inv_mul_density_eq (eos : BernoulliEOS) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 eos.qMax) :
    deriv (fun s ↦ 1 / (s * eos.density s)) q =
      -(1 - (q / eos.soundSpeed q) ^ 2) / (q ^ 2 * eos.density q) := by
  have hρ : eos.density q ≠ 0 := (eos.density_pos q hq).ne'
  have hc : eos.soundSpeed q ≠ 0 := (eos.soundSpeed_pos q hq).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  have hmul : HasDerivAt (fun s ↦ s * eos.density s)
      (1 * eos.density q + q * (-eos.density q * q / eos.soundSpeed q ^ 2)) q :=
    (hasDerivAt_id q).mul (eos.hasDerivAt_density q hq)
  have hinv : HasDerivAt (fun s ↦ (s * eos.density s)⁻¹)
      (-(1 * eos.density q + q * (-eos.density q * q / eos.soundSpeed q ^ 2)) /
        (q * eos.density q) ^ 2) q :=
    hmul.inv (mul_ne_zero hq0 hρ)
  have heq : (fun s ↦ 1 / (s * eos.density s)) = (fun s ↦ (s * eos.density s)⁻¹) := by
    ext s; rw [one_div]
  rw [heq, hinv.deriv]
  field_simp [hq0, hρ, hc]; ring

private lemma hasDerivAt_div_density (eos : BernoulliEOS) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 eos.qMax) :
    HasDerivAt (fun s ↦ s / eos.density s)
      ((1 + (q / eos.soundSpeed q) ^ 2) / eos.density q) q := by
  have hρ : eos.density q ≠ 0 := (eos.density_pos q hq).ne'
  have hc : eos.soundSpeed q ≠ 0 := (eos.soundSpeed_pos q hq).ne'
  have hd : HasDerivAt (fun s ↦ s / eos.density s)
      ((1 * eos.density q - q * (-eos.density q * q / eos.soundSpeed q ^ 2)) /
        eos.density q ^ 2) q :=
    (hasDerivAt_id q).div (eos.hasDerivAt_density q hq) hρ
  refine hd.congr_deriv ?_
  field_simp [hρ, hc]; ring

/-- **Derivation of Chaplygin's hodograph equation**: if $\varphi_h$ and $\psi_h$ are $C^2$ on an
open neighborhood $U$ of $(\vartheta, q)$ with $q \in (0, q_{\max})$ and satisfy the first-order
hodograph system on $U$, then $\psi_h$ satisfies `chaplyginHodographOp eos ψ_h ϑ q = 0`. -/
theorem chaplyginHodographOp_eq_zero_of_hodographSystem {eos : BernoulliEOS}
    {φ_h ψ_h : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {ϑ q : ℝ}
    (hU : IsOpen U) (hmem : (ϑ, q) ∈ U)
    (hφ : ContDiffOn ℝ 2 φ_h U) (hψ : ContDiffOn ℝ 2 ψ_h U)
    (hq : q ∈ Set.Ioo 0 eos.qMax)
    (hsys1 : ∀ z ∈ U, hodographPartialQ φ_h z =
      z.2 * hodographPartialTheta ψ_h z * deriv (fun s ↦ 1 / (s * eos.density s)) z.2)
    (hsys2 : ∀ z ∈ U, hodographPartialTheta φ_h z =
      (z.2 / eos.density z.2) * hodographPartialQ ψ_h z) :
    chaplyginHodographOp eos ψ_h ϑ q = 0 := by
  have hφ_at : ContDiffAt ℝ 2 φ_h (ϑ, q) := hφ.contDiffAt (hU.mem_nhds hmem)
  have hψ_at : ContDiffAt ℝ 2 ψ_h (ϑ, q) := hψ.contDiffAt (hU.mem_nhds hmem)
  have hev_x : ∀ᶠ ϑ' in nhds ϑ, (ϑ', q) ∈ U :=
    (show ContinuousAt (fun ϑ' : ℝ ↦ (ϑ', q)) ϑ by fun_prop).eventually (hU.mem_nhds hmem)
  have hev_y : ∀ᶠ q' in nhds q, (ϑ, q') ∈ U :=
    (show ContinuousAt (fun q' : ℝ ↦ (ϑ, q')) q by fun_prop).eventually (hU.mem_nhds hmem)
  have hEq_x : Filter.EventuallyEq (nhds ϑ) (fun ϑ' ↦ hodographPartialQ φ_h (ϑ', q))
      (fun ϑ' ↦ (q * deriv (fun s ↦ 1 / (s * eos.density s)) q) *
        hodographPartialTheta ψ_h (ϑ', q)) := by
    filter_upwards [hev_x] with ϑ' hϑ'
    rw [hsys1 (ϑ', q) hϑ']
    ring
  have hEq_y : Filter.EventuallyEq (nhds q) (fun q' ↦ hodographPartialTheta φ_h (ϑ, q'))
      (fun q' ↦ (q' / eos.density q') * hodographPartialQ ψ_h (ϑ, q')) := by
    filter_upwards [hev_y] with q' hq'
    exact hsys2 (ϑ, q') hq'
  have hd_phi_tq := (hasDerivAt_partialY_x hφ_at).congr_of_eventuallyEq hEq_x.symm
  have hd_psi_tt := (hasDerivAt_partialX_x hψ_at).const_mul
    (q * deriv (fun s ↦ 1 / (s * eos.density s)) q)
  have heq_tq : hodographPartialThetaQ φ_h (ϑ, q) =
      q * deriv (fun s ↦ 1 / (s * eos.density s)) q * hodographPartialThetaTheta ψ_h (ϑ, q) := by
    simpa [hodographPartialThetaQ_def, hodographPartialThetaTheta_def] using
      hd_phi_tq.unique hd_psi_tt
  have hd_phi_qt := (hasDerivAt_partialX_y hφ_at).congr_of_eventuallyEq hEq_y.symm
  have hd_psi_qq := (hasDerivAt_div_density eos hq).mul (hasDerivAt_partialY_y hψ_at)
  have heq_qt : hodographPartialQTheta φ_h (ϑ, q) =
      ((1 + (q / eos.soundSpeed q) ^ 2) / eos.density q) * hodographPartialQ ψ_h (ϑ, q) +
        (q / eos.density q) * hodographPartialQQ ψ_h (ϑ, q) := by
    simpa [hodographPartialQTheta_def, hodographPartialQ_def, hodographPartialQQ_def] using
      hd_phi_qt.unique hd_psi_qq
  have hsymm : hodographPartialQTheta φ_h (ϑ, q) = hodographPartialThetaQ φ_h (ϑ, q) :=
    partialYX_eq_partialXY hφ_at
  have hcomb : ((1 + (q / eos.soundSpeed q) ^ 2) / eos.density q) * hodographPartialQ ψ_h (ϑ, q) +
      (q / eos.density q) * hodographPartialQQ ψ_h (ϑ, q) =
      q * deriv (fun s ↦ 1 / (s * eos.density s)) q * hodographPartialThetaTheta ψ_h (ϑ, q) := by
    rw [← heq_qt, hsymm, heq_tq]
  rw [deriv_inv_mul_density_eq eos hq] at hcomb
  have hρ : eos.density q ≠ 0 := (eos.density_pos q hq).ne'
  have hc : eos.soundSpeed q ≠ 0 := (eos.soundSpeed_pos q hq).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  rw [chaplyginHodographOp_def]
  have hmul : (q * eos.density q) *
      (((1 + (q / eos.soundSpeed q) ^ 2) / eos.density q) * hodographPartialQ ψ_h (ϑ, q) +
        (q / eos.density q) * hodographPartialQQ ψ_h (ϑ, q)) =
      (q * eos.density q) *
        (q * (-(1 - (q / eos.soundSpeed q) ^ 2) / (q ^ 2 * eos.density q)) *
          hodographPartialThetaTheta ψ_h (ϑ, q)) :=
    congrArg (fun t ↦ (q * eos.density q) * t) hcomb
  field_simp [hq0, hρ, hc] at hmul ⊢
  linarith

end HodographChaplygin

/-! ### 3. Airfoil Uniform-Flow Benchmarks and Slip Boundary Obstruction -/

section AirfoilBenchmarks

/-- **Global uniform supersonic potential solution**: for any $K \in (q_{\mathrm{cr}}, q_{\max})$,
the linear potential $\varphi_K(x, y) = K x$ is $C^\infty$ on $\mathbb{R}^2$, has constant speed
$K > q_{\mathrm{cr}}$, local Mach number $M > 1$, vanishing second partial derivatives, and solves
`steadyPotentialOp eos φ_K p = 0` everywhere on $\mathbb{R}^2$ (and in particular on
`airfoilDomain P`). -/
theorem uniformSupersonicPotential_solves_globally (eos : BernoulliEOS) {K : ℝ}
    (hK : K ∈ Set.Ioo eos.qCr eos.qMax) (P : AirfoilProfile) :
    ContDiff ℝ ⊤ (uniformPotential K) ∧
      (∀ p : ℝ × ℝ,
        potentialSpeed (uniformPotential K) p = K ∧
        eos.qCr < potentialSpeed (uniformPotential K) p ∧
        1 < machNumber eos (uniformPotential K) p ∧
        partialXX (uniformPotential K) p = 0 ∧
        partialXY (uniformPotential K) p = 0 ∧
        partialYY (uniformPotential K) p = 0 ∧
        steadyPotentialOp eos (uniformPotential K) p = 0) ∧
      (∀ p ∈ airfoilDomain P, steadyPotentialOp eos (uniformPotential K) p = 0) := by
  have hKpos : 0 < K := eos.qCr_pos.trans hK.1
  have hcd : ContDiff ℝ ⊤ (uniformPotential K) :=
    contDiff_const.mul contDiff_fst
  have hpt : ∀ p : ℝ × ℝ,
      potentialSpeed (uniformPotential K) p = K ∧
      eos.qCr < potentialSpeed (uniformPotential K) p ∧
      1 < machNumber eos (uniformPotential K) p ∧
      partialXX (uniformPotential K) p = 0 ∧
      partialXY (uniformPotential K) p = 0 ∧
      partialYY (uniformPotential K) p = 0 ∧
      steadyPotentialOp eos (uniformPotential K) p = 0 := by
    intro p
    have hpx : partialX (uniformPotential K) = fun _ ↦ K := by
      ext q
      have hlin : (uniformPotential K) = fun r : ℝ × ℝ ↦ K * r.1 + 0 * r.2 := by
        ext r; simp
      rw [hlin]
      exact partialX_linear K 0 q
    have hpy : partialY (uniformPotential K) = fun _ ↦ 0 := by
      ext q
      have hlin : (uniformPotential K) = fun r : ℝ × ℝ ↦ K * r.1 + 0 * r.2 := by
        ext r; simp
      rw [hlin]
      exact partialY_linear K 0 q
    have hspd : potentialSpeed (uniformPotential K) p = K := by
      rw [potentialSpeed_def, flowSpeed_def, hpx, hpy]
      simp [Real.sqrt_sq hKpos.le]
    have hK_Ioo : K ∈ Set.Ioo 0 eos.qMax := ⟨hKpos, hK.2⟩
    have hM : 1 < machNumber eos (uniformPotential K) p := by
      rw [machNumber_def, hspd]
      exact (eos.supersonic_iff K hK_Ioo).mpr hK.1
    have hxx : partialXX (uniformPotential K) p = 0 := by
      rw [partialXX_def, hpx, partialX_const]
    have hxy : partialXY (uniformPotential K) p = 0 := by
      rw [partialXY_def, hpy, partialX_const]
    have hyy : partialYY (uniformPotential K) p = 0 := by
      rw [partialYY_def, hpy, partialY_const]
    have hop : steadyPotentialOp eos (uniformPotential K) p = 0 := by
      rw [steadyPotentialOp_def, hxx, hxy, hyy]
      ring
    exact ⟨hspd, by rw [hspd]; exact hK.1, hM, hxx, hxy, hyy, hop⟩
  exact ⟨hcd, hpt, fun p _ ↦ (hpt p).2.2.2.2.2.2⟩

/-- **Non-slip failure for nonzero uniform flows**: for any `AirfoilProfile` $P$ and any nonzero
velocity $(u_1, u_2) \ne (0, 0)$, the linear potential $(x, y) \mapsto u_1 x + u_2 y$ fails the
airfoil slip boundary condition `SatisfiesAirfoilSlipBC P`. -/
theorem not_satisfiesAirfoilSlipBC_linear_of_ne_zero (P : AirfoilProfile) {u₁ u₂ : ℝ}
    (hu : (u₁, u₂) ≠ (0, 0)) :
    ¬ SatisfiesAirfoilSlipBC P (fun p : ℝ × ℝ ↦ u₁ * p.1 + u₂ * p.2) := by
  intro hbc
  have hgrad : ∀ q : ℝ × ℝ,
      potentialGrad (fun p : ℝ × ℝ ↦ u₁ * p.1 + u₂ * p.2) q = (u₁, u₂) := by
    intro q
    rw [potentialGrad_def, partialX_linear, partialY_linear]
  have h1 := hbc 1
  rw [hgrad, airfoilUnitNormal_def] at h1
  simp only [abs_one, lt_self_iff_false, ↓reduceIte, mul_zero, mul_one, zero_add] at h1
  have hu1 : u₁ ≠ 0 := by
    intro hu10
    exact hu (Prod.ext hu10 h1)
  have hex : ∃ x ∈ Set.Ioo (-1 : ℝ) 1, deriv P.f x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hmvt := exists_hasDerivAt_eq_slope P.f (deriv P.f) zero_lt_one
      P.smooth.continuous.continuousOn fun c _ ↦ (P.smooth.differentiable (by simp) c).hasDerivAt
    rcases hmvt with ⟨c, hc, hderiv⟩
    have hcIoo : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
    rw [hnone c hcIoo, P.eval_one, zero_sub, sub_zero, div_one] at hderiv
    have hpos := P.pos_on_Ioo 0 ⟨by norm_num, by norm_num⟩
    linarith
  rcases hex with ⟨x, hx, hfx⟩
  have hax : |x| < 1 := abs_lt.mpr hx
  have hxbc := hbc x
  rw [hgrad, airfoilUnitNormal_def] at hxbc
  simp only [hax, ↓reduceIte, h1] at hxbc
  have hprod : u₁ * (-deriv P.f x / Real.sqrt (1 + deriv P.f x ^ 2)) = 0 := by linarith
  have hsq : Real.sqrt (1 + deriv P.f x ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rcases mul_eq_zero.mp hprod with hzu | hzn
  · exact hu1 hzu
  · exact hfx (neg_eq_zero.mp ((div_eq_zero_iff.mp hzn).resolve_right hsq))

/-- Concrete supersonic witness on `airBernoulliEOS` and `parabolicAirfoil`:
uniform flow $\varphi(x, y) = 2x$ has $q = 2 \in (q_{\mathrm{cr}}, q_{\max})$, $M > 1$, positive
hyperbolic discriminant $\Delta > 0$, solves `steadyPotentialOp` everywhere on
`airfoilDomain parabolicAirfoil`, and fails the slip boundary condition. -/
theorem airBernoulliEOS_supersonic_witness :
    let φ := uniformPotential 2
    (∀ p : ℝ × ℝ,
      potentialSpeed φ p = 2 ∧
      1 < machNumber airBernoulliEOS φ p ∧
      0 < steadyPotentialDiscriminant airBernoulliEOS φ p ∧
      steadyPotentialOp airBernoulliEOS φ p = 0) ∧
    ¬ SatisfiesAirfoilSlipBC parabolicAirfoil φ := by
  have hK : (2 : ℝ) ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax := by
    rw [airBernoulliEOS_qCr, airBernoulliEOS_qMax]
    refine ⟨by norm_num, ?_⟩
    have h46 : (2 : ℝ) ^ 2 < 6 := by norm_num
    exact Real.lt_sqrt_of_sq_lt h46
  have hsol := uniformSupersonicPotential_solves_globally airBernoulliEOS hK parabolicAirfoil
  refine ⟨fun p ↦ ?_, ?_⟩
  · have hp := hsol.2.1 p
    have hIoo : potentialSpeed (uniformPotential 2) p ∈ Set.Ioo 0 airBernoulliEOS.qMax := by
      rw [hp.1, airBernoulliEOS_qMax]
      refine ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩
    have hdisc : 0 < steadyPotentialDiscriminant airBernoulliEOS (uniformPotential 2) p :=
      (steadyPotentialDiscriminant_pos_iff hIoo).mpr ⟨hp.2.2.1, hp.2.1⟩
    exact ⟨hp.1, hp.2.2.1, hdisc, hp.2.2.2.2.2.2⟩
  · have hlin : uniformPotential 2 = fun p : ℝ × ℝ ↦ 2 * p.1 + 0 * p.2 := by
      ext p; simp
    rw [hlin]
    exact not_satisfiesAirfoilSlipBC_linear_of_ne_zero parabolicAirfoil (by norm_num)

/-- Concrete subsonic/elliptic negative witness on `airBernoulliEOS`:
uniform flow $\varphi(x, y) = \frac{1}{2} x$ has $q = 1/2 < q_{\mathrm{cr}} = 1$, $M < 1$, and
strictly negative discriminant $\Delta < 0$. -/
theorem airBernoulliEOS_subsonic_witness (p : ℝ × ℝ) :
    potentialSpeed (uniformPotential (1 / 2)) p = 1 / 2 ∧
      machNumber airBernoulliEOS (uniformPotential (1 / 2)) p < 1 ∧
      steadyPotentialDiscriminant airBernoulliEOS (uniformPotential (1 / 2)) p < 0 := by
  have hpx : partialX (uniformPotential (1 / 2)) = fun _ ↦ 1 / 2 := by
    ext q
    have hlin : uniformPotential (1 / 2) = fun r : ℝ × ℝ ↦ (1 / 2 : ℝ) * r.1 + 0 * r.2 := by
      ext r; simp
    rw [hlin]
    exact partialX_linear (1 / 2) 0 q
  have hpy : partialY (uniformPotential (1 / 2)) = fun _ ↦ 0 := by
    ext q
    have hlin : uniformPotential (1 / 2) = fun r : ℝ × ℝ ↦ (1 / 2 : ℝ) * r.1 + 0 * r.2 := by
      ext r; simp
    rw [hlin]
    exact partialY_linear (1 / 2) 0 q
  have hspd : potentialSpeed (uniformPotential (1 / 2)) p = 1 / 2 := by
    rw [potentialSpeed_def, flowSpeed_def, hpx, hpy]
    simp
  have hIoo : potentialSpeed (uniformPotential (1 / 2)) p ∈ Set.Ioo 0 airBernoulliEOS.qMax := by
    rw [hspd, airBernoulliEOS_qMax]
    exact ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hsub : potentialSpeed (uniformPotential (1 / 2)) p < airBernoulliEOS.qCr := by
    rw [hspd, airBernoulliEOS_qCr]; norm_num
  have hM : machNumber airBernoulliEOS (uniformPotential (1 / 2)) p < 1 := by
    rw [machNumber_def]
    exact (airBernoulliEOS.subsonic_iff _ hIoo).mpr hsub
  exact ⟨hspd, hM, (steadyPotentialDiscriminant_lt_zero_iff hIoo).mpr ⟨hM, hsub⟩⟩

end AirfoilBenchmarks

end Papers.arxiv_2312_17408
