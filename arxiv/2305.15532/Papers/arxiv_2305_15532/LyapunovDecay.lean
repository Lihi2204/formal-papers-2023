module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Papers.arxiv_2305_15532.CauchyWellPosedness
public import Papers.arxiv_2305_15532.DecayOptimization
public import Papers.arxiv_2305_15532.IntervalEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Exponential Lyapunov Stabilization of the Linearized KdV--KdV Delay System

This module formalizes the composite Morawetz--transport Lyapunov functional, its two-sided energy
equivalence, the time derivatives along classical trajectories, the differential inequality
$V'(t) + \lambda V(t) \le 0$, and global exponential stabilization for all mild trajectories of the
linearized KdV--KdV system with time-varying boundary delay from Capistrano-Filho, Chentouf,
Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`).

## Main declarations

* `lyapunovV1`, `lyapunovV2`, `lyapunovFunctional`, `lyapunovPrefactor`: the spatial multiplier
  functional $V_1(u) = \int_0^L x \eta \omega\,dx$, the delay transport functional
  $V_2(u) = \frac{|\beta|}{2} \tau(t) \int_0^1 (1 - \rho) z(\rho)^2\,d\rho$, the composite
  Lyapunov functional $V = E + \mu_1 V_1 + \mu_2 V_2$, and the prefactor
  $\zeta = \frac{1 + \max\{\mu_1 L, \mu_2\}}{1 - \max\{\mu_1 L, \mu_2\}}$.
* `abs_lyapunovV1_le`, `lyapunovV2_bounds`, `lyapunovFunctional_bounds`,
  `one_sub_mul_totalEnergy_le_lyapunovFunctional`: Young-type perturbation bounds and two-sided
  equivalence between $V(t)$ and $E(t)$.
* `hasDerivWithinAt_totalEnergy_on_classical`, `hasDerivWithinAt_lyapunovV1_on_classical`,
  `hasDerivWithinAt_lyapunovV2_on_classical`: exact right-hand derivatives of $E(t)$, $V_1(t)$,
  and $V_2(t)$ on $[0, \infty)$ along classical trajectories in $D(A(0))$.
* `lyapunovFunctional_deriv_add_mul_le_on_classical`, `lyapunovFunctional_le_exp_neg_on_classical`,
  `lyapunovFunctional_le_exp_neg_of_psiMatrix_nonpos`: the decomposition
  $V'(t) + \lambda V(t) \le M + S_1 + S_2 \le 0$, exponential decay on classical solutions, and
  density extension to all mild solutions in $H = \mathrm{PhaseSpace}\,L$.
* `totalEnergy_le_exp_neg_of_psiMatrix_nonpos`, `kdv_linear_exponential_stabilization`,
  `totalEnergy_le_exp_neg_combinedDecayRate`, `totalEnergy_le_exp_neg_mu2Companion_of_lt_one`,
  `totalEnergy_le_exp_neg_optimalDecayRate`: parametric exponential stabilization, unconditional
  stabilization for $0 < L < \sqrt{3}\pi$ (including $\beta = 0$), and stabilization at the
  globally optimal decay rate $\lambda(\mu_1^*)$ when $\beta \ne 0$.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Main linear stabilization theorem (`\label{th:Lyapunov0}`, `\label{eq:r}`, `\label{eq:lambda}`,
    Section 1.3): `lyapunovPrefactor`, `kdv_linear_exponential_stabilization`.
  * Composite Lyapunov functional and energy equivalence (`\label{eq:EquivEV}`, Section 3.1):
    `lyapunovV1`, `lyapunovV2`, `lyapunovFunctional`, `abs_lyapunovV1_le`, `lyapunovV2_bounds`,
    `lyapunovFunctional_bounds`, `one_sub_mul_totalEnergy_le_lyapunovFunctional`.
  * Time derivatives of $E(t)$, $V_1(t)$, and $V_2(t)$ (`\label{I_1}`, `\label{I_2}`,
    `\label{V_2'}`, Section 3.1): `hasDerivWithinAt_totalEnergy_on_classical`,
    `hasDerivWithinAt_lyapunovV1_on_classical`, `hasDerivWithinAt_lyapunovV2_on_classical`.
  * Differential inequality $V'(t) + \lambda V(t) \le 0$ and Gronwall estimate (Section 3.1):
    `lyapunovFunctional_deriv_add_mul_le_on_classical`,
    `lyapunovFunctional_le_exp_neg_of_psiMatrix_nonpos`,
    `totalEnergy_le_exp_neg_of_psiMatrix_nonpos`.
  * Companion $(\mu_1, \mu_2)$ stabilization and optimal decay stabilization (`\label{llllll}`,
    Section 3.2 and Section 4.1(6)): `totalEnergy_le_exp_neg_combinedDecayRate`,
    `totalEnergy_le_exp_neg_mu2Companion_of_lt_one`, `totalEnergy_le_exp_neg_optimalDecayRate`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Lyapunov Functional and Two-Sided Energy Equivalence -/

/-- The spatial Morawetz multiplier functional `V₁(u) = ∫_0^L x η(x) ω(x) dx` on `PhaseSpace L`. -/
def lyapunovV1 {L : ℝ} (u : PhaseSpace L) : ℝ :=
  ⟪u.fst.fst, coordMulL2L L u.fst.snd⟫_ℝ

/-- Definitional formula for `lyapunovV1`. -/
theorem lyapunovV1_def {L : ℝ} (u : PhaseSpace L) :
    lyapunovV1 u = ⟪u.fst.fst, coordMulL2L L u.fst.snd⟫_ℝ := by rfl

@[simp]
theorem lyapunovV1_zero {L : ℝ} : lyapunovV1 (0 : PhaseSpace L) = 0 := by simp [lyapunovV1_def]

/-- Integral representation of `lyapunovV1` over `(0, L)`. -/
theorem lyapunovV1_eq_integral {L : ℝ} (u : PhaseSpace L) :
    lyapunovV1 u = ∫ x in Ioo (0 : ℝ) L, x * u.fst.fst x * u.fst.snd x := by
  rw [lyapunovV1_def, inner_coordMulL2L_eq_integral]

/-- The delay transport Lyapunov functional
`V₂(u) = (|β| / 2) * τ_t * ∫_0^1 (1 - ρ) z(ρ)² dρ` on `PhaseSpace L`. -/
def lyapunovV2 {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) : ℝ :=
  (|β| / 2) * τ_t * ⟪u.snd, oneSubRhoMulL u.snd⟫_ℝ

/-- Definitional formula for `lyapunovV2`. -/
theorem lyapunovV2_def {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) :
    lyapunovV2 β τ_t u = (|β| / 2) * τ_t * ⟪u.snd, oneSubRhoMulL u.snd⟫_ℝ := by rfl

@[simp]
theorem lyapunovV2_zero {L : ℝ} (β τ_t : ℝ) : lyapunovV2 β τ_t (0 : PhaseSpace L) = 0 := by
  simp [lyapunovV2_def]

/-- Integral representation of `lyapunovV2` over `(0, 1)`. -/
theorem lyapunovV2_eq_integral {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) :
    lyapunovV2 β τ_t u = (|β| / 2) * τ_t * ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * (u.snd ρ) ^ 2 := by
  rw [lyapunovV2_def, inner_oneSubRhoMulL_self_eq_integral]

/-- The composite Lyapunov functional `V(u) = E(u) + μ₁ V₁(u) + μ₂ V₂(u)` on `PhaseSpace L`. -/
def lyapunovFunctional {L : ℝ} (β τ_t μ₁ μ₂ : ℝ) (u : PhaseSpace L) : ℝ :=
  totalEnergy β τ_t u + μ₁ * lyapunovV1 u + μ₂ * lyapunovV2 β τ_t u

/-- Definitional formula for `lyapunovFunctional`. -/
theorem lyapunovFunctional_def {L : ℝ} (β τ_t μ₁ μ₂ : ℝ) (u : PhaseSpace L) :
    lyapunovFunctional β τ_t μ₁ μ₂ u =
      totalEnergy β τ_t u + μ₁ * lyapunovV1 u + μ₂ * lyapunovV2 β τ_t u := by rfl

@[simp]
theorem lyapunovFunctional_zero {L : ℝ} (β τ_t μ₁ μ₂ : ℝ) :
    lyapunovFunctional β τ_t μ₁ μ₂ (0 : PhaseSpace L) = 0 := by simp [lyapunovFunctional_def]

/-- The energy-equivalence prefactor `(1 + max (μ₁ * L) μ₂) / (1 - max (μ₁ * L) μ₂)`. -/
def lyapunovPrefactor (L μ₁ μ₂ : ℝ) : ℝ :=
  (1 + max (μ₁ * L) μ₂) / (1 - max (μ₁ * L) μ₂)

/-- Definitional formula for `lyapunovPrefactor`. -/
theorem lyapunovPrefactor_def (L μ₁ μ₂ : ℝ) :
    lyapunovPrefactor L μ₁ μ₂ = (1 + max (μ₁ * L) μ₂) / (1 - max (μ₁ * L) μ₂) := by rfl

/-- Lower bound `1 ≤ lyapunovPrefactor L μ₁ μ₂` whenever `0 ≤ max (μ₁ * L) μ₂ < 1`. -/
theorem one_le_lyapunovPrefactor {L μ₁ μ₂ : ℝ} (hnn : 0 ≤ max (μ₁ * L) μ₂)
    (hlt : max (μ₁ * L) μ₂ < 1) : 1 ≤ lyapunovPrefactor L μ₁ μ₂ := by
  rw [lyapunovPrefactor_def, one_le_div (sub_pos.mpr hlt)]; linarith

/-- Strict positivity of `lyapunovPrefactor L μ₁ μ₂` whenever `0 ≤ max (μ₁ * L) μ₂ < 1`. -/
theorem lyapunovPrefactor_pos {L μ₁ μ₂ : ℝ} (hnn : 0 ≤ max (μ₁ * L) μ₂)
    (hlt : max (μ₁ * L) μ₂ < 1) : 0 < lyapunovPrefactor L μ₁ μ₂ :=
  zero_lt_one.trans_le (one_le_lyapunovPrefactor hnn hlt)

/-- Cauchy--Schwarz and Young bound `|V₁(u)| ≤ (L / 2) * ‖u.fst‖ ^ 2` for `0 ≤ L`. -/
theorem abs_lyapunovV1_le {L : ℝ} (hL : 0 ≤ L) (u : PhaseSpace L) :
    |lyapunovV1 u| ≤ (L / 2) * ‖u.fst‖ ^ 2 := by
  rw [lyapunovV1_def, WithLp.prod_norm_sq_eq_of_L2]
  have hcs := abs_real_inner_le_norm u.fst.fst (coordMulL2L L u.fst.snd)
  have hmul : ‖coordMulL2L L u.fst.snd‖ ≤ L * ‖u.fst.snd‖ := by
    simpa [abs_of_nonneg hL] using norm_coordMulL2L_le L u.fst.snd
  have hyoung : 2 * (‖u.fst.fst‖ * ‖u.fst.snd‖) ≤ ‖u.fst.fst‖ ^ 2 + ‖u.fst.snd‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u.fst.fst‖ - ‖u.fst.snd‖)]
  calc
    |⟪u.fst.fst, coordMulL2L L u.fst.snd⟫_ℝ| ≤ ‖u.fst.fst‖ * (L * ‖u.fst.snd‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left hmul (norm_nonneg _))
    _ = (L / 2) * (2 * (‖u.fst.fst‖ * ‖u.fst.snd‖)) := by ring
    _ ≤ (L / 2) * (‖u.fst.fst‖ ^ 2 + ‖u.fst.snd‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hyoung (by positivity)

/-- Two-sided bounds `0 ≤ V₂(u) ≤ (|β| / 2) * τ_t * ‖u.snd‖ ^ 2` for `0 ≤ τ_t`. -/
theorem lyapunovV2_bounds {L : ℝ} (β : ℝ) {τ_t : ℝ} (hτ : 0 ≤ τ_t) (u : PhaseSpace L) :
    0 ≤ lyapunovV2 β τ_t u ∧ lyapunovV2 β τ_t u ≤ (|β| / 2) * τ_t * ‖u.snd‖ ^ 2 := by
  obtain ⟨h0, h1⟩ := inner_oneSubRhoMulL_bounds u.snd
  have hc : 0 ≤ (|β| / 2) * τ_t := by positivity
  rw [lyapunovV2_def]
  exact ⟨mul_nonneg hc h0, mul_le_mul_of_nonneg_left h1 hc⟩

/-- Combined perturbation bound
`|μ₁ * V₁(u) + μ₂ * V₂(u)| ≤ max (μ₁ * L) μ₂ * E(u)` for `0 ≤ L`, `0 ≤ τ_t`, `0 ≤ μ₁`, `0 ≤ μ₂`. -/
theorem abs_lyapunov_perturbation_le {L : ℝ} (β : ℝ) {τ_t μ₁ μ₂ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ_t) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (u : PhaseSpace L) :
    |μ₁ * lyapunovV1 u + μ₂ * lyapunovV2 β τ_t u| ≤ max (μ₁ * L) μ₂ * totalEnergy β τ_t u := by
  obtain ⟨hv2_nn, hv2_le⟩ := lyapunovV2_bounds β hτ u
  have hv1 := abs_lyapunovV1_le hL u
  have he1 : 0 ≤ (1 / 2 : ℝ) * ‖u.fst‖ ^ 2 := by positivity
  have he2 : 0 ≤ (|β| / 2) * τ_t * ‖u.snd‖ ^ 2 := by positivity
  calc
    |μ₁ * lyapunovV1 u + μ₂ * lyapunovV2 β τ_t u|
        ≤ |μ₁ * lyapunovV1 u| + |μ₂ * lyapunovV2 β τ_t u| := abs_add_le _ _
    _ = μ₁ * |lyapunovV1 u| + μ₂ * lyapunovV2 β τ_t u := by
      rw [abs_mul, abs_of_nonneg hμ₁, abs_of_nonneg (mul_nonneg hμ₂ hv2_nn)]
    _ ≤ μ₁ * ((L / 2) * ‖u.fst‖ ^ 2) + μ₂ * ((|β| / 2) * τ_t * ‖u.snd‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hv1 hμ₁) (mul_le_mul_of_nonneg_left hv2_le hμ₂)
    _ = (μ₁ * L) * ((1 / 2 : ℝ) * ‖u.fst‖ ^ 2) + μ₂ * ((|β| / 2) * τ_t * ‖u.snd‖ ^ 2) := by ring
    _ ≤ max (μ₁ * L) μ₂ * ((1 / 2 : ℝ) * ‖u.fst‖ ^ 2) +
          max (μ₁ * L) μ₂ * ((|β| / 2) * τ_t * ‖u.snd‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) he1)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he2)
    _ = max (μ₁ * L) μ₂ * totalEnergy β τ_t u := by rw [totalEnergy_def]; ring

/-- Two-sided energy equivalence
`(1 - max (μ₁ * L) μ₂) * E(u) ≤ V(u) ≤ (1 + max (μ₁ * L) μ₂) * E(u)`
for `0 ≤ L`, `0 ≤ τ_t`, `0 ≤ μ₁`, and `0 ≤ μ₂`. -/
theorem lyapunovFunctional_bounds {L : ℝ} (β : ℝ) {τ_t μ₁ μ₂ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ_t) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (u : PhaseSpace L) :
    (1 - max (μ₁ * L) μ₂) * totalEnergy β τ_t u ≤ lyapunovFunctional β τ_t μ₁ μ₂ u ∧
      lyapunovFunctional β τ_t μ₁ μ₂ u ≤ (1 + max (μ₁ * L) μ₂) * totalEnergy β τ_t u := by
  obtain ⟨hlow, hhigh⟩ := abs_le.mp (abs_lyapunov_perturbation_le β hL hτ hμ₁ hμ₂ u)
  rw [lyapunovFunctional_def]; exact ⟨by linarith, by linarith⟩

/-- Sharper lower bound `(1 - μ₁ * L) * E(u) ≤ V(u)` using `0 ≤ μ₂ * V₂(u)`, valid for all
`0 ≤ μ₂` even when `μ₂ ≥ 1`. -/
theorem one_sub_mul_totalEnergy_le_lyapunovFunctional {L : ℝ} (β : ℝ) {τ_t μ₁ μ₂ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ_t) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (u : PhaseSpace L) :
    (1 - μ₁ * L) * totalEnergy β τ_t u ≤ lyapunovFunctional β τ_t μ₁ μ₂ u := by
  have hv1 : -(L / 2) * ‖u.fst‖ ^ 2 ≤ lyapunovV1 u := by
    linarith [(abs_le.mp (abs_lyapunovV1_le hL u)).1]
  have hv1_mul : -(μ₁ * L) * ((1 / 2 : ℝ) * ‖u.fst‖ ^ 2) ≤ μ₁ * lyapunovV1 u := by
    linarith [mul_le_mul_of_nonneg_left hv1 hμ₁]
  have hv2_nn : 0 ≤ μ₂ * lyapunovV2 β τ_t u := mul_nonneg hμ₂ (lyapunovV2_bounds β hτ u).1
  have hdel_nn : 0 ≤ (μ₁ * L) * ((|β| / 2) * τ_t * ‖u.snd‖ ^ 2) := by positivity
  rw [lyapunovFunctional_def, totalEnergy_def]; linarith

/-! ### Section 2: Continuity and Derivatives of `E(t)`, `V₁(t)`, and `V₂(t)` Along Classical
Solutions -/

private lemma continuous_totalEnergy_pair {L : ℝ} (β : ℝ) :
    Continuous (fun p : ℝ × PhaseSpace L ↦ totalEnergy β p.1 p.2) := by
  have hfst : Continuous (fun p : ℝ × PhaseSpace L ↦ p.2.fst) :=
    (WithLp.fstL 2 ℝ (PairL2 L) DelayL2).continuous.comp continuous_snd
  have hsnd : Continuous (fun p : ℝ × PhaseSpace L ↦ p.2.snd) :=
    (WithLp.sndL 2 ℝ (PairL2 L) DelayL2).continuous.comp continuous_snd
  have heq : (fun p : ℝ × PhaseSpace L ↦ totalEnergy β p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * ‖p.2.fst‖ ^ 2 + (|β| / 2) * p.1 * ‖p.2.snd‖ ^ 2 :=
    funext fun p ↦ totalEnergy_def β p.1 p.2
  rw [heq]
  exact (continuous_const.mul (hfst.norm.pow 2)).add
    ((continuous_const.mul continuous_fst).mul (hsnd.norm.pow 2))

private lemma continuous_lyapunovV1 {L : ℝ} : Continuous (lyapunovV1 (L := L)) := by
  have hfst : Continuous (fun u : PhaseSpace L ↦ u.fst) :=
    (WithLp.fstL 2 ℝ (PairL2 L) DelayL2).continuous
  have h1 : Continuous (fun u : PhaseSpace L ↦ u.fst.fst) :=
    (WithLp.fstL 2 ℝ (SpatialL2 L) (SpatialL2 L)).continuous.comp hfst
  have h2 : Continuous (fun u : PhaseSpace L ↦ coordMulL2L L u.fst.snd) :=
    (coordMulL2L L).continuous.comp
      ((WithLp.sndL 2 ℝ (SpatialL2 L) (SpatialL2 L)).continuous.comp hfst)
  exact h1.inner h2

private lemma continuous_lyapunovV2_pair {L : ℝ} (β : ℝ) :
    Continuous (fun p : ℝ × PhaseSpace L ↦ lyapunovV2 β p.1 p.2) := by
  have hsnd : Continuous (fun p : ℝ × PhaseSpace L ↦ p.2.snd) :=
    (WithLp.sndL 2 ℝ (PairL2 L) DelayL2).continuous.comp continuous_snd
  have hmul : Continuous (fun p : ℝ × PhaseSpace L ↦ oneSubRhoMulL p.2.snd) :=
    oneSubRhoMulL.continuous.comp hsnd
  exact (continuous_const.mul continuous_fst).mul (hsnd.inner hmul)

private lemma continuous_lyapunovFunctional_pair {L : ℝ} (β μ₁ μ₂ : ℝ) :
    Continuous (fun p : ℝ × PhaseSpace L ↦ lyapunovFunctional β p.1 μ₁ μ₂ p.2) := by
  have hE := continuous_totalEnergy_pair (L := L) β
  have hV1 : Continuous (fun p : ℝ × PhaseSpace L ↦ lyapunovV1 p.2) :=
    continuous_lyapunovV1.comp continuous_snd
  have hV2 := continuous_lyapunovV2_pair (L := L) β
  exact ((hE.add ((continuous_const (y := μ₁)).mul hV1)).add
    ((continuous_const (y := μ₂)).mul hV2))

private lemma inner_coordMulL2L_comm (L : ℝ) (u v : SpatialL2 L) :
    ⟪u, coordMulL2L L v⟫_ℝ = ⟪v, coordMulL2L L u⟫_ℝ := by
  rw [inner_coordMulL2L_eq_integral, inner_coordMulL2L_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma inner_oneSubRhoMulL_comm (u v : DelayL2) :
    ⟪u, oneSubRhoMulL v⟫_ℝ = ⟪v, oneSubRhoMulL u⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneSubRhoMulL_ae v, oneSubRhoMulL_ae u] with ρ hv hu
  simp only [RCLike.inner_apply, conj_trivial, hv, hu]; ring

private lemma hasDerivWithinAt_tau {M d : ℝ} {τ : ℝ → ℝ} (hτ : IsAdmissibleDelay M d τ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt τ (derivWithin τ (Ici (0 : ℝ)) t) (Ici (0 : ℝ)) t :=
  ((hτ.contDiffOn.differentiableOn (by simp)) t ht).hasDerivWithinAt

private lemma classical_pointwise_step {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t) :
    kdvLinearMildSol hL hτ hgain u₀ t ∈ kdvDelayDomain hL α β ∧
      ∀ (η ω : SpatialH3 L) (z : DelayH1),
        h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst →
        h3ValueL ω = (kdvLinearMildSol hL hτ hgain u₀ t).fst.snd →
        delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd →
        h3ToH1L η ∈ SpatialH01Submodule L ∧ h3ToH1L ω ∈ SpatialH01Submodule L ∧
          h3DerivTrace0 hL η = 0 ∧ delayTrace0 z = h3DerivTraceL hL η ∧
          h3DerivTraceL hL ω = -α * h3DerivTraceL hL η + β * delayTrace1 z ∧
          HasDerivWithinAt (kdvLinearMildSol hL hτ hgain u₀)
            (WithLp.toLp 2
              (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η),
                delayTransportMulL (τ t) (derivWithin τ (Ici (0 : ℝ)) t) (delayDerivL z)))
            (Ici (0 : ℝ)) t := by
  obtain ⟨_, _, _, _, u', _, hder⟩ :=
    (isKdvGlobalClassicalSolution_def hL α β τ u₀ _).mp
      (isKdvGlobalClassicalSolution_kdvLinearMildSol hL hτ hgain hu₀)
  obtain ⟨hd, hu_dom, hu'_eq⟩ := hder t ht
  have hu_mem : kdvLinearMildSol hL hτ hgain u₀ t ∈ kdvDelayDomain hL α β := by simpa using hu_dom
  refine ⟨hu_mem, fun η ω z hη hω hz ↦ ?_⟩
  obtain ⟨η₀, ω₀, z₀, hη₀, hω₀, hz₀, h0η₀, h0ω₀, hd0₀, htr₀, hbc₀⟩ :=
    (mem_kdvDelayDomain_iff hL α β _).mp hu_mem
  have hη_eq : η₀ = η := h3ValueL_injective (hη₀.trans hη.symm)
  have hω_eq : ω₀ = ω := h3ValueL_injective (hω₀.trans hω.symm)
  have hz_eq : z₀ = z := delayValueL_injective (hz₀.trans hz.symm)
  subst hη_eq hω_eq hz_eq
  rw [kdvDelayOp_apply_of_lift hL α β (τ t) (derivWithin τ (Ici (0 : ℝ)) t)
    ⟨_, hu_dom⟩ η₀ ω₀ z₀ hη₀ hω₀ hz₀] at hu'_eq
  rw [hu'_eq] at hd
  exact ⟨h0η₀, h0ω₀, hd0₀, htr₀, hbc₀, hd⟩

/-- Exact right-hand time derivative of `totalEnergy` on `[0, ∞)` along any classical trajectory
starting in `kdvDelayDomain hL α β`:
`E'(t) = (1 / 2) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici 0) t)) η_x(t, L) z(t, 1)`. -/
theorem hasDerivWithinAt_totalEnergy_on_classical {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t)
    {η : SpatialH3 L} {z : DelayH1}
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    HasDerivWithinAt
      (fun s ↦ totalEnergy β (τ s) (kdvLinearMildSol hL hτ hgain u₀ s))
      ((1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici (0 : ℝ)) t))
        (h3DerivTraceL hL η) (delayTrace1 z))
      (Ici (0 : ℝ)) t := by
  set u := kdvLinearMildSol hL hτ hgain u₀
  set dτ_t := derivWithin τ (Ici (0 : ℝ)) t
  obtain ⟨hu_mem, hstep⟩ := classical_pointwise_step hL hτ hgain hu₀ ht
  obtain ⟨_, ω, _, _, hω, _, _, _, _, _, _⟩ := (mem_kdvDelayDomain_iff hL α β (u t)).mp hu_mem
  obtain ⟨h0η, h0ω, hd0, htr0, hbc, hu_der⟩ := hstep η ω z hη hω hz
  have hp1 : HasDerivWithinAt (fun s ↦ (u s).fst)
      (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η))
      (Ici (0 : ℝ)) t :=
    (WithLp.fstL 2 ℝ (PairL2 L) DelayL2).hasFDerivAt.comp_hasDerivWithinAt t hu_der
  have hp2 : HasDerivWithinAt (fun s ↦ (u s).snd)
      (delayTransportMulL (τ t) dτ_t (delayDerivL z)) (Ici (0 : ℝ)) t :=
    (WithLp.sndL 2 ℝ (PairL2 L) DelayL2).hasFDerivAt.comp_hasDerivWithinAt t hu_der
  have hfst_sq : HasDerivWithinAt (fun s ↦ ‖(u s).fst‖ ^ 2)
      (2 * ⟪(WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω,
        -h3Deriv1L2L η - h3Deriv3L2L η) : PairL2 L), (u t).fst⟫_ℝ) (Ici (0 : ℝ)) t :=
    ((hp1.inner ℝ hp1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (u s).fst).symm)
      (real_inner_self_eq_norm_sq (u t).fst).symm).congr_deriv
      (by rw [real_inner_comm (u t).fst]; ring)
  have hsnd_sq : HasDerivWithinAt (fun s ↦ ‖(u s).snd‖ ^ 2)
      (2 * ⟪delayTransportMulL (τ t) dτ_t (delayDerivL z), (u t).snd⟫_ℝ) (Ici (0 : ℝ)) t :=
    ((hp2.inner ℝ hp2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (u s).snd).symm)
      (real_inner_self_eq_norm_sq (u t).snd).symm).congr_deriv
      (by rw [real_inner_comm (u t).snd]; ring)
  have hcomb := ((hfst_sq.const_mul (1 / 2 : ℝ)).add
    (((hasDerivWithinAt_tau hτ ht).const_mul (|β| / 2)).mul hsnd_sq)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ totalEnergy_def β (τ s) (u s))
    (totalEnergy_def β (τ t) (u t))
  refine hcomb.congr_deriv ?_
  have hsp : ⟪(WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω,
        -h3Deriv1L2L η - h3Deriv3L2L η) : PairL2 L), (u t).fst⟫_ℝ =
      h3DerivTraceL hL η * (-α * h3DerivTraceL hL η + β * delayTrace1 z) := by
    rw [WithLp.prod_inner_apply]
    change ⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, (u t).fst.fst⟫_ℝ +
      ⟪-h3Deriv1L2L η - h3Deriv3L2L η, (u t).fst.snd⟫_ℝ = _
    rw [← hη, ← hω, inner_kdvLinear_symm_eq hL h0η h0ω hd0, hbc]
  have hdel : 2 * τ t * ⟪delayTransportMulL (τ t) dτ_t (delayDerivL z), (u t).snd⟫_ℝ =
      (dτ_t - 1) * (delayTrace1 z) ^ 2 + (h3DerivTraceL hL η) ^ 2 -
        dτ_t * ‖delayValueL z‖ ^ 2 := by
    rw [← hz, inner_delayTransportMulL_self (hτ.tau_pos ht).ne' z, htr0]
  have hdel' : (|β| / 2 * τ t) * (2 * ⟪delayTransportMulL (τ t) dτ_t (delayDerivL z),
        (u t).snd⟫_ℝ) =
      (|β| / 2) * ((dτ_t - 1) * (delayTrace1 z) ^ 2 + (h3DerivTraceL hL η) ^ 2 -
        dτ_t * ‖delayValueL z‖ ^ 2) := by
    have h1 := congrArg ((|β| / 2) * ·) hdel
    linarith
  rw [hsp, hdel', ← hz, quadForm2_phiMatrixAt]
  ring

/-- Algebraic rewrite of the boundary quadratic form in `V₁'(t)`:
`(-α * a + β * b) ^ 2 + a ^ 2` equals the `2 × 2` quadratic form with matrix
`[[α ^ 2 + 1, -α * β], [-α * β, β ^ 2]]`. -/
theorem lyapunovV1_boundary_quadForm2 (α β a b : ℝ) :
    (-α * a + β * b) ^ 2 + a ^ 2 =
      quadForm2 (Matrix.of ![![α ^ 2 + 1, -α * β], ![-α * β, β ^ 2]]) a b := by
  simp only [quadForm2_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Exact right-hand time derivative of `lyapunovV1` on `[0, ∞)` along any classical trajectory
starting in `kdvDelayDomain hL α β` (`\label{I_1}` and `\label{I_2}`), expressed in boundary
sum-of-squares form. -/
theorem hasDerivWithinAt_lyapunovV1_on_classical_sum_sq {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t)
    {η ω : SpatialH3 L} {z : DelayH1}
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hω : h3ValueL ω = (kdvLinearMildSol hL hτ hgain u₀ t).fst.snd)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    HasDerivWithinAt
      (fun s ↦ lyapunovV1 (kdvLinearMildSol hL hτ hgain u₀ s))
      ((L / 2) * ((-α * h3DerivTraceL hL η + β * delayTrace1 z) ^ 2 +
          (h3DerivTraceL hL η) ^ 2) +
        (1 / 2 : ℝ) * (‖h3ValueL ω‖ ^ 2 + ‖h3ValueL η‖ ^ 2) -
        (3 / 2 : ℝ) * (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2))
      (Ici (0 : ℝ)) t := by
  set u := kdvLinearMildSol hL hτ hgain u₀
  obtain ⟨_, hstep⟩ := classical_pointwise_step hL hτ hgain hu₀ ht
  obtain ⟨h0η, h0ω, _, _, hbc, hu_der⟩ := hstep η ω z hη hω hz
  let q1 := (WithLp.fstL 2 ℝ (SpatialL2 L) (SpatialL2 L)).comp
    (WithLp.fstL 2 ℝ (PairL2 L) DelayL2)
  let q2 := (coordMulL2L L).comp ((WithLp.sndL 2 ℝ (SpatialL2 L) (SpatialL2 L)).comp
    (WithLp.fstL 2 ℝ (PairL2 L) DelayL2))
  have hq1 : HasDerivWithinAt (fun s ↦ (u s).fst.fst)
      (-h3Deriv1L2L ω - h3Deriv3L2L ω) (Ici (0 : ℝ)) t :=
    q1.hasFDerivAt.comp_hasDerivWithinAt t hu_der
  have hq2 : HasDerivWithinAt (fun s ↦ coordMulL2L L (u s).fst.snd)
      (coordMulL2L L (-h3Deriv1L2L η - h3Deriv3L2L η)) (Ici (0 : ℝ)) t :=
    q2.hasFDerivAt.comp_hasDerivWithinAt t hu_der
  have hin : HasDerivWithinAt (fun s ↦ lyapunovV1 (u s))
      (⟪(u t).fst.fst, coordMulL2L L (-h3Deriv1L2L η - h3Deriv3L2L η)⟫_ℝ +
        ⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, coordMulL2L L (u t).fst.snd⟫_ℝ)
      (Ici (0 : ℝ)) t :=
    hq1.inner ℝ hq2
  refine hin.congr_deriv ?_
  have hI1 : ⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, coordMulL2L L (u t).fst.snd⟫_ℝ =
      (1 / 2 : ℝ) * ‖h3ValueL ω‖ ^ 2 - (3 / 2 : ℝ) * ‖h3Deriv1L2L ω‖ ^ 2 +
        (L / 2) * (-α * h3DerivTraceL hL η + β * delayTrace1 z) ^ 2 := by
    rw [← hω, inner_kdvLinear_coordMul_eq hL h0ω, hbc]
  have hI2 : ⟪(u t).fst.fst, coordMulL2L L (-h3Deriv1L2L η - h3Deriv3L2L η)⟫_ℝ =
      (1 / 2 : ℝ) * ‖h3ValueL η‖ ^ 2 - (3 / 2 : ℝ) * ‖h3Deriv1L2L η‖ ^ 2 +
        (L / 2) * (h3DerivTraceL hL η) ^ 2 := by
    rw [← hη, inner_coordMulL2L_comm, inner_kdvLinear_coordMul_eq hL h0η]
  rw [hI2, hI1]
  ring

/-- Exact right-hand time derivative of `lyapunovV1` on `[0, ∞)` along any classical trajectory
starting in `kdvDelayDomain hL α β` (`\label{I_1}` and `\label{I_2}`), expressed in `quadForm2`
matrix form. -/
theorem hasDerivWithinAt_lyapunovV1_on_classical {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t)
    {η ω : SpatialH3 L} {z : DelayH1}
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hω : h3ValueL ω = (kdvLinearMildSol hL hτ hgain u₀ t).fst.snd)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    HasDerivWithinAt
      (fun s ↦ lyapunovV1 (kdvLinearMildSol hL hτ hgain u₀ s))
      ((L / 2) * quadForm2 (Matrix.of ![![α ^ 2 + 1, -α * β], ![-α * β, β ^ 2]])
          (h3DerivTraceL hL η) (delayTrace1 z) +
        (1 / 2 : ℝ) * ‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2 -
        (3 / 2 : ℝ) * (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2))
      (Ici (0 : ℝ)) t := by
  refine (hasDerivWithinAt_lyapunovV1_on_classical_sum_sq hL hτ hgain hu₀ ht hη hω hz).congr_deriv
    ?_
  rw [lyapunovV1_boundary_quadForm2, WithLp.prod_norm_sq_eq_of_L2, ← hη, ← hω]
  ring

/-- Exact right-hand time derivative of `lyapunovV2` on `[0, ∞)` along any classical trajectory
starting in `kdvDelayDomain hL α β` (`\label{V_2'}`). -/
theorem hasDerivWithinAt_lyapunovV2_on_classical {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t)
    {η : SpatialH3 L} {z : DelayH1}
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    HasDerivWithinAt
      (fun s ↦ lyapunovV2 β (τ s) (kdvLinearMildSol hL hτ hgain u₀ s))
      (-(|β| / 2) *
          (∫ ρ in Ioo (0 : ℝ) 1,
            (1 - derivWithin τ (Ici (0 : ℝ)) t * ρ) * (delayValueL z ρ) ^ 2) +
        (|β| / 2) * (h3DerivTraceL hL η) ^ 2)
      (Ici (0 : ℝ)) t := by
  set u := kdvLinearMildSol hL hτ hgain u₀
  set dτ_t := derivWithin τ (Ici (0 : ℝ)) t
  obtain ⟨hu_mem, hstep⟩ := classical_pointwise_step hL hτ hgain hu₀ ht
  obtain ⟨_, ω, _, _, hω, _, _, _, _, _, _⟩ := (mem_kdvDelayDomain_iff hL α β (u t)).mp hu_mem
  obtain ⟨_, _, _, htr0, _, hu_der⟩ := hstep η ω z hη hω hz
  let p2 := WithLp.sndL 2 ℝ (PairL2 L) DelayL2
  have hp2 : HasDerivWithinAt (fun s ↦ (u s).snd)
      (delayTransportMulL (τ t) dτ_t (delayDerivL z)) (Ici (0 : ℝ)) t :=
    p2.hasFDerivAt.comp_hasDerivWithinAt t hu_der
  have hp2_mul : HasDerivWithinAt (fun s ↦ oneSubRhoMulL (u s).snd)
      (oneSubRhoMulL (delayTransportMulL (τ t) dτ_t (delayDerivL z))) (Ici (0 : ℝ)) t :=
    oneSubRhoMulL.hasFDerivAt.comp_hasDerivWithinAt t hp2
  have hin : HasDerivWithinAt (fun s ↦ ⟪(u s).snd, oneSubRhoMulL (u s).snd⟫_ℝ)
      (2 * ⟪delayTransportMulL (τ t) dτ_t (delayDerivL z), oneSubRhoMulL (delayValueL z)⟫_ℝ)
      (Ici (0 : ℝ)) t := by
    refine (hp2.inner ℝ hp2_mul).congr_deriv ?_
    rw [inner_oneSubRhoMulL_comm (u t).snd, ← hz]; ring
  have hprod := (((hasDerivWithinAt_tau hτ ht).const_mul (|β| / 2)).mul hin).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ lyapunovV2_def β (τ s) (u s))
    (lyapunovV2_def β (τ t) (u t))
  refine hprod.congr_deriv ?_
  have hibp := inner_delayTransportMulL_oneSubRho (dτ_t := dτ_t) (hτ.tau_pos ht).ne' z
  have hmul := congrArg (|β| * ·) hibp
  rw [htr0] at hmul
  rw [← hz]
  dsimp only [dτ_t] at hmul ⊢
  linarith [hmul]

/-! ### Section 3: Lyapunov Differential Inequality `V'(t) + λ V(t) ≤ 0` and Gronwall Decay -/

private lemma integral_one_sub_d_le_derivWithin {M d : ℝ} {τ : ℝ → ℝ}
    (hτ : IsAdmissibleDelay M d τ) {t : ℝ} (ht : 0 ≤ t) (z : DelayH1) :
    (1 - d) * ‖delayValueL z‖ ^ 2 ≤
      ∫ ρ in Ioo (0 : ℝ) 1,
        (1 - derivWithin τ (Ici (0 : ℝ)) t * ρ) * (delayValueL z ρ) ^ 2 := by
  set dτ_t := derivWithin τ (Ici (0 : ℝ)) t
  have hsq : ∫ ρ in Ioo (0 : ℝ) 1, (delayValueL z ρ) ^ 2 = ‖delayValueL z‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq (delayValueL z))
  have hint_sq : Integrable (fun ρ ↦ (delayValueL z ρ) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (delayValueL z))).mp
        (Lp.memLp (delayValueL z))
  have hint_rhs : Integrable (fun ρ ↦ (1 - dτ_t * ρ) * (delayValueL z ρ) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.integrable_mul
      (MemLp.mono' (memLp_top_const (1 + |dτ_t|))
        ((measurable_const.sub (measurable_const.mul measurable_id)).aestronglyMeasurable) ?_)
      (memLp_one_iff_integrable.mpr hint_sq)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [Real.norm_eq_abs]
    calc
      |1 - dτ_t * ρ| ≤ |1| + |dτ_t * ρ| := abs_sub _ _
      _ = 1 + |dτ_t| * ρ := by rw [abs_one, abs_mul, abs_of_pos hρ.1]
      _ ≤ 1 + |dτ_t| := by nlinarith [hρ.2, abs_nonneg dτ_t]
  rw [← hsq, ← integral_const_mul]
  refine integral_mono_ae (hint_sq.const_mul (1 - d)) hint_rhs ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
  exact mul_le_mul_of_nonneg_right
    (hτ.one_sub_d_le_one_sub_derivWithin_mul ht hρ.1.le hρ.2.le) (sq_nonneg _)

/-- Exact right-hand time derivative of `lyapunovFunctional` on `[0, ∞)` along any classical
trajectory starting in `kdvDelayDomain hL α β`. -/
theorem hasDerivWithinAt_lyapunovFunctional_on_classical {L M d α β μ₁ μ₂ : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t)
    {η ω : SpatialH3 L} {z : DelayH1}
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hω : h3ValueL ω = (kdvLinearMildSol hL hτ hgain u₀ t).fst.snd)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    HasDerivWithinAt
      (fun s ↦ lyapunovFunctional β (τ s) μ₁ μ₂ (kdvLinearMildSol hL hτ hgain u₀ s))
      ((1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici (0 : ℝ)) t))
          (h3DerivTraceL hL η) (delayTrace1 z) +
        μ₁ * ((L / 2) * quadForm2 (Matrix.of ![![α ^ 2 + 1, -α * β], ![-α * β, β ^ 2]])
            (h3DerivTraceL hL η) (delayTrace1 z) +
          (1 / 2 : ℝ) * ‖(kdvLinearMildSol hL hτ hgain u₀ t).fst‖ ^ 2 -
          (3 / 2 : ℝ) * (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2)) +
        μ₂ * (-(|β| / 2) *
            (∫ ρ in Ioo (0 : ℝ) 1,
              (1 - derivWithin τ (Ici (0 : ℝ)) t * ρ) * (delayValueL z ρ) ^ 2) +
          (|β| / 2) * (h3DerivTraceL hL η) ^ 2))
      (Ici (0 : ℝ)) t :=
  ((hasDerivWithinAt_totalEnergy_on_classical hL hτ hgain hu₀ ht hη hz).add
    ((hasDerivWithinAt_lyapunovV1_on_classical hL hτ hgain hu₀ ht hη hω hz).const_mul μ₁)).add
    ((hasDerivWithinAt_lyapunovV2_on_classical hL hτ hgain hu₀ ht hη hz).const_mul μ₂)

/-- Pointwise three-term upper bound `V'(t) + lam * V(t) ≤ M_term + S₁_term + S₂_term` along
classical trajectories, combining `psiMatrix`, the sharp Poincaré--Wirtinger inequality on
`H₀¹(0, L)`, and the delay admissibility bounds `τ(t) ≤ M` and `τ'(t) ≤ d`. -/
theorem lyapunovFunctional_deriv_add_mul_le_on_classical {L M d α β μ₁ μ₂ lam : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hlam : 0 ≤ lam)
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t)
    {η ω : SpatialH3 L} {z : DelayH1}
    (hη : h3ValueL η = (kdvLinearMildSol hL hτ hgain u₀ t).fst.fst)
    (hω : h3ValueL ω = (kdvLinearMildSol hL hτ hgain u₀ t).fst.snd)
    (hz : delayValueL z = (kdvLinearMildSol hL hτ hgain u₀ t).snd) :
    ∃ V' : ℝ,
      HasDerivWithinAt
        (fun s ↦ lyapunovFunctional β (τ s) μ₁ μ₂ (kdvLinearMildSol hL hτ hgain u₀ s))
        V' (Ici (0 : ℝ)) t ∧
      V' + lam * lyapunovFunctional β (τ t) μ₁ μ₂ (kdvLinearMildSol hL hτ hgain u₀ t) ≤
        (1 / 2 : ℝ) * quadForm2 (psiMatrix α β d L μ₁ μ₂)
            (h3DerivTraceL hL η) (delayTrace1 z) +
          ((L ^ 2 / (2 * Real.pi ^ 2)) * (lam * (1 + μ₁ * L) + μ₁) - 3 * μ₁ / 2) *
            (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2) +
          (|β| / 2) * (lam * M + lam * μ₂ * M - μ₂ * (1 - d)) *
            ‖(kdvLinearMildSol hL hτ hgain u₀ t).snd‖ ^ 2 := by
  set u := kdvLinearMildSol hL hτ hgain u₀
  obtain ⟨_, hstep⟩ := classical_pointwise_step hL hτ hgain hu₀ ht
  obtain ⟨h0η, h0ω, _, _, _, _⟩ := hstep η ω z hη hω hz
  refine ⟨_, hasDerivWithinAt_lyapunovFunctional_on_classical hL hτ hgain hu₀ ht hη hω hz, ?_⟩
  have hphi := quadForm2_phiMatrixAt_le_phiMatrix (α := α) (β := β) (hτ.derivWithin_le ht)
    (h3DerivTraceL hL η) (delayTrace1 z)
  have hmat : quadForm2 (Matrix.of ![![α ^ 2 + 1, -α * β], ![-α * β, β ^ 2]])
      (h3DerivTraceL hL η) (delayTrace1 z) =
      (α ^ 2 + 1) * (h3DerivTraceL hL η) ^ 2 -
        2 * α * β * (h3DerivTraceL hL η) * (delayTrace1 z) + β ^ 2 * (delayTrace1 z) ^ 2 := by
    simp only [quadForm2_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hbd : (1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β (derivWithin τ (Ici (0 : ℝ)) t))
        (h3DerivTraceL hL η) (delayTrace1 z) +
      μ₁ * ((L / 2) * quadForm2 (Matrix.of ![![α ^ 2 + 1, -α * β], ![-α * β, β ^ 2]])
        (h3DerivTraceL hL η) (delayTrace1 z)) +
      μ₂ * ((|β| / 2) * (h3DerivTraceL hL η) ^ 2) ≤
      (1 / 2 : ℝ) * quadForm2 (psiMatrix α β d L μ₁ μ₂)
        (h3DerivTraceL hL η) (delayTrace1 z) := by
    rw [quadForm2_psiMatrix, hmat]; linarith [hphi]
  have hw_η : ‖h3ValueL η‖ ^ 2 ≤ (L ^ 2 / Real.pi ^ 2) * ‖h3Deriv1L2L η‖ ^ 2 := by
    rw [← value_h3ToH1L η, ← gradient_h3ToH1L η]; exact norm_sq_value_le_wirtinger hL h0η
  have hw_ω : ‖h3ValueL ω‖ ^ 2 ≤ (L ^ 2 / Real.pi ^ 2) * ‖h3Deriv1L2L ω‖ ^ 2 := by
    rw [← value_h3ToH1L ω, ← gradient_h3ToH1L ω]; exact norm_sq_value_le_wirtinger hL h0ω
  have hfst_wirt : ‖(u t).fst‖ ^ 2 ≤
      (L ^ 2 / Real.pi ^ 2) * (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← hη, ← hω]; linarith [hw_η, hw_ω]
  have hv1_ub : lam * (μ₁ * lyapunovV1 (u t)) ≤ (lam * μ₁ * L / 2) * ‖(u t).fst‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_lyapunovV1_le hL.le (u t)))
      (mul_nonneg hlam hμ₁)
    linarith
  have hS1 : μ₁ * ((1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2 -
        (3 / 2 : ℝ) * (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2)) +
      lam * ((1 / 2 : ℝ) * ‖(u t).fst‖ ^ 2) + lam * (μ₁ * lyapunovV1 (u t)) ≤
      ((L ^ 2 / (2 * Real.pi ^ 2)) * (lam * (1 + μ₁ * L) + μ₁) - 3 * μ₁ / 2) *
        (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hfst_wirt
      (show 0 ≤ (1 / 2 : ℝ) * (lam * (1 + μ₁ * L) + μ₁) by positivity)
    have hrew : (1 / 2 : ℝ) * (lam * (1 + μ₁ * L) + μ₁) *
        ((L ^ 2 / Real.pi ^ 2) * (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2)) =
        (L ^ 2 / (2 * Real.pi ^ 2)) * (lam * (1 + μ₁ * L) + μ₁) *
          (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2) := by ring
    linarith [hv1_ub, hmul, hrew]
  have hτ_le_M : τ t ≤ M := hτ.tau_le_M ht
  have hint_lb := integral_one_sub_d_le_derivWithin hτ ht z
  rw [congrArg norm hz] at hint_lb
  have hdel_der_ub : μ₂ * (-(|β| / 2) *
        ∫ ρ in Ioo (0 : ℝ) 1,
          (1 - derivWithin τ (Ici (0 : ℝ)) t * ρ) * (delayValueL z ρ) ^ 2) ≤
      -(|β| / 2) * (μ₂ * (1 - d)) * ‖(u t).snd‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hint_lb (show 0 ≤ μ₂ * (|β| / 2) by positivity)]
  have hdel_E_ub : lam * ((|β| / 2) * τ t * ‖(u t).snd‖ ^ 2) ≤
      (|β| / 2) * (lam * M) * ‖(u t).snd‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hτ_le_M
      (show 0 ≤ lam * (|β| / 2) * ‖(u t).snd‖ ^ 2 by positivity)]
  have hdel_V2_ub : lam * (μ₂ * lyapunovV2 β (τ t) (u t)) ≤
      (|β| / 2) * (lam * μ₂ * M) * ‖(u t).snd‖ ^ 2 := by
    have hv2M : lyapunovV2 β (τ t) (u t) ≤ (|β| / 2) * M * ‖(u t).snd‖ ^ 2 :=
      (lyapunovV2_bounds β (hτ.tau_pos ht).le (u t)).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτ_le_M (by positivity)) (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hv2M (mul_nonneg hlam hμ₂)]
  rw [lyapunovFunctional_def, totalEnergy_def]
  linarith [hbd, hS1, hdel_der_ub, hdel_E_ub, hdel_V2_ub]

private lemma spatial_coeff_nonpos {L μ₁ lam : ℝ} (hL : 0 < L) (hμ₁ : 0 ≤ μ₁)
    (hlam : lam ≤ spatialDecayBranch L μ₁) :
    (L ^ 2 / (2 * Real.pi ^ 2)) * (lam * (1 + μ₁ * L) + μ₁) - 3 * μ₁ / 2 ≤ 0 := by
  rw [spatialDecayBranch_def, le_div_iff₀ (by positivity : 0 < L ^ 2 * (1 + μ₁ * L))] at hlam
  have hnum : L ^ 2 * (lam * (1 + μ₁ * L) + μ₁) ≤ 3 * Real.pi ^ 2 * μ₁ := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * Real.pi ^ 2)
  have h1 : (L ^ 2 * (lam * (1 + μ₁ * L) + μ₁)) / (2 * Real.pi ^ 2) =
      (L ^ 2 / (2 * Real.pi ^ 2)) * (lam * (1 + μ₁ * L) + μ₁) := by ring
  have h2 : (3 * Real.pi ^ 2 * μ₁) / (2 * Real.pi ^ 2) = 3 * μ₁ / 2 := by
    field_simp [Real.pi_pos.ne']
  linarith

private lemma delay_coeff_nonpos {M d μ₂ lam : ℝ} (hM : 0 < M) (hμ₂ : 0 ≤ μ₂)
    (hlam : lam ≤ μ₂ * (1 - d) / (M * (1 + μ₂))) :
    lam * M + lam * μ₂ * M - μ₂ * (1 - d) ≤ 0 := by
  rw [le_div_iff₀ (by positivity : 0 < M * (1 + μ₂))] at hlam; linarith

/-- Exponential decay `V(t) ≤ V(0) * exp (-lam * t)` along classical solutions in
`kdvDelayDomain hL α β` when `psiMatrix α β d L μ₁ μ₂` is negative semidefinite and
`0 ≤ lam ≤ min (spatialDecayBranch L μ₁) (μ₂ * (1 - d) / (M * (1 + μ₂)))`. -/
theorem lyapunovFunctional_le_exp_neg_on_classical {L M d α β μ₁ μ₂ lam : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hpsi : ∀ a b : ℝ, quadForm2 (psiMatrix α β d L μ₁ μ₂) a b ≤ 0)
    (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ min (spatialDecayBranch L μ₁) (μ₂ * (1 - d) / (M * (1 + μ₂))))
    {u₀ : PhaseSpace L} (hu₀ : u₀ ∈ kdvDelayDomain hL α β) {t : ℝ} (ht : 0 ≤ t) :
    lyapunovFunctional β (τ t) μ₁ μ₂ (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      lyapunovFunctional β (τ 0) μ₁ μ₂ u₀ * Real.exp (-lam * t) := by
  set u := kdvLinearMildSol hL hτ hgain u₀
  let V : ℝ → ℝ := fun s ↦ lyapunovFunctional β (τ s) μ₁ μ₂ (u s)
  let F : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * V s
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) :=
    (continuous_lyapunovFunctional_pair β μ₁ μ₂).comp_continuousOn
      (hτ.contDiffOn.continuousOn.prodMk (continuousOn_kdvLinearMildSol hL hτ hgain u₀))
  have hF_cont : ContinuousOn F (Ici (0 : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV_cont
  obtain ⟨hlam_s, hlam_d⟩ := le_min_iff.mp hlam
  have hcs := spatial_coeff_nonpos hL hμ₁ hlam_s
  have hcd := delay_coeff_nonpos hτ.M_pos hμ₂ hlam_d
  have hpoint : ∀ s : ℝ, 0 ≤ s → ∃ F' : ℝ,
      HasDerivWithinAt F F' (Ici (0 : ℝ)) s ∧ F' ≤ 0 := fun s hs ↦ by
    obtain ⟨hu_mem, _⟩ := classical_pointwise_step hL hτ hgain hu₀ hs
    obtain ⟨η, ω, z, hη, hω, hz, _, _, _, _, _⟩ := (mem_kdvDelayDomain_iff hL α β (u s)).mp hu_mem
    obtain ⟨V', hV_der, hV_ineq⟩ :=
      lyapunovFunctional_deriv_add_mul_le_on_classical hL hτ hgain hμ₁ hμ₂ hlam0 hu₀ hs hη hω hz
    have hM_le : (1 / 2 : ℝ) * quadForm2 (psiMatrix α β d L μ₁ μ₂)
        (h3DerivTraceL hL η) (delayTrace1 z) ≤ 0 := by
      linarith [hpsi (h3DerivTraceL hL η) (delayTrace1 z)]
    have hS1_le : ((L ^ 2 / (2 * Real.pi ^ 2)) * (lam * (1 + μ₁ * L) + μ₁) - 3 * μ₁ / 2) *
        (‖h3Deriv1L2L ω‖ ^ 2 + ‖h3Deriv1L2L η‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcs (by positivity)
    have hS2_le : (|β| / 2) * (lam * M + lam * μ₂ * M - μ₂ * (1 - d)) * ‖(u s).snd‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcd) (sq_nonneg _)
    have hexp_der : HasDerivWithinAt (fun r ↦ Real.exp (lam * r))
        (Real.exp (lam * s) * lam) (Ici (0 : ℝ)) s :=
      ((Real.hasDerivAt_exp (lam * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul lam)).hasDerivWithinAt
    refine ⟨Real.exp (lam * s) * lam * V s + Real.exp (lam * s) * V', hexp_der.mul hV_der, ?_⟩
    rw [show Real.exp (lam * s) * lam * V s + Real.exp (lam * s) * V' =
      Real.exp (lam * s) * (V' + lam * V s) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  choose F' hF'_der hF'_nonpos using fun s : Ici (0 : ℝ) ↦ hpoint s.1 s.2
  let derivF : ℝ → ℝ := fun s ↦ if hs : 0 ≤ s then F' ⟨s, hs⟩ else 0
  have hanti : AntitoneOn F (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := derivF) (convex_Ici 0) hF_cont ?_ ?_
    · intro s hs_int; have hs0 : 0 ≤ s := interior_subset hs_int
      simpa [derivF, hs0] using (hF'_der ⟨s, hs0⟩).mono interior_subset
    · intro s hs_int; have hs0 : 0 ≤ s := interior_subset hs_int
      simpa [derivF, hs0] using hF'_nonpos ⟨s, hs0⟩
  have hFt0 : F t ≤ F 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici (0 : ℝ)) ht ht
  dsimp only [F, V, u] at hFt0
  rw [mul_zero, Real.exp_zero, one_mul, kdvLinearMildSol_zero] at hFt0
  have hmul := mul_le_mul_of_nonneg_right hFt0 (Real.exp_pos (-lam * t)).le
  have hcancel : Real.exp (lam * t) * lyapunovFunctional β (τ t) μ₁ μ₂ (u t) *
      Real.exp (-lam * t) = lyapunovFunctional β (τ t) μ₁ μ₂ (u t) := by
    rw [show Real.exp (lam * t) * lyapunovFunctional β (τ t) μ₁ μ₂ (u t) * Real.exp (-lam * t) =
      (Real.exp (lam * t) * Real.exp (-lam * t)) * lyapunovFunctional β (τ t) μ₁ μ₂ (u t) by ring,
      ← Real.exp_add]; simp
  rwa [hcancel] at hmul

/-- Exponential decay `V(t) ≤ V(0) * exp (-lam * t)` extended by operator-domain density to
**all** mild trajectories `u₀ : PhaseSpace L`. -/
theorem lyapunovFunctional_le_exp_neg_of_psiMatrix_nonpos {L M d α β μ₁ μ₂ lam : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hpsi : ∀ a b : ℝ, quadForm2 (psiMatrix α β d L μ₁ μ₂) a b ≤ 0)
    (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ min (spatialDecayBranch L μ₁) (μ₂ * (1 - d) / (M * (1 + μ₂))))
    (u₀ : PhaseSpace L) {t : ℝ} (ht : 0 ≤ t) :
    lyapunovFunctional β (τ t) μ₁ μ₂ (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      lyapunovFunctional β (τ 0) μ₁ μ₂ u₀ * Real.exp (-lam * t) := by
  obtain ⟨u_seq, hmem, htend0, htendT⟩ := exists_tendstoUniformlyOn_classical_kdvLinearMildSol
    hL hτ hgain (show 0 < t + 1 by linarith) u₀
  have htendt := htendT.tendsto_at (⟨ht, by linarith⟩ : t ∈ Icc (0 : ℝ) (t + 1))
  have hcont_t : Continuous (fun v : PhaseSpace L ↦ lyapunovFunctional β (τ t) μ₁ μ₂ v) :=
    (continuous_lyapunovFunctional_pair β μ₁ μ₂).comp (continuous_const.prodMk continuous_id)
  have hcont_0 : Continuous
      (fun v : PhaseSpace L ↦ lyapunovFunctional β (τ 0) μ₁ μ₂ v * Real.exp (-lam * t)) :=
    ((continuous_lyapunovFunctional_pair β μ₁ μ₂).comp
      (continuous_const.prodMk continuous_id)).mul continuous_const
  exact le_of_tendsto_of_tendsto (hcont_t.continuousAt.tendsto.comp htendt)
    (hcont_0.continuousAt.tendsto.comp htend0)
    (Eventually.of_forall fun n ↦
      lyapunovFunctional_le_exp_neg_on_classical hL hτ hgain hμ₁ hμ₂ hpsi hlam0 hlam (hmem n) ht)

/-! ### Section 4: Main Exponential Stabilization Theorems -/

/-- Parametric exponential stabilization of `totalEnergy` on all mild trajectories in
`PhaseSpace L` using the sharper lower bound `(1 - μ₁ * L) * E(t) ≤ V(t)`, requiring only
`μ₁ * L < 1` without restricting `μ₂ < 1`. -/
theorem totalEnergy_le_exp_neg_of_psiMatrix_nonpos_of_mul_lt_one
    {L M d α β μ₁ μ₂ lam : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₁L : μ₁ * L < 1)
    (hpsi : ∀ a b : ℝ, quadForm2 (psiMatrix α β d L μ₁ μ₂) a b ≤ 0)
    (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ min (spatialDecayBranch L μ₁) (μ₂ * (1 - d) / (M * (1 + μ₂))))
    (u₀ : PhaseSpace L) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      ((1 + max (μ₁ * L) μ₂) / (1 - μ₁ * L)) * totalEnergy β (τ 0) u₀ * Real.exp (-lam * t) := by
  have hlow := one_sub_mul_totalEnergy_le_lyapunovFunctional β hL.le (hτ.tau_pos ht).le hμ₁ hμ₂
    (kdvLinearMildSol hL hτ hgain u₀ t)
  have hhigh := (lyapunovFunctional_bounds β hL.le hτ.tau_zero_pos.le hμ₁ hμ₂ u₀).2
  have hdecay :=
    lyapunovFunctional_le_exp_neg_of_psiMatrix_nonpos hL hτ hgain hμ₁ hμ₂ hpsi hlam0 hlam u₀ ht
  have hchain := hlow.trans (hdecay.trans (mul_le_mul_of_nonneg_right hhigh (Real.exp_pos _).le))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hμ₁L)]; linarith

/-- Parametric exponential stabilization of `totalEnergy` on all mild trajectories in
`PhaseSpace L` with prefactor `lyapunovPrefactor L μ₁ μ₂` when `max (μ₁ * L) μ₂ < 1`. -/
theorem totalEnergy_le_exp_neg_of_psiMatrix_nonpos {L M d α β μ₁ μ₂ lam : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hmax : max (μ₁ * L) μ₂ < 1)
    (hpsi : ∀ a b : ℝ, quadForm2 (psiMatrix α β d L μ₁ μ₂) a b ≤ 0)
    (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ min (spatialDecayBranch L μ₁) (μ₂ * (1 - d) / (M * (1 + μ₂))))
    (u₀ : PhaseSpace L) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      lyapunovPrefactor L μ₁ μ₂ * totalEnergy β (τ 0) u₀ * Real.exp (-lam * t) := by
  have hlow := (lyapunovFunctional_bounds β hL.le (hτ.tau_pos ht).le hμ₁.le hμ₂.le
    (kdvLinearMildSol hL hτ hgain u₀ t)).1
  have hhigh := (lyapunovFunctional_bounds β hL.le hτ.tau_zero_pos.le hμ₁.le hμ₂.le u₀).2
  have hdecay :=
    lyapunovFunctional_le_exp_neg_of_psiMatrix_nonpos hL hτ hgain hμ₁.le hμ₂.le hpsi hlam0 hlam
      u₀ ht
  have hchain := hlow.trans (hdecay.trans (mul_le_mul_of_nonneg_right hhigh (Real.exp_pos _).le))
  rw [lyapunovPrefactor_def, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hmax)]
  linarith

/-- Unconditional global exponential stabilization of the linearized KdV--KdV system with
time-dependent boundary delay for `0 < L < √3 π` and all real gains `α, β` satisfying
`IsFeedbackGain α β d` (including `β = 0`). -/
theorem kdv_linear_exponential_stabilization {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) :
    ∃ (μ₁ μ₂ lam : ℝ),
      0 < μ₁ ∧ 0 < μ₂ ∧ μ₁ * L < 1 ∧ max (μ₁ * L) μ₂ < 1 ∧ 0 < lam ∧
      lam ≤ min (μ₁ * (3 * Real.pi ^ 2 - L ^ 2) / (L ^ 2 * (1 + μ₁)))
        (μ₂ * (1 - d) / (M * (1 + μ₂))) ∧
      lam ≤ min (spatialDecayBranch L μ₁) (μ₂ * (1 - d) / (M * (1 + μ₂))) ∧
      ∀ (u₀ : PhaseSpace L) {t : ℝ}, 0 ≤ t →
        totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t) ≤
          lyapunovPrefactor L μ₁ μ₂ * totalEnergy β (τ 0) u₀ * Real.exp (-lam * t) := by
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hmax, hpsi⟩ := exists_mu_quadForm2_psiMatrix_nonpos hgain hL
  have hμ₁L : μ₁ * L < 1 := lt_of_le_of_lt (le_max_left _ _) hmax
  have hgap : 0 < 3 * Real.pi ^ 2 - L ^ 2 := by
    have hsq : L ^ 2 < (Real.sqrt 3 * Real.pi) ^ 2 := pow_lt_pow_left₀ hL_ub hL.le (by decide)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  have h1d : 0 < 1 - d := sub_pos.mpr hτ.d_lt_one
  have hM : 0 < M := hτ.M_pos
  set b₁ : ℝ := μ₁ * (3 * Real.pi ^ 2 - L ^ 2) / (L ^ 2 * (1 + μ₁))
  set b₂ : ℝ := spatialDecayBranch L μ₁
  set b₃ : ℝ := μ₂ * (1 - d) / (M * (1 + μ₂))
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; rw [spatialDecayBranch_def]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  let lam : ℝ := min (min b₁ b₂) b₃
  have hlam_pos : 0 < lam := lt_min (lt_min hb₁ hb₂) hb₃
  have hlam_13 : lam ≤ min b₁ b₃ :=
    le_min ((min_le_left (min b₁ b₂) b₃).trans (min_le_left b₁ b₂)) (min_le_right _ _)
  have hlam_23 : lam ≤ min b₂ b₃ :=
    le_min ((min_le_left (min b₁ b₂) b₃).trans (min_le_right b₁ b₂)) (min_le_right _ _)
  exact ⟨μ₁, μ₂, lam, hμ₁, hμ₂, hμ₁L, hmax, hlam_pos, hlam_13, hlam_23,
    fun u₀ {t} ht ↦ totalEnergy_le_exp_neg_of_psiMatrix_nonpos hL hτ hgain hμ₁ hμ₂ hmax hpsi
      hlam_pos.le hlam_23 u₀ ht⟩

/-- Exponential stabilization along the explicit companion curve `μ₂ = mu2Companion α β d L μ₁`
at rate `combinedDecayRate α β d M L μ₁` for every `μ₁ ∈ [0, mu1UpperBound α β d L)` when
`β ≠ 0` (without requiring `mu2Companion α β d L μ₁ < 1`). -/
theorem totalEnergy_le_exp_neg_combinedDecayRate {L M d α β μ₁ : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Ico 0 (mu1UpperBound α β d L))
    (u₀ : PhaseSpace L) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      ((1 + max (μ₁ * L) (mu2Companion α β d L μ₁)) / (1 - μ₁ * L)) *
        totalEnergy β (τ 0) u₀ * Real.exp (-combinedDecayRate α β d M L μ₁ * t) := by
  have hμ₁_icc : μ₁ ∈ Icc 0 (mu1UpperBound α β d L) := Ico_subset_Icc_self hμ₁
  have hf_nn : 0 ≤ spatialDecayBranch L μ₁ := by
    have h0 : (0 : ℝ) ∈ Icc 0 (mu1UpperBound α β d L) := ⟨le_rfl, (mu1UpperBound_pos hL hgain).le⟩
    have h := (strictMonoOn_spatialDecayBranch hL hL_ub).monotoneOn h0 hμ₁_icc hμ₁.1
    rwa [spatialDecayBranch_zero] at h
  have hg_nn : 0 ≤ delayDecayBranch α β d M L μ₁ := by
    have hb : mu1UpperBound α β d L ∈ Icc 0 (mu1UpperBound α β d L) :=
      ⟨(mu1UpperBound_pos hL hgain).le, le_rfl⟩
    have h := (strictAntiOn_delayDecayBranch hL hτ.M_pos hgain hβ).antitoneOn hμ₁_icc hb hμ₁_icc.2
    rwa [delayDecayBranch_mu1UpperBound hL hgain] at h
  have hlam0 : 0 ≤ combinedDecayRate α β d M L μ₁ := by
    rw [combinedDecayRate_def]; exact le_min hf_nn hg_nn
  have hlam : combinedDecayRate α β d M L μ₁ ≤
      min (spatialDecayBranch L μ₁)
        (mu2Companion α β d L μ₁ * (1 - d) / (M * (1 + mu2Companion α β d L μ₁))) := by
    rw [mu2Companion_decay_eq_delayDecayBranch hgain hβ, ← combinedDecayRate_def]
  exact totalEnergy_le_exp_neg_of_psiMatrix_nonpos_of_mul_lt_one hL hτ hgain hμ₁.1
    (mu2Companion_nonneg hL hgain hβ hμ₁_icc.2) (mul_L_lt_one_of_lt_mu1UpperBound hL hgain hμ₁.2)
    (quadForm2_psiMatrix_mu2Companion_nonpos hL hgain hβ hμ₁_icc) hlam0 hlam u₀ ht

/-- Explicit companion stabilization with `lyapunovPrefactor L μ₁ (mu2Companion α β d L μ₁)`
whenever `μ₁ ∈ (0, mu1UpperBound α β d L)` and `mu2Companion α β d L μ₁ < 1`. -/
theorem totalEnergy_le_exp_neg_mu2Companion_of_lt_one {L M d α β μ₁ lam : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (hμ₁ : μ₁ ∈ Ioo 0 (mu1UpperBound α β d L)) (hμ₂_lt : mu2Companion α β d L μ₁ < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ combinedDecayRate α β d M L μ₁)
    (u₀ : PhaseSpace L) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      lyapunovPrefactor L μ₁ (mu2Companion α β d L μ₁) *
        totalEnergy β (τ 0) u₀ * Real.exp (-lam * t) := by
  have hlam' : lam ≤ min (spatialDecayBranch L μ₁)
      (mu2Companion α β d L μ₁ * (1 - d) / (M * (1 + mu2Companion α β d L μ₁))) := by
    rwa [mu2Companion_decay_eq_delayDecayBranch hgain hβ, ← combinedDecayRate_def]
  exact totalEnergy_le_exp_neg_of_psiMatrix_nonpos hL hτ hgain hμ₁.1
    (mu2Companion_pos hL hgain hβ hμ₁.2)
    (max_lt (mul_L_lt_one_of_lt_mu1UpperBound hL hgain hμ₁.2) hμ₂_lt)
    (quadForm2_psiMatrix_mu2Companion_nonpos hL hgain hβ (Ioo_subset_Icc_self hμ₁))
    hlam0 hlam' u₀ ht

/-- Global exponential stabilization of `totalEnergy` at the strictly positive optimal decay rate
`optimalDecayRate α β d M L` for all `0 < L < √3 π` and `β ≠ 0`, valid for all mild trajectories
in `PhaseSpace L` without any `|α| < 1` or `mu2Companion < 1` restriction. -/
theorem totalEnergy_le_exp_neg_optimalDecayRate {L M d α β : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hL_ub : L < Real.sqrt 3 * Real.pi)
    (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hβ : β ≠ 0)
    (u₀ : PhaseSpace L) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy β (τ t) (kdvLinearMildSol hL hτ hgain u₀ t) ≤
      ((1 + max (optimalMu1 α β d M L * L)
          (mu2Companion α β d L (optimalMu1 α β d M L))) /
        (1 - optimalMu1 α β d M L * L)) *
        totalEnergy β (τ 0) u₀ * Real.exp (-optimalDecayRate α β d M L * t) := by
  rw [optimalDecayRate_def]
  exact totalEnergy_le_exp_neg_combinedDecayRate hL hL_ub hτ hgain hβ
    (optimalMu1_mem_Ico hL hL_ub hτ.M_pos hgain hβ) u₀ ht

/-- Intended-domain stabilization verification on the concrete time-varying delay benchmark
`L = 5`, `M = 3`, `d = 1 / 2`, `α = 1`, `β = 1 / 2`, and `τ(t) = 1 + (1 / 2) * (1 - exp (-t))`
with strictly positive optimal decay rate `optimalDecayRate 1 (1 / 2) (1 / 2) 3 5 > 0`. -/
theorem totalEnergy_le_exp_neg_fig1 (u₀ : PhaseSpace 5) {t : ℝ} (ht : 0 ≤ t) :
    0 < optimalDecayRate 1 (1 / 2) (1 / 2) 3 5 ∧
      totalEnergy (1 / 2) (1 + (1 / 2) * (1 - Real.exp (-t)))
          (kdvLinearMildSol five_pos_and_lt_sqrt_three_mul_pi.1
            isAdmissibleDelay_fig1 isFeedbackGain_fig1 u₀ t) ≤
        ((1 + max (optimalMu1 1 (1 / 2) (1 / 2) 3 5 * 5)
            (mu2Companion 1 (1 / 2) (1 / 2) 5 (optimalMu1 1 (1 / 2) (1 / 2) 3 5))) /
          (1 - optimalMu1 1 (1 / 2) (1 / 2) 3 5 * 5)) *
          totalEnergy (1 / 2) 1 u₀ * Real.exp (-optimalDecayRate 1 (1 / 2) (1 / 2) 3 5 * t) :=
  ⟨optimalDecayRate_fig1_pos, by
    simpa using totalEnergy_le_exp_neg_optimalDecayRate five_pos_and_lt_sqrt_three_mul_pi.1
      five_pos_and_lt_sqrt_three_mul_pi.2 isAdmissibleDelay_fig1 isFeedbackGain_fig1
      (by norm_num : (1 / 2 : ℝ) ≠ 0) u₀ ht⟩

end Papers.arxiv_2305_15532

end
