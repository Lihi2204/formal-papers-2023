module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celia García-Pareja, Fabio Nobile,
   "Unbiased likelihood estimation of Wright-Fisher diffusion processes", arXiv:2303.05390,
   https://arxiv.org/abs/2303.05390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wright–Fisher Drift Decomposition, Itô–Girsanov Potentials, and Bridge Factorization

This module establishes the foundational definitions, regularity assumptions, generator identities,
and diffusion-bridge likelihood factorization for scalar Wright–Fisher diffusions
$$\mathrm{d}X_t = \gamma(X_t, \vartheta)\,\mathrm{d}t + \sqrt{X_t(1 - X_t)}\,\mathrm{d}B_t,
  \qquad X_0 = x_0 \in [0, 1],$$
with mutation-selection drift decomposition
$$\gamma(x; \vartheta) = \alpha(x) + x(1 - x)\eta(x; \vartheta),
  \qquad \alpha(x) = \frac{1}{2}\big(\theta_a - (\theta_a + \theta_A)x\big).$$

## Main declarations

* `Papers.arxiv_2303_05390.WFPathSpace`: canonical path space $C([0, t], \mathbb{R})$.
* `Papers.arxiv_2303_05390.neutralDrift`, `Papers.arxiv_2303_05390.wfDrift`:
  neutral mutation drift $\alpha(x)$ and full Wright–Fisher drift $\gamma(x; \vartheta)$.
* `Papers.arxiv_2303_05390.girsanovPotential`,
  `Papers.arxiv_2303_05390.girsanovAntideriv`:
  Itô–Girsanov potential $\phi(x; \vartheta)$ and Lamperti–Girsanov antiderivative
  $A(x; \vartheta)$.
* `Papers.arxiv_2303_05390.itoGirsanov_generator_identity`: exact differential identity
  $\alpha(x)A'(x) + \frac{1}{2}x(1-x)A''(x) + \frac{1}{2}x(1-x)(A'(x))^2 = \phi(x)$.
* `Papers.arxiv_2303_05390.WFAssumptions`: standing regularity and envelope assumptions (1–4)
  for exact simulation and unbiased likelihood estimation.
* `Papers.arxiv_2303_05390.bridgeAcceptance`,
  `Papers.arxiv_2303_05390.wfTransitionDensity_eq_neutral_mul_bridgeExp`:
  bridge acceptance functional $a(x, y; \vartheta)$ and the diffusion-bridge transition density
  factorization.
* `Papers.arxiv_2303_05390.exists_nonneutral_wfBridge_witness`: non-vacuity witness on
  `WFPathSpace t` with nontrivial selection $\eta \ne 0$.

## Source correspondence

From `UnbiasedEstimation_CWFd.tex` (`arXiv:2303.05390`, Section 2):
* `\label{eq:WF}`: `neutralDrift`, `wfDrift`, `girsanovPotential`, `girsanovAntideriv`,
  `WFAssumptions`.
* `\label{eq:Girsanov_uncond}`: `itoGirsanov_generator_identity`.
* `\label{lem:Bridges}`: `bridgeAcceptance`, `bridgeAcceptance_pos`, `bridgeAcceptance_le_one`,
  `wfTransitionDensity_eq_neutral_mul_bridgeExp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2303_05390

/-! ### 1. Canonical Path Space and Drift / Potential Functions -/

/-- Canonical continuous path space $C([0, t], \mathbb{R})$ supporting Wright–Fisher diffusion
and diffusion-bridge laws. -/
abbrev WFPathSpace (t : ℝ) : Type := C(Set.Icc (0 : ℝ) t, ℝ)

/-- Neutral Wright–Fisher mutation drift
$\alpha(x) = \frac{1}{2}(\theta_a - (\theta_a + \theta_A)x)$
for forward/backward mutation rates $\theta_a, \theta_A > 0$. -/
noncomputable def neutralDrift (θa θA x : ℝ) : ℝ :=
  (1 / 2) * (θa - (θa + θA) * x)

/-- Definitional unfolding for `neutralDrift`. -/
theorem neutralDrift_def (θa θA x : ℝ) :
    neutralDrift θa θA x = (1 / 2) * (θa - (θa + θA) * x) := rfl

/-- Pointwise evaluation for `neutralDrift`. -/
@[simp, grind =]
theorem neutralDrift_apply (θa θA x : ℝ) :
    neutralDrift θa θA x = (1 / 2) * (θa - (θa + θA) * x) := rfl

/-- At the left boundary $x = 0$, the neutral drift equals $\theta_a / 2$. -/
theorem neutralDrift_zero (θa θA : ℝ) : neutralDrift θa θA 0 = θa / 2 := by
  simp only [neutralDrift_apply]
  ring

/-- At the right boundary $x = 1$, the neutral drift equals $-\theta_A / 2$. -/
theorem neutralDrift_one (θa θA : ℝ) : neutralDrift θa θA 1 = -(θA / 2) := by
  simp only [neutralDrift_apply]
  ring

/-- Continuity of the neutral drift $x \mapsto \alpha(x)$. -/
theorem continuous_neutralDrift (θa θA : ℝ) : Continuous (neutralDrift θa θA) := by
  unfold neutralDrift
  fun_prop

/-- Full Wright–Fisher drift $\gamma(x) = \alpha(x) + x(1 - x)\eta(x)$ incorporating mutation and
selection function $\eta$. -/
noncomputable def wfDrift (θa θA : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  neutralDrift θa θA x + x * (1 - x) * η x

/-- Definitional unfolding for `wfDrift`. -/
theorem wfDrift_def (θa θA : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    wfDrift θa θA η x = neutralDrift θa θA x + x * (1 - x) * η x := rfl

/-- Pointwise evaluation for `wfDrift`. -/
@[simp, grind =]
theorem wfDrift_apply (θa θA : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    wfDrift θa θA η x = neutralDrift θa θA x + x * (1 - x) * η x := rfl

/-- At $x = 0$, the selection term $x(1 - x)\eta(x)$ vanishes and $\gamma(0) = \theta_a / 2$. -/
theorem wfDrift_zero (θa θA : ℝ) (η : ℝ → ℝ) : wfDrift θa θA η 0 = θa / 2 := by
  simp only [wfDrift_apply, neutralDrift_zero]
  ring

/-- At $x = 1$, the selection term $x(1 - x)\eta(x)$ vanishes and $\gamma(1) = -\theta_A / 2$. -/
theorem wfDrift_one (θa θA : ℝ) (η : ℝ → ℝ) : wfDrift θa θA η 1 = -(θA / 2) := by
  simp only [wfDrift_apply, neutralDrift_one]
  ring

/-- Itô–Girsanov potential function
$\phi(x) = \frac{1}{2}[x(1 - x)(\eta(x)^2 + \eta'(x)) + 2\eta(x)\alpha(x)]$ appearing in the
Radon–Nikodým exponent between $\mathbb{WF}_\vartheta$ and $\mathbb{WF}$. -/
noncomputable def girsanovPotential (θa θA : ℝ) (η η' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * (x * (1 - x) * ((η x) ^ 2 + η' x) + 2 * η x * neutralDrift θa θA x)

/-- Definitional unfolding for `girsanovPotential`. -/
theorem girsanovPotential_def (θa θA : ℝ) (η η' : ℝ → ℝ) (x : ℝ) :
    girsanovPotential θa θA η η' x =
      (1 / 2) * (x * (1 - x) * ((η x) ^ 2 + η' x) + 2 * η x * neutralDrift θa θA x) := rfl

/-- Pointwise evaluation for `girsanovPotential`. -/
@[simp, grind =]
theorem girsanovPotential_apply (θa θA : ℝ) (η η' : ℝ → ℝ) (x : ℝ) :
    girsanovPotential θa θA η η' x =
      (1 / 2) * (x * (1 - x) * ((η x) ^ 2 + η' x) + 2 * η x * neutralDrift θa θA x) := rfl

/-- Boundary value of `girsanovPotential` at $x = 0$: $\phi(0) = \frac{1}{2}\theta_a \eta(0)$. -/
theorem girsanovPotential_zero (θa θA : ℝ) (η η' : ℝ → ℝ) :
    girsanovPotential θa θA η η' 0 = (1 / 2) * θa * η 0 := by
  simp only [girsanovPotential_apply, neutralDrift_zero]
  ring

/-- Boundary value of `girsanovPotential` at $x = 1$: $\phi(1) = -\frac{1}{2}\theta_A \eta(1)$. -/
theorem girsanovPotential_one (θa θA : ℝ) (η η' : ℝ → ℝ) :
    girsanovPotential θa θA η η' 1 = -((1 / 2) * θA * η 1) := by
  simp only [girsanovPotential_apply, neutralDrift_one]
  ring

/-- Antiderivative $A(x) = \int_0^x \eta(z)\,\mathrm{d}z$ eliminating the stochastic integral in
Girsanov's change-of-measure density via Itô's formula. -/
noncomputable def girsanovAntideriv (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, η z

/-- Definitional unfolding for `girsanovAntideriv`. -/
theorem girsanovAntideriv_def (η : ℝ → ℝ) (x : ℝ) :
    girsanovAntideriv η x = ∫ z in (0 : ℝ)..x, η z := rfl

/-- Pointwise evaluation for `girsanovAntideriv`. -/
@[simp, grind =]
theorem girsanovAntideriv_apply (η : ℝ → ℝ) (x : ℝ) :
    girsanovAntideriv η x = ∫ z in (0 : ℝ)..x, η z := rfl

/-- At $x = 0$, $A(0) = 0$. -/
theorem girsanovAntideriv_zero (η : ℝ → ℝ) : girsanovAntideriv η 0 = 0 := by
  simp [girsanovAntideriv_apply]

/-- Fundamental Theorem of Calculus derivative $A'(x) = \eta(x)$ when $\eta$ is continuous. -/
theorem hasDerivAt_girsanovAntideriv {η : ℝ → ℝ} (hη : Continuous η) (x : ℝ) :
    HasDerivAt (girsanovAntideriv η) (η x) x :=
  intervalIntegral.integral_hasDerivAt_right (hη.intervalIntegrable 0 x)
    (hη.stronglyMeasurableAtFilter volume (𝓝 x)) hη.continuousAt

/-- Continuity of $x \mapsto A(x)$ when $\eta$ is continuous on $[0, 1]$. -/
theorem continuousOn_girsanovAntideriv {η : ℝ → ℝ} (hη : ContinuousOn η (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (girsanovAntideriv η) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable η volume 0 1 := hη.intervalIntegrable_of_Icc zero_le_one
  intro x hx
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hcont
  exact hcont x hx

/-- **Itô–Girsanov generator identity**: for $A(x) = \int_0^x \eta(z)\,\mathrm{d}z$ with
$A'(x) = \eta(x)$ and $A''(x) = \eta'(x)$, the neutral generator term
$\alpha(x) A'(x) + \frac{1}{2}x(1-x)A''(x)$ plus the Girsanov quadratic variation
$\frac{1}{2}x(1-x)(A'(x))^2$ equals $\phi(x)$. -/
theorem itoGirsanov_generator_identity {θa θA : ℝ} {η η' : ℝ → ℝ} (hη : Continuous η)
    {x : ℝ} (hη' : HasDerivAt η (η' x) x) :
    HasDerivAt (girsanovAntideriv η) (η x) x ∧
      HasDerivAt η (η' x) x ∧
      neutralDrift θa θA x * η x + (1 / 2) * (x * (1 - x)) * η' x +
        (1 / 2) * (x * (1 - x)) * (η x) ^ 2 = girsanovPotential θa θA η η' x := by
  refine ⟨hasDerivAt_girsanovAntideriv hη x, hη', ?_⟩
  simp only [girsanovPotential_apply]
  ring

/-! ### 2. Standing Regularity and Envelope Assumptions (Assumptions 1–4) -/

/-- Standing regularity and boundedness assumptions (Assumptions 1–4 of Section 2) on a parameter
space $\Theta$:
1. Positive mutation rates $\theta_a, \theta_A > 0$ and selection function $\eta(\cdot; \vartheta)$
   continuously differentiable on $(0, 1)$ with derivative $\eta'(\cdot; \vartheta)$ and continuous
   on $[0, 1]$.
2. Parameter continuity of $\eta(x; \cdot)$ on $\Theta$ for every $x \in [0, 1]$.
3. Continuity of $\phi(x; \vartheta)$ in $(x, \vartheta)$ and uniform spatial bounds
   $\phi^-(\vartheta) \le \phi(x; \vartheta) \le \phi^+(\vartheta)$ with continuous
   $\phi^-, \phi^+ : \Theta \to \mathbb{R}$.
4. Continuity of $A(x; \vartheta) = \int_0^x \eta(z; \vartheta)\,\mathrm{d}z$ in $(x, \vartheta)$
   and upper bound $A(x; \vartheta) \le A^+(\vartheta)$. -/
structure WFAssumptions (Θ : Type*) [TopologicalSpace Θ] where
  /-- Forward mutation rate $\theta_a > 0$. -/
  θa : ℝ
  /-- Backward mutation rate $\theta_A > 0$. -/
  θA : ℝ
  /-- Positivity of $\theta_a$. -/
  θa_pos : 0 < θa
  /-- Positivity of $\theta_A$. -/
  θA_pos : 0 < θA
  /-- Selection coefficient function $\eta(x; \vartheta)$. -/
  η : ℝ → Θ → ℝ
  /-- Spatial derivative $\partial_x \eta(x; \vartheta)$ on $(0, 1)$. -/
  ηDeriv : ℝ → Θ → ℝ
  /-- Spatial differentiability of $\eta(\cdot; \vartheta)$ on $(0, 1)$. -/
  hasDerivAt_η : ∀ ϑ x, x ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (fun z ↦ η z ϑ) (ηDeriv x ϑ) x
  /-- Continuity of $\eta'(\cdot; \vartheta)$ on $(0, 1)$. -/
  continuousOn_ηDeriv : ∀ ϑ, ContinuousOn (fun x ↦ ηDeriv x ϑ) (Set.Ioo (0 : ℝ) 1)
  /-- Spatial continuity of $\eta(\cdot; \vartheta)$ on $[0, 1]$. -/
  continuousOn_η_fst : ∀ ϑ, ContinuousOn (fun x ↦ η x ϑ) (Set.Icc (0 : ℝ) 1)
  /-- Parameter continuity of $\eta(x; \cdot)$ on $\Theta$. -/
  continuous_η_snd : ∀ x ∈ Set.Icc (0 : ℝ) 1, Continuous (fun ϑ ↦ η x ϑ)
  /-- Lower envelope $\phi^-(\vartheta) \le \phi(x; \vartheta)$. -/
  phiLower : Θ → ℝ
  /-- Upper envelope $\phi^+(\vartheta) \ge \phi(x; \vartheta)$. -/
  phiUpper : Θ → ℝ
  /-- Continuity of $\phi^-$ on $\Theta$. -/
  continuous_phiLower : Continuous phiLower
  /-- Continuity of $\phi^+$ on $\Theta$. -/
  continuous_phiUpper : Continuous phiUpper
  /-- Spatial continuity of $\phi(\cdot; \vartheta)$ on $[0, 1]$. -/
  continuousOn_potential_fst : ∀ ϑ,
    ContinuousOn (fun x ↦ girsanovPotential θa θA (fun z ↦ η z ϑ) (fun z ↦ ηDeriv z ϑ) x)
      (Set.Icc (0 : ℝ) 1)
  /-- Parameter continuity of $\phi(x; \cdot)$ on $\Theta$. -/
  continuous_potential_snd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    Continuous (fun ϑ ↦ girsanovPotential θa θA (fun z ↦ η z ϑ) (fun z ↦ ηDeriv z ϑ) x)
  /-- Lower envelope inequality $\phi^-(\vartheta) \le \phi(x; \vartheta)$ on $[0, 1]$. -/
  phiLower_le_potential : ∀ ϑ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    phiLower ϑ ≤ girsanovPotential θa θA (fun z ↦ η z ϑ) (fun z ↦ ηDeriv z ϑ) x
  /-- Upper envelope inequality $\phi(x; \vartheta) \le \phi^+(\vartheta)$ on $[0, 1]$. -/
  potential_le_phiUpper : ∀ ϑ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    girsanovPotential θa θA (fun z ↦ η z ϑ) (fun z ↦ ηDeriv z ϑ) x ≤ phiUpper ϑ
  /-- Upper bound $A^+(\vartheta)$ for $A(x; \vartheta)$ on $[0, 1]$. -/
  antiderivUpper : Θ → ℝ
  /-- Upper bound inequality $A(x; \vartheta) \le A^+(\vartheta)$ on $[0, 1]$. -/
  antideriv_le_upper : ∀ ϑ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    girsanovAntideriv (fun z ↦ η z ϑ) x ≤ antiderivUpper ϑ
  /-- Parameter continuity of $A(x; \cdot)$ on $\Theta$. -/
  continuous_antideriv_snd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    Continuous (fun ϑ ↦ girsanovAntideriv (fun z ↦ η z ϑ) x)

namespace WFAssumptions

variable {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)

/-- Potential $\phi(x; \vartheta)$ associated with `WFAssumptions`. -/
noncomputable def potential (x : ℝ) (ϑ : Θ) : ℝ :=
  girsanovPotential h.θa h.θA (fun z ↦ h.η z ϑ) (fun z ↦ h.ηDeriv z ϑ) x

/-- Definitional unfolding for `WFAssumptions.potential`. -/
theorem potential_def (x : ℝ) (ϑ : Θ) :
    h.potential x ϑ =
      girsanovPotential h.θa h.θA (fun z ↦ h.η z ϑ) (fun z ↦ h.ηDeriv z ϑ) x := rfl

/-- Antiderivative $A(x; \vartheta)$ associated with `WFAssumptions`. -/
noncomputable def antideriv (x : ℝ) (ϑ : Θ) : ℝ :=
  girsanovAntideriv (fun z ↦ h.η z ϑ) x

/-- Definitional unfolding for `WFAssumptions.antideriv`. -/
theorem antideriv_def (x : ℝ) (ϑ : Θ) :
    h.antideriv x ϑ = girsanovAntideriv (fun z ↦ h.η z ϑ) x := rfl

/-- Ordering $\phi^-(\vartheta) \le \phi^+(\vartheta)$ implied by evaluating at
$x = 0 \in [0, 1]$. -/
theorem phiLower_le_phiUpper (ϑ : Θ) : h.phiLower ϑ ≤ h.phiUpper ϑ :=
  (h.phiLower_le_potential ϑ 0 (left_mem_Icc.mpr zero_le_one)).trans
    (h.potential_le_phiUpper ϑ 0 (left_mem_Icc.mpr zero_le_one))

/-- Nonnegativity of the potential oscillation $\phi^+(\vartheta) - \phi^-(\vartheta) \ge 0$. -/
theorem phiOsc_nonneg (ϑ : Θ) : 0 ≤ h.phiUpper ϑ - h.phiLower ϑ :=
  sub_nonneg.mpr (h.phiLower_le_phiUpper ϑ)

/-- Normalized excess potential
$g(x; \vartheta) =
  \frac{\phi(x; \vartheta) - \phi^-(\vartheta)}{\phi^+(\vartheta) - \phi^-(\vartheta)}$
(with totalized division $0 / 0 = 0$ when $\phi^+(\vartheta) = \phi^-(\vartheta)$). -/
noncomputable def normalizedExcess (x : ℝ) (ϑ : Θ) : ℝ :=
  (h.potential x ϑ - h.phiLower ϑ) / (h.phiUpper ϑ - h.phiLower ϑ)

/-- Definitional unfolding for `WFAssumptions.normalizedExcess`. -/
theorem normalizedExcess_def (x : ℝ) (ϑ : Θ) :
    h.normalizedExcess x ϑ =
      (h.potential x ϑ - h.phiLower ϑ) / (h.phiUpper ϑ - h.phiLower ϑ) := rfl

/-- Nonnegativity $0 \le g(x; \vartheta)$ for $x \in [0, 1]$. -/
theorem normalizedExcess_nonneg (ϑ : Θ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ h.normalizedExcess x ϑ :=
  div_nonneg (sub_nonneg.mpr (h.phiLower_le_potential ϑ x hx)) (h.phiOsc_nonneg ϑ)

/-- Unit upper bound $g(x; \vartheta) \le 1$ for $x \in [0, 1]$. -/
theorem normalizedExcess_le_one (ϑ : Θ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    h.normalizedExcess x ϑ ≤ 1 := by
  rw [normalizedExcess_def]
  rcases eq_or_lt_of_le (h.phiOsc_nonneg ϑ) with heq | hpos
  · simp [← heq]
  · rw [div_le_one hpos]
    exact sub_le_sub_right (h.potential_le_phiUpper ϑ x hx) _

end WFAssumptions

/-! ### 3. Diffusion-Bridge Transition Density Factorization (Lemma 1) -/

/-- Continuous clamping of a real number $u \in \mathbb{R}$ into $[0, 1]$. -/
def clampUnit (u : ℝ) : ℝ := max 0 (min u 1)

/-- Membership of `clampUnit u` in $[0, 1]$. -/
theorem clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- For $u \in [0, 1]$, `clampUnit u = u`. -/
@[simp]
theorem clampUnit_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : clampUnit u = u := by
  simp only [clampUnit, min_eq_left hu.2, max_eq_right hu.1]

/-- Continuity of `clampUnit`. -/
theorem continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  fun_prop

/-- Continuous clamping of $s \in \mathbb{R}$ into $[0, t]$ for $0 \le t$. -/
def clampHorizon {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : Set.Icc (0 : ℝ) t :=
  ⟨max 0 (min s t), ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩⟩

/-- For $s \in [0, t]$, `clampHorizon ht s = ⟨s, hs⟩`. -/
@[simp]
theorem clampHorizon_of_mem_Icc {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) :
    clampHorizon ht s = ⟨s, hs⟩ := by
  ext
  simp only [clampHorizon, min_eq_left hs.2, max_eq_right hs.1]

/-- Continuity of `clampHorizon ht`. -/
theorem continuous_clampHorizon {t : ℝ} (ht : 0 ≤ t) : Continuous (clampHorizon ht) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

/-- Excess potential along a path $\omega \in C([0, t], \mathbb{R})$ at clamped time $s \in [0, t]$
and clamped state $\omega(s) \in [0, 1]$. -/
noncomputable def pathExcessIntegrand {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) (s : ℝ) : ℝ :=
  h.potential (clampUnit (ω (clampHorizon ht s))) ϑ - h.phiLower ϑ

/-- Definitional unfolding for `pathExcessIntegrand`. -/
theorem pathExcessIntegrand_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) (s : ℝ) :
    pathExcessIntegrand h ht ϑ ω s =
      h.potential (clampUnit (ω (clampHorizon ht s))) ϑ - h.phiLower ϑ := rfl

/-- Continuity of $s \mapsto \mathrm{pathExcessIntegrand}(h, ht, \vartheta, \omega, s)$. -/
theorem continuous_pathExcessIntegrand_time {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) :
    Continuous (pathExcessIntegrand h ht ϑ ω) := by
  unfold pathExcessIntegrand
  have hcomp : Continuous (fun s : ℝ ↦ clampUnit (ω (clampHorizon ht s))) :=
    continuous_clampUnit.comp (ω.continuous.comp (continuous_clampHorizon ht))
  exact ((h.continuousOn_potential_fst ϑ).comp_continuous hcomp
    fun s ↦ clampUnit_mem_Icc _).sub continuous_const

/-- Continuity of $\omega \mapsto \mathrm{pathExcessIntegrand}(h, ht, \vartheta, \omega, s)$ on
`WFPathSpace t`. -/
theorem continuous_pathExcessIntegrand_path {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (s : ℝ) :
    Continuous (fun ω : WFPathSpace t ↦ pathExcessIntegrand h ht ϑ ω s) := by
  unfold pathExcessIntegrand
  have hev : Continuous (fun ω : WFPathSpace t ↦ clampUnit (ω (clampHorizon ht s))) :=
    continuous_clampUnit.comp
      (continuous_eval.comp (continuous_id.prodMk continuous_const))
  exact ((h.continuousOn_potential_fst ϑ).comp_continuous hev
    fun ω ↦ clampUnit_mem_Icc _).sub continuous_const

/-- Pointwise bounds $0 \le \mathrm{pathExcessIntegrand}(h, ht, \vartheta, \omega, s) \le
\phi^+(\vartheta) - \phi^-(\vartheta)$ for all $\omega \in C([0, t], \mathbb{R})$ and
$s \in \mathbb{R}$. -/
theorem pathExcessIntegrand_mem_Icc {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) (s : ℝ) :
    pathExcessIntegrand h ht ϑ ω s ∈ Set.Icc (0 : ℝ) (h.phiUpper ϑ - h.phiLower ϑ) := by
  rw [pathExcessIntegrand_def]
  have hmem := clampUnit_mem_Icc (ω (clampHorizon ht s))
  exact ⟨sub_nonneg.mpr (h.phiLower_le_potential ϑ _ hmem),
    sub_le_sub_right (h.potential_le_phiUpper ϑ _ hmem) _⟩

/-- Path-integral shorthand $\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s$
along a path $\omega \in C([0, t], \mathbb{R})$. -/
noncomputable def pathExcessIntegral {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) : ℝ :=
  ∫ s in (0 : ℝ)..t, pathExcessIntegrand h ht ϑ ω s

/-- Definitional unfolding for `pathExcessIntegral`. -/
theorem pathExcessIntegral_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) :
    pathExcessIntegral h ht ϑ ω = ∫ s in (0 : ℝ)..t, pathExcessIntegrand h ht ϑ ω s := rfl

/-- When $\omega([0, t]) \subseteq [0, 1]$, `pathExcessIntegral` equals the unclamped integral
$\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s$. -/
theorem pathExcessIntegral_eq_of_mem_Icc {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t)
    (hω : ∀ s : Set.Icc (0 : ℝ) t, ω s ∈ Set.Icc (0 : ℝ) 1) :
    pathExcessIntegral h ht ϑ ω =
      ∫ s in (0 : ℝ)..t, (h.potential (ω (clampHorizon ht s)) ϑ - h.phiLower ϑ) := by
  rw [pathExcessIntegral_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [pathExcessIntegrand_def, clampUnit_of_mem_Icc (hω _)]

/-- Nonnegativity of `pathExcessIntegral` for all $\omega \in C([0, t], \mathbb{R})$. -/
theorem pathExcessIntegral_nonneg {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) :
    0 ≤ pathExcessIntegral h ht ϑ ω := by
  rw [pathExcessIntegral_def]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ (pathExcessIntegrand_mem_Icc h ht ϑ ω s).1

/-- Upper bound `pathExcessIntegral ≤ t * (ϕ⁺(ϑ) - ϕ⁻(ϑ))` for all
$\omega \in C([0, t], \mathbb{R})$. -/
theorem pathExcessIntegral_le {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) (ω : WFPathSpace t) :
    pathExcessIntegral h ht ϑ ω ≤ t * (h.phiUpper ϑ - h.phiLower ϑ) := by
  rw [pathExcessIntegral_def]
  have hint : IntervalIntegrable (pathExcessIntegrand h ht ϑ ω) volume 0 t :=
    (continuous_pathExcessIntegrand_time h ht ϑ ω).intervalIntegrable 0 t
  calc
    ∫ s in (0 : ℝ)..t, pathExcessIntegrand h ht ϑ ω s
      ≤ ∫ _ in (0 : ℝ)..t, (h.phiUpper ϑ - h.phiLower ϑ) :=
        intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun s _ ↦
          (pathExcessIntegrand_mem_Icc h ht ϑ ω s).2
    _ = t * (h.phiUpper ϑ - h.phiLower ϑ) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Continuity of $\omega \mapsto \mathrm{pathExcessIntegral}(h, ht, \vartheta, \omega)$ on
`WFPathSpace t`. -/
theorem continuous_pathExcessIntegral {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) :
    Continuous (pathExcessIntegral h ht ϑ) := by
  have heq : pathExcessIntegral h ht ϑ =
      fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) t, pathExcessIntegrand h ht ϑ ω s := by
    ext ω
    rw [pathExcessIntegral_def, intervalIntegral.integral_of_le ht]
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ ↦ h.phiUpper ϑ - h.phiLower ϑ)
    (fun ω ↦ (continuous_pathExcessIntegrand_time h ht ϑ ω).aestronglyMeasurable)
    (fun ω ↦ Filter.Eventually.of_forall fun s ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Filter.Eventually.of_forall fun s ↦ continuous_pathExcessIntegrand_path h ht ϑ s)
  have hmem := pathExcessIntegrand_mem_Icc h ht ϑ ω s
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Measurability of $\omega \mapsto \exp(-\mathrm{pathExcessIntegral}(\omega))$ on
`WFPathSpace t`. -/
theorem measurable_exp_neg_pathExcessIntegral {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (ϑ : Θ) :
    Measurable (fun ω : WFPathSpace t ↦ Real.exp (-pathExcessIntegral h ht ϑ ω)) :=
  (Real.continuous_exp.comp (continuous_pathExcessIntegral h ht ϑ).neg).measurable

/-- Integrability of $\omega \mapsto \exp(-\mathrm{pathExcessIntegral}(\omega))$ under any
probability measure on `WFPathSpace t`. -/
theorem integrable_exp_neg_pathExcessIntegral {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) {t : ℝ} (ht : 0 ≤ t) (μ : Measure (WFPathSpace t))
    [IsProbabilityMeasure μ] (ϑ : Θ) :
    Integrable (fun ω : WFPathSpace t ↦ Real.exp (-pathExcessIntegral h ht ϑ ω)) μ := by
  refine Integrable.of_bound
    (measurable_exp_neg_pathExcessIntegral h ht ϑ).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [pathExcessIntegral_nonneg h ht ϑ ω]

/-- Bridge acceptance expectation
$$a(x, y; \vartheta) = \mathbb{E}_{\mathbb{WF}^{t, x, y}}\!\left[
  \exp\!\left(-\int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s\right)\right]$$
under the neutral Wright–Fisher bridge law `μNeutralBridge` on $C([0, t], \mathbb{R})$. -/
noncomputable def bridgeAcceptance {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (μNeutralBridge : Measure (WFPathSpace t)) (ϑ : Θ) : ℝ :=
  ∫ ω, Real.exp (-pathExcessIntegral h ht ϑ ω) ∂μNeutralBridge

/-- Definitional unfolding for `bridgeAcceptance`. -/
theorem bridgeAcceptance_def {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (μNeutralBridge : Measure (WFPathSpace t)) (ϑ : Θ) :
    bridgeAcceptance h ht μNeutralBridge ϑ =
      ∫ ω, Real.exp (-pathExcessIntegral h ht ϑ ω) ∂μNeutralBridge := rfl

/-- Positivity $0 < a(x, y; \vartheta)$ under any probability measure `μNeutralBridge`. -/
theorem bridgeAcceptance_pos {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (μNeutralBridge : Measure (WFPathSpace t))
    [IsProbabilityMeasure μNeutralBridge] (ϑ : Θ) :
    0 < bridgeAcceptance h ht μNeutralBridge ϑ := by
  rw [bridgeAcceptance_def]
  have hlow : Real.exp (-(t * (h.phiUpper ϑ - h.phiLower ϑ))) ≤
      ∫ ω, Real.exp (-pathExcessIntegral h ht ϑ ω) ∂μNeutralBridge := by
    calc
      Real.exp (-(t * (h.phiUpper ϑ - h.phiLower ϑ)))
        = ∫ _ : WFPathSpace t,
            Real.exp (-(t * (h.phiUpper ϑ - h.phiLower ϑ))) ∂μNeutralBridge := by simp
      _ ≤ ∫ ω, Real.exp (-pathExcessIntegral h ht ϑ ω) ∂μNeutralBridge :=
          integral_mono (integrable_const _)
            (integrable_exp_neg_pathExcessIntegral h ht μNeutralBridge ϑ) fun ω ↦
              Real.exp_le_exp.mpr (neg_le_neg (pathExcessIntegral_le h ht ϑ ω))
  exact (Real.exp_pos _).trans_le hlow

/-- Upper bound $a(x, y; \vartheta) \le 1$ under any probability measure `μNeutralBridge`. -/
theorem bridgeAcceptance_le_one {Θ : Type*} [TopologicalSpace Θ] (h : WFAssumptions Θ)
    {t : ℝ} (ht : 0 ≤ t) (μNeutralBridge : Measure (WFPathSpace t))
    [IsProbabilityMeasure μNeutralBridge] (ϑ : Θ) :
    bridgeAcceptance h ht μNeutralBridge ϑ ≤ 1 := by
  rw [bridgeAcceptance_def]
  calc
    ∫ ω, Real.exp (-pathExcessIntegral h ht ϑ ω) ∂μNeutralBridge
      ≤ ∫ _ : WFPathSpace t, (1 : ℝ) ∂μNeutralBridge :=
        integral_mono (integrable_exp_neg_pathExcessIntegral h ht μNeutralBridge ϑ)
          (integrable_const 1) fun ω ↦
            Real.exp_le_one_iff.mpr (by linarith [pathExcessIntegral_nonneg h ht ϑ ω])
    _ = 1 := by simp

/-- **Lemma 1**: Let $\mathbb{WF}_\vartheta^{t, x, y}$ and
$\mathbb{WF}^{t, x, y}$ be the conditioned bridge probability measures on
$C([0, t], \mathbb{R})$ starting at $x \in [0, 1]$ and ending at $y \in [0, 1]$, related by the
Girsanov–Bayes bridge Radon–Nikodým density
$$\frac{\mathrm{d}\mathbb{WF}_\vartheta^{t,x,y}}{\mathrm{d}\mathbb{WF}^{t,x,y}}(\omega)
  = \frac{p(x, y, t)}{p_\vartheta(x, y; t)}
    \exp\big(A(\omega_t; \vartheta) - A(\omega_0; \vartheta)\big)
    \exp\!\left(-\int_0^t \phi(\omega_s; \vartheta)\,\mathrm{d}s\right).$$
Then the transition density factorizes as
$$p_\vartheta(x, y; t) =
  p(x, y, t)\exp\big(A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta)\big)
  a(x, y; \vartheta).$$ -/
theorem wfTransitionDensity_eq_neutral_mul_bridgeExp {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (ϑ : Θ) {t x y p₀ pϑ : ℝ} (ht : 0 ≤ t)
    (hpϑ : 0 < pϑ)
    (μBridge μNeutralBridge : Measure (WFPathSpace t))
    [IsProbabilityMeasure μBridge] [IsProbabilityMeasure μNeutralBridge]
    (hsupp : ∀ᵐ ω ∂μNeutralBridge,
      (∀ s : Set.Icc (0 : ℝ) t, ω s ∈ Set.Icc (0 : ℝ) 1) ∧
        ω ⟨0, left_mem_Icc.mpr ht⟩ = x ∧ ω ⟨t, right_mem_Icc.mpr ht⟩ = y)
    (hrn : μBridge = μNeutralBridge.withDensity (fun ω ↦ ENNReal.ofReal
      ((p₀ / pϑ) *
        Real.exp (h.antideriv (clampUnit (ω ⟨t, right_mem_Icc.mpr ht⟩)) ϑ -
          h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr ht⟩)) ϑ) *
        Real.exp (-∫ s in (0 : ℝ)..t,
          h.potential (clampUnit (ω (clampHorizon ht s))) ϑ)))) :
    pϑ = p₀ * Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ) *
      bridgeAcceptance h ht μNeutralBridge ϑ := by
  let c : ℝ := (p₀ / pϑ) * Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ)
  let dens : WFPathSpace t → ℝ := fun ω ↦
    (p₀ / pϑ) *
      Real.exp (h.antideriv (clampUnit (ω ⟨t, right_mem_Icc.mpr ht⟩)) ϑ -
        h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr ht⟩)) ϑ) *
      Real.exp (-∫ s in (0 : ℝ)..t,
        h.potential (clampUnit (ω (clampHorizon ht s))) ϑ)
  have hae : dens =ᵐ[μNeutralBridge]
      fun ω ↦ c * Real.exp (-pathExcessIntegral h ht ϑ ω) := by
    filter_upwards [hsupp] with ω hω
    obtain ⟨hmem, h0, ht_eq⟩ := hω
    have hpot_int : IntervalIntegrable
        (fun s : ℝ ↦ h.potential (clampUnit (ω (clampHorizon ht s))) ϑ) volume 0 t := by
      have hcomp : Continuous (fun s : ℝ ↦ clampUnit (ω (clampHorizon ht s))) :=
        continuous_clampUnit.comp (ω.continuous.comp (continuous_clampHorizon ht))
      exact ((h.continuousOn_potential_fst ϑ).comp_continuous hcomp
        fun s ↦ clampUnit_mem_Icc _).intervalIntegrable 0 t
    have hpe : pathExcessIntegral h ht ϑ ω =
        (∫ s in (0 : ℝ)..t, h.potential (clampUnit (ω (clampHorizon ht s))) ϑ) -
          t * h.phiLower ϑ := by
      rw [pathExcessIntegral_def]
      unfold pathExcessIntegrand
      rw [intervalIntegral.integral_sub hpot_int intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hc0 : clampUnit (ω ⟨0, left_mem_Icc.mpr ht⟩) = x := by
      rw [clampUnit_of_mem_Icc (hmem _), h0]
    have hct : clampUnit (ω ⟨t, right_mem_Icc.mpr ht⟩) = y := by
      rw [clampUnit_of_mem_Icc (hmem _), ht_eq]
    simp only [dens, c, hc0, hct, hpe]
    rw [mul_assoc (p₀ / pϑ), mul_assoc (p₀ / pϑ), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hint_rhs : Integrable (fun ω ↦ c * Real.exp (-pathExcessIntegral h ht ϑ ω)) μNeutralBridge :=
    (integrable_exp_neg_pathExcessIntegral h ht μNeutralBridge ϑ).const_mul c
  have hint_dens : Integrable dens μNeutralBridge := hint_rhs.congr hae.symm
  have hnn_dens : 0 ≤ᵐ[μNeutralBridge] dens := by
    filter_upwards [hae] with ω hω
    rw [hω]
    by_cases hp₀ : 0 ≤ p₀
    · exact mul_nonneg (mul_nonneg (div_nonneg hp₀ hpϑ.le) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    · push Not at hp₀
      exfalso
      have h1 : (μBridge Set.univ).toReal = 1 := by simp
      rw [hrn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
      have hle0 : ∀ ω', ENNReal.ofReal (dens ω') = 0 := by
        intro ω'
        apply ENNReal.ofReal_of_nonpos
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hp₀.le hpϑ.le)
            (Real.exp_pos _).le) (Real.exp_pos _).le
      rw [lintegral_congr hle0, lintegral_zero, ENNReal.toReal_zero] at h1
      norm_num at h1
  have h1 : (1 : ℝ) = ∫ ω, dens ω ∂μNeutralBridge := by
    calc
      (1 : ℝ) = (μBridge Set.univ).toReal := by simp
      _ = (∫⁻ ω, ENNReal.ofReal (dens ω) ∂μNeutralBridge).toReal := by
            rw [hrn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = ∫ ω, dens ω ∂μNeutralBridge :=
            (integral_eq_lintegral_of_nonneg_ae hnn_dens hint_dens.aestronglyMeasurable).symm
  rw [integral_congr_ae hae, integral_const_mul, ← bridgeAcceptance_def] at h1
  have hmul : pϑ * 1 =
      pϑ * (c * bridgeAcceptance h ht μNeutralBridge ϑ) := congr_arg (pϑ * ·) h1
  simp only [mul_one, c] at hmul
  calc
    pϑ = pϑ * ((p₀ / pϑ) *
          Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ) *
          bridgeAcceptance h ht μNeutralBridge ϑ) := hmul
    _ = p₀ * Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ) *
          bridgeAcceptance h ht μNeutralBridge ϑ := by
        field_simp [hpϑ.ne']

/-! ### 4. Non-Vacuous Concrete Bridge Witness on `WFPathSpace 1` -/

/-- Concrete linear bridge path $\omega_{x,y}(s) = (1 - s)x + s y$ in `WFPathSpace 1` for
$x, y \in [0, 1]$. -/
noncomputable def linearUnitBridgePath (x y : ℝ) : WFPathSpace 1 where
  toFun s := (1 - (s : ℝ)) * x + (s : ℝ) * y
  continuous_toFun := by fun_prop

/-- Non-vacuity witness showing that the hypotheses of `WFAssumptions` and
`wfTransitionDensity_eq_neutral_mul_bridgeExp` are jointly inhabited on `WFPathSpace 1`
(`C(Set.Icc 0 1, ℝ)`) with strictly positive mutation rates $\theta_a = \theta_A = 1/50$ and
nonzero selection drift $\eta(x; \vartheta) = \vartheta / 2$ at $\vartheta = 7/10$. -/
theorem exists_nonneutral_wfBridge_witness :
    ∃ (h : WFAssumptions ℝ) (p₀ pϑ : ℝ)
      (μBridge μNeutralBridge : Measure (WFPathSpace 1)),
      0 < p₀ ∧ 0 < pϑ ∧
      IsProbabilityMeasure μBridge ∧ IsProbabilityMeasure μNeutralBridge ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, wfDrift h.θa h.θA (fun z ↦ h.η z (7 / 10)) x ≠
        neutralDrift h.θa h.θA x) ∧
      pϑ = p₀ * Real.exp (h.antideriv (3 / 4) (7 / 10) - h.antideriv (1 / 4) (7 / 10) -
        1 * h.phiLower (7 / 10)) * bridgeAcceptance h zero_le_one μNeutralBridge (7 / 10) := by
  let h : WFAssumptions ℝ := {
    θa := 1 / 50
    θA := 1 / 50
    θa_pos := by norm_num
    θA_pos := by norm_num
    η := fun _ ϑ ↦ ϑ / 2
    ηDeriv := fun _ _ ↦ 0
    hasDerivAt_η := fun _ _ _ ↦ hasDerivAt_const _ _
    continuousOn_ηDeriv := fun _ ↦ continuousOn_const
    continuousOn_η_fst := fun _ ↦ continuousOn_const
    continuous_η_snd := fun _ _ ↦ by fun_prop
    phiLower := fun ϑ ↦ min ((ϑ / 4) * (1 / 50)) (-(ϑ / 4) * (1 / 50))
    phiUpper := fun ϑ ↦
      (1 / 32) * (ϑ ^ 2 + 4 * ϑ * ((1 / 50 : ℝ) - 1 / 50) + 4 * ((1 / 50 : ℝ) + 1 / 50) ^ 2)
    continuous_phiLower := by fun_prop
    continuous_phiUpper := by fun_prop
    continuousOn_potential_fst := fun _ ↦ by unfold girsanovPotential neutralDrift; fun_prop
    continuous_potential_snd := fun _ _ ↦ by unfold girsanovPotential neutralDrift; fun_prop
    phiLower_le_potential := fun ϑ x hx ↦ by
      simp only [girsanovPotential_apply, neutralDrift_apply]
      have h0 : (0 : ℝ) ≤ x := hx.1
      have h1 : x ≤ 1 := hx.2
      have hsq : 0 ≤ x * (1 - x) * ((ϑ / 2) ^ 2 + 0) :=
        mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (by positivity)
      rcases le_total ϑ 0 with hϑ | hϑ
      · refine (min_le_left _ _).trans ?_
        nlinarith
      · refine (min_le_right _ _).trans ?_
        nlinarith
    potential_le_phiUpper := fun ϑ x _ ↦ by
      simp only [girsanovPotential_apply, neutralDrift_apply]
      have hdiff :
          (1 / 32) * (ϑ ^ 2 + 4 * ϑ * ((1 / 50 : ℝ) - 1 / 50) + 4 * ((1 / 50 : ℝ) + 1 / 50) ^ 2) -
            (1 / 2) * (x * (1 - x) * ((ϑ / 2) ^ 2 + 0) +
              2 * (ϑ / 2) * ((1 / 2) * (1 / 50 - (1 / 50 + 1 / 50) * x))) =
          (1 / 8) * (ϑ * x - ϑ / 2 + (1 / 50 + 1 / 50)) ^ 2 := by ring
      linarith [sq_nonneg (ϑ * x - ϑ / 2 + (1 / 50 + 1 / 50))]
    antiderivUpper := fun ϑ ↦ |ϑ / 2|
    antideriv_le_upper := fun ϑ x hx ↦ by
      simp only [girsanovAntideriv_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      calc
        x * (ϑ / 2) ≤ |x * (ϑ / 2)| := le_abs_self _
        _ = |x| * |ϑ / 2| := abs_mul _ _
        _ = x * |ϑ / 2| := by rw [abs_of_nonneg hx.1]
        _ ≤ 1 * |ϑ / 2| := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
        _ = |ϑ / 2| := one_mul _
    continuous_antideriv_snd := fun x _ ↦ by
      simp only [girsanovAntideriv_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      fun_prop
  }
  let ω₀ : WFPathSpace 1 := linearUnitBridgePath (1 / 4) (3 / 4)
  let μNeutralBridge : Measure (WFPathSpace 1) := Measure.dirac ω₀
  let p₀ : ℝ := 1
  let pϑ : ℝ := p₀ * Real.exp (h.antideriv (3 / 4) (7 / 10) - h.antideriv (1 / 4) (7 / 10) -
    1 * h.phiLower (7 / 10)) * bridgeAcceptance h zero_le_one μNeutralBridge (7 / 10)
  have hp₀ : 0 < p₀ := zero_lt_one
  have hpϑ : 0 < pϑ :=
    mul_pos (mul_pos hp₀ (Real.exp_pos _))
      (bridgeAcceptance_pos h zero_le_one μNeutralBridge (7 / 10))
  let μBridge : Measure (WFPathSpace 1) := μNeutralBridge.withDensity (fun ω ↦ ENNReal.ofReal
    ((p₀ / pϑ) *
      Real.exp (h.antideriv (clampUnit (ω ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (7 / 10) -
        h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (7 / 10)) *
      Real.exp (-∫ s in (0 : ℝ)..1,
        h.potential (clampUnit (ω (clampHorizon zero_le_one s))) (7 / 10))))
  have h0 : ω₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 / 4 := by simp [ω₀, linearUnitBridgePath]
  have h1 : ω₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 3 / 4 := by simp [ω₀, linearUnitBridgePath]
  have hprob_bridge : IsProbabilityMeasure μBridge := by
    refine ⟨?_⟩
    have hcont_anti : ContinuousOn (fun z ↦ h.antideriv z (7 / 10)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_girsanovAntideriv (h.continuousOn_η_fst (7 / 10))
    have hmeas_dens : Measurable (fun ω : WFPathSpace 1 ↦ ENNReal.ofReal
        ((p₀ / pϑ) *
          Real.exp (h.antideriv (clampUnit (ω ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (7 / 10) -
            h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (7 / 10)) *
          Real.exp (-∫ s in (0 : ℝ)..1,
            h.potential (clampUnit (ω (clampHorizon zero_le_one s))) (7 / 10)))) := by
      have hc1 : Continuous (fun ω : WFPathSpace 1 ↦
          h.antideriv (clampUnit (ω ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (7 / 10)) :=
        hcont_anti.comp_continuous (continuous_clampUnit.comp
          (continuous_eval.comp (continuous_id.prodMk continuous_const)))
          fun ω ↦ clampUnit_mem_Icc _
      have hc0 : Continuous (fun ω : WFPathSpace 1 ↦
          h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (7 / 10)) :=
        hcont_anti.comp_continuous (continuous_clampUnit.comp
          (continuous_eval.comp (continuous_id.prodMk continuous_const)))
          fun ω ↦ clampUnit_mem_Icc _
      have hcint : Continuous (fun ω : WFPathSpace 1 ↦
          ∫ s in (0 : ℝ)..1,
            h.potential (clampUnit (ω (clampHorizon zero_le_one s))) (7 / 10)) := by
        have heq : (fun ω : WFPathSpace 1 ↦ ∫ s in (0 : ℝ)..1,
            h.potential (clampUnit (ω (clampHorizon zero_le_one s))) (7 / 10)) =
            fun ω ↦ pathExcessIntegral h zero_le_one (7 / 10) ω + 1 * h.phiLower (7 / 10) := by
          ext ω
          rw [pathExcessIntegral_def]
          unfold pathExcessIntegrand
          have hint : IntervalIntegrable
              (fun s : ℝ ↦ h.potential (clampUnit (ω (clampHorizon zero_le_one s))) (7 / 10))
              volume 0 1 := by
            have hcomp : Continuous (fun s : ℝ ↦ clampUnit (ω (clampHorizon zero_le_one s))) :=
              continuous_clampUnit.comp (ω.continuous.comp (continuous_clampHorizon zero_le_one))
            exact ((h.continuousOn_potential_fst (7 / 10)).comp_continuous hcomp
              fun s ↦ clampUnit_mem_Icc _).intervalIntegrable 0 1
          rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring
        rw [heq]
        exact (continuous_pathExcessIntegral h zero_le_one (7 / 10)).add continuous_const
      exact (ENNReal.measurable_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp (hc1.sub hc0))).mul
          (Real.continuous_exp.comp hcint.neg)).measurable)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_dirac' _ hmeas_dens]
    have hacc : bridgeAcceptance h zero_le_one μNeutralBridge (7 / 10) =
        Real.exp (-pathExcessIntegral h zero_le_one (7 / 10) ω₀) := by
      rw [bridgeAcceptance_def, integral_dirac']
      exact (Real.continuous_exp.comp
        (continuous_pathExcessIntegral h zero_le_one (7 / 10)).neg).stronglyMeasurable
    have hpe : pathExcessIntegral h zero_le_one (7 / 10) ω₀ =
        (∫ s in (0 : ℝ)..1,
          h.potential (clampUnit (ω₀ (clampHorizon zero_le_one s))) (7 / 10)) -
          1 * h.phiLower (7 / 10) := by
      rw [pathExcessIntegral_def]
      unfold pathExcessIntegrand
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ h.potential (clampUnit (ω₀ (clampHorizon zero_le_one s))) (7 / 10))
          volume 0 1 := by
        have hcomp : Continuous (fun s : ℝ ↦ clampUnit (ω₀ (clampHorizon zero_le_one s))) :=
          continuous_clampUnit.comp (ω₀.continuous.comp (continuous_clampHorizon zero_le_one))
        exact ((h.continuousOn_potential_fst (7 / 10)).comp_continuous hcomp
          fun s ↦ clampUnit_mem_Icc _).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hc0 : clampUnit (ω₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 1 / 4 := by
      rw [h0, clampUnit_of_mem_Icc (by constructor <;> norm_num)]
    have hc1 : clampUnit (ω₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩) = 3 / 4 := by
      rw [h1, clampUnit_of_mem_Icc (by constructor <;> norm_num)]
    have heq1 : (p₀ / pϑ) *
        Real.exp (h.antideriv (clampUnit (ω₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (7 / 10) -
          h.antideriv (clampUnit (ω₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (7 / 10)) *
        Real.exp (-∫ s in (0 : ℝ)..1,
          h.potential (clampUnit (ω₀ (clampHorizon zero_le_one s))) (7 / 10)) = 1 := by
      rw [hc0, hc1]
      simp only [pϑ, hacc, hpe]
      rw [mul_assoc (p₀ / _), mul_assoc p₀, ← Real.exp_add, ← Real.exp_add]
      have hexp : h.antideriv (3 / 4) (7 / 10) - h.antideriv (1 / 4) (7 / 10) -
          1 * h.phiLower (7 / 10) +
          -((∫ s in (0 : ℝ)..1,
              h.potential (clampUnit (ω₀ (clampHorizon zero_le_one s))) (7 / 10)) -
            1 * h.phiLower (7 / 10)) =
          h.antideriv (3 / 4) (7 / 10) - h.antideriv (1 / 4) (7 / 10) +
            -(∫ s in (0 : ℝ)..1,
              h.potential (clampUnit (ω₀ (clampHorizon zero_le_one s))) (7 / 10)) := by ring
      rw [hexp]
      have hne : p₀ * Real.exp (h.antideriv (3 / 4) (7 / 10) - h.antideriv (1 / 4) (7 / 10) +
          -(∫ s in (0 : ℝ)..1,
            h.potential (clampUnit (ω₀ (clampHorizon zero_le_one s))) (7 / 10))) ≠ 0 :=
        mul_ne_zero hp₀.ne' (Real.exp_pos _).ne'
      field_simp [hne]
    rw [heq1, ENNReal.ofReal_one]
  refine ⟨h, p₀, pϑ, μBridge, μNeutralBridge, hp₀, hpϑ, hprob_bridge, inferInstance, ?_, rfl⟩
  intro x hx hcontra
  simp only [wfDrift_apply, add_eq_left, mul_eq_zero] at hcontra
  rcases hcontra with (rfl | h1') | h2
  · linarith [hx.1]
  · linarith [hx.2]
  · simp only [h] at h2
    norm_num at h2

end Papers.arxiv_2303_05390
