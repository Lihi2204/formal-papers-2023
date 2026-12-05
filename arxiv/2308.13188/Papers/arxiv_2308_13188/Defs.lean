module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Shared Definitions for `arxiv-2308.13188`

Defines the harmonic mapping classes $\mathcal{H}$, $\mathcal{H}_0$,
$\tilde{G}^0_{\mathcal{H}}(\beta)$, boundary distance $d(w, \partial U)$, and the generalized
Bohr functionals studied in Molla Basir Ahamed, *Generalized Bohr inequalities for certain classes
of functions and their applications*, `arXiv:2308.13188v1`, reusing canonical unit-disc and
harmonic-mapping foundations from `PaperLib` under standard Lean axioms.

## Main declarations

- `harmEval`, `IsHarmonicOnDisc`, `IsHarmonicOnDisc.harmonicOnNhd`, `InClassH`, `InClassH0`,
  `InClassGtilde0`: canonical harmonic decomposition $f = h + \overline{g}$, harmonicity on
  `Metric.ball (0 : ℂ) 1`, and normalized subclasses $\mathcal{H}$, $\mathcal{H}_0$, and
  $\tilde{G}^0_{\mathcal{H}}(\beta)$.
- `boundaryDist`: Euclidean boundary distance $d(w, \partial U)$.
- `bohrFunctionalC`, `bohrFunctionalA`, `harmonicBohrS`: generalized Bohr functionals
  $\mathcal{C}_f(\varphi, \Phi, p, r)$, $A_f(\varphi, p, r)$, and
  $S^{h,g}_{\mu, \lambda, m, N}(r, z)$ using `Complex.taylorCoeffAtZero`.

## Source correspondence

- `main.tex` (Sections 1–3, `\eqref{B-eq-3.1}`).

## Formalization notes

None in the definitions and basic properties below; see `README.md` (`## Formalization Notes`) for
compiled paper discrepancies documented in downstream modules.
-/

public section

open InnerProductSpace Metric Set
open scoped ComplexConjugate BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Core Analytic and Harmonic Definitions -/

section Defs

/-- Canonical evaluation `f(z) = h(z) + conj (g(z))` for analytic/co-analytic parts `h, g`. -/
def harmEval (h g : ℂ → ℂ) (z : ℂ) : ℂ := h z + star (g z)

@[simp, grind =]
theorem harmEval_apply (h g : ℂ → ℂ) (z : ℂ) : harmEval h g z = h z + star (g z) := by
  rw [harmEval]

/-- Complex-valued harmonic mapping on `Metric.ball (0 : ℂ) 1` with canonical decomposition
`h + conj g` (`h, g` holomorphic on `ball 0 1`, `g 0 = 0`). -/
def IsHarmonicOnDisc (h g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0

@[simp, grind =]
theorem isHarmonicOnDisc_iff {h g : ℂ → ℂ} :
    IsHarmonicOnDisc h g ↔
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 0 :=
  Iff.rfl

/-- Any pair satisfying `IsHarmonicOnDisc h g` defines a harmonic mapping `harmEval h g` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsHarmonicOnDisc.harmonicOnNhd {h g : ℂ → ℂ} (hf : IsHarmonicOnDisc h g) :
    HarmonicOnNhd (harmEval h g) (ball (0 : ℂ) 1) := by
  have hharm := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (hf.1.analyticOnNhd isOpen_ball) (hf.2.1.analyticOnNhd isOpen_ball)
  have heq : (fun z ↦ h z + conj (g z)) = harmEval h g := funext fun z ↦ by
    rw [harmEval_apply, starRingEnd_apply]
  rwa [← heq]

/-- Normalized harmonic class $\mathcal{H}$: `h, g` holomorphic on `ball 0 1` with
`h 0 = 0`, `deriv h 0 = 1`, and `g 0 = 0`. -/
def InClassH (h g : ℂ → ℂ) : Prop :=
  IsHarmonicOnDisc h g ∧ h 0 = 0 ∧ deriv h 0 = 1

@[simp, grind =]
theorem inClassH_iff {h g : ℂ → ℂ} :
    InClassH h g ↔ IsHarmonicOnDisc h g ∧ h 0 = 0 ∧ deriv h 0 = 1 :=
  Iff.rfl

/-- Normalized harmonic class $\mathcal{H}_0$: `InClassH h g` with `deriv g 0 = 0`. -/
def InClassH0 (h g : ℂ → ℂ) : Prop :=
  InClassH h g ∧ deriv g 0 = 0

@[simp, grind =]
theorem inClassH0_iff {h g : ℂ → ℂ} :
    InClassH0 h g ↔ InClassH h g ∧ deriv g 0 = 0 :=
  Iff.rfl

/-- Harmonic subclass $\tilde{G}^0_{\mathcal{H}}(\beta)$: `h, g ∈ \mathcal{H}_0` satisfying
`Re(h(z)/z) - \beta > |g(z)/z|` for all nonzero `z ∈ \mathbb{D}`, and `1 - \beta > 0`
(the continuous limit at `z = 0`). -/
def InClassGtilde0 (β : ℝ) (h g : ℂ → ℂ) : Prop :=
  InClassH0 h g ∧ β < 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖g z / z‖ < (h z / z).re - β

@[simp, grind =]
theorem inClassGtilde0_iff {β : ℝ} {h g : ℂ → ℂ} :
    InClassGtilde0 β h g ↔
      InClassH0 h g ∧ β < 1 ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖g z / z‖ < (h z / z).re - β :=
  Iff.rfl

/-- Euclidean boundary distance $d(w, \partial U)$ of `w : ℂ` to `frontier U`. -/
noncomputable def boundaryDist (U : Set ℂ) (w : ℂ) : ℝ :=
  Metric.infDist w (frontier U)

theorem boundaryDist_def (U : Set ℂ) (w : ℂ) :
    boundaryDist U w = Metric.infDist w (frontier U) := by rw [boundaryDist]

/-- Generalized Bohr functional
$\mathcal{C}_f(\varphi, \Phi, p, r) = |a_0|^p \varphi_0(r) + \sum_{k=1}^\infty |a_k| \varphi_k(r) +
\sum_{k=1}^\infty \Phi_k(r) |a_k|^2 \varphi_k(r)^2$. -/
noncomputable def bohrFunctionalC (f : ℂ → ℂ) (φ Φ : ℕ → ℝ → ℝ) (p r : ℝ) : ℝ :=
  ‖Complex.taylorCoeffAtZero f 0‖ ^ p * φ 0 r +
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r) +
    (∑' k : ℕ, Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2)

theorem bohrFunctionalC_def (f : ℂ → ℂ) (φ Φ : ℕ → ℝ → ℝ) (p r : ℝ) :
    bohrFunctionalC f φ Φ p r =
      ‖Complex.taylorCoeffAtZero f 0‖ ^ p * φ 0 r +
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r) +
        (∑' k : ℕ, Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 *
          φ (k + 1) r ^ 2) := by
  rw [bohrFunctionalC]

/-- Generalized Bohr functional $A_f(\varphi, p, r) = |a_0|^p \varphi_0(r) +
\sum_{k=1}^\infty |a_k| \varphi_k(r)$. -/
noncomputable def bohrFunctionalA (f : ℂ → ℂ) (φ : ℕ → ℝ → ℝ) (p r : ℝ) : ℝ :=
  ‖Complex.taylorCoeffAtZero f 0‖ ^ p * φ 0 r +
    ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r

theorem bohrFunctionalA_def (f : ℂ → ℂ) (φ : ℕ → ℝ → ℝ) (p r : ℝ) :
    bohrFunctionalA f φ p r =
      ‖Complex.taylorCoeffAtZero f 0‖ ^ p * φ 0 r +
        ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r := by
  rw [bohrFunctionalA]

/-- Generalized harmonic Bohr-type functional $S^{h,g}_{\mu, \lambda, m, N}(r, z)$ for
$f = h + \overline{g}$, with $t = \lfloor (N - 1)/2 \rfloor$. -/
noncomputable def harmonicBohrS (h g : ℂ → ℂ) (μ lam : ℝ) (m N : ℕ) (r : ℝ) (z : ℂ) : ℝ :=
  let t : ℕ := (N - 1) / 2
  ‖harmEval h g z‖ ^ m +
    (∑' k : ℕ,
      (‖Complex.taylorCoeffAtZero h (N + k)‖ + ‖Complex.taylorCoeffAtZero g (N + k)‖) *
        r ^ (N + k)) +
    μ * (if 0 < t then (1 : ℝ) else 0) *
      (∑ k ∈ Finset.Icc 1 t,
        (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2) *
      (r ^ N / (1 - r)) +
    lam * (1 + r / (1 - r)) *
      (∑' k : ℕ,
        (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k)))

theorem harmonicBohrS_def (h g : ℂ → ℂ) (μ lam : ℝ) (m N : ℕ) (r : ℝ) (z : ℂ) :
    harmonicBohrS h g μ lam m N r z =
      let t : ℕ := (N - 1) / 2
      ‖harmEval h g z‖ ^ m +
        (∑' k : ℕ,
          (‖Complex.taylorCoeffAtZero h (N + k)‖ + ‖Complex.taylorCoeffAtZero g (N + k)‖) *
            r ^ (N + k)) +
        μ * (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t,
            (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2) *
          (r ^ N / (1 - r)) +
        lam * (1 + r / (1 - r)) *
          (∑' k : ℕ,
            (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
              ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k))) := by
  rw [harmonicBohrS]

end Defs

end Papers.arxiv_2308_13188
