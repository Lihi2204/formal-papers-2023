module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Ashyani, Yu-Heng Wu, Huan-Wei Hsu,
   Torbjörn E. M. Nordling, "An analysis of $\mathbb{P}$-invariance and dynamical compensation
   properties from a control perspective", arXiv:2303.10996 (v1),
   https://arxiv.org/abs/2303.10996v1, DOI: https://doi.org/10.1186/s12859-024-05718-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dynamical Compensation ODE Models and Adaptive PI Feedback

This module formalizes Section 2 of
Ashyani, Wu, Hsu, and Nordling (`arXiv:2303.10996v1`):

1. The three-dimensional hormonal circuit reaction model of Karin et al. (2016).
2. Its two-dimensional reduction and the variable substitution
   `\tilde{z}(t) = s z(t)`, establishing
   dynamical compensation (DC) of the output `y(t)` with respect to `s > 0`.
3. The two-dimensional adaptive proportional-integral (PI) feedback extension
   (`\label{extend}`, Fig. `\ref{fig:block_diagram_adaptive_PI}`) in both `(y, z)` and
   `(x₁, x₂) = (z, y)` coordinates.

## Main declarations

- `KarinCircuit` & `IsKarinCircuitSol`: 3D hormonal circuit ODE system.
- `SimplifiedCircuit` & `IsSimplifiedCircuitSol`: 2D simplified circuit ODE system.
- `simplified_dynamical_compensation_s` & `simplified_dynamical_compensation_rescale`: scaling
  equivalence `z̃(t) = s z(t)` proving output invariance in `s ≠ 0`.
- `AdaptivePI`, `adaptivePIField`, `IsAdaptivePISol`, and `adaptivePIStateField`:
  the adaptive PI feedback control system.

## Source correspondence

- `elsarticle-template-num_single_column.tex`, Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10996

/-- Parameters of the three-dimensional hormonal circuit model of Karin et al. (2016). -/
@[ext]
structure KarinCircuit where
  /-- Basal input rate `u₀`. -/
  u₀ : ℝ
  /-- Target output set-point `y₀`. -/
  y₀ : ℝ
  /-- Feedback gain `s` of hormone `x(t)` on output `y(t)`. -/
  s : ℝ
  /-- Secretion gain `p` of functional mass `z(t)` on hormone `x(t)`. -/
  p : ℝ

/-- Solution predicate for the three-dimensional hormonal circuit model
`\dot{y} = u₀ + u(t) - s x(t) y(t)`, `\dot{x} = p z(t) y(t) - x(t)`,
`\dot{z} = z(t)(y(t) - y₀)`. -/
def IsKarinCircuitSol (P : KarinCircuit) (u y x z : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt y (P.u₀ + u t - P.s * x t * y t) t ∧
    HasDerivAt x (P.p * z t * y t - x t) t ∧
    HasDerivAt z (z t * (y t - P.y₀)) t

@[simp]
theorem isKarinCircuitSol_iff (P : KarinCircuit) (u y x z : ℝ → ℝ) :
    IsKarinCircuitSol P u y x z ↔
      ∀ t : ℝ,
        HasDerivAt y (P.u₀ + u t - P.s * x t * y t) t ∧
        HasDerivAt x (P.p * z t * y t - x t) t ∧
        HasDerivAt z (z t * (y t - P.y₀)) t := Iff.rfl

/-- Parameters of the two-dimensional simplified hormonal circuit model. -/
@[ext]
structure SimplifiedCircuit where
  /-- Basal input rate `u₀`. -/
  u₀ : ℝ
  /-- Target output set-point `y₀`. -/
  y₀ : ℝ
  /-- Feedback gain `s` of state `z(t)` on output `y(t)`. -/
  s : ℝ

/-- Solution predicate for the two-dimensional simplified circuit model
`\dot{y} = u₀ + u(t) - s z(t) y(t)`, `\dot{z} = z(t)(y(t) - y₀)`. -/
def IsSimplifiedCircuitSol (P : SimplifiedCircuit) (u y z : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt y (P.u₀ + u t - P.s * z t * y t) t ∧
    HasDerivAt z (z t * (y t - P.y₀)) t

@[simp]
theorem isSimplifiedCircuitSol_iff (P : SimplifiedCircuit) (u y z : ℝ → ℝ) :
    IsSimplifiedCircuitSol P u y z ↔
      ∀ t : ℝ,
        HasDerivAt y (P.u₀ + u t - P.s * z t * y t) t ∧
        HasDerivAt z (z t * (y t - P.y₀)) t := Iff.rfl

/-- Solution predicate for the `s`-independent scaled simplified circuit model
`\dot{y} = u₀ + u(t) - \tilde{z}(t) y(t)`, `\dot{\tilde{z}} = \tilde{z}(t)(y(t) - y₀)`. -/
def IsScaledSimplifiedSol (u₀ y₀ : ℝ) (u y zTilde : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt y (u₀ + u t - zTilde t * y t) t ∧
    HasDerivAt zTilde (zTilde t * (y t - y₀)) t

@[simp]
theorem isScaledSimplifiedSol_iff (u₀ y₀ : ℝ) (u y zTilde : ℝ → ℝ) :
    IsScaledSimplifiedSol u₀ y₀ u y zTilde ↔
      ∀ t : ℝ,
        HasDerivAt y (u₀ + u t - zTilde t * y t) t ∧
        HasDerivAt zTilde (zTilde t * (y t - y₀)) t := Iff.rfl

/-- Under the change of variable `z̃(t) = s * z(t)` with `s ≠ 0`, solutions `(y, z)` of the
simplified two-dimensional circuit model correspond bijectively to solutions `(y, z̃)` of the
parameter-independent system, proving that
the output `y(t)` is invariant to changes in `s ≠ 0` when `z(0) = z̃(0) / s`. -/
theorem simplified_dynamical_compensation_s {u₀ y₀ s : ℝ} (hs : s ≠ 0) {u y z : ℝ → ℝ} :
    IsSimplifiedCircuitSol ⟨u₀, y₀, s⟩ u y z ↔
      IsScaledSimplifiedSol u₀ y₀ u y (fun t ↦ s * z t) := by
  constructor
  · intro h t
    obtain ⟨hy, hz⟩ := h t
    refine ⟨?_, ?_⟩
    · exact hy
    · convert hz.const_mul s using 1
      ring
  · intro h t
    obtain ⟨hy, hz⟩ := h t
    refine ⟨?_, ?_⟩
    · exact hy
    · have hz' := hz.const_mul s⁻¹
      have hfn : (fun τ ↦ s⁻¹ * (s * z τ)) = z := by
        ext τ
        field_simp
      rw [hfn] at hz'
      convert hz' using 1
      field_simp

/-- Direct rescaling invariance of the simplified hormonal circuit between any two nonzero
feedback gains `s₁` and `s₂`: replacing `z(t)` by `(s₁ / s₂) * z(t)` preserves the output
trajectory `y(t)` identically. -/
theorem simplified_dynamical_compensation_rescale {u₀ y₀ s₁ s₂ : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) {u y z : ℝ → ℝ} :
    IsSimplifiedCircuitSol ⟨u₀, y₀, s₁⟩ u y z ↔
      IsSimplifiedCircuitSol ⟨u₀, y₀, s₂⟩ u y (fun t ↦ (s₁ / s₂) * z t) := by
  rw [simplified_dynamical_compensation_s hs₁, simplified_dynamical_compensation_s hs₂]
  have hfn : (fun t ↦ s₂ * (s₁ / s₂ * z t)) = (fun t ↦ s₁ * z t) := by
    ext t
    field_simp
  rw [hfn]

/-- Parameters `(b, c, l, s)` of the two-dimensional adaptive proportional-integral (PI)
feedback model (`\label{extend}`, Fig. `\ref{fig:block_diagram_adaptive_PI}`). -/
@[ext]
structure AdaptivePI where
  /-- Open-loop exponential growth rate `b`. -/
  b : ℝ
  /-- Integral adaptation rate `c`. -/
  c : ℝ
  /-- Reference weighting affinity `l` in the proportional error `l r(t) - y(t)`. -/
  l : ℝ
  /-- Adaptive gain scaling parameter `s` in `θ(t) = s z(t)`. -/
  s : ℝ

/-- Positive parameter regime (`b > 0, c > 0, l > 0, s > 0`) assumed in Section 2 of
`arXiv:2303.10996v1`. -/
def AdaptivePI.IsPositive (P : AdaptivePI) : Prop :=
  0 < P.b ∧ 0 < P.c ∧ 0 < P.l ∧ 0 < P.s

@[simp]
theorem AdaptivePI.isPositive_iff (P : AdaptivePI) :
    P.IsPositive ↔ 0 < P.b ∧ 0 < P.c ∧ 0 < P.l ∧ 0 < P.s := Iff.rfl

/-- Adaptive gain `θ(t) = s z(t)` in Fig. `\ref{fig:block_diagram_adaptive_PI}`. -/
def AdaptivePI.adaptiveGain (P : AdaptivePI) (z : ℝ) : ℝ :=
  P.s * z

@[simp]
theorem AdaptivePI.adaptiveGain_apply (P : AdaptivePI) (z : ℝ) :
    P.adaptiveGain z = P.s * z := by
  simp [AdaptivePI.adaptiveGain]

/-- Adaptive PI control signal `u_c(t) = s z(t) (l r(t) - y(t))` in
Fig. `\ref{fig:block_diagram_adaptive_PI}`. -/
def AdaptivePI.controlSignal (P : AdaptivePI) (r y z : ℝ) : ℝ :=
  P.adaptiveGain z * (P.l * r - y)

@[simp]
theorem AdaptivePI.controlSignal_apply (P : AdaptivePI) (r y z : ℝ) :
    P.controlSignal r y z = P.s * z * (P.l * r - y) := by
  simp [AdaptivePI.controlSignal, AdaptivePI.adaptiveGain]

/-- Right-hand side vector field of the adaptive PI feedback system in `(y, z)` coordinates:
`F(y, z) = (b y + d + s z (l r - y), -c z (r - y))`. -/
def adaptivePIField (P : AdaptivePI) (r d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (P.b * p.1 + d + P.s * p.2 * (P.l * r - p.1), -P.c * p.2 * (r - p.1))

@[simp]
theorem adaptivePIField_fst (P : AdaptivePI) (r d y z : ℝ) :
    (adaptivePIField P r d (y, z)).1 = P.b * y + d + P.s * z * (P.l * r - y) := by
  simp [adaptivePIField]

@[simp]
theorem adaptivePIField_snd (P : AdaptivePI) (r d y z : ℝ) :
    (adaptivePIField P r d (y, z)).2 = -P.c * z * (r - y) := by
  simp [adaptivePIField]

/-- Component expansion of `adaptivePIField` on an arbitrary state `p : ℝ × ℝ`. -/
theorem adaptivePIField_apply (P : AdaptivePI) (r d : ℝ) (p : ℝ × ℝ) :
    adaptivePIField P r d p =
      (P.b * p.1 + d + P.s * p.2 * (P.l * r - p.1), -P.c * p.2 * (r - p.1)) := by
  simp [adaptivePIField]

/-- The first component of `adaptivePIField` equals the open-loop plant dynamics
`b y + d + u_c` driven by `u_c = controlSignal` (Fig. `\ref{fig:block_diagram_adaptive_PI}`). -/
theorem adaptivePIField_fst_eq_plant (P : AdaptivePI) (r d y z : ℝ) :
    (adaptivePIField P r d (y, z)).1 = P.b * y + d + P.controlSignal r y z := by
  simp

/-- Solution predicate for the adaptive PI feedback system with time-varying
reference `r(t)` and disturbance `d(t)`. -/
def IsAdaptivePISol (P : AdaptivePI) (r d y z : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt y (P.b * y t + d t + P.s * z t * (P.l * r t - y t)) t ∧
    HasDerivAt z (-P.c * z t * (r t - y t)) t

@[simp]
theorem isAdaptivePISol_iff (P : AdaptivePI) (r d y z : ℝ → ℝ) :
    IsAdaptivePISol P r d y z ↔
      ∀ t : ℝ,
        HasDerivAt y (P.b * y t + d t + P.s * z t * (P.l * r t - y t)) t ∧
        HasDerivAt z (-P.c * z t * (r t - y t)) t := Iff.rfl

/-- Right-hand side vector field in Sontag's state-output coordinates `(x₁, x₂) = (z, y)` with
output `g(x₁, x₂) = x₂ = y`. -/
def adaptivePIStateField (P : AdaptivePI) (r d : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-P.c * x.1 * (r - x.2), P.b * x.2 + d + P.s * x.1 * (P.l * r - x.2))

@[simp]
theorem adaptivePIStateField_fst (P : AdaptivePI) (r d x₁ x₂ : ℝ) :
    (adaptivePIStateField P r d (x₁, x₂)).1 = -P.c * x₁ * (r - x₂) := by
  simp [adaptivePIStateField]

@[simp]
theorem adaptivePIStateField_snd (P : AdaptivePI) (r d x₁ x₂ : ℝ) :
    (adaptivePIStateField P r d (x₁, x₂)).2 = P.b * x₂ + d + P.s * x₁ * (P.l * r - x₂) := by
  simp [adaptivePIStateField]

/-- Coordinate swap equivalence between `(y, z)` solutions and
`(x₁, x₂) = (z, y)` solutions. -/
theorem isAdaptivePISol_iff_stateField (P : AdaptivePI) (r d y z : ℝ → ℝ) :
    IsAdaptivePISol P r d y z ↔
      ∀ t : ℝ,
        HasDerivAt z (adaptivePIStateField P (r t) (d t) (z t, y t)).1 t ∧
        HasDerivAt y (adaptivePIStateField P (r t) (d t) (z t, y t)).2 t := by
  simp [IsAdaptivePISol, and_comm]

end Papers.arxiv_2303_10996
