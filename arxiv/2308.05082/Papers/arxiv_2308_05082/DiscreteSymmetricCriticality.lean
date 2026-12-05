module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.DiscreteContinuousAction
public import Papers.arxiv_2308_05082.TravellingWaveSubspace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Symmetric Criticality and Reduced Actions for Discrete Field Theories

This module formalizes Palais's Principle of Symmetric Criticality for 3-point and 4-point
discrete continuous-action functionals (`SymmetricCriticality.tex` `prop:PSCTWDiscrete`) together
with the exact reduced travelling-wave actions for general 3-point/4-point discrete Lagrangians,
the 3-point discrete wave Lagrangian `discreteWaveLd`, and 4-point discrete Schrödinger Lagrangians.

## Main declarations

- `Papers.arxiv_2308_05082.discreteContAction3pt_translateLIE`,
  `Papers.arxiv_2308_05082.discreteContAction4pt_translateLIE`: translation invariance of
  3-point and 4-point discrete continuous actions.
- `Papers.arxiv_2308_05082.palais_travellingWave_discrete3pt`,
  `Papers.arxiv_2308_05082.palais_standingWave_discrete3pt`,
  `Papers.arxiv_2308_05082.palais_travellingWave_discrete4pt`,
  `Papers.arxiv_2308_05082.palais_standingWave_discrete4pt`:
  `prop:PSCTWDiscrete` for 3-point and 4-point discrete Lagrangians.
- `Papers.arxiv_2308_05082.discreteContAction3pt_travellingWaveOfCircle`,
  `Papers.arxiv_2308_05082.discreteContAction4pt_travellingWaveOfCircle`,
  `Papers.arxiv_2308_05082.discreteWaveLd`,
  `Papers.arxiv_2308_05082.discreteWave_reducedAction_eq`,
  `Papers.arxiv_2308_05082.discreteSchrodinger_reducedAction_eq`:
  exact travelling-wave reduced actions for discrete wave and Schrödinger models.

## Source correspondence

* `SymmetricCriticality.tex`: `prop:PSCTWDiscrete` (lines 103–107), Corollary "TW in discrete
  wave equation" (lines 111–121), Corollary "TW in discrete Schrödinger" (lines 123–130).

## Formalization Notes

1. In Corollary "TW in discrete wave equation" (`SymmetricCriticality.tex`, line 115), the printed
   reduced action writes `f(ξ + Δt)` instead of `f(ξ - c * Δt)` (omitting `-c`); see
   `discreteWave_reducedAction_eq`.
2. In Corollary "TW in discrete Schrödinger" (`SymmetricCriticality.tex`, line 127), the printed
   reduced action writes `L_d(f(ξ - Δt - Δx), f(ξ - Δt), f(ξ), f(ξ - Δx))` instead of
   `L_d(f(ξ + c * Δt - Δx), f(ξ - Δx), f(ξ + c * Δt), f(ξ))`; see
   `discreteSchrodinger_reducedAction_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

/-! ### Proposition `prop:PSCTWDiscrete` and General Reduced Actions -/

section DiscretePalaisAndReducedActions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation invariance of the 3-point discrete continuous action. -/
theorem discreteContAction3pt_translateLIE {b₀ b₁ T_end : ℝ} [Fact (0 < b₀)] [Fact (0 < b₁)]
    (hT_eq : T_end = b₀ ∨ T_end = -b₀) (Δt Δx : ℝ) (Ld : E × E × E → ℝ)
    (s_t s_x : ℝ) (u : TorusC1 b₀ b₁ E) :
    discreteContAction3pt T_end Δt Δx Ld (TorusC1.translateLIE s_t s_x u) =
      discreteContAction3pt T_end Δt Δx Ld u := by
  let g : ℝ × ℝ → ℝ := fun p ↦ Ld (u p, u (p.1 + Δt, p.2), u (p.1, p.2 + Δx))
  have hper₁ : ∀ t x, g (t + b₀, x) = g (t, x) := fun t x ↦ by
    have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
    simp only [g, h1, u.periodic_fst_apply]
  have hper₂ : ∀ t x, g (t, x + b₁) = g (t, x) := fun t x ↦ by
    have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
    simp only [g, h1, u.periodic_snd_apply]
  have heq : ∀ t x,
      Ld (TorusC1.translateLIE s_t s_x u (t, x),
        TorusC1.translateLIE s_t s_x u (t + Δt, x),
        TorusC1.translateLIE s_t s_x u (t, x + Δx)) = g (t + s_t, x + s_x) := by
    intro t x
    simp only [TorusC1.translateLIE_apply, g]
    have h1 : t + Δt + s_t = t + s_t + Δt := by ring
    have h2 : x + Δx + s_x = x + s_x + Δx := by ring
    rw [h1, h2]
  simp only [discreteContAction3pt_def, heq]
  exact torus_integral_translate_eq hT_eq hper₁ hper₂ s_t s_x

/-- Translation invariance of the 4-point discrete continuous action. -/
theorem discreteContAction4pt_translateLIE {b₀ b₁ T_end : ℝ} [Fact (0 < b₀)] [Fact (0 < b₁)]
    (hT_eq : T_end = b₀ ∨ T_end = -b₀) (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ)
    (s_t s_x : ℝ) (u : TorusC1 b₀ b₁ E) :
    discreteContAction4pt T_end Δt Δx Ld (TorusC1.translateLIE s_t s_x u) =
      discreteContAction4pt T_end Δt Δx Ld u := by
  let g : ℝ × ℝ → ℝ :=
    fun p ↦ Ld (u p, u (p.1 + Δt, p.2), u (p.1, p.2 + Δx), u (p.1 + Δt, p.2 + Δx))
  have hper₁ : ∀ t x, g (t + b₀, x) = g (t, x) := fun t x ↦ by
    have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
    simp only [g, h1, u.periodic_fst_apply]
  have hper₂ : ∀ t x, g (t, x + b₁) = g (t, x) := fun t x ↦ by
    have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
    simp only [g, h1, u.periodic_snd_apply]
  have heq : ∀ t x,
      Ld (TorusC1.translateLIE s_t s_x u (t, x),
        TorusC1.translateLIE s_t s_x u (t + Δt, x),
        TorusC1.translateLIE s_t s_x u (t, x + Δx),
        TorusC1.translateLIE s_t s_x u (t + Δt, x + Δx)) = g (t + s_t, x + s_x) := by
    intro t x
    simp only [TorusC1.translateLIE_apply, g]
    have h1 : t + Δt + s_t = t + s_t + Δt := by ring
    have h2 : x + Δx + s_x = x + s_x + Δx := by ring
    rw [h1, h2]
  simp only [discreteContAction4pt_def, heq]
  exact torus_integral_translate_eq hT_eq hper₁ hper₂ s_t s_x

/-- **Proposition `prop:PSCTWDiscrete` (3-point travelling waves).**
A travelling wave `u ∈ Σ` with wave speed `c ≠ 0` (`0 < |b / c|`, `0 < b`) is a stationary point
of the 3-point discrete continuous action `discreteContAction3pt (b / c) Δt Δx Ld` on
`TorusC1 |b / c| b E` if and only if it is a stationary point of the restricted functional on
`Σ`. -/
theorem palais_travellingWave_discrete3pt [CompleteSpace E] (c b : ℝ)
    [Fact (0 < |b / c|)] [Fact (0 < b)] (Δt Δx : ℝ) (Ld : E × E × E → ℝ)
    {u : TorusC1 |b / c| b E} {f' : TorusC1 |b / c| b E →L[ℝ] ℝ}
    (hu : u ∈ (torusShiftAction c b).fixedSubspace)
    (hf' : HasFDerivAt (discreteContAction3pt (b / c) Δt Δx Ld) f' u) :
    f' = 0 ↔ f'.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0 := by
  have hT : b / c = |b / c| ∨ b / c = -|b / c| := by
    rcases le_or_gt 0 (b / c) with h | h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_neg h, neg_neg])
  have hinv : ∀ s : ℝ, ∀ w : TorusC1 |b / c| b E,
      discreteContAction3pt (b / c) Δt Δx Ld ((torusShiftAction c b).act s w) =
        discreteContAction3pt (b / c) Δt Δx Ld w :=
    fun s w ↦ discreteContAction3pt_translateLIE hT Δt Δx Ld s (c * s) w
  exact palais_symmetricCriticality_banach (torusShiftAction c b) hinv hu hf'

/-- Standing-wave (`c = 0`) version of `prop:PSCTWDiscrete` for 3-point discrete Lagrangians. -/
theorem palais_standingWave_discrete3pt [CompleteSpace E] (b : ℝ) [Fact (0 < b)]
    (Δt Δx : ℝ) (Ld : E × E × E → ℝ)
    {u : TorusC1 1 b E} {f' : TorusC1 1 b E →L[ℝ] ℝ}
    (hu : u ∈ (standingWaveShiftAction b).fixedSubspace)
    (hf' : HasFDerivAt (discreteContAction3pt 1 Δt Δx Ld) f' u) :
    f' = 0 ↔ f'.comp (standingWaveShiftAction b).fixedSubspace.subtypeL = 0 := by
  have hinv : ∀ s : ℝ, ∀ w : TorusC1 1 b E,
      discreteContAction3pt 1 Δt Δx Ld ((standingWaveShiftAction b).act s w) =
        discreteContAction3pt 1 Δt Δx Ld w :=
    fun s w ↦ discreteContAction3pt_translateLIE (Or.inl rfl) Δt Δx Ld s 0 w
  exact palais_symmetricCriticality_banach (standingWaveShiftAction b) hinv hu hf'

/-- **Proposition `prop:PSCTWDiscrete` (4-point travelling waves).**
A travelling wave `u ∈ Σ` with wave speed `c ≠ 0` (`0 < |b / c|`, `0 < b`) is a stationary point
of the 4-point discrete continuous action `discreteContAction4pt (b / c) Δt Δx Ld` on
`TorusC1 |b / c| b E` if and only if it is a stationary point of the restricted functional on
`Σ`. -/
theorem palais_travellingWave_discrete4pt [CompleteSpace E] (c b : ℝ)
    [Fact (0 < |b / c|)] [Fact (0 < b)] (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ)
    {u : TorusC1 |b / c| b E} {f' : TorusC1 |b / c| b E →L[ℝ] ℝ}
    (hu : u ∈ (torusShiftAction c b).fixedSubspace)
    (hf' : HasFDerivAt (discreteContAction4pt (b / c) Δt Δx Ld) f' u) :
    f' = 0 ↔ f'.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0 := by
  have hT : b / c = |b / c| ∨ b / c = -|b / c| := by
    rcases le_or_gt 0 (b / c) with h | h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_neg h, neg_neg])
  have hinv : ∀ s : ℝ, ∀ w : TorusC1 |b / c| b E,
      discreteContAction4pt (b / c) Δt Δx Ld ((torusShiftAction c b).act s w) =
        discreteContAction4pt (b / c) Δt Δx Ld w :=
    fun s w ↦ discreteContAction4pt_translateLIE hT Δt Δx Ld s (c * s) w
  exact palais_symmetricCriticality_banach (torusShiftAction c b) hinv hu hf'

/-- Standing-wave (`c = 0`) version of `prop:PSCTWDiscrete` for 4-point discrete Lagrangians. -/
theorem palais_standingWave_discrete4pt [CompleteSpace E] (b : ℝ) [Fact (0 < b)]
    (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ)
    {u : TorusC1 1 b E} {f' : TorusC1 1 b E →L[ℝ] ℝ}
    (hu : u ∈ (standingWaveShiftAction b).fixedSubspace)
    (hf' : HasFDerivAt (discreteContAction4pt 1 Δt Δx Ld) f' u) :
    f' = 0 ↔ f'.comp (standingWaveShiftAction b).fixedSubspace.subtypeL = 0 := by
  have hinv : ∀ s : ℝ, ∀ w : TorusC1 1 b E,
      discreteContAction4pt 1 Δt Δx Ld ((standingWaveShiftAction b).act s w) =
        discreteContAction4pt 1 Δt Δx Ld w :=
    fun s w ↦ discreteContAction4pt_translateLIE (Or.inl rfl) Δt Δx Ld s 0 w
  exact palais_symmetricCriticality_banach (standingWaveShiftAction b) hinv hu hf'

/-- General reduced-action identity for any 3-point discrete Lagrangian evaluated on a travelling
wave `u(t, x) = f(x - c t)`:
`S(u) = (b / c) * ∫₀ᵇ L_d(f(ξ), f(ξ - c Δt), f(ξ + Δx)) dξ`. -/
theorem discreteContAction3pt_travellingWaveOfCircle (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (Δt Δx : ℝ) (Ld : E × E × E → ℝ) (f : CircleC1 b E) :
    discreteContAction3pt (b / c) Δt Δx Ld (travellingWaveOfCircle c b hc hb f) =
      (b / c) * ∫ ξ in (0 : ℝ)..b, Ld (f ξ, f (ξ - c * Δt), f (ξ + Δx)) := by
  let h : ℝ → ℝ := fun ξ ↦ Ld (f ξ, f (ξ - c * Δt), f (ξ + Δx))
  have hper : Function.Periodic h b := fun ξ ↦ by
    have h1 : ξ + b - c * Δt = ξ - c * Δt + b := by ring
    have h2 : ξ + b + Δx = ξ + Δx + b := by ring
    dsimp only [h]
    rw [f.periodic_apply ξ, h1, f.periodic_apply (ξ - c * Δt), h2, f.periodic_apply (ξ + Δx)]
  have hinner : ∀ t : ℝ, ∫ x in (0 : ℝ)..b, h (x - c * t) = ∫ ξ in (0 : ℝ)..b, h ξ := fun t ↦ by
    rw [intervalIntegral.integral_comp_sub_right h (c * t)]
    have hshift := hper.intervalIntegral_add_eq (-(c * t)) 0
    have heq1 : -(c * t) = 0 - c * t := by ring
    have heq2 : -(c * t) + b = b - c * t := by ring
    rw [heq2, heq1, zero_add] at hshift
    exact hshift
  have hrew : ∀ t x,
      Ld (travellingWaveOfCircle c b hc hb f (t, x),
        travellingWaveOfCircle c b hc hb f (t + Δt, x),
        travellingWaveOfCircle c b hc hb f (t, x + Δx)) = h (x - c * t) := fun t x ↦ by
    simp only [travellingWaveOfCircle_apply, h]
    have h1 : x - c * (t + Δt) = x - c * t - c * Δt := by ring
    have h2 : x + Δx - c * t = x - c * t + Δx := by ring
    rw [h1, h2]
  simp only [discreteContAction3pt_def, hrew]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- General reduced-action identity for any 4-point discrete Lagrangian evaluated on a travelling
wave `u(t, x) = f(x - c t)` (matching `\eqref{eq:SELd}` indexing):
`S(u) = (b / c) * ∫₀ᵇ L_d(f(ξ + c Δt - Δx), f(ξ - Δx), f(ξ + c Δt), f(ξ)) dξ`. -/
theorem discreteContAction4pt_travellingWaveOfCircle (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ) (f : CircleC1 b E) :
    discreteContAction4pt (b / c) Δt Δx Ld (travellingWaveOfCircle c b hc hb f) =
      (b / c) * ∫ ξ in (0 : ℝ)..b,
        Ld (f (ξ + c * Δt - Δx), f (ξ - Δx), f (ξ + c * Δt), f ξ) := by
  let h : ℝ → ℝ := fun ξ ↦ Ld (f (ξ + c * Δt - Δx), f (ξ - Δx), f (ξ + c * Δt), f ξ)
  have hper : Function.Periodic h b := fun ξ ↦ by
    have h1 : ξ + b + c * Δt - Δx = ξ + c * Δt - Δx + b := by ring
    have h2 : ξ + b - Δx = ξ - Δx + b := by ring
    have h3 : ξ + b + c * Δt = ξ + c * Δt + b := by ring
    dsimp only [h]
    rw [h1, h2, h3, f.periodic_apply (ξ + c * Δt - Δx), f.periodic_apply (ξ - Δx),
      f.periodic_apply (ξ + c * Δt), f.periodic_apply ξ]
  have hinner : ∀ t : ℝ,
      ∫ x in (0 : ℝ)..b, h (x + (-c * t - c * Δt + Δx)) = ∫ ξ in (0 : ℝ)..b, h ξ := fun t ↦ by
    rw [intervalIntegral.integral_comp_add_right h (-c * t - c * Δt + Δx)]
    have hshift := hper.intervalIntegral_add_eq (-c * t - c * Δt + Δx) 0
    simpa [add_comm] using hshift
  have hrew : ∀ t x,
      Ld (travellingWaveOfCircle c b hc hb f (t, x),
        travellingWaveOfCircle c b hc hb f (t + Δt, x),
        travellingWaveOfCircle c b hc hb f (t, x + Δx),
        travellingWaveOfCircle c b hc hb f (t + Δt, x + Δx)) =
      h (x + (-c * t - c * Δt + Δx)) := fun t x ↦ by
    simp only [travellingWaveOfCircle_apply, h]
    have h1 : x - c * t = x + (-c * t - c * Δt + Δx) + c * Δt - Δx := by ring
    have h2 : x - c * (t + Δt) = x + (-c * t - c * Δt + Δx) - Δx := by ring
    have h3 : x + Δx - c * t = x + (-c * t - c * Δt + Δx) + c * Δt := by ring
    have h4 : x + Δx - c * (t + Δt) = x + (-c * t - c * Δt + Δx) := by ring
    rw [h1, h2, h3, h4]
  simp only [discreteContAction4pt_def, hrew]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The 3-point discrete wave Lagrangian density (`\eqref{eq:LdWave2d}`). -/
noncomputable def discreteWaveLd (Δt Δx : ℝ) (V : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((z.2.1 - z.1) / Δt) ^ 2 - (1 / 2 : ℝ) * ((z.2.2 - z.1) / Δx) ^ 2 - V z.1

theorem discreteWaveLd_def (Δt Δx : ℝ) (V : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    discreteWaveLd Δt Δx V z =
      (1 / 2 : ℝ) * ((z.2.1 - z.1) / Δt) ^ 2 - (1 / 2 : ℝ) * ((z.2.2 - z.1) / Δx) ^ 2 - V z.1 :=
  rfl

/-- **Corrected Corollary "TW in discrete wave equation"**
**(`SymmetricCriticality.tex` lines 111–121).**
For a travelling wave `u(t, x) = f(x - c t)` with `c ≠ 0`, the reduced action for the discrete
wave equation is
`S_Σ(f) = (b / c) * ∫₀ᵇ ((1/2) ((f(ξ - c Δt) - f(ξ)) / Δt)^2`
`- (1/2) ((f(ξ + Δx) - f(ξ)) / Δx)^2 - V(f(ξ))) dξ`.
Note the factor `-c` in `f(ξ - c Δt)`, which is omitted in the printed corollary (line 115). -/
theorem discreteWave_reducedAction_eq (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (Δt Δx : ℝ) (V : ℝ → ℝ) (f : CircleC1 b ℝ) :
    discreteContAction3pt (b / c) Δt Δx (discreteWaveLd Δt Δx V)
      (travellingWaveOfCircle c b hc hb f) =
      (b / c) * ∫ ξ in (0 : ℝ)..b,
        ((1 / 2 : ℝ) * ((f (ξ - c * Δt) - f ξ) / Δt) ^ 2 -
          (1 / 2 : ℝ) * ((f (ξ + Δx) - f ξ) / Δx) ^ 2 - V (f ξ)) :=
  discreteContAction3pt_travellingWaveOfCircle c b hc hb Δt Δx (discreteWaveLd Δt Δx V) f

/-- **Corrected Corollary "TW in discrete Schrödinger" (`SymmetricCriticality.tex` lines 123–130).**
For a travelling wave `u(t, x) = f(x - c t)` with `c ≠ 0` and any 4-point discrete Lagrangian `L_d`
indexed as `L_d(u(t - Δt, x - Δx), u(t, x - Δx), u(t - Δt, x), u(t, x))` (`\eqref{eq:SELd}`),
the reduced action is
`S_Σ(f) = (b / c) * ∫₀ᵇ L_d(f(ξ + c Δt - Δx), f(ξ - Δx), f(ξ + c Δt), f(ξ)) dξ`.
In contrast, the printed formula on line 127 writes
`L_d(f(ξ - Δt - Δx), f(ξ - Δt), f(ξ), f(ξ - Δx))`, omitting `-c` and permuting arguments. -/
theorem discreteSchrodinger_reducedAction_eq (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ) (f : CircleC1 b E) :
    discreteContAction4pt (b / c) Δt Δx Ld (travellingWaveOfCircle c b hc hb f) =
      (b / c) * ∫ ξ in (0 : ℝ)..b,
        Ld (f (ξ + c * Δt - Δx), f (ξ - Δx), f (ξ + c * Δt), f ξ) :=
  discreteContAction4pt_travellingWaveOfCircle c b hc hb Δt Δx Ld f

end DiscretePalaisAndReducedActions

end Papers.arxiv_2308_05082
