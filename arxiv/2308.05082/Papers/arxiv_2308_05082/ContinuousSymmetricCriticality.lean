module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Papers.arxiv_2308_05082.ContinuousTravellingWaves
public import Papers.arxiv_2308_05082.TorusCalculus
public import Papers.arxiv_2308_05082.TravellingWaveSubspace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Symmetric Criticality for Continuous Travelling Waves

This module formalizes Palais's Principle of Symmetric Criticality for travelling and standing
waves in continuous autonomous field theories (`SymmetricCriticality.tex` `prop:PalaisTW`,
`rem:PSCStandingTW`, `ex:PSCWave`, and Example "PSC in Schrödinger equation").

## Main declarations

- `Papers.arxiv_2308_05082.contAction`,
  `Papers.arxiv_2308_05082.contReducedAction`,
  `Papers.arxiv_2308_05082.contAction_translateLIE`,
  `Papers.arxiv_2308_05082.contAction_travellingWaveOfCircle`,
  `Papers.arxiv_2308_05082.contAction_standingWaveOfCircle`,
  `Papers.arxiv_2308_05082.hasFDerivAt_contAction`:
  the continuous action functional `S(u)`, exact reduced action `S_Σ(f)` (`eq:SSigmaL`),
  shift invariance, and Fréchet differentiability on `TorusC1`.
- `Papers.arxiv_2308_05082.palais_travellingWave_continuous`,
  `Papers.arxiv_2308_05082.palais_standingWave_continuous`,
  `Papers.arxiv_2308_05082.waveLagrangian_palais_witness`:
  symmetric criticality for travelling and standing waves (`prop:PalaisTW`, `rem:PSCStandingTW`)
  with a concrete wave-equation witness on `TorusC1 |2π / 2| (2π) ℝ`.
- `Papers.arxiv_2308_05082.waveContAction_travellingWave`,
  `Papers.arxiv_2308_05082.isStationary_waveReducedAction_iff`,
  `Papers.arxiv_2308_05082.schrodingerContLagrangian`,
  `Papers.arxiv_2308_05082.schrodingerReducedLagrangian`,
  `Papers.arxiv_2308_05082.schrodingerContAction_travellingWave`,
  `Papers.arxiv_2308_05082.schrodingerReducedLagrangian_printed_not_real`:
  reduced variational principles for the wave (`ex:PSCWave`) and nonlinear Schrödinger equations,
  plus a counterexample to the missing `-i` in the printed reduced Schrödinger Lagrangian density.

## Source correspondence

* `SymmetricCriticality.tex`: `prop:PalaisTW` (lines 20–32), `rem:PSCStandingTW` (lines 34–36),
  `ex:PSCWave` (lines 38–62), and Example "PSC in Schrödinger equation" (lines 64–73).

## Formalization Notes

* `SymmetricCriticality.tex` line 67 omits `-i` in the reduced Schrödinger kinetic term; see
  `schrodingerReducedLagrangian` and `schrodingerReducedLagrangian_printed_not_real`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

/-! ### 1. Continuous Action Functional and Proposition `prop:PalaisTW` -/

section ContinuousPalais

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous action functional
`S(u) = ∫₀^{T_end} ∫₀ᵇ L(u(t, x), ∂_t u(t, x), ∂_x u(t, x)) dx dt` on `TorusC1 T₀ b E`.
For `c ≠ 0` we take `T₀ = |b / c|` and `T_end = b / c` (supporting both `c > 0` and `c < 0`);
for standing waves `c = 0` we take `T₀ = 1` and `T_end = 1`. -/
noncomputable def contAction {T₀ b : ℝ} (T_end : ℝ) (L : E × E × E → ℝ)
    (u : TorusC1 T₀ b E) : ℝ :=
  ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, L (u (t, x), u.dt (t, x), u.dx (t, x))

theorem contAction_def {T₀ b : ℝ} (T_end : ℝ) (L : E × E × E → ℝ) (u : TorusC1 T₀ b E) :
    contAction T_end L u =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, L (u (t, x), u.dt (t, x), u.dx (t, x)) := rfl

/-- The reduced travelling-wave action functional
`S_Σ(f) = T_end * ∫₀ᵇ L(f(ξ), -c f'(ξ), f'(ξ)) dξ` on `CircleC1 b E`. -/
noncomputable def contReducedAction {b : ℝ} (T_end c : ℝ) (L : E × E × E → ℝ)
    (f : CircleC1 b E) : ℝ :=
  T_end * ∫ ξ in (0 : ℝ)..b, L (f ξ, (-c) • deriv (f : ℝ → E) ξ, deriv (f : ℝ → E) ξ)

theorem contReducedAction_def {b : ℝ} (T_end c : ℝ) (L : E × E × E → ℝ) (f : CircleC1 b E) :
    contReducedAction T_end c L f =
      T_end * ∫ ξ in (0 : ℝ)..b, L (f ξ, (-c) • deriv (f : ℝ → E) ξ, deriv (f : ℝ → E) ξ) := rfl

/-- The autonomous continuous action `contAction` is invariant under arbitrary torus
translations. -/
theorem contAction_translateLIE {T₀ b T_end : ℝ} [Fact (0 < T₀)] [Fact (0 < b)]
    (hT_eq : T_end = T₀ ∨ T_end = -T₀) (L : E × E × E → ℝ) (Δt Δx : ℝ) (u : TorusC1 T₀ b E) :
    contAction T_end L (TorusC1.translateLIE Δt Δx u) = contAction T_end L u := by
  let g : ℝ × ℝ → ℝ := fun p ↦ L (u p, u.dt p, u.dx p)
  have hdt : ∀ t x, (TorusC1.translateLIE Δt Δx u).dt (t, x) = u.dt (t + Δt, x + Δx) := by
    intro t x
    rw [TorusC1.dt_def, TorusC1.dt_def]
    have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := (u : ℝ × ℝ → E)) (x := (t, x)) (Δt, Δx)
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] E ↦ A (1, 0)) hfd
  have hdx : ∀ t x, (TorusC1.translateLIE Δt Δx u).dx (t, x) = u.dx (t + Δt, x + Δx) := by
    intro t x
    rw [TorusC1.dx_def, TorusC1.dx_def]
    have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := (u : ℝ × ℝ → E)) (x := (t, x)) (Δt, Δx)
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] E ↦ A (0, 1)) hfd
  have hper₁ : ∀ t x, g (t + T₀, x) = g (t, x) := fun t x ↦ by
    dsimp only [g]
    rw [u.periodic_fst_apply, u.dt_periodic_fst, u.dx_periodic_fst]
  have hper₂ : ∀ t x, g (t, x + b) = g (t, x) := fun t x ↦ by
    dsimp only [g]
    rw [u.periodic_snd_apply, u.dt_periodic_snd, u.dx_periodic_snd]
  change ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b,
      L (TorusC1.translateLIE Δt Δx u (t, x), (TorusC1.translateLIE Δt Δx u).dt (t, x),
        (TorusC1.translateLIE Δt Δx u).dx (t, x)) =
    ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, g (t, x)
  simp_rw [TorusC1.translateLIE_apply, hdt, hdx]
  exact torus_integral_translate_eq hT_eq hper₁ hper₂ Δt Δx

/-- Exact reduced-action formula for travelling waves for all `c ≠ 0` (both `c > 0` and
`c < 0`). -/
theorem contAction_travellingWaveOfCircle (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (L : E × E × E → ℝ) (f : CircleC1 b E) :
    contAction (b / c) L (travellingWaveOfCircle c b hc hb f) =
      contReducedAction (b / c) c L f := by
  let h : ℝ → ℝ := fun ξ ↦ L (f ξ, (-c) • deriv (f : ℝ → E) ξ, deriv (f : ℝ → E) ξ)
  have hper : Function.Periodic h b := fun ξ ↦ by
    dsimp only [h]
    rw [f.periodic_apply ξ, f.deriv_periodic ξ]
  have hinner : ∀ t : ℝ, ∫ x in (0 : ℝ)..b, h (x - c * t) = ∫ ξ in (0 : ℝ)..b, h ξ := fun t ↦ by
    rw [intervalIntegral.integral_comp_sub_right h (c * t)]
    have hshift := hper.intervalIntegral_add_eq (-(c * t)) 0
    have heq1 : -(c * t) = 0 - c * t := by ring
    have heq2 : -(c * t) + b = b - c * t := by ring
    rw [heq2, heq1, zero_add] at hshift
    exact hshift
  have hrew : contAction (b / c) L (travellingWaveOfCircle c b hc hb f) =
      ∫ t in (0 : ℝ)..b / c, ∫ x in (0 : ℝ)..b, h (x - c * t) := by
    simp only [contAction_def, h, travellingWaveOfCircle_apply,
      travellingWaveOfCircle_dt, travellingWaveOfCircle_dx]
  rw [hrew]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, contReducedAction_def]

/-- Exact reduced-action formula for standing waves (`c = 0`). -/
theorem contAction_standingWaveOfCircle (b : ℝ) (L : E × E × E → ℝ) (f : CircleC1 b E) :
    contAction 1 L (standingWaveOfCircle b f) = contReducedAction 1 0 L f := by
  simp only [contAction_def, contReducedAction_def, standingWaveOfCircle_apply,
    standingWaveOfCircle_dt, standingWaveOfCircle_dx, neg_zero, zero_smul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

/-- **Symmetric criticality for travelling waves in continuous field theories:**
For `c ≠ 0`, `b > 0` (`0 < |b / c|`, `0 < b`), and any real Banach space `E`, if the autonomous
action `S = contAction (b / c) L` on `W = TorusC1 |b / c| b E` is Fréchet differentiable at a
travelling wave `u ∈ Σ` with derivative `f'`, then `u` is a stationary point of `S` on `W` if and
only if `u` is a stationary point of the restricted functional `S|_Σ` on `Σ`. -/
theorem palais_travellingWave_continuous [CompleteSpace E] (c b : ℝ)
    [Fact (0 < |b / c|)] [Fact (0 < b)] (L : E × E × E → ℝ)
    {u : TorusC1 |b / c| b E} {f' : TorusC1 |b / c| b E →L[ℝ] ℝ}
    (hu : u ∈ (torusShiftAction c b).fixedSubspace)
    (hf' : HasFDerivAt (contAction (b / c) L) f' u) :
    f' = 0 ↔ f'.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0 := by
  have hT : b / c = |b / c| ∨ b / c = -|b / c| := by
    rcases le_or_gt 0 (b / c) with h | h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_neg h, neg_neg])
  have hinv : ∀ s : ℝ, ∀ w : TorusC1 |b / c| b E,
      contAction (b / c) L ((torusShiftAction c b).act s w) = contAction (b / c) L w :=
    fun s w ↦ contAction_translateLIE hT L s (c * s) w
  exact palais_symmetricCriticality_banach (torusShiftAction c b) hinv hu hf'

/-- **Symmetric criticality for standing waves (`c = 0`):**
On `W = TorusC1 1 b E` with `T_end = 1`, a standing wave `u ∈ Σ` is a stationary point of
`contAction 1 L` on `W` if and only if it is a stationary point of its restriction to `Σ`. -/
theorem palais_standingWave_continuous [CompleteSpace E] (b : ℝ) [Fact (0 < b)]
    (L : E × E × E → ℝ)
    {u : TorusC1 1 b E} {f' : TorusC1 1 b E →L[ℝ] ℝ}
    (hu : u ∈ (standingWaveShiftAction b).fixedSubspace)
    (hf' : HasFDerivAt (contAction 1 L) f' u) :
    f' = 0 ↔ f'.comp (standingWaveShiftAction b).fixedSubspace.subtypeL = 0 := by
  have hinv : ∀ s : ℝ, ∀ w : TorusC1 1 b E,
      contAction 1 L ((standingWaveShiftAction b).act s w) = contAction 1 L w :=
    fun s w ↦ contAction_translateLIE (Or.inl rfl) L s 0 w
  exact palais_symmetricCriticality_banach (standingWaveShiftAction b) hinv hu hf'

/-- **Fréchet differentiability of the continuous action functional `contAction`.**
For any `C^1` autonomous Lagrangian `L : E × E × E → ℝ` and any `u : TorusC1 T₀ b E`, the
action `contAction T_end L` has a continuous linear Fréchet derivative `D` given by
`D v = ∫₀^{T_end} ∫₀ᵇ DL(u, u_t, u_x)(v, v_t, v_x) dx dt`. -/
theorem hasFDerivAt_contAction {T₀ b : ℝ} [Fact (0 < T₀)] [Fact (0 < b)]
    (T_end : ℝ) {L : E × E × E → ℝ} (hL : ContDiff ℝ 1 L) (u : TorusC1 T₀ b E) :
    ∃ D : TorusC1 T₀ b E →L[ℝ] ℝ,
      (∀ v : TorusC1 T₀ b E, D v = ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b,
        fderiv ℝ L (u (t, x), u.dt (t, x), u.dx (t, x)) (v (t, x), v.dt (t, x), v.dx (t, x))) ∧
      HasFDerivAt (contAction T_end L) D u := by
  let J : TorusC1 T₀ b E → ℝ × ℝ → E × E × E := fun v p ↦ (v p, v.dt p, v.dx p)
  have hJ_add : ∀ v₁ v₂ p, J (v₁ + v₂) p = J v₁ p + J v₂ p := by
    intro v₁ v₂ p
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change fderiv ℝ (fun q ↦ v₁ q + v₂ q) p (1, 0) = v₁.dt p + v₂.dt p
      rw [fderiv_fun_add (v₁.differentiable p) (v₂.differentiable p)]; rfl
    · change fderiv ℝ (fun q ↦ v₁ q + v₂ q) p (0, 1) = v₁.dx p + v₂.dx p
      rw [fderiv_fun_add (v₁.differentiable p) (v₂.differentiable p)]; rfl
  have hJ_smul : ∀ (a : ℝ) v p, J (a • v) p = a • J v p := by
    intro a v p
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change fderiv ℝ (fun q ↦ a • v q) p (1, 0) = a • v.dt p
      rw [fderiv_fun_const_smul (v.differentiable p) a]; rfl
    · change fderiv ℝ (fun q ↦ a • v q) p (0, 1) = a • v.dx p
      rw [fderiv_fun_const_smul (v.differentiable p) a]; rfl
  have hJ_cont : ∀ v, Continuous (J v) := fun v ↦
    v.continuous.prodMk
      ((((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous).comp
        v.continuous_fderiv).prodMk
        (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous).comp
          v.continuous_fderiv))
  have hJ_bound : ∀ v p, ‖J v p‖ ≤ 1 * ‖v‖ := by
    intro v p
    rw [one_mul]
    simp only [J, Prod.norm_def]
    exact max_le (v.norm_apply_le_norm p) (max_le (v.norm_dt_le_norm p) (v.norm_dx_le_norm p))
  exact hasFDerivAt_torusIntegral_comp (T_end := T_end) (b := b) zero_le_one
    J hJ_add hJ_smul hJ_cont hJ_bound hL u

private theorem waveLagrangian_palais_witness_aux (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (hb2pi : b = 2 * Real.pi)
    [Fact (0 < |b / c|)] [Fact (0 < b)] :
    let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (z.2.1 ^ 2 - z.2.2 ^ 2) - (1 / 2 : ℝ) * z.1 ^ 2
    ∃ (f : CircleC1 b ℝ) (D : TorusC1 |b / c| b ℝ →L[ℝ] ℝ),
      travellingWaveOfCircle c b hc hb f ≠ 0 ∧
      travellingWaveOfCircle c b hc hb f ∈ (torusShiftAction c b).fixedSubspace ∧
      HasFDerivAt (contAction (b / c) L) D (travellingWaveOfCircle c b hc hb f) ∧
      (D = 0 ↔ D.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0) := by
  intro L
  let f : CircleC1 b ℝ :=
    { toFun := Real.sin
      contDiff := Real.contDiff_sin
      periodic := fun ξ ↦ by rw [hb2pi, Real.sin_add_two_pi] }
  have hL : ContDiff ℝ 1 L := by
    have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.2.1) := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.2.2) := contDiff_snd.comp contDiff_snd
    exact (contDiff_const.mul ((h2.pow 2).sub (h3.pow 2))).sub (contDiff_const.mul (h1.pow 2))
  obtain ⟨D, _, hD⟩ := hasFDerivAt_contAction (T₀ := |b / c|) (b := b) (b / c) hL
    (travellingWaveOfCircle c b hc hb f)
  have hmem := travellingWaveOfCircle_mem_fixedSubspace c b (hc := hc) (hb := hb) f
  have hne : travellingWaveOfCircle c b hc hb f ≠ 0 := by
    intro h0
    have hev := congrArg (fun w : TorusC1 |b / c| b ℝ ↦ w (0, Real.pi / 2)) h0
    rw [travellingWaveOfCircle_apply] at hev
    simp [f] at hev
  exact ⟨f, D, hne, hmem, hD, palais_travellingWave_continuous c b L hmem hD⟩

/-- **Concrete wave-equation inhabitation witness for continuous symmetric criticality:**
For the Klein--Gordon / wave Lagrangian `L(u, u_t, u_x) = (1/2)(u_t^2 - u_x^2) - (1/2) u^2` on
the infinite-dimensional Banach space `TorusC1 |2π / 2| (2π) ℝ` with `c = 2`, the travelling wave
`u(t, x) = sin(x - 2 t)` is nonzero, lies in `Σ`, and `contAction` is Fréchet differentiable at `u`
so `palais_travellingWave_continuous` applies non-vacuously. -/
theorem waveLagrangian_palais_witness :
    let L : ℝ × ℝ × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (z.2.1 ^ 2 - z.2.2 ^ 2) - (1 / 2 : ℝ) * z.1 ^ 2
    let c : ℝ := 2
    let b : ℝ := 2 * Real.pi
    have hc : c ≠ 0 := by norm_num
    have hb : 0 < b := Real.two_pi_pos
    ∃ (_hT : Fact (0 < |b / c|)) (_hb : Fact (0 < b)),
      ∃ (f : CircleC1 b ℝ) (D : TorusC1 |b / c| b ℝ →L[ℝ] ℝ),
        travellingWaveOfCircle c b hc hb f ≠ 0 ∧
        travellingWaveOfCircle c b hc hb f ∈ (torusShiftAction c b).fixedSubspace ∧
        HasFDerivAt (contAction (b / c) L) D (travellingWaveOfCircle c b hc hb f) ∧
        (D = 0 ↔ D.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0) := by
  let hT : Fact (0 < |2 * Real.pi / 2|) :=
    ⟨abs_pos.mpr (div_ne_zero Real.two_pi_pos.ne' (by norm_num))⟩
  let hb : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact ⟨hT, hb, @waveLagrangian_palais_witness_aux 2 (2 * Real.pi) (by norm_num)
    Real.two_pi_pos rfl hT hb⟩

end ContinuousPalais

/-! ### 2. Variational Reductions for Wave and Schrödinger Equations -/

section WaveAndSchrodingerPSC

/-- The continuous wave-equation action `L(u, u_t, u_x) = (1/2)(u_t^2 - u_x^2) - V(u)` evaluated on
a travelling wave `u(t, x) = f(x - c t)` (`c ≠ 0`) equals
`(b / c) * ∫₀ᵇ ((1/2)(c^2 - 1) f'(ξ)^2 - V(f(ξ))) dξ`. -/
theorem waveContAction_travellingWave {c b : ℝ} (hc : c ≠ 0) (hb : 0 < b)
    (V : ℝ → ℝ) (f : CircleC1 b ℝ) :
    contAction (b / c) (fun z : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * (z.2.1 ^ 2 - z.2.2 ^ 2) - V z.1)
      (travellingWaveOfCircle c b hc hb f) =
      (b / c) * ∫ ξ in (0 : ℝ)..b,
        ((1 / 2 : ℝ) * (c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ ^ 2 - V (f ξ)) := by
  rw [contAction_travellingWaveOfCircle c b hc hb _ f, contReducedAction_def]
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- For a `b`-periodic `C^2` profile `f : CircleC1 b ℝ` and `C^1` potential `V : ℝ → ℝ`, the
reduced wave action `S_Σ(f) = ∫₀ᵇ ((1/2)(c^2 - 1) f'(ξ)^2 - V(f(ξ))) dξ` has vanishing first
variation against all `b`-periodic `C^1` test functions `η : CircleC1 b ℝ` if and only if `f`
satisfies the reduced Euler--Lagrange ODE `(1 - c^2) f''(ξ) = V'(f(ξ))` for all `ξ ∈ ℝ`. -/
theorem isStationary_waveReducedAction_iff {b c : ℝ} (hb : 0 < b)
    {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {f : CircleC1 b ℝ} (hf2 : ContDiff ℝ 2 (f : ℝ → ℝ)) :
    (∀ η : CircleC1 b ℝ,
      ∫ ξ in (0 : ℝ)..b,
        ((c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ -
          deriv V (f ξ) * η ξ) = 0) ↔
      ∀ ξ : ℝ, (1 - c ^ 2) * deriv (deriv (f : ℝ → ℝ)) ξ = deriv V (f ξ) := by
  have hf1 : ContDiff ℝ 1 (deriv (f : ℝ → ℝ)) := (contDiff_succ_iff_deriv.mp hf2).2.2
  have hf''_cont : Continuous (deriv (deriv (f : ℝ → ℝ))) := hf1.continuous_deriv le_rfl
  have hf''_per : ∀ ξ : ℝ, deriv (deriv (f : ℝ → ℝ)) (ξ + b) = deriv (deriv (f : ℝ → ℝ)) ξ := by
    intro ξ
    have heq : (fun s : ℝ ↦ deriv (f : ℝ → ℝ) (s + b)) = deriv (f : ℝ → ℝ) :=
      funext f.deriv_periodic
    have h := deriv_comp_add_const (deriv (f : ℝ → ℝ)) b ξ
    rw [heq] at h
    exact h.symm
  have hV'_cont : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hibp : ∀ η : CircleC1 b ℝ,
      ∫ ξ in (0 : ℝ)..b,
        ((c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ) =
      ∫ ξ in (0 : ℝ)..b,
        ((1 - c ^ 2) * deriv (deriv (f : ℝ → ℝ)) ξ * η ξ) := by
    intro η
    have hderiv : ∀ ξ : ℝ,
        HasDerivAt (fun s ↦ (c ^ 2 - 1) * deriv (f : ℝ → ℝ) s * η s)
          ((c ^ 2 - 1) * deriv (deriv (f : ℝ → ℝ)) ξ * η ξ +
            (c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ) ξ := by
      intro ξ
      have hf'd : HasDerivAt (fun s ↦ deriv (f : ℝ → ℝ) s) (deriv (deriv (f : ℝ → ℝ)) ξ) ξ :=
        ((hf1.differentiable one_ne_zero) ξ).hasDerivAt
      have hηd : HasDerivAt (η : ℝ → ℝ) (deriv (η : ℝ → ℝ) ξ) ξ :=
        (η.differentiable ξ).hasDerivAt
      have hm := (hf'd.const_mul (c ^ 2 - 1)).mul hηd
      convert hm using 1
    have hint1 : IntervalIntegrable
        (fun ξ ↦ (c ^ 2 - 1) * deriv (deriv (f : ℝ → ℝ)) ξ * η ξ) volume 0 b :=
      ((continuous_const.mul hf''_cont).mul η.continuous).intervalIntegrable 0 b
    have hint2 : IntervalIntegrable
        (fun ξ ↦ (c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ) volume 0 b :=
      ((continuous_const.mul f.continuous_deriv).mul η.continuous_deriv).intervalIntegrable 0 b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ hderiv ξ) (hint1.add hint2)
    have hper_bd : (c ^ 2 - 1) * deriv (f : ℝ → ℝ) b * η b -
        (c ^ 2 - 1) * deriv (f : ℝ → ℝ) 0 * η 0 = 0 := by
      have hf0 := f.deriv_periodic 0
      have hη0 := η.periodic_apply 0
      rw [zero_add] at hf0 hη0
      rw [hf0, hη0, sub_self]
    rw [hper_bd, intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg : ∫ ξ in (0 : ℝ)..b, (c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ =
        -∫ ξ in (0 : ℝ)..b, (c ^ 2 - 1) * deriv (deriv (f : ℝ → ℝ)) ξ * η ξ := by linarith
    rw [hneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    ring
  have hvar_eq : ∀ η : CircleC1 b ℝ,
      ∫ ξ in (0 : ℝ)..b,
        ((c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ - deriv V (f ξ) * η ξ) =
      ∫ ξ in (0 : ℝ)..b,
        ((1 - c ^ 2) * deriv (deriv (f : ℝ → ℝ)) ξ - deriv V (f ξ)) * η ξ := by
    intro η
    have h1 : IntervalIntegrable
        (fun ξ ↦ (c ^ 2 - 1) * deriv (f : ℝ → ℝ) ξ * deriv (η : ℝ → ℝ) ξ) volume 0 b :=
      ((continuous_const.mul f.continuous_deriv).mul η.continuous_deriv).intervalIntegrable 0 b
    have h2 : IntervalIntegrable (fun ξ ↦ deriv V (f ξ) * η ξ) volume 0 b :=
      ((hV'_cont.comp f.continuous).mul η.continuous).intervalIntegrable 0 b
    have h1' : IntervalIntegrable
        (fun ξ ↦ (1 - c ^ 2) * deriv (deriv (f : ℝ → ℝ)) ξ * η ξ) volume 0 b :=
      ((continuous_const.mul hf''_cont).mul η.continuous).intervalIntegrable 0 b
    rw [intervalIntegral.integral_sub h1 h2, hibp η, ← intervalIntegral.integral_sub h1' h2]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    ring
  let R : ℝ → ℝ := fun ξ ↦ (1 - c ^ 2) * deriv (deriv (f : ℝ → ℝ)) ξ - deriv V (f ξ)
  have hR_cont : Continuous R :=
    (continuous_const.mul hf''_cont).sub (hV'_cont.comp f.continuous)
  have hR_per : ∀ ξ : ℝ, R (ξ + b) = R ξ := fun ξ ↦ by
    dsimp only [R]
    rw [hf''_per ξ, f.periodic_apply ξ]
  constructor
  · intro hstat ξ
    have hf0 : R ξ = 0 := by
      by_contra hne
      have htorus : ∀ v : TorusC1 1 b ℝ,
          ∫ t in (0 : ℝ)..(1 : ℝ), ∫ x in (0 : ℝ)..b,
            ((R x • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ) (v (t, x)) = 0 := by
        intro v
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_,
          intervalIntegral.integral_zero]
        let vt : CircleC1 b ℝ :=
          { toFun := fun x ↦ v (t, x)
            contDiff := v.contDiff.comp (contDiff_const.prodMk contDiff_id)
            periodic := fun x ↦ v.periodic_snd_apply t x }
        have hvt := hstat vt
        rw [hvar_eq vt] at hvt
        simpa [R, vt, smul_apply, smul_eq_mul] using hvt
      have hall := @eq_zero_of_torusIntegral_eq_zero 1 b 1 ℝ _ _ ⟨zero_lt_one⟩ ⟨hb⟩
        (Or.inl rfl) (fun p ↦ (R p.2 • ContinuousLinearMap.id ℝ ℝ))
        ((hR_cont.comp continuous_snd).smul continuous_const)
        (fun _ _ ↦ rfl) (fun t x ↦ by dsimp only; rw [hR_per x]) htorus
      have h0 := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (hall 0 ξ)
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, zero_apply] at h0
      exact hne h0
    exact sub_eq_zero.mp hf0
  · intro hEL η
    rw [hvar_eq η]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun ξ _ ↦ ?_,
      intervalIntegral.integral_zero]
    simp [hEL ξ]

/-- Real-valued reduced Schrödinger Lagrangian density
`L_Σ(f, f_ξ) = -Re((i c ħ / 2)(conj(f) f_ξ - f conj(f_ξ))) - |f_ξ|^2 - V(|f|^2)`. -/
noncomputable def schrodingerReducedLagrangian (hbar c : ℝ) (V : ℝ → ℝ) (f fξ : ℂ) : ℝ :=
  -((Complex.I * (c : ℂ) * (hbar : ℂ) / 2) *
      (starRingEnd ℂ f * fξ - f * starRingEnd ℂ fξ)).re -
    ‖fξ‖ ^ 2 - V (‖f‖ ^ 2)

theorem schrodingerReducedLagrangian_def (hbar c : ℝ) (V : ℝ → ℝ) (f fξ : ℂ) :
    schrodingerReducedLagrangian hbar c V f fξ =
      -((Complex.I * (c : ℂ) * (hbar : ℂ) / 2) *
          (starRingEnd ℂ f * fξ - f * starRingEnd ℂ fξ)).re -
        ‖fξ‖ ^ 2 - V (‖f‖ ^ 2) := rfl

/-- Real-valued continuous Schrödinger Lagrangian density
`L(Ψ, Ψ_t, Ψ_x) = Re((i ħ / 2)(conj(Ψ) Ψ_t - Ψ conj(Ψ_t))) - |Ψ_x|^2 - V(|Ψ|^2)`. -/
noncomputable def schrodingerContLagrangian (hbar : ℝ) (V : ℝ → ℝ) (Ψ Ψt Ψx : ℂ) : ℝ :=
  ((Complex.I * (hbar : ℂ) / 2) *
      (starRingEnd ℂ Ψ * Ψt - Ψ * starRingEnd ℂ Ψt)).re -
    ‖Ψx‖ ^ 2 - V (‖Ψ‖ ^ 2)

theorem schrodingerContLagrangian_def (hbar : ℝ) (V : ℝ → ℝ) (Ψ Ψt Ψx : ℂ) :
    schrodingerContLagrangian hbar V Ψ Ψt Ψx =
      ((Complex.I * (hbar : ℂ) / 2) *
          (starRingEnd ℂ Ψ * Ψt - Ψ * starRingEnd ℂ Ψt)).re -
        ‖Ψx‖ ^ 2 - V (‖Ψ‖ ^ 2) := rfl

/-- Evaluating the autonomous continuous Schrödinger action on a travelling wave
`Ψ(t, x) = f(x - c t)` yields `S_Σ(f) = (b / c) * ∫₀ᵇ L_Σ(f(ξ), f'(ξ)) dξ`. -/
theorem schrodingerContAction_travellingWave {c b : ℝ} (hc : c ≠ 0) (hb : 0 < b)
    (hbar : ℝ) (V : ℝ → ℝ) (f : CircleC1 b ℂ) :
    contAction (b / c) (fun z : ℂ × ℂ × ℂ ↦ schrodingerContLagrangian hbar V z.1 z.2.1 z.2.2)
      (travellingWaveOfCircle c b hc hb f) =
      (b / c) * ∫ ξ in (0 : ℝ)..b,
        schrodingerReducedLagrangian hbar c V (f ξ) (deriv (f : ℝ → ℂ) ξ) := by
  rw [contAction_travellingWaveOfCircle c b hc hb _ f, contReducedAction_def]
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  simp only [schrodingerContLagrangian_def, schrodingerReducedLagrangian_def, Complex.real_smul,
    Complex.ofReal_neg]
  have hmul : Complex.I * (hbar : ℂ) / 2 *
      (starRingEnd ℂ (f ξ) * ((-(c : ℂ)) * deriv (f : ℝ → ℂ) ξ) -
        f ξ * (starRingEnd ℂ) ((-(c : ℂ)) * deriv (f : ℝ → ℂ) ξ)) =
      -(Complex.I * (c : ℂ) * (hbar : ℂ) / 2 *
        (starRingEnd ℂ (f ξ) * deriv (f : ℝ → ℂ) ξ -
          f ξ * (starRingEnd ℂ) (deriv (f : ℝ → ℂ) ξ))) := by
    rw [map_mul, map_neg, Complex.conj_ofReal]
    ring
  rw [hmul, Complex.neg_re]

/-- Replacing `-(i c ħ / 2)` by `+(c ħ / 2)` (without an imaginary unit factor) in the reduced
Schrödinger kinetic term produces `i` with nonzero imaginary part `1` for `c = 1`, `ħ = 1`, and
`f(ξ) = e^{i ξ}` at `ξ = 0`. -/
theorem schrodingerReducedLagrangian_printed_not_real :
    let c : ℝ := 1
    let hbar : ℝ := 1
    let f : ℝ → ℂ := fun ξ ↦ Complex.exp (Complex.I * (ξ : ℂ))
    let printedTerm : ℂ :=
      ((c : ℂ) * (hbar : ℂ) / 2) *
        (starRingEnd ℂ (f 0) * deriv f 0 - f 0 * starRingEnd ℂ (deriv f 0))
    printedTerm = Complex.I ∧ printedTerm.im ≠ 0 := by
  intro c hbar f printedTerm
  have hd : HasDerivAt f Complex.I 0 := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ Complex.I * (ξ : ℂ)) Complex.I 0 := by
      have hid : HasDerivAt (fun ξ : ℝ ↦ (ξ : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      simpa using hid.const_mul Complex.I
    have hcomp := (Complex.hasDerivAt_exp (Complex.I * ((0 : ℝ) : ℂ))).scomp
      (x := (0 : ℝ)) (h := fun ξ : ℝ ↦ Complex.I * (ξ : ℂ)) h1
    simpa [f, Function.comp_def] using hcomp
  have hval : f 0 = 1 := by simp [f]
  have hder : deriv f 0 = Complex.I := hd.deriv
  have hp : printedTerm = Complex.I := by
    simp only [printedTerm, c, hbar, hval, hder, map_one, Complex.conj_I,
      Complex.ofReal_one, one_mul, mul_one]
    ring
  refine ⟨hp, ?_⟩
  rw [hp]
  simp

end WaveAndSchrodingerPSC

end Papers.arxiv_2308_05082
