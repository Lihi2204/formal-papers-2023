module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2308_05082.DiscreteContinuousAction
public import Papers.arxiv_2308_05082.DiscreteSymmetricCriticality
public import Papers.arxiv_2308_05082.DiscreteWaveTravellingWaves

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Travelling-Wave Witnesses and Printed Corollary Counterexamples

This module bridges `del3ptFunc` to `discreteWaveOperator`, constructs a non-degenerate
travelling-wave witness for `prop:PSCTWDiscrete` (`discreteWave_palais_witness`), and proves
counterexamples to the printed reduced-action formulas in the two discrete travelling-wave
corollaries of `SymmetricCriticality.tex` (lines 111–130).

## Main declarations

- `Papers.arxiv_2308_05082.del3ptFunc_discreteWave_eq_neg_discreteWaveOperator`:
  exact bridge between `del3ptFunc` of `discreteWaveLd` and `-discreteWaveOperator`.
- `Papers.arxiv_2308_05082.discreteWave_palais_witness`:
  non-degenerate travelling-wave critical point witness for `prop:PSCTWDiscrete` on
  `TorusC1 |2π / c| (2π) ℝ`.
- `Papers.arxiv_2308_05082.discreteWave_printedFormula_ne_true`,
  `Papers.arxiv_2308_05082.discreteSchrodinger_printedFormula_ne_true`:
  compiling counterexamples to the missing `-c` and permuted-argument typos in the printed
  corollary formulas of `SymmetricCriticality.tex`.

## Source correspondence

* `SymmetricCriticality.tex`: Corollary "TW in discrete wave equation" (lines 111–121) and
  Corollary "TW in discrete Schrödinger" (lines 123–130).

## Formalization Notes

1. In Corollary "TW in discrete wave equation" (`SymmetricCriticality.tex`, line 115), the printed
   reduced action writes `f(ξ + Δt)` instead of `f(ξ - c * Δt)` (omitting `-c`); see
   `discreteWave_printedFormula_ne_true`.
2. In Corollary "TW in discrete Schrödinger" (`SymmetricCriticality.tex`, line 127), the printed
   reduced action writes `L_d(f(ξ - Δt - Δx), f(ξ - Δt), f(ξ), f(ξ - Δx))` instead of
   `L_d(f(ξ + c * Δt - Δx), f(ξ - Δx), f(ξ + c * Δt), f(ξ))`; see
   `discreteSchrodinger_printedFormula_ne_true`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

/-! ### 1. Discrete Wave Witness for `prop:PSCTWDiscrete` -/

section DiscreteWaveWitness

/-- For the quadratic potential `V(u) = (1/2) u^2`, the functional DEL residual
`del3ptFunc Δt Δx (discreteWaveLd Δt Δx V) u t x 1` equals `-discreteWaveOperator Δt Δx u t x`. -/
theorem del3ptFunc_discreteWave_eq_neg_discreteWaveOperator {b₀ b₁ : ℝ}
    (Δt Δx : ℝ) (u : TorusC1 b₀ b₁ ℝ) (t x : ℝ) :
    del3ptFunc Δt Δx (discreteWaveLd Δt Δx (fun s ↦ (1 / 2 : ℝ) * s ^ 2)) u t x 1 =
      -discreteWaveOperator Δt Δx (fun τ y ↦ u (τ, y)) t x := by
  let Ld : ℝ × ℝ × ℝ → ℝ := discreteWaveLd Δt Δx (fun s ↦ (1 / 2 : ℝ) * s ^ 2)
  have hLd_deriv : ∀ a b c : ℝ,
      HasFDerivAt Ld
        ((-(b - a) / Δt ^ 2 + (c - a) / Δx ^ 2 - a) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          ((b - a) / Δt ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          (-(c - a) / Δx ^ 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (a, b, c) := by
    intro a b c
    have h1 : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (a, b, c) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ z.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (a, b, c) :=
      hasFDerivAt_fst.comp (a, b, c) hasFDerivAt_snd
    have h3 : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (a, b, c) :=
      hasFDerivAt_snd.comp (a, b, c) hasFDerivAt_snd
    have ht_sq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s / Δt) ^ 2) ((b - a) / Δt ^ 2)
        (b - a) := by
      have hl : HasDerivAt (fun s : ℝ ↦ s / Δt) (1 / Δt) (b - a) :=
        (hasDerivAt_id (b - a)).div_const Δt
      exact ((hl.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hx_sq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s / Δx) ^ 2) ((c - a) / Δx ^ 2)
        (c - a) := by
      have hl : HasDerivAt (fun s : ℝ ↦ s / Δx) (1 / Δx) (c - a) :=
        (hasDerivAt_id (c - a)).div_const Δx
      exact ((hl.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hv_sq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) a a :=
      ((hasDerivAt_pow 2 a).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd1 : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * ((z.2.1 - z.1) / Δt) ^ 2)
        (((b - a) / Δt ^ 2) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
        (a, b, c) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * (s / Δt) ^ 2) (a, b, c)
        ht_sq (h2.sub h1)
    have hd2 : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * ((z.2.2 - z.1) / Δx) ^ 2)
        (((c - a) / Δx ^ 2) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
        (a, b, c) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * (s / Δx) ^ 2) (a, b, c)
        hx_sq (h3.sub h1)
    have hd3 : HasFDerivAt (fun z : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * z.1 ^ 2)
        (a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (a, b, c) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) (a, b, c)
        hv_sq h1
    have hd_all : HasFDerivAt Ld
        ((((b - a) / Δt ^ 2) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) -
          ((c - a) / Δx ^ 2) •
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
              ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) -
          a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (a, b, c) :=
      (hd1.sub hd2).sub hd3
    refine hd_all.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂, v₃⟩
    simp [smul_eq_mul]; ring
  rw [del3ptFunc_def, del3ptDir_def]
  change (((fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx))).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) +
    (fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx))).comp
      ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)) +
    (fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x))).comp
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))) 1) =
    -discreteWaveOperator Δt Δx (fun τ y ↦ u (τ, y)) t x
  rw [(hLd_deriv _ _ _).fderiv, (hLd_deriv _ _ _).fderiv, (hLd_deriv _ _ _).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.fst_zero, Prod.snd_zero, smul_eq_mul, discreteWaveOperator_def]
  ring

private theorem discreteWave_palais_witness_aux (c b Δt Δx : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (hb2pi : b = 2 * Real.pi)
    (hdisp : Real.cos (2 * Real.pi * (1 : ℝ) / b * c * Δt) =
      1 - Δt ^ 2 / 2 + Δt ^ 2 / Δx ^ 2 * (Real.cos (2 * Real.pi * (1 : ℝ) / b * Δx) - 1))
    (hdt : 0 < Δt) (hdx : 0 < Δx) [Fact (0 < |b / c|)] [Fact (0 < b)] :
    let Ld : ℝ × ℝ × ℝ → ℝ := discreteWaveLd Δt Δx (fun s ↦ (1 / 2 : ℝ) * s ^ 2)
    let f : CircleC1 b ℝ :=
      ⟨Real.sin, Real.contDiff_sin, fun ξ ↦ by rw [hb2pi, Real.sin_add_two_pi]⟩
    let u := travellingWaveOfCircle c b hc hb f
    u ≠ 0 ∧ u ∈ (torusShiftAction c b).fixedSubspace ∧
      ∃ D : TorusC1 |b / c| b ℝ →L[ℝ] ℝ,
        HasFDerivAt (discreteContAction3pt (b / c) Δt Δx Ld) D u ∧
        D = 0 ∧ D.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0 := by
  intro Ld f u
  have hLd_cd : ContDiff ℝ 1 Ld := by
    have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.2.1) := contDiff_fst.comp contDiff_snd
    have h3 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ z.2.2) := contDiff_snd.comp contDiff_snd
    exact ((contDiff_const.mul (((h2.sub h1).div_const Δt).pow 2)).sub
      (contDiff_const.mul (((h3.sub h1).div_const Δx).pow 2))).sub
      (contDiff_const.mul (h1.pow 2))
  have hT : b / c = |b / c| ∨ b / c = -|b / c| := by
    rcases le_or_gt 0 (b / c) with h | h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_neg h, neg_neg])
  obtain ⟨D, _, hD⟩ := hasFDerivAt_discreteContAction3pt (b / c) Δt Δx hT hLd_cd u
  have hdel : ∀ t x : ℝ, del3ptFunc Δt Δx Ld u t x = 0 := by
    intro t x
    apply ContinuousLinearMap.ext; intro v
    have heq := congrArg (v * ·) (del3ptFunc_discreteWave_eq_neg_discreteWaveOperator Δt Δx u t x)
    have hsol : discreteWaveOperator Δt Δx (fun τ y ↦ u (τ, y)) t x = 0 := by
      have hdisp' : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / b * c * Δt) =
          1 - Δt ^ 2 / 2 + Δt ^ 2 / Δx ^ 2 *
            (Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / b * Δx) - 1) := by
        simpa using hdisp
      have hsol' := @discreteWaveTravellingWave_solves Δt Δx b c hdt hdx 1 1 0 hdisp' t x
      simpa [u, f, travellingWaveOfCircle_apply, waveFourierProfile_def, hb2pi] using hsol'
    rw [hsol, neg_zero, mul_zero] at heq
    calc del3ptFunc Δt Δx Ld u t x v = del3ptFunc Δt Δx Ld u t x (v • (1 : ℝ)) := by
          simp [smul_eq_mul]
      _ = v * del3ptFunc Δt Δx Ld u t x 1 := by rw [map_smul, smul_eq_mul]
      _ = 0 := heq
      _ = (0 : ℝ →L[ℝ] ℝ) v := rfl
  have hD0 : D = 0 :=
    (isStationary_discreteContAction3pt_iff_del3ptFunc (b / c) Δt Δx hT hLd_cd hD).mpr hdel
  have hmem := travellingWaveOfCircle_mem_fixedSubspace c b (hc := hc) (hb := hb) f
  have hne : u ≠ 0 := by
    intro h0
    have hev := congrArg (fun w : TorusC1 |b / c| b ℝ ↦ w (0, Real.pi / 2)) h0
    simp [u, f, travellingWaveOfCircle_apply] at hev
  have hpalais := palais_travellingWave_discrete3pt c b Δt Δx Ld hmem hD
  exact ⟨hne, hmem, D, hD, hD0, hpalais.mp hD0⟩

/-- **Non-vacuous discrete travelling-wave witness for `prop:PSCTWDiscrete`:**
For the discrete wave equation (`Δt = 1 / 2`, `Δx = 1`, `b = 2π`, `V(u) = (1/2) u^2`), there
exists a nonzero travelling wave `u(t, x) = sin(x - c t)` solving the discrete dispersion relation
such that `discreteContAction3pt` is Fréchet differentiable at `u` and vanishes on both `Σ` and
the full torus `TorusC1 |2π / c| (2π) ℝ`. -/
theorem discreteWave_palais_witness :
    let Δt : ℝ := 1 / 2
    let Δx : ℝ := 1
    let b : ℝ := 2 * Real.pi
    let Ld : ℝ × ℝ × ℝ → ℝ := discreteWaveLd Δt Δx (fun s ↦ (1 / 2 : ℝ) * s ^ 2)
    ∃ (c : ℝ) (hc : c ≠ 0) (_hT : Fact (0 < |b / c|)) (_hb : Fact (0 < b)),
      let f : CircleC1 b ℝ := ⟨Real.sin, Real.contDiff_sin, fun ξ ↦ Real.sin_add_two_pi ξ⟩
      let u := travellingWaveOfCircle c b hc Real.two_pi_pos f
      u ≠ 0 ∧ u ∈ (torusShiftAction c b).fixedSubspace ∧
        ∃ D : TorusC1 |b / c| b ℝ →L[ℝ] ℝ,
          HasFDerivAt (discreteContAction3pt (b / c) Δt Δx Ld) D u ∧
          D = 0 ∧ D.comp (torusShiftAction c b).fixedSubspace.subtypeL = 0 := by
  intro Δt Δx b Ld
  have hdt : (0 : ℝ) < Δt := by norm_num [Δt]
  have hdx : (0 : ℝ) < Δx := by norm_num [Δx]
  have hcos_lt : Real.cos 1 < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one
    simpa [Real.cos_zero] using h
  have hcos_gt : -1 < Real.cos 1 := by
    have hge := Real.neg_one_le_cos 1
    refine lt_of_le_of_ne hge fun heq ↦ ?_
    have hlt : Real.cos (Real.pi / 2) < Real.cos 1 :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        (by linarith [Real.pi_gt_three])
    rw [Real.cos_pi_div_two] at hlt
    linarith
  set r : ℝ := 1 - Δt ^ 2 / 2 + Δt ^ 2 / Δx ^ 2 * (Real.cos (2 * Real.pi * (1 : ℝ) / b * Δx) - 1)
  have hargx : 2 * Real.pi * (1 : ℝ) / b * Δx = 1 := by simp [b, Δx, Real.two_pi_pos.ne']
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [hargx]; norm_num [Δt, Δx]; linarith
  have hr_gt : -1 < r := by
    dsimp only [r]; rw [hargx]; norm_num [Δt, Δx]; linarith
  have hrange : -1 ≤ r ∧ r ≤ 1 := ⟨hr_gt.le, hr_lt.le⟩
  set c : ℝ := Real.arccos r / (1 * Δt)
  have harc_pos : 0 < Real.arccos r := Real.arccos_pos.mpr hr_lt
  have hc : c ≠ 0 := div_ne_zero harc_pos.ne' (by norm_num [Δt])
  have hdisp : Real.cos (2 * Real.pi * (1 : ℝ) / b * c * Δt) = r := by
    have harg : 2 * Real.pi * (1 : ℝ) / b * c * Δt = Real.arccos r := by
      dsimp only [c, b]; field_simp [Real.pi_ne_zero, hdt.ne']
    rw [harg, Real.cos_arccos hrange.1 hrange.2]
  let hT_fact : Fact (0 < |b / c|) := ⟨abs_pos.mpr (div_ne_zero Real.two_pi_pos.ne' hc)⟩
  let hb_fact : Fact (0 < b) := ⟨Real.two_pi_pos⟩
  exact ⟨c, hc, hT_fact, hb_fact,
    @discreteWave_palais_witness_aux c b Δt Δx hc Real.two_pi_pos rfl hdisp hdt hdx
      hT_fact hb_fact⟩

end DiscreteWaveWitness

/-! ### 2. Compiling Counterexamples to the Two Printed Corollary Formulas -/

section PrintedFormulaCounterexamples

private lemma integral_sin_shift_sub_sq (a : ℝ) :
    ∫ ξ in (0 : ℝ)..2 * Real.pi, (Real.sin (ξ + a) - Real.sin ξ) ^ 2 =
      2 * Real.pi * (1 - Real.cos a) := by
  have htrig : ∀ ξ : ℝ, (Real.sin (ξ + a) - Real.sin ξ) ^ 2 =
      (1 - Real.cos a) - (1 / 2 : ℝ) * Real.cos (2 * (ξ + a)) -
        (1 / 2 : ℝ) * Real.cos (2 * ξ) + Real.cos (2 * ξ + a) := fun ξ ↦ by
    have h1 : Real.sin (ξ + a) ^ 2 = (1 - Real.cos (2 * (ξ + a))) / 2 := by
      have := Real.cos_two_mul (ξ + a); have := Real.sin_sq_add_cos_sq (ξ + a); linarith
    have h2 : Real.sin ξ ^ 2 = (1 - Real.cos (2 * ξ)) / 2 := by
      have := Real.cos_two_mul ξ; have := Real.sin_sq_add_cos_sq ξ; linarith
    have h3 : 2 * Real.sin (ξ + a) * Real.sin ξ = Real.cos a - Real.cos (2 * ξ + a) := by
      have hsub := Real.cos_sub (ξ + a) ξ
      have hadd := Real.cos_add (ξ + a) ξ
      have ha : ξ + a - ξ = a := by ring
      have hb : ξ + a + ξ = 2 * ξ + a := by ring
      rw [ha] at hsub; rw [hb] at hadd
      linarith
    nlinarith
  have hF : ∀ ξ : ℝ,
      HasDerivAt
        (fun x ↦ (1 - Real.cos a) * x - (1 / 4 : ℝ) * Real.sin (2 * (x + a)) -
          (1 / 4 : ℝ) * Real.sin (2 * x) + (1 / 2 : ℝ) * Real.sin (2 * x + a))
        ((Real.sin (ξ + a) - Real.sin ξ) ^ 2) ξ := by
    intro ξ
    rw [htrig ξ]
    have d1 : HasDerivAt (fun x : ℝ ↦ (1 - Real.cos a) * x) (1 - Real.cos a) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (1 - Real.cos a)
    have d2 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * (x + a)))
        ((1 / 2 : ℝ) * Real.cos (2 * (ξ + a))) ξ := by
      have hi : HasDerivAt (fun x : ℝ ↦ 2 * (x + a)) 2 ξ := by
        simpa using ((hasDerivAt_id ξ).fun_add (hasDerivAt_const ξ a)).const_mul 2
      have hs := ((Real.hasDerivAt_sin (2 * (ξ + a))).scomp ξ hi).const_mul (1 / 4 : ℝ)
      exact hs.congr_deriv (by ring)
    have d3 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * x))
        ((1 / 2 : ℝ) * Real.cos (2 * ξ)) ξ := by
      have hi : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ξ := by
        simpa using (hasDerivAt_id ξ).const_mul 2
      have hs := ((Real.hasDerivAt_sin (2 * ξ)).scomp ξ hi).const_mul (1 / 4 : ℝ)
      exact hs.congr_deriv (by ring)
    have d4 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * x + a))
        (Real.cos (2 * ξ + a)) ξ := by
      have hi : HasDerivAt (fun x : ℝ ↦ 2 * x + a) 2 ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul 2).fun_add (hasDerivAt_const ξ a)
      have hs := ((Real.hasDerivAt_sin (2 * ξ + a)).scomp ξ hi).const_mul (1 / 2 : ℝ)
      exact hs.congr_deriv (by ring)
    exact ((d1.fun_sub d2).fun_sub d3).fun_add d4
  have hint : IntervalIntegrable (fun ξ ↦ (Real.sin (ξ + a) - Real.sin ξ) ^ 2) volume 0
      (2 * Real.pi) :=
    (((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub
      Real.continuous_sin).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hF ξ) hint]
  have hs1 : Real.sin (2 * (2 * Real.pi + a)) = Real.sin (2 * (0 + a)) := by
    have : 2 * (2 * Real.pi + a) = 2 * (0 + a) + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have hs2 : Real.sin (2 * (2 * Real.pi)) = Real.sin (2 * 0) := by
    have : 2 * (2 * Real.pi) = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]; simp
  have hs3 : Real.sin (2 * (2 * Real.pi) + a) = Real.sin (2 * 0 + a) := by
    have : 2 * (2 * Real.pi) + a = (2 * 0 + a) + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  rw [hs1, hs2, hs3]
  ring

/-- **Counterexample to the printed formula in Corollary "TW in discrete wave equation"
(`SymmetricCriticality.tex` line 115).**
For `b = 2π`, `c = 2`, `Δt = π / 2`, `Δx = π / 2`, `V = 0`, and `f(ξ) = sin ξ`:
- The true reduced action (omitting `b / c`) evaluates to `4 / π ≠ 0`.
- The printed formula on line 115 replaces `f(ξ - c Δt)` by `f(ξ + Δt)`, making the two terms
  identical and giving `0`. -/
theorem discreteWave_printedFormula_ne_true :
    let b : ℝ := 2 * Real.pi
    let c : ℝ := 2
    let Δt : ℝ := Real.pi / 2
    let Δx : ℝ := Real.pi / 2
    let f : CircleC1 b ℝ := ⟨Real.sin, Real.contDiff_sin, fun ξ ↦ Real.sin_add_two_pi ξ⟩
    let S_true : ℝ := ∫ ξ in (0 : ℝ)..b,
      ((1 / 2 : ℝ) * ((f (ξ - c * Δt) - f ξ) / Δt) ^ 2 -
        (1 / 2 : ℝ) * ((f (ξ + Δx) - f ξ) / Δx) ^ 2)
    let S_printed : ℝ := ∫ ξ in (0 : ℝ)..b,
      ((1 / 2 : ℝ) * ((f (ξ + Δt) - f ξ) / Δt) ^ 2 -
        (1 / 2 : ℝ) * ((f (ξ + Δx) - f ξ) / Δx) ^ 2)
    S_printed = 0 ∧ S_true = 4 / Real.pi ∧ S_printed ≠ S_true := by
  intro b c Δt Δx f S_true S_printed
  have hprinted : S_printed = 0 := by simp [S_printed, Δt, Δx]
  have htrue : S_true = 4 / Real.pi := by
    have harg1 : ∀ ξ : ℝ, (1 / 2 : ℝ) * ((f (ξ - c * Δt) - f ξ) / Δt) ^ 2 =
        (1 / (2 * Δt ^ 2)) * (Real.sin (ξ + (-Real.pi)) - Real.sin ξ) ^ 2 := fun ξ ↦ by
      have h1 : ξ - c * Δt = ξ + (-Real.pi) := by simp [c, Δt]; ring
      simp only [f, CircleC1.coe_mk, h1]; ring
    have harg2 : ∀ ξ : ℝ, (1 / 2 : ℝ) * ((f (ξ + Δx) - f ξ) / Δx) ^ 2 =
        (1 / (2 * Δx ^ 2)) * (Real.sin (ξ + (Real.pi / 2)) - Real.sin ξ) ^ 2 := fun ξ ↦ by
      simp only [f, CircleC1.coe_mk, Δx]; ring
    have hi1 : IntervalIntegrable
        (fun ξ ↦ (1 / 2 : ℝ) * ((f (ξ - c * Δt) - f ξ) / Δt) ^ 2) volume 0 (2 * Real.pi) := by
      simp_rw [harg1]
      exact (continuous_const.mul (((Real.continuous_sin.comp
        (continuous_id.add continuous_const)).sub Real.continuous_sin).pow 2)).intervalIntegrable
        _ _
    have hi2 : IntervalIntegrable
        (fun ξ ↦ (1 / 2 : ℝ) * ((f (ξ + Δx) - f ξ) / Δx) ^ 2) volume 0 (2 * Real.pi) := by
      simp_rw [harg2]
      exact (continuous_const.mul (((Real.continuous_sin.comp
        (continuous_id.add continuous_const)).sub Real.continuous_sin).pow 2)).intervalIntegrable
        _ _
    have hsplit : S_true =
        (1 / (2 * Δt ^ 2)) *
          (∫ ξ in (0 : ℝ)..2 * Real.pi, (Real.sin (ξ + (-Real.pi)) - Real.sin ξ) ^ 2) -
        (1 / (2 * Δx ^ 2)) *
          (∫ ξ in (0 : ℝ)..2 * Real.pi, (Real.sin (ξ + (Real.pi / 2)) - Real.sin ξ) ^ 2) := by
      change ∫ ξ in (0 : ℝ)..2 * Real.pi,
        ((1 / 2 : ℝ) * ((f (ξ - c * Δt) - f ξ) / Δt) ^ 2 -
          (1 / 2 : ℝ) * ((f (ξ + Δx) - f ξ) / Δx) ^ 2) = _
      rw [intervalIntegral.integral_sub hi1 hi2]
      simp_rw [harg1, harg2, intervalIntegral.integral_const_mul]
    rw [hsplit, integral_sin_shift_sub_sq (-Real.pi), integral_sin_shift_sub_sq (Real.pi / 2),
      Real.cos_neg, Real.cos_pi, Real.cos_pi_div_two]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    simp only [Δt, Δx]
    field_simp [hpi]
    ring
  refine ⟨hprinted, htrue, ?_⟩
  rw [hprinted, htrue]
  exact (div_pos (by norm_num) Real.pi_pos).ne

/-- **Counterexample to the printed formula in Corollary "TW in discrete Schrödinger"
(`SymmetricCriticality.tex` line 127).**
Consider the 4-point discrete Schrödinger spatial-kinetic-type Lagrangian
`L_d(z₁, z₂, z₃, z₄) = -(((z₃ - z₁) + (z₄ - z₂)) / (2 Δx))^2`, with `b = 2π`, `c = 2`,
`Δt = π / 2`, `Δx = π / 2`, and `f(ξ) = sin ξ`. Then the true reduced action vanishes
(`S_true = 0`), while the printed formula evaluates to `-(4 / π) ≠ 0`. -/
theorem discreteSchrodinger_printedFormula_ne_true :
    let b : ℝ := 2 * Real.pi
    let c : ℝ := 2
    let Δt : ℝ := Real.pi / 2
    let Δx : ℝ := Real.pi / 2
    let Ld : ℝ × ℝ × ℝ × ℝ → ℝ :=
      fun z ↦ -(((z.2.2.1 - z.1) + (z.2.2.2 - z.2.1)) / (2 * Δx)) ^ 2
    let f : CircleC1 b ℝ := ⟨Real.sin, Real.contDiff_sin, fun ξ ↦ Real.sin_add_two_pi ξ⟩
    let S_true : ℝ := ∫ ξ in (0 : ℝ)..b,
      Ld (f (ξ + c * Δt - Δx), f (ξ - Δx), f (ξ + c * Δt), f ξ)
    let S_printed : ℝ := ∫ ξ in (0 : ℝ)..b,
      Ld (f (ξ - Δt - Δx), f (ξ - Δt), f ξ, f (ξ - Δx))
    S_true = 0 ∧ S_printed = -(4 / Real.pi) ∧ S_printed ≠ S_true := by
  intro b c Δt Δx Ld f S_true S_printed
  have htrue : S_true = 0 := by
    have hzero : ∀ ξ : ℝ, Ld (f (ξ + c * Δt - Δx), f (ξ - Δx), f (ξ + c * Δt), f ξ) = 0 := by
      intro ξ
      have h1 : ξ + c * Δt - Δx = ξ + Real.pi / 2 := by simp [c, Δt, Δx]; ring
      have h2 : ξ + c * Δt = ξ + Real.pi := by simp [c, Δt]; ring
      have h3 : ξ - Δx = ξ - Real.pi / 2 := by rfl
      simp only [Ld, f, CircleC1.coe_mk]
      rw [h1, h2, h3, Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_add_pi]
      ring
    simp [S_true, hzero]
  have hprinted : S_printed = -(4 / Real.pi) := by
    have hsim : ∀ ξ : ℝ, Ld (f (ξ - Δt - Δx), f (ξ - Δt), f ξ, f (ξ - Δx)) =
        -(4 / Real.pi ^ 2) * Real.sin ξ ^ 2 := by
      intro ξ
      have h1 : ξ - Δt - Δx = ξ - Real.pi := by simp [Δt, Δx]; ring
      simp only [Ld, f, CircleC1.coe_mk, h1, Δt, Δx, Real.sin_sub_pi]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      ring
    have hsin_sq : ∫ ξ in (0 : ℝ)..2 * Real.pi, Real.sin ξ ^ 2 = Real.pi := by
      have hF : ∀ ξ : ℝ, HasDerivAt (fun x ↦ x / 2 - Real.sin (2 * x) / 4) (Real.sin ξ ^ 2) ξ := by
        intro ξ
        have d1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) ξ := (hasDerivAt_id ξ).div_const 2
        have d2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * ξ) / 2) ξ := by
          have hi : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 ξ := by
            simpa using (hasDerivAt_id ξ).const_mul 2
          have hs := ((Real.hasDerivAt_sin (2 * ξ)).scomp ξ hi).div_const 4
          exact hs.congr_deriv (by ring)
        have hsub := d1.fun_sub d2
        convert hsub using 1
        have := Real.cos_two_mul ξ; have := Real.sin_sq_add_cos_sq ξ; linarith
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hF ξ)
        ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
      have hs : Real.sin (2 * (2 * Real.pi)) = 0 := by
        have : 2 * (2 * Real.pi) = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
      rw [hs]; simp
    change ∫ ξ in (0 : ℝ)..2 * Real.pi,
      Ld (f (ξ - Δt - Δx), f (ξ - Δt), f ξ, f (ξ - Δx)) = _
    simp_rw [hsim, intervalIntegral.integral_const_mul, hsin_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  exact neg_ne_zero.mpr (div_pos (by norm_num) Real.pi_pos).ne'

end PrintedFormulaCounterexamples

end Papers.arxiv_2308_05082
