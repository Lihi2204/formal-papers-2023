module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen and Sina Ober-Blöbaum, "Learning discrete Lagrangians for variational PDEs from
data and detection of travelling waves", arXiv:2302.08232 (arXiv:2302.08232),
https://arxiv.org/abs/2302.08232, DOI: 10.1007/978-3-031-38271-0_57. Original paper copyright
(c) 2023 Christian Offen and Sina Ober-Blöbaum, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.SymmetricCriticality
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2302_08232.TravellingWaves

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Palais's Principle of Symmetric Criticality on the Space-Time 2-Torus

This module formalizes Remark 5 of Christian Offen and Sina Ober-Blöbaum,
*Learning discrete Lagrangians for variational PDEs from data and detection of travelling waves*
(`arXiv:2302.08232`), constructing both the ambient $L^2(X_c, \mathbb{R})$ carrier and the genuine
periodic Hilbert Sobolev space $H^1(X_c, \mathbb{R})$ on the space-time 2-torus
`SpaceTimeTorus l c = AddCircle (l / |c|) × AddCircle l`:

1. **$L^2(X_c, \mathbb{R})$ action and criticality (`PalaisL2`)**:
   - `Papers.arxiv_2302_08232.SpaceTimeTorus`, `Papers.arxiv_2302_08232.spaceTimeHaar`,
     `Papers.arxiv_2302_08232.twTranslate`,
     `Papers.arxiv_2302_08232.measurePreserving_twTranslate`,
     `Papers.arxiv_2302_08232.twShiftL2`, `Papers.arxiv_2302_08232.twFixedSubspace`,
     `Papers.arxiv_2302_08232.shiftedActionL2`,
     `Papers.arxiv_2302_08232.shiftedActionL2_twShiftL2`,
     `Papers.arxiv_2302_08232.palais_symmetricCriticality_shiftedActionL2`,
     `Papers.arxiv_2302_08232.hasFDerivAt_shiftedActionL2_waveQuad`,
     `Papers.arxiv_2302_08232.harmonicWaveTorusL2`,
     `Papers.arxiv_2302_08232.harmonicWaveTorusL2_mem_twFixedSubspace`,
     `Papers.arxiv_2302_08232.harmonicWaveTorusL2_critical_of_dispersion`.
2. **Periodic Hilbert Sobolev space $H^1(X_c, \mathbb{R})$ and Palais symmetric criticality**:
   - `Papers.arxiv_2302_08232.TorusTestFun`: doubly-periodic $C^1$ test functions on
     $\mathbb{R} \times \mathbb{R}$ descending to `SpaceTimeTorus l c`.
   - `Papers.arxiv_2302_08232.SpaceTimeJetL2`, `Papers.arxiv_2302_08232.spaceTimeH1Submodule`,
     `Papers.arxiv_2302_08232.SpaceTimeH1`: closed Hilbert Sobolev subspace defined by weak
     distributional integration by parts in $(t, x)$ against all `TorusTestFun l c`.
   - `Papers.arxiv_2302_08232.twShiftH1`, `Papers.arxiv_2302_08232.twFixedSubspaceH1`: isometric
     $(\mathbb{R}, +)$ shift action $(s \cdot u)(t, x) = u(t + s, x + c s)$ preserving weak
     derivatives, and its closed travelling-wave fixed subspace.
   - `Papers.arxiv_2302_08232.shiftedActionH1`,
     `Papers.arxiv_2302_08232.shiftedActionH1_twShiftH1`,
     `Papers.arxiv_2302_08232.palais_symmetricCriticality_shiftedActionH1`,
     `Papers.arxiv_2302_08232.hasFDerivAt_shiftedActionH1_waveQuad`,
     `Papers.arxiv_2302_08232.harmonicWaveTorusH1`,
     `Papers.arxiv_2302_08232.harmonicWaveTorusH1_mem_twFixedSubspaceH1`,
     `Papers.arxiv_2302_08232.harmonicWaveTorusH1_critical_of_dispersion`,
     `Papers.arxiv_2302_08232.not_mem_spaceTimeH1Submodule_constDeriv`,
     `Papers.arxiv_2302_08232.exists_palais_H1_wave_witness`.

## Source correspondence

Corresponds to `LDensityLearning.tex` (lines 327–332).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2302_08232

/-! ### Section 1: Space-Time 2-Torus and `L^2(X_c)` Palais Variational Structure -/

section PalaisL2

/-- The space-time 2-torus `X_c = AddCircle (l / |c|) × AddCircle l` carrying travelling waves of
spatial period `l` and speed `c`. -/
abbrev SpaceTimeTorus (l c : ℝ) : Type := AddCircle (l / |c|) × AddCircle l

/-- The normalized Haar product measure on `SpaceTimeTorus l c`, which is a probability measure. -/
noncomputable def spaceTimeHaar (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Measure (SpaceTimeTorus l c) :=
  (AddCircle.haarAddCircle (T := l / |c|)).prod (AddCircle.haarAddCircle (T := l))

/-- The product Haar measure `spaceTimeHaar l c` is a probability measure. -/
instance instIsProbabilityMeasureSpaceTimeHaar (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    IsProbabilityMeasure (spaceTimeHaar l c) := by unfold spaceTimeHaar; infer_instance

/-- The product Haar measure `spaceTimeHaar l c` gives positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureSpaceTimeHaar (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Measure.IsOpenPosMeasure (spaceTimeHaar l c) := by unfold spaceTimeHaar; infer_instance

theorem spaceTimeHaar_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    spaceTimeHaar l c =
      (AddCircle.haarAddCircle (T := l / |c|)).prod (AddCircle.haarAddCircle (T := l)) := rfl

/-- Characteristic translation `(t, x) ↦ (t + s, x + c * s)` on `SpaceTimeTorus l c`. -/
noncomputable def twTranslate (l c s : ℝ) (p : SpaceTimeTorus l c) : SpaceTimeTorus l c :=
  (p.1 + (s : AddCircle (l / |c|)), p.2 + ((c * s : ℝ) : AddCircle l))

theorem twTranslate_def (l c s : ℝ) (p : SpaceTimeTorus l c) :
    twTranslate l c s p = (p.1 + (s : AddCircle (l / |c|)), p.2 + ((c * s : ℝ) : AddCircle l)) :=
  rfl

/-- Characteristic translation `twTranslate l c s` preserves `spaceTimeHaar l c`. -/
theorem measurePreserving_twTranslate (l c s : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    MeasurePreserving (twTranslate l c s) (spaceTimeHaar l c) (spaceTimeHaar l c) :=
  (measurePreserving_add_right _ _).prod (measurePreserving_add_right _ _)

/-- Inverse law for `twTranslate`. -/
theorem twTranslate_neg_apply (l c s : ℝ) (p : SpaceTimeTorus l c) :
    twTranslate l c (-s) (twTranslate l c s p) = p := by
  rcases p with ⟨t, x⟩; ext <;> simp only [twTranslate_def, add_assoc]
  · rw [← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]
  · rw [← QuotientAddGroup.mk_add, mul_neg, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]

/-- Characteristic translation as a measurable equivalence of `SpaceTimeTorus l c`. -/
noncomputable def twTranslateMeasurableEquiv (l c s : ℝ) :
    SpaceTimeTorus l c ≃ᵐ SpaceTimeTorus l c :=
  ⟨⟨twTranslate l c s, twTranslate l c (-s), twTranslate_neg_apply l c s,
    fun p ↦ by simpa only [neg_neg] using twTranslate_neg_apply l c (-s) p⟩,
    ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)).measurable,
    ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)).measurable⟩

/-- Left-inverse identity for `Lp.compMeasurePreserving`. -/
theorem compMeasurePreserving_left_inv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → X} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hfg : ∀ p, g (f p) = p) (u : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg u) = u := Lp.ext <| by
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg u) hf,
    hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hg)] with p hp1 hp2
  have hp2' : (Lp.compMeasurePreserving g hg u) (f p) = u (g (f p)) := hp2
  rw [hp1, Function.comp_apply, hp2', hfg p]

/-- The unitary shift action `(s · u)(t, x) = u(t + s, x + c s)` on `L^2(SpaceTimeTorus l c)`. -/
noncomputable def twShiftL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ) :
    Lp ℝ 2 (spaceTimeHaar l c) ≃ₗᵢ[ℝ] Lp ℝ 2 (spaceTimeHaar l c) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (Lp.compMeasurePreservingₗ ℝ (twTranslate l c s) (measurePreserving_twTranslate l c s))
    (Lp.compMeasurePreservingₗ ℝ (twTranslate l c (-s)) (measurePreserving_twTranslate l c (-s)))
    (LinearMap.ext (compMeasurePreserving_left_inv _ _ (twTranslate_neg_apply l c s)))
    (LinearMap.ext (compMeasurePreserving_left_inv _ _ fun p ↦ by
      simpa only [neg_neg] using twTranslate_neg_apply l c (-s) p))
  norm_map' u := Lp.norm_compMeasurePreserving u (measurePreserving_twTranslate l c s)

theorem twShiftL2_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ)
    (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    twShiftL2 l c s u =
      Lp.compMeasurePreserving (twTranslate l c s) (measurePreserving_twTranslate l c s) u := rfl

/-- Closed Hilbert subspace of travelling waves in `L^2(SpaceTimeTorus l c)`. -/
noncomputable def twFixedSubspace (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Submodule ℝ (Lp ℝ 2 (spaceTimeHaar l c)) := TauCeti.isometricFixedSubspace (twShiftL2 l c)

theorem twFixedSubspace_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    twFixedSubspace l c = TauCeti.isometricFixedSubspace (twShiftL2 l c) := rfl

@[simp, grind =]
theorem mem_twFixedSubspace_iff (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {u : Lp ℝ 2 (spaceTimeHaar l c)} :
    u ∈ twFixedSubspace l c ↔ ∀ s : ℝ, twShiftL2 l c s u = u := Iff.rfl

/-- Time-step shift `(t, x) ↦ (t + Δt, x)` on `SpaceTimeTorus l c`. -/
noncomputable def timeStepMap (l c dt : ℝ) (p : SpaceTimeTorus l c) : SpaceTimeTorus l c :=
  (p.1 + (dt : AddCircle (l / |c|)), p.2)

theorem timeStepMap_def (l c dt : ℝ) (p : SpaceTimeTorus l c) :
    timeStepMap l c dt p = (p.1 + (dt : AddCircle (l / |c|)), p.2) := rfl

/-- Space-step shift `(t, x) ↦ (t, x + Δx)` on `SpaceTimeTorus l c`. -/
noncomputable def spaceStepMap (l c dx : ℝ) (p : SpaceTimeTorus l c) : SpaceTimeTorus l c :=
  (p.1, p.2 + (dx : AddCircle l))

theorem spaceStepMap_def (l c dx : ℝ) (p : SpaceTimeTorus l c) :
    spaceStepMap l c dx p = (p.1, p.2 + (dx : AddCircle l)) := rfl

/-- `timeStepMap` preserves `spaceTimeHaar`. -/
theorem measurePreserving_timeStepMap (l c dt : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    MeasurePreserving (timeStepMap l c dt) (spaceTimeHaar l c) (spaceTimeHaar l c) :=
  (measurePreserving_add_right _ _).prod (MeasurePreserving.id _)

/-- `spaceStepMap` preserves `spaceTimeHaar`. -/
theorem measurePreserving_spaceStepMap (l c dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    MeasurePreserving (spaceStepMap l c dx) (spaceTimeHaar l c) (spaceTimeHaar l c) :=
  (MeasurePreserving.id _).prod (measurePreserving_add_right _ _)

/-- Shifted-difference discrete action `S(u)` on `L^2(SpaceTimeTorus l c)`. -/
noncomputable def shiftedActionL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx : ℝ) (u : Lp ℝ 2 (spaceTimeHaar l c)) : ℝ :=
  ∫ p : SpaceTimeTorus l c,
    L_d (u p,
      (Lp.compMeasurePreserving (timeStepMap l c dt) (measurePreserving_timeStepMap l c dt) u) p,
      (Lp.compMeasurePreserving (spaceStepMap l c dx) (measurePreserving_spaceStepMap l c dx) u) p)
    ∂spaceTimeHaar l c

theorem shiftedActionL2_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx : ℝ) (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    shiftedActionL2 l c L_d dt dx u =
      ∫ p : SpaceTimeTorus l c, L_d (u p,
        (Lp.compMeasurePreserving (timeStepMap l c dt) (measurePreserving_timeStepMap l c dt) u) p,
        (Lp.compMeasurePreserving (spaceStepMap l c dx)
          (measurePreserving_spaceStepMap l c dx) u) p) ∂spaceTimeHaar l c := rfl

/-- **Invariance of the Shifted Discrete Action.** For every discrete Lagrangian `L_d` and shift
`s : ℝ`, `shiftedActionL2` is invariant under `twShiftL2 l c s`. -/
theorem shiftedActionL2_twShiftL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx s : ℝ) (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    shiftedActionL2 l c L_d dt dx (twShiftL2 l c s u) = shiftedActionL2 l c L_d dt dx u := by
  rw [shiftedActionL2_def, shiftedActionL2_def]
  have hmp := measurePreserving_twTranslate l c s
  have hae0 : (twShiftL2 l c s u : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      fun p ↦ u (twTranslate l c s p) := by
    rw [twShiftL2_def]; exact Lp.coeFn_compMeasurePreserving u hmp
  have hae_comm : ∀ (step : SpaceTimeTorus l c → SpaceTimeTorus l c)
      (hmps : MeasurePreserving step (spaceTimeHaar l c) (spaceTimeHaar l c)),
      (∀ p, twTranslate l c s (step p) = step (twTranslate l c s p)) →
      (Lp.compMeasurePreserving step hmps (twShiftL2 l c s u) : SpaceTimeTorus l c → ℝ)
        =ᵐ[spaceTimeHaar l c]
      fun p ↦ (Lp.compMeasurePreserving step hmps u) (twTranslate l c s p) :=
    fun step hmps hcomm ↦ by
      filter_upwards [Lp.coeFn_compMeasurePreserving (twShiftL2 l c s u) hmps,
        hmps.quasiMeasurePreserving.ae hae0,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hmps)] with p hp1 hp2 hp3
      have hp2' : (twShiftL2 l c s u) (step p) = u (twTranslate l c s (step p)) := hp2
      have hp3' : (Lp.compMeasurePreserving step hmps u) (twTranslate l c s p) =
          u (step (twTranslate l c s p)) := hp3
      rw [hp1, Function.comp_apply, hp2', hcomm p, ← hp3']
  have haet := hae_comm (timeStepMap l c dt) (measurePreserving_timeStepMap l c dt)
    (fun ⟨t, x⟩ ↦ by ext <;> simp [timeStepMap, twTranslate_def, add_right_comm])
  have haex := hae_comm (spaceStepMap l c dx) (measurePreserving_spaceStepMap l c dx)
    (fun ⟨t, x⟩ ↦ by ext <;> simp [spaceStepMap, twTranslate_def, add_right_comm])
  rw [integral_congr_ae (by
    filter_upwards [hae0, haet, haex] with p h0 ht hx
    have h0' : (twShiftL2 l c s u) p = u (twTranslate l c s p) := h0
    rw [h0', ht, hx])]
  exact (show MeasurePreserving (twTranslateMeasurableEquiv l c s)
      (spaceTimeHaar l c) (spaceTimeHaar l c) from hmp).integral_comp'
    (g := fun q ↦ L_d (u q,
      (Lp.compMeasurePreserving (timeStepMap l c dt) (measurePreserving_timeStepMap l c dt) u) q,
      (Lp.compMeasurePreserving (spaceStepMap l c dx) (measurePreserving_spaceStepMap l c dx) u) q))

/-- **Palais's Principle of Symmetric Criticality on `L^2(X_c)`.** At any
`u ∈ twFixedSubspace l c` where `shiftedActionL2 l c L_d dt dx` has Fréchet derivative `f'`,
`f' = 0` on `Lp ℝ 2 (spaceTimeHaar l c)` iff `f'` vanishes on `twFixedSubspace l c`. -/
theorem palais_symmetricCriticality_shiftedActionL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx : ℝ) {u : Lp ℝ 2 (spaceTimeHaar l c)}
    {f' : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] ℝ}
    (hu : u ∈ twFixedSubspace l c)
    (hf' : HasFDerivAt (shiftedActionL2 l c L_d dt dx) f' u) :
    f' = 0 ↔ f'.comp (twFixedSubspace l c).subtypeL = 0 :=
  TauCeti.palais_symmetricCriticality
    (fun s v ↦ shiftedActionL2_twShiftL2 l c L_d dt dx s v) hu hf'

/-- The time-step linear isometry on `L^2(SpaceTimeTorus l c)`. -/
noncomputable def timeShiftCLM (l c dt : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (timeStepMap l c dt)
    (measurePreserving_timeStepMap l c dt)).toContinuousLinearMap

theorem timeShiftCLM_def (l c dt : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    timeShiftCLM l c dt u =
      Lp.compMeasurePreserving (timeStepMap l c dt) (measurePreserving_timeStepMap l c dt) u := rfl

theorem norm_timeShiftCLM (l c dt : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) : ‖timeShiftCLM l c dt u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (timeStepMap l c dt)
    (measurePreserving_timeStepMap l c dt)).norm_map u

/-- The space-step linear isometry on `L^2(SpaceTimeTorus l c)`. -/
noncomputable def spaceShiftCLM (l c dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (spaceStepMap l c dx)
    (measurePreserving_spaceStepMap l c dx)).toContinuousLinearMap

theorem spaceShiftCLM_def (l c dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    spaceShiftCLM l c dx u =
      Lp.compMeasurePreserving (spaceStepMap l c dx) (measurePreserving_spaceStepMap l c dx) u :=
  rfl

theorem norm_spaceShiftCLM (l c dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) : ‖spaceShiftCLM l c dx u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (spaceStepMap l c dx)
    (measurePreserving_spaceStepMap l c dx)).norm_map u

/-- Quadratic-form representation of `shiftedActionL2` for `waveQuadLagrangian`. -/
theorem shiftedActionL2_waveQuad_eq (l c dt dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    shiftedActionL2 l c (waveQuadLagrangian dt dx) dt dx u =
      (1 / (2 * dt ^ 2)) * ‖timeShiftCLM l c dt u - u‖ ^ 2 -
        (1 / (2 * dx ^ 2)) * ‖spaceShiftCLM l c dx u - u‖ ^ 2 -
        (1 / 2) * ‖u‖ ^ 2 := by
  set ut : Lp ℝ 2 (spaceTimeHaar l c) := timeShiftCLM l c dt u
  set ux : Lp ℝ 2 (spaceTimeHaar l c) := spaceShiftCLM l c dx u
  have hnorm_sq : ∀ v : Lp ℝ 2 (spaceTimeHaar l c),
      ∫ p, (v p) ^ 2 ∂spaceTimeHaar l c = ‖v‖ ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [sq])
  have hint_sq : ∀ v : Lp ℝ 2 (spaceTimeHaar l c),
      Integrable (fun p ↦ (v p) ^ 2) (spaceTimeHaar l c) := fun v ↦ by
    simpa [sq] using L2.integrable_inner (𝕜 := ℝ) v v
  have hterm : ∀ (w : Lp ℝ 2 (spaceTimeHaar l c)) (d : ℝ),
      Integrable (fun p ↦ (1 / 2 : ℝ) * ((w p - u p) / d) ^ 2) (spaceTimeHaar l c) ∧
      ∫ p, (1 / 2 : ℝ) * ((w p - u p) / d) ^ 2 ∂spaceTimeHaar l c =
        (1 / (2 * d ^ 2)) * ‖w - u‖ ^ 2 := fun w d ↦ by
    have hsub : (fun p ↦ (w p - u p) ^ 2) =ᵐ[spaceTimeHaar l c]
        fun p ↦ ((w - u : Lp ℝ 2 _) p) ^ 2 := by
      filter_upwards [Lp.coeFn_sub w u] with p hp; rw [hp, Pi.sub_apply]
    have heq : (fun p ↦ (1 / 2 : ℝ) * ((w p - u p) / d) ^ 2) =
        fun p ↦ (1 / (2 * d ^ 2)) * (w p - u p) ^ 2 := by funext p; ring
    refine ⟨by rw [heq]; exact ((hint_sq (w - u)).congr hsub.symm).const_mul _, ?_⟩
    rw [heq, integral_const_mul, integral_congr_ae hsub, hnorm_sq]
  have hint_u : Integrable (fun p ↦ (1 / 2 : ℝ) * (u p) ^ 2) (spaceTimeHaar l c) :=
    (hint_sq u).const_mul _
  have hsub1 := integral_sub ((hterm ut dt).1.sub (hterm ux dx).1) hint_u
  have hsub2 := integral_sub (hterm ut dt).1 (hterm ux dx).1
  simp only [Pi.sub_apply] at hsub1 hsub2
  rw [shiftedActionL2_def]
  change ∫ p, ((1 / 2 : ℝ) * ((ut p - u p) / dt) ^ 2 -
      (1 / 2 : ℝ) * ((ux p - u p) / dx) ^ 2 - (1 / 2 : ℝ) * (u p) ^ 2) ∂spaceTimeHaar l c = _
  rw [hsub1, hsub2, (hterm ut dt).2, (hterm ux dx).2, integral_const_mul, hnorm_sq]

/-- The explicit Fréchet derivative of `shiftedActionL2` for `waveQuadLagrangian` at any
`u : Lp ℝ 2 (spaceTimeHaar l c)`. -/
noncomputable def waveQuadActionFDeriv (l c dt dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] ℝ :=
  let Dt : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
    timeShiftCLM l c dt - ContinuousLinearMap.id ℝ (Lp ℝ 2 (spaceTimeHaar l c))
  let Dx : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
    spaceShiftCLM l c dx - ContinuousLinearMap.id ℝ (Lp ℝ 2 (spaceTimeHaar l c))
  (1 / dt ^ 2) • ((InnerProductSpace.toDual ℝ _ (Dt u)).comp Dt) -
    (1 / dx ^ 2) • ((InnerProductSpace.toDual ℝ _ (Dx u)).comp Dx) -
    InnerProductSpace.toDual ℝ _ u

/-- **Global Fréchet Differentiability of the Quadratic Wave Action on `L^2(X_c)`.** The shifted
action `shiftedActionL2 l c (waveQuadLagrangian dt dx) dt dx` is Fréchet differentiable everywhere
on `Lp ℝ 2 (spaceTimeHaar l c)` with derivative `waveQuadActionFDeriv l c dt dx u`. -/
theorem hasFDerivAt_shiftedActionL2_waveQuad (l c dt dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (u : Lp ℝ 2 (spaceTimeHaar l c)) :
    HasFDerivAt (shiftedActionL2 l c (waveQuadLagrangian dt dx) dt dx)
      (waveQuadActionFDeriv l c dt dx u) u := by
  let Dt : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
    timeShiftCLM l c dt - ContinuousLinearMap.id ℝ (Lp ℝ 2 (spaceTimeHaar l c))
  let Dx : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
    spaceShiftCLM l c dx - ContinuousLinearMap.id ℝ (Lp ℝ 2 (spaceTimeHaar l c))
  have hnorm : ∀ (a : ℝ)
      (T : Lp ℝ 2 (spaceTimeHaar l c) →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c)),
      HasFDerivAt (fun v ↦ a * ‖T v‖ ^ 2)
        ((2 * a) • ((InnerProductSpace.toDual ℝ _ (T u)).comp T)) u := fun a T ↦ by
    have hid : HasFDerivAt (fun w : Lp ℝ 2 (spaceTimeHaar l c) ↦ w)
        (ContinuousLinearMap.id ℝ _) (T u) := hasFDerivAt_id (T u)
    have h1 : HasFDerivAt (fun w : Lp ℝ 2 (spaceTimeHaar l c) ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (T u)) (T u) := by
      rw [show (fun w : Lp ℝ 2 (spaceTimeHaar l c) ↦ ‖w‖ ^ 2) = fun w ↦ ⟪w, w⟫_ℝ from
        funext fun w ↦ (real_inner_self_eq_norm_sq w).symm]
      refine (HasFDerivAt.inner ℝ hid hid).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_comm, smul_eq_mul]; ring
    refine ((h1.comp u T.hasFDerivAt).const_mul a).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]; ring
  have hcomb := ((hnorm (1 / (2 * dt ^ 2)) Dt).sub (hnorm (1 / (2 * dx ^ 2)) Dx)).sub
    (hnorm (1 / 2) (ContinuousLinearMap.id ℝ _))
  refine (hcomb.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall (shiftedActionL2_waveQuad_eq l c dt dx))
  ext v
  simp only [waveQuadActionFDeriv, Dt, Dx, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring

/-- Continuous periodic travelling wave `(t, x) ↦ f(x - c t)` lifted to `SpaceTimeTorus l c`. -/
noncomputable def liftedTravellingWave (l c : ℝ) (hc : c ≠ 0) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) : SpaceTimeTorus l c → ℝ :=
  fun p ↦ Quotient.liftOn₂' p.1 p.2 (fun t x ↦ f (x - c * t)) fun t₁ x₁ t₂ x₂ ht hx ↦ by
    rw [QuotientAddGroup.leftRel_apply] at ht hx
    obtain ⟨m, hm⟩ := ht; obtain ⟨k, hk⟩ := hx
    have hm' : t₂ - t₁ = (m : ℝ) * (l / |c|) := by
      simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hm.symm
    have hk' : x₂ - x₁ = (k : ℝ) * l := by
      simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hk.symm
    let q : ℤ := -k + if 0 < c then m else -m
    have hdiff : x₁ - c * t₁ = (x₂ - c * t₂) + (q : ℝ) * l := by
      simp only [q]
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hcneg.le)]
        rw [abs_of_neg hcneg] at hm'
        have hct : c * (t₂ - t₁) = -(m : ℝ) * l := by rw [hm']; field_simp [hcneg.ne]
        push_cast; linarith
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcpos h]
        rw [abs_of_pos hcpos] at hm'
        have hct : c * (t₂ - t₁) = (m : ℝ) * l := by rw [hm']; field_simp [hcpos.ne']
        push_cast; linarith
    rw [hdiff]; exact hf.int_mul q (x₂ - c * t₂)

/-- Evaluation of `liftedTravellingWave` on coset representatives. -/
@[simp, grind =]
theorem liftedTravellingWave_mk (l c : ℝ) (hc : c ≠ 0) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (t x : ℝ) :
    liftedTravellingWave l c hc hf ((t : AddCircle (l / |c|)), (x : AddCircle l)) =
      f (x - c * t) := rfl

/-- Continuity of `liftedTravellingWave` whenever `f` is continuous. -/
theorem continuous_liftedTravellingWave (l c : ℝ) (hc : c ≠ 0) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) (hfcont : Continuous f) :
    Continuous (liftedTravellingWave l c hc hf) := by
  have hq : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (l / |c|))
      (QuotientAddGroup.mk : ℝ → AddCircle l)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff, show (liftedTravellingWave l c hc hf ∘
      Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (l / |c|))
        (QuotientAddGroup.mk : ℝ → AddCircle l)) =
      fun p : ℝ × ℝ ↦ f (p.2 - c * p.1) from funext fun ⟨_, _⟩ ↦ rfl]
  exact hfcont.comp (continuous_snd.sub (continuous_const.mul continuous_fst))

/-- Pointwise shift invariance of `liftedTravellingWave` under `twTranslate`. -/
theorem liftedTravellingWave_twTranslate (l c s : ℝ) (hc : c ≠ 0) {f : ℝ → ℝ}
    (hf : Function.Periodic f l) :
    ∀ p : SpaceTimeTorus l c,
      liftedTravellingWave l c hc hf (twTranslate l c s p) = liftedTravellingWave l c hc hf p := by
  rintro ⟨t, x⟩
  induction t using QuotientAddGroup.induction_on with | H t =>
  induction x using QuotientAddGroup.induction_on with | H x =>
    change f ((x + c * s) - c * (t + s)) = f (x - c * t)
    congr 1; ring

private lemma continuous_harmonicMode (l : ℝ) (n : ℤ) (α β : ℝ) :
    Continuous (harmonicMode l n α β) := by
  have heq : harmonicMode l n α β = fun ξ ↦
      α * Real.sin ((2 * Real.pi * (n : ℝ) / l) * ξ) +
        β * Real.cos ((2 * Real.pi * (n : ℝ) / l) * ξ) :=
    funext (harmonicMode_def l n α β)
  rw [heq]
  fun_prop

/-- Square-integrability of a harmonic travelling wave on `SpaceTimeTorus l c`. -/
theorem memLp_harmonicWaveTorus (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) :
    MemLp (liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β)) 2
      (spaceTimeHaar l c) := by
  refine MemLp.of_bound (continuous_liftedTravellingWave l c hc _
    (continuous_harmonicMode l n α β)).aestronglyMeasurable (|α| + |β|)
    (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
  induction t using QuotientAddGroup.induction_on with | H t =>
  induction x using QuotientAddGroup.induction_on with | H x =>
    change ‖harmonicMode l n α β (x - c * t)‖ ≤ |α| + |β|
    rw [harmonicMode_def, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))

/-- Harmonic travelling wave `(t, x) ↦ harmonicMode l n α β (x - c t)` in `L^2(SpaceTimeTorus l c)`.
-/
noncomputable def harmonicWaveTorusL2 (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) : Lp ℝ 2 (spaceTimeHaar l c) :=
  (memLp_harmonicWaveTorus l c hc n α β).toLp _

/-- Almost-everywhere evaluation formula for `harmonicWaveTorusL2`. -/
theorem coeFn_harmonicWaveTorusL2 (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) :
    (harmonicWaveTorusL2 l c hc n α β : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β) :=
  MemLp.coeFn_toLp (memLp_harmonicWaveTorus l c hc n α β)

/-- Every harmonic travelling wave lies in `twFixedSubspace l c`. -/
theorem harmonicWaveTorusL2_mem_twFixedSubspace (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) :
    harmonicWaveTorusL2 l c hc n α β ∈ twFixedSubspace l c := fun s ↦ Lp.ext <| by
  have hmp := measurePreserving_twTranslate l c s
  have hcoe := coeFn_harmonicWaveTorusL2 l c hc n α β
  filter_upwards [Lp.coeFn_compMeasurePreserving (harmonicWaveTorusL2 l c hc n α β) hmp,
    hmp.quasiMeasurePreserving.ae hcoe, hcoe] with p hp1 hp2 hp3
  rw [twShiftL2_def, hp1, Function.comp_apply, hp2, liftedTravellingWave_twTranslate, hp3]

private lemma harmonicMode_symm_diff_local (l : ℝ) (n : ℤ) (α β ξ h : ℝ) :
    harmonicMode l n α β (ξ + h) - 2 * harmonicMode l n α β ξ + harmonicMode l n α β (ξ - h) =
      2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * h) - 1) * harmonicMode l n α β ξ := by
  set κ : ℝ := 2 * Real.pi * (n : ℝ) / l
  change α * Real.sin (κ * (ξ + h)) + β * Real.cos (κ * (ξ + h)) -
      2 * (α * Real.sin (κ * ξ) + β * Real.cos (κ * ξ)) +
      (α * Real.sin (κ * (ξ - h)) + β * Real.cos (κ * (ξ - h))) =
    2 * (Real.cos (κ * h) - 1) * (α * Real.sin (κ * ξ) + β * Real.cos (κ * ξ))
  rw [show κ * (ξ + h) = κ * ξ + κ * h by ring, show κ * (ξ - h) = κ * ξ - κ * h by ring,
    Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  ring

private lemma inner_step_sub_eq_integral {l c : ℝ} [Fact (0 < l / |c|)] [Fact (0 < l)]
    {u v : Lp ℝ 2 (spaceTimeHaar l c)} {g : SpaceTimeTorus l c → ℝ}
    (hu_ae : (u : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] g)
    (step stepInv : SpaceTimeTorus l c → SpaceTimeTorus l c)
    (hmp : MeasurePreserving step (spaceTimeHaar l c) (spaceTimeHaar l c))
    (hmpInv : MeasurePreserving stepInv (spaceTimeHaar l c) (spaceTimeHaar l c))
    (hinv : ∀ p, stepInv (step p) = p) :
    ⟪Lp.compMeasurePreservingₗᵢ ℝ step hmp u - u,
      Lp.compMeasurePreservingₗᵢ ℝ step hmp v - v⟫_ℝ =
      ∫ p, (-(g (step p) - 2 * g p + g (stepInv p))) * v p ∂spaceTimeHaar l c := by
  set Su : Lp ℝ 2 (spaceTimeHaar l c) := Lp.compMeasurePreservingₗᵢ ℝ step hmp u
  set Sv : Lp ℝ 2 (spaceTimeHaar l c) := Lp.compMeasurePreservingₗᵢ ℝ step hmp v
  set SinvU : Lp ℝ 2 (spaceTimeHaar l c) := Lp.compMeasurePreservingₗᵢ ℝ stepInv hmpInv u
  have hinner_uSv : ⟪u, Sv⟫_ℝ = ⟪SinvU, v⟫_ℝ := by
    have h1 := (Lp.compMeasurePreservingₗᵢ ℝ step hmp).inner_map_map SinvU v
    rwa [show Lp.compMeasurePreservingₗᵢ ℝ step hmp SinvU = u from
      compMeasurePreserving_left_inv hmp hmpInv hinv u] at h1
  have hexp : ⟪Su - u, Sv - v⟫_ℝ = ⟪-(Su - (2 : ℝ) • u + SinvU), v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      (Lp.compMeasurePreservingₗᵢ ℝ step hmp).inner_map_map u v, hinner_uSv,
      inner_neg_left, inner_add_left, inner_sub_left, inner_smul_left]
    simp only [conj_trivial]; ring
  rw [hexp, L2.inner_def]
  have hae_S : ∀ (w : SpaceTimeTorus l c → SpaceTimeTorus l c)
      (hw : MeasurePreserving w (spaceTimeHaar l c) (spaceTimeHaar l c)),
      (Lp.compMeasurePreservingₗᵢ ℝ w hw u : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
        fun p ↦ g (w p) := fun w hw ↦ by
    filter_upwards [Lp.coeFn_compMeasurePreserving u hw, hw.quasiMeasurePreserving.ae hu_ae]
      with p hp1 hp2
    exact hp1.trans hp2
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (Su - (2 : ℝ) • u + SinvU),
    Lp.coeFn_add (Su - (2 : ℝ) • u) SinvU, Lp.coeFn_sub Su ((2 : ℝ) • u),
    Lp.coeFn_smul (2 : ℝ) u, hae_S step hmp, hu_ae, hae_S stepInv hmpInv]
    with p hneg hadd hsub hsmul h1 h2 h3
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial] at hneg hadd hsub hsmul ⊢
  rw [hneg, hadd, hsub, hsmul, h1, h2, h3]; ring

/-- **Concrete Non-Degenerate `L^2(X_c)` Palais Witness.** When `c ≠ 0` satisfies the discrete
wave dispersion relation for mode `n`, `harmonicWaveTorusL2 l c hc n α β` is a critical point of
`shiftedActionL2 l c (waveQuadLagrangian dt dx) dt dx` on `Lp ℝ 2 (spaceTimeHaar l c)`. -/
theorem harmonicWaveTorusL2_critical_of_dispersion (l c dt dx : ℝ) (hc : c ≠ 0)
    [hl : Fact (0 < l)] [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ)
    (hdisp : waveDispersionFactor l dt dx c n = 0) :
    waveQuadActionFDeriv l c dt dx (harmonicWaveTorusL2 l c hc n α β) = 0 := by
  set u := harmonicWaveTorusL2 l c hc n α β
  set f := harmonicMode l n α β
  set g : SpaceTimeTorus l c → ℝ :=
    liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β)
  have hu_ae := coeFn_harmonicWaveTorusL2 l c hc n α β
  have hmp_t := measurePreserving_timeStepMap l c dt
  have hmp_x := measurePreserving_spaceStepMap l c dx
  have hmp_tn := measurePreserving_timeStepMap l c (-dt)
  have hmp_xn := measurePreserving_spaceStepMap l c (-dx)
  ext v
  simp only [waveQuadActionFDeriv, zero_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have ht_eq := inner_step_sub_eq_integral (v := v) hu_ae (timeStepMap l c dt)
    (timeStepMap l c (-dt)) hmp_t hmp_tn fun ⟨t, x⟩ ↦ by
      ext
      · simp only [timeStepMap, add_assoc]
        rw [← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]
      · rfl
  have hx_eq := inner_step_sub_eq_integral (v := v) hu_ae (spaceStepMap l c dx)
    (spaceStepMap l c (-dx)) hmp_x hmp_xn fun ⟨t, x⟩ ↦ by
      ext
      · rfl
      · simp only [spaceStepMap, add_assoc]
        rw [← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]
  have hu_eq : ⟪u, v⟫_ℝ = ∫ p, g p * v p ∂spaceTimeHaar l c := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu_ae] with p hp
    have hp' : u p = g p := hp
    simp only [RCLike.inner_apply, conj_trivial, hp', mul_comm]
  have hpt : ∀ p : SpaceTimeTorus l c,
      (1 / dt ^ 2) * (-(g (timeStepMap l c dt p) - 2 * g p + g (timeStepMap l c (-dt) p))) -
        (1 / dx ^ 2) * (-(g (spaceStepMap l c dx p) - 2 * g p + g (spaceStepMap l c (-dx) p))) -
        g p = 0 := fun ⟨t, x⟩ ↦ by
    induction t using QuotientAddGroup.induction_on with | H t =>
    induction x using QuotientAddGroup.induction_on with | H x =>
      change (1 / dt ^ 2) * (-(g ((↑(t + dt), ↑x)) - 2 * g ((↑t, ↑x)) + g ((↑(t + -dt), ↑x)))) -
          (1 / dx ^ 2) * (-(g ((↑t, ↑(x + dx))) - 2 * g ((↑t, ↑x)) + g ((↑t, ↑(x + -dx))))) -
          g ((↑t, ↑x)) = 0
      simp only [g, liftedTravellingWave_mk]
      set ξ : ℝ := x - c * t
      rw [show x - c * (t + dt) = ξ - c * dt by simp only [ξ]; ring,
        show x - c * (t + -dt) = ξ + c * dt by simp only [ξ]; ring,
        show x + dx - c * t = ξ + dx by simp only [ξ]; ring,
        show x + -dx - c * t = ξ - dx by simp only [ξ]; ring]
      have hsymt := harmonicMode_symm_diff_local l n α β ξ (c * dt)
      have hres : -(waveDispersionFactor l dt dx c n) * f ξ = 0 := by rw [hdisp]; ring
      rw [waveDispersionFactor_def] at hres
      rw [show f (ξ - c * dt) - 2 * f ξ + f (ξ + c * dt) =
          2 * (Real.cos ((2 * Real.pi * (n : ℝ) / l) * c * dt) - 1) * f ξ by
          rw [show (2 * Real.pi * (n : ℝ) / l) * (c * dt) =
            (2 * Real.pi * (n : ℝ) / l) * c * dt by ring] at hsymt; linarith,
        harmonicMode_symm_diff_local l n α β ξ dx]
      linear_combination hres
  have hint_g : ∀ h : SpaceTimeTorus l c → SpaceTimeTorus l c,
      MeasurePreserving h (spaceTimeHaar l c) (spaceTimeHaar l c) →
      Integrable (fun p ↦ g (h p) * v p) (spaceTimeHaar l c) := fun h hmp ↦ by
    refine (L2.integrable_inner (𝕜 := ℝ) (Lp.compMeasurePreservingₗᵢ ℝ h hmp u) v).congr ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving u hmp,
      hmp.quasiMeasurePreserving.ae hu_ae] with p hp1 hp2
    have hp2' : u (h p) = g (h p) := hp2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [show (Lp.compMeasurePreservingₗᵢ ℝ h hmp u) p = (Lp.compMeasurePreserving h hmp u) p
      from rfl, hp1, Function.comp_apply, hp2', mul_comm]
  have hint_step : ∀ (a : ℝ) (s₁ s₂ : SpaceTimeTorus l c → SpaceTimeTorus l c),
      MeasurePreserving s₁ (spaceTimeHaar l c) (spaceTimeHaar l c) →
      MeasurePreserving s₂ (spaceTimeHaar l c) (spaceTimeHaar l c) →
      Integrable (fun p ↦ a * (-(g (s₁ p) - 2 * g p + g (s₂ p))) * v p) (spaceTimeHaar l c) :=
    fun a s₁ s₂ hm1 hm2 ↦ by
      rw [show (fun p ↦ a * (-(g (s₁ p) - 2 * g p + g (s₂ p))) * v p) =
          fun p ↦ a * (-(g (s₁ p) * v p - 2 * (g p * v p) + g (s₂ p) * v p)) by funext p; ring]
      exact ((((hint_g _ hm1).sub ((hint_g id (.id _)).const_mul 2)).add
        (hint_g _ hm2)).neg).const_mul _
  have hint_t := hint_step (1 / dt ^ 2) _ _ hmp_t hmp_tn
  have hint_x := hint_step (1 / dx ^ 2) _ _ hmp_x hmp_xn
  have hint_u : Integrable (fun p ↦ g p * v p) (spaceTimeHaar l c) := hint_g id (.id _)
  change (1 / dt ^ 2) * ⟪timeShiftCLM l c dt u - u, timeShiftCLM l c dt v - v⟫_ℝ -
      (1 / dx ^ 2) * ⟪spaceShiftCLM l c dx u - u, spaceShiftCLM l c dx v - v⟫_ℝ - ⟪u, v⟫_ℝ = 0
  rw [show ⟪timeShiftCLM l c dt u - u, timeShiftCLM l c dt v - v⟫_ℝ = _ from ht_eq,
    show ⟪spaceShiftCLM l c dx u - u, spaceShiftCLM l c dx v - v⟫_ℝ = _ from hx_eq,
    hu_eq, ← integral_const_mul, ← integral_const_mul]
  have hsub1 := integral_sub hint_t hint_x
  have hsub2 := integral_sub (hint_t.sub hint_x) hint_u
  simp only [Pi.sub_apply] at hsub1 hsub2
  rw [show (fun p ↦ (1 / dt ^ 2) *
      ((-(g (timeStepMap l c dt p) - 2 * g p + g (timeStepMap l c (-dt) p))) * v p)) =
      fun p ↦ (1 / dt ^ 2) *
        (-(g (timeStepMap l c dt p) - 2 * g p + g (timeStepMap l c (-dt) p))) * v p by
      funext p; ring,
    show (fun p ↦ (1 / dx ^ 2) *
      ((-(g (spaceStepMap l c dx p) - 2 * g p + g (spaceStepMap l c (-dx) p))) * v p)) =
      fun p ↦ (1 / dx ^ 2) *
        (-(g (spaceStepMap l c dx p) - 2 * g p + g (spaceStepMap l c (-dx) p))) * v p by
      funext p; ring,
    ← hsub1, ← hsub2, show (fun p ↦
      (1 / dt ^ 2) * (-(g (timeStepMap l c dt p) - 2 * g p + g (timeStepMap l c (-dt) p))) * v p -
        (1 / dx ^ 2) * (-(g (spaceStepMap l c dx p) - 2 * g p + g (spaceStepMap l c (-dx) p))) *
          v p - g p * v p) = fun _ ↦ (0 : ℝ) by funext p; linear_combination v p * hpt p,
    integral_zero]

end PalaisL2

/-! ### Section 2: Periodic Hilbert Sobolev Space `H^1(X_c, ℝ)` and Palais Criticality -/

section TorusSobolevDefs

/-- Doubly-periodic $C^1$ test function on $\mathbb{R} \times \mathbb{R}$ descending to the
space-time 2-torus `SpaceTimeTorus l c`. -/
@[ext]
structure TorusTestFun (l c : ℝ) where
  /-- Underlying $C^1$ doubly-periodic function on $\mathbb{R} \times \mathbb{R}$. -/
  toFun : ℝ × ℝ → ℝ
  /-- Continuous differentiability of `toFun`. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- Temporal `(l / |c|)`-periodicity. -/
  periodic_fst : ∀ t x : ℝ, toFun (t + l / |c|, x) = toFun (t, x)
  /-- Spatial `l`-periodicity. -/
  periodic_snd : ∀ t x : ℝ, toFun (t, x + l) = toFun (t, x)

/-- Descent of a doubly-periodic function `g : ℝ × ℝ → ℝ` to `SpaceTimeTorus l c`. -/
noncomputable def liftTorusFun (l c : ℝ) (g : ℝ × ℝ → ℝ)
    (h1 : ∀ t x, g (t + l / |c|, x) = g (t, x))
    (h2 : ∀ t x, g (t, x + l) = g (t, x)) : SpaceTimeTorus l c → ℝ :=
  fun p ↦ Quotient.liftOn₂' p.1 p.2 (fun t x ↦ g (t, x)) fun t₁ x₁ t₂ x₂ ht hx ↦ by
    rw [QuotientAddGroup.leftRel_apply] at ht hx
    obtain ⟨m, hm⟩ := ht
    obtain ⟨k, hk⟩ := hx
    have hm' : t₁ = t₂ + ((-m : ℤ) : ℝ) * (l / |c|) := by
      have hsub : (m : ℝ) * (l / |c|) = -t₁ + t₂ := by simpa [zsmul_eq_mul] using hm
      push_cast; linarith
    have hk' : x₁ = x₂ + ((-k : ℤ) : ℝ) * l := by
      have hsub : (k : ℝ) * l = -x₁ + x₂ := by simpa [zsmul_eq_mul] using hk
      push_cast; linarith
    have p1 : Function.Periodic (fun t ↦ g (t, x₂)) (l / |c|) := fun t ↦ h1 t x₂
    have p2 : Function.Periodic (fun x ↦ g (t₁, x)) l := fun x ↦ h2 t₁ x
    calc g (t₁, x₁) = g (t₁, x₂ + ((-k : ℤ) : ℝ) * l) := by rw [hk']
      _ = g (t₁, x₂) := p2.int_mul (-k) x₂
      _ = g (t₂ + ((-m : ℤ) : ℝ) * (l / |c|), x₂) := by rw [hm']
      _ = g (t₂, x₂) := p1.int_mul (-m) t₂

/-- Evaluation of `liftTorusFun` on coset representatives. -/
@[simp, grind =]
theorem liftTorusFun_mk (l c : ℝ) (g : ℝ × ℝ → ℝ)
    (h1 : ∀ t x, g (t + l / |c|, x) = g (t, x)) (h2 : ∀ t x, g (t, x + l) = g (t, x))
    (t x : ℝ) :
    liftTorusFun l c g h1 h2 ((t : AddCircle (l / |c|)), (x : AddCircle l)) = g (t, x) := rfl

/-- Continuity of `liftTorusFun` whenever the underlying doubly-periodic function `g` is continuous.
-/
theorem continuous_liftTorusFun {l c : ℝ} {g : ℝ × ℝ → ℝ}
    (h1 : ∀ t x, g (t + l / |c|, x) = g (t, x)) (h2 : ∀ t x, g (t, x + l) = g (t, x))
    (hg : Continuous g) : Continuous (liftTorusFun l c g h1 h2) := by
  have hq : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (l / |c|))
      (QuotientAddGroup.mk : ℝ → AddCircle l)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff, show (liftTorusFun l c g h1 h2 ∘
      Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (l / |c|))
        (QuotientAddGroup.mk : ℝ → AddCircle l)) = g from funext fun ⟨_, _⟩ ↦ rfl]
  exact hg

/-- Every continuous real-valued function on `SpaceTimeTorus l c` belongs to `L^2(X_c)`. -/
theorem memLp_of_continuous_torus (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {G : SpaceTimeTorus l c → ℝ} (hG : Continuous G) : MemLp G 2 (spaceTimeHaar l c) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact MemLp.of_bound hG.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC p (Set.mem_univ p))

private lemma fderiv_add_const_eq {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (a : ℝ × ℝ)
    (hper : ∀ p, g (p + a) = g p) (p : ℝ × ℝ) :
    fderiv ℝ g (p + a) = fderiv ℝ g p := by
  have h1 : HasFDerivAt (fun q ↦ g (q + a)) (fderiv ℝ g (p + a)) p :=
    (hg (p + a)).hasFDerivAt.comp p ((hasFDerivAt_id p).add_const a)
  have hfun : (fun q ↦ g (q + a)) = g := funext hper
  rw [hfun] at h1
  exact h1.unique (hg p).hasFDerivAt

namespace TorusTestFun

/-- Time partial derivative `∂_t φ(t, x)` of a test function `φ : TorusTestFun l c`. -/
noncomputable def derivT {l c : ℝ} (φ : TorusTestFun l c) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ.toFun p (1, 0)

/-- Space partial derivative `∂_x φ(t, x)` of a test function `φ : TorusTestFun l c`. -/
noncomputable def derivX {l c : ℝ} (φ : TorusTestFun l c) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ.toFun p (0, 1)

theorem periodic_fst_derivT {l c : ℝ} (φ : TorusTestFun l c) (t x : ℝ) :
    φ.derivT (t + l / |c|, x) = φ.derivT (t, x) := by
  have h := fderiv_add_const_eq (φ.contDiff.differentiable one_ne_zero) (l / |c|, 0)
    (fun ⟨a, b⟩ ↦ by simpa [add_zero] using φ.periodic_fst a b) (t, x)
  simpa [derivT, add_zero] using DFunLike.congr_fun h (1, 0)

theorem periodic_snd_derivT {l c : ℝ} (φ : TorusTestFun l c) (t x : ℝ) :
    φ.derivT (t, x + l) = φ.derivT (t, x) := by
  have h := fderiv_add_const_eq (φ.contDiff.differentiable one_ne_zero) (0, l)
    (fun ⟨a, b⟩ ↦ by simpa [zero_add] using φ.periodic_snd a b) (t, x)
  simpa [derivT, zero_add] using DFunLike.congr_fun h (1, 0)

theorem periodic_fst_derivX {l c : ℝ} (φ : TorusTestFun l c) (t x : ℝ) :
    φ.derivX (t + l / |c|, x) = φ.derivX (t, x) := by
  have h := fderiv_add_const_eq (φ.contDiff.differentiable one_ne_zero) (l / |c|, 0)
    (fun ⟨a, b⟩ ↦ by simpa [add_zero] using φ.periodic_fst a b) (t, x)
  simpa [derivX, add_zero] using DFunLike.congr_fun h (0, 1)

theorem periodic_snd_derivX {l c : ℝ} (φ : TorusTestFun l c) (t x : ℝ) :
    φ.derivX (t, x + l) = φ.derivX (t, x) := by
  have h := fderiv_add_const_eq (φ.contDiff.differentiable one_ne_zero) (0, l)
    (fun ⟨a, b⟩ ↦ by simpa [zero_add] using φ.periodic_snd a b) (t, x)
  simpa [derivX, zero_add] using DFunLike.congr_fun h (0, 1)

/-- Lifted `L^2(SpaceTimeTorus l c)` element of `φ : TorusTestFun l c`. -/
noncomputable def valL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (φ : TorusTestFun l c) :
    Lp ℝ 2 (spaceTimeHaar l c) :=
  (memLp_of_continuous_torus l c (continuous_liftTorusFun φ.periodic_fst φ.periodic_snd
    φ.contDiff.continuous)).toLp _

/-- Lifted `L^2(SpaceTimeTorus l c)` element of `∂_t φ`. -/
noncomputable def derivTL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (φ : TorusTestFun l c) :
    Lp ℝ 2 (spaceTimeHaar l c) :=
  (memLp_of_continuous_torus l c
    (continuous_liftTorusFun φ.periodic_fst_derivT φ.periodic_snd_derivT
      ((φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const))).toLp _

/-- Lifted `L^2(SpaceTimeTorus l c)` element of `∂_x φ`. -/
noncomputable def derivXL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (φ : TorusTestFun l c) :
    Lp ℝ 2 (spaceTimeHaar l c) :=
  (memLp_of_continuous_torus l c
    (continuous_liftTorusFun φ.periodic_fst_derivX φ.periodic_snd_derivX
      ((φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const))).toLp _

/-- Almost-everywhere evaluation formula for `TorusTestFun.valL2`. -/
theorem coeFn_valL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (φ : TorusTestFun l c) :
    (φ.valL2 l c : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      liftTorusFun l c φ.toFun φ.periodic_fst φ.periodic_snd :=
  MemLp.coeFn_toLp _

/-- Almost-everywhere evaluation formula for `TorusTestFun.derivTL2`. -/
theorem coeFn_derivTL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (φ : TorusTestFun l c) :
    (φ.derivTL2 l c : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      liftTorusFun l c φ.derivT φ.periodic_fst_derivT φ.periodic_snd_derivT :=
  MemLp.coeFn_toLp _

/-- Almost-everywhere evaluation formula for `TorusTestFun.derivXL2`. -/
theorem coeFn_derivXL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (φ : TorusTestFun l c) :
    (φ.derivXL2 l c : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      liftTorusFun l c φ.derivX φ.periodic_fst_derivX φ.periodic_snd_derivX :=
  MemLp.coeFn_toLp _

/-- Inverse characteristic shift `(t, x) ↦ φ(t - s, x - c * s)` of a test function `φ`. -/
noncomputable def shiftNeg {l c : ℝ} (φ : TorusTestFun l c) (s : ℝ) : TorusTestFun l c where
  toFun p := φ.toFun (p.1 - s, p.2 - c * s)
  contDiff := φ.contDiff.comp ((contDiff_fst.sub contDiff_const).prodMk
    (contDiff_snd.sub contDiff_const))
  periodic_fst t x := by
    rw [show t + l / |c| - s = (t - s) + l / |c| by ring, φ.periodic_fst]
  periodic_snd t x := by
    rw [show x + l - c * s = (x - c * s) + l by ring, φ.periodic_snd]

private lemma fderiv_shiftNeg {l c : ℝ} (φ : TorusTestFun l c) (s : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (φ.shiftNeg s).toFun p = fderiv ℝ φ.toFun (p.1 - s, p.2 - c * s) := by
  have h1 := ((φ.contDiff.differentiable one_ne_zero)
    (p + (-s, -(c * s)))).hasFDerivAt.comp p ((hasFDerivAt_id p).add_const (-s, -(c * s)))
  have h2 := h1.congr_of_eventuallyEq (Eventually.of_forall fun ⟨a, b⟩ ↦ by
    change (φ.shiftNeg s).toFun (a, b) = φ.toFun (a + -s, b + -(c * s))
    simp [shiftNeg, sub_eq_add_neg])
  rw [h2.fderiv, ContinuousLinearMap.comp_id,
    show p + (-s, -(c * s)) = (p.1 - s, p.2 - c * s) by ext <;> simp [sub_eq_add_neg]]

theorem derivT_shiftNeg {l c : ℝ} (φ : TorusTestFun l c) (s : ℝ) (p : ℝ × ℝ) :
    (φ.shiftNeg s).derivT p = φ.derivT (p.1 - s, p.2 - c * s) :=
  DFunLike.congr_fun (fderiv_shiftNeg φ s p) (1, 0)

theorem derivX_shiftNeg {l c : ℝ} (φ : TorusTestFun l c) (s : ℝ) (p : ℝ × ℝ) :
    (φ.shiftNeg s).derivX p = φ.derivX (p.1 - s, p.2 - c * s) :=
  DFunLike.congr_fun (fderiv_shiftNeg φ s p) (0, 1)

theorem twShiftL2_shiftNeg_val (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) (s : ℝ) :
    twShiftL2 l c s ((φ.shiftNeg s).valL2 l c) = φ.valL2 l c := Lp.ext <| by
  have hmp := measurePreserving_twTranslate l c s
  filter_upwards [Lp.coeFn_compMeasurePreserving ((φ.shiftNeg s).valL2 l c) hmp,
    hmp.quasiMeasurePreserving.ae ((φ.shiftNeg s).coeFn_valL2 l c), φ.coeFn_valL2 l c]
    with ⟨t, x⟩ hp1 hp2 hp3
  induction t using QuotientAddGroup.induction_on with | H t =>
  induction x using QuotientAddGroup.induction_on with | H x =>
    have hp2' : ((φ.shiftNeg s).valL2 l c) (twTranslate l c s (↑t, ↑x)) = _ := hp2
    rw [twShiftL2_def, hp1, Function.comp_apply, hp2', hp3]
    change (φ.shiftNeg s).toFun (t + s, x + c * s) = φ.toFun (t, x)
    simp [shiftNeg]

theorem twShiftL2_shiftNeg_derivT (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) (s : ℝ) :
    twShiftL2 l c s ((φ.shiftNeg s).derivTL2 l c) = φ.derivTL2 l c := Lp.ext <| by
  have hmp := measurePreserving_twTranslate l c s
  filter_upwards [Lp.coeFn_compMeasurePreserving ((φ.shiftNeg s).derivTL2 l c) hmp,
    hmp.quasiMeasurePreserving.ae ((φ.shiftNeg s).coeFn_derivTL2 l c), φ.coeFn_derivTL2 l c]
    with ⟨t, x⟩ hp1 hp2 hp3
  induction t using QuotientAddGroup.induction_on with | H t =>
  induction x using QuotientAddGroup.induction_on with | H x =>
    have hp2' : ((φ.shiftNeg s).derivTL2 l c) (twTranslate l c s (↑t, ↑x)) = _ := hp2
    rw [twShiftL2_def, hp1, Function.comp_apply, hp2', hp3]
    change (φ.shiftNeg s).derivT (t + s, x + c * s) = φ.derivT (t, x)
    rw [derivT_shiftNeg]; simp

theorem twShiftL2_shiftNeg_derivX (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) (s : ℝ) :
    twShiftL2 l c s ((φ.shiftNeg s).derivXL2 l c) = φ.derivXL2 l c := Lp.ext <| by
  have hmp := measurePreserving_twTranslate l c s
  filter_upwards [Lp.coeFn_compMeasurePreserving ((φ.shiftNeg s).derivXL2 l c) hmp,
    hmp.quasiMeasurePreserving.ae ((φ.shiftNeg s).coeFn_derivXL2 l c), φ.coeFn_derivXL2 l c]
    with ⟨t, x⟩ hp1 hp2 hp3
  induction t using QuotientAddGroup.induction_on with | H t =>
  induction x using QuotientAddGroup.induction_on with | H x =>
    have hp2' : ((φ.shiftNeg s).derivXL2 l c) (twTranslate l c s (↑t, ↑x)) = _ := hp2
    rw [twShiftL2_def, hp1, Function.comp_apply, hp2', hp3]
    change (φ.shiftNeg s).derivX (t + s, x + c * s) = φ.derivX (t, x)
    rw [derivX_shiftNeg]; simp

end TorusTestFun

end TorusSobolevDefs

section SobolevH1

/-- Ambient $L^2$ jet Hilbert space carrying `(u, (u_t, u_x))` over `SpaceTimeTorus l c`. -/
abbrev SpaceTimeJetL2 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] : Type :=
  WithLp 2 (Lp ℝ 2 (spaceTimeHaar l c) ×
    WithLp 2 (Lp ℝ 2 (spaceTimeHaar l c) × Lp ℝ 2 (spaceTimeHaar l c)))

/-- Value projection `(u, (u_t, u_x)) ↦ u` on `SpaceTimeJetL2 l c`. -/
noncomputable def jetValCLM (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    SpaceTimeJetL2 l c →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
  WithLp.fstL 2 ℝ (Lp ℝ 2 (spaceTimeHaar l c))
    (WithLp 2 (Lp ℝ 2 (spaceTimeHaar l c) × Lp ℝ 2 (spaceTimeHaar l c)))

theorem jetValCLM_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (U : SpaceTimeJetL2 l c) :
    jetValCLM l c U = WithLp.fst U := rfl

/-- Weak time-derivative projection `(u, (u_t, u_x)) ↦ u_t` on `SpaceTimeJetL2 l c`. -/
noncomputable def jetDerivTCLM (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    SpaceTimeJetL2 l c →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
  (WithLp.fstL 2 ℝ (Lp ℝ 2 (spaceTimeHaar l c)) (Lp ℝ 2 (spaceTimeHaar l c))).comp
    (WithLp.sndL 2 ℝ (Lp ℝ 2 (spaceTimeHaar l c))
      (WithLp 2 (Lp ℝ 2 (spaceTimeHaar l c) × Lp ℝ 2 (spaceTimeHaar l c))))

/-- Weak space-derivative projection `(u, (u_t, u_x)) ↦ u_x` on `SpaceTimeJetL2 l c`. -/
noncomputable def jetDerivXCLM (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    SpaceTimeJetL2 l c →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
  (WithLp.sndL 2 ℝ (Lp ℝ 2 (spaceTimeHaar l c)) (Lp ℝ 2 (spaceTimeHaar l c))).comp
    (WithLp.sndL 2 ℝ (Lp ℝ 2 (spaceTimeHaar l c))
      (WithLp 2 (Lp ℝ 2 (spaceTimeHaar l c) × Lp ℝ 2 (spaceTimeHaar l c))))

/-- Distributional temporal integration-by-parts functional `⟨u, ∂_t φ⟩_{L^2} + ⟨u_t, φ⟩_{L^2}`. -/
noncomputable def weakTimeIBP (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) : SpaceTimeJetL2 l c →L[ℝ] ℝ :=
  (innerSL ℝ (φ.derivTL2 l c)).comp (jetValCLM l c) +
    (innerSL ℝ (φ.valL2 l c)).comp (jetDerivTCLM l c)

/-- Distributional spatial integration-by-parts functional `⟨u, ∂_x φ⟩_{L^2} + ⟨u_x, φ⟩_{L^2}`. -/
noncomputable def weakSpaceIBP (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (φ : TorusTestFun l c) : SpaceTimeJetL2 l c →L[ℝ] ℝ :=
  (innerSL ℝ (φ.derivXL2 l c)).comp (jetValCLM l c) +
    (innerSL ℝ (φ.valL2 l c)).comp (jetDerivXCLM l c)

/-- The periodic Hilbert Sobolev submodule $H^1(X_c, \mathbb{R}) \subset \mathrm{SpaceTimeJetL2}$
defined as the common kernel of all distributional temporal and spatial integration-by-parts
functionals against $C^1$ doubly-periodic test functions `φ : TorusTestFun l c`. -/
noncomputable def spaceTimeH1Submodule (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Submodule ℝ (SpaceTimeJetL2 l c) :=
  ⨅ φ : TorusTestFun l c,
    LinearMap.ker (weakTimeIBP l c φ).toLinearMap ⊓
      LinearMap.ker (weakSpaceIBP l c φ).toLinearMap

/-- Definitional expansion of `spaceTimeH1Submodule`. -/
theorem spaceTimeH1Submodule_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    spaceTimeH1Submodule l c = ⨅ φ : TorusTestFun l c,
      LinearMap.ker (weakTimeIBP l c φ).toLinearMap ⊓
        LinearMap.ker (weakSpaceIBP l c φ).toLinearMap := rfl

/-- Characterization of membership in `spaceTimeH1Submodule l c` by weak integration by parts. -/
@[simp, grind =]
theorem mem_spaceTimeH1Submodule_iff (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {U : SpaceTimeJetL2 l c} :
    U ∈ spaceTimeH1Submodule l c ↔
      ∀ φ : TorusTestFun l c,
        ⟪jetValCLM l c U, φ.derivTL2 l c⟫_ℝ + ⟪jetDerivTCLM l c U, φ.valL2 l c⟫_ℝ = 0 ∧
          ⟪jetValCLM l c U, φ.derivXL2 l c⟫_ℝ + ⟪jetDerivXCLM l c U, φ.valL2 l c⟫_ℝ = 0 := by
  simp only [spaceTimeH1Submodule_def, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
  refine forall_congr' fun φ ↦ ?_
  change weakTimeIBP l c φ U = 0 ∧ weakSpaceIBP l c φ U = 0 ↔ _
  simp only [weakTimeIBP, weakSpaceIBP, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm]

/-- The periodic Sobolev subspace `spaceTimeH1Submodule l c` is closed in `SpaceTimeJetL2 l c`. -/
theorem isClosed_spaceTimeH1Submodule (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    IsClosed (spaceTimeH1Submodule l c : Set (SpaceTimeJetL2 l c)) := by
  have heq : (spaceTimeH1Submodule l c : Set (SpaceTimeJetL2 l c)) =
      ⋂ φ : TorusTestFun l c,
        {U : SpaceTimeJetL2 l c | weakTimeIBP l c φ U = 0} ∩
          {U : SpaceTimeJetL2 l c | weakSpaceIBP l c φ U = 0} := by
    ext U
    simp only [SetLike.mem_coe, spaceTimeH1Submodule_def, Submodule.mem_iInf, Submodule.mem_inf,
      LinearMap.mem_ker, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact isClosed_iInter fun φ ↦
    (isClosed_eq (weakTimeIBP l c φ).continuous continuous_const).inter
      (isClosed_eq (weakSpaceIBP l c φ).continuous continuous_const)

/-- The periodic Hilbert Sobolev space $H^1(X_c, \mathbb{R})$ on `SpaceTimeTorus l c`. -/
abbrev SpaceTimeH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] : Type :=
  spaceTimeH1Submodule l c

/-- `SpaceTimeH1 l c` is a complete Hilbert space. -/
instance completeSpace_spaceTimeH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    CompleteSpace (SpaceTimeH1 l c) :=
  (isClosed_spaceTimeH1Submodule l c).completeSpace_coe

/-- Componentwise characteristic shift `(s · U)(t, x) = U(t + s, x + c s)` on
`SpaceTimeJetL2 l c`. -/
noncomputable def twShiftJet (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ) :
    SpaceTimeJetL2 l c ≃ₗᵢ[ℝ] SpaceTimeJetL2 l c where
  toFun U := WithLp.toLp 2 (twShiftL2 l c s (WithLp.fst U),
    WithLp.toLp 2 (twShiftL2 l c s (WithLp.snd U).fst, twShiftL2 l c s (WithLp.snd U).snd))
  invFun U := WithLp.toLp 2 (twShiftL2 l c (-s) (WithLp.fst U),
    WithLp.toLp 2 (twShiftL2 l c (-s) (WithLp.snd U).fst, twShiftL2 l c (-s) (WithLp.snd U).snd))
  map_add' U V := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (twShiftL2 l c s).map_add _ _
    · apply WithLp.ofLp_injective 2
      exact Prod.ext ((twShiftL2 l c s).map_add _ _) ((twShiftL2 l c s).map_add _ _)
  map_smul' r U := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (twShiftL2 l c s).map_smul _ _
    · apply WithLp.ofLp_injective 2
      exact Prod.ext ((twShiftL2 l c s).map_smul _ _) ((twShiftL2 l c s).map_smul _ _)
  left_inv U := by
    have hinv : ∀ z, twShiftL2 l c (-s) (twShiftL2 l c s z) = z := fun z ↦ by
      rw [twShiftL2_def, twShiftL2_def]
      exact compMeasurePreserving_left_inv _ _ (fun p ↦ by
        simpa only [neg_neg] using twTranslate_neg_apply l c (-s) p) z
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hinv _
    · apply WithLp.ofLp_injective 2
      exact Prod.ext (hinv _) (hinv _)
  right_inv U := by
    have hinv : ∀ z, twShiftL2 l c s (twShiftL2 l c (-s) z) = z := fun z ↦ by
      rw [twShiftL2_def, twShiftL2_def]
      exact compMeasurePreserving_left_inv _ _ (twTranslate_neg_apply l c s) z
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact hinv _
    · apply WithLp.ofLp_injective 2
      exact Prod.ext (hinv _) (hinv _)
  norm_map' U := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖twShiftL2 l c s (WithLp.fst U)‖ ^ 2 +
        (‖twShiftL2 l c s (WithLp.snd U).fst‖ ^ 2 + ‖twShiftL2 l c s (WithLp.snd U).snd‖ ^ 2) =
      ‖WithLp.fst U‖ ^ 2 + (‖(WithLp.snd U).fst‖ ^ 2 + ‖(WithLp.snd U).snd‖ ^ 2)
    simp only [(twShiftL2 l c s).norm_map]

theorem twShiftJet_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ)
    (U : SpaceTimeJetL2 l c) :
    twShiftJet l c s U = WithLp.toLp 2 (twShiftL2 l c s (WithLp.fst U),
      WithLp.toLp 2 (twShiftL2 l c s (WithLp.snd U).fst,
        twShiftL2 l c s (WithLp.snd U).snd)) := rfl

/-- Characteristic shift `twShiftJet l c s` preserves the Sobolev subspace `spaceTimeH1Submodule`
(since `(t, x) ↦ (t + s, x + c s)` has identity Jacobian). -/
theorem twShiftJet_mem_spaceTimeH1Submodule (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (s : ℝ) {U : SpaceTimeJetL2 l c} (hU : U ∈ spaceTimeH1Submodule l c) :
    twShiftJet l c s U ∈ spaceTimeH1Submodule l c := by
  rw [mem_spaceTimeH1Submodule_iff] at hU ⊢
  intro φ
  obtain ⟨ht, hx⟩ := hU (φ.shiftNeg s)
  have hval : jetValCLM l c (twShiftJet l c s U) = twShiftL2 l c s (jetValCLM l c U) := rfl
  have hdt : jetDerivTCLM l c (twShiftJet l c s U) = twShiftL2 l c s (jetDerivTCLM l c U) := rfl
  have hdx : jetDerivXCLM l c (twShiftJet l c s U) = twShiftL2 l c s (jetDerivXCLM l c U) := rfl
  rw [hval, hdt, hdx]
  constructor
  · rw [← φ.twShiftL2_shiftNeg_val l c s, ← φ.twShiftL2_shiftNeg_derivT l c s,
      (twShiftL2 l c s).inner_map_map, (twShiftL2 l c s).inner_map_map]
    exact ht
  · rw [← φ.twShiftL2_shiftNeg_val l c s, ← φ.twShiftL2_shiftNeg_derivX l c s,
      (twShiftL2 l c s).inner_map_map, (twShiftL2 l c s).inner_map_map]
    exact hx

/-- The isometric $(\mathbb{R}, +)$-action `(s · u)(t, x) = u(t + s, x + c s)` on the Hilbert
Sobolev space `SpaceTimeH1 l c`. -/
noncomputable def twShiftH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ) :
    SpaceTimeH1 l c ≃ₗᵢ[ℝ] SpaceTimeH1 l c where
  toFun U := ⟨twShiftJet l c s U.1, twShiftJet_mem_spaceTimeH1Submodule l c s U.2⟩
  invFun U := ⟨twShiftJet l c (-s) U.1, twShiftJet_mem_spaceTimeH1Submodule l c (-s) U.2⟩
  map_add' U V := Subtype.ext ((twShiftJet l c s).map_add U.1 V.1)
  map_smul' r U := Subtype.ext ((twShiftJet l c s).map_smul r U.1)
  left_inv U := Subtype.ext ((twShiftJet l c s).left_inv U.1)
  right_inv U := Subtype.ext ((twShiftJet l c s).right_inv U.1)
  norm_map' U := (twShiftJet l c s).norm_map U.1

theorem twShiftH1_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ)
    (U : SpaceTimeH1 l c) :
    (twShiftH1 l c s U : SpaceTimeJetL2 l c) = twShiftJet l c s U.1 := rfl

/-- Closed Hilbert subspace of travelling waves in `SpaceTimeH1 l c`. -/
noncomputable def twFixedSubspaceH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    Submodule ℝ (SpaceTimeH1 l c) :=
  TauCeti.isometricFixedSubspace (twShiftH1 l c)

theorem twFixedSubspaceH1_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    twFixedSubspaceH1 l c = TauCeti.isometricFixedSubspace (twShiftH1 l c) := rfl

@[simp, grind =]
theorem mem_twFixedSubspaceH1_iff (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    {U : SpaceTimeH1 l c} :
    U ∈ twFixedSubspaceH1 l c ↔ ∀ s : ℝ, twShiftH1 l c s U = U := Iff.rfl

/-- Continuous linear inclusion of the value component `SpaceTimeH1 l c →L[ℝ] L^2(X_c)`. -/
noncomputable def h1ValCLM (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    SpaceTimeH1 l c →L[ℝ] Lp ℝ 2 (spaceTimeHaar l c) :=
  (jetValCLM l c).comp (spaceTimeH1Submodule l c).subtypeL

theorem h1ValCLM_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (U : SpaceTimeH1 l c) :
    h1ValCLM l c U = jetValCLM l c U.1 := rfl

theorem h1ValCLM_twShiftH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] (s : ℝ)
    (U : SpaceTimeH1 l c) :
    h1ValCLM l c (twShiftH1 l c s U) = twShiftL2 l c s (h1ValCLM l c U) := rfl

/-- Shifted-difference discrete action `S(u)` on the Sobolev space `SpaceTimeH1 l c`. -/
noncomputable def shiftedActionH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx : ℝ) (U : SpaceTimeH1 l c) : ℝ :=
  shiftedActionL2 l c L_d dt dx (h1ValCLM l c U)

theorem shiftedActionH1_def (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx : ℝ) (U : SpaceTimeH1 l c) :
    shiftedActionH1 l c L_d dt dx U = shiftedActionL2 l c L_d dt dx (h1ValCLM l c U) := rfl

/-- **Shift Invariance of `shiftedActionH1`.** For every discrete Lagrangian `L_d` and shift
`s : ℝ`, `shiftedActionH1` is invariant under `twShiftH1 l c s`. -/
theorem shiftedActionH1_twShiftH1 (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx s : ℝ) (U : SpaceTimeH1 l c) :
    shiftedActionH1 l c L_d dt dx (twShiftH1 l c s U) = shiftedActionH1 l c L_d dt dx U := by
  rw [shiftedActionH1_def, shiftedActionH1_def, h1ValCLM_twShiftH1, shiftedActionL2_twShiftL2]

/-- **Palais's Principle of Symmetric Criticality on `H^1(X_c, ℝ)`.** At any travelling-wave
point `U ∈ twFixedSubspaceH1 l c` where `shiftedActionH1 l c L_d dt dx` has Fréchet derivative
`f'`, `f' = 0` on `SpaceTimeH1 l c` iff `f'` vanishes on `twFixedSubspaceH1 l c`. -/
theorem palais_symmetricCriticality_shiftedActionH1 (l c : ℝ) [Fact (0 < l / |c|)]
    [Fact (0 < l)] (L_d : ℝ × ℝ × ℝ → ℝ) (dt dx : ℝ) {U : SpaceTimeH1 l c}
    {f' : SpaceTimeH1 l c →L[ℝ] ℝ}
    (hU : U ∈ twFixedSubspaceH1 l c)
    (hf' : HasFDerivAt (shiftedActionH1 l c L_d dt dx) f' U) :
    f' = 0 ↔ f'.comp (twFixedSubspaceH1 l c).subtypeL = 0 :=
  TauCeti.palais_symmetricCriticality
    (fun s V ↦ shiftedActionH1_twShiftH1 l c L_d dt dx s V) hU hf'

/-- **Global Fréchet Differentiability of `shiftedActionH1` for the Quadratic Wave Lagrangian.** -/
theorem hasFDerivAt_shiftedActionH1_waveQuad (l c dt dx : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)]
    (U : SpaceTimeH1 l c) :
    HasFDerivAt (shiftedActionH1 l c (waveQuadLagrangian dt dx) dt dx)
      ((waveQuadActionFDeriv l c dt dx (h1ValCLM l c U)).comp (h1ValCLM l c)) U :=
  (hasFDerivAt_shiftedActionL2_waveQuad l c dt dx (h1ValCLM l c U)).comp U
    (h1ValCLM l c).hasFDerivAt

/-! #### Integration by Parts on `SpaceTimeTorus` and Smooth Harmonic Sobolev Witnesses -/

private lemma integral_torus_derivT_eq_zero {l c : ℝ} [hT : Fact (0 < l / |c|)]
    [hl : Fact (0 < l)] {h dt_h : ℝ × ℝ → ℝ}
    (h1 : ∀ t x, h (t + l / |c|, x) = h (t, x))
    (hd1 : ∀ t x, dt_h (t + l / |c|, x) = dt_h (t, x))
    (hd2 : ∀ t x, dt_h (t, x + l) = dt_h (t, x))
    (hcont : Continuous dt_h) (hderiv : ∀ t x, HasDerivAt (fun s ↦ h (s, x)) (dt_h (t, x)) t) :
    ∫ p : SpaceTimeTorus l c, liftTorusFun l c dt_h hd1 hd2 p ∂spaceTimeHaar l c = 0 := by
  let G : SpaceTimeTorus l c → ℝ := liftTorusFun l c dt_h hd1 hd2
  have hG_cont : Continuous G := continuous_liftTorusFun hd1 hd2 hcont
  have hG_int : Integrable G (spaceTimeHaar l c) :=
    hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [spaceTimeHaar, MeasureTheory.integral_prod_symm G hG_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  rw [Pi.zero_apply]
  induction x₀ using QuotientAddGroup.induction_on with | H x₀ =>
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (l / |c|) 0]
  have hsub : ∫ s in (0 : ℝ)..0 + l / |c|, dt_h (s, x₀) = h (0 + l / |c|, x₀) - h (0, x₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s x₀)
      ((hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hsub' : ∫ s in (0 : ℝ)..0 + l / |c|, G (↑s, ↑x₀) = h (0 + l / |c|, x₀) - h (0, x₀) := by
    simpa [G] using hsub
  rw [hsub', h1 0 x₀, sub_self, smul_zero]

private lemma integral_torus_derivX_eq_zero {l c : ℝ} [Fact (0 < l / |c|)]
    [hl : Fact (0 < l)] {h dx_h : ℝ × ℝ → ℝ}
    (h2 : ∀ t x, h (t, x + l) = h (t, x))
    (hd1 : ∀ t x, dx_h (t + l / |c|, x) = dx_h (t, x))
    (hd2 : ∀ t x, dx_h (t, x + l) = dx_h (t, x))
    (hcont : Continuous dx_h) (hderiv : ∀ t x, HasDerivAt (fun y ↦ h (t, y)) (dx_h (t, x)) x) :
    ∫ p : SpaceTimeTorus l c, liftTorusFun l c dx_h hd1 hd2 p ∂spaceTimeHaar l c = 0 := by
  let G : SpaceTimeTorus l c → ℝ := liftTorusFun l c dx_h hd1 hd2
  have hG_cont : Continuous G := continuous_liftTorusFun hd1 hd2 hcont
  have hG_int : Integrable G (spaceTimeHaar l c) :=
    hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [spaceTimeHaar, MeasureTheory.integral_prod G hG_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t₀ ↦ ?_)
  dsimp only
  rw [Pi.zero_apply]
  induction t₀ using QuotientAddGroup.induction_on with | H t₀ =>
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage l 0]
  have hsub : ∫ y in (0 : ℝ)..0 + l, dx_h (t₀, y) = h (t₀, 0 + l) - h (t₀, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv t₀ y)
      ((hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hsub' : ∫ y in (0 : ℝ)..0 + l, G (↑t₀, ↑y) = h (t₀, 0 + l) - h (t₀, 0) := by
    simpa [G] using hsub
  rw [hsub', h2 t₀ 0, sub_self, smul_zero]

private lemma harmonicMode_hasDerivAt (l : ℝ) (n : ℤ) (α β ξ : ℝ) :
    HasDerivAt (harmonicMode l n α β)
      (harmonicMode l n (-(2 * Real.pi * (n : ℝ) / l * β))
        (2 * Real.pi * (n : ℝ) / l * α) ξ) ξ := by
  set κ : ℝ := 2 * Real.pi * (n : ℝ) / l
  have hlin : HasDerivAt (fun y : ℝ ↦ κ * y) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have hsin : HasDerivAt (fun y : ℝ ↦ α * Real.sin (κ * y)) (α * (Real.cos (κ * ξ) * κ)) ξ :=
    ((Real.hasDerivAt_sin (κ * ξ)).comp ξ hlin).const_mul α
  have hcos : HasDerivAt (fun y : ℝ ↦ β * Real.cos (κ * y))
      (β * (-(Real.sin (κ * ξ)) * κ)) ξ :=
    ((Real.hasDerivAt_cos (κ * ξ)).comp ξ hlin).const_mul β
  exact (hsin.add hcos).congr_deriv (by rw [harmonicMode_def]; ring)

/-- Harmonic travelling waves with their explicit partial-derivative companions satisfy the weak
integration-by-parts conditions for `spaceTimeH1Submodule l c`. -/
theorem harmonicWave_mem_spaceTimeH1Submodule (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) :
    let κ : ℝ := 2 * Real.pi * (n : ℝ) / l
    let u0 := harmonicWaveTorusL2 l c hc n α β
    let ut := harmonicWaveTorusL2 l c hc n (c * κ * β) (-c * κ * α)
    let ux := harmonicWaveTorusL2 l c hc n (-κ * β) (κ * α)
    (WithLp.toLp 2 (u0, WithLp.toLp 2 (ut, ux)) : SpaceTimeJetL2 l c) ∈
      spaceTimeH1Submodule l c := by
  intro κ u0 ut ux
  rw [mem_spaceTimeH1Submodule_iff]
  intro φ
  let g0 : SpaceTimeTorus l c → ℝ :=
    liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β)
  let gt : SpaceTimeTorus l c → ℝ :=
    liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n (c * κ * β) (-c * κ * α))
  let gx : SpaceTimeTorus l c → ℝ :=
    liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n (-κ * β) (κ * α))
  let φ0 : SpaceTimeTorus l c → ℝ := liftTorusFun l c φ.toFun φ.periodic_fst φ.periodic_snd
  let φt : SpaceTimeTorus l c → ℝ :=
    liftTorusFun l c φ.derivT φ.periodic_fst_derivT φ.periodic_snd_derivT
  let φx : SpaceTimeTorus l c → ℝ :=
    liftTorusFun l c φ.derivX φ.periodic_fst_derivX φ.periodic_snd_derivX
  have hu0_ae : (u0 : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] g0 :=
    coeFn_harmonicWaveTorusL2 l c hc n α β
  have hut_ae : (ut : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] gt :=
    coeFn_harmonicWaveTorusL2 l c hc n (c * κ * β) (-c * κ * α)
  have hux_ae : (ux : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] gx :=
    coeFn_harmonicWaveTorusL2 l c hc n (-κ * β) (κ * α)
  have hφ0_ae : (φ.valL2 l c : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] φ0 :=
    φ.coeFn_valL2 l c
  have hφt_ae : (φ.derivTL2 l c : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] φt :=
    φ.coeFn_derivTL2 l c
  have hφx_ae : (φ.derivXL2 l c : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c] φx :=
    φ.coeFn_derivXL2 l c
  have hper_wave : ∀ (a b t x : ℝ),
      harmonicMode l n a b (x - c * (t + l / |c|)) = harmonicMode l n a b (x - c * t) := by
    intro a b t x
    have hmul : ∃ m : ℤ, x - c * (t + l / |c|) = (x - c * t) + (m : ℝ) * l := by
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · refine ⟨1, ?_⟩; rw [abs_of_neg hcneg]; field_simp [hcneg.ne]; ring
      · refine ⟨-1, ?_⟩; rw [abs_of_pos hcpos]; field_simp [hcpos.ne']; ring
    obtain ⟨m, hm⟩ := hmul
    rw [hm]
    exact (periodic_harmonicMode hl.out.ne' n a b).int_mul m (x - c * t)
  have hper_wave_x : ∀ (a b t x : ℝ),
      harmonicMode l n a b ((x + l) - c * t) = harmonicMode l n a b (x - c * t) := fun a b t x ↦ by
    rw [show x + l - c * t = (x - c * t) + l by ring]
    exact periodic_harmonicMode hl.out.ne' n a b _
  let h : ℝ × ℝ → ℝ := fun p ↦ harmonicMode l n α β (p.2 - c * p.1) * φ.toFun p
  have hh1 : ∀ t x, h (t + l / |c|, x) = h (t, x) := fun t x ↦ by
    simp only [h, hper_wave, φ.periodic_fst]
  have hh2 : ∀ t x, h (t, x + l) = h (t, x) := fun t x ↦ by
    simp only [h, hper_wave_x, φ.periodic_snd]
  let dt_h : ℝ × ℝ → ℝ := fun p ↦
    harmonicMode l n (c * κ * β) (-c * κ * α) (p.2 - c * p.1) * φ.toFun p +
      harmonicMode l n α β (p.2 - c * p.1) * φ.derivT p
  have hdt1 : ∀ t x, dt_h (t + l / |c|, x) = dt_h (t, x) := fun t x ↦ by
    simp only [dt_h, hper_wave, φ.periodic_fst, φ.periodic_fst_derivT]
  have hdt2 : ∀ t x, dt_h (t, x + l) = dt_h (t, x) := fun t x ↦ by
    simp only [dt_h, hper_wave_x, φ.periodic_snd, φ.periodic_snd_derivT]
  let dx_h : ℝ × ℝ → ℝ := fun p ↦
    harmonicMode l n (-κ * β) (κ * α) (p.2 - c * p.1) * φ.toFun p +
      harmonicMode l n α β (p.2 - c * p.1) * φ.derivX p
  have hdx1 : ∀ t x, dx_h (t + l / |c|, x) = dx_h (t, x) := fun t x ↦ by
    simp only [dx_h, hper_wave, φ.periodic_fst, φ.periodic_fst_derivX]
  have hdx2 : ∀ t x, dx_h (t, x + l) = dx_h (t, x) := fun t x ↦ by
    simp only [dx_h, hper_wave_x, φ.periodic_snd, φ.periodic_snd_derivX]
  have hdt_deriv : ∀ t x, HasDerivAt (fun s ↦ h (s, x)) (dt_h (t, x)) t := fun t x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hu_d : HasDerivAt (fun s ↦ harmonicMode l n α β (x - c * s))
        (harmonicMode l n (c * κ * β) (-c * κ * α) (x - c * t)) t := by
      refine ((harmonicMode_hasDerivAt l n α β (x - c * t)).comp t hlin).congr_deriv ?_
      simp only [harmonicMode_def]; ring
    have hφ_d : HasDerivAt (fun s ↦ φ.toFun (s, x)) (φ.derivT (t, x)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t hp
    exact (hu_d.mul hφ_d).congr_deriv (by simp only [dt_h])
  have hdx_deriv : ∀ t x, HasDerivAt (fun y ↦ h (t, y)) (dx_h (t, x)) x := fun t x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x :=
      ((hasDerivAt_id x).sub_const (c * t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hu_d : HasDerivAt (fun y ↦ harmonicMode l n α β (y - c * t))
        (harmonicMode l n (-κ * β) (κ * α) (x - c * t)) x := by
      refine ((harmonicMode_hasDerivAt l n α β (x - c * t)).comp x hlin).congr_deriv ?_
      simp only [harmonicMode_def]; ring
    have hφ_d : HasDerivAt (fun y ↦ φ.toFun (t, y)) (φ.derivX (t, x)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((φ.contDiff.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt x hp
    exact (hu_d.mul hφ_d).congr_deriv (by simp only [dx_h])
  have hcont_dt : Continuous dt_h := by
    have hφc := φ.contDiff.continuous
    have hφtc : Continuous φ.derivT :=
      (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    change Continuous fun p : ℝ × ℝ ↦
      harmonicMode l n (c * κ * β) (-c * κ * α) (p.2 - c * p.1) * φ.toFun p +
        harmonicMode l n α β (p.2 - c * p.1) * φ.derivT p
    simp_rw [harmonicMode_def]
    fun_prop
  have hcont_dx : Continuous dx_h := by
    have hφc := φ.contDiff.continuous
    have hφxc : Continuous φ.derivX :=
      (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    change Continuous fun p : ℝ × ℝ ↦
      harmonicMode l n (-κ * β) (κ * α) (p.2 - c * p.1) * φ.toFun p +
        harmonicMode l n α β (p.2 - c * p.1) * φ.derivX p
    simp_rw [harmonicMode_def]
    fun_prop
  have hint_t0 := integral_torus_derivT_eq_zero hh1 hdt1 hdt2 hcont_dt hdt_deriv
  have hint_x0 := integral_torus_derivX_eq_zero hh2 hdx1 hdx2 hcont_dx hdx_deriv
  have heq_t : ∫ p, liftTorusFun l c dt_h hdt1 hdt2 p ∂spaceTimeHaar l c =
      ⟪u0, φ.derivTL2 l c⟫_ℝ + ⟪ut, φ.valL2 l c⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
      (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hu0_ae, hut_ae, hφ0_ae, hφt_ae] with ⟨t, x⟩ h1 h2 h3 h4
    induction t using QuotientAddGroup.induction_on with | H t =>
    induction x using QuotientAddGroup.induction_on with | H x =>
      have h1' : u0 (↑t, ↑x) = g0 (↑t, ↑x) := h1
      have h2' : ut (↑t, ↑x) = gt (↑t, ↑x) := h2
      have h3' : (φ.valL2 l c) (↑t, ↑x) = φ0 (↑t, ↑x) := h3
      have h4' : (φ.derivTL2 l c) (↑t, ↑x) = φt (↑t, ↑x) := h4
      simp only [RCLike.inner_apply, conj_trivial, h1', h2', h3', h4']
      change dt_h (t, x) = φ.derivT (t, x) * harmonicMode l n α β (x - c * t) +
        φ.toFun (t, x) * harmonicMode l n (c * κ * β) (-c * κ * α) (x - c * t)
      simp only [dt_h]; ring
  have heq_x : ∫ p, liftTorusFun l c dx_h hdx1 hdx2 p ∂spaceTimeHaar l c =
      ⟪u0, φ.derivXL2 l c⟫_ℝ + ⟪ux, φ.valL2 l c⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
      (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hu0_ae, hux_ae, hφ0_ae, hφx_ae] with ⟨t, x⟩ h1 h2 h3 h4
    induction t using QuotientAddGroup.induction_on with | H t =>
    induction x using QuotientAddGroup.induction_on with | H x =>
      have h1' : u0 (↑t, ↑x) = g0 (↑t, ↑x) := h1
      have h2' : ux (↑t, ↑x) = gx (↑t, ↑x) := h2
      have h3' : (φ.valL2 l c) (↑t, ↑x) = φ0 (↑t, ↑x) := h3
      have h4' : (φ.derivXL2 l c) (↑t, ↑x) = φx (↑t, ↑x) := h4
      simp only [RCLike.inner_apply, conj_trivial, h1', h2', h3', h4']
      change dx_h (t, x) = φ.derivX (t, x) * harmonicMode l n α β (x - c * t) +
        φ.toFun (t, x) * harmonicMode l n (-κ * β) (κ * α) (x - c * t)
      simp only [dx_h]; ring
  exact ⟨heq_t.symm.trans hint_t0, heq_x.symm.trans hint_x0⟩

/-- Harmonic travelling wave `(t, x) ↦ harmonicMode l n α β (x - c t)` embedded with its exact
weak space-time partial derivatives `(u_t, u_x)` in the periodic Sobolev space
`SpaceTimeH1 l c`. -/
noncomputable def harmonicWaveTorusH1 (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) : SpaceTimeH1 l c :=
  let κ : ℝ := 2 * Real.pi * (n : ℝ) / l
  ⟨WithLp.toLp 2 (harmonicWaveTorusL2 l c hc n α β,
      WithLp.toLp 2 (harmonicWaveTorusL2 l c hc n (c * κ * β) (-c * κ * α),
        harmonicWaveTorusL2 l c hc n (-κ * β) (κ * α))),
    harmonicWave_mem_spaceTimeH1Submodule l c hc n α β⟩

/-- The `L^2` value component of `harmonicWaveTorusH1` equals `harmonicWaveTorusL2`. -/
theorem h1ValCLM_harmonicWaveTorusH1 (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) :
    h1ValCLM l c (harmonicWaveTorusH1 l c hc n α β) = harmonicWaveTorusL2 l c hc n α β := rfl

/-- Every harmonic travelling wave `harmonicWaveTorusH1 l c hc n α β` lies in
`twFixedSubspaceH1 l c`. -/
theorem harmonicWaveTorusH1_mem_twFixedSubspaceH1 (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ) :
    harmonicWaveTorusH1 l c hc n α β ∈ twFixedSubspaceH1 l c := fun s ↦ by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact harmonicWaveTorusL2_mem_twFixedSubspace l c hc n α β s
  · apply WithLp.ofLp_injective 2
    exact Prod.ext
      (harmonicWaveTorusL2_mem_twFixedSubspace l c hc _ _ _ s)
      (harmonicWaveTorusL2_mem_twFixedSubspace l c hc _ _ _ s)

/-- Non-trivial harmonic waves are nonzero elements of `SpaceTimeH1 l c`. -/
theorem harmonicWaveTorusH1_ne_zero (l c : ℝ) (hc : c ≠ 0) [hl : Fact (0 < l)]
    [Fact (0 < l / |c|)] {n : ℤ} {α β : ℝ}
    (hnt : (n ≠ 0 ∧ (α ≠ 0 ∨ β ≠ 0)) ∨ (n = 0 ∧ β ≠ 0)) :
    harmonicWaveTorusH1 l c hc n α β ≠ 0 := by
  intro hzero
  have hval : harmonicWaveTorusL2 l c hc n α β = 0 := by
    simpa [h1ValCLM_harmonicWaveTorusH1] using congrArg (h1ValCLM l c) hzero
  have hcoe_zero : (harmonicWaveTorusL2 l c hc n α β : SpaceTimeTorus l c → ℝ) =ᵐ[spaceTimeHaar l c]
      fun _ ↦ (0 : ℝ) := by
    rw [hval]
    filter_upwards [Lp.coeFn_zero ℝ 2 (spaceTimeHaar l c)] with p hp
    exact hp
  have hae :
      liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β) =ᵐ[spaceTimeHaar l c]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [coeFn_harmonicWaveTorusL2 l c hc n α β, hcoe_zero] with p hp1 hp2
    exact hp1.symm.trans hp2
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : ℝ, harmonicMode l n α β ξ₀ ≠ 0 := by
    rcases hnt with ⟨hn, hα | hβ⟩ | ⟨rfl, hβ⟩
    · refine ⟨l / (4 * (n : ℝ)), ?_⟩
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp only [harmonicMode_def, show (2 * Real.pi * (n : ℝ) / l) * (l / (4 * (n : ℝ))) =
        Real.pi / 2 by field_simp [hl.out.ne', hnR]; ring, Real.sin_pi_div_two,
        Real.cos_pi_div_two, mul_one, mul_zero, add_zero]
      exact hα
    · exact ⟨0, by simp [harmonicMode_def, hβ]⟩
    · exact ⟨0, by simp [harmonicMode_def, hβ]⟩
  have hcont : Continuous
      (liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β)) :=
    continuous_liftedTravellingWave l c hc _ (continuous_harmonicMode l n α β)
  have hopen : Measure.IsOpenPosMeasure (spaceTimeHaar l c) := by
    unfold spaceTimeHaar
    infer_instance
  have hzero_all :
      liftedTravellingWave l c hc (periodic_harmonicMode hl.out.ne' n α β) = fun _ ↦ (0 : ℝ) :=
    Measure.eq_of_ae_eq hae hcont continuous_const
  have hcontra := congrFun hzero_all (((0 : ℝ) : AddCircle (l / |c|)), (ξ₀ : AddCircle l))
  simp only [liftedTravellingWave_mk, mul_zero, sub_zero] at hcontra
  exact hξ₀ hcontra

/-- **Palais Criticality of Harmonic Travelling Waves in `H^1(X_c, ℝ)`.** When `c ≠ 0` solves the
discrete wave dispersion relation for mode `n`, `harmonicWaveTorusH1 l c hc n α β` is a critical
point of `shiftedActionH1 l c (waveQuadLagrangian dt dx) dt dx` on the full Sobolev space
`SpaceTimeH1 l c` (and equivalently on `twFixedSubspaceH1 l c` by Palais's symmetric criticality).
-/
theorem harmonicWaveTorusH1_critical_of_dispersion (l c dt dx : ℝ) (hc : c ≠ 0)
    [hl : Fact (0 < l)] [Fact (0 < l / |c|)] (n : ℤ) (α β : ℝ)
    (hdisp : waveDispersionFactor l dt dx c n = 0) :
    HasFDerivAt (shiftedActionH1 l c (waveQuadLagrangian dt dx) dt dx)
        (0 : SpaceTimeH1 l c →L[ℝ] ℝ) (harmonicWaveTorusH1 l c hc n α β) ∧
      ((0 : SpaceTimeH1 l c →L[ℝ] ℝ).comp (twFixedSubspaceH1 l c).subtypeL = 0) := by
  have hfd := hasFDerivAt_shiftedActionH1_waveQuad l c dt dx (harmonicWaveTorusH1 l c hc n α β)
  rw [h1ValCLM_harmonicWaveTorusH1,
    harmonicWaveTorusL2_critical_of_dispersion l c dt dx hc n α β hdisp,
    ContinuousLinearMap.zero_comp] at hfd
  exact ⟨hfd, ContinuousLinearMap.zero_comp _⟩

/-- **Non-Triviality of the Weak-Derivative Sobolev Constraint.** The constant-jet triple
`(0, (1, 0))` in `SpaceTimeJetL2 l c` does not belong to `spaceTimeH1Submodule l c`, showing that
`spaceTimeH1Submodule l c` is a strict Sobolev subspace of `SpaceTimeJetL2 l c`. -/
theorem not_mem_spaceTimeH1Submodule_constDeriv (l c : ℝ) [Fact (0 < l / |c|)] [Fact (0 < l)] :
    (WithLp.toLp 2 ((0 : Lp ℝ 2 (spaceTimeHaar l c)),
      WithLp.toLp 2 (Lp.const 2 (spaceTimeHaar l c) (1 : ℝ),
        (0 : Lp ℝ 2 (spaceTimeHaar l c)))) : SpaceTimeJetL2 l c) ∉
      spaceTimeH1Submodule l c := by
  let φ₁ : TorusTestFun l c :=
    { toFun := fun _ ↦ 1
      contDiff := contDiff_const
      periodic_fst := fun _ _ ↦ rfl
      periodic_snd := fun _ _ ↦ rfl }
  intro hmem
  rw [mem_spaceTimeH1Submodule_iff] at hmem
  have h0 := (hmem φ₁).1
  have hval_eq : φ₁.valL2 l c = Lp.const 2 (spaceTimeHaar l c) (1 : ℝ) := Lp.ext <| by
    filter_upwards [φ₁.coeFn_valL2 l c, Lp.coeFn_const 2 (spaceTimeHaar l c) (1 : ℝ)]
      with ⟨t, x⟩ hp1 hp2
    induction t using QuotientAddGroup.induction_on with | H t =>
    induction x using QuotientAddGroup.induction_on with | H x =>
      exact hp1.trans hp2.symm
  have hinner1 : ⟪Lp.const 2 (spaceTimeHaar l c) (1 : ℝ),
      Lp.const 2 (spaceTimeHaar l c) (1 : ℝ)⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hae : (fun p : SpaceTimeTorus l c ↦
        ⟪(Lp.const 2 (spaceTimeHaar l c) (1 : ℝ)) p,
          (Lp.const 2 (spaceTimeHaar l c) (1 : ℝ)) p⟫_ℝ) =ᵐ[spaceTimeHaar l c]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (spaceTimeHaar l c) (1 : ℝ)] with p hp
      have hp' : (Lp.const 2 (spaceTimeHaar l c) (1 : ℝ)) p = 1 := hp
      rw [hp']
      simp
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def,
      measure_univ, ENNReal.toReal_one]
  have hzero_val : jetValCLM l c (WithLp.toLp 2 ((0 : Lp ℝ 2 (spaceTimeHaar l c)),
      WithLp.toLp 2 (Lp.const 2 (spaceTimeHaar l c) (1 : ℝ),
        (0 : Lp ℝ 2 (spaceTimeHaar l c))))) = 0 := rfl
  have hdt_val : jetDerivTCLM l c (WithLp.toLp 2 ((0 : Lp ℝ 2 (spaceTimeHaar l c)),
      WithLp.toLp 2 (Lp.const 2 (spaceTimeHaar l c) (1 : ℝ),
        (0 : Lp ℝ 2 (spaceTimeHaar l c))))) = Lp.const 2 (spaceTimeHaar l c) (1 : ℝ) := rfl
  rw [hzero_val, hdt_val, hval_eq, inner_zero_left, zero_add, hinner1] at h0
  exact one_ne_zero h0

/-- **Joint Intended-Domain Palais `H^1(X_c, ℝ)` Witness at Reference Mesh Parameters.** For
`l = 1`, `dx = 1/20`, `dt = 1/40`, there exists `c > 0` (`hc : c ≠ 0`) and a nonzero harmonic wave
`U : SpaceTimeH1 1 c` belonging to `twFixedSubspaceH1 1 c` at which
`shiftedActionH1 1 c (waveQuadLagrangian (1/40) (1/20)) (1/40) (1/20)` has zero Fréchet
derivative on both `SpaceTimeH1 1 c` and `twFixedSubspaceH1 1 c`. -/
theorem exists_palais_H1_wave_witness :
    ∃ (c : ℝ) (_ : Fact (0 < (1 : ℝ))) (_ : Fact (0 < 1 / |c|)) (U : SpaceTimeH1 1 c),
      c ≠ 0 ∧
      U ≠ 0 ∧
      U ∈ twFixedSubspaceH1 1 c ∧
      HasFDerivAt (shiftedActionH1 1 c (waveQuadLagrangian (1 / 40) (1 / 20)) (1 / 40) (1 / 20))
        (0 : SpaceTimeH1 1 c →L[ℝ] ℝ) U ∧
      (∀ f' : SpaceTimeH1 1 c →L[ℝ] ℝ,
        HasFDerivAt (shiftedActionH1 1 c (waveQuadLagrangian (1 / 40) (1 / 20)) (1 / 40) (1 / 20))
          f' U →
        (f' = 0 ↔ f'.comp (twFixedSubspaceH1 1 c).subtypeL = 0)) := by
  obtain ⟨c, hcpos, hdisp⟩ := exists_experiment_waveSpeed
  have hfact1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hfactc : Fact (0 < 1 / |c|) := ⟨div_pos one_pos (abs_pos.mpr hcpos.ne')⟩
  have hdisp' : waveDispersionFactor 1 (1 / 40) (1 / 20) c 1 = 0 :=
    (waveDispersionFactor_eq_zero_iff (l := 1) (c := c) (by norm_num) (by norm_num) 1).mpr hdisp
  let U : SpaceTimeH1 1 c := harmonicWaveTorusH1 1 c hcpos.ne' 1 1 0
  refine ⟨c, hfact1, hfactc, U, hcpos.ne',
    harmonicWaveTorusH1_ne_zero 1 c hcpos.ne' (Or.inl ⟨by decide, Or.inl one_ne_zero⟩),
    harmonicWaveTorusH1_mem_twFixedSubspaceH1 1 c hcpos.ne' 1 1 0,
    (harmonicWaveTorusH1_critical_of_dispersion 1 c (1 / 40) (1 / 20) hcpos.ne' 1 1 0 hdisp').1,
    fun f' hf' ↦ palais_symmetricCriticality_shiftedActionH1 1 c
      (waveQuadLagrangian (1 / 40) (1 / 20)) (1 / 40) (1 / 20)
      (harmonicWaveTorusH1_mem_twFixedSubspaceH1 1 c hcpos.ne' 1 1 0) hf'⟩

end SobolevH1

end Papers.arxiv_2302_08232
