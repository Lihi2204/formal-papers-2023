module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v2), https://arxiv.org/abs/2307.06170v2, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Cantilever

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Damped Variable-Rigidity Euler--Bernoulli Beam with Boundary Springs and Dampers: Definitions

This module defines the Sobolev spatial traces, variable-rigidity bending-moment operator, Bochner
continuous time-trace API, energy/dissipation/auxiliary/Lyapunov functionals, decay constants,
regular weak solution predicate, and separable smooth trajectory constructors for the damped
Euler--Bernoulli beam model of Baysal, Hasanov, and Kawano (`arXiv:2307.06170v2`).

## Main declarations

* `beamRightValueL`, `beamRightDerivL`, `beamBendingMoment`,
  `beamRightValueL_beamBendingMoment`: right-endpoint spatial trace continuous linear maps
  and variable-rigidity bending-moment operator `w ↦ r w''`.
* `bochnerIntervalTrace`, `bochnerIntervalTrace_ae_eq`,
  `bochnerIntervalTrace_eq_iff`, `bochnerIntervalTrace_sub_eq_integral`,
  `absolutelyContinuousOnInterval_bochnerIntervalTrace`,
  `ae_hasDerivAt_bochnerIntervalTrace`, `bochnerIntervalTrace_add`,
  `bochnerIntervalTrace_smul`, `bochnerIntervalTrace_sub`,
  `bochnerIntervalTrace_compLp`, `memLp_top_of_hasWeakLineDerivOn`,
  `norm_toLp_memLp_top_of_hasWeakLineDerivOn`: Bochner continuous representative on
  `[0, T]` and isometric `L^∞(0, T; X)` embedding.
* `beamDispTrace`, `beamVelTrace`, `beamTipDisp`, `beamTipRot`,
  `beamTipVel`, `beamTipAngVel`, `beamTipVel_ae_eq`,
  `beamTipAngVel_ae_eq`: displacement/velocity traces and boundary tip curves at `x = ℓ`.
* `beamStateEnergy`, `beamTotalEnergy`, `viscousDissipation`,
  `rotationalDissipation`, `translationalDissipation`, `beamAuxState`,
  `beamAuxFunctional`, `beamBetaZero`, `beamBetaOne`,
  `beamBetaOneCantilever`, `beamLyapunovFunctional`, `beamDecayFactor`,
  `beamDecayRate`: energy, dissipation, auxiliary, and Lyapunov functionals and constants.
* `IsRegularWeakSolution`, `isRegularWeakSolution_iff`: regular weak solution
  predicate for the damped variable-rigidity Euler--Bernoulli beam problem.
* `separableBeamU`, `separableBeamUt`, `separableBeamUtt`: separable
  Bochner `L^2` trajectory constructors and exact trace evaluations.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * System `(1)` and regularity (`ll. 77-84, 106`): `beamRightValueL`, `beamRightDerivL`,
    `beamBendingMoment`, `beamDispTrace`, `beamVelTrace`,
    `beamTipDisp`, `beamTipRot`, `beamTipVel`, `beamTipAngVel`,
    `IsRegularWeakSolution`.
  * Eqs. `(4)`–`(5)` (`ll. 115-125`): `beamStateEnergy`, `beamTotalEnergy`.
  * Eq. `(10)` (`ll. 180-185`): `viscousDissipation`, `rotationalDissipation`,
    `translationalDissipation`.
  * Eq. `(11)` (`ll. 199-202`): `beamAuxState`, `beamAuxFunctional`.
  * Eqs. `(14)`, `(20a)` (`ll. 238-244, 386-395`): `beamBetaZero`, `beamBetaOne`,
    `beamBetaOneCantilever`.
  * Eqs. `(19)`–`(20)` (`ll. 308-318`): `beamLyapunovFunctional`, `beamDecayFactor`,
    `beamDecayRate`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2307_06170

/-! ### Section 1: Right-endpoint spatial trace CLMs and variable-rigidity bending moment -/

section SpatialTraces
variable {ℓ : ℝ} (hℓ : 0 < ℓ)

/-- Right-endpoint value trace `w ↦ w(ℓ)` as a continuous linear functional on `W^{2,2}(0, ℓ)`. -/
def beamRightValueL : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨ℓ, right_mem_Icc.2 hℓ.le⟩ : Icc 0 ℓ)).comp
    ((W1p.intervalRepresentativeL (p := 2) hℓ).comp (Wkp.firstOrderL 1))

theorem beamRightValueL_def :
    beamRightValueL hℓ =
      (ContinuousMap.evalCLM ℝ (⟨ℓ, right_mem_Icc.2 hℓ.le⟩ : Icc 0 ℓ)).comp
        ((W1p.intervalRepresentativeL (p := 2) hℓ).comp (Wkp.firstOrderL 1)) := (rfl)

@[grind =]
theorem beamRightValueL_apply (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    beamRightValueL hℓ w =
      W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w) ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ := by
  rw [beamRightValueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- Right-endpoint slope trace `w ↦ w'(ℓ)` as a continuous linear functional on `W^{2,2}(0, ℓ)`. -/
def beamRightDerivL : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨ℓ, right_mem_Icc.2 hℓ.le⟩ : Icc 0 ℓ)).comp
    (Wkp.derivIntervalRepresentativeL (p := 2) hℓ)

theorem beamRightDerivL_def :
    beamRightDerivL hℓ =
      (ContinuousMap.evalCLM ℝ (⟨ℓ, right_mem_Icc.2 hℓ.le⟩ : Icc 0 ℓ)).comp
        (Wkp.derivIntervalRepresentativeL (p := 2) hℓ) := (rfl)

@[grind =]
theorem beamRightDerivL_apply (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    beamRightDerivL hℓ w = Wkp.derivIntervalRepresentativeL hℓ w ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ := (rfl)

/-- Variable-rigidity bending-moment map `w ↦ r w''` from `W^{4,2}(0, ℓ)` to `W^{2,2}(0, ℓ)`. -/
def beamBendingMoment (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4 →L[ℝ] Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 :=
  (Wkp.intervalMulTwoBL hℓ r).comp (Wkp.secondDerivW2pL 0 ℓ 2)

theorem beamBendingMoment_def (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    beamBendingMoment hℓ r = (Wkp.intervalMulTwoBL hℓ r).comp (Wkp.secondDerivW2pL 0 ℓ 2) := (rfl)

@[grind =]
theorem beamBendingMoment_apply (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) :
    beamBendingMoment hℓ r w = Wkp.intervalMulTwoBL hℓ r (Wkp.secondDerivW2pL 0 ℓ 2 w) := (rfl)

/-- Evaluating `beamRightValueL` on `beamBendingMoment hℓ r w` yields `r(ℓ) * w''(ℓ)`. -/
theorem beamRightValueL_beamBendingMoment (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) :
    beamRightValueL hℓ (beamBendingMoment hℓ r w) =
      beamRightValueL hℓ r * beamRightValueL hℓ (Wkp.secondDerivW2pL 0 ℓ 2 w) := by
  rw [beamRightValueL_apply, beamBendingMoment_apply, Wkp.lowerOrder_one_intervalMulTwoBL,
    ← Wkp.firstOrder_one r, ← Wkp.firstOrder_one (Wkp.secondDerivW2pL 0 ℓ 2 w),
    W1p.intervalRepresentativeL_intervalMulBL, ContinuousMap.mul_apply,
    Wkp.firstOrder_one, Wkp.firstOrder_one, ← beamRightValueL_apply, ← beamRightValueL_apply]

end SpatialTraces

/-! ### Section 2: Canonical Bochner continuous time-trace on `[0, T]` -/

section BochnerIntervalTrace
section GeneralBanach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

private lemma exists_bochnerIntervalTrace (hT : 0 < T) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    ∃ w : C(Icc 0 T, X), (f : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ w (projIcc 0 T hT.le t) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  obtain ⟨v, hv, hae⟩ := h.exists_continuousOn_ae_eq ((Lp.memLp f').integrable one_le_two)
  refine ⟨⟨fun t ↦ v t, hv.domRestrict⟩, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]; exact ht

/-- Canonical continuous representative in `C([0, T], X)` of `f ∈ L^2(0, T; X)` with weak first
derivative `f' ∈ L^2(0, T; X)` on `(0, T)`, defaulting to `0` otherwise. -/
def bochnerIntervalTrace (hT : 0 < T) (f f' : Lp X 2 (volume.restrict (Ioo 0 T))) : C(Icc 0 T, X) :=
  @dite _ (HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1)
    (Classical.propDecidable _) (fun h ↦ (exists_bochnerIntervalTrace hT h).choose) (fun _ ↦ 0)

/-- When `f'` is not a weak derivative of `f` on `(0, T)`, `bochnerIntervalTrace` returns `0`. -/
theorem bochnerIntervalTrace_of_not_hasWeakLineDerivOn (hT : 0 < T)
    {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : ¬ HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    bochnerIntervalTrace hT f f' = 0 := by simp only [bochnerIntervalTrace, h, ↓reduceDIte]

/-- Almost everywhere on `(0, T)`, `f` agrees with `bochnerIntervalTrace hT f f'`. -/
theorem bochnerIntervalTrace_ae_eq (hT : 0 < T) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    (f : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t) := by
  simp only [bochnerIntervalTrace, h, ↓reduceDIte]
  exact (exists_bochnerIntervalTrace hT h).choose_spec

/-- Under `HasWeakLineDerivOn`, `bochnerIntervalTrace` is the unique continuous representative. -/
theorem bochnerIntervalTrace_eq_iff (hT : 0 < T) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) (w : C(Icc 0 T, X)) :
    bochnerIntervalTrace hT f f' = w ↔
      (f : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ w (projIcc 0 T hT.le t) := by
  refine ⟨fun hEq ↦ hEq ▸ bochnerIntervalTrace_ae_eq hT h, fun hw ↦ ?_⟩
  have hae := (bochnerIntervalTrace_ae_eq hT h).symm.trans hw
  have h1 : ContinuousOn (fun t ↦ bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t)) (Icc 0 T) :=
    ((bochnerIntervalTrace hT f f').continuous.comp continuous_projIcc).continuousOn
  have h2 : ContinuousOn (fun t ↦ w (projIcc 0 T hT.le t)) (Icc 0 T) :=
    (w.continuous.comp continuous_projIcc).continuousOn
  have heq := (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (h1.mono Ioo_subset_Icc_self)
    (h2.mono Ioo_subset_Icc_self)).of_subset_closure h1 h2 Ioo_subset_Icc_self
    (closure_Ioo hT.ne).ge
  ext t; simpa only [projIcc_of_mem hT.le t.2] using heq t.2

@[simp, grind =]
theorem bochnerIntervalTrace_zero [CompleteSpace X] (hT : 0 < T) :
    bochnerIntervalTrace hT (0 : Lp X 2 (volume.restrict (Ioo 0 T))) 0 = 0 := by
  have hz : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (0 : Lp X 2 (volume.restrict (Ioo 0 T))) (0 : Lp X 2 (volume.restrict (Ioo 0 T))) 1 :=
    (hasWeakLineDerivOn_zero (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (F := X) (v := 1)).congr_ae
      (Lp.coeFn_zero X 2 _).symm |>.congr_ae_deriv (Lp.coeFn_zero X 2 _).symm
  exact (bochnerIntervalTrace_eq_iff hT hz 0).2 (Lp.coeFn_zero X 2 _)

/-- Fundamental theorem of calculus for `bochnerIntervalTrace` between points of `[0, T]`. -/
theorem bochnerIntervalTrace_sub_eq_integral (hT : 0 < T)
    {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) (s t : Icc 0 T) :
    bochnerIntervalTrace hT f f' t - bochnerIntervalTrace hT f f' s = ∫ τ in s.1..t.1, f' τ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hftc := h.integral_eq_sub ((Lp.memLp f').integrable one_le_two)
    ((bochnerIntervalTrace hT f f').continuous.comp continuous_projIcc).continuousOn
    (bochnerIntervalTrace_ae_eq hT h) s.2 t.2
  simpa only [Function.comp_apply, projIcc_of_mem hT.le s.2, projIcc_of_mem hT.le t.2] using
    hftc.symm

/-- Absolute continuity of `t ↦ bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t)` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_bochnerIntervalTrace (hT : 0 < T)
    {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ bochnerIntervalTrace hT f f' (projIcc 0 T hT.le t)) 0 T := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  exact h.absolutelyContinuousOnInterval ((Lp.memLp f').integrable one_le_two)
    ((bochnerIntervalTrace hT f f').continuous.comp continuous_projIcc).continuousOn
    (bochnerIntervalTrace_ae_eq hT h) hT.le

/-- Almost everywhere on `(0, T]`, the extended trace has classical derivative `f' t`. -/
theorem ae_hasDerivAt_bochnerIntervalTrace (hT : 0 < T) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt
      (fun τ ↦ bochnerIntervalTrace hT f f' (projIcc 0 T hT.le τ)) (f' t) t :=
  h.ae_hasDerivAt ((bochnerIntervalTrace hT f f').continuous.comp continuous_projIcc).continuousOn
    (bochnerIntervalTrace_ae_eq hT h) hT.le

/-- Weak line differentiability on `(0, T)` is preserved under `Lp` addition. -/
theorem hasWeakLineDerivOn_add_lp {f₁ f₁' f₂ f₂' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₁ f₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₂ f₂' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (↑(f₁ + f₂)) (↑(f₁' + f₂')) 1 :=
  ((h₁.add h₂).congr_ae (Lp.coeFn_add f₁ f₂).symm).congr_ae_deriv (Lp.coeFn_add f₁' f₂').symm

/-- Weak line differentiability on `(0, T)` is preserved under `Lp` scalar multiplication. -/
theorem hasWeakLineDerivOn_smul_lp (c : ℝ) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (↑(c • f)) (↑(c • f')) 1 :=
  ((h.const_smul c).congr_ae (Lp.coeFn_smul c f).symm).congr_ae_deriv (Lp.coeFn_smul c f').symm

/-- Weak line differentiability on `(0, T)` is preserved under `Lp` subtraction. -/
theorem hasWeakLineDerivOn_sub_lp {f₁ f₁' f₂ f₂' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₁ f₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₂ f₂' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (↑(f₁ - f₂)) (↑(f₁' - f₂')) 1 :=
  ((h₁.sub h₂).congr_ae (Lp.coeFn_sub f₁ f₂).symm).congr_ae_deriv (Lp.coeFn_sub f₁' f₂').symm

/-- Additivity of `bochnerIntervalTrace` under weak derivatives. -/
theorem bochnerIntervalTrace_add (hT : 0 < T) {f₁ f₁' f₂ f₂' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₁ f₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₂ f₂' 1) :
    bochnerIntervalTrace hT (f₁ + f₂) (f₁' + f₂') =
      bochnerIntervalTrace hT f₁ f₁' + bochnerIntervalTrace hT f₂ f₂' := by
  refine (bochnerIntervalTrace_eq_iff hT (hasWeakLineDerivOn_add_lp h₁ h₂) _).2 ?_
  filter_upwards [Lp.coeFn_add f₁ f₂, bochnerIntervalTrace_ae_eq hT h₁,
    bochnerIntervalTrace_ae_eq hT h₂] with t hadd ht₁ ht₂
  rw [hadd, Pi.add_apply, ht₁, ht₂, ContinuousMap.add_apply]

/-- Scalar homogeneity of `bochnerIntervalTrace` under weak derivatives. -/
theorem bochnerIntervalTrace_smul (hT : 0 < T) (c : ℝ) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    bochnerIntervalTrace hT (c • f) (c • f') = c • bochnerIntervalTrace hT f f' := by
  refine (bochnerIntervalTrace_eq_iff hT (hasWeakLineDerivOn_smul_lp c h) _).2 ?_
  filter_upwards [Lp.coeFn_smul c f, bochnerIntervalTrace_ae_eq hT h] with t hsm ht
  rw [hsm, Pi.smul_apply, ht, ContinuousMap.smul_apply]

/-- Compatibility of `bochnerIntervalTrace` with subtraction under weak derivatives. -/
theorem bochnerIntervalTrace_sub (hT : 0 < T) {f₁ f₁' f₂ f₂' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₁ f₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f₂ f₂' 1) :
    bochnerIntervalTrace hT (f₁ - f₂) (f₁' - f₂') =
      bochnerIntervalTrace hT f₁ f₁' - bochnerIntervalTrace hT f₂ f₂' := by
  refine (bochnerIntervalTrace_eq_iff hT (hasWeakLineDerivOn_sub_lp h₁ h₂) _).2 ?_
  filter_upwards [Lp.coeFn_sub f₁ f₂, bochnerIntervalTrace_ae_eq hT h₁,
    bochnerIntervalTrace_ae_eq hT h₂] with t hsub ht₁ ht₂
  rw [hsub, Pi.sub_apply, ht₁, ht₂, ContinuousMap.sub_apply]

/-- Post-composition with `L : X →L[ℝ] Y` preserves weak line differentiability on `Lp`. -/
theorem hasWeakLineDerivOn_compLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (L : X →L[ℝ] Y) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (L.compLp f) (L.compLp f') 1 :=
  ((h.clm_comp L).congr_ae (L.coeFn_compLp' f).symm).congr_ae_deriv (L.coeFn_compLp' f').symm

/-- Continuous linear maps commute with `bochnerIntervalTrace`. -/
theorem bochnerIntervalTrace_compLp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hT : 0 < T) (L : X →L[ℝ] Y) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    bochnerIntervalTrace hT (L.compLp f) (L.compLp f') =
      (⟨L, L.continuous⟩ : C(X, Y)).comp (bochnerIntervalTrace hT f f') := by
  refine (bochnerIntervalTrace_eq_iff hT (hasWeakLineDerivOn_compLp L h) _).2 ?_
  filter_upwards [L.coeFn_compLp' f, bochnerIntervalTrace_ae_eq hT h] with t hL ht
  rw [hL, ht]; rfl

/-- Pointwise evaluation of `bochnerIntervalTrace` after composing with `L : X →L[ℝ] Y`. -/
theorem bochnerIntervalTrace_compLp_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hT : 0 < T) (L : X →L[ℝ] Y) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) (t : Icc 0 T) :
    bochnerIntervalTrace hT (L.compLp f) (L.compLp f') t = L (bochnerIntervalTrace hT f f' t) := by
  rw [bochnerIntervalTrace_compLp hT L h, ContinuousMap.comp_apply, ContinuousMap.coe_mk]

/-- Any `f ∈ L^2(0, T; X)` with weak derivative `f' ∈ L^2(0, T; X)` belongs to `L^∞(0, T; X)`. -/
theorem memLp_top_of_hasWeakLineDerivOn (hT : 0 < T) {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    MemLp f ∞ (volume.restrict (Ioo 0 T)) :=
  (memLp_top_of_bound
    (((bochnerIntervalTrace hT f f').continuous.comp continuous_projIcc).aestronglyMeasurable)
    ‖bochnerIntervalTrace hT f f'‖
    (Eventually.of_forall fun t ↦ (bochnerIntervalTrace hT f f').norm_coe_le_norm
      (projIcc 0 T hT.le t))).ae_eq (bochnerIntervalTrace_ae_eq hT h).symm

/-- Isometric equality between the `L^∞(0, T; X)` norm of `f` and `‖bochnerIntervalTrace ...‖`. -/
theorem norm_toLp_memLp_top_of_hasWeakLineDerivOn (hT : 0 < T)
    {f f' : Lp X 2 (volume.restrict (Ioo 0 T))}
    (h : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ f f' 1) :
    ‖(memLp_top_of_hasWeakLineDerivOn hT h).toLp f‖ = ‖bochnerIntervalTrace hT f f'‖ := by
  set F_top := (memLp_top_of_hasWeakLineDerivOn hT h).toLp f
  set w := bochnerIntervalTrace hT f f'
  refine le_antisymm (Lp.norm_top_le_of_ae_bound (norm_nonneg w) ?_) ?_
  · filter_upwards [(memLp_top_of_hasWeakLineDerivOn hT h).coeFn_toLp,
      bochnerIntervalTrace_ae_eq hT h] with t htop htr
    rw [htop, htr]; exact w.norm_coe_le_norm (projIcc 0 T hT.le t)
  · set g : ℝ → X := fun s ↦ w (projIcc 0 T hT.le s)
    have hS : IsClosed {s : ℝ | ‖g s‖ ≤ ‖F_top‖} :=
      isClosed_le (w.continuous.comp continuous_projIcc).norm continuous_const
    have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖g s‖ ≤ ‖F_top‖ := by
      filter_upwards [(memLp_top_of_hasWeakLineDerivOn hT h).coeFn_toLp,
        bochnerIntervalTrace_ae_eq hT h, Lp.ae_norm_le_norm_top F_top] with s htop htr hle
      dsimp only [g, w]; rwa [← htr, ← htop]
    have hIoo : Ioo 0 T ⊆ {s : ℝ | ‖g s‖ ≤ ‖F_top‖} := fun s hs ↦ by
      by_contra hns
      have hnull : volume ({x : ℝ | ‖g x‖ ≤ ‖F_top‖}ᶜ ∩ Ioo 0 T) = 0 := by
        rw [← Measure.restrict_apply hS.isOpen_compl.measurableSet]; exact ae_iff.mp hae
      exact (hS.isOpen_compl.inter isOpen_Ioo).measure_ne_zero volume ⟨s, hns, hs⟩ hnull
    have hIcc : Icc 0 T ⊆ {s : ℝ | ‖g s‖ ≤ ‖F_top‖} :=
      closure_Ioo hT.ne ▸ closure_minimal hIoo hS
    exact (ContinuousMap.norm_le _ (norm_nonneg F_top)).2 fun t ↦ by
      have ht := hIcc t.2; dsimp only [g, Set.mem_ofPred_eq] at ht
      rwa [projIcc_of_mem hT.le t.2] at ht

end GeneralBanach

section BeamTraces
variable {ℓ T : ℝ}

/-- Canonical continuous displacement trace `t ↦ u(·, t)` in `C([0, T], W^{2,2}(0, ℓ))`. -/
def beamDispTrace (hT : 0 < T)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :=
  bochnerIntervalTrace hT ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t

theorem beamDispTrace_def (hT : 0 < T)
    (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    beamDispTrace hT u u_t = bochnerIntervalTrace hT ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t := (rfl)

/-- Canonical continuous velocity trace `t ↦ u_t(·, t)` in `C([0, T], L^2(0, ℓ))`. -/
def beamVelTrace (hT : 0 < T)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :=
  bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt

theorem beamVelTrace_def (hT : 0 < T)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))) :
    beamVelTrace hT u_t u_tt = bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt := (rfl)

section TipDefs
variable (hℓ : 0 < ℓ) (hT : 0 < T)
  (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ)

/-- Right-endpoint vertical tip displacement `t ↦ u(ℓ, t)` extended constantly outside `[0, T]`. -/
def beamTipDisp : ℝ := beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))

theorem beamTipDisp_def :
    beamTipDisp hℓ hT u u_t t =
      beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) := (rfl)

/-- Right-endpoint tip rotation `t ↦ u_x(ℓ, t)` extended constantly outside `[0, T]`. -/
def beamTipRot : ℝ := beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t))

theorem beamTipRot_def :
    beamTipRot hℓ hT u u_t t =
      beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) := (rfl)

/-- Right-endpoint tip velocity `t ↦ u_t(ℓ, t)` as `[0, T]` interval derivative of `beamTipDisp`. -/
def beamTipVel : ℝ := derivWithin (beamTipDisp hℓ hT u u_t) (Icc 0 T) t

theorem beamTipVel_def :
    beamTipVel hℓ hT u u_t t = derivWithin (beamTipDisp hℓ hT u u_t) (Icc 0 T) t := (rfl)

/-- Right-endpoint tip angular velocity `t ↦ u_{xt}(ℓ, t)` as `[0, T]` slope of `beamTipRot`. -/
def beamTipAngVel : ℝ := derivWithin (beamTipRot hℓ hT u u_t) (Icc 0 T) t

theorem beamTipAngVel_def :
    beamTipAngVel hℓ hT u u_t t = derivWithin (beamTipRot hℓ hT u u_t) (Icc 0 T) t := (rfl)

end TipDefs

section TipDeriv
variable (hℓ : 0 < ℓ) (hT : 0 < T)
  {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
  {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}

/-- Absolute continuity of `beamTipDisp` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_beamTipDisp
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1) :
    AbsolutelyContinuousOnInterval (beamTipDisp hℓ hT u u_t) 0 T :=
  (absolutelyContinuousOnInterval_bochnerIntervalTrace hT hu).comp_of_contDiffAt
    fun _ _ ↦ (beamRightValueL hℓ).contDiff.contDiffAt

/-- Absolute continuity of `beamTipRot` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_beamTipRot
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1) :
    AbsolutelyContinuousOnInterval (beamTipRot hℓ hT u u_t) 0 T :=
  (absolutelyContinuousOnInterval_bochnerIntervalTrace hT hu).comp_of_contDiffAt
    fun _ _ ↦ (beamRightDerivL hℓ).contDiff.contDiffAt

/-- Almost everywhere on `(0, T]`, `beamTipDisp` has derivative `beamRightValueL hℓ (u_t t)`. -/
theorem ae_hasDerivAt_beamTipDisp
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1) :
    ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt (beamTipDisp hℓ hT u u_t) (beamRightValueL hℓ (u_t t)) t := by
  filter_upwards [ae_hasDerivAt_bochnerIntervalTrace hT hu] with t ht hmem
  exact (beamRightValueL hℓ).hasFDerivAt.comp_hasDerivAt t (ht hmem)

/-- Almost everywhere on `(0, T]`, `beamTipRot` has derivative `beamRightDerivL hℓ (u_t t)`. -/
theorem ae_hasDerivAt_beamTipRot
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1) :
    ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt (beamTipRot hℓ hT u u_t) (beamRightDerivL hℓ (u_t t)) t := by
  filter_upwards [ae_hasDerivAt_bochnerIntervalTrace hT hu] with t ht hmem
  exact (beamRightDerivL hℓ).hasFDerivAt.comp_hasDerivAt t (ht hmem)

/-- Almost everywhere on `(0, T)`, `beamTipVel` agrees with `t ↦ beamRightValueL hℓ (u_t t)`. -/
theorem beamTipVel_ae_eq
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1) :
    beamTipVel hℓ hT u u_t =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ beamRightValueL hℓ (u_t t) := by
  filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_beamTipDisp hℓ hT hu),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [beamTipVel_def, derivWithin_of_mem_nhds (Icc_mem_nhds htI.1 htI.2)]
  exact (ht (uIoc_of_le hT.le ▸ ⟨htI.1, htI.2.le⟩)).deriv

/-- Almost everywhere on `(0, T)`, `beamTipAngVel` agrees with `t ↦ beamRightDerivL hℓ (u_t t)`. -/
theorem beamTipAngVel_ae_eq
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1) :
    beamTipAngVel hℓ hT u u_t =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ beamRightDerivL hℓ (u_t t) := by
  filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_beamTipRot hℓ hT hu),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [beamTipAngVel_def, derivWithin_of_mem_nhds (Icc_mem_nhds htI.1 htI.2)]
  exact (ht (uIoc_of_le hT.le ▸ ⟨htI.1, htI.2.le⟩)).deriv

end TipDeriv
end BeamTraces
end BochnerIntervalTrace

/-! ### Section 3: Energy, dissipation, auxiliary, and Lyapunov functionals and decay constants -/

section EnergyAndLyapunov

private lemma intervalIntegral_eq_zero_of_ae_zero {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Ioo 0 ℓ)] 0) : ∫ x in (0 : ℝ)..ℓ, f x = 0 := by
  rw [integral_of_le hℓ, integral_Ioc_eq_integral_Ioo, integral_congr_ae hf]; simp

section StateEnergy
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d : ℝ)

/-- Instantaneous mechanical state energy
`1/2 ∫_0^ℓ (ρ v^2 + r (w'')^2) dx + 1/2 k_r (w'(ℓ))^2 + 1/2 k_d (w(ℓ))^2`. -/
def beamStateEnergy (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  1 / 2 * (∫ x in (0 : ℝ)..ℓ,
      (ρ x * (v x) ^ 2 + Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2)) +
    1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2

theorem beamStateEnergy_def (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamStateEnergy hℓ ρ r k_r k_d w v =
      1 / 2 * (∫ x in (0 : ℝ)..ℓ,
          (ρ x * (v x) ^ 2 + Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2)) +
        1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2 := (rfl)

@[simp, grind =]
theorem beamStateEnergy_zero : beamStateEnergy hℓ ρ r k_r k_d 0 0 = 0 := by
  rw [beamStateEnergy_def, map_zero, map_zero, map_zero, ← W1p.gradientL_apply, map_zero,
    intervalIntegral_eq_zero_of_ae_zero hℓ.le]
  · ring
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with x hx
    change ρ x * ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) x) ^ 2 +
      Wkp.value 2 r x * ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) x) ^ 2 = 0
    rw [hx, Pi.zero_apply]; ring

end StateEnergy

section TotalEnergy
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d : ℝ)
  (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
  (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))

/-- Total mechanical energy curve `t ↦ E(t)` evaluated along `beamDispTrace` and `beamVelTrace`. -/
def beamTotalEnergy (t : ℝ) : ℝ :=
  beamStateEnergy hℓ ρ r k_r k_d
    (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) (beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t))

theorem beamTotalEnergy_def (t : ℝ) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t =
      beamStateEnergy hℓ ρ r k_r k_d (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
        (beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t)) := (rfl)

@[simp, grind =]
theorem beamTotalEnergy_zero :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 =
      beamStateEnergy hℓ ρ r k_r k_d (beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩)
        (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩) := by
  simp only [beamTotalEnergy_def, projIcc_left]

end TotalEnergy

section Dissipation
variable {ℓ T : ℝ}

/-- Cumulative viscous external damping dissipation `𝔧_μ(t) = ∫_0^t ∫_0^ℓ μ u_τ^2 dx dτ`. -/
def viscousDissipation (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t τ) x) ^ 2

theorem viscousDissipation_def (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    viscousDissipation μ u_t t =
      ∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t τ) x) ^ 2 := (rfl)

@[simp, grind =]
theorem viscousDissipation_zero (μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    viscousDissipation μ u_t 0 = 0 := by simp [viscousDissipation_def]

/-- Cumulative boundary rotational damper dissipation `𝔧_a(t) = k_a ∫_0^t u_{xτ}(ℓ, τ)^2 dτ`. -/
def rotationalDissipation (hℓ : 0 < ℓ) (k_a : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) : ℝ :=
  k_a * ∫ τ in (0 : ℝ)..t, (beamRightDerivL hℓ (u_t τ)) ^ 2

theorem rotationalDissipation_def (hℓ : 0 < ℓ) (k_a : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    rotationalDissipation hℓ k_a u_t t =
      k_a * ∫ τ in (0 : ℝ)..t, (beamRightDerivL hℓ (u_t τ)) ^ 2 := (rfl)

@[simp, grind =]
theorem rotationalDissipation_zero (hℓ : 0 < ℓ) (k_a : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    rotationalDissipation hℓ k_a u_t 0 = 0 := by simp [rotationalDissipation_def]

/-- Cumulative boundary translational damper dissipation `𝔧_v(t) = k_v ∫_0^t u_τ(ℓ, τ)^2 dτ`. -/
def translationalDissipation (hℓ : 0 < ℓ) (k_v : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) : ℝ :=
  k_v * ∫ τ in (0 : ℝ)..t, (beamRightValueL hℓ (u_t τ)) ^ 2

theorem translationalDissipation_def (hℓ : 0 < ℓ) (k_v : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    translationalDissipation hℓ k_v u_t t =
      k_v * ∫ τ in (0 : ℝ)..t, (beamRightValueL hℓ (u_t τ)) ^ 2 := (rfl)

@[simp, grind =]
theorem translationalDissipation_zero (hℓ : 0 < ℓ) (k_v : ℝ)
    (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))) :
    translationalDissipation hℓ k_v u_t 0 = 0 := by simp [translationalDissipation_def]

/-- On `[0, T]`, `rotationalDissipation` equals `k_a * ∫_0^t (beamTipAngVel ... τ)^2 dτ`. -/
theorem rotationalDissipation_eq_integral_beamTipAngVel (hℓ : 0 < ℓ) (hT : 0 < T) (k_a : ℝ)
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    rotationalDissipation hℓ k_a u_t t =
      k_a * ∫ τ in (0 : ℝ)..t, (beamTipAngVel hℓ hT u u_t τ) ^ 2 := by
  rw [rotationalDissipation_def]; congr 1
  rw [integral_of_le ht.1, integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (((beamTipAngVel_ae_eq hℓ hT hu).filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))).symm.mono
    fun _ hτ ↦ congrArg (· ^ 2) hτ)

/-- On `[0, T]`, `translationalDissipation` equals `k_v * ∫_0^t (beamTipVel ... τ)^2 dτ`. -/
theorem translationalDissipation_eq_integral_beamTipVel (hℓ : 0 < ℓ) (hT : 0 < T) (k_v : ℝ)
    {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
    {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    (hu : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    translationalDissipation hℓ k_v u_t t =
      k_v * ∫ τ in (0 : ℝ)..t, (beamTipVel hℓ hT u u_t τ) ^ 2 := by
  rw [translationalDissipation_def]; congr 1
  rw [integral_of_le ht.1, integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (((beamTipVel_ae_eq hℓ hT hu).filter_mono
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))).symm.mono
    fun _ hτ ↦ congrArg (· ^ 2) hτ)

end Dissipation

section AuxState
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (k_a k_v : ℝ)

/-- Instantaneous auxiliary cross-multiplier state functional
`∫_0^ℓ ρ w v dx + 1/2 ∫_0^ℓ μ w^2 dx + 1/2 k_a (w'(ℓ))^2 + 1/2 k_v (w(ℓ))^2`. -/
def beamAuxState (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  (∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 w x * v x) +
    1 / 2 * (∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 w x) ^ 2) +
    1 / 2 * k_a * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_v * (beamRightValueL hℓ w) ^ 2

theorem beamAuxState_def (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamAuxState hℓ ρ μ k_a k_v w v =
      (∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 w x * v x) +
        1 / 2 * (∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 w x) ^ 2) +
        1 / 2 * k_a * (beamRightDerivL hℓ w) ^ 2 +
        1 / 2 * k_v * (beamRightValueL hℓ w) ^ 2 := (rfl)

@[simp, grind =]
theorem beamAuxState_zero : beamAuxState hℓ ρ μ k_a k_v 0 0 = 0 := by
  rw [beamAuxState_def, map_zero, map_zero, ← Wkp.valueL_apply 2, map_zero,
    intervalIntegral_eq_zero_of_ae_zero hℓ.le, intervalIntegral_eq_zero_of_ae_zero hℓ.le]
  · ring
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with x hx
    change μ x * ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) x) ^ 2 = 0
    rw [hx, Pi.zero_apply]; ring
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ))] with x hx
    change ρ x * ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) x) *
      ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) x) = 0
    rw [hx, Pi.zero_apply]; ring

end AuxState

section AuxFunctional
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (k_a k_v : ℝ) (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
  (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))

/-- Auxiliary damping multiplier curve `t ↦ J(t)` evaluated along `beamDispTrace` and
`beamVelTrace`. -/
def beamAuxFunctional (t : ℝ) : ℝ :=
  beamAuxState hℓ ρ μ k_a k_v
    (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) (beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t))

theorem beamAuxFunctional_def (t : ℝ) :
    beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t =
      beamAuxState hℓ ρ μ k_a k_v (beamDispTrace hT u u_t (projIcc 0 T hT.le t))
        (beamVelTrace hT u_t u_tt (projIcc 0 T hT.le t)) := (rfl)

@[simp, grind =]
theorem beamAuxFunctional_zero :
    beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt 0 =
      beamAuxState hℓ ρ μ k_a k_v (beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩)
        (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩) := by
  simp only [beamAuxFunctional_def, projIcc_left]

end AuxFunctional

/-- Lower auxiliary-to-energy comparison constant `β_0 = (ℓ^2 / 2) * √(ρ_1 / r_0)`. -/
def beamBetaZero (ℓ ρ₁ r₀ : ℝ) : ℝ := ℓ ^ 2 / 2 * Real.sqrt (ρ₁ / r₀)

theorem beamBetaZero_def (ℓ ρ₁ r₀ : ℝ) :
    beamBetaZero ℓ ρ₁ r₀ = ℓ ^ 2 / 2 * Real.sqrt (ρ₁ / r₀) := (rfl)

@[simp, grind =]
theorem beamBetaZero_zero_left (ρ₁ r₀ : ℝ) : beamBetaZero 0 ρ₁ r₀ = 0 := by simp [beamBetaZero_def]

/-- Upper auxiliary-to-energy comparison constant
`β_1 = β_0 * (1 + (1 / √(ρ_1 * r_0)) * (ℓ^2 / 2 * μ_1 + 2 / ℓ * k_a + ℓ * k_v))`. -/
def beamBetaOne (ℓ ρ₁ r₀ μ₁ k_a k_v : ℝ) : ℝ :=
  beamBetaZero ℓ ρ₁ r₀ * (1 + 1 / Real.sqrt (ρ₁ * r₀) * (ℓ ^ 2 / 2 * μ₁ + 2 / ℓ * k_a + ℓ * k_v))

theorem beamBetaOne_def (ℓ ρ₁ r₀ μ₁ k_a k_v : ℝ) :
    beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v =
      beamBetaZero ℓ ρ₁ r₀ *
        (1 + 1 / Real.sqrt (ρ₁ * r₀) * (ℓ ^ 2 / 2 * μ₁ + 2 / ℓ * k_a + ℓ * k_v)) := (rfl)

@[simp, grind =]
theorem beamBetaOne_zero_damping (ℓ ρ₁ r₀ : ℝ) :
    beamBetaOne ℓ ρ₁ r₀ 0 0 0 = beamBetaZero ℓ ρ₁ r₀ := by simp [beamBetaOne_def]

/-- Refined upper auxiliary-to-energy comparison constant
`β_1 = β_0 * (1 + (ℓ^2 / (4 * √(ρ_1 * r_0))) * μ_1)` for a cantilever beam (`k_a = k_v = 0`). -/
def beamBetaOneCantilever (ℓ ρ₁ r₀ μ₁ : ℝ) : ℝ :=
  beamBetaZero ℓ ρ₁ r₀ * (1 + ℓ ^ 2 / (4 * Real.sqrt (ρ₁ * r₀)) * μ₁)

theorem beamBetaOneCantilever_def (ℓ ρ₁ r₀ μ₁ : ℝ) :
    beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ =
      beamBetaZero ℓ ρ₁ r₀ * (1 + ℓ ^ 2 / (4 * Real.sqrt (ρ₁ * r₀)) * μ₁) := (rfl)

@[simp, grind =]
theorem beamBetaOneCantilever_zero (ℓ ρ₁ r₀ : ℝ) :
    beamBetaOneCantilever ℓ ρ₁ r₀ 0 = beamBetaZero ℓ ρ₁ r₀ := by simp [beamBetaOneCantilever_def]

section Lyapunov
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d k_a k_v lam : ℝ)
  (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
  (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))

/-- Perturbed Lyapunov functional `L(t) = E(t) + λ J(t)` with penalty parameter `λ`. -/
def beamLyapunovFunctional (t : ℝ) : ℝ :=
  beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t +
    lam * beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t

theorem beamLyapunovFunctional_def :
    beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt = fun t ↦
      beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t +
        lam * beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t := (rfl)

@[simp, grind =]
theorem beamLyapunovFunctional_apply (t : ℝ) :
    beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt t =
      beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t +
        lam * beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t := (rfl)

end Lyapunov

/-- Energy decay prefactor `M_d = (1 + β_1 λ) / (1 - β_0 λ)`. -/
def beamDecayFactor (β₀ β₁ lam : ℝ) : ℝ := (1 + β₁ * lam) / (1 - β₀ * lam)

theorem beamDecayFactor_def (β₀ β₁ lam : ℝ) :
    beamDecayFactor β₀ β₁ lam = (1 + β₁ * lam) / (1 - β₀ * lam) := (rfl)

@[simp, grind =]
theorem beamDecayFactor_zero (β₀ β₁ : ℝ) : beamDecayFactor β₀ β₁ 0 = 1 := by
  simp [beamDecayFactor_def]

/-- Exponential energy decay rate `σ = 2 λ / (1 + β_1 λ)`. -/
def beamDecayRate (β₁ lam : ℝ) : ℝ := 2 * lam / (1 + β₁ * lam)

theorem beamDecayRate_def (β₁ lam : ℝ) : beamDecayRate β₁ lam = 2 * lam / (1 + β₁ * lam) := (rfl)

@[simp, grind =]
theorem beamDecayRate_zero (β₁ : ℝ) : beamDecayRate β₁ 0 = 0 := by simp [beamDecayRate_def]

end EnergyAndLyapunov

/-! ### Section 4: Regular weak solution predicate -/

section RegularWeakSolution
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d k_a k_v : ℝ)
  (u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
  (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
  (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))

/-- **Regular weak solution** `(u, u_t, u_tt)` in
`L^2(0, T; W^{4,2}(0, ℓ)) × L^2(0, T; V^2(0, ℓ)) × L^2(0, T; L^2(0, ℓ))` of the damped
variable-rigidity Euler--Bernoulli beam initial-boundary value problem with clamped left end
`x = 0` and rotational/translational spring-damper feedback at `x = ℓ`. -/
def IsRegularWeakSolution : Prop :=
  HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1 ∧
  HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1 ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
  (∀ t : Icc 0 T, beamDispTrace hT u u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
  beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ ∧
  beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ = u₁ ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ),
    ρ x * u_tt t x + μ x * Wkp.value 2 (u_t t) x +
      W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r (u t))) x = 0) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    -beamRightValueL hℓ (beamBendingMoment hℓ r (u t)) =
      k_r * beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
        k_a * beamRightDerivL hℓ (u_t t)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T),
    -beamRightDerivL hℓ (beamBendingMoment hℓ r (u t)) =
      -k_d * beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) -
        k_v * beamRightValueL hℓ (u_t t))

@[simp, grind =]
theorem isRegularWeakSolution_iff :
    IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt ↔
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 ℓ 2).compLp u) u_t 1 ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
      (∀ t : Icc 0 T, beamDispTrace hT u u_t t ∈ Wkp.clampedSubmodule hℓ 2) ∧
      beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ ∧
      beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ = u₁ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ),
        ρ x * u_tt t x + μ x * Wkp.value 2 (u_t t) x +
          W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (beamBendingMoment hℓ r (u t))) x = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        -beamRightValueL hℓ (beamBendingMoment hℓ r (u t)) =
          k_r * beamRightDerivL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) +
            k_a * beamRightDerivL hℓ (u_t t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        -beamRightDerivL hℓ (beamBendingMoment hℓ r (u t)) =
          -k_d * beamRightValueL hℓ (beamDispTrace hT u u_t (projIcc 0 T hT.le t)) -
            k_v * beamRightValueL hℓ (u_t t)) :=
  Iff.rfl

end RegularWeakSolution

/-! ### Section 5: Separable smooth trajectory constructor -/

section SeparableTrajectory

private lemma memLp_smul_const_of_continuousOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) (x₀ : X) :
    MemLp (fun t ↦ φ t • x₀) 2 (volume.restrict (Ioo 0 T)) :=
  (hφ.smul continuousOn_const).memLp_restrict_of_subset_isCompact isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma hasWeakLineDerivOn_smul_const_of_contDiffOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 T)) (x₀ : X) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ φ t • x₀) (fun t ↦ derivWithin φ (Icc 0 T) t • x₀) 1 := by
  have hd_cont : ContinuousOn (derivWithin φ (Icc 0 T)) (Icc 0 T) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hscalar : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ φ (derivWithin φ (Icc 0 T)) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hφ.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hd_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ ?_
    have hdiff := ((hφ t (Ioo_subset_Icc_self ht)).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  exact hscalar.clm_comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x₀)

section DispOnly
variable {ℓ T : ℝ} (w₄ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) (ψ : ℝ → ℝ)
  (hψ : ContDiffOn ℝ 2 ψ (Icc 0 T))

/-- Separable Bochner `L^2(0, T; W^{4,2}(0, ℓ))` displacement field `t ↦ ψ(t) • w₄`. -/
def separableBeamU : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_smul_const_of_continuousOn hψ.continuousOn w₄).toLp (fun t ↦ ψ t • w₄)

/-- Almost-everywhere pointwise formula for `separableBeamU` on `(0, T)`. -/
theorem coeFn_separableBeamU :
    (separableBeamU w₄ ψ hψ : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ψ t • w₄ :=
  (memLp_smul_const_of_continuousOn hψ.continuousOn w₄).coeFn_toLp

end DispOnly

section TimeDerivs
variable {ℓ T : ℝ} (hT : 0 < T) (w₄ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) (ψ : ℝ → ℝ)
  (hψ : ContDiffOn ℝ 2 ψ (Icc 0 T))

/-- Separable Bochner `L^2(0, T; W^{2,2}(0, ℓ))` velocity field
`t ↦ derivWithin ψ (Icc 0 T) t • Wkp.toW2pL 0 ℓ 2 w₄`. -/
def separableBeamUt : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_smul_const_of_continuousOn (hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) one_le_two)
    (Wkp.toW2pL 0 ℓ 2 w₄)).toLp (fun t ↦ derivWithin ψ (Icc 0 T) t • Wkp.toW2pL 0 ℓ 2 w₄)

/-- Separable Bochner `L^2(0, T; L^2(0, ℓ))` acceleration field
`t ↦ iteratedDerivWithin 2 ψ (Icc 0 T) t • Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄)`. -/
def separableBeamUtt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_smul_const_of_continuousOn
    (hψ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT))
    (Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄))).toLp
    (fun t ↦ iteratedDerivWithin 2 ψ (Icc 0 T) t • Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄))

/-- Almost-everywhere pointwise formula for `separableBeamUt` on `(0, T)`. -/
theorem coeFn_separableBeamUt :
    (separableBeamUt hT w₄ ψ hψ : ℝ → Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ derivWithin ψ (Icc 0 T) t • Wkp.toW2pL 0 ℓ 2 w₄ :=
  (memLp_smul_const_of_continuousOn (hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) one_le_two)
    (Wkp.toW2pL 0 ℓ 2 w₄)).coeFn_toLp

/-- Almost-everywhere pointwise formula for `separableBeamUtt` on `(0, T)`. -/
theorem coeFn_separableBeamUtt :
    (separableBeamUtt hT w₄ ψ hψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
      =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ iteratedDerivWithin 2 ψ (Icc 0 T) t • Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄) :=
  (memLp_smul_const_of_continuousOn
    (hψ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT))
    (Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄))).coeFn_toLp

/-- `separableBeamUt` is the weak time derivative of `(Wkp.toW2pL 0 ℓ 2).compLp` on
`separableBeamU`. -/
theorem hasWeakLineDerivOn_separableBeamU :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      ((Wkp.toW2pL 0 ℓ 2).compLp (separableBeamU w₄ ψ hψ)) (separableBeamUt hT w₄ ψ hψ) 1 := by
  refine ((hasWeakLineDerivOn_smul_const_of_contDiffOn hT (hψ.of_le one_le_two)
    (Wkp.toW2pL 0 ℓ 2 w₄)).congr_ae ?_).congr_ae_deriv (coeFn_separableBeamUt hT w₄ ψ hψ).symm
  filter_upwards [(Wkp.toW2pL 0 ℓ 2).coeFn_compLp' (separableBeamU w₄ ψ hψ),
    coeFn_separableBeamU w₄ ψ hψ] with t hcomp hu
  rw [hcomp, hu, map_smul]

/-- `separableBeamUtt` is the weak time derivative of `(Wkp.valueL 2).compLp` on
`separableBeamUt`. -/
theorem hasWeakLineDerivOn_separableBeamUt :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      ((Wkp.valueL 2).compLp (separableBeamUt hT w₄ ψ hψ)) (separableBeamUtt hT w₄ ψ hψ) 1 := by
  have hdψ : ContDiffOn ℝ 1 (derivWithin ψ (Icc 0 T)) (Icc 0 T) :=
    hψ.derivWithin (uniqueDiffOn_Icc hT) (by norm_num)
  refine ((hasWeakLineDerivOn_smul_const_of_contDiffOn hT hdψ
    (Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄))).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [(Wkp.valueL 2).coeFn_compLp' (separableBeamUt hT w₄ ψ hψ),
      coeFn_separableBeamUt hT w₄ ψ hψ] with t hcomp hut
    rw [hcomp, hut, map_smul, Wkp.valueL_apply]
  · filter_upwards [coeFn_separableBeamUtt hT w₄ ψ hψ] with t hutt
    rw [hutt, iteratedDerivWithin_succ, iteratedDerivWithin_one]

/-- Exact displacement trace of `(separableBeamU, separableBeamUt)` at every `t ∈ [0, T]`. -/
@[grind =]
theorem beamDispTrace_separableBeamU (t : Icc 0 T) :
    beamDispTrace hT (separableBeamU w₄ ψ hψ) (separableBeamUt hT w₄ ψ hψ) t =
      ψ t.1 • Wkp.toW2pL 0 ℓ 2 w₄ := by
  let wMap : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :=
    ⟨fun s ↦ ψ s.1 • Wkp.toW2pL 0 ℓ 2 w₄,
      (hψ.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).smul continuous_const⟩
  have hEq : beamDispTrace hT (separableBeamU w₄ ψ hψ) (separableBeamUt hT w₄ ψ hψ) = wMap := by
    rw [beamDispTrace_def]
    refine (bochnerIntervalTrace_eq_iff hT (hasWeakLineDerivOn_separableBeamU hT w₄ ψ hψ) wMap).2 ?_
    filter_upwards [(Wkp.toW2pL 0 ℓ 2).coeFn_compLp' (separableBeamU w₄ ψ hψ),
      coeFn_separableBeamU w₄ ψ hψ, ae_restrict_mem measurableSet_Ioo] with s hcomp hu hsI
    rw [hcomp, hu, map_smul, projIcc_of_mem hT.le (Ioo_subset_Icc_self hsI)]; rfl
  exact congrArg (fun m : C(Icc 0 T, _) ↦ m t) hEq

/-- Exact velocity trace of `(separableBeamUt, separableBeamUtt)` at every `t ∈ [0, T]`. -/
@[simp, grind =]
theorem beamVelTrace_separableBeamUt (t : Icc 0 T) :
    beamVelTrace hT (separableBeamUt hT w₄ ψ hψ) (separableBeamUtt hT w₄ ψ hψ) t =
      derivWithin ψ (Icc 0 T) t.1 • Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄) := by
  have hd_cont : ContinuousOn (derivWithin ψ (Icc 0 T)) (Icc 0 T) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hT) one_le_two
  let vMap : C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :=
    ⟨fun s ↦ derivWithin ψ (Icc 0 T) s.1 • Wkp.value 2 (Wkp.toW2pL 0 ℓ 2 w₄),
      (hd_cont.comp_continuous continuous_subtype_val Subtype.prop).smul continuous_const⟩
  have hEq : beamVelTrace hT (separableBeamUt hT w₄ ψ hψ) (separableBeamUtt hT w₄ ψ hψ) = vMap := by
    rw [beamVelTrace_def]
    refine (bochnerIntervalTrace_eq_iff hT (hasWeakLineDerivOn_separableBeamUt hT w₄ ψ hψ)
      vMap).2 ?_
    filter_upwards [(Wkp.valueL 2).coeFn_compLp' (separableBeamUt hT w₄ ψ hψ),
      coeFn_separableBeamUt hT w₄ ψ hψ, ae_restrict_mem measurableSet_Ioo] with s hcomp hut hsI
    rw [hcomp, hut, map_smul, Wkp.valueL_apply, projIcc_of_mem hT.le (Ioo_subset_Icc_self hsI)]; rfl
  exact congrArg (fun m : C(Icc 0 T, _) ↦ m t) hEq

end TimeDerivs

section TipTraces
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (w₄ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4)
  (ψ : ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ (Icc 0 T))

/-- Exact tip displacement of `(separableBeamU, separableBeamUt)` on `[0, T]`. -/
theorem beamTipDisp_separableBeamU {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTipDisp hℓ hT (separableBeamU w₄ ψ hψ) (separableBeamUt hT w₄ ψ hψ) t =
      ψ t * beamRightValueL hℓ (Wkp.toW2pL 0 ℓ 2 w₄) := by
  rw [beamTipDisp_def, projIcc_of_mem hT.le ht, beamDispTrace_separableBeamU, map_smul, smul_eq_mul]

/-- Exact tip rotation of `(separableBeamU, separableBeamUt)` on `[0, T]`. -/
theorem beamTipRot_separableBeamU {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTipRot hℓ hT (separableBeamU w₄ ψ hψ) (separableBeamUt hT w₄ ψ hψ) t =
      ψ t * beamRightDerivL hℓ (Wkp.toW2pL 0 ℓ 2 w₄) := by
  rw [beamTipRot_def, projIcc_of_mem hT.le ht, beamDispTrace_separableBeamU, map_smul, smul_eq_mul]

/-- Exact tip velocity of `(separableBeamU, separableBeamUt)` at every `t ∈ [0, T]`. -/
theorem beamTipVel_separableBeamU {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTipVel hℓ hT (separableBeamU w₄ ψ hψ) (separableBeamUt hT w₄ ψ hψ) t =
      derivWithin ψ (Icc 0 T) t * beamRightValueL hℓ (Wkp.toW2pL 0 ℓ 2 w₄) := by
  set c := beamRightValueL hℓ (Wkp.toW2pL 0 ℓ 2 w₄)
  have hd : HasDerivWithinAt (fun s ↦ ψ s * c) (derivWithin ψ (Icc 0 T) t * c) (Icc 0 T) t :=
    (((hψ.of_le one_le_two).differentiableOn one_ne_zero) t ht).hasDerivWithinAt.mul_const c
  rw [beamTipVel_def, derivWithin_congr (fun _ hs ↦ beamTipDisp_separableBeamU hℓ hT w₄ ψ hψ hs)
    (beamTipDisp_separableBeamU hℓ hT w₄ ψ hψ ht)]
  exact hd.derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Exact tip angular velocity of `(separableBeamU, separableBeamUt)` at every `t ∈ [0, T]`. -/
theorem beamTipAngVel_separableBeamU {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTipAngVel hℓ hT (separableBeamU w₄ ψ hψ) (separableBeamUt hT w₄ ψ hψ) t =
      derivWithin ψ (Icc 0 T) t * beamRightDerivL hℓ (Wkp.toW2pL 0 ℓ 2 w₄) := by
  set c := beamRightDerivL hℓ (Wkp.toW2pL 0 ℓ 2 w₄)
  have hd : HasDerivWithinAt (fun s ↦ ψ s * c) (derivWithin ψ (Icc 0 T) t * c) (Icc 0 T) t :=
    (((hψ.of_le one_le_two).differentiableOn one_ne_zero) t ht).hasDerivWithinAt.mul_const c
  rw [beamTipAngVel_def, derivWithin_congr (fun _ hs ↦ beamTipRot_separableBeamU hℓ hT w₄ ψ hψ hs)
    (beamTipRot_separableBeamU hℓ hT w₄ ψ hψ ht)]
  exact hd.derivWithin (uniqueDiffOn_Icc hT t ht)

end TipTraces
end SeparableTrajectory
end Papers.arxiv_2307_06170
end
