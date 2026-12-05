/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2302_08114.WavePhase
public import TauCeti.Analysis.Semigroups.Dissipative.Perturbation
public import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup

import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Damped and Free Wave Semigroups and Regularity

Constructs the strongly continuous damped and free wave semigroups on `WavePhase = H¹(ℝ) × L²(ℝ)`
via Lumer–Phillips and bounded perturbation theory, proves uniqueness, and establishes classical
and mild time-differentiability along trajectories.

## Main declarations

* `wavePerturbation`, `waveDampingPerturbation`, `waveGenerator`, `waveSemigroup`,
  `waveSemigroup_generator`, `waveSemigroup_unique`.
* `freeWaveGenerator`, `freeWaveSemigroup`, `waveGenerator_eq_vadd_freeWaveGenerator`,
  `waveSemigroup_realOperator_eq_duhamel_free`.
* `waveSemigroup_isClassicalSolution`, `waveSemigroup_isMildSolution`,
  `hasDerivWithinAt_wavePos_classical`, `hasDerivWithinAt_waveVel_classical`,
  `hasDerivWithinAt_h1ValueL_wavePos_of_isInhomogeneousMildSolution`,
  `hasDerivWithinAt_h1ValueL_wavePos_waveSemigroup`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 113, 236):

* Section 1: well-posedness in `C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` (`waveSemigroup`,
  `waveSemigroup_isMildSolution`, `hasDerivWithinAt_h1ValueL_wavePos_waveSemigroup`).
* Section 2: classical orbit regularity on `waveGeneratorDomain`
  (`waveSemigroup_isClassicalSolution`, `hasDerivWithinAt_wavePos_classical`,
  `hasDerivWithinAt_waveVel_classical`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### Damped and free wave generators, semigroups, and regularity -/

/-- Bounded linear perturbation converting `waveRefGenerator` `(v, u'' - u)` into the general
damped wave generator `(v, u'' - V u - a v)`. -/
def wavePerturbation (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    WavePhase →L[ℝ] WavePhase where
  toLinearMap :=
    { toFun := fun U ↦
        wavePair 0 (TauCeti.h1ValueL (wavePos U) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) -
          ha.mulL2CLM (waveVel U))
      map_add' := fun U₁ U₂ ↦ by
        apply wavePhase_ext
        · simp only [wavePos_wavePair, map_add, add_zero]
        · simp only [waveVel_wavePair, map_add]; abel
      map_smul' := fun c U ↦ by
        apply wavePhase_ext
        · simp only [wavePos_wavePair, RingHom.id_apply, map_smul, smul_zero]
        · simp only [waveVel_wavePair, RingHom.id_apply, map_smul, smul_sub] }
  cont := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).symm
    have hcomp : Continuous (fun U : WavePhase ↦
        TauCeti.h1ValueL (wavePos U) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) -
          ha.mulL2CLM (waveVel U)) :=
      ((TauCeti.h1ValueL.comp wavePos).continuous.sub
        ((hV.mulL2CLM.comp (TauCeti.h1ValueL.comp wavePos)).continuous)).sub
        ((ha.mulL2CLM.comp waveVel).continuous)
    have hfun : (fun U : WavePhase ↦
        (wavePair 0 (TauCeti.h1ValueL (wavePos U) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) -
          ha.mulL2CLM (waveVel U)))) =
        fun U : WavePhase ↦ e ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2),
          TauCeti.h1ValueL (wavePos U) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) -
            ha.mulL2CLM (waveVel U)) := by
      funext U; rw [wavePair_def]; rfl
    rw [hfun]
    exact e.continuous.comp (continuous_const.prodMk hcomp)

theorem wavePerturbation_apply (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U : WavePhase) :
    wavePerturbation a V ha hV U =
      wavePair 0 (TauCeti.h1ValueL (wavePos U) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) -
        ha.mulL2CLM (waveVel U)) := (rfl)

/-- Bounded linear perturbation converting `freeWaveGenerator` `(v, u'')` into the damped wave
generator `(v, u'' - V u - a v)`. -/
def waveDampingPerturbation (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    WavePhase →L[ℝ] WavePhase where
  toLinearMap :=
    { toFun := fun U ↦
        wavePair 0 (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U))
      map_add' := fun U₁ U₂ ↦ by
        apply wavePhase_ext
        · simp only [wavePos_wavePair, map_add, add_zero]
        · simp only [waveVel_wavePair, map_add]; abel
      map_smul' := fun c U ↦ by
        apply wavePhase_ext
        · simp only [wavePos_wavePair, RingHom.id_apply, map_smul, smul_zero]
        · simp only [waveVel_wavePair, RingHom.id_apply, map_smul, smul_sub, smul_neg] }
  cont := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).symm
    have hcomp : Continuous (fun U : WavePhase ↦
        -hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)) :=
      ((hV.mulL2CLM.comp (TauCeti.h1ValueL.comp wavePos)).continuous.neg).sub
        ((ha.mulL2CLM.comp waveVel).continuous)
    have hfun : (fun U : WavePhase ↦
        (wavePair 0 (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)))) =
        fun U : WavePhase ↦ e ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2),
          -hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)) := by
      funext U; rw [wavePair_def]; rfl
    rw [hfun]
    exact e.continuous.comp (continuous_const.prodMk hcomp)

theorem waveDampingPerturbation_apply (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U : WavePhase) :
    waveDampingPerturbation a V ha hV U =
      wavePair 0 (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)) := (rfl)

/-- First-order damped wave generator `A(u, v) = (v, u'' - V u - a v)` on `WavePhase`, with
domain `waveGeneratorDomain = H²(ℝ) × H¹(ℝ)`. -/
def waveGenerator (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) : WavePhase →ₗ.[ℝ] WavePhase :=
  (wavePerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase) +ᵥ waveRefGenerator

theorem waveGenerator_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    waveGenerator a V ha hV =
      (wavePerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase) +ᵥ waveRefGenerator := (rfl)

@[simp, grind =]
theorem waveGenerator_domain (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    (waveGenerator a V ha hV).domain = waveGeneratorDomain := by
  rw [waveGenerator_def, LinearPMap.vadd_domain, waveRefGenerator_domain]

/-- Action of `waveGenerator` on a general domain element `U ∈ (waveGenerator a V ha hV).domain`. -/
theorem waveGenerator_apply (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U : (waveGenerator a V ha hV).domain) :
    waveGenerator a V ha hV U =
      wavePair (domainVelH1 U.1 ((waveGenerator_domain a V ha hV) ▸ U.2))
        (TauCeti.h2SecondDerivL (domainPosH2 U.1 ((waveGenerator_domain a V ha hV) ▸ U.2)) -
          hV.mulL2CLM (TauCeti.h1ValueL (wavePos U.1)) - ha.mulL2CLM (waveVel U.1)) := by
  have hmem : (U : WavePhase) ∈ waveRefGenerator.domain := by
    rw [waveRefGenerator_domain, ← waveGenerator_domain a V ha hV]
    exact U.2
  have hmem0 : (U : WavePhase) ∈ waveGeneratorDomain := (waveGenerator_domain a V ha hV) ▸ U.2
  have hmemv : (U : WavePhase) ∈
      ((wavePerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase) +ᵥ waveRefGenerator).domain := by
    rw [LinearPMap.vadd_domain]
    exact hmem
  have h1 := (LinearPMap.congr_fun (waveGenerator_def a V ha hV) U.2 hmemv).trans
    (LinearPMap.vadd_apply (wavePerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase)
      waveRefGenerator ⟨U.1, hmemv⟩)
  have hpert := wavePerturbation_apply a V ha hV U.1
  have href := waveRefGenerator_def ⟨U.1, hmem⟩
  have h2 := h1.trans (congrArg₂ (· + ·) hpert href)
  have h3 := h2.trans (wavePair_add _ _ _ _)
  have hpos : 0 + domainVelH1 U.1 (waveRefGenerator_domain ▸ hmem) = domainVelH1 U.1 hmem0 :=
    (zero_add _).trans (domainVelH1_congr _ hmem0)
  have hpos2 := domainPosH2_congr (waveRefGenerator_domain ▸ hmem) hmem0
  have hval2 := (congrArg TauCeti.h2ValueL hpos2).trans (h2ValueL_domainPosH2 U.1 hmem0)
  have hsec2 := congrArg TauCeti.h2SecondDerivL hpos2
  have hvel0 :
      (TauCeti.h1ValueL (wavePos U.1) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U.1)) -
          ha.mulL2CLM (waveVel U.1)) +
        (TauCeti.h2SecondDerivL (domainPosH2 U.1 (waveRefGenerator_domain ▸ hmem)) -
          TauCeti.h2ValueL (domainPosH2 U.1 (waveRefGenerator_domain ▸ hmem))) =
      (TauCeti.h1ValueL (wavePos U.1) - hV.mulL2CLM (TauCeti.h1ValueL (wavePos U.1)) -
          ha.mulL2CLM (waveVel U.1)) +
        (TauCeti.h2SecondDerivL (domainPosH2 U.1 hmem0) - TauCeti.h1ValueL (wavePos U.1)) :=
    congrArg (_ + ·) (congrArg₂ (· - ·) hsec2 hval2)
  have hcancel : ∀ u₁ u₂ u₃ u₄ : Lp ℝ 2 (volume : Measure ℝ),
      (u₁ - u₂ - u₃) + (u₄ - u₁) = u₄ - u₂ - u₃ := fun u₁ u₂ u₃ u₄ ↦ by abel
  exact h3.trans (congrArg₂ wavePair hpos (hvel0.trans (hcancel _ _ _ _)))

/-- Explicit action of `waveGenerator` on `(h2ToH1L u₂, h1ValueL v₁)`. -/
theorem waveGenerator_apply_pair (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (u₂ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    waveGenerator a V ha hV
        ⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
          (waveGenerator_domain a V ha hV).symm ▸ pair_mem_waveGeneratorDomain u₂ v₁⟩ =
      wavePair v₁
        (TauCeti.h2SecondDerivL u₂ - hV.mulL2CLM (TauCeti.h2ValueL u₂) -
          ha.mulL2CLM (TauCeti.h1ValueL v₁)) := by
  have hmem0 := (waveGenerator_domain a V ha hV) ▸
    ((waveGenerator_domain a V ha hV).symm ▸ pair_mem_waveGeneratorDomain u₂ v₁)
  have happ := waveGenerator_apply a V ha hV
    ⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
      (waveGenerator_domain a V ha hV).symm ▸ pair_mem_waveGeneratorDomain u₂ v₁⟩
  have hd1 : domainVelH1 (wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁)) hmem0 = v₁ :=
    (domainVelH1_congr hmem0 (pair_mem_waveGeneratorDomain u₂ v₁)).trans (domainVelH1_pair u₂ v₁)
  have hd2 : domainPosH2 (wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁)) hmem0 = u₂ :=
    (domainPosH2_congr hmem0 (pair_mem_waveGeneratorDomain u₂ v₁)).trans (domainPosH2_pair u₂ v₁)
  have hpos := wavePos_wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁)
  have hvel := waveVel_wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁)
  have h2val : TauCeti.h1ValueL (wavePos (wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁))) =
      TauCeti.h2ValueL u₂ := (congrArg TauCeti.h1ValueL hpos).trans (TauCeti.h2ValueL_apply u₂).symm
  exact happ.trans (congrArg₂ wavePair hd1
    (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg TauCeti.h2SecondDerivL hd2)
        (congrArg hV.mulL2CLM h2val))
      (congrArg ha.mulL2CLM hvel)))

/-- Strongly continuous semigroup on `WavePhase` generated by `waveGenerator a V ha hV`. -/
def waveSemigroup (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    TauCeti.Semigroups.StronglyContinuousSemigroup WavePhase :=
  (TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup
    (TauCeti.Semigroups.IsMDissipative.subScalar_vadd isMDissipative_waveRefGenerator
      (wavePerturbation a V ha hV))
    (by
      rw [LinearPMap.subScalar_domain, LinearPMap.vadd_domain, waveRefGenerator_domain]
      exact dense_waveGeneratorDomain)).toStronglyContinuousSemigroup.expShift
    (-‖wavePerturbation a V ha hV‖)

theorem waveSemigroup_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    waveSemigroup a V ha hV =
      (TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup
        (TauCeti.Semigroups.IsMDissipative.subScalar_vadd isMDissipative_waveRefGenerator
          (wavePerturbation a V ha hV))
        (by
          rw [LinearPMap.subScalar_domain, LinearPMap.vadd_domain, waveRefGenerator_domain]
          exact dense_waveGeneratorDomain)).toStronglyContinuousSemigroup.expShift
        (-‖wavePerturbation a V ha hV‖) := (rfl)

/-- The infinitesimal generator of `waveSemigroup a V ha hV` equals `waveGenerator a V ha hV`. -/
@[simp, grind =]
theorem waveSemigroup_generator (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    (waveSemigroup a V ha hV).generator = waveGenerator a V ha hV := by
  rw [waveSemigroup_def, TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift,
    TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator,
    LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero,
    waveGenerator_def]

/-- Domain of `waveSemigroup a V ha hV` equals `waveGeneratorDomain`. -/
@[simp, grind =]
theorem waveSemigroup_domain (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    (waveSemigroup a V ha hV).domain = waveGeneratorDomain := by
  rw [← (waveSemigroup a V ha hV).generator_domain, waveSemigroup_generator, waveGenerator_domain]

/-- Exponential growth bound `(‖wavePerturbation a V ha hV‖, 1)` for `waveSemigroup`. -/
theorem waveSemigroup_hasGrowthBound (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    (waveSemigroup a V ha hV).HasGrowthBound ‖wavePerturbation a V ha hV‖ 1 := by
  rw [waveSemigroup_def]
  have hcontr :=
    (TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup
      (TauCeti.Semigroups.IsMDissipative.subScalar_vadd isMDissipative_waveRefGenerator
        (wavePerturbation a V ha hV))
      (by
        rw [LinearPMap.subScalar_domain, LinearPMap.vadd_domain, waveRefGenerator_domain]
        exact dense_waveGeneratorDomain)).hasGrowthBound
  simpa using hcontr.expShift (lambda := -‖wavePerturbation a V ha hV‖)

/-- `waveGenerator` is a closed operator on `WavePhase`. -/
theorem isClosed_waveGenerator (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    (waveGenerator a V ha hV).IsClosed := by
  rw [← waveSemigroup_generator a V ha hV]
  exact (waveSemigroup a V ha hV).isClosed_generator

/-- Uniqueness of the strongly continuous semigroup generated by `waveGenerator a V ha hV`. -/
theorem waveSemigroup_unique (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup WavePhase}
    (hS : S.generator = waveGenerator a V ha hV) :
    S = waveSemigroup a V ha hV :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
    (hS.trans (waveSemigroup_generator a V ha hV).symm)

/-- Free wave generator `(u, v) ↦ (v, u'')` on `WavePhase` (`a = 0, V = 0`). -/
def freeWaveGenerator : WavePhase →ₗ.[ℝ] WavePhase :=
  waveGenerator 0 0 isBC_zero isBC_zero

theorem freeWaveGenerator_def :
    freeWaveGenerator = waveGenerator 0 0 isBC_zero isBC_zero := (rfl)

@[simp, grind =]
theorem freeWaveGenerator_domain : freeWaveGenerator.domain = waveGeneratorDomain :=
  waveGenerator_domain 0 0 isBC_zero isBC_zero

/-- Free wave semigroup on `WavePhase` (`a = 0, V = 0`). -/
def freeWaveSemigroup : TauCeti.Semigroups.StronglyContinuousSemigroup WavePhase :=
  waveSemigroup 0 0 isBC_zero isBC_zero

theorem freeWaveSemigroup_def :
    freeWaveSemigroup = waveSemigroup 0 0 isBC_zero isBC_zero := (rfl)

@[simp, grind =]
theorem freeWaveSemigroup_generator : freeWaveSemigroup.generator = freeWaveGenerator :=
  waveSemigroup_generator 0 0 isBC_zero isBC_zero

@[simp, grind =]
theorem freeWaveSemigroup_domain : freeWaveSemigroup.domain = waveGeneratorDomain :=
  waveSemigroup_domain 0 0 isBC_zero isBC_zero

private lemma mulL2CLM_isBC_zero (f : Lp ℝ 2 (volume : Measure ℝ)) :
    isBC_zero.mulL2CLM f = 0 := by
  apply Lp.ext
  filter_upwards [isBC_zero.coeFn_mulL2CLM_ae f,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx1 hx2
  rw [hx1, hx2]; simp

/-- Explicit action of `freeWaveGenerator` on `(h2ToH1L u₂, h1ValueL v₁)`. -/
theorem freeWaveGenerator_apply_pair (u₂ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v₁ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    freeWaveGenerator
        ⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
          freeWaveGenerator_domain.symm ▸ pair_mem_waveGeneratorDomain u₂ v₁⟩ =
      wavePair v₁ (TauCeti.h2SecondDerivL u₂) := by
  change waveGenerator 0 0 isBC_zero isBC_zero
      ⟨wavePair (TauCeti.h2ToH1L u₂) (TauCeti.h1ValueL v₁),
        (waveGenerator_domain 0 0 isBC_zero isBC_zero).symm ▸
          pair_mem_waveGeneratorDomain u₂ v₁⟩ = _
  rw [waveGenerator_apply_pair, mulL2CLM_isBC_zero, mulL2CLM_isBC_zero, sub_zero, sub_zero]

/-- `waveGenerator a V ha hV` is the bounded perturbation `waveDampingPerturbation a V ha hV`
added to `freeWaveGenerator`. -/
theorem waveGenerator_eq_vadd_freeWaveGenerator (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) :
    waveGenerator a V ha hV =
      (waveDampingPerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase) +ᵥ freeWaveGenerator := by
  refine LinearPMap.ext (by rw [waveGenerator_domain, LinearPMap.vadd_domain,
    freeWaveGenerator_domain]) fun U h₁ h₂ ↦ ?_
  have hmem : U ∈ waveGeneratorDomain := (waveGenerator_domain a V ha hV) ▸ h₁
  have hlhs0 := waveGenerator_apply a V ha hV ⟨U, h₁⟩
  have hlhs : waveGenerator a V ha hV ⟨U, h₁⟩ =
      wavePair (domainVelH1 U hmem)
        (TauCeti.h2SecondDerivL (domainPosH2 U hmem) -
          hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)) :=
    hlhs0.trans (congrArg₂ wavePair (domainVelH1_congr _ hmem)
      (congrArg (· - _ - _) (congrArg TauCeti.h2SecondDerivL (domainPosH2_congr _ hmem))))
  have hrhs_free : freeWaveGenerator ⟨U, h₂⟩ =
      wavePair (domainVelH1 U hmem) (TauCeti.h2SecondDerivL (domainPosH2 U hmem)) := by
    have h0' : U ∈ (waveGenerator 0 0 isBC_zero isBC_zero).domain := by
      rw [waveGenerator_domain]; exact hmem
    have h0 := waveGenerator_apply 0 0 isBC_zero isBC_zero ⟨U, h0'⟩
    have hc := LinearPMap.congr_fun freeWaveGenerator_def h₂ h0'
    have hz1 := mulL2CLM_isBC_zero (TauCeti.h1ValueL (wavePos U))
    have hz2 := mulL2CLM_isBC_zero (waveVel U)
    have hsub : TauCeti.h2SecondDerivL
          (domainPosH2 U ((waveGenerator_domain 0 0 isBC_zero isBC_zero) ▸ h0')) -
          isBC_zero.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - isBC_zero.mulL2CLM (waveVel U) =
        TauCeti.h2SecondDerivL (domainPosH2 U hmem) := by
      rw [hz1, hz2, sub_zero, sub_zero, domainPosH2_congr _ hmem]
    exact (hc.trans h0).trans (congrArg₂ wavePair (domainVelH1_congr _ hmem) hsub)
  have hvadd : ((waveDampingPerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase) +ᵥ
      freeWaveGenerator) ⟨U, h₂⟩ =
      wavePair (domainVelH1 U hmem)
        ((-hV.mulL2CLM (TauCeti.h1ValueL (wavePos U)) - ha.mulL2CLM (waveVel U)) +
          TauCeti.h2SecondDerivL (domainPosH2 U hmem)) :=
    ((LinearPMap.vadd_apply (waveDampingPerturbation a V ha hV : WavePhase →ₗ[ℝ] WavePhase)
        freeWaveGenerator ⟨U, h₂⟩).trans
      (congrArg₂ (· + ·) (waveDampingPerturbation_apply a V ha hV U) hrhs_free)).trans
      ((wavePair_add 0 _ _ _).trans (congrArg₂ wavePair (zero_add _) rfl))
  have hcancel : ∀ u₁ u₂ u₃ : Lp ℝ 2 (volume : Measure ℝ),
      (-u₁ - u₂) + u₃ = u₃ - u₁ - u₂ := fun u₁ u₂ u₃ ↦ by abel
  exact hlhs.trans (hvadd.trans (congrArg (wavePair (domainVelH1 U hmem)) (hcancel _ _ _))).symm

/-- Duhamel variation-of-constants representation of the damped wave semigroup in terms of the free
wave semigroup: `S(t) U₀ = S_free(t) U₀ + ∫_0^t S_free(t - s) (0, -V u(s) - a v(s)) ds`. -/
theorem waveSemigroup_realOperator_eq_duhamel_free (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    (waveSemigroup a V ha hV).realOperator t U₀ =
      freeWaveSemigroup.duhamel
        (fun s ↦ waveDampingPerturbation a V ha hV
          ((waveSemigroup a V ha hV).realOperator s U₀))
        U₀ t := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
    ?_ U₀ ht
  rw [waveSemigroup_generator, freeWaveSemigroup_generator]
  exact waveGenerator_eq_vadd_freeWaveGenerator a V ha hV

/-! ### 4. Classical and Mild Regularity on `WavePhase` -/

/-- Every orbit of `waveSemigroup` starting in `waveGeneratorDomain` is a classical solution of
`U' = A U` on `[0, ∞)`. -/
theorem waveSemigroup_isClassicalSolution (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : waveGeneratorDomain) :
    TauCeti.Semigroups.IsClassicalSolution (waveGenerator a V ha hV) (U₀ : WavePhase)
      (fun t ↦ (waveSemigroup a V ha hV).realOperator t U₀) := by
  rw [← waveSemigroup_generator a V ha hV]
  exact (waveSemigroup a V ha hV).isClassicalSolution_realOperator
    ⟨U₀.1, (waveSemigroup_domain a V ha hV).symm ▸ U₀.2⟩

/-- Every orbit of `waveSemigroup` starting in `WavePhase` is a mild solution of `U' = A U` on
`[0, ∞)`. -/
theorem waveSemigroup_isMildSolution (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase) :
    TauCeti.Semigroups.IsMildSolution (waveGenerator a V ha hV) U₀
      (fun t ↦ (waveSemigroup a V ha hV).realOperator t U₀) := by
  rw [← waveSemigroup_generator a V ha hV]
  exact (waveSemigroup a V ha hV).isMildSolution_realOperator U₀

/-- `waveGeneratorDomain` is forward-invariant under `waveSemigroup`. -/
theorem waveSemigroup_realOperator_mem_domain (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {U₀ : WavePhase} (hU₀ : U₀ ∈ waveGeneratorDomain) (t : ℝ) :
    (waveSemigroup a V ha hV).realOperator t U₀ ∈ waveGeneratorDomain := by
  rw [← waveSemigroup_domain a V ha hV]
  exact (waveSemigroup a V ha hV).realOperator_mem_domain
    ((waveSemigroup_domain a V ha hV).symm ▸ hU₀)

/-- Component regularity for classical orbits starting in `waveGeneratorDomain`:
along `U(t) = S(t) U₀`, the displacement `u(t) = wavePos (U t)` is `C¹([0, ∞); H¹(ℝ))` with
derivative `domainVelH1 (U t) _`, whose `L²` value is `waveVel (U t)`. -/
theorem hasDerivWithinAt_wavePos_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ wavePos ((waveSemigroup a V ha hV).realOperator s U₀))
      (domainVelH1 ((waveSemigroup a V ha hV).realOperator t U₀)
        (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t)) (Set.Ici 0) t := by
  have hcl := waveSemigroup_isClassicalSolution a V ha hV U₀
  have hderiv := wavePos.hasFDerivAt.comp_hasDerivWithinAt t (hcl.hasDerivWithinAt ht)
  have heq : wavePos (waveGenerator a V ha hV
      ⟨(waveSemigroup a V ha hV).realOperator t U₀, hcl.mem_domain ht⟩) =
      domainVelH1 ((waveSemigroup a V ha hV).realOperator t U₀)
        (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t) := by
    rw [waveGenerator_apply, wavePos_wavePair]
  rwa [← heq]

/-- Continuity of the `H¹(ℝ)`-valued velocity `t ↦ domainVelH1 (U t) _` on `[0, ∞)` along a
classical orbit starting in `waveGeneratorDomain`. -/
theorem continuousOn_domainVelH1_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : waveGeneratorDomain) :
    ContinuousOn (fun t ↦ domainVelH1 ((waveSemigroup a V ha hV).realOperator t U₀)
      (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t)) (Set.Ici 0) := by
  set S := waveSemigroup a V ha hV
  have hU₀S : U₀.1 ∈ S.domain := (waveSemigroup_domain a V ha hV).symm ▸ U₀.2
  have hU₀G : U₀.1 ∈ S.generator.domain := S.generator_domain.symm ▸ hU₀S
  set Z : WavePhase := S.generator ⟨U₀.1, hU₀G⟩
  have hcont : ContinuousOn (fun t ↦ wavePos (S.realOperator t Z)) (Set.Ici 0) :=
    wavePos.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici Z)
  refine hcont.congr fun t _ ↦ ?_
  have ht_dom : S.realOperator t U₀.1 ∈ (waveGenerator a V ha hV).domain := by
    rw [waveGenerator_domain]
    exact waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t
  have hmap : S.realOperator t Z = waveGenerator a V ha hV ⟨S.realOperator t U₀.1, ht_dom⟩ := by
    have h1 := (S.realOperator_generator_map ⟨U₀.1, hU₀S⟩ (s := t)).symm
    have hcon := LinearPMap.congr_fun (waveSemigroup_generator a V ha hV)
      (S.generator_domain.symm ▸ S.realOperator_mem_domain hU₀S) ht_dom
    exact h1.trans hcon
  change domainVelH1 (S.realOperator t U₀) _ = wavePos (S.realOperator t Z)
  rw [hmap, waveGenerator_apply, wavePos_wavePair]

/-- Along a classical orbit `U(t) = S(t) U₀` (`U₀ ∈ waveGeneratorDomain`), the `L²(ℝ)` velocity
`v(t) = waveVel (U t)` has derivative `u''(t) - V u(t) - a v(t)` within `[0, ∞)`. -/
theorem hasDerivWithinAt_waveVel_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ waveVel ((waveSemigroup a V ha hV).realOperator s U₀))
      (TauCeti.h2SecondDerivL (domainPosH2 ((waveSemigroup a V ha hV).realOperator t U₀)
          (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t)) -
        hV.mulL2CLM (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))) -
        ha.mulL2CLM (waveVel ((waveSemigroup a V ha hV).realOperator t U₀)))
      (Set.Ici 0) t := by
  have hcl := waveSemigroup_isClassicalSolution a V ha hV U₀
  have hderiv := waveVel.hasFDerivAt.comp_hasDerivWithinAt t (hcl.hasDerivWithinAt ht)
  have heq : waveVel (waveGenerator a V ha hV
      ⟨(waveSemigroup a V ha hV).realOperator t U₀, hcl.mem_domain ht⟩) =
      TauCeti.h2SecondDerivL (domainPosH2 ((waveSemigroup a V ha hV).realOperator t U₀)
          (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t)) -
        hV.mulL2CLM (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))) -
        ha.mulL2CLM (waveVel ((waveSemigroup a V ha hV).realOperator t U₀)) := by
    rw [waveGenerator_apply, waveVel_wavePair]
  rwa [← heq]

/-- Continuity of `t ↦ h2SecondDerivL (domainPosH2 (U t) _)` on `[0, ∞)` along a classical orbit
starting in `waveGeneratorDomain`. -/
theorem continuousOn_h2SecondDerivL_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : waveGeneratorDomain) :
    ContinuousOn (fun t ↦ TauCeti.h2SecondDerivL (domainPosH2
      ((waveSemigroup a V ha hV).realOperator t U₀)
      (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t))) (Set.Ici 0) := by
  set S := waveSemigroup a V ha hV
  have hU₀S : U₀.1 ∈ S.domain := (waveSemigroup_domain a V ha hV).symm ▸ U₀.2
  have hU₀G : U₀.1 ∈ S.generator.domain := S.generator_domain.symm ▸ hU₀S
  set Z : WavePhase := S.generator ⟨U₀.1, hU₀G⟩
  have hcontZ : ContinuousOn (fun t ↦ waveVel (S.realOperator t Z)) (Set.Ici 0) :=
    waveVel.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici Z)
  have hcontU : ContinuousOn (fun t ↦ S.realOperator t U₀) (Set.Ici 0) :=
    S.realOperator_continuousOn_Ici U₀.1
  have hcontV : ContinuousOn
      (fun t ↦ hV.mulL2CLM (TauCeti.h1ValueL (wavePos (S.realOperator t U₀))) +
        ha.mulL2CLM (waveVel (S.realOperator t U₀))) (Set.Ici 0) :=
    ((hV.mulL2CLM.comp (TauCeti.h1ValueL.comp wavePos)).continuous.comp_continuousOn hcontU).add
      ((ha.mulL2CLM.comp waveVel).continuous.comp_continuousOn hcontU)
  refine (hcontZ.add hcontV).congr fun t _ ↦ ?_
  have ht_dom : S.realOperator t U₀.1 ∈ (waveGenerator a V ha hV).domain := by
    rw [waveGenerator_domain]
    exact waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t
  have hmap : S.realOperator t Z = waveGenerator a V ha hV ⟨S.realOperator t U₀.1, ht_dom⟩ := by
    have h1 := (S.realOperator_generator_map ⟨U₀.1, hU₀S⟩ (s := t)).symm
    have hcon := LinearPMap.congr_fun (waveSemigroup_generator a V ha hV)
      (S.generator_domain.symm ▸ S.realOperator_mem_domain hU₀S) ht_dom
    exact h1.trans hcon
  change TauCeti.h2SecondDerivL (domainPosH2 (S.realOperator t U₀) _) =
    waveVel (S.realOperator t Z) +
      (hV.mulL2CLM (TauCeti.h1ValueL (wavePos (S.realOperator t U₀))) +
        ha.mulL2CLM (waveVel (S.realOperator t U₀)))
  rw [hmap, waveGenerator_apply, waveVel_wavePair]
  abel

/-- Along a classical orbit starting in `waveGeneratorDomain`, the spatial derivative
`t ↦ h1DerivL (wavePos (U(t)))` is differentiable within `[0, ∞)` with derivative
`h1DerivL (domainVelH1 (U t) _)`. -/
theorem hasDerivWithinAt_h1DerivL_wavePos_classical (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : waveGeneratorDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ TauCeti.h1DerivL (wavePos ((waveSemigroup a V ha hV).realOperator s U₀)))
      (TauCeti.h1DerivL (domainVelH1 ((waveSemigroup a V ha hV).realOperator t U₀)
        (waveSemigroup_realOperator_mem_domain a V ha hV U₀.2 t))) (Set.Ici 0) t :=
  TauCeti.h1DerivL.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_wavePos_classical a V ha hV U₀ ht)

/-- For any inhomogeneous mild solution `U` of the damped wave equation with forcing
`(0, f(t))`, `wavePos (U t)` is continuous on `[0, ∞)` into `H¹(ℝ)` and `waveVel (U t)` is
continuous on `[0, ∞)` into `L²(ℝ)`. -/
theorem continuousOn_components_of_isInhomogeneousMildSolution (a V : ℝ → ℝ) (ha : IsBC a)
    (hV : IsBC V) {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : TauCeti.Semigroups.IsInhomogeneousMildSolution (waveGenerator a V ha hV)
      (fun t ↦ wavePair 0 (f t)) U₀ U) :
    ContinuousOn (fun t ↦ wavePos (U t)) (Set.Ici 0) ∧
      ContinuousOn (fun t ↦ waveVel (U t)) (Set.Ici 0) :=
  ⟨wavePos.continuous.comp_continuousOn hU.continuousOn,
   waveVel.continuous.comp_continuousOn hU.continuousOn⟩

/-- Any inhomogeneous mild solution `U` with forcing `(0, f(t))` satisfies
`u ∈ C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` with
`d/dt (h1ValueL (wavePos (U t))) = waveVel (U t)`. -/
theorem hasDerivWithinAt_h1ValueL_wavePos_of_isInhomogeneousMildSolution (a V : ℝ → ℝ)
    (ha : IsBC a) (hV : IsBC V) {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {U₀ : WavePhase}
    {U : ℝ → WavePhase}
    (hU : TauCeti.Semigroups.IsInhomogeneousMildSolution (waveGenerator a V ha hV)
      (fun t ↦ wavePair 0 (f t)) U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ TauCeti.h1ValueL (wavePos (U s))) (waveVel (U t)) (Set.Ici 0) t := by
  have hint_eq : ∀ r : ℝ, 0 ≤ r →
      TauCeti.h1ValueL (wavePos (U r)) =
        TauCeti.h1ValueL (wavePos U₀) + ∫ s in (0 : ℝ)..r, waveVel (U s) := fun r hr ↦ by
    have hUr := hU.map_integral_eq hr
    have hpos := congrArg wavePos hUr
    rw [waveGenerator_apply, wavePos_wavePair, map_sub, map_sub] at hpos
    have hint_vel :
        TauCeti.h1ValueL (domainVelH1 (∫ s in Set.Ioc 0 r, U s)
          ((waveGenerator_domain a V ha hV) ▸ hU.integral_mem_domain hr)) =
          ∫ s in Set.Ioc 0 r, waveVel (U s) := by
      rw [h1ValueL_domainVelH1]
      have hUint : IntegrableOn U (Set.Ioc 0 r) volume :=
        (hU.continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      exact (waveVel.integral_comp_comm hUint).symm
    have hpos_val : TauCeti.h1ValueL (wavePos (∫ s in Set.Ioc 0 r, wavePair 0 (f s))) = 0 := by
      have hff : IntegrableOn (fun s ↦ wavePair 0 (f s)) (Set.Ioc 0 r) volume :=
        (hU.continuousOn_forcing.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      rw [← wavePos.integral_comp_comm hff]
      simp only [wavePos_wavePair, integral_zero, map_zero]
    have heq1 := congrArg TauCeti.h1ValueL hpos
    rw [hint_vel, map_sub, map_sub, hpos_val, sub_zero,
      ← intervalIntegral.integral_of_le hr] at heq1
    exact eq_add_of_sub_eq' heq1.symm
  have hv_cont : ContinuousOn (fun s ↦ waveVel (U s)) (Set.Ici 0) :=
    waveVel.continuous.comp_continuousOn hU.continuousOn
  have hiiv : IntervalIntegrable (fun s ↦ waveVel (U s)) volume 0 t :=
    (hv_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hprim : HasDerivWithinAt (fun r ↦ TauCeti.h1ValueL (wavePos U₀) +
      ∫ s in (0 : ℝ)..r, waveVel (U s)) (waveVel (U t)) (Set.Ici 0) t := by
    have hI : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, waveVel (U s))
        (waveVel (U t)) (Set.Ici 0) t := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · exact intervalIntegral.integral_hasDerivWithinAt_right hiiv
          ((hv_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi 0) ((hv_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      · exact (intervalIntegral.integral_hasDerivAt_right hiiv
          ((hv_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
          ((hv_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
    have hC : HasDerivWithinAt (fun _ : ℝ ↦ TauCeti.h1ValueL (wavePos U₀)) 0 (Set.Ici 0) t :=
      hasDerivWithinAt_const t (Set.Ici 0) (TauCeti.h1ValueL (wavePos U₀))
    convert hC.add hI using 1
    simp only [zero_add]
  exact hprim.congr hint_eq (hint_eq t ht)

/-- Every mild orbit `U(t) = S(t) U₀` of `waveSemigroup` satisfies
`u ∈ C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` with
`d/dt (h1ValueL (wavePos (U t))) = waveVel (U t)`. -/
theorem hasDerivWithinAt_h1ValueL_wavePos_waveSemigroup (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator s U₀)))
      (waveVel ((waveSemigroup a V ha hV).realOperator t U₀)) (Set.Ici 0) t := by
  have hm := (waveSemigroup_isMildSolution a V ha hV U₀).isInhomogeneousMildSolution_zero
  have hm' : TauCeti.Semigroups.IsInhomogeneousMildSolution (waveGenerator a V ha hV)
      (fun _ ↦ wavePair (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
        (0 : Lp ℝ 2 (volume : Measure ℝ)))
      U₀ (fun s ↦ (waveSemigroup a V ha hV).realOperator s U₀) := by
    simpa only [Pi.zero_def, wavePair_zero] using hm
  exact hasDerivWithinAt_h1ValueL_wavePos_of_isInhomogeneousMildSolution a V ha hV hm' ht


end Papers.arxiv_2302_08114
