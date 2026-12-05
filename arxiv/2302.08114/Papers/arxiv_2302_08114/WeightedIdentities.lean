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

public import Papers.arxiv_2302_08114.Semigroup
public import Papers.arxiv_2302_08114.WeightedL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2302_08114.WeightedApprox
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Time-Integrated Wave Trajectory and Weighted `L²` Energy Estimate

Constructs `W(t) = ∫₀ᵗ U(s) ds` and `v(t) = wavePos (W t)` along a mild trajectory
`U(t) = S(t) U₀`, derives the integrated wave equation, proves the time-integrated energy
identity, and establishes the Cauchy–Schwarz absorption and weighted `L²`-plus-damping bound.

## Main declarations

* `waveSemigroupIntegral`, `waveSemigroupIntegral_mem_domain`,
  `hasDerivWithinAt_waveSemigroupIntegral`.
* `integratedPos`, `integratedPos_zero`, `hasDerivWithinAt_integratedPos`, `integratedPosH2`,
  `waveGenerator_integrated_eq`.
* `hasDerivWithinAt_integratedEnergy`, `integrated_energy_identity`.
* `abs_inner_h1ValueL_add_mulL2CLM_le`, `abs_inner_integratedPos_le`.
* `l2_norm_and_damping_integral_le_of_memWeightedL2`, `l2_norm_sq_add_damping_integral_le`,
  `l2_norm_sq_add_damping_integral_le_classical`, `l2_norm_sq_add_damping_integral_le_testPair`.

## Source correspondence

* `main.tex` (`arXiv:2302.08114`, compiled lines 417–454,
  Section 2 `\label{lemma 2.5}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### 1. Time-Integrated Trajectory and Integrated Equation -/

/-- Time-integrated state `W(t) = ∫ s in (0, t], S(s) U₀` in `WavePhase`. -/
def waveSemigroupIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    (t : ℝ) : WavePhase :=
  ∫ s in Set.Ioc 0 t, (waveSemigroup a V ha hV).realOperator s U₀

theorem waveSemigroupIntegral_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    (t : ℝ) : waveSemigroupIntegral a V ha hV U₀ t =
      ∫ s in Set.Ioc 0 t, (waveSemigroup a V ha hV).realOperator s U₀ := (rfl)

/-- For nonpositive times `t ≤ 0`, `waveSemigroupIntegral` vanishes. -/
theorem waveSemigroupIntegral_of_nonpos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : t ≤ 0) : waveSemigroupIntegral a V ha hV U₀ t = 0 := by
  rw [waveSemigroupIntegral_def, Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- At `t = 0`, `waveSemigroupIntegral` vanishes. -/
@[simp, grind =]
theorem waveSemigroupIntegral_zero (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase) :
    waveSemigroupIntegral a V ha hV U₀ 0 = 0 :=
  waveSemigroupIntegral_of_nonpos a V ha hV U₀ le_rfl

/-- Interval-integral representation of `waveSemigroupIntegral` for `t ≥ 0`. -/
theorem waveSemigroupIntegral_eq_intervalIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : waveSemigroupIntegral a V ha hV U₀ t =
      ∫ s in (0 : ℝ)..t, (waveSemigroup a V ha hV).realOperator s U₀ := by
  rw [waveSemigroupIntegral_def, intervalIntegral.integral_of_le ht]

/-- For every `t ≥ 0`, `waveSemigroupIntegral` lies in `waveGeneratorDomain = H²(ℝ) × H¹(ℝ)`. -/
theorem waveSemigroupIntegral_mem_domain (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    waveSemigroupIntegral a V ha hV U₀ t ∈ waveGeneratorDomain := by
  rw [waveSemigroupIntegral_def, ← waveGenerator_domain a V ha hV]
  exact (waveSemigroup_isMildSolution a V ha hV U₀).integral_mem_domain ht

/-- Differentiability within `[0, ∞)` of `t ↦ W(t)` with derivative `S(t) U₀`. -/
theorem hasDerivWithinAt_waveSemigroupIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (waveSemigroupIntegral a V ha hV U₀)
      ((waveSemigroup a V ha hV).realOperator t U₀) (Set.Ici 0) t := by
  set S := waveSemigroup a V ha hV
  have hcont : ContinuousOn (fun s ↦ S.realOperator s U₀) (Set.Ici 0) :=
    S.realOperator_continuousOn_Ici U₀
  have hiiv : IntervalIntegrable (fun s ↦ S.realOperator s U₀) volume 0 t :=
    (hcont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hI : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, S.realOperator s U₀)
      (S.realOperator t U₀) (Set.Ici 0) t := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact intervalIntegral.integral_hasDerivWithinAt_right hiiv
        ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0) ((hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    · exact (intervalIntegral.integral_hasDerivAt_right hiiv
        ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
        ((hcont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
  exact hI.congr (fun _ hs ↦ waveSemigroupIntegral_eq_intervalIntegral a V ha hV U₀ hs)
    (waveSemigroupIntegral_eq_intervalIntegral a V ha hV U₀ ht)

/-- Continuity of `t ↦ W(t)` on `[0, ∞)`. -/
theorem continuousOn_waveSemigroupIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) : ContinuousOn (waveSemigroupIntegral a V ha hV U₀) (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_waveSemigroupIntegral a V ha hV U₀ ht).continuousWithinAt

/-- Time-integrated displacement `v(t) = wavePos (W t) ∈ H¹(ℝ)`. -/
def integratedPos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase) (t : ℝ) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  wavePos (waveSemigroupIntegral a V ha hV U₀ t)

theorem integratedPos_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase) (t : ℝ) :
    integratedPos a V ha hV U₀ t = wavePos (waveSemigroupIntegral a V ha hV U₀ t) := (rfl)

/-- For nonpositive times `t ≤ 0`, `integratedPos` vanishes. -/
theorem integratedPos_of_nonpos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    {t : ℝ} (ht : t ≤ 0) : integratedPos a V ha hV U₀ t = 0 := by
  rw [integratedPos_def, waveSemigroupIntegral_of_nonpos a V ha hV U₀ ht, map_zero]

/-- At `t = 0`, `integratedPos` vanishes. -/
@[simp, grind =]
theorem integratedPos_zero (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase) :
    integratedPos a V ha hV U₀ 0 = 0 := integratedPos_of_nonpos a V ha hV U₀ le_rfl

/-- Differentiability within `[0, ∞)` of `t ↦ v(t) ∈ H¹(ℝ)` with derivative `u(t)`. -/
theorem hasDerivWithinAt_integratedPos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (integratedPos a V ha hV U₀)
      (wavePos ((waveSemigroup a V ha hV).realOperator t U₀)) (Set.Ici 0) t := by
  rw [show integratedPos a V ha hV U₀ = fun s ↦ wavePos (waveSemigroupIntegral a V ha hV U₀ s)
    from funext (integratedPos_def a V ha hV U₀)]
  exact wavePos.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_waveSemigroupIntegral a V ha hV U₀ ht)

/-- Continuity of `t ↦ v(t) ∈ H¹(ℝ)` on `[0, ∞)`. -/
theorem continuousOn_integratedPos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase) :
    ContinuousOn (integratedPos a V ha hV U₀) (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_integratedPos a V ha hV U₀ ht).continuousWithinAt

/-- Differentiability within `[0, ∞)` of `t ↦ v'(t) ∈ L²(ℝ)` with derivative `u'(t)`. -/
theorem hasDerivWithinAt_h1DerivL_integratedPos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ TauCeti.h1DerivL (integratedPos a V ha hV U₀ s))
      (TauCeti.h1DerivL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))) (Set.Ici 0) t :=
  TauCeti.h1DerivL.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_integratedPos a V ha hV U₀ ht)

/-- Differentiability within `[0, ∞)` of `t ↦ √V₊ v(t) ∈ L²(ℝ)` with derivative `√V₊ u(t)`. -/
theorem hasDerivWithinAt_sqrtPotentialMul_integratedPos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ sqrtPotentialMul V hV (integratedPos a V ha hV U₀ s))
      (sqrtPotentialMul V hV (wavePos ((waveSemigroup a V ha hV).realOperator t U₀)))
      (Set.Ici 0) t :=
  (sqrtPotentialMul V hV).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_integratedPos a V ha hV U₀ ht)

/-- Canonical `H²(ℝ)` lift of the time-integrated displacement `v(t)` for `t ≥ 0`. -/
def integratedPosH2 (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    {t : ℝ} (ht : 0 ≤ t) : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  domainPosH2 (waveSemigroupIntegral a V ha hV U₀ t)
    (waveSemigroupIntegral_mem_domain a V ha hV U₀ ht)

theorem integratedPosH2_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    {t : ℝ} (ht : 0 ≤ t) : integratedPosH2 a V ha hV U₀ ht = domainPosH2
      (waveSemigroupIntegral a V ha hV U₀ t)
      (waveSemigroupIntegral_mem_domain a V ha hV U₀ ht) := (rfl)

@[grind =]
theorem h2ToH1L_integratedPosH2 (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.h2ToH1L (integratedPosH2 a V ha hV U₀ ht) = integratedPos a V ha hV U₀ t := by
  rw [integratedPosH2_def, integratedPos_def, h2ToH1L_domainPosH2]

@[grind =]
theorem h2ValueL_integratedPosH2 (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    {t : ℝ} (ht : 0 ≤ t) : TauCeti.h2ValueL (integratedPosH2 a V ha hV U₀ ht) =
      TauCeti.h1ValueL (integratedPos a V ha hV U₀ t) := by
  rw [TauCeti.h2ValueL_apply, h2ToH1L_integratedPosH2]

@[grind =]
theorem h2DerivL_integratedPosH2 (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (U₀ : WavePhase)
    {t : ℝ} (ht : 0 ≤ t) : TauCeti.h2DerivL (integratedPosH2 a V ha hV U₀ ht) =
      TauCeti.h1DerivL (integratedPos a V ha hV U₀ t) := by
  rw [TauCeti.h2DerivL_apply, h2ToH1L_integratedPosH2]

/-- Interval-integral formula for `TauCeti.h1ValueL (integratedPos ... t)` when `t ≥ 0`. -/
theorem h1ValueL_integratedPos_eq_intervalIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : TauCeti.h1ValueL (integratedPos a V ha hV U₀ t) =
      ∫ s in (0 : ℝ)..t,
        TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator s U₀)) := by
  have hcont := (waveSemigroup a V ha hV).realOperator_continuousOn_Ici U₀
  have hsub := uIcc_of_le ht ▸ (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  have hpos_iiv : IntervalIntegrable
      (fun s ↦ wavePos ((waveSemigroup a V ha hV).realOperator s U₀)) volume 0 t :=
    ((wavePos.continuous.comp_continuousOn hcont).mono hsub).intervalIntegrable
  rw [integratedPos_def, waveSemigroupIntegral_eq_intervalIntegral a V ha hV U₀ ht,
    ← wavePos.intervalIntegral_comp_comm ((hcont.mono hsub).intervalIntegrable),
    ← TauCeti.h1ValueL.intervalIntegral_comp_comm hpos_iiv]

/-- Mild generator relation `A(W(t)) = S(t) U₀ - U₀` for `t ≥ 0`. -/
theorem waveGenerator_waveSemigroupIntegral_eq (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : waveGenerator a V ha hV
      ⟨waveSemigroupIntegral a V ha hV U₀ t,
        (waveGenerator_domain a V ha hV).symm ▸
          waveSemigroupIntegral_mem_domain a V ha hV U₀ ht⟩ =
      (waveSemigroup a V ha hV).realOperator t U₀ - U₀ :=
  (congrArg (waveGenerator a V ha hV)
    (Subtype.ext (waveSemigroupIntegral_def a V ha hV U₀ t))).trans
    ((waveSemigroup_isMildSolution a V ha hV U₀).map_integral_eq_sub ht)

/-- First-component relation `domainVelH1 (W t) _ = u(t) - u₀` for `t ≥ 0`. -/
theorem domainVelH1_waveSemigroupIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : domainVelH1 (waveSemigroupIntegral a V ha hV U₀ t)
      (waveSemigroupIntegral_mem_domain a V ha hV U₀ ht) =
      wavePos ((waveSemigroup a V ha hV).realOperator t U₀) - wavePos U₀ := by
  have h := congrArg wavePos (waveGenerator_waveSemigroupIntegral_eq a V ha hV U₀ ht)
  rwa [waveGenerator_apply, wavePos_wavePair, map_sub] at h

/-- Velocity component of `W(t)` equals `h1ValueL (u(t)) - h1ValueL (u₀)` for `t ≥ 0`. -/
theorem waveVel_waveSemigroupIntegral (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) : waveVel (waveSemigroupIntegral a V ha hV U₀ t) =
      TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀)) -
        TauCeti.h1ValueL (wavePos U₀) := by
  rw [← h1ValueL_domainVelH1 _ (waveSemigroupIntegral_mem_domain a V ha hV U₀ ht),
    domainVelH1_waveSemigroupIntegral a V ha hV U₀ ht, map_sub]

private lemma waveVel_rearr {G : Type*} [AddCommGroup G] (v v₀ L₁ L₂ L₃ L₄ : G)
    (h : L₁ - L₂ - (L₃ - L₄) = v - v₀) : v = L₁ - L₂ - L₃ + (v₀ + L₄) := by
  rw [← sub_add_cancel v v₀, ← h]; abel

/-- Integrated wave equation relating `u_t(t) = v_{tt}(t)` to `v''(t) - V v(t) - a u(t) + u₁ +
a u₀` for every mild trajectory and `t ≥ 0`. -/
theorem waveGenerator_integrated_eq (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    waveVel ((waveSemigroup a V ha hV).realOperator t U₀) =
      TauCeti.h2SecondDerivL (integratedPosH2 a V ha hV U₀ ht) -
        hV.mulL2CLM (TauCeti.h2ValueL (integratedPosH2 a V ha hV U₀ ht)) -
        ha.mulL2CLM (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))) +
        (waveVel U₀ + ha.mulL2CLM (TauCeti.h1ValueL (wavePos U₀))) := by
  have hvel := congrArg waveVel (waveGenerator_waveSemigroupIntegral_eq a V ha hV U₀ ht)
  rw [waveGenerator_apply, waveVel_wavePair, map_sub] at hvel
  dsimp only at hvel
  rw [domainPosH2_congr _ (waveSemigroupIntegral_mem_domain a V ha hV U₀ ht),
    ← integratedPosH2_def a V ha hV U₀ ht, ← integratedPos_def,
    ← h2ValueL_integratedPosH2 a V ha hV U₀ ht,
    waveVel_waveSemigroupIntegral a V ha hV U₀ ht, map_sub] at hvel
  exact waveVel_rearr _ _ _ _ _ _ hvel

/-! ### 2. Exact Time-Integrated Energy Identity -/

/-- Pairing identity `⟪√V u, √V w⟫_{L²} = ⟪V u, w⟫_{L²}` for nonnegative bounded
continuous `V`. -/
theorem inner_sqrtPotentialMul_eq_inner_mulL2CLM {V : ℝ → ℝ} (hV : IsBC V)
    (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (u w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (sqrtPotentialMul V hV u) (sqrtPotentialMul V hV w) =
      inner ℝ (hV.mulL2CLM (TauCeti.h1ValueL u)) (TauCeti.h1ValueL w) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtPotentialMul_ae hV hV_nonneg u,
    coeFn_sqrtPotentialMul_ae hV hV_nonneg w,
    hV.coeFn_mulL2CLM_ae (TauCeti.h1ValueL u)] with x hu hw hVu
  simp only [RCLike.inner_apply, conj_trivial, hu, hw, hVu]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hV_nonneg x), mul_left_comm]

/-- Pairing identity `⟪a f, f⟫_{L²} = ∫ a(x) f(x)² dx` for bounded continuous `a`. -/
theorem inner_mulL2CLM_self {a : ℝ → ℝ} (ha : IsBC a) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (ha.mulL2CLM f) f = ∫ x : ℝ, a x * (f x) ^ 2 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_mulL2CLM_ae f] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]; ring

private lemma totalEnergy_zero_vel (V : ℝ → ℝ) (hV : IsBC V)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) : totalEnergy V hV u 0 =
      2⁻¹ * ‖TauCeti.h1DerivL u‖ ^ 2 + 2⁻¹ * ‖sqrtPotentialMul V hV u‖ ^ 2 := by
  rw [totalEnergy_def, norm_zero, zero_pow two_ne_zero, zero_add, mul_add]

private lemma deriv_inner_rearr (i_v i_d i_V i_a i_Z : ℝ)
    (hv : i_v = i_d - i_V - i_a + i_Z) : i_v + (-i_d) + i_V = -i_a + i_Z := by linarith

private lemma hasDerivWithinAt_integratedEnergy_aux
    {u v : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {vel : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {vH2 : ∀ {s : ℝ}, 0 ≤ s → TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2}
    (V : ℝ → ℝ) (hV : IsBC V) (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (a : ℝ → ℝ) (ha : IsBC a)
    (Z₀ : Lp ℝ 2 (volume : Measure ℝ))
    (hu : ∀ {s : ℝ}, 0 ≤ s →
      HasDerivWithinAt (fun r ↦ TauCeti.h1ValueL (u r)) (vel s) (Set.Ici 0) s)
    (hv : ∀ {s : ℝ}, 0 ≤ s → HasDerivWithinAt v (u s) (Set.Ici 0) s)
    (hvH2_val : ∀ {s : ℝ} (hs : 0 ≤ s), TauCeti.h2ValueL (vH2 hs) = TauCeti.h1ValueL (v s))
    (hvH2_deriv : ∀ {s : ℝ} (hs : 0 ≤ s), TauCeti.h2DerivL (vH2 hs) = TauCeti.h1DerivL (v s))
    (hpde : ∀ {s : ℝ} (hs : 0 ≤ s),
      vel s = TauCeti.h2SecondDerivL (vH2 hs) - hV.mulL2CLM (TauCeti.h2ValueL (vH2 hs)) -
        ha.mulL2CLM (TauCeti.h1ValueL (u s)) + Z₀) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ 2⁻¹ * ‖TauCeti.h1ValueL (u r)‖ ^ 2 + totalEnergy V hV (v r) 0)
      (-(∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) + inner ℝ (TauCeti.h1ValueL (u s)) Z₀)
      (Set.Ici 0) s := by
  have hinv2 : (2⁻¹ : ℝ) * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  have hd1 : HasDerivWithinAt (fun r ↦ 2⁻¹ * ‖TauCeti.h1ValueL (u r)‖ ^ 2)
      (inner ℝ (TauCeti.h1ValueL (u s)) (vel s)) (Set.Ici 0) s := by
    refine ((hu hs).norm_sq.const_mul (2⁻¹ : ℝ)).congr_deriv ?_
    rw [← mul_assoc, hinv2, one_mul]
  have hd2 : HasDerivWithinAt (fun r ↦ 2⁻¹ * ‖TauCeti.h1DerivL (v r)‖ ^ 2)
      (-inner ℝ (TauCeti.h1ValueL (u s)) (TauCeti.h2SecondDerivL (vH2 hs))) (Set.Ici 0) s := by
    refine ((TauCeti.h1DerivL.hasFDerivAt.comp_hasDerivWithinAt s
      (hv hs)).norm_sq.const_mul (2⁻¹ : ℝ)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hibp := TauCeti.inner_h2SecondDerivL_eq_neg_inner (vH2 hs) (u s)
    rw [hvH2_deriv hs] at hibp
    rw [real_inner_comm (TauCeti.h2SecondDerivL (vH2 hs)) (TauCeti.h1ValueL (u s)),
      hibp, neg_neg, ← mul_assoc, hinv2, one_mul]
  have hd3 : HasDerivWithinAt (fun r ↦ 2⁻¹ * ‖sqrtPotentialMul V hV (v r)‖ ^ 2)
      (inner ℝ (TauCeti.h1ValueL (u s)) (hV.mulL2CLM (TauCeti.h2ValueL (vH2 hs))))
      (Set.Ici 0) s := by
    refine (((sqrtPotentialMul V hV).hasFDerivAt.comp_hasDerivWithinAt s
      (hv hs)).norm_sq.const_mul (2⁻¹ : ℝ)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, hinv2, one_mul, inner_sqrtPotentialMul_eq_inner_mulL2CLM hV hV_nonneg,
      hvH2_val hs]
    exact real_inner_comm _ _
  have hfun : ∀ r : ℝ,
      2⁻¹ * ‖TauCeti.h1ValueL (u r)‖ ^ 2 + 2⁻¹ * ‖TauCeti.h1DerivL (v r)‖ ^ 2 +
          2⁻¹ * ‖sqrtPotentialMul V hV (v r)‖ ^ 2 =
        2⁻¹ * ‖TauCeti.h1ValueL (u r)‖ ^ 2 + totalEnergy V hV (v r) 0 := fun r ↦ by
    rw [totalEnergy_zero_vel, ← add_assoc]
  refine (((hd1.add hd2).add hd3).congr (fun r _ ↦ (hfun r).symm)
    (hfun s).symm).congr_deriv ?_
  have hinner := congrArg (inner ℝ (TauCeti.h1ValueL (u s))) (hpde hs)
  rw [inner_add_right, inner_sub_right, inner_sub_right,
    real_inner_comm (ha.mulL2CLM (TauCeti.h1ValueL (u s))) _, inner_mulL2CLM_self ha] at hinner
  exact deriv_inner_rearr _ _ _ _ _ hinner

/-- Time derivative of `2⁻¹ ‖u(s)‖_{L²}² + E(v(s), 0)` within `[0, ∞)` along any mild orbit. -/
theorem hasDerivWithinAt_integratedEnergy (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (U₀ : WavePhase) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt
      (fun r ↦ 2⁻¹ *
          ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator r U₀))‖ ^ 2 +
        totalEnergy V hV (integratedPos a V ha hV U₀ r) 0)
      (-(∫ x : ℝ, a x *
          (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator s U₀)) x) ^ 2) +
        inner ℝ (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator s U₀)))
          (waveVel U₀ + ha.mulL2CLM (TauCeti.h1ValueL (wavePos U₀))))
      (Set.Ici 0) s :=
  hasDerivWithinAt_integratedEnergy_aux V hV hV_nonneg a ha
    (waveVel U₀ + ha.mulL2CLM (TauCeti.h1ValueL (wavePos U₀)))
    (fun hr ↦ hasDerivWithinAt_h1ValueL_wavePos_waveSemigroup a V ha hV U₀ hr)
    (fun hr ↦ hasDerivWithinAt_integratedPos a V ha hV U₀ hr)
    (fun hr ↦ h2ValueL_integratedPosH2 a V ha hV U₀ hr)
    (fun hr ↦ h2DerivL_integratedPosH2 a V ha hV U₀ hr)
    (fun hr ↦ waveGenerator_integrated_eq a V ha hV U₀ hr) hs

private lemma integrated_energy_identity_aux
    {u v : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2} (V : ℝ → ℝ) (hV : IsBC V) (a : ℝ → ℝ)
    (ha : IsBC a) (Z₀ : Lp ℝ 2 (volume : Measure ℝ)) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hu_cont : ContinuousOn (fun s ↦ TauCeti.h1ValueL (u s)) (Set.Ici 0))
    (hu0 : u 0 = u₀) (hv0 : v 0 = 0)
    (hv_int : ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.h1ValueL (v t) = ∫ s in (0 : ℝ)..t, TauCeti.h1ValueL (u s))
    (hderiv : ∀ {s : ℝ}, 0 ≤ s →
      HasDerivWithinAt (fun r ↦ 2⁻¹ * ‖TauCeti.h1ValueL (u r)‖ ^ 2 + totalEnergy V hV (v r) 0)
        (-(∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) +
          inner ℝ (TauCeti.h1ValueL (u s)) Z₀) (Set.Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    2⁻¹ * ‖TauCeti.h1ValueL (u t)‖ ^ 2 + 2⁻¹ * ‖TauCeti.h1DerivL (v t)‖ ^ 2 +
      2⁻¹ * ‖sqrtPotentialMul V hV (v t)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2 =
      2⁻¹ * ‖TauCeti.h1ValueL u₀‖ ^ 2 + inner ℝ (TauCeti.h1ValueL (v t)) Z₀ := by
  have hsub : uIcc 0 t ⊆ Ici 0 := uIcc_of_le ht ▸ Icc_subset_Ici_self
  have hd_cont : ContinuousOn
      (fun s ↦ ∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) (Set.Ici 0) := by
    rw [show (fun s ↦ ∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) =
        fun s ↦ inner ℝ (ha.mulL2CLM (TauCeti.h1ValueL (u s))) (TauCeti.h1ValueL (u s)) from
      funext fun s ↦ (inner_mulL2CLM_self ha _).symm]
    exact (ha.mulL2CLM.continuous.comp_continuousOn hu_cont).inner hu_cont
  have hd_iiv : IntervalIntegrable
      (fun s ↦ ∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) volume 0 t :=
    (hd_cont.mono hsub).intervalIntegrable
  have hc_iiv : IntervalIntegrable (fun s ↦ inner ℝ (TauCeti.h1ValueL (u s)) Z₀) volume 0 t :=
    ((hu_cont.inner continuousOn_const).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (ContinuousOn.mono (fun _ hs ↦ (hderiv hs).continuousWithinAt) Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv hs.1.le).mono (Ioi_subset_Ici hs.1.le)) (hd_iiv.neg.add hc_iiv)
  have hsplit : (∫ s in (0 : ℝ)..t, -(∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) +
        inner ℝ (TauCeti.h1ValueL (u s)) Z₀) =
      -(∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x * (TauCeti.h1ValueL (u s) x) ^ 2) +
        ∫ s in (0 : ℝ)..t, inner ℝ (TauCeti.h1ValueL (u s)) Z₀ := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_add hd_iiv.neg hc_iiv
  have hc_int : (∫ s in (0 : ℝ)..t, inner ℝ (TauCeti.h1ValueL (u s)) Z₀) =
      inner ℝ (TauCeti.h1ValueL (v t)) Z₀ := by
    let L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ := innerSL ℝ Z₀
    have hL_eq : (fun s ↦ inner ℝ (TauCeti.h1ValueL (u s)) Z₀) =
        fun s ↦ L (TauCeti.h1ValueL (u s)) :=
      funext fun s ↦ (real_inner_comm _ _).trans (innerSL_apply_apply ℝ Z₀ _).symm
    rw [hL_eq, L.intervalIntegral_comp_comm ((hu_cont.mono hsub).intervalIntegrable), ← hv_int ht,
      innerSL_apply_apply]
    exact real_inner_comm _ _
  have hΦ0 : 2⁻¹ * ‖TauCeti.h1ValueL (u 0)‖ ^ 2 + totalEnergy V hV (v 0) 0 =
      2⁻¹ * ‖TauCeti.h1ValueL u₀‖ ^ 2 := by rw [hu0, hv0, totalEnergy_zero, add_zero]
  have hΦt : 2⁻¹ * ‖TauCeti.h1ValueL (u t)‖ ^ 2 + totalEnergy V hV (v t) 0 =
      2⁻¹ * ‖TauCeti.h1ValueL (u t)‖ ^ 2 + 2⁻¹ * ‖TauCeti.h1DerivL (v t)‖ ^ 2 +
        2⁻¹ * ‖sqrtPotentialMul V hV (v t)‖ ^ 2 := by rw [totalEnergy_zero_vel, ← add_assoc]
  rw [hsplit, hc_int, hΦt, hΦ0] at hftc
  have hrearr : ∀ A B C D A₀ I : ℝ,
      -D + I = A + B + C - A₀ → A + B + C + D = A₀ + I := fun _ _ _ _ _ _ h ↦ by linarith
  exact hrearr _ _ _ _ _ _ hftc

/-- Exact time-integrated energy identity for all initial data `U₀ : WavePhase` and `t ≥ 0`. -/
theorem integrated_energy_identity (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (hV_nonneg : ∀ x : ℝ, 0 ≤ V x) (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    2⁻¹ * ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))‖ ^ 2 +
      2⁻¹ * ‖TauCeti.h1DerivL (integratedPos a V ha hV U₀ t)‖ ^ 2 +
      2⁻¹ * ‖sqrtPotentialMul V hV (integratedPos a V ha hV U₀ t)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator s U₀)) x) ^ 2 =
      2⁻¹ * ‖TauCeti.h1ValueL (wavePos U₀)‖ ^ 2 +
        inner ℝ (TauCeti.h1ValueL (integratedPos a V ha hV U₀ t))
          (waveVel U₀ + ha.mulL2CLM (TauCeti.h1ValueL (wavePos U₀))) :=
  integrated_energy_identity_aux V hV a ha
    (waveVel U₀ + ha.mulL2CLM (TauCeti.h1ValueL (wavePos U₀))) (wavePos U₀)
    ((TauCeti.h1ValueL.comp wavePos).continuous.comp_continuousOn
      ((waveSemigroup a V ha hV).realOperator_continuousOn_Ici U₀))
    (congrArg wavePos ((waveSemigroup a V ha hV).realOperator_zero_apply U₀))
    (integratedPos_zero a V ha hV U₀)
    (fun hr ↦ h1ValueL_integratedPos_eq_intervalIntegral a V ha hV U₀ hr)
    (fun hr ↦ hasDerivWithinAt_integratedEnergy a V ha hV hV_nonneg U₀ hr) ht

/-! ### 3. Weighted Cauchy–Schwarz / Young Absorption -/

private lemma memLp_invSqrt_data {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁) :
    MemLp (fun x : ℝ ↦ (u₁ x + a x * TauCeti.h1ValueL u₀ x) / Real.sqrt (V x)) 2
      (volume : Measure ℝ) := by
  have hinv_m : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sqrt (V x))⁻¹) volume :=
    (hV.isBC.continuous.sqrt.inv₀ fun x ↦
      (Real.sqrt_pos.mpr (hV.pos x)).ne').measurable.aestronglyMeasurable
  have hnum_m : AEStronglyMeasurable (fun x : ℝ ↦ u₁ x + a x * TauCeti.h1ValueL u₀ x) volume :=
    (Lp.aestronglyMeasurable u₁).add (ha.isBC.continuous.measurable.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (TauCeti.h1ValueL u₀)))
  have hf_m : AEStronglyMeasurable
      (fun x : ℝ ↦ (u₁ x + a x * TauCeti.h1ValueL u₀ x) / Real.sqrt (V x)) volume := by
    simp_rw [div_eq_mul_inv]; exact hnum_m.mul hinv_m
  refine (memLp_two_iff_integrable_sq hf_m).mpr
    ((integrable_invSqrtPotIntegrand ha hV hu₀ hu₁).congr (Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [invSqrtPotIntegrand_def, div_pow, Real.sq_sqrt (hV.nonneg x)]

/-- Weighted Cauchy–Schwarz and Young absorption bound for `⟪w, u₁ + a u₀⟫_{L²}`. -/
theorem abs_inner_h1ValueL_add_mulL2CLM_le {a V : ℝ → ℝ} (ha : IsDampingA1 a)
    (hV : IsPotentialV1 V) {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀)) (hu₁ : MemWeightedL2 V u₁)
    (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    |inner ℝ (TauCeti.h1ValueL w) (u₁ + ha.isBC.mulL2CLM (TauCeti.h1ValueL u₀))| ≤
      invSqrtPotNormSq a V u₀ u₁ + 4⁻¹ * ‖sqrtPotentialMul V hV.isBC w‖ ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (u₁ x + a x * TauCeti.h1ValueL u₀ x) / Real.sqrt (V x)
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (V x) * TauCeti.h1ValueL w x
  have hinner_eq : inner ℝ (TauCeti.h1ValueL w) (u₁ + ha.isBC.mulL2CLM (TauCeti.h1ValueL u₀)) =
      ∫ x : ℝ, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁ (ha.isBC.mulL2CLM (TauCeti.h1ValueL u₀)),
      ha.isBC.coeFn_mulL2CLM_ae (TauCeti.h1ValueL u₀)] with x hadd hmul
    simp only [RCLike.inner_apply, conj_trivial, hadd, Pi.add_apply, hmul, f, g]
    field_simp [(Real.sqrt_pos.mpr (hV.pos x)).ne']
  have hf_sq : ∫ x : ℝ, f x ^ 2 = invSqrtPotNormSq a V u₀ u₁ := by
    rw [invSqrtPotNormSq_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [f]; rw [invSqrtPotIntegrand_def, div_pow, Real.sq_sqrt (hV.nonneg x)])
  have hg_sq : ∫ x : ℝ, g x ^ 2 = ‖sqrtPotentialMul V hV.isBC w‖ ^ 2 := by
    rw [norm_sq_sqrtPotentialMul_eq_integral hV.isBC hV.nonneg w]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g]; rw [mul_pow, Real.sq_sqrt (hV.nonneg x)])
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_invSqrt_data ha hV hu₀ hu₁)
    ((Lp.memLp (sqrtPotentialMul V hV.isBC w)).ae_eq
      (coeFn_sqrtPotentialMul_ae hV.isBC hV.nonneg w))
  rw [← hinner_eq, hf_sq, hg_sq] at hcs
  have hI_nn : 0 ≤ invSqrtPotNormSq a V u₀ u₁ := invSqrtPotNormSq_nonneg hV.nonneg u₀ u₁
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hI_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hsq : 0 ≤ (Real.sqrt (invSqrtPotNormSq a V u₀ u₁) -
      2⁻¹ * ‖sqrtPotentialMul V hV.isBC w‖) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hI_nn]

/-- Weighted Cauchy–Schwarz and Young absorption bound specialized to `integratedPos`. -/
theorem abs_inner_integratedPos_le {a V : ℝ → ℝ} (ha : IsDampingA1 a) (hV : IsPotentialV1 V)
    {U₀ : WavePhase} (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)))
    (hu₁ : MemWeightedL2 V (waveVel U₀)) (t : ℝ) :
    |inner ℝ (TauCeti.h1ValueL (integratedPos a V ha.isBC hV.isBC U₀ t))
        (waveVel U₀ + ha.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U₀)))| ≤
      invSqrtPotNormSq a V (wavePos U₀) (waveVel U₀) +
        4⁻¹ * ‖sqrtPotentialMul V hV.isBC (integratedPos a V ha.isBC hV.isBC U₀ t)‖ ^ 2 :=
  abs_inner_h1ValueL_add_mulL2CLM_le ha hV hu₀ hu₁ (integratedPos a V ha.isBC hV.isBC U₀ t)

/-! ### 4. Weighted `L²` and Damping Integral Bounds -/

/-- Sharp weighted `L²`-plus-damping estimate along any mild orbit starting in
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`. -/
theorem l2_norm_and_damping_integral_le_of_memWeightedL2 {a V : ℝ → ℝ}
    (ha : IsDampingA1 a) (hV1 : IsPotentialV1 V) {U₀ : WavePhase}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)))
    (hu₁ : MemWeightedL2 V (waveVel U₀)) {t : ℝ} (ht : 0 ≤ t) :
    2⁻¹ * ‖TauCeti.h1ValueL
          (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀))‖ ^ 2 +
      2⁻¹ * ‖TauCeti.h1DerivL (integratedPos a V ha.isBC hV1.isBC U₀ t)‖ ^ 2 +
      4⁻¹ * ‖sqrtPotentialMul V hV1.isBC (integratedPos a V ha.isBC hV1.isBC U₀ t)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL
          (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s U₀)) x) ^ 2 ≤
      2⁻¹ * ‖TauCeti.h1ValueL (wavePos U₀)‖ ^ 2 +
        invSqrtPotNormSq a V (wavePos U₀) (waveVel U₀) := by
  have hid := integrated_energy_identity a V ha.isBC hV1.isBC hV1.nonneg U₀ ht
  have habs := abs_inner_integratedPos_le ha hV1 hu₀ hu₁ t
  linarith [le_abs_self (inner ℝ (TauCeti.h1ValueL (integratedPos a V ha.isBC hV1.isBC U₀ t))
    (waveVel U₀ + ha.isBC.mulL2CLM (TauCeti.h1ValueL (wavePos U₀))))]

/-- Combined `L²` norm squared plus time-integrated damping bound for any initial data in
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`. -/
theorem l2_norm_sq_add_damping_integral_le {a V : ℝ → ℝ}
    (ha : IsDampingA1 a) (hV1 : IsPotentialV1 V) {U₀ : WavePhase}
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)))
    (hu₁ : MemWeightedL2 V (waveVel U₀)) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀))‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL
          (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s U₀)) x) ^ 2 ≤
      2 * (‖TauCeti.h1ValueL (wavePos U₀)‖ ^ 2 +
        invSqrtPotNormSq a V (wavePos U₀) (waveVel U₀)) := by
  have hle := l2_norm_and_damping_integral_le_of_memWeightedL2 ha hV1 hu₀ hu₁ ht
  have hd_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
      (TauCeti.h1ValueL
        (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s U₀)) x) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _)
  linarith [sq_nonneg ‖TauCeti.h1DerivL (integratedPos a V ha.isBC hV1.isBC U₀ t)‖,
    sq_nonneg ‖sqrtPotentialMul V hV1.isBC (integratedPos a V ha.isBC hV1.isBC U₀ t)‖,
    sq_nonneg ‖TauCeti.h1ValueL (wavePos U₀)‖]

/-- Classical-domain specialization of the weighted `L²` and damping integral bound. -/
theorem l2_norm_sq_add_damping_integral_le_classical {a V : ℝ → ℝ}
    (ha : IsDampingA1 a) (hV1 : IsPotentialV1 V) (U₀ : waveGeneratorDomain)
    (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀.1)))
    (hu₁ : MemWeightedL2 V (waveVel U₀.1)) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.h1ValueL
        (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t U₀.1))‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL
          (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s U₀.1)) x) ^ 2 ≤
      2 * (‖TauCeti.h1ValueL (wavePos U₀.1)‖ ^ 2 +
        invSqrtPotNormSq a V (wavePos U₀.1) (waveVel U₀.1)) :=
  l2_norm_sq_add_damping_integral_le ha hV1 hu₀ hu₁ ht

/-- Smooth compactly supported test-pair specialization of the weighted `L²` and damping integral
bound, requiring no explicit weighted membership hypotheses. -/
theorem l2_norm_sq_add_damping_integral_le_testPair {a V : ℝ → ℝ}
    (ha : IsDampingA1 a) (hV1 : IsPotentialV1 V) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator t
        (testPairToWavePhase φ ψ)))‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, a x *
        (TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha.isBC hV1.isBC).realOperator s
          (testPairToWavePhase φ ψ))) x) ^ 2 ≤
      2 * (‖TauCeti.h1ValueL (ofTestFunctionH1 φ)‖ ^ 2 +
        invSqrtPotNormSq a V (ofTestFunctionH1 φ) (TauCeti.h1ValueL (ofTestFunctionH1 ψ))) := by
  have hpos0 : wavePos (testPairToWavePhase φ ψ) = ofTestFunctionH1 φ := by
    rw [testPairToWavePhase_def, wavePos_wavePair]
  have hvel0 : waveVel (testPairToWavePhase φ ψ) = TauCeti.h1ValueL (ofTestFunctionH1 ψ) := by
    rw [testPairToWavePhase_def, waveVel_wavePair]
  have hu₀ : MemWeightedL2 V (TauCeti.h1ValueL (wavePos (testPairToWavePhase φ ψ))) := by
    rw [hpos0, ofTestFunctionH1_def]
    exact memWeightedL2_h1ValueL_of_testFunction hV1.isBC.continuous hV1.pos φ
  have hu₁ : MemWeightedL2 V (waveVel (testPairToWavePhase φ ψ)) := by
    rw [hvel0, ofTestFunctionH1_def]
    exact memWeightedL2_h1ValueL_of_testFunction hV1.isBC.continuous hV1.pos ψ
  have hle := l2_norm_sq_add_damping_integral_le ha hV1 hu₀ hu₁ ht
  rwa [hpos0, hvel0] at hle

end Papers.arxiv_2302_08114
