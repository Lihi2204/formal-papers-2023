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

public import Papers.arxiv_2302_08114.LinearDecay
public import Papers.arxiv_2302_08114.SemilinearLocal

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Existence and Decay for the Semilinear Damped Wave Equation (Theorem 3.1)

Completes Section 3 of the paper by bridging compactly supported initial data to `L²(ℝ, w)`,
establishing the weighted Nemytskii `L²` estimates for the algebraic short-range potential
`exampleOnePotential`, running the continuity-bootstrap and iterative mild-extension proof of
global existence, uniqueness, `C([0, ∞); H¹) ∩ C¹([0, ∞); L²)` regularity, and decay for
supercritical powers `p > p*(β) = 5 + 2β` (Theorem 3.1), and providing a concrete non-degenerate
joint witness satisfying all standing hypotheses of Theorems 1.1 and 3.1.

## Main declarations

* Weighted compact-support & Duhamel bounds: `memWeightedL2_of_ae_abs_gt_eq_zero`,
  `memWeightedL2_of_isCompactlySupportedData`, `semilinear_duhamel_bounds`.
* Weighted Nemytskii estimates for `exampleOnePotential`:
  `invSqrtPotNorm_nemytskiiPower_exampleOnePotential_le`.
* Main global semilinear well-posedness and decay result: `theorem3_1`.
* Literal existential-threshold Theorem 1.1 & non-degenerate joint witness:
  `theorem1_1_exists_threshold`, `theorem3_1_nondegenerate_witness`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 167–175,
507–683):

* Section 1: `theorem1_1_exists_threshold`.
* Section 3 (`\eqref{23}`–`\eqref{32}`, Theorem 3.1):
  `invSqrtPotNorm_nemytskiiPower_exampleOnePotential_le`, `theorem3_1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal NNReal Topology

namespace Papers.arxiv_2302_08114

local instance instFactOneLeTwoSemilinearGlobal : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Compact Support to `L²(ℝ, w)` and Duhamel Norm Estimates -/

/-- Any `L²(ℝ)` function vanishing almost everywhere outside `{|x| ≤ R}` belongs to `L²(ℝ, w)`
whenever `V` is continuous and strictly positive on `ℝ`. -/
theorem memWeightedL2_of_ae_abs_gt_eq_zero {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {R : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : ∀ᵐ x : ℝ, R < |x| → f x = 0) : MemWeightedL2 V f := by
  let R' : ℝ := max R 0
  obtain ⟨M, _, hbd⟩ := exists_weightedWeight_bound_on_closedBall hVc hVp (le_max_right R 0)
  have hae : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R' → f x = 0 := by
    filter_upwards [hf] with x hx hnot
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hnot
    exact hx (lt_of_le_of_lt (le_max_left R 0) hnot)
  exact (memWeightedL2_and_norm_sq_le_of_bound hVc hVp hbd hae).1

/-- Compactly supported initial data `(u₀, u₁) ∈ H¹(ℝ) × L²(ℝ)` automatically belong to
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)` for any potential satisfying `(V.1)`. -/
theorem memWeightedL2_of_isCompactlySupportedData {V : ℝ → ℝ} (hV1 : IsPotentialV1 V)
    {R : ℝ} {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : IsCompactlySupportedData R u₀ u₁) :
    MemWeightedL2 V (TauCeti.h1ValueL u₀) ∧ MemWeightedL2 V u₁ :=
  ⟨memWeightedL2_of_ae_abs_gt_eq_zero hV1.isBC.continuous hV1.pos hsupp.h1ValueL_ae,
    memWeightedL2_of_ae_abs_gt_eq_zero hV1.isBC.continuous hV1.pos hsupp.u1_ae⟩

private lemma ae_abs_gt_eq_zero_nemytskiiPower {p : ℝ} (hp : 1 < p) {r : ℝ}
    {u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    (hu : ∀ᵐ x : ℝ, r < |x| → TauCeti.h1ValueL u x = 0) :
    ∀ᵐ x : ℝ, r < |x| → nemytskiiPower p hp u x = 0 := by
  filter_upwards [coeFn_nemytskiiPower_ae p hp u, hu] with x hnp hu0 hx
  rw [hnp, hu0 hx, abs_zero, Real.zero_rpow (by linarith)]

private lemma memWeightedL2_nemytskiiPower_of_ae {V : ℝ → ℝ} (hV1 : IsPotentialV1 V) {p : ℝ}
    (hp : 1 < p) {r : ℝ} {u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    (hu : ∀ᵐ x : ℝ, r < |x| → TauCeti.h1ValueL u x = 0) :
    MemWeightedL2 V (nemytskiiPower p hp u) :=
  memWeightedL2_of_ae_abs_gt_eq_zero hV1.isBC.continuous hV1.pos
    (ae_abs_gt_eq_zero_nemytskiiPower hp hu)

private lemma continuousOn_invSqrtPotNorm_zero_of_ae_support {a V : ℝ → ℝ} (ha1 : IsDampingA1 a)
    (hV1 : IsPotentialV1 V) {R T : ℝ} {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_supp : ∀ s ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, R < |x| → f s x = 0) :
    ContinuousOn (fun s ↦ invSqrtPotNorm a V 0 (f s)) (Set.Icc 0 T) := by
  let R' : ℝ := max R 0
  obtain ⟨M, hM_nn, hbd⟩ :=
    exists_weightedWeight_bound_on_closedBall hV1.isBC.continuous hV1.pos (le_max_right R 0)
  have hmem : ∀ s ∈ Set.Icc 0 T, MemWeightedL2 V (f s) := fun s hs ↦
    memWeightedL2_of_ae_abs_gt_eq_zero hV1.isBC.continuous hV1.pos (hf_supp s hs)
  have hmem_sub : ∀ s t, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T →
      invSqrtPotNorm a V 0 (f s - f t) ≤ Real.sqrt M * ‖f s - f t‖ := fun s t hs ht ↦ by
    have hae : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R' → (f s - f t) x = 0 := by
      filter_upwards [Lp.coeFn_sub (f s) (f t), hf_supp s hs, hf_supp t ht]
        with x hsub h1 h2 hnot
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hnot
      have hx : R < |x| := lt_of_le_of_lt (le_max_left R 0) hnot
      rw [hsub, Pi.sub_apply, h1 hx, h2 hx, sub_zero]
    obtain ⟨hm_sub, hsq⟩ :=
      memWeightedL2_and_norm_sq_le_of_bound hV1.isBC.continuous hV1.pos hbd hae
    have hm0 :
        MemWeightedL2 V (TauCeti.h1ValueL (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)) := by
      rw [map_zero]; exact memWeightedL2_zero V
    have hinv := invSqrtPotNorm_le ha1 hV1 hm0 hm_sub
    rw [map_zero, weightedL2Norm_zero, mul_zero, add_zero] at hinv
    have hw_le : weightedL2Norm V (f s - f t) ≤ Real.sqrt M * ‖f s - f t‖ := by
      refine (sq_le_sq₀ (weightedL2Norm_nonneg _ _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hM_nn]
      exact hsq
    exact hinv.trans hw_le
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let K : ℝ := Real.sqrt M + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont t₀ ht₀ (ε / K) (div_pos hε hK)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have h1 := hδ t ht hdist
  rw [dist_eq_norm] at h1
  have hm0 : MemWeightedL2 V (TauCeti.h1ValueL (0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)) := by
    rw [map_zero]; exact memWeightedL2_zero V
  have htri1 : invSqrtPotNorm a V 0 (f t) ≤
      invSqrtPotNorm a V 0 (f t₀) + invSqrtPotNorm a V 0 (f t - f t₀) := by
    have hle := invSqrtPotNorm_add_le ha1 hV1 hm0 (hmem t₀ ht₀) hm0
      ((hmem t ht).sub (hmem t₀ ht₀))
    simpa only [add_zero, add_sub_cancel] using hle
  have htri2 : invSqrtPotNorm a V 0 (f t₀) ≤
      invSqrtPotNorm a V 0 (f t) + invSqrtPotNorm a V 0 (f t - f t₀) := by
    have hle := invSqrtPotNorm_sub_le ha1 hV1 hm0 (hmem t ht) hm0
      ((hmem t ht).sub (hmem t₀ ht₀))
    simpa only [sub_zero, sub_sub_cancel] using hle
  have habs : |invSqrtPotNorm a V 0 (f t) - invSqrtPotNorm a V 0 (f t₀)| ≤
      Real.sqrt M * ‖f t - f t₀‖ :=
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hmem_sub t t₀ ht ht₀)
  rw [Real.dist_eq]
  calc |invSqrtPotNorm a V 0 (f t) - invSqrtPotNorm a V 0 (f t₀)|
      ≤ Real.sqrt M * ‖f t - f t₀‖ := habs
    _ ≤ K * ‖f t - f t₀‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left h1 hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma continuousOn_energyNorm_comp (V : ℝ → ℝ) (hV : IsBC V) {s : Set ℝ} {g : ℝ → WavePhase}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ energyNorm V hV (wavePos (g t)) (waveVel (g t))) s := by
  have h1 : ContinuousOn (fun t ↦ ‖waveVel (g t)‖) s :=
    (waveVel.continuous.comp_continuousOn hg).norm
  have h2 : ContinuousOn (fun t ↦ ‖TauCeti.h1DerivL (wavePos (g t))‖) s :=
    ((TauCeti.h1DerivL.comp wavePos).continuous.comp_continuousOn hg).norm
  have h3 : ContinuousOn (fun t ↦ ‖sqrtPotentialMul V hV (wavePos (g t))‖) s :=
    (((sqrtPotentialMul V hV).comp wavePos).continuous.comp_continuousOn hg).norm
  exact ((h1.add h2).add h3).congr fun t _ ↦ by
    dsimp only [Pi.add_apply]
    rw [energyNorm_def]

private lemma norm_h1ValueL_wavePos_intervalIntegral_le {g : ℝ → WavePhase} {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Set.Icc 0 t)) :
    ‖TauCeti.h1ValueL (wavePos (∫ s in (0 : ℝ)..t, g s))‖ ≤
      ∫ s in (0 : ℝ)..t, ‖TauCeti.h1ValueL (wavePos (g s))‖ := by
  let Φ : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := TauCeti.h1ValueL.comp wavePos
  have hi : IntervalIntegrable g volume 0 t := hg.intervalIntegrable_of_Icc ht
  change ‖Φ (∫ s in (0 : ℝ)..t, g s)‖ ≤ ∫ s in (0 : ℝ)..t, ‖Φ (g s)‖
  rw [← Φ.intervalIntegral_comp_comm hi]
  exact intervalIntegral.norm_integral_le_integral_norm ht

private lemma energyNorm_intervalIntegral_le (V : ℝ → ℝ) (hV : IsBC V) {g : ℝ → WavePhase}
    {t : ℝ} (ht : 0 ≤ t) (hg : ContinuousOn g (Set.Icc 0 t)) :
    energyNorm V hV (wavePos (∫ s in (0 : ℝ)..t, g s)) (waveVel (∫ s in (0 : ℝ)..t, g s)) ≤
      ∫ s in (0 : ℝ)..t, energyNorm V hV (wavePos (g s)) (waveVel (g s)) := by
  have hi : IntervalIntegrable g volume 0 t := hg.intervalIntegrable_of_Icc ht
  let Φ₁ : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := waveVel
  let Φ₂ : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := TauCeti.h1DerivL.comp wavePos
  let Φ₃ : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := (sqrtPotentialMul V hV).comp wavePos
  have hbound (Φ : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
      ‖Φ (∫ s in (0 : ℝ)..t, g s)‖ ≤ ∫ s in (0 : ℝ)..t, ‖Φ (g s)‖ := by
    rw [← Φ.intervalIntegral_comp_comm hi]
    exact intervalIntegral.norm_integral_le_integral_norm ht
  have hi_norm (Φ : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
      IntervalIntegrable (fun s ↦ ‖Φ (g s)‖) volume 0 t :=
    (Φ.continuous.comp_continuousOn hg).norm.intervalIntegrable_of_Icc ht
  rw [energyNorm_def]
  calc ‖Φ₁ (∫ s in (0 : ℝ)..t, g s)‖ + ‖Φ₂ (∫ s in (0 : ℝ)..t, g s)‖ +
        ‖Φ₃ (∫ s in (0 : ℝ)..t, g s)‖
      ≤ (∫ s in (0 : ℝ)..t, ‖Φ₁ (g s)‖) + (∫ s in (0 : ℝ)..t, ‖Φ₂ (g s)‖) +
          (∫ s in (0 : ℝ)..t, ‖Φ₃ (g s)‖) :=
        add_le_add (add_le_add (hbound Φ₁) (hbound Φ₂)) (hbound Φ₃)
    _ = (∫ s in (0 : ℝ)..t, (‖Φ₁ (g s)‖ + ‖Φ₂ (g s)‖)) +
          (∫ s in (0 : ℝ)..t, ‖Φ₃ (g s)‖) := by
        rw [intervalIntegral.integral_add (hi_norm Φ₁) (hi_norm Φ₂)]
    _ = ∫ s in (0 : ℝ)..t, (‖Φ₁ (g s)‖ + ‖Φ₂ (g s)‖ + ‖Φ₃ (g s)‖) :=
        (intervalIntegral.integral_add ((hi_norm Φ₁).add (hi_norm Φ₂)) (hi_norm Φ₃)).symm
    _ = ∫ s in (0 : ℝ)..t, energyNorm V hV (wavePos (g s)) (waveVel (g s)) :=
        intervalIntegral.integral_congr fun s _ ↦ (energyNorm_def V hV _ _).symm

private lemma intervalIntegrable_rpow_neg_half_mul {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    IntervalIntegrable (fun s ↦ (1 + t - s) ^ (-(2⁻¹ : ℝ)) * f s) volume 0 t :=
  (((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
    Or.inl (by change 1 + t - s ≠ 0; linarith [hs.2])).mul hf).intervalIntegrable_of_Icc ht

private lemma semilinear_duhamel_cont (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) (hV1 : IsPotentialV1 V)
    {p R T t : ℝ} (hp : 1 < p) {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : IsSemilinearWaveMild a V ha1.isBC hV1.isBC p hp U₀ T U)
    (hU₀_sup : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun s ↦ (waveSemigroup a V ha1.isBC hV1.isBC).realOperator (t - s)
      (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))) (Set.Icc 0 t) ∧
    ContinuousOn (fun s ↦ ‖nemytskiiPower p hp (wavePos (U s))‖ +
      invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 t) := by
  have hN_cont : ContinuousOn (fun s ↦ nemytskiiPower p hp (wavePos (U s))) (Set.Icc 0 T) :=
    (continuous_nemytskiiPower p hp).comp_continuousOn
      (wavePos.continuous.comp_continuousOn hU.continuousOn)
  have hF_cont : ContinuousOn
      (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 T) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp_continuousOn
      (continuousOn_const.prodMk hN_cont : ContinuousOn
        (fun s ↦ ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2),
          nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 T))).congr
      fun _ _ ↦ by rw [wavePair_def]; rfl
  have hg_cont : ContinuousOn (fun s ↦ (waveSemigroup a V ha1.isBC hV1.isBC).realOperator (t - s)
      (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))) (Set.Icc 0 t) :=
    (waveSemigroup a V ha1.isBC hV1.isBC).continuousOn_realOperator_apply
      (continuousOn_const.sub continuousOn_id) (hF_cont.mono (Icc_subset_Icc_right ht.2))
  have hsup_U := isCompactlySupportedData_of_isSemilinearWaveMild hU hU₀_sup
  have hN_supp : ∀ s ∈ Set.Icc 0 T,
      ∀ᵐ x : ℝ, (R + max T 0) < |x| → nemytskiiPower p hp (wavePos (U s)) x = 0 := fun s hs ↦
    ae_abs_gt_eq_zero_nemytskiiPower hp
      (((hsup_U s hs).mono (by linarith [hs.2, le_max_left T 0])).h1ValueL_ae)
  have hinv_cont : ContinuousOn
      (fun s ↦ invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 T) :=
    continuousOn_invSqrtPotNorm_zero_of_ae_support ha1 hV1 hN_cont hN_supp
  exact ⟨hg_cont, (hN_cont.norm.add hinv_cont).mono (Icc_subset_Icc_right ht.2)⟩

private lemma semilinear_duhamel_energy_bound (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {p C₁ C₂ C T t : ℝ} (hp : 1 < p) (hC₁ : C₁ ≤ C) (hC₂ : C₂ ≤ C) (ht : t ∈ Set.Icc 0 T)
    {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : IsSemilinearWaveMild a V ha hV p hp U₀ T U)
    (hg_cont : ContinuousOn (fun s ↦ (waveSemigroup a V ha hV).realOperator (t - s)
      (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))) (Set.Icc 0 t))
    (hsum_cont : ContinuousOn (fun s ↦ ‖nemytskiiPower p hp (wavePos (U s))‖ +
      invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 t))
    (hEn_lin : energyNorm V hV (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))
        (waveVel ((waveSemigroup a V ha hV).realOperator t U₀)) ≤
      C₁ * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)))
    (hEn_step : ∀ s ∈ Set.Icc 0 t,
      energyNorm V hV
          (wavePos ((waveSemigroup a V ha hV).realOperator (t - s)
            (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))))
          (waveVel ((waveSemigroup a V ha hV).realOperator (t - s)
            (wavePair 0 (nemytskiiPower p hp (wavePos (U s)))))) ≤
        C₂ * (1 + (t - s)) ^ (-(2⁻¹ : ℝ)) *
          (‖nemytskiiPower p hp (wavePos (U s))‖ +
            invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s))))) :
    energyNorm V hV (wavePos (U t)) (waveVel (U t)) ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) +
        C * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) *
          (‖nemytskiiPower p hp (wavePos (U s))‖ +
            invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) := by
  let S_op := (waveSemigroup a V ha hV).realOperator
  let f : ℝ → ℝ := fun s ↦ ‖nemytskiiPower p hp (wavePos (U s))‖ +
    invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))
  let g : ℝ → WavePhase := fun s ↦ S_op (t - s) (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))
  have hUt : U t = S_op t U₀ + ∫ s in (0 : ℝ)..t, g s := by
    rw [hU.eq_duhamel ht, (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1]
  have hpos_add : wavePos (U t) = wavePos (S_op t U₀) + wavePos (∫ s in (0 : ℝ)..t, g s) := by
    rw [hUt]; exact map_add wavePos _ _
  have hvel_add : waveVel (U t) = waveVel (S_op t U₀) + waveVel (∫ s in (0 : ℝ)..t, g s) := by
    rw [hUt]; exact map_add waveVel _ _
  have hEn_tri : energyNorm V hV (wavePos (U t)) (waveVel (U t)) ≤
      energyNorm V hV (wavePos (S_op t U₀)) (waveVel (S_op t U₀)) +
        energyNorm V hV
          (wavePos (∫ s in (0 : ℝ)..t, g s)) (waveVel (∫ s in (0 : ℝ)..t, g s)) :=
    (congr_arg₂ (energyNorm V hV) hpos_add hvel_add).trans_le (energyNorm_add_le V hV _ _ _ _)
  have hEn_int : energyNorm V hV
        (wavePos (∫ s in (0 : ℝ)..t, g s)) (waveVel (∫ s in (0 : ℝ)..t, g s)) ≤
      C₂ * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * f s := by
    refine (energyNorm_intervalIntegral_le V hV ht.1 hg_cont).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      ((continuousOn_energyNorm_comp V hV hg_cont).intervalIntegrable_of_Icc ht.1)
      ((intervalIntegrable_rpow_neg_half_mul ht.1 hsum_cont).const_mul C₂) fun s hs ↦ ?_
    refine (hEn_step s hs).trans_eq ?_
    rw [mul_assoc, add_sub_assoc]
  have hEn_1 : energyNorm V hV (wavePos (S_op t U₀)) (waveVel (S_op t U₀)) ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) :=
    hEn_lin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁ (initialDataNorm_nonneg 1 a V _ _))
      (Real.rpow_nonneg (by linarith [ht.1]) (-(2⁻¹ : ℝ))))
  have hEn_2 : C₂ * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * f s ≤
      C * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * f s :=
    mul_le_mul_of_nonneg_right hC₂ (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) (-(2⁻¹ : ℝ)))
        (add_nonneg (norm_nonneg _) (invSqrtPotNorm_nonneg _ _ _ _)))
  exact hEn_tri.trans (add_le_add hEn_1 (hEn_int.trans hEn_2))

private lemma semilinear_duhamel_l2_bound (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {p C₁ C₂ C T t : ℝ} (hp : 1 < p) (hC₁ : C₁ ≤ C) (hC₂ : C₂ ≤ C) (ht : t ∈ Set.Icc 0 T)
    {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : IsSemilinearWaveMild a V ha hV p hp U₀ T U)
    (hg_cont : ContinuousOn (fun s ↦ (waveSemigroup a V ha hV).realOperator (t - s)
      (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))) (Set.Icc 0 t))
    (hsum_cont : ContinuousOn (fun s ↦ ‖nemytskiiPower p hp (wavePos (U s))‖ +
      invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 t))
    (hL2_lin : ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))‖ ≤
      C₁ * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀))
    (hL2_step : ∀ s ∈ Set.Icc 0 t,
      ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha hV).realOperator (t - s)
          (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))))‖ ≤
        C₂ * (‖nemytskiiPower p hp (wavePos (U s))‖ +
          invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s))))) :
    ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) +
        C * ∫ s in (0 : ℝ)..t,
          (‖nemytskiiPower p hp (wavePos (U s))‖ +
            invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) := by
  let S_op := (waveSemigroup a V ha hV).realOperator
  let f : ℝ → ℝ := fun s ↦ ‖nemytskiiPower p hp (wavePos (U s))‖ +
    invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))
  let g : ℝ → WavePhase := fun s ↦ S_op (t - s) (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))
  have hUt : U t = S_op t U₀ + ∫ s in (0 : ℝ)..t, g s := by
    rw [hU.eq_duhamel ht, (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1]
  have hpos_add : wavePos (U t) = wavePos (S_op t U₀) + wavePos (∫ s in (0 : ℝ)..t, g s) := by
    rw [hUt]; exact map_add wavePos _ _
  have hL2_tri : ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
      ‖TauCeti.h1ValueL (wavePos (S_op t U₀))‖ +
        ‖TauCeti.h1ValueL (wavePos (∫ s in (0 : ℝ)..t, g s))‖ :=
    (congr_arg (fun x ↦ ‖TauCeti.h1ValueL x‖) hpos_add).trans_le
      ((congr_arg norm (map_add TauCeti.h1ValueL _ _)).trans_le (norm_add_le _ _))
  have hL2_int : ‖TauCeti.h1ValueL (wavePos (∫ s in (0 : ℝ)..t, g s))‖ ≤
      C₂ * ∫ s in (0 : ℝ)..t, f s := by
    refine (norm_h1ValueL_wavePos_intervalIntegral_le ht.1 hg_cont).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      (((TauCeti.h1ValueL.comp wavePos).continuous.comp_continuousOn
        hg_cont).norm.intervalIntegrable_of_Icc ht.1)
      ((hsum_cont.intervalIntegrable_of_Icc ht.1).const_mul C₂) fun s hs ↦ hL2_step s hs
  have hL2_1 : ‖TauCeti.h1ValueL (wavePos (S_op t U₀))‖ ≤
      C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) :=
    hL2_lin.trans (mul_le_mul_of_nonneg_right hC₁ (initialDataNorm_nonneg 1 a V _ _))
  have hL2_2 : C₂ * ∫ s in (0 : ℝ)..t, f s ≤ C * ∫ s in (0 : ℝ)..t, f s :=
    mul_le_mul_of_nonneg_right hC₂ (intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      add_nonneg (norm_nonneg _) (invSqrtPotNorm_nonneg _ _ _ _))
  exact hL2_tri.trans (add_le_add hL2_1 (hL2_int.trans hL2_2))

/-- Linear-decay Duhamel estimates in `‖·‖_E` and `‖·‖_{L²}` for mild solutions of the semilinear
damped wave equation with compactly supported initial data. -/
theorem semilinear_duhamel_bounds (a V : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hV1 : IsPotentialV1 V) (hV2 : IsPotentialV2 V)
    (hV0 : V 0 < (4 * max 4 (12 * L ^ 2))⁻¹) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R T : ℝ} {U₀ : WavePhase} {U : ℝ → WavePhase},
      IsSemilinearWaveMild a V ha1.isBC hV1.isBC p hp U₀ T U →
      IsCompactlySupportedData R (wavePos U₀) (waveVel U₀) →
      ∀ t ∈ Set.Icc 0 T,
        energyNorm V hV1.isBC (wavePos (U t)) (waveVel (U t)) ≤
          C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) +
            C * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) *
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) ∧
        ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
          C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) +
            C * ∫ s in (0 : ℝ)..t,
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) := by
  obtain ⟨C₁, hC₁, hth1⟩ := theorem1_1 a V ha1 ha2 hV1 hV2 hV0
  obtain ⟨C₂, hC₂, hduh⟩ := waveSemigroup_wavePair_zero_decay a V ha1 ha2 hV1 hV2 hV0
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun {R T U₀ U} hU hU₀_sup t ht ↦ ?_⟩
  obtain ⟨hg_cont, hsum_cont⟩ := semilinear_duhamel_cont a V ha1 hV1 hp hU hU₀_sup ht
  have hsup_U := isCompactlySupportedData_of_isSemilinearWaveMild hU hU₀_sup
  have hu_mem := memWeightedL2_of_isCompactlySupportedData hV1 hU₀_sup
  obtain ⟨hL2_lin, _, _, _, hEn_lin, _⟩ := hth1 hu_mem.1 hu_mem.2 ht.1
  have hstep : ∀ s ∈ Set.Icc 0 t,
      ‖TauCeti.h1ValueL (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator (t - s)
          (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))))‖ ≤
        C₂ * (‖nemytskiiPower p hp (wavePos (U s))‖ +
          invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) ∧
      energyNorm V hV1.isBC
          (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator (t - s)
            (wavePair 0 (nemytskiiPower p hp (wavePos (U s))))))
          (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator (t - s)
            (wavePair 0 (nemytskiiPower p hp (wavePos (U s)))))) ≤
        C₂ * (1 + (t - s)) ^ (-(2⁻¹ : ℝ)) *
          (‖nemytskiiPower p hp (wavePos (U s))‖ +
            invSqrtPotNorm a V 0 (nemytskiiPower p hp (wavePos (U s)))) := fun s hs ↦ by
    have hN_mem := memWeightedL2_nemytskiiPower_of_ae hV1 hp
      (hsup_U s ⟨hs.1, hs.2.trans ht.2⟩).h1ValueL_ae
    exact hduh hN_mem (sub_nonneg.mpr hs.2)
  exact ⟨semilinear_duhamel_energy_bound a V ha1.isBC hV1.isBC hp (le_max_left _ _)
      (le_max_right _ _) ht hU hg_cont hsum_cont hEn_lin fun s hs ↦ (hstep s hs).2,
    semilinear_duhamel_l2_bound a V ha1.isBC hV1.isBC hp (le_max_left _ _)
      (le_max_right _ _) ht hU hg_cont hsum_cont hL2_lin fun s hs ↦ (hstep s hs).1⟩

/-! ### 2. Weighted Nemytskii Estimates for Example 1 -/

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Weighted inverse-potential `L²` bound on `|u|^p` for `V = exampleOnePotential L β V₀` when
`u ∈ H¹(ℝ)` is supported in `[-r, r]`:
`‖V^{-1/2} |u|^p‖_{L²} ≤ V₀^{-1/2} (L^{β/2} + r^{β/2}) ‖u‖_{L²}^{(p+1)/2} ‖u'‖_{L²}^{(p-1)/2}`. -/
theorem invSqrtPotNorm_nemytskiiPower_exampleOnePotential_le (a : ℝ → ℝ) {L β V₀ p r : ℝ}
    (hL : 0 < L) (hβ : 1 < β) (hV₀ : 0 < V₀) (hp : 1 < p) (hr : 0 ≤ r)
    {u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    (hu : ∀ᵐ x : ℝ, r < |x| → TauCeti.h1ValueL u x = 0) :
    invSqrtPotNorm a (exampleOnePotential L β V₀) 0 (nemytskiiPower p hp u) ≤
      Real.sqrt V₀⁻¹ * (L ^ (β / 2) + r ^ (β / 2)) *
        (‖TauCeti.h1ValueL u‖ ^ ((p + 1) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((p - 1) / 2)) := by
  set V := exampleOnePotential L β V₀
  have hV1 := isPotentialV1_exampleOnePotential hL hβ hV₀
  have hV2 := isPotentialV2_exampleOnePotential hL hβ hV₀
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  let M : ℝ := V₀⁻¹ * (L ^ β + r ^ β)
  have hM_nn : 0 ≤ M := by positivity
  have hinv_le : ∀ x : ℝ, |x| ≤ r → (V x)⁻¹ ≤ M := fun x hx ↦ by
    rcases le_or_gt |x| L with hxL | hxL
    · have hmin : min (V L) (V (-L)) ≤ V x :=
        potential_min_endpoints_le hV1.isBC1.differentiable hV2 hL.le hxL
      have hVL : V L = V₀ * L ^ (-β) := by
        dsimp only [V]
        rw [exampleOnePotential_abs_ge hL (by rw [abs_of_pos hL]), abs_of_pos hL]
      have hVnegL : V (-L) = V L := by
        dsimp only [V]
        exact exampleOnePotential_neg L β V₀ L
      have hV_low : V₀ * L ^ (-β) ≤ V x := by rwa [hVnegL, min_self, hVL] at hmin
      have hrec := (inv_le_inv₀ (hV1.pos x) (mul_pos hV₀ (Real.rpow_pos_of_pos hL (-β)))).mpr
        hV_low
      have heq : (V₀ * L ^ (-β))⁻¹ = V₀⁻¹ * L ^ β := by
        rw [mul_inv, Real.rpow_neg hL.le, inv_inv]
      rw [heq] at hrec
      exact hrec.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hr _))
        (by positivity))
    · have hVx : V x = V₀ * |x| ^ (-β) := by
        dsimp only [V]
        exact exampleOnePotential_abs_ge hL hxL.le
      have hx_pos : 0 < |x| := hL.trans hxL
      have hpow : r ^ (-β) ≤ |x| ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hx (neg_nonpos.mpr hβ0)
      have hr_pos : 0 < r := hx_pos.trans_le hx
      have hV_low : V₀ * r ^ (-β) ≤ V x := by
        rw [hVx]; exact mul_le_mul_of_nonneg_left hpow hV₀.le
      have hrec := (inv_le_inv₀ (hV1.pos x) (mul_pos hV₀ (Real.rpow_pos_of_pos hr_pos (-β)))).mpr
        hV_low
      have heq : (V₀ * r ^ (-β))⁻¹ = V₀⁻¹ * r ^ β := by
        rw [mul_inv, Real.rpow_neg hr, inv_inv]
      rw [heq] at hrec
      exact hrec.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hL.le _)) (by positivity))
  have hsq : invSqrtPotNormSq a V 0 (nemytskiiPower p hp u) ≤
      M * ‖nemytskiiPower p hp u‖ ^ 2 := by
    have hL2 : ‖nemytskiiPower p hp u‖ ^ 2 = ∫ x : ℝ, (nemytskiiPower p hp u x) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.integral_norm_sq_eq_norm_sq (nemytskiiPower p hp u)).symm
    rw [invSqrtPotNormSq_def, hL2, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae ?_ ((Lp.memLp (nemytskiiPower p hp u)).integrable_sq.const_mul M) ?_
    · refine ((memWeightedL2_nemytskiiPower_of_ae hV1 hp hu).integrable_inv_mul_sq).congr ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hz
      rw [invSqrtPotIntegrand_def, map_zero, hz, Pi.zero_apply, mul_zero, add_zero,
        div_eq_inv_mul]
    · filter_upwards [ae_abs_gt_eq_zero_nemytskiiPower hp hu,
        Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hnx hz
      rw [invSqrtPotIntegrand_def, map_zero, hz, Pi.zero_apply, mul_zero, add_zero,
        div_eq_inv_mul]
      rcases le_or_gt |x| r with hle | hgt
      · exact mul_le_mul_of_nonneg_right (hinv_le x hle) (sq_nonneg _)
      · rw [hnx hgt, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hsqrt : invSqrtPotNorm a V 0 (nemytskiiPower p hp u) ≤
      Real.sqrt V₀⁻¹ * (L ^ (β / 2) + r ^ (β / 2)) * ‖nemytskiiPower p hp u‖ := by
    have h1 : invSqrtPotNorm a V 0 (nemytskiiPower p hp u) ≤
        Real.sqrt M * ‖nemytskiiPower p hp u‖ := by
      rw [invSqrtPotNorm_def]
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul hM_nn, Real.sqrt_sq (norm_nonneg _)]
    have hM_le : Real.sqrt M ≤ Real.sqrt V₀⁻¹ * (L ^ (β / 2) + r ^ (β / 2)) := by
      dsimp only [M]
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      refine (sqrt_add_le_sqrt_add_sqrt (Real.rpow_nonneg hL.le _)
        (Real.rpow_nonneg hr _)).trans_eq ?_
      have hhexp : β * (1 / 2 : ℝ) = β / 2 := by ring
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le, ← Real.rpow_mul hr, hhexp]
    exact h1.trans (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
  exact hsqrt.trans (mul_le_mul_of_nonneg_left (norm_nemytskiiPower_le_gagliardoNirenberg hp u)
    (by positivity))

/-! ### 3. Global Existence, Uniqueness, Regularity, and Decay (Theorem 3.1) -/

private lemma integral_one_add_rpow_neg_le_global {θ : ℝ} (hθ : 1 < θ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..a, (1 + s) ^ (-θ) ≤ (θ - 1)⁻¹ := by
  have hne : -θ + 1 ≠ 0 := by linarith
  have hsub : θ - 1 ≠ 0 := by linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-θ + 1) / (-θ + 1)) ((1 + s) ^ (-θ)) s := fun s hs ↦ by
    rw [uIcc_of_le ha] at hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id' s).const_add 1
    have hd2 := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := -θ + 1)).comp s hd1
    refine (hd2.div_const (-θ + 1)).congr_deriv ?_
    simp only [mul_one, add_sub_cancel_right]
    field_simp [hne]
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ (-θ)) volume 0 a :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ Or.inl (by
      rw [uIcc_of_le ha] at hs; change 1 + s ≠ 0; linarith [hs.1])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [add_zero, Real.one_rpow]
  have hnn : 0 ≤ (1 + a) ^ (-θ + 1) := Real.rpow_nonneg (by linarith) _
  have heq : (1 + a) ^ (-θ + 1) / (-θ + 1) - 1 / (-θ + 1) =
      (1 - (1 + a) ^ (-θ + 1)) / (θ - 1) := by
    have hneg : -θ + 1 = -(θ - 1) := by ring
    rw [hneg]; field_simp [hsub]; ring
  rw [heq]
  exact ((div_le_div_iff_of_pos_right (by linarith : 0 < θ - 1)).mpr (by linarith)).trans_eq
    (one_div _)

private lemma rpow_split_semilinear {M I₀ s p β : ℝ} (hM : 0 ≤ M) (hI₀ : 0 ≤ I₀)
    (hs : 0 ≤ s) (hp : 1 < p) :
    (1 + s) ^ (β / 2) *
        ((M * I₀) ^ ((p + 1) / 2) *
          (M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ))) ^ ((p - 1) / 2)) =
      M ^ p * I₀ ^ (p - 1) * I₀ * (1 + s) ^ (-((p - 1) / 4 - β / 2)) := by
  have hs1 : 0 < 1 + s := by linarith
  have hMI_nn : 0 ≤ M * I₀ := mul_nonneg hM hI₀
  have hmul : (M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ))) ^ ((p - 1) / 2) =
      (M * I₀) ^ ((p - 1) / 2) * (1 + s) ^ (-((p - 1) / 4)) := by
    rw [Real.mul_rpow hMI_nn (Real.rpow_nonneg hs1.le _), ← Real.rpow_mul hs1.le]
    congr 2; ring
  have hMI_pow : (M * I₀) ^ ((p + 1) / 2) * (M * I₀) ^ ((p - 1) / 2) =
      M ^ p * I₀ ^ (p - 1) * I₀ := by
    have h1 : (M * I₀) ^ ((p + 1) / 2) * (M * I₀) ^ ((p - 1) / 2) = (M * I₀) ^ p := by
      rcases eq_or_lt_of_le hMI_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
          Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hpos]; congr 1; ring
    have h2 : (M * I₀) ^ p = M ^ p * I₀ ^ p := Real.mul_rpow hM hI₀
    have h3 : I₀ ^ p = I₀ ^ (p - 1) * I₀ := by
      rcases eq_or_lt_of_le hI₀ with rfl | hpos
      · rw [Real.zero_rpow (by linarith), mul_zero]
      · calc I₀ ^ p = I₀ ^ ((p - 1) + 1) := by congr 1; ring
          _ = I₀ ^ (p - 1) * I₀ ^ (1 : ℝ) := Real.rpow_add hpos _ _
          _ = I₀ ^ (p - 1) * I₀ := by rw [Real.rpow_one]
    rw [h1, h2, h3]; ring
  have hs_pow : (1 + s) ^ (β / 2) * (1 + s) ^ (-((p - 1) / 4)) =
      (1 + s) ^ (-((p - 1) / 4 - β / 2)) := by
    rw [← Real.rpow_add hs1]; congr 1; ring
  calc (1 + s) ^ (β / 2) *
        ((M * I₀) ^ ((p + 1) / 2) * (M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ))) ^ ((p - 1) / 2))
      = ((M * I₀) ^ ((p + 1) / 2) * (M * I₀) ^ ((p - 1) / 2)) *
          ((1 + s) ^ (β / 2) * (1 + s) ^ (-((p - 1) / 4))) := by rw [hmul]; ring
    _ = M ^ p * I₀ ^ (p - 1) * I₀ * (1 + s) ^ (-((p - 1) / 4 - β / 2)) := by
        rw [hMI_pow, hs_pow]

private lemma semilinear_apriori_step (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ β V₀ p R : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (hR : L < R) (hp_star : pStar β < p) (hp : 1 < p)
    {C_duh C_conv : ℝ} (hC_duh : 0 < C_duh) (hC_conv : 0 < C_conv)
    (hduh_fun : ∀ {T : ℝ} {U₀ : WavePhase} {U : ℝ → WavePhase},
      IsSemilinearWaveMild a (exampleOnePotential L β V₀) ha1.isBC
        (isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀).isBC p hp U₀ T U →
      IsCompactlySupportedData R (wavePos U₀) (waveVel U₀) →
      ∀ t ∈ Set.Icc 0 T,
        energyNorm (exampleOnePotential L β V₀)
            (isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀).isBC
            (wavePos (U t)) (waveVel (U t)) ≤
          C_duh * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) *
              (1 + t) ^ (-(2⁻¹ : ℝ)) +
            C_duh * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) *
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a (exampleOnePotential L β V₀) 0
                  (nemytskiiPower p hp (wavePos (U s)))) ∧
        ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
          C_duh * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) +
            C_duh * ∫ s in (0 : ℝ)..t,
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a (exampleOnePotential L β V₀) 0
                  (nemytskiiPower p hp (wavePos (U s)))))
    (hconv_fun : ∀ {t : ℝ}, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-((p - 1) / 4 - β / 2)) ≤
        C_conv * (1 + t) ^ (-(2⁻¹ : ℝ))) :
    let V := exampleOnePotential L β V₀
    let hV1 := isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀
    let γ : ℝ := (p - 1) / 4 - β / 2
    let C_nl : ℝ := C_duh * (1 + Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2))) *
      max C_conv (γ - 1)⁻¹
    ∀ {T M : ℝ} {U₀ : WavePhase} {U : ℝ → WavePhase}, 0 ≤ M →
      IsSemilinearWaveMild a V ha1.isBC hV1.isBC p hp U₀ T U →
      IsCompactlySupportedData R (wavePos U₀) (waveVel U₀) →
      (∀ s ∈ Set.Icc 0 T,
        energyNorm V hV1.isBC (wavePos (U s)) (waveVel (U s)) ≤
          M * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + s) ^ (-(2⁻¹ : ℝ)) ∧
        ‖TauCeti.h1ValueL (wavePos (U s))‖ ≤
          M * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀)) →
      ∀ t ∈ Set.Icc 0 T,
        energyNorm V hV1.isBC (wavePos (U t)) (waveVel (U t)) ≤
          (C_duh + C_nl * M ^ p * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ (p - 1)) *
            initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
        ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
          (C_duh + C_nl * M ^ p * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ^ (p - 1)) *
            initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) := by
  dsimp only
  have hL := ha2.L_pos
  have hV1 := isPotentialV1_exampleOnePotential hL hβ hV₀
  let γ : ℝ := (p - 1) / 4 - β / 2
  have hγ : 1 < γ := by
    have hps := pStar_def β
    dsimp only [γ]; linarith
  let K_R : ℝ := 1 + Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2))
  have hKR_nn : 0 ≤ K_R := by positivity
  let K_int : ℝ := max C_conv (γ - 1)⁻¹
  have hKint_nn : 0 ≤ K_int := le_trans hC_conv.le (le_max_left _ _)
  let C_nl : ℝ := C_duh * K_R * K_int
  intro T M U₀ U hM hU hU₀_sup hboot t ht
  let I₀ : ℝ := initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀)
  have hI₀_nn : 0 ≤ I₀ := initialDataNorm_nonneg 1 a _ _ _
  have hduh := hduh_fun hU hU₀_sup t ht
  have hsup_U := isCompactlySupportedData_of_isSemilinearWaveMild hU hU₀_sup
  have hN_cont : ContinuousOn (fun s ↦ nemytskiiPower p hp (wavePos (U s))) (Set.Icc 0 T) :=
    (continuous_nemytskiiPower p hp).comp_continuousOn
      (wavePos.continuous.comp_continuousOn hU.continuousOn)
  have hN_supp : ∀ s ∈ Set.Icc 0 T,
      ∀ᵐ x : ℝ, (R + max T 0) < |x| → nemytskiiPower p hp (wavePos (U s)) x = 0 := fun s hs ↦
    ae_abs_gt_eq_zero_nemytskiiPower hp
      (((hsup_U s hs).mono (by linarith [hs.2, le_max_left T 0])).h1ValueL_ae)
  have hinv_cont : ContinuousOn
      (fun s ↦ invSqrtPotNorm a (exampleOnePotential L β V₀) 0
        (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 T) :=
    continuousOn_invSqrtPotNorm_zero_of_ae_support ha1 hV1 hN_cont hN_supp
  have hsum_cont : ContinuousOn (fun s ↦ ‖nemytskiiPower p hp (wavePos (U s))‖ +
      invSqrtPotNorm a (exampleOnePotential L β V₀) 0
        (nemytskiiPower p hp (wavePos (U s)))) (Set.Icc 0 t) :=
    (hN_cont.norm.add hinv_cont).mono (Icc_subset_Icc_right ht.2)
  have hpt : ∀ s ∈ Set.Icc 0 t,
      ‖nemytskiiPower p hp (wavePos (U s))‖ +
        invSqrtPotNorm a (exampleOnePotential L β V₀) 0
          (nemytskiiPower p hp (wavePos (U s))) ≤
        K_R * (M ^ p * I₀ ^ (p - 1) * I₀) * (1 + s) ^ (-γ) := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hrs : 0 ≤ R + s := by linarith [hL, hR, hs.1]
    have hinv_le := invSqrtPotNorm_nemytskiiPower_exampleOnePotential_le a hL hβ hV₀ hp hrs
      (hsup_U s hsT).h1ValueL_ae
    have hgn_le := norm_nemytskiiPower_le_gagliardoNirenberg hp (wavePos (U s))
    have hs1 : 1 ≤ 1 + s := by linarith [hs.1]
    have hβ2 : 0 ≤ β / 2 := by linarith
    have hR1_ge : 1 ≤ max R 1 := le_max_right R 1
    have hR_le : R ≤ max R 1 := le_max_left R 1
    have hL_le : L ^ (β / 2) ≤ (max R 1) ^ (β / 2) * (1 + s) ^ (β / 2) := by
      have h1 : L ≤ (max R 1) * (1 + s) := by nlinarith [hL, hR, hs1]
      calc L ^ (β / 2) ≤ ((max R 1) * (1 + s)) ^ (β / 2) :=
            Real.rpow_le_rpow hL.le h1 hβ2
        _ = (max R 1) ^ (β / 2) * (1 + s) ^ (β / 2) :=
            Real.mul_rpow (by positivity) (by linarith)
    have hRs_le : (R + s) ^ (β / 2) ≤ (max R 1) ^ (β / 2) * (1 + s) ^ (β / 2) := by
      have h1 : R + s ≤ (max R 1) * (1 + s) := by nlinarith [hs.1, hR1_ge, hR_le]
      calc (R + s) ^ (β / 2) ≤ ((max R 1) * (1 + s)) ^ (β / 2) :=
            Real.rpow_le_rpow hrs h1 hβ2
        _ = (max R 1) ^ (β / 2) * (1 + s) ^ (β / 2) :=
            Real.mul_rpow (by positivity) (by linarith)
    have h1_le : (1 : ℝ) ≤ (1 + s) ^ (β / 2) := Real.one_le_rpow hs1 hβ2
    have hfac : 1 + Real.sqrt V₀⁻¹ * (L ^ (β / 2) + (R + s) ^ (β / 2)) ≤
        K_R * (1 + s) ^ (β / 2) := by
      dsimp only [K_R]
      calc 1 + Real.sqrt V₀⁻¹ * (L ^ (β / 2) + (R + s) ^ (β / 2))
          ≤ 1 * (1 + s) ^ (β / 2) +
              Real.sqrt V₀⁻¹ * (2 * ((max R 1) ^ (β / 2) * (1 + s) ^ (β / 2))) :=
            add_le_add (by linarith [h1_le])
              (mul_le_mul_of_nonneg_left (by linarith [hL_le, hRs_le]) (Real.sqrt_nonneg _))
        _ = (1 + Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2))) * (1 + s) ^ (β / 2) := by ring
    have hu_norm : ‖TauCeti.h1ValueL (wavePos (U s))‖ ≤ M * I₀ := (hboot s hsT).2
    have hux_norm : ‖TauCeti.h1DerivL (wavePos (U s))‖ ≤ M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ)) := by
      have hle : ‖TauCeti.h1DerivL (wavePos (U s))‖ ≤
          energyNorm (exampleOnePotential L β V₀) hV1.isBC (wavePos (U s)) (waveVel (U s)) := by
        rw [energyNorm_def]
        linarith [norm_nonneg (waveVel (U s)),
          norm_nonneg (sqrtPotentialMul (exampleOnePotential L β V₀) hV1.isBC (wavePos (U s)))]
      exact hle.trans (hboot s hsT).1
    have hgn_boot : ‖TauCeti.h1ValueL (wavePos (U s))‖ ^ ((p + 1) / 2) *
          ‖TauCeti.h1DerivL (wavePos (U s))‖ ^ ((p - 1) / 2) ≤
        (M * I₀) ^ ((p + 1) / 2) * (M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ))) ^ ((p - 1) / 2) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hu_norm (by linarith))
        (Real.rpow_le_rpow (norm_nonneg _) hux_norm (by linarith)) (by positivity) (by positivity)
    calc ‖nemytskiiPower p hp (wavePos (U s))‖ +
          invSqrtPotNorm a (exampleOnePotential L β V₀) 0 (nemytskiiPower p hp (wavePos (U s)))
        ≤ ‖TauCeti.h1ValueL (wavePos (U s))‖ ^ ((p + 1) / 2) *
            ‖TauCeti.h1DerivL (wavePos (U s))‖ ^ ((p - 1) / 2) +
            Real.sqrt V₀⁻¹ * (L ^ (β / 2) + (R + s) ^ (β / 2)) *
              (‖TauCeti.h1ValueL (wavePos (U s))‖ ^ ((p + 1) / 2) *
                ‖TauCeti.h1DerivL (wavePos (U s))‖ ^ ((p - 1) / 2)) :=
          add_le_add hgn_le hinv_le
      _ = (1 + Real.sqrt V₀⁻¹ * (L ^ (β / 2) + (R + s) ^ (β / 2))) *
            (‖TauCeti.h1ValueL (wavePos (U s))‖ ^ ((p + 1) / 2) *
              ‖TauCeti.h1DerivL (wavePos (U s))‖ ^ ((p - 1) / 2)) := by ring
      _ ≤ (K_R * (1 + s) ^ (β / 2)) *
            ((M * I₀) ^ ((p + 1) / 2) * (M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ))) ^ ((p - 1) / 2)) :=
          mul_le_mul hfac hgn_boot (by positivity) (by positivity)
      _ = K_R * ((1 + s) ^ (β / 2) *
            ((M * I₀) ^ ((p + 1) / 2) * (M * I₀ * (1 + s) ^ (-(2⁻¹ : ℝ))) ^ ((p - 1) / 2))) := by
          ring
      _ = K_R * (M ^ p * I₀ ^ (p - 1) * I₀ * (1 + s) ^ (-γ)) := by
          rw [rpow_split_semilinear hM hI₀_nn hs.1 hp]
      _ = K_R * (M ^ p * I₀ ^ (p - 1) * I₀) * (1 + s) ^ (-γ) := by ring
  have hint_gamma : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ (-γ)) volume 0 t :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ Or.inl (by
      rw [uIcc_of_le ht.1] at hs; change 1 + s ≠ 0; linarith [hs.1])).intervalIntegrable
  have hint_conv : IntervalIntegrable
      (fun s : ℝ ↦ (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) *
        ((1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-γ))) volume 0 t :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by change 1 + t - s ≠ 0; linarith [hs.2])).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by change 1 + s ≠ 0; linarith [hs.1]))).const_mul _ |>.intervalIntegrable_of_Icc
      ht.1
  have hEn_int : ∫ s in (0 : ℝ)..t,
        (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (‖nemytskiiPower p hp (wavePos (U s))‖ +
          invSqrtPotNorm a (exampleOnePotential L β V₀) 0
            (nemytskiiPower p hp (wavePos (U s)))) ≤
      (K_R * K_int * M ^ p * I₀ ^ (p - 1) * I₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
    have hmono := intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_rpow_neg_half_mul ht.1 hsum_cont) hint_conv fun s hs ↦ by
      have hr_nn : 0 ≤ (1 + t - s) ^ (-(2⁻¹ : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      exact (mul_le_mul_of_nonneg_left (hpt s hs) hr_nn).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    calc (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) *
          ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-γ)
        ≤ (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) * (C_conv * (1 + t) ^ (-(2⁻¹ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hconv_fun ht.1) (by positivity)
      _ ≤ (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) * (K_int * (1 + t) ^ (-(2⁻¹ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith [ht.1]) _))
            (by positivity)
      _ = (K_R * K_int * M ^ p * I₀ ^ (p - 1) * I₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by ring
  have hL2_int : ∫ s in (0 : ℝ)..t, (‖nemytskiiPower p hp (wavePos (U s))‖ +
        invSqrtPotNorm a (exampleOnePotential L β V₀) 0
          (nemytskiiPower p hp (wavePos (U s)))) ≤
      K_R * K_int * M ^ p * I₀ ^ (p - 1) * I₀ := by
    have hmono := intervalIntegral.integral_mono_on ht.1
      (hsum_cont.intervalIntegrable_of_Icc ht.1)
      (hint_gamma.const_mul (K_R * (M ^ p * I₀ ^ (p - 1) * I₀))) fun s hs ↦ by
      exact (hpt s hs).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    calc (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) * ∫ s in (0 : ℝ)..t, (1 + s) ^ (-γ)
        ≤ (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) * (γ - 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_one_add_rpow_neg_le_global hγ ht.1) (by positivity)
      _ ≤ (K_R * (M ^ p * I₀ ^ (p - 1) * I₀)) * K_int :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = K_R * K_int * M ^ p * I₀ ^ (p - 1) * I₀ := by ring
  refine ⟨?_, ?_⟩
  · calc energyNorm (exampleOnePotential L β V₀) hV1.isBC (wavePos (U t)) (waveVel (U t))
        ≤ C_duh * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ)) +
            C_duh * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) *
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a (exampleOnePotential L β V₀) 0
                  (nemytskiiPower p hp (wavePos (U s)))) := hduh.1
      _ ≤ C_duh * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ)) +
            C_duh * ((K_R * K_int * M ^ p * I₀ ^ (p - 1) * I₀) * (1 + t) ^ (-(2⁻¹ : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hEn_int hC_duh.le)
      _ = (C_duh + C_nl * M ^ p * I₀ ^ (p - 1)) * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
          dsimp only [C_nl]; ring
  · calc ‖TauCeti.h1ValueL (wavePos (U t))‖
        ≤ C_duh * I₀ + C_duh * ∫ s in (0 : ℝ)..t, (‖nemytskiiPower p hp (wavePos (U s))‖ +
            invSqrtPotNorm a (exampleOnePotential L β V₀) 0
              (nemytskiiPower p hp (wavePos (U s)))) :=
          hduh.2
      _ ≤ C_duh * I₀ + C_duh * (K_R * K_int * M ^ p * I₀ ^ (p - 1) * I₀) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hL2_int hC_duh.le)
      _ = (C_duh + C_nl * M ^ p * I₀ ^ (p - 1)) * I₀ := by
          dsimp only [C_nl]; ring

private lemma norm_wavePhase_le_of_energy_and_l2 {V : ℝ → ℝ} (hV : IsBC V) {U : WavePhase}
    {B : ℝ} (hB : 0 ≤ B) (hEn : energyNorm V hV (wavePos U) (waveVel U) ≤ B)
    (hL2 : ‖TauCeti.h1ValueL (wavePos U)‖ ≤ B) : ‖U‖ ≤ Real.sqrt 2 * B := by
  have h1 : ‖waveVel U‖ + ‖TauCeti.h1DerivL (wavePos U)‖ ≤ B := by
    have he := hEn; rw [energyNorm_def] at he
    linarith [norm_nonneg (sqrtPotentialMul V hV (wavePos U))]
  have hsq_sum : ‖waveVel U‖ ^ 2 + ‖TauCeti.h1DerivL (wavePos U)‖ ^ 2 ≤ B ^ 2 := by
    have hsq : (‖waveVel U‖ + ‖TauCeti.h1DerivL (wavePos U)‖) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [norm_nonneg (waveVel U), norm_nonneg (TauCeti.h1DerivL (wavePos U))]
  have hU_sq : ‖U‖ ^ 2 ≤ (Real.sqrt 2 * B) ^ 2 := by
    rw [← wavePair_wavePos_waveVel U, norm_sq_wavePair, TauCeti.norm_sq_h1_eq, mul_pow,
      Real.sq_sqrt (by norm_num)]
    have hL2_sq : ‖TauCeti.h1ValueL (wavePos U)‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hL2 2
    linarith
  exact (sq_le_sq₀ (norm_nonneg U) (by positivity)).mp hU_sq

private lemma isSemilinearWaveMild_zero (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) {p : ℝ}
    (hp : 1 < p) (U₀ : WavePhase) :
    IsSemilinearWaveMild a V ha hV p hp U₀ 0 (fun _ ↦ U₀) := by
  rw [isSemilinearWaveMild_iff]
  refine ⟨le_rfl, continuousOn_const, fun t ht ↦ ?_⟩
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst ht0
  rw [(waveSemigroup a V ha hV).duhamel_zero_right]

private lemma isSemilinearWaveMild_mono {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {T₁ T₂ : ℝ} {U : ℝ → WavePhase}
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) (hU : IsSemilinearWaveMild a V ha hV p hp U₀ T₂ U) :
    IsSemilinearWaveMild a V ha hV p hp U₀ T₁ U := by
  rw [isSemilinearWaveMild_iff]
  exact ⟨hT₁, hU.continuousOn.mono (Icc_subset_Icc_right hT),
    fun t ht ↦ hU.eq_duhamel ⟨ht.1, ht.2.trans hT⟩⟩

private lemma isGlobalSemilinearWaveMild_zero (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) {p : ℝ}
    (hp : 1 < p) : IsGlobalSemilinearWaveMild a V ha hV p hp 0 (fun _ ↦ 0) := by
  rw [isGlobalSemilinearWaveMild_iff]
  refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
  rw [(waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ 0 ht, map_zero]
  simp only [wavePos.map_zero, nemytskiiPower_zero, wavePair_zero, map_zero,
    intervalIntegral.integral_zero, add_zero]

private lemma theorem3_1_bootstrap (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ β V₀ p R : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (hR : L < R) (hp_star : pStar β < p) (hp : 1 < p)
    {C_duh C_conv : ℝ} (hC_duh : 0 < C_duh) (hC_conv : 0 < C_conv)
    (hduh_fun : ∀ {T : ℝ} {U₀ : WavePhase} {U : ℝ → WavePhase},
      IsSemilinearWaveMild a (exampleOnePotential L β V₀) ha1.isBC
        (isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀).isBC p hp U₀ T U →
      IsCompactlySupportedData R (wavePos U₀) (waveVel U₀) →
      ∀ t ∈ Set.Icc 0 T,
        energyNorm (exampleOnePotential L β V₀)
            (isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀).isBC
            (wavePos (U t)) (waveVel (U t)) ≤
          C_duh * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) *
              (1 + t) ^ (-(2⁻¹ : ℝ)) +
            C_duh * ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) *
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a (exampleOnePotential L β V₀) 0
                  (nemytskiiPower p hp (wavePos (U s)))) ∧
        ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
          C_duh * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) +
            C_duh * ∫ s in (0 : ℝ)..t,
              (‖nemytskiiPower p hp (wavePos (U s))‖ +
                invSqrtPotNorm a (exampleOnePotential L β V₀) 0
                  (nemytskiiPower p hp (wavePos (U s)))))
    (hconv_fun : ∀ {t : ℝ}, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-((p - 1) / 4 - β / 2)) ≤
        C_conv * (1 + t) ^ (-(2⁻¹ : ℝ)))
    {U₀ : WavePhase} (hU₀_sup : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀))
    (hI₀_pos : 0 < initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀))
    (hI₀_pow : C_duh +
      (C_duh * (1 + Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2))) *
        max C_conv (((p - 1) / 4 - β / 2) - 1)⁻¹) *
      (2 * C_duh) ^ p *
      initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) ^ (p - 1) ≤
      (3 / 4 : ℝ) * (2 * C_duh)) :
    ∀ {T : ℝ} {U : ℝ → WavePhase},
      IsSemilinearWaveMild a (exampleOnePotential L β V₀) ha1.isBC
        (isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀).isBC p hp U₀ T U →
      ∀ t ∈ Set.Icc 0 T,
        energyNorm (exampleOnePotential L β V₀)
            (isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀).isBC
            (wavePos (U t)) (waveVel (U t)) <
          (2 * C_duh) * initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) *
            (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
        ‖TauCeti.h1ValueL (wavePos (U t))‖ <
          (2 * C_duh) *
            initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) := by
  have hV1 := isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀
  let γ : ℝ := (p - 1) / 4 - β / 2
  let C_nl : ℝ := C_duh * (1 + Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2))) *
    max C_conv (γ - 1)⁻¹
  let M : ℝ := 2 * C_duh
  have hM_pos : 0 < M := by positivity
  let I₀ : ℝ := initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀)
  intro T U hU
  let E_f : ℝ → ℝ := fun t ↦
    energyNorm (exampleOnePotential L β V₀) hV1.isBC (wavePos (U t)) (waveVel (U t))
  let R_E : ℝ → ℝ := fun t ↦ M * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ))
  let L_f : ℝ → ℝ := fun t ↦ ‖TauCeti.h1ValueL (wavePos (U t))‖
  let S_bad : Set ℝ := {t ∈ Set.Icc 0 T | R_E t ≤ E_f t ∨ M * I₀ ≤ L_f t}
  have hEf_cont : ContinuousOn E_f (Set.Icc 0 T) :=
    continuousOn_energyNorm_comp (exampleOnePotential L β V₀) hV1.isBC hU.continuousOn
  have hRE_cont : ContinuousOn R_E (Set.Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by change 1 + s ≠ 0; linarith [hs.1]))
  have hLf_cont : ContinuousOn L_f (Set.Icc 0 T) :=
    ((TauCeti.h1ValueL.comp wavePos).continuous.comp_continuousOn hU.continuousOn).norm
  have hS_closed : IsClosed S_bad := by
    have h1 : IsClosed {t ∈ Set.Icc 0 T | R_E t ≤ E_f t} :=
      isClosed_Icc.isClosed_le hRE_cont hEf_cont
    have h2 : IsClosed {t ∈ Set.Icc 0 T | M * I₀ ≤ L_f t} :=
      isClosed_Icc.isClosed_le continuousOn_const hLf_cont
    have heq : S_bad = {t ∈ Set.Icc 0 T | R_E t ≤ E_f t} ∪
        {t ∈ Set.Icc 0 T | M * I₀ ≤ L_f t} := by
      ext t; simp only [S_bad, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact h1.union h2
  have hS_empty : S_bad = ∅ := by
    by_contra hne
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      (isCompact_Icc.of_isClosed_subset hS_closed fun _ h ↦ h.1).exists_isMinOn
        (Set.nonempty_iff_ne_empty.mpr hne) continuousOn_id
    have h0_not : (0 : ℝ) ∉ S_bad := by
      have h0 := hduh_fun hU hU₀_sup 0 ⟨le_rfl, hU.nonneg⟩
      simp only [intervalIntegral.integral_same, mul_zero, add_zero, Real.one_rpow, mul_one] at h0
      change ¬((0 ∈ Set.Icc 0 T) ∧ (R_E 0 ≤ E_f 0 ∨ M * I₀ ≤ L_f 0))
      intro h0m
      rcases h0m.2 with hbad | hbad
      · have : R_E 0 = M * I₀ := by simp [R_E]
        dsimp only [E_f, M, I₀] at hbad ⊢
        nlinarith [h0.1, hC_duh, hI₀_pos]
      · dsimp only [L_f, M, I₀] at hbad ⊢
        nlinarith [h0.2, hC_duh, hI₀_pos]
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (fun h ↦ h0_not (h ▸ ht₀_mem))
    have hsub_le : ∀ s ∈ Set.Icc 0 t₀, E_f s ≤ R_E s ∧ L_f s ≤ M * I₀ := by
      intro s hs
      rcases hs.2.eq_or_lt with hs_eq | hs_lt
      · let seq : ℕ → ℝ := fun n ↦ t₀ * ((n : ℝ) / ((n : ℝ) + 1))
        have hseq_nn : ∀ n : ℕ, 0 ≤ seq n := fun n ↦ by dsimp [seq]; positivity
        have hseq_lt : ∀ n : ℕ, seq n < t₀ := fun n ↦ by
          dsimp [seq]
          have hdiv : (n : ℝ) / ((n : ℝ) + 1) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith)
          nlinarith
        have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc 0 T := fun n ↦
          ⟨hseq_nn n, (hseq_lt n).le.trans ht₀_mem.1.2⟩
        have hseq_tend : Tendsto seq atTop (𝓝 t₀) := by
          have hdiv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
            have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            rw [sub_zero] at h1
            refine h1.congr fun n ↦ ?_
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn1]; ring
          simpa only [mul_one] using tendsto_const_nhds.mul hdiv_tend
        have hseq_nhds : Tendsto seq atTop (𝓝[Set.Icc 0 T] t₀) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
            (Eventually.of_forall hseq_mem)
        have hnot_bad : ∀ n : ℕ, seq n ∉ S_bad := fun n hm ↦
          absurd (ht₀_min hm) (not_le.mpr (hseq_lt n))
        have hE_lt : ∀ n : ℕ, E_f (seq n) ≤ R_E (seq n) := fun n ↦
          (not_or.mp (fun h ↦ hnot_bad n ⟨hseq_mem n, h⟩)).1 |> le_of_not_ge
        have hL_lt : ∀ n : ℕ, L_f (seq n) ≤ M * I₀ := fun n ↦
          (not_or.mp (fun h ↦ hnot_bad n ⟨hseq_mem n, h⟩)).2 |> le_of_not_ge
        rw [hs_eq]
        exact ⟨le_of_tendsto_of_tendsto' ((hEf_cont t₀ ht₀_mem.1).tendsto.comp hseq_nhds)
            ((hRE_cont t₀ ht₀_mem.1).tendsto.comp hseq_nhds) hE_lt,
          le_of_tendsto_of_tendsto' ((hLf_cont t₀ ht₀_mem.1).tendsto.comp hseq_nhds)
            tendsto_const_nhds hL_lt⟩
      · have hs_not : s ∉ S_bad := fun hm ↦ absurd (ht₀_min hm) (not_le.mpr hs_lt)
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀_mem.1.2⟩
        have hno := not_or.mp fun h ↦ hs_not ⟨hs_mem, h⟩
        exact ⟨(not_le.mp hno.1).le, (not_le.mp hno.2).le⟩
    have hstep := semilinear_apriori_step a ha1 ha2 hβ hV₀ hR hp_star hp
      hC_duh hC_conv hduh_fun hconv_fun hM_pos.le
      (isSemilinearWaveMild_mono ht₀_pos.le ht₀_mem.1.2 hU) hU₀_sup hsub_le t₀
      ⟨ht₀_pos.le, le_rfl⟩
    have ht₀_E_lt : E_f t₀ < R_E t₀ := by
      have h1 : (C_duh + C_nl * M ^ p * I₀ ^ (p - 1)) * I₀ < M * I₀ :=
        mul_lt_mul_of_pos_right (by dsimp only [C_nl, M, γ, I₀] at hI₀_pow ⊢; linarith) hI₀_pos
      have hpow_pos : 0 < (1 + t₀) ^ (-(2⁻¹ : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      exact hstep.1.trans_lt (mul_lt_mul_of_pos_right h1 hpow_pos)
    have ht₀_L_lt : L_f t₀ < M * I₀ :=
      hstep.2.trans_lt
        (mul_lt_mul_of_pos_right (by dsimp only [C_nl, M, γ, I₀] at hI₀_pow ⊢; linarith) hI₀_pos)
    rcases ht₀_mem.2 with hbad | hbad
    · exact absurd hbad (not_le.mpr ht₀_E_lt)
    · exact absurd hbad (not_le.mpr ht₀_L_lt)
  intro t ht
  have ht_not : t ∉ S_bad := by rw [hS_empty]; exact Set.notMem_empty t
  have hno := not_or.mp fun h ↦ ht_not ⟨ht, h⟩
  exact ⟨not_le.mp hno.1, not_le.mp hno.2⟩

private lemma theorem3_1_glue (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) {p : ℝ} (hp : 1 < p)
    {M I₀ : ℝ} (hM_pos : 0 < M) (hI₀_nn : 0 ≤ I₀) {U₀ : WavePhase}
    (hboot : ∀ {T : ℝ} {U : ℝ → WavePhase},
      IsSemilinearWaveMild a V ha hV p hp U₀ T U →
      ∀ t ∈ Set.Icc 0 T,
        energyNorm V hV (wavePos (U t)) (waveVel (U t)) < M * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
        ‖TauCeti.h1ValueL (wavePos (U t))‖ < M * I₀) :
    ∃ U : ℝ → WavePhase,
      IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U ∧
      (∀ U' : ℝ → WavePhase, IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U' →
        Set.EqOn U' U (Set.Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ TauCeti.h1ValueL (wavePos (U s))) (waveVel (U t))
          (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤ M * I₀ ∧
        energyNorm V hV (wavePos (U t)) (waveVel (U t)) ≤ M * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ))) := by
  let R₀ : ℝ := Real.sqrt 2 * (M * I₀)
  have hR₀_nn : 0 ≤ R₀ := by positivity
  obtain ⟨τ, hτ_pos, hloc⟩ := exists_local_isSemilinearWaveMild a V ha hV hp hR₀_nn
  have hex_n : ∀ n : ℕ, ∃ U_n : ℝ → WavePhase,
      IsSemilinearWaveMild a V ha hV p hp U₀ ((n : ℝ) * τ) U_n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨fun _ ↦ U₀, isSemilinearWaveMild_zero a V ha hV hp U₀⟩
    | succ k ih =>
      obtain ⟨U_k, hU_k⟩ := ih
      have hkτ_mem : (k : ℝ) * τ ∈ Set.Icc 0 ((k : ℝ) * τ) :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hτ_pos.le, le_rfl⟩
      obtain ⟨hE_k, hL_k⟩ := hboot hU_k ((k : ℝ) * τ) hkτ_mem
      have h1pos : 0 < 1 + (k : ℝ) * τ := by positivity
      have hpow_le : (1 + (k : ℝ) * τ) ^ (-(2⁻¹ : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg h1pos.le]
        exact inv_le_one_of_one_le₀
          (Real.one_le_rpow (by linarith [mul_nonneg (Nat.cast_nonneg k) hτ_pos.le])
            (by norm_num))
      have hEn_bd : energyNorm V hV (wavePos (U_k ((k : ℝ) * τ)))
          (waveVel (U_k ((k : ℝ) * τ))) ≤ M * I₀ :=
        hE_k.le.trans (mul_le_of_le_one_right (by positivity) hpow_le)
      have hnorm_bd : ‖U_k ((k : ℝ) * τ)‖ ≤ R₀ :=
        norm_wavePhase_le_of_energy_and_l2 hV (by positivity) hEn_bd hL_k.le
      obtain ⟨V_k, hV_k⟩ := hloc (U_k ((k : ℝ) * τ)) hnorm_bd
      refine ⟨fun t ↦ if t ≤ (k : ℝ) * τ then U_k t else V_k (t - (k : ℝ) * τ), ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact hU_k.concat hV_k
  choose U_seq hU_seq using hex_n
  let U : ℝ → WavePhase := fun t ↦ if t < 0 then U₀ else U_seq (Nat.ceil (t / τ)) t
  have hU_eq_seq : ∀ {N : ℕ} {t : ℝ}, t ∈ Set.Icc 0 ((N : ℝ) * τ) → U t = U_seq N t := by
    intro N t ht
    have ht_nneg : ¬t < 0 := not_lt.mpr ht.1
    dsimp only [U]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_nneg]
    let m : ℕ := Nat.ceil (t / τ)
    have hm_le_N : m ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hτ_pos).mpr ht.2)
    have ht_le_m : t ≤ (m : ℝ) * τ := (div_le_iff₀ hτ_pos).mp (Nat.le_ceil (t / τ))
    have hm_le_N_mul : (m : ℝ) * τ ≤ (N : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le_N) hτ_pos.le
    have hU_N_res := isSemilinearWaveMild_mono (mul_nonneg (Nat.cast_nonneg m) hτ_pos.le)
      hm_le_N_mul (hU_seq N)
    exact eqOn_of_isSemilinearWaveMild (hU_seq m) hU_N_res ⟨ht.1, ht_le_m⟩
  have hU_cont : ContinuousOn U (Set.Ici 0) := by
    intro t ht
    let N : ℕ := Nat.ceil (t / τ) + 1
    have ht_lt_N : t < (N : ℝ) * τ := by
      have h1 : t / τ < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith [Nat.le_ceil (t / τ)]
      exact (div_lt_iff₀ hτ_pos).mp h1
    have hev : U =ᶠ[𝓝[Set.Ici 0] t] U_seq N := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt_N), self_mem_nhdsWithin]
        with s hs_lt hs_nonneg
      exact hU_eq_seq ⟨Set.mem_Ici.mp hs_nonneg, (Set.mem_Iio.mp hs_lt).le⟩
    have hcN : ContinuousWithinAt (U_seq N) (Set.Ici 0) t := by
      have hcIcc := (hU_seq N).continuousOn t ⟨ht, ht_lt_N.le⟩
      have hnhds : Set.Icc 0 ((N : ℝ) * τ) ∈ 𝓝[Set.Ici 0] t := by
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0)
          (isOpen_Iio.mem_nhds ht_lt_N)) fun s hs ↦ ⟨hs.1, hs.2.le⟩
      exact hcIcc.mono_left (nhdsWithin_le_iff.mpr hnhds)
    exact hcN.congr_of_eventuallyEq hev (hU_eq_seq ⟨ht, ht_lt_N.le⟩)
  have hU_glob : IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U := by
    rw [isGlobalSemilinearWaveMild_iff]
    refine ⟨hU_cont, fun t ht ↦ ?_⟩
    let N : ℕ := Nat.ceil (t / τ) + 1
    have ht_le_N : t ≤ (N : ℝ) * τ := by
      have h1 : t / τ ≤ (N : ℝ) := by
        dsimp only [N]; push_cast; linarith [Nat.le_ceil (t / τ)]
      exact (div_le_iff₀ hτ_pos).mp h1
    have ht_mem : t ∈ Set.Icc 0 ((N : ℝ) * τ) := ⟨ht, ht_le_N⟩
    rw [hU_eq_seq ht_mem, (hU_seq N).eq_duhamel ht_mem,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [hU_eq_seq ⟨hs.1, hs.2.trans ht_le_N⟩]
  refine ⟨U, hU_glob, fun U' hU' ↦ eqOn_of_isGlobalSemilinearWaveMild hU' hU_glob,
    fun t ht ↦ hU_glob.hasDerivWithinAt_h1ValueL_wavePos ht, fun t ht ↦ ?_⟩
  let N : ℕ := Nat.ceil (t / τ) + 1
  have ht_le_N : t ≤ (N : ℝ) * τ := by
    have h1 : t / τ ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (t / τ)]
    exact (div_le_iff₀ hτ_pos).mp h1
  have ht_mem : t ∈ Set.Icc 0 ((N : ℝ) * τ) := ⟨ht, ht_le_N⟩
  have hb := hboot (hU_seq N) t ht_mem
  rw [← hU_eq_seq ht_mem] at hb
  exact ⟨hb.2.le, hb.1.le⟩

/-- **Theorem 3.1 (Global small-data existence and decay for the semilinear problem)**:
Let `β > 1`, `V = exampleOnePotential L β V₀` satisfying Theorem 1.1 (`2 V₀ / L^β < (4 C*)⁻¹`),
compactly supported initial data `(B.1)` (`R > L`), and supercritical power `(B.2)` (`p > p*(β)`).
Then there exist `δ > 0` and `C > 0` such that whenever `I₀ < δ`, the semilinear wave equation
`u_{tt} - u_{xx} + V u + a u_t = |u|^p` admits a unique global mild solution `U` in
`C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` satisfying `‖u(t, ·)‖ ≤ C I₀` and
`‖U(t)‖_E ≤ C I₀ (1 + t)^{-1/2}` for all `t ≥ 0`. -/
theorem theorem3_1 (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ β V₀ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (hsmall : 2 * V₀ / L ^ β < (4 * max 4 (12 * L ^ 2))⁻¹) {R p : ℝ}
    (hR : L < R) (hp_star : pStar β < p) :
    let V := exampleOnePotential L β V₀
    let hV1 := isPotentialV1_exampleOnePotential ha2.L_pos hβ hV₀
    let hp : 1 < p := by linarith [pStar_def β]
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {U₀ : WavePhase},
      IsCompactlySupportedData R (wavePos U₀) (waveVel U₀) →
      initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) < δ →
      ∃ U : ℝ → WavePhase,
        IsGlobalSemilinearWaveMild a V ha1.isBC hV1.isBC p hp U₀ U ∧
        (∀ U' : ℝ → WavePhase, IsGlobalSemilinearWaveMild a V ha1.isBC hV1.isBC p hp U₀ U' →
          Set.EqOn U' U (Set.Ici 0)) ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt (fun s ↦ TauCeti.h1ValueL (wavePos (U s))) (waveVel (U t))
            (Set.Ici 0) t) ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
            C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ∧
          energyNorm V hV1.isBC (wavePos (U t)) (waveVel (U t)) ≤
            C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ))) := by
  dsimp only
  have hL := ha2.L_pos
  have hV1 := isPotentialV1_exampleOnePotential hL hβ hV₀
  have hV2 := isPotentialV2_exampleOnePotential hL hβ hV₀
  have hV0 : exampleOnePotential L β V₀ 0 < (4 * max 4 (12 * L ^ 2))⁻¹ := by
    rwa [exampleOnePotential_zero hL (zero_lt_one.trans hβ)]
  have hp : 1 < p := by linarith [pStar_def β]
  obtain ⟨C_duh, hC_duh, hduh_fun⟩ :=
    semilinear_duhamel_bounds a (exampleOnePotential L β V₀) ha1 ha2 hV1 hV2 hV0 hp
  let γ : ℝ := (p - 1) / 4 - β / 2
  have hγ : 1 < γ := by
    have hps := pStar_def β
    dsimp only [γ]; linarith
  obtain ⟨C_conv, hC_conv, hconv_fun⟩ := convolution_decay_rpow_le hγ
  let K_R : ℝ := 1 + Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2))
  let K_int : ℝ := max C_conv (γ - 1)⁻¹
  let C_nl : ℝ := C_duh * K_R * K_int
  have hC_nl : 0 < C_nl := by
    have h1 : 0 ≤ Real.sqrt V₀⁻¹ * (2 * (max R 1) ^ (β / 2)) := by positivity
    have hKR : 0 < K_R := by dsimp [K_R]; linarith
    have hKint : 0 < K_int := lt_of_lt_of_le hC_conv (le_max_left _ _)
    dsimp only [C_nl]; positivity
  let M : ℝ := 2 * C_duh
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := (C_duh / (2 * C_nl * M ^ p + 1)) ^ ((p - 1)⁻¹)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨δ, hδ_pos, M, hM_pos, fun {U₀} hU₀_sup hI₀_lt ↦ ?_⟩
  let I₀ : ℝ := initialDataNorm 1 a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀)
  have hI₀_nn : 0 ≤ I₀ := initialDataNorm_nonneg 1 a _ _ _
  rcases hI₀_nn.eq_or_lt with hI₀_zero | hI₀_pos
  · have hinv_nn : 0 ≤ invSqrtPotNorm a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) :=
      invSqrtPotNorm_nonneg a _ _ _
    have hsum0 : ‖wavePos U₀‖ + ‖waveVel U₀‖ +
        invSqrtPotNorm a (exampleOnePotential L β V₀) (wavePos U₀) (waveVel U₀) = 0 := by
      simpa only [I₀, initialDataNorm_one] using hI₀_zero.symm
    have hpos0 : wavePos U₀ = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg (wavePos U₀), norm_nonneg (waveVel U₀), hinv_nn])
    have hvel0 : waveVel U₀ = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg (wavePos U₀), norm_nonneg (waveVel U₀), hinv_nn])
    have hU₀_zero : U₀ = 0 := wavePhase_ext (by simpa using hpos0) (by simpa using hvel0)
    subst hU₀_zero
    have hg0 := isGlobalSemilinearWaveMild_zero a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC hp
    refine ⟨fun _ ↦ 0, hg0, fun U' hU' ↦ eqOn_of_isGlobalSemilinearWaveMild hU' hg0,
      fun t ht ↦ hg0.hasDerivWithinAt_h1ValueL_wavePos ht, fun t ht ↦ ?_⟩
    have hI₀_0 : initialDataNorm 1 a (exampleOnePotential L β V₀) 0 0 = 0 := by
      simpa only [I₀, wavePos.map_zero, waveVel.map_zero] using hI₀_zero.symm
    simp only [wavePos.map_zero, waveVel.map_zero, map_zero, norm_zero, energyNorm_zero,
      hI₀_0, mul_zero, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  · have hI₀_pow : C_duh + C_nl * M ^ p * I₀ ^ (p - 1) ≤ (3 / 4 : ℝ) * M := by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hpow_lt : I₀ ^ (p - 1) < δ ^ (p - 1) :=
        Real.rpow_lt_rpow hI₀_nn hI₀_lt hp1
      have hδ_pow : δ ^ (p - 1) = C_duh / (2 * C_nl * M ^ p + 1) := by
        dsimp only [δ]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one]
      have hden_pos : 0 < 2 * C_nl * M ^ p + 1 := by positivity
      have hnl_lt : C_nl * M ^ p * I₀ ^ (p - 1) ≤ C_duh / 2 := by
        have h1 : C_nl * M ^ p * (C_duh / (2 * C_nl * M ^ p + 1)) =
            (C_nl * M ^ p / (2 * C_nl * M ^ p + 1)) * C_duh := by ring
        have h2 : C_nl * M ^ p / (2 * C_nl * M ^ p + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        calc C_nl * M ^ p * I₀ ^ (p - 1)
            ≤ C_nl * M ^ p * (C_duh / (2 * C_nl * M ^ p + 1)) :=
              mul_le_mul_of_nonneg_left (hpow_lt.le.trans_eq hδ_pow) (by positivity)
          _ = (C_nl * M ^ p / (2 * C_nl * M ^ p + 1)) * C_duh := h1
          _ ≤ (1 / 2 : ℝ) * C_duh := mul_le_mul_of_nonneg_right h2 hC_duh.le
          _ = C_duh / 2 := by ring
      dsimp only [M]; linarith
    have hboot : ∀ {T : ℝ} {U : ℝ → WavePhase},
        IsSemilinearWaveMild a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC p hp U₀ T U →
        ∀ t ∈ Set.Icc 0 T,
          energyNorm (exampleOnePotential L β V₀) hV1.isBC (wavePos (U t)) (waveVel (U t)) <
            M * I₀ * (1 + t) ^ (-(2⁻¹ : ℝ)) ∧
          ‖TauCeti.h1ValueL (wavePos (U t))‖ < M * I₀ :=
      fun hU t ht ↦ theorem3_1_bootstrap a ha1 ha2 hβ hV₀ hR hp_star hp hC_duh hC_conv
        hduh_fun hconv_fun hU₀_sup hI₀_pos hI₀_pow hU t ht
    exact theorem3_1_glue a (exampleOnePotential L β V₀) ha1.isBC hV1.isBC hp
      hM_pos hI₀_nn hboot

/-! ### 4. Existential-Threshold Theorem 1.1 and Non-Degenerate Joint Witness -/

/-- Existential-threshold formulation of Theorem 1.1: for every damping `a` satisfying `(A.1)` and
`(A.2)` with radius `L > 0`, there exists `C* > 0` depending only on `L` such that every
potential `V` satisfying `(V.1)`, `(V.2)`, and `V(0) < (4 C*)⁻¹` yields global linear energy
decay and `L²`-boundedness for both `μ = 1` and `μ = 2`. -/
theorem theorem1_1_exists_threshold (a : ℝ → ℝ) (ha1 : IsDampingA1 a) {L ε₁ : ℝ}
    (ha2 : IsDampingA2 a L ε₁) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ (V : ℝ → ℝ) (hV1 : IsPotentialV1 V), IsPotentialV2 V →
      V 0 < (4 * Cstar)⁻¹ →
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℕ}, μ = 1 ∨ μ = 2 → ∀ {U₀ : WavePhase},
        MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)) → MemWeightedL2 V (waveVel U₀) →
        ∀ {t : ℝ}, 0 ≤ t →
          ‖TauCeti.h1ValueL (wavePos
              ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))‖ ≤
            C * initialDataNorm μ a V (wavePos U₀) (waveVel U₀) ∧
          totalEnergy V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
            C * initialDataNorm μ a V (wavePos U₀) (waveVel U₀) ^ 2 * (1 + t)⁻¹ ∧
          energyNorm V hV1.isBC
              (wavePos ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀))
              (waveVel ((waveSemigroup a V ha1.isBC hV1.isBC).realOperator t U₀)) ≤
            C * initialDataNorm μ a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) :=
  ⟨max 4 (12 * L ^ 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun V hV1 hV2 hV0 ↦ theorem1_1_of_mu a V ha1 ha2 hV1 hV2 hV0⟩

private lemma initialDataNorm_one_pos_smul {a V : ℝ → ℝ} (hV1 : IsPotentialV1 V) {c : ℝ}
    (hc : 0 < c) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    initialDataNorm 1 a V (c • u) (c • v) = c * initialDataNorm 1 a V u v := by
  have hinv : invSqrtPotNorm a V (c • u) (c • v) = c * invSqrtPotNorm a V u v := by
    rw [invSqrtPotNorm_def, invSqrtPotNorm_def, invSqrtPotNormSq_def, invSqrtPotNormSq_def]
    have hae : invSqrtPotIntegrand a V (c • u) (c • v) =ᵐ[volume]
        fun x ↦ c ^ 2 * invSqrtPotIntegrand a V u v x := by
      filter_upwards [Lp.coeFn_smul c v, Lp.coeFn_smul c (TauCeti.h1ValueL u)] with x hv hu
      rw [invSqrtPotIntegrand_def, invSqrtPotIntegrand_def, map_smul, hu, hv, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [(hV1.pos x).ne']
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  rw [initialDataNorm_one, initialDataNorm_one, hinv, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc]
  ring

/-- **Non-degenerate joint satisfiability witness** for Theorems 1.1 and 3.1: exhibits an
explicit localized damping `a(x) = min(x², 1)` vanishing at `0` (`a 0 = 0`, `L = 1`, `ε₁ = 1`),
the scale-invariant algebraic potential `exampleOnePotential 1 2 (1 / 100)`, `R = 2 > 1`,
`p = 10 > p*(2) = 9`, and a nonzero compactly supported initial state `U₀ ≠ 0` satisfying all
standing hypotheses together with a nontrivial global decaying semilinear mild solution `U`. -/
theorem theorem3_1_nondegenerate_witness :
    let a : ℝ → ℝ := fun x ↦ min (x ^ 2) 1
    let L : ℝ := 1
    let ε₁ : ℝ := 1
    let β : ℝ := 2
    let V₀ : ℝ := 1 / 100
    let V := exampleOnePotential L β V₀
    let R : ℝ := 2
    let p : ℝ := 10
    a 0 = 0 ∧ IsDampingA1 a ∧ IsDampingA2 a L ε₁ ∧
      IsPotentialV1 V ∧ IsPotentialV2 V ∧ V 0 < (4 * max 4 (12 * L ^ 2))⁻¹ ∧
      1 < β ∧ 0 < V₀ ∧ L < R ∧ pStar β < p ∧
      ∃ U₀ : WavePhase, U₀ ≠ 0 ∧
        IsCompactlySupportedData R (wavePos U₀) (waveVel U₀) ∧
        MemWeightedL2 V (TauCeti.h1ValueL (wavePos U₀)) ∧ MemWeightedL2 V (waveVel U₀) ∧
        0 < initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ∧
        ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ → WavePhase,
          IsGlobalSemilinearWaveMild a V ((isBC_iff _).mpr
            ⟨(continuous_pow 2).min continuous_const, 1, fun x ↦ by
              rw [abs_of_nonneg (le_min (sq_nonneg x) zero_le_one)]; exact min_le_right _ _⟩)
            (isPotentialV1_exampleOnePotential one_pos one_lt_two (by norm_num)).isBC
            p (by norm_num) U₀ U ∧
          U 0 = U₀ ∧
          ∀ t : ℝ, 0 ≤ t →
            ‖TauCeti.h1ValueL (wavePos (U t))‖ ≤
              C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) ∧
            energyNorm V (isPotentialV1_exampleOnePotential one_pos one_lt_two (by norm_num)).isBC
                (wavePos (U t)) (waveVel (U t)) ≤
              C * initialDataNorm 1 a V (wavePos U₀) (waveVel U₀) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  dsimp only
  let a : ℝ → ℝ := fun x ↦ min (x ^ 2) 1
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : IsDampingA1 a :=
    (isDampingA1_iff _).mpr ⟨(isBC_iff _).mpr
      ⟨(continuous_pow 2).min continuous_const, 1, fun x ↦ by
        rw [abs_of_nonneg (le_min (sq_nonneg x) zero_le_one)]; exact min_le_right _ _⟩,
      fun x ↦ le_min (sq_nonneg x) zero_le_one⟩
  have ha2 : IsDampingA2 a 1 1 :=
    (isDampingA2_iff _ _ _).mpr ⟨one_pos, one_pos, fun x hx ↦ by
      have hx2 : (1 : ℝ) ≤ x ^ 2 := by
        simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hx 2
      exact le_min hx2 le_rfl⟩
  have hV1 := isPotentialV1_exampleOnePotential one_pos one_lt_two (by norm_num : (0 : ℝ) < 1 / 100)
  have hV2 := isPotentialV2_exampleOnePotential one_pos one_lt_two (by norm_num : (0 : ℝ) < 1 / 100)
  have hsmall : 2 * (1 / 100 : ℝ) / (1 : ℝ) ^ (2 : ℝ) < (4 * max 4 (12 * (1 : ℝ) ^ 2))⁻¹ := by
    norm_num
  have hV0 : exampleOnePotential 1 2 (1 / 100) 0 < (4 * max 4 (12 * (1 : ℝ) ^ 2))⁻¹ := by
    rw [exampleOnePotential_zero one_pos (by norm_num)]; exact hsmall
  have hR : (1 : ℝ) < 2 := one_lt_two
  have hp_star : pStar 2 < 10 := by rw [pStar_two]; norm_num
  obtain ⟨δ, hδ_pos, C, hC_pos, hth31⟩ :=
    theorem3_1 a ha1 ha2 one_lt_two (by norm_num) hsmall hR hp_star
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ₀ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let w₀ : WavePhase := testPairToWavePhase φ₀ 0
  have hw₀_supp : IsCompactlySupportedData 2 (wavePos w₀) (waveVel w₀) := by
    rw [isCompactlySupportedData_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [h1ValueL_ofTestFunctionH1_ae φ₀] with x hx hgt
      have hpos : wavePos w₀ = ofTestFunctionH1 φ₀ := by
        dsimp only [w₀]; rw [testPairToWavePhase_def, wavePos_wavePair]
      rw [hpos, hx]
      exact b.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le)
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
      have hvel : waveVel w₀ = 0 := by
        dsimp only [w₀]
        rw [testPairToWavePhase_def, waveVel_wavePair, ofTestFunctionH1_def, map_zero, map_zero]
      rw [hvel, hx, Pi.zero_apply]
  have hw₀_pos_ne : ‖TauCeti.h1ValueL (wavePos w₀)‖ ≠ 0 := by
    intro h0
    have hzero : TauCeti.h1ValueL (wavePos w₀) = 0 := norm_eq_zero.mp h0
    have hae : (b : ℝ → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [h1ValueL_ofTestFunctionH1_ae φ₀, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
        with x hx hz
      have hpos : wavePos w₀ = ofTestFunctionH1 φ₀ := by
        dsimp only [w₀]; rw [testPairToWavePhase_def, wavePos_wavePair]
      rw [← hpos, hzero, hz, Pi.zero_apply] at hx
      exact hx.symm
    have hball_null : volume (ball (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
      change b x ≠ 0; rw [hb1]; exact one_ne_zero
    exact (Metric.measure_ball_pos volume (0 : ℝ) one_pos).ne' hball_null
  have hw₀_I_pos : 0 < initialDataNorm 1 a (exampleOnePotential 1 2 (1 / 100))
      (wavePos w₀) (waveVel w₀) := by
    have h1 : 0 < ‖TauCeti.h1ValueL (wavePos w₀)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw₀_pos_ne)
    have h2 : 0 < ‖wavePos w₀‖ := lt_of_lt_of_le h1 (TauCeti.norm_h1ValueL_le _)
    rw [initialDataNorm_one]
    linarith [norm_nonneg (waveVel w₀),
      invSqrtPotNorm_nonneg a (exampleOnePotential 1 2 (1 / 100)) (wavePos w₀) (waveVel w₀)]
  let Iw : ℝ := initialDataNorm 1 a (exampleOnePotential 1 2 (1 / 100)) (wavePos w₀) (waveVel w₀)
  let c : ℝ := δ / (2 * Iw)
  have hc_pos : 0 < c := by positivity
  let U₀ : WavePhase := c • w₀
  have hU₀_ne : U₀ ≠ 0 := by
    intro h0
    have hpos0 : c • TauCeti.h1ValueL (wavePos w₀) = 0 := by
      have : TauCeti.h1ValueL (wavePos U₀) = 0 := by rw [h0, map_zero, map_zero]
      rwa [show wavePos U₀ = c • wavePos w₀ from wavePos.map_smul c w₀, map_smul] at this
    have hnorm0 : ‖c • TauCeti.h1ValueL (wavePos w₀)‖ = 0 := by rw [hpos0, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_eq_zero] at hnorm0
    rcases hnorm0 with hc0 | hw0
    · linarith
    · exact hw₀_pos_ne hw0
  have hU₀_supp : IsCompactlySupportedData 2 (wavePos U₀) (waveVel U₀) := by
    simpa only [U₀, wavePos.map_smul, waveVel.map_smul] using hw₀_supp.smul c
  have hU₀_mem := memWeightedL2_of_isCompactlySupportedData hV1 hU₀_supp
  have hI_eq : initialDataNorm 1 a (exampleOnePotential 1 2 (1 / 100)) (wavePos U₀) (waveVel U₀) =
      δ / 2 := by
    dsimp only [U₀]
    rw [wavePos.map_smul, waveVel.map_smul, initialDataNorm_one_pos_smul hV1 hc_pos]
    dsimp only [c, Iw]; field_simp [hw₀_I_pos.ne']
  have hU₀_I_pos : 0 < initialDataNorm 1 a (exampleOnePotential 1 2 (1 / 100))
      (wavePos U₀) (waveVel U₀) := by rw [hI_eq]; positivity
  have hU₀_I_lt : initialDataNorm 1 a (exampleOnePotential 1 2 (1 / 100))
      (wavePos U₀) (waveVel U₀) < δ := by rw [hI_eq]; linarith
  obtain ⟨U, hU_glob, _, _, hU_dec⟩ := hth31 hU₀_supp hU₀_I_lt
  refine ⟨ha0, ha1, ha2, hV1, hV2, hV0, one_lt_two, by norm_num, hR, hp_star,
    U₀, hU₀_ne, hU₀_supp, hU₀_mem.1, hU₀_mem.2, hU₀_I_pos, C, hC_pos, U, hU_glob,
    (hU_glob.isSemilinearWaveMild le_rfl).apply_zero, hU_dec⟩

end Papers.arxiv_2302_08114
