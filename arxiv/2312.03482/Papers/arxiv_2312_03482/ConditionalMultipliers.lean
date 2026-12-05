/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03482.MultiplierTheory

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Conditional Multipliers and Finite Blaschke Products on Weighted Hardy Spaces

This module formalizes Corollary 6.4 (`main.tex` lines 2325–2338) of Pascal Lefèvre, Daniel Li,
Hervé Queffélec, and Luis Rodríguez-Piazza, *Characterization of weighted Hardy spaces on which all
composition operators are bounded* (`arXiv:2312.03482`):

- Inclusion $\mathcal{M}(H^2, \phi) \subseteq \mathcal{M}(H^2(\beta), \phi)$ for essentially
  decreasing, slowly oscillating weights.
- Characterization of $\mathcal{M}(H^2(\beta), \phi) = H^2(\beta)$ by $\|\phi\|_\infty < 1$.
- Characterization of $\mathcal{M}(H^2(\beta), \phi) = H^\infty(\mathbb{D})$ by finite Blaschke
  products, together with the boundary-modulus characterization
  `isBlaschkeProduct_iff_tendsto_norm_one`.

## Main declarations

- `isConditionalMultiplier_of_hardyWeight`, `isConditionalMultiplier_of_hardyWeight_of_nonconstant`.
- `forall_isConditionalMultiplier_iff_exists_norm_le_lt_one`,
  `forall_isConditionalMultiplier_iff_exists_norm_le_lt_one_of_nonconstant`,
  `conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one`,
  `conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one_of_nonconstant`.
- `isBlaschkeProduct_iff_tendsto_norm_one`, `isBlaschkeProduct_iff_tendsto_norm_one_of_nonconstant`,
  `conditionalMultiplier_eq_hInfty_iff_blaschkeProduct`,
  `conditionalMultiplier_eq_hInfty_iff_blaschkeProduct_of_nonconstant`.

## Source correspondence

All anchors refer to `main.tex`:

- Corollary 6.4 (lines 2325–2338): `isConditionalMultiplier_of_hardyWeight`,
  `isConditionalMultiplier_of_hardyWeight_of_nonconstant`,
  `forall_isConditionalMultiplier_iff_exists_norm_le_lt_one`,
  `forall_isConditionalMultiplier_iff_exists_norm_le_lt_one_of_nonconstant`,
  `conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one`,
  `conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one_of_nonconstant`,
  `isBlaschkeProduct_iff_tendsto_norm_one`, `isBlaschkeProduct_iff_tendsto_norm_one_of_nonconstant`,
  `conditionalMultiplier_eq_hInfty_iff_blaschkeProduct`,
  `conditionalMultiplier_eq_hInfty_iff_blaschkeProduct_of_nonconstant`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 4: Conditional Multipliers $\mathcal{M}(H^2(\beta), \phi)$ (Corollary 6.4) -/

private lemma mapsToWeightedHardy_of_isDiscSelfMap {β : ℕ → ℝ} [IsDiscWeight β]
    (hED : IsEssentiallyDecreasing β) (hSO : IsSlowlyOscillating β) {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) : MapsToWeightedHardy β φ := by
  have h1 := hED.mapsToWeightedHardy_of_map_zero hφ.originFactor (Complex.originFactor_zero φ)
  have h2 := mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO
    (mem_ball_zero_iff.mpr hφ.norm_apply_zero_lt_one)
  exact (WeightedHardySpace.mapsToWeightedHardy_congr fun z hz ↦
    (hφ.eq_discAutMap_originFactor hz).symm).mp
    (WeightedHardySpace.mapsToWeightedHardy_comp hφ.originFactor.2 h2 h1)

/-- Conditional multiplier lifting from $H^2$: if `β` is essentially decreasing and slowly
oscillating, and `φ` is a holomorphic disc self-map, then every conditional `(w, φ)`-multiplier on
the classical Hardy space `WeightedHardySpace hardyWeight` is also a conditional `(w, φ)`-multiplier
on `WeightedHardySpace β`. -/
theorem isConditionalMultiplier_of_hardyWeight {β : ℕ → ℝ} [IsDiscWeight β]
    (hED : IsEssentiallyDecreasing β) (hSO : IsSlowlyOscillating β) {φ w : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier hardyWeight φ w) :
    IsConditionalMultiplier β φ w := by
  let a : ℂ := φ 0
  let ψ : ℂ → ℂ := Complex.originFactor φ
  have hnega : -a ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [a] using mem_ball_zero_iff.mpr hφ.norm_apply_zero_lt_one
  have hw₁_ψ : IsConditionalMultiplier hardyWeight ψ w := by
    refine ⟨hw.1, fun f ↦ ?_⟩
    obtain ⟨f₁, hf₁⟩ := forall_mapsToWeightedHardy_hardyWeight_discAutMap (-a) hnega f
    obtain ⟨g, hg⟩ := hw.2 f₁
    exact ⟨g, fun z hz ↦ by rw [hg hz]; dsimp only; rw [hf₁ (hφ.2 hz)]; rfl⟩
  have hwβ_ψ := hED.isConditionalMultiplier_of_map_zero hφ.originFactor
    (Complex.originFactor_zero φ) hw₁_ψ
  refine ⟨hw.1, fun f ↦ ?_⟩
  obtain ⟨f_a, hf_a⟩ := mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO
    (mem_ball_zero_iff.mpr hφ.norm_apply_zero_lt_one) f
  obtain ⟨g, hg⟩ := hwβ_ψ.2 f_a
  refine ⟨g, fun z hz ↦ ?_⟩
  rw [hg hz]; dsimp only
  rw [hf_a (hφ.originFactor.2 hz), Function.comp_apply, ← hφ.eq_discAutMap_originFactor hz]

/-- Nonconstant-symbol form of conditional multiplier lifting from $H^2$. -/
theorem isConditionalMultiplier_of_hardyWeight_of_nonconstant {β : ℕ → ℝ} [IsDiscWeight β]
    (hED : IsEssentiallyDecreasing β) (hSO : IsSlowlyOscillating β) {φ w : ℂ → ℂ}
    (hφ : IsNonconstantDiscSymbol φ) (hw : IsConditionalMultiplier hardyWeight φ w) :
    IsConditionalMultiplier β φ w :=
  isConditionalMultiplier_of_hardyWeight hED hSO hφ.1 hw

private lemma exists_opNorm_conditionalMultiplierCLM_le {β : ℕ → ℝ} [IsDiscWeight β]
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hall : ∀ w : WeightedHardySpace β, IsConditionalMultiplier β φ w) :
    ∃ C ≥ (0 : ℝ), ∀ w : WeightedHardySpace β,
      ‖WeightedHardySpace.conditionalMultiplierCLM β hφ (hall w)‖ ≤ C * ‖w‖ := by
  let T : WeightedHardySpace β → WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
    fun w ↦ WeightedHardySpace.conditionalMultiplierCLM β hφ (hall w)
  have hRf : ∀ f : WeightedHardySpace β,
      ∃ R : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
        ∀ w : WeightedHardySpace β, R w = T w f := by
    intro f
    let Rlin : WeightedHardySpace β →ₗ[ℂ] WeightedHardySpace β :=
      { toFun := fun w ↦ T w f
        map_add' := fun w₁ w₂ ↦ WeightedHardySpace.ext fun z hz ↦ by
          dsimp only [T]
          rw [WeightedHardySpace.add_apply,
            WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall (w₁ + w₂)) f hz,
            WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall w₁) f hz,
            WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall w₂) f hz,
            WeightedHardySpace.add_apply, add_mul]
        map_smul' := fun c w ↦ WeightedHardySpace.ext fun z hz ↦ by
          dsimp only [T]
          rw [RingHom.id_apply, WeightedHardySpace.smul_apply,
            WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall (c • w)) f hz,
            WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall w) f hz,
            WeightedHardySpace.smul_apply, mul_assoc] }
    have hRcont : Continuous Rlin := Rlin.continuous_of_seq_closed_graph fun u w g hu hRu ↦ by
      refine WeightedHardySpace.ext fun z hz ↦ ?_
      have h1 : Tendsto (fun k : ℕ ↦ Rlin (u k) z) atTop (𝓝 (g z)) := by
        simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
          ((WeightedHardySpace.evalCLM β hz).continuous.tendsto g).comp hRu
      have h2 : Tendsto (fun k : ℕ ↦ Rlin (u k) z) atTop (𝓝 (Rlin w z)) := by
        have hev : Tendsto (fun k : ℕ ↦ u k z) atTop (𝓝 (w z)) := by
          simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
            ((WeightedHardySpace.evalCLM β hz).continuous.tendsto w).comp hu
        have hmul := hev.mul_const (f (φ z))
        have h_eq : ∀ k : ℕ, u k z * f (φ z) = Rlin (u k) z := fun k ↦ by
          change u k z * f (φ z) = WeightedHardySpace.conditionalMultiplierCLM β hφ (hall (u k)) f z
          rw [WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall (u k)) f hz]
        have h_lim : w z * f (φ z) = Rlin w z := by
          change w z * f (φ z) = WeightedHardySpace.conditionalMultiplierCLM β hφ (hall w) f z
          rw [WeightedHardySpace.conditionalMultiplierCLM_apply_of_mem β hφ (hall w) f hz]
        rwa [funext h_eq, h_lim] at hmul
      exact tendsto_nhds_unique h1 h2
    exact ⟨⟨Rlin, hRcont⟩, fun _ ↦ rfl⟩
  let Rf : {f : WeightedHardySpace β // ‖f‖ ≤ 1} →
      (WeightedHardySpace β →L[ℂ] WeightedHardySpace β) := fun i ↦ (hRf i.1).choose
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus (g := Rf) fun w ↦
    ⟨‖T w‖, fun i ↦ by
      rw [(hRf i.1).choose_spec w]
      exact ((T w).le_opNorm i.1).trans (mul_le_of_le_one_right (norm_nonneg _) i.2)⟩
  refine ⟨max C₀ 0, le_max_right _ _, fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right _ _) (norm_nonneg w))
      fun f ↦ ?_⟩
  by_cases hf0 : f = 0
  · subst hf0; simp
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let u : {f : WeightedHardySpace β // ‖f‖ ≤ 1} := ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hfn.le),
        inv_mul_cancel₀ hfn.ne']⟩
    have hf_eq : f = ((‖f‖ : ℝ) : ℂ) • u.1 := by
      dsimp only [u]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hfn.ne', Complex.ofReal_one, one_smul]
    calc
      ‖T w f‖ = ‖((‖f‖ : ℝ) : ℂ) • T w u.1‖ := by rw [← map_smul, ← hf_eq]
      _ = ‖f‖ * ‖Rf u w‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hfn.le, (hRf u.1).choose_spec w]
      _ ≤ ‖f‖ * (‖Rf u‖ * ‖w‖) := mul_le_mul_of_nonneg_left ((Rf u).le_opNorm w) hfn.le
      _ ≤ ‖f‖ * (max C₀ 0 * ‖w‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((hC₀ u).trans (le_max_left _ _)) (norm_nonneg w)) hfn.le
      _ = max C₀ 0 * ‖w‖ * ‖f‖ := by ring

/-- Characterization of full conditional multiplier space: if `β` is an essentially decreasing disc
weight and `φ` is a holomorphic disc self-map, then every `w ∈ WeightedHardySpace β` is a
conditional `(w, φ)`-multiplier on `WeightedHardySpace β` if and only if `sup_{z ∈ 𝔻} ‖φ z‖ < 1`. -/
theorem forall_isConditionalMultiplier_iff_exists_norm_le_lt_one {β : ℕ → ℝ} [IsDiscWeight β]
    (hED : IsEssentiallyDecreasing β) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    (∀ w : WeightedHardySpace β, IsConditionalMultiplier β φ w) ↔
      ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ r := by
  refine ⟨fun hall ↦ ?_, fun ⟨r, hr_lt, hφ_le⟩ w ↦ ?_⟩
  · obtain ⟨C, hC_nn, hTw⟩ := exists_opNorm_conditionalMultiplierCLM_le hφ hall
    have hK_le : ∀ {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.reproducingKernel β (hφ.2 hz)‖ ≤ C := fun {z} hz ↦ by
      let kz := WeightedHardySpace.reproducingKernel β hz
      have hkz_val : ‖kz z‖ = ‖kz‖ ^ 2 := by
        dsimp only [kz]
        rw [← WeightedHardySpace.inner_reproducingKernel_left β hz
          (WeightedHardySpace.reproducingKernel β hz), inner_self_eq_norm_sq_to_K]
        simp
      refine le_of_mul_le_mul_left ?_
        (sq_pos_of_pos (norm_pos_iff.mpr (WeightedHardySpace.reproducingKernel_ne_zero β hz)))
      calc
        ‖kz‖ ^ 2 * ‖WeightedHardySpace.reproducingKernel β (hφ.2 hz)‖ =
            ‖kz z‖ * ‖WeightedHardySpace.reproducingKernel β (hφ.2 hz)‖ := by rw [hkz_val]
        _ ≤ ‖WeightedHardySpace.conditionalMultiplierCLM β hφ (hall kz)‖ * ‖kz‖ :=
          WeightedHardySpace.norm_mul_reproducingKernel_le_conditionalMultiplierCLM
            β hφ (hall kz) hz
        _ ≤ (C * ‖kz‖) * ‖kz‖ := mul_le_mul_of_nonneg_right (hTw kz) (norm_nonneg kz)
        _ = ‖kz‖ ^ 2 * C := by ring
    obtain ⟨C₁, hC₁, hle⟩ := hED
    let B : ℝ := C₁ * β 0
    have hB_pos : 0 < B := mul_pos (zero_lt_one.trans_le hC₁) (IsDiscWeight.pos 0)
    let N : ℕ := 2 * Nat.ceil (C ^ 2 * B) + 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    refine ⟨(1 / 2 : ℝ) ^ ((2 * (N : ℝ))⁻¹),
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity), fun z hz ↦ ?_⟩
    have hφz_mem : ‖φ z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg _, mem_ball_zero_iff.mp (hφ.2 hz)⟩
    have hsum_le : ∑ n ∈ Finset.range N, ‖φ z‖ ^ (2 * n) / β n ≤ C ^ 2 := by
      have h1 := (IsDiscWeight.summable_pow_two_mul_div (β := β) hφz_mem).sum_le_tsum
        (Finset.range N)
        (fun n _ ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (IsDiscWeight.nonneg n))
      rw [← WeightedHardySpace.norm_reproducingKernel_sq β (hφ.2 hz)] at h1
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hK_le hz) 2)
    have hN_mul : (N : ℝ) * (‖φ z‖ ^ (2 * N) / B) ≤ C ^ 2 := by
      calc
        (N : ℝ) * (‖φ z‖ ^ (2 * N) / B) = ∑ _ ∈ Finset.range N, ‖φ z‖ ^ (2 * N) / B := by
          simp [nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range N, ‖φ z‖ ^ (2 * n) / β n := Finset.sum_le_sum fun n hn ↦
          div_le_div₀ (pow_nonneg (norm_nonneg _) _)
            (pow_le_pow_of_le_one (norm_nonneg _) hφz_mem.2.le
              (by have := Finset.mem_range.mp hn; omega))
            (IsDiscWeight.pos n) (hle (Nat.zero_le n))
        _ ≤ C ^ 2 := hsum_le
    have hpow_le_half : ‖φ z‖ ^ (2 * N) ≤ 1 / 2 := by
      have h1 : ‖φ z‖ ^ (2 * N) ≤ C ^ 2 * B / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos, mul_comm]
        have hmul := mul_le_mul_of_nonneg_right hN_mul hB_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hB_pos.ne'] at hmul
      refine h1.trans ?_
      rw [div_le_div_iff₀ hN_pos zero_lt_two]
      have hceil : C ^ 2 * B ≤ (Nat.ceil (C ^ 2 * B) : ℝ) := Nat.le_ceil _
      have hN_cast : (N : ℝ) = 2 * (Nat.ceil (C ^ 2 * B) : ℝ) + 2 := by
        dsimp only [N]; push_cast; ring
      linarith
    have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le_half
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)))
    rwa [show (‖φ z‖ ^ (2 * N)) ^ ((2 * (N : ℝ))⁻¹) = ‖φ z‖ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
        mul_inv_cancel₀ (by positivity), Real.rpow_one]] at hrpow
  · refine ⟨w.differentiableOn, fun f ↦ ?_⟩
    let R : ℝ := max r 0
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (f.continuousOn.mono (Metric.closedBall_subset_ball (max_lt hr_lt zero_lt_one)))
    have hmul : IsWeightedMultiplier β (f ∘ φ) :=
      hED.isWeightedMultiplier_iff_isBoundedHolomorphicOn.mpr (isBoundedHolomorphicOn_iff.mpr
        ⟨f.differentiableOn.comp hφ.1 hφ.2, max M 0, le_max_right _ _, fun z hz ↦
          (hM _ (mem_closedBall_zero_iff.mpr ((hφ_le z hz).trans (le_max_left _ _)))).trans
            (le_max_left _ _)⟩)
    obtain ⟨g, hg⟩ := (isWeightedMultiplier_iff.mp hmul).2 w
    refine ⟨g, fun z hz ↦ ?_⟩
    rw [hg hz]; dsimp only; rw [Function.comp_apply, mul_comm]

/-- Nonconstant-symbol form of full conditional multiplier space (`∀ w ∈ H^2(β)`). -/
theorem forall_isConditionalMultiplier_iff_exists_norm_le_lt_one_of_nonconstant
    {β : ℕ → ℝ} [IsDiscWeight β] (hED : IsEssentiallyDecreasing β)
    {φ : ℂ → ℂ} (hφ : IsNonconstantDiscSymbol φ) :
    (∀ w : WeightedHardySpace β, IsConditionalMultiplier β φ w) ↔
      ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ r :=
  forall_isConditionalMultiplier_iff_exists_norm_le_lt_one hED hφ.1

/-- Set-equality characterization: $\mathcal{M}(H^2(\beta), \phi)$ coincides on
$\mathbb{D}$ with $H^2(\beta)$ if and only if $\sup_{z \in \mathbb{D}} \|\phi(z)\| < 1$. -/
theorem conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one {β : ℕ → ℝ} [IsDiscWeight β]
    (hED : IsEssentiallyDecreasing β) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    (∀ w : ℂ → ℂ, IsConditionalMultiplier β φ w ↔
      ∃ g : WeightedHardySpace β, Set.EqOn g w (Metric.ball (0 : ℂ) 1)) ↔
      ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ r := by
  rw [← forall_isConditionalMultiplier_iff_exists_norm_le_lt_one hED hφ]
  refine ⟨fun h w ↦ (h w).mpr ⟨w, fun _ _ ↦ rfl⟩, fun hall w ↦ ⟨fun hw ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := hw.2 (WeightedHardySpace.monomial β 0)
    exact ⟨g, fun z hz ↦ by
      rw [hg hz]; dsimp only
      rw [WeightedHardySpace.monomial_apply_of_mem β 0 (hφ.2 hz), pow_zero, mul_one]⟩
  · refine ⟨g.differentiableOn.congr hg.symm, fun f ↦ ?_⟩
    obtain ⟨h, hh⟩ := (hall g).2 f
    exact ⟨h, fun z hz ↦ by rw [hh hz]; dsimp only; rw [hg hz]⟩

/-- Nonconstant-symbol set-equality characterization of $\mathcal{M}(H^2(\beta), \phi) =
H^2(\beta)$. -/
theorem conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one_of_nonconstant
    {β : ℕ → ℝ} [IsDiscWeight β] (hED : IsEssentiallyDecreasing β)
    {φ : ℂ → ℂ} (hφ : IsNonconstantDiscSymbol φ) :
    (∀ w : ℂ → ℂ, IsConditionalMultiplier β φ w ↔
      ∃ g : WeightedHardySpace β, Set.EqOn g w (Metric.ball (0 : ℂ) 1)) ↔
      ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ r :=
  conditionalMultiplier_eq_space_iff_exists_norm_le_lt_one hED hφ.1

/-! #### Finite Blaschke Product Characterization (Corollary 6.4, Part 3) -/

private def radialUnit (z : ℂ) : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z

private lemma norm_radialUnit {z : ℂ} (hz : 0 < ‖z‖) : ‖radialUnit z‖ = 1 := by
  dsimp only [radialUnit]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz.le),
    inv_mul_cancel₀ hz.ne']

private lemma tendsto_norm_one_of_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ),
      ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖Complex.blaschkeProduct u A z‖ := by
  have hunif := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (Complex.differentiableOn_blaschkeProduct_closedBall u hA).continuousOn.norm
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  refine ⟨max (1 / 2) (1 - δ / 2), max_lt (by norm_num) (by linarith), fun z hz hr ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith [(le_max_left _ _).trans hr]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ_sph : radialUnit z ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_radialUnit hz_pos)
  have hdist : dist z (radialUnit z) < δ := by
    rw [dist_eq_norm, show z - radialUnit z = (((1 - ‖z‖⁻¹ : ℝ) : ℂ)) * z by
      dsimp only [radialUnit]; push_cast; ring]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonpos (sub_nonpos.mpr ((one_lt_inv₀ hz_pos).mpr hz_lt).le),
      neg_sub, sub_mul, inv_mul_cancel₀ hz_pos.ne', one_mul]
    linarith [(le_max_right _ _).trans hr]
  have hclose := hδ z (ball_subset_closedBall hz) (radialUnit z)
    (sphere_subset_closedBall hζ_sph) hdist
  rw [Real.dist_eq, Complex.norm_blaschkeProduct_eq_one u hA hζ_sph] at hclose
  linarith [(abs_sub_lt_iff.mp hclose).2]

private lemma one_sub_norm_blaschkeProduct_le_const_mul (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    ∃ L ≥ (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ‖Complex.blaschkeProduct u A z‖ ≤ L * (1 - ‖z‖) := by
  have h_an : AnalyticOnNhd ℂ (Complex.blaschkeProduct u A) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.analyticOnNhd_blaschkeProduct_closedBall u hA
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    h_an.deriv.continuousOn
  refine ⟨max M 1, le_max_right _ _, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp only [norm_zero, sub_zero, mul_one]
    linarith [norm_nonneg (Complex.blaschkeProduct u A 0), le_max_right M 1]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hζ_sph : radialUnit z ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_radialUnit hz_pos)
    have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (h_an x hx).differentiableAt)
      (fun x hx ↦ (hM x hx).trans (le_max_left M 1))
      (ball_subset_closedBall hz) (sphere_subset_closedBall hζ_sph)
    have hζ_sub_z : ‖radialUnit z - z‖ = 1 - ‖z‖ := by
      rw [show radialUnit z - z = (((‖z‖⁻¹ - 1 : ℝ) : ℂ)) * z by
        dsimp only [radialUnit]; push_cast; ring]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (sub_nonneg.mpr ((one_lt_inv₀ hz_pos).mpr (mem_ball_zero_iff.mp hz)).le),
        sub_mul, inv_mul_cancel₀ hz_pos.ne', one_mul]
    have h1 : 1 - ‖Complex.blaschkeProduct u A z‖ ≤
        ‖Complex.blaschkeProduct u A (radialUnit z) - Complex.blaschkeProduct u A z‖ := by
      rw [← Complex.norm_blaschkeProduct_eq_one u hA hζ_sph]
      exact norm_sub_norm_le _ _
    exact h1.trans (hmvt.trans_eq (by rw [hζ_sub_z]))

private lemma norm_le_one_of_analyticOnNhd_ball_of_liminf {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hlim : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ r < (1 : ℝ),
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖ζ‖ → ‖g ζ‖ ≤ (1 - ε)⁻¹) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
  intro z hz
  have htend : Tendsto (fun k : ℕ ↦ (1 - ((k + 2 : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.sub h0).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < ((k + 2 : ℝ))⁻¹ := by positivity
  have hk_lt : ((k + 2 : ℝ))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨r₁, hr₁_lt, hr₁⟩ := hlim (((k + 2 : ℝ))⁻¹) ⟨hk_pos, hk_lt⟩
  let R : ℝ := (max (max ‖z‖ r₁) 0 + 1) / 2
  have hmax_lt : max (max ‖z‖ r₁) 0 < 1 :=
    max_lt (max_lt (mem_ball_zero_iff.mp hz) hr₁_lt) zero_lt_one
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right (max ‖z‖ r₁) 0]
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hz_ballR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp only [R]
    linarith [(le_max_left ‖z‖ r₁).trans (le_max_left _ 0)]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hg.differentiableOn.mono (closure_ball (0 : ℂ) hR_pos.ne' ▸
      Metric.closedBall_subset_ball hR_lt)).diffContOnCl (fun ζ hζ ↦ ?_)
    (subset_closure hz_ballR)
  rw [frontier_ball (0 : ℂ) hR_pos.ne', mem_sphere_zero_iff_norm] at hζ
  exact hr₁ ζ (by rw [mem_ball_zero_iff, hζ]; exact hR_lt)
    (by rw [hζ]; dsimp only [R]; linarith [(le_max_right ‖z‖ r₁).trans (le_max_left _ 0)])

private lemma eq_const_circle_of_nonvanishing_tendsto_norm_one {φ : ℂ → ℂ}
    (hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1)
    (hφ_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ 0)
    (hlim : ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖φ z‖) :
    ∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧
      Set.EqOn φ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1) := by
  let ψ : ℂ → ℂ := fun z ↦ (φ z)⁻¹
  have hψ_le := norm_le_one_of_analyticOnNhd_ball_of_liminf (g := ψ)
    (fun z hz ↦ (hφ_an z hz).inv (hφ_ne z hz)) fun ε ⟨hε0, hε1⟩ ↦ by
      obtain ⟨r, hr_lt, hr⟩ := hlim ε hε0
      exact ⟨r, hr_lt, fun ζ hζ hr_le ↦ by
        dsimp only [ψ]; rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr hε1) (hr ζ hζ hr_le).le⟩
  have hnorm1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ = 1 := fun z hz ↦ by
    refine le_antisymm (hφ_le z hz) ?_
    have h1 := hψ_le z hz
    dsimp only [ψ] at h1
    rw [norm_inv] at h1
    have hφ_pos : 0 < ‖φ z‖ := norm_pos_iff.mpr (hφ_ne z hz)
    have hmul := mul_le_mul_of_nonneg_left h1 hφ_pos.le
    rwa [mul_inv_cancel₀ hφ_pos.ne', mul_one] at hmul
  have hconst := Complex.eq_const_of_exists_max hφ_an.differentiableOn
    (mem_ball_self zero_lt_one) (fun z hz ↦ by
      change ‖φ z‖ ≤ ‖φ 0‖
      rw [hnorm1 z hz, hnorm1 0 (mem_ball_self zero_lt_one)])
  let u : Circle := ⟨φ 0, mem_sphere_zero_iff_norm.mpr (hnorm1 0 (mem_ball_self zero_lt_one))⟩
  exact ⟨u, 0, Complex.isUnitDiscBlaschkeZeros_zero, fun z hz ↦ by
    rw [hconst hz, Complex.blaschkeProduct_zero]; rfl⟩

private lemma exists_blaschkeProduct_eqOn_of_zeroOrder_le :
    ∀ (N : ℕ) {φ : ℂ → ℂ},
      AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) →
      (∀ ε > (0 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖φ z‖) →
      ∀ (S : Finset ℂ),
        (∀ w ∈ S, w ∈ Metric.ball (0 : ℂ) 1) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = 0 → z ∈ S) →
        (∑ w ∈ S, analyticOrderNatAt φ w) ≤ N →
        ∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧
          Set.EqOn φ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1)
  | 0, φ, hφ_an, hφ_le, hlim, S, _, hS, hsum => by
    refine eq_const_circle_of_nonvanishing_tendsto_norm_one hφ_an hφ_le (fun z hz hz0 ↦ ?_) hlim
    have hord_le : analyticOrderNatAt φ z ≤ 0 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hS z hz hz0)).trans hsum
    have htop := TauCeti.analyticOrderAt_ne_top_of_zeros_subset isOpen_ball hz hS
    have hcast := Nat.cast_analyticOrderNatAt htop
    rw [Nat.eq_zero_of_le_zero hord_le, Nat.cast_zero] at hcast
    exact ((hφ_an z hz).analyticOrderAt_eq_zero.not.mpr (not_not.mpr hz0)) hcast.symm
  | N + 1, φ, hφ_an, hφ_le, hlim, S, hS_ball, hS, hsum => by
    by_cases hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ 0
    · exact eq_const_circle_of_nonvanishing_tendsto_norm_one hφ_an hφ_le hne hlim
    · push Not at hne
      obtain ⟨a, ha, ha0⟩ := hne
      have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have haS : a ∈ S := hS a ha ha0
      let φ₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope φ a z
      have hφ₁_an : AnalyticOnNhd ℂ φ₁ (Metric.ball (0 : ℂ) 1) := fun z hz ↦
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul ((hφ_an z hz).dslope a)
      have hfac : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = Complex.blaschkeFactor a z * φ₁ z := by
        intro z hz
        by_cases hza : z = a
        · subst hza; simp [ha0]
        · have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_ball_zero_iff.mp hz).le ha_norm
          rw [Complex.blaschkeFactor_def]; dsimp only [φ₁]
          rw [dslope_of_ne φ hza, slope_def_field, ha0, sub_zero, ← mul_assoc,
            div_mul_cancel₀ _ hden, mul_div_cancel₀ _ (sub_ne_zero.mpr hza)]
      have hφ₁_lim : ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ),
          ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖φ₁ z‖ := fun ε hε ↦ by
        obtain ⟨r, hr_lt, hr⟩ := hlim ε hε
        refine ⟨r, hr_lt, fun z hz hr_le ↦ (hr z hz hr_le).trans_le ?_⟩
        rw [hfac z hz, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Complex.norm_blaschkeFactor_lt_one ha_norm hz).le
      have hφ₁_le := norm_le_one_of_analyticOnNhd_ball_of_liminf hφ₁_an fun ε ⟨hε0, hε1⟩ ↦ by
        obtain ⟨r, hr_lt, hr⟩ := tendsto_norm_one_of_blaschkeProduct 1
          (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha_norm) ε hε0
        refine ⟨r, hr_lt, fun ζ hζ hr_le ↦ ?_⟩
        have hlow := hr ζ hζ hr_le
        rw [Complex.blaschkeProduct_singleton, Circle.coe_one, one_mul] at hlow
        have hprod_le : ‖Complex.blaschkeFactor a ζ‖ * ‖φ₁ ζ‖ ≤ 1 := by
          rw [← norm_mul, ← hfac ζ hζ]; exact hφ_le ζ hζ
        have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
        have hmul := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hlow.le (norm_nonneg _)).trans hprod_le)
          (inv_nonneg.mpr h1m_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ h1m_pos.ne', one_mul, mul_one] at hmul
      have hS₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ₁ z = 0 → z ∈ S := fun z hz hz0 ↦
        hS z hz (by rw [hfac z hz, hz0, mul_zero])
      have hord_a : analyticOrderNatAt φ₁ a + 1 = analyticOrderNatAt φ a := by
        let lin : ℂ → ℂ := fun z ↦ 1 - starRingEnd ℂ a * z
        have hlin_an : AnalyticAt ℂ lin a :=
          analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
        have hlin_ord : analyticOrderAt lin a = 0 := hlin_an.analyticOrderAt_eq_zero.mpr
          (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha_norm.le ha_norm)
        have hlin_top : analyticOrderAt lin a ≠ ⊤ := by simp [hlin_ord]
        have hφ_top := TauCeti.analyticOrderAt_ne_top_of_zeros_subset isOpen_ball ha hS
        have hdsl_ord := (hφ_an a ha).analyticOrderAt_dslope_add_one ha0
        have hdsl_top : analyticOrderAt (dslope φ a) a ≠ ⊤ := fun htop ↦ by
          rw [htop] at hdsl_ord; exact hφ_top hdsl_ord.symm
        have hmul_nat := analyticOrderNatAt_mul hlin_an ((hφ_an a ha).dslope a) hlin_top hdsl_top
        rw [show (lin * dslope φ a : ℂ → ℂ) = φ₁ from rfl,
          show analyticOrderNatAt lin a = 0 by simp [analyticOrderNatAt, hlin_ord],
          zero_add] at hmul_nat
        rw [hmul_nat, ← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_one,
          Nat.cast_analyticOrderNatAt hdsl_top, Nat.cast_analyticOrderNatAt hφ_top]
        exact hdsl_ord
      have hord_ne : ∀ w ∈ S.erase a, analyticOrderNatAt φ₁ w = analyticOrderNatAt φ w := by
        intro w hw
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hS_ball w (Finset.mem_erase.mp hw).2
        have hev : φ =ᶠ[𝓝 w] Complex.blaschkeFactor a * φ₁ := by
          filter_upwards [isOpen_ball.mem_nhds hw_ball] with z hz; exact hfac z hz
        have hb_an : AnalyticAt ℂ (Complex.blaschkeFactor a) w :=
          Complex.analyticOnNhd_blaschkeFactor a w (fun heq ↦
            TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
              (mem_ball_zero_iff.mp hw_ball).le ha_norm (by rw [heq, sub_self]))
        have hb_ord : analyticOrderAt (Complex.blaschkeFactor a) w = 0 :=
          hb_an.analyticOrderAt_eq_zero.mpr (by
            rw [Complex.blaschkeFactor_def]
            exact div_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hw).1)
              (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
                (mem_ball_zero_iff.mp hw_ball).le ha_norm))
        have hb_top : analyticOrderAt (Complex.blaschkeFactor a) w ≠ ⊤ := by simp [hb_ord]
        have hφ₁_top : analyticOrderAt φ₁ w ≠ ⊤ := fun htop ↦ by
          have h1 := analyticOrderAt_mul hb_an (hφ₁_an w hw_ball)
          rw [← analyticOrderAt_congr hev, htop, add_top] at h1
          exact TauCeti.analyticOrderAt_ne_top_of_zeros_subset isOpen_ball hw_ball hS h1
        rw [TauCeti.analyticOrderNatAt_congr hev,
          analyticOrderNatAt_mul hb_an (hφ₁_an w hw_ball) hb_top hφ₁_top,
          show analyticOrderNatAt (Complex.blaschkeFactor a) w = 0 by
            simp [analyticOrderNatAt, hb_ord], zero_add]
      have hsum₁ : (∑ w ∈ S, analyticOrderNatAt φ₁ w) ≤ N := by
        have hsplit₁ := Finset.add_sum_erase S (fun w ↦ analyticOrderNatAt φ₁ w) haS
        have hsplit := Finset.add_sum_erase S (fun w ↦ analyticOrderNatAt φ w) haS
        have herase : ∑ w ∈ S.erase a, analyticOrderNatAt φ₁ w =
            ∑ w ∈ S.erase a, analyticOrderNatAt φ w :=
          Finset.sum_congr rfl hord_ne
        omega
      obtain ⟨u, A, hA, heq₁⟩ := exists_blaschkeProduct_eqOn_of_zeroOrder_le N
        hφ₁_an hφ₁_le hφ₁_lim S hS_ball hS₁ hsum₁
      refine ⟨u, a ::ₘ A, Complex.isUnitDiscBlaschkeZeros_cons.mpr ⟨ha_norm, hA⟩, fun z hz ↦ ?_⟩
      rw [hfac z hz, heq₁ hz, Complex.blaschkeProduct_cons]

/-- **Finite Blaschke Product Boundary Characterization**: a holomorphic disc self-map `φ`
agrees on `Metric.ball (0 : ℂ) 1` with a finite Blaschke product `Complex.blaschkeProduct u A`
(`Complex.IsUnitDiscBlaschkeZeros A`) if and only if `‖φ z‖ → 1` uniformly as `‖z‖ → 1⁻`. -/
theorem isBlaschkeProduct_iff_tendsto_norm_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    (∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧
      Set.EqOn φ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1)) ↔
      ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖φ z‖ := by
  refine ⟨fun ⟨u, A, hA, heq⟩ ε hε ↦ ?_, fun hlim ↦ ?_⟩
  · obtain ⟨r, hr_lt, hr⟩ := tendsto_norm_one_of_blaschkeProduct u hA ε hε
    exact ⟨r, hr_lt, fun z hz hr_le ↦ by rw [heq hz]; exact hr z hz hr_le⟩
  · obtain ⟨r, hr_lt, hr⟩ := hlim (1 / 2) (by norm_num)
    let R : ℝ := max r 0
    have hR_lt : R < 1 := max_lt hr_lt zero_lt_one
    let t : ℝ := (R + 1) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith [le_max_right r 0]
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; linarith
    have hφ_ne_t : φ (t : ℂ) ≠ 0 := fun h0 ↦ by
      have h1 := hr (t : ℂ) ht_ball (by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]; linarith [le_max_left r 0])
      rw [h0, norm_zero] at h1; linarith
    have hfin : {z ∈ Metric.ball (0 : ℂ) 1 | φ z = 0}.Finite := by
      refine (hφ.analyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
        (convex_ball (0 : ℂ) 1).isPreconnected ht_ball hφ_ne_t
        (isCompact_closedBall (0 : ℂ) R) (Metric.closedBall_subset_ball hR_lt)).subset
        fun z ⟨hz_b, hz0⟩ ↦ ⟨?_, hz0⟩
      rw [mem_closedBall_zero_iff]; by_contra! hgt
      have h1 := hr z hz_b ((le_max_left r 0).trans hgt.le); rw [hz0, norm_zero] at h1; linarith
    let S : Finset ℂ := hfin.toFinset
    exact exists_blaschkeProduct_eqOn_of_zeroOrder_le (∑ w ∈ S, analyticOrderNatAt φ w)
      hφ.analyticOnNhd (fun z hz ↦ (mem_ball_zero_iff.mp (hφ.2 hz)).le) hlim S
      (fun w hw ↦ (hfin.mem_toFinset.mp hw).1)
      (fun z hz hz0 ↦ hfin.mem_toFinset.mpr ⟨hz, hz0⟩) le_rfl

/-- Nonconstant-symbol form of `isBlaschkeProduct_iff_tendsto_norm_one`. -/
theorem isBlaschkeProduct_iff_tendsto_norm_one_of_nonconstant {φ : ℂ → ℂ}
    (hφ : IsNonconstantDiscSymbol φ) :
    (∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧
      Set.EqOn φ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1)) ↔
      ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖φ z‖ :=
  isBlaschkeProduct_iff_tendsto_norm_one hφ.1

private lemma norm_sq_le_planarPoissonIntegral_of_differentiableOn
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    ‖f w‖ ^ 2 ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R w := by
  have hRabs : |R| = R := abs_of_pos hR0
  have hw_abs : w ∈ Metric.ball (0 : ℂ) |R| := hRabs.symm ▸ hw
  have hK_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |R|) :=
    TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp Metric.sphere_disjoint_ball hw_abs)
  have hf_cont : ContinuousOn f (Metric.sphere (0 : ℂ) |R|) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans (hRabs.symm ▸ closedBall_subset_ball hR1))
  have hK_nonneg : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|, 0 ≤ poissonKernel 0 w ζ := fun ζ hζ ↦
    TauCeti.poissonKernel_nonneg
      ((mem_ball_iff_norm.1 hw_abs).le.trans (mem_sphere_iff_norm.1 hζ).ge)
  have hnorm_le : ‖f w‖ ≤ Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R := by
    rw [← (hf.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hR1))).diffContOnCl.circleAverage_poissonKernel_smul hw]
    refine Real.norm_circleAverage_le_circleAverage_norm.trans_eq
      (Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_)
    rw [Pi.smul_apply', Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hK_nonneg ζ hζ)]
  set I1 := Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R
  have h1 : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) 0 R :=
    (hK_cont.mul (hf_cont.norm.pow 2)).circleIntegrable'
  have h2 : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R :=
    (hK_cont.mul hf_cont.norm).circleIntegrable'
  have h3 : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ) 0 R := hK_cont.circleIntegrable'
  have hquad_nonneg :
      0 ≤ Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ * (‖f ζ‖ - I1) ^ 2) 0 R :=
    Real.circleAverage_nonneg_of_nonneg fun ζ hζ ↦ mul_nonneg (hK_nonneg ζ hζ) (sq_nonneg _)
  have hexp : (fun ζ ↦ poissonKernel 0 w ζ * (‖f ζ‖ - I1) ^ 2) =
      ((fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) -
        (2 * I1) • fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) +
        I1 ^ 2 • fun ζ ↦ poissonKernel 0 w ζ := by
    ext ζ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp, Real.circleAverage_add (h1.sub h2.const_smul) h3.const_smul,
    Real.circleAverage_sub h1 h2.const_smul, Real.circleAverage_smul, Real.circleAverage_smul,
    TauCeti.circleAverage_poissonKernel hw_abs] at hquad_nonneg
  simp only [smul_eq_mul, mul_one] at hquad_nonneg
  have hcs : I1 ^ 2 ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R w := by
    rw [TauCeti.planarPoissonIntegral_def]
    change I1 ^ 2 ≤ Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) 0 R
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

private lemma circleAverage_norm_sq_cauchyKernel_comp_le {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (f : WeightedHardySpace hardyWeight) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr_low : (1 + ‖z₀‖ ^ 2) / 2 ≤ r ^ 2) :
    let g₀ : ℂ → ℂ := fun z ↦ (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ z₀ * z)
    Real.circleAverage (fun z ↦ ‖g₀ z * f (φ z)‖ ^ 2) 0 r ≤
      2 * ((1 + ‖φ z₀‖) / (1 - ‖φ z₀‖)) * ‖f‖ ^ 2 := by
  intro g₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hz₀_sq : ‖z₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₀]
  have hz₀_lt_r : ‖z₀‖ < r :=
    (sq_lt_sq₀ (norm_nonneg z₀) hr0.le).mp (by linarith)
  have hz₀_ball_r : z₀ ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hz₀_lt_r
  have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : ℂ) r) :=
    hφ.1.continuousOn.mono (closedBall_subset_ball hr1)
  obtain ⟨z_max, hz_max, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr0.le⟩ hφ_cont.norm
  have hR_bound : ∀ᶠ R : ℝ in 𝓝[<] 1,
      Real.circleAverage (fun z ↦ ‖g₀ z * f (φ z)‖ ^ 2) 0 r ≤
        2 * (((R + ‖φ z₀‖) / (R - ‖φ z₀‖)) * Real.circleAverage
          (fun ζ ↦ ‖(WeightedHardySpace.hardySpaceIso f).diskFunction ζ‖ ^ 2) 0 R) := by
    filter_upwards [Ioo_mem_nhdsLT
      (mem_ball_zero_iff.mp (hφ.2 (closedBall_subset_ball hr1 hz_max)))] with R ⟨hR0, hR1⟩
    have hRpos : 0 < R := (norm_nonneg _).trans_lt hR0
    have hRabs : |R| = R := abs_of_pos hRpos
    have hrabs : |r| = r := abs_of_pos hr0
    have hmapsR : Set.MapsTo φ (Metric.closedBall (0 : ℂ) r) (Metric.ball (0 : ℂ) R) :=
      fun z hz ↦ mem_ball_zero_iff.mpr ((hmax hz).trans_lt hR0)
    have hg_int : CircleIntegrable (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R :=
      ((f.continuousOn.mono (sphere_subset_closedBall.trans
        (hRabs.symm ▸ closedBall_subset_ball hR1))).norm.pow 2).circleIntegrable'
    have hgc_int : CircleIntegrable (fun ζ ↦ ((‖f ζ‖ ^ 2 : ℝ) : ℂ)) 0 R := by
      simp only [CircleIntegrable, intervalIntegrable_iff] at hg_int ⊢
      exact Complex.ofRealCLM.integrable_comp hg_int
    let H : ℂ → ℂ := fun w ↦
      Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • ((‖f ζ‖ ^ 2 : ℝ) : ℂ)) 0 R
    have hH_ana : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) R) :=
      (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc_int).mono fun w hw ↦ by
        rw [mem_compl_iff, hRabs]; exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hw
    have hH_re : ∀ w ∈ Metric.ball (0 : ℂ) R,
        (H w).re = TauCeti.planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R w := fun w hw ↦ by
      rw [TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
      exact re_circleAverage_herglotzRieszKernel_smul hg_int
        (hRabs.symm ▸ Set.disjoint_right.mp Metric.sphere_disjoint_ball hw)
    have hHφ_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ (H (φ z)).re)
        (Metric.closedBall (0 : ℂ) r) := fun z hz ↦
      ((hH_ana (φ z) (hmapsR hz)).comp
        (hφ.analyticOnNhd z (closedBall_subset_ball hr1 hz))).harmonicAt_re
    have hg₀_cont : ContinuousOn g₀ (Metric.closedBall (0 : ℂ) r) :=
      continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          ((mem_closedBall_zero_iff.mp hz).trans hr1.le) hz₀_lt
    have hprod_cont : ContinuousOn (fun z ↦ ‖g₀ z * f (φ z)‖ ^ 2) (Metric.sphere (0 : ℂ) |r|) :=
      (((hg₀_cont.mono (hrabs.symm ▸ sphere_subset_closedBall)).mul ((f.continuousOn.comp hφ_cont
        (fun z hz ↦ hφ.2 (closedBall_subset_ball hr1 hz))).mono
          (hrabs.symm ▸ sphere_subset_closedBall))).norm).pow 2
    have hK₀_cont : ContinuousOn (poissonKernel 0 z₀) (Metric.sphere (0 : ℂ) |r|) :=
      TauCeti.continuousOn_poissonKernel
        (hrabs.symm ▸ Set.disjoint_right.mp Metric.sphere_disjoint_ball hz₀_ball_r)
    have hHarm_int : CircleIntegrable (fun z ↦ (H (φ z)).re) 0 r :=
      ((hrabs.symm ▸ hHφ_harm).continuousOn.mono sphere_subset_closedBall).circleIntegrable'
    have hstep1 : Real.circleAverage (fun z ↦ ‖g₀ z * f (φ z)‖ ^ 2) 0 r ≤ 2 * (H (φ z₀)).re := by
      rw [← hHφ_harm.circleAverage_poissonKernel_smul (R := r) hz₀_ball_r,
        ← smul_eq_mul, ← Real.circleAverage_smul]
      refine Real.circleAverage_mono hprod_cont.circleIntegrable'
        (hHarm_int.continuousOn_smul hK₀_cont).const_smul fun z hz ↦ ?_
      have hz' : z ∈ Metric.closedBall (0 : ℂ) r := hrabs ▸ sphere_subset_closedBall hz
      have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp (hrabs ▸ hz)
      have hid := Complex.norm_one_sub_conj_mul_sq_sub_norm_sub_sq z₀ z
      have hden_le : ‖z - z₀‖ ^ 2 ≤ ‖1 - starRingEnd ℂ z₀ * z‖ ^ 2 := by
        rw [hzr] at hid; nlinarith [sub_pos.mpr hz₀_sq, show 0 < 1 - r ^ 2 by nlinarith]
      have hg₀_le : ‖g₀ z‖ ^ 2 ≤ 2 * poissonKernel 0 z₀ z := by
        dsimp only [g₀]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (sub_nonneg.mpr hz₀_sq.le), poissonKernel_def, sub_zero, sub_zero,
          hzr, mul_div_assoc']
        exact div_le_div₀ (by linarith) (by linarith)
          (sq_pos_of_pos (by linarith [norm_sub_norm_le z z₀, hzr])) hden_le
      have hfφ_le : ‖f (φ z)‖ ^ 2 ≤ (H (φ z)).re := by
        rw [hH_re (φ z) (hmapsR hz')]
        exact norm_sq_le_planarPoissonIntegral_of_differentiableOn f.differentiableOn
          hRpos hR1 (hmapsR hz')
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [norm_mul, mul_pow]
      calc
        ‖g₀ z‖ ^ 2 * ‖f (φ z)‖ ^ 2 ≤ (2 * poissonKernel 0 z₀ z) * (H (φ z)).re :=
          mul_le_mul hg₀_le hfφ_le (sq_nonneg _)
            (mul_nonneg zero_le_two
              (TauCeti.poissonKernel_nonneg (by simpa [hzr] using hz₀_lt_r.le)))
        _ = 2 * (poissonKernel 0 z₀ z * (H (φ z)).re) := by ring
    have hφz₀_ball : φ z₀ ∈ Metric.ball (0 : ℂ) R := hmapsR (ball_subset_closedBall hz₀_ball_r)
    have hstep2 : (H (φ z₀)).re ≤ ((R + ‖φ z₀‖) / (R - ‖φ z₀‖)) * Real.circleAverage
        (fun ζ ↦ ‖(WeightedHardySpace.hardySpaceIso f).diskFunction ζ‖ ^ 2) 0 R := by
      have hdisk_eq : Real.circleAverage
          (fun ζ ↦ ‖(WeightedHardySpace.hardySpaceIso f).diskFunction ζ‖ ^ 2) 0 R =
          Real.circleAverage (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R :=
        Real.circleAverage_congr_sphere fun ζ hζ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
          (WeightedHardySpace.diskFunction_hardySpaceIso_of_mem f
            (sphere_subset_ball hR1 (hRabs ▸ hζ)))
      rw [hdisk_eq, hH_re (φ z₀) hφz₀_ball, TauCeti.planarPoissonIntegral_def, ← smul_eq_mul,
        ← Real.circleAverage_smul]
      refine Real.circleAverage_mono (hg_int.continuousOn_smul (TauCeti.continuousOn_poissonKernel
        (hRabs.symm ▸ Set.disjoint_right.mp Metric.sphere_disjoint_ball hφz₀_ball)))
        hg_int.const_smul fun ζ hζ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [sub_zero, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
        herglotzRieszKernel_def] using re_herglotzRieszKernel_le (hRabs ▸ hζ) hφz₀_ball
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 zero_le_two)
  have h1φ : 1 - ‖φ z₀‖ ≠ 0 := (sub_pos.mpr (mem_ball_zero_iff.mp (hφ.2 hz₀))).ne'
  have hfac : Tendsto (fun R : ℝ ↦ (R + ‖φ z₀‖) / (R - ‖φ z₀‖)) (𝓝[<] 1)
      (𝓝 ((1 + ‖φ z₀‖) / (1 - ‖φ z₀‖))) :=
    (ContinuousAt.tendsto (by fun_prop (disch := exact h1φ))).mono_left nhdsWithin_le_nhds
  have hlim_all := (hfac.mul
    (WeightedHardySpace.hardySpaceIso f).tendsto_circleAverage_norm_sq_diskFunction).const_mul 2
  rw [LinearIsometryEquiv.norm_map WeightedHardySpace.hardySpaceIso f, ← mul_assoc] at hlim_all
  exact ge_of_tendsto hlim_all hR_bound

private lemma exists_hardy_mul_cauchyKernel_comp_le {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (f : WeightedHardySpace hardyWeight) :
    let g₀ : ℂ → ℂ := fun z ↦ (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ z₀ * z)
    ∃ h : WeightedHardySpace hardyWeight,
      Set.EqOn h (fun z ↦ g₀ z * f (φ z)) (Metric.ball (0 : ℂ) 1) ∧
        ‖h‖ ≤ Real.sqrt (2 * ((1 + ‖φ z₀‖) / (1 - ‖φ z₀‖))) * ‖f‖ := by
  intro g₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hz₀_sq : ‖z₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₀]
  let F : ℂ → ℂ := fun z ↦ g₀ z * f (φ z)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const _).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hz).le hz₀_lt).mul (f.differentiableOn.comp hφ.1 hφ.2)
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 / (n.factorial : ℂ)
  let C : ℝ := 2 * ((1 + ‖φ z₀‖) / (1 - ‖φ z₀‖)) * ‖f‖ ^ 2
  have h1φ_pos : 0 < 1 - ‖φ z₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hφ.2 hz₀))
  have hfac_nn : 0 ≤ 2 * ((1 + ‖φ z₀‖) / (1 - ‖φ z₀‖)) :=
    mul_nonneg zero_le_two (div_nonneg (by positivity) h1φ_pos.le)
  let t₀ : ℝ := (1 + ‖z₀‖ ^ 2) / 2
  let δ : ℝ := (1 - t₀) / 8
  let r₀ : ℝ := max (1 / 2) (1 - δ)
  have ht₀_lt : t₀ < 1 := by dsimp only [t₀]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 := by dsimp only [δ, t₀]; linarith [sq_nonneg ‖z₀‖]
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * hardyWeight n ≤ C := fun N ↦ by
    have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n)) := by
      fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, ‖b n‖ ^ 2)) := by
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hsum_eq : ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * hardyWeight n =
        ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ by simp
    rw [hsum_eq]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r ⟨hr_gt, hr1⟩
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 2)
      ((le_max_left _ _).trans hr_gt.le)
    let ρ : ℝ := (r + 1) / 2
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
    have hF_dc : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) ρ) :=
      (hF_diff.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ_lt))).diffContOnCl
    obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
      (hF_diff.continuousOn.mono (sphere_subset_ball hρ_lt))
    let B : ℝ := max B₀ 0
    have hgeom : Summable (fun n : ℕ ↦ B ^ 2 * ((r / ρ) ^ 2) ^ n) :=
      (summable_geometric_of_lt_one (sq_nonneg _) (by
        have hrρ_lt : r / ρ < 1 := (div_lt_one hρ_pos).mpr (by dsimp only [ρ]; linarith)
        nlinarith [div_nonneg hr0.le hρ_pos.le])).mul_left (B ^ 2)
    have hgr_sum : Summable (fun n : ℕ ↦ ‖b n * (r : ℂ) ^ n‖ ^ 2 * hardyWeight n) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n))
        (fun n ↦ ?_) hgeom
      have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ‖F ζ‖ ≤ B :=
        fun ζ hζ ↦ (hB₀ ζ hζ).trans (le_max_left _ _)
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hF_dc
        hbound
      have hbn : ‖b n‖ ≤ B / ρ ^ n := by
        dsimp only [b]
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        linarith [show B / ρ ^ n * (n.factorial : ℝ) = (n.factorial : ℝ) * B / ρ ^ n by ring]
      have hterm : ‖b n * (r : ℂ) ^ n‖ ≤ B * (r / ρ) ^ n := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_pow]
        exact (mul_le_mul_of_nonneg_right hbn (pow_nonneg hr0.le n)).trans_eq (by ring)
      rw [hardyWeight_apply, mul_one]
      exact (pow_le_pow_left₀ (norm_nonneg _) hterm 2).trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2])
    let gr : WeightedHardySpace hardyWeight :=
      WeightedHardySpace.ofCoeff (fun n ↦ b n * (r : ℂ) ^ n) hgr_sum
    have hgr_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1, gr z = F ((r : ℂ) * z) := fun z hz ↦ by
      have hrz_mem : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
      rw [gr.apply_of_mem hz,
        ← Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hrz_mem hF_diff]
      exact tsum_congr fun n ↦ by
        simp only [gr, WeightedHardySpace.coeff_ofCoeff, b, sub_zero, div_eq_inv_mul, mul_pow]
        ring
    have hgr_le : ‖gr‖ ^ 2 ≤ C := by
      have hnorm_gr : ‖WeightedHardySpace.hardySpaceIso gr‖ = ‖gr‖ :=
        LinearIsometryEquiv.norm_map _ _
      rw [← hnorm_gr]
      refine le_of_tendsto
        (WeightedHardySpace.hardySpaceIso gr).tendsto_circleAverage_norm_sq_diskFunction ?_
      filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with s ⟨hs_gt, hs1⟩
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 2)
        ((le_max_left _ _).trans hs_gt.le)
      have hrs_low : (1 + ‖z₀‖ ^ 2) / 2 ≤ (r * s) ^ 2 := by
        have h_rs : (1 - δ) ^ 2 ≤ r * s := by
          rw [sq]; exact mul_le_mul ((le_max_right _ _).trans hr_gt.le)
            ((le_max_right _ _).trans hs_gt.le) (by linarith) hr0.le
        have h_u4 : t₀ ≤ (1 - δ) ^ 4 := by
          rw [show t₀ = 1 - 8 * δ by dsimp only [δ]; ring]
          nlinarith [sq_nonneg δ, sq_nonneg (1 - δ)]
        exact h_u4.trans (by
          calc (1 - δ) ^ 4 = ((1 - δ) ^ 2) ^ 2 := by ring
            _ ≤ (r * s) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h_rs 2)
      have havg_eq : Real.circleAverage
          (fun ζ ↦ ‖(WeightedHardySpace.hardySpaceIso gr).diskFunction ζ‖ ^ 2) 0 s =
          Real.circleAverage (fun w ↦ ‖g₀ w * f (φ w)‖ ^ 2) 0 (r * s) := by
        have h1 : Real.circleAverage
            (fun ζ ↦ ‖(WeightedHardySpace.hardySpaceIso gr).diskFunction ζ‖ ^ 2) 0 s =
            Real.circleAverage (fun ζ ↦ ‖F ((r : ℂ) * ζ)‖ ^ 2) 0 s :=
          Real.circleAverage_congr_sphere fun ζ hζ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
            ((WeightedHardySpace.diskFunction_hardySpaceIso_of_mem gr
              (sphere_subset_ball hs1 (abs_of_pos hs0 ▸ hζ))).trans
              (hgr_pt ζ (sphere_subset_ball hs1 (abs_of_pos hs0 ▸ hζ))))
        rw [h1, Real.circleAverage_def, Real.circleAverage_def]
        congr 1; congr 1; funext θ; dsimp only [F]
        rw [circleMap, circleMap, zero_add, zero_add, Complex.ofReal_mul, mul_assoc]
      rw [havg_eq]
      exact circleAverage_norm_sq_cauchyKernel_comp_le hz₀ hφ f
        (mul_pos hr0 hs0) (by nlinarith) hrs_low
    have hpart_le : ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤ ‖gr‖ ^ 2 := by
      rw [WeightedHardySpace.norm_sq_eq_tsum gr,
        show ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) =
          ∑ n ∈ Finset.range N, ‖gr.coeff n‖ ^ 2 * hardyWeight n from
            Finset.sum_congr rfl fun n _ ↦ by
              simp only [gr, WeightedHardySpace.coeff_ofCoeff, hardyWeight_apply, mul_one,
                norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
                ← pow_mul, mul_comm 2 n]]
      exact hgr_sum.sum_le_tsum (Finset.range N)
        fun n _ ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n)
    exact hpart_le.trans hgr_le
  have hsum : Summable (fun n : ℕ ↦ ‖b n‖ ^ 2 * hardyWeight n) :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n)) hfin
  let h : WeightedHardySpace hardyWeight := WeightedHardySpace.ofHolomorphicOn F hF_diff hsum
  refine ⟨h, fun z hz ↦ WeightedHardySpace.ofHolomorphicOn_apply_of_mem F hF_diff hsum hz, ?_⟩
  have hnorm_sq : ‖h‖ ^ 2 ≤ C := by
    rw [WeightedHardySpace.norm_sq_eq_tsum h,
      show (fun n : ℕ ↦ ‖h.coeff n‖ ^ 2 * hardyWeight n) =
        fun n : ℕ ↦ ‖b n‖ ^ 2 * hardyWeight n from funext fun n ↦ by
          dsimp only [h, b]; rw [WeightedHardySpace.coeff_ofHolomorphicOn]]
    exact hsum.tsum_le_of_sum_range_le hfin
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg h), Real.sqrt_mul hfac_nn,
    Real.sqrt_sq (norm_nonneg f)] at hsqrt

private lemma exists_not_bounded_isConditionalMultiplier_hardyWeight {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ)
    (hnot : ¬ ∀ ε > (0 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖φ z‖) :
    ∃ w : ℂ → ℂ, IsConditionalMultiplier hardyWeight φ w ∧
      ¬ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w := by
  push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hnot
  let ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hz_ex : ∀ k : ℕ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ((k + 2 : ℝ) ^ 6)⁻¹ ≤ ‖z‖ ∧ ‖φ z‖ ≤ 1 - ε := fun k ↦ by
    obtain ⟨z, hz, hr_le, hφ_le⟩ :=
      hε₀ (1 - ((k + 2 : ℝ) ^ 6)⁻¹) (sub_lt_self _ (by positivity))
    exact ⟨z, hz, hr_le, hφ_le.trans (sub_le_sub_left (min_le_left _ _) 1)⟩
  let z : ℕ → ℂ := fun k ↦ (hz_ex k).choose
  have hz_ball : ∀ k : ℕ, z k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ (hz_ex k).choose_spec.1
  let g : ℕ → WeightedHardySpace hardyWeight := fun k ↦
    ((Real.sqrt (1 - ‖z k‖ ^ 2) : ℝ) : ℂ) •
      WeightedHardySpace.reproducingKernel hardyWeight (hz_ball k)
  have hg_norm : ∀ k : ℕ, ‖g k‖ = 1 := fun k ↦ by
    have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
    have hk_sq : ‖z k‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z k)]
    have hK_sq : ‖WeightedHardySpace.reproducingKernel hardyWeight (hz_ball k)‖ ^ 2 =
        (1 - ‖z k‖ ^ 2)⁻¹ := by
      rw [WeightedHardySpace.norm_reproducingKernel_sq hardyWeight (hz_ball k)]
      simp only [hardyWeight_apply, div_one, pow_mul]
      exact tsum_geometric_of_lt_one (sq_nonneg _) hk_sq
    have hK_norm : ‖WeightedHardySpace.reproducingKernel hardyWeight (hz_ball k)‖ =
        (Real.sqrt (1 - ‖z k‖ ^ 2))⁻¹ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hK_sq, Real.sqrt_inv]
    dsimp only [g]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hK_norm,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hk_sq)).ne']
  have hg_apply : ∀ (k : ℕ) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      g k w = (Real.sqrt (1 - ‖z k‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ (z k) * w) := by
    intro k w hw
    dsimp only [g]
    rw [WeightedHardySpace.smul_apply,
      WeightedHardySpace.reproducingKernel_apply_of_mem hardyWeight (hz_ball k) hw,
      div_eq_mul_inv]
    congr 1
    have hlt : ‖starRingEnd ℂ (z k) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (z k), norm_nonneg w, mem_ball_zero_iff.mp (hz_ball k),
        mem_ball_zero_iff.mp hw]
    simpa [hardyWeight_apply] using tsum_geometric_of_norm_lt_one hlt
  let c : ℕ → ℝ := fun k ↦ ((k + 2 : ℝ) ^ 2)⁻¹
  have hc_sum : Summable c := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two
    exact ((summable_nat_add_iff 2).mpr hp).congr fun n ↦ by dsimp only [c]; push_cast; rfl
  have hw₀_sum : Summable (fun k : ℕ ↦ ((c k : ℝ) : ℂ) • g k) := by
    refine Summable.of_norm_bounded hc_sum fun k ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [c]; positivity),
      hg_norm k, mul_one]
  let w₀ : WeightedHardySpace hardyWeight := ∑' k : ℕ, ((c k : ℝ) : ℂ) • g k
  refine ⟨w₀, ⟨w₀.differentiableOn, fun f ↦ ?_⟩, fun hbh ↦ ?_⟩
  · have h_each : ∀ k : ℕ, ∃ h : WeightedHardySpace hardyWeight,
        Set.EqOn h (fun w ↦ g k w * f (φ w)) (Metric.ball (0 : ℂ) 1) ∧
          ‖h‖ ≤ Real.sqrt (4 / ε) * ‖f‖ := fun k ↦ by
      obtain ⟨h, hh_eq, hh_norm⟩ := exists_hardy_mul_cauchyKernel_comp_le (hz_ball k) hφ f
      refine ⟨h, fun w hw ↦ ?_, hh_norm.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt ?_) (norm_nonneg f))⟩
      · dsimp only; rw [hh_eq hw, hg_apply k hw]
      · have h1 : 1 + ‖φ (z k)‖ ≤ 2 := by
          linarith [mem_ball_zero_iff.mp (hφ.2 (hz_ball k))]
        have hdiv : (1 + ‖φ (z k)‖) / (1 - ‖φ (z k)‖) ≤ 2 / ε :=
          div_le_div₀ zero_le_two h1 hε_pos (by linarith [(hz_ex k).choose_spec.2.2])
        calc
          2 * ((1 + ‖φ (z k)‖) / (1 - ‖φ (z k)‖)) ≤ 2 * (2 / ε) :=
            mul_le_mul_of_nonneg_left hdiv zero_le_two
          _ = 4 / ε := by ring
    let hk : ℕ → WeightedHardySpace hardyWeight := fun k ↦ (h_each k).choose
    have hsum_hk : Summable (fun k : ℕ ↦ ((c k : ℝ) : ℂ) • hk k) := by
      refine Summable.of_norm_bounded (hc_sum.mul_right (Real.sqrt (4 / ε) * ‖f‖)) fun k ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (h_each k).choose_spec.2 (by positivity)
    refine ⟨∑' k : ℕ, ((c k : ℝ) : ℂ) • hk k, fun w hw ↦ ?_⟩
    have hev_h := (WeightedHardySpace.evalCLM hardyWeight hw).map_tsum hsum_hk
    have hev_w := (WeightedHardySpace.evalCLM hardyWeight hw).map_tsum hw₀_sum
    simp only [WeightedHardySpace.evalCLM_apply] at hev_h hev_w
    change (∑' k : ℕ, ((c k : ℝ) : ℂ) • hk k) w = w₀ w * f (φ w)
    rw [hev_h]; dsimp only [w₀]; rw [hev_w, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    simp only [WeightedHardySpace.smul_apply]
    rw [show hk k w = g k w * f (φ w) from (h_each k).choose_spec.1 hw]
    ring
  · obtain ⟨_, M, _, hM⟩ := isBoundedHolomorphicOn_iff.mp hbh
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt 2 * M)
    have hzm_ball : z m ∈ Metric.ball (0 : ℂ) 1 := hz_ball m
    have hev_m := (WeightedHardySpace.evalCLM hardyWeight hzm_ball).map_tsum hw₀_sum
    simp only [WeightedHardySpace.evalCLM_apply] at hev_m
    have hev_sum := hw₀_sum.mapL (WeightedHardySpace.evalCLM hardyWeight hzm_ball)
    have hterm_nn : ∀ k : ℕ, 0 ≤ c k * (g k (z m)).re := fun k ↦ by
      refine mul_nonneg (by dsimp only [c]; positivity) ?_
      rw [hg_apply k hzm_ball, div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      refine mul_nonneg (Real.sqrt_nonneg _)
        (Complex.inv_re _ ▸ div_nonneg ?_ (Complex.normSq_nonneg _))
      have hnorm_prod : ‖starRingEnd ℂ (z k) * z m‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg (z k), norm_nonneg (z m), mem_ball_zero_iff.mp (hz_ball k),
          mem_ball_zero_iff.mp hzm_ball]
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm (starRingEnd ℂ (z k) * z m)]
    have hre_ge_m : c m * (g m (z m)).re ≤ (w₀ (z m)).re := by
      have hre_eq : (w₀ (z m)).re = ∑' k : ℕ, c k * (g k (z m)).re := by
        dsimp only [w₀]; rw [hev_m]
        simpa [Complex.reCLM_apply, WeightedHardySpace.evalCLM_apply,
          WeightedHardySpace.smul_apply, smul_eq_mul] using Complex.reCLM.map_tsum hev_sum
      have hre_sum : Summable (fun k : ℕ ↦ c k * (g k (z m)).re) := by
        simpa [Complex.reCLM_apply, WeightedHardySpace.evalCLM_apply,
          WeightedHardySpace.smul_apply, smul_eq_mul] using hev_sum.mapL Complex.reCLM
      rw [hre_eq]
      exact hre_sum.le_tsum m fun k _ ↦ hterm_nn k
    have hzm_lt : ‖z m‖ < 1 := mem_ball_zero_iff.mp hzm_ball
    have hzm_sq_pos : 0 < 1 - ‖z m‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg (z m)])
    have hgm_val : (g m (z m)).re = (Real.sqrt (1 - ‖z m‖ ^ 2))⁻¹ := by
      rw [hg_apply m hzm_ball]
      have hconj : starRingEnd ℂ (z m) * z m = ((‖z m‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        Complex.ofReal_re]
      calc Real.sqrt (1 - ‖z m‖ ^ 2) / (1 - ‖z m‖ ^ 2)
          = Real.sqrt (1 - ‖z m‖ ^ 2) /
              (Real.sqrt (1 - ‖z m‖ ^ 2) * Real.sqrt (1 - ‖z m‖ ^ 2)) := by
            rw [Real.mul_self_sqrt hzm_sq_pos.le]
        _ = (Real.sqrt (1 - ‖z m‖ ^ 2))⁻¹ :=
            div_mul_cancel_left₀ (Real.sqrt_pos.mpr hzm_sq_pos).ne' _
    have h1m_le : 1 - ‖z m‖ ^ 2 ≤ 2 * ((m + 2 : ℝ) ^ 6)⁻¹ := by
      have hsub := mul_le_mul (show 1 - ‖z m‖ ≤ ((m + 2 : ℝ) ^ 6)⁻¹ by
          linarith [(hz_ex m).choose_spec.2.1])
        (show 1 + ‖z m‖ ≤ 2 by linarith) (by positivity) (by positivity)
      linarith [show 1 - ‖z m‖ ^ 2 = (1 - ‖z m‖) * (1 + ‖z m‖) by ring]
    have hsqrt_le : Real.sqrt (1 - ‖z m‖ ^ 2) ≤ Real.sqrt 2 * ((m + 2 : ℝ) ^ 3)⁻¹ := by
      refine (Real.sqrt_le_sqrt h1m_le).trans_eq ?_
      rw [Real.sqrt_mul zero_le_two,
        show ((m + 2 : ℝ) ^ 6)⁻¹ = (((m + 2 : ℝ) ^ 3)⁻¹) ^ 2 by rw [inv_pow, ← pow_mul],
        Real.sqrt_sq (by positivity)]
    have hprod_le : 1 ≤ Real.sqrt 2 * ((m + 2 : ℝ) ^ 3)⁻¹ * ((m + 2 : ℝ) ^ 2 * M) := by
      have hcm_le_M : ((m + 2 : ℝ) ^ 2)⁻¹ * (Real.sqrt (1 - ‖z m‖ ^ 2))⁻¹ ≤ M := by
        have h1 := hre_ge_m.trans ((Complex.re_le_norm _).trans (hM (z m) hzm_ball))
        rwa [hgm_val] at h1
      have h2 : (Real.sqrt (1 - ‖z m‖ ^ 2))⁻¹ ≤ (m + 2 : ℝ) ^ 2 * M := by
        have hmul := mul_le_mul_of_nonneg_left hcm_le_M (by positivity : (0 : ℝ) ≤ (m + 2 : ℝ) ^ 2)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
      rw [← mul_inv_cancel₀ (Real.sqrt_pos.mpr hzm_sq_pos).ne']
      exact mul_le_mul hsqrt_le h2 (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
    have h2 : m + 2 ≤ Real.sqrt 2 * M := by
      have hne : (m + 2 : ℝ) ≠ 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ m + 2)
      linarith [show (m + 2 : ℝ) * (Real.sqrt 2 * ((m + 2 : ℝ) ^ 3)⁻¹ * ((m + 2 : ℝ) ^ 2 * M)) =
          Real.sqrt 2 * M by field_simp [hne]]
    linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Finite Blaschke product characterization of bounded conditional multipliers: if `β` is
essentially decreasing and slowly oscillating, and `φ` is a holomorphic disc self-map, then the
conditional multiplier space $\mathcal{M}(H^2(\beta), \phi)$ coincides with $H^\infty(\mathbb{D})$
if and only if `φ` agrees on `Metric.ball (0 : ℂ) 1` with a finite Blaschke product
`Complex.blaschkeProduct u A` (`Complex.IsUnitDiscBlaschkeZeros A`). -/
theorem conditionalMultiplier_eq_hInfty_iff_blaschkeProduct {β : ℕ → ℝ} [IsDiscWeight β]
    (hED : IsEssentiallyDecreasing β) (hSO : IsSlowlyOscillating β) {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) :
    (∀ w : ℂ → ℂ, IsConditionalMultiplier β φ w ↔
      IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) ↔
      ∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧
        Set.EqOn φ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun hall ↦ ?_, fun ⟨u, A, hA, heq⟩ w ↦ ⟨fun hw ↦ ?_, fun hbh ↦ ?_⟩⟩
  · rw [isBlaschkeProduct_iff_tendsto_norm_one hφ]
    by_contra hnot
    obtain ⟨w, hw_cond, hw_nbh⟩ := exists_not_bounded_isConditionalMultiplier_hardyWeight hφ hnot
    exact hw_nbh ((hall w).mp (isConditionalMultiplier_of_hardyWeight hED hSO hφ hw_cond))
  · obtain ⟨h, hmono, _, hratio⟩ := hSO.exists_monotone_norm_reproducingKernel_div_le
    obtain ⟨L, hL1, hLip⟩ := one_sub_norm_blaschkeProduct_le_const_mul u hA
    let T := WeightedHardySpace.conditionalMultiplierCLM β hφ hw
    refine isBoundedHolomorphicOn_iff.mpr ⟨hw.1, ‖T‖ * h L, ?_, fun z hz ↦ ?_⟩
    · refine mul_nonneg (norm_nonneg T) ?_
      have h0 := hratio 0 0 (mem_ball_self zero_lt_one) (mem_ball_self zero_lt_one)
      rw [div_self (norm_pos_iff.mpr
        (WeightedHardySpace.reproducingKernel_ne_zero β (mem_ball_self zero_lt_one))).ne'] at h0
      simp only [norm_zero, sub_zero, div_one] at h0
      exact (zero_le_one.trans h0).trans (hmono hL1)
    · have hK_pos : 0 < ‖WeightedHardySpace.reproducingKernel β (hφ.2 hz)‖ :=
        norm_pos_iff.mpr (WeightedHardySpace.reproducingKernel_ne_zero β (hφ.2 hz))
      have hratio_le : ‖WeightedHardySpace.reproducingKernel β hz‖ /
          ‖WeightedHardySpace.reproducingKernel β (hφ.2 hz)‖ ≤ h L :=
        (hratio z (φ z) hz (hφ.2 hz)).trans (hmono ((div_le_iff₀
          (sub_pos.mpr (mem_ball_zero_iff.mp hz))).mpr (by rw [heq hz]; exact hLip z hz)))
      have hdiv_le : ‖w z‖ ≤ ‖T‖ * (‖WeightedHardySpace.reproducingKernel β hz‖ /
          ‖WeightedHardySpace.reproducingKernel β (hφ.2 hz)‖) := by
        rw [mul_div_assoc', le_div_iff₀ hK_pos]
        exact WeightedHardySpace.norm_mul_reproducingKernel_le_conditionalMultiplierCLM β hφ hw hz
      exact hdiv_le.trans (mul_le_mul_of_nonneg_left hratio_le (norm_nonneg T))
  · refine ⟨hbh.differentiableOn, fun f ↦ ?_⟩
    obtain ⟨g₁, hg₁⟩ := mapsToWeightedHardy_of_isDiscSelfMap hED hSO hφ f
    obtain ⟨g₂, hg₂⟩ := (isWeightedMultiplier_iff.mp
      (hED.isWeightedMultiplier_iff_isBoundedHolomorphicOn.mpr hbh)).2 g₁
    exact ⟨g₂, fun z hz ↦ by rw [hg₂ hz]; dsimp only; rw [hg₁ hz, Function.comp_apply]⟩

/-- Nonconstant-symbol form of finite Blaschke product conditional multiplier characterization. -/
theorem conditionalMultiplier_eq_hInfty_iff_blaschkeProduct_of_nonconstant
    {β : ℕ → ℝ} [IsDiscWeight β] (hED : IsEssentiallyDecreasing β)
    (hSO : IsSlowlyOscillating β) {φ : ℂ → ℂ} (hφ : IsNonconstantDiscSymbol φ) :
    (∀ w : ℂ → ℂ, IsConditionalMultiplier β φ w ↔
      IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w) ↔
      ∃ (u : Circle) (A : Multiset ℂ), Complex.IsUnitDiscBlaschkeZeros A ∧
        Set.EqOn φ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1) :=
  conditionalMultiplier_eq_hInfty_iff_blaschkeProduct hED hSO hφ.1

end Papers.arxiv_2312_03482

end
