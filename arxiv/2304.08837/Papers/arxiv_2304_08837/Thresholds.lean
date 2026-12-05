module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v1), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import Papers.arxiv_2304_08837.ResidualBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Theoretical Residual Thresholds, Asymptotic Bounds, and Fault Detection

Steady-state theoretical residual thresholds (`theoreticalThreshold`, `paperTheoreticalThreshold`,
`noisyTheoreticalThreshold`), asymptotic `limsup` bounds along `Filter.atTop` and
`Filter.atTop ⊓ MeasureTheory.ae volume`, finite-time and steady-state fault-detection soundness,
and the counterexample `exists_counterexample_prop2_noisy_latent_mismatch` demonstrating the
noisy-KKL state-deviation term.

## Formalization Notes

1. **Omitted Lipschitz factor $\ell_\eta$ in `\label{eq:taui}`**:
   Passing to $t \to \infty$ in `\label{eq:res_general}` retains $\ell_\eta$ multiplying
   $(\kappa(V)/c)\|B\|(\ell_h \psi(\bar{w}) + \sqrt{n_y}\bar{v})$ (`theoreticalThreshold`),
   recovering `\label{eq:taui}` when $\ell_\eta = 1$ (`theoreticalThreshold_one_lipschitz`).
2. **Noisy-KKL state-deviation term $\ell_{h_i}\psi(\bar{w})$**:
   When $z(t)$ solves $\dot{z}(t) = A z(t) + B h(\bar{x}(t))$ with $\bar{x}(t) =
   \mathcal{T}^*(z(t))$
   and $w \not\equiv 0$, `exists_counterexample_prop2_noisy_latent_mismatch` shows
   $\limsup_{t \to \infty} r_i(t)$ can exceed `theoreticalThreshold` while satisfying
   `noisyTheoreticalThreshold`.
-/

public section

namespace Papers.arxiv_2304_08837

open Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ## 1. Theoretical Steady-State Thresholds -/

section ThresholdDefs

/-- Repaired steady-state residual threshold $\tau_i$ retaining $\ell_\eta$. -/
noncomputable def theoreticalThreshold
    (vBar lhi εStar lη κV c normB lh ψwBar : ℝ) (ny : ℕ) : ℝ :=
  vBar + lhi * (εStar + lη * ((κV / c) * normB * (lh * ψwBar + Real.sqrt (ny : ℝ) * vBar)))

theorem theoreticalThreshold_def (vBar lhi εStar lη κV c normB lh ψwBar : ℝ) (ny : ℕ) :
    theoreticalThreshold vBar lhi εStar lη κV c normB lh ψwBar ny =
      vBar + lhi * (εStar +
        lη * ((κV / c) * normB * (lh * ψwBar + Real.sqrt (ny : ℝ) * vBar))) := by rfl

/-- Nonnegativity of `theoreticalThreshold` for nonnegative parameters. -/
theorem theoreticalThreshold_nonneg {vBar lhi εStar lη κV c normB lh ψwBar : ℝ} {ny : ℕ}
    (hvBar : 0 ≤ vBar) (hlhi : 0 ≤ lhi) (hε : 0 ≤ εStar) (hlη : 0 ≤ lη)
    (hκ : 0 ≤ κV) (hc : 0 ≤ c) (hB : 0 ≤ normB) (hlh : 0 ≤ lh) (hψ : 0 ≤ ψwBar) :
    0 ≤ theoreticalThreshold vBar lhi εStar lη κV c normB lh ψwBar ny := by
  rw [theoreticalThreshold_def]; positivity

/-- Unscaled steady-state threshold formula displayed in `\label{eq:taui}` ($\ell_\eta = 1$). -/
noncomputable def paperTheoreticalThreshold
    (vBar lhi εStar κV c normB lh ψwBar : ℝ) (ny : ℕ) : ℝ :=
  vBar + lhi * (εStar + (κV / c) * normB * (lh * ψwBar + Real.sqrt (ny : ℝ) * vBar))

theorem paperTheoreticalThreshold_def (vBar lhi εStar κV c normB lh ψwBar : ℝ) (ny : ℕ) :
    paperTheoreticalThreshold vBar lhi εStar κV c normB lh ψwBar ny =
      vBar + lhi * (εStar + (κV / c) * normB * (lh * ψwBar + Real.sqrt (ny : ℝ) * vBar)) := by rfl

@[simp, grind =] theorem theoreticalThreshold_one_lipschitz
    (vBar lhi εStar κV c normB lh ψwBar : ℝ) (ny : ℕ) :
    theoreticalThreshold vBar lhi εStar 1 κV c normB lh ψwBar ny =
      paperTheoreticalThreshold vBar lhi εStar κV c normB lh ψwBar ny := by
  rw [theoreticalThreshold_def, paperTheoreticalThreshold_def, one_mul]

/-- Repaired steady-state residual threshold for noisy KKL systems
($\bar{x}(t) = \mathcal{T}^*(z(t))$). -/
noncomputable def noisyTheoreticalThreshold
    (vBar lhi εStar lη κV c normB lh ψwBar : ℝ) (ny : ℕ) : ℝ :=
  vBar + lhi * (ψwBar + εStar +
    lη * ((κV / c) * normB * (lh * ψwBar + Real.sqrt (ny : ℝ) * vBar)))

theorem noisyTheoreticalThreshold_def (vBar lhi εStar lη κV c normB lh ψwBar : ℝ) (ny : ℕ) :
    noisyTheoreticalThreshold vBar lhi εStar lη κV c normB lh ψwBar ny =
      vBar + lhi * (ψwBar + εStar +
        lη * ((κV / c) * normB * (lh * ψwBar + Real.sqrt (ny : ℝ) * vBar))) := by rfl

/-- Nonnegativity of `noisyTheoreticalThreshold` for nonnegative parameters. -/
theorem noisyTheoreticalThreshold_nonneg {vBar lhi εStar lη κV c normB lh ψwBar : ℝ} {ny : ℕ}
    (hvBar : 0 ≤ vBar) (hlhi : 0 ≤ lhi) (hε : 0 ≤ εStar) (hlη : 0 ≤ lη)
    (hκ : 0 ≤ κV) (hc : 0 ≤ c) (hB : 0 ≤ normB) (hlh : 0 ≤ lh) (hψ : 0 ≤ ψwBar) :
    0 ≤ noisyTheoreticalThreshold vBar lhi εStar lη κV c normB lh ψwBar ny := by
  rw [noisyTheoreticalThreshold_def]; positivity

@[simp, grind =] theorem noisyTheoreticalThreshold_zero_noise
    (vBar lhi εStar lη κV c normB lh : ℝ) (ny : ℕ) :
    noisyTheoreticalThreshold vBar lhi εStar lη κV c normB lh 0 ny =
      theoreticalThreshold vBar lhi εStar lη κV c normB lh 0 ny := by
  rw [noisyTheoreticalThreshold_def, theoreticalThreshold_def, zero_add]

/-- Every sensor residual trajectory is cobounded from below under `Filter.atTop` on `ℝ`. -/
theorem isCoboundedUnder_sensorResidual {ny : ℕ}
    (y yHat : ℝ → EuclideanSpace ℝ (Fin ny)) (i : Fin ny) :
    IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ sensorResidual y yHat i t) := by
  refine ⟨0, fun a ha ↦ ?_⟩
  rw [eventually_map] at ha
  obtain ⟨t, hta⟩ := ha.exists
  exact (sensorResidual_nonneg y yHat i t).trans hta

private lemma neBot_atTop_inf_ae_volume : NeBot (atTop ⊓ ae (volume : Measure ℝ)) := by
  refine inf_neBot_iff.mpr fun s hs t ht ↦ ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hs
  have hvol : volume (Ici a ∩ t) ≠ 0 := by
    have hle : volume (Ici a) ≤ volume (Ici a ∩ t) + volume tᶜ :=
      (measure_mono fun x hx ↦ by
        by_cases hxt : x ∈ t
        · exact Or.inl ⟨hx, hxt⟩
        · exact Or.inr hxt).trans (measure_union_le _ _)
    rw [Real.volume_Ici, mem_ae_iff.mp ht, add_zero, top_le_iff] at hle
    simp [hle]
  exact (nonempty_of_measure_ne_zero hvol).mono (inter_subset_inter_left _ fun _ hx ↦ ha _ hx)

/-- Every sensor residual trajectory is cobounded from below under `atTop ⊓ ae volume` on `ℝ`. -/
theorem isCoboundedUnder_ae_sensorResidual {ny : ℕ}
    (y yHat : ℝ → EuclideanSpace ℝ (Fin ny)) (i : Fin ny) :
    IsCoboundedUnder (· ≤ ·) (atTop ⊓ ae volume) (fun t ↦ sensorResidual y yHat i t) := by
  have : NeBot (atTop ⊓ ae (volume : Measure ℝ)) := neBot_atTop_inf_ae_volume
  refine ⟨0, fun a ha ↦ ?_⟩
  rw [eventually_map] at ha
  obtain ⟨t, hta⟩ := ha.exists
  exact (sensorResidual_nonneg y yHat i t).trans hta

end ThresholdDefs

/-! ## 2. Asymptotic `limsup` Bounds and Fault Detection -/

section AsymptoticAndDetection

variable {nx ny nz : ℕ} [NeZero nz]
  {X : Set (EuclideanSpace ℝ (Fin nx))} {Z : Set (EuclideanSpace ℝ (Fin nz))}
  {A : Matrix (Fin nz) (Fin nz) ℝ} {V : Matrix (Fin nz) (Fin nz) ℂ}
  {lam : Fin nz → ℂ} {B : Matrix (Fin nz) (Fin ny) ℝ}
  {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
  {φ : ℝ → Fin ny → ℝ} {x xBar xHat : ℝ → EuclideanSpace ℝ (Fin nx)}
  {v ζ yHat : ℝ → EuclideanSpace ℝ (Fin ny)} {z zHat : ℝ → EuclideanSpace ℝ (Fin nz)}
  {ψ : ℝ → ℝ} {i : Fin ny} {wBar vBar lh lhi lη εStar ε t : ℝ}

private lemma tendsto_transient_zero {c C : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ C * Real.exp (-c * s)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-c * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  simpa only [mul_zero] using hexp.const_mul C

private lemma eventually_le_of_exp_bound {r : ℝ → ℝ} {base c C K ε : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε)
    (hbound : ∀ s ≥ (0 : ℝ), r s ≤ base + C * Real.exp (-c * s) + K * (1 - Real.exp (-c * s))) :
    ∀ᶠ s in atTop, r s ≤ base + K + ε := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_order.mp (tendsto_transient_zero (C := C) hc)).2 ε hε] with s hs hlt
  have h1m : K * (1 - Real.exp (-c * s)) ≤ K := by nlinarith [Real.exp_pos (-c * s)]
  linarith [hbound s hs]

private lemma eventually_ae_le_of_exp_bound {r : ℝ → ℝ} {base c C K ε : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε)
    (hbound : ∀ᵐ s ∂volume.restrict (Ici 0),
      r s ≤ base + C * Real.exp (-c * s) + K * (1 - Real.exp (-c * s))) :
    ∀ᶠ s in atTop ⊓ ae volume, r s ≤ base + K + ε := by
  rw [ae_restrict_iff' measurableSet_Ici] at hbound
  filter_upwards [mem_inf_of_left (eventually_ge_atTop (0 : ℝ)),
    mem_inf_of_left ((tendsto_order.mp (tendsto_transient_zero (C := C) hc)).2 ε hε),
    mem_inf_of_right hbound] with s hs hlt hb
  have h1m : K * (1 - Real.exp (-c * s)) ≤ K := by nlinarith [Real.exp_pos (-c * s)]
  linarith [hb hs]

private lemma steady_gain_nonneg (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar) (hlh0 : 0 ≤ lh) (hvBar : 0 ≤ vBar)
    (hlhi0 : 0 ≤ lhi) (hlη0 : 0 ≤ lη) :
    0 ≤ lhi * (lη * ((V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
      (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) := by
  have hc := spectralAbscissaGap_pos_of_isHurwitzStable hA hV hdiag
  have hψ := hbne.apply_nonneg
  have hκ := Matrix.l2CondNumber_nonneg V
  positivity

private lemma eventually_pointwise_threshold_step {base : ℝ}
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar) (hlh0 : 0 ≤ lh) (hvBar : 0 ≤ vBar)
    (hlhi0 : 0 ≤ lhi) (hlη0 : 0 ≤ lη)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) (hε : 0 < ε)
    (hpt : ∀ s, 0 ≤ s → sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
      base + lhi * (invApproxErrorNorm TStar TStarHat (z s) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * s) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * s)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar)))) :
    ∀ᶠ s in atTop, sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
      base + lhi * εStar + lhi * (lη * ((V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
        (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) + ε :=
  eventually_le_of_exp_bound (C := lhi * (lη * (‖z 0 - zHat 0‖ * V.l2CondNumber)))
    (spectralAbscissaGap_pos_of_isHurwitzStable hA hV hdiag)
    (steady_gain_nonneg hA hV hdiag hbne hlh0 hvBar hlhi0 hlη0) hε fun s hs ↦ by
      have hmul : lhi * invApproxErrorNorm TStar TStarHat (z s) ≤ lhi * εStar :=
        mul_le_mul_of_nonneg_left (hεStar s hs) hlhi0
      linarith [hpt s hs]

private lemma eventually_ae_threshold_step {base : ℝ}
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar) (hlh0 : 0 ≤ lh) (hvBar : 0 ≤ vBar)
    (hlhi0 : 0 ≤ lhi) (hlη0 : 0 ≤ lη)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) (hε : 0 < ε)
    (hae : ∀ᵐ s ∂volume.restrict (Ici 0),
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        base + lhi * (invApproxErrorNorm TStar TStarHat (z s) +
          lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * s) +
            (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
              (1 - Real.exp (-spectralAbscissaGap lam * s)) *
              (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar)))) :
    ∀ᶠ s in atTop ⊓ ae volume, sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
      base + lhi * εStar + lhi * (lη * ((V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
        (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) + ε := by
  refine eventually_ae_le_of_exp_bound (C := lhi * (lη * (‖z 0 - zHat 0‖ * V.l2CondNumber)))
    (spectralAbscissaGap_pos_of_isHurwitzStable hA hV hdiag)
    (steady_gain_nonneg hA hV hdiag hbne hlh0 hvBar hlhi0 hlη0) hε ?_
  rw [ae_restrict_iff' measurableSet_Ici] at hae ⊢
  filter_upwards [hae] with s hs hs0
  have hmul : lhi * invApproxErrorNorm TStar TStarHat (z s) ≤ lhi * εStar :=
    mul_le_mul_of_nonneg_left (hεStar s hs0) hlhi0
  linarith [hs hs0]

/-- **Asymptotic eventual upper bound on the sensor residual.** -/
theorem eventually_sensorResidual_le_add
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) (hε : 0 < ε) :
    ∀ᶠ s in atTop,
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        theoreticalThreshold vBar lhi εStar lη V.l2CondNumber
          (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny + ε := by
  refine (eventually_pointwise_threshold_step hA hV hdiag hbne hlh0 hvBar hlhi0 hlη0 hεStar hε
    fun s hs ↦ sensorResidual_general_le_pointwise hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0
      hlh hvBar hv hs (hx s hs) (hxHat s hs) (hyHat s hs) (hxHatX s hs) (hzZ s hs) (hzHatZ s hs)
      hlhi0 hlipH hlη0 hlipTStarHat (hvt s hs)).mono fun s hs ↦ hs.trans_eq ?_
  rw [theoreticalThreshold_def]; ring

/-- Eventual upper boundedness of the sensor residual under `Filter.atTop`. -/
theorem isBoundedUnder_sensorResidual
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun s ↦ sensorResidual (measuredOutput h φ x v ζ) yHat i s) :=
  ⟨_, eventually_map.mpr (eventually_sensorResidual_le_add hA hV hdiag hz hzHat hff hbne hxX hxBarX
    hlh0 hlh hvBar hv hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat
    hεStar hvt zero_lt_one)⟩

/-- **Asymptotic `limsup` residual bound.** -/
theorem limsup_sensorResidual_le
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) :
    limsup (fun s ↦ sensorResidual (measuredOutput h φ x v ζ) yHat i s) atTop ≤
      theoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le (isCoboundedUnder_sensorResidual _ _ _)
    (eventually_sensorResidual_le_add hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
      hvBar hv hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat hεStar hvt hε)

/-- **Asymptotic eventual upper bound on the sensor residual along `atTop ⊓ ae volume` under
`IsCoordEssBounded` alone (without pointwise noise bounds).** -/
theorem eventually_ae_sensorResidual_le_add
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) (hε : 0 < ε) :
    ∀ᶠ s in atTop ⊓ ae volume,
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        theoreticalThreshold vBar lhi εStar lη V.l2CondNumber
          (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny + ε := by
  refine (eventually_ae_threshold_step hA hV hdiag hbne hlh0 hvBar hlhi0 hlη0 hεStar hε
    (sensorResidual_general_ae_le hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh hvBar hv hx
      hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat)).mono fun s hs ↦ hs.trans_eq ?_
  rw [theoreticalThreshold_def]; ring

/-- **Essential asymptotic `limsup` residual bound along `atTop ⊓ ae volume` under
`IsCoordEssBounded` alone (without pointwise noise bounds).** -/
theorem limsup_ae_sensorResidual_le
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) :
    limsup (fun s ↦ sensorResidual (measuredOutput h φ x v ζ) yHat i s) (atTop ⊓ ae volume) ≤
      theoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le (isCoboundedUnder_ae_sensorResidual _ _ _)
    (eventually_ae_sensorResidual_le_add hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
      hvBar hv hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat hεStar hε)

/-- **Continuous-noise pointwise asymptotic `limsup` residual bound.** -/
theorem limsup_sensorResidual_le_of_continuous
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsEssBounded v vBar) (hcont : Continuous v) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) :
    limsup (fun s ↦ sensorResidual (measuredOutput h φ x v ζ) yHat i s) atTop ≤
      theoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny :=
  limsup_sensorResidual_le hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
    hvBar hv.isCoordEssBounded hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0
    hlipTStarHat hεStar fun s _ ↦ by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (v s) i).trans (hv.norm_le_of_continuous hvBar hcont s)

/-- **Asymptotic eventual upper bound on the sensor residual for noisy KKL systems.** -/
theorem eventually_sensorResidual_le_noisyTheoreticalThreshold_add
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hxBar : ∀ s, 0 ≤ s → xBar s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) (hε : 0 < ε) :
    ∀ᶠ s in atTop,
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        noisyTheoreticalThreshold vBar lhi εStar lη V.l2CondNumber
          (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny + ε := by
  refine (eventually_pointwise_threshold_step (base :=
    vBar + lhi * ψ wBar) hA hV hdiag hbne hlh0 hvBar
    hlhi0 hlη0 hεStar hε
    fun s hs ↦ (sensorResidual_general_noisy_le_pointwise hA hV hdiag hz hzHat hff hbne hxX
      hxBarX hlh0 hlh hvBar hv hs (hxBar s hs) (hxHat s hs) (hyHat s hs) (hxHatX s hs)
      (hzZ s hs) (hzHatZ s hs) hlhi0 hlipH hlη0 hlipTStarHat (hvt s hs)).trans_eq (by ring)).mono
    fun s hs ↦ hs.trans_eq ?_
  rw [noisyTheoreticalThreshold_def]; ring

/-- **Asymptotic `limsup` residual bound for noisy KKL systems.** -/
theorem limsup_sensorResidual_le_noisyTheoreticalThreshold
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hxBar : ∀ s, 0 ≤ s → xBar s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) :
    limsup (fun s ↦ sensorResidual (measuredOutput h φ x v ζ) yHat i s) atTop ≤
      noisyTheoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le (isCoboundedUnder_sensorResidual _ _ _)
    (eventually_sensorResidual_le_noisyTheoreticalThreshold_add hA hV hdiag hz hzHat hff hbne
      hxX hxBarX hlh0 hlh hvBar hv hxBar hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0
      hlipTStarHat hεStar hvt hε)

/-- **Asymptotic eventual upper bound on the sensor residual for noisy KKL systems along
`atTop ⊓ ae volume` under `IsCoordEssBounded` alone (without pointwise noise bounds).** -/
theorem eventually_ae_sensorResidual_le_noisyTheoreticalThreshold_add
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hxBar : ∀ s, 0 ≤ s → xBar s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) (hε : 0 < ε) :
    ∀ᶠ s in atTop ⊓ ae volume,
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        noisyTheoreticalThreshold vBar lhi εStar lη V.l2CondNumber
          (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny + ε := by
  have hae : ∀ᵐ s ∂volume.restrict (Ici 0),
      sensorResidual (measuredOutput h φ x v ζ) yHat i s ≤
        (vBar + lhi * ψ wBar) + lhi * (invApproxErrorNorm TStar TStarHat (z s) +
          lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * s) +
            (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
              (1 - Real.exp (-spectralAbscissaGap lam * s)) *
              (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) :=
    (sensorResidual_general_noisy_ae_le hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0
      hlh hvBar hv hxBar hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat).mono
      fun _ hs ↦ hs.trans_eq (by ring)
  refine (eventually_ae_threshold_step (base := vBar + lhi * ψ wBar) hA hV hdiag hbne hlh0 hvBar
    hlhi0 hlη0 hεStar hε hae).mono fun s hs ↦ hs.trans_eq ?_
  rw [noisyTheoreticalThreshold_def]; ring

/-- **Essential asymptotic `limsup` residual bound for noisy KKL systems along
`atTop ⊓ ae volume` under `IsCoordEssBounded` alone (without pointwise noise bounds).** -/
theorem limsup_ae_sensorResidual_le_noisyTheoreticalThreshold
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hff : IsFaultFree φ ζ) (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hxBar : ∀ s, 0 ≤ s → xBar s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar) :
    limsup (fun s ↦ sensorResidual (measuredOutput h φ x v ζ) yHat i s) (atTop ⊓ ae volume) ≤
      noisyTheoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le (isCoboundedUnder_ae_sensorResidual _ _ _)
    (eventually_ae_sensorResidual_le_noisyTheoreticalThreshold_add hA hV hdiag hz hzHat hff hbne
      hxX hxBarX hlh0 hlh hvBar hv hxBar hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0
      hlipTStarHat hεStar hε)

/-- **Fault-detection soundness (finite-time contrapositive).** -/
theorem exists_fault_of_sensorResidual_gt_general_bound
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (ht : 0 ≤ t)
    (hx : x t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t)) (hyHat : yHat t = h (xHat t))
    (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvt : |v t i| ≤ vBar)
    (hgt : vBar + lhi * (invApproxErrorNorm TStar TStarHat (z t) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) <
      sensorResidual (measuredOutput h φ x v ζ) yHat i t) :
    ¬ IsFaultFree φ ζ := fun hff ↦
  (sensorResidual_general_le_pointwise hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
    hvBar hv ht hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat hvt).not_gt hgt

/-- **Fault-detection soundness for noisy KKL systems (finite-time contrapositive).** -/
theorem exists_fault_of_sensorResidual_gt_noisy_bound
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (ht : 0 ≤ t)
    (hxBar : xBar t = TStar (z t)) (hxHat : xHat t = TStarHat (zHat t)) (hyHat : yHat t =
      h (xHat t))
    (hxHatX : xHat t ∈ X) (hzZ : z t ∈ Z) (hzHatZ : zHat t ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hvt : |v t i| ≤ vBar)
    (hgt : vBar + lhi * (ψ wBar + invApproxErrorNorm TStar TStarHat (z t) +
        lη * (‖z 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
          (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) *
            (lh * ψ wBar + Real.sqrt (ny : ℝ) * vBar))) <
      sensorResidual (measuredOutput h φ x v ζ) yHat i t) :
    ¬ IsFaultFree φ ζ := fun hff ↦
  (sensorResidual_general_noisy_le_pointwise hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
    hvBar hv ht hxBar hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat hvt).not_gt hgt

/-- **Steady-state fault-detection soundness.** -/
theorem not_isFaultFree_of_frequently_gt_theoreticalThreshold
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hx : ∀ s, 0 ≤ s → x s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) (hε : 0 < ε)
    (hfreq : ∃ᶠ s in atTop,
      theoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny + ε <
        sensorResidual (measuredOutput h φ x v ζ) yHat i s) :
    ¬ IsFaultFree φ ζ := fun hff ↦ by
  obtain ⟨s, hgt, hle⟩ := (hfreq.and_eventually
    (eventually_sensorResidual_le_add hA hV hdiag hz hzHat hff hbne hxX hxBarX hlh0 hlh
      hvBar hv hx hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH hlη0 hlipTStarHat
      hεStar hvt hε)).exists
  exact hle.not_gt hgt

/-- **Steady-state fault-detection soundness for noisy KKL systems.** -/
theorem not_isFaultFree_of_frequently_gt_noisyTheoreticalThreshold
    (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (hz : IsObserverTrajectory A B (fun s ↦ h (xBar s)) z)
    (hzHat : IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat)
    (hbne : HasBoundedNoiseEffect x xBar ψ wBar)
    (hxX : ∀ s, 0 ≤ s → x s ∈ X) (hxBarX : ∀ s, 0 ≤ s → xBar s ∈ X) (hlh0 : 0 ≤ lh)
    (hlh : ∀ a ∈ X, ∀ b ∈ X, ‖h a - h b‖ ≤ lh * ‖a - b‖) (hvBar : 0 ≤ vBar)
    (hv : IsCoordEssBounded v vBar) (hxBar : ∀ s, 0 ≤ s → xBar s = TStar (z s))
    (hxHat : ∀ s, 0 ≤ s → xHat s = TStarHat (zHat s)) (hyHat : ∀ s, 0 ≤ s → yHat s = h (xHat s))
    (hxHatX : ∀ s, 0 ≤ s → xHat s ∈ X) (hzZ : ∀ s, 0 ≤ s → z s ∈ Z)
    (hzHatZ : ∀ s, 0 ≤ s → zHat s ∈ Z) (hlhi0 : 0 ≤ lhi)
    (hlipH : ∀ a ∈ X, ∀ b ∈ X, |h a i - h b i| ≤ lhi * ‖a - b‖) (hlη0 : 0 ≤ lη)
    (hlipTStarHat : ∀ a ∈ Z, ∀ b ∈ Z, ‖TStarHat a - TStarHat b‖ ≤ lη * ‖a - b‖)
    (hεStar : ∀ s, 0 ≤ s → invApproxErrorNorm TStar TStarHat (z s) ≤ εStar)
    (hvt : ∀ s, 0 ≤ s → |v s i| ≤ vBar) (hε : 0 < ε)
    (hfreq : ∃ᶠ s in atTop,
      noisyTheoreticalThreshold vBar lhi εStar lη V.l2CondNumber
        (spectralAbscissaGap lam) ‖B‖ lh (ψ wBar) ny + ε <
        sensorResidual (measuredOutput h φ x v ζ) yHat i s) :
    ¬ IsFaultFree φ ζ := fun hff ↦ by
  obtain ⟨s, hgt, hle⟩ := (hfreq.and_eventually
    (eventually_sensorResidual_le_noisyTheoreticalThreshold_add hA hV hdiag hz hzHat hff
      hbne hxX hxBarX hlh0 hlh hvBar hv hxBar hxHat hyHat hxHatX hzZ hzHatZ hlhi0 hlipH
      hlη0 hlipTStarHat hεStar hvt hε)).exists
  exact hle.not_gt hgt

end AsymptoticAndDetection

/-! ## 3. Noisy KKL Latent-Mismatch Counterexample -/

section LatentMismatchCounterexample

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t :=
  (((hasDerivAt_id t).const_mul (-a)).exp).congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_one_sub_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-a * s)) (a * Real.exp (-a * t)) t := by
  simpa only [neg_mul, neg_neg] using (hasDerivAt_exp_neg_mul a t).const_sub (1 : ℝ)

private lemma toEuclideanLin_diagonal_apply {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (Matrix.diagonal d).toEuclideanLin x j = d j * x j := by
  change ((Matrix.diagonal d) *ᵥ x.ofLp) j = d j * x j; simp [Matrix.mulVec_diagonal]

private lemma isControllable_one_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsControllable A (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  exact fun x₀ x_f ↦ ⟨1, fun _ ↦ x_f - A *ᵥ x₀, by simp⟩

private lemma opNorm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp [pi_norm_const]

private lemma diag_fin_two_hurwitz_props {d₀ d₁ : ℝ} (hd₀ : d₀ < 0) (hd₁ : d₁ ≤ d₀) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
    let V : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℂ := ![(d₀ : ℂ), (d₁ : ℂ)]
    A.IsHurwitzStable ∧ IsUnit V.det ∧ A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ ∧
      V.l2CondNumber = 1 ∧ spectralAbscissaGap lam = -d₀ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
  set V : Matrix (Fin 2) (Fin 2) ℂ := 1
  set lam : Fin 2 → ℂ := ![(d₀ : ℂ), (d₁ : ℂ)]
  have hV : IsUnit V.det := by simp [V]
  have hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, V, lam]
  have hA : A.IsHurwitzStable :=
    (isHurwitzStable_iff_of_diag hV hdiag).mpr fun i ↦ by fin_cases i <;> simp [lam] <;> linarith
  have hcond : V.l2CondNumber = 1 := Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (one_mem _)
  have hgap : spectralAbscissaGap lam = -d₀ := by
    rw [spectralAbscissaGap_def]
    refine le_antisymm
      ((Finset.inf'_le (f := fun i : Fin 2 ↦ |(lam i).re|) (Finset.mem_univ 0)).trans
        (by simp [lam, abs_of_neg hd₀]))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
        fin_cases i <;> simp [lam, abs_of_neg hd₀, abs_of_neg (hd₁.trans_lt hd₀)]; linarith)
  exact ⟨hA, hV, hdiag, hcond, hgap⟩

private lemma exp_neg_le_inv_add_one {a : ℝ} (ha : 0 ≤ a) : Real.exp (-a) ≤ 1 / (a + 1) := by
  rw [le_div_iff₀ (by linarith : 0 < a + 1), mul_comm]
  calc
    (a + 1) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma limsup_ge_of_bdd_and_ge {r : ℝ → ℝ} {M L t₀ : ℝ}
    (hbdd : ∀ t ≥ (0 : ℝ), r t ≤ M) (hge : ∀ t ≥ t₀, L ≤ r t) : L ≤ limsup r atTop := by
  refine le_limsup_of_le ⟨M, eventually_map.mpr ?_⟩ fun b hb ↦ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hbdd t ht
  · obtain ⟨t, ht, htb⟩ := ((eventually_ge_atTop t₀).and hb).exists
    exact (hge t ht).trans htb

/-- Observer matrix `diag(-3, -4)` for the noisy KKL latent-mismatch benchmark. -/
noncomputable def mismatchA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3, -4]
theorem mismatchA_def : mismatchA = Matrix.diagonal ![-3, -4] := by rfl

/-- Observer input matrix `1` for the noisy KKL latent-mismatch benchmark. -/
noncomputable def mismatchB : Matrix (Fin 2) (Fin 2) ℝ := 1
theorem mismatchB_def : mismatchB = 1 := by rfl

/-- Complex eigenvalue profile `(-3, -4)` of `mismatchA`. -/
noncomputable def mismatchLam : Fin 2 → ℂ := ![((-3 : ℝ) : ℂ), ((-4 : ℝ) : ℂ)]
theorem mismatchLam_def : mismatchLam = ![((-3 : ℝ) : ℂ), ((-4 : ℝ) : ℂ)] := by rfl

/-- Linear vector field `f(u) = (-2 u₀, -3 u₁)` satisfying `f(u) = A u + B u`. -/
noncomputable def mismatchF (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 * u 0, -3 * u 1]
theorem mismatchF_def (u : EuclideanSpace ℝ (Fin 2)) :
    mismatchF u = WithLp.toLp 2 ![-2 * u 0, -3 * u 1] := by rfl

/-- First standard basis vector `(1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mismatchE0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
theorem mismatchE0_def : mismatchE0 = WithLp.toLp 2 ![1, 0] := by rfl

/-- Constant process noise signal `w(t) = (2, 0)` of norm `2`. -/
noncomputable def mismatchW : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (2 : ℝ) • mismatchE0
theorem mismatchW_def : mismatchW = fun _ ↦ (2 : ℝ) • mismatchE0 := by rfl

/-- Driven state trajectory `x(t) = (1 - e^{-2 t}) e₀` solving `x' = f(x) + w` from `x(0) = 0`. -/
noncomputable def mismatchX (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - Real.exp (-2 * t)) • mismatchE0
theorem mismatchX_def (t : ℝ) : mismatchX t = (1 - Real.exp (-2 * t)) • mismatchE0 := by rfl

/-- Observer latent trajectory `ẑ(t) = (1/3 - e^{-2 t} + (2/3) e^{-3 t}) e₀` from `ẑ(0) = 0`. -/
noncomputable def mismatchZHat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 3 : ℝ) - Real.exp (-2 * t) + (2 / 3 : ℝ) * Real.exp (-3 * t)) • mismatchE0
theorem mismatchZHat_def (t : ℝ) :
    mismatchZHat t =
      ((1 / 3 : ℝ) - Real.exp (-2 * t) + (2 / 3 : ℝ) * Real.exp (-3 * t)) • mismatchE0 := by rfl

/-- Bounded state domain `closedBall 0 2` containing `mismatchX` and `mismatchZHat`. -/
noncomputable def mismatchXSet : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
theorem mismatchXSet_def : mismatchXSet = closedBall 0 2 := by rfl

/-- Class `K_∞` noise-gain function `ψ(r) = r / 2` for `mismatchX`. -/
noncomputable def mismatchPsi (r : ℝ) : ℝ := (1 / 2 : ℝ) * r
theorem mismatchPsi_def (r : ℝ) : mismatchPsi r = (1 / 2 : ℝ) * r := by rfl

/-- Fault-free indicator signal `φ(t, i) = 1`. -/
def mismatchPhi : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
theorem mismatchPhi_def : mismatchPhi = fun _ _ ↦ 1 := by rfl

private lemma norm_mismatchE0 : ‖mismatchE0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [mismatchE0_def]

private lemma mismatch_mem_and_bne :
    (∀ s ≥ (0 : ℝ), mismatchX s ∈ mismatchXSet) ∧
      (∀ s ≥ (0 : ℝ), mismatchZHat s ∈ mismatchXSet) ∧
      HasBoundedNoiseEffect mismatchX (fun _ ↦ 0) mismatchPsi 2 := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_,
    hasBoundedNoiseEffect_iff.mpr ⟨ODE.isClassKInf_mul_left (by norm_num), fun t ht ↦ ?_⟩⟩
  · rw [mismatchXSet_def, mem_closedBall, dist_zero_right, mismatchX_def, norm_smul,
      norm_mismatchE0, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-2 * s)]
  · rw [mismatchXSet_def, mem_closedBall, dist_zero_right, mismatchZHat_def, norm_smul,
      norm_mismatchE0, mul_one, Real.norm_eq_abs, abs_le]
    have h2 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp (-3 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith [Real.exp_pos (-2 * s), Real.exp_pos (-3 * s)]
  · rw [mismatchX_def, mismatchPsi_def, sub_zero, norm_smul, norm_mismatchE0, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-2 * t)]

private lemma mismatch_trajectories :
    IsSystemTrajectory mismatchF mismatchW mismatchX ∧
      IsObserverTrajectory mismatchA mismatchB
        (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0)) mismatchZHat ∧
      (∀ u, mismatchF u = mismatchA.toEuclideanLin u + mismatchB.toEuclideanLin u) := by
  refine ⟨isSystemTrajectory_iff.mpr fun t _ ↦ ?_, isObserverTrajectory_iff.mpr fun t _ ↦ ?_,
    fun u ↦ ?_⟩
  · change HasDerivAt (fun s ↦ (1 - Real.exp (-2 * s)) • mismatchE0) _ t
    refine ((hasDerivAt_one_sub_exp_neg_mul 2 t).smul_const mismatchE0).congr_deriv ?_
    ext j; fin_cases j
    · simp [mismatchF_def, mismatchW_def, mismatchX_def, mismatchE0_def]; ring
    · simp [mismatchF_def, mismatchW_def, mismatchX_def, mismatchE0_def]
  · have hd : HasDerivAt
        (fun s : ℝ ↦ (1 / 3 : ℝ) - Real.exp (-2 * s) + (2 / 3 : ℝ) * Real.exp (-3 * s))
        (2 * Real.exp (-2 * t) - 2 * Real.exp (-3 * t)) t :=
      (((hasDerivAt_exp_neg_mul 2 t).const_sub (1 / 3 : ℝ)).add
        ((hasDerivAt_exp_neg_mul 3 t).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
    change HasDerivAt
      (fun s ↦ ((1 / 3 : ℝ) - Real.exp (-2 * s) + (2 / 3 : ℝ) * Real.exp (-3 * s)) • mismatchE0)
      _ t
    refine (hd.smul_const mismatchE0).congr_deriv ?_
    ext j
    simp only [PiLp.add_apply, mismatchA_def, mismatchB_def, toEuclideanLin_diagonal_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, measuredOutput_apply, mismatchPhi_def,
      mismatchZHat_def, mismatchX_def, mismatchE0_def]
    fin_cases j
    · simp; ring
    · simp
  · ext j
    simp only [PiLp.add_apply, mismatchA_def, mismatchB_def, toEuclideanLin_diagonal_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, mismatchF_def]
    fin_cases j <;> (simp; ring)

private lemma mismatch_residual_eq {t : ℝ} (ht : 0 ≤ t) :
    sensorResidual (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0))
      mismatchZHat 0 t = (2 / 3 : ℝ) * (1 - Real.exp (-3 * t)) := by
  have h1m : 0 ≤ 1 - Real.exp (-3 * t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he0 : mismatchE0 0 = 1 := rfl
  rw [sensorResidual_def, measuredOutput_apply]
  simp only [id_eq, mismatchPhi_def, mismatchX_def, mismatchZHat_def, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, he0, mul_one, add_zero, one_mul]
  have hdiff : 1 - Real.exp (-2 * t) - (1 / 3 - Real.exp (-2 * t) + 2 / 3 * Real.exp (-3 * t)) =
      (2 / 3 : ℝ) * (1 - Real.exp (-3 * t)) := by ring
  rw [hdiff, abs_of_nonneg (mul_nonneg (by norm_num) h1m)]

private lemma mismatchF_zero : mismatchF 0 = 0 := by
  ext j; fin_cases j <;> simp [mismatchF_def]

private lemma mismatch_limsup_gt :
    theoreticalThreshold (1 / 100) 1 0 1 1 3 1 1 (mismatchPsi 2) 2 <
      limsup (fun t ↦ sensorResidual
        (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0))
        mismatchZHat 0 t) atTop := by
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hth_lt : theoreticalThreshold (1 / 100) 1 0 1 1 3 1 1 (mismatchPsi 2) 2 < 4 / 7 := by
    rw [theoreticalThreshold_def, mismatchPsi_def]; linarith
  refine hth_lt.trans_le (limsup_ge_of_bdd_and_ge (M := 1) (t₀ := 2)
    (fun t ht ↦ by rw [mismatch_residual_eq ht]; linarith [Real.exp_pos (-3 * t)]) fun t ht ↦ ?_)
  rw [mismatch_residual_eq (by linarith)]
  have hexp6 : Real.exp (-3 * t) ≤ 1 / 7 :=
    (Real.exp_le_exp.mpr (by linarith : -3 * t ≤ -6)).trans
      ((exp_neg_le_inv_add_one (by norm_num)).trans_eq (by norm_num))
  linarith

private lemma mismatch_limsup_le :
    limsup (fun t ↦ sensorResidual
      (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0))
      mismatchZHat 0 t) atTop ≤
      noisyTheoreticalThreshold (1 / 100) 1 0 1 1 3 1 1 (mismatchPsi 2) 2 := by
  obtain ⟨hA, hV, hdiag, hcond, hgap⟩ :=
    diag_fin_two_hurwitz_props (d₀ := -3) (d₁ := -4) (by norm_num) (by norm_num)
  obtain ⟨hx_mem, hzHat_mem, hbne⟩ := mismatch_mem_and_bne
  obtain ⟨_, hzHat_ode, _⟩ := mismatch_trajectories
  have hgap3 : spectralAbscissaGap ![((-3 : ℝ) : ℂ), ((-4 : ℝ) : ℂ)] = 3 := by
    simpa only [neg_neg] using hgap
  have hv_ess : IsEssBounded (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (1 / 100) :=
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ by rw [norm_zero]; norm_num
  have hz_ode : IsObserverTrajectory mismatchA mismatchB (fun _ ↦ id 0) (fun _ ↦ 0) :=
    isObserverTrajectory_iff.mpr fun t _ ↦ by
      simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hff : IsFaultFree mismatchPhi (fun _ ↦ 0) := isFaultFree_iff.mpr fun _ ↦ ⟨fun _ ↦ rfl, rfl⟩
  have hid_lip : ∀ a ∈ mismatchXSet, ∀ b ∈ mismatchXSet, ‖id a - id b‖ ≤ 1 * ‖a - b‖ :=
    fun a _ b _ ↦ by rw [id_eq, id_eq, one_mul]
  have hle := limsup_sensorResidual_le_noisyTheoreticalThreshold
    (X := mismatchXSet) (Z := mismatchXSet) (h := id) (TStar := id) (TStarHat := id)
    (xHat := mismatchZHat) (yHat := mismatchZHat) (i := (0 : Fin 2))
    (lh := 1) (lhi := 1) (lη := 1) (εStar := 0) hA hV hdiag hz_ode hzHat_ode hff hbne
    hx_mem (fun _ _ ↦ by rw [mismatchXSet_def]; exact mem_closedBall_self (by norm_num))
    zero_le_one hid_lip (by norm_num) hv_ess.isCoordEssBounded
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hzHat_mem
    (fun _ _ ↦ by rw [mismatchXSet_def]; exact mem_closedBall_self (by norm_num))
    hzHat_mem zero_le_one
    (fun a _ b _ ↦ by
      simpa only [id_eq, one_mul, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (a - b) 0)
    zero_le_one hid_lip (fun _ _ ↦ by rw [invApproxErrorNorm_self])
    (fun _ _ ↦ by rw [PiLp.zero_apply, abs_zero]; norm_num)
  rwa [hcond, hgap3, show ‖mismatchB‖ = 1 from opNorm_one_fin_two] at hle

/-- **Counterexample to omitting $\psi(\bar{w})$ when $z(t)$ tracks $\bar{x}(t)$ under nonzero
process noise.** -/
theorem exists_counterexample_prop2_noisy_latent_mismatch :
    mismatchA.IsHurwitzStable ∧ Matrix.IsControllable mismatchA mismatchB ∧
      spectralAbscissaGap mismatchLam = 3 ∧ ‖mismatchB‖ = 1 ∧
      IsCompact mismatchXSet ∧ IsUniformlyInjectiveOn mismatchXSet id id ∧
      IsSystemTrajectory mismatchF mismatchW mismatchX ∧
      IsSystemTrajectory mismatchF (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsObserverTrajectory mismatchA mismatchB (fun _ ↦ id 0) (fun _ ↦ 0) ∧
      IsObserverTrajectory mismatchA mismatchB
        (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0)) mismatchZHat ∧
      IsFaultIndicator mismatchPhi ∧ IsFaultFree mismatchPhi (fun _ ↦ 0) ∧
      IsEssBounded mismatchW 2 ∧
      IsEssBounded (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (1 / 100) ∧
      HasBoundedNoiseEffect mismatchX (fun _ ↦ 0) mismatchPsi 2 ∧
      (∀ u, mismatchF u = mismatchA.toEuclideanLin u + mismatchB.toEuclideanLin u) ∧
      (∀ s ≥ 0, mismatchX s ∈ mismatchXSet ∧ mismatchZHat s ∈ mismatchXSet) ∧
      theoreticalThreshold (1 / 100) 1 0 1 1 3 1 1 (mismatchPsi 2) 2 <
        limsup (fun t ↦ sensorResidual
          (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0))
          mismatchZHat 0 t) atTop ∧
      limsup (fun t ↦ sensorResidual
        (measuredOutput id mismatchPhi mismatchX (fun _ ↦ 0) (fun _ ↦ 0))
        mismatchZHat 0 t) atTop ≤
        noisyTheoreticalThreshold (1 / 100) 1 0 1 1 3 1 1 (mismatchPsi 2) 2 := by
  obtain ⟨hA, _, _, _, hgap⟩ :=
    diag_fin_two_hurwitz_props (d₀ := -3) (d₁ := -4) (by norm_num) (by norm_num)
  have hgap3 : spectralAbscissaGap mismatchLam = 3 := by
    simpa only [mismatchLam_def, neg_neg] using hgap
  obtain ⟨hx_mem, hzHat_mem, hbne⟩ := mismatch_mem_and_bne
  obtain ⟨hx_ode, hzHat_ode, hf_eq⟩ := mismatch_trajectories
  exact ⟨hA, isControllable_one_right mismatchA, hgap3, opNorm_one_fin_two,
    by rw [mismatchXSet_def]; exact isCompact_closedBall 0 2,
    isUniformlyInjectiveOn_iff.mpr ⟨ODE.isClassK_id, fun _ _ _ _ ↦ le_rfl⟩, hx_ode,
    isSystemTrajectory_iff.mpr fun t _ ↦ by
      rw [mismatchF_zero, add_zero]
      exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)),
    isObserverTrajectory_iff.mpr fun t _ ↦ by
      simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)),
    hzHat_ode, isFaultIndicator_iff.mpr fun _ _ ↦ Or.inr rfl,
    isFaultFree_iff.mpr fun _ ↦ ⟨fun _ ↦ rfl, rfl⟩,
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ by
      simp only [mismatchW_def, norm_smul, norm_mismatchE0, Real.norm_eq_abs]; norm_num,
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ by rw [norm_zero]; norm_num,
    hbne, hf_eq, fun s hs ↦ ⟨hx_mem s hs, hzHat_mem s hs⟩,
    mismatch_limsup_gt, mismatch_limsup_le⟩

end LatentMismatchCounterexample

end Papers.arxiv_2304_08837
