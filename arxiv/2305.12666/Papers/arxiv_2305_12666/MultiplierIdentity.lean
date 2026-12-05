module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import Papers.arxiv_2305_12666.MultiplierCoeffs
public import Papers.arxiv_2305_12666.FiniteSpeed

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication

/-!
# Spatial Integration by Parts with the Lipschitz Cutoff `x φ(x)`

Spatial integration by parts identities against the odd Lipschitz saturation multiplier `x φ(x)`
(`cutoffXPhi`) for `H¹(ℝ)` pairs, `H²(ℝ)` second derivatives, and compactly supported `H²(ℝ)`
fields weighted by a monotone potential `V ∈ C¹(ℝ)`, supporting the integrated multiplier identity
`(2.1)`.

## Main declarations

* `Papers.arxiv_2305_12666.integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_pair`: product-rule
  integration by parts against `x φ(x)` for any `w₁, w₂ ∈ H¹(ℝ)`.
* `Papers.arxiv_2305_12666.integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_self`: self-pairing
  identity `∫ x, x φ(x) w_x w = -(1/2) ∫ x, (x φ(x))' w²` for `w ∈ H¹(ℝ)`.
* `Papers.arxiv_2305_12666.integral_cutoffXPhi_mul_h2DerivL_mul_h2SecondDerivL`: second-derivative
  identity `∫ x, x φ(x) u_{xx} u_x = -(1/2) ∫ x, (x φ(x))' u_x²` for `u ∈ H²(ℝ)`.
* `Papers.arxiv_2305_12666.integral_cutoffXPhi_mul_potential_mul_h2ValueL_mul_h2DerivL`: weighted
  potential identity `∫ x, x φ(x) V(x) u u_x = -(1/2) ∫ x, ((x φ(x))' V(x) + x φ(x) V'(x)) u²`
  for compactly supported `u ∈ H²(ℝ)`.

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Section 2, `(2.1)` `\label{c4}`):
  rigorous spatial integration by parts for the `h(t, x) u_x` multiplier terms.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

private lemma restrict_top_volume_mi :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### 1. Integration by parts against the Lipschitz spatial cutoff `x φ(x)` -/

private def smoothRamp (t : ℝ) : ℝ :=
  t * Real.smoothTransition t

private def smoothRampDeriv (t : ℝ) : ℝ :=
  Real.smoothTransition t + t * deriv Real.smoothTransition t

private lemma contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp :=
  contDiff_id.mul Real.smoothTransition.contDiff

private lemma hasDerivAt_smoothRamp (t : ℝ) :
    HasDerivAt smoothRamp (smoothRampDeriv t) t := by
  have h : HasDerivAt (fun y : ℝ ↦ y * Real.smoothTransition y)
      (1 * Real.smoothTransition t + t * deriv Real.smoothTransition t) t :=
    (hasDerivAt_id' t).mul
      (Real.smoothTransition.contDiff.differentiable one_ne_zero t).hasDerivAt
  change HasDerivAt (fun y : ℝ ↦ y * Real.smoothTransition y) (smoothRampDeriv t) t
  simpa only [smoothRampDeriv, one_mul] using h

private lemma smoothRampDeriv_eq_zero_of_lt {t : ℝ} (ht : t < 0) :
    smoothRampDeriv t = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 :=
    eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ Real.smoothTransition.zero_of_nonpos hs.le
  dsimp [smoothRampDeriv]
  rw [Real.smoothTransition.zero_of_nonpos ht.le, hev.deriv_eq]; simp

private lemma smoothRampDeriv_eq_one_of_gt {t : ℝ} (ht : 1 < t) :
    smoothRampDeriv t = 1 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ Real.smoothTransition.one_of_one_le hs.le
  dsimp [smoothRampDeriv]
  rw [Real.smoothTransition.one_of_one_le ht.le, hev.deriv_eq]; simp

private lemma exists_smoothRampDeriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |smoothRampDeriv t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuousOn
  refine ⟨max C 0 + 2, by positivity, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with hlt | hge
  · rw [smoothRampDeriv_eq_zero_of_lt hlt, abs_zero]; positivity
  · rcases lt_or_ge 1 t with hgt | hle
    · rw [smoothRampDeriv_eq_one_of_gt hgt, abs_one]
      linarith [le_max_right C 0]
    · dsimp [smoothRampDeriv]
      have hd : |deriv Real.smoothTransition t| ≤ C :=
        Real.norm_eq_abs (deriv Real.smoothTransition t) ▸ hC t ⟨hge, hle⟩
      have h1 : |Real.smoothTransition t| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
        exact Real.smoothTransition.le_one t
      have h2 : |t * deriv Real.smoothTransition t| ≤ max C 0 := by
        rw [abs_mul, abs_of_nonneg hge]
        exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (hd.trans (le_max_left C 0))
      exact (abs_add_le _ _).trans (by linarith)

private def smoothCutoff (ε x : ℝ) : ℝ :=
  ε * smoothRamp ((x + 1 + ε) / ε) - ε * smoothRamp ((x - 1) / ε) - 1

private def smoothCutoffDeriv (ε x : ℝ) : ℝ :=
  smoothRampDeriv ((x + 1 + ε) / ε) - smoothRampDeriv ((x - 1) / ε)

private lemma contDiff_smoothCutoff (ε : ℝ) : ContDiff ℝ ∞ (smoothCutoff ε) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ (x + 1 + ε) / ε) :=
    ((contDiff_id.add contDiff_const).add contDiff_const).div_const ε
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ (x - 1) / ε) :=
    (contDiff_id.sub contDiff_const).div_const ε
  exact ((contDiff_const.mul (contDiff_smoothRamp.comp h1)).sub
    (contDiff_const.mul (contDiff_smoothRamp.comp h2))).sub contDiff_const

private lemma hasDerivAt_smoothCutoff {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothCutoff ε) (smoothCutoffDeriv ε x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y + 1 + ε) / ε) (1 / ε) x := by
    simpa using (((hasDerivAt_id' x).add_const 1).add_const ε).div_const ε
  have h2 : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε) (1 / ε) x := by
    simpa using ((hasDerivAt_id' x).sub_const 1).div_const ε
  refine ((((hasDerivAt_smoothRamp ((x + 1 + ε) / ε)).comp x h1).const_mul ε).sub
    (((hasDerivAt_smoothRamp ((x - 1) / ε)).comp x h2).const_mul ε) |>.sub_const 1).congr_deriv ?_
  dsimp [smoothCutoffDeriv]
  field_simp [hε.ne']

private lemma abs_smoothCutoff_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℝ) :
    |smoothCutoff ε x| ≤ 8 := by
  dsimp [smoothCutoff, smoothRamp]
  rcases lt_or_ge x (-(1 + ε)) with hlt | hge
  · have ha : (x + 1 + ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have hb : (x - 1) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [Real.smoothTransition.zero_of_nonpos ha, Real.smoothTransition.zero_of_nonpos hb]
    norm_num
  · rcases lt_or_ge (1 + ε) x with hgt | hle
    · have ha : 1 ≤ (x + 1 + ε) / ε := (one_le_div hε).mpr (by linarith)
      have hb : 1 ≤ (x - 1) / ε := (one_le_div hε).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb]
      have hval : ε * ((x + 1 + ε) / ε * 1) - ε * ((x - 1) / ε * 1) - 1 = 1 + ε := by
        field_simp [hε.ne']; ring
      rw [hval, abs_of_pos (by linarith)]; linarith
    · have ha_eq : ε * ((x + 1 + ε) / ε * Real.smoothTransition ((x + 1 + ε) / ε)) =
          (x + 1 + ε) * Real.smoothTransition ((x + 1 + ε) / ε) := by
        field_simp [hε.ne']
      have hb_eq : ε * ((x - 1) / ε * Real.smoothTransition ((x - 1) / ε)) =
          (x - 1) * Real.smoothTransition ((x - 1) / ε) := by
        field_simp [hε.ne']
      rw [ha_eq, hb_eq]
      have h1 : |(x + 1 + ε) * Real.smoothTransition ((x + 1 + ε) / ε)| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h2 : |(x - 1) * Real.smoothTransition ((x - 1) / ε)| ≤ 3 := by
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact (abs_sub _ _).trans (by linarith [(abs_sub _ _).trans (add_le_add h1 h2)])

private lemma tendsto_smoothCutoffDeriv_ae :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n : ℕ ↦ smoothCutoffDeriv (1 / ((n : ℝ) + 1)) x) atTop
        (𝓝 (deriv cutoffXPhi x)) := by
  have hnull : volume ({x : ℝ | |x| = 1}) = 0 := by
    have hsub : {x : ℝ | |x| = 1} ⊆ ({-1} ∪ {1} : Set ℝ) := fun x hx ↦ by
      rcases (abs_eq zero_le_one).mp hx with rfl | rfl <;> simp
    exact measure_mono_null hsub (measure_union_null (measure_singleton (-1)) (measure_singleton 1))
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  by_contra hne
  apply hx
  rw [deriv_cutoffXPhi_eq]
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    obtain ⟨hl, hu⟩ := abs_lt.mp hlt
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 < (x + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) :=
      (one_lt_div hε).mpr (by linarith)
    have h2 : (x - 1) / (1 / ((n : ℝ) + 1)) < 0 := div_neg_of_neg_of_pos (by linarith) hε
    dsimp [smoothCutoffDeriv]
    rw [smoothRampDeriv_eq_one_of_gt h1, smoothRampDeriv_eq_zero_of_lt h2, sub_zero]
  · exact absurd heq hne
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    dsimp [smoothCutoffDeriv]
    rcases lt_abs.mp hgt with hpos | hneg
    · rw [abs_of_pos (by linarith : 0 < x)] at hN
      have h1 : 1 < (x + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) :=
        (one_lt_div hε).mpr (by linarith)
      have h2 : 1 < (x - 1) / (1 / ((n : ℝ) + 1)) := (one_lt_div hε).mpr (by linarith)
      rw [smoothRampDeriv_eq_one_of_gt h1, smoothRampDeriv_eq_one_of_gt h2, sub_self]
    · rw [abs_of_neg (by linarith : x < 0)] at hN
      have h1 : (x + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hε
      have h2 : (x - 1) / (1 / ((n : ℝ) + 1)) < 0 := div_neg_of_neg_of_pos (by linarith) hε
      rw [smoothRampDeriv_eq_zero_of_lt h1, smoothRampDeriv_eq_zero_of_lt h2, sub_self]

private lemma tendsto_smoothCutoff (x : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothCutoff (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (cutoffXPhi x)) := by
  have hlim_eps : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · obtain ⟨hl, hu⟩ := abs_lt.mp hlt
    rw [cutoffXPhi_eq_max_min, min_eq_right hu.le, max_eq_right hl.le]
    have hev : ∀ n : ℕ, smoothCutoff (1 / ((n : ℝ) + 1)) x = x + 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : 1 ≤ (x + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) :=
        (one_le_div hε).mpr (by linarith)
      have h2 : (x - 1) / (1 / ((n : ℝ) + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      dsimp [smoothCutoff, smoothRamp]
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
      field_simp [hε.ne']; ring
    simpa only [hev, add_zero] using tendsto_const_nhds.add hlim_eps
  · rcases (abs_eq zero_le_one).mp heq with rfl | rfl
    · rw [cutoffXPhi_eq_max_min, min_eq_right le_rfl, max_eq_right (by norm_num)]
      have hev : ∀ n : ℕ, smoothCutoff (1 / ((n : ℝ) + 1)) 1 = 1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h1 : 1 ≤ (1 + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) :=
          (one_le_div hε).mpr (by linarith)
        dsimp [smoothCutoff, smoothRamp]
        rw [Real.smoothTransition.one_of_one_le h1, sub_self, zero_div,
          Real.smoothTransition.zero_of_nonpos le_rfl]
        field_simp [hε.ne']; ring
      simpa only [hev, add_zero] using tendsto_const_nhds.add hlim_eps
    · rw [cutoffXPhi_eq_max_min, min_eq_right (by norm_num), max_eq_right le_rfl]
      have hev : ∀ n : ℕ, smoothCutoff (1 / ((n : ℝ) + 1)) (-1) = 1 / ((n : ℝ) + 1) - 1 :=
        fun n ↦ by
          have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have h2 : ((-1 : ℝ) - 1) / (1 / ((n : ℝ) + 1)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le
          dsimp [smoothCutoff, smoothRamp]
          have hsum0 : (-1 : ℝ) + 1 + 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by ring
          rw [hsum0, div_self hε.ne', Real.smoothTransition.one_of_one_le le_rfl,
            Real.smoothTransition.zero_of_nonpos h2]
          simp only [mul_one, mul_zero, sub_zero]
      simpa only [hev, zero_sub] using hlim_eps.sub tendsto_const_nhds
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    rcases lt_abs.mp hgt with hpos | hneg
    · rw [abs_of_pos (by linarith : 0 < x)] at hN
      rw [cutoffXPhi_eq_max_min, min_eq_left hpos.le, max_eq_right (by norm_num)]
      have hev : ∀ n ≥ N, smoothCutoff (1 / ((n : ℝ) + 1)) x = 1 + 1 / ((n : ℝ) + 1) :=
        fun n hn ↦ by
          have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
          have h1 : 1 ≤ (x + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) :=
            (one_le_div hε).mpr (by linarith)
          have h2 : 1 ≤ (x - 1) / (1 / ((n : ℝ) + 1)) := (one_le_div hε).mpr (by linarith)
          dsimp [smoothCutoff, smoothRamp]
          rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
          field_simp [hε.ne']; ring
      simpa only [add_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hlim_eps).congr'
          (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩)
    · rw [abs_of_neg (by linarith : x < 0)] at hN
      rw [cutoffXPhi_eq_max_min, min_eq_right (by linarith), max_eq_left (by linarith)]
      have hev : ∀ n ≥ N, smoothCutoff (1 / ((n : ℝ) + 1)) x = -1 := fun n hn ↦ by
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        have h1 : (x + 1 + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        have h2 : (x - 1) / (1 / ((n : ℝ) + 1)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        dsimp [smoothCutoff, smoothRamp]
        rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2]
        ring
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩)

private lemma smoothCutoff_ibp_pair (w₁ w₂ : W1p (volume : Measure ℝ) ⊤ 2)
    {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (hψ_bd : ∀ x : ℝ, |smoothCutoff (1 / ((n : ℝ) + 1)) x| ≤ M)
    (hψ_der_bd : ∀ x : ℝ, ‖_root_.gradient (smoothCutoff (1 / ((n : ℝ) + 1))) x‖ ≤ M) :
    (∫ x : ℝ, (smoothCutoff (1 / ((n : ℝ) + 1)) x * h1DerivL w₁ x +
        deriv (smoothCutoff (1 / ((n : ℝ) + 1))) x * h1ValueL w₁ x) * h1ValueL w₂ x) =
      -(∫ x : ℝ, (smoothCutoff (1 / ((n : ℝ) + 1)) x * h1ValueL w₁ x) * h1DerivL w₂ x) := by
  let ψ : ℝ → ℝ := smoothCutoff (1 / ((n : ℝ) + 1))
  let z : W1p (volume : Measure ℝ) ⊤ 2 :=
    W1p.contDiffSMul ψ (contDiff_smoothCutoff _) hM
      (fun x _ ↦ hψ_bd x) (fun x _ ↦ hψ_der_bd x) w₁
  have hibp := inner_h1DerivL_eq_neg_inner z w₂
  rw [L2.inner_def, L2.inner_def] at hibp
  have hval := (W1p.value_contDiffSMul_ae (psi := ψ) (contDiff_smoothCutoff _)
    hM (fun x _ ↦ hψ_bd x) (fun x _ ↦ hψ_der_bd x)
    w₁).filter_mono (ae_mono restrict_top_volume_mi.ge)
  have hder := (W1p.gradient_contDiffSMul_ae (psi := ψ) (contDiff_smoothCutoff _)
    hM (fun x _ ↦ hψ_bd x) (fun x _ ↦ hψ_der_bd x)
    w₁).filter_mono (ae_mono restrict_top_volume_mi.ge)
  have hlhs : (∫ x : ℝ, inner ℝ (h1DerivL z x) (h1ValueL w₂ x)) =
      ∫ x : ℝ, (ψ x * h1DerivL w₁ x + deriv ψ x * h1ValueL w₁ x) * h1ValueL w₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [hder] with x hx
    rw [RCLike.inner_apply, conj_trivial, coeFn_h1DerivL, hx, smul_eq_mul, smul_eq_mul,
      coeFn_h1ValueL, coeFn_h1DerivL, gradient_eq_deriv', ← coeFn_h1ValueL w₁ x]
    ring
  have hrhs : (∫ x : ℝ, inner ℝ (h1ValueL z x) (h1DerivL w₂ x)) =
      ∫ x : ℝ, (ψ x * h1ValueL w₁ x) * h1DerivL w₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [hval] with x hx
    rw [RCLike.inner_apply, conj_trivial, coeFn_h1ValueL, hx, smul_eq_mul, coeFn_h1ValueL]
    ring
  linarith

/-- Integration by parts with the Lipschitz multiplier `x φ(x)` (`cutoffXPhi`) for any
`w₁, w₂ ∈ H¹(ℝ)`. -/
theorem integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_pair
    (w₁ w₂ : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, cutoffXPhi x *
      (h1DerivL w₁ x * h1ValueL w₂ x + h1ValueL w₁ x * h1DerivL w₂ x) =
      -(∫ x : ℝ, deriv cutoffXPhi x * h1ValueL w₁ x * h1ValueL w₂ x) := by
  obtain ⟨M_r, hM_r, hM_r_bd⟩ := exists_smoothRampDeriv_bound
  let M : ℝ := max 8 (2 * M_r)
  have hM : 0 ≤ M := by positivity
  let ψ : ℕ → ℝ → ℝ := fun n ↦ smoothCutoff (1 / ((n : ℝ) + 1))
  have hψ_bd : ∀ n : ℕ, ∀ x : ℝ, |ψ n x| ≤ M := fun n x ↦ by
    have hε1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (abs_smoothCutoff_le (by positivity) hε1 x).trans (le_max_left 8 _)
  have hψ_der_bd : ∀ n : ℕ, ∀ x : ℝ, ‖_root_.gradient (ψ n) x‖ ≤ M := fun n x ↦ by
    rw [gradient_eq_deriv', Real.norm_eq_abs, (hasDerivAt_smoothCutoff (by positivity) x).deriv]
    dsimp [smoothCutoffDeriv]
    exact ((abs_sub _ _).trans (add_le_add (hM_r_bd _) (hM_r_bd _))).trans
      (by linarith [le_max_right 8 (2 * M_r)])
  have hid_n : ∀ n : ℕ,
      (∫ x : ℝ, (ψ n x * h1DerivL w₁ x + deriv (ψ n) x * h1ValueL w₁ x) * h1ValueL w₂ x) =
      -(∫ x : ℝ, (ψ n x * h1ValueL w₁ x) * h1DerivL w₂ x) := fun n ↦
    smoothCutoff_ibp_pair w₁ w₂ hM n (hψ_bd n) (hψ_der_bd n)
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦
        ∫ x : ℝ, (ψ n x * h1DerivL w₁ x + deriv (ψ n) x * h1ValueL w₁ x) * h1ValueL w₂ x)
      atTop
      (𝓝 (∫ x : ℝ, (cutoffXPhi x * h1DerivL w₁ x + deriv cutoffXPhi x * h1ValueL w₁ x) *
        h1ValueL w₂ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ M * ‖h1DerivL w₁ x * h1ValueL w₂ x‖ + (2 * M_r) * ‖h1ValueL w₁ x * h1ValueL w₂ x‖)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n ↦
        ((((contDiff_smoothCutoff _).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)).add
          (((contDiff_smoothCutoff _).continuous_deriv
            (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable _))).mul (Lp.aestronglyMeasurable _))
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs,
        show (ψ n x * h1DerivL w₁ x + deriv (ψ n) x * h1ValueL w₁ x) * h1ValueL w₂ x =
          ψ n x * (h1DerivL w₁ x * h1ValueL w₂ x) +
            deriv (ψ n) x * (h1ValueL w₁ x * h1ValueL w₂ x) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bd n x) (abs_nonneg _)
      · rw [abs_mul, Real.norm_eq_abs, (hasDerivAt_smoothCutoff (by positivity) x).deriv]
        dsimp [smoothCutoffDeriv]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hM_r_bd ((x + 1 + 1 / ((n : ℝ) + 1)) /
            (1 / ((n : ℝ) + 1))), hM_r_bd ((x - 1) / (1 / ((n : ℝ) + 1)))]))
          (abs_nonneg _)
    · exact (((Lp.memLp (h1DerivL w₁)).integrable_mul
          (Lp.memLp (h1ValueL w₂))).norm.const_mul M).add
        (((Lp.memLp (h1ValueL w₁)).integrable_mul
          (Lp.memLp (h1ValueL w₂))).norm.const_mul (2 * M_r))
    · filter_upwards [tendsto_smoothCutoffDeriv_ae] with x hx
      have hd_lim : Tendsto (fun n : ℕ ↦ deriv (ψ n) x) atTop (𝓝 (deriv cutoffXPhi x)) :=
        hx.congr fun n ↦ ((hasDerivAt_smoothCutoff (by positivity) x).deriv).symm
      exact (((tendsto_smoothCutoff x).mul_const _).add (hd_lim.mul_const _)).mul_const _
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ -(∫ x : ℝ, (ψ n x * h1ValueL w₁ x) * h1DerivL w₂ x))
      atTop (𝓝 (-(∫ x : ℝ, (cutoffXPhi x * h1ValueL w₁ x) * h1DerivL w₂ x))) := by
    refine Filter.Tendsto.neg ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ M * ‖h1ValueL w₁ x * h1DerivL w₂ x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n ↦
        (((contDiff_smoothCutoff _).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψ_bd n x) (abs_nonneg _)
    · exact ((Lp.memLp (h1ValueL w₁)).integrable_mul (Lp.memLp (h1DerivL w₂))).norm.const_mul M
    · exact Eventually.of_forall fun x ↦
        ((tendsto_smoothCutoff x).mul_const _).mul_const _
  have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hid_n n).symm)
  have hint1 : Integrable (fun x : ℝ ↦ cutoffXPhi x *
      (h1DerivL w₁ x * h1ValueL w₂ x + h1ValueL w₁ x * h1DerivL w₂ x)) volume := by
    refine ((((Lp.memLp (h1DerivL w₁)).integrable_mul (Lp.memLp (h1ValueL w₂))).add
      ((Lp.memLp (h1ValueL w₁)).integrable_mul (Lp.memLp (h1DerivL w₂)))).norm).mono'
      (continuous_cutoffXPhi.aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).add
          ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)
  have hint_mid : Integrable (fun x : ℝ ↦ deriv cutoffXPhi x * h1ValueL w₁ x * h1ValueL w₂ x)
      volume := by
    refine ((Lp.memLp (h1ValueL w₁)).integrable_mul (Lp.memLp (h1ValueL w₂))).norm.mono'
      (((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
        measurable_const measurable_const).aestronglyMeasurable.congr
        (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm) |>.mul
        (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul,
      abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (deriv_cutoffXPhi_le_one x)
  have hint2 : Integrable (fun x : ℝ ↦ (cutoffXPhi x * h1ValueL w₁ x) * h1DerivL w₂ x) volume := by
    refine (((Lp.memLp (h1ValueL w₁)).integrable_mul (Lp.memLp (h1DerivL w₂))).norm).mono'
      ((continuous_cutoffXPhi.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
        (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)
  have hint12 : Integrable (fun x : ℝ ↦ cutoffXPhi x *
      (h1DerivL w₁ x * h1ValueL w₂ x + h1ValueL w₁ x * h1DerivL w₂ x) +
      deriv cutoffXPhi x * h1ValueL w₁ x * h1ValueL w₂ x) volume := hint1.add hint_mid
  have hint2_neg : Integrable (fun x : ℝ ↦ -((cutoffXPhi x * h1ValueL w₁ x) * h1DerivL w₂ x))
      volume := hint2.neg
  have hsplit : (∫ x : ℝ, (cutoffXPhi x * h1DerivL w₁ x + deriv cutoffXPhi x * h1ValueL w₁ x) *
      h1ValueL w₂ x) =
      (∫ x : ℝ, cutoffXPhi x *
        (h1DerivL w₁ x * h1ValueL w₂ x + h1ValueL w₁ x * h1DerivL w₂ x)) +
      (∫ x : ℝ, deriv cutoffXPhi x * h1ValueL w₁ x * h1ValueL w₂ x) -
      (∫ x : ℝ, (cutoffXPhi x * h1ValueL w₁ x) * h1DerivL w₂ x) := by
    rw [← integral_add hint1 hint_mid, sub_eq_add_neg, ← integral_neg,
      ← integral_add hint12 hint2_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  linarith

/-- Self-pairing integration by parts `∫ x, cutoffXPhi x * w_x * w = -(1/2) ∫ x, (cutoffXPhi)' w²`
for `w ∈ H¹(ℝ)`. -/
theorem integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_self
    (w : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, cutoffXPhi x * h1DerivL w x * h1ValueL w x =
      -(1 / 2 : ℝ) * ∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL w x) ^ 2 := by
  have h := integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_pair w w
  have hlhs : (∫ x : ℝ, cutoffXPhi x *
      (h1DerivL w x * h1ValueL w x + h1ValueL w x * h1DerivL w x)) =
      2 * ∫ x : ℝ, cutoffXPhi x * h1DerivL w x * h1ValueL w x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hrhs : (∫ x : ℝ, deriv cutoffXPhi x * h1ValueL w x * h1ValueL w x) =
      ∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL w x) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  linarith

/-- Second-derivative integration by parts
`∫ x, cutoffXPhi x * u_{xx} * u_x = -(1/2) ∫ x, (cutoffXPhi)' u_x²` for `u ∈ H²(ℝ)`. -/
theorem integral_cutoffXPhi_mul_h2DerivL_mul_h2SecondDerivL
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∫ x : ℝ, cutoffXPhi x * h2SecondDerivL u x * h2DerivL u x =
      -(1 / 2 : ℝ) * ∫ x : ℝ, deriv cutoffXPhi x * (h2DerivL u x) ^ 2 := by
  have h := integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_self (h2DerivToH1L u)
  have hlhs : (∫ x : ℝ, cutoffXPhi x * h1DerivL (h2DerivToH1L u) x * h1ValueL (h2DerivToH1L u) x) =
      ∫ x : ℝ, cutoffXPhi x * h2SecondDerivL u x * h2DerivL u x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [h1DerivL_h2DerivToH1L, h1ValueL_h2DerivToH1L]
  have hrhs : (∫ x : ℝ, deriv cutoffXPhi x * (h1ValueL (h2DerivToH1L u) x) ^ 2) =
      ∫ x : ℝ, deriv cutoffXPhi x * (h2DerivL u x) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [h1ValueL_h2DerivToH1L]
  linarith

local instance instFactOneLeTwoNatMI : Fact (1 ≤ (((2 : ℕ) : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeTwoNNMI : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Weighted potential integration by parts against `x φ(x)` for compactly supported `u ∈ H²(ℝ)`. -/
theorem integral_cutoffXPhi_mul_potential_mul_h2ValueL_mul_h2DerivL
    {V : ℝ → ℝ} (hV : IsMonotonePotential V) {L : ℝ} (hL : 0 ≤ L)
    {u : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hsupp : ∀ᵐ x ∂(volume : Measure ℝ), L < |x| → h2ValueL u x = 0) :
    ∫ x : ℝ, cutoffXPhi x * V x * h2ValueL u x * h2DerivL u x =
      -(1 / 2 : ℝ) * ∫ x : ℝ, (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
        (h2ValueL u x) ^ 2 := by
  let η : ℝ → ℝ := fun x ↦ Real.smoothTransition (x + L + 1) - Real.smoothTransition (x - L)
  have hη_cd : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hη_supp : ∀ x : ℝ, L + 1 < |x| → η x = 0 := fun x hx ↦ by
    dsimp [η]
    rcases lt_abs.mp hx with hgt | hlt
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  have hη_one : ∀ x : ℝ, |x| ≤ L → η x = 1 := fun x hx ↦ by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    dsimp [η]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  let Vc : ℝ → ℝ := fun x ↦ η x * V x
  have hVc_cd : ContDiff ℝ 1 Vc :=
    (hη_cd.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mul hV.contDiff
  have hVc_supp : HasCompactSupport Vc := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L + 1)) (b := L + 1)) fun x hx ↦ ?_
    by_contra hnot
    have hgt : L + 1 < |x| := by
      rcases not_and_or.mp hnot with h1 | h2
      · exact lt_abs.mpr (Or.inr (by linarith [not_le.mp h1]))
      · exact lt_abs.mpr (Or.inl (by linarith [not_le.mp h2]))
    apply hx; dsimp [Vc]; rw [hη_supp x hgt, zero_mul]
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
    (hV.contDiff.continuous_deriv le_rfl).continuousOn
  have hgrad_supp : HasCompactSupport (_root_.gradient Vc) := by
    have heq : _root_.gradient Vc = deriv Vc := funext fun _ ↦ gradient_eq_deriv'
    rw [heq]; exact hVc_supp.deriv
  obtain ⟨U_Vc, hU_val, hU_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2)
    hVc_cd.contDiffOn
    (hVc_cd.continuous.memLp_of_hasCompactSupport hVc_supp)
    ((InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp
      (hVc_cd.continuous_fderiv one_ne_zero) |>.memLp_of_hasCompactSupport hgrad_supp)
  have hp1 : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp
  let w : W1p (volume : Measure ℝ) ⊤ 2 := W1p.mul hp1 U_Vc (h2ToH1L u)
  have hne_L : ∀ᵐ x ∂(volume : Measure ℝ), |x| ≠ L := by
    rw [ae_iff]
    simp only [ne_eq, Classical.not_not]
    have hsub : {x : ℝ | |x| = L} ⊆ ({L, -L} : Set ℝ) := fun x hx ↦ by
      change |x| = L at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; linarith
      · right; linarith
    exact measure_mono_null hsub ((Set.toFinite ({L, -L} : Set ℝ)).countable.measure_zero volume)
  have hw_val : h1ValueL w =ᵐ[volume] fun x ↦ V x * h2ValueL u x := by
    have hm1 := W1p.value_ae_eq_morreyRepresentative U_Vc hp1
    have hm2 := W1p.value_ae_eq_morreyRepresentative (h2ToH1L u) hp1
    have hu_vc := hU_val.filter_mono (ae_mono restrict_top_volume_mi.ge)
    filter_upwards [W1p.value_mul_ae hp1 U_Vc (h2ToH1L u), hm1, hm2, hu_vc, hsupp]
      with x hmul hr1 hr2 huvc hux
    rw [coeFn_h1ValueL w x]
    refine hmul.trans ?_
    have hv1 : W1p.morreyRepresentative U_Vc hp1 x = Vc x := hr1.symm.trans huvc
    have hv2 : W1p.morreyRepresentative (h2ToH1L u) hp1 x = h2ValueL u x :=
      hr2.symm.trans ((coeFn_h1ValueL (h2ToH1L u) x).symm.trans (by rw [h2ValueL_apply]))
    rw [hv1, hv2]
    rcases le_or_gt |x| L with hle | hgt
    · dsimp [Vc]; rw [hη_one x hle, one_mul]
    · rw [hux hgt, mul_zero, mul_zero]
  have hw_der : h1DerivL w =ᵐ[volume] fun x ↦ V x * h2DerivL u x + deriv V x * h2ValueL u x := by
    have hm1 := W1p.value_ae_eq_morreyRepresentative U_Vc hp1
    have hm2 := W1p.value_ae_eq_morreyRepresentative (h2ToH1L u) hp1
    have hu_vc := hU_val.filter_mono (ae_mono restrict_top_volume_mi.ge)
    have hg_vc := hU_grad.filter_mono (ae_mono restrict_top_volume_mi.ge)
    have hux_supp : ∀ᵐ x ∂(volume : Measure ℝ), L < |x| → h2DerivL u x = 0 := by
      have hopen : IsOpen {y : ℝ | L < |y|} := isOpen_lt continuous_const continuous_abs
      have hu0 : ∀ y : ℝ, L < |y| → h1ToBCFL (h2ToH1L u) y = 0 :=
        (ae_h1ValueL_eq_zero_on_open_iff hopen (h2ToH1L u)).mp
          (hsupp.mono fun _ hy hmem ↦ by rw [← h2ValueL_apply]; exact hy hmem)
      filter_upwards [ae_h1DerivL_eq_zero_of_forall_h1ToBCFL_eq_zero hu0] with x hx hgt
      rw [h2DerivL_apply]; exact hx hgt
    filter_upwards [W1p.gradient_mul_ae hp1 U_Vc (h2ToH1L u), hm1, hm2, hu_vc, hg_vc,
      hsupp, hux_supp, hne_L] with x hmul hr1 hr2 huvc hgvc hux hux' hxne
    rw [coeFn_h1DerivL w x]
    refine hmul.trans ?_
    have hv1 : W1p.morreyRepresentative U_Vc hp1 x = Vc x := hr1.symm.trans huvc
    have hv2 : W1p.morreyRepresentative (h2ToH1L u) hp1 x = h2ValueL u x :=
      hr2.symm.trans ((coeFn_h1ValueL (h2ToH1L u) x).symm.trans (by rw [h2ValueL_apply]))
    have hg1 : W1p.gradient U_Vc x = deriv Vc x := hgvc.trans gradient_eq_deriv'
    have hg2 : W1p.gradient (h2ToH1L u) x = h2DerivL u x :=
      (coeFn_h1DerivL (h2ToH1L u) x).symm.trans (by rw [h2DerivL_apply])
    refine (congrArg₂ (· + ·) (congrArg₂ (· • ·) hv1 hg2) (congrArg₂ (· • ·) hv2 hg1)).trans ?_
    rw [smul_eq_mul, smul_eq_mul]
    rcases le_or_gt |x| L with hle | hgt
    · have hlt : |x| < L := lt_of_le_of_ne hle hxne
      have hev : Vc =ᶠ[𝓝 x] V := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy
        dsimp [Vc]; rw [hη_one y hy.le, one_mul]
      rw [hev.deriv_eq]; dsimp [Vc]; rw [hη_one x hle, one_mul]; ring
    · rw [hux hgt, hux' hgt]; ring
  have hpair := integral_cutoffXPhi_mul_h1ValueL_mul_h1DerivL_pair (h2ToH1L u) w
  have hlhs : (∫ x : ℝ, cutoffXPhi x *
      (h1DerivL (h2ToH1L u) x * h1ValueL w x + h1ValueL (h2ToH1L u) x * h1DerivL w x)) =
      2 * (∫ x : ℝ, cutoffXPhi x * V x * h2ValueL u x * h2DerivL u x) +
        (∫ x : ℝ, cutoffXPhi x * deriv V x * (h2ValueL u x) ^ 2) := by
    have hint_a : Integrable (fun x : ℝ ↦ cutoffXPhi x * V x * h2ValueL u x * h2DerivL u x)
        volume := by
      refine (((Lp.memLp (h2ValueL u)).integrable_mul
        (Lp.memLp (h2DerivL u))).norm.const_mul ‖potentialBCF V hV‖).mono'
        (((continuous_cutoffXPhi.aestronglyMeasurable.mul hV.continuous.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, mul_assoc, mul_assoc, abs_mul, abs_mul,
        abs_of_nonneg (hV.nonneg x), ← mul_assoc]
      have hV_bd : V x ≤ ‖potentialBCF V hV‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hV.nonneg x)] using
          BoundedContinuousFunction.norm_coe_le_norm (potentialBCF V hV) x
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (hV.nonneg x) (abs_cutoffXPhi_le_one x)).trans hV_bd)
        (abs_nonneg _)
    have hint_b : Integrable (fun x : ℝ ↦ cutoffXPhi x * deriv V x * (h2ValueL u x) ^ 2)
        volume := by
      refine ((Lp.memLp (h2ValueL u)).integrable_sq.const_mul C₂).mono'
        (((continuous_cutoffXPhi.aestronglyMeasurable.mul
          (hV.contDiff.continuous_deriv le_rfl).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable _).pow 2))) ?_
      filter_upwards [hsupp] with x hux
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq]
      rcases le_or_gt |x| L with hle | hgt
      · obtain ⟨hl, hu⟩ := abs_le.mp hle
        have hd_bd : |deriv V x| ≤ C₂ := Real.norm_eq_abs (deriv V x) ▸ hC₂ x ⟨hl, hu⟩
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)).trans hd_bd)
          (sq_nonneg _)
      · rw [hux hgt, sq, mul_zero, mul_zero, mul_zero]
    have hrew : (∫ x : ℝ, cutoffXPhi x *
        (h1DerivL (h2ToH1L u) x * h1ValueL w x + h1ValueL (h2ToH1L u) x * h1DerivL w x)) =
        ∫ x : ℝ, (2 * (cutoffXPhi x * V x * h2ValueL u x * h2DerivL u x) +
          cutoffXPhi x * deriv V x * (h2ValueL u x) ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hw_val, hw_der] with x hv hd
      rw [hv, hd, h2DerivL_apply, h2ValueL_apply]; ring
    rw [hrew, integral_add (hint_a.const_mul 2) hint_b, integral_const_mul]
  have hrhs : (∫ x : ℝ, deriv cutoffXPhi x * h1ValueL (h2ToH1L u) x * h1ValueL w x) =
      ∫ x : ℝ, deriv cutoffXPhi x * V x * (h2ValueL u x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hw_val] with x hv
    rw [hv, h2ValueL_apply]; ring
  have hcomb : (∫ x : ℝ, (deriv cutoffXPhi x * V x + cutoffXPhi x * deriv V x) *
      (h2ValueL u x) ^ 2) =
      (∫ x : ℝ, deriv cutoffXPhi x * V x * (h2ValueL u x) ^ 2) +
        (∫ x : ℝ, cutoffXPhi x * deriv V x * (h2ValueL u x) ^ 2) := by
    have hint_c : Integrable (fun x : ℝ ↦ deriv cutoffXPhi x * V x * (h2ValueL u x) ^ 2)
        volume := by
      refine ((integrable_potential_mul_sq hV (h2ValueL u)).norm).mono'
        ((((Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ (deriv_cutoffXPhi_eq x).symm) |>.mul
          hV.continuous.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable _).pow 2)))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul,
        abs_of_nonneg (deriv_cutoffXPhi_nonneg x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (deriv_cutoffXPhi_le_one x)
    have hint_b2 : Integrable (fun x : ℝ ↦ cutoffXPhi x * deriv V x * (h2ValueL u x) ^ 2)
        volume := by
      refine ((Lp.memLp (h2ValueL u)).integrable_sq.const_mul C₂).mono'
        (((continuous_cutoffXPhi.aestronglyMeasurable.mul
          (hV.contDiff.continuous_deriv le_rfl).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable _).pow 2))) ?_
      filter_upwards [hsupp] with x hux
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq]
      rcases le_or_gt |x| L with hle | hgt
      · obtain ⟨hl, hu⟩ := abs_le.mp hle
        have hd_bd : |deriv V x| ≤ C₂ := Real.norm_eq_abs (deriv V x) ▸ hC₂ x ⟨hl, hu⟩
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffXPhi_le_one x)).trans hd_bd)
          (sq_nonneg _)
      · rw [hux hgt, sq, mul_zero, mul_zero, mul_zero]
    rw [← integral_add hint_c hint_b2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  linarith

end Papers.arxiv_2305_12666

end
