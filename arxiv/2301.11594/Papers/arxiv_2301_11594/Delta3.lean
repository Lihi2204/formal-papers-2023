/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.Delta2AndNabla2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The $\Delta_3$-Condition for Weight Sequences

Formalization of Section 7.4 (`\label{Delta3section}`, lines 1644–1831) of Gerhard Schindl,
*On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`).

The abstract $\Delta_3$ properties and `Lemma \ref{Delta3equiv}` are formalized in
`Papers.arxiv_2301_11594.GrowthConditions`; this file establishes the weight-sequence
characterizations, convolution closure, the $M^{q,n}$ counterexample separating
$\Delta_2 \wedge \nabla_2$ from $\Delta_3$, the $N$-function characterization via $M^G$, and the
quotient-growth implications for $\Sigma_M \circ \exp$.

## Main declarations

* **Integral weight transform**: `tildeOmega`, `tildeOmega_eq_integral_one`,
  `tildeOmega_eq_integral_zero`, `tildeOmega_weightConv`, `HasDelta3TildeOmega`.
* **Weight-sequence characterization** (`Theorem \ref{Delta3equivforM}`): `delta3_charact_tfae`.
* **Convolution closure** (`Corollary \ref{nabla2notDelta3cor0}`):
  `satisfiesDelta3Cond_weightConv`.
* **Separation of $\Delta_2 \wedge \nabla_2$ from $\Delta_3$**
  (`Corollary \ref{nabla2notDelta3cor}`): `tildeOmega_qPowSeq_bounds`,
  `not_satisfiesDelta3Cond_assocNFunction_qPowSeq`,
  `exists_isNFunction_delta2_nabla2_not_delta3`.
* **$N$-function characterization via $M^G$** (`Corollary \ref{nabla2notDelta3cor1}`):
  `SatisfiesDelta3Cond.of_orliczEquiv`, `delta3_assocWeightSeq_tfae`.
* **Quotient-sequence implications** (unlabelled Lemma, lines 1813–1830):
  `satisfiesDelta3Cond_quotCount_exp_of_weightQuot_ceil_succ`,
  `weightQuot_ceil_of_satisfiesDelta3Cond_quotCount_exp`,
  `delta3_quotCount_exp_weightQuot_chain`.

## Source correspondence

* `Theorem \ref{Delta3equivforM}`, `\eqref{Delta3equivforMequ1}`, `\eqref{Delta3equivforMequ2}`
  (lines 1701–1757): `tildeOmega`, `tildeOmega_eq_integral_one`, `tildeOmega_eq_integral_zero`,
  `HasDelta3TildeOmega`, `delta3_charact_tfae`.
* `Corollary \ref{nabla2notDelta3cor0}` (lines 1761–1766): `satisfiesDelta3Cond_weightConv`.
* `Corollary \ref{nabla2notDelta3cor}` (lines 1768–1790): `tildeOmega_qPowSeq_bounds`,
  `not_satisfiesDelta3Cond_assocNFunction_qPowSeq`,
  `exists_isNFunction_delta2_nabla2_not_delta3`.
* `Corollary \ref{nabla2notDelta3cor1}` (lines 1794–1809): `delta3_assocWeightSeq_tfae`.
* Unlabelled Lemma (lines 1813–1830):
  `satisfiesDelta3Cond_quotCount_exp_of_weightQuot_ceil_succ`,
  `weightQuot_ceil_of_satisfiesDelta3Cond_quotCount_exp`,
  `delta3_quotCount_exp_weightQuot_chain`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology intervalIntegral
open Ultradifferentiable (assocWeight weightQuot quotCount)

namespace Papers.arxiv_2301_11594

public noncomputable section

/-! ### Preservation of $\Delta_3$ under multiplicative equivalence -/

section Delta3Equiv

/-- `SatisfiesDelta3Cond` is preserved under multiplicative equivalence `OrliczEquiv` for
nonnegative functions on `[0, ∞)`. -/
theorem SatisfiesDelta3Cond.of_orliczEquiv {F G : ℝ → ℝ} (hnnF : ∀ t ≥ (0 : ℝ), 0 ≤ F t)
    (heq : OrliczEquiv F G) (hΔ : SatisfiesDelta3Cond F) : SatisfiesDelta3Cond G := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
  obtain ⟨t₁, ht₁, K₁, hK₁, hGF⟩ := heq.1
  obtain ⟨t₂, ht₂, K₂, hK₂, hFG⟩ := heq.2
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hK₁pos : 0 < K₁ := zero_lt_one.trans_le hK₁
  have hK₂pos : 0 < K₂ := zero_lt_one.trans_le hK₂
  let T : ℝ := max (max t₀ t₁) (max t₂ (K₁ * K₂))
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀ ((le_max_left t₀ t₁).trans (le_max_left _ _))
  refine satisfiesDelta3Cond_iff.mpr ⟨k ^ 2, one_lt_pow₀ hk two_ne_zero, T, hT_pos, fun t ht ↦ ?_⟩
  have ht_t0 : t₀ ≤ t := ((le_max_left t₀ t₁).trans (le_max_left _ _)).trans ht
  have ht_t1 : t₁ ≤ t := ((le_max_right t₀ t₁).trans (le_max_left _ _)).trans ht
  have ht_t2 : t₂ ≤ t := ((le_max_left t₂ _).trans (le_max_right _ _)).trans ht
  have ht_K : K₁ * K₂ ≤ t := ((le_max_right t₂ _).trans (le_max_right _ _)).trans ht
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hkt_ge : t ≤ k * t := le_mul_of_one_le_left ht_pos.le hk.le
  have hksq_ge : t ≤ k ^ 2 * t := le_mul_of_one_le_left ht_pos.le (one_le_pow₀ hk.le)
  have hstep : K₂ * (t * G t) ≤ K₂ * G (k ^ 2 * t) := calc
    K₂ * (t * G t) ≤ K₂ * (t * (K₁ * F t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hGF t ht_t1) ht_pos.le) hK₂pos.le
    _ = K₁ * K₂ * (t * F t) := by ring
    _ ≤ K₁ * K₂ * F (k * t) :=
      mul_le_mul_of_nonneg_left (hle t ht_t0) (mul_nonneg hK₁pos.le hK₂pos.le)
    _ ≤ k * t * F (k * t) :=
      mul_le_mul_of_nonneg_right (ht_K.trans hkt_ge) (hnnF (k * t) (mul_nonneg hk0.le ht_pos.le))
    _ ≤ F (k * (k * t)) := hle (k * t) (ht_t0.trans hkt_ge)
    _ = F (k ^ 2 * t) := by ring_nf
    _ ≤ K₂ * G (k ^ 2 * t) := hFG (k ^ 2 * t) (ht_t2.trans hksq_ge)
  exact le_of_mul_le_mul_left hstep hK₂pos

end Delta3Equiv

/-! ### The integral weight transform $\widetilde{\omega}_M$ -/

section TildeOmega

/-- The integral transform `\widetilde{\omega}_M` of the associated weight function (`Theorem
\ref{Delta3equivforM}`): `0` for `|t| < 1` and `integralFun (phiAssocWeight M) (Real.log |t|)`
for `|t| ≥ 1`. -/
def tildeOmega (M : ℕ → ℝ) (t : ℝ) : ℝ :=
  if |t| < 1 then 0 else integralFun (phiAssocWeight M) (Real.log |t|)

theorem tildeOmega_def (M : ℕ → ℝ) :
    tildeOmega M = fun t ↦ if |t| < 1 then 0 else integralFun (phiAssocWeight M) (Real.log |t|) :=
  by rfl

theorem tildeOmega_apply (M : ℕ → ℝ) (t : ℝ) :
    tildeOmega M t = if |t| < 1 then 0 else integralFun (phiAssocWeight M) (Real.log |t|) := by rfl

@[simp, grind =]
theorem tildeOmega_neg (M : ℕ → ℝ) (t : ℝ) : tildeOmega M (-t) = tildeOmega M t := by
  simp only [tildeOmega_apply, abs_neg]

@[simp, grind =]
theorem tildeOmega_abs (M : ℕ → ℝ) (t : ℝ) : tildeOmega M |t| = tildeOmega M t := by
  simp only [tildeOmega_apply, abs_abs]

/-- `tildeOmega M t = 0` whenever `|t| < 1`. -/
theorem tildeOmega_of_abs_lt_one (M : ℕ → ℝ) {t : ℝ} (ht : |t| < 1) : tildeOmega M t = 0 := by
  simp [tildeOmega_apply, ht]

/-- `tildeOmega M t = integralFun (phiAssocWeight M) (Real.log t)` for `t ≥ 1`. -/
theorem tildeOmega_of_one_le (M : ℕ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    tildeOmega M t = integralFun (phiAssocWeight M) (Real.log t) := by
  have habs : |t| = t := abs_of_nonneg (zero_le_one.trans ht)
  rw [tildeOmega_apply, habs, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le_of_gt h)]

/-- For `t ≥ 0`, `tildeOmega M (Real.exp t) = integralFun (phiAssocWeight M) t`. -/
theorem tildeOmega_exp_of_nonneg (M : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tildeOmega M (Real.exp t) = integralFun (phiAssocWeight M) t := by
  rw [tildeOmega_of_one_le M (Real.one_le_exp ht), Real.log_exp]

/-- First integral representation in `\eqref{Delta3equivforMequ2}`:
`tildeOmega M s = ∫ u in 1..|s|, assocWeight M u / u` for all `s : ℝ`. -/
theorem tildeOmega_eq_integral_one {M : ℕ → ℝ} (hM : IsLCWeight M) (s : ℝ) :
    tildeOmega M s = ∫ u in (1 : ℝ)..|s|, assocWeight M u / u := by
  rcases lt_or_ge |s| 1 with hs1 | hs1
  · rw [tildeOmega_of_abs_lt_one M hs1, integral_symm]
    have hzero : ∫ u in |s|..(1 : ℝ), assocWeight M u / u = 0 := by
      simpa using integral_congr_uIoo (μ := volume) (a := |s|) (b := (1 : ℝ))
        (f := fun u : ℝ ↦ assocWeight M u / u) (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
          rw [Set.uIoo_of_le hs1.le] at hu
          dsimp only
          rw [assocWeight_eq_zero_of_le_one hM.1 ((abs_nonneg s).trans hu.1.le) hu.2.le, zero_div]
    rw [hzero, neg_zero]
  · rw [← tildeOmega_abs M s, tildeOmega_of_one_le M hs1,
      integralFun_of_nonneg _ (Real.log_nonneg hs1)]
    have hs_pos : 0 < |s| := zero_lt_one.trans_le hs1
    have hlog_nn : 0 ≤ Real.log |s| := Real.log_nonneg hs1
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.log |s|), HasDerivAt Real.exp (Real.exp x) x :=
      fun x _ ↦ Real.hasDerivAt_exp x
    have hcont_g : ContinuousOn (fun u : ℝ ↦ assocWeight M u / u)
        (Real.exp '' Set.uIcc (0 : ℝ) (Real.log |s|)) := by
      have hsub : Real.exp '' Set.uIcc (0 : ℝ) (Real.log |s|) ⊆ Set.Ici (1 : ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        rw [Set.uIcc_of_le hlog_nn] at hx
        exact Real.one_le_exp hx.1
      refine ((assocWeight_continuousOn hM).mono (fun u hu ↦
        zero_le_one.trans (hsub hu))).div continuousOn_id fun u hu ↦
        (zero_lt_one.trans_le (hsub hu)).ne'
    have hsub := integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
      (g := fun u : ℝ ↦ assocWeight M u / u) hderiv Real.continuous_exp.continuousOn hcont_g
    rw [Real.exp_zero, Real.exp_log hs_pos] at hsub
    rw [← hsub]
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hlog_nn] at hx
    dsimp only [Function.comp_def]
    rw [phiAssocWeight_of_nonneg M hx.1, div_mul_cancel₀ _ (Real.exp_pos x).ne']

/-- Second integral representation in `\eqref{Delta3equivforMequ2}`:
`tildeOmega M s = ∫ u in 0..|s|, assocWeight M u / u` for all `s : ℝ`. -/
theorem tildeOmega_eq_integral_zero {M : ℕ → ℝ} (hM : IsLCWeight M) (s : ℝ) :
    tildeOmega M s = ∫ u in (0 : ℝ)..|s|, assocWeight M u / u := by
  rcases lt_or_ge |s| 1 with hs1 | hs1
  · rw [tildeOmega_of_abs_lt_one M hs1]
    symm
    simpa using integral_congr_uIoo (μ := volume) (a := (0 : ℝ)) (b := |s|)
      (f := fun u : ℝ ↦ assocWeight M u / u) (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [Set.uIoo_of_le (abs_nonneg s)] at hu
        dsimp only
        rw [assocWeight_eq_zero_of_le_one hM.1 hu.1.le (hu.2.le.trans hs1.le), zero_div]
  · rw [tildeOmega_eq_integral_one hM s]
    have hi01 : IntervalIntegrable (fun u : ℝ ↦ assocWeight M u / u) volume 0 1 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun u hu ↦ by
        rw [Set.uIoo_of_le zero_le_one] at hu
        dsimp only
        rw [assocWeight_eq_zero_of_le_one hM.1 hu.1.le hu.2.le, zero_div]
    have hzero01 : ∫ u in (0 : ℝ)..(1 : ℝ), assocWeight M u / u = 0 := by
      simpa using integral_congr_uIoo (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun u : ℝ ↦ assocWeight M u / u) (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
          rw [Set.uIoo_of_le zero_le_one] at hu
          dsimp only
          rw [assocWeight_eq_zero_of_le_one hM.1 hu.1.le hu.2.le, zero_div]
    have hcont1s : ContinuousOn (fun u : ℝ ↦ assocWeight M u / u) (Set.Icc (1 : ℝ) |s|) :=
      ((assocWeight_continuousOn hM).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr zero_le_one))).div
        continuousOn_id fun _ (hu : _ ∈ Set.Icc (1 : ℝ) |s|) ↦ (zero_lt_one.trans_le hu.1).ne'
    have hi1s : IntervalIntegrable (fun u : ℝ ↦ assocWeight M u / u) volume 1 |s| :=
      hcont1s.intervalIntegrable_of_Icc hs1
    rw [← integral_add_adjacent_intervals hi01 hi1s, hzero01, zero_add]

/-- Additivity of `tildeOmega` under weight convolution:
`tildeOmega (weightConv M L) s = tildeOmega M s + tildeOmega L s`. -/
theorem tildeOmega_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) (s : ℝ) :
    tildeOmega (weightConv M L) s = tildeOmega M s + tildeOmega L s := by
  rcases lt_or_ge |s| 1 with hs1 | hs1
  · rw [tildeOmega_of_abs_lt_one _ hs1, tildeOmega_of_abs_lt_one M hs1,
      tildeOmega_of_abs_lt_one L hs1, add_zero]
  · rw [← tildeOmega_abs _ s, ← tildeOmega_abs M s, ← tildeOmega_abs L s,
      tildeOmega_of_one_le _ hs1, tildeOmega_of_one_le M hs1, tildeOmega_of_one_le L hs1,
      integralFun_of_nonneg _ (Real.log_nonneg hs1),
      integralFun_of_nonneg _ (Real.log_nonneg hs1),
      integralFun_of_nonneg _ (Real.log_nonneg hs1)]
    have hiM : IntervalIntegrable (phiAssocWeight M) volume 0 (Real.log |s|) :=
      (phiAssocWeight_continuous hM).intervalIntegrable _ _
    have hiL : IntervalIntegrable (phiAssocWeight L) volume 0 (Real.log |s|) :=
      (phiAssocWeight_continuous hL).intervalIntegrable _ _
    rw [← integral_add hiM hiL]
    refine integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (Real.log_nonneg hs1)] at hu
    rw [phiAssocWeight_of_nonneg _ hu.1, phiAssocWeight_of_nonneg M hu.1,
      phiAssocWeight_of_nonneg L hu.1, assocWeight_weightConv hM hL (Real.exp_pos u).le]

/-- Weight-function $\Delta_3$ condition (`\eqref{Delta3equivforMequ1}`):
`∃ k > 1, ∃ s₀ > 1, ∀ s ≥ s₀, ω_M s ≤ tildeOmega M (s ^ 2) ≤ ω_M (s ^ k)`. -/
def HasDelta3TildeOmega (M : ℕ → ℝ) : Prop :=
  ∃ k > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀,
    assocWeight M s ≤ tildeOmega M (s ^ 2) ∧ tildeOmega M (s ^ 2) ≤ assocWeight M (s ^ k)

theorem hasDelta3TildeOmega_def (M : ℕ → ℝ) :
    HasDelta3TildeOmega M =
      (∃ k > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀,
        assocWeight M s ≤ tildeOmega M (s ^ 2) ∧ tildeOmega M (s ^ 2) ≤ assocWeight M (s ^ k)) := by
  rfl

@[simp, grind =]
theorem hasDelta3TildeOmega_iff {M : ℕ → ℝ} :
    HasDelta3TildeOmega M ↔
      ∃ k > (1 : ℝ), ∃ s₀ > (1 : ℝ), ∀ s ≥ s₀,
        assocWeight M s ≤ tildeOmega M (s ^ 2) ∧ tildeOmega M (s ^ 2) ≤ assocWeight M (s ^ k) := by
  rfl

end TildeOmega

/-! ### Characterization of $\Delta_3$ for weight sequences (`Theorem \ref{Delta3equivforM}`) -/

section Delta3WeightSeq

private lemma self_le_integralFun_two_mul {g : ℝ → ℝ} (hmono : MonotoneOn g (Ici 0))
    (hnn : ∀ s ≥ (0 : ℝ), 0 ≤ g s) {t : ℝ} (ht : 1 ≤ t) :
    g t ≤ integralFun g (2 * t) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [integralFun_of_nonneg g (by linarith)]
  have hint1 : IntervalIntegrable g volume 0 t :=
    (hmono.mono fun x hx ↦ by rw [Set.uIcc_of_le ht0] at hx; exact hx.1).intervalIntegrable
  have hint2 : IntervalIntegrable g volume t (2 * t) :=
    (hmono.mono fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith : t ≤ 2 * t)] at hx; exact ht0.trans hx.1).intervalIntegrable
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, g s := integral_nonneg ht0 fun s hs ↦ hnn s hs.1
  have h2 : t * g t ≤ ∫ s in t..(2 * t), g s := by
    have hconst : t * g t = ∫ _ in t..(2 * t), g t := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    exact integral_mono_on (by linarith) intervalIntegrable_const hint2 fun s hs ↦
      hmono ht0 (ht0.trans hs.1) hs.1
  have h3 : g t ≤ t * g t := le_mul_of_one_le_left (hnn t ht0) ht
  linarith

private lemma integralFun_orliczEquivC_of_add_bounds {F₁ F₂ : ℝ → ℝ}
    (hcont₁ : Continuous F₁) (hcont₂ : Continuous F₂)
    (hmono₂ : MonotoneOn F₂ (Ici 0)) (hnn₂ : ∀ s ≥ (0 : ℝ), 0 ≤ F₂ s)
    (hdiv₂ : Tendsto (fun t ↦ F₂ t / t) atTop atTop)
    (hdbl₂ : ∀ u ≥ (0 : ℝ), 2 * F₂ u ≤ F₂ (2 * u))
    {C D : ℝ} (hD : 0 ≤ D)
    (h12 : ∀ s ≥ (0 : ℝ), F₂ s ≤ F₁ s + C) (h21 : ∀ s ≥ (0 : ℝ), F₁ s ≤ F₂ s + D)
    (heq : OrliczEquivC (integralFun F₁) F₁) :
    OrliczEquivC (integralFun F₂) F₂ := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := heq.1
  have hdiv_k : Tendsto (fun t ↦ F₂ (k * t) / t) atTop atTop := by
    refine ((hdiv₂.comp (tendsto_id.const_mul_atTop hk)).atTop_mul_const hk).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_def, id_eq]; field_simp [hk.ne', ht.ne']
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hdiv_k.eventually_ge_atTop (C + D))
  refine ⟨⟨2 * k, by positivity, max (max t₀ t₁) 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩,
    ⟨2, zero_lt_two, 1, zero_lt_one, fun t ht ↦ self_le_integralFun_two_mul hmono₂ hnn₂ ht⟩⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have h1 : integralFun F₂ t ≤ integralFun F₁ t + C * t := by
    rw [integralFun_of_nonneg _ ht0.le, integralFun_of_nonneg _ ht0.le]
    have hadd : (∫ s in (0 : ℝ)..t, F₁ s) + C * t = ∫ s in (0 : ℝ)..t, (F₁ s + C) := by
      rw [integral_add (hcont₁.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [hadd]
    exact integral_mono_on ht0.le (hcont₂.intervalIntegrable _ _)
      ((hcont₁.intervalIntegrable _ _).add intervalIntegrable_const) fun s hs ↦ h12 s hs.1
  have h2 := hle t (((le_max_left t₀ t₁).trans (le_max_left _ _)).trans ht)
  have h3 := h21 (k * t) (mul_nonneg hk.le ht0.le)
  have h4 := (le_div_iff₀ ht0).mp (ht₁ t (((le_max_right t₀ t₁).trans (le_max_left _ _)).trans ht))
  have h5 := hdbl₂ (k * t) (mul_nonneg hk.le ht0.le)
  rw [← mul_assoc] at h5
  nlinarith

private lemma integralFun_assocNFunction_equiv_iff_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    OrliczEquivC (integralFun (assocNFunction M)) (assocNFunction M) ↔
      OrliczEquivC (integralFun (phiAssocWeight M)) (phiAssocWeight M) := by
  have hFM := assocNFunction_isNFunction hM
  obtain ⟨C, hC1, D, hD1, hCD⟩ := (assocNFunction_equiv_bounds hM).1
  have hdbl_phi : ∀ u ≥ (0 : ℝ), 2 * phiAssocWeight M u ≤ phiAssocWeight M (2 * u) := fun u hu ↦
    convexOn_mul_le_mul_of_one_le
      ((phiAssocWeight_convexOn_univ hM).subset (subset_univ _) (convex_Ici 0))
      (phiAssocWeight_zero hM.1) (by norm_num : (1 : ℝ) ≤ 2) hu
  have hdbl_FM : ∀ u ≥ (0 : ℝ), 2 * assocNFunction M u ≤ assocNFunction M (2 * u) := fun u hu ↦
    convexOn_mul_le_mul_of_one_le
      (hFM.convexOn.subset (subset_univ _) (convex_Ici 0)) hFM.map_zero
      (by norm_num : (1 : ℝ) ≤ 2) hu
  exact ⟨integralFun_orliczEquivC_of_add_bounds (C := C) hFM.continuous
      (phiAssocWeight_continuous hM) (phiAssocWeight_monotoneOn hM)
      (fun s _ ↦ phiAssocWeight_nonneg hM s) (phiAssocWeight_tendsto_div_atTop hM) hdbl_phi
      (zero_le_one.trans hD1) (fun s hs ↦ by linarith [(hCD s hs).1]) (fun s hs ↦ (hCD s hs).2),
    integralFun_orliczEquivC_of_add_bounds (C := D) (phiAssocWeight_continuous hM) hFM.continuous
      hFM.strictMonoOn_Ici.monotoneOn (fun s _ ↦ hFM.nonneg s) hFM.tendsto_div_atTop hdbl_FM
      (zero_le_one.trans hC1) (fun s hs ↦ (hCD s hs).2) (fun s hs ↦ by linarith [(hCD s hs).1])⟩

private lemma integralFun_phiAssocWeight_equiv_iff_hasDelta3TildeOmega {M : ℕ → ℝ}
    (hM : IsLCWeight M) :
    OrliczEquivC (integralFun (phiAssocWeight M)) (phiAssocWeight M) ↔ HasDelta3TildeOmega M := by
  constructor
  · intro heq
    obtain ⟨K, hK, t₀, ht₀, hle⟩ := heq.1
    let k : ℝ := max (2 * K) 2
    have hk : 1 < k := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    let s₀ : ℝ := Real.exp (max (t₀ / 2) 1)
    have hs₀ : 1 < s₀ := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    refine hasDelta3TildeOmega_iff.mpr ⟨k, hk, s₀, hs₀, fun s hs ↦ ?_⟩
    have hs_gt1 : 1 < s := lt_of_lt_of_le hs₀ hs
    have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
    have hlog_ge : max (t₀ / 2) 1 ≤ Real.log s := by
      have h := Real.log_le_log (Real.exp_pos _) hs
      rwa [Real.log_exp] at h
    have hlog1 : 1 ≤ Real.log s := (le_max_right _ _).trans hlog_ge
    have hlog0 : 0 ≤ Real.log s := zero_le_one.trans hlog1
    have htilde_eq : tildeOmega M (s ^ 2) = integralFun (phiAssocWeight M) (2 * Real.log s) := by
      rw [tildeOmega_of_one_le M (by nlinarith : 1 ≤ s ^ 2), Real.log_pow]; norm_num
    have hphi_eq : phiAssocWeight M (Real.log s) = assocWeight M s := by
      rw [phiAssocWeight_of_nonneg M hlog0, Real.exp_log hs_pos]
    rw [htilde_eq]
    refine ⟨?_, ?_⟩
    · rw [← hphi_eq]
      exact self_le_integralFun_two_mul (phiAssocWeight_monotoneOn hM)
        (fun u _ ↦ phiAssocWeight_nonneg hM u) hlog1
    · have h2log : t₀ ≤ 2 * Real.log s := by linarith [(le_max_left _ _).trans hlog_ge]
      have hstep : integralFun (phiAssocWeight M) (2 * Real.log s) ≤
          phiAssocWeight M (k * Real.log s) :=
        (hle (2 * Real.log s) h2log).trans (phiAssocWeight_monotoneOn hM
          (mul_nonneg hK.le (by linarith)) (mul_nonneg (zero_le_one.trans hk.le) hlog0)
          (by nlinarith [le_max_left (2 * K) 2]))
      refine hstep.trans_eq ?_
      rw [phiAssocWeight_of_nonneg M (mul_nonneg (zero_le_one.trans hk.le) hlog0),
        Real.rpow_def_of_pos hs_pos, mul_comm]
  · intro hΔ
    obtain ⟨k, hk, s₀, hs₀, hle⟩ := hasDelta3TildeOmega_iff.mp hΔ
    have hlog_pos : 0 < Real.log s₀ := Real.log_pos hs₀
    refine ⟨⟨k / 2, by linarith, 2 * Real.log s₀, by linarith, fun t ht ↦ ?_⟩,
      ⟨2, zero_lt_two, 1, zero_lt_one, fun t ht ↦
        self_le_integralFun_two_mul (phiAssocWeight_monotoneOn hM)
          (fun u _ ↦ phiAssocWeight_nonneg hM u) ht⟩⟩
    have ht_nn : 0 ≤ t := by linarith
    let s : ℝ := Real.exp (t / 2)
    have hs_ge : s₀ ≤ s := by
      rw [← Real.exp_log (zero_lt_one.trans hs₀)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hbound := (hle s hs_ge).2
    have hsq : s ^ 2 = Real.exp t := by
      dsimp only [s]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hpow : s ^ k = Real.exp (k / 2 * t) := by
      dsimp only [s]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    rw [hsq, hpow, tildeOmega_exp_of_nonneg M ht_nn,
      ← phiAssocWeight_of_nonneg M (by positivity : 0 ≤ k / 2 * t)] at hbound
    exact hbound

/-- **`Theorem \ref{Delta3equivforM}`**: seven-way characterization of the $\Delta_3$-condition
for a log-convex proper weight sequence `M`. -/
theorem delta3_charact_tfae {M : ℕ → ℝ} (hM : IsLCWeight M) :
    [SatisfiesDelta3Cond (assocNFunction M),
      SatisfiesDelta3Cond (phiAssocWeight M),
      SatisfiesDelta3Cond (fun t ↦ (quotCount M (Real.exp t) : ℝ)),
      SatisfiesDelta3Cond (nRightDeriv (assocNFunction M)),
      OrliczEquivC (integralFun (assocNFunction M)) (assocNFunction M),
      OrliczEquivC (integralFun (phiAssocWeight M)) (phiAssocWeight M),
      HasDelta3TildeOmega M].TFAE := by
  have hFM := assocNFunction_isNFunction hM
  have hN := IsNFunction.delta3_tfae hFM
  have hprinc_deriv : IsPrincipalPart (fun t ↦ (quotCount M (Real.exp t) : ℝ))
      (nRightDeriv (assocNFunction M)) := by
    obtain ⟨t₀, ht₀, heq⟩ := assocNFunction_rightDeriv_eq_quotCount hM
    exact (isPrincipalPart_iff).mpr ⟨t₀, ht₀, fun t ht ↦ (heq t ht).symm⟩
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM).symm,
      fun h ↦ h.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM)⟩
  tfae_have 1 ↔ 4 := hN.out 1 3
  tfae_have 3 ↔ 4 :=
    ⟨fun h ↦ h.of_isPrincipalPart hprinc_deriv,
      fun h ↦ h.of_isPrincipalPart hprinc_deriv.symm⟩
  tfae_have 1 ↔ 5 := hN.out 1 2
  tfae_have 5 ↔ 6 := integralFun_assocNFunction_equiv_iff_phiAssocWeight hM
  tfae_have 6 ↔ 7 := integralFun_phiAssocWeight_equiv_iff_hasDelta3TildeOmega hM
  tfae_finish

/-- **`Corollary \ref{nabla2notDelta3cor0}`**: if both `assocNFunction M` and `assocNFunction L`
satisfy the $\Delta_3$-condition, then so does `assocNFunction (weightConv M L)`. -/
theorem satisfiesDelta3Cond_weightConv {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L)
    (hΔM : SatisfiesDelta3Cond (assocNFunction M))
    (hΔL : SatisfiesDelta3Cond (assocNFunction L)) :
    SatisfiesDelta3Cond (assocNFunction (weightConv M L)) := by
  obtain ⟨kM, hkM, sM, hsM, hleM⟩ := hasDelta3TildeOmega_iff.mp
    (((delta3_charact_tfae hM).out 1 7).mp hΔM)
  obtain ⟨kL, hkL, sL, hsL, hleL⟩ := hasDelta3TildeOmega_iff.mp
    (((delta3_charact_tfae hL).out 1 7).mp hΔL)
  let k : ℝ := max kM kL
  have hk : 1 < k := lt_of_lt_of_le hkM (le_max_left _ _)
  let s₀ : ℝ := max sM sL
  have hs₀ : 1 < s₀ := lt_of_lt_of_le hsM (le_max_left _ _)
  refine ((delta3_charact_tfae (isLCWeight_weightConv hM hL)).out 7 1).mp
    (hasDelta3TildeOmega_iff.mpr ⟨k, hk, s₀, hs₀, fun s hs ↦ ?_⟩)
  have hs1 : 1 < s := lt_of_lt_of_le hs₀ hs
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs1).le
  have h1 := hleM s ((le_max_left sM sL).trans hs)
  have h2 := hleL s ((le_max_right sM sL).trans hs)
  have hmonoM : assocWeight M (s ^ kM) ≤ assocWeight M (s ^ k) :=
    hM.1.monotoneOn_assocWeight hM.2 (Real.rpow_pos_of_pos (zero_lt_one.trans hs1) kM)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hs1) k)
      (Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_left kM kL))
  have hmonoL : assocWeight L (s ^ kL) ≤ assocWeight L (s ^ k) :=
    hL.1.monotoneOn_assocWeight hL.2 (Real.rpow_pos_of_pos (zero_lt_one.trans hs1) kL)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hs1) k)
      (Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_right kM kL))
  rw [assocWeight_weightConv hM hL hs0, tildeOmega_weightConv hM hL (s ^ 2),
    assocWeight_weightConv hM hL (Real.rpow_nonneg hs0 k)]
  exact ⟨by linarith, by linarith⟩

end Delta3WeightSeq

/-! ### Separation of $\Delta_2 \wedge \nabla_2$ from $\Delta_3$
(`Corollary \ref{nabla2notDelta3cor}`) -/

section CounterexampleQPowSeq

/-- Two-sided logarithmic-power bounds on `tildeOmega (qPowSeq q n)` for `q > 1` and `n > 1`,
with dual exponent `s = n / (n - 1)` (proof of `Corollary \ref{nabla2notDelta3cor}`). -/
theorem tildeOmega_qPowSeq_bounds {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    let s : ℝ := n / (n - 1)
    ∃ D ≥ (1 : ℝ), ∀ x ≥ (1 : ℝ),
      D⁻¹ * ((Real.log x) ^ (s + 1) / (s + 1)) - D * Real.log x ≤
          tildeOmega (qPowSeq q n) x ∧
        tildeOmega (qPowSeq q n) x ≤
          D * ((Real.log x) ^ (s + 1) / (s + 1)) := by
  intro s
  have hLC := isLCWeight_qPowSeq hq hn
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hs_gt1 : 1 < s := (one_lt_div hn1).mpr (by linarith)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  obtain ⟨D, hD1, hD⟩ := assocWeight_qPowSeq_asymp hq hn
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  refine ⟨D, hD1, fun x hx ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [tildeOmega_of_one_le _ hx, integralFun_of_nonneg _ hlog_nn]
  have hint_pow : IntervalIntegrable (fun r : ℝ ↦ r ^ s) volume 0 (Real.log x) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs_pos.le).intervalIntegrable_of_Icc
      hlog_nn
  have hval_pow : ∫ r in (0 : ℝ)..Real.log x, r ^ s = (Real.log x) ^ (s + 1) / (s + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < s)), Real.zero_rpow (by linarith), sub_zero]
  have hpower : ∀ r ≥ (0 : ℝ), powerLogWeight s (Real.exp r) = r ^ s := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [Real.exp_zero, powerLogWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        Real.zero_rpow hs_pos.ne']
    · rw [powerLogWeight_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (Real.one_lt_exp_iff.mpr hr_pos) (not_lt_of_ge h),
        Real.log_exp]
  constructor
  · have hlo : ∫ r in (0 : ℝ)..Real.log x, (D⁻¹ * r ^ s - D) =
        D⁻¹ * ((Real.log x) ^ (s + 1) / (s + 1)) - D * Real.log x := by
      rw [integral_sub (hint_pow.const_mul D⁻¹) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hval_pow, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]; ring
    rw [← hlo]
    exact integral_mono_on hlog_nn ((hint_pow.const_mul D⁻¹).sub intervalIntegrable_const)
      ((phiAssocWeight_continuous hLC).intervalIntegrable _ _) fun r hr ↦ by
        rw [phiAssocWeight_of_nonneg _ hr.1, ← hpower r hr.1]
        exact (hD (Real.exp r) (Real.one_le_exp hr.1)).1
  · have hhi : ∫ r in (0 : ℝ)..Real.log x, D * r ^ s =
        D * ((Real.log x) ^ (s + 1) / (s + 1)) := by
      rw [intervalIntegral.integral_const_mul, hval_pow]
    rw [← hhi]
    exact integral_mono_on hlog_nn ((phiAssocWeight_continuous hLC).intervalIntegrable _ _)
      (hint_pow.const_mul D) fun r hr ↦ by
        rw [phiAssocWeight_of_nonneg _ hr.1, ← hpower r hr.1]
        exact (hD (Real.exp r) (Real.one_le_exp hr.1)).2

/-- For every `q > 1` and `n > 1`, `assocNFunction (qPowSeq q n)` does not satisfy the
$\Delta_3$-condition (`Corollary \ref{nabla2notDelta3cor}`). -/
theorem not_satisfiesDelta3Cond_assocNFunction_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    ¬ SatisfiesDelta3Cond (assocNFunction (qPowSeq q n)) := by
  intro hΔ
  have hLC := isLCWeight_qPowSeq hq hn
  let s : ℝ := n / (n - 1)
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hs_gt1 : 1 < s := (one_lt_div hn1).mpr (by linarith)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  obtain ⟨k, hk, s₀, hs₀, hle⟩ := hasDelta3TildeOmega_iff.mp
    (((delta3_charact_tfae hLC).out 1 7).mp hΔ)
  obtain ⟨D, hD1, hD⟩ := assocWeight_qPowSeq_asymp hq hn
  obtain ⟨E, hE1, hE⟩ := tildeOmega_qPowSeq_bounds hq hn
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  have hE_pos : 0 < E := zero_lt_one.trans_le hE1
  have hk_pos : 0 < k := zero_lt_one.trans hk
  let c : ℝ := E⁻¹ * ((2 : ℝ) ^ (s + 1) / (s + 1))
  have hc_pos : 0 < c := by positivity
  let y : ℝ := max (max (Real.log s₀) 1) ((D * k ^ s + 2 * E) / c + 1)
  have hy1 : 1 ≤ y := (le_max_right _ _).trans (le_max_left _ _)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hx_ge : s₀ ≤ Real.exp y := by
    rw [← Real.exp_log (zero_lt_one.trans hs₀)]
    exact Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))
  have hx_ge1 : 1 ≤ Real.exp y := Real.one_le_exp hy_pos.le
  have hchain := (hle (Real.exp y) hx_ge).2
  have hlo := (hE ((Real.exp y) ^ 2) (by nlinarith)).1
  have hhi := (hD ((Real.exp y) ^ k) (Real.one_le_rpow hx_ge1 hk_pos.le)).2
  have hlog2 : Real.log ((Real.exp y) ^ 2) = 2 * y := by
    rw [Real.log_pow, Real.log_exp]; norm_num
  have hpow_gt1 : 1 < (Real.exp y) ^ k :=
    Real.one_lt_rpow (Real.one_lt_exp_iff.mpr hy_pos) hk_pos
  have hlogk : Real.log ((Real.exp y) ^ k) = k * y := by
    rw [Real.log_rpow (Real.exp_pos y), Real.log_exp, mul_comm]
  rw [hlog2] at hlo
  rw [powerLogWeight_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd hpow_gt1 (not_lt_of_ge h), hlogk] at hhi
  have hineq : E⁻¹ * ((2 * y) ^ (s + 1) / (s + 1)) - E * (2 * y) ≤ D * (k * y) ^ s :=
    hlo.trans (hchain.trans hhi)
  have hy_s_pos : 0 < y ^ s := Real.rpow_pos_of_pos hy_pos s
  have h2y : (2 * y) ^ (s + 1) = (2 : ℝ) ^ (s + 1) * (y ^ s * y) := by
    rw [Real.mul_rpow zero_le_two hy_pos.le, Real.rpow_add hy_pos, Real.rpow_one]
  have hky : (k * y) ^ s = k ^ s * y ^ s := Real.mul_rpow hk_pos.le hy_pos.le
  have hy_le_ys : y ≤ y ^ s := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy1 hs_gt1.le
  rw [h2y, hky] at hineq
  have hmul : (c * y) * y ^ s ≤ (D * k ^ s + 2 * E) * y ^ s := by
    dsimp only [c]
    have h1 : E⁻¹ * (2 ^ (s + 1) * (y ^ s * y) / (s + 1)) =
        E⁻¹ * (2 ^ (s + 1) / (s + 1)) * y * y ^ s := by ring
    have h2 : E * (2 * y) ≤ 2 * E * y ^ s := by nlinarith
    linarith
  have hy_bound : c * y ≤ D * k ^ s + 2 * E := le_of_mul_le_mul_right hmul hy_s_pos
  have hy_big : (D * k ^ s + 2 * E) / c + 1 ≤ y := le_max_right _ _
  have hcontra := mul_le_mul_of_nonneg_left hy_big hc_pos.le
  rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one] at hcontra
  linarith

/-- **`Corollary \ref{nabla2notDelta3cor}`**: there exist $N$-functions satisfying both $\Delta_2$
and $\nabla_2$ but failing $\Delta_3$ (witnessed by `assocNFunction (qPowSeq 2 2)`). -/
theorem exists_isNFunction_delta2_nabla2_not_delta3 :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ SatisfiesDelta2Cond F ∧
      SatisfiesNabla2Cond F ∧ ¬ SatisfiesDelta3Cond F :=
  ⟨assocNFunction (qPowSeq 2 2),
    assocNFunction_isNFunction (isLCWeight_qPowSeq one_lt_two one_lt_two),
    satisfiesDelta2Cond_assocNFunction_qPowSeq one_lt_two one_lt_two,
    satisfiesNabla2Cond_assocNFunction_qPowSeq one_lt_two one_lt_two,
    not_satisfiesDelta3Cond_assocNFunction_qPowSeq one_lt_two one_lt_two⟩

end CounterexampleQPowSeq

/-! ### Characterization of $\Delta_3$ for $N$-functions via $M^G$
(`Corollary \ref{nabla2notDelta3cor1}`) -/

section Delta3AssocWeightSeq

/-- **`Corollary \ref{nabla2notDelta3cor1}`**: nine-way characterization of the $\Delta_3$-condition
for an $N$-function `G` via its associated weight sequence `assocWeightSeq G`, counting functions
`quotCount (assocWeightSeq G) ∘ exp` and `countingFromN tseq ∘ exp`, integral profile
`phiFromN tseq`, and `HasDelta3TildeOmega (assocWeightSeq G)`. -/
theorem delta3_assocWeightSeq_tfae {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j : ℕ, IsWeightFromNMaxPoint G j (tseq j)) :
    [SatisfiesDelta3Cond G,
      SatisfiesDelta3Cond (assocNFunction (assocWeightSeq G)),
      SatisfiesDelta3Cond (phiAssocWeight (assocWeightSeq G)),
      SatisfiesDelta3Cond (phiFromN tseq),
      SatisfiesDelta3Cond (fun t ↦ (quotCount (assocWeightSeq G) (Real.exp t) : ℝ)),
      SatisfiesDelta3Cond (nRightDeriv (assocNFunction (assocWeightSeq G))),
      SatisfiesDelta3Cond (fun t ↦ (countingFromN tseq (Real.exp t) : ℝ)),
      OrliczEquivC (integralFun (phiAssocWeight (assocWeightSeq G)))
        (phiAssocWeight (assocWeightSeq G)),
      HasDelta3TildeOmega (assocWeightSeq G)].TFAE := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG
  have hFM := assocNFunction_isNFunction hMG
  have ht0 := IsNFunction.le_one_of_isWeightFromNMaxPoint_zero hG (ht 0)
  have hchain := phiFromN_equiv_chain hG ht0 (fun j _ ↦ ht j)
  have hbase := delta3_charact_tfae hMG
  have hcnt_mono : Monotone (fun u : ℝ ↦ (countingFromN tseq (Real.exp u) : ℝ)) :=
    fun x y hxy ↦ by
      dsimp only
      exact_mod_cast (Nat.eq_zero_or_pos (countingFromN tseq (Real.exp x))).elim
        (fun h0 ↦ h0 ▸ Nat.zero_le _) fun hpos ↦
          (le_countingFromN_iff hG (fun j _ ↦ ht j) (Real.exp y) hpos).mpr
            (((le_countingFromN_iff hG (fun j _ ↦ ht j) (Real.exp x) hpos).mp le_rfl).trans
              (Real.exp_le_exp.mpr hxy))
  have hphi_nn : ∀ t ≥ (0 : ℝ), 0 ≤ phiFromN tseq t := fun t ht_nn ↦ by
    rw [phiFromN_of_nonneg tseq ht_nn]
    exact integral_nonneg ht_nn fun _ _ ↦ Nat.cast_nonneg _
  have hphi_mono : MonotoneOn (phiFromN tseq) (Ici 0) := fun a ha b hb hab ↦ by
    rw [phiFromN_of_nonneg tseq ha, phiFromN_of_nonneg tseq hb]
    have hadd := integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := a) (c := b)
      ((hcnt_mono.monotoneOn _).intervalIntegrable) ((hcnt_mono.monotoneOn _).intervalIntegrable)
    have hnn : 0 ≤ ∫ u in a..b, (countingFromN tseq (Real.exp u) : ℝ) :=
      integral_nonneg hab fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hcnt_equiv : OrliczEquiv
      (fun t : ℝ ↦ (quotCount (assocWeightSeq G) (Real.exp t) : ℝ))
      (fun t : ℝ ↦ (countingFromN tseq (Real.exp t) : ℝ)) := by
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
      ((quotCount_exp_tendsto_atTop hMG).eventually_ge_atTop (2 : ℝ))
    refine ⟨⟨1, zero_lt_one, 1, le_rfl, fun t _ ↦ ?_⟩,
      ⟨max t₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), 2, by norm_num, fun t ht_ge ↦ ?_⟩⟩
    · dsimp only; rw [one_mul]
      have hsw := countingFromN_sandwich hG ht0 (fun j _ ↦ ht j) (Real.exp_pos t).le
      exact_mod_cast (by omega :
        countingFromN tseq (Real.exp t) ≤ quotCount (assocWeightSeq G) (Real.exp t))
    · have hsw := countingFromN_sandwich hG ht0 (fun j _ ↦ ht j) (Real.exp_pos t).le
      have hle1 : (quotCount (assocWeightSeq G) (Real.exp t) : ℝ) ≤
          (countingFromN tseq (Real.exp t) : ℝ) + 1 := by exact_mod_cast hsw.1
      have hq_ge2 : (2 : ℝ) ≤ (quotCount (assocWeightSeq G) (Real.exp t) : ℝ) :=
        ht₁ t ((le_max_left t₁ 1).trans ht_ge)
      linarith
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ h.of_orliczEquivC hFM.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hFM.nonneg t) hchain.1,
      fun h ↦ h.of_orliczEquivC hG.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hG.nonneg t)
        hchain.1.symm⟩
  tfae_have 2 ↔ 3 := hbase.out 1 2
  tfae_have 3 ↔ 4 :=
    ⟨fun h ↦ h.of_orliczEquivC hphi_mono hphi_nn hchain.2.2.1,
      fun h ↦ h.of_orliczEquivC (phiAssocWeight_monotoneOn hMG)
        (fun t _ ↦ phiAssocWeight_nonneg hMG t) hchain.2.2.1.symm⟩
  tfae_have 2 ↔ 5 := hbase.out 1 3
  tfae_have 5 ↔ 6 := hbase.out 3 4
  tfae_have 5 ↔ 7 :=
    ⟨fun h ↦ h.of_orliczEquiv (fun _ _ ↦ Nat.cast_nonneg _) hcnt_equiv,
      fun h ↦ h.of_orliczEquiv (fun _ _ ↦ Nat.cast_nonneg _) hcnt_equiv.symm⟩
  tfae_have 2 ↔ 8 := hbase.out 1 6
  tfae_have 8 ↔ 9 := hbase.out 6 7
  tfae_finish

end Delta3AssocWeightSeq

/-! ### Quotient-sequence implications for $\Delta_3$ (unlabelled Lemma, lines 1813–1830) -/

section Delta3QuotientLemma

/-- `(i) ⇒ (ii)` of the unlabelled Lemma (Section 7.4, lines 1813–1830), preserving the same
parameter `k > 1`. -/
theorem satisfiesDelta3Cond_quotCount_exp_of_weightQuot_ceil_succ {M : ℕ → ℝ} (hM : IsLCWeight M)
    {k : ℝ} (hk : 1 < k)
    (h : ∃ j₀ : ℕ, ∀ j ≥ j₀,
      weightQuot M (Nat.ceil ((j : ℝ) * Real.log (weightQuot M (j + 1)))) ≤
        (weightQuot M j) ^ k) :
    ∃ s₀ > (0 : ℝ), ∀ s ≥ s₀,
      s * (quotCount M (Real.exp s) : ℝ) ≤ (quotCount M (Real.exp (k * s)) : ℝ) := by
  obtain ⟨j₀, hj₀⟩ := h
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp (hM.tendsto_weightQuot.eventually_ge_atTop (2 : ℝ))
  let J : ℕ := max (max j₀ j₁) 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJ2 : (2 : ℝ) ≤ weightQuot M J :=
    hj₁ J ((le_max_right j₀ j₁).trans (le_max_left _ _))
  have hs₀ : 0 < Real.log (weightQuot M J) := Real.log_pos (by linarith)
  refine ⟨Real.log (weightQuot M J), hs₀, fun s hs ↦ ?_⟩
  let t : ℝ := Real.exp s
  have ht_ge : weightQuot M J ≤ t := by
    rw [← Real.exp_log (zero_lt_one.trans (by linarith : 1 < weightQuot M J))]
    exact Real.exp_le_exp.mpr hs
  have ht_ge2 : 2 ≤ t := hJ2.trans ht_ge
  let j : ℕ := quotCount M t
  have hj_geJ : J ≤ j := (hM.1.le_quotCount_iff hM.2 t hJ1).mpr ht_ge
  have hj1 : 1 ≤ j := hJ1.trans hj_geJ
  have hj_ge0 : j₀ ≤ j := ((le_max_left j₀ j₁).trans (le_max_left _ _)).trans hj_geJ
  have hqj_le : weightQuot M j ≤ t := (hM.1.le_quotCount_iff hM.2 t hj1).mp le_rfl
  have ht_lt : t < weightQuot M (j + 1) := by
    by_contra hnot; push Not at hnot
    have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos j)).mpr hnot
    omega
  have hlog_pos : 0 < Real.log (weightQuot M (j + 1)) := Real.log_pos (by linarith)
  let m : ℕ := Nat.ceil ((j : ℝ) * Real.log (weightQuot M (j + 1)))
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hj1) hlog_pos)).ne'
  have hqm_le : weightQuot M m ≤ Real.exp (k * s) := calc
    weightQuot M m ≤ (weightQuot M j) ^ k := hj₀ j hj_ge0
    _ ≤ t ^ k := Real.rpow_le_rpow (hM.weightQuot_pos j).le hqj_le (zero_lt_one.trans hk).le
    _ = Real.exp (k * s) := by
      dsimp only [t]; rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, mul_comm]
  have hm_le_cnt : m ≤ quotCount M (Real.exp (k * s)) :=
    (hM.1.le_quotCount_iff hM.2 (Real.exp (k * s)) hm1).mpr hqm_le
  have hs_le : s ≤ Real.log (weightQuot M (j + 1)) := by
    rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) ht_lt.le
  calc s * (j : ℝ) = (j : ℝ) * s := mul_comm _ _
    _ ≤ (j : ℝ) * Real.log (weightQuot M (j + 1)) :=
      mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg j)
    _ ≤ (m : ℝ) := Nat.le_ceil _
    _ ≤ (quotCount M (Real.exp (k * s)) : ℝ) := Nat.cast_le.mpr hm_le_cnt

/-- `(ii) ⇒ (iii)` of the unlabelled Lemma (Section 7.4, lines 1813–1830), preserving the same
parameter `k`. -/
theorem weightQuot_ceil_of_satisfiesDelta3Cond_quotCount_exp {M : ℕ → ℝ} (hM : IsLCWeight M)
    {k : ℝ}
    (h : ∃ s₀ > (0 : ℝ), ∀ s ≥ s₀,
      s * (quotCount M (Real.exp s) : ℝ) ≤ (quotCount M (Real.exp (k * s)) : ℝ)) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      weightQuot M (Nat.ceil ((j : ℝ) * Real.log (weightQuot M j))) ≤ (weightQuot M j) ^ k := by
  obtain ⟨s₀, hs₀, hle⟩ := h
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp
    (hM.tendsto_weightQuot.eventually_ge_atTop (Real.exp s₀))
  refine ⟨max j₁ 1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (le_max_right j₁ 1).trans hj
  have hqj_ge : Real.exp s₀ ≤ weightQuot M j := hj₁ j ((le_max_left j₁ 1).trans hj)
  have hqj_gt1 : 1 < weightQuot M j := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hs₀) hqj_ge
  let s : ℝ := Real.log (weightQuot M j)
  have hs_ge : s₀ ≤ s := (Real.le_log_iff_exp_le (zero_lt_one.trans hqj_gt1)).mpr hqj_ge
  have hs_pos : 0 < s := hs₀.trans_le hs_ge
  have hexp_s : Real.exp s = weightQuot M j := Real.exp_log (zero_lt_one.trans hqj_gt1)
  have hexp_ks : Real.exp (k * s) = (weightQuot M j) ^ k := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hqj_gt1), mul_comm]
  have hj_le_cnt : j ≤ quotCount M (Real.exp s) :=
    (hM.1.le_quotCount_iff hM.2 (Real.exp s) hj1).mpr hexp_s.symm.le
  have hbound : (j : ℝ) * s ≤ (quotCount M (Real.exp (k * s)) : ℝ) := calc
    (j : ℝ) * s = s * (j : ℝ) := mul_comm _ _
    _ ≤ s * (quotCount M (Real.exp s) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj_le_cnt) hs_pos.le
    _ ≤ (quotCount M (Real.exp (k * s)) : ℝ) := hle s hs_ge
  let m : ℕ := Nat.ceil ((j : ℝ) * s)
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hj1) hs_pos)).ne'
  have hm_le : m ≤ quotCount M (Real.exp (k * s)) := Nat.ceil_le.mpr hbound
  rw [← hexp_ks]
  exact (hM.1.le_quotCount_iff hM.2 (Real.exp (k * s)) hm1).mp hm_le

/-- **Unlabelled Lemma (Section 7.4, lines 1813–1830)**: chain `(i) ⇒ (ii) ⇒ (iii)` relating
$\Delta_3$ for `Σ_M ∘ exp` (equivalently `f_M`) to quotient-sequence inequalities. -/
theorem delta3_quotCount_exp_weightQuot_chain {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ((∃ k > (1 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀,
        weightQuot M (Nat.ceil ((j : ℝ) * Real.log (weightQuot M (j + 1)))) ≤
          (weightQuot M j) ^ k) →
      SatisfiesDelta3Cond (fun t ↦ (quotCount M (Real.exp t) : ℝ))) ∧
    (SatisfiesDelta3Cond (fun t ↦ (quotCount M (Real.exp t) : ℝ)) →
      ∃ k > (1 : ℝ), ∃ j₀ : ℕ, ∀ j ≥ j₀,
        weightQuot M (Nat.ceil ((j : ℝ) * Real.log (weightQuot M j))) ≤
          (weightQuot M j) ^ k) :=
  ⟨fun ⟨k, hk, h⟩ ↦ satisfiesDelta3Cond_iff.mpr
      ⟨k, hk, satisfiesDelta3Cond_quotCount_exp_of_weightQuot_ceil_succ hM hk h⟩,
    fun h ↦ let ⟨k, hk, hs⟩ := satisfiesDelta3Cond_iff.mp h
      ⟨k, hk, weightQuot_ceil_of_satisfiesDelta3Cond_quotCount_exp hM hs⟩⟩

end Delta3QuotientLemma

end
end Papers.arxiv_2301_11594
