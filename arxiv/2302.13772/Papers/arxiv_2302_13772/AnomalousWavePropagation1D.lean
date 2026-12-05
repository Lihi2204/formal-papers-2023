module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.AnomalousWave1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Anomalous Propagation of Singularities for 1D Semilinear Wave Equations

This module formalizes Proposition `\ref{prop:NLW1D}` (`Section 4`, lines 318–331), the critical
regularity remark (`Section 4`, lines 349–350), a counterexample to the printed Lorentz pullback
signs (`Section 4`, line 370), Main Theorem `(a)` (`Section 1`, lines 176, 186–193; `Section 4`,
lines 381–399), and the sharpness remark after Proposition `\ref{prop:product}` (`Section 5`,
lines 479–480) of Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to semilinear wave
equations of very low regularity"* (`arXiv:2302.13772`):

* `prop_NLW1D`, `prop_NLW1D_ne_one`: Proposition `\ref{prop:NLW1D}`, constructing stationary
  solutions `u(x, t) ≡ (x + i0)^λ` (`λ = 2 / (1 - p)`) and rescaled profiles `u_A(x) = A (x + i0)^λ`
  solving `∂_t^2 u_A - ∂_x^2 u_A = -u_A^p` in `H^s_loc(ℝ)` for every `s < 1/2` (and every integer
  `p ≥ 2` with `s < 1/2 - 2/(p - 1)`), with singular support `{(0, t) : t ∈ ℝ}`.
* `translateBessel`, `continuous_and_contDiff_one_translate_besselPotentialSpace`,
  `linearPullbackBessel`, `continuous_and_contDiff_one_cutoff_affinePullback1D`: time-shift
  regularity `C(ℝ; H^s(E)) ∩ C^1(ℝ; H^{s-1}(E))` for Bessel potential translations and local
  cutoffs of affine pullbacks `x ↦ u₀(a * x + b * t)`.
* `rem_prop_NLW1D_critical_exponents`: `Section 4` remark `(b)` for `p ∈ {2, 3}`, showing that
  `(x + i0)^λ ∈ H^s(ℝ)` for all `s < λ + 1/2` lies strictly below the well-posedness threshold.
* `counterexample_lorentz1D_printed_signs`: explicit distributional counterexample (`p = 2`,
  `λ = -2`, `θ = 0`) refuting the printed swapped pullback signs in `Section 4` (line 370).
* `anomalousWave1D_insideLightCone`, `anomalousWave1D_outsideLightCone`, `mainTheorem_a`:
  Main Theorem `(a)`, constructing low-regularity solutions in
  `H^s_loc(ℝ^2) ∩ C(ℝ; H^s_loc(ℝ)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ))` whose singular support propagates
  along any noncharacteristic line `{x + c t = 0, t ∈ ℝ}` (`c ≠ ±1`) inside or outside the light
  cone.
* `rem_prop_product_sharpness`: sharpness example `f = (x + i0)^{-1} ∈ H^s` (`s < -1/2`) vs.
  `f^2 = (x + i0)^{-2} ∈ H^σ` (`σ < -3/2`) (`Section 5`, lines 479–480).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section AnomalousWavePropagation1D

private lemma memDistributionSobolevLoc_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (c : ℂ) {T : 𝓓'((⊤ : Opens E), ℂ)} (hT : MemDistributionSobolevLoc s T) :
    MemDistributionSobolevLoc s (c • T) := fun ψ ↦ by
  have heq : realCutoffTempered ψ (c • T) = c • realCutoffTempered ψ T := by
    ext φ
    simp [realCutoffTempered_apply, Distribution.complexPairing_apply, mul_add]
  rw [heq]
  exact (hT ψ).smul c

private lemma waveOp1D_smul (c : ℂ) (U : 𝓓'((⊤ : Opens Spacetime1D), ℂ)) :
    waveOp1D (c • U) = c • waveOp1D U := by
  ext φ
  simp [waveOp1D_apply, Distribution.lineDerivOp_apply_apply, map_neg, smul_sub]

private lemma globalPullback_smul (e : Spacetime1D ≃L[ℝ] Spacetime1D) (c : ℂ)
    (U : 𝓓'((⊤ : Opens Spacetime1D), ℂ)) :
    globalPullback e (c • U) = c • globalPullback e U := by
  ext φ
  simp [globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply,
    Complex.real_smul, mul_left_comm]

/-- **Proposition `\ref{prop:NLW1D}`** (`Section 4`, lines 318–331):
(a) For every `s < 1/2`, there exist `λ < 0` and an integer `p ≥ 2` such that
`u₀(x) = (x + i0)^λ` belongs to `H^s_loc(ℝ)` with `sing supp u₀ = {0}`, and
`u(x, t) ≡ u₀(x)` belongs to `H^s_loc(ℝ^2)`, satisfies `∂_t^2 u - ∂_x^2 u = -λ(λ - 1) u^p` in the
sense of distributions and Fourier products, and has singular support `{(0, t) : t ∈ ℝ}`.
(b) For every integer `p ≥ 2`, setting `λ = 2 / (1 - p)` and `A = (λ(λ - 1))^{1/(p - 1)} > 0`,
both `u₀(x) = (x + i0)^λ` and the rescaled profile `u_A(x) = A (x + i0)^λ` belong to
`H^s_loc(ℝ)` (with stationary lifts in `H^s_loc(ℝ^2)`) for all `s < 1/2 - 2 / (p - 1)`, have
singular supports `{0}` and `{(0, t) : t ∈ ℝ}`, and `u_A(x, t) ≡ u_A(x)` solves the normalized
semilinear wave equation `∂_t^2 u_A - ∂_x^2 u_A = -u_A^p` (Eq. `\eqref{eq:NLW}`). -/
theorem prop_NLW1D :
    (∀ s : ℝ, s < 1 / 2 → ∃ (lam : ℝ) (p : ℕ), lam < 0 ∧ 2 ≤ p ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
      MemDistributionSobolevLoc s (stationaryLift1D (xPlusI0Tempered lam)) ∧
      Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) = {0} ∧
      waveOp1D (stationaryLift1D (xPlusI0Tempered lam)) =
        (-(lam * (lam - 1) : ℝ) : ℂ) • stationaryLift1D (xPlusI0FourierPow lam p) ∧
      (stationaryLift1D (xPlusI0Tempered lam)).singularSupport =
        {q : Spacetime1D | q.ofLp.1 = 0}) ∧
    (∀ (p : ℕ), 2 ≤ p →
      let lam : ℝ := 2 / (1 - (p : ℝ))
      let A : ℝ := (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))
      let u_A : 𝓢'(ℝ, ℂ) := (A : ℂ) • xPlusI0Tempered lam
      lam < 0 ∧ 0 < A ∧
      (∀ s : ℝ, s < 1 / 2 - 2 / ((p : ℝ) - 1) →
        MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
        MemDistributionSobolevLoc s (stationaryLift1D (xPlusI0Tempered lam)) ∧
        MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) ∧
        MemDistributionSobolevLoc s (stationaryLift1D u_A)) ∧
      Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) = {0} ∧
      (stationaryLift1D (xPlusI0Tempered lam)).singularSupport =
        {q : Spacetime1D | q.ofLp.1 = 0} ∧
      Distribution.singularSupport (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) = {0} ∧
      (stationaryLift1D u_A).singularSupport = {q : Spacetime1D | q.ofLp.1 = 0} ∧
      waveOp1D (stationaryLift1D (xPlusI0Tempered lam)) =
        (-(lam * (lam - 1) : ℝ) : ℂ) • stationaryLift1D (xPlusI0FourierPow lam p) ∧
      waveOp1D (stationaryLift1D u_A) =
        (-1 : ℂ) • stationaryLift1D (coneFourierPow p u_A)) := by
  have hpart2 : ∀ (p : ℕ), 2 ≤ p →
      let lam : ℝ := 2 / (1 - (p : ℝ))
      let A : ℝ := (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))
      let u_A : 𝓢'(ℝ, ℂ) := (A : ℂ) • xPlusI0Tempered lam
      lam < 0 ∧ 0 < A ∧
      (∀ s : ℝ, s < 1 / 2 - 2 / ((p : ℝ) - 1) →
        MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
        MemDistributionSobolevLoc s (stationaryLift1D (xPlusI0Tempered lam)) ∧
        MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) ∧
        MemDistributionSobolevLoc s (stationaryLift1D u_A)) ∧
      Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) = {0} ∧
      (stationaryLift1D (xPlusI0Tempered lam)).singularSupport =
        {q : Spacetime1D | q.ofLp.1 = 0} ∧
      Distribution.singularSupport (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) = {0} ∧
      (stationaryLift1D u_A).singularSupport = {q : Spacetime1D | q.ofLp.1 = 0} ∧
      waveOp1D (stationaryLift1D (xPlusI0Tempered lam)) =
        (-(lam * (lam - 1) : ℝ) : ℂ) • stationaryLift1D (xPlusI0FourierPow lam p) ∧
      waveOp1D (stationaryLift1D u_A) =
        (-1 : ℂ) • stationaryLift1D (coneFourierPow p u_A) := by
    intro p hp lam A u_A
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hlam : lam < 0 := by
      dsimp [lam]
      exact div_neg_of_pos_of_neg zero_lt_two (by linarith)
    obtain ⟨hA_pos, hA_eq⟩ := scaling_const_eq hlam hp
    have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hss0 := singularSupport_xPlusI0Tempered hlam
    have hss_lift := singularSupport_stationaryLift1D_xPlusI0 hlam
    have hwave := stationaryLift1D_xPlusI0_solves_NLW1D hp
    refine ⟨hlam, hA_pos, fun s hs ↦ ?_, hss0, hss_lift, ?_, ?_, hwave, ?_⟩
    · have hsob0 : MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) := by
        rw [rem_HsPropertiesOfPseudofunctions_a hlam]
        have heq_lam : lam = -(2 / ((p : ℝ) - 1)) := by
          dsimp [lam]; field_simp [show (1 : ℝ) - (p : ℝ) ≠ 0 by linarith,
            show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        linarith
      have hsob_uA : MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) := by
        dsimp only [u_A]
        rw [map_smul]
        exact memDistributionSobolevLoc_smul (A : ℂ) hsob0
      exact ⟨hsob0, memDistributionSobolevLoc_stationaryLift1D _ hsob0,
        hsob_uA, memDistributionSobolevLoc_stationaryLift1D _ hsob_uA⟩
    · dsimp only [u_A]
      rw [map_smul, singularSupport_smul_of_ne_zero hAc, hss0]
    · dsimp only [u_A]
      rw [stationaryLift1D_smul, singularSupport_smul_of_ne_zero hAc, hss_lift]
    · dsimp only [u_A]
      rw [stationaryLift1D_smul, waveOp1D_smul, hwave,
        coneFourierPow_smul_xPlusI0Tempered (by omega) hlam,
        stationaryLift1D_smul, smul_smul, smul_smul]
      congr 1
      have h1 : ((A * (lam * (lam - 1)) : ℝ) : ℂ) = ((A ^ p : ℝ) : ℂ) :=
        congrArg (fun r : ℝ ↦ (r : ℂ)) hA_eq
      dsimp only [lam] at h1 ⊢
      push_cast at h1 ⊢
      linear_combination -h1
  refine ⟨fun s hs ↦ ?_, hpart2⟩
  let N : ℕ := max 2 (Nat.ceil (2 / (1 / 2 - s)) + 2)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hN_gt : 2 / (1 / 2 - s) < (N : ℝ) - 1 := by
    have h1 : 2 / (1 / 2 - s) ≤ (Nat.ceil (2 / (1 / 2 - s)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 / (1 / 2 - s)) + 2 ≤ N := le_max_right 2 _
    have h3 : ((Nat.ceil (2 / (1 / 2 - s)) + 2 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2
    rw [Nat.cast_add] at h3; norm_num at h3; linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hs_lt : s < 1 / 2 - 2 / ((N : ℝ) - 1) := by
    have hmul : 2 < (1 / 2 - s) * ((N : ℝ) - 1) := by
      have hdiv := (div_lt_iff₀ (show 0 < 1 / 2 - s by linarith)).mp hN_gt
      linarith
    have hdiv2 : 2 / ((N : ℝ) - 1) < 1 / 2 - s := (div_lt_iff₀ hN1_pos).mpr hmul
    linarith
  obtain ⟨hlam, _, hsob, hss1, hss2, _, _, hwave, _⟩ := hpart2 N hN2
  obtain ⟨hsob0, hsoblift, _, _⟩ := hsob s hs_lt
  exact ⟨2 / (1 - (N : ℝ)), N, hlam, hN2, hsob0, hsoblift, hss1, hwave, hss2⟩

/-- **Second half of Proposition `\ref{prop:NLW1D}` (`Section 4`, line 329)**:
for every integer `p ≥ 2`, setting `λ = 2 / (1 - p)` and `A = (λ(λ - 1))^{1/(p - 1)} > 0`,
both `u₀(x) = (x + i0)^λ` and `u_A(x) = A (x + i0)^λ` belong to `H^s_loc(ℝ)` (with stationary
lifts in `H^s_loc(ℝ^2)`) for all `s < 1/2 - 2 / (p - 1)`, have singular supports `{0}` and
`{(0, t) : t ∈ ℝ}`, and solve Eq. `\eqref{eq:NLW1D}` and Eq. `\eqref{eq:NLW}` respectively. -/
theorem prop_NLW1D_ne_one {p : ℕ} (hp : 2 ≤ p) :
    let lam : ℝ := 2 / (1 - (p : ℝ))
    let A : ℝ := (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))
    let u_A : 𝓢'(ℝ, ℂ) := (A : ℂ) • xPlusI0Tempered lam
    lam < 0 ∧ 0 < A ∧
    (∀ s : ℝ, s < 1 / 2 - 2 / ((p : ℝ) - 1) →
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
      MemDistributionSobolevLoc s (stationaryLift1D (xPlusI0Tempered lam)) ∧
      MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) ∧
      MemDistributionSobolevLoc s (stationaryLift1D u_A)) ∧
    Distribution.singularSupport
      (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) = {0} ∧
    (stationaryLift1D (xPlusI0Tempered lam)).singularSupport =
      {q : Spacetime1D | q.ofLp.1 = 0} ∧
    Distribution.singularSupport (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A) = {0} ∧
    (stationaryLift1D u_A).singularSupport = {q : Spacetime1D | q.ofLp.1 = 0} ∧
    waveOp1D (stationaryLift1D (xPlusI0Tempered lam)) =
      (-(lam * (lam - 1) : ℝ) : ℂ) • stationaryLift1D (xPlusI0FourierPow lam p) ∧
    waveOp1D (stationaryLift1D u_A) =
      (-1 : ℂ) • stationaryLift1D (coneFourierPow p u_A) :=
  prop_NLW1D.2 p hp

/-- **Remark `(b)` after Proposition `\ref{prop:NLW1D}` (Critical exponents, `Section 4`,
lines 349–350)**: for `p ∈ {2, 3}` and `λ = 2 / (1 - p)`, `(x + i0)^λ` lies globally in
`H^s(ℝ)` for all `s < λ + 1/2`, yet `λ + 1/2 ≤ s_sob(p)` and every `s < λ + 1/2` lies strictly
below the low-regularity well-posedness threshold `LowRegularityAdmissible p s`. -/
theorem rem_prop_NLW1D_critical_exponents {p : ℕ} (hp : p = 2 ∨ p = 3) :
    let lam : ℝ := 2 / (1 - (p : ℝ))
    (∀ s : ℝ, s < lam + 1 / 2 → (xPlusI0Tempered lam).MemSobolev s 2) ∧
    lam + 1 / 2 ≤ sobolevThreshold1D p ∧
    ∀ s : ℝ, s < lam + 1 / 2 → ¬ LowRegularityAdmissible p s := by
  rcases hp with rfl | rfl <;> intro lam
  · have hlam_val : lam = -2 := by dsimp [lam]; norm_num
    refine ⟨fun s hs ↦ ?_, ?_, fun s hs hadm ↦ ?_⟩
    · rw [rem_HsPropertiesOfPseudofunctions_b (by linarith)]
      exact ⟨by linarith, hs⟩
    · simp [sobolevThreshold1D_def, hlam_val]; norm_num
    · rw [lowRegularityAdmissible_iff] at hadm
      rcases hadm with ⟨_, hgt⟩ | ⟨h3, _⟩
      · linarith
      · omega
  · have hlam_val : lam = -1 := by dsimp [lam]; norm_num
    refine ⟨fun s hs ↦ ?_, ?_, fun s hs hadm ↦ ?_⟩
    · rw [rem_HsPropertiesOfPseudofunctions_b (by linarith)]
      exact ⟨by linarith, hs⟩
    · simp [sobolevThreshold1D_def, hlam_val]; norm_num
    · rw [lowRegularityAdmissible_iff] at hadm
      rcases hadm with ⟨h2, _⟩ | ⟨_, hgt⟩
      · omega
      · norm_num at hgt; linarith

private lemma globalPullback_ne_zero_of_zero_mem_singularSupport
    (e : Spacetime1D ≃L[ℝ] Spacetime1D) {T : 𝓓'((⊤ : Opens Spacetime1D), ℂ)}
    (h0 : (0 : Spacetime1D) ∈ T.singularSupport) :
    globalPullback e T ≠ 0 := by
  intro hzero
  have hmem : (0 : Spacetime1D) ∈ (globalPullback e T).singularSupport := by
    rw [singularSupport_globalPullback, Set.mem_preimage, map_zero]
    exact h0
  rw [hzero, Distribution.singularSupport_zero] at hmem
  exact hmem

private lemma eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℂ M] {x : M}
    (hx : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rw 2 [hx]
    exact add_neg_cancel x
  rw [← inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) x, h2, smul_zero]

/-- **Counterexample to the printed Lorentz pullback signs (`Section 4`, line 370)**:
For `p = 2`, `λ = 2 / (1 - 2) = -2`, stationary profile `U(x, t) ≡ (x + i0)^{-2}`, and
nonlinearity `F = -λ(λ - 1) (x + i0)^{-4} ⊗ 1 = -6 (x + i0)^{-4} ⊗ 1` at rapidity `θ = 0`,
we have `F ≠ 0`, `□ (L(0)^* U) ≠ -L(0)^* F`, and `□ (L'(0)^* U) ≠ L'(0)^* F`, refuting the
printed swapped signs `∂_t^2 v - ∂_x^2 v = -f(v)` and `∂_t^2 w - ∂_x^2 w = +f(w)` in
`main.tex` line 370. -/
theorem counterexample_lorentz1D_printed_signs :
    let lam : ℝ := 2 / (1 - (2 : ℝ))
    let U : 𝓓'((⊤ : Opens Spacetime1D), ℂ) := stationaryLift1D (xPlusI0Tempered lam)
    let F : 𝓓'((⊤ : Opens Spacetime1D), ℂ) :=
      (-(lam * (lam - 1) : ℝ) : ℂ) • stationaryLift1D (xPlusI0FourierPow lam 2)
    F ≠ 0 ∧
    waveOp1D (globalPullback (lorentzBoost1D 0) U) ≠
      -globalPullback (lorentzBoost1D 0) F ∧
    waveOp1D (globalPullback (lorentzExchangeBoost1D 0) U) ≠
      globalPullback (lorentzExchangeBoost1D 0) F := by
  intro lam U F
  have hlam_eq : lam = -2 := by dsimp [lam]; norm_num
  have hlam_neg : lam < 0 := by rw [hlam_eq]; norm_num
  have hc_ne : (-(lam * (lam - 1) : ℝ) : ℂ) ≠ 0 := by rw [hlam_eq]; norm_num
  have hpow_eq : xPlusI0FourierPow lam 2 = xPlusI0Tempered (-4) := by
    rw [((rem_xplusi0 hlam_neg).2 2 (by omega)).1]
    congr 1
    rw [hlam_eq]
    norm_num
  have h0_mem : (0 : Spacetime1D) ∈ F.singularSupport := by
    dsimp only [F]
    rw [singularSupport_smul_of_ne_zero hc_ne, hpow_eq,
      singularSupport_stationaryLift1D_xPlusI0 (by norm_num)]
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_zero, Prod.fst_zero]
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hmem := h0_mem
    rw [hF0, Distribution.singularSupport_zero] at hmem
    exact hmem
  have hwaveU : waveOp1D U = F := by
    have h := stationaryLift1D_xPlusI0_solves_NLW1D (p := 2) le_rfl
    rwa [show ((2 : ℕ) : ℝ) = (2 : ℝ) from Nat.cast_ofNat] at h
  refine ⟨hF_ne, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [waveOp1D_pullback_lorentzBoost1D, hwaveU] at heq
    exact globalPullback_ne_zero_of_zero_mem_singularSupport (lorentzBoost1D 0) h0_mem
      (eq_zero_of_eq_neg heq)
  · rw [waveOp1D_pullback_lorentzExchangeBoost1D, hwaveU] at heq
    exact globalPullback_ne_zero_of_zero_mem_singularSupport (lorentzExchangeBoost1D 0) h0_mem
      (eq_zero_of_eq_neg heq.symm)

/-- Existence of a rapidity `θ : ℝ` with prescribed `sinh θ = u` and `cosh θ = √(u^2 + 1)`. -/
private theorem exists_rapidity_eq (u : ℝ) :
    ∃ θ : ℝ, Real.sinh θ = u ∧ Real.cosh θ = Real.sqrt (u ^ 2 + 1) := by
  let r : ℝ := Real.sqrt (u ^ 2 + 1)
  have hr2 : r ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr_gt : |u| < r := by
    have hsq : |u| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; linarith
    nlinarith [abs_nonneg u, Real.sqrt_nonneg (u ^ 2 + 1)]
  have hpos : 0 < u + r := by
    have : -|u| ≤ u := neg_abs_le u
    linarith
  have hinv : (u + r)⁻¹ = r - u := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      (u + r) * (r - u) = r ^ 2 - u ^ 2 := by ring
      _ = 1 := by rw [hr2]; ring
  refine ⟨Real.log (u + r), ?_, ?_⟩
  · rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  · rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
    ring

/-! ### Time-shift regularity `C(ℝ; H^s(E)) ∩ C^1(ℝ; H^{s-1}(E))` for Bessel spaces -/

section BesselTranslationRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev phaseFn (y ξ : E) : ℂ :=
  Complex.exp (((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I)

private abbrev brInv (ξ : E) : ℂ := (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))

private lemma td_precomp_apply (L : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) (W : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    PointwiseConvergenceCLM.precomp ℂ L W φ = W (L φ) := rfl

private lemma smulLeftCLM_sub_apply {g₁ g₂ : E → ℂ} (h₁ : g₁.HasTemperateGrowth)
    (h₂ : g₂.HasTemperateGrowth) (u : 𝓢'(E, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ g₁ u - TemperedDistribution.smulLeftCLM ℂ g₂ u =
      TemperedDistribution.smulLeftCLM ℂ (g₁ - g₂) u := by
  rw [TemperedDistribution.smulLeftCLM_sub h₁ h₂]; rfl

private lemma smulLeftCLM_smul_apply {g : E → ℂ} (hg : g.HasTemperateGrowth) (c : ℂ)
    (u : 𝓢'(E, ℂ)) :
    c • TemperedDistribution.smulLeftCLM ℂ g u =
      TemperedDistribution.smulLeftCLM ℂ ((fun _ ↦ c) * g) u := by
  change c • TemperedDistribution.smulLeftCLM ℂ g u = TemperedDistribution.smulLeftCLM ℂ (c • g) u
  rw [TemperedDistribution.smulLeftCLM_smul hg]; rfl

private lemma brInv_tg : (brInv (E := E)).HasTemperateGrowth := by
  have heq : (brInv (E := E)) = fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) := by
    ext ξ; simp only [brInv, japaneseBracket_rpow_eq]
  rw [heq]; fun_prop

private lemma phaseFn_tg (y : E) : (phaseFn y).HasTemperateGrowth := by
  let L : E →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ y
  have hfn : phaseFn y = (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘ L := by
    ext ξ; simp [phaseFn, L, real_inner_comm ξ y, mul_assoc]
  rw [hfn]; exact Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth

private def shiftDerivWeight (w : E) (t : ℝ) (ξ : E) : ℂ :=
  ((((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ w ξ : ℝ) : ℂ)) * phaseFn (t • w) ξ) * brInv ξ

private lemma shiftDerivWeight_tg (w : E) (t : ℝ) : (shiftDerivWeight w t).HasTemperateGrowth :=
  ((((Function.HasTemperateGrowth.const (((2 * Real.pi : ℝ) : ℂ) * Complex.I)).mul
      (Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_right w))).mul
    (phaseFn_tg (t • w))).mul brInv_tg)

private lemma shiftDerivWeight_bound (w : E) (t : ℝ) (ξ : E) :
    ‖shiftDerivWeight w t ξ‖ ≤ 2 * Real.pi * ‖w‖ := by
  dsimp [shiftDerivWeight, phaseFn, brInv]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos ξ).le _), Real.rpow_neg_one]
  have hcs := abs_real_inner_le_norm w ξ
  have hbr_nn : 0 ≤ (japaneseBracket ξ)⁻¹ := inv_nonneg.mpr (japaneseBracket_pos ξ).le
  have hbr : ‖ξ‖ * (japaneseBracket ξ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (japaneseBracket_pos ξ)]; exact norm_le_japaneseBracket ξ
  calc 2 * Real.pi * |inner ℝ w ξ| * (japaneseBracket ξ)⁻¹
      ≤ 2 * Real.pi * (‖w‖ * ‖ξ‖) * (japaneseBracket ξ)⁻¹ := by gcongr
    _ = (2 * Real.pi * ‖w‖) * (‖ξ‖ * (japaneseBracket ξ)⁻¹) := by ring
    _ ≤ (2 * Real.pi * ‖w‖) * 1 := mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = 2 * Real.pi * ‖w‖ := mul_one _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma fourier_sub_td (a b : 𝓢'(E, ℂ)) : 𝓕 (a - b) = 𝓕 a - 𝓕 b := by
  ext φ; simp [TemperedDistribution.fourier_apply]

private lemma fourier_smul_td (c : ℂ) (a : 𝓢'(E, ℂ)) : 𝓕 (c • a) = c • 𝓕 a := by
  ext φ; simp [TemperedDistribution.fourier_apply]

private lemma fourier_compSubConstCLM_precomp (y : E) (W : 𝓢'(E, ℂ)) :
    𝓕 (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ y) W) =
      TemperedDistribution.smulLeftCLM ℂ (phaseFn y) (𝓕 W) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, td_precomp_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply]
  congr 1; ext ξ
  simp only [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq',
    smul_eq_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply (phaseFn_tg y), smul_eq_mul]
  have hexp : ((-2 * Real.pi * inner ℝ x (ξ - y) : ℝ) : ℂ) * Complex.I =
      ((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * inner ℝ x y : ℝ) : ℂ) * Complex.I := by
    rw [inner_sub_right]; push_cast; ring
  rw [phaseFn, hexp, Complex.exp_add, mul_assoc]

private lemma memSobolev_compSubConstCLM {s : ℝ} (v : H^{s}(E)) (y : E) :
    TemperedDistribution.MemSobolev s 2
      (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ y) v.toDistr) := by
  have hmem : MemLp (phaseFn y) ⊤ volume :=
    memLp_top_of_bound (phaseFn_tg y).1.continuous.aestronglyMeasurable 1
      (.of_forall fun ξ ↦ by rw [phaseFn, Complex.norm_exp_ofReal_mul_I])
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨hmem.toLp (phaseFn y) • fourierWeightLp v, ?_⟩
  change TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (𝓕 (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ y) v.toDistr)) =
    ((hmem.toLp (phaseFn y) • fourierWeightLp v : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
  rw [fourier_compSubConstCLM_precomp,
    MeasureTheory.Lp.toTemperedDistribution_smul_eq (phaseFn_tg y),
    fourierWeightLp_toTemperedDistribution,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (phaseFn_tg y) (by fun_prop),
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (phaseFn_tg y), mul_comm]

/-- Spatial translation `x ↦ v(x + y)` on `H^{s}(E)`, realized via duality against
`SchwartzMap.compSubConstCLM ℂ y`. -/
def translateBessel {s : ℝ} (v : H^{s}(E)) (y : E) : H^{s}(E) :=
  (memSobolev_compSubConstCLM v y).toBesselPotentialSpace

@[simp]
theorem translateBessel_toDistr {s : ℝ} (v : H^{s}(E)) (y : E) :
    ((translateBessel v y : H^{s}(E)) : 𝓢'(E, ℂ)) =
      PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ y) v.toDistr :=
  (memSobolev_compSubConstCLM v y).toBesselPotentialSpace_toDistr

theorem translateBessel_apply {s : ℝ} (v : H^{s}(E)) (y : E) (φ : 𝓢(E, ℂ)) :
    (translateBessel v y : 𝓢'(E, ℂ)) φ = v.toDistr (φ.compSubConstCLM ℂ y) := by
  rw [translateBessel_toDistr]; rfl

theorem fourier_translateBessel_toDistr {s : ℝ} (v : H^{s}(E)) (y : E) :
    𝓕 ((translateBessel v y : H^{s}(E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : E ↦ Complex.exp (((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ) * Complex.I))
        (𝓕 (v : 𝓢'(E, ℂ))) := by
  rw [translateBessel_toDistr, fourier_compSubConstCLM_precomp]

private lemma weighted_fourier_translateBessel {s : ℝ} (v : H^{s}(E)) (y : E) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 ((translateBessel v y : H^{s}(E)) : 𝓢'(E, ℂ))) =
      TemperedDistribution.smulLeftCLM ℂ (phaseFn y) (fourierWeightLp v : 𝓢'(E, ℂ)) := by
  rw [fourier_translateBessel_toDistr, fourierWeightLp_toTemperedDistribution,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (phaseFn_tg y) (by fun_prop),
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (phaseFn_tg y), mul_comm]

private lemma tendsto_norm_zero_of_weighted_fourier {r : ℝ} (C : ℝ) (u : ℕ → H^{r}(E))
    (fw : Lp ℂ 2 (volume : Measure E)) (q : ℕ → E → ℂ) (hq_tg : ∀ n, (q n).HasTemperateGrowth)
    (hq_bound : ∀ n ξ, ‖q n ξ‖ ≤ C) (hq_lim : ∀ ξ : E, Tendsto (fun n ↦ ‖q n ξ‖) atTop (𝓝 0))
    (hfour : ∀ n, TemperedDistribution.smulLeftCLM ℂ
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) (𝓕 (u n).toDistr) =
      TemperedDistribution.smulLeftCLM ℂ (q n) (fw : 𝓢'(E, ℂ))) :
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
  have hnorm_eq : ∀ n, ‖u n‖ = Real.sqrt (∫ ξ : E, ‖q n ξ‖ ^ 2 * ‖(fw : E → ℂ) ξ‖ ^ 2) :=
      fun n ↦ by
    have hm : MemLp (q n) ⊤ volume :=
      memLp_top_of_bound (hq_tg n).1.continuous.aestronglyMeasurable C (.of_forall (hq_bound n))
    have hlp : ‖u n‖ = ‖hm.toLp (q n) • fw‖ :=
      BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq <| by
        rw [hfour n, MeasureTheory.Lp.toTemperedDistribution_smul_eq (hq_tg n)]
    have he := (Lp.memLp (hm.toLp (q n) • fw)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)
    rw [ENNReal.toReal_ofNat] at he
    rw [hlp, Lp.norm_def, he, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, one_div]
    congr 1
    have hgw_loc : LocallyIntegrable (fun ξ ↦ q n ξ * (fw : E → ℂ) ξ) volume := by
      rw [locallyIntegrable_iff]; intro K hK
      refine ((((Lp.memLp fw).locallyIntegrable (by norm_num)).integrableOn_isCompact
        hK).norm.const_mul C).mono'
        ((hq_tg n).1.continuous.aestronglyMeasurable.mul
          (Lp.memLp fw).aestronglyMeasurable).restrict (.of_forall fun ξ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq_bound n ξ) (norm_nonneg _))
    have hae : ((hm.toLp (q n) • fw : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ q n ξ * (fw : E → ℂ) ξ :=
      MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq (hm.toLp (q n) • fw) hgw_loc
        fun φ ↦ by
          rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq (hq_tg n),
            MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply (hq_tg n)]
          exact integral_congr_ae (.of_forall fun ξ ↦ by simp [smul_eq_mul, mul_left_comm])
    refine integral_congr_ae (hae.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ, norm_mul, Real.rpow_two, mul_pow])
  simp_rw [hnorm_eq]
  have hfw_int : Integrable (fun ξ : E ↦ ‖(fw : E → ℂ) ξ‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp fw).integrable_norm_rpow (by norm_num) (by norm_num)
  have hsq : Tendsto (fun n ↦ ∫ ξ : E, ‖q n ξ‖ ^ 2 * ‖(fw : E → ℂ) ξ‖ ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ C ^ 2 * ‖(fw : E → ℂ) ξ‖ ^ 2)
      (fun n ↦ ((hq_tg n).1.continuous.norm.pow 2).aestronglyMeasurable.mul
        ((Lp.memLp fw).norm.aestronglyMeasurable.pow 2)) (hfw_int.const_mul (C ^ 2))
      (fun n ↦ .of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq_bound n ξ) 2)
          (sq_nonneg _))
      (.of_forall fun ξ ↦ by
        simpa using ((hq_lim ξ).pow 2).mul (tendsto_const_nhds (x := ‖(fw : E → ℂ) ξ‖ ^ 2)))
  simpa using hsq.sqrt

private def translateBesselShiftDeriv {s : ℝ} (v : H^{s}(E)) (w : E) (t : ℝ) : H^{s - 1}(E) :=
  let hm : MemLp (shiftDerivWeight w t) ⊤ volume :=
    memLp_top_of_bound (shiftDerivWeight_tg w t).1.continuous.aestronglyMeasurable
      (2 * Real.pi * ‖w‖) (.of_forall (shiftDerivWeight_bound w t))
  BesselPotentialSpace.ofLp (s - 1) (𝓕⁻ (hm.toLp (shiftDerivWeight w t) • fourierWeightLp v))

private lemma weighted_fourier_translateBesselShiftDeriv {s : ℝ} (v : H^{s}(E)) (w : E) (t : ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ))
        (𝓕 ((translateBesselShiftDeriv v w t : H^{s - 1}(E)) : 𝓢'(E, ℂ))) =
      TemperedDistribution.smulLeftCLM ℂ (shiftDerivWeight w t) (fourierWeightLp v : 𝓢'(E, ℂ)) := by
  rw [← fourierWeightLp_toTemperedDistribution]
  simp only [translateBesselShiftDeriv, fourierWeightLp, BesselPotentialSpace.toLp_ofLp,
    FourierTransform.fourier_fourierInv_eq]
  rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq (shiftDerivWeight_tg w t)]

private lemma fourier_sub_one_weight_term {s : ℝ} (v : H^{s}(E)) (y : E) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ))
        (𝓕 ((translateBessel v y : H^{s}(E)) : 𝓢'(E, ℂ))) =
      TemperedDistribution.smulLeftCLM ℂ (phaseFn y * brInv) (fourierWeightLp v : 𝓢'(E, ℂ)) := by
  rw [fourier_translateBessel_toDistr,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (phaseFn_tg y) (by fun_prop),
    fourierWeightLp_toTemperedDistribution,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) ((phaseFn_tg y).mul brInv_tg)]
  refine DFunLike.congr_fun (congrArg (TemperedDistribution.smulLeftCLM ℂ) ?_) (𝓕 (v : 𝓢'(E, ℂ)))
  ext ξ; simp only [Pi.mul_apply, brInv, japaneseBracket_rpow_eq]
  have h1 : (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [h1]; push_cast; ring

/-- **Time-shift regularity in Bessel potential spaces (`E`-polymorphic)**:
for any finite-dimensional real inner product space `E`, any `s : ℝ`, `v : H^{s}(E)`, and velocity
`w : E`, the shifted curve `t ↦ translateBessel v (t • w)` belongs to
`C(ℝ; H^{s}(E)) ∩ C^1(ℝ; H^{s-1}(E))`. -/
theorem continuous_and_contDiff_one_translate_besselPotentialSpace {s : ℝ} (v : H^{s}(E)) (w : E) :
    Continuous (fun t : ℝ ↦ translateBessel v (t • w)) ∧
    ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s) (translateBessel v (t • w)))
    := by
  let fw : Lp ℂ 2 (volume : Measure E) := fourierWeightLp v
  let F : ℝ → H^{s - 1}(E) :=
    fun t ↦ sobolevEmbed (by linarith : s - 1 ≤ s) (translateBessel v (t • w))
  have hcont_Hs : Continuous (fun t : ℝ ↦ translateBessel v (t • w)) := by
    rw [continuous_iff_seqContinuous]; intro tn t₀ htn; rw [tendsto_iff_norm_sub_tendsto_zero]
    let g : ℕ → E → ℂ := fun n ↦ phaseFn (tn n • w) - phaseFn (t₀ • w)
    refine tendsto_norm_zero_of_weighted_fourier 2
      (fun n ↦ translateBessel v (tn n • w) - translateBessel v (t₀ • w)) fw g
      (fun n ↦ (phaseFn_tg _).sub (phaseFn_tg _))
      (fun n ξ ↦ (norm_sub_le _ _).trans (by
        rw [phaseFn, phaseFn, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        norm_num))
      (fun ξ ↦ by
        have hc : Continuous (fun t : ℝ ↦ ‖phaseFn (t • w) ξ - phaseFn (t₀ • w) ξ‖) := by
          dsimp [phaseFn]; fun_prop
        simpa only [g, Pi.sub_apply, Function.comp_def, sub_self, norm_zero] using
          (hc.tendsto t₀).comp htn)
      (fun n ↦ by
        rw [BesselPotentialSpace.toDistr_sub, fourier_sub_td, map_sub,
          weighted_fourier_translateBessel, weighted_fourier_translateBessel,
          smulLeftCLM_sub_apply (phaseFn_tg _) (phaseFn_tg _)])
  have hderiv : ∀ t₀ : ℝ, HasDerivAt F (translateBesselShiftDeriv v w t₀) t₀ := by
    intro t₀
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero,
      Filter.tendsto_iff_seq_tendsto]
    intro hn hhn; rw [tendsto_nhdsWithin_iff] at hhn
    let h' : ℕ → ℝ := fun n ↦ if hn n = 0 then 1 else hn n
    have hh'_ne : ∀ n, h' n ≠ 0 := fun n ↦ by dsimp [h']; split_ifs with h0 <;> simp [h0]
    have hh'_ev : ∀ᶠ n in atTop, h' n = hn n := by
      filter_upwards [hhn.2] with n hne
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
      dsimp [h']; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
    let q : ℕ → E → ℂ := fun n ↦
      (fun _ ↦ (((h' n)⁻¹ : ℝ) : ℂ)) *
        (phaseFn ((t₀ + h' n) • w) * brInv - phaseFn (t₀ • w) * brInv) -
        shiftDerivWeight w t₀
    have hq_tg : ∀ n, (q n).HasTemperateGrowth := fun n ↦
      ((Function.HasTemperateGrowth.const _).mul
        (((phaseFn_tg _).mul brInv_tg).sub ((phaseFn_tg _).mul brInv_tg))).sub
        (shiftDerivWeight_tg w t₀)
    have hq_bound : ∀ n ξ, ‖q n ξ‖ ≤ 4 * Real.pi * ‖w‖ := fun n ξ ↦ by
      let α : ℝ := 2 * Real.pi * inner ℝ ξ w
      have hα_abs : |α| ≤ 2 * Real.pi * ‖w‖ * ‖ξ‖ := by
        dsimp [α]; rw [abs_mul, abs_of_pos Real.two_pi_pos, real_inner_comm]
        calc 2 * Real.pi * |inner ℝ w ξ| ≤ 2 * Real.pi * (‖w‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w ξ) Real.two_pi_pos.le
          _ = 2 * Real.pi * ‖w‖ * ‖ξ‖ := by ring
      have hdiff : phaseFn ((t₀ + h' n) • w) ξ - phaseFn (t₀ • w) ξ =
          phaseFn (t₀ • w) ξ * (Complex.exp (((h' n * α : ℝ) : ℂ) * Complex.I) - 1) := by
        dsimp [phaseFn]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
        dsimp [α]; rw [add_smul, inner_add_right, inner_smul_right, inner_smul_right]
        push_cast; ring
      have hstep : ‖(((h' n)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (((h' n * α : ℝ) : ℂ) * Complex.I) - 1)‖ ≤ |α| := by
        have hsin : ‖Complex.exp (((h' n * α : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |h' n * α| := by
          simpa [mul_comm Complex.I, Real.norm_eq_abs] using
            Real.norm_exp_I_mul_ofReal_sub_one_le (x := h' n * α)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        calc |h' n|⁻¹ * ‖Complex.exp (((h' n * α : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ |h' n|⁻¹ * |h' n * α| :=
              mul_le_mul_of_nonneg_left hsin (inv_nonneg.mpr (abs_nonneg _))
          _ = |α| := by
              rw [abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (hh'_ne n)), one_mul]
      have hq_fact : q n ξ =
          (phaseFn (t₀ • w) ξ * ((((h' n)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (((h' n * α : ℝ) : ℂ) * Complex.I) - 1) - ((α : ℝ) : ℂ) * Complex.I)) *
            brInv ξ := by
        simp only [q, Pi.sub_apply, Pi.mul_apply, shiftDerivWeight]
        rw [← sub_mul, hdiff]; dsimp [α]; rw [real_inner_comm ξ w]; push_cast; ring
      have hbr_nn : 0 ≤ (japaneseBracket ξ)⁻¹ := inv_nonneg.mpr (japaneseBracket_pos ξ).le
      have hbr_le : ‖ξ‖ * (japaneseBracket ξ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (japaneseBracket_pos ξ)]; exact norm_le_japaneseBracket ξ
      have hq_norm1 : ‖q n ξ‖ ≤ 2 * |α| * (japaneseBracket ξ)⁻¹ := by
        rw [hq_fact, norm_mul, norm_mul, phaseFn, Complex.norm_exp_ofReal_mul_I, one_mul, brInv,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos ξ).le _),
          Real.rpow_neg_one]
        refine mul_le_mul_of_nonneg_right ?_ hbr_nn
        have h2 : ‖((α : ℝ) : ℂ) * Complex.I‖ = |α| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        linarith [norm_sub_le ((((h' n)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (((h' n * α : ℝ) : ℂ) * Complex.I) - 1)) (((α : ℝ) : ℂ) * Complex.I),
          hstep, h2]
      calc ‖q n ξ‖ ≤ 2 * |α| * (japaneseBracket ξ)⁻¹ := hq_norm1
        _ ≤ 2 * (2 * Real.pi * ‖w‖ * ‖ξ‖) * (japaneseBracket ξ)⁻¹ := by gcongr
        _ = (4 * Real.pi * ‖w‖) * (‖ξ‖ * (japaneseBracket ξ)⁻¹) := by ring
        _ ≤ (4 * Real.pi * ‖w‖) * 1 := mul_le_mul_of_nonneg_left hbr_le (by positivity)
        _ = 4 * Real.pi * ‖w‖ := mul_one _
    have hten' : Tendsto (fun n ↦
        ‖(h' n)⁻¹ • (F (t₀ + h' n) - F t₀) - translateBesselShiftDeriv v w t₀‖) atTop (𝓝 0) := by
      refine tendsto_norm_zero_of_weighted_fourier (4 * Real.pi * ‖w‖) _ fw q hq_tg hq_bound
        (fun ξ ↦ ?_) (fun n ↦ ?_)
      · have hderiv_exp : HasDerivAt (fun t : ℝ ↦ phaseFn (t • w) ξ)
            ((((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ w ξ : ℝ) : ℂ)) *
              phaseFn (t₀ • w) ξ) t₀ := by
          have hlin : HasDerivAt (fun t : ℝ ↦
              (((2 * Real.pi * inner ℝ ξ (t • w) : ℝ) : ℂ) * Complex.I))
              (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ w ξ : ℝ) : ℂ)) t₀ := by
            rw [show (fun t : ℝ ↦ (((2 * Real.pi * inner ℝ ξ (t • w) : ℝ) : ℂ) * Complex.I)) =
                fun t : ℝ ↦ (t : ℂ) *
                  (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ w ξ : ℝ) : ℂ)) from by
              ext t; rw [inner_smul_right, real_inner_comm ξ w]; push_cast; ring]
            simpa using (Complex.ofRealCLM.hasDerivAt).mul_const _
          simpa [phaseFn, mul_comm] using hlin.cexp
        have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_exp).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hhn.1.congr' (hh'_ev.mono fun _ h ↦ h.symm),
            .of_forall hh'_ne⟩)
        have h1 : Tendsto (fun n ↦
            ‖(((h' n)⁻¹ : ℝ) : ℂ) * (phaseFn ((t₀ + h' n) • w) ξ - phaseFn (t₀ • w) ξ) -
              (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ w ξ : ℝ) : ℂ)) *
                phaseFn (t₀ • w) ξ‖ * ‖brInv ξ‖) atTop (𝓝 0) := by
          simpa [Complex.real_smul, mul_assoc] using
            (tendsto_iff_norm_sub_tendsto_zero.mp hsl).mul tendsto_const_nhds
        refine h1.congr fun n ↦ ?_
        rw [← norm_mul]; congr 1; simp only [q, Pi.sub_apply, Pi.mul_apply, shiftDerivWeight]; ring
      · have hsub1 :
            (((h' n)⁻¹ • (F (t₀ + h' n) - F t₀) -
              translateBesselShiftDeriv v w t₀ : H^{s - 1}(E)) : 𝓢'(E, ℂ)) =
            (((h' n)⁻¹ : ℝ) : ℂ) •
                (((translateBessel v ((t₀ + h' n) • w) : H^{s}(E)) : 𝓢'(E, ℂ)) -
                  ((translateBessel v (t₀ • w) : H^{s}(E)) : 𝓢'(E, ℂ))) -
              ((translateBesselShiftDeriv v w t₀ : H^{s - 1}(E)) : 𝓢'(E, ℂ)) := by
          dsimp only [F]
          rw [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_smul,
            BesselPotentialSpace.toDistr_sub, sobolevEmbed_toDistr, sobolevEmbed_toDistr,
            ← Complex.coe_smul]
        rw [hsub1, fourier_sub_td, fourier_smul_td, fourier_sub_td, map_sub, map_smul, map_sub,
          fourier_sub_one_weight_term, fourier_sub_one_weight_term,
          weighted_fourier_translateBesselShiftDeriv,
          smulLeftCLM_sub_apply ((phaseFn_tg _).mul brInv_tg) ((phaseFn_tg _).mul brInv_tg),
          smulLeftCLM_smul_apply (((phaseFn_tg _).mul brInv_tg).sub ((phaseFn_tg _).mul brInv_tg)),
          smulLeftCLM_sub_apply ((Function.HasTemperateGrowth.const _).mul
            (((phaseFn_tg _).mul brInv_tg).sub ((phaseFn_tg _).mul brInv_tg)))
            (shiftDerivWeight_tg w t₀)]
    exact hten'.congr' (hh'_ev.mono fun n h ↦
      congrArg (fun r : ℝ ↦ ‖r⁻¹ • (F (t₀ + r) - F t₀) - translateBesselShiftDeriv v w t₀‖) h)
  have hcont_deriv : Continuous (fun t : ℝ ↦ translateBesselShiftDeriv v w t) := by
    rw [continuous_iff_seqContinuous]; intro tn t₀ htn; rw [tendsto_iff_norm_sub_tendsto_zero]
    let q : ℕ → E → ℂ := fun n ↦ shiftDerivWeight w (tn n) - shiftDerivWeight w t₀
    refine tendsto_norm_zero_of_weighted_fourier (4 * Real.pi * ‖w‖)
      (fun n ↦ translateBesselShiftDeriv v w (tn n) - translateBesselShiftDeriv v w t₀) fw q
      (fun n ↦ (shiftDerivWeight_tg w (tn n)).sub (shiftDerivWeight_tg w t₀))
      (fun n ξ ↦ (norm_sub_le _ _).trans (by
        linarith [shiftDerivWeight_bound w (tn n) ξ, shiftDerivWeight_bound w t₀ ξ]))
      (fun ξ ↦ by
        have hc : Continuous (fun t : ℝ ↦ ‖shiftDerivWeight w t ξ - shiftDerivWeight w t₀ ξ‖) := by
          dsimp [shiftDerivWeight, phaseFn]; fun_prop
        simpa only [q, Pi.sub_apply, Function.comp_def, sub_self, norm_zero] using
          (hc.tendsto t₀).comp htn)
      (fun n ↦ by
        rw [BesselPotentialSpace.toDistr_sub, fourier_sub_td, map_sub,
          weighted_fourier_translateBesselShiftDeriv, weighted_fourier_translateBesselShiftDeriv,
          smulLeftCLM_sub_apply (shiftDerivWeight_tg w _) (shiftDerivWeight_tg w _)])
  exact ⟨hcont_Hs, contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (translateBesselShiftDeriv v w t),
      (ContinuousLinearMap.toSpanSingletonLIE ℝ H^{s - 1}(E)).continuous.comp hcont_deriv,
      fun t ↦ (hderiv t).hasFDerivAt⟩⟩

private lemma fourier_compCLMOfContinuousLinearEquiv_precomp (g : E ≃L[ℝ] E) (W : 𝓢'(E, ℂ)) :
    let A : E ≃L[ℝ] E := ContinuousLinearEquiv.adjointEquiv g
    let JA : ℝ := |LinearMap.det (A : E →ₗ[ℝ] E)|
    ∀ φ : 𝓢(E, ℂ),
      𝓕 (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm)
          W) φ =
        (JA : ℂ) •
          (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A)
            (𝓕 W)) φ := by
  intro A JA φ
  have hJA_ne : JA ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  rw [TemperedDistribution.fourier_apply, td_precomp_apply, td_precomp_apply,
    TemperedDistribution.fourier_apply, smul_eq_mul]
  have hfour : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm (𝓕 φ) =
      (JA : ℂ) • 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φ) := by
    ext y
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      smul_apply, SchwartzMap.fourier_coe]
    have hadj : ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y = g.symm y := by
      have hs : (A.symm : E →L[ℝ] E) = ContinuousLinearMap.adjoint (g.symm : E →L[ℝ] E) := by
        ext v; exact ContinuousLinearEquiv.adjointEquiv_symm_apply g v
      rw [hs, ContinuousLinearMap.adjoint_adjoint]; rfl
    change (𝓕 (φ : E → ℂ)) (g.symm y) = (JA : ℂ) • 𝓕 ((φ : E → ℂ) ∘ A) y
    rw [A.fourier_comp (φ : E → ℂ) y, hadj, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hJA_ne)]
  rw [hfour, map_smul, smul_eq_mul]

private lemma linearPullback_memSobolev_and_bound (g : E ≃L[ℝ] E) (s : ℝ) (u : H^{s}(E)) :
    let A : E ≃L[ℝ] E := ContinuousLinearEquiv.adjointEquiv g
    let JA : ℝ := |LinearMap.det (A : E →ₗ[ℝ] E)|
    let M : ℝ := max ‖(A : E →L[ℝ] E)‖ ‖(A.symm : E →L[ℝ] E)‖ + 1
    let C : ℝ := (M ^ 2) ^ (|s| / 2) * Real.sqrt JA
    ∃ G : Lp ℂ 2 (volume : Measure E),
      TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (𝓕 (PointwiseConvergenceCLM.precomp ℂ
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm) u.toDistr)) =
        (G : 𝓢'(E, ℂ)) ∧
      ‖G‖ ≤ C * ‖u‖ := by
  intro A JA M C
  have hJA_pos : 0 < JA := abs_pos.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hM1 : 1 ≤ M := by
    dsimp [M]; linarith [norm_nonneg (A : E →L[ℝ] E),
      le_max_left ‖(A : E →L[ℝ] E)‖ ‖(A.symm : E →L[ℝ] E)‖]
  have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith
  let fu : Lp ℂ 2 (volume : Measure E) := fourierWeightLp u
  have hdet_inv : |(LinearMap.det (A.symm : E →ₗ[ℝ] E))⁻¹| = JA := by
    have hmul : LinearMap.det (A.symm : E →ₗ[ℝ] E) * LinearMap.det (A : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp, show (A.symm : E →ₗ[ℝ] E).comp (A : E →ₗ[ℝ] E) = LinearMap.id
        from LinearMap.ext fun v ↦ A.symm_apply_apply v, LinearMap.det_id]
    rw [inv_eq_of_mul_eq_one_right hmul]
  have hmap : (volume : Measure E).map A.symm =
      ENNReal.ofReal |(LinearMap.det (A.symm : E →ₗ[ℝ] E))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' _).ne_zero
  have hfu_comp : MemLp (fun ξ : E ↦ (fu : E → ℂ) (A.symm ξ)) 2 volume :=
    (A.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff).mp <| by
      change MemLp (fu : E → ℂ) 2 (volume.map A.symm)
      rw [hmap]; exact (Lp.memLp fu).smul_measure ENNReal.ofReal_ne_top
  have hweight : ∀ ξ : E,
      (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (M ^ 2) ^ (|s| / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) := fun ξ ↦ by
    have hM_left : ‖(A : E →L[ℝ] E)‖ ≤ M := (le_max_left _ _).trans (by dsimp [M]; linarith)
    have hM_right : ‖(A.symm : E →L[ℝ] E)‖ ≤ M := (le_max_right _ _).trans (by dsimp [M]; linarith)
    have h1 : ‖ξ‖ ≤ M * ‖A.symm ξ‖ :=
      calc ‖ξ‖ = ‖A (A.symm ξ)‖ := by rw [A.apply_symm_apply]
        _ ≤ ‖(A : E →L[ℝ] E)‖ * ‖A.symm ξ‖ := (A : E →L[ℝ] E).le_opNorm _
        _ ≤ M * ‖A.symm ξ‖ := mul_le_mul_of_nonneg_right hM_left (norm_nonneg _)
    have h2 : ‖A.symm ξ‖ ≤ M * ‖ξ‖ :=
      ((A.symm : E →L[ℝ] E).le_opNorm _).trans (mul_le_mul_of_nonneg_right hM_right (norm_nonneg _))
    have hb1 : 1 + ‖ξ‖ ^ 2 ≤ M ^ 2 * (1 + ‖A.symm ξ‖ ^ 2) := by
      nlinarith [norm_nonneg ξ, norm_nonneg (A.symm ξ), sq_nonneg ‖ξ‖, sq_nonneg ‖A.symm ξ‖]
    have hb2 : 1 + ‖A.symm ξ‖ ^ 2 ≤ M ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      nlinarith [norm_nonneg ξ, norm_nonneg (A.symm ξ), sq_nonneg ‖ξ‖, sq_nonneg ‖A.symm ξ‖]
    by_cases hs : 0 ≤ s
    · calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
          ≤ (M ^ 2 * (1 + ‖A.symm ξ‖ ^ 2)) ^ (s / 2) :=
            Real.rpow_le_rpow (by positivity) hb1 (by linarith)
        _ = (M ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (M ^ 2) ^ (|s| / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hM2_ge1 (by rw [abs_of_nonneg hs])) (by positivity)
    · push Not at hs
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by linarith : s / 2 ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (M ^ 2) ^ (-(s / 2)))
      rw [← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
        one_mul] at hmul
      rwa [show -(s / 2) = |s| / 2 by rw [abs_of_neg hs]; ring] at hmul
  let wQ : E → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hwQ_tg : wQ.HasTemperateGrowth := by
    have h1 : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)).HasTemperateGrowth := by fun_prop
    have h2 : (fun ξ : E ↦ (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2)).HasTemperateGrowth :=
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := E) (-s / 2)).comp
        (A.symm : E →L[ℝ] E).hasTemperateGrowth
    rw [show wQ = fun ξ : E ↦ ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
        ((((1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) from by ext ξ; dsimp [wQ]; push_cast; ring]
    exact (Complex.hasTemperateGrowth_ofReal.comp h1).mul
      (Complex.hasTemperateGrowth_ofReal.comp h2)
  have hwQ_bound : ∀ ξ : E, ‖wQ ξ‖ ≤ (M ^ 2) ^ (|s| / 2) := fun ξ ↦ by
    dsimp [wQ]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2)
        ≤ ((M ^ 2) ^ (|s| / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2)) *
            (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2) :=
          mul_le_mul_of_nonneg_right (hweight ξ) (by positivity)
      _ = (M ^ 2) ^ (|s| / 2) *
            ((1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2)) := by ring
      _ = (M ^ 2) ^ (|s| / 2) := by
          rw [← Real.rpow_add (by positivity), show s / 2 + -s / 2 = 0 by ring,
            Real.rpow_zero, mul_one]
  let wQLp : Lp ℂ ⊤ (volume : Measure E) :=
    (memLp_top_of_bound hwQ_tg.1.continuous.aestronglyMeasurable ((M ^ 2) ^ (|s| / 2))
      (.of_forall hwQ_bound)).toLp wQ
  let rhsLp : Lp ℂ 2 (volume : Measure E) :=
    wQLp • hfu_comp.toLp (fun ξ ↦ (fu : E → ℂ) (A.symm ξ))
  refine ⟨rhsLp, ?_, ?_⟩
  · ext φ
    let ψ : 𝓢(E, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      fourier_compCLMOfContinuousLinearEquiv_precomp g u.toDistr, td_precomp_apply]
    change (JA : ℂ) • (𝓕 (u : 𝓢'(E, ℂ))) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ) =
      (rhsLp : 𝓢'(E, ℂ)) φ
    have hfu_eq : (𝓕 (u : 𝓢'(E, ℂ))) =
        TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
          (fu : 𝓢'(E, ℂ)) := by
      rw [fourierWeightLp_toTemperedDistribution,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
      have h1 : ((fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
          fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun _ ↦ 1 := by
        ext ξ; simp only [Pi.mul_apply]; norm_cast
        rw [← Real.rpow_add (by positivity), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
      rw [h1, TemperedDistribution.smulLeftCLM_const, one_smul]
    have hA_pre : (𝓕 (u : 𝓢'(E, ℂ))) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ) =
        ∫ ξ : E, (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ) ξ *
          (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (fu : E → ℂ) ξ := by
      rw [hfu_eq, TemperedDistribution.smulLeftCLM_apply_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]; ring
    have hJA_c : (JA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJA_pos.ne'
    have hcov := integral_map_equiv (μ := (volume : Measure E))
      A.symm.toHomeomorph.toMeasurableEquiv
      (fun ξ : E ↦ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ) ξ *
        (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (fu : E → ℂ) ξ)
    have hcov' :
        (∫ ξ : E, (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ) ξ *
            (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (fu : E → ℂ) ξ) =
          (JA : ℂ)⁻¹ * ∫ η : E, ψ η * (((1 + ‖A.symm η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
            (fu : E → ℂ) (A.symm η) := by
      have hcov1 :
          (∫ η : E, ψ η * (((1 + ‖A.symm η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (fu : E → ℂ) (A.symm η)) =
            ∫ ξ : E, (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ψ) ξ *
              (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (fu : E → ℂ) ξ
                ∂Measure.map (⇑A.symm) volume := by
        simpa [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
          SchwartzMap.compCLMOfContinuousLinearEquiv_apply, A.apply_symm_apply] using hcov.symm
      rw [hcov1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hdet_inv,
        Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hJA_c, one_mul]
    rw [hA_pre, hcov', smul_eq_mul, MeasureTheory.Lp.toTemperedDistribution_smul_eq hwQ_tg,
      TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply,
      ← mul_assoc, mul_inv_cancel₀ hJA_c, one_mul]
    refine integral_congr_ae (hfu_comp.coeFn_toLp.mono fun η hη ↦ ?_)
    dsimp only; rw [hη, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hwQ_tg, smul_eq_mul]
    dsimp only [ψ, wQ]
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]; push_cast; ring
  · have hnorm_comp : ‖hfu_comp.toLp (fun ξ ↦ (fu : E → ℂ) (A.symm ξ))‖ = Real.sqrt JA * ‖fu‖ := by
      rw [Lp.norm_toLp]
      change (eLpNorm ((fu : E → ℂ) ∘ (A.symm : E → E)) 2 volume).toReal = _
      rw [MeasureTheory.Measure.eLpNorm_comp_continuousLinearEquiv volume (fu : E → ℂ) A.symm 2,
        hdet_inv, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hJA_pos.le,
        show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow, ← Lp.norm_def]
    have hm_norm : ‖wQLp‖ ≤ (M ^ 2) ^ (|s| / 2) := by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
        (eLpNorm_le_of_ae_bound hwQ_tg.1.continuous.aestronglyMeasurable
          (.of_forall hwQ_bound)).trans (by simp)).trans_eq (ENNReal.toReal_ofReal (by positivity))
    calc ‖rhsLp‖ ≤ ‖wQLp‖ * ‖hfu_comp.toLp (fun ξ ↦ (fu : E → ℂ) (A.symm ξ))‖ := Lp.norm_smul_le _ _
      _ ≤ (M ^ 2) ^ (|s| / 2) * (Real.sqrt JA * ‖fu‖) := by rw [hnorm_comp]; gcongr
      _ = C * ‖u‖ := by dsimp [C, fu]; rw [norm_fourierWeightLp_eq]; ring

private lemma memSobolev_linearPullback (g : E ≃L[ℝ] E) (s : ℝ) (u : H^{s}(E)) :
    TemperedDistribution.MemSobolev s 2
      (PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm)
        u.toDistr) := by
  obtain ⟨G, hG, _⟩ := linearPullback_memSobolev_and_bound g s u
  exact TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr ⟨G, hG⟩

/-- Pullback `x ↦ u(g x)` of a Bessel potential function along a continuous linear automorphism
`g : E ≃L[ℝ] E`, as a continuous linear map `H^{s}(E) →L[ℂ] H^{s}(E)`. -/
def linearPullbackBessel (g : E ≃L[ℝ] E) (s : ℝ) : H^{s}(E) →L[ℂ] H^{s}(E) :=
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.adjointEquiv g
  let C : ℝ :=
    ((max ‖(A : E →L[ℝ] E)‖ ‖(A.symm : E →L[ℝ] E)‖ + 1) ^ 2) ^ (|s| / 2) *
      Real.sqrt |LinearMap.det (A : E →ₗ[ℝ] E)|
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memSobolev_linearPullback g s u).toBesselPotentialSpace
      map_add' := fun u v ↦ by
        apply BesselPotentialSpace.ext
        rw [(memSobolev_linearPullback g s (u + v)).toBesselPotentialSpace_toDistr,
          BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_add,
          (memSobolev_linearPullback g s u).toBesselPotentialSpace_toDistr,
          (memSobolev_linearPullback g s v).toBesselPotentialSpace_toDistr]
        ext φ; rfl
      map_smul' := fun c u ↦ by
        apply BesselPotentialSpace.ext
        rw [RingHom.id_apply,
          (memSobolev_linearPullback g s (c • u)).toBesselPotentialSpace_toDistr,
          BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul,
          (memSobolev_linearPullback g s u).toBesselPotentialSpace_toDistr]
        ext φ; rfl }
    C
    (fun u ↦ by
      obtain ⟨G, hG, hnorm⟩ := linearPullback_memSobolev_and_bound g s u
      have heq : ‖(memSobolev_linearPullback g s u).toBesselPotentialSpace‖ = ‖G‖ :=
        BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq <| by
          rw [(memSobolev_linearPullback g s u).toBesselPotentialSpace_toDistr, hG]
      exact heq.le.trans hnorm)

@[simp]
theorem linearPullbackBessel_toDistr (g : E ≃L[ℝ] E) (s : ℝ) (u : H^{s}(E)) :
    ((linearPullbackBessel g s u : H^{s}(E)) : 𝓢'(E, ℂ)) =
      PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm)
        u.toDistr :=
  (memSobolev_linearPullback g s u).toBesselPotentialSpace_toDistr

/-- **Local slice regularity `C(ℝ; H^s_loc(ℝ)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ))` for 1D affine pullbacks**:
for any `u₀ : 𝓢'(ℝ, ℂ)` with `u₀ ∈ H^s_loc(ℝ)`, `a ≠ 0`, `b : ℝ`, and any smooth compactly
supported cutoff `ψ : 𝓓((⊤ : Opens ℝ), ℝ)`, the cutoff slice curve
`t ↦ (memDistributionSobolevLoc_affinePullback1D (b := b * t) ha u₀ hsob ψ).toBesselPotentialSpace`
is `Continuous` into `H^s(ℝ)` and `ContDiff ℝ 1` after embedding into `H^{s - 1}(ℝ)`. -/
theorem continuous_and_contDiff_one_cutoff_affinePullback1D {s a b : ℝ} (ha : a ≠ 0)
    (u₀ : 𝓢'(ℝ, ℂ))
    (hsob : MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Continuous (fun t : ℝ ↦
      (memDistributionSobolevLoc_affinePullback1D (b :=
        b * t) ha u₀ hsob ψ).toBesselPotentialSpace) ∧
    ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s)
      (memDistributionSobolevLoc_affinePullback1D (b := b * t) ha u₀ hsob ψ).toBesselPotentialSpace)
    := by
  let dil : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)
  have hdil_symm : ∀ y : ℝ, dil.symm y = a⁻¹ * y := fun y ↦ by simp [dil, mul_comm]
  let curve : ℝ → H^{s}(ℝ) := fun t ↦
    (memDistributionSobolevLoc_affinePullback1D (b := b * t) ha u₀ hsob ψ).toBesselPotentialSpace
  let ψs : 𝓢(ℝ, ℂ) := toSchwartzComplex ψ
  let Jc : ℂ := ((|LinearMap.det (dil : ℝ →ₗ[ℝ] ℝ)|⁻¹ : ℝ) : ℂ)
  have hlocal : ∀ t₀ : ℝ, ∃ f₀ : ℝ → H^{s}(ℝ),
      (∀ t ∈ Metric.ball t₀ 1, f₀ t = curve t) ∧
      Continuous f₀ ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s) (f₀ t)) := by
    intro t₀
    obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := |a| * max R₀ 0 + |b| * (|t₀| + 1) + 1
    obtain ⟨χ_fun, hχ_cd, _, hχ_eq1, hχ_supp, _⟩ :=
      (isCompact_closedBall (0 : ℝ) R).exists_contDiff_cutoff
        (Metric.isOpen_ball (x := (0 : ℝ)) (ε := R + 1))
        (Metric.closedBall_subset_ball (by linarith))
    let χ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨χ_fun, hχ_cd, hχ_supp, fun _ _ ↦ trivial⟩
    have hχ_one : ∀ y ∈ Metric.closedBall (0 : ℝ) R, χ y = 1 := fun y hy ↦
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ_eq1 hy)))
    let vχ : H^{s}(ℝ) := (hsob χ).toBesselPotentialSpace
    let f₀ : ℝ → H^{s}(ℝ) := fun t ↦
      Jc • BesselPotentialSpace.smulLeftCLM s ψs
        (linearPullbackBessel dil s (translateBessel vχ (b * t)))
    have hcurve_eq : ∀ t ∈ Metric.ball t₀ 1, f₀ t = curve t := fun t ht ↦ by
      have ht_bound : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smulLeftCLM,
        linearPullbackBessel_toDistr,
        (memDistributionSobolevLoc_affinePullback1D (b :=
          b * t) ha u₀ hsob ψ).toBesselPotentialSpace_toDistr]
      ext φ
      rw [smul_apply, smul_eq_mul, TemperedDistribution.smulLeftCLM_apply_apply,
        td_precomp_apply, translateBessel_apply, (hsob χ).toBesselPotentialSpace_toDistr,
        realCutoffTempered_apply, realCutoffTempered_apply,
        Distribution.complexPairing_apply, Distribution.complexPairing_apply]
      have harg_test : ∀ L : ℂ →L[ℝ] ℝ,
          dil.transportTestFunction (mapsTo_univ _ _)
            (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := b * t / a)
              (mapsTo_univ _ _)
              (TestFunction.postcompCLM (Ω := (⊤ : Opens ℝ)) (𝕜 := ℝ) L
                (smulCutoffTest ψ φ))) =
            TestFunction.postcompCLM (Ω := (⊤ : Opens ℝ)) (𝕜 := ℝ) L
              (smulCutoffTest χ
                (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dil.symm)
                  (SchwartzMap.smulLeftCLM ℂ (ψs : ℝ → ℂ) φ)).compSubConstCLM ℂ (b * t))) := by
        intro L; ext y
        simp only [ContinuousLinearEquiv.transportTestFunction_apply,
          TauCeti.translateTestFunction_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
          smulCutoffTest_apply, SchwartzMap.compSubConstCLM_apply,
          SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
          SchwartzMap.smulLeftCLM_apply_apply ψs.hasTemperateGrowth, smul_eq_mul, hdil_symm]
        dsimp only [ψs]
        rw [toSchwartzComplex_apply]
        rw [show a⁻¹ * y - b * t / a = a⁻¹ * (y - b * t) by field_simp [ha]]
        by_cases hx : a⁻¹ * (y - b * t) ∈ tsupport (ψ : ℝ → ℝ)
        · have hx_bound : |a⁻¹ * (y - b * t)| ≤ max R₀ 0 := by
            have hmem := hR₀ hx
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
            exact hmem.trans (le_max_left R₀ 0)
          have hy_mem : y ∈ Metric.closedBall (0 : ℝ) R := by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
            have hy_eq : y = a * (a⁻¹ * (y - b * t)) + b * t := by field_simp [ha]; ring
            calc |y| = |a * (a⁻¹ * (y - b * t)) + b * t| := congrArg abs hy_eq
              _ ≤ |a * (a⁻¹ * (y - b * t))| + |b * t| := abs_add_le _ _
              _ = |a| * |a⁻¹ * (y - b * t)| + |b| * |t| := by rw [abs_mul a, abs_mul b]
              _ ≤ |a| * max R₀ 0 + |b| * (|t₀| + 1) := by gcongr
              _ ≤ R := by dsimp [R]; linarith
          rw [hχ_one y hy_mem, Complex.ofReal_one, one_mul]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have haff_apply : ∀ η : 𝓓((⊤ : Opens ℝ), ℝ),
          affinePullback1D ha (b * t) (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀) η =
            |LinearMap.det (dil : ℝ →ₗ[ℝ] ℝ)|⁻¹ •
              (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
                (dil.transportTestFunction (mapsTo_univ _ _)
                  (TauCeti.translateTestFunction (h := b * t / a) (mapsTo_univ _ _) η)) :=
                    fun η ↦ by
        change globalPullback dil (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
            (TauCeti.translateTestFunction (h := b * t / a) (mapsTo_univ _ _) η) = _
        rw [globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply]
      rw [haff_apply, haff_apply, harg_test Complex.reCLM, harg_test Complex.imCLM]
      dsimp only [Jc]; rw [Complex.real_smul, Complex.real_smul]; ring
    have hshift := continuous_and_contDiff_one_translate_besselPotentialSpace vχ b
    let T_s : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
      Jc • ((BesselPotentialSpace.smulLeftCLM s ψs).comp (linearPullbackBessel dil s))
    let T_s1 : H^{s - 1}(ℝ) →L[ℂ] H^{s - 1}(ℝ) :=
      Jc • ((BesselPotentialSpace.smulLeftCLM (s - 1) ψs).comp (linearPullbackBessel dil (s - 1)))
    have hf₀_emb_eq : (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s) (f₀ t)) =
        fun t : ℝ ↦ T_s1 (sobolevEmbed (by linarith : s - 1 ≤ s) (translateBessel vχ (b * t))) := by
      funext t; apply BesselPotentialSpace.ext
      rw [sobolevEmbed_toDistr]
      dsimp only [f₀, T_s1]
      rw [smul_apply, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smul,
        BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smulLeftCLM,
        BesselPotentialSpace.toDistr_smulLeftCLM, linearPullbackBessel_toDistr,
        linearPullbackBessel_toDistr, sobolevEmbed_toDistr]
    exact ⟨f₀, hcurve_eq,
      T_s.continuous.comp (by simpa [smul_eq_mul, mul_comm b] using hshift.1),
      by rw [hf₀_emb_eq]; exact (T_s1.restrictScalars ℝ).contDiff.comp
          (by simpa [smul_eq_mul, mul_comm b] using hshift.2)⟩
  refine ⟨continuous_iff_continuousAt.mpr fun t₀ ↦ ?_, contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_⟩
  · obtain ⟨f₀, heq, hcont, _⟩ := hlocal t₀
    exact hcont.continuousAt.congr (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one)
      fun t ht ↦ heq t ht)
  · obtain ⟨f₀, heq, _, hcd⟩ := hlocal t₀
    exact hcd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦
        congrArg (sobolevEmbed (by linarith : s - 1 ≤ s)) (heq t ht).symm)

end BesselTranslationRegularity

/-- **Anomalous propagation inside the light cone (`|c| < 1`, Section 4, lines 381–389)**:
For any `|c| < 1` and any `s < 1/2`, there exist `λ < 0`, an integer `p ≥ 2`, a boost rapidity `θ`,
and a rescaling amplitude `A > 0` such that `v = L(θ)^* u` (`u(x, t) ≡ (x + i0)^λ`) solves
`∂_t^2 v - ∂_x^2 v = -λ(λ - 1) L(θ)^* (u^p)` and `U_A = L(θ)^* (A (x + i0)^λ ⊗ 1)` solves the
normalized Eq. `\eqref{eq:NLW}` (`∂_t^2 U_A - ∂_x^2 U_A = -L(θ)^* (u_A^p ⊗ 1)`) in
`H^s_loc(ℝ^2)` and `C(ℝ; H^s_loc(ℝ)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ))` for its fixed-time slices, with
`sing supp U_A = {x + c t = 0, t ∈ ℝ}`. -/
theorem anomalousWave1D_insideLightCone {c : ℝ} (hc : |c| < 1) {s : ℝ} (hs : s < 1 / 2) :
    ∃ (lam : ℝ) (p : ℕ) (θ A : ℝ), lam < 0 ∧ 2 ≤ p ∧ 0 < A ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
      waveOp1D (globalPullback (lorentzBoost1D θ) (stationaryLift1D (xPlusI0Tempered lam))) =
        (-(lam * (lam - 1) : ℝ) : ℂ) •
          globalPullback (lorentzBoost1D θ) (stationaryLift1D (xPlusI0FourierPow lam p)) ∧
      (globalPullback (lorentzBoost1D θ)
        (stationaryLift1D (xPlusI0Tempered lam))).singularSupport =
        {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} ∧
      let u_A : 𝓢'(ℝ, ℂ) := (A : ℂ) • xPlusI0Tempered lam
      let U_A : 𝓓'((⊤ : Opens Spacetime1D), ℂ) :=
        globalPullback (lorentzBoost1D θ) (stationaryLift1D u_A)
      MemDistributionSobolevLoc s U_A ∧
      (∀ t : ℝ, MemDistributionSobolevLoc s
        (affinePullback1D (Real.cosh_pos θ).ne' (Real.sinh θ * t)
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A))) ∧
      waveOp1D U_A =
        (-1 : ℂ) • globalPullback (lorentzBoost1D θ) (stationaryLift1D (coneFourierPow p u_A)) ∧
      U_A.singularSupport = {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} ∧
      (∀ (hsob_uA : MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
        Continuous (fun t : ℝ ↦
          (memDistributionSobolevLoc_affinePullback1D (b := Real.sinh θ * t)
            (Real.cosh_pos θ).ne' u_A hsob_uA ψ).toBesselPotentialSpace) ∧
        ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s)
          (memDistributionSobolevLoc_affinePullback1D (b := Real.sinh θ * t)
            (Real.cosh_pos θ).ne' u_A hsob_uA ψ).toBesselPotentialSpace)) := by
  obtain ⟨lam, p, hlam, hp, hsob, _, _, hwave, hss⟩ := prop_NLW1D.1 s hs
  let A : ℝ := (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))
  obtain ⟨hA_pos, hA_eq⟩ := scaling_const_eq hlam hp
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
  let d : ℝ := Real.sqrt (1 - c ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hc2
  have hd2 : d ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2.le
  obtain ⟨θ, hsinh, hcosh⟩ := exists_rapidity_eq (c / d)
  have hcosh_eq : Real.cosh θ = 1 / d := by
    rw [hcosh]
    have h1 : (c / d) ^ 2 + 1 = (1 / d) ^ 2 := by field_simp [hd_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hwave_unscaled :
      waveOp1D (globalPullback (lorentzBoost1D θ) (stationaryLift1D (xPlusI0Tempered lam))) =
        (-(lam * (lam - 1) : ℝ) : ℂ) •
          globalPullback (lorentzBoost1D θ) (stationaryLift1D (xPlusI0FourierPow lam p)) := by
    rw [waveOp1D_pullback_lorentzBoost1D, hwave]
    ext φ
    simp only [smul_apply, globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hss_unscaled :
      (globalPullback (lorentzBoost1D θ)
        (stationaryLift1D (xPlusI0Tempered lam))).singularSupport =
        {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} := by
    rw [singularSupport_globalPullback, hss]
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lorentzBoost1D_apply, hcosh_eq, hsinh]
    have hmul_eq : d * (q.ofLp.1 * (1 / d) + q.ofLp.2 * (c / d)) = q.ofLp.1 + c * q.ofLp.2 := by
      field_simp [hd_pos.ne']
    constructor
    · intro h; have h0 : d * (q.ofLp.1 * (1 / d) + q.ofLp.2 * (c / d)) = 0 := by rw [h]; ring
      linarith
    · intro h; have h0 : d * (q.ofLp.1 * (1 / d) + q.ofLp.2 * (c / d)) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hd_pos.ne'
  refine ⟨lam, p, θ, A, hlam, hp, hA_pos, hsob, hwave_unscaled, hss_unscaled, ?_⟩
  intro u_A U_A
  have hsob_uA : MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A)
    := by
    dsimp only [u_A]; rw [map_smul]; exact memDistributionSobolevLoc_smul (A : ℂ) hsob
  have hU_eq : U_A = (A : ℂ) •
      globalPullback (lorentzBoost1D θ) (stationaryLift1D (xPlusI0Tempered lam)) := by
    dsimp only [U_A, u_A]; rw [stationaryLift1D_smul, globalPullback_smul]
  refine ⟨memDistributionSobolevLoc_globalPullback _
      (memDistributionSobolevLoc_stationaryLift1D _ hsob_uA),
    fun t ↦ memDistributionSobolevLoc_affinePullback1D (Real.cosh_pos θ).ne' u_A hsob_uA, ?_, ?_,
    fun hsob' ψ ↦
      continuous_and_contDiff_one_cutoff_affinePullback1D (Real.cosh_pos θ).ne' u_A hsob' ψ⟩
  · rw [hU_eq, waveOp1D_smul, hwave_unscaled]
    dsimp only [u_A]
    rw [coneFourierPow_smul_xPlusI0Tempered (by omega) hlam, stationaryLift1D_smul,
      globalPullback_smul, smul_smul, smul_smul]
    congr 1
    have h1 : ((A * (lam * (lam - 1)) : ℝ) : ℂ) = ((A ^ p : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hA_eq
    push_cast at h1 ⊢; linear_combination -h1
  · rw [hU_eq, singularSupport_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne'),
      hss_unscaled]

/-- **Anomalous propagation outside the light cone (`1 < |c|`, Section 4, lines 390–399)**:
For any `1 < |c|` and any `s < 1/2`, there exist `λ < 0`, an integer `p ≥ 2`, a boost rapidity `θ`,
and a rescaling amplitude `A > 0` such that `w = (L'(θ))^* u` (`u(x, t) ≡ (x + i0)^λ`) solves
`∂_t^2 w - ∂_x^2 w = +λ(λ - 1) (L'(θ))^* (u^p)` and `U_A = (L'(θ))^* (A (x + i0)^λ ⊗ 1)` solves
the normalized Eq. `\eqref{eq:NLW}` (`∂_t^2 U_A - ∂_x^2 U_A = +(L'(θ))^* (u_A^p ⊗ 1)`) in
`H^s_loc(ℝ^2)` and `C(ℝ; H^s_loc(ℝ)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ))` for its fixed-time slices, with
`sing supp U_A = {x + c t = 0, t ∈ ℝ}`. -/
theorem anomalousWave1D_outsideLightCone {c : ℝ} (hc : 1 < |c|) {s : ℝ} (hs : s < 1 / 2) :
    ∃ (lam : ℝ) (p : ℕ) (θ A : ℝ) (hsinh_ne : Real.sinh θ ≠ 0),
      lam < 0 ∧ 2 ≤ p ∧ 0 < A ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
      waveOp1D
          (globalPullback (lorentzExchangeBoost1D θ) (stationaryLift1D (xPlusI0Tempered lam))) =
        ((lam * (lam - 1) : ℝ) : ℂ) •
          globalPullback (lorentzExchangeBoost1D θ)
            (stationaryLift1D (xPlusI0FourierPow lam p)) ∧
      (globalPullback (lorentzExchangeBoost1D θ)
        (stationaryLift1D (xPlusI0Tempered lam))).singularSupport =
        {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} ∧
      let u_A : 𝓢'(ℝ, ℂ) := (A : ℂ) • xPlusI0Tempered lam
      let U_A : 𝓓'((⊤ : Opens Spacetime1D), ℂ) :=
        globalPullback (lorentzExchangeBoost1D θ) (stationaryLift1D u_A)
      MemDistributionSobolevLoc s U_A ∧
      (∀ t : ℝ, MemDistributionSobolevLoc s
        (affinePullback1D hsinh_ne (Real.cosh θ * t)
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A))) ∧
      waveOp1D U_A =
        (1 : ℂ) • globalPullback (lorentzExchangeBoost1D θ)
          (stationaryLift1D (coneFourierPow p u_A)) ∧
      U_A.singularSupport = {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} ∧
      (∀ (hsob_uA : MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
        Continuous (fun t : ℝ ↦
          (memDistributionSobolevLoc_affinePullback1D (b := Real.cosh θ * t)
            hsinh_ne u_A hsob_uA ψ).toBesselPotentialSpace) ∧
        ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s)
          (memDistributionSobolevLoc_affinePullback1D (b := Real.cosh θ * t)
            hsinh_ne u_A hsob_uA ψ).toBesselPotentialSpace)) := by
  obtain ⟨lam, p, hlam, hp, hsob, _, _, hwave, hss⟩ := prop_NLW1D.1 s hs
  let A : ℝ := (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))
  obtain ⟨hA_pos, hA_eq⟩ := scaling_const_eq hlam hp
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith [sq_abs c, abs_nonneg c]
  let d : ℝ := Real.sqrt (c ^ 2 - 1)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hc2
  have hd2 : d ^ 2 = c ^ 2 - 1 := Real.sq_sqrt hc2.le
  let sgn : ℝ := if 0 < c then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_c : sgn * c = |c| := by
    dsimp [sgn]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · push Not at hpos; rw [neg_one_mul, abs_of_nonpos hpos]
  obtain ⟨θ, hsinh, hcosh⟩ := exists_rapidity_eq (sgn / d)
  have hsinh_ne : Real.sinh θ ≠ 0 := by rw [hsinh]; exact div_ne_zero hsgn_ne hd_pos.ne'
  have hcosh_eq : Real.cosh θ = |c| / d := by
    rw [hcosh]
    have h1 : (sgn / d) ^ 2 + 1 = (|c| / d) ^ 2 := by
      rw [div_pow, div_pow, hsgn2, sq_abs]; field_simp [hd_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hwave_unscaled :
      waveOp1D
          (globalPullback (lorentzExchangeBoost1D θ) (stationaryLift1D (xPlusI0Tempered lam))) =
        ((lam * (lam - 1) : ℝ) : ℂ) •
          globalPullback (lorentzExchangeBoost1D θ)
            (stationaryLift1D (xPlusI0FourierPow lam p)) := by
    rw [waveOp1D_pullback_lorentzExchangeBoost1D, hwave]
    ext φ
    simp only [neg_apply, smul_apply, globalPullback_def,
      Distribution.compCLMOfContinuousLinearEquiv_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hss_unscaled :
      (globalPullback (lorentzExchangeBoost1D θ)
        (stationaryLift1D (xPlusI0Tempered lam))).singularSupport =
        {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} := by
    rw [singularSupport_globalPullback, hss]
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lorentzExchangeBoost1D_apply, hcosh_eq, hsinh]
    have hrel : sgn * |c| = c := by rw [← hsgn_c, ← mul_assoc, ← sq, hsgn2, one_mul]
    have heq : sgn * d * (q.ofLp.1 * (sgn / d) + q.ofLp.2 * (|c| / d)) =
        q.ofLp.1 + c * q.ofLp.2 := by
      have hstep : sgn * d * (q.ofLp.1 * (sgn / d) + q.ofLp.2 * (|c| / d)) =
          sgn ^ 2 * q.ofLp.1 + (sgn * |c|) * q.ofLp.2 := by field_simp [hd_pos.ne']
      rw [hstep, hsgn2, hrel, one_mul]
    constructor
    · intro h
      have hmul : sgn * d * (q.ofLp.1 * (sgn / d) + q.ofLp.2 * (|c| / d)) = 0 := by rw [h]; ring
      linarith
    · intro h
      have hprod0 : sgn * d * (q.ofLp.1 * (sgn / d) + q.ofLp.2 * (|c| / d)) = 0 := by rw [heq, h]
      exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hsgn_ne hd_pos.ne')
  refine ⟨lam, p, θ, A, hsinh_ne, hlam, hp, hA_pos, hsob, hwave_unscaled, hss_unscaled, ?_⟩
  intro u_A U_A
  have hsob_uA : MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A)
    := by
    dsimp only [u_A]; rw [map_smul]; exact memDistributionSobolevLoc_smul (A : ℂ) hsob
  have hU_eq : U_A = (A : ℂ) •
      globalPullback (lorentzExchangeBoost1D θ) (stationaryLift1D (xPlusI0Tempered lam)) := by
    dsimp only [U_A, u_A]; rw [stationaryLift1D_smul, globalPullback_smul]
  refine ⟨memDistributionSobolevLoc_globalPullback _
      (memDistributionSobolevLoc_stationaryLift1D _ hsob_uA),
    fun t ↦ memDistributionSobolevLoc_affinePullback1D hsinh_ne u_A hsob_uA, ?_, ?_,
    fun hsob' ψ ↦
      continuous_and_contDiff_one_cutoff_affinePullback1D hsinh_ne u_A hsob' ψ⟩
  · rw [hU_eq, waveOp1D_smul, hwave_unscaled]
    dsimp only [u_A]
    rw [coneFourierPow_smul_xPlusI0Tempered (by omega) hlam, stationaryLift1D_smul,
      globalPullback_smul, smul_smul, smul_smul]
    congr 1
    have h1 : ((A * (lam * (lam - 1)) : ℝ) : ℂ) = ((A ^ p : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hA_eq
    push_cast at h1 ⊢; linear_combination h1
  · rw [hU_eq, singularSupport_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne'),
      hss_unscaled]

/-- **Main Theorem `(a)` (`Section 1`, lines 176, 186–193; `Section 4`, lines 318–399)**:
For any wave speed `c ≠ ±1` (any line `{x + c t = 0, t ∈ ℝ}` off the light cone) and any Sobolev
exponent `s < 1/2`, there exist `λ < 0`, an integer `p ≥ 2`, a sign `σ ∈ {+1, -1}`, a Lorentz
transformation `e`, and a rescaling amplitude `A > 0` such that `u_A(x) = A (x + i0)^λ` lifts to
`U_A = e^* (u_A ⊗ 1)` satisfying:
- `U_A ∈ H^s_loc(ℝ^2)` and every fixed-time spatial slice `x ↦ U_A(x, t)` lies in
  `C(ℝ; H^s_loc(ℝ)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ))`,
- `∂_t^2 U_A - ∂_x^2 U_A = σ e^* (u_A^p ⊗ 1)` (exact normalized Eq. `\eqref{eq:NLW}`), and
- `sing supp U_A = {x + c t = 0, t ∈ ℝ}`. -/
theorem mainTheorem_a {c : ℝ} (hc_pos1 : c ≠ 1) (hc_neg1 : c ≠ -1) {s : ℝ} (hs : s < 1 / 2) :
    ∃ (lam : ℝ) (p : ℕ) (σ : ℝ) (e : Spacetime1D ≃L[ℝ] Spacetime1D)
      (A a_slice b_slice : ℝ) (ha_slice : a_slice ≠ 0),
      lam < 0 ∧ 2 ≤ p ∧ (σ = 1 ∨ σ = -1) ∧ 0 < A ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ∧
      waveOp1D (globalPullback e (stationaryLift1D (xPlusI0Tempered lam))) =
        ((σ * (lam * (lam - 1)) : ℝ) : ℂ) •
          globalPullback e (stationaryLift1D (xPlusI0FourierPow lam p)) ∧
      (globalPullback e (stationaryLift1D (xPlusI0Tempered lam))).singularSupport =
        {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} ∧
      (∀ q : Spacetime1D, (e q).ofLp.1 = a_slice * q.ofLp.1 + b_slice * q.ofLp.2) ∧
      let u_A : 𝓢'(ℝ, ℂ) := (A : ℂ) • xPlusI0Tempered lam
      let U_A : 𝓓'((⊤ : Opens Spacetime1D), ℂ) := globalPullback e (stationaryLift1D u_A)
      MemDistributionSobolevLoc s U_A ∧
      (∀ t : ℝ, MemDistributionSobolevLoc s
        (affinePullback1D ha_slice (b_slice * t)
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A))) ∧
      waveOp1D U_A =
        (σ : ℂ) • globalPullback e (stationaryLift1D (coneFourierPow p u_A)) ∧
      U_A.singularSupport = {q : Spacetime1D | q.ofLp.1 + c * q.ofLp.2 = 0} ∧
      (∀ (hsob_uA : MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u_A)) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
        Continuous (fun t : ℝ ↦
          (memDistributionSobolevLoc_affinePullback1D (b := b_slice * t) ha_slice u_A
            hsob_uA ψ).toBesselPotentialSpace) ∧
        ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s)
          (memDistributionSobolevLoc_affinePullback1D (b := b_slice * t) ha_slice u_A
            hsob_uA ψ).toBesselPotentialSpace)) := by
  have habs_ne : |c| ≠ 1 := by
    intro h
    rcases abs_eq zero_le_one |>.mp h with h1 | h2
    · exact hc_pos1 h1
    · exact hc_neg1 h2
  rcases lt_or_gt_of_ne habs_ne with hlt | hgt
  · obtain ⟨lam, p, θ, A, hlam, hp, hA_pos, hsob, hwave, hss, hU_sob, hslice, hwaveA, hssA,
      _⟩ := anomalousWave1D_insideLightCone hlt hs
    refine ⟨lam, p, -1, lorentzBoost1D θ, A, Real.cosh θ, Real.sinh θ, (Real.cosh_pos θ).ne',
      hlam, hp, Or.inr rfl, hA_pos, hsob, ?_, hss,
      fun q ↦ by simp [lorentzBoost1D_apply, mul_comm], hU_sob, hslice, ?_, hssA,
      fun hsob_uA ψ ↦
        continuous_and_contDiff_one_cutoff_affinePullback1D (Real.cosh_pos θ).ne' _ hsob_uA ψ⟩
    · convert hwave using 2; push_cast; ring
    · convert hwaveA using 2; norm_num
  · obtain ⟨lam, p, θ, A, hsinh_ne, hlam, hp, hA_pos, hsob, hwave, hss, hU_sob, hslice, hwaveA,
      hssA, _⟩ := anomalousWave1D_outsideLightCone hgt hs
    refine ⟨lam, p, 1, lorentzExchangeBoost1D θ, A, Real.sinh θ, Real.cosh θ, hsinh_ne,
      hlam, hp, Or.inl rfl, hA_pos, hsob, ?_, hss,
      fun q ↦ by simp [lorentzExchangeBoost1D_apply, mul_comm], hU_sob, hslice, ?_, hssA,
      fun hsob_uA ψ ↦
        continuous_and_contDiff_one_cutoff_affinePullback1D hsinh_ne _ hsob_uA ψ⟩
    · convert hwave using 2; push_cast; ring
    · convert hwaveA using 2

/-- **Sharpness remark after Proposition `\ref{prop:product}` (`Section 5`, lines 479–480)**:
For `Γ = [0, ∞)` and `f = (x + i0)^{-1}`, `f ∈ \mathcal{S}'_Γ(ℝ)` satisfies
`f ∈ H^s(ℝ) ↔ s < -1/2`, while `f^2 = (x + i0)^{-2} ∈ \mathcal{S}'_Γ(ℝ)` satisfies
`f^2 ∈ H^σ(ℝ) ↔ σ < -3/2`. -/
theorem rem_prop_product_sharpness :
    let f : 𝓢'(ℝ, ℂ) := xPlusI0Tempered (-1)
    f ∈ ConeTemperedDistribution nonnegHalfLineCone ∧
    (∀ s : ℝ, f.MemSobolev s 2 ↔ s < -(1 / 2 : ℝ)) ∧
    xPlusI0FourierPow (-1) 2 = xPlusI0Tempered (-2) ∧
    xPlusI0FourierPow (-1) 2 ∈ ConeTemperedDistribution nonnegHalfLineCone ∧
    (∀ σ : ℝ, (xPlusI0FourierPow (-1) 2).MemSobolev σ 2 ↔ σ < -(3 / 2 : ℝ)) := by
  intro f
  have h1 : (-1 : ℝ) < 0 := by norm_num
  have h2 : (-2 : ℝ) < 0 := by norm_num
  obtain ⟨hf_cone, hpow_all⟩ := rem_xplusi0 h1
  obtain ⟨hpow_eq, hpow_cone⟩ := hpow_all 2 (by omega)
  have hpow_eq' : xPlusI0FourierPow (-1) 2 = xPlusI0Tempered (-2) := by
    rw [hpow_eq]; norm_num
  refine ⟨hf_cone, fun s ↦ ?_, hpow_eq', hpow_cone, fun σ ↦ ?_⟩
  · rw [rem_HsPropertiesOfPseudofunctions_b h1]
    constructor
    · rintro ⟨_, hs⟩; linarith
    · intro hs; exact ⟨by norm_num, by linarith⟩
  · rw [hpow_eq', rem_HsPropertiesOfPseudofunctions_b h2]
    constructor
    · rintro ⟨_, hσ⟩; linarith
    · intro hσ; exact ⟨by norm_num, by linarith⟩

end AnomalousWavePropagation1D

end Papers.arxiv_2302_13772
