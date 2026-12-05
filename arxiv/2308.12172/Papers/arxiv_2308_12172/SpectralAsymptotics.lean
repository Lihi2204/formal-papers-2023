module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2308_12172.LinearEquation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Large-Delay Spectral Asymptotics (Section 2)

This module formalizes the rigorous large-delay asymptotic expansion of the characteristic roots
of `y'(t) + y(t) = r * y(t - T)` as `T → ∞` from Section 2 of Gregory
Kozyreff, *Multiple-scale analysis of the simplest large-delay differential equation*
(`arXiv:2308.12172`, `KozySIREV2023pourArxiv.tex`).

## Main declarations

* `Papers.arxiv_2308_12172.charBranchSol`,
  `Papers.arxiv_2308_12172.charBranchSol_satisfies_charEq`,
  `Papers.arxiv_2308_12172.charBranchSol_r_one_satisfies_charEq`: explicit contraction /
  fixed-point construction of the exact complex spectral branch `λ_n(T)` near mode number `n : ℤ`
  for large `T`, satisfying `λ_n(T) + 1 = r * exp(-λ_n(T) * T)`.
* `Papers.arxiv_2308_12172.charBranchScaled_asymptotics_r_one`,
  `Papers.arxiv_2308_12172.charBranchSol_resummed_asymptotics_r_one`,
  `Papers.arxiv_2308_12172.charBranchSol_re_asymptotics_r_one`,
  `Papers.arxiv_2308_12172.charBranchSol_im_asymptotics_r_one`: for `r = 1` and fixed mode
  `n : ℤ`, `T * λ_n(T) = -2 n² π² / T² + i * 2 n π * (1 - 1 / T + 1 / T²) + O(T⁻³)` and
  `λ_n(T) = -2 n² π² / T³ + 2 i n π / (T + 1) + O(T⁻⁴)` as `T → ∞`, matching eq.
  `\label{spectrumr=1}`.
* `Papers.arxiv_2308_12172.charBranchScaled_asymptotics`,
  `Papers.arxiv_2308_12172.charBranchSol_re_asymptotics`,
  `Papers.arxiv_2308_12172.charBranchSol_im_asymptotics`,
  `Papers.arxiv_2308_12172.spectrumwithr_discrepancy_witness`: for general `r > 0` and fixed mode
  `n : ℤ`, `T * λ_n(T) = -(log r)² / (2 T²) - 2 n² π² / T² + (log r + 2π i n) *`
  `(1 - 1/T + (1 + log r)/T²) + O(T⁻³)` as `T → ∞`, together with a concrete witness for the
  missing square on `log r` in eq. `\label{spectrumwithr}` (line 276).

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eqs. `\label{eq:realim}`–`\label{spectrumr=1}` (lines 240–262):
    `charBranchSol_r_one_satisfies_charEq`, `charBranchScaled_asymptotics_r_one`,
    `charBranchSol_resummed_asymptotics_r_one`, `charBranchSol_re_asymptotics_r_one`,
    `charBranchSol_im_asymptotics_r_one`.
  - eq. `\label{spectrumwithr}` (lines 274–278):
    `charBranchSol_satisfies_charEq`, `charBranchScaled_asymptotics`,
    `charBranchSol_re_asymptotics`, `charBranchSol_im_asymptotics`,
    `spectrumwithr_discrepancy_witness`.

## Formalization Notes

In eq. `\label{spectrumwithr}` (line 276), expanding `u = σ + i ω = T * λ` satisfying
`u / T + 1 = r * exp(-u)` to order `T⁻³` around `u₀ = log r + 2π i n` yields
`u = u₀ - u₀ / T + (u₀ + u₀² / 2) / T² + O(T⁻³)`. Since `u₀² / 2` expands as
`(log r)² / 2 + 2π i n (log r) - 2 n² π²`, separating `(log r + 2π i n)(1 - 1/T + (1 + log r)/T²)`
leaves `-(log r)² / (2 T²) - 2 n² π² / T²` (with `(log r)²` squared, rather than `-(log r) / (2 T²)`
as printed in eq. `\label{spectrumwithr}`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Real Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2308_12172

/-! ### 1. Complex fixed-point branch of `u / T + 1 = r * exp(-u)` -/

section SpectralBranch

/-- Fixed-point operator `Φ(v) = -Complex.log (1 + (u₀ + v) / T)` on `‖v‖ ≤ 1`, whose fixed
point gives `u = u₀ + v` solving `u / T + 1 = r * exp(-u)` whenever `exp u₀ = r`. -/
def spectralFixedPointMap (u₀ : ℂ) (T : ℝ) (v : ℂ) : ℂ :=
  -Complex.log (1 + (u₀ + v) / (T : ℂ))

/-- Definitional unfolding of `spectralFixedPointMap`. -/
lemma spectralFixedPointMap_def (u₀ : ℂ) (T : ℝ) (v : ℂ) :
    spectralFixedPointMap u₀ T v = -Complex.log (1 + (u₀ + v) / (T : ℂ)) := rfl

private lemma one_add_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (1 + z) ∈ Complex.slitPlane := by
  left
  have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h3 : -(1 / 4 : ℝ) ≤ z.re := by linarith [(abs_le.mp (h2.trans hz)).1]
  simpa [Complex.add_re, Complex.one_re] using by linarith

private lemma log_one_add_differentiableAt {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 + w)) z :=
  (Complex.differentiableAt_log (one_add_mem_slitPlane hz)).comp z
    ((differentiableAt_const 1).add differentiableAt_id)

private lemma hasDerivAt_log_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) ((1 + z)⁻¹) z := by
  have h := (Complex.hasDerivAt_log (one_add_mem_slitPlane hz)).comp z
    ((hasDerivAt_id z).const_add 1)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [add_comm])).congr_deriv
    (by simp)

private lemma norm_deriv_log_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖deriv (fun w : ℂ ↦ Complex.log (1 + w)) z‖ ≤ 4 / 3 := by
  rw [(hasDerivAt_log_one_add hz).deriv, norm_inv]
  have hlow : (3 / 4 : ℝ) ≤ ‖1 + z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-z)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  calc ‖1 + z‖⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ = 4 / 3 := by norm_num

private lemma norm_log_one_add_sub_le {z₁ z₂ : ℂ}
    (hz₁ : ‖z₁‖ ≤ 1 / 4) (hz₂ : ‖z₂‖ ≤ 1 / 4) :
    ‖Complex.log (1 + z₁) - Complex.log (1 + z₂)‖ ≤ (4 / 3) * ‖z₁ - z₂‖ :=
  (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hw ↦ log_one_add_differentiableAt
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
    (fun _ hw ↦ norm_deriv_log_one_add_le
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁)

private lemma norm_log_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖Complex.log (1 + z)‖ ≤ (4 / 3) * ‖z‖ := by
  simpa [Complex.log_one, sub_zero] using
    norm_log_one_add_sub_le hz (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 4)

private lemma spectralFixedPointMap_lipschitz_helper {u₀ : ℂ} {T : ℝ}
    (hT : 4 * (‖u₀‖ + 1) ≤ T) {v₁ v₂ : ℂ} (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1) :
    ‖spectralFixedPointMap u₀ T v₁ - spectralFixedPointMap u₀ T v₂‖ ≤ (1 / 2) * ‖v₁ - v₂‖ := by
  have hTpos : 0 < T := by linarith [norm_nonneg u₀]
  have hsmall : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖(u₀ + v) / (T : ℂ)‖ ≤ 1 / 4 := fun v hv ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le, div_le_iff₀ hTpos]
    calc ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + 1 := add_le_add_right hv _
      _ ≤ (1 / 4) * T := by linarith
  rw [spectralFixedPointMap_def, spectralFixedPointMap_def, neg_sub_neg]
  calc ‖Complex.log (1 + (u₀ + v₂) / (T : ℂ)) - Complex.log (1 + (u₀ + v₁) / (T : ℂ))‖
      = ‖Complex.log (1 + (u₀ + v₁) / (T : ℂ)) - Complex.log (1 + (u₀ + v₂) / (T : ℂ))‖ :=
          norm_sub_rev _ _
    _ ≤ (4 / 3) * ‖(u₀ + v₁) / (T : ℂ) - (u₀ + v₂) / (T : ℂ)‖ :=
          norm_log_one_add_sub_le (hsmall v₁ hv₁) (hsmall v₂ hv₂)
    _ = ((4 / 3) / T) * ‖v₁ - v₂‖ := by
          have hsub : (u₀ + v₁) / (T : ℂ) - (u₀ + v₂) / (T : ℂ) = (v₁ - v₂) / (T : ℂ) := by
            ring
          rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
          ring
    _ ≤ (1 / 2) * ‖v₁ - v₂‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [div_le_iff₀ hTpos]
          linarith [norm_nonneg u₀]

/-- Existence and uniqueness of a small fixed point `v` (`‖v‖ ≤ 1`) of `spectralFixedPointMap u₀ T`
for `T ≥ 4 * (‖u₀‖ + 1)`. -/
theorem existsUnique_spectralFixedPoint {u₀ : ℂ} {T : ℝ} (hT : 4 * (‖u₀‖ + 1) ≤ T) :
    ∃! v : ℂ, ‖v‖ ≤ 1 ∧ spectralFixedPointMap u₀ T v = v := by
  have hTpos : 0 < T := by linarith [norm_nonneg u₀]
  let B : Set ℂ := Metric.closedBall 0 1
  have hB_maps : MapsTo (spectralFixedPointMap u₀ T) B B := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    have hsmall0 : ‖u₀ / (T : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le, div_le_iff₀ hTpos]
      linarith
    have h0 : ‖spectralFixedPointMap u₀ T 0‖ ≤ 1 / 2 := by
      rw [spectralFixedPointMap_def, norm_neg, add_zero]
      calc ‖Complex.log (1 + u₀ / (T : ℂ))‖ ≤ (4 / 3) * ‖u₀ / (T : ℂ)‖ :=
              norm_log_one_add_le hsmall0
        _ ≤ (4 / 3) * (1 / 4) := mul_le_mul_of_nonneg_left hsmall0 (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have hstep : ‖spectralFixedPointMap u₀ T v - spectralFixedPointMap u₀ T 0‖ +
        ‖spectralFixedPointMap u₀ T 0‖ ≤ 1 := by
      have hlip := spectralFixedPointMap_lipschitz_helper hT hv (by rw [norm_zero]; norm_num)
      rw [sub_zero] at hlip
      linarith
    calc ‖spectralFixedPointMap u₀ T v‖
        = ‖(spectralFixedPointMap u₀ T v - spectralFixedPointMap u₀ T 0) +
            spectralFixedPointMap u₀ T 0‖ := by ring_nf
      _ ≤ ‖spectralFixedPointMap u₀ T v - spectralFixedPointMap u₀ T 0‖ +
            ‖spectralFixedPointMap u₀ T 0‖ := norm_add_le _ _
      _ ≤ 1 := hstep
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hB_maps.restrict (spectralFixedPointMap u₀ T) B B) := by
    refine ⟨by norm_num, fun x y ↦ ?_⟩
    have hx : ‖(x : ℂ)‖ ≤ 1 := by
      simpa only [B, Metric.mem_closedBall, dist_zero_right] using x.2
    have hy : ‖(y : ℂ)‖ ≤ 1 := by
      simpa only [B, Metric.mem_closedBall, dist_zero_right] using y.2
    have hlip := spectralFixedPointMap_lipschitz_helper hT hx hy
    change edist (⟨spectralFixedPointMap u₀ T x.1, hB_maps x.2⟩ : B)
        ⟨spectralFixedPointMap u₀ T y.1, hB_maps y.2⟩ ≤
      (1 / 2 : ℝ≥0) * edist x y
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
    have hcoe : ((1 / 2 : ℝ≥0) : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      norm_num
    calc ENNReal.ofReal (dist (spectralFixedPointMap u₀ T x.1) (spectralFixedPointMap u₀ T y.1))
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) * dist x.1 y.1) := by
            apply ENNReal.ofReal_le_ofReal
            simpa [dist_eq_norm] using hlip
      _ = ((1 / 2 : ℝ≥0) : ENNReal) * ENNReal.ofReal (dist x.1 y.1) := by
            rw [ENNReal.ofReal_mul (by norm_num), hcoe]
  have hB_complete : IsComplete B := Metric.isClosed_closedBall.isComplete
  have h0B : (0 : ℂ) ∈ B := by simp [B]
  have hed : edist (0 : ℂ) (spectralFixedPointMap u₀ T 0) ≠ ⊤ := edist_ne_top _ _
  let v : ℂ := ContractingWith.efixedPoint' (spectralFixedPointMap u₀ T) hB_complete hB_maps hcontr
    0 h0B hed
  have hv_mem : v ∈ B := hcontr.efixedPoint_mem' hB_complete hB_maps h0B hed
  have hv_fix : spectralFixedPointMap u₀ T v = v :=
    (hcontr.efixedPoint_isFixedPt' hB_complete hB_maps h0B hed).eq
  refine ⟨v, ⟨by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hv_mem, hv_fix⟩, ?_⟩
  intro w ⟨hw1, hw2⟩
  have hwB : w ∈ B := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hw1
  have hw_fix : Function.IsFixedPt (hB_maps.restrict (spectralFixedPointMap u₀ T) B B) ⟨w, hwB⟩ :=
    Subtype.ext hw2
  have hv_fix' : Function.IsFixedPt (hB_maps.restrict (spectralFixedPointMap u₀ T) B B)
      ⟨v, hv_mem⟩ :=
    Subtype.ext hv_fix
  rcases hcontr.eq_or_edist_eq_top_of_fixedPoints hw_fix hv_fix' with h | h
  · exact congr_arg Subtype.val h
  · exact absurd h (edist_ne_top _ _)

/-- Base spectral parameter `u₀(r, n) = log r + 2π i n`. -/
def charBranchBase (r : ℝ) (n : ℤ) : ℂ :=
  (Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I

/-- Definitional unfolding of `charBranchBase`. -/
lemma charBranchBase_def (r : ℝ) (n : ℤ) :
    charBranchBase r n = (Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I := rfl

/-- When `r = 1`, `charBranchBase 1 n = 2π i n`. -/
@[simp, grind =]
lemma charBranchBase_r_one (n : ℤ) :
    charBranchBase 1 n = 2 * (n : ℂ) * (π : ℂ) * I := by
  simp [charBranchBase_def]

/-- For `r > 0`, `exp (charBranchBase r n) = r`. -/
theorem exp_charBranchBase {r : ℝ} (hr : 0 < r) (n : ℤ) :
    Complex.exp (charBranchBase r n) = (r : ℂ) := by
  rw [charBranchBase_def, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have h2pi : 2 * (n : ℂ) * (π : ℂ) * I = (n : ℂ) * (2 * (π : ℂ) * I) := by ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact complex scaled eigenvalue branch `u_n(r, T) = T * λ_n(r, T)` near `charBranchBase r n`,
chosen via `existsUnique_spectralFixedPoint` whenever `4 * (‖charBranchBase r n‖ + 1) ≤ T`. -/
def charBranchScaled (r : ℝ) (n : ℤ) (T : ℝ) : ℂ :=
  if hT : 4 * (‖charBranchBase r n‖ + 1) ≤ T then
    charBranchBase r n + Classical.choose (existsUnique_spectralFixedPoint hT)
  else
    charBranchBase r n

/-- Exact complex spectral branch `λ_n(r, T) = charBranchScaled r n T / T`. -/
def charBranchSol (r : ℝ) (n : ℤ) (T : ℝ) : ℂ :=
  charBranchScaled r n T / (T : ℂ)

/-- Specification of the contraction correction `v = charBranchScaled r n T - charBranchBase r n`
for `T ≥ 4 * (‖charBranchBase r n‖ + 1)`. -/
theorem charBranchScaled_spec {r : ℝ} {n : ℤ} {T : ℝ}
    (hT : 4 * (‖charBranchBase r n‖ + 1) ≤ T) :
    ‖charBranchScaled r n T - charBranchBase r n‖ ≤ 1 ∧
      spectralFixedPointMap (charBranchBase r n) T (charBranchScaled r n T - charBranchBase r n) =
        charBranchScaled r n T - charBranchBase r n := by
  have hval : charBranchScaled r n T =
      charBranchBase r n + Classical.choose (existsUnique_spectralFixedPoint hT) := by
    simp [charBranchScaled, hT]
  rw [hval]
  simpa using (Classical.choose_spec (existsUnique_spectralFixedPoint hT)).1

/-- For `r > 0` and `T ≥ 4 * (‖charBranchBase r n‖ + 1)`, the exact branch `λ_n(r, T)` satisfies
the characteristic equation `λ + 1 = r * exp(-λ * T)`. -/
theorem charBranchSol_satisfies_charEq {r : ℝ} (hr : 0 < r) (n : ℤ) {T : ℝ}
    (hT : 4 * (‖charBranchBase r n‖ + 1) ≤ T) :
    charBranchSol r n T + 1 = (r : ℂ) * Complex.exp (-charBranchSol r n T * (T : ℂ)) := by
  have hTpos : 0 < T := by linarith [norm_nonneg (charBranchBase r n)]
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
  obtain ⟨hv_norm, hv_fix⟩ := charBranchScaled_spec hT
  set v : ℂ := charBranchScaled r n T - charBranchBase r n
  have hu : charBranchScaled r n T = charBranchBase r n + v := by simp [v]
  have hlog : -v = Complex.log (1 + charBranchScaled r n T / (T : ℂ)) := by
    have h1 : -spectralFixedPointMap (charBranchBase r n) T v =
        Complex.log (1 + (charBranchBase r n + v) / (T : ℂ)) := by
      rw [spectralFixedPointMap_def, neg_neg]
    rw [hv_fix, ← hu] at h1
    exact h1
  have hexp_v : Complex.exp (-v) = 1 + charBranchScaled r n T / (T : ℂ) := by
    rw [hlog, Complex.exp_log]
    have hsmall : ‖charBranchScaled r n T / (T : ℂ)‖ ≤ 1 / 4 := by
      rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le, div_le_iff₀ hTpos]
      calc ‖charBranchBase r n + v‖ ≤ ‖charBranchBase r n‖ + ‖v‖ := norm_add_le _ _
        _ ≤ ‖charBranchBase r n‖ + 1 := add_le_add_right hv_norm _
        _ ≤ (1 / 4) * T := by linarith
    have h2 : |(charBranchScaled r n T / (T : ℂ)).re| ≤ ‖charBranchScaled r n T / (T : ℂ)‖ :=
      Complex.abs_re_le_norm _
    have h3 : -(1 / 4 : ℝ) ≤ (charBranchScaled r n T / (T : ℂ)).re := by
      linarith [(abs_le.mp (h2.trans hsmall)).1]
    intro hz
    have := congr_arg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hmul : -charBranchSol r n T * (T : ℂ) = -(charBranchBase r n + v) := by
    rw [charBranchSol, hu]
    field_simp [hTc]
  have hexp_u : (r : ℂ) * Complex.exp (-charBranchSol r n T * (T : ℂ)) = Complex.exp (-v) := by
    rw [hmul, neg_add, Complex.exp_add]
    have hexp_prod : Complex.exp (-charBranchBase r n) * Complex.exp (charBranchBase r n) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [exp_charBranchBase hr n] at hexp_prod
    linear_combination Complex.exp (-v) * hexp_prod
  rw [hexp_u, hexp_v, charBranchSol]
  ring

/-- Specialization to `r = 1`: `λ_n(1, T)` satisfies `λ + 1 = exp(-λ * T)` for sufficiently
large `T`. -/
theorem charBranchSol_r_one_satisfies_charEq (n : ℤ) {T : ℝ}
    (hT : 4 * (‖charBranchBase 1 n‖ + 1) ≤ T) :
    charBranchSol 1 n T + 1 = Complex.exp (-charBranchSol 1 n T * (T : ℂ)) := by
  simpa using charBranchSol_satisfies_charEq zero_lt_one n hT

end SpectralBranch

/-! ### 2. Asymptotic expansion of `u_n(r, T) = T * λ_n(r, T)` as `T → ∞` -/

section SpectralAsymptotics

private lemma isBigO_log_one_add_sub_cubic_aux {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ ≤ 4 * ‖z‖ ^ 3 := by
  have hball : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      DifferentiableAt ℂ (fun x : ℂ ↦ Complex.log (1 + x) - (x - x ^ 2 / 2)) w := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hd1 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.log (1 + x)) w :=
      log_one_add_differentiableAt (hw.trans hz)
    have hd2 : DifferentiableAt ℂ (fun x : ℂ ↦ x - x ^ 2 / 2) w :=
      differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2)
    exact hd1.sub hd2
  have hderiv_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      ‖deriv (fun x : ℂ ↦ Complex.log (1 + x) - (x - x ^ 2 / 2)) w‖ ≤ (4 / 3) * ‖z‖ ^ 2 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have h1w : (1 + w) ∈ Complex.slitPlane := one_add_mem_slitPlane (hw.trans hz)
    have h1w_ne : (1 + w : ℂ) ≠ 0 := Complex.slitPlane_ne_zero h1w
    have hd1 : HasDerivAt (fun x : ℂ ↦ Complex.log (1 + x)) ((1 + w)⁻¹) w :=
      hasDerivAt_log_one_add (hw.trans hz)
    have hd2 : HasDerivAt (fun x : ℂ ↦ x - x ^ 2 / 2) (1 - w) w := by
      have hp : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * w) w := by
        have h := (hasDerivAt_id w).pow 2
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
          (by norm_num)
      have hd := (hasDerivAt_id w).sub (hp.div_const 2)
      refine hd.congr_deriv ?_
      ring
    have hd_sub : HasDerivAt (fun x : ℂ ↦ Complex.log (1 + x) - (x - x ^ 2 / 2))
        ((1 + w)⁻¹ - (1 - w)) w := hd1.sub hd2
    have hderiv_val : deriv (fun x : ℂ ↦ Complex.log (1 + x) - (x - x ^ 2 / 2)) w =
        w ^ 2 / (1 + w) := by
      rw [hd_sub.deriv]
      field_simp [h1w_ne]
      ring
    rw [hderiv_val, norm_div, norm_pow]
    have hlow : (3 / 4 : ℝ) ≤ ‖1 + w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-w)
      simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith [hw.trans hz]
    calc ‖w‖ ^ 2 / ‖1 + w‖ ≤ ‖z‖ ^ 2 / (3 / 4) := by
          gcongr
      _ = (4 / 3) * ‖z‖ ^ 2 := by ring
  have hmvt := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    hball hderiv_bd
    (x := (0 : ℂ)) (by simp [Metric.mem_closedBall, norm_nonneg])
    (y := z) (by simp [Metric.mem_closedBall, dist_zero_right])
  simp only [add_zero, Complex.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at hmvt
  rw [norm_sub_rev] at hmvt
  calc ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖
      ≤ (4 / 3) * ‖z‖ ^ 2 * ‖z‖ := by simpa [norm_sub_rev] using hmvt
    _ = (4 / 3) * ‖z‖ ^ 3 := by ring
    _ ≤ 4 * ‖z‖ ^ 3 := by
        apply mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (norm_nonneg z) 3)

private lemma charBranchScaled_error_bounds (r : ℝ) (n : ℤ) :
    (∀ᶠ T in atTop, ‖charBranchScaled r n T - charBranchBase r n‖ ≤
      2 * (‖charBranchBase r n‖ / T)) ∧
    (∀ᶠ T in atTop, ‖charBranchScaled r n T -
      (charBranchBase r n - charBranchBase r n / (T : ℂ) +
        (charBranchBase r n + charBranchBase r n ^ 2 / 2) / (T : ℂ) ^ 2)‖ ≤
      (4 * (2 * ‖charBranchBase r n‖) ^ 3 + 9 * ‖charBranchBase r n‖ ^ 2 +
        2 * ‖charBranchBase r n‖) / T ^ 3) := by
  set u₀ : ℂ := charBranchBase r n
  have hbig : ∀ᶠ T in atTop,
      4 * (‖u₀‖ + 1) ≤ T ∧ 2 * ‖u₀‖ ≤ T ∧ 1 ≤ T := by
    refine (eventually_ge_atTop (4 * (‖u₀‖ + 1))).and
      ((eventually_ge_atTop (2 * ‖u₀‖)).and (eventually_ge_atTop (1 : ℝ)))
  have h1 : ∀ᶠ T in atTop,
      ‖charBranchScaled r n T - u₀‖ ≤ 2 * (‖u₀‖ / T) := by
    refine hbig.mono fun T ⟨hT, hT2u, hT1⟩ ↦ ?_
    have hTpos : 0 < T := by linarith [norm_nonneg u₀]
    obtain ⟨hv_norm, hv_fix⟩ := charBranchScaled_spec hT
    set v : ℂ := charBranchScaled r n T - u₀
    have hv_fix' : -Complex.log (1 + (u₀ + v) / (T : ℂ)) = v := hv_fix
    have hsmall : ‖(u₀ + v) / (T : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le, div_le_iff₀ hTpos]
      calc ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le _ _
        _ ≤ ‖u₀‖ + 1 := add_le_add_right hv_norm _
        _ ≤ (1 / 4) * T := by linarith
    have hlog := norm_log_one_add_le hsmall
    have hv_bd : ‖v‖ ≤ (4 / 3) * (‖u₀‖ / T + ‖v‖ / T) := by
      calc ‖v‖ = ‖-Complex.log (1 + (u₀ + v) / (T : ℂ))‖ := by rw [hv_fix']
        _ = ‖Complex.log (1 + (u₀ + v) / (T : ℂ))‖ := norm_neg _
        _ ≤ (4 / 3) * ‖(u₀ + v) / (T : ℂ)‖ := hlog
        _ = (4 / 3) * (‖u₀ + v‖ / T) := by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
        _ ≤ (4 / 3) * ((‖u₀‖ + ‖v‖) / T) := by
              gcongr
              exact norm_add_le _ _
        _ = (4 / 3) * (‖u₀‖ / T + ‖v‖ / T) := by ring
    have h43T : (4 / 3 : ℝ) / T ≤ 1 / 3 := by
      rw [div_le_iff₀ hTpos]
      linarith [norm_nonneg u₀]
    have hterm : (4 / 3) * (‖v‖ / T) ≤ (1 / 3) * ‖v‖ := by
      calc (4 / 3) * (‖v‖ / T) = ((4 / 3) / T) * ‖v‖ := by ring
        _ ≤ (1 / 3) * ‖v‖ := mul_le_mul_of_nonneg_right h43T (norm_nonneg v)
    linarith
  have h2 : ∀ᶠ T in atTop, ‖charBranchScaled r n T -
      (u₀ - u₀ / (T : ℂ) + (u₀ + u₀ ^ 2 / 2) / (T : ℂ) ^ 2)‖ ≤
      (4 * (2 * ‖u₀‖) ^ 3 + 9 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 3 := by
    refine (hbig.and h1).mono fun T ⟨⟨hT, hT2u, hT1⟩, hv1⟩ ↦ ?_
    have hTpos : 0 < T := by linarith [norm_nonneg u₀]
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
    obtain ⟨hv_norm, hv_fix⟩ := charBranchScaled_spec hT
    set v : ℂ := charBranchScaled r n T - u₀
    set z : ℂ := (u₀ + v) / (T : ℂ)
    have hz_small : ‖z‖ ≤ 1 / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le, div_le_iff₀ hTpos]
      calc ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le _ _
        _ ≤ ‖u₀‖ + 1 := add_le_add_right hv_norm _
        _ ≤ (1 / 4) * T := by linarith
    have hcub := isBigO_log_one_add_sub_cubic_aux hz_small
    have hv_eq_log : v + (z - z ^ 2 / 2) = -(Complex.log (1 + z) - (z - z ^ 2 / 2)) := by
      have : v = -Complex.log (1 + z) := by simpa [spectralFixedPointMap_def] using hv_fix.symm
      rw [this]
      ring
    have hv_le_u0 : ‖v‖ ≤ ‖u₀‖ := by
      have hT4 : 4 ≤ T := by linarith [norm_nonneg u₀]
      calc ‖v‖ ≤ 2 * (‖u₀‖ / T) := hv1
        _ = (2 / T) * ‖u₀‖ := by ring
        _ ≤ 1 * ‖u₀‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg u₀)
            rw [div_le_one hTpos]
            linarith
        _ = ‖u₀‖ := one_mul _
    have hz_norm : ‖z‖ ≤ 2 * ‖u₀‖ / T := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
      calc ‖u₀ + v‖ / T ≤ (‖u₀‖ + ‖v‖) / T := div_le_div_of_nonneg_right (norm_add_le _ _) hTpos.le
        _ ≤ (‖u₀‖ + ‖u₀‖) / T := by gcongr
        _ = 2 * ‖u₀‖ / T := by ring
    have hlin_v : ‖v + u₀ / (T : ℂ)‖ ≤ (6 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 2 := by
      have hvz : ‖v + z‖ ≤ (3 / 2) * ‖z‖ ^ 2 := by
        have heq : v + z = (v + (z - z ^ 2 / 2)) + z ^ 2 / 2 := by ring
        rw [heq]
        have hstep1 : ‖v + (z - z ^ 2 / 2)‖ + ‖z ^ 2 / 2‖ ≤ 4 * ‖z‖ ^ 3 + ‖z‖ ^ 2 / 2 := by
          rw [hv_eq_log, norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
          exact add_le_add hcub le_rfl
        have hstep2 : 4 * ‖z‖ ^ 3 ≤ 4 * (1 / 4) * ‖z‖ ^ 2 := by
          calc 4 * ‖z‖ ^ 3 = 4 * ‖z‖ * ‖z‖ ^ 2 := by ring
            _ ≤ 4 * (1 / 4) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hz_small (by norm_num)) (sq_nonneg _)
        calc ‖(v + (z - z ^ 2 / 2)) + z ^ 2 / 2‖
            ≤ ‖v + (z - z ^ 2 / 2)‖ + ‖z ^ 2 / 2‖ := norm_add_le _ _
          _ ≤ 4 * ‖z‖ ^ 3 + ‖z‖ ^ 2 / 2 := hstep1
          _ ≤ 4 * (1 / 4) * ‖z‖ ^ 2 + ‖z‖ ^ 2 / 2 := by linarith
          _ = (3 / 2) * ‖z‖ ^ 2 := by ring
      have hid : v + u₀ / (T : ℂ) = (v + z) - v / (T : ℂ) := by
        simp only [z]
        field_simp [hTc]
        ring
      rw [hid]
      have hvt : ‖v / (T : ℂ)‖ ≤ (2 * (‖u₀‖ / T)) / T := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
        exact div_le_div_of_nonneg_right hv1 hTpos.le
      calc ‖(v + z) - v / (T : ℂ)‖ ≤ ‖v + z‖ + ‖v / (T : ℂ)‖ := norm_sub_le _ _
        _ ≤ (3 / 2) * ‖z‖ ^ 2 + (2 * (‖u₀‖ / T)) / T := add_le_add hvz hvt
        _ ≤ (3 / 2) * (2 * ‖u₀‖ / T) ^ 2 + (2 * (‖u₀‖ / T)) / T := by gcongr
        _ = (6 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 2 := by ring
    have hdecomp : charBranchScaled r n T -
        (u₀ - u₀ / (T : ℂ) + (u₀ + u₀ ^ 2 / 2) / (T : ℂ) ^ 2) =
        (v + (z - z ^ 2 / 2)) - (v + u₀ / (T : ℂ)) / (T : ℂ) +
          (2 * u₀ + v) * v / (2 * (T : ℂ) ^ 2) := by
      simp only [z, v]
      field_simp [hTc]
      ring
    rw [hdecomp]
    have hterm1 : ‖v + (z - z ^ 2 / 2)‖ ≤ 4 * (2 * ‖u₀‖) ^ 3 / T ^ 3 := by
      rw [hv_eq_log, norm_neg]
      calc ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ ≤ 4 * ‖z‖ ^ 3 := hcub
        _ ≤ 4 * (2 * ‖u₀‖ / T) ^ 3 := by gcongr
        _ = 4 * (2 * ‖u₀‖) ^ 3 / T ^ 3 := by ring
    have hterm2 : ‖(v + u₀ / (T : ℂ)) / (T : ℂ)‖ ≤ (6 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 3 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
      calc ‖v + u₀ / (T : ℂ)‖ / T ≤ ((6 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 2) / T :=
            div_le_div_of_nonneg_right hlin_v hTpos.le
        _ = (6 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 3 := by ring
    have hterm3 : ‖(2 * u₀ + v) * v / (2 * (T : ℂ) ^ 2)‖ ≤ (3 * ‖u₀‖ ^ 2) / T ^ 3 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hTpos.le]
      have h2uv : ‖2 * u₀ + v‖ ≤ 3 * ‖u₀‖ := by
        calc ‖2 * u₀ + v‖ ≤ ‖2 * u₀‖ + ‖v‖ := norm_add_le _ _
          _ = 2 * ‖u₀‖ + ‖v‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ‖u₀‖ + ‖u₀‖ := by gcongr
          _ = 3 * ‖u₀‖ := by ring
      calc ‖2 * u₀ + v‖ * ‖v‖ / (2 * T ^ 2)
          ≤ (3 * ‖u₀‖) * (2 * (‖u₀‖ / T)) / (2 * T ^ 2) := by gcongr
        _ = (3 * ‖u₀‖ ^ 2) / T ^ 3 := by ring
    calc ‖(v + (z - z ^ 2 / 2)) - (v + u₀ / (T : ℂ)) / (T : ℂ) +
            (2 * u₀ + v) * v / (2 * (T : ℂ) ^ 2)‖
        ≤ ‖(v + (z - z ^ 2 / 2)) - (v + u₀ / (T : ℂ)) / (T : ℂ)‖ +
            ‖(2 * u₀ + v) * v / (2 * (T : ℂ) ^ 2)‖ := norm_add_le _ _
      _ ≤ ‖v + (z - z ^ 2 / 2)‖ + ‖(v + u₀ / (T : ℂ)) / (T : ℂ)‖ +
            ‖(2 * u₀ + v) * v / (2 * (T : ℂ) ^ 2)‖ := by
            linarith [norm_sub_le (v + (z - z ^ 2 / 2)) ((v + u₀ / (T : ℂ)) / (T : ℂ))]
      _ ≤ 4 * (2 * ‖u₀‖) ^ 3 / T ^ 3 + (6 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 3 +
            (3 * ‖u₀‖ ^ 2) / T ^ 3 := by linarith
      _ = (4 * (2 * ‖u₀‖) ^ 3 + 9 * ‖u₀‖ ^ 2 + 2 * ‖u₀‖) / T ^ 3 := by ring
  exact ⟨h1, h2⟩

private lemma charBranchScaled_asymptotics_raw (r : ℝ) (n : ℤ) :
    (fun T : ℝ ↦ charBranchScaled r n T -
      (charBranchBase r n - charBranchBase r n / (T : ℂ) +
        (charBranchBase r n + charBranchBase r n ^ 2 / 2) / (T : ℂ) ^ 2)) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  have hbd := (charBranchScaled_error_bounds r n).2
  set C : ℝ := 4 * (2 * ‖charBranchBase r n‖) ^ 3 + 9 * ‖charBranchBase r n‖ ^ 2 +
    2 * ‖charBranchBase r n‖
  refine IsBigO.of_bound C ?_
  refine (hbd.and (eventually_gt_atTop (0 : ℝ))).mono fun T ⟨hT, hTpos⟩ ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  simpa [C, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hT

/-- Large-delay asymptotic expansion of the scaled spectral branch `u_n(r, T) = T * λ_n(r, T)`
for any `r > 0` and fixed mode `n : ℤ` (generalizing eq. `\label{spectrumwithr}`):
`T * λ_n(r, T) = -(log r)² / (2 T²) - 2 n² π² / T² + (log r + 2π i n) *`
`(1 - 1/T + (1 + log r)/T²) + O(T⁻³)` as `T → ∞`. -/
theorem charBranchScaled_asymptotics (r : ℝ) (n : ℤ) :
    (fun T : ℝ ↦ (T : ℂ) * charBranchSol r n T -
      ((-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
        2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
        ((Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I) *
          (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2))) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  have hraw := charBranchScaled_asymptotics_raw r n
  refine hraw.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [charBranchSol, mul_div_cancel₀ _ hTc]
  congr 1
  rw [charBranchBase_def]
  have hI2 : I ^ 2 = (-1 : ℂ) := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- Large-delay asymptotic expansion for `r = 1` and fixed mode `n : ℤ` (eq. `\label{spectrumr=1}`):
`T * λ_n(1, T) = -2 n² π² / T² + 2 i n π * (1 - 1 / T + 1 / T²) + O(T⁻³)` as `T → ∞`. -/
theorem charBranchScaled_asymptotics_r_one (n : ℤ) :
    (fun T : ℝ ↦ (T : ℂ) * charBranchSol 1 n T -
      (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
        2 * I * (n : ℂ) * (π : ℂ) * (1 - 1 / (T : ℂ) + 1 / (T : ℂ) ^ 2))) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  refine (charBranchScaled_asymptotics 1 n).congr' (Eventually.of_forall fun T ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  simp only [Real.log_one, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero,
    zero_div, zero_sub, zero_add, add_zero]
  ring_nf

/-- Resummed large-delay spectral asymptotic expansion for `r = 1` and fixed mode `n : ℤ`
(eq. `\label{spectrumr=1}`, lines 258–259):
`λ_n(1, T) = -2 n² π² / T³ + 2 i n π / (T + 1) + O(T⁻⁴)` as `T → ∞`. -/
theorem charBranchSol_resummed_asymptotics_r_one (n : ℤ) :
    (fun T : ℝ ↦ charBranchSol 1 n T -
      (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2) / (T : ℂ) ^ 3 +
        2 * I * (n : ℂ) * (π : ℂ) / ((T : ℂ) + 1))) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 4) := by
  obtain ⟨C, hC⟩ := (charBranchScaled_asymptotics_r_one n).bound
  rw [eventually_atTop] at hC
  obtain ⟨M, hM⟩ := hC
  refine IsBigO.of_bound (max C 0 + 2 * |(n : ℝ)| * π) ?_
  rw [eventually_atTop]
  refine ⟨max (max M 1) 0, fun T hT ↦ ?_⟩
  have hM1 : max M 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTM : M ≤ T := le_trans (le_max_left _ _) hM1
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hM1
  have hTpos : 0 < T := by linarith
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
  have hTc1 : (T : ℂ) + 1 ≠ 0 := by
    have : ((T + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using this
  have hbd := hM T hTM
  rw [Real.norm_of_nonneg (by positivity)] at hbd
  have hsplit : charBranchSol 1 n T -
      (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2) / (T : ℂ) ^ 3 +
        2 * I * (n : ℂ) * (π : ℂ) / ((T : ℂ) + 1)) =
      ((T : ℂ) * charBranchSol 1 n T -
        (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
          2 * I * (n : ℂ) * (π : ℂ) * (1 - 1 / (T : ℂ) + 1 / (T : ℂ) ^ 2))) / (T : ℂ) +
      (2 * I * (n : ℂ) * (π : ℂ)) / ((T : ℂ) ^ 3 * ((T : ℂ) + 1)) := by
    field_simp [hTc, hTc1]
    ring
  rw [hsplit, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖((T : ℂ) * charBranchSol 1 n T -
      (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
        2 * I * (n : ℂ) * (π : ℂ) * (1 - 1 / (T : ℂ) + 1 / (T : ℂ) ^ 2))) / (T : ℂ)‖ ≤
      max C 0 * (1 / T ^ 4) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
    calc ‖(T : ℂ) * charBranchSol 1 n T -
            (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
              2 * I * (n : ℂ) * (π : ℂ) * (1 - 1 / (T : ℂ) + 1 / (T : ℂ) ^ 2))‖ / T
        ≤ (C * (1 / T ^ 3)) / T := div_le_div_of_nonneg_right hbd hTpos.le
      _ ≤ (max C 0 * (1 / T ^ 3)) / T := by
            gcongr
            exact le_max_left C 0
      _ = max C 0 * (1 / T ^ 4) := by ring
  have h2 : ‖(2 * I * (n : ℂ) * (π : ℂ)) / ((T : ℂ) ^ 3 * ((T : ℂ) + 1))‖ ≤
      (2 * |(n : ℝ)| * π) * (1 / T ^ 4) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
    have hT1_norm : ‖(T : ℂ) + 1‖ = T + 1 := by
      have : (T : ℂ) + 1 = ((T + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hT1_norm]
    have hden : T ^ 4 ≤ T ^ 3 * (T + 1) := by nlinarith [pow_pos hTpos 3]
    calc 2 * |(n : ℝ)| * π / (T ^ 3 * (T + 1))
        ≤ 2 * |(n : ℝ)| * π / T ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (2 * |(n : ℝ)| * π) * (1 / T ^ 4) := by ring
  calc ‖((T : ℂ) * charBranchSol 1 n T -
          (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
            2 * I * (n : ℂ) * (π : ℂ) * (1 - 1 / (T : ℂ) + 1 / (T : ℂ) ^ 2))) / (T : ℂ) +
        (2 * I * (n : ℂ) * (π : ℂ)) / ((T : ℂ) ^ 3 * ((T : ℂ) + 1))‖
      ≤ ‖((T : ℂ) * charBranchSol 1 n T -
          (-(2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
            2 * I * (n : ℂ) * (π : ℂ) * (1 - 1 / (T : ℂ) + 1 / (T : ℂ) ^ 2))) / (T : ℂ)‖ +
        ‖(2 * I * (n : ℂ) * (π : ℂ)) / ((T : ℂ) ^ 3 * ((T : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ max C 0 * (1 / T ^ 4) + (2 * |(n : ℝ)| * π) * (1 / T ^ 4) := add_le_add h1 h2
    _ = (max C 0 + 2 * |(n : ℝ)| * π) * (1 / T ^ 4) := by ring

private lemma complex_approx_re (r : ℝ) (n : ℤ) (T : ℝ) :
    ((-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
        2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
      ((Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I) *
        (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2)).re =
      Real.log r * (1 - 1 / T + (1 + Real.log r) / T ^ 2) -
        (Real.log r) ^ 2 / (2 * T ^ 2) - 2 * (n : ℝ) ^ 2 * π ^ 2 / T ^ 2 := by
  have h1 : (-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
      2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) =
      ((-(Real.log r) ^ 2 / (2 * T ^ 2) - 2 * (n : ℝ) ^ 2 * π ^ 2 / T ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2) =
      ((1 - 1 / T + (1 + Real.log r) / T ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hcoeff : 2 * (n : ℂ) * (π : ℂ) = ((2 * (n : ℝ) * π : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, hcoeff, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma complex_approx_im (r : ℝ) (n : ℤ) (T : ℝ) :
    ((-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
        2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
      ((Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I) *
        (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2)).im =
      2 * (n : ℝ) * π * (1 - 1 / T + (1 + Real.log r) / T ^ 2) := by
  have h1 : (-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
      2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) =
      ((-(Real.log r) ^ 2 / (2 * T ^ 2) - 2 * (n : ℝ) ^ 2 * π ^ 2 / T ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2) =
      ((1 - 1 / T + (1 + Real.log r) / T ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hcoeff : 2 * (n : ℂ) * (π : ℂ) = ((2 * (n : ℝ) * π : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, hcoeff, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.add_im,
    Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Real part asymptotic expansion for `r > 0` and fixed mode `n : ℤ`:
`Re(T * λ_n(r, T)) = log r * (1 - 1/T + (1 + log r)/T²) - (log r)² / (2 T²) - 2 n² π² / T²`
`+ O(T⁻³)` as `T → ∞`. -/
theorem charBranchSol_re_asymptotics (r : ℝ) (n : ℤ) :
    (fun T : ℝ ↦ ((T : ℂ) * charBranchSol r n T).re -
      (Real.log r * (1 - 1 / T + (1 + Real.log r) / T ^ 2) -
        (Real.log r) ^ 2 / (2 * T ^ 2) - 2 * (n : ℝ) ^ 2 * π ^ 2 / T ^ 2)) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  have hre : (fun T : ℝ ↦ Complex.reCLM (((T : ℂ) * charBranchSol r n T) -
      ((-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
        2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
        ((Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I) *
          (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2)))) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) :=
    (Complex.reCLM.isBigO_comp _ _).trans (charBranchScaled_asymptotics r n)
  refine hre.congr' (Eventually.of_forall fun T ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  change Complex.reCLM _ = _
  rw [Complex.reCLM_apply, Complex.sub_re, complex_approx_re]

/-- Real part asymptotic expansion for `r = 1` and fixed mode `n : ℤ` (eq. `\label{spectrumr=1}`):
`Re(T * λ_n(1, T)) = -2 n² π² / T² + O(T⁻³)` as `T → ∞`. -/
theorem charBranchSol_re_asymptotics_r_one (n : ℤ) :
    (fun T : ℝ ↦ ((T : ℂ) * charBranchSol 1 n T).re -
      (-(2 * (n : ℝ) ^ 2 * π ^ 2 / T ^ 2))) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  simpa [Real.log_one] using charBranchSol_re_asymptotics 1 n

/-- Imaginary part asymptotic expansion for `r > 0` and fixed mode `n : ℤ`:
`Im(T * λ_n(r, T)) = 2 n π * (1 - 1 / T + (1 + log r) / T²) + O(T⁻³)` as `T → ∞`. -/
theorem charBranchSol_im_asymptotics (r : ℝ) (n : ℤ) :
    (fun T : ℝ ↦ ((T : ℂ) * charBranchSol r n T).im -
      2 * (n : ℝ) * π * (1 - 1 / T + (1 + Real.log r) / T ^ 2)) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  have him : (fun T : ℝ ↦ Complex.imCLM (((T : ℂ) * charBranchSol r n T) -
      ((-(Real.log r : ℂ) ^ 2 / (2 * (T : ℂ) ^ 2) -
        2 * (n : ℂ) ^ 2 * (π : ℂ) ^ 2 / (T : ℂ) ^ 2) +
        ((Real.log r : ℂ) + 2 * (n : ℂ) * (π : ℂ) * I) *
          (1 - 1 / (T : ℂ) + (1 + (Real.log r : ℂ)) / (T : ℂ) ^ 2)))) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) :=
    (Complex.imCLM.isBigO_comp _ _).trans (charBranchScaled_asymptotics r n)
  refine him.congr' (Eventually.of_forall fun T ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  change Complex.imCLM _ = _
  rw [Complex.imCLM_apply, Complex.sub_im, complex_approx_im]

/-- Imaginary part asymptotic expansion for `r = 1` and fixed mode `n : ℤ`
(eq. `\label{spectrumr=1}`):
`Im(T * λ_n(1, T)) = 2 n π * (1 - 1 / T + 1 / T²) + O(T⁻³)` as `T → ∞`. -/
theorem charBranchSol_im_asymptotics_r_one (n : ℤ) :
    (fun T : ℝ ↦ ((T : ℂ) * charBranchSol 1 n T).im -
      2 * (n : ℝ) * π * (1 - 1 / T + 1 / T ^ 2)) =O[atTop]
      (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  simpa [Real.log_one] using charBranchSol_im_asymptotics 1 n

/-- Concrete discrepancy witness for eq. `\label{spectrumwithr}` (line 276) of `arXiv:2308.12172`:
for `r = exp 2` and `n = 0`, the exact `O(T⁻²)` real coefficient of `T * λ₀(r, T)` is
`log r * (1 + log r) - (log r)² / 2 = 2 * 3 - 2 = 4`, whereas eq. `\label{spectrumwithr}` prints
`-(log r) / 2` in place of `-(log r)² / 2`, giving `2 * 3 - 1 = 5 ≠ 4`. Consequently, the
printed expression differs from the exact root `T * charBranchSol (exp 2) 0 T` by `(1 : ℝ) / T²`
rather than `O(T⁻³)`. -/
theorem spectrumwithr_discrepancy_witness :
    let r : ℝ := Real.exp 2
    ¬ (fun T : ℝ ↦ ((T : ℂ) * charBranchSol r 0 T).re -
        (Real.log r * (1 - 1 / T + (1 + Real.log r) / T ^ 2) - Real.log r / (2 * T ^ 2))) =O[atTop]
        (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
  intro r hbig
  have hexact := charBranchSol_re_asymptotics r 0
  have hdiff := hexact.sub hbig
  have hsimpl : (fun T : ℝ ↦ (1 : ℝ) / T ^ 2) =O[atTop] (fun T : ℝ ↦ (1 : ℝ) / T ^ 3) := by
    refine hdiff.congr' (Eventually.of_forall fun T ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    rw [Real.log_exp 2]
    norm_num
    ring
  obtain ⟨c, hc⟩ := hsimpl.bound
  rw [eventually_atTop] at hc
  obtain ⟨M, hM⟩ := hc
  set T : ℝ := max (max M 1) (|c| + 1)
  have hTM : M ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTc : |c| + 1 ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hbd := hM T hTM
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ T ^ 3)
  have hcalc1 : (1 / T ^ 2) * T ^ 3 = T := by field_simp [hTpos.ne']
  have hcalc2 : c * (1 / T ^ 3) * T ^ 3 = c := by field_simp [hTpos.ne']
  rw [hcalc1, hcalc2] at hmul
  linarith [le_abs_self c]

end SpectralAsymptotics

end Papers.arxiv_2308_12172
