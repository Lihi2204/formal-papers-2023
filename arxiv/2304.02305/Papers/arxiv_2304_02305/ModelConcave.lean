module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2304_02305.AlgebraicLemmas
public import Papers.arxiv_2304_02305.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02305.ModelBasic
import Papers.arxiv_2304_02305.WavefrontTheory

/-! # Necessary Sign Condition and Strictly Concave Convection Regime

Establishes the necessary condition `C_g < 0` for decreasing wavefronts in the two-group
biased-movement model, characterizes strict concavity, concavity, strict convexity, and convexity
of the convective flux `modelF`, proves non-existence when `f` is convex on `[α, β]`, and derives
the wavefront existence criteria in the strictly concave regime along with joint non-vacuity.

## Main declarations

- `prop_CN`, `prop_CN_of_isForwardBackwardBistable`: necessity of `C_g < 0` for decreasing
  wavefronts.
- `deriv_deriv_modelF`, `modelF_convex_comb_sub`: second derivative of `modelF` and its exact
  cubic convex-combination identity.
- `strictConcaveOn_modelF_Icc_iff`, `concaveOn_modelF_Icc_iff`,
  `strictConvexOn_modelF_Icc_iff`, `convexOn_modelF_Icc_iff`, `strictConcaveOn_modelF_iff`,
  `IsModelAdmissible.strictConcaveOn_modelF_iff`, `concaveOn_modelF_iff`,
  `strictConvexOn_modelF_iff`, `convexOn_modelF_iff`: convexity and concavity characterizations of
  `modelF`.
- `not_strictConvexOn_modelF_of_Cg_neg`, `admissibleSpeeds_eq_empty_of_convexOn_Icc`,
  `admissibleSpeeds_model_eq_empty_of_convexOn_Icc`: impossibility of strict convexity under
  `C_g < 0` and non-existence of wavefronts when `f` is convex on `[α, β]`.
- `modelF_diffQuot_gap_strictConcave`, `theorem_mainmodel`, `cor_lmmk`, `rem_specific1`,
  `nonempty_triangleTg`, `exists_admissible_params_mainmodel`: difference-quotient gap, existence
  of a nonempty bounded interval of admissible speeds in the strictly concave regime, simplified
  radical criterion, parameter triangle criterion, and concrete joint non-vacuity.

## Source correspondence

Formalizes results from Sections 2.2 and 4.1 of `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305`):
- Proposition `\ref{p:CN}`: `prop_CN`, `prop_CN_of_isForwardBackwardBistable`.
- Lemma `\ref{lem:conc}` (`\eqref{e:restr2}`): `strictConcaveOn_modelF_iff`,
  `IsModelAdmissible.strictConcaveOn_modelF_iff`.
- Remark `\ref{rem:convf}` and Section 2 convex case: `strictConvexOn_modelF_iff`,
  `not_strictConvexOn_modelF_of_Cg_neg`, `admissibleSpeeds_eq_empty_of_convexOn_Icc`,
  `admissibleSpeeds_model_eq_empty_of_convexOn_Icc`.
- Equation `\eqref{e:lefthandside}` and Theorem `\ref{t:mainmodel}` (`\eqref{e:restr3}`):
  `modelF_diffQuot_gap_strictConcave`, `theorem_mainmodel`.
- Corollary `\ref{c:lmmk}` (`\eqref{e:lpoi}`): `cor_lmmk`.
- Remark `\ref{rem:specific1}` and `\eqref{e:triangleT}`: `rem_specific1`, `nonempty_triangleTg`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_02305

open Filter Set Topology

/-! ### Private helpers for model parameters, derivatives, and convex combinations -/

private lemma modelF_neg_left (Ci Cg Di Dg : ℝ) :
    modelF (-Ci) (-Cg) Di Dg = fun u ↦ -modelF Ci Cg Di Dg u := by
  funext u
  rw [modelF_def, modelF_def]
  ring

private lemma deriv_modelD_alpha_mul_modelG_pos {Di Dg lamI lamG kI : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    0 < deriv (modelD Di Dg) (modelAlpha Di Dg) *
      modelG lamI lamG kI 0 (modelAlpha Di Dg) := by
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  have h0α : 0 < modelAlpha Di Dg := by rw [modelAlpha_def]; linarith
  have hsum : 0 < modelRi kI lamI + lamG := by linarith
  have hα_lt1 : modelAlpha Di Dg < 1 := by rw [modelAlpha_def]; linarith
  have hD' : deriv (modelD Di Dg) (modelAlpha Di Dg) < 0 := by
    rw [(hasDerivAt_modelD Di Dg (modelAlpha Di Dg)).deriv, modelAlpha_def]
    have heq : -(Di - Dg) * (4 - 6 * (2 / 3 - modelOmega Di Dg / 3)) =
        -2 * (Di - Dg) * modelOmega Di Dg := by ring
    rw [heq]
    nlinarith
  have hg : modelG lamI lamG kI 0 (modelAlpha Di Dg) < 0 := by
    rw [modelG_factored hsum.ne']
    have h1 : 0 < (modelRi kI lamI + lamG) * modelAlpha Di Dg * (1 - modelAlpha Di Dg) :=
      mul_pos (mul_pos hsum h0α) (by linarith)
    have h2 : modelAlpha Di Dg - modelGamma (modelRi kI lamI) lamG < 0 := by linarith [hγ_mem.1]
    exact mul_neg_of_pos_of_neg h1 h2
  exact mul_pos_of_neg_of_neg hD' hg

private lemma deriv_modelD_beta_mul_modelG_pos {Di Dg lamI lamG kI : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    0 < deriv (modelD Di Dg) (modelBeta Di Dg) *
      modelG lamI lamG kI 0 (modelBeta Di Dg) := by
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  have h0β : 0 < modelBeta Di Dg := by rw [modelBeta_def]; linarith
  have hβ1 : modelBeta Di Dg < 1 := by rw [modelBeta_def]; linarith
  have hsum : 0 < modelRi kI lamI + lamG := by linarith
  have hD' : 0 < deriv (modelD Di Dg) (modelBeta Di Dg) := by
    rw [(hasDerivAt_modelD Di Dg (modelBeta Di Dg)).deriv, modelBeta_def]
    have heq : -(Di - Dg) * (4 - 6 * (2 / 3 + modelOmega Di Dg / 3)) =
        2 * (Di - Dg) * modelOmega Di Dg := by ring
    rw [heq]
    nlinarith
  have hg : 0 < modelG lamI lamG kI 0 (modelBeta Di Dg) := by
    rw [modelG_factored hsum.ne']
    have h1 : 0 < (modelRi kI lamI + lamG) * modelBeta Di Dg * (1 - modelBeta Di Dg) :=
      mul_pos (mul_pos hsum h0β) (by linarith)
    have h2 : 0 < modelBeta Di Dg - modelGamma (modelRi kI lamI) lamG := by linarith [hγ_mem.2]
    exact mul_pos h1 h2
  exact mul_pos hD' hg

private lemma deriv_modelF_alpha_sub_beta (Ci Cg Di Dg : ℝ) :
    deriv (modelF Ci Cg Di Dg) (modelAlpha Di Dg) -
        deriv (modelF Ci Cg Di Dg) (modelBeta Di Dg) =
      -4 / 3 * modelQ Cg Dg * modelOmega Di Dg := by
  rw [(hasDerivAt_modelF Ci Cg Di Dg (modelAlpha Di Dg)).deriv,
    (hasDerivAt_modelF Ci Cg Di Dg (modelBeta Di Dg)).deriv,
    modelAlpha_def, modelBeta_def, modelQ_def]
  ring

private lemma modelIsForwardBackwardBistable_of_contDiffOn {f : ℝ → ℝ}
    {Di Dg lamI lamG kI kG : ℝ} (hDg : 0 < Dg) (hDi : 4 * Dg < Di)
    (hrI : 0 < modelRi kI lamI) (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    IsForwardBackwardBistable (modelAlpha Di Dg) (modelGamma (modelRi kI lamI) lamG)
      (modelBeta Di Dg) f (modelD Di Dg) (modelG lamI lamG kI kG) := by
  obtain ⟨α, β, h0α, hαβ, hβ1, hDcd, hDpos1, hDneg, hDpos2⟩ :=
    (modelD_satisfies_D_iff Di Dg).mpr ⟨hDg, hDi⟩
  obtain ⟨rfl, rfl⟩ := modelD_zeros_eq h0α hαβ hβ1 hDpos1 hDneg hDpos2
  obtain ⟨γ, h0γ, hγ1, hGcd, hGneg, hGpos, hG0, hGγ, hG1⟩ :=
    (modelG_satisfies_g_iff lamI lamG kI kG).mpr ⟨hkG, hlamG, hrI⟩
  obtain rfl := modelG_zero_eq h0γ hγ1 hGneg hGpos hG1
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  rw [isForwardBackwardBistable_iff]
  exact ⟨h0α, hγ_mem.1, hγ_mem.2, hβ1, hf,
    hDcd, hDpos1, hDneg, hDpos2, hGcd, hGneg, hGpos, hG0, hGγ, hG1⟩

private lemma weighted_mid_mem_Ioo {A B x y a b : ℝ}
    (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) (hxy : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ((a + 1) * x + (b + 1) * y) / 3 ∈ Ioo A B := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hlo : 3 * x < (a + 1) * x + (1 - a + 1) * y := by nlinarith
    have hhi : (a + 1) * x + (1 - a + 1) * y < 3 * y := by nlinarith
    exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
  · have hlo : 3 * y < (a + 1) * x + (1 - a + 1) * y := by nlinarith
    have hhi : (a + 1) * x + (1 - a + 1) * y < 3 * x := by nlinarith
    exact ⟨by linarith [hy.1], by linarith [hx.2]⟩

private lemma linear_nonpos_on_Ioo_iff {a b A B : ℝ} (hAB : A < B) :
    (∀ u ∈ Ioo A B, a * u + b ≤ 0) ↔ a * A + b ≤ 0 ∧ a * B + b ≤ 0 := by
  have hcont : Continuous (fun u ↦ a * u + b) :=
    (continuous_const.mul continuous_id).add continuous_const
  constructor
  · intro h
    exact ⟨le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hAB) fun u hu ↦ h u hu),
      le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hAB) fun u hu ↦ h u hu)⟩
  · rintro ⟨hA, hB⟩ u ⟨huA, huB⟩
    have hcomb : (B - A) * (a * u + b) = (B - u) * (a * A + b) + (u - A) * (a * B + b) := by
      ring
    have hpos : 0 < B - A := sub_pos.mpr hAB
    have h1 : (B - u) * (a * A + b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huB.le) hA
    have h2 : (u - A) * (a * B + b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huA.le) hB
    nlinarith

private lemma strictConcave_on_Icc_mid_point {f : ℝ → ℝ} {A B u : ℝ} (hAB : A < B)
    (hconc : StrictConcaveOn ℝ (Icc A B) f) (hu : u ∈ Ioo A B) :
    (u ≤ (A + B) / 2 →
      (1 / 2 : ℝ) * f A + (1 / 2 : ℝ) * f (2 * u - A) <
        f ((1 / 2 : ℝ) * A + (1 / 2 : ℝ) * (2 * u - A))) ∧
    ((A + B) / 2 < u →
      (1 / 2 : ℝ) * f (2 * u - B) + (1 / 2 : ℝ) * f B <
        f ((1 / 2 : ℝ) * (2 * u - B) + (1 / 2 : ℝ) * B)) := by
  constructor
  · intro hlo
    simpa [smul_eq_mul] using
      hconc.2 ⟨le_rfl, hAB.le⟩ ⟨by linarith [hu.1], by linarith [hlo]⟩
        (by linarith [hu.1]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
  · intro hhi
    simpa [smul_eq_mul] using
      hconc.2 ⟨by linarith [hhi], by linarith [hu.2]⟩ ⟨hAB.le, le_rfl⟩
        (by linarith [hu.2]) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)

private lemma concave_on_Icc_mid_point {f : ℝ → ℝ} {A B u : ℝ} (hAB : A < B)
    (hconc : ConcaveOn ℝ (Icc A B) f) (hu : u ∈ Ioo A B) :
    (u ≤ (A + B) / 2 →
      (1 / 2 : ℝ) * f A + (1 / 2 : ℝ) * f (2 * u - A) ≤
        f ((1 / 2 : ℝ) * A + (1 / 2 : ℝ) * (2 * u - A))) ∧
    ((A + B) / 2 < u →
      (1 / 2 : ℝ) * f (2 * u - B) + (1 / 2 : ℝ) * f B ≤
        f ((1 / 2 : ℝ) * (2 * u - B) + (1 / 2 : ℝ) * B)) := by
  constructor
  · intro hlo
    simpa [smul_eq_mul] using
      hconc.2 ⟨le_rfl, hAB.le⟩ ⟨by linarith [hu.1], by linarith [hlo]⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  · intro hhi
    simpa [smul_eq_mul] using
      hconc.2 ⟨by linarith [hhi], by linarith [hu.2]⟩ ⟨hAB.le, le_rfl⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-! ## Section 1: Necessary Sign Condition `C_g < 0` -/

/-- If the two-group biased-movement model admits decreasing wavefronts under the admissibility
conditions for `(D)` and `(g)` with `γ ∈ (α, β)`, then necessarily `C_g < 0`. -/
theorem prop_CN {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg))
    (hne : (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)).Nonempty) :
    Cg < 0 := by
  subst hkG
  have hfb := modelIsForwardBackwardBistable_of_contDiffOn hDg hDi hrI rfl hlamG hγ_lo hγ_hi
    (contDiff_modelF Ci Cg Di Dg).contDiffOn
  have hgap := necessary_condition_deriv_gap hfb hne
  have hpos1 : 0 < Real.sqrt (deriv (modelD Di Dg) (modelAlpha Di Dg) *
      modelG lamI lamG kI 0 (modelAlpha Di Dg)) :=
    Real.sqrt_pos.mpr (deriv_modelD_alpha_mul_modelG_pos hDg hDi hrI hlamG hγ_lo hγ_hi)
  have hpos2 : 0 < Real.sqrt (deriv (modelD Di Dg) (modelBeta Di Dg) *
      modelG lamI lamG kI 0 (modelBeta Di Dg)) :=
    Real.sqrt_pos.mpr (deriv_modelD_beta_mul_modelG_pos hDg hDi hrI hlamG hγ_lo hγ_hi)
  have hderiv_pos :
      0 < deriv (modelF Ci Cg Di Dg) (modelAlpha Di Dg) -
        deriv (modelF Ci Cg Di Dg) (modelBeta Di Dg) := by
    linarith
  rw [deriv_modelF_alpha_sub_beta, modelQ_def] at hderiv_pos
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hneg : Cg * Dg < 0 := by nlinarith
  nlinarith

/-- Forward-backward-forward bistability of the model coefficients together with the existence of a
decreasing wavefront forces `C_g < 0`. -/
theorem prop_CN_of_isForwardBackwardBistable {α γ β Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hfb : IsForwardBackwardBistable α γ β
      (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG))
    (hne : (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)).Nonempty) :
    Cg < 0 := by
  rcases isForwardBackwardBistable_iff.mp hfb with
    ⟨h0α, hαγ, hγβ, hβ1, _, hDcd, hDpos1, hDneg, hDpos2, hGcd, hGneg, hGpos, hG0, hGγ, hG1⟩
  have ⟨hDg, hDi⟩ := (modelD_satisfies_D_iff Di Dg).mp
    ⟨α, β, h0α, hαγ.trans hγβ, hβ1, hDcd, hDpos1, hDneg, hDpos2⟩
  obtain ⟨rfl, rfl⟩ := modelD_zeros_eq h0α (hαγ.trans hγβ) hβ1 hDpos1 hDneg hDpos2
  have ⟨hkG, hlamG, hrI⟩ := (modelG_satisfies_g_iff lamI lamG kI kG).mp
    ⟨γ, h0α.trans hαγ, hγβ.trans hβ1, hGcd, hGneg, hGpos, hG0, hGγ, hG1⟩
  obtain rfl := modelG_zero_eq (h0α.trans hαγ) (hγβ.trans hβ1) hGneg hGpos hG1
  have ⟨hγ_lo, hγ_hi⟩ := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mp ⟨hαγ, hγβ⟩
  exact prop_CN hDg hDi hrI hkG hlamG hγ_lo hγ_hi hne

/-! ## Section 2: Second Derivative and Convexity/Concavity Characterizations -/

/-- Exact formula for the second derivative of the convective flux `modelF`:
`f''(u) = -6 p u + 4 p + 2 q`. -/
theorem deriv_deriv_modelF (Ci Cg Di Dg u : ℝ) :
    deriv (deriv (modelF Ci Cg Di Dg)) u =
      -6 * modelP Ci Cg Di Dg * u + 4 * modelP Ci Cg Di Dg + 2 * modelQ Cg Dg := by
  have heq : deriv (modelF Ci Cg Di Dg) = fun x : ℝ ↦
      -(Ci * Di + Cg * Dg) * (3 * x ^ 2 - 4 * x + 1) + Cg * Dg * (2 * x - 1) := by
    funext x
    exact (hasDerivAt_modelF Ci Cg Di Dg x).deriv
  rw [heq]
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
  have h1 : HasDerivAt (fun x : ℝ ↦ -(Ci * Di + Cg * Dg) * (3 * x ^ 2 - 4 * x + 1))
      (-(Ci * Di + Cg * Dg) * (3 * ((2 : ℕ) * u ^ (2 - 1)) - 4 * 1 + 0)) u :=
    (((hsq.const_mul 3).sub ((hasDerivAt_id u).const_mul 4)).add
      (hasDerivAt_const u (1 : ℝ))).const_mul _
  have h2 : HasDerivAt (fun x : ℝ ↦ Cg * Dg * (2 * x - 1)) (Cg * Dg * (2 * 1 - 0)) u :=
    (((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_const u (1 : ℝ))).const_mul _
  have hsum : HasDerivAt (fun x : ℝ ↦ -(Ci * Di + Cg * Dg) * (3 * x ^ 2 - 4 * x + 1) +
      Cg * Dg * (2 * x - 1))
      (-(Ci * Di + Cg * Dg) * (3 * ((2 : ℕ) * u ^ (2 - 1)) - 4 * 1 + 0) + Cg * Dg * (2 * 1 - 0))
      u := h1.add h2
  rw [hsum.deriv, modelP_def, modelQ_def]
  norm_num
  ring

/-- Exact cubic convex-combination identity for `modelF`: for `a + b = 1`,
`f(a x + b y) - (a f(x) + b f(y)) = a b (x - y)^2 (- (-3 p w + 2 p + q))` where
`w = ((a + 1) x + (b + 1) y) / 3`. -/
theorem modelF_convex_comb_sub (Ci Cg Di Dg x y a b : ℝ) (hab : a + b = 1) :
    modelF Ci Cg Di Dg (a * x + b * y) -
        (a * modelF Ci Cg Di Dg x + b * modelF Ci Cg Di Dg y) =
      a * b * (x - y) ^ 2 *
        (-(-3 * modelP Ci Cg Di Dg * (((a + 1) * x + (b + 1) * y) / 3) +
          2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
  have hb : b = 1 - a := by linarith
  subst hb
  rw [modelF_def, modelF_def, modelF_def, modelP_def, modelQ_def]
  ring

/-- Characterization of strict concavity of `modelF` on any nontrivial closed interval `[A, B]`
in terms of negativity of `-3 p u + 2 p + q` on `(A, B)`. -/
theorem strictConcaveOn_modelF_Icc_iff {Ci Cg Di Dg A B : ℝ} (hAB : A < B) :
    StrictConcaveOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ∀ u ∈ Ioo A B,
        -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg < 0 := by
  constructor
  · intro hconc u hu
    rcases le_or_gt u ((A + B) / 2) with hlo | hhi
    · have h1 := (strictConcave_on_Icc_mid_point hAB hconc hu).1 hlo
      have hid := modelF_convex_comb_sub Ci Cg Di Dg A (2 * u - A) (1 / 2) (1 / 2) (by norm_num)
      have hw : ((1 / 2 + 1) * A + (1 / 2 + 1) * (2 * u - A)) / 3 = u := by ring
      rw [hw] at hid
      have hsq : 0 < (1 / 2 : ℝ) * (1 / 2) * (A - (2 * u - A)) ^ 2 := by
        have hne : A - (2 * u - A) ≠ 0 := by linarith [hu.1]
        positivity
      have hprod : 0 < (1 / 2 : ℝ) * (1 / 2) * (A - (2 * u - A)) ^ 2 *
          (-(-3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
        linarith
      nlinarith
    · have h1 := (strictConcave_on_Icc_mid_point hAB hconc hu).2 hhi
      have hid := modelF_convex_comb_sub Ci Cg Di Dg (2 * u - B) B (1 / 2) (1 / 2) (by norm_num)
      have hw : ((1 / 2 + 1) * (2 * u - B) + (1 / 2 + 1) * B) / 3 = u := by ring
      rw [hw] at hid
      have hsq : 0 < (1 / 2 : ℝ) * (1 / 2) * (2 * u - B - B) ^ 2 := by
        have hne : 2 * u - B - B ≠ 0 := by linarith [hu.2]
        positivity
      have hprod : 0 < (1 / 2 : ℝ) * (1 / 2) * (2 * u - B - B) ^ 2 *
          (-(-3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
        linarith
      nlinarith
  · intro hneg
    refine ⟨convex_Icc A B, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hw := weighted_mid_mem_Ioo hx hy hxy ha hb hab
    have hval := hneg _ hw
    have hid := modelF_convex_comb_sub Ci Cg Di Dg x y a b hab
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hcoeff : 0 < a * b * (x - y) ^ 2 := by positivity
    have hpos : 0 < a * b * (x - y) ^ 2 *
        (-(-3 * modelP Ci Cg Di Dg * (((a + 1) * x + (b + 1) * y) / 3) +
          2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) :=
      mul_pos hcoeff (neg_pos.mpr hval)
    linarith

/-- Characterization of concavity of `modelF` on any nontrivial closed interval `[A, B]` in terms
of nonpositivity of `-3 p u + 2 p + q` on `(A, B)`. -/
theorem concaveOn_modelF_Icc_iff {Ci Cg Di Dg A B : ℝ} (hAB : A < B) :
    ConcaveOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ∀ u ∈ Ioo A B,
        -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg ≤ 0 := by
  constructor
  · intro hconc u hu
    rcases le_or_gt u ((A + B) / 2) with hlo | hhi
    · have h1 := (concave_on_Icc_mid_point hAB hconc hu).1 hlo
      have hid := modelF_convex_comb_sub Ci Cg Di Dg A (2 * u - A) (1 / 2) (1 / 2) (by norm_num)
      have hw : ((1 / 2 + 1) * A + (1 / 2 + 1) * (2 * u - A)) / 3 = u := by ring
      rw [hw] at hid
      have hsq : 0 < (1 / 2 : ℝ) * (1 / 2) * (A - (2 * u - A)) ^ 2 := by
        have hne : A - (2 * u - A) ≠ 0 := by linarith [hu.1]
        positivity
      have hprod : 0 ≤ (1 / 2 : ℝ) * (1 / 2) * (A - (2 * u - A)) ^ 2 *
          (-(-3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
        linarith
      nlinarith
    · have h1 := (concave_on_Icc_mid_point hAB hconc hu).2 hhi
      have hid := modelF_convex_comb_sub Ci Cg Di Dg (2 * u - B) B (1 / 2) (1 / 2) (by norm_num)
      have hw : ((1 / 2 + 1) * (2 * u - B) + (1 / 2 + 1) * B) / 3 = u := by ring
      rw [hw] at hid
      have hsq : 0 < (1 / 2 : ℝ) * (1 / 2) * (2 * u - B - B) ^ 2 := by
        have hne : 2 * u - B - B ≠ 0 := by linarith [hu.2]
        positivity
      have hprod : 0 ≤ (1 / 2 : ℝ) * (1 / 2) * (2 * u - B - B) ^ 2 *
          (-(-3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
        linarith
      nlinarith
  · intro hle
    refine ⟨convex_Icc A B, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      have hcomb : a * x + b * x = x := by linear_combination x * hab
      have hrhs : a * modelF Ci Cg Di Dg x + b * modelF Ci Cg Di Dg x =
          modelF Ci Cg Di Dg x := by linear_combination modelF Ci Cg Di Dg x * hab
      rw [hcomb, hrhs]
    · by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simp
      · by_cases hb0 : b = 0
        · subst hb0
          have ha1 : a = 1 := by linarith
          subst ha1
          simp
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hw := weighted_mid_mem_Ioo hx hy hxy ha_pos hb_pos hab
          have hval := hle _ hw
          have hid := modelF_convex_comb_sub Ci Cg Di Dg x y a b hab
          have hcoeff : 0 ≤ a * b * (x - y) ^ 2 := by positivity
          have hnonneg : 0 ≤ a * b * (x - y) ^ 2 *
              (-(-3 * modelP Ci Cg Di Dg * (((a + 1) * x + (b + 1) * y) / 3) +
                2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) :=
            mul_nonneg hcoeff (neg_nonneg.mpr hval)
          linarith

/-- Characterization of strict convexity of `modelF` on any nontrivial closed interval `[A, B]`
in terms of positivity of `-3 p u + 2 p + q` on `(A, B)`. -/
theorem strictConvexOn_modelF_Icc_iff {Ci Cg Di Dg A B : ℝ} (hAB : A < B) :
    StrictConvexOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ∀ u ∈ Ioo A B,
        0 < -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
  have hiff : StrictConvexOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      StrictConcaveOn ℝ (Icc A B) (modelF (-Ci) (-Cg) Di Dg) := by
    rw [modelF_neg_left]
    exact ⟨fun h ↦ h.neg, fun h ↦ by
      have hneg := h.neg
      change StrictConvexOn ℝ (Icc A B) (fun u ↦ - -modelF Ci Cg Di Dg u) at hneg
      simpa [neg_neg] using hneg⟩
  rw [hiff, strictConcaveOn_modelF_Icc_iff hAB]
  constructor <;> intro h u hu
  · have h1 := h u hu
    rw [modelP_def, modelQ_def] at h1 ⊢
    linarith
  · have h1 := h u hu
    rw [modelP_def, modelQ_def] at h1 ⊢
    linarith

/-- Characterization of convexity of `modelF` on any nontrivial closed interval `[A, B]` in terms
of nonnegativity of `-3 p u + 2 p + q` on `(A, B)`. -/
theorem convexOn_modelF_Icc_iff {Ci Cg Di Dg A B : ℝ} (hAB : A < B) :
    ConvexOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ∀ u ∈ Ioo A B,
        0 ≤ -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
  have hiff : ConvexOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ConcaveOn ℝ (Icc A B) (modelF (-Ci) (-Cg) Di Dg) := by
    rw [modelF_neg_left]
    exact ⟨fun h ↦ h.neg, fun h ↦ by
      have hneg := h.neg
      change ConvexOn ℝ (Icc A B) (fun u ↦ - -modelF Ci Cg Di Dg u) at hneg
      simpa [neg_neg] using hneg⟩
  rw [hiff, concaveOn_modelF_Icc_iff hAB]
  constructor <;> intro h u hu
  · have h1 := h u hu
    rw [modelP_def, modelQ_def] at h1 ⊢
    linarith
  · have h1 := h u hu
    rw [modelP_def, modelQ_def] at h1 ⊢
    linarith

/-- Characterization of strict concavity of `modelF` on `[0, 1]` when `C_g < 0` and `D_g > 0`:
`f` is strictly concave on `[0, 1]` if and only if `0 ≤ s d ≤ 3 / 2`. -/
theorem strictConcaveOn_modelF_iff {Ci Cg Di Dg : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg) :
    StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
      0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧ modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 := by
  rw [strictConcaveOn_modelF_Icc_iff zero_lt_one]
  have hq : modelQ Cg Dg < 0 := by rw [modelQ_def]; exact mul_neg_of_neg_of_pos hCg hDg
  have hq_mul : Cg * Dg < 0 := by rwa [modelQ_def] at hq
  have hlin :
      (∀ u ∈ Ioo (0 : ℝ) 1,
        -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg < 0) ↔
      modelQ Cg Dg ≤ modelP Ci Cg Di Dg ∧ modelP Ci Cg Di Dg ≤ -modelQ Cg Dg / 2 := by
    simpa [mem_Ioo, and_imp] using linear_neg_on_Ioo_iff (p := modelP Ci Cg Di Dg) hq
  rw [hlin, modelP_def, modelQ_def, modelS_def, modelRatioD_def, abs_of_neg hCg]
  have hdiv : (Ci / -Cg) * (Di / Dg) = -(Ci * Di) / (Cg * Dg) := by
    field_simp [hCg.ne, hDg.ne']
  rw [hdiv]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact div_nonneg_of_nonpos (by linarith) hq_mul.le
    · rw [div_le_iff_of_neg hq_mul]
      linarith
  · rintro ⟨h1, h2⟩
    have hmul1 : -(Ci * Di) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hneg_div : -(Ci * Di) / (Cg * Dg) < 0 := div_neg_of_pos_of_neg hgt hq_mul
      linarith
    have hmul2 : (3 / 2 : ℝ) * (Cg * Dg) ≤ -(Ci * Di) := (div_le_iff_of_neg hq_mul).mp h2
    exact ⟨by linarith, by linarith⟩

/-- Under `IsModelAdmissible`, `modelF` is strictly concave on `[0, 1]` if and only if
`0 ≤ s d ≤ 3 / 2`. -/
theorem IsModelAdmissible.strictConcaveOn_modelF_iff {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG) :
    StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
      0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧ modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _⟩
  exact Papers.arxiv_2304_02305.strictConcaveOn_modelF_iff hCg hDg

/-- Unconditional characterization of concavity of `modelF` on `[0, 1]`: `f` is concave on
`[0, 1]` if and only if `C_g D_g ≤ C_i D_i + C_g D_g ≤ -C_g D_g / 2`. -/
theorem concaveOn_modelF_iff (Ci Cg Di Dg : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
      Cg * Dg ≤ Ci * Di + Cg * Dg ∧ Ci * Di + Cg * Dg ≤ -(Cg * Dg) / 2 := by
  rw [concaveOn_modelF_Icc_iff zero_lt_one]
  have hlin := linear_nonpos_on_Ioo_iff (a := -3 * modelP Ci Cg Di Dg)
    (b := 2 * modelP Ci Cg Di Dg + modelQ Cg Dg) zero_lt_one
  simp only [mul_zero, zero_add, mul_one] at hlin
  have hlin' :
      (∀ u ∈ Ioo (0 : ℝ) 1,
        -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg ≤ 0) ↔
      2 * modelP Ci Cg Di Dg + modelQ Cg Dg ≤ 0 ∧
        -3 * modelP Ci Cg Di Dg + (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) ≤ 0 := by
    simpa [add_assoc] using hlin
  rw [hlin', modelP_def, modelQ_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Characterization of strict convexity of `modelF` on `[0, 1]` for `C_g ≠ 0` and `D_g > 0`:
`f` is strictly convex on `[0, 1]` if and only if `-C_g D_g / 2 ≤ C_i D_i + C_g D_g ≤ C_g D_g`. -/
theorem strictConvexOn_modelF_iff {Ci Cg Di Dg : ℝ} (hCg : Cg ≠ 0) (hDg : 0 < Dg) :
    StrictConvexOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
      -Cg * Dg / 2 ≤ Ci * Di + Cg * Dg ∧ Ci * Di + Cg * Dg ≤ Cg * Dg := by
  rcases lt_or_gt_of_ne hCg with hCg_neg | hCg_pos
  · constructor
    · intro hconv
      rw [strictConvexOn_modelF_Icc_iff zero_lt_one] at hconv
      have hq : modelQ Cg Dg < 0 := by rw [modelQ_def]; exact mul_neg_of_neg_of_pos hCg_neg hDg
      exact False.elim (not_linear_pos_on_Ioo_of_neg hq fun u hu0 hu1 ↦ hconv u ⟨hu0, hu1⟩)
    · rintro ⟨h1, h2⟩
      have hmul : Cg * Dg < 0 := mul_neg_of_neg_of_pos hCg_neg hDg
      linarith
  · have hiff : StrictConvexOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
        StrictConcaveOn ℝ (Icc 0 1) (modelF (-Ci) (-Cg) Di Dg) := by
      rw [modelF_neg_left]
      exact ⟨fun h ↦ h.neg, fun h ↦ by
        have hneg := h.neg
        change StrictConvexOn ℝ (Icc 0 1) (fun u ↦ - -modelF Ci Cg Di Dg u) at hneg
        simpa [neg_neg] using hneg⟩
    rw [hiff, strictConcaveOn_modelF_iff (neg_lt_zero.mpr hCg_pos) hDg,
      modelS_def, modelRatioD_def, abs_of_neg (neg_lt_zero.mpr hCg_pos)]
    have hdiv : (-Ci / -(-Cg)) * (Di / Dg) = -(Ci * Di) / (Cg * Dg) := by
      field_simp [hCg_pos.ne', hDg.ne']
    rw [hdiv]
    have hq_pos : 0 < Cg * Dg := mul_pos hCg_pos hDg
    constructor
    · rintro ⟨h1, h2⟩
      have hmul1 : 0 ≤ -(Ci * Di) := (div_nonneg_iff.mp h1).elim And.left fun h ↦
        False.elim (by linarith [h.2])
      have hmul2 : -(Ci * Di) ≤ (3 / 2 : ℝ) * (Cg * Dg) := (div_le_iff₀ hq_pos).mp h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      constructor
      · exact div_nonneg (by linarith) hq_pos.le
      · rw [div_le_iff₀ hq_pos]
        linarith

/-- Unconditional characterization of convexity of `modelF` on `[0, 1]`: `f` is convex on
`[0, 1]` if and only if `-C_g D_g / 2 ≤ C_i D_i + C_g D_g ≤ C_g D_g`. -/
theorem convexOn_modelF_iff (Ci Cg Di Dg : ℝ) :
    ConvexOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
      -Cg * Dg / 2 ≤ Ci * Di + Cg * Dg ∧ Ci * Di + Cg * Dg ≤ Cg * Dg := by
  have hiff : ConvexOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ↔
      ConcaveOn ℝ (Icc 0 1) (modelF (-Ci) (-Cg) Di Dg) := by
    rw [modelF_neg_left]
    exact ⟨fun h ↦ h.neg, fun h ↦ by
      have hneg := h.neg
      change ConvexOn ℝ (Icc 0 1) (fun u ↦ - -modelF Ci Cg Di Dg u) at hneg
      simpa [neg_neg] using hneg⟩
  rw [hiff, concaveOn_modelF_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- When `C_g < 0` and `D_g > 0`, the convective flux `modelF` cannot be strictly convex on
`[0, 1]`. -/
theorem not_strictConvexOn_modelF_of_Cg_neg {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) :
    ¬ StrictConvexOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) := by
  rw [strictConvexOn_modelF_iff hCg.ne hDg]
  rintro ⟨h1, h2⟩
  have hmul : Cg * Dg < 0 := mul_neg_of_neg_of_pos hCg hDg
  linarith

/-- For any `C¹` convective flux `f` that is convex on `[α, β]`, the model admits no decreasing
wavefronts (without assuming `C_g < 0`). -/
theorem admissibleSpeeds_eq_empty_of_convexOn_Icc {f : ℝ → ℝ} {Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hconv : ConvexOn ℝ (Icc (modelAlpha Di Dg) (modelBeta Di Dg)) f) :
    admissibleSpeeds f (modelD Di Dg) (modelG lamI lamG kI kG) = ∅ := by
  subst hkG
  rw [eq_empty_iff_forall_notMem]
  intro c hc
  have hfb := modelIsForwardBackwardBistable_of_contDiffOn hDg hDi hrI rfl hlamG hγ_lo hγ_hi hf
  have hgap := necessary_condition_deriv_gap hfb ⟨c, hc⟩
  have hpos1 : 0 < Real.sqrt (deriv (modelD Di Dg) (modelAlpha Di Dg) *
      modelG lamI lamG kI 0 (modelAlpha Di Dg)) :=
    Real.sqrt_pos.mpr (deriv_modelD_alpha_mul_modelG_pos hDg hDi hrI hlamG hγ_lo hγ_hi)
  have hpos2 : 0 < Real.sqrt (deriv (modelD Di Dg) (modelBeta Di Dg) *
      modelG lamI lamG kI 0 (modelBeta Di Dg)) :=
    Real.sqrt_pos.mpr (deriv_modelD_beta_mul_modelG_pos hDg hDi hrI hlamG hγ_lo hγ_hi)
  have hderiv_pos : deriv f (modelAlpha Di Dg) - deriv f (modelBeta Di Dg) > 0 := by linarith
  rcases isForwardBackwardBistable_iff.mp hfb with ⟨h0α, hαγ, hγβ, hβ1, _⟩
  have hαβ : modelAlpha Di Dg < modelBeta Di Dg := hαγ.trans hγβ
  have hα_mem : modelAlpha Di Dg ∈ Ioo (0 : ℝ) 1 := ⟨h0α, hαβ.trans hβ1⟩
  have hβ_mem : modelBeta Di Dg ∈ Ioo (0 : ℝ) 1 := ⟨h0α.trans hαβ, hβ1⟩
  have hdα : HasDerivAt f (deriv f (modelAlpha Di Dg)) (modelAlpha Di Dg) :=
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hα_mem.1 hα_mem.2)).hasDerivAt
  have hdβ : HasDerivAt f (deriv f (modelBeta Di Dg)) (modelBeta Di Dg) :=
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hβ_mem.1 hβ_mem.2)).hasDerivAt
  have hle_left : deriv f (modelAlpha Di Dg) ≤
      (f (modelBeta Di Dg) - f (modelAlpha Di Dg)) / (modelBeta Di Dg - modelAlpha Di Dg) := by
    have htend : Tendsto (slope f (modelAlpha Di Dg)) (𝓝[>] modelAlpha Di Dg)
        (𝓝 (deriv f (modelAlpha Di Dg))) :=
      (hasDerivAt_iff_tendsto_slope.mp hdα).mono_left
        (nhdsWithin_mono _ fun u hu ↦ ne_of_gt hu)
    refine le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hαβ) fun u hu ↦ ?_)
    rw [slope_def_field]
    exact hconv.secant_mono (left_mem_Icc.mpr hαβ.le) (Ioo_subset_Icc_self hu)
      (right_mem_Icc.mpr hαβ.le) hu.1.ne' hαβ.ne' hu.2.le
  have hle_right :
      (f (modelBeta Di Dg) - f (modelAlpha Di Dg)) / (modelBeta Di Dg - modelAlpha Di Dg) ≤
        deriv f (modelBeta Di Dg) := by
    have htend : Tendsto (slope f (modelBeta Di Dg)) (𝓝[<] modelBeta Di Dg)
        (𝓝 (deriv f (modelBeta Di Dg))) :=
      (hasDerivAt_iff_tendsto_slope.mp hdβ).mono_left
        (nhdsWithin_mono _ fun u hu ↦ ne_of_lt hu)
    refine ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hαβ) fun v hv ↦ ?_)
    rw [slope_def_field]
    have hsec := hconv.secant_mono (right_mem_Icc.mpr hαβ.le) (left_mem_Icc.mpr hαβ.le)
      (Ioo_subset_Icc_self hv) hαβ.ne hv.2.ne hv.1.le
    have heq : (f (modelAlpha Di Dg) - f (modelBeta Di Dg)) /
        (modelAlpha Di Dg - modelBeta Di Dg) =
        (f (modelBeta Di Dg) - f (modelAlpha Di Dg)) / (modelBeta Di Dg - modelAlpha Di Dg) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    linarith
  linarith

/-- Specialization to `modelF`: if `modelF` is convex on `[α, β]`, the model admits no
decreasing wavefronts (without assuming `C_g < 0`). -/
theorem admissibleSpeeds_model_eq_empty_of_convexOn_Icc
    {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg))
    (hconv : ConvexOn ℝ (Icc (modelAlpha Di Dg) (modelBeta Di Dg)) (modelF Ci Cg Di Dg)) :
    admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) = ∅ :=
  admissibleSpeeds_eq_empty_of_convexOn_Icc hDg hDi hrI hkG hlamG hγ_lo hγ_hi
    (contDiff_modelF Ci Cg Di Dg).contDiffOn hconv

/-! ## Section 3: Strictly Concave Existence Results and Joint Non-Vacuity -/

/-- Exact computation of `inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β)` for strictly concave
`modelF`, in both `(p, q, γ, ω)` form and original parameter form. -/
theorem modelF_diffQuot_gap_strictConcave {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg)) :
    let α := modelAlpha Di Dg
    let β := modelBeta Di Dg
    let γ := modelGamma (modelRi kI lamI) lamG
    let ω := modelOmega Di Dg
    let p := modelP Ci Cg Di Dg
    let q := modelQ Cg Dg
    let rI := modelRi kI lamI
    sInf (diffQuot (modelF Ci Cg Di Dg) α '' Icc 0 γ) -
        sSup (diffQuot (modelF Ci Cg Di Dg) β '' Icc γ 1) =
      2 / 3 * ω * (p * (γ - 2 / 3) - q) ∧
    sInf (diffQuot (modelF Ci Cg Di Dg) α '' Icc 0 γ) -
        sSup (diffQuot (modelF Ci Cg Di Dg) β '' Icc γ 1) =
      2 * ω / (9 * (rI + lamG)) *
        (Cg * Dg * (-2 * rI - 5 * lamG) + Ci * Di * (rI - 2 * lamG)) := by
  dsimp only
  have hfb := hadm.isForwardBackwardBistable
  rcases isForwardBackwardBistable_iff.mp hfb with ⟨h0α, hαγ, hγβ, hβ1, hf_cd, _⟩
  have h1 := sInf_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc
  have h2 := sSup_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc
  have halg := concave_lhs_algebraic_eq (modelP Ci Cg Di Dg) (modelQ Cg Dg)
    (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
  rcases isModelAdmissible_iff.mp hadm with ⟨_, _, _, hrI, _, hlamG, _⟩
  have hsum : modelRi kI lamI + lamG ≠ 0 := by linarith
  have hpar := concave_lhs_param_eq (Cg := Cg) (Dg := Dg) (Ci := Ci) (Di := Di)
    (rI := modelRi kI lamI) (lamG := lamG) (ω := modelOmega Di Dg) hsum
  have hlhs :
      sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
          Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
        sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
          Icc (modelGamma (modelRi kI lamI) lamG) 1) =
        2 / 3 * modelOmega Di Dg *
          (modelP Ci Cg Di Dg * (modelGamma (modelRi kI lamI) lamG - 2 / 3) - modelQ Cg Dg) := by
    rw [h1, h2, diffQuot_modelF_eq, diffQuot_modelF_eq]
    dsimp only at halg
    rw [modelAlpha_def, modelBeta_def]
    have hα_sub : 2 / 3 - modelOmega Di Dg / 3 = (2 - modelOmega Di Dg) / 3 := by ring
    have hβ_sub : 2 / 3 + modelOmega Di Dg / 3 = (2 + modelOmega Di Dg) / 3 := by ring
    rw [hα_sub, hβ_sub]
    exact halg
  refine ⟨hlhs, ?_⟩
  rw [hlhs]
  dsimp only at hpar
  rw [modelP_def, modelQ_def, modelGamma_def]
  exact hpar

/-- Main existence theorem in the strictly concave regime: under `IsModelAdmissible`, strict
concavity of `modelF` on `[0, 1]`, and the parametric threshold inequality, the set of admissible
wave speeds is a nonempty bounded interval. -/
theorem theorem_mainmodel {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg))
    (hrestr3 :
      (modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) *
        ((Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
            Real.sqrt (1 + modelOmega Di Dg)) /
          (2 * modelMu (modelRi kI lamI) lamG + 5 +
            modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2))) *
        (modelMu (modelRi kI lamI) lamG + 1) <
        2 / 9 * modelEg Cg Dg lamG) :
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)).Nonempty ∧
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)).OrdConnected ∧
    Bornology.IsBounded (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)) := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  have ⟨hsd0, hsd1⟩ := hadm.strictConcaveOn_modelF_iff.mp hconc
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hμ0 : 0 < modelMu (modelRi kI lamI) lamG := by rw [modelMu_def]; exact div_pos hrI hlamG
  have hden_pos : 0 < 2 * modelMu (modelRi kI lamI) lamG + 5 +
      modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2) := by
    have hge : 2 * (modelMu (modelRi kI lamI) lamG + 1) ≤
        2 * modelMu (modelRi kI lamI) lamG + 5 +
          modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2) := by
      nlinarith
    linarith
  have hd4 : 4 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact (lt_div_iff₀ hDg).mpr hDi
  have hd1 : 0 < modelRatioD Di Dg - 1 := by linarith
  have hM_pos : 0 < modelOmega Di Dg *
      (2 * modelMu (modelRi kI lamI) lamG + 5 +
        modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2)) /
      (modelMu (modelRi kI lamI) lamG + 1) * Real.sqrt (Dg * lamG) := by
    positivity
  have hmul := mul_lt_mul_of_pos_left hrestr3 hM_pos
  have hω_eq : modelOmega Di Dg * ((modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4)) =
      Real.sqrt (modelRatioD Di Dg - 1) := by
    rw [modelOmega_eq_ratio hDg.ne', Real.sqrt_div (by linarith)]
    have hd4_pos : 0 < Real.sqrt (modelRatioD Di Dg - 4) := Real.sqrt_pos.mpr (by linarith)
    have hd1_sq : Real.sqrt (modelRatioD Di Dg - 1) ^ 2 = modelRatioD Di Dg - 1 :=
      Real.sq_sqrt hd1.le
    field_simp [hd4_pos.ne']
    nlinarith
  have hL_eq :
      modelOmega Di Dg *
          (2 * modelMu (modelRi kI lamI) lamG + 5 +
            modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2)) /
          (modelMu (modelRi kI lamI) lamG + 1) * Real.sqrt (Dg * lamG) *
        ((modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) *
          ((Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
              Real.sqrt (1 + modelOmega Di Dg)) /
            (2 * modelMu (modelRi kI lamI) lamG + 5 +
              modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2))) *
          (modelMu (modelRi kI lamI) lamG + 1)) =
      Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
        (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
          Real.sqrt (1 + modelOmega Di Dg)) := by
    have hμ1 : modelMu (modelRi kI lamI) lamG + 1 ≠ 0 := by linarith
    calc
      _ = (modelOmega Di Dg * ((modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4))) *
            Real.sqrt (Dg * lamG) *
            (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
              Real.sqrt (1 + modelOmega Di Dg)) *
            ((2 * modelMu (modelRi kI lamI) lamG + 5 +
                modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2)) /
              (2 * modelMu (modelRi kI lamI) lamG + 5 +
                modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2))) *
            ((modelMu (modelRi kI lamI) lamG + 1) / (modelMu (modelRi kI lamI) lamG + 1)) := by
          ring
      _ = Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
            (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
              Real.sqrt (1 + modelOmega Di Dg)) := by
          rw [hω_eq, div_self hden_pos.ne', div_self hμ1]
          ring
  have hR_eq :
      modelOmega Di Dg *
          (2 * modelMu (modelRi kI lamI) lamG + 5 +
            modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2)) /
          (modelMu (modelRi kI lamI) lamG + 1) * Real.sqrt (Dg * lamG) *
        (2 / 9 * modelEg Cg Dg lamG) =
      2 * modelOmega Di Dg / (9 * (modelRi kI lamI + lamG)) *
        (Cg * Dg * (-2 * modelRi kI lamI - 5 * lamG) +
          Ci * Di * (modelRi kI lamI - 2 * lamG)) := by
    have hrt : Real.sqrt (Dg * lamG) * Real.sqrt (Dg / lamG) = Dg := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsq : Dg * lamG * (Dg / lamG) = Dg ^ 2 := by field_simp [hlamG.ne']
      rw [hsq, Real.sqrt_sq hDg.le]
    have hsum : modelRi kI lamI + lamG ≠ 0 := by linarith
    rw [modelEg_def, modelMu_def, modelS_def, modelRatioD_def, abs_of_neg hCg]
    calc
      _ = 2 * modelOmega Di Dg / 9 * (-Cg) * (Real.sqrt (Dg * lamG) * Real.sqrt (Dg / lamG)) *
            ((2 * (modelRi kI lamI / lamG) + 5 +
              (Ci / -Cg) * (Di / Dg) * (modelRi kI lamI / lamG - 2)) /
              (modelRi kI lamI / lamG + 1)) := by
          ring
      _ = 2 * modelOmega Di Dg / 9 * (-Cg) * Dg *
            ((2 * (modelRi kI lamI / lamG) + 5 +
              (Ci / -Cg) * (Di / Dg) * (modelRi kI lamI / lamG - 2)) /
              (modelRi kI lamI / lamG + 1)) := by rw [hrt]
      _ = 2 * modelOmega Di Dg / (9 * (modelRi kI lamI + lamG)) *
            (Cg * Dg * (-2 * modelRi kI lamI - 5 * lamG) +
              Ci * Di * (modelRi kI lamI - 2 * lamG)) := by
          field_simp [hlamG.ne', hCg.ne, hDg.ne', hsum]
          ring
  have hstima := lemma_stimaDx hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have hgap := (modelF_diffQuot_gap_strictConcave hadm hconc).2
  have hcond :
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
          (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelAlpha Di Dg) φ)) ''
          Icc 0 (modelGamma (modelRi kI lamI) lamG)) +
        2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
          (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelBeta Di Dg) φ)) ''
          Icc (modelGamma (modelRi kI lamI) lamG) 1) <
      sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
          Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
        sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
          Icc (modelGamma (modelRi kI lamI) lamG) 1) := by
    linarith
  exact sufficient_condition_wavefronts hadm.isForwardBackwardBistable hcond

/-- Simplified radical sufficient condition in the strictly concave regime: when `0 ≤ s d ≤ 3 / 2`,
the bound `√(μ (2 + ω) + 1 + ω) (d - 1) / √(d - 4) < 4 / (9 √2) E_g` implies the main
strictly concave hypothesis and yields decreasing wavefronts. -/
theorem cor_lmmk {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (hlpoi :
      Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg) +
          (1 + modelOmega Di Dg)) *
        (modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) <
        4 / (9 * Real.sqrt 2) * modelEg Cg Dg lamG) :
    (modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) *
        ((Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
            Real.sqrt (1 + modelOmega Di Dg)) /
          (2 * modelMu (modelRi kI lamI) lamG + 5 +
            modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2))) *
        (modelMu (modelRi kI lamI) lamG + 1) <
        2 / 9 * modelEg Cg Dg lamG ∧
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)).Nonempty := by
  rcases isModelAdmissible_iff.mp hadm with ⟨_, hDg, hDi, hrI, _, hlamG, _⟩
  have hμ0 : 0 < modelMu (modelRi kI lamI) lamG := by rw [modelMu_def]; exact div_pos hrI hlamG
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hd4 : 4 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact (lt_div_iff₀ hDg).mpr hDi
  have hrestr3 := (cor_lmmk_ineq hsd0 hsd1 hμ0 hω0 hd4 hlpoi).2
  have hconc := hadm.strictConcaveOn_modelF_iff.mpr ⟨hsd0, hsd1⟩
  exact ⟨hrestr3, (theorem_mainmodel hadm hconc hrestr3).1⟩

/-- Parameter-triangle criterion in the strictly concave regime: if `(r_i, λ_g) ∈ T_g(d)` and
`0 ≤ s d ≤ 3 / 2`, then the full model parameter assumptions hold and decreasing wavefronts
exist. -/
theorem rem_specific1 {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hkG : kG = 0)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (htri : (modelRi kI lamI, lamG) ∈ triangleTg Cg Dg (modelRatioD Di Dg)) :
    IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG)).Nonempty := by
  rw [mem_triangleTg_def] at htri
  rcases htri with ⟨hrI, hlamG, hγ_lo, hγ_hi, hbound⟩
  have hω_eq := modelOmega_eq_ratio (Di := Di) hDg.ne'
  rw [← hω_eq] at hγ_lo hγ_hi
  have hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG :=
    isModelAdmissible_iff.mpr ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  have hd4 : 4 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact (lt_div_iff₀ hDg).mpr hDi
  have hlpoi := triangleTg_implies_cor_lmmk hCg hDg hd4 hrI hlamG hbound
  dsimp only at hlpoi
  rw [← modelMu_def (modelRi kI lamI) lamG, ← hω_eq, ← modelEg_def Cg Dg lamG] at hlpoi
  exact ⟨hadm, (cor_lmmk hadm hsd0 hsd1 hlpoi).2⟩

/-- For any `C_g < 0`, `D_g > 0`, and `d > 4`, the parameter triangle `T_g(d)` is nonempty. -/
theorem nonempty_triangleTg {Cg Dg d : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg) (hd : 4 < d) :
    (triangleTg Cg Dg d).Nonempty := by
  set ω : ℝ := Real.sqrt ((d - 4) / (d - 1))
  have hω0 : 0 < ω := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hω1 : ω < 1 := by
    have hlt : (d - 4) / (d - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simpa [ω] using Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) hlt
  set A : ℝ := 8 * Cg ^ 2 * Dg / 81 * ((d - 4) / (d - 1) ^ 2)
  have hCg2 : 0 < Cg ^ 2 := sq_pos_of_ne_zero hCg.ne
  have hA : 0 < A := by
    have hnum : 0 < d - 4 := by linarith
    have hden : 0 < (d - 1) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  set rI : ℝ := A / (5 + 3 * ω)
  have hrI : 0 < rI := div_pos hA (by linarith)
  set lamG : ℝ := rI / 2
  have hlamG : 0 < lamG := div_pos hrI two_pos
  have hratio : lamG / rI = 1 / 2 := by dsimp only [lamG]; field_simp [hrI.ne']
  refine ⟨(rI, lamG), ?_⟩
  rw [mem_triangleTg_def]
  refine ⟨hrI, hlamG, ?_, ?_, ?_⟩
  · rw [hratio, div_lt_iff₀ (by linarith : 0 < 2 + ω)]
    linarith
  · rw [hratio, lt_div_iff₀ (by linarith : 0 < 2 - ω)]
    linarith
  · have h53 : 5 + 3 * ω ≠ 0 := by linarith
    have heq : rI * (2 + ω) + lamG * (1 + ω) = A / 2 := by
      dsimp only [lamG, rI]
      field_simp [h53]
      ring
    have hltA : rI * (2 + ω) + lamG * (1 + ω) < A := by linarith
    exact hltA

/-- Explicit concrete 8-tuple non-vacuity witness jointly satisfying all hypotheses of the
parameter-triangle criterion, the simplified radical criterion, and the main strictly concave
existence theorem. -/
theorem exists_admissible_params_mainmodel :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      Cg < 0 ∧ 0 < Dg ∧ 4 * Dg < Di ∧ kG = 0 ∧
      0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧ modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 ∧
      (modelRi kI lamI, lamG) ∈ triangleTg Cg Dg (modelRatioD Di Dg) ∧
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ∧
      Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg) +
          (1 + modelOmega Di Dg)) *
        (modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) <
        4 / (9 * Real.sqrt 2) * modelEg Cg Dg lamG ∧
      (modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) *
        ((Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
            Real.sqrt (1 + modelOmega Di Dg)) /
          (2 * modelMu (modelRi kI lamI) lamG + 5 +
            modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2))) *
        (modelMu (modelRi kI lamI) lamG + 1) <
        2 / 9 * modelEg Cg Dg lamG ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
        (modelG lamI lamG kI kG)).Nonempty := by
  refine ⟨20, -100, 5, 1, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num, rfl, ?_, ?_, ?_⟩
  · rw [modelS_def, modelRatioD_def]; norm_num
  · rw [modelS_def, modelRatioD_def]; norm_num
  · have hrt : Real.sqrt (((5 : ℝ) / 1 - 4) / (5 / 1 - 1)) = 1 / 2 := by
      rw [show (((5 : ℝ) / 1 - 4) / (5 / 1 - 1)) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have htri : (modelRi 2 0, (1 : ℝ)) ∈ triangleTg (-100) 1 (modelRatioD 5 1) := by
      rw [mem_triangleTg_def, modelRi_def, modelRatioD_def, hrt]
      norm_num
    have hsd0 : 0 ≤ modelS 20 (-100) * modelRatioD 5 1 := by
      rw [modelS_def, modelRatioD_def]; norm_num
    have hsd1 : modelS 20 (-100) * modelRatioD 5 1 ≤ 3 / 2 := by
      rw [modelS_def, modelRatioD_def]; norm_num
    obtain ⟨hadm, hne⟩ :=
      rem_specific1 (by norm_num) (by norm_num) (by norm_num) rfl hsd0 hsd1 htri
    have hconc := hadm.strictConcaveOn_modelF_iff.mpr ⟨hsd0, hsd1⟩
    have hω_eq := modelOmega_eq_ratio (Di := 5) (Dg := 1) (by norm_num)
    have hlpoi := triangleTg_implies_cor_lmmk (Cg := -100) (Dg := 1) (d := modelRatioD 5 1)
      (rI := modelRi 2 0) (lamG := 1) (by norm_num) (by norm_num)
      (by rw [modelRatioD_def]; norm_num) (by rw [modelRi_def]; norm_num) (by norm_num)
      (by
        rw [mem_triangleTg_def] at htri
        exact htri.2.2.2.2)
    dsimp only at hlpoi
    rw [← modelMu_def (modelRi 2 0) 1, ← hω_eq, ← modelEg_def (-100) 1 1] at hlpoi
    have hrestr3 := (cor_lmmk hadm hsd0 hsd1 hlpoi).1
    exact ⟨htri, hadm, hconc, hlpoi, hrestr3, hne⟩

end Papers.arxiv_2304_02305

end
