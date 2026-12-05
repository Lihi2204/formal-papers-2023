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
public import Papers.arxiv_2304_02305.AlgebraicLemmas
public import Papers.arxiv_2304_02305.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02305.ModelBasic
import Papers.arxiv_2304_02305.WavefrontTheory

/-! # Wave Speed Signs for Strictly Concave Convection in the Biased-Movement Model

Formalizes positive-speed and negative-speed criteria for decreasing wavefronts in the
two-group biased-movement model when `f = modelF Ci Cg Di Dg` is strictly concave on `[0, 1]`.

## Main declarations

- `sInf_diffQuot_modelF_eq_tauFunc`, `lemma_tau`, `rem_RR`: exact evaluation of
  `inf_{[0, γ]} δ(f, α)` via `tauFunc`, positivity of `tauFunc` on `regionR`, and coordinate
  equivalence between `regionR` and `regionRtilde`.
- `model_sSup_sqrt_intMeanDiffQuot_alpha_le_simplified`, `theorem_allk`, `rem_positive_speeds`,
  `exists_admissible_positive_speed_wavefronts`: simplified integral-mean bound, positive-speed
  alternative, triangle positive-speed existence, and concrete 8-tuple non-vacuity.
- `theorem_model_neg_speeds`, `theorem_model_neg_speeds_ppems`,
  `exists_admissible_literal_negspeeds_wavefronts`, `cor_messi_repaired`,
  `cor_messi_literal_false`, `cor_messi_literal_model_counterexample`,
  `exists_admissible_cor_messi_params`, `rem_negative_speeds`,
  `exists_admissible_rem_negative_speeds`: divided (`\eqref{e:negspeeds}`) and cleared-denominator
  (`\eqref{e:ppems}`) negative-speed criteria, non-vacuity with nonempty wavefronts, repaired
  Corollary `\ref{cor:messi}`, universal refutation and concrete 8-tuple counterexample for the
  divided form, joint non-vacuity witness, triangle negative-speed criterion, and witness.
- `rem_ext_per_tendsto`, `rem_ext_per_neg_speeds`: boundary limit `τ(ω, γ, sd) → 3 E(ω, sd)`
  as `γ → α` and extinction (strictly negative speeds) when `E ≤ 0` or `τ < 0`.

## Source correspondence

Formalizes Section 1 (`\eqref{e:ppoo}`, `\eqref{e:triangleT}`, `L453-465`) and Section 4.1
(`L1429-1631`) of `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305`):
- `\eqref{e:tau}`: `sInf_diffQuot_modelF_eq_tauFunc`; `\ref{lem:tau}`, `\eqref{e:equa1}`:
  `lemma_tau`; `\ref{r:RR}`: `rem_RR`.
- `\eqref{e:ooofs}`: `model_sSup_sqrt_intMeanDiffQuot_alpha_le_simplified`; `\ref{t:allk}`
  (`\eqref{e:ppoo}`): `theorem_allk`; `\ref{rem}`: `rem_positive_speeds`,
  `exists_admissible_positive_speed_wavefronts`.
- `\ref{t:modelc<0}` (`\eqref{e:negspeeds}`): `theorem_model_neg_speeds`,
  `theorem_model_neg_speeds_ppems`, `exists_admissible_literal_negspeeds_wavefronts`.
- `\ref{cor:messi}` (`\eqref{e:ppems}`): `cor_messi_repaired`, `cor_messi_literal_false`,
  `cor_messi_literal_model_counterexample`, `exists_admissible_cor_messi_params`.
- `\ref{rem:negative}`: `rem_negative_speeds`, `exists_admissible_rem_negative_speeds`.
- `\ref{r:ext-per}`: `rem_ext_per_tendsto`, `rem_ext_per_neg_speeds`.

## Formalization notes

- In Corollary `\ref{cor:messi}` (`BCM5-arxiv-april2023.tex`, `arXiv:2304.02305`), the proof
  rewrites `\eqref{e:negspeeds}` as `\eqref{e:ppems}` and notes `E(ω, s d) < 0` for
  `4 < d < (5 + 2√3) / 2`. Since `E < 0` reverses division by `E`, the literal divided
  inequality `\eqref{e:negspeeds}` fails across this entire regime (`cor_messi_literal_false`
  establishes universal failure for all admissible parameters, and
  `cor_messi_literal_model_counterexample` gives a concrete 8-tuple witness), whereas
  `\eqref{e:ppems}` holds and yields `admissibleSpeeds ⊆ Iio 0` (`cor_messi_repaired`).
- Remark `\ref{rem:negative}` (`L1620-1624`) invokes `\eqref{e:restr2}` (`0 ≤ s d ≤ 3 / 2`) while
  relying on Corollary `\ref{cor:messi}` via `\eqref{e:ppems}`; `rem_negative_speeds` formalizes
  this regime via `cor_messi_repaired`.
- Remark `\ref{r:ext-per}` (`L1626-1631`) swaps the arguments of `\tau` as
  `\tau(\omega, s d, \gamma)` instead of `\tau(\omega, \gamma, s d)` as defined in
  `\eqref{e:tau}` and deduces negative wavefront speeds near `\gamma ≈ \alpha` from
  `\tau(\omega, \gamma, s d) → 3 E(\omega, s d)`; `rem_ext_per_tendsto` proves this boundary
  limit, and `rem_ext_per_neg_speeds` establishes `admissibleSpeeds ⊆ Iio 0` directly from
  `E(ω, s d) ≤ 0` (via `\eqref{e:ppems}`) and unconditionally from `τ(ω, γ, s d) < 0` (via
  `sInf_diffQuot_modelF_eq_tauFunc` and `admissibleSpeeds_subset_Iio_of_cond`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2304_02305

/-! ### Private helpers for strict concavity, wavefront existence, and speed bounds -/

private lemma modelCi_mul_Di_eq_sd {Ci Cg Di Dg : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg) :
    Ci * Di = (modelS Ci Cg * modelRatioD Di Dg) * |Cg| * Dg := by
  rw [modelS_def, modelRatioD_def, abs_of_neg hCg]; field_simp [hCg.ne, hDg.ne']

private lemma modelF_convex_comb_sub {Ci Cg Di Dg x y a b : ℝ} (hab : a + b = 1) :
    modelF Ci Cg Di Dg (a * x + b * y) -
        (a * modelF Ci Cg Di Dg x + b * modelF Ci Cg Di Dg y) =
      a * b * (x - y) ^ 2 *
        (-(-3 * modelP Ci Cg Di Dg * (((a + 1) * x + (b + 1) * y) / 3) +
          2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
  have hb : b = 1 - a := by linarith
  subst hb; rw [modelF_def, modelF_def, modelF_def, modelP_def, modelQ_def]; ring

private lemma sd_bounds_of_strictConcaveOn {Ci Cg Di Dg : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg)) :
    0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧ modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 := by
  have hq : modelQ Cg Dg < 0 := by rw [modelQ_def]; exact mul_neg_of_neg_of_pos hCg hDg
  have hlin : ∀ u : ℝ, 0 < u → u < 1 →
      -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg < 0 := by
    intro u hu0 hu1
    rcases le_or_gt u (1 / 2 : ℝ) with hlo | hhi
    · have hlt := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩
        (by linarith : (0 : ℝ) ≠ 2 * u) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hid := modelF_convex_comb_sub (Ci := Ci) (Cg := Cg) (Di := Di) (Dg := Dg)
        (x := 0) (y := 2 * u) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      rw [show ((1 / 2 + 1) * (0 : ℝ) + (1 / 2 + 1) * (2 * u)) / 3 = u by ring] at hid
      have hsq : 0 < (1 / 2 : ℝ) * (1 / 2) * (0 - 2 * u) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
      simp only [smul_eq_mul] at hlt; nlinarith
    · have hlt := hconc.2 ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩
        (by linarith : 2 * u - 1 ≠ 1) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hid := modelF_convex_comb_sub (Ci := Ci) (Cg := Cg) (Di := Di) (Dg := Dg)
        (x := 2 * u - 1) (y := 1) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      rw [show ((1 / 2 + 1) * (2 * u - 1) + (1 / 2 + 1) * 1) / 3 = u by ring] at hid
      have hsq : 0 < (1 / 2 : ℝ) * (1 / 2) * (2 * u - 1 - 1) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
      simp only [smul_eq_mul] at hlt; nlinarith
  obtain ⟨hp1, hp2⟩ := (linear_neg_on_Ioo_iff (p := modelP Ci Cg Di Dg) hq).mp hlin
  rw [modelP_def, modelQ_def] at hp1 hp2
  rw [modelS_def, modelRatioD_def, abs_of_neg hCg,
    show Ci / -Cg * (Di / Dg) = -(Ci * Di) / (Cg * Dg) by field_simp [hCg.ne, hDg.ne']]
  have hqm : Cg * Dg < 0 := mul_neg_of_neg_of_pos hCg hDg
  exact ⟨div_nonneg_of_nonpos (by linarith) hqm.le, (div_le_iff_of_neg hqm).mpr (by linarith)⟩

private lemma strictConcaveOn_of_sd_bounds {Ci Cg Di Dg : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2) :
    StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) := by
  have hqm : Cg * Dg < 0 := mul_neg_of_neg_of_pos hCg hDg
  have hsd_eq : modelS Ci Cg * modelRatioD Di Dg = -(Ci * Di) / (Cg * Dg) := by
    rw [modelS_def, modelRatioD_def, abs_of_neg hCg]; field_simp [hCg.ne, hDg.ne']
  rw [hsd_eq] at hsd0 hsd1
  have hci0 : 0 ≤ Ci * Di := by
    by_contra hlt; push Not at hlt
    exact absurd (div_neg_of_pos_of_neg (neg_pos.mpr hlt) hqm) (by linarith)
  have hci1 : 3 / 2 * (Cg * Dg) ≤ -(Ci * Di) := (div_le_iff_of_neg hqm).mp hsd1
  have hp1 : modelQ Cg Dg ≤ modelP Ci Cg Di Dg := by rw [modelP_def, modelQ_def]; linarith
  have hp2 : modelP Ci Cg Di Dg ≤ -modelQ Cg Dg / 2 := by rw [modelP_def, modelQ_def]; linarith
  have hlin := (linear_neg_on_Ioo_iff (p := modelP Ci Cg Di Dg)
    (by rw [modelQ_def]; exact hqm)).mpr ⟨hp1, hp2⟩
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hw0 : 0 < ((a + 1) * x + (b + 1) * y) / 3 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have := mul_pos (by linarith : 0 < b + 1) (lt_of_le_of_lt hx.1 hlt); nlinarith [hx.1]
    · have := mul_pos (by linarith : 0 < a + 1) (lt_of_le_of_lt hy.1 hgt); nlinarith [hy.1]
  have hw1 : ((a + 1) * x + (b + 1) * y) / 3 < 1 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; rcases lt_or_gt_of_ne hxy with hlt | hgt <;> nlinarith [hx.2, hy.2]
  have hid := modelF_convex_comb_sub (Ci := Ci) (Cg := Cg) (Di := Di) (Dg := Dg)
    (x := x) (y := y) (a := a) (b := b) hab
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hprod : 0 < a * b * (x - y) ^ 2 *
      (-(-3 * modelP Ci Cg Di Dg * (((a + 1) * x + (b + 1) * y) / 3) +
        2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) :=
    mul_pos (by positivity) (neg_pos.mpr (hlin _ hw0 hw1))
  linarith

private lemma isModelAdmissible_triangleTg {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hkG : kG = 0)
    (htri : (modelRi kI lamI, lamG) ∈ triangleTg Cg Dg (modelRatioD Di Dg)) :
    IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG := by
  rcases (mem_triangleTg_def).mp htri with ⟨hrI, hlamG, hγ_lo, hγ_hi, _⟩
  rw [← modelOmega_eq_ratio hDg.ne'] at hγ_lo hγ_hi
  exact isModelAdmissible_iff.mpr ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩

private lemma model_wavefronts_nonempty_of_triangleTg {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg))
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (htri : (modelRi kI lamI, lamG) ∈ triangleTg Cg Dg (modelRatioD Di Dg)) :
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hμ0 : 0 < modelMu (modelRi kI lamI) lamG := by rw [modelMu_def]; exact div_pos hrI hlamG
  have hd4 : 4 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact (lt_div_iff₀ hDg).mpr hDi
  have hlpoi := triangleTg_implies_cor_lmmk hCg hDg hd4 hrI hlamG
    ((mem_triangleTg_def).mp htri).2.2.2.2
  dsimp only at hlpoi
  rw [← modelMu_def (modelRi kI lamI) lamG, ← modelOmega_eq_ratio hDg.ne',
    ← modelEg_def Cg Dg lamG] at hlpoi
  have hcor := cor_lmmk_ineq hsd0 hsd1 hμ0 hω0 hd4 hlpoi
  have hfb := hadm.isForwardBackwardBistable
  rcases isForwardBackwardBistable_iff.mp hfb with ⟨h0α, hαγ, hγβ, hβ1, hf_cd, _⟩
  have hsum : modelRi kI lamI + lamG ≠ 0 := by linarith
  have hgap :
      sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
          Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
        sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
          Icc (modelGamma (modelRi kI lamI) lamG) 1) =
        2 * modelOmega Di Dg / (9 * (modelRi kI lamI + lamG)) *
          (Cg * Dg * (-2 * modelRi kI lamI - 5 * lamG) +
            Ci * Di * (modelRi kI lamI - 2 * lamG)) := by
    rw [sInf_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc,
      sSup_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc,
      diffQuot_modelF_eq, diffQuot_modelF_eq, modelAlpha_def, modelBeta_def,
      show 2 / 3 - modelOmega Di Dg / 3 = (2 - modelOmega Di Dg) / 3 by ring,
      show 2 / 3 + modelOmega Di Dg / 3 = (2 + modelOmega Di Dg) / 3 by ring,
      concave_lhs_algebraic_eq]
    simpa [modelP_def, modelQ_def, modelGamma_def] using
      concave_lhs_param_eq (Cg := Cg) (Dg := Dg) (Ci := Ci) (Di := Di)
        (rI := modelRi kI lamI) (lamG := lamG) (ω := modelOmega Di Dg) hsum
  set denom := 2 * modelMu (modelRi kI lamI) lamG + 5 +
    modelS Ci Cg * modelRatioD Di Dg * (modelMu (modelRi kI lamI) lamG - 2)
  set M := modelOmega Di Dg * denom / (modelMu (modelRi kI lamI) lamG + 1) *
    Real.sqrt (Dg * lamG)
  have hden_pos : 0 < denom := hcor.1
  have hmul := mul_lt_mul_of_pos_left hcor.2 (by dsimp only [M]; positivity : 0 < M)
  have hω_eq : modelOmega Di Dg * ((modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4)) =
      Real.sqrt (modelRatioD Di Dg - 1) := by
    rw [modelOmega_eq_ratio hDg.ne', Real.sqrt_div (by linarith)]
    have h4 : 0 < Real.sqrt (modelRatioD Di Dg - 4) := Real.sqrt_pos.mpr (by linarith)
    have h1 : 0 < Real.sqrt (modelRatioD Di Dg - 1) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt (modelRatioD Di Dg - 1) ^ 2 = modelRatioD Di Dg - 1 :=
      Real.sq_sqrt (by linarith)
    field_simp [h4.ne', h1.ne']; nlinarith
  have hL_eq : M * ((modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4) *
        ((Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
            Real.sqrt (1 + modelOmega Di Dg)) / denom) * (modelMu (modelRi kI lamI) lamG + 1)) =
      Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
        (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
          Real.sqrt (1 + modelOmega Di Dg)) := by
    have hμ1 : modelMu (modelRi kI lamI) lamG + 1 ≠ 0 := by linarith
    dsimp only [M]
    calc _ = (modelOmega Di Dg * ((modelRatioD Di Dg - 1) / Real.sqrt (modelRatioD Di Dg - 4))) *
            Real.sqrt (Dg * lamG) *
            (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
              Real.sqrt (1 + modelOmega Di Dg)) *
            (denom / denom) * ((modelMu (modelRi kI lamI) lamG + 1) /
              (modelMu (modelRi kI lamI) lamG + 1)) := by ring
      _ = _ := by rw [hω_eq, div_self hden_pos.ne', div_self hμ1]; ring
  have hR_eq : M * (2 / 9 * modelEg Cg Dg lamG) =
      2 * modelOmega Di Dg / (9 * (modelRi kI lamI + lamG)) *
        (Cg * Dg * (-2 * modelRi kI lamI - 5 * lamG) +
          Ci * Di * (modelRi kI lamI - 2 * lamG)) := by
    have hrt : Real.sqrt (Dg * lamG) * Real.sqrt (Dg / lamG) = Dg := by
      rw [← Real.sqrt_mul (by positivity),
        show Dg * lamG * (Dg / lamG) = Dg ^ 2 by field_simp [hlamG.ne'], Real.sqrt_sq hDg.le]
    dsimp only [M, denom]
    rw [modelEg_def, modelMu_def, modelS_def, modelRatioD_def, abs_of_neg hCg]
    calc _ = 2 * modelOmega Di Dg / 9 * (-Cg) * (Real.sqrt (Dg * lamG) * Real.sqrt (Dg / lamG)) *
            ((2 * (modelRi kI lamI / lamG) + 5 +
              (Ci / -Cg) * (Di / Dg) * (modelRi kI lamI / lamG - 2)) /
              (modelRi kI lamI / lamG + 1)) := by ring
      _ = _ := by rw [hrt]; field_simp [hlamG.ne', hCg.ne, hDg.ne', hsum]; ring
  have hstima := lemma_stimaDx hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  exact (sufficient_condition_wavefronts hfb (by linarith)).1

private lemma admissible_neg_speeds_of_ppems {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hppems : modelEg Cg Dg lamG * eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) <
      Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
        (2 - modelOmega Di Dg) *
        ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG - (2 - modelOmega Di Dg)))) :
    admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  subst hkG
  have hμ_lo : (2 - modelOmega Di Dg) / (1 + modelOmega Di Dg) < modelRi kI lamI / lamG := by
    simpa [modelMu_def] using ((modelGamma_mem_Ioo_iff_mu hDg hDi hrI hlamG).mp
      ((modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩)).1
  have hcrit := neg_speed_criterion_of_ppems hDg hDi hlamG (modelOmega_pos hDg hDi)
    (modelOmega_lt_one hDg hDi) hμ_lo
    (by simpa [modelEg_def, modelRatioD_def, modelMu_def] using hppems)
  have hderivF : deriv (modelF Ci Cg Di Dg) (modelAlpha Di Dg) =
      |Cg| * Dg / 3 * eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) := by
    rw [(hasDerivAt_modelF Ci Cg Di Dg (modelAlpha Di Dg)).deriv, modelAlpha_def]
    rw [show -(Ci * Di + Cg * Dg) * (3 * (2 / 3 - modelOmega Di Dg / 3) ^ 2 - 4 *
          (2 / 3 - modelOmega Di Dg / 3) + 1) +
        Cg * Dg * (2 * (2 / 3 - modelOmega Di Dg / 3) - 1) =
        (-Cg) * Dg * (3 * ((2 - modelOmega Di Dg) / 3 - 1) ^ 2 - 1) +
          Ci * Di * (1 - (2 - modelOmega Di Dg) / 3) * (3 * ((2 - modelOmega Di Dg) / 3) - 1) by
      ring]
    simpa using neg_speed_deriv_eq (Cg := Cg) (Dg := Dg) (Ci := Ci) (Di := Di)
      (ω := modelOmega Di Dg) (sd := modelS Ci Cg * modelRatioD Di Dg) hCg
      (modelCi_mul_Di_eq_sd hCg hDg)
  have hprod : deriv (modelD Di Dg) (modelAlpha Di Dg) * modelG lamI lamG kI 0 (modelAlpha Di Dg) =
      2 / 27 * (Di - Dg) * modelOmega Di Dg * (2 - modelOmega Di Dg) *
        (1 + modelOmega Di Dg) *
        ((1 + modelOmega Di Dg) * modelRi kI lamI - (2 - modelOmega Di Dg) * lamG) := by
    have hsum : modelRi kI lamI + lamG ≠ 0 := by linarith
    have hD' : deriv (modelD Di Dg) (modelAlpha Di Dg) = -2 * modelOmega Di Dg * (Di - Dg) := by
      rw [(hasDerivAt_modelD Di Dg (modelAlpha Di Dg)).deriv, modelAlpha_def]; ring
    have hg : modelG lamI lamG kI 0 (modelAlpha Di Dg) =
        (modelRi kI lamI + lamG) * ((2 - modelOmega Di Dg) / 3) *
          (1 - (2 - modelOmega Di Dg) / 3) *
          ((2 - modelOmega Di Dg) / 3 - modelGamma (modelRi kI lamI) lamG) := by
      rw [modelG_factored hsum, modelAlpha_def]; ring_nf
    rw [hD', hg, modelGamma_def]
    simpa using neg_speed_prod_eq (Di := Di) (Dg := Dg) (rI := modelRi kI lamI)
      (lamG := lamG) (ω := modelOmega Di Dg) hsum
  rw [modelRatioD_def] at hderivF; rw [← hderivF, ← hprod] at hcrit
  exact admissibleSpeeds_subset_Iio_of_cond hadm.isForwardBackwardBistable
    (lt_of_le_of_lt (min_le_right _ _) (sub_neg.mpr hcrit))

private lemma concrete_41_10_setup {Cg : ℝ} (hCg : Cg < 0) :
    modelRatioD (41 / 10) 1 < (5 + 2 * Real.sqrt 3) / 2 ∧
    0 ≤ modelS 0 Cg * modelRatioD (41 / 10) 1 ∧
    modelS 0 Cg * modelRatioD (41 / 10) 1 ≤ 3 / 2 ∧
    IsModelAdmissible 0 Cg (41 / 10) 1 0 1 2 0 := by
  have h17 : (17 : ℝ) / 10 < Real.sqrt 3 := by
    have hsq : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_pos (by norm_num), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at habs
  have hω : 0 < modelOmega (41 / 10) 1 ∧ modelOmega (41 / 10) 1 < 1 :=
    ⟨modelOmega_pos (by norm_num) (by norm_num), modelOmega_lt_one (by norm_num) (by norm_num)⟩
  have hsd : modelS 0 Cg * modelRatioD (41 / 10) 1 = 0 := by rw [modelS_def, modelRatioD_def]; ring
  refine ⟨by rw [modelRatioD_def]; linarith, by linarith, by linarith, ?_⟩
  rw [isModelAdmissible_iff, modelRi_def]
  refine ⟨hCg, by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith [hω.1])]; linarith [hω.1]
  · rw [lt_div_iff₀ (by linarith [hω.2])]; linarith [hω.1]

/-! ## Section 1: The Function `τ`, Lemma on Positivity, and Parameter Regions -/

/-- Exact formula for `inf_{[0, γ]} δ(f, α)` in terms of `tauFunc` when `modelF` is strictly
concave on `[0, 1]` under `IsModelAdmissible`. -/
theorem sInf_diffQuot_modelF_eq_tauFunc {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg)) :
    sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
        Icc 0 (modelGamma (modelRi kI lamI) lamG)) =
      |Cg| * Dg / 9 *
        tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
          (modelS Ci Cg * modelRatioD Di Dg) := by
  rcases isForwardBackwardBistable_iff.mp hadm.isForwardBackwardBistable with
    ⟨h0α, hαγ, hγβ, hβ1, hf_cd, _⟩
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _⟩
  rw [sInf_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf_cd hconc,
    diffQuot_modelF_eq, modelAlpha_def, modelP_def, modelQ_def,
    show 2 / 3 - modelOmega Di Dg / 3 = (2 - modelOmega Di Dg) / 3 by ring]
  exact tauFunc_eq_param_diffQuot (Cg := Cg) (Dg := Dg) (Ci := Ci) (Di := Di)
    (ω := modelOmega Di Dg) (γ := modelGamma (modelRi kI lamI) lamG)
    (sd := modelS Ci Cg * modelRatioD Di Dg) hCg (modelCi_mul_Di_eq_sd hCg hDg)

/-- Positivity of `tauFunc ω γ sd` on `regionR` for all `0 ≤ sd ≤ 3 / 2`. -/
theorem lemma_tau {ω γ sd : ℝ}
    (hmem : (ω, γ) ∈ regionR) (hsd0 : 0 ≤ sd) (hsd1 : sd ≤ 3 / 2) :
    0 < tauFunc ω γ sd := by
  rcases le_or_gt sd (3 / 2) with _ | hgt
  · exact tauFunc_pos hmem hsd0
  · linarith

/-- Equivalence between membership `(ω, γ) ∈ regionR` and `(r_i, λ_g) ∈ regionRtilde d`
together with `√3 - 1 < ω < 1`. -/
theorem rem_RR {Di Dg rI lamG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < rI) (hlamG : 0 < lamG) :
    (modelOmega Di Dg, modelGamma rI lamG) ∈ regionR ↔
      (rI, lamG) ∈ regionRtilde (modelRatioD Di Dg) ∧
        Real.sqrt 3 - 1 < modelOmega Di Dg ∧ modelOmega Di Dg < 1 := by
  rw [modelGamma_def, mem_regionR_iff (modelOmega_pos hDg hDi)
    (modelOmega_lt_one hDg hDi) hrI hlamG, mem_regionRtilde_def,
    ← modelOmega_eq_ratio hDg.ne']
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨hrI, hlamG, h3, h4⟩, h1, h2⟩,
    fun ⟨⟨_, _, h3, h4⟩, h1, h2⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-! ## Section 2: Positive-Speed Wavefront Criteria and Joint Non-Vacuity -/

/-- Simplified upper bound on `sup_{[0, γ]} √Δ(D g, α)` obtained from `ω < 1` (`√(2 + ω) ≤ 2`). -/
theorem model_sSup_sqrt_intMeanDiffQuot_alpha_le_simplified {Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelAlpha Di Dg) φ)) ''
        Icc 0 (modelGamma (modelRi kI lamI) lamG)) ≤
      Real.sqrt (modelRi kI lamI * Dg * (modelRatioD Di Dg - 1)) := by
  have hbase := model_sSup_sqrt_intMeanDiffQuot_alpha_le hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hd1 : 0 < modelRatioD Di Dg - 1 := by
    rw [modelRatioD_def]; linarith [(lt_div_iff₀ hDg).mpr hDi]
  have hprod : modelRi kI lamI * (modelRatioD Di Dg - 1) * (2 + modelOmega Di Dg) ≤
      4 * (modelRi kI lamI * (modelRatioD Di Dg - 1)) := by
    have : 0 ≤ modelRi kI lamI * (modelRatioD Di Dg - 1) := by positivity
    nlinarith
  have hrt : Real.sqrt Dg *
        Real.sqrt (modelRi kI lamI * (modelRatioD Di Dg - 1) * (2 + modelOmega Di Dg)) ≤
      2 * Real.sqrt (modelRi kI lamI * Dg * (modelRatioD Di Dg - 1)) := by
    calc _ ≤ Real.sqrt Dg * Real.sqrt (4 * (modelRi kI lamI * (modelRatioD Di Dg - 1))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (Dg * (modelRi kI lamI * (modelRatioD Di Dg - 1))) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), ← mul_left_comm, ← Real.sqrt_mul hDg.le]
      _ = _ := by ring_nf
  linarith

/-- Positive-speed alternative for strictly concave convection: under `IsModelAdmissible`,
strict concavity of `modelF`, `(r_i, λ_g) ∈ regionRtilde d`, `√3 - 1 < ω`, and
`18 √(μ (d - 1)) / τ(ω, γ, s d) < E_g`, either no wavefront exists or there exists a strictly
positive admissible wavefront speed. -/
theorem theorem_allk {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg))
    (hR : (modelRi kI lamI, lamG) ∈ regionRtilde (modelRatioD Di Dg))
    (hω_lo : Real.sqrt 3 - 1 < modelOmega Di Dg)
    (hppoo :
      18 * Real.sqrt (modelMu (modelRi kI lamI) lamG * (modelRatioD Di Dg - 1)) /
          tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
            (modelS Ci Cg * modelRatioD Di Dg) <
        modelEg Cg Dg lamG) :
    admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) = ∅ ∨
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
        (modelG lamI lamG kI kG) ∩ Ioi 0).Nonempty := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  have hR' := (rem_RR hDg hDi hrI hlamG).mpr ⟨hR, hω_lo, modelOmega_lt_one hDg hDi⟩
  have ⟨hsd0, hsd1⟩ := sd_bounds_of_strictConcaveOn hCg hDg hconc
  have hmul' := mul_lt_mul_of_pos_left ((div_lt_iff₀ (lemma_tau hR' hsd0 hsd1)).mp hppoo)
    (by positivity : 0 < Real.sqrt (Dg * lamG) / 9)
  have hrt1 : Real.sqrt (Dg * lamG) *
      Real.sqrt (modelMu (modelRi kI lamI) lamG * (modelRatioD Di Dg - 1)) =
      Real.sqrt (modelRi kI lamI * Dg * (modelRatioD Di Dg - 1)) := by
    rw [← Real.sqrt_mul (mul_pos hDg hlamG).le]; congr 1; rw [modelMu_def]; field_simp [hlamG.ne']
  have hrt2 : Real.sqrt (Dg * lamG) * modelEg Cg Dg lamG = |Cg| * Dg := by
    rw [modelEg_def, mul_left_comm, ← Real.sqrt_mul (mul_pos hDg hlamG).le,
      show Dg * lamG * (Dg / lamG) = Dg ^ 2 by field_simp [hlamG.ne'], Real.sqrt_sq hDg.le]
  have hL : Real.sqrt (Dg * lamG) / 9 *
        (18 * Real.sqrt (modelMu (modelRi kI lamI) lamG * (modelRatioD Di Dg - 1))) =
      2 * Real.sqrt (modelRi kI lamI * Dg * (modelRatioD Di Dg - 1)) := by rw [← hrt1]; ring
  have hR_eq : Real.sqrt (Dg * lamG) / 9 * (modelEg Cg Dg lamG *
        tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
          (modelS Ci Cg * modelRatioD Di Dg)) =
      |Cg| * Dg / 9 * tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
        (modelS Ci Cg * modelRatioD Di Dg) := by
    calc _ = (Real.sqrt (Dg * lamG) * modelEg Cg Dg lamG) / 9 *
          tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
            (modelS Ci Cg * modelRatioD Di Dg) := by ring
      _ = _ := by rw [hrt2]
  have hsup :=
    model_sSup_sqrt_intMeanDiffQuot_alpha_le_simplified hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have hinf := sInf_diffQuot_modelF_eq_tauFunc hadm hconc
  exact admissibleSpeeds_eq_empty_or_pos_of_cond hadm.isForwardBackwardBistable (by linarith)

/-- Existence of decreasing wavefronts with strictly positive speeds when `d > 4 + 2 √3`,
`(r_i, λ_g) ∈ regionRtilde d ∩ triangleTg Cg Dg d`, `0 ≤ s d ≤ 3 / 2`, and `\eqref{e:ppoo}`
holds. -/
theorem rem_positive_speeds {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hkG : kG = 0)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (hd_hi : 4 + 2 * Real.sqrt 3 < modelRatioD Di Dg)
    (hmem : (modelRi kI lamI, lamG) ∈
      regionRtilde (modelRatioD Di Dg) ∩ triangleTg Cg Dg (modelRatioD Di Dg))
    (hppoo :
      18 * Real.sqrt (modelMu (modelRi kI lamI) lamG * (modelRatioD Di Dg - 1)) /
          tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
            (modelS Ci Cg * modelRatioD Di Dg) <
        modelEg Cg Dg lamG) :
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
      (modelG lamI lamG kI kG) ∩ Ioi 0).Nonempty := by
  have hadm := isModelAdmissible_triangleTg (Ci := Ci) hCg hDg hDi hkG hmem.2
  have hconc := strictConcaveOn_of_sd_bounds hCg hDg hsd0 hsd1
  have hd4 : 4 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact (lt_div_iff₀ hDg).mpr hDi
  have hω_lo : Real.sqrt 3 - 1 < modelOmega Di Dg := by
    rw [modelOmega_eq_ratio hDg.ne']; exact (omega_gt_sqrt3_sub_one_iff hd4).mpr hd_hi
  rcases theorem_allk hadm hconc hmem.1 hω_lo hppoo with hemp | hpos
  · exact absurd hemp (model_wavefronts_nonempty_of_triangleTg hadm hconc hsd0 hsd1 hmem.2).ne_empty
  · exact hpos

/-- Joint non-vacuity witness for positive-speed wavefronts: exhibits an explicit admissible
8-tuple `(C_i, C_g, D_i, D_g, λ_i, λ_g, k_i, k_g)` satisfying strict concavity of `modelF`,
`4 + 2 √3 < d`, `(r_i, λ_g) ∈ regionRtilde d ∩ triangleTg Cg Dg d`, `\eqref{e:ppoo}`, and
admitting at least one strictly positive wavefront speed. -/
theorem exists_admissible_positive_speed_wavefronts :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ∧
      4 + 2 * Real.sqrt 3 < modelRatioD Di Dg ∧
      (modelRi kI lamI, lamG) ∈
        regionRtilde (modelRatioD Di Dg) ∩ triangleTg Cg Dg (modelRatioD Di Dg) ∧
      18 * Real.sqrt (modelMu (modelRi kI lamI) lamG * (modelRatioD Di Dg - 1)) /
          tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
            (modelS Ci Cg * modelRatioD Di Dg) <
        modelEg Cg Dg lamG ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
        (modelG lamI lamG kI kG) ∩ Ioi 0).Nonempty := by
  have hd_hi : 4 + 2 * Real.sqrt 3 < (8 : ℝ) := by
    have hsq : (2 * Real.sqrt 3) ^ 2 < (4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (by positivity), abs_of_pos (by norm_num)] at habs; linarith
  obtain ⟨rI, lamG, hR, hT, _, hppoo⟩ :=
    exists_positive_speed_params (Cg := (-1 : ℝ)) (Dg := 1) (d := 8) (sd := 0)
      (by norm_num) (by norm_num) hd_hi le_rfl
  refine ⟨0, -1, 8, 1, 0, lamG, rI, 0, ?_⟩
  have hrI_eq : modelRi rI 0 = rI := by rw [modelRi_def]; ring
  have hd_eq : modelRatioD 8 1 = 8 := by rw [modelRatioD_def]; norm_num
  have hsd_eq : modelS 0 (-1) * modelRatioD 8 1 = 0 := by rw [modelS_def, modelRatioD_def]; norm_num
  have hadm := isModelAdmissible_triangleTg (Ci := 0) (Cg := -1) (Di := 8) (Dg := 1)
    (lamI := 0) (lamG := lamG) (kI := rI) (kG := 0) (by norm_num) (by norm_num) (by norm_num)
    rfl (by rwa [hrI_eq, hd_eq])
  have hconc := strictConcaveOn_of_sd_bounds (Ci := 0) (Cg := -1) (Di := 8) (Dg := 1)
    (by norm_num) (by norm_num) (by linarith [hsd_eq]) (by linarith [hsd_eq])
  have hppoo' :
      18 * Real.sqrt (modelMu (modelRi rI 0) lamG * (modelRatioD 8 1 - 1)) /
          tauFunc (modelOmega 8 1) (modelGamma (modelRi rI 0) lamG)
            (modelS 0 (-1) * modelRatioD 8 1) <
        modelEg (-1) 1 lamG := by
    rw [hsd_eq, hrI_eq, hd_eq, modelMu_def, modelOmega_eq_ratio (by norm_num : (1 : ℝ) ≠ 0),
      modelRatioD_def, modelGamma_def, modelEg_def]
    simpa using hppoo
  have hmem : (modelRi rI 0, lamG) ∈
      regionRtilde (modelRatioD 8 1) ∩ triangleTg (-1) 1 (modelRatioD 8 1) := by
    rw [hrI_eq, hd_eq]; exact ⟨hR, hT⟩
  exact ⟨hadm, hconc, by rwa [hd_eq], hmem, hppoo',
    rem_positive_speeds (by norm_num) (by norm_num) (by norm_num) rfl (by linarith [hsd_eq])
      (by linarith [hsd_eq]) (by rwa [hd_eq]) hmem hppoo'⟩

/-! ## Section 3: Negative-Speed Criteria, Repaired Corollary, and Extinction Limit -/

/-- Negative-speed theorem in literal divided form: under `IsModelAdmissible`, strict concavity
of `modelF`, and `\eqref{e:negspeeds}`, every admissible wavefront speed is strictly negative. -/
theorem theorem_model_neg_speeds {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg))
    (hnegspeeds :
      Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg))) /
          ((1 + modelOmega Di Dg) ^ 2 +
            modelS Ci Cg * modelRatioD Di Dg * (1 - modelOmega Di Dg ^ 2) - 3) >
        modelEg Cg Dg lamG) :
    admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _, _, _, hlamG, _, _⟩
  have hsd := sd_bounds_of_strictConcaveOn hCg hDg hconc
  have hEg_pos : 0 < modelEg Cg Dg lamG := by
    rw [modelEg_def]; exact mul_pos (abs_pos.mpr hCg.ne) (Real.sqrt_pos.mpr (div_pos hDg hlamG))
  have hE_pos : 0 < eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) := by
    rw [eFunc_def]; by_contra hle; push Not at hle
    have hdiv : Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg))) /
          ((1 + modelOmega Di Dg) ^ 2 +
            modelS Ci Cg * modelRatioD Di Dg * (1 - modelOmega Di Dg ^ 2) - 3) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle
    linarith [hsd.1]
  exact admissible_neg_speeds_of_ppems hadm
    (by rw [eFunc_def] at hE_pos ⊢; exact (lt_div_iff₀ hE_pos).mp hnegspeeds)

/-- Negative-speed theorem in cleared-denominator form `\eqref{e:ppems}`: holds regardless of the
sign of `eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg)`. -/
theorem theorem_model_neg_speeds_ppems {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg))
    (hppems :
      modelEg Cg Dg lamG * eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) <
        Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg)))) :
    admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _⟩
  have hsd := sd_bounds_of_strictConcaveOn hCg hDg hconc
  by_cases hneg : 0 ≤ modelS Ci Cg * modelRatioD Di Dg
  · exact admissible_neg_speeds_of_ppems hadm hppems
  · exact False.elim (hneg hsd.1)

/-- Joint non-vacuity witness for literal `theorem_model_neg_speeds` WITH nonempty wavefronts:
exhibits an explicit admissible 8-tuple satisfying strict concavity, literal `\eqref{e:negspeeds}`,
`(admissibleSpeeds ...).Nonempty`, and `admissibleSpeeds ... ⊆ Iio 0`. -/
theorem exists_admissible_literal_negspeeds_wavefronts :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ∧
      Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg))) /
          ((1 + modelOmega Di Dg) ^ 2 +
            modelS Ci Cg * modelRatioD Di Dg * (1 - modelOmega Di Dg ^ 2) - 3) >
        modelEg Cg Dg lamG ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty ∧
      admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  refine ⟨0, -50, 15 / 2, 1, 0, 1, 2, 0, ?_⟩
  have hω_sq : modelOmega (15 / 2) 1 ^ 2 = 7 / 13 := by
    rw [modelOmega_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hω_pos : 0 < modelOmega (15 / 2) 1 := modelOmega_pos (by norm_num) (by norm_num)
  have hω_lo : 73 / 100 < modelOmega (15 / 2) 1 := by
    have habs := sq_lt_sq.mp (by rw [hω_sq]; norm_num : (73 / 100 : ℝ) ^ 2 < _)
    rwa [abs_of_pos (by norm_num), abs_of_pos hω_pos] at habs
  have hω_hi : modelOmega (15 / 2) 1 < 74 / 100 := by
    have habs := sq_lt_sq.mp (by rw [hω_sq]; norm_num : _ < (74 / 100 : ℝ) ^ 2)
    rwa [abs_of_pos hω_pos, abs_of_pos (by norm_num)] at habs
  have hrI : modelRi 2 0 = 2 := by rw [modelRi_def]; norm_num
  have hsd : modelS 0 (-50) * modelRatioD (15 / 2) 1 = 0 := by
    rw [modelS_def, modelRatioD_def]; norm_num
  have hd_eq : modelRatioD (15 / 2) 1 = 15 / 2 := by rw [modelRatioD_def]; norm_num
  have hμ_eq : modelMu (modelRi 2 0) 1 = 2 := by rw [hrI, modelMu_def]; norm_num
  have hEg_eq : modelEg (-50) 1 1 = 50 := by rw [modelEg_def]; norm_num
  have hadm : IsModelAdmissible 0 (-50) (15 / 2) 1 0 1 2 0 := by
    rw [isModelAdmissible_iff, hrI]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ (by linarith)]; linarith
  have hconc := strictConcaveOn_of_sd_bounds (Ci := 0) (Cg := -50) (Di := 15 / 2) (Dg := 1)
    (by norm_num) (by norm_num) (by linarith [hsd]) (by linarith [hsd])
  have hE_pos : 0 < (1 + modelOmega (15 / 2) 1) ^ 2 +
      modelS 0 (-50) * modelRatioD (15 / 2) 1 * (1 - modelOmega (15 / 2) 1 ^ 2) - 3 := by
    rw [hsd, zero_mul, add_zero]; nlinarith [hω_sq, hω_lo]
  have hE_lt : (1 + modelOmega (15 / 2) 1) ^ 2 +
      modelS 0 (-50) * modelRatioD (15 / 2) 1 * (1 - modelOmega (15 / 2) 1 ^ 2) - 3 < 1 / 50 := by
    rw [hsd, zero_mul, add_zero]; nlinarith [hω_sq, hω_hi]
  have hrad_gt : 3 / 2 < Real.sqrt ((modelRatioD (15 / 2) 1 - 1) * modelOmega (15 / 2) 1 *
      (1 + modelOmega (15 / 2) 1) * (2 - modelOmega (15 / 2) 1) *
      ((1 + modelOmega (15 / 2) 1) * modelMu (modelRi 2 0) 1 -
        (2 - modelOmega (15 / 2) 1))) := by
    rw [hd_eq, hμ_eq]
    have h1 : (2 : ℝ) < (1 + modelOmega (15 / 2) 1) * 2 - (2 - modelOmega (15 / 2) 1) := by
      linarith
    have h2 : (1 : ℝ) < (1 + modelOmega (15 / 2) 1) * (2 - modelOmega (15 / 2) 1) := by nlinarith
    have hinner : (3 / 2 : ℝ) ^ 2 < (15 / 2 - 1) * modelOmega (15 / 2) 1 *
        (1 + modelOmega (15 / 2) 1) * (2 - modelOmega (15 / 2) 1) *
        ((1 + modelOmega (15 / 2) 1) * 2 - (2 - modelOmega (15 / 2) 1)) := by nlinarith
    have hsq := Real.sqrt_lt_sqrt (by norm_num) hinner
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  have hnegspeeds :
      Real.sqrt ((modelRatioD (15 / 2) 1 - 1) * modelOmega (15 / 2) 1 *
          (1 + modelOmega (15 / 2) 1) * (2 - modelOmega (15 / 2) 1) *
          ((1 + modelOmega (15 / 2) 1) * modelMu (modelRi 2 0) 1 -
            (2 - modelOmega (15 / 2) 1))) /
          ((1 + modelOmega (15 / 2) 1) ^ 2 +
            modelS 0 (-50) * modelRatioD (15 / 2) 1 * (1 - modelOmega (15 / 2) 1 ^ 2) - 3) >
        modelEg (-50) 1 1 := by
    rw [hEg_eq, gt_iff_lt, lt_div_iff₀ hE_pos]; nlinarith
  have htri : (modelRi 2 0, (1 : ℝ)) ∈ triangleTg (-50) 1 (modelRatioD (15 / 2) 1) := by
    have hω_eq := modelOmega_eq_ratio (Di := 15 / 2) (Dg := 1) (by norm_num)
    rw [hd_eq] at hω_eq; rw [mem_triangleTg_def, hrI, hd_eq, ← hω_eq]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · norm_num; nlinarith
  exact ⟨hadm, hconc, hnegspeeds,
    model_wavefronts_nonempty_of_triangleTg hadm hconc (by linarith) (by linarith) htri,
    theorem_model_neg_speeds hadm hconc hnegspeeds⟩

/-- Repaired negative-speed corollary for `4 < d < (5 + 2 √3) / 2` under `0 ≤ s d ≤ 3 / 2`:
establishes both the cleared-denominator condition `\eqref{e:ppems}` and that every admissible
wavefront speed is strictly negative. -/
theorem cor_messi_repaired {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (hd_hi : modelRatioD Di Dg < (5 + 2 * Real.sqrt 3) / 2) :
    (modelEg Cg Dg lamG * eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) <
        Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg)))) ∧
    admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, _, _, hlamG, _, _⟩
  have hEg_pos : 0 < modelEg Cg Dg lamG := by
    rw [modelEg_def]; exact mul_pos (abs_pos.mpr hCg.ne) (Real.sqrt_pos.mpr (div_pos hDg hlamG))
  have hppems := cor_messi_ppems (d := modelRatioD Di Dg)
    (sd := modelS Ci Cg * modelRatioD Di Dg) (μ := modelMu (modelRi kI lamI) lamG)
    (Eg := modelEg Cg Dg lamG) hsd1 (by rw [modelRatioD_def]; exact (lt_div_iff₀ hDg).mpr hDi)
    hd_hi hEg_pos
  dsimp only at hppems; rw [← modelOmega_eq_ratio hDg.ne'] at hppems
  exact ⟨hppems, theorem_model_neg_speeds_ppems hadm
    (strictConcaveOn_of_sd_bounds hCg hDg hsd0 hsd1) hppems⟩

/-- Universal refutation of the literal divided inequality `\eqref{e:negspeeds}` in Corollary
`\ref{cor:messi}`: for all admissible parameters `(C_i, C_g, D_i, D_g, λ_i, λ_g, k_i, k_g)`
satisfying `0 ≤ s d ≤ 3 / 2` and `d < (5 + 2 √3) / 2` (so `4 < d < (5 + 2 √3) / 2`), the
denominator `E(ω, s d)` is strictly negative, so dividing
`E_g * E(ω, s d) < √((d - 1) ω (1 + ω) (2 - ω) ((1 + ω) μ - (2 - ω)))` by `E(ω, s d)` reverses
the inequality and literal `\eqref{e:negspeeds}` fails across the entire parameter regime. -/
theorem cor_messi_literal_false {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (hd_hi : modelRatioD Di Dg < (5 + 2 * Real.sqrt 3) / 2) :
    ¬ (Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
        (2 - modelOmega Di Dg) *
        ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
          (2 - modelOmega Di Dg))) /
        ((1 + modelOmega Di Dg) ^ 2 +
          modelS Ci Cg * modelRatioD Di Dg * (1 - modelOmega Di Dg ^ 2) - 3) >
      modelEg Cg Dg lamG) := by
  intro hnegspeeds
  rcases isModelAdmissible_iff.mp hadm with ⟨_, hDg, hDi, _, _, _, _, _⟩
  have hd4 : 4 < modelRatioD Di Dg := by
    rw [modelRatioD_def]
    exact (lt_div_iff₀ hDg).mpr hDi
  have hE_neg : eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) < 0 := by
    rw [modelOmega_eq_ratio hDg.ne']
    exact eFunc_neg_of_d_lt hsd1 hd4 hd_hi
  have hppems := (cor_messi_repaired hadm hsd0 hsd1 hd_hi).1
  rw [eFunc_def] at hE_neg hppems
  have hrev :
      Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg))) <
        modelEg Cg Dg lamG *
          ((1 + modelOmega Di Dg) ^ 2 +
            modelS Ci Cg * modelRatioD Di Dg * (1 - modelOmega Di Dg ^ 2) - 3) :=
    (lt_div_iff_of_neg hE_neg).mp hnegspeeds
  linarith

/-- Joint non-vacuity witness for `cor_messi_repaired` and `cor_messi_literal_false`: exhibits
an explicit non-degenerate admissible 8-tuple `(C_i, C_g, D_i, D_g, λ_i, λ_g, k_i, k_g)` with
`0 < s d ≤ 3 / 2` and `4 < d < (5 + 2 √3) / 2`, together with strict concavity of `modelF` and
nonempty negative-speed wavefronts. -/
theorem exists_admissible_cor_messi_params :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧
      modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 ∧
      modelRatioD Di Dg < (5 + 2 * Real.sqrt 3) / 2 ∧
      StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg)
        (modelG lamI lamG kI kG)).Nonempty ∧
      admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  refine ⟨1 / 10, -200, 41 / 10, 1, 1 / 2, 1, 5 / 2, 0, ?_⟩
  have h17 : (17 : ℝ) / 10 < Real.sqrt 3 := by
    have hsq : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_pos (by norm_num), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at habs
  have hd_hi : modelRatioD (41 / 10) 1 < (5 + 2 * Real.sqrt 3) / 2 := by
    rw [modelRatioD_def]; linarith
  have hsd_eq : modelS (1 / 10) (-200) * modelRatioD (41 / 10) 1 = 41 / 20000 := by
    rw [modelS_def, modelRatioD_def]; norm_num
  have hsd0 : 0 ≤ modelS (1 / 10) (-200) * modelRatioD (41 / 10) 1 := by linarith
  have hsd1 : modelS (1 / 10) (-200) * modelRatioD (41 / 10) 1 ≤ 3 / 2 := by linarith
  have hω : 0 < modelOmega (41 / 10) 1 ∧ modelOmega (41 / 10) 1 < 1 :=
    ⟨modelOmega_pos (by norm_num) (by norm_num), modelOmega_lt_one (by norm_num) (by norm_num)⟩
  have hrI : modelRi (5 / 2) (1 / 2) = 2 := by rw [modelRi_def]; norm_num
  have hadm : IsModelAdmissible (1 / 10) (-200) (41 / 10) 1 (1 / 2) 1 (5 / 2) 0 := by
    rw [isModelAdmissible_iff, hrI]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num, ?_, ?_⟩
    · rw [div_lt_iff₀ (by linarith [hω.1])]; linarith [hω.1]
    · rw [lt_div_iff₀ (by linarith [hω.2])]; linarith [hω.1]
  have hconc := strictConcaveOn_of_sd_bounds (Ci := 1 / 10) (Cg := -200) (Di := 41 / 10) (Dg := 1)
    (by norm_num) (by norm_num) hsd0 hsd1
  have htri :
      (modelRi (5 / 2) (1 / 2), (1 : ℝ)) ∈ triangleTg (-200) 1 (modelRatioD (41 / 10) 1) := by
    have hω_eq := modelOmega_eq_ratio (Di := 41 / 10) (Dg := 1) (by norm_num)
    rcases isModelAdmissible_iff.mp hadm with ⟨_, _, _, _, _, _, hγ_lo, hγ_hi⟩
    rw [mem_triangleTg_def, ← hω_eq]
    refine ⟨by rw [hrI]; norm_num, by norm_num, hγ_lo, hγ_hi, ?_⟩
    rw [hrI, modelRatioD_def]; norm_num; linarith [hω.2]
  exact ⟨hadm, hsd0, hsd1, hd_hi, hconc,
    model_wavefronts_nonempty_of_triangleTg hadm hconc hsd0 hsd1 htri,
    (cor_messi_repaired hadm hsd0 hsd1 hd_hi).2⟩

/-- Counterexample on a full admissible 8-tuple showing that the literal divided inequality
`\eqref{e:negspeeds}` in Corollary `\ref{cor:messi}` fails when `4 < d < (5 + 2 √3) / 2` and
`0 ≤ s d ≤ 3 / 2` because the denominator `E(ω, s d)` is strictly negative. -/
theorem cor_messi_literal_model_counterexample :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg) ∧
      0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧
      modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 ∧
      modelRatioD Di Dg < (5 + 2 * Real.sqrt 3) / 2 ∧
      ¬ (Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg * (1 + modelOmega Di Dg) *
          (2 - modelOmega Di Dg) *
          ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
            (2 - modelOmega Di Dg))) /
          ((1 + modelOmega Di Dg) ^ 2 +
            modelS Ci Cg * modelRatioD Di Dg * (1 - modelOmega Di Dg ^ 2) - 3) >
        modelEg Cg Dg lamG) := by
  refine ⟨0, -1, 41 / 10, 1, 0, 1, 2, 0, ?_⟩
  obtain ⟨hd_hi, hsd0, hsd1, hadm⟩ := concrete_41_10_setup (Cg := -1) (by norm_num)
  have hconc := strictConcaveOn_of_sd_bounds (Ci := 0) (Cg := -1) (Di := 41 / 10) (Dg := 1)
    (by norm_num) (by norm_num) hsd0 hsd1
  have hE_neg : eFunc (modelOmega (41 / 10) 1) (modelS 0 (-1) * modelRatioD (41 / 10) 1) < 0 := by
    rw [modelOmega_eq_ratio (by norm_num : (1 : ℝ) ≠ 0)]
    exact eFunc_neg_of_d_lt (by linarith) (by rw [modelRatioD_def]; norm_num) hd_hi
  have hEg_pos : 0 < modelEg (-1) 1 1 := by rw [modelEg_def]; norm_num
  have hdiv_nonpos :
      Real.sqrt ((modelRatioD (41 / 10) 1 - 1) * modelOmega (41 / 10) 1 *
          (1 + modelOmega (41 / 10) 1) * (2 - modelOmega (41 / 10) 1) *
          ((1 + modelOmega (41 / 10) 1) * modelMu (modelRi 2 0) 1 -
            (2 - modelOmega (41 / 10) 1))) /
          ((1 + modelOmega (41 / 10) 1) ^ 2 + modelS 0 (-1) * modelRatioD (41 / 10) 1 *
            (1 - modelOmega (41 / 10) 1 ^ 2) - 3) ≤ 0 := by
    rw [eFunc_def] at hE_neg; exact div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hE_neg.le
  exact ⟨hadm, hconc, hsd0, hsd1, hd_hi, by linarith⟩

/-- Triangle negative-speed criterion: when `4 < d < (5 + 2 √3) / 2`, `0 ≤ s d ≤ 3 / 2`, and
`(r_i, λ_g) ∈ triangleTg Cg Dg d`, decreasing wavefronts exist and every admissible speed is
strictly negative. -/
theorem rem_negative_speeds {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hkG : kG = 0)
    (hd_hi : modelRatioD Di Dg < (5 + 2 * Real.sqrt 3) / 2)
    (hsd0 : 0 ≤ modelS Ci Cg * modelRatioD Di Dg)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2)
    (htri : (modelRi kI lamI, lamG) ∈ triangleTg Cg Dg (modelRatioD Di Dg)) :
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty ∧
      admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  have hadm := isModelAdmissible_triangleTg (Ci := Ci) hCg hDg hDi hkG htri
  have hconc := strictConcaveOn_of_sd_bounds hCg hDg hsd0 hsd1
  exact ⟨model_wavefronts_nonempty_of_triangleTg hadm hconc hsd0 hsd1 htri,
    (cor_messi_repaired hadm hsd0 hsd1 hd_hi).2⟩

/-- Joint non-vacuity witness for `rem_negative_speeds`: exhibits an explicit admissible 8-tuple
in `triangleTg` with `4 < d < (5 + 2 √3) / 2` and `0 ≤ s d ≤ 3 / 2` admitting decreasing
wavefronts, all with strictly negative speed. -/
theorem exists_admissible_rem_negative_speeds :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      Cg < 0 ∧ 0 < Dg ∧ 4 * Dg < Di ∧ kG = 0 ∧
      modelRatioD Di Dg < (5 + 2 * Real.sqrt 3) / 2 ∧
      0 ≤ modelS Ci Cg * modelRatioD Di Dg ∧
      modelS Ci Cg * modelRatioD Di Dg ≤ 3 / 2 ∧
      (modelRi kI lamI, lamG) ∈ triangleTg Cg Dg (modelRatioD Di Dg) ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty ∧
      admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0 := by
  refine ⟨0, -200, 41 / 10, 1, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num, rfl, ?_⟩
  obtain ⟨hd_hi, hsd0, hsd1, hadm⟩ := concrete_41_10_setup (Cg := -200) (by norm_num)
  rcases isModelAdmissible_iff.mp hadm with ⟨_, _, _, _, _, _, hγ_lo, hγ_hi⟩
  have hω_eq := modelOmega_eq_ratio (Di := 41 / 10) (Dg := 1) (by norm_num)
  have hω_lt : modelOmega (41 / 10) 1 < 1 := modelOmega_lt_one (by norm_num) (by norm_num)
  have htri : (modelRi 2 0, (1 : ℝ)) ∈ triangleTg (-200) 1 (modelRatioD (41 / 10) 1) := by
    rw [mem_triangleTg_def, ← hω_eq]
    refine ⟨by rw [modelRi_def]; norm_num, by norm_num, hγ_lo, hγ_hi, ?_⟩
    rw [modelRi_def, modelRatioD_def]; norm_num; nlinarith
  have hres :=
    rem_negative_speeds (by norm_num) (by norm_num) (by norm_num) rfl hd_hi hsd0 hsd1 htri
  exact ⟨hd_hi, hsd0, hsd1, htri, hres.1, hres.2⟩

/-- Boundary limit `tauFunc (modelOmega Di Dg) γ sd → 3 * eFunc (modelOmega Di Dg) sd` as
`γ → modelAlpha Di Dg`, together with the exact identity at `γ = modelAlpha Di Dg`. -/
theorem rem_ext_per_tendsto (Di Dg sd : ℝ) :
    Tendsto (fun γ ↦ tauFunc (modelOmega Di Dg) γ sd) (𝓝 (modelAlpha Di Dg))
        (𝓝 (3 * eFunc (modelOmega Di Dg) sd)) ∧
      tauFunc (modelOmega Di Dg) (modelAlpha Di Dg) sd = 3 * eFunc (modelOmega Di Dg) sd := by
  have hval : tauFunc (modelOmega Di Dg) (modelAlpha Di Dg) sd =
      3 * eFunc (modelOmega Di Dg) sd := by
    rw [show modelAlpha Di Dg = (2 - modelOmega Di Dg) / 3 by rw [modelAlpha_def]; ring]
    exact tauFunc_at_alpha (modelOmega Di Dg) sd
  have hcont : Continuous (fun γ ↦ tauFunc (modelOmega Di Dg) γ sd) := by
    simp only [tauFunc_def]; fun_prop
  refine ⟨?_, hval⟩
  rw [← hval]; exact hcont.continuousAt.tendsto

/-- Extinction criterion (`\ref{r:ext-per}`): when `eFunc ω (s d) ≤ 0` or when
`tauFunc ω γ (s d) < 0`, every admissible wavefront speed is strictly negative. The first branch
yields `\eqref{e:ppems}` directly since `E_g > 0` and `√((d - 1) A(ω) B(ω)) > 0`, while the
second branch applies `sInf_diffQuot_modelF_eq_tauFunc` and `admissibleSpeeds_subset_Iio_of_cond`
without requiring `γ ≈ α` or `3 * E ≤ τ`. -/
theorem rem_ext_per_neg_speeds {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : StrictConcaveOn ℝ (Icc 0 1) (modelF Ci Cg Di Dg)) :
    (eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) ≤ 0 →
      admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0) ∧
    (tauFunc (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)
        (modelS Ci Cg * modelRatioD Di Dg) < 0 →
      admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) ⊆ Iio 0) := by
  constructor
  · intro hE
    rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
    have hEg_pos : 0 < modelEg Cg Dg lamG := by
      rw [modelEg_def]; exact mul_pos (abs_pos.mpr hCg.ne) (Real.sqrt_pos.mpr (div_pos hDg hlamG))
    have hL : modelEg Cg Dg lamG *
        eFunc (modelOmega Di Dg) (modelS Ci Cg * modelRatioD Di Dg) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hEg_pos.le hE
    have hd1 : 0 < modelRatioD Di Dg - 1 := by
      rw [modelRatioD_def]; linarith [(lt_div_iff₀ hDg).mpr hDi]
    have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
    have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
    have hμ_lo : (2 - modelOmega Di Dg) / (1 + modelOmega Di Dg) <
        modelMu (modelRi kI lamI) lamG :=
      ((modelGamma_mem_Ioo_iff_mu hDg hDi hrI hlamG).mp
        ((modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩)).1
    have hB_pos : 0 < (1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
        (2 - modelOmega Di Dg) := by
      have h1 := (div_lt_iff₀ (by linarith : 0 < 1 + modelOmega Di Dg)).mp hμ_lo
      linarith
    have hrad_pos : 0 < (modelRatioD Di Dg - 1) * modelOmega Di Dg *
        (1 + modelOmega Di Dg) * (2 - modelOmega Di Dg) *
        ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG - (2 - modelOmega Di Dg)) := by
      have h2ω : 0 < 2 - modelOmega Di Dg := by linarith
      positivity
    have hR : 0 < Real.sqrt ((modelRatioD Di Dg - 1) * modelOmega Di Dg *
        (1 + modelOmega Di Dg) * (2 - modelOmega Di Dg) *
        ((1 + modelOmega Di Dg) * modelMu (modelRi kI lamI) lamG -
          (2 - modelOmega Di Dg))) := Real.sqrt_pos.mpr hrad_pos
    exact theorem_model_neg_speeds_ppems hadm hconc (lt_of_le_of_lt hL hR)
  · intro htau
    rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _⟩
    have hcoeff : 0 < |Cg| * Dg / 9 := by
      have hCg_pos : 0 < |Cg| := abs_pos.mpr hCg.ne
      positivity
    have hinf_neg : sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
        Icc 0 (modelGamma (modelRi kI lamI) lamG)) < 0 := by
      rw [sInf_diffQuot_modelF_eq_tauFunc hadm hconc]
      exact mul_neg_of_pos_of_neg hcoeff htau
    exact admissibleSpeeds_subset_Iio_of_cond hadm.isForwardBackwardBistable
      (lt_of_le_of_lt (min_le_left _ _) hinf_neg)

end Papers.arxiv_2304_02305

end
