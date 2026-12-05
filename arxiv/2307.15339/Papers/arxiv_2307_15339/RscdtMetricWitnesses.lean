module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15339.RscdtHilbert

import PaperLib.Analysis.RadonTransform.RigidLine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Sufficiency Criteria, Erratum 2 Counterexample, and Signed 2D Witnesses

This module proves standalone sufficiency theorems for `HasFiniteSlicedEnergy`, documents the
Erratum 2 counterexample to Proposition 3.6 (`main.tex:760`), and constructs a concrete signed
Hermite-Gaussian 2D witness satisfying `HasFiniteSlicedEnergy` under standard Lean axioms:

1. **Sufficiency criteria for `HasFiniteSlicedEnergy`**: `hasFiniteSlicedEnergy_of_nonneg`
   (any nonnegative `L¹(ℝ²)` image with finite 2D second moment) and
   `hasFiniteSlicedEnergy_of_hasCompactSupport` (any compactly supported `L¹(ℝ²)` image with
   finite 2D second moment).
2. **Erratum 2 counterexample (`main.tex:760`)**:
   `erratum2_rscdt_norm_expansion_counterexample` showing that the unnormalized integral
   `∫_0^π ∫_ℝ |s⁺(t, θ)|² r(t, θ) dt dθ` differs strictly from the true normalized CDT norm
   `∫_0^π ∫_ℝ |(s⁺)⋆(t, θ)|² r(t, θ) dt dθ` even on `s = r = π⁻¹ exp(-(x² + y²))`.
3. **Signed 2D witness**: `planarSignedGaussian` (`s(x, y) = x exp(-(x² + y²))`) with closed-form
   Radon transform, joint non-vacuity of `HasFiniteSlicedEnergy planarSignedGaussian`, and strictly
   positive Jordan slice masses whenever `cos θ ≠ 0`.

## Main declarations

- `Papers.«arxiv-2307.15339».hasFiniteSlicedEnergy_of_nonneg`,
  `Papers.«arxiv-2307.15339».hasFiniteSlicedEnergy_of_hasCompactSupport`
- `Papers.«arxiv-2307.15339».erratum2_rscdt_norm_expansion_counterexample`
- `Papers.«arxiv-2307.15339».planarSignedGaussian`,
  `Papers.«arxiv-2307.15339».radon2D_planarSignedGaussian`,
  `Papers.«arxiv-2307.15339».hasFiniteSlicedEnergy_planarSignedGaussian`

## Source correspondence

- `arXiv:2307.15339v1`, Section 2 (`main.tex:754–761`, Proposition 2.12).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_15339

section SlicedEnergyWitnesses

/-- For every nonnegative `s ∈ L¹(ℝ²)` with finite 2D second moment, `HasFiniteSlicedEnergy s`
holds unconditionally (`W_2(μ_{s⁺,θ}, δ₀)^2 ≤ M / ∫ s` on every slice, and `s⁻ = 0`). -/
theorem hasFiniteSlicedEnergy_of_nonneg {s : ℝ × ℝ → ℝ} (hs_nn : ∀ xy, 0 ≤ s xy)
    (hs_int : Integrable s volume)
    (hs_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|) volume) :
    HasFiniteSlicedEnergy s := by
  refine ⟨hs_int, hs_mom, ?_, ?_⟩
  · have haesm : AEStronglyMeasurable (slicedSecondMomentEnergy s true) angleMeasure := by
      have hm := aestronglyMeasurable_slicedWasserstein_sq hs_int hs_mom (integrable_zero _ _ _)
        (by simp) true
      refine hm.congr (ae_of_all _ fun θ ↦ ?_)
      have hrad0 : radon2D 0 θ = 0 := funext fun _ ↦ planarRadonTransform_zero _ _
      change (TauCeti.wassersteinEDist 2
        (normDensityMeasure (if true then posPart (radon2D s θ) else negPart (radon2D s θ)))
        (normDensityMeasure (if true then posPart (radon2D 0 θ) else negPart (radon2D 0 θ)))
        ).toReal ^ 2 = slicedSecondMomentEnergy s true θ
      rw [slicedSecondMomentEnergy_def]
      simp [hrad0, posPart_zero, normDensityMeasure_zero]
    let M : ℝ := ∫ xy : ℝ × ℝ, (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|
    by_cases hs_pos : 0 < ∫ xy : ℝ × ℝ, s xy
    · refine (integrable_const (M / ∫ xy : ℝ × ℝ, s xy)).mono' haesm (ae_of_all _ fun θ ↦ ?_)
      have hsl_nn : ∀ t, 0 ≤ radon2D s θ t := fun t ↦ radon2D_nonneg hs_nn θ t
      have hsl_int : Integrable (radon2D s θ) volume := integrable_radon2D hs_int θ
      have hsl_pos : 0 < ∫ u : ℝ, radon2D s θ u := by
        rw [radon2D_integral_eq hs_int θ]; exact hs_pos
      obtain ⟨hmom_sl, hmom_bound⟩ := integrable_abs_radon2D_mul_sq hs_int hs_mom θ
      have hpos_mom : Integrable (fun t : ℝ ↦ posPart (radon2D s θ) t * t ^ 2) volume :=
        integrable_mul_sq_posPart hsl_int hmom_sl
      have hpos_eq : posPart (radon2D s θ) = radon2D s θ := posPart_eq_self hsl_nn
      rw [slicedSecondMomentEnergy_def]
      simp only [↓reduceIte]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hpos_eq,
        wassersteinEDist_dirac_zero_sq_eq_of_pos hsl_nn hsl_int (by rwa [hpos_eq] at hpos_mom)
          hsl_pos,
        radon2D_integral_eq hs_int θ]
      refine div_le_div_of_nonneg_right ?_ hs_pos.le
      calc (∫ t : ℝ, radon2D s θ t * t ^ 2)
          = ∫ t : ℝ, |radon2D s θ t| * t ^ 2 := by
            congr 1 with t; rw [abs_of_nonneg (hsl_nn t)]
        _ ≤ M := hmom_bound
    · have hs_zero : (∫ xy : ℝ × ℝ, s xy) = 0 :=
        le_antisymm (le_of_not_gt hs_pos) (integral_nonneg hs_nn)
      have hzero : slicedSecondMomentEnergy s true = fun _ ↦ (0 : ℝ) := by
        ext θ
        have hsl_nn : ∀ t, 0 ≤ radon2D s θ t := fun t ↦ radon2D_nonneg hs_nn θ t
        have hsl_zero : (∫ u : ℝ, posPart (radon2D s θ) u) = 0 := by
          rw [posPart_eq_self hsl_nn, radon2D_integral_eq hs_int θ, hs_zero]
        rw [slicedSecondMomentEnergy_def]
        simp only [↓reduceIte]
        exact wassersteinEDist_dirac_zero_sq_eq_zero_of_nonpos hsl_zero.le
      rw [hzero]
      exact integrableOn_zero
  · have hzero : slicedSecondMomentEnergy s false = fun _ ↦ (0 : ℝ) := by
      ext θ
      have hsl_nn : ∀ t, 0 ≤ radon2D s θ t := fun t ↦ radon2D_nonneg hs_nn θ t
      rw [slicedSecondMomentEnergy_def]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [negPart_eq_zero hsl_nn, normDensityMeasure_zero, TauCeti.wassersteinEDist_self]
      simp
    rw [hzero]
    exact integrableOn_zero

/-- For every compactly supported `s ∈ L¹(ℝ²)` with finite 2D second moment,
`HasFiniteSlicedEnergy s` holds unconditionally (`W_2(μ_{(radon2D s θ)±}, δ₀)^2 ≤ R^2` for any
radius `R` enclosing `tsupport s`). -/
theorem hasFiniteSlicedEnergy_of_hasCompactSupport {s : ℝ × ℝ → ℝ} (hs_supp : HasCompactSupport s)
    (hs_int : Integrable s volume)
    (hs_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|) volume) :
    HasFiniteSlicedEnergy s := by
  have hK : IsCompact (planarEuclideanEquiv '' tsupport s) :=
    hs_supp.isCompact.image planarEuclideanEquiv.continuous
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max C 0
  have hR_nn : 0 ≤ R := le_max_right C 0
  have hrad_zero : ∀ θ t : ℝ, R < |t| → radon2D s θ t = 0 := by
    intro θ t ht
    rw [radon2D_apply, planarRadonTransform_apply]
    have hpt0 : ∀ u : ℝ, s (planarRadonLinePoint θ t u) = 0 := by
      intro u
      by_contra hne
      have hmem : planarEuclideanEquiv (planarRadonLinePoint θ t u) ∈
          planarEuclideanEquiv '' tsupport s :=
        ⟨planarRadonLinePoint θ t u, subset_tsupport s (Function.mem_support.mpr hne), rfl⟩
      have hle : ‖planarEuclideanEquiv (planarRadonLinePoint θ t u)‖ ≤ R :=
        (hC _ hmem).trans (le_max_left C 0)
      have hnorm : ‖planarEuclideanEquiv (planarRadonLinePoint θ t u)‖ ^ 2 = t ^ 2 + u ^ 2 := by
        rw [norm_planarEuclideanEquiv_pair_sq, planarRadonLinePoint_fst, planarRadonLinePoint_snd,
          planarRadonLinePoint_norm_sq]
      have hsq : R ^ 2 < t ^ 2 := by
        have habs : R ^ 2 < |t| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR_nn, abs_abs])
        simpa only [sq_abs] using habs
      have hle2 : t ^ 2 + u ^ 2 ≤ R ^ 2 := by
        rw [← hnorm]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [sq_nonneg u]
    simp_rw [hpt0, integral_zero]
  have henergy : ∀ isPos : Bool,
      IntegrableOn (slicedSecondMomentEnergy s isPos) (Set.Icc 0 Real.pi) volume := by
    intro isPos
    have haesm : AEStronglyMeasurable (slicedSecondMomentEnergy s isPos) angleMeasure := by
      have hm := aestronglyMeasurable_slicedWasserstein_sq hs_int hs_mom (integrable_zero _ _ _)
        (by simp) isPos
      refine hm.congr (ae_of_all _ fun θ ↦ ?_)
      have hrad0 : radon2D 0 θ = 0 := funext fun _ ↦ planarRadonTransform_zero _ _
      change (TauCeti.wassersteinEDist 2
        (normDensityMeasure (if isPos then posPart (radon2D s θ) else negPart (radon2D s θ)))
        (normDensityMeasure (if isPos then posPart (radon2D 0 θ) else negPart (radon2D 0 θ)))
        ).toReal ^ 2 = slicedSecondMomentEnergy s isPos θ
      rw [slicedSecondMomentEnergy_def]
      cases isPos <;> simp [hrad0, posPart_zero, negPart_zero, normDensityMeasure_zero]
    have hb : Integrable (fun _ : ℝ ↦ R ^ 2) angleMeasure := integrable_const _
    refine hb.mono' haesm (ae_of_all _ fun θ ↦ ?_)
    rw [slicedSecondMomentEnergy_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    let p : ℝ → ℝ := if isPos then posPart (radon2D s θ) else negPart (radon2D s θ)
    have hp_nn : ∀ t, 0 ≤ p t := fun t ↦ by
      cases isPos
      · exact negPart_nonneg _ _
      · exact posPart_nonneg _ _
    have hp_int : Integrable p volume := by
      cases isPos
      · exact integrable_negPart (integrable_radon2D hs_int θ)
      · exact integrable_posPart (integrable_radon2D hs_int θ)
    obtain ⟨hmom_sl, _⟩ := integrable_abs_radon2D_mul_sq hs_int hs_mom θ
    have hp_mom : Integrable (fun t : ℝ ↦ p t * t ^ 2) volume := by
      cases isPos
      · exact integrable_mul_sq_negPart (integrable_radon2D hs_int θ) hmom_sl
      · exact integrable_mul_sq_posPart (integrable_radon2D hs_int θ) hmom_sl
    by_cases hp_pos : 0 < ∫ u : ℝ, p u
    · rw [wassersteinEDist_dirac_zero_sq_eq_of_pos hp_nn hp_int hp_mom hp_pos]
      refine div_le_of_le_mul₀ hp_pos.le (sq_nonneg R) ?_
      rw [← integral_const_mul]
      refine integral_mono hp_mom (hp_int.const_mul (R ^ 2)) fun t ↦ ?_
      by_cases ht : |t| ≤ R
      · have hsq : t ^ 2 ≤ R ^ 2 := by
          have : |t| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
          simpa only [sq_abs] using this
        rw [mul_comm (R ^ 2)]
        exact mul_le_mul_of_nonneg_left hsq (hp_nn t)
      · have hp0 : p t = 0 := by
          have hr0 := hrad_zero θ t (lt_of_not_ge ht)
          cases isPos
          · change negPart (radon2D s θ) t = 0
            rw [negPart_apply, hr0, neg_zero, max_self]
          · change posPart (radon2D s θ) t = 0
            rw [posPart_apply, hr0, max_self]
        simp [hp0]
    · rw [wassersteinEDist_dirac_zero_sq_eq_zero_of_nonpos (le_of_not_gt hp_pos)]
      exact sq_nonneg R
  exact ⟨hs_int, hs_mom, henergy true, henergy false⟩

private lemma integral_sq_mul_exp_neg_sq :
    (∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have hioi : (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 4 := by
    have hgam := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) (by norm_num) (by norm_num)
    have heq : (fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-t ^ (2 : ℝ))) =
        fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2) := by
      ext t; simp
    rw [heq] at hgam
    rw [hgam]
    have hnorm : ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [hnorm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hint : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) volume := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 2)
  have hiic : (∫ t in Set.Iic (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [← MeasureTheory.restrict_Iio_eq_restrict_Iic,
      ← hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) (Set.Ioi (0 : ℝ))]
    simp only [Set.neg_preimage, Set.neg_Ioi, neg_zero]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    simp
  rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi, hiic, hioi]
  ring

/-- **Erratum 2 counterexample (`arXiv:2307.15339v1`, Proposition `isometry_rscdt`,
`main.tex:760`)**: for the normalized planar Gaussian `s(x, y) = r(x, y) = exp(-(x^2 + y^2)) / π`,
Proposition 3.6's
expanded norm writes `∫_0^π (∫_ℝ |s⁺(t, θ)|² r(t, θ) dt + ‖s⁺(·, θ)‖₁²) dθ` (`main.tex:760`)
instead of the normalized CDT difference `|((s⁺)⋆)(t, θ)|² = t²`. On `s = r`, the true weighted
integral of `|(s⁺)⋆|² r` equals `π / 2 > 3 / 2`, whereas integrating raw `|s⁺|² r` gives
`1 / √3 < 1`. -/
theorem erratum2_rscdt_norm_expansion_counterexample :
    ∃ (r s : ℝ × ℝ → ℝ),
      (∀ xy, 0 < r xy) ∧ Integrable r volume ∧ (∫ xy, r xy = 1) ∧
      (∀ xy, 0 < s xy) ∧ Integrable s volume ∧ (∫ xy, s xy = 1) ∧
      (∫ θ in Set.Icc (0 : ℝ) Real.pi,
        (∫ t : ℝ, |cdt1D (posPart (radon2D s θ)) (radon2D r θ) t| ^ 2 * radon2D r θ t)) ≠
      ∫ θ in Set.Icc (0 : ℝ) Real.pi,
        (∫ t : ℝ, |posPart (radon2D s θ) t| ^ 2 * radon2D r θ t) := by
  let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
  have hr_pos : ∀ xy, 0 < r xy := fun xy ↦
    mul_pos (inv_pos.mpr Real.pi_pos) (planarGaussian_pos 1 xy)
  have hg1_int : Integrable (planarGaussian 1) volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (h1.mul_prod h1).congr (Eventually.of_forall fun xy ↦ ?_)
    simp only [planarGaussian_apply, ← Real.exp_add]
    congr 1; ring
  have hr_int : Integrable r volume := hg1_int.const_mul Real.pi⁻¹
  have hg1_val : (∫ xy : ℝ × ℝ, planarGaussian 1 xy) = Real.pi := by
    have h1 : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    have heq : planarGaussian 1 = fun xy : ℝ × ℝ ↦ Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2) := by
      ext xy; simp only [planarGaussian_apply, ← Real.exp_add]; congr 1; ring
    have hprod : (∫ xy : ℝ × ℝ, planarGaussian 1 xy) =
        (∫ x : ℝ, Real.exp (-x ^ 2)) * ∫ y : ℝ, Real.exp (-y ^ 2) := by
      rw [heq]
      exact integral_prod_mul (fun x : ℝ ↦ Real.exp (-x ^ 2)) (fun y : ℝ ↦ Real.exp (-y ^ 2))
    rw [hprod, h1, Real.mul_self_sqrt Real.pi_pos.le]
  have hr_one : (∫ xy : ℝ × ℝ, r xy) = 1 := by
    rw [integral_const_mul, hg1_val, inv_mul_cancel₀ Real.pi_ne_zero]
  refine ⟨r, r, hr_pos, hr_int, hr_one, hr_pos, hr_int, hr_one, ?_⟩
  have hrad_val : ∀ θ t : ℝ, radon2D r θ t = (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
    intro θ t
    dsimp only [r]
    rw [radon2D_const_mul, radon2D_apply, planarRadonTransform_planarGaussian, div_one, neg_one_mul]
    have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_pos.le).symm
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    calc Real.pi⁻¹ * (Real.sqrt Real.pi * Real.exp (-t ^ 2))
        = (Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
          rw [← hpi]
      _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
          field_simp [hsq_pos.ne']
  have hslice_lhs : ∀ θ : ℝ,
      (∫ t : ℝ, |cdt1D (posPart (radon2D r θ)) (radon2D r θ) t| ^ 2 * radon2D r θ t) = 1 / 2 := by
    intro θ
    have hnn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ (radon2D_nonneg (fun xy ↦ (hr_pos xy).le) θ t)
    have hpos_sl : ∀ t, 0 < radon2D r θ t := fun t ↦ by rw [hrad_val]; positivity
    have hint_sl := integrable_radon2D hr_int θ
    have hpos_eq : posPart (radon2D r θ) = radon2D r θ := posPart_eq_self hnn
    have hcdt_id : ∀ t, cdt1D (posPart (radon2D r θ)) (radon2D r θ) t = t := fun t ↦ by
      rw [hpos_eq, cdt1D_self hpos_sl hint_sl]
    simp_rw [hcdt_id, sq_abs, hrad_val θ, ← mul_assoc]
    have hpow : (fun t : ℝ ↦ t ^ 2 * (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)) =
        fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * (t ^ 2 * Real.exp (-t ^ 2)) := by
      ext t; ring
    rw [hpow, integral_const_mul, integral_sq_mul_exp_neg_sq]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi_ne]
  have hslice_rhs : ∀ θ : ℝ,
      (∫ t : ℝ, |posPart (radon2D r θ) t| ^ 2 * radon2D r θ t) =
        (Real.pi * Real.sqrt 3)⁻¹ := by
    intro θ
    have hnn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg (fun xy ↦ (hr_pos xy).le) θ t
    have hpos_eq : posPart (radon2D r θ) = radon2D r θ := posPart_eq_self hnn
    rw [hpos_eq]
    have heq : (fun t : ℝ ↦ |radon2D r θ t| ^ 2 * radon2D r θ t) =
        fun t : ℝ ↦ (Real.sqrt Real.pi * Real.pi)⁻¹ * Real.exp (-3 * t ^ 2) := by
      ext t
      rw [hrad_val, abs_of_pos (by positivity), pow_two]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have hexp : Real.exp (-t ^ 2) * Real.exp (-t ^ 2) * Real.exp (-t ^ 2) =
          Real.exp (-3 * t ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) *
              ((Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)) *
              ((Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2))
          = ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt Real.pi)⁻¹ *
              (Real.exp (-t ^ 2) * Real.exp (-t ^ 2) * Real.exp (-t ^ 2)) := by ring
        _ = (Real.sqrt Real.pi * Real.pi)⁻¹ * Real.exp (-3 * t ^ 2) := by rw [hsq, hexp]; ring
    rw [heq, integral_const_mul]
    have h3 : (∫ t : ℝ, Real.exp (-3 * t ^ 2)) = Real.sqrt (Real.pi / 3) := by
      simpa using integral_gaussian (3 : ℝ)
    rw [h3, Real.sqrt_div Real.pi_pos.le]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi_ne, h3_ne, Real.pi_ne_zero]
  simp_rw [hslice_lhs, hslice_rhs, setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le]
  intro heq
  have hpi3 : Real.pi * (1 / 2) = Real.pi * (Real.pi * Real.sqrt 3)⁻¹ := heq
  have h1 : (1 / 2 : ℝ) = (Real.pi * Real.sqrt 3)⁻¹ := mul_left_cancel₀ Real.pi_ne_zero hpi3
  have h2 : Real.pi * Real.sqrt 3 = 2 := by
    have := congrArg Inv.inv h1
    simpa [inv_inv] using this.symm
  have hlt : 2 < Real.pi * Real.sqrt 3 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith
  linarith

/-- Concrete non-vacuous signed 2D Hermite-Gaussian witness `s(x, y) = x * exp(-(x^2 + y^2))`,
which is genuinely signed (`s > 0` on `{x > 0}`, `s < 0` on `{x < 0}`), integrable over `ℝ × ℝ`,
has finite 2D second moment, and satisfies `HasFiniteSlicedEnergy`. -/
noncomputable def planarSignedGaussian (xy : ℝ × ℝ) : ℝ :=
  xy.1 * Real.exp (-(xy.1 ^ 2 + xy.2 ^ 2))

/-- Closed-form planar Radon transform of `planarSignedGaussian`:
`radon2D planarSignedGaussian θ t = t * cos θ * √π * exp (-t ^ 2)`. -/
theorem radon2D_planarSignedGaussian (θ t : ℝ) :
    radon2D planarSignedGaussian θ t =
      t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2) := by
  rw [radon2D_apply, planarRadonTransform_apply]
  have hpt : ∀ u : ℝ, planarSignedGaussian (planarRadonLinePoint θ t u) =
      Real.exp (-t ^ 2) * ((t * Real.cos θ) * Real.exp (-u ^ 2) -
        Real.sin θ * (u * Real.exp (-u ^ 2))) := by
    intro u
    dsimp only [planarSignedGaussian]
    have hns : (planarRadonLinePoint θ t u).1 ^ 2 + (planarRadonLinePoint θ t u).2 ^ 2 =
        t ^ 2 + u ^ 2 := by
      rw [planarRadonLinePoint_fst, planarRadonLinePoint_snd, planarRadonLinePoint_norm_sq]
    rw [hns, planarRadonLinePoint_fst, neg_add, Real.exp_add]
    ring
  simp_rw [hpt, integral_const_mul]
  have hi1 : Integrable (fun u : ℝ ↦ (t * Real.cos θ) * Real.exp (-u ^ 2)) volume :=
    ((by simpa using integrable_exp_neg_mul_sq zero_lt_one :
      Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume)).const_mul _
  have hi2 : Integrable (fun u : ℝ ↦ Real.sin θ * (u * Real.exp (-u ^ 2))) volume := by
    have hu : Integrable (fun u : ℝ ↦ u * Real.exp (-1 * u ^ 2)) volume := by
      simpa using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    exact (hu.congr (Eventually.of_forall fun u ↦ by simp)).const_mul _
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
  have hg : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hodd : (∫ u : ℝ, u * Real.exp (-u ^ 2)) = 0 := by
    have ho : ∀ u : ℝ, (-u) * Real.exp (-(-u) ^ 2) = -(u * Real.exp (-u ^ 2)) := fun u ↦ by
      simp [neg_mul]
    have h := MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) volume
    simp_rw [ho, integral_neg] at h
    linarith
  rw [hg, hodd, mul_zero, sub_zero]
  ring

/-- `planarSignedGaussian` satisfies `HasFiniteSlicedEnergy` and has strictly positive positive and
negative Radon slice masses whenever `Real.cos θ ≠ 0`. -/
theorem hasFiniteSlicedEnergy_planarSignedGaussian :
    HasFiniteSlicedEnergy planarSignedGaussian ∧
      ∀ θ : ℝ, Real.cos θ ≠ 0 →
        0 < (∫ t : ℝ, posPart (radon2D planarSignedGaussian θ) t) ∧
        0 < (∫ t : ℝ, negPart (radon2D planarSignedGaussian θ) t) := by
  have hint1 : Integrable (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2)) volume := by
    have hr := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 1)
    refine hr.norm.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) volume := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 2)
  have hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (-x ^ 2)) volume := by
    have hr := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 3)
    refine hr.norm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |x ^ (3 : ℝ)| = |x| ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow]
    rw [h1]
    simp
  have hge : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hs_int : Integrable planarSignedGaussian volume := by
    have h_abs : Integrable (fun xy : ℝ × ℝ ↦
        (|xy.1| * Real.exp (-xy.1 ^ 2)) * Real.exp (-xy.2 ^ 2)) volume :=
      hint1.mul_prod hge
    have hc : Continuous planarSignedGaussian := by
      unfold planarSignedGaussian; fun_prop
    refine h_abs.mono hc.aestronglyMeasurable (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [planarSignedGaussian]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le), neg_add, Real.exp_add]
    ring_nf; rfl
  have hs_mom : Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 ^ 2 + xy.2 ^ 2) * |planarSignedGaussian xy|) volume := by
    have ha : Integrable (fun xy : ℝ × ℝ ↦
        (|xy.1| ^ 3 * Real.exp (-xy.1 ^ 2)) * Real.exp (-xy.2 ^ 2)) volume :=
      hint3.mul_prod hge
    have hb : Integrable (fun xy : ℝ × ℝ ↦
        (|xy.1| * Real.exp (-xy.1 ^ 2)) * (xy.2 ^ 2 * Real.exp (-xy.2 ^ 2))) volume :=
      hint1.mul_prod hint2
    refine (ha.add hb).congr (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [planarSignedGaussian]
    rw [Pi.add_apply, abs_mul, abs_of_pos (Real.exp_pos _), neg_add, Real.exp_add]
    have hsq : |xy.1| ^ 3 = xy.1 ^ 2 * |xy.1| := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq_abs]
    rw [hsq]
    ring
  have hsl_mom : Integrable (fun t : ℝ ↦ |t| * t ^ 2 * Real.exp (-t ^ 2)) volume := by
    refine hint3.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, sq_abs]
  have hc_pos : 0 < ∫ t : ℝ, max 0 t * Real.exp (-t ^ 2) := by
    have hint_m : Integrable (fun t : ℝ ↦ max 0 t * Real.exp (-t ^ 2)) volume :=
      hint1.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul hge.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (le_max_left 0 t), abs_of_nonneg (abs_nonneg t),
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (max_le (abs_nonneg t) (le_abs_self t))
            (Real.exp_pos _).le)
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ mul_nonneg (le_max_left 0 t)
      (Real.exp_pos _).le) hint_m]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦ max 0 t * Real.exp (-t ^ 2)) :=
      fun t ht ↦ mul_ne_zero (ne_of_gt (lt_of_lt_of_le ht (le_max_right 0 t))) (Real.exp_pos _).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hconst_E : ∃ E : ℝ, 0 ≤ E ∧ ∀ θ : ℝ,
      slicedSecondMomentEnergy planarSignedGaussian true θ ≤ E ∧
      slicedSecondMomentEnergy planarSignedGaussian false θ ≤ E := by
    let num : ℝ := ∫ t : ℝ, (max 0 t * Real.exp (-t ^ 2)) * t ^ 2
    let den : ℝ := ∫ t : ℝ, max 0 t * Real.exp (-t ^ 2)
    refine ⟨max (num / den) 0, le_max_right _ _, fun θ ↦ ?_⟩
    have hslice_bound : ∀ isPos : Bool,
        slicedSecondMomentEnergy planarSignedGaussian isPos θ ≤ num / den := by
      intro isPos
      rw [slicedSecondMomentEnergy_def]
      let c := (if isPos then 1 else -1) * Real.cos θ * Real.sqrt Real.pi
      have hp_eq : (if isPos then posPart (radon2D planarSignedGaussian θ)
          else negPart (radon2D planarSignedGaussian θ)) =
          fun t : ℝ ↦ if 0 ≤ c then c * (max 0 t * Real.exp (-t ^ 2))
            else (-c) * (max 0 (-t) * Real.exp (-(-t) ^ 2)) := by
        ext t
        have hrad := radon2D_planarSignedGaussian θ t
        have hbase_t : (if isPos then posPart (radon2D planarSignedGaussian θ)
            else negPart (radon2D planarSignedGaussian θ)) t =
            max 0 (c * t * Real.exp (-t ^ 2)) := by
          cases isPos
          · simp only [Bool.false_eq_true, ↓reduceIte, negPart_apply, hrad, c]
            congr 1; ring
          · simp only [↓reduceIte, posPart_apply, hrad, c]
            congr 1; ring
        rw [hbase_t]
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte]
          rcases le_total 0 t with ht | ht
          · rw [max_eq_right (mul_nonneg (mul_nonneg hc ht) (Real.exp_pos _).le), max_eq_right ht]
            ring
          · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hc ht) (Real.exp_pos _).le),
              max_eq_left ht, zero_mul, mul_zero]
        · simp only [hc, ↓reduceIte]
          have hnc : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
          have hrew : c * t * Real.exp (-t ^ 2) = (-c) * (-t) * Real.exp (-(-t) ^ 2) := by
            simp
          rw [hrew]
          rcases le_total 0 (-t) with ht | ht
          · rw [max_eq_right (mul_nonneg (mul_nonneg hnc ht) (Real.exp_pos _).le),
              max_eq_right ht]
            ring
          · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos hnc ht) (Real.exp_pos _).le),
              max_eq_left ht, zero_mul, mul_zero]
      rw [hp_eq]
      by_cases hc0 : c = 0
      · have hz_int : (∫ u : ℝ, if 0 ≤ c then c * (max 0 u * Real.exp (-u ^ 2))
            else (-c) * (max 0 (-u) * Real.exp (-(-u) ^ 2))) ≤ 0 := by
          simp [hc0]
        rw [wassersteinEDist_dirac_zero_sq_eq_zero_of_nonpos hz_int]
        exact div_nonneg (integral_nonneg fun t ↦
          mul_nonneg (mul_nonneg (le_max_left 0 t) (Real.exp_pos _).le) (sq_nonneg t)) hc_pos.le
      · have hp_int : Integrable (fun t : ℝ ↦ max 0 t * Real.exp (-t ^ 2)) volume :=
          hint1.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul hge.aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (le_max_left 0 t), abs_of_nonneg (abs_nonneg t),
                abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right (max_le (abs_nonneg t) (le_abs_self t))
                (Real.exp_pos _).le)
        have hp_mom : Integrable (fun t : ℝ ↦ (max 0 t * Real.exp (-t ^ 2)) * t ^ 2) volume :=
          hsl_mom.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (le_max_left 0 t), abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (sq_nonneg t),
              abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg t) (sq_nonneg t))
                (Real.exp_pos _).le)]
            calc max 0 t * Real.exp (-t ^ 2) * t ^ 2
                = max 0 t * t ^ 2 * Real.exp (-t ^ 2) := by ring
              _ ≤ |t| * t ^ 2 * Real.exp (-t ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (max_le (abs_nonneg t) (le_abs_self t)) (sq_nonneg t)) (Real.exp_pos _).le)
        by_cases hc_pos' : 0 ≤ c
        · have hc_gt : 0 < c := lt_of_le_of_ne hc_pos' (Ne.symm hc0)
          simp only [hc_pos', ↓reduceIte]
          rw [normDensityMeasure_const_mul hc_gt,
            wassersteinEDist_dirac_zero_sq_eq_of_pos (fun t ↦ mul_nonneg (le_max_left 0 t)
              (Real.exp_pos _).le) hp_int hp_mom hc_pos]
        · have hnc_gt : 0 < -c := neg_pos.mpr (lt_of_not_ge hc_pos')
          simp only [hc_pos', ↓reduceIte]
          rw [normDensityMeasure_const_mul hnc_gt]
          have hp_neg_int : Integrable (fun t : ℝ ↦ max 0 (-t) * Real.exp (-(-t) ^ 2)) volume :=
            hp_int.comp_neg
          have hp_neg_mom : Integrable (fun t : ℝ ↦
              (max 0 (-t) * Real.exp (-(-t) ^ 2)) * t ^ 2) volume := by
            refine (hp_mom.comp_neg).congr (Eventually.of_forall fun t ↦ ?_)
            dsimp only [Function.comp_apply]; rw [neg_sq]
          have hp_neg_pos : 0 < ∫ u : ℝ, max 0 (-u) * Real.exp (-(-u) ^ 2) := by
            rw [MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ max 0 u * Real.exp (-u ^ 2))
              volume]
            exact hc_pos
          rw [wassersteinEDist_dirac_zero_sq_eq_of_pos (fun t ↦ mul_nonneg (le_max_left 0 (-t))
              (Real.exp_pos _).le) hp_neg_int hp_neg_mom hp_neg_pos]
          have hnum_eq : (∫ t : ℝ, (max 0 (-t) * Real.exp (-(-t) ^ 2)) * t ^ 2) = num := by
            have hneg := MeasureTheory.integral_neg_eq_self
              (fun t : ℝ ↦ (max 0 t * Real.exp (-t ^ 2)) * t ^ 2) volume
            simpa only [neg_sq] using hneg
          rw [hnum_eq, MeasureTheory.integral_neg_eq_self
            (fun u : ℝ ↦ max 0 u * Real.exp (-u ^ 2)) volume]
    exact ⟨(hslice_bound true).trans (le_max_left _ _),
      (hslice_bound false).trans (le_max_left _ _)⟩
  rcases hconst_E with ⟨E, _, hE⟩
  refine ⟨⟨hs_int, hs_mom, ?_, ?_⟩, ?_⟩
  · have haesm : AEStronglyMeasurable (slicedSecondMomentEnergy planarSignedGaussian true)
        angleMeasure := by
      have hm := aestronglyMeasurable_slicedWasserstein_sq hs_int hs_mom (integrable_zero _ _ _)
        (by simp) true
      refine hm.congr (ae_of_all _ fun θ ↦ ?_)
      have hrad0 : radon2D 0 θ = 0 := funext fun _ ↦ planarRadonTransform_zero _ _
      change (TauCeti.wassersteinEDist 2
        (normDensityMeasure
          (if true then posPart (radon2D planarSignedGaussian θ)
          else negPart (radon2D planarSignedGaussian θ)))
        (normDensityMeasure (if true then posPart (radon2D 0 θ) else negPart (radon2D 0 θ)))
        ).toReal ^ 2 = slicedSecondMomentEnergy planarSignedGaussian true θ
      rw [slicedSecondMomentEnergy_def]
      simp [hrad0, posPart_zero, normDensityMeasure_zero]
    refine (integrable_const E).mono' haesm (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hE θ).1
  · have haesm : AEStronglyMeasurable (slicedSecondMomentEnergy planarSignedGaussian false)
        angleMeasure := by
      have hm := aestronglyMeasurable_slicedWasserstein_sq hs_int hs_mom (integrable_zero _ _ _)
        (by simp) false
      refine hm.congr (ae_of_all _ fun θ ↦ ?_)
      have hrad0 : radon2D 0 θ = 0 := funext fun _ ↦ planarRadonTransform_zero _ _
      change (TauCeti.wassersteinEDist 2
        (normDensityMeasure
          (if false then posPart (radon2D planarSignedGaussian θ)
          else negPart (radon2D planarSignedGaussian θ)))
        (normDensityMeasure (if false then posPart (radon2D 0 θ) else negPart (radon2D 0 θ)))
        ).toReal ^ 2 = slicedSecondMomentEnergy planarSignedGaussian false θ
      rw [slicedSecondMomentEnergy_def]
      simp [hrad0, negPart_zero, normDensityMeasure_zero]
    refine (integrable_const E).mono' haesm (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hE θ).2
  · intro θ hcos
    have hint_sl := integrable_radon2D hs_int θ
    have hpos_nn : ∀ t, 0 ≤ posPart (radon2D planarSignedGaussian θ) t := posPart_nonneg _
    have hneg_nn : ∀ t, 0 ≤ negPart (radon2D planarSignedGaussian θ) t := negPart_nonneg _
    refine ⟨?_, ?_⟩
    · rw [integral_pos_iff_support_of_nonneg hpos_nn (integrable_posPart hint_sl)]
      rcases lt_or_gt_of_ne hcos with hc | hc
      · have hsub : Set.Iio (0 : ℝ) ⊆
            Function.support (posPart (radon2D planarSignedGaussian θ)) := fun t ht ↦ by
          rw [Function.mem_support, posPart_apply, radon2D_planarSignedGaussian]
          have hval : 0 < t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2) :=
            mul_pos (mul_pos (mul_pos_of_neg_of_neg ht hc) (Real.sqrt_pos.mpr Real.pi_pos))
              (Real.exp_pos _)
          rw [max_eq_right hval.le]
          exact hval.ne'
        exact lt_of_lt_of_le (by simp) (measure_mono hsub)
      · have hsub : Set.Ioi (0 : ℝ) ⊆
            Function.support (posPart (radon2D planarSignedGaussian θ)) := fun t ht ↦ by
          rw [Function.mem_support, posPart_apply, radon2D_planarSignedGaussian]
          have hval : 0 < t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2) :=
            mul_pos (mul_pos (mul_pos ht hc) (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
          rw [max_eq_right hval.le]
          exact hval.ne'
        exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    · rw [integral_pos_iff_support_of_nonneg hneg_nn (integrable_negPart hint_sl)]
      rcases lt_or_gt_of_ne hcos with hc | hc
      · have hsub : Set.Ioi (0 : ℝ) ⊆
            Function.support (negPart (radon2D planarSignedGaussian θ)) := fun t ht ↦ by
          rw [Function.mem_support, negPart_apply, radon2D_planarSignedGaussian]
          have hneg_val : t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht hc)
              (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
          have hval : 0 < -(t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2)) :=
            neg_pos.mpr hneg_val
          rw [max_eq_right hval.le]
          exact hval.ne'
        exact lt_of_lt_of_le (by simp) (measure_mono hsub)
      · have hsub : Set.Iio (0 : ℝ) ⊆
            Function.support (negPart (radon2D planarSignedGaussian θ)) := fun t ht ↦ by
          rw [Function.mem_support, negPart_apply, radon2D_planarSignedGaussian]
          have hneg_val : t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht hc)
              (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
          have hval : 0 < -(t * Real.cos θ * Real.sqrt Real.pi * Real.exp (-t ^ 2)) :=
            neg_pos.mpr hneg_val
          rw [max_eq_right hval.le]
          exact hval.ne'
        exact lt_of_lt_of_le (by simp) (measure_mono hsub)

end SlicedEnergyWitnesses

end Papers.arxiv_2307_15339
