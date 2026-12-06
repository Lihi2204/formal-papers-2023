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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2307_15339.Rscdt
public import Papers.arxiv_2307_15339.SignedWasserstein

import PaperLib.Analysis.RadonTransform.RigidLine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# RSCDT Hilbert Space Embedding and Sliced Finite-Energy Regularity

This module constructs the target Hilbert space `(L²(μ_{r̃}) × L²([0, π]))²` for the 2D RSCDT
isometric embedding of `arXiv:2307.15339v1` (Section 3.2, Proposition 3.7)
and proves `MemLp 2` membership for all four RSCDT channels under standard Lean axioms:

1. **Measures & Hilbert space**: `angleMeasure`, `radonStripMeasure`, `radonRefMeasure`,
   `lintegral_radonRefMeasure_eq`, `RscdtChannelHilbert`, `RscdtHilbert`, `toAngleLp`,
   `toRadonRefLp`, and `toRscdtHilbert`.
2. **Joint measurability & slicewise second moments**: `integrable_abs_radon2D_mul_sq` and
   joint `AEStronglyMeasurable` regularity of `(θ, t) ↦ cdt1D ((radon2D s θ)±) (radon2D r θ) t`
   on `radonRefMeasure r`.
3. **Finite sliced energy & `L²` membership**: `slicedSecondMomentEnergy`,
   `HasFiniteSlicedEnergy`, `memLp_angle_posNorm`, `memLp_angle_negNorm`, `memLp_radonRef_posCdt`,
   and `memLp_radonRef_negCdt`.

## Main declarations

- `Papers.«arxiv-2307.15339».angleMeasure`, `Papers.«arxiv-2307.15339».radonStripMeasure`,
  `Papers.«arxiv-2307.15339».radonRefMeasure`,
  `Papers.«arxiv-2307.15339».lintegral_radonRefMeasure_eq`
- `Papers.«arxiv-2307.15339».RscdtChannelHilbert`, `Papers.«arxiv-2307.15339».RscdtHilbert`,
  `Papers.«arxiv-2307.15339».toAngleLp`, `Papers.«arxiv-2307.15339».toRadonRefLp`,
  `Papers.«arxiv-2307.15339».toRscdtHilbert`
- `Papers.«arxiv-2307.15339».slicedSecondMomentEnergy`,
  `Papers.«arxiv-2307.15339».HasFiniteSlicedEnergy`,
  `Papers.«arxiv-2307.15339».memLp_radonRef_posCdt`,
  `Papers.«arxiv-2307.15339».memLp_radonRef_negCdt`

## Source correspondence

- `arXiv:2307.15339v1`, Section 3 (`main.tex:753–761`, Proposition 3.7).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_15339

section RscdtHilbertSpace

/-- Angle measure `volume.restrict [0, π]` on `[0, π]`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev angleMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) Real.pi)

/-- Product measure `(volume.restrict [0, π]).prod volume` on `[0, π] × ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev radonStripMeasure : Measure (ℝ × ℝ) := angleMeasure.prod volume

/-- Reference-weighted sinogram measure on `[0, π] × ℝ`, given slicewise by
`normDensityMeasure (radon2D r θ)` integrated over `θ ∈ [0, π]`. -/
@[nolint defsWithUnderscore]
noncomputable def radonRefMeasure (r : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  radonStripMeasure.withDensity
    (fun p ↦ ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u))

/-- Definitional unfolding of `radonRefMeasure`. -/
theorem radonRefMeasure_def (r : ℝ × ℝ → ℝ) :
    radonRefMeasure r = radonStripMeasure.withDensity
      (fun p ↦ ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u)) := by rfl

/-- Single-sign RSCDT Hilbert component `(L²(radonRefMeasure r) × L²(angleMeasure))` with `ℓ²`
product norm (`main.tex:755`). -/
@[nolint defsWithUnderscore]
abbrev RscdtChannelHilbert (r : ℝ × ℝ → ℝ) :=
  WithLp 2 (Lp ℝ 2 (radonRefMeasure r) × Lp ℝ 2 angleMeasure)

/-- Target Hilbert space `(L²(radonRefMeasure r) × L²(angleMeasure))²` for the 2D RSCDT
isometric embedding (eq. (3.7), `main.tex:755–761`). -/
@[nolint defsWithUnderscore]
abbrev RscdtHilbert (r : ℝ × ℝ → ℝ) :=
  WithLp 2 (RscdtChannelHilbert r × RscdtChannelHilbert r)

private lemma aestronglyMeasurable_angle_posNorm (s : ℝ × ℝ → ℝ)
    (hs : AEStronglyMeasurable s volume) :
    AEStronglyMeasurable (fun θ : ℝ ↦ ∫ t : ℝ, posPart (radon2D s θ) t) angleMeasure := by
  have hjoint := aestronglyMeasurable_radon2D hs
  have hpos : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ posPart (radon2D s p.1) p.2)
      radonStripMeasure := by
    simp_rw [posPart_apply]
    exact (continuous_const.max continuous_id).comp_aestronglyMeasurable hjoint
  exact hpos.integral_prod_right'

private lemma aestronglyMeasurable_angle_negNorm (s : ℝ × ℝ → ℝ)
    (hs : AEStronglyMeasurable s volume) :
    AEStronglyMeasurable (fun θ : ℝ ↦ ∫ t : ℝ, negPart (radon2D s θ) t) angleMeasure := by
  have hjoint := aestronglyMeasurable_radon2D hs
  have hneg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ negPart (radon2D s p.1) p.2)
      radonStripMeasure := by
    simp_rw [negPart_apply]
    exact (continuous_const.max continuous_neg).comp_aestronglyMeasurable hjoint
  exact hneg.integral_prod_right'

/-- `MemLp 2 angleMeasure` for the slicewise Jordan `L¹` mass `θ ↦ ‖(radon2D s θ)⁺‖₁`, since it
is uniformly bounded on `[0, π]` by `∫ |s|`. -/
theorem memLp_angle_posNorm {s : ℝ × ℝ → ℝ} (hs : Integrable s volume) :
    MemLp (fun θ : ℝ ↦ ∫ t : ℝ, posPart (radon2D s θ) t) 2 angleMeasure := by
  have haesm := aestronglyMeasurable_angle_posNorm s hs.aestronglyMeasurable
  have hbound : ∀ θ : ℝ, ‖∫ t : ℝ, posPart (radon2D s θ) t‖ ≤ ∫ xy : ℝ × ℝ, |s xy| := by
    intro θ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_posPart_nonneg _)]
    calc (∫ t : ℝ, posPart (radon2D s θ) t)
        ≤ ∫ t : ℝ, radon2D (fun xy ↦ |s xy|) θ t := by
          refine integral_mono (integrable_posPart (integrable_radon2D hs θ))
            (integrable_radon2D hs.abs θ) fun t ↦ ?_
          refine (posPart_le_abs _ _).trans ?_
          rw [radon2D_apply, planarRadonTransform_apply, radon2D_apply, planarRadonTransform_apply]
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u : ℝ ↦ s (planarRadonLinePoint θ t u))
      _ = ∫ xy : ℝ × ℝ, |s xy| := radon2D_integral_eq hs.abs θ
  exact MemLp.of_bound haesm (∫ xy : ℝ × ℝ, |s xy|) (ae_of_all _ hbound)

/-- `MemLp 2 angleMeasure` for `θ ↦ ‖(radon2D s θ)⁻‖₁`. -/
theorem memLp_angle_negNorm {s : ℝ × ℝ → ℝ} (hs : Integrable s volume) :
    MemLp (fun θ : ℝ ↦ ∫ t : ℝ, negPart (radon2D s θ) t) 2 angleMeasure := by
  have haesm := aestronglyMeasurable_angle_negNorm s hs.aestronglyMeasurable
  have hbound : ∀ θ : ℝ, ‖∫ t : ℝ, negPart (radon2D s θ) t‖ ≤ ∫ xy : ℝ × ℝ, |s xy| := by
    intro θ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_negPart_nonneg _)]
    calc (∫ t : ℝ, negPart (radon2D s θ) t)
        ≤ ∫ t : ℝ, radon2D (fun xy ↦ |s xy|) θ t := by
          refine integral_mono (integrable_negPart (integrable_radon2D hs θ))
            (integrable_radon2D hs.abs θ) fun t ↦ ?_
          refine (negPart_le_abs _ _).trans ?_
          rw [radon2D_apply, planarRadonTransform_apply, radon2D_apply, planarRadonTransform_apply]
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u : ℝ ↦ s (planarRadonLinePoint θ t u))
      _ = ∫ xy : ℝ × ℝ, |s xy| := radon2D_integral_eq hs.abs θ
  exact MemLp.of_bound haesm (∫ xy : ℝ × ℝ, |s xy|) (ae_of_all _ hbound)

/-- Canonical `L²(angleMeasure)` element for `f : ℝ → ℝ` (defaulting to `0` if outside `MemLp`). -/
@[nolint defsWithUnderscore]
noncomputable def toAngleLp (f : ℝ → ℝ) : Lp ℝ 2 angleMeasure := by
  classical
  exact if h : MemLp f 2 angleMeasure then h.toLp f else 0

/-- When `f ∈ L²(angleMeasure)`, `toAngleLp f` equals `h.toLp f`. -/
theorem toAngleLp_eq_toLp {f : ℝ → ℝ} (h : MemLp f 2 angleMeasure) :
    toAngleLp f = h.toLp f := by
  unfold toAngleLp
  classical
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- When `¬ MemLp f 2 angleMeasure`, `toAngleLp f` equals `0`. -/
theorem toAngleLp_eq_zero_of_not_memLp {f : ℝ → ℝ} (h : ¬ MemLp f 2 angleMeasure) :
    toAngleLp f = 0 := by
  unfold toAngleLp
  classical
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Canonical `L²(radonRefMeasure r)` element for `f : ℝ × ℝ → ℝ` (defaulting to `0` if outside
`MemLp`). -/
@[nolint defsWithUnderscore]
noncomputable def toRadonRefLp (r : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    Lp ℝ 2 (radonRefMeasure r) := by
  classical
  exact if h : MemLp f 2 (radonRefMeasure r) then h.toLp f else 0

/-- When `f ∈ L²(radonRefMeasure r)`, `toRadonRefLp r f` equals `h.toLp f`. -/
theorem toRadonRefLp_eq_toLp {r : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : MemLp f 2 (radonRefMeasure r)) :
    toRadonRefLp r f = h.toLp f := by
  unfold toRadonRefLp
  classical
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- When `¬ MemLp f 2 (radonRefMeasure r)`, `toRadonRefLp r f` equals `0`. -/
theorem toRadonRefLp_eq_zero_of_not_memLp {r : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : ¬ MemLp f 2 (radonRefMeasure r)) :
    toRadonRefLp r f = 0 := by
  unfold toRadonRefLp
  classical
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Hilbert embedding `toRscdtHilbert r s : RscdtHilbert r` representing `((s⁺)⋆, ‖s⁺‖₁,
(s⁻)⋆, ‖s⁻‖₁)` inside `(L²(radonRefMeasure r) × L²(angleMeasure))²`. -/
@[nolint defsWithUnderscore]
noncomputable def toRscdtHilbert (r s : ℝ × ℝ → ℝ) : RscdtHilbert r :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (toRadonRefLp r (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s p.1)) (radon2D r p.1) p.2),
       toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s θ) u)),
     WithLp.toLp 2
      (toRadonRefLp r (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s p.1)) (radon2D r p.1) p.2),
       toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s θ) u)))

/-- Definitional unfolding of `toRscdtHilbert`. -/
theorem toRscdtHilbert_def (r s : ℝ × ℝ → ℝ) :
    toRscdtHilbert r s =
      WithLp.toLp 2
        (WithLp.toLp 2
          (toRadonRefLp r (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s p.1)) (radon2D r p.1) p.2),
           toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s θ) u)),
         WithLp.toLp 2
          (toRadonRefLp r (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s p.1)) (radon2D r p.1) p.2),
           toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s θ) u))) := by rfl

/-- Tonelli/Fubini bridge: integrating a nonnegative measurable function `F : ℝ × ℝ → ℝ≥0∞` against
`radonRefMeasure r` equals integrating slicewise against `normDensityMeasure (radon2D r θ)` over
`θ ∈ [0, π]`. -/
theorem lintegral_radonRefMeasure_eq {r : ℝ × ℝ → ℝ}
    (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : AEMeasurable F (radonRefMeasure r)) :
    (∫⁻ p, F p ∂(radonRefMeasure r)) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
        ∫⁻ t : ℝ, F (θ, t) ∂(normDensityMeasure (radon2D r θ)) := by
  let d : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u)
  have hr_aesm := aestronglyMeasurable_radon2D hr_int.aestronglyMeasurable
  have hmass : ∀ θ : ℝ, (∫ u : ℝ, radon2D r θ u) = ∫ xy : ℝ × ℝ, r xy := fun θ ↦
    radon2D_integral_eq hr_int θ
  have hd_meas : AEMeasurable d radonStripMeasure := by
    have hd_eq : d = fun p : ℝ × ℝ ↦
        ENNReal.ofReal (radon2D r p.1 p.2 / ∫ xy : ℝ × ℝ, r xy) := by
      ext p
      dsimp only [d]
      rw [hmass p.1]
    rw [hd_eq]
    exact (hr_aesm.aemeasurable.div_const _).ennreal_ofReal
  let G : ℝ × ℝ → ℝ≥0∞ := hF.mk F
  have hG_meas : Measurable G := hF.measurable_mk
  have hFG_ae : F =ᵐ[radonRefMeasure r] G := hF.ae_eq_mk
  have hFG_strip : ∀ᵐ p : ℝ × ℝ ∂radonStripMeasure, d p ≠ 0 → F p = G p :=
    (ae_withDensity_iff' hd_meas).mp hFG_ae
  have hFG_slice : ∀ᵐ θ ∂angleMeasure,
      (fun t : ℝ ↦ F (θ, t)) =ᵐ[normDensityMeasure (radon2D r θ)] fun t : ℝ ↦ G (θ, t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hFG_strip] with θ hθ
    rw [normDensityMeasure_of_pos (by rw [hmass θ]; exact hr_pos)]
    exact (ae_withDensity_iff' ((integrable_radon2D hr_int θ).aemeasurable.div_const _
      |>.ennreal_ofReal)).mpr hθ
  have hL : (∫⁻ p, F p ∂(radonRefMeasure r)) = ∫⁻ p, G p ∂(radonRefMeasure r) :=
    lintegral_congr_ae hFG_ae
  have hR : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
        ∫⁻ t : ℝ, F (θ, t) ∂(normDensityMeasure (radon2D r θ))) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
        ∫⁻ t : ℝ, G (θ, t) ∂(normDensityMeasure (radon2D r θ)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hFG_slice] with θ hθ
    exact lintegral_congr_ae hθ
  rw [hL, hR]
  change (∫⁻ p, G p ∂(radonStripMeasure.withDensity d)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd_meas hG_meas.aemeasurable]
  have hprod : (∫⁻ p, (d * G) p ∂radonStripMeasure) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ t : ℝ, d (θ, t) * G (θ, t) := by
    simpa only [Pi.mul_apply] using lintegral_prod (fun p : ℝ × ℝ ↦ d p * G p)
      (hd_meas.mul hG_meas.aemeasurable)
  rw [hprod]
  refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
    rw [hmass θ]
    exact hr_pos
  have hG_slice : AEMeasurable (fun t : ℝ ↦ G (θ, t)) volume :=
    (hG_meas.comp measurable_prodMk_left).aemeasurable
  have hd_slice : AEMeasurable (fun t : ℝ ↦ d (θ, t)) volume := by
    change AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (radon2D r θ t / ∫ u : ℝ, radon2D r θ u))
      volume
    exact ((integrable_radon2D hr_int θ).aemeasurable.div_const _).ennreal_ofReal
  change (∫⁻ t : ℝ, d (θ, t) * G (θ, t)) =
    ∫⁻ t : ℝ, G (θ, t) ∂(normDensityMeasure (radon2D r θ))
  rw [normDensityMeasure_of_pos hr_sl_pos,
    lintegral_withDensity_eq_lintegral_mul₀ hd_slice hG_slice]
  rfl

/-- Uniform slicewise second-moment bound from 2D `L¹` + 2D second moment:
for every `θ ∈ ℝ`, `|radon2D s θ t| * t^2` is integrable and satisfies
`∫ t, |radon2D s θ t| * t^2 ≤ ∫ (x, y), (x^2 + y^2) * |s (x, y)|`. -/
theorem integrable_abs_radon2D_mul_sq {s : ℝ × ℝ → ℝ} (hs : Integrable s volume)
    (hs_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|) volume)
    (θ : ℝ) :
    Integrable (fun t : ℝ ↦ |radon2D s θ t| * t ^ 2) volume ∧
      (∫ t : ℝ, |radon2D s θ t| * t ^ 2) ≤
        ∫ xy : ℝ × ℝ, (xy.1 ^ 2 + xy.2 ^ 2) * |s xy| := by
  have habs_int : Integrable (fun xy : ℝ × ℝ ↦ |s xy|) volume := hs.abs
  have hle_pt : ∀ t : ℝ, |radon2D s θ t| ≤ radon2D (fun xy ↦ |s xy|) θ t := fun t ↦ by
    rw [radon2D_apply, planarRadonTransform_apply, radon2D_apply, planarRadonTransform_apply]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun u : ℝ ↦ s (planarRadonLinePoint θ t u))
  have hxy_le : ∀ xy : ℝ × ℝ,
      (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * |s xy| ≤
        (xy.1 ^ 2 + xy.2 ^ 2) * |s xy| := by
    intro xy
    have hid : (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 +
        (xy.1 * Real.sin θ - xy.2 * Real.cos θ) ^ 2 = xy.1 ^ 2 + xy.2 ^ 2 := by
      linear_combination (xy.1 ^ 2 + xy.2 ^ 2) * Real.cos_sq_add_sin_sq θ
    have hsq : (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 ≤ xy.1 ^ 2 + xy.2 ^ 2 := by
      nlinarith [sq_nonneg (xy.1 * Real.sin θ - xy.2 * Real.cos θ)]
    exact mul_le_mul_of_nonneg_right hsq (abs_nonneg (s xy))
  have hxy_int : Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * |s xy|) volume := by
    refine hs_mom.mono
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul habs_int.aestronglyMeasurable)
      (Eventually.of_forall fun xy ↦ ?_)
    have hnn1 : 0 ≤ (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * |s xy| :=
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hnn2 : 0 ≤ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy| :=
      mul_nonneg (add_nonneg (sq_nonneg xy.1) (sq_nonneg xy.2)) (abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    exact hxy_le xy
  have hF_eucl : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ((|s (planarEuclideanEquiv.symm v)| : ℝ) : ℂ) *
        ((fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) (inner ℝ v (planarEuclideanEquiv (planarUnitNormal θ)))))
      volume := by
    have hcomp : Integrable (fun xy : ℝ × ℝ ↦
        ((|s xy| : ℝ) : ℂ) * (((xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 : ℝ) : ℂ)) volume := by
      have hc1 : AEStronglyMeasurable (fun xy : ℝ × ℝ ↦ ((|s xy| : ℝ) : ℂ)) volume :=
        (Complex.ofRealCLM.integrable_comp habs_int).aestronglyMeasurable
      have hc2 : Continuous (fun xy : ℝ × ℝ ↦
          (((xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 : ℝ) : ℂ)) := by fun_prop
      refine hxy_int.mono (hc1.mul hc2.aestronglyMeasurable) (Eventually.of_forall fun xy ↦ ?_)
      have hnn : 0 ≤ (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * |s xy| :=
        mul_nonneg (sq_nonneg _) (abs_nonneg _)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_sq, abs_abs, abs_of_nonneg hnn, mul_comm]
    refine (measurePreserving_planarEuclideanEquiv.integrable_comp_emb
      planarEuclideanEquiv.toHomeomorph.measurableEmbedding).mp ?_
    refine hcomp.congr (Eventually.of_forall fun xy ↦ ?_)
    simp only [Function.comp_apply, planarEuclideanEquiv.symm_apply_apply,
      inner_planarEuclideanEquiv_pair, planarUnitNormal_fst, planarUnitNormal_snd]
  have hrad_int : Integrable (fun t : ℝ ↦ t ^ 2 * radon2D (fun xy ↦ |s xy|) θ t) volume := by
    have hcomplex := integrable_radonTransform_mul
      (planarEuclideanEquiv (planarUnitNormal θ))
      (norm_planarEuclideanEquiv_planarUnitNormal θ) (g := fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) hF_eucl
    have hre := Complex.reCLM.integrable_comp hcomplex
    refine hre.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    have hrt : radonTransform (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((|s (planarEuclideanEquiv.symm x)| : ℝ) : ℂ))
        (planarEuclideanEquiv (planarUnitNormal θ)) t =
        ((radon2D (fun xy ↦ |s xy|) θ t : ℝ) : ℂ) := by
      rw [radon2D_apply]
      exact radonTransform_comp_planarEuclideanEquiv_symm (fun xy ↦ |s xy|) θ t
    rw [hrt, ← Complex.ofReal_mul]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
    ring
  have hbound_int : Integrable (fun t : ℝ ↦ |radon2D s θ t| * t ^ 2) volume := by
    refine hrad_int.mono
      ((integrable_radon2D hs θ).aestronglyMeasurable.norm.mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun t ↦ ?_)
    have hnn : 0 ≤ radon2D (fun xy ↦ |s xy|) θ t :=
      radon2D_nonneg (fun xy ↦ abs_nonneg (s xy)) θ t
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg t)),
      abs_of_nonneg (mul_nonneg (sq_nonneg t) hnn), mul_comm (t ^ 2)]
    exact mul_le_mul_of_nonneg_right (hle_pt t) (sq_nonneg t)
  refine ⟨hbound_int, ?_⟩
  have habs_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |(|s xy|)|) volume := by
    simpa only [abs_abs] using hs_mom
  calc (∫ t : ℝ, |radon2D s θ t| * t ^ 2)
      ≤ ∫ t : ℝ, t ^ 2 * radon2D (fun xy ↦ |s xy|) θ t := by
        refine integral_mono hbound_int hrad_int fun t ↦ ?_
        rw [mul_comm (t ^ 2)]
        exact mul_le_mul_of_nonneg_right (hle_pt t) (sq_nonneg t)
    _ = ∫ xy : ℝ × ℝ, (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * |s xy| :=
        integral_sq_mul_radon2D habs_int habs_mom θ
    _ ≤ ∫ xy : ℝ × ℝ, (xy.1 ^ 2 + xy.2 ^ 2) * |s xy| :=
        integral_mono hxy_int hs_mom hxy_le

private lemma density_ae_eq_radon2D {r : ℝ × ℝ → ℝ} (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy) :
    ∃ rf : ℝ × ℝ → ℝ, Measurable rf ∧ (∀ p, 0 ≤ rf p) ∧
      (∀ θ : ℝ, Integrable (fun u : ℝ ↦ rf (θ, u)) volume ∧ 0 < ∫ u : ℝ, rf (θ, u)) ∧
      (rf =ᵐ[radonStripMeasure] fun p : ℝ × ℝ ↦ radon2D r p.1 p.2) := by
  classical
  have hr_aesm := aestronglyMeasurable_radon2D hr_int.aestronglyMeasurable
  let g0 : ℝ × ℝ → ℝ := hr_aesm.aemeasurable.mk _
  have hg0_meas : Measurable g0 := hr_aesm.aemeasurable.measurable_mk
  have hg0_ae : (fun p : ℝ × ℝ ↦ radon2D r p.1 p.2) =ᵐ[radonStripMeasure] g0 :=
    hr_aesm.aemeasurable.ae_eq_mk
  have hg0_ae_slice : ∀ᵐ θ ∂angleMeasure,
      (fun t : ℝ ↦ g0 (θ, t)) =ᵐ[volume] fun t : ℝ ↦ radon2D r θ t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg0_ae] with θ hθ
    exact hθ.mono fun t ht ↦ ht.symm
  let g1 : ℝ × ℝ → ℝ := fun p ↦ max 0 (g0 p)
  have hg1_meas : Measurable g1 := measurable_const.max hg0_meas
  let I : ℝ → ℝ := fun θ ↦ ∫ u : ℝ, g1 (θ, u)
  have hI_meas : Measurable I := hg1_meas.stronglyMeasurable.integral_prod_right'.measurable
  let S_good : Set ℝ := {θ : ℝ | Integrable (fun u ↦ g1 (θ, u)) volume ∧ 0 < I θ}
  have hgood_set : MeasurableSet S_good :=
    (measurableSet_integrable (f := fun θ u ↦ g1 (θ, u)) hg1_meas.stronglyMeasurable).inter
      (hI_meas measurableSet_Ioi)
  have hgood_ae : ∀ᵐ θ ∂angleMeasure, θ ∈ S_good := by
    filter_upwards [hg0_ae_slice] with θ hθ
    have h_eq : (fun u ↦ g1 (θ, u)) =ᵐ[volume] fun u ↦ radon2D r θ u := by
      filter_upwards [hθ] with u hu
      dsimp only [g1]
      rw [hu, max_eq_right (radon2D_nonneg hr_nonneg θ u)]
    refine ⟨(integrable_radon2D hr_int θ).congr h_eq.symm, ?_⟩
    dsimp only [I]
    rw [integral_congr_ae h_eq, radon2D_integral_eq hr_int θ]
    exact hr_pos
  let base : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2)
  have hbase_meas : Measurable base := by fun_prop
  have hbase_int : Integrable base volume := by
    simpa [base] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hbase_pos : ∀ t, 0 < base t := fun t ↦ Real.exp_pos _
  have hbase_int_pos : 0 < ∫ u : ℝ, base u :=
    integral_pos_of_pos_of_integrable hbase_pos hbase_int
  let rf : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ S_good then g1 p else base p.2
  have hrf_meas : Measurable rf :=
    Measurable.ite (measurable_fst hgood_set) hg1_meas (hbase_meas.comp measurable_snd)
  refine ⟨rf, hrf_meas, ?_, ?_, ?_⟩
  · intro p
    dsimp only [rf]
    split_ifs
    · exact le_max_left 0 (g0 p)
    · exact (hbase_pos p.2).le
  · intro θ
    by_cases hθ : θ ∈ S_good
    · have hfn : (fun u ↦ rf (θ, u)) = fun u ↦ g1 (θ, u) := funext fun u ↦ by
        simp only [rf, hθ, ↓reduceIte]
      change Integrable (fun u ↦ rf (θ, u)) volume ∧ 0 < ∫ u : ℝ, rf (θ, u)
      rw [hfn]
      exact hθ
    · have hfn : (fun u ↦ rf (θ, u)) = base := funext fun u ↦ by
        simp only [rf, hθ, ↓reduceIte]
      change Integrable (fun u ↦ rf (θ, u)) volume ∧ 0 < ∫ u : ℝ, rf (θ, u)
      rw [hfn]
      exact ⟨hbase_int, hbase_int_pos⟩
  · have hgood_prod : ∀ᵐ p : ℝ × ℝ ∂radonStripMeasure, p.1 ∈ S_good :=
      Measure.quasiMeasurePreserving_fst.ae hgood_ae
    filter_upwards [hg0_ae, hgood_prod] with p hp hgp
    simp only [rf, g1, hgp, ↓reduceIte, ← hp, max_eq_right (radon2D_nonneg hr_nonneg p.1 p.2)]

private lemma slicePart_ae_eq_radon2D {s : ℝ × ℝ → ℝ} (hs_int : Integrable s volume)
    (isPos : Bool) :
    ∃ sf : ℝ × ℝ → ℝ, Measurable sf ∧ (∀ p, 0 ≤ sf p) ∧
      (∀ θ : ℝ, Integrable (fun u : ℝ ↦ sf (θ, u)) volume) ∧
      (∀ᵐ θ ∂angleMeasure, (fun u : ℝ ↦ sf (θ, u)) =ᵐ[volume]
        fun u : ℝ ↦ if isPos then posPart (radon2D s θ) u else negPart (radon2D s θ) u) := by
  classical
  have hs_aesm := aestronglyMeasurable_radon2D hs_int.aestronglyMeasurable
  let g0 : ℝ × ℝ → ℝ := hs_aesm.aemeasurable.mk _
  have hg0_meas : Measurable g0 := hs_aesm.aemeasurable.measurable_mk
  have hg0_ae : (fun p : ℝ × ℝ ↦ radon2D s p.1 p.2) =ᵐ[radonStripMeasure] g0 :=
    hs_aesm.aemeasurable.ae_eq_mk
  let gpart : ℝ × ℝ → ℝ := fun p ↦ if isPos then max 0 (g0 p) else max 0 (-g0 p)
  have hgpart_meas : Measurable gpart := by
    cases isPos
    · exact measurable_const.max hg0_meas.neg
    · exact measurable_const.max hg0_meas
  let S_s : Set ℝ := {θ : ℝ | Integrable (fun u ↦ gpart (θ, u)) volume}
  have hgood_s_set : MeasurableSet S_s :=
    measurableSet_integrable (f := fun θ u ↦ gpart (θ, u)) hgpart_meas.stronglyMeasurable
  have hgood_s_ae : ∀ᵐ θ ∂angleMeasure, θ ∈ S_s := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg0_ae] with θ hθ
    have h_eq : (fun u ↦ gpart (θ, u)) =ᵐ[volume]
        fun u ↦ if isPos then posPart (radon2D s θ) u else negPart (radon2D s θ) u := by
      filter_upwards [hθ] with u hu
      cases isPos <;> simp only [gpart, posPart_apply, negPart_apply, Bool.false_eq_true,
        ↓reduceIte, hu]
    have hpart_int : Integrable
        (fun u ↦ if isPos then posPart (radon2D s θ) u else negPart (radon2D s θ) u) volume := by
      cases isPos
      · simpa only [Bool.false_eq_true, ↓reduceIte] using
          integrable_negPart (integrable_radon2D hs_int θ)
      · simpa only [↓reduceIte] using integrable_posPart (integrable_radon2D hs_int θ)
    exact hpart_int.congr h_eq.symm
  let sf : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ S_s then gpart p else 0
  refine ⟨sf, Measurable.ite (measurable_fst hgood_s_set) hgpart_meas measurable_const, ?_, ?_, ?_⟩
  · intro p
    dsimp only [sf]
    split_ifs
    · cases isPos <;> exact le_max_left 0 _
    · exact le_rfl
  · intro θ
    by_cases hθ : θ ∈ S_s
    · have hfn : (fun u ↦ sf (θ, u)) = fun u ↦ gpart (θ, u) := funext fun u ↦ by
        simp only [sf, hθ, ↓reduceIte]
      rw [hfn]
      exact hθ
    · have hfn : (fun u ↦ sf (θ, u)) = (0 : ℝ → ℝ) := funext fun u ↦ by
        simp only [sf, hθ, ↓reduceIte, Pi.zero_apply]
      rw [hfn]
      exact integrable_zero _ _ _
  · filter_upwards [Measure.ae_ae_of_ae_prod hg0_ae, hgood_s_ae] with θ hθ hgood
    filter_upwards [hθ] with u hu
    simp only [sf, hgood, ↓reduceIte]
    cases isPos <;> simp only [gpart, posPart_apply, negPart_apply, Bool.false_eq_true,
      ↓reduceIte, hu]

private lemma measurable_normDensityMeasure_family {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) :
    Measurable (fun θ : ℝ ↦ normDensityMeasure (fun u ↦ f (θ, u))) := by
  classical
  rw [Measure.measurable_measure]
  intro A hA
  let I : ℝ → ℝ := fun θ ↦ ∫ u : ℝ, f (θ, u)
  have hI_meas : Measurable I := hf_meas.stronglyMeasurable.integral_prod_right'.measurable
  let S_pos : Set ℝ := {θ : ℝ | 0 < I θ}
  have hS_pos : MeasurableSet S_pos := hI_meas measurableSet_Ioi
  have hd_meas : Measurable (fun p : ℝ × ℝ ↦
      (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) * ENNReal.ofReal (f p / I p.1)) :=
    ((measurable_const.indicator hA).comp measurable_snd).mul
      ((hf_meas.div (hI_meas.comp measurable_fst)).ennreal_ofReal)
  have hwd : Measurable fun θ : ℝ ↦
      ∫⁻ t : ℝ, (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) * ENNReal.ofReal (f (θ, t) / I θ) :=
    hd_meas.lintegral_prod_right'
  have heq : (fun θ : ℝ ↦ normDensityMeasure (fun u ↦ f (θ, u)) A) = fun θ : ℝ ↦
      if θ ∈ S_pos then
        ∫⁻ t : ℝ, (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) * ENNReal.ofReal (f (θ, t) / I θ)
      else (Measure.dirac (0 : ℝ)) A := by
    ext θ
    by_cases hθ : θ ∈ S_pos
    · simp only [hθ, ↓reduceIte]
      rw [normDensityMeasure_of_pos hθ, withDensity_apply _ hA, ← lintegral_indicator hA]
      congr 1 with t
      by_cases ht : t ∈ A <;> simp [ht, I]
    · simp only [hθ, ↓reduceIte]
      rw [normDensityMeasure_of_nonpos (not_lt.mp hθ)]
  rw [heq]
  exact Measurable.ite hS_pos hwd measurable_const

private lemma measurable_cdf_normDensityMeasure_family {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ p, 0 ≤ f p) (hf_int : ∀ θ : ℝ, Integrable (fun u : ℝ ↦ f (θ, u)) volume)
    (hf_pos : ∀ θ : ℝ, 0 < ∫ u : ℝ, f (θ, u)) :
    Measurable (fun p : ℝ × ℝ ↦ cdf (normDensityMeasure (fun u ↦ f (p.1, u))) p.2) := by
  let I : ℝ → ℝ := fun θ ↦ ∫ u : ℝ, f (θ, u)
  have hI_meas : Measurable I := hf_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hIic : ∀ p : ℝ × ℝ,
      cdf (normDensityMeasure (fun u ↦ f (p.1, u))) p.2 =
        ((normDensityMeasure (fun u ↦ f (p.1, u))) (Set.Iic p.2)).toReal := fun p ↦ by
    have _ := isProbabilityMeasure_normDensityMeasure (fun u ↦ hf_nn (p.1, u)) (hf_int p.1)
    rw [cdf_eq_real, Measure.real_def]
  simp_rw [hIic]
  refine Measurable.ennreal_toReal ?_
  have hs : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.2} :=
    measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
  have hdens_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      (if q.2 ≤ q.1.2 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f (q.1.1, q.2) / I q.1.1)) :=
    (Measurable.ite hs measurable_const measurable_const).mul
      (((hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).div
        (hI_meas.comp (measurable_fst.comp measurable_fst))).ennreal_ofReal)
  have hlint : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ t : ℝ,
      (if t ≤ p.2 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f (p.1, t) / I p.1)) :=
    hdens_meas.lintegral_prod_right'
  have hlint_eq : (fun p : ℝ × ℝ ↦ normDensityMeasure (fun u ↦ f (p.1, u)) (Set.Iic p.2)) =
      fun p : ℝ × ℝ ↦
        ∫⁻ t : ℝ, (if t ≤ p.2 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (f (p.1, t) / I p.1) := by
    ext p
    rw [normDensityMeasure_of_pos (hf_pos p.1), withDensity_apply _ measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    congr 1 with t
    by_cases ht : t ≤ p.2 <;> simp [ht, I]
  rw [hlint_eq]
  exact hlint

private lemma aestronglyMeasurable_cdt1D_slice {r s : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs_int : Integrable s volume) (isPos : Bool) :
    let part := fun t θ ↦ if isPos then posPart (radon2D s θ) t else negPart (radon2D s θ) t
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ cdt1D (fun t ↦ part t p.1) (radon2D r p.1) p.2)
      (radonRefMeasure r) := by
  classical
  intro part
  obtain ⟨rf, hrf_meas, hrf_nn, hrf_good, hrf_ae⟩ :=
    density_ae_eq_radon2D hr_nonneg hr_int hr_pos
  obtain ⟨sf, hsf_meas, hsf_nn, hsf_int, hsf_slice_ae⟩ :=
    slicePart_ae_eq_radon2D hs_int isPos
  let μr_fam : ℝ → Measure ℝ := fun θ ↦ normDensityMeasure (fun u ↦ rf (θ, u))
  let μs_fam : ℝ → Measure ℝ := fun θ ↦ normDensityMeasure (fun u ↦ sf (θ, u))
  have hμs_prob : ∀ θ, IsProbabilityMeasure (μs_fam θ) := fun θ ↦
    isProbabilityMeasure_normDensityMeasure (fun u ↦ hsf_nn (θ, u)) (hsf_int θ)
  have hq_meas : Measurable (fun q : ℝ × Ioo (0 : ℝ) 1 ↦ (μs_fam q.1).upperQuantile q.2) :=
    Measure.measurable_upperQuantile_cdf_family μs_fam
      (measurable_normDensityMeasure_family hsf_meas) hμs_prob
  have hcdf_meas : Measurable (fun p : ℝ × ℝ ↦ cdf (μr_fam p.1) p.2) :=
    measurable_cdf_normDensityMeasure_family hrf_meas hrf_nn
      (fun θ ↦ (hrf_good θ).1) (fun θ ↦ (hrf_good θ).2)
  let clampIoo : ℝ → Ioo (0 : ℝ) 1 := fun u ↦
    if h : u ∈ Set.Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
  have hclamp_meas : Measurable clampIoo := by
    refine Measurable.subtype_mk ?_
    have heq : (fun u ↦ (clampIoo u : ℝ)) =
        fun u ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then u else (1 / 2 : ℝ) := by
      ext u; dsimp only [clampIoo]; split_ifs <;> rfl
    change Measurable (fun u ↦ (clampIoo u : ℝ))
    rw [heq]
    exact Measurable.ite measurableSet_Ioo measurable_id measurable_const
  let cdtApprox : ℝ × ℝ → ℝ :=
    fun p ↦ (μs_fam p.1).upperQuantile (clampIoo (cdf (μr_fam p.1) p.2))
  have happrox_meas : Measurable cdtApprox :=
    hq_meas.comp (measurable_fst.prodMk (hclamp_meas.comp hcdf_meas))
  let d : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u)
  have hmass : ∀ θ : ℝ, (∫ u : ℝ, radon2D r θ u) = ∫ xy : ℝ × ℝ, r xy := fun θ ↦
    radon2D_integral_eq hr_int θ
  have hd_meas : AEMeasurable d radonStripMeasure := by
    have hd_eq : d = fun p : ℝ × ℝ ↦
        ENNReal.ofReal (radon2D r p.1 p.2 / ∫ xy : ℝ × ℝ, r xy) := by
      ext p; dsimp only [d]; rw [hmass p.1]
    rw [hd_eq]
    exact ((aestronglyMeasurable_radon2D hr_int.aestronglyMeasurable).aemeasurable.div_const
      _).ennreal_ofReal
  have hae_cdf_Ioo : ∀ᵐ θ ∂angleMeasure, ∀ᵐ t ∂volume,
      rf (θ, t) ≠ 0 → cdf (μr_fam θ) t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards with θ
    have hae_m := ae_cdf_normDensityMeasure_mem_Ioo
      (fun u ↦ hrf_nn (θ, u)) (hrf_good θ).1 (hrf_good θ).2
    have hm_eq : normDensityMeasure (fun u ↦ rf (θ, u)) =
        volume.withDensity (fun t ↦ ENNReal.ofReal (rf (θ, t) / ∫ u : ℝ, rf (θ, u))) :=
      normDensityMeasure_of_pos (hrf_good θ).2
    change ∀ᵐ t ∂(normDensityMeasure (fun u ↦ rf (θ, u))), cdf (μr_fam θ) t ∈ Set.Ioo 0 1 at hae_m
    rw [hm_eq, ae_withDensity_iff' ((hrf_good θ).1.aemeasurable.div_const _ |>.ennreal_ofReal)]
      at hae_m
    filter_upwards [hae_m] with t ht hrf_ne
    exact ht (ENNReal.ofReal_pos.mpr
      (div_pos (lt_of_le_of_ne (hrf_nn (θ, t)) hrf_ne.symm) (hrf_good θ).2)).ne'
  have hcdf_Ioo_meas : MeasurableSet
      {p : ℝ × ℝ | rf p ≠ 0 → cdf (μr_fam p.1) p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
    have hset : {p : ℝ × ℝ | rf p ≠ 0 → cdf (μr_fam p.1) p.2 ∈ Set.Ioo (0 : ℝ) 1} =
        {p : ℝ × ℝ | rf p = 0} ∪ {p : ℝ × ℝ | cdf (μr_fam p.1) p.2 ∈ Set.Ioo (0 : ℝ) 1} := by
      ext p; simp [or_iff_not_imp_left]
    rw [hset]
    exact (hrf_meas (measurableSet_singleton 0)).union (hcdf_meas measurableSet_Ioo)
  have hae_cdf_prod : ∀ᵐ p : ℝ × ℝ ∂radonStripMeasure,
      rf p ≠ 0 → cdf (μr_fam p.1) p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae hcdf_Ioo_meas).mpr hae_cdf_Ioo
  have hgood_theta_prod : ∀ᵐ p : ℝ × ℝ ∂radonStripMeasure,
      (fun u : ℝ ↦ rf (p.1, u)) =ᵐ[volume] (fun u : ℝ ↦ radon2D r p.1 u) ∧
      (fun u : ℝ ↦ sf (p.1, u)) =ᵐ[volume] fun u ↦ part u p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((Measure.ae_ae_of_ae_prod hrf_ae).and hsf_slice_ae)
  have hstrip_eq : ∀ᵐ p : ℝ × ℝ ∂radonStripMeasure,
      d p ≠ 0 → cdtApprox p = cdt1D (fun u ↦ part u p.1) (radon2D r p.1) p.2 := by
    filter_upwards [hrf_ae, hae_cdf_prod, hgood_theta_prod] with p hrf_p hcdf_p hslice_p hd_p
    have hrf_ne : rf p ≠ 0 := by
      intro h0
      apply hd_p
      dsimp only [d]
      rw [← hrf_p, h0, zero_div, ENNReal.ofReal_zero]
    have hmem_Ioo : cdf (μr_fam p.1) p.2 ∈ Set.Ioo (0 : ℝ) 1 := hcdf_p hrf_ne
    have hμr_eq : μr_fam p.1 = normDensityMeasure (radon2D r p.1) := by
      dsimp only [μr_fam]
      rw [normDensityMeasure_def, normDensityMeasure_def, integral_congr_ae hslice_p.1]
      split_ifs
      · refine withDensity_congr_ae ?_
        filter_upwards [hslice_p.1] with u hu; rw [hu]
      · rfl
    have hμs_eq : μs_fam p.1 = normDensityMeasure (fun u ↦ part u p.1) := by
      dsimp only [μs_fam]
      rw [normDensityMeasure_def, normDensityMeasure_def, integral_congr_ae hslice_p.2]
      split_ifs
      · refine withDensity_congr_ae ?_
        filter_upwards [hslice_p.2] with u hu; rw [hu]
      · rfl
    have hcl_eq : (clampIoo (cdf (μr_fam p.1) p.2) : ℝ) =
        cdf (normDensityMeasure (radon2D r p.1)) p.2 := by
      dsimp only [clampIoo]
      rw [dite_eq_left hmem_Ioo, Subtype.coe_mk, hμr_eq]
    rw [show cdtApprox p = (μs_fam p.1).upperQuantile (clampIoo (cdf (μr_fam p.1) p.2)) from rfl,
      hcl_eq, hμs_eq, cdt1D_apply]
  exact happrox_meas.aestronglyMeasurable.congr ((ae_withDensity_iff' hd_meas).mpr hstrip_eq)

/-- Slicewise normalized 2-Wasserstein second moment of the positive or negative Jordan part of
`radon2D s θ`, equal to `W_2(μ_{(radon2D s θ)±}, δ_0)^2 = (∫ t^2 (radon2D s θ)±) /
‖(radon2D s θ)±‖₁` when nontrivial (`0` at zero mass). -/
@[nolint defsWithUnderscore]
noncomputable def slicedSecondMomentEnergy (s : ℝ × ℝ → ℝ) (isPos : Bool) (θ : ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2
    (normDensityMeasure (if isPos then posPart (radon2D s θ) else negPart (radon2D s θ)))
    (Measure.dirac 0)).toReal ^ 2

/-- Definitional unfolding of `slicedSecondMomentEnergy`. -/
theorem slicedSecondMomentEnergy_def (s : ℝ × ℝ → ℝ) (isPos : Bool) (θ : ℝ) :
    slicedSecondMomentEnergy s isPos θ =
      (TauCeti.wassersteinEDist 2
        (normDensityMeasure (if isPos then posPart (radon2D s θ) else negPart (radon2D s θ)))
        (Measure.dirac 0)).toReal ^ 2 := by rfl

/-- Combined RSCDT second-moment regularity predicate: `s ∈ L¹(ℝ²)` has finite 2D second moment
and integrable slicewise normalized second-moment energies `θ ↦ W_2(μ_{(radon2D s θ)±}, δ_0)^2` on
`[0, π]` (automatically true for compactly supported images, nonnegative images with finite 2D
second moment, and concrete signed witnesses such as `planarSignedGaussian`). -/
@[nolint defsWithUnderscore]
def HasFiniteSlicedEnergy (s : ℝ × ℝ → ℝ) : Prop :=
  Integrable s volume ∧
  Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|) volume ∧
  IntegrableOn (slicedSecondMomentEnergy s true) (Set.Icc 0 Real.pi) volume ∧
  IntegrableOn (slicedSecondMomentEnergy s false) (Set.Icc 0 Real.pi) volume

/-- Unfolding characterization of `HasFiniteSlicedEnergy`. -/
theorem hasFiniteSlicedEnergy_iff (s : ℝ × ℝ → ℝ) :
    HasFiniteSlicedEnergy s ↔
      Integrable s volume ∧
      Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|) volume ∧
      IntegrableOn (slicedSecondMomentEnergy s true) (Set.Icc 0 Real.pi) volume ∧
      IntegrableOn (slicedSecondMomentEnergy s false) (Set.Icc 0 Real.pi) volume := by rfl

private lemma dirac_zero_wasserstein_sq_eq {p r : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p volume)
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ u : ℝ, r u) :
    (∫⁻ t : ℝ, ‖cdt1D p r t‖ₑ ^ (2 : ℝ) ∂(normDensityMeasure r)) =
      TauCeti.wassersteinEDist 2 (normDensityMeasure p) (Measure.dirac 0) ^ (2 : ℝ) := by
  have hz : normDensityMeasure (0 : ℝ → ℝ) = Measure.dirac 0 := normDensityMeasure_zero
  have hl := lintegral_enorm_sub_sq_cdt1D hp_nonneg hp_int (s₂ := (0 : ℝ → ℝ))
    (fun _ ↦ le_rfl) (integrable_zero ℝ ℝ volume) hr_nonneg hr_int hr_pos
  have hae : (fun t : ℝ ↦ ‖cdt1D p r t‖ₑ ^ (2 : ℝ)) =ᵐ[normDensityMeasure r]
      fun t : ℝ ↦ ‖cdt1D p r t - cdt1D 0 r t‖ₑ ^ (2 : ℝ) := by
    filter_upwards [ae_cdf_normDensityMeasure_mem_Ioo hr_nonneg hr_int hr_pos] with t ht
    rw [cdt1D_zero_left_of_mem_Ioo ht, sub_zero]
  rw [lintegral_congr_ae hae, hl, hz]

private lemma wassersteinEDist_dirac_zero_eq_of_pos {p : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p volume) (hp_mom : Integrable (fun t : ℝ ↦ p t * t ^ 2) volume)
    (hp_pos : 0 < ∫ u : ℝ, p u) :
    (TauCeti.wassersteinEDist 2 (normDensityMeasure p) (Measure.dirac 0)).toReal ^ 2 =
      (∫ t : ℝ, p t * t ^ 2) / (∫ u : ℝ, p u) := by
  have hμ := isProbabilityMeasure_normDensityMeasure hp_nonneg hp_int
  have hp_null := nullSingletonClass_normDensityMeasure hp_pos
  set μp := normDensityMeasure p
  have hmeas1 : Measurable (fun u : ℝ ↦ ‖μp.upperQuantile u‖ₑ ^ (2 : ℝ)) :=
    (Measure.measurable_upperQuantile μp).eNorm.pow_const 2
  have hmap : Measure.map (cdf μp) μp = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [Measure.cdf_map_eq_volume_restrict μp, MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  have hq_ae : μp.upperQuantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] μp.quantile := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [(Measure.monotoneOn_quantile μp).countable_not_continuousWithinAt.ae_notMem
      volume] with u hcu hu
    have hc : ContinuousAt μp.quantile u := by
      by_contra h
      exact hcu ⟨hu, fun h' ↦ h (h'.continuousAt (Ioo_mem_nhds hu.1 hu.2))⟩
    exact Measure.upperQuantile_eq_quantile_of_continuousWithinAt μp hc.continuousWithinAt
  have hae1 : (fun u : ℝ ↦ ‖μp.upperQuantile u‖ₑ ^ (2 : ℝ)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u : ℝ ↦ ‖μp.quantile u‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hq_ae] with u hu
    rw [hu]
  have hmeas2 : Measurable (fun y : ℝ ↦ ‖y‖ₑ ^ (2 : ℝ)) :=
    measurable_id.eNorm.pow_const 2
  have hlint_eq : TauCeti.wassersteinEDist 2 μp (Measure.dirac 0) ^ (2 : ℝ) =
      ENNReal.ofReal ((∫ t : ℝ, p t * t ^ 2) / (∫ u : ℝ, p u)) := by
    calc TauCeti.wassersteinEDist 2 μp (Measure.dirac 0) ^ (2 : ℝ)
        = ∫⁻ x : ℝ, ‖cdt1D p p x‖ₑ ^ (2 : ℝ) ∂μp :=
          (dirac_zero_wasserstein_sq_eq hp_nonneg hp_int hp_nonneg hp_int hp_pos).symm
      _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μp.upperQuantile u‖ₑ ^ (2 : ℝ) := by
          simp_rw [cdt1D_apply]
          rw [← hmap, lintegral_map hmeas1 (cdf μp).mono.measurable]
      _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μp.quantile u‖ₑ ^ (2 : ℝ) := lintegral_congr_ae hae1
      _ = ∫⁻ y : ℝ, ‖y‖ₑ ^ (2 : ℝ) ∂μp := by
          conv_rhs => rw [← Measure.map_quantile_volume_Ioo μp]
          rw [lintegral_map hmeas2 (Measure.measurable_quantile μp)]
      _ = ∫⁻ y : ℝ, ENNReal.ofReal (p y * y ^ 2 / ∫ u : ℝ, p u) := by
          dsimp only [μp]
          rw [normDensityMeasure_of_pos hp_pos,
            lintegral_withDensity_eq_lintegral_mul₀
              ((hp_int.aemeasurable.div_const _).ennreal_ofReal) hmeas2.aemeasurable]
          congr 1 with y
          rw [Pi.mul_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg y), Real.norm_eq_abs,
            sq_abs, ← ENNReal.ofReal_mul (div_nonneg (hp_nonneg y) hp_pos.le)]
          congr 1
          ring
      _ = ENNReal.ofReal ((∫ t : ℝ, p t * t ^ 2) / (∫ u : ℝ, p u)) := by
          have hint : Integrable (fun y : ℝ ↦ p y * y ^ 2 / ∫ u : ℝ, p u) volume :=
            hp_mom.div_const _
          have hnn : ∀ y : ℝ, 0 ≤ p y * y ^ 2 / ∫ u : ℝ, p u := fun y ↦
            div_nonneg (mul_nonneg (hp_nonneg y) (sq_nonneg y)) hp_pos.le
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), integral_div]
  have hreal := congrArg ENNReal.toReal hlint_eq
  have hnn : 0 ≤ (∫ t : ℝ, p t * t ^ 2) / (∫ u : ℝ, p u) :=
    div_nonneg (integral_nonneg fun t ↦ mul_nonneg (hp_nonneg t) (sq_nonneg t)) hp_pos.le
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hnn] at hreal
  exact hreal

private lemma wassersteinEDist_dirac_zero_eq_zero_of_nonpos {p : ℝ → ℝ}
    (hp_nonpos : ∫ u : ℝ, p u ≤ 0) :
    (TauCeti.wassersteinEDist 2 (normDensityMeasure p) (Measure.dirac 0)).toReal ^ 2 = 0 := by
  rw [normDensityMeasure_of_nonpos hp_nonpos, TauCeti.wassersteinEDist_self]
  simp

private lemma aesm_slicedWasserstein_sq {s₁ s₂ : ℝ × ℝ → ℝ}
    (hs₁_int : Integrable s₁ volume)
    (hs₁_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s₁ xy|) volume)
    (hs₂_int : Integrable s₂ volume)
    (hs₂_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s₂ xy|) volume)
    (isPos : Bool) :
    AEStronglyMeasurable (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
      (normDensityMeasure (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)))
      (normDensityMeasure
        (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)))).toReal ^ 2)
      angleMeasure := by
  let r0 : ℝ × ℝ → ℝ := planarGaussian 1
  have hr0_nn : ∀ xy, 0 ≤ r0 xy := fun xy ↦ (planarGaussian_pos 1 xy).le
  have hr0_int : Integrable r0 volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (h1.mul_prod h1).congr (Eventually.of_forall fun xy ↦ ?_)
    simp only [r0, planarGaussian_apply, ← Real.exp_add]
    congr 1; ring
  have hr0_pos : 0 < ∫ xy, r0 xy := by
    have h1 : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    have heq : r0 = fun xy : ℝ × ℝ ↦ Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2) := by
      ext xy; simp only [r0, planarGaussian_apply, ← Real.exp_add]; congr 1; ring
    have hprod : (∫ xy : ℝ × ℝ, r0 xy) =
        (∫ x : ℝ, Real.exp (-x ^ 2)) * ∫ y : ℝ, Real.exp (-y ^ 2) := by
      rw [heq]
      exact integral_prod_mul (fun x : ℝ ↦ Real.exp (-x ^ 2)) (fun y : ℝ ↦ Real.exp (-y ^ 2))
    rw [hprod, h1]
    exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)
  let part₁ : ℝ → ℝ → ℝ := fun θ ↦
    if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)
  let part₂ : ℝ → ℝ → ℝ := fun θ ↦
    if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)
  let diff : ℝ × ℝ → ℝ := fun p ↦
    cdt1D (part₁ p.1) (radon2D r0 p.1) p.2 - cdt1D (part₂ p.1) (radon2D r0 p.1) p.2
  have hdiff_aesm : AEStronglyMeasurable diff (radonRefMeasure r0) := by
    have hm1 := aestronglyMeasurable_cdt1D_slice hr0_nn hr0_int hr0_pos hs₁_int isPos
    have hm2 := aestronglyMeasurable_cdt1D_slice hr0_nn hr0_int hr0_pos hs₂_int isPos
    have hm1' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cdt1D (part₁ p.1) (radon2D r0 p.1) p.2)
        (radonRefMeasure r0) := hm1.congr (ae_of_all _ fun p ↦ by cases isPos <;> rfl)
    have hm2' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cdt1D (part₂ p.1) (radon2D r0 p.1) p.2)
        (radonRefMeasure r0) := hm2.congr (ae_of_all _ fun p ↦ by cases isPos <;> rfl)
    exact hm1'.sub hm2'
  let d : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (radon2D r0 p.1 p.2 / ∫ u : ℝ, radon2D r0 p.1 u)
  have hmass : ∀ θ : ℝ, (∫ u : ℝ, radon2D r0 θ u) = ∫ xy : ℝ × ℝ, r0 xy := fun θ ↦
    radon2D_integral_eq hr0_int θ
  have hd_meas : AEMeasurable d radonStripMeasure := by
    have hd_eq : d = fun p : ℝ × ℝ ↦
        ENNReal.ofReal (radon2D r0 p.1 p.2 / ∫ xy : ℝ × ℝ, r0 xy) := by
      ext p; dsimp only [d]; rw [hmass p.1]
    rw [hd_eq]
    exact ((aestronglyMeasurable_radon2D hr0_int.aestronglyMeasurable).aemeasurable.div_const
      _).ennreal_ofReal
  have hF_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ‖diff p‖ₑ ^ (2 : ℝ)) (radonRefMeasure r0) :=
    hdiff_aesm.aemeasurable.eNorm.pow_const 2
  let G : ℝ × ℝ → ℝ≥0∞ := hF_meas.mk (fun p : ℝ × ℝ ↦ ‖diff p‖ₑ ^ (2 : ℝ))
  have hG_meas : Measurable G := hF_meas.measurable_mk
  have hFG_ae : (fun p : ℝ × ℝ ↦ ‖diff p‖ₑ ^ (2 : ℝ)) =ᵐ[radonRefMeasure r0] G := hF_meas.ae_eq_mk
  have hFG_slice : ∀ᵐ θ ∂angleMeasure,
      (fun t : ℝ ↦ ‖diff (θ, t)‖ₑ ^ (2 : ℝ)) =ᵐ[normDensityMeasure (radon2D r0 θ)]
        fun t : ℝ ↦ G (θ, t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod ((ae_withDensity_iff' hd_meas).mp hFG_ae)] with θ hθ
    rw [normDensityMeasure_of_pos (by rw [hmass θ]; exact hr0_pos)]
    exact (ae_withDensity_iff' ((integrable_radon2D hr0_int θ).aemeasurable.div_const _
      |>.ennreal_ofReal)).mpr hθ
  have hprod_meas : AEMeasurable (fun p : ℝ × ℝ ↦ d p * G p) radonStripMeasure :=
    hd_meas.mul hG_meas.aemeasurable
  have hslice_int_meas : AEMeasurable (fun θ : ℝ ↦ ∫⁻ t : ℝ, d (θ, t) * G (θ, t)) angleMeasure :=
    AEMeasurable.lintegral_prod_right' hprod_meas
  have hslice_eq : ∀ θ : ℝ,
      (∫⁻ t : ℝ, ‖diff (θ, t)‖ₑ ^ (2 : ℝ) ∂(normDensityMeasure (radon2D r0 θ))) =
        ENNReal.ofReal ((TauCeti.wassersteinEDist 2
          (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2) := by
    intro θ
    have hr_sl_nn : ∀ t, 0 ≤ radon2D r0 θ t := fun t ↦ radon2D_nonneg hr0_nn θ t
    have hr_sl_int : Integrable (radon2D r0 θ) volume := integrable_radon2D hr0_int θ
    have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r0 θ u := by
      rw [radon2D_integral_eq hr0_int θ]; exact hr0_pos
    have hp₁_nn : ∀ t, 0 ≤ part₁ θ t := fun t ↦ by
      cases isPos
      · exact negPart_nonneg _ _
      · exact posPart_nonneg _ _
    have hp₂_nn : ∀ t, 0 ≤ part₂ θ t := fun t ↦ by
      cases isPos
      · exact negPart_nonneg _ _
      · exact posPart_nonneg _ _
    have hp₁_int : Integrable (part₁ θ) volume := by
      cases isPos
      · exact integrable_negPart (integrable_radon2D hs₁_int θ)
      · exact integrable_posPart (integrable_radon2D hs₁_int θ)
    have hp₂_int : Integrable (part₂ θ) volume := by
      cases isPos
      · exact integrable_negPart (integrable_radon2D hs₂_int θ)
      · exact integrable_posPart (integrable_radon2D hs₂_int θ)
    obtain ⟨hmom_sl1, _⟩ := integrable_abs_radon2D_mul_sq hs₁_int hs₁_mom θ
    obtain ⟨hmom_sl2, _⟩ := integrable_abs_radon2D_mul_sq hs₂_int hs₂_mom θ
    have hmom1 : Integrable (fun t : ℝ ↦ part₁ θ t * t ^ 2) volume := by
      cases isPos
      · exact integrable_mul_sq_negPart (integrable_radon2D hs₁_int θ) hmom_sl1
      · exact integrable_mul_sq_posPart (integrable_radon2D hs₁_int θ) hmom_sl1
    have hmom2 : Integrable (fun t : ℝ ↦ part₂ θ t * t ^ 2) volume := by
      cases isPos
      · exact integrable_mul_sq_negPart (integrable_radon2D hs₂_int θ) hmom_sl2
      · exact integrable_mul_sq_posPart (integrable_radon2D hs₂_int θ) hmom_sl2
    have hdiff_eq : (fun t : ℝ ↦ ‖diff (θ, t)‖ₑ ^ (2 : ℝ)) =
        fun t : ℝ ↦ ‖cdt1D (part₁ θ) (radon2D r0 θ) t -
          cdt1D (part₂ θ) (radon2D r0 θ) t‖ₑ ^ (2 : ℝ) := rfl
    rw [hdiff_eq, lintegral_enorm_sub_sq_cdt1D hp₁_nn hp₁_int hp₂_nn hp₂_int
      hr_sl_nn hr_sl_int hr_sl_pos]
    have hw_fin : TauCeti.wassersteinEDist 2
        (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ)) ≠ ⊤ := by
      have hm1 := memLp_cdt1D_two hp₁_nn hp₁_int hmom1 hr_sl_nn hr_sl_int hr_sl_pos
      have hm2 := memLp_cdt1D_two hp₂_nn hp₂_int hmom2 hr_sl_nn hr_sl_int hr_sl_pos
      have hlt := (hm1.sub hm2).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hm1.sub hm2).aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      have hsq := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
      have hsub_eq : (fun x : ℝ ↦
          ‖(cdt1D (part₁ θ) (radon2D r0 θ) - cdt1D (part₂ θ) (radon2D r0 θ)) x‖ₑ ^ (2 : ℝ)) =
          fun x : ℝ ↦ ‖cdt1D (part₁ θ) (radon2D r0 θ) x -
            cdt1D (part₂ θ) (radon2D r0 θ) x‖ₑ ^ (2 : ℝ) := rfl
      rw [hsub_eq, lintegral_enorm_sub_sq_cdt1D hp₁_nn hp₁_int hp₂_nn hp₂_int
        hr_sl_nn hr_sl_int hr_sl_pos] at hsq
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp hsq).ne
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw_fin,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hae_enn : (fun θ : ℝ ↦ ENNReal.ofReal ((TauCeti.wassersteinEDist 2
      (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2)) =ᵐ[angleMeasure]
      fun θ : ℝ ↦ ∫⁻ t : ℝ, d (θ, t) * G (θ, t) := by
    filter_upwards [hFG_slice] with θ hθ
    rw [← hslice_eq θ, lintegral_congr_ae hθ]
    have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r0 θ u := by
      rw [hmass θ]; exact hr0_pos
    have hG_slice : AEMeasurable (fun t : ℝ ↦ G (θ, t)) volume :=
      (hG_meas.comp measurable_prodMk_left).aemeasurable
    have hd_slice : AEMeasurable (fun t : ℝ ↦ d (θ, t)) volume := by
      change AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (radon2D r0 θ t / ∫ u : ℝ, radon2D r0 θ u))
        volume
      exact ((integrable_radon2D hr0_int θ).aemeasurable.div_const _).ennreal_ofReal
    rw [normDensityMeasure_of_pos hr_sl_pos,
      lintegral_withDensity_eq_lintegral_mul₀ hd_slice hG_slice]
    rfl
  have henn_meas : AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal ((TauCeti.wassersteinEDist 2
      (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2))
      angleMeasure :=
    hslice_int_meas.congr hae_enn.symm
  have hreal_meas : AEMeasurable (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
      (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2)
      angleMeasure := by
    refine henn_meas.ennreal_toReal.congr (ae_of_all _ fun θ ↦ ?_)
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  exact hreal_meas.aestronglyMeasurable

/-- Internal helper exporting `aesm_slicedWasserstein_sq` for `RscdtMetric` and `RscdtWitnesses`. -/
theorem aestronglyMeasurable_slicedWasserstein_sq {s₁ s₂ : ℝ × ℝ → ℝ}
    (hs₁_int : Integrable s₁ volume)
    (hs₁_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s₁ xy|) volume)
    (hs₂_int : Integrable s₂ volume)
    (hs₂_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s₂ xy|) volume)
    (isPos : Bool) :
    AEStronglyMeasurable (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
      (normDensityMeasure (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)))
      (normDensityMeasure
        (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)))).toReal ^ 2)
      angleMeasure :=
  aesm_slicedWasserstein_sq hs₁_int hs₁_mom hs₂_int hs₂_mom isPos

/-- Exported measurability of slicewise CDT for `RscdtMetric`. -/
theorem aestronglyMeasurable_cdt1D_slice_part {r s : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs_int : Integrable s volume) (isPos : Bool) :
    let part := fun t θ ↦ if isPos then posPart (radon2D s θ) t else negPart (radon2D s θ) t
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ cdt1D (fun t ↦ part t p.1) (radon2D r p.1) p.2)
      (radonRefMeasure r) :=
  aestronglyMeasurable_cdt1D_slice hr_nonneg hr_int hr_pos hs_int isPos

/-- Exported `W_2(μ_p, δ_0)^2` Lebesgue-integral characterization for `RscdtWitnesses`. -/
theorem wassersteinEDist_dirac_zero_sq_eq_of_pos {p : ℝ → ℝ} (hp_nonneg : ∀ t, 0 ≤ p t)
    (hp_int : Integrable p volume) (hp_mom : Integrable (fun t : ℝ ↦ p t * t ^ 2) volume)
    (hp_pos : 0 < ∫ u : ℝ, p u) :
    (TauCeti.wassersteinEDist 2 (normDensityMeasure p) (Measure.dirac 0)).toReal ^ 2 =
      (∫ t : ℝ, p t * t ^ 2) / (∫ u : ℝ, p u) :=
  wassersteinEDist_dirac_zero_eq_of_pos hp_nonneg hp_int hp_mom hp_pos

/-- Exported zero-mass `W_2(μ_p, δ_0)^2 = 0` identity for `RscdtWitnesses`. -/
theorem wassersteinEDist_dirac_zero_sq_eq_zero_of_nonpos {p : ℝ → ℝ}
    (hp_nonpos : ∫ u : ℝ, p u ≤ 0) :
    (TauCeti.wassersteinEDist 2 (normDensityMeasure p) (Measure.dirac 0)).toReal ^ 2 = 0 :=
  wassersteinEDist_dirac_zero_eq_zero_of_nonpos hp_nonpos

/-- Joint `MemLp 2 (radonRefMeasure r)` membership for `(θ, t) ↦ (radon2D s θ)⁺⋆(t)` under
`HasFiniteSlicedEnergy s`. -/
theorem memLp_radonRef_posCdt {r s : ℝ × ℝ → ℝ} (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs : HasFiniteSlicedEnergy s) :
    MemLp (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s p.1)) (radon2D r p.1) p.2) 2
      (radonRefMeasure r) := by
  have hs_int := hs.1
  have hs_mom := hs.2.1
  have hs_en := hs.2.2.1
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s p.1)) (radon2D r p.1) p.2)
      (radonRefMeasure r) := by
    simpa only [↓reduceIte] using
      aestronglyMeasurable_cdt1D_slice hr_nonneg hr_int hr_pos hs_int true
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hF_meas : AEMeasurable (fun p : ℝ × ℝ ↦
      ‖cdt1D (posPart (radon2D s p.1)) (radon2D r p.1) p.2‖ₑ ^ (2 : ℝ)) (radonRefMeasure r) :=
    (haesm.aemeasurable.eNorm).pow_const 2
  rw [lintegral_radonRefMeasure_eq hr_int hr_pos hF_meas]
  have hslice_eq : ∀ θ : ℝ,
      (∫⁻ t : ℝ, ‖cdt1D (posPart (radon2D s θ)) (radon2D r θ) t‖ₑ ^ (2 : ℝ)
        ∂(normDensityMeasure (radon2D r θ))) =
        ENNReal.ofReal (slicedSecondMomentEnergy s true θ) := by
    intro θ
    have hr_sl_nn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg hr_nonneg θ t
    have hr_sl_int : Integrable (radon2D r θ) volume := integrable_radon2D hr_int θ
    have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
      rw [radon2D_integral_eq hr_int θ]; exact hr_pos
    obtain ⟨hmom_sl, _⟩ := integrable_abs_radon2D_mul_sq hs_int hs_mom θ
    have hpos_mom : Integrable (fun t : ℝ ↦ posPart (radon2D s θ) t * t ^ 2) volume :=
      integrable_mul_sq_posPart (integrable_radon2D hs_int θ) hmom_sl
    rw [dirac_zero_wasserstein_sq_eq (posPart_nonneg _)
      (integrable_posPart (integrable_radon2D hs_int θ)) hr_sl_nn hr_sl_int hr_sl_pos]
    have hfin : TauCeti.wassersteinEDist 2
        (normDensityMeasure (posPart (radon2D s θ))) (Measure.dirac 0) ≠ ⊤ := by
      have hm := memLp_cdt1D_two (posPart_nonneg _)
        (integrable_posPart (integrable_radon2D hs_int θ)) hpos_mom hr_sl_nn hr_sl_int hr_sl_pos
      have hsq : (∫⁻ t : ℝ, ‖cdt1D (posPart (radon2D s θ)) (radon2D r θ) t‖ₑ ^ (2 : ℝ)
          ∂(normDensityMeasure (radon2D r θ))) < ⊤ := by
        have hlt := hm.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hm.aestronglyMeasurable] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
      rw [dirac_zero_wasserstein_sq_eq (posPart_nonneg _)
        (integrable_posPart (integrable_radon2D hs_int θ)) hr_sl_nn hr_sl_int hr_sl_pos]
        at hsq
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp hsq).ne
    dsimp only [slicedSecondMomentEnergy]
    simp only [↓reduceIte]
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  simp_rw [hslice_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hs_en
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Joint `MemLp 2 (radonRefMeasure r)` membership for `(θ, t) ↦ (radon2D s θ)⁻⋆(t)` under
`HasFiniteSlicedEnergy s`. -/
theorem memLp_radonRef_negCdt {r s : ℝ × ℝ → ℝ} (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs : HasFiniteSlicedEnergy s) :
    MemLp (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s p.1)) (radon2D r p.1) p.2) 2
      (radonRefMeasure r) := by
  have hs_int := hs.1
  have hs_mom := hs.2.1
  have hs_en := hs.2.2.2
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s p.1)) (radon2D r p.1) p.2)
      (radonRefMeasure r) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      aestronglyMeasurable_cdt1D_slice hr_nonneg hr_int hr_pos hs_int false
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hF_meas : AEMeasurable (fun p : ℝ × ℝ ↦
      ‖cdt1D (negPart (radon2D s p.1)) (radon2D r p.1) p.2‖ₑ ^ (2 : ℝ)) (radonRefMeasure r) :=
    (haesm.aemeasurable.eNorm).pow_const 2
  rw [lintegral_radonRefMeasure_eq hr_int hr_pos hF_meas]
  have hslice_eq : ∀ θ : ℝ,
      (∫⁻ t : ℝ, ‖cdt1D (negPart (radon2D s θ)) (radon2D r θ) t‖ₑ ^ (2 : ℝ)
        ∂(normDensityMeasure (radon2D r θ))) =
        ENNReal.ofReal (slicedSecondMomentEnergy s false θ) := by
    intro θ
    have hr_sl_nn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg hr_nonneg θ t
    have hr_sl_int : Integrable (radon2D r θ) volume := integrable_radon2D hr_int θ
    have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
      rw [radon2D_integral_eq hr_int θ]; exact hr_pos
    obtain ⟨hmom_sl, _⟩ := integrable_abs_radon2D_mul_sq hs_int hs_mom θ
    have hneg_mom : Integrable (fun t : ℝ ↦ negPart (radon2D s θ) t * t ^ 2) volume :=
      integrable_mul_sq_negPart (integrable_radon2D hs_int θ) hmom_sl
    rw [dirac_zero_wasserstein_sq_eq (negPart_nonneg _)
      (integrable_negPart (integrable_radon2D hs_int θ)) hr_sl_nn hr_sl_int hr_sl_pos]
    have hfin : TauCeti.wassersteinEDist 2
        (normDensityMeasure (negPart (radon2D s θ))) (Measure.dirac 0) ≠ ⊤ := by
      have hm := memLp_cdt1D_two (negPart_nonneg _)
        (integrable_negPart (integrable_radon2D hs_int θ)) hneg_mom hr_sl_nn hr_sl_int hr_sl_pos
      have hsq : (∫⁻ t : ℝ, ‖cdt1D (negPart (radon2D s θ)) (radon2D r θ) t‖ₑ ^ (2 : ℝ)
          ∂(normDensityMeasure (radon2D r θ))) < ⊤ := by
        have hlt := hm.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hm.aestronglyMeasurable] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
      rw [dirac_zero_wasserstein_sq_eq (negPart_nonneg _)
        (integrable_negPart (integrable_radon2D hs_int θ)) hr_sl_nn hr_sl_int hr_sl_pos]
        at hsq
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp hsq).ne
    dsimp only [slicedSecondMomentEnergy]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  simp_rw [hslice_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hs_en
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

end RscdtHilbertSpace

end Papers.arxiv_2307_15339
