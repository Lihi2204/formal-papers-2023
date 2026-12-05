module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Oleksandr
   Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz, "Inverse non-linear
   problem of the long wave run-up on coast", arXiv:2309.14553 (v1),
   https://arxiv.org/abs/2309.14553. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral Operators for Coastline Wave Inversion

This module formalizes the three integral transforms used to derive and invert the shoreline
equation for nonlinear long-wave run-up in inclined power-shaped bays (`arXiv:2309.14553v1`,
Section 4):

1. The **modified Hankel transform**
   `[𝓗̂_ν f](k) = k^(-ν) ∫_0^∞ f(r) J_ν(k r) r^(ν + 1) dr`, its `L¹` Gamma-function bound, and its
   involutivity on compactly supported continuous functions on `(0, ∞)` via the unitary Hankel
   Plancherel theory (`MeasureTheory.hankelTransform1D_involutive`).
2. The **Fourier cosine transform** `[ℱ_c f](ξ) = ∫_0^∞ f(t) cos(2 π ξ t) dt` and its inversion
   `4 ℱ_c (ℱ_c f) x = f x` for `x ≥ 0` via even extension and `Continuous.fourierInv_fourier_eq`.
3. The **singular Abel-type / Erdélyi–Kober integral operator**
   `[𝒜_α f](s) = ∫_0^s f(x) / (s^2 - x^2)^α dx`, its power-function Beta evaluation on constant
   functions, and its explicit inversion formula `[𝒜_α⁻¹ (𝒜_α f)](s) = f(s)` for `0 < α < 1` and
   `0 < s`.

All results in this file are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2309_14553

open MeasureTheory Set Filter
open scoped FourierTransform Topology ComplexInnerProductSpace

/-! ### 1. Modified Hankel Transform -/

/-- The **modified Hankel transform** of order `ν` on `(0, ∞)`:
`[𝓗̂_ν f](k) = k^(-ν) ∫_{r > 0} f(r) J_ν(k r) r^(ν + 1) dr`. -/
@[expose] noncomputable def modifiedHankelTransform (ν : ℝ) (f : ℝ → ℝ) (k : ℝ) : ℝ :=
  k ^ (-ν) * ∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (k * r) * r ^ (ν + 1)

/-- Function-level unfolding of `modifiedHankelTransform`. -/
theorem modifiedHankelTransform_def (ν : ℝ) (f : ℝ → ℝ) :
    modifiedHankelTransform ν f =
      fun k ↦ k ^ (-ν) * ∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (k * r) * r ^ (ν + 1) :=
  rfl

/-- Pointwise evaluation of `modifiedHankelTransform`. -/
@[simp] theorem modifiedHankelTransform_apply (ν : ℝ) (f : ℝ → ℝ) (k : ℝ) :
    modifiedHankelTransform ν f k =
      k ^ (-ν) * ∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (k * r) * r ^ (ν + 1) :=
  rfl

/-- Additivity of the modified Hankel transform under weighted integrability. -/
theorem modifiedHankelTransform_add {ν k : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun r ↦ f r * Real.besselJ ν (k * r) * r ^ (ν + 1)) (Set.Ioi 0))
    (hg : IntegrableOn (fun r ↦ g r * Real.besselJ ν (k * r) * r ^ (ν + 1)) (Set.Ioi 0)) :
    modifiedHankelTransform ν (f + g) k =
      modifiedHankelTransform ν f k + modifiedHankelTransform ν g k := by
  simp only [modifiedHankelTransform_apply, Pi.add_apply]
  have hfun : (fun r : ℝ ↦ (f r + g r) * Real.besselJ ν (k * r) * r ^ (ν + 1)) =
      fun r : ℝ ↦ f r * Real.besselJ ν (k * r) * r ^ (ν + 1) +
        g r * Real.besselJ ν (k * r) * r ^ (ν + 1) := by
    ext r; ring
  rw [hfun, integral_add hf hg, mul_add]

/-- Scalar homogeneity of the modified Hankel transform. -/
theorem modifiedHankelTransform_smul (ν c : ℝ) (f : ℝ → ℝ) (k : ℝ) :
    modifiedHankelTransform ν (c • f) k = c * modifiedHankelTransform ν f k := by
  simp only [modifiedHankelTransform_apply, Pi.smul_apply, smul_eq_mul]
  have hfun : (fun r : ℝ ↦ c * f r * Real.besselJ ν (k * r) * r ^ (ν + 1)) =
      fun r : ℝ ↦ c * (f r * Real.besselJ ν (k * r) * r ^ (ν + 1)) := by
    ext r; ring
  rw [hfun, integral_const_mul]
  ring

/-- Upper bound on `|modifiedHankelTransform ν f k|` for `-1 / 2 < ν` and `0 < k` via the Bessel
Gamma estimate `|J_ν(z)| ≤ (z / 2)^ν / Γ(ν + 1)`. -/
theorem abs_modifiedHankelTransform_le {ν k : ℝ} (hν : -1 / 2 < ν) (hk : 0 < k) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r ↦ |f r| * r ^ (2 * ν + 1)) (Set.Ioi 0)) :
    |modifiedHankelTransform ν f k| ≤
      (2 ^ (-ν) / Real.Gamma (ν + 1)) * ∫ r in Set.Ioi (0 : ℝ), |f r| * r ^ (2 * ν + 1) := by
  have hΓ : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hae : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖f r * Real.besselJ ν (k * r) * r ^ (ν + 1)‖ ≤
        ((k / 2) ^ ν / Real.Gamma (ν + 1)) * (|f r| * r ^ (2 * ν + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hJ := Real.abs_besselJ_le_div_Gamma hν (mul_pos hk hr0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    have hpow : (k * r / 2) ^ ν * r ^ (ν + 1) = (k / 2) ^ ν * r ^ (2 * ν + 1) := by
      rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hk.le two_pos.le) hr0.le, mul_assoc,
        ← Real.rpow_add hr0]
      congr 2; ring
    calc |f r| * |Real.besselJ ν (k * r)| * r ^ (ν + 1)
        ≤ |f r| * ((k * r / 2) ^ ν / Real.Gamma (ν + 1)) * r ^ (ν + 1) := by gcongr
      _ = |f r| * ((k * r / 2) ^ ν * r ^ (ν + 1)) / Real.Gamma (ν + 1) := by ring
      _ = ((k / 2) ^ ν / Real.Gamma (ν + 1)) * (|f r| * r ^ (2 * ν + 1)) := by rw [hpow]; ring
  have hint_le : ‖∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (k * r) * r ^ (ν + 1)‖ ≤
      ∫ r in Set.Ioi (0 : ℝ),
        ((k / 2) ^ ν / Real.Gamma (ν + 1)) * (|f r| * r ^ (2 * ν + 1)) :=
    norm_integral_le_of_norm_le (hf.const_mul _) hae
  rw [modifiedHankelTransform_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg hk.le _),
    ← Real.norm_eq_abs]
  have hconst : k ^ (-ν) * ((k / 2) ^ ν / Real.Gamma (ν + 1)) = 2 ^ (-ν) / Real.Gamma (ν + 1) := by
    rw [div_eq_mul_inv k 2, Real.mul_rpow hk.le (by positivity), Real.inv_rpow two_pos.le]
    calc k ^ (-ν) * (k ^ ν * (2 ^ ν)⁻¹ / Real.Gamma (ν + 1))
        = (k ^ (-ν) * k ^ ν) * (2 ^ (-ν) / Real.Gamma (ν + 1)) := by
          rw [Real.rpow_neg two_pos.le]; ring
      _ = 2 ^ (-ν) / Real.Gamma (ν + 1) := by
          rw [← Real.rpow_add hk, neg_add_cancel, Real.rpow_zero, one_mul]
  calc k ^ (-ν) * ‖∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (k * r) * r ^ (ν + 1)‖
      ≤ k ^ (-ν) * ∫ r in Set.Ioi (0 : ℝ),
          ((k / 2) ^ ν / Real.Gamma (ν + 1)) * (|f r| * r ^ (2 * ν + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hk.le _)
    _ = (2 ^ (-ν) / Real.Gamma (ν + 1)) * ∫ r in Set.Ioi (0 : ℝ), |f r| * r ^ (2 * ν + 1) := by
        rw [integral_const_mul, ← mul_assoc, hconst]

private lemma abs_rpow_neg_mul_besselJ_le_linear {ν : ℝ} (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : ℝ}, 0 < z → |z ^ (-ν) * Real.besselJ ν z| ≤ C * (1 + z) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le hν
  refine ⟨C, hC_pos, fun {z} hz ↦ (hC_bd z hz).trans ?_⟩
  have h1z : (1 : ℝ) ≤ 1 + z := by linarith
  have hexp : -ν - 1 / 2 ≤ (1 : ℝ) := by linarith
  have hrpow : (1 + z) ^ (-ν - 1 / 2) ≤ (1 + z) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1z hexp
  rw [Real.rpow_one] at hrpow
  exact mul_le_mul_of_nonneg_left hrpow hC_pos.le

private lemma ofReal_modifiedHankelTransform_eq_hankelIntegral1D {ν k : ℝ} (hk : 0 < k)
    (f : ℝ → ℝ) :
    (modifiedHankelTransform ν f k : ℂ) =
      hankelIntegral1D (2 * ν + 1) (fun r ↦ (f r : ℂ)) k := by
  have hcast : ((∫ r in Set.Ioi (0 : ℝ), f r * Real.besselJ ν (k * r) * r ^ (ν + 1) : ℝ) : ℂ) =
      ∫ r in Set.Ioi (0 : ℝ), ((f r * Real.besselJ ν (k * r) * r ^ (ν + 1) : ℝ) : ℂ) :=
    integral_ofReal.symm
  rw [modifiedHankelTransform_apply, Complex.ofReal_mul, hcast, hankelIntegral1D_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hkr : r * k ≠ 0 := (mul_pos hr0 hk).ne'
  rw [hankelKernel1D_of_ne_zero (2 * ν + 1) hkr]
  have hα1 : (2 * ν + 1 - 1) / 2 = ν := by ring
  have hα2 : -(2 * ν + 1 - 1) / 2 = -ν := by ring
  rw [hα1, hα2, Real.mul_rpow hr0.le hk.le, mul_comm r k]
  push_cast
  have hrpow : ((r ^ (-ν) : ℝ) : ℂ) * ((r ^ (2 * ν + 1) : ℝ) : ℂ) = ((r ^ (ν + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hr0]
    congr 2; ring
  calc ((k ^ (-ν) : ℝ) : ℂ) *
        (((f r : ℂ) * ((Real.besselJ ν (k * r) : ℝ) : ℂ)) * ((r ^ (ν + 1) : ℝ) : ℂ))
      = (f r : ℂ) * (((k ^ (-ν) : ℝ) : ℂ) *
          (((Real.besselJ ν (k * r) : ℝ) : ℂ) * ((r ^ (ν + 1) : ℝ) : ℂ))) := by ring
    _ = (f r : ℂ) * (((k ^ (-ν) : ℝ) : ℂ) *
          (((Real.besselJ ν (k * r) : ℝ) : ℂ) *
            (((r ^ (-ν) : ℝ) : ℂ) * ((r ^ (2 * ν + 1) : ℝ) : ℂ)))) := by rw [hrpow]
    _ = (f r : ℂ) *
          ((((r ^ (-ν) : ℝ) : ℂ) * ((k ^ (-ν) : ℝ) : ℂ)) *
            ((Real.besselJ ν (k * r) : ℝ) : ℂ)) *
          ((r ^ (2 * ν + 1) : ℝ) : ℂ) := by ring

private lemma ae_Ioi_of_ae_besselMeasure1DSub {α : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ r : PosHalfLine ∂(besselMeasure1DSub α), P r.val) :
    ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), P r := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have himg_meas : MeasurableSet (Subtype.val '' N) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hN_meas
  rw [besselMeasure1DSub_apply α hN_meas, besselMeasure1D_def,
    withDensity_apply _ himg_meas] at hN_null
  have hdens_meas : Measurable fun a : ℝ ↦ if 0 < a then ENNReal.ofReal (a ^ α) else 0 :=
    Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α))
      measurable_const
  have hvol_img : volume (Subtype.val '' N) = 0 := by
    rw [setLIntegral_eq_zero_iff himg_meas hdens_meas] at hN_null
    by_contra hne
    have hcontra : ∀ᵐ r ∂volume, r ∉ Subtype.val '' N := by
      filter_upwards [hN_null] with r hr hmem
      rcases hmem with ⟨r₀, _, rfl⟩
      have hpos : (if 0 < r₀.val then ENNReal.ofReal (r₀.val ^ α) else 0) ≠ 0 := by
        simp [mem_Ioi.mp r₀.prop, Real.rpow_pos_of_pos (mem_Ioi.mp r₀.prop) α]
      exact hpos (hr ⟨r₀, ‹_›, rfl⟩)
    rw [ae_iff] at hcontra
    simp only [Classical.not_not] at hcontra
    exact hne hcontra
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null (fun r ⟨hr_not, hr_pos⟩ ↦ ?_) hvol_img
  exact ⟨⟨r, hr_pos⟩, hN_sub hr_not, rfl⟩

private lemma ae_besselMeasure1DSub_of_ae_Ioi {α : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), P r) :
    ∀ᵐ r : PosHalfLine ∂(besselMeasure1DSub α), P r.val := by
  rw [ae_iff] at hP ⊢
  rw [Measure.restrict_apply' measurableSet_Ioi] at hP
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null hP
  have hpre_meas : MeasurableSet (Subtype.val ⁻¹' S : Set PosHalfLine) :=
    continuous_subtype_val.measurable hS_meas
  refine measure_mono_null (s := {r : PosHalfLine | ¬P r.val})
    (t := Subtype.val ⁻¹' S) (fun r hr ↦ hS_sub ⟨hr, r.prop⟩) ?_
  rw [besselMeasure1DSub_apply α hpre_meas, besselMeasure1D_def,
    withDensity_apply _
      ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hpre_meas)]
  exact setLIntegral_measure_zero _ _
    (measure_mono_null (Set.image_preimage_subset Subtype.val S) hS_null)

private lemma integrable_besselMeasure1DSub_of_integrableOn_Ioi {α : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun k ↦ f k * k ^ α) (Set.Ioi 0)) :
    Integrable (fun k : PosHalfLine ↦ f k.val) (besselMeasure1DSub α) := by
  set m := hf.aestronglyMeasurable
  let φ : ℝ → ℝ := fun k ↦ m.mk (fun t ↦ f t * t ^ α) k * k ^ (-α)
  have hφ_meas : Measurable φ :=
    m.measurable_mk.mul (measurable_id.pow_const (-α))
  have hφ_ae_ioi : ∀ᵐ k ∂volume.restrict (Set.Ioi (0 : ℝ)), φ k = f k := by
    filter_upwards [m.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with k hk_eq hk
    have hk0 : 0 < k := mem_Ioi.mp hk
    dsimp [φ]
    rw [← hk_eq, mul_assoc, ← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero, mul_one]
  have hφ_int : Integrable (fun k : PosHalfLine ↦ φ k.val) (besselMeasure1DSub α) := by
    refine ⟨(hφ_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hmeas_norm : Measurable fun x : ℝ ↦ ENNReal.ofReal ‖φ x‖ :=
      ENNReal.measurable_ofReal.comp (measurable_norm.comp hφ_meas)
    rw [lintegral_besselMeasure1DSub_eq_setLIntegral α (f := fun x ↦ ENNReal.ofReal ‖φ x‖)
      hmeas_norm]
    have hcongr : ∀ᵐ k ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ENNReal.ofReal (k ^ α) * ENNReal.ofReal ‖φ k‖ = ENNReal.ofReal ‖f k * k ^ α‖ := by
      filter_upwards [hφ_ae_ioi, ae_restrict_mem measurableSet_Ioi] with k hφk hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      rw [hφk, ← ENNReal.ofReal_mul (Real.rpow_nonneg hk0.le _), Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 α), mul_comm]
    rw [lintegral_congr_ae hcongr]
    have hfi := hf.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_norm] at hfi
  exact hφ_int.congr (ae_besselMeasure1DSub_of_ae_Ioi hφ_ae_ioi)

private lemma continuousOn_besselJ_mul_right {ν x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun k : ℝ ↦ Real.besselJ ν (x * k)) (Set.Ioi 0) :=
  fun _ hk ↦ ((Real.hasDerivAt_besselJ ν (mul_pos hx (mem_Ioi.mp hk))).continuousAt
    ).comp_continuousWithinAt (continuous_const.mul continuous_id).continuousWithinAt

private lemma continuousOn_modifiedHankelTransform {ν : ℝ} (hν : -1 < ν) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun k ↦ g k * (1 + k) * k ^ (2 * ν + 1)) (Set.Ioi 0)) :
    ContinuousOn (modifiedHankelTransform ν g) (Set.Ioi 0) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := abs_rpow_neg_mul_besselJ_le_linear hν
  have hint_pos : IntegrableOn (fun k ↦ |g k| * (1 + k) * k ^ (2 * ν + 1)) (Set.Ioi 0) := by
    have hnorm : IntegrableOn (fun k ↦ ‖g k * (1 + k) * k ^ (2 * ν + 1)‖) (Set.Ioi 0) :=
      hg_int.norm
    refine IntegrableOn.congr_fun hnorm (fun k hk ↦ ?_) measurableSet_Ioi
    have hk0 : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < 1 + k by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hk0 _)]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
    have hm := hg_int.aestronglyMeasurable
    have hinv : Measurable fun k : ℝ ↦ ((1 + k) * k ^ (2 * ν + 1))⁻¹ :=
      ((measurable_const.add measurable_id).mul (measurable_id.pow_const (2 * ν + 1))).inv
    refine (hm.mul hinv.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := mem_Ioi.mp hk
    have hne : (1 + k) * k ^ (2 * ν + 1) ≠ 0 :=
      mul_ne_zero (by linarith) (Real.rpow_pos_of_pos hk0 _).ne'
    dsimp only [Pi.mul_apply]
    calc g k * (1 + k) * k ^ (2 * ν + 1) * ((1 + k) * k ^ (2 * ν + 1))⁻¹
        = g k * (((1 + k) * k ^ (2 * ν + 1)) * ((1 + k) * k ^ (2 * ν + 1))⁻¹) := by ring
      _ = g k := by rw [mul_inv_cancel₀ hne, mul_one]
  have hrpow_meas : AEStronglyMeasurable (fun k : ℝ ↦ k ^ (ν + 1)) (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.pow_const (ν + 1)).aestronglyMeasurable
  have hint_cont : ContinuousOn
      (fun x ↦ ∫ k in Set.Ioi (0 : ℝ), g k * Real.besselJ ν (x * k) * k ^ (ν + 1))
      (Set.Ioi 0) := by
    intro x₀ hx₀
    obtain ⟨a, ha0, hax₀⟩ := exists_between (mem_Ioi.mp hx₀)
    set b : ℝ := x₀ + 1
    set M : ℝ := max (a ^ ν) (b ^ ν) * C * max 1 b
    have hM_nn : 0 ≤ M := by
      have : 0 ≤ max (a ^ ν) (b ^ ν) := le_max_of_le_left (Real.rpow_nonneg ha0.le _)
      positivity
    let F : ℝ → ℝ → ℝ := fun x k ↦ g k * Real.besselJ ν (x * k) * k ^ (ν + 1)
    let B : ℝ → ℝ := fun k ↦ M * (|g k| * (1 + k) * k ^ (2 * ν + 1))
    have hdom : ContinuousOn (fun x ↦ ∫ k in Set.Ioi (0 : ℝ), F x k) (Set.Ioo a b) := by
      refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (bound := B) ?_ ?_ (hint_pos.const_mul M) ?_
      · intro x hx
        have hx0 : 0 < x := lt_trans ha0 hx.1
        exact (hg_meas.mul ((continuousOn_besselJ_mul_right hx0).aestronglyMeasurable
          measurableSet_Ioi)).mul hrpow_meas
      · intro x hx
        have hx0 : 0 < x := lt_trans ha0 hx.1
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hk0 : 0 < k := mem_Ioi.mp hk
        have hJ := hC_bd (mul_pos hx0 hk0)
        rw [Real.mul_rpow hx0.le hk0.le] at hJ
        have hxν_le : x ^ ν ≤ max (a ^ ν) (b ^ ν) := by
          rcases le_total ν 0 with hν_le | hν_ge
          · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha0 hx.1.le hν_le)
          · exact le_max_of_le_right (Real.rpow_le_rpow hx0.le hx.2.le hν_ge)
        have h1xk : 1 + x * k ≤ max 1 b * (1 + k) := by
          have : x * k ≤ b * k := mul_le_mul_of_nonneg_right hx.2.le hk0.le
          have h1 : 1 ≤ max 1 b := le_max_left 1 b
          have hb : b ≤ max 1 b := le_max_right 1 b
          nlinarith
        have hcancel : x ^ ν * k ^ ν * (x ^ (-ν) * k ^ (-ν) * |Real.besselJ ν (x * k)|) =
            |Real.besselJ ν (x * k)| := by
          calc x ^ ν * k ^ ν * (x ^ (-ν) * k ^ (-ν) * |Real.besselJ ν (x * k)|)
              = (x ^ ν * x ^ (-ν)) * (k ^ ν * k ^ (-ν)) * |Real.besselJ ν (x * k)| := by ring
            _ = |Real.besselJ ν (x * k)| := by
                rw [← Real.rpow_add hx0, ← Real.rpow_add hk0, add_neg_cancel,
                  Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
        have hJ2 : |Real.besselJ ν (x * k)| ≤ x ^ ν * C * (1 + x * k) * k ^ ν := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
            abs_of_pos (Real.rpow_pos_of_pos hk0 _)] at hJ
          have hmul := mul_le_mul_of_nonneg_left hJ
            (mul_nonneg (Real.rpow_pos_of_pos hx0 ν).le (Real.rpow_pos_of_pos hk0 ν).le)
          rw [hcancel] at hmul
          linarith
        have hk_pow : k ^ ν * k ^ (ν + 1) = k ^ (2 * ν + 1) := by
          rw [← Real.rpow_add hk0]; congr 1; ring
        dsimp only [F, B, M]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 _)]
        calc |g k| * |Real.besselJ ν (x * k)| * k ^ (ν + 1)
            ≤ |g k| * (x ^ ν * C * (1 + x * k) * k ^ ν) * k ^ (ν + 1) := by gcongr
          _ = |g k| * (x ^ ν * C * (1 + x * k)) * k ^ (2 * ν + 1) := by
              rw [mul_assoc |g k|, mul_assoc (x ^ ν * C * (1 + x * k)), hk_pow]; ring
          _ ≤ |g k| * (max (a ^ ν) (b ^ ν) * C * (max 1 b * (1 + k))) * k ^ (2 * ν + 1) := by
              gcongr
          _ = max (a ^ ν) (b ^ ν) * C * max 1 b * (|g k| * (1 + k) * k ^ (2 * ν + 1)) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hk0 : 0 < k := mem_Ioi.mp hk
        intro x hx
        have hcont_x : ContinuousAt (fun t : ℝ ↦ Real.besselJ ν (t * k)) x :=
          ContinuousAt.comp (g := Real.besselJ ν) (f := fun t : ℝ ↦ t * k)
            ((Real.hasDerivAt_besselJ ν (mul_pos (lt_trans ha0 hx.1) hk0)).continuousAt)
            (continuousAt_id.mul continuousAt_const)
        exact ((continuousAt_const.mul hcont_x).mul continuousAt_const).continuousWithinAt
    exact (hdom.continuousAt (Ioo_mem_nhds hax₀ (by dsimp [b]; linarith))).continuousWithinAt
  exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul hint_cont

private lemma compact_pos_support_bounds {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (hf_pos : tsupport f ⊆ Set.Ioi 0) :
    ∃ r₀ R : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧ ∀ r : ℝ, r < r₀ ∨ R < r → f r = 0 := by
  have hcomp : IsCompact (tsupport f) := hf_supp
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := hcomp.exists_isMinOn hne continuousOn_id
    obtain ⟨R₁, hR₁⟩ := hcomp.bddAbove
    have hr₁_pos : 0 < r₁ := hf_pos hr₁_mem
    refine ⟨r₁ / 2, max R₁ r₁, half_pos hr₁_pos, le_max_of_le_right (by linarith), fun r hr ↦ ?_⟩
    have hnot : r ∉ tsupport f := by
      intro hmem
      have hr₁_le : r₁ ≤ r := isMinOn_iff.mp hr₁_min r hmem
      rcases hr with hlt | hgt
      · linarith
      · linarith [hR₁ hmem, le_max_left R₁ r₁]
    exact image_eq_zero_of_notMem_tsupport hnot
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 2, zero_lt_one, by norm_num, fun r _ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by simp [hne])

private lemma hasCompactSupport_posHalfLine_ofReal {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (hf_pos : tsupport f ⊆ Set.Ioi 0) :
    HasCompactSupport (fun r : PosHalfLine ↦ (f r.val : ℂ)) := by
  obtain ⟨r₀, R, hr₀, _, hf_vanish⟩ := compact_pos_support_bounds hf_supp hf_pos
  have hsub : Function.support (fun r : PosHalfLine ↦ (f r.val : ℂ)) ⊆
      Subtype.val ⁻¹' Set.Icc r₀ R := by
    intro r hr
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hr
    simp only [mem_preimage, mem_Icc]
    by_contra hnot
    push Not at hnot
    by_cases hlt : r.val < r₀
    · exact hr (hf_vanish r.val (Or.inl hlt))
    · exact hr (hf_vanish r.val (Or.inr (hnot (le_of_not_gt hlt))))
  have hsub_ioi : Set.Icc r₀ R ⊆ Set.Ioi (0 : ℝ) := fun _ hz ↦ lt_of_lt_of_le hr₀ hz.1
  have hcomp_pre : IsCompact (Subtype.val ⁻¹' Set.Icc r₀ R : Set PosHalfLine) :=
    (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      (by rw [Subtype.image_preimage_coe, inter_eq_right.mpr hsub_ioi]; exact isCompact_Icc)
  exact HasCompactSupport.of_support_subset_isCompact hcomp_pre hsub

/-- **Involutivity of the modified Hankel transform**: for `-1 < ν`, a continuous compactly
supported function `f : ℝ → ℝ` with `tsupport f ⊆ Set.Ioi 0` whose modified Hankel transform
belongs to `L¹((0, ∞), (1 + k) k^(2ν + 1) dk)`, and `0 < x`,
`modifiedHankelTransform ν (modifiedHankelTransform ν f) x = f x`. -/
theorem modifiedHankelTransform_involutive {ν : ℝ} (hν : -1 < ν) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hf_pos : tsupport f ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn (fun k ↦ modifiedHankelTransform ν f k * (1 + k) * k ^ (2 * ν + 1))
      (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    modifiedHankelTransform ν (modifiedHankelTransform ν f) x = f x := by
  set α : ℝ := 2 * ν + 1
  have hα : -1 < α := by dsimp [α]; linarith
  have hsf : SigmaFinite (besselMeasure1DSub α) := sigmaFinite_besselMeasure1DSub hα
  obtain ⟨_, R, _, _, hf_vanish⟩ := compact_pos_support_bounds hf_supp hf_pos
  let fC : PosHalfLine → ℂ := fun r ↦ (f r.val : ℂ)
  have hfC_cont : Continuous fC :=
    Complex.continuous_ofReal.comp (hf_cont.comp continuous_subtype_val)
  have hfC_supp : HasCompactSupport fC :=
    hasCompactSupport_posHalfLine_ofReal hf_supp hf_pos
  have : IsLocallyFiniteMeasure (besselMeasure1DSub α) :=
    isLocallyFiniteMeasure_besselMeasure1DSub hα
  have hfC_int : Integrable fC (besselMeasure1DSub α) :=
    hfC_cont.integrable_of_hasCompactSupport hfC_supp
  have hfC_mem : MemLp fC 2 (besselMeasure1DSub α) :=
    hfC_cont.memLp_of_hasCompactSupport hfC_supp
  let F : Lp ℂ 2 (besselMeasure1DSub α) := hfC_mem.toLp fC
  have hF_ae : ⇑F =ᵐ[besselMeasure1DSub α] fC := hfC_mem.coeFn_toLp
  have hF_int : Integrable (F : PosHalfLine → ℂ) (besselMeasure1DSub α) :=
    hfC_int.congr hF_ae.symm
  have hF_supp : ∀ᵐ r : PosHalfLine ∂(besselMeasure1DSub α), R < r.val → F r = 0 := by
    filter_upwards [hF_ae] with r hr hgt
    rw [hr]
    simp [fC, hf_vanish r.val (Or.inr hgt)]
  let g : ℝ → ℝ := modifiedHankelTransform ν f
  let gC : PosHalfLine → ℂ := fun k ↦ (g k.val : ℂ)
  have hHF_ae : ⇑(hankelTransform1D α hα F) =ᵐ[besselMeasure1DSub α] gC := by
    have hF_ioi : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
        (if hr : 0 < r then F ⟨r, hr⟩ else 0) = (f r : ℂ) := by
      filter_upwards [ae_Ioi_of_ae_besselMeasure1DSub
        (P := fun r ↦ (if hr : 0 < r then F ⟨r, hr⟩ else 0) = (f r : ℂ))
        (hF_ae.mono fun r hr ↦ by simp [mem_Ioi.mp r.prop, hr, fC])] with r hr_eq
      exact hr_eq
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport hα F hF_int hF_supp]
      with k hk_eq
    rw [hk_eq, show gC k = (modifiedHankelTransform ν f k.val : ℂ) from rfl,
      ofReal_modifiedHankelTransform_eq_hankelIntegral1D (mem_Ioi.mp k.prop) f,
      hankelIntegral1D_def, hankelIntegral1D_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_ioi] with r hr_eq
    exact congrArg (fun z : ℂ ↦ z * (hankelKernel1D α (r * k.val) : ℂ) * ((r ^ α : ℝ) : ℂ)) hr_eq
  let h : ℝ → ℝ := modifiedHankelTransform ν g
  let hC : PosHalfLine → ℂ := fun y ↦ (h y.val : ℂ)
  obtain ⟨Ck, hCk_pos, hCk_bd⟩ := abs_rpow_neg_mul_besselJ_le_linear hν
  have hg_1k_int : Integrable (fun k : PosHalfLine ↦ |g k.val| * (1 + k.val))
      (besselMeasure1DSub α) := by
    refine integrable_besselMeasure1DSub_of_integrableOn_Ioi (α := α)
      (f := fun k ↦ |g k| * (1 + k)) ?_
    refine IntegrableOn.congr_fun hg_int.norm (fun k hk ↦ ?_) measurableSet_Ioi
    have hk0 : 0 < k := mem_Ioi.mp hk
    change ‖g k * (1 + k) * k ^ α‖ = |g k| * (1 + k) * k ^ α
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < 1 + k by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hk0 _)]
  have hkern_bd (y k : PosHalfLine) :
      |hankelKernel1D α (y.val * k.val)| ≤ Ck * (1 + k.val) * Real.exp (1 * y.val) := by
    have hy0 : 0 < y.val := mem_Ioi.mp y.prop
    have hk0 : 0 < k.val := mem_Ioi.mp k.prop
    have hyk0 : 0 < y.val * k.val := mul_pos hy0 hk0
    rw [hankelKernel1D_of_ne_zero α hyk0.ne',
      show (α - 1) / 2 = ν by dsimp [α]; ring,
      show -(α - 1) / 2 = -ν by dsimp [α]; ring]
    have h1 : 1 + y.val * k.val ≤ (1 + k.val) * (1 + y.val) := by nlinarith
    have h2 : 1 + y.val ≤ Real.exp (1 * y.val) := by
      rw [one_mul, add_comm]; exact Real.add_one_le_exp y.val
    calc |(y.val * k.val) ^ (-ν) * Real.besselJ ν (y.val * k.val)|
        ≤ Ck * (1 + y.val * k.val) := hCk_bd hyk0
      _ ≤ Ck * ((1 + k.val) * (1 + y.val)) := mul_le_mul_of_nonneg_left h1 hCk_pos.le
      _ ≤ Ck * ((1 + k.val) * Real.exp (1 * y.val)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) hCk_pos.le
      _ = Ck * (1 + k.val) * Real.exp (1 * y.val) := by ring
  have hhC_cont : Continuous hC :=
    Complex.continuous_ofReal.comp ((continuousOn_modifiedHankelTransform hν hg_int).comp_continuous
      continuous_subtype_val fun y ↦ y.prop)
  have hhCy_eq (y : PosHalfLine) :
      hC y = ∫ k : PosHalfLine, gC k * (hankelKernel1D α (k.val * y.val) : ℂ)
        ∂(besselMeasure1DSub α) := by
    have hy0 : 0 < y.val := mem_Ioi.mp y.prop
    dsimp [hC]
    rw [ofReal_modifiedHankelTransform_eq_hankelIntegral1D hy0 g, hankelIntegral1D_def,
      integral_besselMeasure1DSub_eq_setIntegral α
        (fun k ↦ (g k : ℂ) * (hankelKernel1D α (k * y.val) : ℂ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [Complex.real_smul]; ring
  set M0 : ℝ := Ck * ∫ k : PosHalfLine, |g k.val| * (1 + k.val) ∂(besselMeasure1DSub α)
  have hhC_bound : ∀ y : PosHalfLine, ‖hC y‖ ≤ M0 * Real.exp (1 * y.val) := by
    intro y
    rw [hhCy_eq y]
    have hdom_k : Integrable (fun k : PosHalfLine ↦
        Ck * Real.exp (1 * y.val) * (|g k.val| * (1 + k.val))) (besselMeasure1DSub α) :=
      hg_1k_int.const_mul _
    have hpt_k : ∀ k : PosHalfLine,
        ‖gC k * (hankelKernel1D α (k.val * y.val) : ℂ)‖ ≤
          Ck * Real.exp (1 * y.val) * (|g k.val| * (1 + k.val)) := by
      intro k
      simp only [gC, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm k.val y.val]
      have hbd := hkern_bd y k
      calc |g k.val| * |hankelKernel1D α (y.val * k.val)|
          ≤ |g k.val| * (Ck * (1 + k.val) * Real.exp (1 * y.val)) :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = Ck * Real.exp (1 * y.val) * (|g k.val| * (1 + k.val)) := by ring
    calc ‖∫ k : PosHalfLine, gC k * (hankelKernel1D α (k.val * y.val) : ℂ)
            ∂(besselMeasure1DSub α)‖
        ≤ ∫ k : PosHalfLine, Ck * Real.exp (1 * y.val) * (|g k.val| * (1 + k.val))
            ∂(besselMeasure1DSub α) :=
          norm_integral_le_of_norm_le hdom_k (ae_of_all _ hpt_k)
      _ = M0 * Real.exp (1 * y.val) := by
          rw [integral_const_mul]; dsimp [M0]; ring
  have heq (n : ℕ) :
      ∫ y : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) * hC y ∂(besselMeasure1DSub α) =
        ∫ y : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) * F y ∂(besselMeasure1DSub α) := by
    have hL1_lag := integrable_abs_laguerreBesselFun_mul_exp hα n 1
    have hbd_prod (y k : PosHalfLine) :
        ‖(laguerreBesselFun α n y.val : ℂ) *
            (gC k * (hankelKernel1D α (k.val * y.val) : ℂ))‖ ≤
          (Ck * (|laguerreBesselFun α n y.val| * Real.exp (1 * y.val))) *
            (|g k.val| * (1 + k.val)) := by
      simp only [gC, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm k.val y.val]
      have hbd := hkern_bd y k
      have hnn : 0 ≤ |laguerreBesselFun α n y.val| * |g k.val| := by positivity
      calc |laguerreBesselFun α n y.val| * (|g k.val| * |hankelKernel1D α (y.val * k.val)|)
          = (|laguerreBesselFun α n y.val| * |g k.val|) * |hankelKernel1D α (y.val * k.val)| := by
            ring
        _ ≤ (|laguerreBesselFun α n y.val| * |g k.val|) *
              (Ck * (1 + k.val) * Real.exp (1 * y.val)) :=
            mul_le_mul_of_nonneg_left hbd hnn
        _ = (Ck * (|laguerreBesselFun α n y.val| * Real.exp (1 * y.val))) *
              (|g k.val| * (1 + k.val)) := by ring
    have hfub_int : Integrable (fun p : PosHalfLine × PosHalfLine ↦
        (laguerreBesselFun α n p.1.val : ℂ) *
          (gC p.2 * (hankelKernel1D α (p.2.val * p.1.val) : ℂ)))
        ((besselMeasure1DSub α).prod (besselMeasure1DSub α)) := by
      have hgC_meas : AEStronglyMeasurable gC (besselMeasure1DSub α) :=
        (Lp.aestronglyMeasurable (hankelTransform1D α hα F)).congr hHF_ae
      have hsm : AEStronglyMeasurable (fun p : PosHalfLine × PosHalfLine ↦
          (laguerreBesselFun α n p.1.val : ℂ) *
            (gC p.2 * (hankelKernel1D α (p.2.val * p.1.val) : ℂ)))
          ((besselMeasure1DSub α).prod (besselMeasure1DSub α)) :=
        ((Complex.continuous_ofReal.comp ((continuous_laguerreBesselFun α n).comp
          (continuous_subtype_val.comp continuous_fst))).aestronglyMeasurable).mul
          ((hgC_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            ((Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D α).comp
              ((continuous_subtype_val.comp continuous_snd).measurable.mul
                (continuous_subtype_val.comp continuous_fst).measurable))).aestronglyMeasurable))
      rw [integrable_prod_iff hsm]
      refine ⟨ae_of_all _ fun y ↦ (hg_1k_int.const_mul _).mono' ?_
        (ae_of_all _ fun k ↦ hbd_prod y k), ?_⟩
      · have hkern_meas_y : AEStronglyMeasurable
            (fun k : PosHalfLine ↦ (hankelKernel1D α (k.val * y.val) : ℂ))
            (besselMeasure1DSub α) :=
          (Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D α).comp
            (continuous_subtype_val.measurable.mul_const y.val))).aestronglyMeasurable
        exact (aestronglyMeasurable_const (b := (laguerreBesselFun α n y.val : ℂ))).mul
          (hgC_meas.mul hkern_meas_y)
      set B1 : ℝ := Ck * ∫ k : PosHalfLine, |g k.val| * (1 + k.val) ∂(besselMeasure1DSub α)
      refine (hL1_lag.const_mul B1).mono' hsm.norm.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ k : PosHalfLine, ‖(laguerreBesselFun α n y.val : ℂ) *
              (gC k * (hankelKernel1D α (k.val * y.val) : ℂ))‖ ∂(besselMeasure1DSub α)
          ≤ ∫ k : PosHalfLine, (Ck * (|laguerreBesselFun α n y.val| * Real.exp (1 * y.val))) *
              (|g k.val| * (1 + k.val)) ∂(besselMeasure1DSub α) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hg_1k_int.const_mul _)
              (ae_of_all _ fun k ↦ hbd_prod y k)
        _ = B1 * (|laguerreBesselFun α n y.val| * Real.exp (1 * y.val)) := by
            rw [integral_const_mul]; dsimp [B1]; ring
    have hfub := integral_prod_symm _ hfub_int
    rw [integral_prod _ hfub_int] at hfub
    have hlhs : ∫ y : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) * hC y
          ∂(besselMeasure1DSub α) =
        ∫ y : PosHalfLine, ∫ k : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) *
          (gC k * (hankelKernel1D α (k.val * y.val) : ℂ)) ∂(besselMeasure1DSub α)
          ∂(besselMeasure1DSub α) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hhCy_eq y, ← integral_const_mul]
    rw [hlhs, hfub]
    have hinner_k : ∫ k : PosHalfLine, ∫ y : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) *
          (gC k * (hankelKernel1D α (k.val * y.val) : ℂ)) ∂(besselMeasure1DSub α)
          ∂(besselMeasure1DSub α) =
        ∫ k : PosHalfLine, (hankelTransform1D α hα F) k *
          ((-1 : ℂ) ^ n * (laguerreBesselFun α n k.val : ℂ)) ∂(besselMeasure1DSub α) := by
      have h1 : (fun k : PosHalfLine ↦ ∫ y : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) *
            (gC k * (hankelKernel1D α (k.val * y.val) : ℂ)) ∂(besselMeasure1DSub α)) =
          fun k : PosHalfLine ↦ gC k * ((-1 : ℂ) ^ n * (laguerreBesselFun α n k.val : ℂ)) := by
        ext k
        have hcomm : (fun y : PosHalfLine ↦ (laguerreBesselFun α n y.val : ℂ) *
              (gC k * (hankelKernel1D α (k.val * y.val) : ℂ))) =
            fun y : PosHalfLine ↦ gC k * ((laguerreBesselFun α n y.val : ℂ) *
              (hankelKernel1D α (y.val * k.val) : ℂ)) := by
          ext y; rw [mul_comm k.val y.val]; ring
        rw [hcomm, integral_const_mul, integral_besselMeasure1DSub_eq_setIntegral α
          (fun y ↦ (laguerreBesselFun α n y : ℂ) * (hankelKernel1D α (y * k.val) : ℂ))]
        have hre : (fun y : ℝ ↦ (y ^ α) • ((laguerreBesselFun α n y : ℂ) *
            (hankelKernel1D α (y * k.val) : ℂ))) =
            fun y : ℝ ↦ (laguerreBesselFun α n y : ℂ) * (hankelKernel1D α (y * k.val) : ℂ) *
              ((y ^ α : ℝ) : ℂ) := by
          ext y; rw [Complex.real_smul]; ring
        rw [hre, ← hankelIntegral1D_def,
          hankelIntegral1D_laguerreBesselFun hα n (mem_Ioi.mp k.prop).le]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hHF_ae] with k hk
      rw [hk]
    rw [hinner_k]
    have hsym := inner_hankelTransform1D hα (hankelTransform1D α hα F) (laguerreBesselBasis α hα n)
    rw [hankelTransform1D_involutive hα, hankelTransform1D_laguerreBesselBasis hα] at hsym
    have hL2_1 : inner ℂ (hankelTransform1D α hα F) ((-1 : ℂ) ^ n • laguerreBesselBasis α hα n) =
        ∫ k : PosHalfLine, (hankelTransform1D α hα F) k *
          ((-1 : ℂ) ^ n * (laguerreBesselFun α n k.val : ℂ)) ∂(besselMeasure1DSub α) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ n) (laguerreBesselBasis α hα n),
        coeFn_laguerreBesselBasis hα n, hHF_ae] with k hsmul hbas hgk
      rw [RCLike.inner_apply, hsmul, Pi.smul_apply, hbas, smul_eq_mul, hgk]
      dsimp only [gC]
      rw [Complex.conj_ofReal, mul_comm]
    have hL2_2 : inner ℂ F (laguerreBesselBasis α hα n) =
        ∫ y : PosHalfLine, (laguerreBesselFun α n y.val : ℂ) * F y ∂(besselMeasure1DSub α) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_laguerreBesselBasis hα n, hF_ae] with y hbas hfy
      rw [RCLike.inner_apply, hbas, hfy]
      dsimp only [fC]
      rw [Complex.conj_ofReal]
    rw [← hL2_1, ← hsym, hL2_2]
  have hhC_ae_F : hC =ᵐ[besselMeasure1DSub α] F :=
    eq_ae_of_integral_laguerreBesselFun_eq hα hhC_cont.aestronglyMeasurable
      (ae_of_all _ hhC_bound) F heq
  have hhC_ae_fC : hC =ᵐ[besselMeasure1DSub α] fC := hhC_ae_F.trans hF_ae
  have : Measure.IsOpenPosMeasure (besselMeasure1DSub α) := isOpenPosMeasure_besselMeasure1DSub hα
  have hhC_eq : hC = fC := (hhC_cont.ae_eq_iff_eq (besselMeasure1DSub α) hfC_cont).mp hhC_ae_fC
  exact Complex.ofReal_injective (congr_fun hhC_eq ⟨x, hx⟩)

/-- **Involutivity of the modified Hankel transform** in the range `-1 / 2 ≤ ν` under the sharp
`L¹((0, ∞), k^(2ν + 1) dk)` decay assumption. -/
theorem modifiedHankelTransform_involutive_of_neg_half_le {ν : ℝ} (hν : -1 / 2 ≤ ν) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hf_pos : tsupport f ⊆ Set.Ioi 0)
    (hg_int : IntegrableOn (fun k ↦ modifiedHankelTransform ν f k * k ^ (2 * ν + 1)) (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    modifiedHankelTransform ν (modifiedHankelTransform ν f) x = f x := by
  set α : ℝ := 2 * ν + 1
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hα' : -1 < α := by linarith
  obtain ⟨_, R, _, _, hf_vanish⟩ := compact_pos_support_bounds hf_supp hf_pos
  let fC : PosHalfLine → ℂ := fun r ↦ (f r.val : ℂ)
  have hfC_cont : Continuous fC :=
    Complex.continuous_ofReal.comp (hf_cont.comp continuous_subtype_val)
  have hfC_supp : HasCompactSupport fC :=
    hasCompactSupport_posHalfLine_ofReal hf_supp hf_pos
  have : IsLocallyFiniteMeasure (besselMeasure1DSub α) :=
    isLocallyFiniteMeasure_besselMeasure1DSub hα'
  have hfC_int : Integrable fC (besselMeasure1DSub α) :=
    hfC_cont.integrable_of_hasCompactSupport hfC_supp
  have hfC_mem : MemLp fC 2 (besselMeasure1DSub α) :=
    hfC_cont.memLp_of_hasCompactSupport hfC_supp
  let F : Lp ℂ 2 (besselMeasure1DSub α) := hfC_mem.toLp fC
  have hF_ae : ⇑F =ᵐ[besselMeasure1DSub α] fC := hfC_mem.coeFn_toLp
  have hF_int : Integrable (F : PosHalfLine → ℂ) (besselMeasure1DSub α) :=
    hfC_int.congr hF_ae.symm
  have hF_supp : ∀ᵐ r : PosHalfLine ∂(besselMeasure1DSub α), R < r.val → F r = 0 := by
    filter_upwards [hF_ae] with r hr hgt
    rw [hr]; simp [fC, hf_vanish r.val (Or.inr hgt)]
  let g : ℝ → ℝ := modifiedHankelTransform ν f
  let gC : PosHalfLine → ℂ := fun k ↦ (g k.val : ℂ)
  have hHF_ae : ⇑(hankelTransform1D α hα' F) =ᵐ[besselMeasure1DSub α] gC := by
    have hF_ioi : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
        (if hr : 0 < r then F ⟨r, hr⟩ else 0) = (f r : ℂ) := by
      filter_upwards [ae_Ioi_of_ae_besselMeasure1DSub
        (P := fun r ↦ (if hr : 0 < r then F ⟨r, hr⟩ else 0) = (f r : ℂ))
        (hF_ae.mono fun r hr ↦ by simp [mem_Ioi.mp r.prop, hr, fC])] with r hr_eq
      exact hr_eq
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport hα' F hF_int hF_supp]
      with k hk_eq
    rw [hk_eq, show gC k = (modifiedHankelTransform ν f k.val : ℂ) from rfl,
      ofReal_modifiedHankelTransform_eq_hankelIntegral1D (mem_Ioi.mp k.prop) f,
      hankelIntegral1D_def, hankelIntegral1D_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_ioi] with r hr_eq
    exact congrArg (fun z : ℂ ↦ z * (hankelKernel1D α (r * k.val) : ℂ) * ((r ^ α : ℝ) : ℂ)) hr_eq
  let G : Lp ℂ 2 (besselMeasure1DSub α) := hankelTransform1D α hα' F
  have hG_int : Integrable (G : PosHalfLine → ℂ) (besselMeasure1DSub α) :=
    (integrable_besselMeasure1DSub_of_integrableOn_Ioi
      (f := modifiedHankelTransform ν f) hg_int).ofReal.congr hHF_ae.symm
  let hC : PosHalfLine → ℂ := fun y ↦ (modifiedHankelTransform ν g y.val : ℂ)
  have hHG_ae : ⇑(hankelTransform1D α hα' G) =ᵐ[besselMeasure1DSub α] hC := by
    have hG_ioi : ∀ᵐ k ∂volume.restrict (Set.Ioi (0 : ℝ)),
        (if hk : 0 < k then G ⟨k, hk⟩ else 0) = (g k : ℂ) := by
      filter_upwards [ae_Ioi_of_ae_besselMeasure1DSub
        (P := fun k ↦ (if hk : 0 < k then G ⟨k, hk⟩ else 0) = (g k : ℂ))
        (hHF_ae.mono fun k hk ↦ by simp [mem_Ioi.mp k.prop, G, hk, gC])] with k hk_eq
      exact hk_eq
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_nonneg hα G hG_int] with y hy_eq
    rw [hy_eq, show hC y = (modifiedHankelTransform ν g y.val : ℂ) from rfl,
      ofReal_modifiedHankelTransform_eq_hankelIntegral1D (mem_Ioi.mp y.prop) g,
      hankelIntegral1D_def, hankelIntegral1D_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_ioi] with k hk_eq
    exact congrArg (fun z : ℂ ↦ z * (hankelKernel1D α (k * y.val) : ℂ) * ((k ^ α : ℝ) : ℂ)) hk_eq
  have hGG_eq_F : hankelTransform1D α hα' G = F := hankelTransform1D_involutive hα' F
  have hhC_ae_fC : hC =ᵐ[besselMeasure1DSub α] fC := by
    refine hHG_ae.symm.trans ?_
    rw [hGG_eq_F]
    exact hF_ae
  set Ck : ℝ := (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
  have hCk_nn : 0 ≤ Ck := inv_nonneg.mpr
    (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le)
  have hhC_cont : Continuous hC := by
    rw [continuous_iff_continuousAt]
    intro y₀
    have hy₀ : 0 < y₀.val := mem_Ioi.mp y₀.prop
    obtain ⟨a, ha0, hay₀⟩ := exists_between hy₀
    set b : ℝ := y₀.val + 1
    set M : ℝ := max (a ^ ν) (b ^ ν) * Ck * max 1 (b ^ ν)
    have hM_nn : 0 ≤ M := by
      have : 0 ≤ max (a ^ ν) (b ^ ν) := le_max_of_le_left (Real.rpow_nonneg ha0.le _)
      have : 0 ≤ max 1 (b ^ ν) := le_max_of_le_left zero_le_one
      positivity
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
      have hm := hg_int.aestronglyMeasurable
      have hinv : Measurable fun k : ℝ ↦ (k ^ α)⁻¹ := (measurable_id.pow_const α).inv
      refine (hm.mul hinv.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := mem_Ioi.mp hk
      dsimp only [Pi.mul_apply]
      rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hk0 α).ne', mul_one]
    have hdom : ContinuousOn
        (fun y ↦ ∫ k in Set.Ioi (0 : ℝ), g k * Real.besselJ ν (y * k) * k ^ (ν + 1))
        (Set.Ioo a b) := by
      refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (bound := fun k ↦ M * |g k * k ^ α|) ?_ ?_ (hg_int.norm.const_mul M) ?_
      · intro y hy
        have hy0 : 0 < y := lt_trans ha0 hy.1
        exact (hg_meas.mul ((continuousOn_besselJ_mul_right hy0).aestronglyMeasurable
          measurableSet_Ioi)).mul (measurable_id.pow_const (ν + 1)).aestronglyMeasurable
      · intro y hy
        have hy0 : 0 < y := lt_trans ha0 hy.1
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hk0 : 0 < k := mem_Ioi.mp hk
        have hyk0 : 0 < y * k := mul_pos hy0 hk0
        have hkbd := abs_hankelKernel1D_le_const hα hyk0.le
        rw [hankelKernel1D_of_ne_zero α hyk0.ne',
          show (α - 1) / 2 = ν by dsimp [α]; ring,
          show -(α - 1) / 2 = -ν by dsimp [α]; ring,
          abs_mul, abs_of_pos (Real.rpow_pos_of_pos hyk0 _), Real.mul_rpow hy0.le hk0.le] at hkbd
        have hyν_le : y ^ ν ≤ max (a ^ ν) (b ^ ν) := by
          rcases le_total ν 0 with hν_le | hν_ge
          · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha0 hy.1.le hν_le)
          · exact le_max_of_le_right (Real.rpow_le_rpow hy0.le hy.2.le hν_ge)
        have hJ_le : |Real.besselJ ν (y * k)| ≤ max (a ^ ν) (b ^ ν) * Ck * k ^ ν := by
          have hyν_pos : 0 < y ^ ν := Real.rpow_pos_of_pos hy0 ν
          have hkν_pos : 0 < k ^ ν := Real.rpow_pos_of_pos hk0 ν
          have hmul := mul_le_mul_of_nonneg_left hkbd (mul_nonneg hyν_pos.le hkν_pos.le)
          have hcancel : y ^ ν * k ^ ν * (y ^ (-ν) * k ^ (-ν) * |Real.besselJ ν (y * k)|) =
              |Real.besselJ ν (y * k)| := by
            calc y ^ ν * k ^ ν * (y ^ (-ν) * k ^ (-ν) * |Real.besselJ ν (y * k)|)
                = (y ^ ν * y ^ (-ν)) * (k ^ ν * k ^ (-ν)) * |Real.besselJ ν (y * k)| := by ring
              _ = |Real.besselJ ν (y * k)| := by
                  rw [← Real.rpow_add hy0, ← Real.rpow_add hk0, add_neg_cancel,
                    Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
          rw [hcancel] at hmul
          calc |Real.besselJ ν (y * k)| ≤ y ^ ν * k ^ ν * Ck := by
                dsimp [Ck]; rw [show (α - 1) / 2 = ν by dsimp [α]; ring]; exact hmul
            _ = y ^ ν * Ck * k ^ ν := by ring
            _ ≤ max (a ^ ν) (b ^ ν) * Ck * k ^ ν := by gcongr
        have hk_pow : k ^ ν * k ^ (ν + 1) = k ^ α := by
          rw [← Real.rpow_add hk0]; dsimp [α]; congr 1; ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 _),
          abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 α)]
        have hbν_ge : 1 ≤ max 1 (b ^ ν) := le_max_left 1 _
        calc |g k| * |Real.besselJ ν (y * k)| * k ^ (ν + 1)
            ≤ |g k| * (max (a ^ ν) (b ^ ν) * Ck * k ^ ν) * k ^ (ν + 1) := by gcongr
          _ = max (a ^ ν) (b ^ ν) * Ck * 1 * (|g k| * k ^ α) := by
              rw [← hk_pow]; ring
          _ ≤ M * (|g k| * k ^ α) := by
              dsimp [M]; gcongr
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hk0 : 0 < k := mem_Ioi.mp hk
        intro y hy
        have hcont_y : ContinuousAt (fun t : ℝ ↦ Real.besselJ ν (t * k)) y :=
          ContinuousAt.comp (g := Real.besselJ ν) (f := fun t : ℝ ↦ t * k)
            ((Real.hasDerivAt_besselJ ν (mul_pos (lt_trans ha0 hy.1) hk0)).continuousAt)
            (continuousAt_id.mul continuousAt_const)
        exact ((continuousAt_const.mul hcont_y).mul continuousAt_const).continuousWithinAt
    have hcont_on : ContinuousOn (modifiedHankelTransform ν g) (Set.Ioo a b) := by
      have hrpow : ContinuousOn (fun y : ℝ ↦ y ^ (-ν)) (Set.Ioo a b) :=
        continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_trans ha0 hy.1).ne'
      exact hrpow.mul hdom
    have hcont_at : ContinuousAt (modifiedHankelTransform ν g) y₀.val :=
      hcont_on.continuousAt (Ioo_mem_nhds hay₀ (by dsimp [b]; linarith))
    exact Complex.continuous_ofReal.continuousAt.comp
      (hcont_at.comp continuous_subtype_val.continuousAt)
  have : Measure.IsOpenPosMeasure (besselMeasure1DSub α) := isOpenPosMeasure_besselMeasure1DSub hα'
  have hhC_eq : hC = fC := (hhC_cont.ae_eq_iff_eq (besselMeasure1DSub α) hfC_cont).mp hhC_ae_fC
  exact Complex.ofReal_injective (congr_fun hhC_eq ⟨x, hx⟩)

/-! ### 2. Fourier Cosine Transform -/

/-- The **Fourier cosine transform** on `(0, ∞)`:
`[ℱ_c f](ξ) = ∫_{t > 0} f(t) cos(2 π ξ t) dt`. -/
@[expose] noncomputable def fourierCosineTransform (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), f t * Real.cos (2 * Real.pi * ξ * t)

/-- Function-level unfolding of `fourierCosineTransform`. -/
theorem fourierCosineTransform_def (f : ℝ → ℝ) :
    fourierCosineTransform f =
      fun ξ ↦ ∫ t in Set.Ioi (0 : ℝ), f t * Real.cos (2 * Real.pi * ξ * t) :=
  rfl

/-- Pointwise evaluation of `fourierCosineTransform`. -/
@[simp] theorem fourierCosineTransform_apply (f : ℝ → ℝ) (ξ : ℝ) :
    fourierCosineTransform f ξ =
      ∫ t in Set.Ioi (0 : ℝ), f t * Real.cos (2 * Real.pi * ξ * t) :=
  rfl

/-- Evenness of the Fourier cosine transform in the frequency variable:
`[ℱ_c f](-ξ) = [ℱ_c f](ξ)`. -/
theorem fourierCosineTransform_neg_arg (f : ℝ → ℝ) (ξ : ℝ) :
    fourierCosineTransform f (-ξ) = fourierCosineTransform f ξ := by
  simp only [fourierCosineTransform_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have : 2 * Real.pi * -ξ * t = -(2 * Real.pi * ξ * t) := by ring
  rw [this, Real.cos_neg]

/-- Additivity of the Fourier cosine transform for `L¹((0, ∞))` functions. -/
theorem fourierCosineTransform_add {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) (ξ : ℝ) :
    fourierCosineTransform (f + g) ξ =
      fourierCosineTransform f ξ + fourierCosineTransform g ξ := by
  have hcos : Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * ξ * t) := by fun_prop
  have hf_cos : IntegrableOn (fun t ↦ f t * Real.cos (2 * Real.pi * ξ * t)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hf.bdd_mul (c := 1) hcos.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
  have hg_cos : IntegrableOn (fun t ↦ g t * Real.cos (2 * Real.pi * ξ * t)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hg.bdd_mul (c := 1) hcos.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
  simp only [fourierCosineTransform_apply, Pi.add_apply, add_mul]
  exact integral_add hf_cos hg_cos

/-- Scalar homogeneity of the Fourier cosine transform. -/
theorem fourierCosineTransform_smul (c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    fourierCosineTransform (c • f) ξ = c * fourierCosineTransform f ξ := by
  simp only [fourierCosineTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Even extension of `f : ℝ → ℝ` to `ℝ`: `evenExtension f t = f |t|`. -/
@[expose] def evenExtension (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f |t|

/-- Function-level unfolding of `evenExtension`. -/
theorem evenExtension_def (f : ℝ → ℝ) : evenExtension f = fun t ↦ f |t| :=
  rfl

/-- Pointwise evaluation of `evenExtension`. -/
@[simp] theorem evenExtension_apply (f : ℝ → ℝ) (t : ℝ) : evenExtension f t = f |t| :=
  rfl

/-- `evenExtension f` is an even function on `ℝ`. -/
theorem evenExtension_neg (f : ℝ → ℝ) (t : ℝ) : evenExtension f (-t) = evenExtension f t := by
  simp [evenExtension_apply, abs_neg]

/-- On `[0, ∞)`, `evenExtension f t` coincides with `f t`. -/
theorem evenExtension_of_nonneg (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : evenExtension f t = f t := by
  simp [evenExtension_apply, abs_of_nonneg ht]

/-- On `(-∞, 0]`, `evenExtension f t` coincides with `f (-t)`. -/
theorem evenExtension_of_nonpos (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : evenExtension f t = f (-t) := by
  simp [evenExtension_apply, abs_of_nonpos ht]

private lemma integrable_evenExtension {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Integrable (evenExtension f) := by
  have hIic : IntegrableOn (evenExtension f) (Set.Iic 0) := by
    have hneg : IntegrableOn (fun t ↦ f (-t)) (Set.Iic 0) := by
      have hcomp := hf.comp_neg
      rw [neg_Ioi, neg_zero] at hcomp
      exact hcomp.congr_set_ae Iio_ae_eq_Iic.symm
    exact hneg.congr_fun (fun t ht ↦ (evenExtension_of_nonpos f (mem_Iic.mp ht)).symm)
      measurableSet_Iic
  have hIoi : IntegrableOn (evenExtension f) (Set.Ioi 0) :=
    hf.congr_fun (fun t ht ↦ (evenExtension_of_nonneg f (mem_Ioi.mp ht).le).symm)
      measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

/-- The Fourier integral of the even extension of `f ∈ L¹((0, ∞))` equals twice the Fourier cosine
transform: `𝓕 (evenExtension f) ξ = 2 * ℱ_c f ξ`. -/
theorem fourierIntegral_evenExtension {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (evenExtension f t : ℂ)) ξ =
      2 * (fourierCosineTransform f ξ : ℂ) := by
  have heven_int : Integrable (fun t : ℝ ↦ (evenExtension f t : ℂ)) :=
    (integrable_evenExtension hf).ofReal
  have hkern_int : Integrable
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ)) := by
    have hcont : Continuous fun t : ℝ ↦ Complex.exp (-2 * Real.pi * t * ξ * Complex.I) := by
      fun_prop
    refine heven_int.bdd_mul (c := 1) hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have hre : (-2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [Real.fourier_real_eq]
  have hchar : (fun t : ℝ ↦ Real.fourierChar (-(t * ξ)) • (evenExtension f t : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ) := by
    ext t
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 1; congr 1; push_cast; ring
  rw [hchar]
  have hsplit : ∫ t : ℝ, Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ) =
      (∫ t in Set.Iic (0 : ℝ),
        Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ)) +
      (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ)) := by
    rw [← integral_add_compl measurableSet_Iic hkern_int, compl_Iic]
  rw [hsplit]
  have hleft : ∫ t in Set.Iic (0 : ℝ),
        Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (2 * Real.pi * t * ξ * Complex.I) * (f t : ℂ) := by
    have h0 : Set.Iic (0 : ℝ) = Set.Iic (-(0 : ℝ)) := by simp
    rw [h0, ← integral_comp_neg_Ioi (0 : ℝ)
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [evenExtension_of_nonpos f (neg_nonpos.mpr ht0), neg_neg]
    congr 2; push_cast; ring
  have hright : ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (evenExtension f t : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (f t : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [evenExtension_of_nonneg f (mem_Ioi.mp ht).le]
  have hint_pos_exp : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * t * ξ * Complex.I) * (f t : ℂ)) (Set.Ioi 0) := by
    refine hf.ofReal.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    have hre : (2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint_neg_exp : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * t * ξ * Complex.I) * (f t : ℂ)) (Set.Ioi 0) := by
    refine hf.ofReal.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    have hre : (-2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hcast : ((∫ t in Set.Ioi (0 : ℝ), f t * Real.cos (2 * Real.pi * ξ * t) : ℝ) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), ((f t * Real.cos (2 * Real.pi * ξ * t) : ℝ) : ℂ) :=
    integral_ofReal.symm
  rw [hleft, hright, ← integral_add hint_pos_exp hint_neg_exp, fourierCosineTransform_apply,
    hcast, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have heuler : Complex.exp (2 * Real.pi * t * ξ * Complex.I) +
      Complex.exp (-2 * Real.pi * t * ξ * Complex.I) =
      2 * Complex.cos (2 * Real.pi * ξ * t) := by
    rw [Complex.cos]
    have h1 : (2 * (Real.pi : ℂ) * (ξ : ℂ) * (t : ℂ)) * Complex.I =
        2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I := by ring
    have h2 : -(2 * (Real.pi : ℂ) * (ξ : ℂ) * (t : ℂ)) * Complex.I =
        -2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I := by ring
    rw [h1, h2]
    ring
  change Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I) * (f t : ℂ) +
      Complex.exp (-2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I) * (f t : ℂ) =
    2 * (((f t * Real.cos (2 * Real.pi * ξ * t) : ℝ) : ℂ))
  rw [Complex.ofReal_mul, Complex.ofReal_cos]
  have hcos_arg : ((2 * Real.pi * ξ * t : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * (ξ : ℂ) * (t : ℂ) := by
    push_cast; ring
  rw [hcos_arg]
  linear_combination (f t : ℂ) * heuler

private lemma fourierInv_evenExtension {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0))
    (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (evenExtension g ξ : ℂ)) x =
      2 * (fourierCosineTransform g x : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourierIntegral_evenExtension hg (-x),
    fourierCosineTransform_neg_arg]

/-- **Fourier cosine inversion formula**:
for `Continuous f`, `IntegrableOn f (Set.Ioi 0)`, and
`IntegrableOn (fourierCosineTransform f) (Set.Ioi 0)`, for all `x ≥ 0`,
`4 * fourierCosineTransform (fourierCosineTransform f) x = f x`. -/
theorem fourierCosineTransform_involutive {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hfc_int : IntegrableOn (fourierCosineTransform f) (Set.Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    4 * fourierCosineTransform (fourierCosineTransform f) x = f x := by
  let F : ℝ → ℂ := fun t ↦ (evenExtension f t : ℂ)
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp (hf_cont.comp continuous_abs)
  have hF_int : Integrable F := (integrable_evenExtension hf_int).ofReal
  have h𝓕F_eq : 𝓕 F = fun ξ ↦ 2 * (evenExtension (fourierCosineTransform f) ξ : ℂ) := by
    ext ξ
    rw [fourierIntegral_evenExtension hf_int ξ]
    congr 2
    rcases le_total 0 ξ with hξ | hξ
    · exact (evenExtension_of_nonneg (fourierCosineTransform f) hξ).symm
    · rw [evenExtension_of_nonpos (fourierCosineTransform f) hξ, fourierCosineTransform_neg_arg]
  have h𝓕F_int : Integrable (𝓕 F) := by
    rw [h𝓕F_eq]
    exact (integrable_evenExtension hfc_int).ofReal.const_mul 2
  have hinv := congr_fun (hF_cont.fourierInv_fourier_eq hF_int h𝓕F_int) x
  rw [h𝓕F_eq] at hinv
  have hsmul : 𝓕⁻ (fun ξ : ℝ ↦ 2 * (evenExtension (fourierCosineTransform f) ξ : ℂ)) x =
      2 * 𝓕⁻ (fun ξ : ℝ ↦ (evenExtension (fourierCosineTransform f) ξ : ℂ)) x := by
    simp only [Real.fourierInv_eq]
    have hfun : (fun v : ℝ ↦ Real.fourierChar (inner ℝ v x) •
          (2 * (evenExtension (fourierCosineTransform f) v : ℂ))) =
        fun v : ℝ ↦ 2 * (Real.fourierChar (inner ℝ v x) •
          (evenExtension (fourierCosineTransform f) v : ℂ)) := by
      ext v; rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]
  rw [hsmul, fourierInv_evenExtension hfc_int x] at hinv
  have hFx : F x = (f x : ℂ) := by
    change (evenExtension f x : ℂ) = (f x : ℂ)
    rw [evenExtension_of_nonneg f hx]
  rw [hFx] at hinv
  have h4 : (2 : ℂ) * (2 * (fourierCosineTransform (fourierCosineTransform f) x : ℂ)) =
      ((4 * fourierCosineTransform (fourierCosineTransform f) x : ℝ) : ℂ) := by
    push_cast; ring
  rw [h4] at hinv
  exact Complex.ofReal_injective hinv

/-! ### 3. Singular Abel-Type / Erdélyi–Kober Integral Operator -/

/-- The **singular Abel-type (Erdélyi–Kober) integral operator** of order `α`:
`[𝒜_α f](s) = ∫_{x = 0}^s f(x) / (s^2 - x^2)^α dx`. -/
@[expose] noncomputable def abelOperator (α : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..s, f x / (s ^ 2 - x ^ 2) ^ α

/-- Function-level unfolding of `abelOperator`. -/
theorem abelOperator_def (α : ℝ) (f : ℝ → ℝ) :
    abelOperator α f = fun s ↦ ∫ x in (0 : ℝ)..s, f x / (s ^ 2 - x ^ 2) ^ α :=
  rfl

/-- Pointwise evaluation of `abelOperator`. -/
@[simp] theorem abelOperator_apply (α : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    abelOperator α f s = ∫ x in (0 : ℝ)..s, f x / (s ^ 2 - x ^ 2) ^ α :=
  rfl

/-- The **inverse Abel-type operator** of order `α`:
`[𝒜_α⁻¹ f](s) = (2 sin(α π) / π) (d/ds) ∫_{x = 0}^s x f(x) / (s^2 - x^2)^(1 - α) dx`. -/
@[expose] noncomputable def inverseAbelOperator (α : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * Real.sin (α * Real.pi) / Real.pi) *
    deriv (fun r ↦ ∫ x in (0 : ℝ)..r, x * f x / (r ^ 2 - x ^ 2) ^ (1 - α)) s

/-- Function-level unfolding of `inverseAbelOperator`. -/
theorem inverseAbelOperator_def (α : ℝ) (f : ℝ → ℝ) :
    inverseAbelOperator α f = fun s ↦
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        deriv (fun r ↦ ∫ x in (0 : ℝ)..r, x * f x / (r ^ 2 - x ^ 2) ^ (1 - α)) s :=
  rfl

/-- Pointwise evaluation of `inverseAbelOperator`. -/
@[simp] theorem inverseAbelOperator_apply (α : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    inverseAbelOperator α f s =
      (2 * Real.sin (α * Real.pi) / Real.pi) *
        deriv (fun r ↦ ∫ x in (0 : ℝ)..r, x * f x / (r ^ 2 - x ^ 2) ^ (1 - α)) s :=
  rfl

/-- At `α = 0` (the parabolic bay case `m = 2`), `abelOperator 0 f s = ∫_0^s f(x) dx`. -/
theorem abelOperator_zero_coeff (f : ℝ → ℝ) (s : ℝ) :
    abelOperator 0 f s = ∫ x in (0 : ℝ)..s, f x := by
  simp [abelOperator_apply]

/-- Additivity of the singular Abel-type integral operator. -/
theorem abelOperator_add {α s : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x / (s ^ 2 - x ^ 2) ^ α) volume 0 s)
    (hg : IntervalIntegrable (fun x ↦ g x / (s ^ 2 - x ^ 2) ^ α) volume 0 s) :
    abelOperator α (f + g) s = abelOperator α f s + abelOperator α g s := by
  simp only [abelOperator_apply, Pi.add_apply, add_div]
  exact intervalIntegral.integral_add hf hg

/-- Scalar homogeneity of the singular Abel-type integral operator. -/
theorem abelOperator_smul (α c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    abelOperator α (c • f) s = c * abelOperator α f s := by
  simp only [abelOperator_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Exact evaluation of `abelOperator α` on the constant function `1` for `α < 1` and `0 < s`:
`[𝒜_α 1](s) = s^(1 - 2 α) (√π Γ(1 - α) / (2 Γ(3 / 2 - α)))`. -/
theorem abelOperator_one {α s : ℝ} (hα : α < 1) (hs : 0 < s) :
    abelOperator α (fun _ ↦ 1) s =
      s ^ (1 - 2 * α) *
        (Real.sqrt Real.pi * Real.Gamma (1 - α) / (2 * Real.Gamma (3 / 2 - α))) := by
  rw [abelOperator_apply]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ (1 : ℝ) / (s ^ 2 - x ^ 2) ^ α) hs.ne' (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have h1 : ∫ x in (0 : ℝ)..s, (1 : ℝ) / (s ^ 2 - x ^ 2) ^ α =
      s * ∫ t in (0 : ℝ)..1, (1 : ℝ) / (s ^ 2 - (s * t) ^ 2) ^ α := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [h1, intervalIntegral.integral_of_le zero_le_one]
  have hcongr : EqOn (fun t : ℝ ↦ (1 : ℝ) / (s ^ 2 - (s * t) ^ 2) ^ α)
      (fun t : ℝ ↦ s ^ (-2 * α) * (1 - t ^ 2) ^ ((1 - α) - 1)) (Set.Ioc (0 : ℝ) 1) := by
    intro t ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hfac : s ^ 2 - (s * t) ^ 2 = s ^ 2 * (1 - t ^ 2) := by ring
    dsimp only
    rw [hfac, Real.mul_rpow (sq_nonneg s) h1t, one_div, mul_inv,
      show (1 - α) - 1 = -α by ring, Real.rpow_neg h1t]
    have hspow : ((s ^ 2) ^ α)⁻¹ = s ^ (-2 * α) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
      congr 1; push_cast; ring
    rw [hspow, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one, ← mul_assoc]
  have hbeta_int : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((1 - α) - 1) =
      ProbabilityTheory.beta (2 : ℝ)⁻¹ (1 - α) / 2 := by
    have hb := TauCeti.integral_one_sub_rpow_rpow (by norm_num : (0 : ℝ) < 2)
      (by linarith : 0 < 1 - α)
    simpa only [Real.rpow_two] using hb
  rw [hbeta_int]
  have hspow2 : s * s ^ (-2 * α) = s ^ (1 - 2 * α) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1; ring
  have hbeta : ProbabilityTheory.beta (2 : ℝ)⁻¹ (1 - α) / 2 =
      Real.sqrt Real.pi * Real.Gamma (1 - α) / (2 * Real.Gamma (3 / 2 - α)) := by
    rw [ProbabilityTheory.beta, ← one_div, Real.Gamma_one_half_eq]
    have harg : 1 / 2 + (1 - α) = 3 / 2 - α := by ring
    rw [harg]
    ring
  rw [hspow2, hbeta]

private lemma integrableOn_and_integral_abel_kernel {α x r : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (hxr : x < r) :
    IntegrableOn (fun y : ℝ ↦ y / ((r ^ 2 - y ^ 2) ^ (1 - α) * (y ^ 2 - x ^ 2) ^ α))
      (Set.Ioo x r) ∧
    ∫ y in Set.Ioo x r, y / ((r ^ 2 - y ^ 2) ^ (1 - α) * (y ^ 2 - x ^ 2) ^ α) =
      Real.pi / (2 * Real.sin (α * Real.pi)) := by
  have hr : 0 < r := lt_trans hx hxr
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hα1)
  have hd_pos : 0 < r ^ 2 - x ^ 2 := by nlinarith
  set d : ℝ := r ^ 2 - x ^ 2
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (x ^ 2 + d * t)
  let φ' : ℝ → ℝ := fun t ↦ d / (2 * Real.sqrt (x ^ 2 + d * t))
  let g : ℝ → ℝ := fun y ↦ y / ((r ^ 2 - y ^ 2) ^ (1 - α) * (y ^ 2 - x ^ 2) ^ α)
  have hφ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < x ^ 2 + d * t := by
    intro t ht
    have : 0 < x ^ 2 := sq_pos_of_pos hx
    have : 0 ≤ d * t := mul_nonneg hd_pos.le ht.1.le
    linarith
  have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo x r := by
    ext y
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h1 : x ^ 2 < x ^ 2 + d * t := by nlinarith
      have h2 : x ^ 2 + d * t < r ^ 2 := by dsimp [d]; nlinarith
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← Real.sqrt_sq hx.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg x) h1
      · conv_rhs => rw [← Real.sqrt_sq hr.le]
        exact Real.sqrt_lt_sqrt (hφ_pos t ⟨ht0, ht1⟩).le h2
    · rintro ⟨hxy, hyr⟩
      refine ⟨(y ^ 2 - x ^ 2) / d, ⟨div_pos (by nlinarith) hd_pos,
        (div_lt_one hd_pos).mpr (by dsimp [d]; nlinarith)⟩, ?_⟩
      have harg : x ^ 2 + d * ((y ^ 2 - x ^ 2) / d) = y ^ 2 := by
        rw [mul_div_cancel₀ _ hd_pos.ne']; ring
      rw [harg, Real.sqrt_sq (lt_trans hx hxy).le]
  have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hsq := congr_arg (fun z : ℝ ↦ z ^ 2) heq
    dsimp [φ] at hsq
    rw [Real.sq_sqrt (hφ_pos t₁ ht₁).le, Real.sq_sqrt (hφ_pos t₂ ht₂).le] at hsq
    have : d * t₁ = d * t₂ := by linarith
    exact mul_left_cancel₀ hd_pos.ne' this
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ x ^ 2 + d * s) (d * 1) t :=
      ((hasDerivAt_id t).const_mul d).const_add (x ^ 2)
    have hinner : HasDerivAt (fun s : ℝ ↦ x ^ 2 + d * s) d t := by
      simpa only [mul_one] using hlin
    exact (HasDerivAt.sqrt hinner (hφ_pos t ht).ne').hasDerivWithinAt
  have hpull : EqOn (fun t ↦ |φ' t| • g (φ t))
      (fun t ↦ (1 / 2 : ℝ) * (t ^ ((1 - α) - 1) * (1 - t) ^ (α - 1))) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have harg_pos : 0 < x ^ 2 + d * t := hφ_pos t ht
    have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + d * t) := Real.sqrt_pos.mpr harg_pos
    have hφ'_pos : 0 < φ' t := div_pos hd_pos (mul_pos two_pos hsqrt_pos)
    have hsq : (φ t) ^ 2 = x ^ 2 + d * t := Real.sq_sqrt harg_pos.le
    have hsub1 : r ^ 2 - (φ t) ^ 2 = d * (1 - t) := by rw [hsq]; dsimp [d]; ring
    have hsub2 : (φ t) ^ 2 - x ^ 2 = d * t := by rw [hsq]; ring
    dsimp [g]
    rw [abs_of_pos hφ'_pos, hsub1, hsub2,
      Real.mul_rpow hd_pos.le ht1.le, Real.mul_rpow hd_pos.le ht0.le]
    have hdpow : d ^ (1 - α) * d ^ α = d := by
      rw [← Real.rpow_add hd_pos]; ring_nf; exact Real.rpow_one d
    have hφ_ne : φ t ≠ 0 := hsqrt_pos.ne'
    dsimp [φ']
    calc (d / (2 * φ t)) * (φ t / (d ^ (1 - α) * (1 - t) ^ (1 - α) * (d ^ α * t ^ α)))
        = (1 / 2) * ((d / (d ^ (1 - α) * d ^ α)) * ((t ^ α)⁻¹ * ((1 - t) ^ (1 - α))⁻¹)) := by
          field_simp [hφ_ne]
      _ = (1 / 2) * (1 * (t ^ ((1 - α) - 1) * (1 - t) ^ (α - 1))) := by
          rw [hdpow, div_self hd_pos.ne', ← Real.rpow_neg ht0.le, ← Real.rpow_neg ht1.le,
            show -α = (1 - α) - 1 by ring, show -(1 - α) = α - 1 by ring]
      _ = (1 / 2 : ℝ) * (t ^ ((1 - α) - 1) * (1 - t) ^ (α - 1)) := by ring
  have hbeta_int : IntegrableOn
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ ((1 - α) - 1) * (1 - t) ^ (α - 1)))
      (Set.Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, hα⟩).const_mul _
  have hpull_int : IntegrableOn (fun t ↦ |φ' t| • g (φ t)) (Set.Ioo (0 : ℝ) 1) :=
    hbeta_int.congr_fun hpull.symm measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφ_deriv
      hφ_inj g).mpr hpull_int
  · rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj,
      setIntegral_congr_fun measurableSet_Ioo hpull, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < 1 - α) hα,
      ProbabilityTheory.beta_comm, ProbabilityTheory.beta,
      add_sub_cancel, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub α,
      mul_comm Real.pi α]
    ring

private lemma abel_fubini_identity {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ y in (0 : ℝ)..r, y * abelOperator α f y / (r ^ 2 - y ^ 2) ^ (1 - α)) =
      (Real.pi / (2 * Real.sin (α * Real.pi))) * ∫ x in (0 : ℝ)..r, f x := by
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hα1)
  set C0 : ℝ := Real.pi / (2 * Real.sin (α * Real.pi))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn : ContinuousOn f (Set.Icc 0 r))
  set M0 : ℝ := max M 0
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) r)
  let K : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < r then
      (p.2 / (r ^ 2 - p.2 ^ 2) ^ (1 - α)) * (f p.1 / (p.2 ^ 2 - p.1 ^ 2) ^ α)
    else 0
  let K₀ : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < r then
      p.2 / ((r ^ 2 - p.2 ^ 2) ^ (1 - α) * (p.2 ^ 2 - p.1 ^ 2) ^ α)
    else 0
  have hdom_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < r} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hK_meas : Measurable K :=
    Measurable.ite hdom_meas
      ((measurable_snd.div
        ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (1 - α))).mul
        ((hf_cont.measurable.comp measurable_fst).div
          (((measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)).pow_const α)))
      measurable_const
  have hK₀_meas : Measurable K₀ :=
    Measurable.ite hdom_meas
      (measurable_snd.div
        (((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (1 - α)).mul
          (((measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)).pow_const α)))
      measurable_const
  have hK₀_nn : ∀ p : ℝ × ℝ, 0 ≤ K₀ p := by
    intro p
    dsimp [K₀]
    split_ifs with h
    · obtain ⟨hp1, hp12, hp2r⟩ := h
      have hp2 : 0 < p.2 := lt_trans hp1 hp12
      have h1 : 0 < (r ^ 2 - p.2 ^ 2) ^ (1 - α) := Real.rpow_pos_of_pos (by nlinarith) _
      have h2 : 0 < (p.2 ^ 2 - p.1 ^ 2) ^ α := Real.rpow_pos_of_pos (by nlinarith) _
      exact div_nonneg hp2.le (mul_nonneg h1.le h2.le)
    · exact le_rfl
  have hK_le : ∀ p : ℝ × ℝ, ‖K p‖ ≤ M0 * K₀ p := by
    intro p
    dsimp [K, K₀]
    split_ifs with h
    · obtain ⟨hp1, hp12, hp2r⟩ := h
      have hp2 : 0 < p.2 := lt_trans hp1 hp12
      have h1 : 0 < r ^ 2 - p.2 ^ 2 := by nlinarith
      have h2 : 0 < p.2 ^ 2 - p.1 ^ 2 := by nlinarith
      have hf_bd : |f p.1| ≤ M0 :=
        (hM p.1 ⟨hp1.le, (lt_trans hp12 hp2r).le⟩).trans (le_max_left M 0)
      rw [abs_mul, abs_div, abs_div, abs_of_pos hp2,
        abs_of_pos (Real.rpow_pos_of_pos h1 _), abs_of_pos (Real.rpow_pos_of_pos h2 _)]
      calc (p.2 / (r ^ 2 - p.2 ^ 2) ^ (1 - α)) * (|f p.1| / (p.2 ^ 2 - p.1 ^ 2) ^ α)
          ≤ (p.2 / (r ^ 2 - p.2 ^ 2) ^ (1 - α)) * (M0 / (p.2 ^ 2 - p.1 ^ 2) ^ α) := by gcongr
        _ = M0 * (p.2 / ((r ^ 2 - p.2 ^ 2) ^ (1 - α) * (p.2 ^ 2 - p.1 ^ 2) ^ α)) := by ring
    · simp
  have hslice_x_int (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) r) :
      Integrable (fun y ↦ K₀ (x, y)) μ := by
    obtain ⟨hint_xr, _⟩ := integrableOn_and_integral_abel_kernel hα hα1 hx.1 hx.2
    have hK₀_eq : EqOn (fun y ↦ K₀ (x, y))
        ((Set.Ioo x r).indicator fun y ↦ y / ((r ^ 2 - y ^ 2) ^ (1 - α) * (y ^ 2 - x ^ 2) ^ α))
        (Set.Ioo (0 : ℝ) r) := by
      intro y hy; dsimp [K₀]
      by_cases hxy : x < y
      · simp [hx.1, hxy, hy.2]
      · have hnot : y ∉ Set.Ioo x r := fun h ↦ hxy h.1; simp [hxy, hnot]
    exact IntegrableOn.congr_fun ((hint_xr.integrable_indicator measurableSet_Ioo).restrict)
      hK₀_eq.symm measurableSet_Ioo
  have hslice_x (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) r) :
      ∫ y, K₀ (x, y) ∂μ = C0 := by
    obtain ⟨_, hval_xr⟩ := integrableOn_and_integral_abel_kernel hα hα1 hx.1 hx.2
    have hK₀_eq : EqOn (fun y ↦ K₀ (x, y))
        ((Set.Ioo x r).indicator fun y ↦ y / ((r ^ 2 - y ^ 2) ^ (1 - α) * (y ^ 2 - x ^ 2) ^ α))
        (Set.Ioo (0 : ℝ) r) := by
      intro y hy; dsimp [K₀]
      by_cases hxy : x < y
      · simp [hx.1, hxy, hy.2]
      · have hnot : y ∉ Set.Ioo x r := fun h ↦ hxy h.1; simp [hxy, hnot]
    rw [setIntegral_congr_fun measurableSet_Ioo hK₀_eq,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo hx.1.le le_rfl)]
    exact hval_xr
  have hK₀_swap_int : Integrable (K₀ ∘ Prod.swap) (μ.prod μ) := by
    rw [integrable_prod_iff' (hK₀_meas.comp measurable_swap).aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hslice_x_int x hx
    · have hconst_int : Integrable (fun _ : ℝ ↦ C0) μ := integrable_const C0
      refine hconst_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hnorm_eq : (fun y ↦ ‖(K₀ ∘ Prod.swap) (y, x)‖) = fun y ↦ K₀ (x, y) := by
        ext y; exact Real.norm_of_nonneg (hK₀_nn (x, y))
      rw [hnorm_eq, hslice_x x hx]
  have hK₀_int : Integrable K₀ (μ.prod μ) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp hK₀_swap_int
  have hK_int : Integrable K (μ.prod μ) :=
    (hK₀_int.const_mul M0).mono' hK_meas.aestronglyMeasurable (ae_of_all _ hK_le)
  have hfub := integral_prod_symm K hK_int
  rw [integral_prod K hK_int] at hfub
  have hlhs : ∫ y, ∫ x, K (x, y) ∂μ ∂μ =
      ∫ y in (0 : ℝ)..r, y * abelOperator α f y / (r ^ 2 - y ^ 2) ^ (1 - α) := by
    rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hK_y : EqOn (fun x ↦ K (x, y))
        ((Set.Ioo 0 y).indicator fun x ↦
          (y / (r ^ 2 - y ^ 2) ^ (1 - α)) * (f x / (y ^ 2 - x ^ 2) ^ α))
        (Set.Ioo (0 : ℝ) r) := by
      intro x hx
      dsimp [K]
      by_cases hxy : x < y
      · have hmem : x ∈ Set.Ioo 0 y := ⟨hx.1, hxy⟩
        simp [hx.1, hxy, hy.2]
      · have hnot : x ∉ Set.Ioo 0 y := fun h ↦ hxy h.2
        simp [hxy, hnot]
    rw [setIntegral_congr_fun measurableSet_Ioo hK_y, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hy.2.le), integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le,
      ← abelOperator_apply]
    ring
  have hrhs : ∫ x, ∫ y, K (x, y) ∂μ ∂μ = C0 * ∫ x in (0 : ℝ)..r, f x := by
    rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hK_x : EqOn (fun y ↦ K (x, y))
        ((Set.Ioo x r).indicator fun y ↦
          f x * (y / ((r ^ 2 - y ^ 2) ^ (1 - α) * (y ^ 2 - x ^ 2) ^ α)))
        (Set.Ioo (0 : ℝ) r) := by
      intro y hy
      dsimp [K]
      by_cases hxy : x < y
      · have hmem : y ∈ Set.Ioo x r := ⟨hxy, hy.2⟩
        simp only [hx.1, hxy, hy.2, and_self, ↓reduceIte, Set.indicator_of_mem hmem]
        ring
      · have hnot : y ∉ Set.Ioo x r := fun h ↦ hxy h.1
        simp [hxy, hnot]
    rw [setIntegral_congr_fun measurableSet_Ioo hK_x, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo hx.1.le le_rfl), integral_const_mul,
      (integrableOn_and_integral_abel_kernel hα hα1 hx.1 hx.2).2, mul_comm]
  rw [← hlhs, ← hrhs]
  exact hfub.symm

/-- **Inversion of the singular Abel-type integral operator**:
for `0 < α < 1`, continuous `f : ℝ → ℝ`, and `0 < s`,
`inverseAbelOperator α (abelOperator α f) s = f s`. -/
theorem inverseAbelOperator_abelOperator {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {s : ℝ} (hs : 0 < s) :
    inverseAbelOperator α (abelOperator α f) s = f s := by
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hα1)
  set C0 : ℝ := Real.pi / (2 * Real.sin (α * Real.pi))
  have hev : (fun r ↦ ∫ x in (0 : ℝ)..r, x * abelOperator α f x / (r ^ 2 - x ^ 2) ^ (1 - α)) =ᶠ[𝓝 s]
      (fun r ↦ C0 * ∫ x in (0 : ℝ)..r, f x) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact abel_fubini_identity hα hα1 hf_cont hr
  have hderiv_int : HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..r, f x) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter) hf_cont.continuousAt
  have hderiv_mul : HasDerivAt (fun r ↦ C0 * ∫ x in (0 : ℝ)..r, f x) (C0 * f s) s :=
    hderiv_int.const_mul C0
  rw [inverseAbelOperator_apply, hev.deriv_eq, hderiv_mul.deriv]
  dsimp [C0]
  field_simp [Real.pi_ne_zero, hsin_pos.ne']

end Papers.arxiv_2309_14553
