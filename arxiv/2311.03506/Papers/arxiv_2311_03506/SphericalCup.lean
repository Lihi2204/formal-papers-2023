module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spherical Cups and Associated Integral Transforms

This module formalizes Sections 2 and 3 (through the `Lᵖ` contraction bound) of Bobkov and Volzone
(`arXiv:2311.03506`):

* `sphericalRotation` and `sphericalInverseRotation`: the orthogonal linear rotations
  `U_t(x, y) = (x cos t + y sin t, -x sin t + y cos t)` and
  `T_t(u, v) = U_t⁻¹(u, v) = (u cos t - v sin t, u sin t + v cos t)` on `ℝⁿ × ℝⁿ`;
* `sphericalCup`: the spherical cup measure `μ̂ = (2 / π) ∫₀^{π/2} (U_t)_* μ dt`
  (Definition 2.1, Eq. `\eqref{sphericalcup}`);
* `pisier_sphericalCup_ineq` and `pisier_sphericalCup_integral_ineq`: Theorem 2.2
  (`\label{maintheorem}`, Eq. `\eqref{maininequal}`), extending Pisier's inequality to arbitrary
  positive measures `μ` on `ℝⁿ × ℝⁿ`;
* `sphericalCupDensity`, `pisier_sphericalCupDensity_ineq`, and
  `pisier_sphericalCupDensityENNReal_ineq`: the density transform `(U w)(u, v) = ŵ(u, v)`
  (Eq. `\eqref{ptilde}`) and Theorem 3.1;
* `sphericalCupDensity_Lp_norm_le`: Proposition 3.2 (part 1), showing that `U` is a contraction on
  `Lᵖ(ℝⁿ × ℝⁿ)` for every `p ∈ [1, ∞]`.

## Main declarations

* `Papers.arxiv_2311_03506.sphericalRotation`
* `Papers.arxiv_2311_03506.sphericalInverseRotation`
* `Papers.arxiv_2311_03506.sphericalCup`
* `Papers.arxiv_2311_03506.pisier_sphericalCup_ineq`
* `Papers.arxiv_2311_03506.sphericalCupDensity`
* `Papers.arxiv_2311_03506.pisier_sphericalCupDensity_ineq`
* `Papers.arxiv_2311_03506.sphericalCupDensity_Lp_norm_le`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`):
  - Definition `\ref{sphericalcup}`, Eq. `\eqref{sphericalcup}`
    (`sphericalRotation`, `sphericalCup`)
  - Theorem `\ref{maintheorem}`, Eq. `\eqref{maininequal}` (`pisier_sphericalCup_ineq`)
  - Eq. `\eqref{ptilde}` (`sphericalCupDensity`)
  - Theorem `\ref{mainfunctionalcount}` (`pisier_sphericalCupDensity_ineq`,
    `pisier_sphericalCupDensityENNReal_ineq`)
  - Proposition 3.2 (`sphericalCupDensity_Lp_norm_le`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-! ### Orthogonal rotations on `ℝⁿ × ℝⁿ` -/

/-- The orthogonal linear rotation `U_t(x, y) = (x cos t + y sin t, -x sin t + y cos t)` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` (Definition 2.1). -/
@[expose] def sphericalRotation (n : ℕ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toFun p := (Real.cos t • p.1 + Real.sin t • p.2, -Real.sin t • p.1 + Real.cos t • p.2)
  invFun q := (Real.cos t • q.1 - Real.sin t • q.2, Real.sin t • q.1 + Real.cos t • q.2)
  map_add' p q := Prod.ext
    (by ext i; simp [smul_add]; ring)
    (by ext i; simp [smul_add]; ring)
  map_smul' c p := Prod.ext
    (by ext i; simp [smul_add, smul_smul]; ring)
    (by ext i; simp [smul_add, smul_smul]; ring)
  left_inv p := Prod.ext
    (by ext i; simp [smul_add, smul_smul]; linear_combination p.1 i * Real.cos_sq_add_sin_sq t)
    (by ext i; simp [smul_add, smul_smul]; linear_combination p.2 i * Real.cos_sq_add_sin_sq t)
  right_inv q := Prod.ext
    (by ext i; simp [smul_add, smul_smul]; linear_combination q.1 i * Real.cos_sq_add_sin_sq t)
    (by ext i; simp [smul_add, smul_smul]; linear_combination q.2 i * Real.cos_sq_add_sin_sq t)

/-- The inverse rotation `T_t(u, v) = U_t⁻¹(u, v) = (u cos t - v sin t, u sin t + v cos t)`
(Eq. `\eqref{rotation}`). -/
@[expose] def sphericalInverseRotation (n : ℕ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (sphericalRotation n t).symm

theorem sphericalInverseRotation_def (n : ℕ) (t : ℝ) :
    sphericalInverseRotation n t = (sphericalRotation n t).symm := rfl

/-- Reflection `R(x, y) = (y, x)` around the main diagonal in `ℝⁿ × ℝⁿ`. -/
@[expose] def diagSwap (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))

@[simp]
theorem sphericalRotation_apply (n : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sphericalRotation n t p =
      (Real.cos t • p.1 + Real.sin t • p.2, -Real.sin t • p.1 + Real.cos t • p.2) := rfl

@[simp]
theorem sphericalInverseRotation_apply (n : ℕ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sphericalInverseRotation n t q =
      (Real.cos t • q.1 - Real.sin t • q.2, Real.sin t • q.1 + Real.cos t • q.2) := rfl

@[simp]
theorem diagSwap_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    diagSwap n p = (p.2, p.1) := rfl

/-- Homeomorphism induced by any linear equivalence on finite-dimensional `ℝⁿ × ℝⁿ`. -/
@[expose] def linearEquivHomeomorph {n : ℕ}
    (e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  { toEquiv := e.toEquiv
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }

@[simp]
theorem linearEquivHomeomorph_apply {n : ℕ}
    (e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    linearEquivHomeomorph e p = e p := by
  simp [linearEquivHomeomorph]

/-- Identity `U_t(x, y) = R(T_t(R(x, y)))` (`main.tex` line 610). -/
theorem sphericalRotation_eq_diagSwap_conj (n : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sphericalRotation n t p = diagSwap n (sphericalInverseRotation n t (diagSwap n p)) :=
  Prod.ext (by ext i; simp; ring) (by ext i; simp; ring)

/-- `U_t` preserves the Euclidean squared norm `‖x‖² + ‖y‖²`. -/
theorem sphericalRotation_norm_sq (n : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖(sphericalRotation n t p).1‖ ^ 2 + ‖(sphericalRotation n t p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [sphericalRotation_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, neg_smul, inner_neg_left, norm_neg,
    mul_pow, sq_abs]
  linear_combination (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.cos_sq_add_sin_sq t

/-- `T_t` preserves the Euclidean squared norm `‖u‖² + ‖v‖²`. -/
theorem sphericalInverseRotation_norm_sq (n : ℕ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖(sphericalInverseRotation n t q).1‖ ^ 2 + ‖(sphericalInverseRotation n t q).2‖ ^ 2 =
      ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  have h := sphericalRotation_norm_sq n t (sphericalInverseRotation n t q)
  simp only [sphericalInverseRotation, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- `U_t` induces a linear isometry equivalence on `WithLp 2 (ℝⁿ × ℝⁿ)`. -/
def sphericalRotationWithLpLie (n : ℕ) (t : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  let e := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  { toLinearEquiv := e.trans ((sphericalRotation n t).trans e.symm)
    norm_map' := fun x ↦ by
      have hsq : ‖(e.trans ((sphericalRotation n t).trans e.symm)) x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        exact sphericalRotation_norm_sq n t (WithLp.ofLp x)
      nlinarith [norm_nonneg ((e.trans ((sphericalRotation n t).trans e.symm)) x), norm_nonneg x] }

/-- `U_t` preserves Lebesgue volume on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem volume_preserving_sphericalRotation (n : ℕ) (t : ℝ) :
    MeasurePreserving (sphericalRotation n t) volume volume :=
  (WithLp.volume_preserving_ofLp (U := EuclideanSpace ℝ (Fin n))
      (V := EuclideanSpace ℝ (Fin n))).comp
    ((sphericalRotationWithLpLie n t).measurePreserving.comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))

/-- `T_t = U_t⁻¹` preserves Lebesgue volume on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem volume_preserving_sphericalInverseRotation (n : ℕ) (t : ℝ) :
    MeasurePreserving (sphericalInverseRotation n t) volume volume :=
  (volume_preserving_sphericalRotation n t).symm
    (linearEquivHomeomorph (sphericalRotation n t)).toMeasurableEquiv

/-- The diagonal reflection `R(x, y) = (y, x)` preserves Lebesgue volume. -/
theorem volume_preserving_diagSwap (n : ℕ) :
    MeasurePreserving (diagSwap n) volume volume := by
  let e := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  let swapLie : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toLinearEquiv := e.trans ((diagSwap n).trans e.symm)
      norm_map' := fun x ↦ by
        have hsq : ‖(e.trans ((diagSwap n).trans e.symm)) x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          simp [e, add_comm]
        nlinarith [norm_nonneg ((e.trans ((diagSwap n).trans e.symm)) x), norm_nonneg x] }
  exact (WithLp.volume_preserving_ofLp (U := EuclideanSpace ℝ (Fin n))
      (V := EuclideanSpace ℝ (Fin n))).comp
    (swapLie.measurePreserving.comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))

/-- Joint measurability of `(t, p) ↦ U_t(p)`. -/
theorem measurable_uncurry_sphericalRotation (n : ℕ) :
    Measurable (Function.uncurry (fun t p ↦ sphericalRotation n t p)) := by
  have hcont : Continuous (Function.uncurry (fun t p ↦ sphericalRotation n t p)) := by
    simp only [sphericalRotation_apply]
    refine Continuous.prodMk ?_ ?_
    · exact ((Real.continuous_cos.comp continuous_fst).smul
        (continuous_fst.comp continuous_snd)).add
        ((Real.continuous_sin.comp continuous_fst).smul
        (continuous_snd.comp continuous_snd))
    · exact (((Real.continuous_sin.comp continuous_fst).neg).smul
        (continuous_fst.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).smul
        (continuous_snd.comp continuous_snd))
  exact hcont.measurable

/-- Joint measurability of `(t, q) ↦ T_t(q)`. -/
theorem measurable_uncurry_sphericalInverseRotation (n : ℕ) :
    Measurable (Function.uncurry (fun t q ↦ sphericalInverseRotation n t q)) := by
  have hcont : Continuous (Function.uncurry (fun t q ↦ sphericalInverseRotation n t q)) := by
    simp only [sphericalInverseRotation_apply]
    refine Continuous.prodMk ?_ ?_
    · exact ((Real.continuous_cos.comp continuous_fst).smul
        (continuous_fst.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).smul
        (continuous_snd.comp continuous_snd))
    · exact ((Real.continuous_sin.comp continuous_fst).smul
        (continuous_fst.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).smul
        (continuous_snd.comp continuous_snd))
  exact hcont.measurable

/-! ### Spherical cup measure and Pisier's inequality (Theorem 2.2) -/

/-- Normalized uniform measure on `(0, π / 2)` used to define the spherical cup `μ̂`. -/
@[expose] def quarterCircleProbMeasure : Measure ℝ :=
  ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioo 0 (Real.pi / 2))

theorem quarterCircleProbMeasure_def :
    quarterCircleProbMeasure =
      ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioo 0 (Real.pi / 2)) := rfl

instance isProbabilityMeasure_quarterCircleProbMeasure :
    IsProbabilityMeasure quarterCircleProbMeasure := by
  constructor
  simp only [quarterCircleProbMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hprod : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    field_simp [Real.pi_ne_zero]
  rw [hprod, ENNReal.ofReal_one]

/-- The spherical cup `μ̂ = (2 / π) ∫₀^{π/2} (U_t)_* μ dt` of a positive Borel measure `μ` on
`ℝⁿ × ℝⁿ` (Definition 2.1, Eq. `\eqref{sphericalcup}`). -/
@[expose] def sphericalCup {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  quarterCircleProbMeasure.bind (fun t ↦ μ.map (sphericalRotation n t))

theorem lintegral_sphericalCup {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [SFinite μ]
    {g : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ q, g q ∂(sphericalCup μ) =
      ENNReal.ofReal (2 / Real.pi) *
        ∫⁻ t in Set.Ioo 0 (Real.pi / 2), ∫⁻ p, g (sphericalRotation n t p) ∂μ := by
  have hmeas : Measurable (fun t ↦ μ.map (sphericalRotation n t)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let S := (Function.uncurry (fun t p ↦ sphericalRotation n t p)) ⁻¹' s
    have hS : MeasurableSet S := measurable_uncurry_sphericalRotation n hs
    have heq : (fun t ↦ (μ.map (sphericalRotation n t)) s) =
        fun t ↦ ∫⁻ p, S.indicator
          (1 : (ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) → ℝ≥0∞) (t, p) ∂μ := by
      ext t
      have hmap : (μ.map (sphericalRotation n t)) s =
          (μ.map (linearEquivHomeomorph (sphericalRotation n t))) s := rfl
      rw [hmap, Measure.map_apply (linearEquivHomeomorph (sphericalRotation n t)).measurable hs]
      change μ (Prod.mk t ⁻¹' S) = ∫⁻ p, (Prod.mk t ⁻¹' S).indicator 1 p ∂μ
      rw [lintegral_indicator (hS.preimage measurable_prodMk_left)]
      simp only [Pi.one_apply, setLIntegral_const, one_mul]
    rw [heq]
    exact (measurable_const.indicator hS).lintegral_prod_right'
  rw [sphericalCup, Measure.lintegral_bind hmeas.aemeasurable hg.aemeasurable]
  simp only [quarterCircleProbMeasure, lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  exact lintegral_map hg (linearEquivHomeomorph (sphericalRotation n t)).measurable

instance isProbabilityMeasure_sphericalCup {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sphericalCup μ) := by
  constructor
  have h := lintegral_sphericalCup μ measurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
  simp only [lintegral_const, measure_univ, mul_one, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero] at h
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  have hprod : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    field_simp [Real.pi_ne_zero]
  rwa [hprod, ENNReal.ofReal_one] at h

/-- `(t, q) ↦ T_t(q)` is quasi-measure-preserving from `quarterCircleProbMeasure.prod volume`
to `volume` because each `T_t` preserves `volume`. -/
theorem quasiMeasurePreserving_uncurry_sphericalInverseRotation (n : ℕ) :
    QuasiMeasurePreserving
      (Function.uncurry (fun t q ↦ sphericalInverseRotation n t q))
      (quarterCircleProbMeasure.prod volume) volume := by
  refine ⟨(measurable_uncurry_sphericalInverseRotation n).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_⟩
  let s' := toMeasurable volume s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs'_zero : volume s' = 0 := (measure_toMeasurable s).trans hzero
  have hle : (Measure.map (Function.uncurry (fun t q ↦ sphericalInverseRotation n t q))
      (quarterCircleProbMeasure.prod volume)) s ≤
      (Measure.map (Function.uncurry (fun t q ↦ sphericalInverseRotation n t q))
        (quarterCircleProbMeasure.prod volume)) s' :=
    measure_mono (subset_toMeasurable volume s)
  rw [Measure.map_apply (measurable_uncurry_sphericalInverseRotation n) hs'_meas,
    Measure.prod_apply ((measurable_uncurry_sphericalInverseRotation n) hs'_meas)] at hle
  have hslice : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹'
        ((Function.uncurry (fun t q ↦ sphericalInverseRotation n t q)) ⁻¹' s')) = 0 := by
    intro t
    have hpre : Prod.mk t ⁻¹'
        ((Function.uncurry (fun t q ↦ sphericalInverseRotation n t q)) ⁻¹' s') =
        (sphericalInverseRotation n t) ⁻¹' s' := rfl
    rw [hpre, (volume_preserving_sphericalInverseRotation n t).measure_preimage
      hs'_meas.nullMeasurableSet]
    exact hs'_zero
  simp only [hslice, lintegral_const, zero_mul] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- **Theorem 2.2** (`\label{maintheorem}`, Eq. `\eqref{maininequal}`):
For any `SFinite` positive Borel measure `μ` on `ℝⁿ × ℝⁿ`, any non-negative convex function
`Ψ : ℝ → ℝ`, and any `C¹` function `f : ℝⁿ → ℝ`,
`∫ Ψ(f(y) - f(x)) dμ(x, y) ≤ ∫ Ψ((π/2) ⟪∇f(u), v⟫) dμ̂(u, v)`. -/
theorem pisier_sphericalCup_ineq {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [SFinite μ]
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ Set.univ Ψ) (hΨ_nonneg : ∀ r, 0 ≤ Ψ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1)) ∂μ ≤
      ∫⁻ q, ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2))
        ∂(sphericalCup μ) := by
  have hΨ_cont : Continuous Ψ :=
    continuousOn_univ.mp (by simpa using hΨ_conv.continuousOn_interior)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgrad_cont : Continuous (gradient f) :=
    (hf.gradient_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hmeas_rhs : Measurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2))) := by
    refine ENNReal.measurable_ofReal.comp (hΨ_cont.measurable.comp ?_)
    exact measurable_const.mul
      ((hgrad_cont.comp continuous_fst).inner continuous_snd).measurable
  rw [lintegral_sphericalCup μ hmeas_rhs]
  have hswap :
      ENNReal.ofReal (2 / Real.pi) *
        ∫⁻ t in Set.Ioo 0 (Real.pi / 2),
          ∫⁻ p, ENNReal.ofReal (Ψ ((Real.pi / 2) *
            inner ℝ (gradient f (sphericalRotation n t p).1)
              (sphericalRotation n t p).2)) ∂μ =
      ∫⁻ p, ∫⁻ t,
        ENNReal.ofReal (Ψ ((Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1)
            (sphericalRotation n t p).2)) ∂quarterCircleProbMeasure ∂μ := by
    have hmeas_pair : Measurable (Function.uncurry
        (fun (t : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          ENNReal.ofReal (Ψ ((Real.pi / 2) *
            inner ℝ (gradient f (sphericalRotation n t p).1)
              (sphericalRotation n t p).2)))) :=
      hmeas_rhs.comp (measurable_uncurry_sphericalRotation n)
    rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
    simp only [quarterCircleProbMeasure, lintegral_smul_measure, smul_eq_mul]
    exact (lintegral_const_mul (ENNReal.ofReal (2 / Real.pi))
      hmeas_pair.lintegral_prod_left').symm
  rw [hswap]
  refine lintegral_mono fun p ↦ ?_
  let δ : ℝ → ℝ := fun t ↦
    (Real.pi / 2) * inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ f (sphericalRotation n s p).1)
        (inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2) t := by
    intro t
    have hpath : HasDerivAt (fun s : ℝ ↦ (sphericalRotation n s p).1)
        (sphericalRotation n t p).2 t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos s • p.1) (-Real.sin t • p.1) t :=
        (Real.hasDerivAt_cos t).smul_const p.1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin s • p.2) (Real.cos t • p.2) t :=
        (Real.hasDerivAt_sin t).smul_const p.2
      exact (h1.add h2 : HasDerivAt (fun s : ℝ ↦ Real.cos s • p.1 + Real.sin s • p.2)
        (-Real.sin t • p.1 + Real.cos t • p.2) t)
    have hf_at := (hf_diff (sphericalRotation n t p).1).hasFDerivAt.comp_hasDerivAt t hpath
    rwa [← inner_gradient_left] at hf_at
  have hcont_deriv : Continuous (fun t : ℝ ↦
      inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2) := by
    have hcont_rot : Continuous (fun t : ℝ ↦ sphericalRotation n t p) :=
      ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)).prodMk
        (((Real.continuous_sin.neg).smul continuous_const).add
          (Real.continuous_cos.smul continuous_const))
    exact (hgrad_cont.comp (continuous_fst.comp hcont_rot)).inner
      (continuous_snd.comp hcont_rot)
  have hftc : f p.2 - f p.1 = ∫ t, δ t ∂quarterCircleProbMeasure := by
    have h0 : (sphericalRotation n 0 p).1 = p.1 := by simp
    have hpi2 : (sphericalRotation n (Real.pi / 2) p).1 = p.2 := by simp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv t) (hcont_deriv.intervalIntegrable 0 (Real.pi / 2))
    rw [hpi2, h0] at hint
    simp only [quarterCircleProbMeasure, integral_smul_measure, smul_eq_mul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    dsimp only [δ]
    rw [intervalIntegral.integral_const_mul, hint, ENNReal.toReal_ofReal (by positivity)]
    field_simp [Real.pi_ne_zero]
  have hδ_cont : Continuous δ := continuous_const.mul hcont_deriv
  have hδ_int : Integrable δ quarterCircleProbMeasure :=
    (hδ_cont.integrableOn_Ioc).mono_set Ioo_subset_Ioc_self |>.smul_measure ENNReal.ofReal_ne_top
  have hΨδ_int : Integrable (fun t ↦ Ψ (δ t)) quarterCircleProbMeasure :=
    ((hΨ_cont.comp hδ_cont).integrableOn_Ioc).mono_set Ioo_subset_Ioc_self
      |>.smul_measure ENNReal.ofReal_ne_top
  have hjensen : Ψ (f p.2 - f p.1) ≤ ∫ t, Ψ (δ t) ∂quarterCircleProbMeasure := by
    rw [hftc]
    exact hΨ_conv.map_integral_le hΨ_cont.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hδ_int hΨδ_int
  rw [← ofReal_integral_eq_lintegral_ofReal hΨδ_int (Eventually.of_forall fun t ↦ hΨ_nonneg (δ t))]
  exact ENNReal.ofReal_le_ofReal hjensen

/-- Bochner-integral form of **Theorem 2.2**: integrability of the
spherical-cup gradient term implies integrability of `p ↦ Ψ(f(p.2) - f(p.1))` under `μ` together
with the Bochner integral inequality. -/
theorem pisier_sphericalCup_integral_ineq {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [SFinite μ]
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ Set.univ Ψ) (hΨ_nonneg : ∀ r, 0 ≤ Ψ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable
      (fun q ↦ Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) (sphericalCup μ)) :
    Integrable (fun p ↦ Ψ (f p.2 - f p.1)) μ ∧
      ∫ p, Ψ (f p.2 - f p.1) ∂μ ≤
        ∫ q, Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ∂(sphericalCup μ) := by
  have h := pisier_sphericalCup_ineq μ hΨ_conv hΨ_nonneg hf
  have hΨ_cont : Continuous Ψ :=
    continuousOn_univ.mp (by simpa using hΨ_conv.continuousOn_interior)
  have haes_lhs : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ Ψ (f p.2 - f p.1)) μ :=
    (hΨ_cont.comp ((hf.continuous.comp continuous_snd).sub
      (hf.continuous.comp continuous_fst))).aestronglyMeasurable
  have hrhs_eq := ofReal_integral_eq_lintegral_ofReal hint_rhs
    (Eventually.of_forall fun _ ↦ hΨ_nonneg _)
  have hint_lhs : Integrable (fun p ↦ Ψ (f p.2 - f p.1)) μ := by
    refine ⟨haes_lhs, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (∫⁻ p, ‖Ψ (f p.2 - f p.1)‖ₑ ∂μ) =
        ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1)) ∂μ :=
      lintegral_congr fun p ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hΨ_nonneg _)]
    rw [hen]
    exact lt_of_le_of_lt (h.trans_eq hrhs_eq.symm) ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦ hΨ_nonneg _),
    ← hrhs_eq] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ hΨ_nonneg _)).mp h

/-! ### Functional counterpart and `L^p` contraction (Section 3) -/

/-- The spherical cup density transform
`(U w)(u, v) = ŵ(u, v) = (2 / π) ∫₀^{π/2} w(u cos t - v sin t, u sin t + v cos t) dt`
(Eq. `\eqref{ptilde}`). -/
@[expose] def sphericalCupDensity {n : ℕ}
    (w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), w (sphericalInverseRotation n t q)

theorem sphericalCupDensity_def {n : ℕ}
    (w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sphericalCupDensity w q =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / 2), w (sphericalInverseRotation n t q) := rfl

/-- The extended-real spherical cup density transform on `[0, ∞]`-valued measurable functions. -/
@[expose] def sphericalCupDensityENNReal {n : ℕ}
    (w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / Real.pi) *
    ∫⁻ t in Set.Ioo 0 (Real.pi / 2), w (sphericalInverseRotation n t q)

theorem sphericalCupDensity_eq_integral_quarterCircle {n : ℕ}
    (w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sphericalCupDensity w q =
      ∫ t, w (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure := by
  simp only [sphericalCupDensity, quarterCircleProbMeasure, integral_smul_measure, smul_eq_mul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi)]

private lemma lintegral_sphericalRotation_withDensity {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hw_meas : Measurable w)
    {g : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hg_meas : Measurable g) (t : ℝ) :
    (∫⁻ p, g (sphericalRotation n t p) ∂(volume.withDensity w)) =
      ∫⁻ q, g q * w (sphericalInverseRotation n t q) := by
  change (∫⁻ p, (g ∘ (linearEquivHomeomorph (sphericalRotation n t))) p ∂(volume.withDensity w)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas
    (hg_meas.comp (linearEquivHomeomorph (sphericalRotation n t)).measurable)]
  have hmp := (volume_preserving_sphericalInverseRotation n t).lintegral_comp_emb
    (linearEquivHomeomorph (sphericalInverseRotation n t)).measurableEmbedding
    (fun p ↦ (w * (g ∘ (linearEquivHomeomorph (sphericalRotation n t)))) p)
  rw [← hmp]
  refine lintegral_congr fun q ↦ ?_
  simp only [Pi.mul_apply, Function.comp_apply, linearEquivHomeomorph_apply,
    sphericalInverseRotation, LinearEquiv.apply_symm_apply, mul_comm]

/-- **Theorem 3.1** (`\label{mainfunctionalcount}`, extended-real form):
Functional counterpart of Theorem 2.2 for any non-negative Borel measurable density `w`. -/
theorem pisier_sphericalCupDensityENNReal_ineq {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hw_meas : Measurable w)
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ Set.univ Ψ) (hΨ_nonneg : ∀ r, 0 ≤ Ψ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1)) * w p ≤
      ∫⁻ q, ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) *
        sphericalCupDensityENNReal w q := by
  have hth := pisier_sphericalCup_ineq (volume.withDensity w) hΨ_conv hΨ_nonneg hf
  have hΨ_cont : Continuous Ψ :=
    continuousOn_univ.mp (by simpa using hΨ_conv.continuousOn_interior)
  have hgrad_cont : Continuous (gradient f) :=
    (hf.gradient_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hmeas_lhs : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Ψ (f p.2 - f p.1))) :=
    ENNReal.measurable_ofReal.comp
      (hΨ_cont.measurable.comp (((hf.differentiable one_ne_zero).continuous.comp
        continuous_snd).sub ((hf.differentiable one_ne_zero).continuous.comp
          continuous_fst)).measurable)
  have hmeas_rhs : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2))) :=
    ENNReal.measurable_ofReal.comp (hΨ_cont.measurable.comp
      (measurable_const.mul ((hgrad_cont.comp continuous_fst).inner continuous_snd).measurable))
  rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hmeas_lhs,
    lintegral_sphericalCup (volume.withDensity w) hmeas_rhs] at hth
  simp only [Pi.mul_apply] at hth
  have hcomm : (∫⁻ p, w p * ENNReal.ofReal (Ψ (f p.2 - f p.1))) =
      ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1)) * w p :=
    lintegral_congr fun p ↦ mul_comm _ _
  rw [hcomm] at hth
  refine hth.trans (le_of_eq ?_)
  simp_rw [lintegral_sphericalRotation_withDensity hw_meas hmeas_rhs]
  have hmeas_pair : Measurable (Function.uncurry
      (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) *
          w (sphericalInverseRotation n t q))) :=
    (hmeas_rhs.comp measurable_snd).mul
      (hw_meas.comp (measurable_uncurry_sphericalInverseRotation n))
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable,
    ← lintegral_const_mul' (ENNReal.ofReal (2 / Real.pi)) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q ↦ ?_
  simp only [sphericalCupDensityENNReal]
  calc ENNReal.ofReal (2 / Real.pi) *
        ∫⁻ t in Set.Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) *
            w (sphericalInverseRotation n t q)
      = ∫⁻ t in Set.Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (2 / Real.pi) *
            (ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) *
              w (sphericalInverseRotation n t q)) :=
        (lintegral_const_mul' (ENNReal.ofReal (2 / Real.pi)) _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Set.Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) *
            (ENNReal.ofReal (2 / Real.pi) * w (sphericalInverseRotation n t q)) :=
        lintegral_congr fun t ↦ mul_left_comm _ _ _
    _ = ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)) *
          (ENNReal.ofReal (2 / Real.pi) *
            ∫⁻ t in Set.Ioo 0 (Real.pi / 2), w (sphericalInverseRotation n t q)) := by
        rw [lintegral_const_mul'
          (ENNReal.ofReal (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)))
          _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' (ENNReal.ofReal (2 / Real.pi)) _ ENNReal.ofReal_ne_top]

/-- For `w ∈ L¹(ℝⁿ × ℝⁿ)`, the slice `t ↦ w(T_t q)` is integrable on `(0, π/2)` for a.e. `q`,
so `sphericalCupDensity w q` coincides a.e. with the Bochner integral. -/
theorem sphericalCupDensity_ae_integrable {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_int : Integrable w volume) :
    ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      Integrable (fun t ↦ w (sphericalInverseRotation n t q)) quarterCircleProbMeasure := by
  have haes : AEStronglyMeasurable
      (Function.uncurry (fun t q ↦ w (sphericalInverseRotation n t q)))
      (quarterCircleProbMeasure.prod volume) :=
    hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_uncurry_sphericalInverseRotation n)
  have hnorm : (∫⁻ p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ‖w (sphericalInverseRotation n p.1 p.2)‖ₑ
        ∂(quarterCircleProbMeasure.prod volume)) < ⊤ := by
    change (∫⁻ p, ‖Function.uncurry (fun t q ↦ w (sphericalInverseRotation n t q)) p‖ₑ
      ∂(quarterCircleProbMeasure.prod volume)) < ⊤
    rw [lintegral_prod _ haes.eNorm]
    have hslice : ∀ t : ℝ,
        (∫⁻ q, ‖w (sphericalInverseRotation n t q)‖ₑ) = ∫⁻ p, ‖w p‖ₑ := fun t ↦
      (volume_preserving_sphericalInverseRotation n t).lintegral_comp_emb
        (linearEquivHomeomorph (sphericalInverseRotation n t)).measurableEmbedding
        (fun p ↦ ‖w p‖ₑ)
    have hslice' : (∫⁻ t, (∫⁻ q, ‖Function.uncurry
        (fun a b ↦ w (sphericalInverseRotation n a b)) (t, q)‖ₑ ∂volume)
        ∂quarterCircleProbMeasure) =
        ∫⁻ _, (∫⁻ p, ‖w p‖ₑ ∂volume) ∂quarterCircleProbMeasure :=
      lintegral_congr fun t ↦ hslice t
    rw [hslice', lintegral_const, measure_univ, mul_one]
    exact hw_int.2
  have hint_prod : Integrable
      (Function.uncurry (fun t q ↦ w (sphericalInverseRotation n t q)))
      (quarterCircleProbMeasure.prod volume) := ⟨haes, hnorm⟩
  exact hint_prod.prod_left_ae

/-- **Theorem 3.1**: Functional counterpart of Theorem 2.2
for any non-negative integrable density `w ∈ L¹(ℝⁿ × ℝⁿ)`. -/
theorem pisier_sphericalCupDensity_ineq {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ p, 0 ≤ w p) (hw_int : Integrable w volume)
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ Set.univ Ψ) (hΨ_nonneg : ∀ r, 0 ≤ Ψ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1) * w p) ≤
      ∫⁻ q, ENNReal.ofReal
        (Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) * sphericalCupDensity w q) := by
  have h := pisier_sphericalCupDensityENNReal_ineq
    (ENNReal.measurable_ofReal.comp hw_meas) hΨ_conv hΨ_nonneg hf
  have hlhs : (∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1) * w p)) =
      ∫⁻ p, ENNReal.ofReal (Ψ (f p.2 - f p.1)) * ENNReal.ofReal (w p) :=
    lintegral_congr fun p ↦ ENNReal.ofReal_mul (hΨ_nonneg _)
  rw [hlhs]
  refine h.trans (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [sphericalCupDensity_ae_integrable hw_int] with q hq
  have heq : sphericalCupDensityENNReal (ENNReal.ofReal ∘ w) q =
      ENNReal.ofReal (sphericalCupDensity w q) := by
    rw [sphericalCupDensity_eq_integral_quarterCircle,
      ofReal_integral_eq_lintegral_ofReal hq (Eventually.of_forall fun _ ↦ hw_nonneg _)]
    simp only [Function.comp, sphericalCupDensityENNReal, quarterCircleProbMeasure,
      lintegral_smul_measure, smul_eq_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [heq, ← ENNReal.ofReal_mul (hΨ_nonneg _)]

private lemma enorm_rpow_norm (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ₑ ^ r = ‖‖x‖ ^ r‖ₑ := by
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) r),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hr, ofReal_norm]

private lemma sphericalCupDensity_aestronglyMeasurable {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) :
    AEStronglyMeasurable (sphericalCupDensity w) volume := by
  have h1 : AEStronglyMeasurable
      (fun q ↦ ∫ t, w (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure) volume :=
    AEStronglyMeasurable.integral_prod_right'
      ((hw_meas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_uncurry_sphericalInverseRotation n)).prod_swap)
  exact h1.congr
    (Eventually.of_forall fun q ↦ (sphericalCupDensity_eq_integral_quarterCircle w q).symm)

private lemma ae_swap_of_ae_prod_rot {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hS_zero : volume S = 0) :
    ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      ∀ᵐ t ∂quarterCircleProbMeasure, sphericalInverseRotation n t q ∉ S := by
  have hmeas_notS : MeasurableSet
      {z : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        sphericalInverseRotation n z.1 z.2 ∉ S} :=
    ((measurable_uncurry_sphericalInverseRotation n) hS).compl
  have hae_prod : ∀ᵐ z ∂(quarterCircleProbMeasure.prod volume),
      sphericalInverseRotation n z.1 z.2 ∉ S := by
    rw [Measure.ae_prod_iff_ae_ae hmeas_notS]
    refine Eventually.of_forall fun t ↦ ?_
    rw [ae_iff]
    simp only [not_not]
    have hpre : {y | sphericalInverseRotation n t y ∈ S} =
        (sphericalInverseRotation n t) ⁻¹' S := rfl
    rw [hpre, (volume_preserving_sphericalInverseRotation n t).measure_preimage
      hS.nullMeasurableSet]
    exact hS_zero
  refine (Measure.ae_prod_iff_ae_ae (hmeas_notS.preimage measurable_swap)).mp ?_
  rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable
    (hmeas_notS.preimage measurable_swap)]
  exact hae_prod

private theorem sphericalCupDensity_eLpNormEssSup_le {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) (hfin : eLpNormEssSup w volume ≠ ⊤) :
    eLpNormEssSup (sphericalCupDensity w) volume ≤ eLpNormEssSup w volume := by
  let w₀ := hw_meas.mk w
  have hw₀ : Measurable w₀ := hw_meas.measurable_mk
  let C := (eLpNormEssSup w volume).toReal
  let N := toMeasurable volume ({x | w x ≠ w₀ x} ∪ {x | C < ‖w₀ x‖})
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : volume N = 0 := by
    rw [measure_toMeasurable]
    have hae : ∀ᵐ x ∂volume, ‖w₀ x‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume), hw_meas.ae_eq_mk] with x hx hmk
      rw [hmk, ← ofReal_norm] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx
    have hgt_zero : volume {x | C < ‖w₀ x‖} = 0 := by
      have hset : {x | C < ‖w₀ x‖} = {x | ¬ ‖w₀ x‖ ≤ C} := by
        ext x
        exact (not_le (a := ‖w₀ x‖) (b := C)).symm
      rw [hset]
      exact ae_iff.mp hae
    exact measure_mono_null (fun x hx ↦ hx) (measure_union_null hw_meas.ae_eq_mk hgt_zero)
  rw [← ENNReal.ofReal_toReal hfin]
  refine eLpNormEssSup_le_of_ae_bound (μ := volume) (f := sphericalCupDensity w) (C := C) ?_
  filter_upwards [ae_swap_of_ae_prod_rot hN_meas hN_zero] with q hq
  rw [sphericalCupDensity_eq_integral_quarterCircle]
  have hnotN : ∀ᵐ t ∂quarterCircleProbMeasure,
      w (sphericalInverseRotation n t q) = w₀ (sphericalInverseRotation n t q) ∧
        ‖w₀ (sphericalInverseRotation n t q)‖ ≤ C := by
    filter_upwards [hq] with t ht
    have hnot : sphericalInverseRotation n t q ∉
        ({x | w x ≠ w₀ x} ∪ {x | C < ‖w₀ x‖}) :=
      fun hmem ↦ ht (subset_toMeasurable volume _ hmem)
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_ne_iff, not_lt] at hnot
    exact hnot
  have hcongr : (∫ t, w (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure) =
      ∫ t, w₀ (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure :=
    integral_congr_ae (hnotN.mono fun _ ht ↦ ht.1)
  rw [hcongr]
  calc
    ‖∫ t, w₀ (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure‖ ≤
        ∫ t, ‖w₀ (sphericalInverseRotation n t q)‖ ∂quarterCircleProbMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂quarterCircleProbMeasure :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (hnotN.mono fun _ ht ↦ ht.2)
    _ = C := by simp

private theorem sphericalCupDensity_eLpNorm_finite_le {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (htop : p ≠ ⊤) (hmem : MemLp w p volume) :
    eLpNorm (sphericalCupDensity w) p volume ≤ eLpNorm w p volume := by
  let w₀ := hw_meas.mk w
  have hw₀ : Measurable w₀ := hw_meas.measurable_mk
  have haes_lhs : AEStronglyMeasurable (sphericalCupDensity w) volume :=
    sphericalCupDensity_aestronglyMeasurable hw_meas
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) htop
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp1
  have hrpow_conv := convexOn_rpow hp_ge1
  have hconv : ConvexOn ℝ Set.univ (fun r : ℝ ↦ |r| ^ p.toReal) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    calc
      |a * x + b * y| ^ p.toReal ≤ (a * |x| + b * |y|) ^ p.toReal := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
        calc
          |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
          _ = a * |x| + b * |y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * |x| ^ p.toReal + b * |y| ^ p.toReal := by
        simpa [smul_eq_mul] using hrpow_conv.2 (mem_Ici.mpr (abs_nonneg x))
          (mem_Ici.mpr (abs_nonneg y)) ha hb hab
  have hint_prod : Integrable
      (Function.uncurry (fun t q ↦ ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal))
      (quarterCircleProbMeasure.prod volume) := by
    have haes : AEStronglyMeasurable
        (Function.uncurry (fun t q ↦ ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal))
        (quarterCircleProbMeasure.prod volume) :=
      (hw_meas.norm.aemeasurable.pow_const
        p.toReal).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_uncurry_sphericalInverseRotation n)
    refine ⟨haes, ?_⟩
    change (∫⁻ z, ‖Function.uncurry
      (fun t q ↦ ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal) z‖ₑ
      ∂(quarterCircleProbMeasure.prod volume)) < ⊤
    rw [lintegral_prod _ haes.eNorm]
    have hslice : ∀ t : ℝ,
        (∫⁻ q, ‖‖w (sphericalInverseRotation n t q)‖ ^ p.toReal‖ₑ) =
          ∫⁻ x, ‖‖w x‖ ^ p.toReal‖ₑ := fun t ↦
      (volume_preserving_sphericalInverseRotation n t).lintegral_comp_emb
        (linearEquivHomeomorph (sphericalInverseRotation n t)).measurableEmbedding
        (fun x ↦ ‖‖w x‖ ^ p.toReal‖ₑ)
    have hslice' : (∫⁻ t, (∫⁻ q, ‖Function.uncurry
        (fun a b ↦ ‖w (sphericalInverseRotation n a b)‖ ^ p.toReal) (t, q)‖ₑ ∂volume)
        ∂quarterCircleProbMeasure) =
        ∫⁻ _, (∫⁻ x, ‖‖w x‖ ^ p.toReal‖ₑ ∂volume) ∂quarterCircleProbMeasure :=
      lintegral_congr fun t ↦ hslice t
    rw [hslice', lintegral_const, measure_univ, mul_one]
    exact (hmem.integrable_norm_rpow (by positivity) htop).2
  let N := toMeasurable volume {x | w x ≠ w₀ x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : volume N = 0 := (measure_toMeasurable _).trans hw_meas.ae_eq_mk
  have hae_slice :
      ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
        Integrable (fun t ↦ w (sphericalInverseRotation n t q)) quarterCircleProbMeasure := by
    filter_upwards [hint_prod.prod_left_ae, ae_swap_of_ae_prod_rot hN_meas hN_zero] with q hq hnotN
    have hq_eq : (fun t ↦ w (sphericalInverseRotation n t q)) =ᵐ[quarterCircleProbMeasure]
        (fun t ↦ w₀ (sphericalInverseRotation n t q)) := by
      filter_upwards [hnotN] with t ht
      by_contra hne
      exact ht (subset_toMeasurable volume {x | w x ≠ w₀ x} hne)
    have hrot_q : Measurable (fun t ↦ sphericalInverseRotation n t q) := by
      have hcont : Continuous (fun t ↦ sphericalInverseRotation n t q) := by
        simp only [sphericalInverseRotation_apply]
        exact ((Real.continuous_cos.smul continuous_const).sub
          (Real.continuous_sin.smul continuous_const)).prodMk
          ((Real.continuous_sin.smul continuous_const).add
            (Real.continuous_cos.smul continuous_const))
      exact hcont.measurable
    have hm : Measurable (fun t ↦ w₀ (sphericalInverseRotation n t q)) := hw₀.comp hrot_q
    have haes_q : AEStronglyMeasurable
        (fun t ↦ w (sphericalInverseRotation n t q)) quarterCircleProbMeasure :=
      hm.aestronglyMeasurable.congr hq_eq.symm
    have hmem_q :
        MemLp (fun t ↦ w (sphericalInverseRotation n t q)) p quarterCircleProbMeasure := by
      have h1 : MemLp (fun t ↦ ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal) (p / p)
          quarterCircleProbMeasure := by
        rw [ENNReal.div_self (by positivity) htop]
        exact memLp_one_iff_integrable.mpr hq
      exact (memLp_norm_rpow_iff (p := p) (q := p) haes_q (by positivity) htop).mp h1
    exact hmem_q.integrable hp1
  have hpointwise :
      ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
        ‖sphericalCupDensity w q‖ ^ p.toReal ≤
          ∫ t, ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal ∂quarterCircleProbMeasure := by
    filter_upwards [hae_slice, hint_prod.prod_left_ae] with q hq1 hq2
    rw [sphericalCupDensity_eq_integral_quarterCircle, Real.norm_eq_abs]
    have hj := hconv.map_integral_le (by simpa using hconv.continuousOn_interior) isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hq1
      (by simpa [Real.norm_eq_abs, Function.comp_def] using hq2)
    simpa [Real.norm_eq_abs] using hj
  have hint_rhs : Integrable
      (fun q ↦ ∫ t, ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal ∂quarterCircleProbMeasure)
      volume := hint_prod.integral_prod_right
  have hint_lhs : Integrable (fun q ↦ ‖sphericalCupDensity w q‖ ^ p.toReal) volume :=
    hint_rhs.mono' ((haes_lhs.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable)
      (by filter_upwards [hpointwise] with q hq; rwa [Real.norm_of_nonneg (by positivity)])
  have hmem_lhs : MemLp (sphericalCupDensity w) p volume := by
    have h1 : MemLp (fun q ↦ ‖sphericalCupDensity w q‖ ^ p.toReal) (p / p) volume := by
      rw [ENNReal.div_self (by positivity) htop]
      exact memLp_one_iff_integrable.mpr hint_lhs
    exact (memLp_norm_rpow_iff (p := p) (q := p) haes_lhs (by positivity) htop).mp h1
  rw [hmem_lhs.eLpNorm_eq_integral_rpow_norm (by positivity) htop,
    hmem.eLpNorm_eq_integral_rpow_norm (by positivity) htop]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    ?_ (by positivity))
  calc
    ∫ q, ‖sphericalCupDensity w q‖ ^ p.toReal ≤
        ∫ q, ∫ t, ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal ∂quarterCircleProbMeasure :=
      integral_mono_ae hint_lhs hint_rhs hpointwise
    _ = ∫ x : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          ‖w (sphericalInverseRotation n x.1 x.2)‖ ^ p.toReal
          ∂(quarterCircleProbMeasure.prod volume) :=
      (integral_prod_symm _ hint_prod).symm
    _ = ∫ t, ∫ q, ‖w (sphericalInverseRotation n t q)‖ ^ p.toReal ∂volume
          ∂quarterCircleProbMeasure :=
      integral_prod _ hint_prod
    _ = ∫ _, ∫ q, ‖w q‖ ^ p.toReal ∂volume ∂quarterCircleProbMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      exact (volume_preserving_sphericalInverseRotation n t).integral_comp
        (linearEquivHomeomorph (sphericalInverseRotation n t)).measurableEmbedding
        (fun q ↦ ‖w q‖ ^ p.toReal)
    _ = ∫ q, ‖w q‖ ^ p.toReal := by simp

/-- **Proposition 3.2 (part 1)**: The spherical cup density transform `U` is a contraction on
`Lᵖ(ℝⁿ × ℝⁿ)` for every `p ∈ [1, ∞]`. -/
theorem sphericalCupDensity_Lp_norm_le {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    eLpNorm (sphericalCupDensity w) p volume ≤ eLpNorm w p volume := by
  by_cases hmem : MemLp w p volume
  · by_cases htop : p = ⊤
    · subst htop
      have hlt : eLpNormEssSup w volume < ⊤ := by
        have h := hmem.eLpNorm_lt_top
        rwa [eLpNorm_exponent_top] at h
      rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
      · exact sphericalCupDensity_eLpNormEssSup_le hw_meas hlt.ne
      · exact hw_meas
      · exact sphericalCupDensity_aestronglyMeasurable hw_meas
    · exact sphericalCupDensity_eLpNorm_finite_le hw_meas hp1 htop hmem
  · have htop_eq : eLpNorm w p volume = ⊤ := by
      refine le_antisymm le_top (not_lt.mp fun hlt ↦ hmem ?_)
      by_cases htop : p = ⊤
      · subst htop
        have hlt' : eLpNormEssSup w volume < ⊤ := by
          rwa [eLpNorm_exponent_top] at hlt
        refine memLp_top_of_bound_eNorm hw_meas (eLpNormEssSup w volume).toNNReal ?_
        filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume)] with x hx
        exact hx.trans (le_of_eq (ENNReal.coe_toNNReal hlt'.ne).symm)
      · have hint_rpow : Integrable (fun x ↦ ‖w x‖ ^ p.toReal) volume := by
          refine ⟨(hw_meas.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable, ?_⟩
          have hlt' :=
            (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by positivity) htop hw_meas).mp hlt
          have hcongr : (∫⁻ x, ‖‖w x‖ ^ p.toReal‖ₑ) = ∫⁻ x, ‖w x‖ₑ ^ p.toReal :=
            lintegral_congr fun x ↦ (enorm_rpow_norm (w x) (by positivity)).symm
          rw [HasFiniteIntegral, hcongr]
          exact hlt'
        have h1 : MemLp (fun x ↦ ‖w x‖ ^ p.toReal) (p / p) volume := by
          rw [ENNReal.div_self (by positivity) htop]
          exact memLp_one_iff_integrable.mpr hint_rpow
        exact (memLp_norm_rpow_iff (p := p) (q := p) hw_meas (by positivity) htop).mp h1
    rw [htop_eq]
    exact le_top

end Papers.arxiv_2311_03506
