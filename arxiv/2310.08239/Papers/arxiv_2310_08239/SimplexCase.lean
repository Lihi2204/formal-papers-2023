/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Papers.arxiv_2310_08239.Defs
public import Papers.arxiv_2310_08239.WeightFunctional
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Orthogonal Polynomials on the Simplex

This module formalizes reflexive bivariate orthogonal polynomials on the two-simplex
`Ω = {(x, y) ∈ ℝ² | x ≥ 0, y ≥ 0, 1 - x - y ≥ 0}` for `W_{α, α, γ}(x, y) = (x y)^α (1 - x - y)^γ`
(`α, γ > -1`) under standard Lean axioms.

## Main declarations

* `simplexSet`, `simplexWeight`, `simplexWeight_isReflexive`: simplex domain and reflexive weight.
* `simplexWeight_hasFiniteMoments`, `simplexMoment_eq_beta`, `simplexFunctional`,
  `simplexFunctional_isReflexive`, `simplexFunctional_isPosDef`, `simplexMoment_pos`,
  `simplexMoment_succ_left`, `simplexMoment_succ_right`, `simplexMoment_one_half_zero_zero`:
  Beta-function moments, reflexivity, positive definiteness, and moment recurrences.
* `paperSimplexV0`, `paperSimplexV1`, `paperSimplexV2`, `erratum_simplexV1_not_ortho_unshifted`,
  `simplexV0`, `simplexV1`, `simplexV2`: explicit degree-`0, 1, 2` monic reflexive polynomial
  vectors in both Dunkl–Xu shifted parameters and unshifted `(α, γ)` parameters.
* `simplexC1`, `simplexC2`, `simplexC1_isReverse_simplexC2`, `simplexBandedD_isReverse`: explicit
  bidiagonal `C^{(α, γ)}_{n, i}` and three-band `D^{(α, γ)}_{n, i}` reverse matrix pairs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Section 6.2.

## Formalization Notes

Section 6.2 pairs `W_{α, α, γ}(x, y) = (x y)^α (1 - x - y)^γ` with Dunkl–Xu degree-`1, 2` MOPS
formulas (`[DX14, p. 36]`) for the shifted weight `x^{α - 1/2} y^{α - 1/2} (1 - x - y)^{γ - 1/2}`.
Theorem `erratum_simplexV1_not_ortho_unshifted` disproves unshifted orthogonality at `(1, 0)`, and
both shifted (`paperSimplexV1`, `paperSimplexV2`) and unshifted (`simplexV1`, `simplexV2`)
orthogonality are proved below.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Simplex domain and reflexive Jacobi-type weight -/

/-- The standard two-dimensional simplex `Ω = {(x, y) ∈ ℝ² | 0 ≤ x, 0 ≤ y, 0 ≤ 1 - x - y}`. -/
def simplexSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2}

/-- Definitional expansion of `simplexSet`. -/
theorem simplexSet_def :
    simplexSet = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2} := by rfl

/-- Membership characterization for `simplexSet`. -/
@[simp] theorem mem_simplexSet (p : ℝ × ℝ) :
    p ∈ simplexSet ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2 := by rfl

/-- The two-simplex `simplexSet` is measurable. -/
theorem simplexSet_measurableSet : MeasurableSet simplexSet := by
  rw [show simplexSet = {p : ℝ × ℝ | 0 ≤ p.1} ∩
      ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | 0 ≤ 1 - p.1 - p.2}) by ext; simp]
  exact ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_const
      ((continuous_const.sub continuous_fst).sub continuous_snd)))).measurableSet

/-- The two-simplex `simplexSet` is symmetric under coordinate swap `(x, y) ↔ (y, x)`. -/
theorem simplexSet_isSymmetricRegion : IsSymmetricRegion simplexSet := by
  rw [isSymmetricRegion_def]; intro x y; simp only [mem_simplexSet]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩

/-- The reflexive simplex weight function `W_{α, α, γ}(x, y) = (x y)^α (1 - x - y)^γ`. -/
noncomputable def simplexWeight (α γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 * p.2) ^ α * (1 - p.1 - p.2) ^ γ

/-- Definitional expansion of `simplexWeight`. -/
theorem simplexWeight_def (α γ : ℝ) :
    simplexWeight α γ = fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ α * (1 - p.1 - p.2) ^ γ := by rfl

/-- Pointwise evaluation of `simplexWeight`. -/
@[simp] theorem simplexWeight_apply (α γ : ℝ) (p : ℝ × ℝ) :
    simplexWeight α γ p = (p.1 * p.2) ^ α * (1 - p.1 - p.2) ^ γ := by rfl

/-- `simplexWeight α γ` is a reflexive weight function on `simplexSet`. -/
theorem simplexWeight_isReflexive (α γ : ℝ) : IsReflexiveWeight simplexSet (simplexWeight α γ) := by
  rw [isReflexiveWeight_def]
  refine ⟨simplexSet_isSymmetricRegion, fun x y _ ↦ ?_⟩
  simp only [simplexWeight_apply]; rw [mul_comm x y, show 1 - y - x = 1 - x - y by ring]

/-! ### 2. Open simplex reduction, Beta moments, and positive definiteness -/

private def openSimplex : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private theorem openSimplex_isOpen : IsOpen openSimplex := by
  rw [show openSimplex = {p : ℝ × ℝ | 0 < p.1} ∩
      ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < 1}) by ext; simp [openSimplex]]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private theorem openSimplex_subset_simplexSet : openSimplex ⊆ simplexSet :=
  fun ⟨_, _⟩ ⟨hx, hy, hxy⟩ ↦ ⟨hx.le, hy.le, by linarith⟩

private theorem restrict_simplexSet_eq_openSimplex :
    volume.restrict simplexSet = volume.restrict openSimplex := by
  apply Measure.restrict_congr_set
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod,
      Measure.prod_apply (simplexSet_measurableSet.diff openSimplex_isOpen.measurableSet)]
    have hae : ∀ᵐ x : ℝ ∂volume, volume (Prod.mk x ⁻¹' (simplexSet \ openSimplex)) = 0 := by
      filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx0
      have hsub : Prod.mk x ⁻¹' (simplexSet \ openSimplex) ⊆ ({0, 1 - x} : Set ℝ) := by
        intro y ⟨⟨hx_nn, hy_nn, hsum_le⟩, hnot⟩
        by_contra hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
        exact hnot ⟨lt_of_le_of_ne hx_nn hx0.symm, lt_of_le_of_ne hy_nn (Ne.symm hmem.1),
          lt_of_le_of_ne (by linarith) fun h ↦ hmem.2 (by linarith)⟩
      exact measure_mono_null hsub
        (Set.Countable.measure_zero (Set.Finite.countable (by simp)) volume)
    simpa using lintegral_congr_ae hae
  · rw [Set.sdiff_eq_empty.mpr openSimplex_subset_simplexSet, measure_empty]

private theorem scaled_beta_slice {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * (c - y) ^ (b - 1)) (Set.Ioo 0 c) volume ∧
      (∫ y in Set.Ioo 0 c, y ^ (a - 1) * (c - y) ^ (b - 1)) = c ^ (a + b - 1) * beta a b := by
  let φ : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)
  have hφ_int : IntervalIntegrable φ volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hφ_val : (∫ t in (0 : ℝ)..1, φ t) = beta a b := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  have hcomp_int : IntervalIntegrable (fun y ↦ φ (c⁻¹ * y)) volume 0 c := by
    simpa [div_inv_eq_mul] using hφ_int.comp_mul_left (c := c⁻¹)
  have hcomp_val : (∫ y in (0 : ℝ)..c, φ (c⁻¹ * y)) = c * beta a b := by
    rw [intervalIntegral.integral_comp_mul_left φ (inv_ne_zero hc.ne')]
    simp [inv_mul_cancel₀ hc.ne', hφ_val]
  have hIoo_int_scaled :
      IntegrableOn (fun y ↦ c ^ (a + b - 2) * φ (c⁻¹ * y)) (Set.Ioo 0 c) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp
      (hcomp_int.const_mul (c ^ (a + b - 2)))
  have hcongr : Set.EqOn (fun y : ℝ ↦ y ^ (a - 1) * (c - y) ^ (b - 1))
      (fun y : ℝ ↦ c ^ (a + b - 2) * φ (c⁻¹ * y)) (Set.Ioo 0 c) := fun y ⟨hy0, hyc⟩ ↦ by
    dsimp only
    have ht0 : 0 ≤ c⁻¹ * y := mul_nonneg (inv_nonneg.mpr hc.le) hy0.le
    have ht1 : 0 ≤ 1 - c⁻¹ * y := by linarith [(inv_mul_lt_iff₀ hc).mpr (by linarith : y < c * 1)]
    have hrpow1 : y ^ (a - 1) = c ^ (a - 1) * (c⁻¹ * y) ^ (a - 1) := by
      conv_lhs => rw [(mul_inv_cancel_left₀ hc.ne' y).symm]
      exact Real.mul_rpow hc.le ht0
    have hrpow2 : (c - y) ^ (b - 1) = c ^ (b - 1) * (1 - c⁻¹ * y) ^ (b - 1) := by
      rw [show c - y = c * (1 - c⁻¹ * y) by rw [mul_sub, mul_one, mul_inv_cancel_left₀ hc.ne'],
        Real.mul_rpow hc.le ht1]
    rw [hrpow1, hrpow2, show c ^ (a - 1) * (c⁻¹ * y) ^ (a - 1) *
        (c ^ (b - 1) * (1 - c⁻¹ * y) ^ (b - 1)) = (c ^ (a - 1) * c ^ (b - 1)) * φ (c⁻¹ * y) by ring,
      ← Real.rpow_add hc, show a - 1 + (b - 1) = a + b - 2 by ring]
  refine ⟨hIoo_int_scaled.congr_fun hcongr.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_const_mul, hcomp_val,
    ← mul_assoc, ← Real.rpow_add_one hc.ne', show a + b - 2 + 1 = a + b - 1 by ring]

private theorem openSimplex_integrand_eq_slice (α γ : ℝ) (m n : ℕ) (x y : ℝ) :
    openSimplex.indicator (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n * simplexWeight α γ p) (x, y) =
      (Set.Ioo 0 1).indicator (fun u ↦ u ^ (α + m) *
        (Set.Ioo 0 (1 - u)).indicator (fun v ↦ v ^ (α + n) * (1 - u - v) ^ γ) y) x := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]; rcases hx with ⟨hx0, hx1⟩
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
    · rw [Set.indicator_of_mem hy]; rcases hy with ⟨hy0, hy1⟩
      rw [Set.indicator_of_mem (⟨hx0, hy0, by linarith⟩ : (x, y) ∈ openSimplex),
        simplexWeight_apply, Real.mul_rpow hx0.le hy0.le, ← Real.rpow_natCast x m,
        ← Real.rpow_natCast y n,
        show x ^ (m : ℝ) * y ^ (n : ℝ) * (x ^ α * y ^ α * (1 - x - y) ^ γ) =
          (x ^ α * x ^ (m : ℝ)) * ((y ^ α * y ^ (n : ℝ)) * (1 - x - y) ^ γ) by ring,
        ← Real.rpow_add hx0, ← Real.rpow_add hy0]
    · rw [Set.indicator_of_notMem (s := openSimplex) (fun ⟨_, hy0, hxy⟩ ↦ hy ⟨hy0, by linarith⟩),
        Set.indicator_of_notMem hy, mul_zero]
  · rw [Set.indicator_of_notMem (s := openSimplex) (fun ⟨hx0, _, hxy⟩ ↦ hx ⟨hx0, by linarith⟩),
      Set.indicator_of_notMem hx]

private theorem openSimplex_moment_integrable_and_eq {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    (m n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n * simplexWeight α γ p) openSimplex volume ∧
      (∫ p in openSimplex, p.1 ^ m * p.2 ^ n * simplexWeight α γ p) =
        beta (α + m + 1) (α + γ + n + 2) * beta (α + n + 1) (γ + 1) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ m * p.2 ^ n * simplexWeight α γ p
  let G : ℝ × ℝ → ℝ := openSimplex.indicator f
  have hcontOn : ContinuousOn f openSimplex :=
    ((continuousOn_fst.pow m).mul (continuousOn_snd.pow n)).mul
      (((continuousOn_fst.mul continuousOn_snd).rpow_const (s := openSimplex)
          fun p ⟨hx, hy, _⟩ ↦ Or.inl (mul_pos hx hy).ne').mul
        (((continuousOn_const.sub continuousOn_fst).sub continuousOn_snd).rpow_const
          (s := openSimplex) fun p ⟨_, _, hxy⟩ ↦ Or.inl (by change 1 - p.1 - p.2 ≠ 0; linarith)))
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (aestronglyMeasurable_indicator_iff openSimplex_isOpen.measurableSet).mpr
      (hcontOn.aestronglyMeasurable openSimplex_isOpen.measurableSet)
  have hG_nonneg : ∀ x y : ℝ, 0 ≤ G (x, y) := fun x y ↦ by
    by_cases hp : (x, y) ∈ openSimplex
    · rw [show G (x, y) = f (x, y) from Set.indicator_of_mem hp f]
      rcases hp with ⟨hx, hy, hxy⟩
      exact mul_nonneg (mul_nonneg (pow_nonneg hx.le m) (pow_nonneg hy.le n))
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg hx.le hy.le) α)
          (Real.rpow_nonneg (by linarith) γ))
    · simp [G, Set.indicator_of_notMem hp]
  have ha_in : 0 < α + n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb_in : 0 < γ + 1 := by linarith
  have ha_out : 0 < α + m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb_out : 0 < α + γ + n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfun : ∀ x : ℝ, (fun y ↦ G (x, y)) = fun y ↦ (Set.Ioo 0 1).indicator (fun u ↦ u ^ (α + m) *
      (Set.Ioo 0 (1 - u)).indicator (fun v ↦ v ^ (α + n) * (1 - u - v) ^ γ) y) x :=
    fun x ↦ funext (openSimplex_integrand_eq_slice α γ m n x)
  have hslice_int : ∀ x : ℝ, Integrable (fun y ↦ G (x, y)) volume := fun x ↦ by
    rw [hfun x]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
      have hinner := (scaled_beta_slice ha_in hb_in (by linarith [hx.2] : 0 < 1 - x)).1
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hinner.congr_fun (fun _ _ ↦ by ring_nf) measurableSet_Ioo)).const_mul (x ^ (α + m))
    · simp only [Set.indicator_of_notMem hx]; exact integrable_zero ℝ ℝ volume
  have hslice_val : ∀ x : ℝ, (∫ y : ℝ, G (x, y)) = (Set.Ioo 0 1).indicator
      (fun u ↦ (u ^ (α + m) * (1 - u) ^ (α + γ + n + 1)) * beta (α + n + 1) (γ + 1)) x := fun x ↦ by
    rw [hfun x]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
      rw [integral_const_mul, integral_indicator measurableSet_Ioo]
      have hval := (scaled_beta_slice ha_in hb_in (by linarith [hx.2] : 0 < 1 - x)).2
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun v : ℝ ↦
          v ^ (α + n + 1 - 1) * (1 - x - v) ^ (γ + 1 - 1)) (fun _ _ ↦ by ring_nf), hval,
        show α + n + 1 + (γ + 1) - 1 = α + γ + n + 1 by ring, mul_assoc]
    · simp [Set.indicator_of_notMem hx]
  have houter_norm_int : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖G (x, y)‖) volume := by
    have hbase := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha_out, hb_out⟩
    rw [show (fun x : ℝ ↦ ∫ y : ℝ, ‖G (x, y)‖) = (Set.Ioo 0 1).indicator
        (fun u ↦ (u ^ (α + m) * (1 - u) ^ (α + γ + n + 1)) * beta (α + n + 1) (γ + 1)) by
      ext x; rw [show (fun y ↦ ‖G (x, y)‖) = fun y ↦ G (x, y) from
        funext fun y ↦ Real.norm_of_nonneg (hG_nonneg x y), hslice_val x]]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((hbase.congr_fun (fun _ _ ↦ by ring_nf) measurableSet_Ioo).mul_const _)
  have hG_int_prod : Integrable G (volume.prod volume) :=
    (MeasureTheory.integrable_prod_iff hG_meas).mpr
      ⟨Filter.Eventually.of_forall hslice_int, houter_norm_int⟩
  refine ⟨by rwa [← integrable_indicator_iff openSimplex_isOpen.measurableSet,
    Measure.volume_eq_prod], ?_⟩
  rw [← integral_indicator openSimplex_isOpen.measurableSet, Measure.volume_eq_prod,
    MeasureTheory.integral_prod G hG_int_prod]
  simp_rw [hslice_val]
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const]
  have houter_val := TauCeti.integral_rpow_mul_one_sub_rpow ha_out hb_out
  rw [show α + m + 1 - 1 = α + m by ring,
    show α + γ + n + 2 - 1 = α + γ + n + 1 by ring] at houter_val
  rw [houter_val]

/-- For `α > -1` and `γ > -1`, `simplexWeight α γ` has finite moments on `simplexSet`. -/
theorem simplexWeight_hasFiniteMoments {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    HasFiniteMoments simplexSet (simplexWeight α γ) := by
  rw [hasFiniteMoments_def]; intro m n
  unfold IntegrableOn; rw [restrict_simplexSet_eq_openSimplex]
  exact (openSimplex_moment_integrable_and_eq hα hγ m n).1

/-- Exact Beta-function formula for bivariate moments of `simplexWeight α γ` on `simplexSet`. -/
theorem simplexMoment_eq_beta {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (m n : ℕ) :
    weightMomentFunctional simplexSet (simplexWeight α γ)
        (simplexWeight_hasFiniteMoments hα hγ) (monomialBiv m n) =
      beta (α + m + 1) (α + γ + n + 2) * beta (α + n + 1) (γ + 1) := by
  rw [weightMomentFunctional_apply]; simp only [eval_monomialBiv]
  rw [restrict_simplexSet_eq_openSimplex]
  exact (openSimplex_moment_integrable_and_eq hα hγ m n).2

/-- Bivariate moment linear functional associated with `simplexWeight α γ` on `simplexSet`. -/
noncomputable def simplexFunctional {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  weightMomentFunctional simplexSet (simplexWeight α γ) (simplexWeight_hasFiniteMoments hα hγ)

/-- Definitional expansion of `simplexFunctional`. -/
theorem simplexFunctional_def {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    simplexFunctional hα hγ =
      weightMomentFunctional simplexSet (simplexWeight α γ)
        (simplexWeight_hasFiniteMoments hα hγ) := by rfl

/-- Evaluation of `simplexFunctional` as an integral over `simplexSet`. -/
@[simp] theorem simplexFunctional_apply {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ)
    (f : MvPolynomial (Fin 2) ℝ) :
    simplexFunctional hα hγ f =
      ∫ p in simplexSet, MvPolynomial.eval ![p.1, p.2] f * simplexWeight α γ p := by
  rw [simplexFunctional_def, weightMomentFunctional_apply]

/-- The simplex moment functional is reflexive. -/
theorem simplexFunctional_isReflexive {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    IsReflexiveFunctional (simplexFunctional hα hγ) :=
  weightMomentFunctional_isReflexive simplexSet_measurableSet
    (simplexWeight_hasFiniteMoments hα hγ) (simplexWeight_isReflexive α γ)

/-- The simplex moment functional is positive definite for `α > -1` and `γ > -1`. -/
theorem simplexFunctional_isPosDef {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    IsPosDefFunctional (simplexFunctional hα hγ) := by
  refine weightMomentFunctional_isPosDef_of_open simplexSet_measurableSet openSimplex_isOpen
    ⟨(1 / 4, 1 / 4), by simp [openSimplex]; norm_num⟩ openSimplex_subset_simplexSet
    (simplexWeight_hasFiniteMoments hα hγ) ?_ ?_
  · exact fun ⟨x, y⟩ ⟨hx, hy, hxy⟩ ↦
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hx hy) α) (Real.rpow_nonneg hxy γ)
  · exact fun ⟨x, y⟩ ⟨hx, hy, hxy⟩ ↦
      mul_pos (Real.rpow_pos_of_pos (mul_pos hx hy) α) (Real.rpow_pos_of_pos (by linarith) γ)

/-- Every monomial moment of `simplexFunctional` is strictly positive. -/
theorem simplexMoment_pos {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (m n : ℕ) :
    0 < simplexFunctional hα hγ (monomialBiv m n) := by
  rw [simplexFunctional_def, simplexMoment_eq_beta hα hγ m n]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact mul_pos (beta_pos (by linarith) (by linarith)) (beta_pos (by linarith) (by linarith))

/-- First-exponent recurrence `μ_{m+1, n} = ((α + m + 1) / (2α + γ + m + n + 3)) μ_{m, n}`. -/
theorem simplexMoment_succ_left {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (m n : ℕ) :
    simplexFunctional hα hγ (monomialBiv (m + 1) n) =
      (α + m + 1) / (2 * α + γ + m + n + 3) * simplexFunctional hα hγ (monomialBiv m n) := by
  rw [simplexFunctional_def, simplexMoment_eq_beta hα hγ (m + 1) n,
    simplexMoment_eq_beta hα hγ m n]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show α + ((m + 1 : ℕ) : ℝ) + 1 = (α + (m : ℝ) + 1) + 1 by push_cast; ring,
    beta_add_one_left (by linarith) (by linarith),
    show (α + (m : ℝ) + 1) + (α + γ + (n : ℝ) + 2) = 2 * α + γ + m + n + 3 by ring, mul_assoc]

/-- Second-exponent recurrence `μ_{m, n+1} = ((α + n + 1) / (2α + γ + m + n + 3)) μ_{m, n}`. -/
theorem simplexMoment_succ_right {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (m n : ℕ) :
    simplexFunctional hα hγ (monomialBiv m (n + 1)) =
      (α + n + 1) / (2 * α + γ + m + n + 3) * simplexFunctional hα hγ (monomialBiv m n) := by
  have href := (isReflexiveFunctional_def _).mp (simplexFunctional_isReflexive hα hγ)
  rw [href m (n + 1), simplexMoment_succ_left hα hγ n m, href n m,
    show 2 * α + γ + (n : ℝ) + (m : ℝ) + 3 = 2 * α + γ + m + n + 3 by ring]

/-- Exact total mass `μ_{0, 0} = 16 / 945` for `α = 1` and `γ = 1 / 2`. -/
theorem simplexMoment_one_half_zero_zero :
    simplexFunctional (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1 / 2)
        (monomialBiv 0 0) = 16 / 945 := by
  rw [simplexFunctional_def, simplexMoment_eq_beta (by norm_num) (by norm_num) 0 0,
    show (1 : ℝ) + (0 : ℕ) + 1 = 1 + 1 by norm_num,
    show (1 : ℝ) + 1 / 2 + (0 : ℕ) + 2 = 7 / 2 by norm_num,
    show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
    beta_add_one_left (by norm_num) (by norm_num), beta_one_left (by norm_num),
    beta_add_one_left (by norm_num) (by norm_num), beta_one_left (by norm_num)]
  norm_num

/-! ### 3. Explicit low-degree MOPS vectors, Dunkl–Xu shift erratum, and repaired formulas -/

/-- The degree-`0` simplex MOPS vector `(1)`. -/
noncomputable def paperSimplexV0 : Fin 1 → MvPolynomial (Fin 2) ℝ := ![1]

/-- Entrywise evaluation of `paperSimplexV0`. -/
@[simp] theorem paperSimplexV0_apply (k : Fin 1) : paperSimplexV0 k = 1 := by fin_cases k; rfl

/-- Printed degree-`1` polynomial vector in Dunkl–Xu shifted parameters. -/
noncomputable def paperSimplexV1 (α γ : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![varX - MvPolynomial.C ((2 * α + 1) / (4 * α + 2 * γ + 3)),
    varY - MvPolynomial.C ((2 * α + 1) / (4 * α + 2 * γ + 3))]

/-- Definitional expansion of `paperSimplexV1`. -/
theorem paperSimplexV1_def (α γ : ℝ) : paperSimplexV1 α γ =
    ![varX - MvPolynomial.C ((2 * α + 1) / (4 * α + 2 * γ + 3)),
      varY - MvPolynomial.C ((2 * α + 1) / (4 * α + 2 * γ + 3))] := by rfl

/-- Printed degree-`2` polynomial vector in Dunkl–Xu shifted parameters. -/
noncomputable def paperSimplexV2 (α γ : ℝ) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![varX ^ 2 - MvPolynomial.C (2 * (2 * α + 3) / (4 * α + 2 * γ + 7)) * varX +
      MvPolynomial.C ((2 * α + 1) * (2 * α + 3) / ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7))),
    varX * varY - MvPolynomial.C ((2 * α + 1) / (4 * α + 2 * γ + 7)) * (varX + varY) +
      MvPolynomial.C ((2 * α + 1) ^ 2 / ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7))),
    varY ^ 2 - MvPolynomial.C (2 * (2 * α + 3) / (4 * α + 2 * γ + 7)) * varY +
      MvPolynomial.C ((2 * α + 1) * (2 * α + 3) / ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7)))]

/-- Definitional expansion of `paperSimplexV2`. -/
theorem paperSimplexV2_def (α γ : ℝ) : paperSimplexV2 α γ =
    ![varX ^ 2 - MvPolynomial.C (2 * (2 * α + 3) / (4 * α + 2 * γ + 7)) * varX +
        MvPolynomial.C ((2 * α + 1) * (2 * α + 3) / ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7))),
      varX * varY - MvPolynomial.C ((2 * α + 1) / (4 * α + 2 * γ + 7)) * (varX + varY) +
        MvPolynomial.C ((2 * α + 1) ^ 2 / ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7))),
      varY ^ 2 - MvPolynomial.C (2 * (2 * α + 3) / (4 * α + 2 * γ + 7)) * varY +
        MvPolynomial.C ((2 * α + 1) * (2 * α + 3) / ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7)))] :=
  by rfl

/-- The degree-`0` simplex MOPS vector `(1)` for `W_{α, α, γ}`. -/
noncomputable def simplexV0 : Fin 1 → MvPolynomial (Fin 2) ℝ := ![1]

/-- Entrywise evaluation of `simplexV0`. -/
@[simp] theorem simplexV0_apply (k : Fin 1) : simplexV0 k = 1 := by fin_cases k; rfl

/-- Degree-`1` monic orthogonal polynomial vector for the unshifted simplex weight `W_{α, α, γ}`. -/
noncomputable def simplexV1 (α γ : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![varX - MvPolynomial.C ((α + 1) / (2 * α + γ + 3)),
    varY - MvPolynomial.C ((α + 1) / (2 * α + γ + 3))]

/-- Definitional expansion of `simplexV1`. -/
theorem simplexV1_def (α γ : ℝ) : simplexV1 α γ =
    ![varX - MvPolynomial.C ((α + 1) / (2 * α + γ + 3)),
      varY - MvPolynomial.C ((α + 1) / (2 * α + γ + 3))] := by rfl

/-- Degree-`2` monic orthogonal polynomial vector for the unshifted simplex weight `W_{α, α, γ}`. -/
noncomputable def simplexV2 (α γ : ℝ) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![varX ^ 2 - MvPolynomial.C (2 * (α + 2) / (2 * α + γ + 5)) * varX +
      MvPolynomial.C ((α + 1) * (α + 2) / ((2 * α + γ + 4) * (2 * α + γ + 5))),
    varX * varY - MvPolynomial.C ((α + 1) / (2 * α + γ + 5)) * (varX + varY) +
      MvPolynomial.C ((α + 1) ^ 2 / ((2 * α + γ + 4) * (2 * α + γ + 5))),
    varY ^ 2 - MvPolynomial.C (2 * (α + 2) / (2 * α + γ + 5)) * varY +
      MvPolynomial.C ((α + 1) * (α + 2) / ((2 * α + γ + 4) * (2 * α + γ + 5)))]

/-- Definitional expansion of `simplexV2`. -/
theorem simplexV2_def (α γ : ℝ) : simplexV2 α γ =
    ![varX ^ 2 - MvPolynomial.C (2 * (α + 2) / (2 * α + γ + 5)) * varX +
        MvPolynomial.C ((α + 1) * (α + 2) / ((2 * α + γ + 4) * (2 * α + γ + 5))),
      varX * varY - MvPolynomial.C ((α + 1) / (2 * α + γ + 5)) * (varX + varY) +
        MvPolynomial.C ((α + 1) ^ 2 / ((2 * α + γ + 4) * (2 * α + γ + 5))),
      varY ^ 2 - MvPolynomial.C (2 * (α + 2) / (2 * α + γ + 5)) * varY +
        MvPolynomial.C ((α + 1) * (α + 2) / ((2 * α + γ + 4) * (2 * α + γ + 5)))] := by rfl

private theorem shift_scale_div (a b c d : ℝ) {s : ℝ} (hs : s ≠ 0)
    (ha : a = c / s) (hb : b = d / s) : a / b = c / d := by
  rw [ha, hb, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv,
    show c * s⁻¹ * (d⁻¹ * s) = c * d⁻¹ * (s⁻¹ * s) by ring, inv_mul_cancel₀ hs, mul_one,
    ← div_eq_mul_inv]

/-- `paperSimplexV0` coincides with `simplexV0`. -/
theorem paperSimplexV0_eq_simplexV0 : paperSimplexV0 = simplexV0 := by rfl

/-- `paperSimplexV1 α γ` equals `simplexV1 (α - 1 / 2) (γ - 1 / 2)` (Dunkl–Xu parameter shift). -/
theorem paperSimplexV1_eq_shifted (α γ : ℝ) :
    paperSimplexV1 α γ = simplexV1 (α - 1 / 2) (γ - 1 / 2) := by
  rw [paperSimplexV1_def, simplexV1_def,
    shift_scale_div ((α - 1 / 2) + 1) (2 * (α - 1 / 2) + (γ - 1 / 2) + 3) (2 * α + 1)
      (4 * α + 2 * γ + 3) (by norm_num : (2 : ℝ) ≠ 0) (by ring) (by ring)]

/-- `paperSimplexV2 α γ` equals `simplexV2 (α - 1 / 2) (γ - 1 / 2)` (Dunkl–Xu parameter shift). -/
theorem paperSimplexV2_eq_shifted (α γ : ℝ) :
    paperSimplexV2 α γ = simplexV2 (α - 1 / 2) (γ - 1 / 2) := by
  rw [paperSimplexV2_def, simplexV2_def,
    shift_scale_div (2 * ((α - 1 / 2) + 2)) (2 * (α - 1 / 2) + (γ - 1 / 2) + 5) (2 * (2 * α + 3))
      (4 * α + 2 * γ + 7) (by norm_num : (2 : ℝ) ≠ 0) (by ring) (by ring),
    shift_scale_div (((α - 1 / 2) + 1) * ((α - 1 / 2) + 2))
      ((2 * (α - 1 / 2) + (γ - 1 / 2) + 4) * (2 * (α - 1 / 2) + (γ - 1 / 2) + 5))
      ((2 * α + 1) * (2 * α + 3)) ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7))
      (by norm_num : (4 : ℝ) ≠ 0) (by ring) (by ring),
    shift_scale_div ((α - 1 / 2) + 1) (2 * (α - 1 / 2) + (γ - 1 / 2) + 5) (2 * α + 1)
      (4 * α + 2 * γ + 7) (by norm_num : (2 : ℝ) ≠ 0) (by ring) (by ring),
    shift_scale_div (((α - 1 / 2) + 1) ^ 2)
      ((2 * (α - 1 / 2) + (γ - 1 / 2) + 4) * (2 * (α - 1 / 2) + (γ - 1 / 2) + 5))
      ((2 * α + 1) ^ 2) ((4 * α + 2 * γ + 5) * (4 * α + 2 * γ + 7))
      (by norm_num : (4 : ℝ) ≠ 0) (by ring) (by ring)]

private theorem varX_eq_monomialBiv : varX = monomialBiv 1 0 := by simp [monomialBiv_def]
private theorem varY_eq_monomialBiv : varY = monomialBiv 0 1 := by simp [monomialBiv_def]

private theorem totalDegree_linear_le_one (a b c : ℝ) :
    (MvPolynomial.C a * varX + MvPolynomial.C b * varY + MvPolynomial.C c).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      ((MvPolynomial.totalDegree_mul _ _).trans ?_))) (by simp)) <;>
    simp [varX_eq_monomialBiv, varY_eq_monomialBiv, totalDegree_monomialBiv]

/-- Every entry of `simplexV0` is monic of degree `0`. -/
theorem simplexV0_isMonic (k : Fin 1) : IsMonicBivPoly 0 k (simplexV0 k) := by
  simp [isMonicBivPoly_zero_iff]

/-- `simplexV0` is a reflexive polynomial vector. -/
theorem simplexV0_isReflexive : IsReflexivePolyVec simplexV0 := by
  rw [isReflexivePolyVec_iff]; intro k; fin_cases k; simp

/-- Every entry of `simplexV1 α γ` is monic of degree `1`. -/
theorem simplexV1_isMonic (α γ : ℝ) (k : Fin 2) : IsMonicBivPoly 1 k (simplexV1 α γ k) := by
  rw [isMonicBivPoly_iff_sub_mem (by omega), MvPolynomial.mem_restrictTotalDegree]
  fin_cases k <;>
    simp [simplexV1_def, canonicalBasisVec_apply, monomialBiv_def, ← map_neg, sub_eq_add_neg]

/-- `simplexV1 α γ` is a reflexive polynomial vector. -/
theorem simplexV1_isReflexive (α γ : ℝ) : IsReflexivePolyVec (simplexV1 α γ) := by
  rw [isReflexivePolyVec_iff_swapVars]; intro k; fin_cases k <;> simp [simplexV1_def]

/-- `simplexV2 α γ` is a reflexive polynomial vector. -/
theorem simplexV2_isReflexive (α γ : ℝ) : IsReflexivePolyVec (simplexV2 α γ) := by
  rw [isReflexivePolyVec_iff_swapVars]; intro k; fin_cases k <;>
    simp [simplexV2_def, mul_comm varY varX, add_comm varY varX]

/-- Every entry of `simplexV2 α γ` is monic of degree `2`. -/
theorem simplexV2_isMonic (α γ : ℝ) (k : Fin 3) : IsMonicBivPoly 2 k (simplexV2 α γ k) := by
  have h0 : IsMonicBivPoly 2 0 (simplexV2 α γ 0) := by
    rw [isMonicBivPoly_iff_sub_mem (by omega), MvPolynomial.mem_restrictTotalDegree,
      show simplexV2 α γ 0 - canonicalBasisVec 2 0 =
        MvPolynomial.C (-(2 * (α + 2) / (2 * α + γ + 5))) * varX + MvPolynomial.C 0 * varY +
          MvPolynomial.C ((α + 1) * (α + 2) / ((2 * α + γ + 4) * (2 * α + γ + 5))) by
        simp only [simplexV2_def, Matrix.cons_val_zero, canonicalBasisVec_apply, Fin.val_zero,
          Nat.sub_zero, monomialBiv_def, pow_zero, mul_one, map_neg, neg_mul, map_zero, zero_mul]
        ring]
    exact totalDegree_linear_le_one _ _ _
  fin_cases k
  · exact h0
  · rw [isMonicBivPoly_iff_sub_mem (by omega), MvPolynomial.mem_restrictTotalDegree]
    change (simplexV2 α γ 1 - canonicalBasisVec 2 1).totalDegree ≤ 2 - 1
    rw [show simplexV2 α γ 1 - canonicalBasisVec 2 1 =
        MvPolynomial.C (-((α + 1) / (2 * α + γ + 5))) * varX +
          MvPolynomial.C (-((α + 1) / (2 * α + γ + 5))) * varY +
          MvPolynomial.C ((α + 1) ^ 2 / ((2 * α + γ + 4) * (2 * α + γ + 5))) by
      simp only [simplexV2_def, Matrix.cons_val_one, Matrix.cons_val_zero, canonicalBasisVec_apply,
        Fin.val_one, Nat.reduceSub, monomialBiv_def, pow_one, map_neg, neg_mul]; ring]
    exact totalDegree_linear_le_one _ _ _
  · change IsMonicBivPoly 2 (0 : Fin 3).rev (simplexV2 α γ (0 : Fin 3).rev)
    rw [← (isReflexivePolyVec_iff_swapVars _).mp (simplexV2_isReflexive α γ) 0]
    exact h0.map_swapVars

/-- Every entry of `paperSimplexV0` is monic of degree `0`. -/
theorem paperSimplexV0_isMonic (k : Fin 1) : IsMonicBivPoly 0 k (paperSimplexV0 k) :=
  simplexV0_isMonic k

/-- `paperSimplexV0` is a reflexive polynomial vector. -/
theorem paperSimplexV0_isReflexive : IsReflexivePolyVec paperSimplexV0 := simplexV0_isReflexive

/-- Every entry of `paperSimplexV1 α γ` is monic of degree `1`. -/
theorem paperSimplexV1_isMonic (α γ : ℝ) (k : Fin 2) : IsMonicBivPoly 1 k (paperSimplexV1 α γ k) :=
  by rw [paperSimplexV1_eq_shifted]; exact simplexV1_isMonic (α - 1 / 2) (γ - 1 / 2) k

/-- `paperSimplexV1 α γ` is a reflexive polynomial vector. -/
theorem paperSimplexV1_isReflexive (α γ : ℝ) : IsReflexivePolyVec (paperSimplexV1 α γ) := by
  rw [paperSimplexV1_eq_shifted]; exact simplexV1_isReflexive (α - 1 / 2) (γ - 1 / 2)

/-- Every entry of `paperSimplexV2 α γ` is monic of degree `2`. -/
theorem paperSimplexV2_isMonic (α γ : ℝ) (k : Fin 3) : IsMonicBivPoly 2 k (paperSimplexV2 α γ k) :=
  by rw [paperSimplexV2_eq_shifted]; exact simplexV2_isMonic (α - 1 / 2) (γ - 1 / 2) k

/-- `paperSimplexV2 α γ` is a reflexive polynomial vector. -/
theorem paperSimplexV2_isReflexive (α γ : ℝ) : IsReflexivePolyVec (paperSimplexV2 α γ) := by
  rw [paperSimplexV2_eq_shifted]; exact simplexV2_isReflexive (α - 1 / 2) (γ - 1 / 2)

private theorem u_eval_C_mul (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (c : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) : u (MvPolynomial.C c * p) = c * u p := by
  rw [MvPolynomial.C_mul', map_smul, smul_eq_mul]
private theorem u_eval_C_eq (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (c : ℝ) :
    u (MvPolynomial.C c) = c * u (monomialBiv 0 0) := by
  rw [← u_eval_C_mul, monomialBiv_zero_zero, mul_one]

private theorem ortho_lt_deg_of_ortho_monomial (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (p : MvPolynomial (Fin 2) ℝ) (ho : ∀ {a b : ℕ}, a + b < n → u (p * monomialBiv a b) = 0)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < n) : u (p * q) = 0 := by
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv q]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hdeg : s 0 + s 1 < n := by
    have hle := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
  rw [show p * (MvPolynomial.C (q.coeff s) * monomialBiv (s 0) (s 1)) =
    MvPolynomial.C (q.coeff s) * (p * monomialBiv (s 0) (s 1)) by ring,
    u_eval_C_mul, ho hdeg, mul_zero]

/-- `simplexV1 α γ` is orthogonal to every bivariate monomial of total degree `< 1`. -/
theorem simplexV1_ortho_monomial {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (k : Fin 2)
    {a b : ℕ} (hab : a + b < 1) :
    simplexFunctional hα hγ (simplexV1 α γ k * monomialBiv a b) = 0 := by
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, simplexV1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      monomialBiv_zero_zero, mul_one, varX_eq_monomialBiv, varY_eq_monomialBiv, map_sub,
      u_eval_C_eq, simplexMoment_succ_left hα hγ 0 0, simplexMoment_succ_right hα hγ 0 0] <;>
    (push_cast; simp [add_zero])

/-- `simplexV1 α γ` is orthogonal to every polynomial of total degree `< 1`. -/
theorem simplexV1_ortho_lt_deg {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (k : Fin 2)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < 1) :
    simplexFunctional hα hγ (simplexV1 α γ k * q) = 0 :=
  ortho_lt_deg_of_ortho_monomial _ 1 _ (simplexV1_ortho_monomial hα hγ k) hq

private theorem simplexV2_ortho_aux {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (k : Fin 2)
    {a b : ℕ} (hab : a + b < 2) :
    simplexFunctional hα hγ (simplexV2 α γ k.castSucc * monomialBiv a b) = 0 := by
  have hd3 : α * 2 + γ + 3 ≠ 0 := by linarith
  have hd4 : α * 2 + γ + 4 ≠ 0 := by linarith
  have hd5 : α * 2 + γ + 5 ≠ 0 := by linarith
  have ⟨hn00, hn10⟩ : 2 * α + γ + (0 : ℝ) + (0 : ℝ) + 3 = α * 2 + γ + 3 ∧
      2 * α + γ + (1 : ℝ) + (0 : ℝ) + 3 = α * 2 + γ + 4 := ⟨by ring, by ring⟩
  have ⟨hn01, hn20⟩ : 2 * α + γ + (0 : ℝ) + (1 : ℝ) + 3 = α * 2 + γ + 4 ∧
      2 * α + γ + (2 : ℝ) + (0 : ℝ) + 3 = α * 2 + γ + 5 := ⟨by ring, by ring⟩
  have ⟨hn11, hn02⟩ : 2 * α + γ + (1 : ℝ) + (1 : ℝ) + 3 = α * 2 + γ + 5 ∧
      2 * α + γ + (0 : ℝ) + (2 : ℝ) + 3 = α * 2 + γ + 5 := ⟨by ring, by ring⟩
  have h2a : 2 * α = α * 2 := mul_comm 2 α
  have hdiv : ∀ x y z : ℝ, x / (y * z) = x / y / z := fun x y z ↦ by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have hk : k.castSucc = 0 ∨ k.castSucc = 1 := by fin_cases k <;> [left; right] <;> rfl
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hk with hk | hk <;> rw [hk] <;>
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [simplexV2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      sq (M := MvPolynomial (Fin 2) ℝ), varX_eq_monomialBiv, varY_eq_monomialBiv,
      mul_add (R := MvPolynomial (Fin 2) ℝ), add_mul (R := MvPolynomial (Fin 2) ℝ),
      sub_mul (α := MvPolynomial (Fin 2) ℝ), mul_assoc (G := MvPolynomial (Fin 2) ℝ),
      monomialBiv_mul_monomialBiv, Nat.reduceAdd, map_add, map_sub, u_eval_C_mul,
      simplexMoment_succ_left hα hγ, simplexMoment_succ_right hα hγ]
    push_cast; simp only [hn00, hn10, hn01, hn20, hn11, hn02, hdiv]; simp only [h2a]; field

/-- `simplexV2 α γ` is orthogonal to every bivariate monomial of total degree `< 2`. -/
theorem simplexV2_ortho_monomial {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (k : Fin 3)
    {a b : ℕ} (hab : a + b < 2) :
    simplexFunctional hα hγ (simplexV2 α γ k * monomialBiv a b) = 0 := by
  fin_cases k
  · exact simplexV2_ortho_aux hα hγ 0 hab
  · exact simplexV2_ortho_aux hα hγ 1 hab
  · change simplexFunctional hα hγ (simplexV2 α γ 2 * monomialBiv a b) = 0
    have href := (isReflexiveFunctional_iff_swapVars (simplexFunctional hα hγ)).mp
      (simplexFunctional_isReflexive hα hγ)
    have hv := (isReflexivePolyVec_iff_swapVars (simplexV2 α γ)).mp (simplexV2_isReflexive α γ) 0
    rw [← show swapVars (simplexV2 α γ 0 * monomialBiv b a) =
        simplexV2 α γ 2 * monomialBiv a b by
      rw [map_mul, swapVars_monomialBiv]; exact congrArg (· * monomialBiv a b) hv, href]
    exact simplexV2_ortho_aux hα hγ 0 (by omega)

/-- `simplexV2 α γ` is orthogonal to every polynomial of total degree `< 2`. -/
theorem simplexV2_ortho_lt_deg {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (k : Fin 3)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < 2) :
    simplexFunctional hα hγ (simplexV2 α γ k * q) = 0 :=
  ortho_lt_deg_of_ortho_monomial _ 2 _ (simplexV2_ortho_monomial hα hγ k) hq

/-- `paperSimplexV1 α γ` is orthogonal to degree `< 1` monomials under shifted parameters. -/
theorem paperSimplexV1_ortho_shifted {α γ : ℝ} (hα : -1 / 2 < α) (hγ : -1 / 2 < γ) (k : Fin 2)
    {a b : ℕ} (hab : a + b < 1) :
    simplexFunctional (α := α - 1 / 2) (γ := γ - 1 / 2) (by linarith) (by linarith)
      (paperSimplexV1 α γ k * monomialBiv a b) = 0 := by
  rw [paperSimplexV1_eq_shifted]; exact simplexV1_ortho_monomial (by linarith) (by linarith) k hab

/-- `paperSimplexV1 α γ` is orthogonal to degree `< 1` polynomials under shifted parameters. -/
theorem paperSimplexV1_ortho_lt_deg_shifted {α γ : ℝ} (hα : -1 / 2 < α) (hγ : -1 / 2 < γ)
    (k : Fin 2) {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < 1) :
    simplexFunctional (α := α - 1 / 2) (γ := γ - 1 / 2) (by linarith) (by linarith)
      (paperSimplexV1 α γ k * q) = 0 := by
  rw [paperSimplexV1_eq_shifted]; exact simplexV1_ortho_lt_deg (by linarith) (by linarith) k hq

/-- `paperSimplexV2 α γ` is orthogonal to degree `< 2` monomials under shifted parameters. -/
theorem paperSimplexV2_ortho_shifted {α γ : ℝ} (hα : -1 / 2 < α) (hγ : -1 / 2 < γ) (k : Fin 3)
    {a b : ℕ} (hab : a + b < 2) :
    simplexFunctional (α := α - 1 / 2) (γ := γ - 1 / 2) (by linarith) (by linarith)
      (paperSimplexV2 α γ k * monomialBiv a b) = 0 := by
  rw [paperSimplexV2_eq_shifted]; exact simplexV2_ortho_monomial (by linarith) (by linarith) k hab

/-- `paperSimplexV2 α γ` is orthogonal to degree `< 2` polynomials under shifted parameters. -/
theorem paperSimplexV2_ortho_lt_deg_shifted {α γ : ℝ} (hα : -1 / 2 < α) (hγ : -1 / 2 < γ)
    (k : Fin 3) {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < 2) :
    simplexFunctional (α := α - 1 / 2) (γ := γ - 1 / 2) (by linarith) (by linarith)
      (paperSimplexV2 α γ k * q) = 0 := by
  rw [paperSimplexV2_eq_shifted]; exact simplexV2_ortho_lt_deg (by linarith) (by linarith) k hq

/-- Erratum counterexample: at `(α, γ) = (1, 0)`, `paperSimplexV1 1 0 0 = x - 3 / 7` is not
orthogonal to `1` under the unshifted weight `W_{1, 1, 0}(x, y) = x y`. -/
theorem erratum_simplexV1_not_ortho_unshifted :
    simplexFunctional (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0)
      (paperSimplexV1 1 0 0 * 1) ≠ 0 := by
  let hα : (-1 : ℝ) < 1 := by norm_num
  let hγ : (-1 : ℝ) < 0 := by norm_num
  have hpos : 0 < simplexFunctional hα hγ (monomialBiv 0 0) := simplexMoment_pos hα hγ 0 0
  change simplexFunctional hα hγ (paperSimplexV1 1 0 0 * 1) ≠ 0
  rw [show paperSimplexV1 1 0 0 * 1 =
      monomialBiv 1 0 - MvPolynomial.C (3 / 7 : ℝ) * monomialBiv 0 0 by
    simp [paperSimplexV1_def, monomialBiv_def]; norm_num,
    map_sub, u_eval_C_mul, simplexMoment_succ_left hα hγ 0 0]
  push_cast; intro heq; linarith

/-! ### 4. Explicit coefficient matrices `C^{(α, γ)}_{n, i}` and banded `D^{(α, γ)}_{n, i}` -/

/-- Lower-bidiagonal three-term coefficient matrix `C^{(α, γ)}_{n, 1}` on the simplex. -/
noncomputable def simplexC1 (α γ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then
      (((i.val : ℝ) - n) * (α - i.val + n)) / (2 * α + γ + 2 * n + 1) +
        ((-(i.val : ℝ) + n + 1) * (α - i.val + n + 1)) / (2 * α + γ + 2 * n + 3)
    else if i.val = j.val + 1 then
      -(2 * ((j.val : ℝ) + 1) * (α + j.val + 1)) /
        ((2 * α + γ + 2 * n + 1) * (2 * α + γ + 2 * n + 3))
    else 0

/-- Entrywise evaluation of `simplexC1`. -/
@[simp] theorem simplexC1_apply (α γ : ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    simplexC1 α γ n i j =
      if i.val = j.val then
        (((i.val : ℝ) - n) * (α - i.val + n)) / (2 * α + γ + 2 * n + 1) +
          ((-(i.val : ℝ) + n + 1) * (α - i.val + n + 1)) / (2 * α + γ + 2 * n + 3)
      else if i.val = j.val + 1 then
        -(2 * ((j.val : ℝ) + 1) * (α + j.val + 1)) /
          ((2 * α + γ + 2 * n + 1) * (2 * α + γ + 2 * n + 3))
      else 0 := by rfl

/-- Upper-bidiagonal three-term coefficient matrix `C^{(α, γ)}_{n, 2}` on the simplex. -/
noncomputable def simplexC2 (α γ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then
      (((i.val : ℝ) + 1) * (α + i.val + 1)) / (2 * α + γ + 2 * n + 3) -
        ((i.val : ℝ) * (α + i.val)) / (2 * α + γ + 2 * n + 1)
    else if j.val = i.val + 1 then
      (2 * ((i.val : ℝ) - n) * (α - i.val + n)) /
        ((2 * α + γ + 2 * n + 1) * (2 * α + γ + 2 * n + 3))
    else 0

/-- Entrywise evaluation of `simplexC2`. -/
@[simp] theorem simplexC2_apply (α γ : ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    simplexC2 α γ n i j =
      if i.val = j.val then
        (((i.val : ℝ) + 1) * (α + i.val + 1)) / (2 * α + γ + 2 * n + 3) -
          ((i.val : ℝ) * (α + i.val)) / (2 * α + γ + 2 * n + 1)
      else if j.val = i.val + 1 then
        (2 * ((i.val : ℝ) - n) * (α - i.val + n)) /
          ((2 * α + γ + 2 * n + 1) * (2 * α + γ + 2 * n + 3))
      else 0 := by rfl

private theorem cast_val_rev_succ (n : ℕ) (i : Fin (n + 1)) :
    ((i.rev.val : ℕ) : ℝ) = (n : ℝ) - i.val := by
  rw [show i.rev.val = n - i.val by simp, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]

/-- Diagonal entry identity `c^{(1)}_{i, i} = c^{(2)}_{n - i, n - i}` for `0 ≤ i ≤ n`. -/
theorem simplexC1_diag_eq_simplexC2_rev (α γ : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    simplexC1 α γ n i i = simplexC2 α γ n i.rev i.rev := by
  simp only [simplexC1_apply, simplexC2_apply, ↓reduceIte, cast_val_rev_succ]; ring

/-- Subdiagonal-to-superdiagonal identity `c^{(1)}_{i+1, i} = c^{(2)}_{n-(i+1), n-i}`. -/
theorem simplexC1_subdiag_eq_simplexC2_rev (α γ : ℝ) {n : ℕ} (i : Fin n) :
    simplexC1 α γ n i.succ i.castSucc = simplexC2 α γ n i.succ.rev i.castSucc.rev := by
  have hne1 : ¬i.succ.val = i.castSucc.val := by simp
  have hsub1 : i.succ.val = i.castSucc.val + 1 := by simp
  have hne2 : ¬i.succ.rev.val = i.castSucc.rev.val := by simp; omega
  have hsup2 : i.castSucc.rev.val = i.succ.rev.val + 1 := by simp; omega
  rw [simplexC1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    ite_eq_left_iff.mpr fun h ↦ absurd hsub1 h, simplexC2_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne2, ite_eq_left_iff.mpr fun h ↦ absurd hsup2 h,
    cast_val_rev_succ]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

/-- Off-band entries of `simplexC1` vanish whenever `j > i` or `j + 1 < i`. -/
theorem simplexC1_eq_zero_of_off_band (α γ : ℝ) (n : ℕ) (i j : Fin (n + 1))
    (h : i.val < j.val ∨ j.val + 1 < i.val) : simplexC1 α γ n i j = 0 := by
  rw [simplexC1_apply]; split_ifs <;> first | rfl | omega

/-- Off-band entries of `simplexC2` vanish whenever `j < i` or `i + 1 < j`. -/
theorem simplexC2_eq_zero_of_off_band (α γ : ℝ) (n : ℕ) (i j : Fin (n + 1))
    (h : j.val < i.val ∨ i.val + 1 < j.val) : simplexC2 α γ n i j = 0 := by
  rw [simplexC2_apply]; split_ifs <;> first | rfl | omega

/-- `C^{(α, γ)}_{n, 1}` and `C^{(α, γ)}_{n, 2}` are mutual reverse matrices (`C_{n,1} ⇋ C_{n,2}`).
-/
theorem simplexC1_isReverse_simplexC2 (α γ : ℝ) (n : ℕ) :
    (simplexC1 α γ n).IsReverse (simplexC2 α γ n) := by
  rw [Matrix.isReverse_iff_apply]; intro i j
  by_cases hij : i.val = j.val
  · have hfeq : i = j := Fin.ext hij
    subst hfeq; simpa only [Fin.rev_rev] using simplexC1_diag_eq_simplexC2_rev α γ n i.rev
  · by_cases hsup : j.val = i.val + 1
    · have hrev_ne : ¬i.rev.val = j.rev.val := by simp; omega
      have hrev_sub : i.rev.val = j.rev.val + 1 := by simp; omega
      rw [simplexC1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrev_ne,
        ite_eq_left_iff.mpr fun h ↦ absurd hrev_sub h, simplexC2_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij, ite_eq_left_iff.mpr fun h ↦ absurd hsup h,
        cast_val_rev_succ, show (j.val : ℝ) = (i.val : ℝ) + 1 by exact_mod_cast hsup]; ring
    · rw [simplexC1_eq_zero_of_off_band α γ n i.rev j.rev (by simp; omega),
        simplexC2_eq_zero_of_off_band α γ n i j (by omega)]

/-- Any pair of `(n + 1) × n` three-band matrices `D₁, D₂` satisfying the simplex three-diagonal
reverse relations and off-band zero conditions satisfies `D₁ ⇋ D₂`. -/
theorem simplexBandedD_isReverse {n : ℕ} (D₁ D₂ : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, D₁ i.castSucc i = D₂ i.castSucc.rev i.rev)
    (hsub1 : ∀ i : Fin n, D₁ i.succ i = D₂ i.succ.rev i.rev)
    (hsub2 : ∀ (i : Fin n) (hi : i.val + 2 ≤ n),
      D₁ ⟨i.val + 2, by omega⟩ i = D₂ ⟨n - i.val - 2, by omega⟩ i.rev)
    (hzero1 : ∀ (i : Fin (n + 1)) (j : Fin n), (i.val < j.val ∨ j.val + 2 < i.val) → D₁ i j = 0)
    (hzero2 : ∀ (i : Fin (n + 1)) (j : Fin n),
      (j.val + 1 < i.val ∨ i.val + 1 < j.val) → D₂ i j = 0) :
    D₁.IsReverse D₂ := by
  rw [Matrix.isReverse_comm, Matrix.isReverse_iff_apply]; rintro ⟨rv, hrv⟩ c
  by_cases h0 : rv = c.val
  · subst h0; exact (hdiag c).symm
  · by_cases h1 : rv = c.val + 1
    · subst h1; exact (hsub1 c).symm
    · by_cases h2 : rv = c.val + 2
      · subst h2; have hc : c.val + 2 ≤ n := by omega
        rw [show (⟨c.val + 2, hrv⟩ : Fin (n + 1)).rev = ⟨n - c.val - 2, by omega⟩ by
          ext; simp; omega]
        exact (hsub2 c hc).symm
      · rw [hzero1 ⟨rv, hrv⟩ c (by simp; omega),
          hzero2 (⟨rv, hrv⟩ : Fin (n + 1)).rev c.rev (by simp; omega)]

end Papers.arxiv_2310_08239
