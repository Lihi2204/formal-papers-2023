module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2303_03895.ConditionalAoI
public import Papers.arxiv_2303_03895.PoissonCellularKernel
public import Papers.arxiv_2303_03895.RayleighSIR
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Average Age of Information in Poisson Cellular Networks Under FSA

This module formalizes the auxiliary double integral `gTheta`, its Gamma-function sublinear growth
bounds and outer exponential integrability for `0 < ε ≤ 1`, and the exact conditional and
unconditional moments of the transmission success probability and average Age of Information (AoI)
over the typical link in a Poisson cellular network under Frame Slotted ALOHA (FSA), proved under
standard Lean axioms.

## Main declarations

- `gTheta`, `gTheta_def`, `gTheta_nonneg`, `measurable_gTheta`, `integrableOn_gTheta_integrand`,
  `gTheta_le_const_add_rpow`, `integrableOn_exp_neg_add_const_mul_gTheta`: auxiliary cellular
  double integral, integrability on `(0, ∞) × (0, 1)`, and Gamma-function upper bounds.
- `integrable_cellular_mu_given_r`, `cellular_mean_mu_given_r`,
  `integrable_cellular_inv_mu_given_r`, `cellular_mean_inv_mu_given_r`,
  `cellular_cond_avg_aoi_given_r`, `integrable_cellular_mu`, `cellular_mean_mu`,
  `integrable_cellular_inv_mu`, `cellular_mean_inv_mu`, `cellularAvgAoIFormula`,
  `integrable_cellular_avg_aoi`, `cellular_avg_aoi`: conditional and unconditional PPP moments of
  the transmission success probability and exact average AoI formula in a Poisson cellular
  network.

## Source correspondence

- Theorem 5 (Eqs. (27)–(28), `FSA_final_1.tex` lines 932–946) and Appendix F Eq. (62)
  (`FSA_final_1.tex` lines 1423–1427) in `arXiv:2303.03895v1`.

## Formalization Notes

None for `0 < ε ≤ 1` (at `ε = 0`, `gTheta` grows linearly in `z` so outer integrability requires
bounded spatial contention; see `PoissonCellularSpecial.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: The Auxiliary Double Integral `gTheta` and Growth Bounds -/

/-- Auxiliary cellular double integral `g_θ(m, z; α, ε)` appearing in the Laplace functional
of the marked Poisson cellular interferer field. -/
def gTheta (θ α ε m z : ℝ) : ℝ :=
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
    (q * Real.exp (-(z * q * s))) /
      ((m + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (1 - Real.exp (-(z * q))))

/-- Defining equation for `gTheta`. -/
theorem gTheta_def (θ α ε m z : ℝ) :
    gTheta θ α ε m z =
      (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (q * Real.exp (-(z * q * s))) /
          ((m + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) *
            (1 - Real.exp (-(z * q)))) := by rfl

/-- Measurability of `z ↦ gTheta θ α ε m z`. -/
@[fun_prop]
theorem measurable_gTheta (θ α ε m : ℝ) : Measurable (fun z : ℝ ↦ gTheta θ α ε m z) := by
  simp_rw [gTheta_def]
  refine (measurable_const.mul (measurable_id.pow_const 2)).mul ?_
  have hfm : Measurable fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2 * Real.exp (-(p.1.1 * p.1.2 * p.2))) /
      ((m + p.1.2 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
        (1 - Real.exp (-(p.1.1 * p.1.2)))) := by fun_prop
  exact ((hfm.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).integral_prod_right
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable

private lemma linear_le_two_mul_one_sub_exp_neg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ≤ 2 * (1 - Real.exp (-y)) := by
  have h1y : 0 < 1 + y := by linarith
  have hinv : (Real.exp y)⁻¹ ≤ (1 + y)⁻¹ :=
    inv_anti₀ h1y (by linarith [Real.add_one_le_exp y])
  have hpoly : (1 + y)⁻¹ ≤ 1 - y / 2 := by rw [inv_eq_one_div, div_le_iff₀ h1y]; nlinarith
  rw [Real.exp_neg]; linarith

private lemma half_le_one_sub_exp_neg {y : ℝ} (hy : 1 ≤ y) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-y) := by
  have hinv : (Real.exp y)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) ((by linarith [Real.add_one_le_exp (1 : ℝ)] :
      (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hy))
  rw [Real.exp_neg]; linarith

private lemma prod_Ioc_Ioi_sub_image_z {z : ℝ} (hz : 0 < z) :
    (fun y : ℝ ↦ y / z) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext q
  refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ div_pos hy.out hz, fun hq ↦ ⟨z * q, mul_pos hz hq.out, ?_⟩⟩
  field_simp [hz.ne']

private lemma div_hasDerivWithin {z y : ℝ} :
    HasDerivWithinAt (fun t : ℝ ↦ t / z) (1 / z) (Set.Ioi 0) y := by
  simpa using ((hasDerivAt_id y).div_const z).hasDerivWithinAt

private lemma mul_inv_image_Ioo {y : ℝ} (hy : 0 < y) :
    (fun t : ℝ ↦ t / y) '' Set.Ioo (0 : ℝ) y = Set.Ioo (0 : ℝ) 1 := by
  ext s
  refine ⟨fun ⟨t, ⟨ht0, hty⟩, h⟩ ↦ h ▸ ⟨div_pos ht0 hy, (div_lt_one hy).mpr hty⟩,
    fun ⟨hs0, hs1⟩ ↦ ⟨y * s, ⟨mul_pos hy hs0, by nlinarith⟩, by field_simp [hy.ne']⟩⟩

private lemma div_injOn_Ioo {y : ℝ} (hy : 0 < y) :
    Set.InjOn (fun t : ℝ ↦ t / y) (Set.Ioo (0 : ℝ) y) := fun _ _ _ _ h ↦ by
  field_simp [hy.ne'] at h; exact h

private lemma rpow_div_const_image_Ioi {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    (fun u : ℝ ↦ (K * u) ^ δ) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y
  refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (mul_pos hK hu.out) δ, fun hy ↦ ?_⟩
  refine ⟨y ^ δ⁻¹ / K, div_pos (Real.rpow_pos_of_pos hy.out δ⁻¹) hK, ?_⟩
  dsimp only
  rw [mul_div_cancel₀ _ hK.ne', ← Real.rpow_mul hy.out.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]

private lemma rpow_div_const_injOn {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    Set.InjOn (fun u : ℝ ↦ (K * u) ^ δ) (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
  have h1 := congrArg (· ^ δ⁻¹) h
  rw [← Real.rpow_mul (mul_pos hK hu₁.out).le, ← Real.rpow_mul (mul_pos hK hu₂.out).le,
    mul_inv_cancel₀ hδ.ne', Real.rpow_one, Real.rpow_one] at h1
  exact mul_left_cancel₀ hK.ne' h1

private lemma rpow_mul_const_hasDeriv {K δ u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    HasDerivWithinAt (fun t : ℝ ↦ (K * t) ^ δ) (δ * K ^ δ * u ^ (δ - 1)) (Set.Ioi 0) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ K * t) K u := by
    simpa using (hasDerivAt_id u).const_mul K
  refine ((hlin.rpow_const (Or.inl (mul_pos hK hu).ne')).congr_deriv ?_).hasDerivWithinAt
  have hKpow : K * K ^ (δ - 1) = K ^ δ := by
    calc K * K ^ (δ - 1) = K ^ (1 : ℝ) * K ^ (δ - 1) := by rw [Real.rpow_one]
      _ = K ^ (1 + (δ - 1)) := (Real.rpow_add hK 1 (δ - 1)).symm
      _ = K ^ δ := by ring_nf
  rw [Real.mul_rpow hK.le hu.le]
  calc K * δ * (K ^ (δ - 1) * u ^ (δ - 1))
      = δ * (K * K ^ (δ - 1)) * u ^ (δ - 1) := by ring
    _ = δ * K ^ δ * u ^ (δ - 1) := by rw [hKpow]

private lemma gTheta_lintegral_bound {θ α ε m z : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hm : 0 < m) (hz : 0 < z) :
    ENNReal.ofReal ((4 / 5) * z ^ 2) * ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((p.1 * Real.exp (-(z * p.1 * p.2))) /
          ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
            (1 - Real.exp (-(z * p.1))))) ≤
      ENNReal.ofReal (8 / (5 * m) + (8 / 5) * θ ^ (2 / α) * m ^ (2 / α - 1) *
        Real.Gamma (1 + 2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + ε) * z ^ (1 - ε)) := by
  let δ := 2 / α
  have hα0 : 0 < α := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one hα0).mpr hα
  let H : ℝ → ℝ → ℝ := fun y s ↦
    (y * Real.exp (-(y * s))) /
      ((m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (1 - Real.exp (-y)))
  have hG_meas : Measurable (fun y : ℝ ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s)) := by
    let H' : ℝ × ℝ → ℝ≥0∞ := (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (H p.1 p.2))
    have hH' : Measurable H' :=
      Measurable.indicator (by dsimp only [H]; fun_prop) (MeasurableSet.univ.prod measurableSet_Ioo)
    have hH'_eq : (fun y : ℝ ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s)) =
        fun y ↦ ∫⁻ s, H' (y, s) := by
      ext y; rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun s ↦ by by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1 <;> simp [H', hs]
    rw [hH'_eq]; exact hH'.lintegral_prod_right'
  have hsub_z :
      ENNReal.ofReal ((4 / 5) * z ^ 2) * ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((p.1 * Real.exp (-(z * p.1 * p.2))) /
            ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
              (1 - Real.exp (-(z * p.1))))) =
        ENNReal.ofReal (4 / 5) * ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (H y s) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
      lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((p.1 * Real.exp (-(z * p.1 * p.2))) /
          ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
            (1 - Real.exp (-(z * p.1)))))).aemeasurable]
    have hq_sub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (f := fun y : ℝ ↦ y / z) (f' := fun _ ↦ 1 / z) (fun (y : ℝ) _ ↦ div_hasDerivWithin)
      (fun _ _ _ _ h ↦ by field_simp [hz.ne'] at h; exact h)
      (fun q ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((q * Real.exp (-(z * q * s))) /
        ((m + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (1 - Real.exp (-(z * q))))))
    rw [prod_Ioc_Ioi_sub_image_z hz] at hq_sub
    have hy_step : ∀ y ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal |1 / z| * ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (((y / z) * Real.exp (-(z * (y / z) * s))) /
            ((m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) *
              (1 - Real.exp (-(z * (y / z)))))) =
        ENNReal.ofReal (1 / z ^ 2) * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s) := by
      intro y _
      rw [← lintegral_const_mul _ (by fun_prop),
        ← lintegral_const_mul _ (by dsimp only [H]; fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [abs_of_pos (div_pos one_pos hz)]
      rw [show z * (y / z) * s = y * s by field_simp [hz.ne'],
        show z * (y / z) = y by field_simp [hz.ne']]
      dsimp [H]; field_simp [hz.ne']
    rw [hq_sub, setLIntegral_congr_fun measurableSet_Ioi hy_step,
      lintegral_const_mul _ hG_meas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [hz.ne']
  rw [hsub_z]
  have hsplit :
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s) =
        (∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s)) +
        (∫⁻ y in Set.Ioi (1 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s)) := by
    have hun : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hy ↦ by by_cases h : y ≤ 1 <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr (not_le.mp h)],
        fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ by linarith)⟩
    rw [hun, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hpart1 :
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s) ≤
        ENNReal.ofReal (2 / m) := by
    have hle : ∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s) ≤
        ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / m) := by
      refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
      have hy0 : 0 < y := hy.1
      have hden1 : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hpow_nn : 0 ≤ (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)) :=
        div_nonneg (Real.rpow_nonneg (div_nonneg hy0.le hz.le) _)
          (mul_nonneg hθ.le (Real.rpow_nonneg hs.1.le _))
      have hexp1 : Real.exp (-(y * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy0.le hs.1.le))
      calc H y s
          ≤ y / (m * (1 - Real.exp (-y))) := div_le_div₀ hy0.le (by nlinarith)
              (mul_pos hm hden1) (mul_le_mul_of_nonneg_right (by linarith) hden1.le)
        _ ≤ (2 * (1 - Real.exp (-y))) / (m * (1 - Real.exp (-y))) :=
            div_le_div_of_nonneg_right (linear_le_two_mul_one_sub_exp_neg hy0.le hy.2)
              (mul_pos hm hden1).le
        _ = 2 / m := by field_simp [hm.ne', hden1.ne']
    exact hle.trans_eq (by simp only [setLIntegral_const, Real.volume_Ioo, Real.volume_Ioc,
      sub_zero, ENNReal.ofReal_one, mul_one])
  let G₂ : ℝ → ℝ → ℝ := fun y t ↦
    2 * Real.exp (-t) / (m + y ^ (α / 2) / (θ * z ^ (α * (1 - ε) / 2) * t ^ (α * ε / 2)))
  have hpart2_step1 :
      ∫⁻ y in Set.Ioi (1 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s) ≤
        ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (G₂ y t) := by
    have hmono1 :
        ∫⁻ y in Set.Ioi (1 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s) ≤
          ∫⁻ y in Set.Ioi (1 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * y * Real.exp (-(y * s)) /
              (m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
      have hhalf := half_le_one_sub_exp_neg hy.out.le
      have hy0 : 0 < y := by linarith [hy.out]
      have hpow_nn : 0 ≤ (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)) :=
        div_nonneg (Real.rpow_nonneg (div_nonneg hy0.le hz.le) _)
          (mul_nonneg hθ.le (Real.rpow_nonneg hs.1.le _))
      have hden_pos : 0 < m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)) := by linarith
      calc H y s
          ≤ y * Real.exp (-(y * s)) /
              ((m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (1 / 2)) :=
            div_le_div_of_nonneg_left (mul_nonneg hy0.le (Real.exp_nonneg _)) (by positivity)
              (mul_le_mul_of_nonneg_left hhalf hden_pos.le)
        _ = 2 * y * Real.exp (-(y * s)) /
              (m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) := by
            rw [mul_comm _ (1 / 2 : ℝ), ← div_div, div_div_eq_mul_div]; ring
    refine hmono1.trans ((lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one)).trans
      (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_))
    have hy0 : 0 < y := hy
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (f := fun t : ℝ ↦ t / y) (f' := fun _ ↦ 1 / y)
      (fun (t : ℝ) _ ↦ div_hasDerivWithin.mono Set.Ioo_subset_Ioi_self) (div_injOn_Ioo hy0)
      (fun s ↦ ENNReal.ofReal (2 * y * Real.exp (-(y * s)) /
        (m + (y / z) ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)))))
    rw [mul_inv_image_Ioo hy0] at hsub; rw [hsub]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans_le
      (lintegral_mono_set Set.Ioo_subset_Ioi_self)
    have ht0 : 0 < t := ht.1
    rw [abs_of_pos (div_pos one_pos hy0), ← ENNReal.ofReal_mul (div_pos one_pos hy0).le]
    congr 1
    have h3 : y ^ (α * (1 - ε) / 2) * y ^ (α * ε / 2) = y ^ (α / 2) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    rw [show y * (t / y) = t by field_simp [hy0.ne'], Real.div_rpow hy0.le hz.le _,
      Real.div_rpow ht0.le hy0.le _]
    dsimp [G₂]
    have hza : z ^ (α * (1 - ε) / 2) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    have hya : y ^ (α * ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hta : t ^ (α * ε / 2) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    calc (1 / y) * (2 * y * Real.exp (-t) /
          (m + (y ^ (α * (1 - ε) / 2) / z ^ (α * (1 - ε) / 2)) /
            (θ * (t ^ (α * ε / 2) / y ^ (α * ε / 2)))))
        = 2 * Real.exp (-t) / (m + (y ^ (α * (1 - ε) / 2) * y ^ (α * ε / 2)) /
            (θ * z ^ (α * (1 - ε) / 2) * t ^ (α * ε / 2))) := by
          field_simp [hy0.ne', hθ.ne', hza, hya, hta]
      _ = 2 * Real.exp (-t) / (m + y ^ (α / 2) /
            (θ * z ^ (α * (1 - ε) / 2) * t ^ (α * ε / 2))) := by rw [h3]
  have hpart2_eval :
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (G₂ y t) =
        ENNReal.ofReal (2 * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) * Real.Gamma (1 - δ) *
          Real.Gamma (1 + ε) * z ^ (1 - ε)) := by
    rw [lintegral_lintegral_swap (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (G₂ p.1 p.2)).aemeasurable]
    have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (G₂ y t) =
          ENNReal.ofReal (2 * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) * Real.Gamma (1 - δ) *
            z ^ (1 - ε)) * ENNReal.ofReal (Real.exp (-t) * t ^ ε) := by
      intro t ht
      have ht0 : 0 < t := ht
      let K : ℝ := θ * z ^ (α * (1 - ε) / 2) * t ^ (α * ε / 2)
      have hK : 0 < K := mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hz _))
        (Real.rpow_pos_of_pos ht0 _)
      have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (f := fun u : ℝ ↦ (K * u) ^ δ) (f' := fun u : ℝ ↦ δ * K ^ δ * u ^ (δ - 1))
        (fun u hu ↦ rpow_mul_const_hasDeriv hK hu) (rpow_div_const_injOn hK hδ0)
        (fun y ↦ ENNReal.ofReal (G₂ y t))
      rw [rpow_div_const_image_Ioi hK hδ0] at hsub; rw [hsub]
      have heq_u :
          ∫⁻ u in Set.Ioi (0 : ℝ),
              ENNReal.ofReal |δ * K ^ δ * u ^ (δ - 1)| * ENNReal.ofReal (G₂ ((K * u) ^ δ) t) =
            ENNReal.ofReal (2 * Real.exp (-t) * δ * K ^ δ) *
              ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (δ - 1) / (u + m)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := hu
        have hjac : 0 ≤ δ * K ^ δ * u ^ (δ - 1) :=
          mul_nonneg (mul_nonneg hδ0.le (Real.rpow_nonneg hK.le _)) (Real.rpow_nonneg hu0.le _)
        rw [abs_of_nonneg hjac, ← ENNReal.ofReal_mul hjac, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow_back : ((K * u) ^ δ) ^ (α / 2) = K * u := by
          rw [← Real.rpow_mul (mul_pos hK hu0).le,
            show δ * (α / 2) = 1 by dsimp [δ]; field_simp [hα0.ne'], Real.rpow_one]
        dsimp [G₂]
        rw [show θ * z ^ (α * (1 - ε) / 2) * t ^ (α * ε / 2) = K from rfl, hpow_back,
          mul_div_cancel_left₀ _ hK.ne']; ring
      have hGpos1 : 0 < Real.Gamma (1 + δ) := Real.Gamma_pos_of_pos (by linarith)
      have hGpos2 : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos (by linarith)
      rw [heq_u, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_div_add hδ0 hδ1 hm)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu ↦
          div_nonneg (Real.rpow_nonneg hu.out.le _) (add_pos hu.out hm).le)),
        integral_rpow_div_add_gamma hδ0 hδ1 hm, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hG1 : δ * Real.Gamma δ = Real.Gamma (1 + δ) := by
        rw [add_comm, Real.Gamma_add_one hδ0.ne']
      have hKd : K ^ δ = θ ^ δ * z ^ (1 - ε) * t ^ ε := by
        dsimp [K]
        rw [Real.mul_rpow (mul_pos hθ (Real.rpow_pos_of_pos hz _)).le
            (Real.rpow_nonneg ht0.le _),
          Real.mul_rpow hθ.le (Real.rpow_nonneg hz.le _),
          ← Real.rpow_mul hz.le, ← Real.rpow_mul ht0.le,
          show α * (1 - ε) / 2 * δ = 1 - ε by dsimp [δ]; field_simp [hα0.ne'],
          show α * ε / 2 * δ = ε by dsimp [δ]; field_simp [hα0.ne']]
      calc 2 * Real.exp (-t) * δ * K ^ δ * (m ^ (δ - 1) * (Real.Gamma δ * Real.Gamma (1 - δ)))
          = 2 * K ^ δ * m ^ (δ - 1) * (δ * Real.Gamma δ) * Real.Gamma (1 - δ) * Real.exp (-t) := by
            ring
        _ = 2 * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) * Real.Gamma (1 - δ) * z ^ (1 - ε) *
              (Real.exp (-t) * t ^ ε) := by rw [hKd, hG1]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t, lintegral_const_mul _ (by fun_prop)]
    have h1e : 0 < 1 + ε := by linarith
    have hconv : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ε) (Set.Ioi 0) := by
      simpa [add_sub_cancel_left] using Real.GammaIntegral_convergent h1e
    rw [← ofReal_integral_eq_lintegral_ofReal hconv
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg ht.out.le _))),
      ← show Real.Gamma (1 + ε) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ε by
        simpa [add_sub_cancel_left] using Real.Gamma_eq_integral h1e,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hB : 0 ≤ 2 * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) * Real.Gamma (1 - δ) *
      Real.Gamma (1 + ε) * z ^ (1 - ε) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + δ)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - δ)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ε)
    positivity
  calc ENNReal.ofReal (4 / 5) * ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (H y s)
      = ENNReal.ofReal (4 / 5) *
          ((∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s)) +
          (∫⁻ y in Set.Ioi (1 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (H y s))) := by
        rw [hsplit]
    _ ≤ ENNReal.ofReal (4 / 5) * (ENNReal.ofReal (2 / m) +
          ENNReal.ofReal (2 * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) * Real.Gamma (1 - δ) *
            Real.Gamma (1 + ε) * z ^ (1 - ε))) := by gcongr; exact hpart2_step1.trans_eq hpart2_eval
    _ = ENNReal.ofReal (8 / (5 * m) + (8 / 5) * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) *
          Real.Gamma (1 - δ) * Real.Gamma (1 + ε) * z ^ (1 - ε)) := by
        rw [← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

private lemma gTheta_integrand_nonneg {θ α ε m z : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hz : 0 < z)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (p.1 * Real.exp (-(z * p.1 * p.2))) /
      ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
        (1 - Real.exp (-(z * p.1)))) := by
  have hden : 0 < 1 - Real.exp (-(z * p.1)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hp.1.out]))
  have hpow : 0 ≤ p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2)) :=
    div_nonneg (Real.rpow_nonneg hp.1.out.le _) (mul_nonneg hθ.le (Real.rpow_nonneg hp.2.1.le _))
  exact div_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _)) (mul_nonneg (by linarith) hden.le)

/-- Integrability of the `gTheta` integrand on `(0, ∞) × (0, 1)`. -/
theorem integrableOn_gTheta_integrand {θ α ε m z : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hm : 0 < m) (hz : 0 < z) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(z * p.1 * p.2))) /
        ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
          (1 - Real.exp (-(z * p.1)))))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p hp ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gTheta_integrand_nonneg hθ hm hz hp)]]
  have hmul_lt := lt_of_le_of_lt (gTheta_lintegral_bound hθ hα hε0 hm hz) ENNReal.ofReal_lt_top
  exact (ENNReal.mul_lt_top_iff.mp hmul_lt).elim (fun h ↦ h.2) fun h ↦
    h.elim (fun h0 ↦ absurd h0 (ENNReal.ofReal_pos.mpr (by positivity : 0 < (4 / 5) * z ^ 2)).ne')
      (fun h0 ↦ by rw [h0]; exact ENNReal.zero_lt_top)

/-- Nonnegativity of `gTheta` on its integrable domain `0 < θ`, `2 < α`, `0 ≤ ε`, `0 < m`,
`0 < z`. -/
theorem gTheta_nonneg {θ α ε m z : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hm : 0 < m) (hz : 0 < z) :
    0 ≤ gTheta θ α ε m z := by
  have hint := integrableOn_gTheta_integrand hθ hα hε0 hm hz
  rw [Measure.volume_eq_prod] at hint
  rw [gTheta_def, ← setIntegral_prod _ hint, ← Measure.volume_eq_prod]
  exact mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioo)
    fun _ hp ↦ gTheta_integrand_nonneg hθ hm hz hp)

/-- Explicit upper bound on `gTheta`:
`gTheta θ α ε m z ≤ 8/(5m) + (8/5) * θ^δ * m^(δ-1) * Γ(1+δ) * Γ(1-δ) * Γ(1+ε) * z^(1-ε)`
where `δ = 2 / α`. -/
theorem gTheta_le_const_add_rpow {θ α ε m z : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hm : 0 < m) (hz : 0 < z) :
    gTheta θ α ε m z ≤
      8 / (5 * m) + (8 / 5) * θ ^ (2 / α) * m ^ (2 / α - 1) *
        Real.Gamma (1 + 2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + ε) * z ^ (1 - ε) := by
  have hint := integrableOn_gTheta_integrand hθ hα hε0 hm hz
  have hbound := gTheta_lintegral_bound hθ hα hε0 hm hz
  have hlin := ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff'
    (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Eventually.of_forall fun _ hp ↦ gTheta_integrand_nonneg hθ hm hz hp))
  have hg_eq : ENNReal.ofReal (gTheta θ α ε m z) = ENNReal.ofReal ((4 / 5) * z ^ 2) *
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (
        (p.1 * Real.exp (-(z * p.1 * p.2))) /
          ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
            (1 - Real.exp (-(z * p.1))))) := by
    rw [gTheta_def, Measure.volume_eq_prod, ← Measure.prod_restrict, ← setIntegral_prod _ hint,
      Measure.prod_restrict, ← Measure.volume_eq_prod, ← hlin, ← ENNReal.ofReal_mul (by positivity)]
  rw [← hg_eq] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have hα0 : 0 < α := by linarith
    have hδ0 : 0 < 2 / α := by positivity
    have hδ1 : 2 / α < 1 := (div_lt_one hα0).mpr hα
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + 2 / α)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - 2 / α)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ε)
    positivity)).mp hbound

/-- Outer exponential integrability of `z ↦ exp(-z + c * gTheta θ α ε m z)` on `(0, ∞)` for
`0 < ε ≤ 1`. -/
theorem integrableOn_exp_neg_add_const_mul_gTheta {θ α ε m : ℝ} (c : ℝ)
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 < m) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c * gTheta θ α ε m z)) (Set.Ioi 0) := by
  have hm_exp : AEStronglyMeasurable
      (fun z : ℝ ↦ Real.exp (-z + c * gTheta θ α ε m z)) (volume.restrict (Set.Ioi 0)) := by
    fun_prop
  by_cases hc : c ≤ 0
  · refine (integrableOn_exp_neg_Ioi 0).mono' hm_exp
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith [gTheta_nonneg hθ hα hε0.le hm hz.out]
  · have hc0 : 0 < c := not_le.mp hc
    let δ := 2 / α
    let A : ℝ := 8 / (5 * m)
    let B : ℝ := (8 / 5) * θ ^ δ * m ^ (δ - 1) * Real.Gamma (1 + δ) * Real.Gamma (1 - δ) *
      Real.Gamma (1 + ε)
    have hα0 : 0 < α := by linarith
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := (div_lt_one hα0).mpr hα
    have hB : 0 ≤ B := by
      have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + δ)
      have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - δ)
      have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ε)
      positivity
    let M : ℝ := (max 1 (2 * c * B)) ^ (1 / ε)
    have hM_base : 1 ≤ max 1 (2 * c * B) := le_max_left _ _
    have hM_pos : 0 < M := Real.rpow_pos_of_pos (by linarith) _
    have hcBM : c * B * M ^ (-ε) ≤ 1 / 2 := by
      have hM_pow : M ^ (-ε) = (max 1 (2 * c * B))⁻¹ := by
        dsimp [M]; rw [← Real.rpow_mul (by linarith),
          show (1 / ε) * (-ε) = -1 by field_simp [hε0.ne'], Real.rpow_neg_one]
      rw [hM_pow, ← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < max 1 (2 * c * B))]
      linarith [le_max_right (1 : ℝ) (2 * c * B)]
    let K : ℝ := c * A + c * B * M ^ (1 - ε)
    refine ((integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul
      (Real.exp K)).mono' hm_exp ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun z hz ↦ ?_))
    have hz0 : 0 < z := hz.out
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have hg := gTheta_le_const_add_rpow hθ hα hε0.le hm hz0
    have hpow_le : (z / M) ^ (1 - ε) ≤ 1 + z / M := by
      by_cases hx1 : z / M ≤ 1
      · exact (Real.rpow_le_one (div_nonneg hz0.le hM_pos.le) hx1
          (sub_nonneg.mpr hε1)).trans (by linarith [div_nonneg hz0.le hM_pos.le])
      · have hle := Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le
          (show 1 - ε ≤ (1 : ℝ) by linarith)
        rw [Real.rpow_one] at hle; linarith
    have hz_bound : z ^ (1 - ε) ≤ M ^ (1 - ε) + M ^ (-ε) * z := by
      have h1 : z ^ (1 - ε) = M ^ (1 - ε) * (z / M) ^ (1 - ε) := by
        rw [← Real.mul_rpow hM_pos.le (div_nonneg hz0.le hM_pos.le), mul_div_cancel₀ _ hM_pos.ne']
      have h2 : M ^ (1 - ε) * (z / M) = M ^ (-ε) * z := by
        rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add hM_pos, Real.rpow_one]
        field_simp [hM_pos.ne']
      calc z ^ (1 - ε) = M ^ (1 - ε) * (z / M) ^ (1 - ε) := h1
        _ ≤ M ^ (1 - ε) * (1 + z / M) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hM_pos.le _)
        _ = M ^ (1 - ε) + M ^ (-ε) * z := by rw [mul_add, mul_one, h2]
    have hg' : gTheta θ α ε m z ≤ A + B * z ^ (1 - ε) := by simpa only [A, B, δ, mul_assoc] using hg
    nlinarith [mul_le_mul_of_nonneg_left hz_bound (mul_nonneg hc0.le hB),
      mul_le_mul_of_nonneg_left hg' hc0.le, mul_le_mul_of_nonneg_right hcBM hz0.le]

/-! ### Section 2: PPP Conditional & Unconditional Moments and Average AoI -/

private def cellularFactorClean (F : ℕ) (η r α ε θ : ℝ) (p : Plane × ℝ) : ℝ :=
  if 0 < p.2 then cellularFactor F η r α ε θ p else 1

private lemma measurable_cellularFactorClean (F : ℕ) (η r α ε θ : ℝ) :
    Measurable (cellularFactorClean F η r α ε θ) := by
  have hcf : Measurable (cellularFactor F η r α ε θ) := by
    rw [funext (cellularFactor_def F η r α ε θ)]; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) hcf measurable_const

private lemma cellularFactorClean_bounds {F : ℕ} (hF : 1 ≤ F) {η r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η < F) (hr : 0 < r) (hθ : 0 < θ) (p : Plane × ℝ) :
    0 < cellularFactorClean F η r α ε θ p ∧ cellularFactorClean F η r α ε θ p ≤ 1 := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  dsimp only [cellularFactorClean]
  split_ifs with hp
  · rw [cellularFactor_def]
    have hq : 0 ≤ ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hr _)).le
    have hlt : (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) < 1 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith [(div_lt_one hFpos).mpr hηF])
    have hnn : 0 ≤ (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) :=
      div_nonneg (div_nonneg hη0 hFpos.le) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma cellularMarkedIntensity_integral_frac {lam_s lam_d θ α ε c m r : ℝ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hm : 0 < m) (hr : 0 < r) :
    Integrable (fun p : Plane × ℝ ↦
        c / (m + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))))
        (cellularMarkedIntensity lam_s lam_d hld) ∧
      ∫ p : Plane × ℝ, c / (m + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))))
          ∂cellularMarkedIntensity lam_s lam_d hld =
        (lam_s / lam_d) * c * gTheta θ α ε m ((5 / 4) * lam_d * Real.pi * r ^ 2) := by
  let z := (5 / 4) * lam_d * Real.pi * r ^ 2
  have hz : 0 < z := by positivity
  let φ : ℝ → ℝ := fun t ↦ c / (m + t)
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  have hint_g : IntegrableOn (fun p : ℝ × ℝ ↦ c *
      ((p.1 * Real.exp (-(z * p.1 * p.2))) /
        ((m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2))) *
          (1 - Real.exp (-(z * p.1)))))) (Set.Ioi 0 ×ˢ Set.Ioo 0 1) :=
    (integrableOn_gTheta_integrand hθ hα hε0 hm hz).const_mul c
  have hint_φ : IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(z * p.1 * p.2)) * φ (p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2)))) /
        (1 - Real.exp (-(z * p.1)))) (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
    refine IntegrableOn.congr_fun hint_g (fun p _ ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    dsimp only [φ]
    generalize p.1 * Real.exp (-(z * p.1 * p.2)) = A
    generalize m + p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2)) = B
    generalize 1 - Real.exp (-(z * p.1)) = D
    calc c * (A / (B * D)) = (A * c) / (B * D) := by rw [← mul_div_assoc, mul_comm c A]
      _ = (A * c) / B / D := (div_div (A * c) B D).symm
      _ = A * (c / B) / D := by rw [mul_div_assoc]
  refine ⟨(integrable_cellular_cond_iff θ α ε hlams hld hr hφ).mpr hint_φ, ?_⟩
  rw [integral_cellular_cond_reduction θ α ε hlams hld hr hφ hint_φ, gTheta_def]
  have hpull : (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (q * Real.exp (-(z * q * s)) * φ (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)))) /
          (1 - Real.exp (-(z * q)))) =
      c * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (q * Real.exp (-(z * q * s))) /
          ((m + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) * (1 - Real.exp (-(z * q)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [φ]
    generalize q * Real.exp (-(z * q * s)) = A
    generalize m + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)) = B
    generalize 1 - Real.exp (-(z * q)) = D
    calc A * (c / B) / D = (A * c) / B / D := by rw [← mul_div_assoc]
      _ = (c * A) / (B * D) := by rw [div_div, mul_comm A c]
      _ = c * (A / (B * D)) := mul_div_assoc c A (B * D)
  dsimp only [z] at hpull ⊢
  rw [hpull]; ring

private lemma cellular_mu_pgfl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)) P ∧
      ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P =
        Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
          gTheta θ α ε 1 ((5 / 4) * lam_d * Real.pi * r ^ 2)) := by
  have hfrac := cellularMarkedIntensity_integral_frac (c := η / (F : ℝ)) (m := 1)
    hlams hld hθ hα hε0 zero_lt_one hr
  have hae_int : (fun p : Plane × ℝ ↦ 1 - cellularFactorClean F η r α ε θ p)
      =ᵐ[cellularMarkedIntensity lam_s lam_d hld]
      fun p ↦ (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) := by
    filter_upwards [ae_iff.mpr (cellularMarkedIntensity_compl_pos_eq_zero lam_s lam_d hld)]
      with p hp
    dsimp only [cellularFactorClean]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h), cellularFactor_def]; ring
  have hpgfl := poisson_pgfl_le_one hM (measurable_cellularFactorClean F η r α ε θ)
    (fun p ↦ (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).1)
    (fun p ↦ (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).2)
    (hfrac.1.congr hae_int.symm)
  have hae_mu : (fun ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)) =ᵐ[P]
      fun ω ↦ Real.exp (∫ p, Real.log (cellularFactorClean F η r α ε θ p) ∂M ω) := by
    filter_upwards [ae_cellularMarkedIntensity_pos hld hM] with ω hω
    rw [cellularMuOfMeasure_def]; congr 1
    refine integral_congr_ae (hω.mono fun p hp ↦ ?_)
    dsimp only [cellularFactorClean]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]
  refine ⟨hpgfl.2.1.congr hae_mu.symm, ?_⟩
  rw [integral_congr_ae hae_mu, hpgfl.2.2, integral_congr_ae hae_int, hfrac.2]
  congr 1; ring

/-- Integrability of `ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)` given `r > 0`. -/
theorem integrable_cellular_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)) P :=
  (cellular_mu_pgfl hlams hld hM hθ hα hε0 hF hη0 hηF hr).1

/-- Conditional first moment `E[μ₀^Φ | r]` under `cellularMarkedIntensity`. -/
theorem cellular_mean_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P =
      Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
        gTheta θ α ε 1 ((5 / 4) * lam_d * Real.pi * r ^ 2)) :=
  (cellular_mu_pgfl hlams hld hM hθ hα hε0 hF hη0 hηF hr).2

private lemma cellular_inv_mu_pgfl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) P ∧
      ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P =
        Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          gTheta θ α ε (1 - η / (F : ℝ)) ((5 / 4) * lam_d * Real.pi * r ^ 2)) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  have hfrac := cellularMarkedIntensity_integral_frac (c := η / (F : ℝ)) (m := 1 - η / (F : ℝ))
    hlams hld hθ hα hε0 h1β hr
  have hae_int : (fun p : Plane × ℝ ↦ (cellularFactorClean F η r α ε θ p)⁻¹ - 1)
      =ᵐ[cellularMarkedIntensity lam_s lam_d hld]
      fun p ↦ (η / (F : ℝ)) /
        (1 - η / (F : ℝ) + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) := by
    filter_upwards [ae_iff.mpr (cellularMarkedIntensity_compl_pos_eq_zero lam_s lam_d hld)]
      with p hp
    dsimp only [cellularFactorClean]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h), cellularFactor_def]
    set β : ℝ := η / (F : ℝ)
    set Q : ℝ := ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))
    have hQ : 0 ≤ Q := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp.2 _)) (Real.rpow_pos_of_pos hr _)).le
    have h1Q : 1 + Q ≠ 0 := by linarith
    have hden : 1 - β + Q ≠ 0 := by linarith
    have hden' : 1 + Q - β ≠ 0 := by linarith
    field_simp [h1Q, hden, hden']; ring
  have hpgfl := poisson_pgfl_ge_one hM
    (v := fun p ↦ (cellularFactorClean F η r α ε θ p)⁻¹)
    (measurable_cellularFactorClean F η r α ε θ).inv
    (fun p ↦ (one_le_inv₀ (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).1).mpr
      (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).2)
    (hfrac.1.congr hae_int.symm)
  have hae_inv : (fun ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) =ᵐ[P]
      fun ω ↦ Real.exp (∫ p, Real.log (cellularFactorClean F η r α ε θ p)⁻¹ ∂M ω) := by
    filter_upwards [ae_cellularMarkedIntensity_pos hld hM] with ω hω
    rw [cellularMuOfMeasure_def, ← Real.exp_neg, ← integral_neg]; congr 1
    refine integral_congr_ae (hω.mono fun p hp ↦ ?_)
    dsimp only [cellularFactorClean]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h), Real.log_inv]
  refine ⟨hpgfl.2.1.congr hae_inv.symm, ?_⟩
  rw [integral_congr_ae hae_inv, hpgfl.2.2, integral_congr_ae hae_int, hfrac.2]

/-- Integrability of `ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹` given `r > 0`. -/
theorem integrable_cellular_inv_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) P :=
  (cellular_inv_mu_pgfl hlams hld hM hθ hα hε0 hF hη0 hηF hr).1

/-- Conditional inverse moment `E[(μ₀^Φ)⁻¹ | r]` under `cellularMarkedIntensity`. -/
theorem cellular_mean_inv_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P =
      Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
        gTheta θ α ε (1 - η / (F : ℝ)) ((5 / 4) * lam_d * Real.pi * r ^ 2)) :=
  (cellular_inv_mu_pgfl hlams hld hM hθ hα hε0 hF hη0 hηF hr).2

/-- Conditional average AoI `E[conditionalAvgAoI F η (μ₀^Φ) | r]` given `r > 0`. -/
theorem cellular_cond_avg_aoi_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P =
      (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
          Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
            gTheta θ α ε 1 ((5 / 4) * lam_d * Real.pi * r ^ 2)) +
        ((F : ℝ) / η) *
          Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
            gTheta θ α ε (1 - η / (F : ℝ)) ((5 / 4) * lam_d * Real.pi * r ^ 2)) +
        (1 - (F : ℝ)) / 2 := by
  let := hM.isProbabilityMeasure
  have hint1 := integrable_cellular_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr
  have hint2 := integrable_cellular_inv_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η
  let b : ℝ := (F : ℝ) / η
  let c : ℝ := (1 - (F : ℝ)) / 2
  have hrew : (fun ω ↦ conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω))) =
      fun ω ↦ (a * cellularMuOfMeasure F η r α ε θ (M ω) +
        b * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) + c := by
    ext ω; rw [conditionalAvgAoI_def]; dsimp only [a, b, c]; ring
  rw [hrew, integral_add (f := fun ω ↦ a * cellularMuOfMeasure F η r α ε θ (M ω) +
      b * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) (g := fun _ ↦ c)
      ((hint1.const_mul a).add (hint2.const_mul b)) (integrable_const c),
    integral_add (f := fun ω ↦ a * cellularMuOfMeasure F η r α ε θ (M ω))
      (g := fun ω ↦ b * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹)
      (hint1.const_mul a) (hint2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    cellular_mean_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr,
    cellular_mean_inv_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr]

/-- Outer integrability of `r ↦ ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P` under
`voronoiSensorMeasure lam_d`. -/
theorem integrable_cellular_mu
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun r ↦ ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P)
      (voronoiSensorMeasure lam_d) := by
  rw [integrable_voronoiSensorMeasure_iff hld]
  have hint_rhs : IntegrableOn (fun z : ℝ ↦
      Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have hc : 0 ≤ (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z :=
          mul_nonneg (by positivity) (gTheta_nonneg hθ hα hε0 zero_lt_one hz.out)
        linarith))
  refine hint_rhs.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
  have hz0 : 0 < z := hz
  have hr0 : 0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
  have hz_eq : (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']
  dsimp only
  rw [cellular_mean_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr0, hz_eq, ← Real.exp_add]
  congr 1; ring

/-- Unconditional first moment `E[μ₀^Φ]` averaged over `voronoiSensorMeasure lam_d`. -/
theorem cellular_mean_mu
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P) ∂voronoiSensorMeasure lam_d =
      ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) := by
  have hint_r := integrable_cellular_mu hlams hld hM hθ hα hε0 hF hη0 hηF
  have hnn_r : 0 ≤ᵐ[voronoiSensorMeasure lam_d]
      fun r ↦ ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P :=
    Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by
      rw [cellularMuOfMeasure_def]; positivity
  have hcongr : ∀ z ∈ Set.Ioi (0 : ℝ),
      Real.exp (-z) * (∫ ω, cellularMuOfMeasure F η
        (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω) ∂P) =
      Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) := by
    intro z hz
    have hz0 : 0 < z := hz
    have hr0 : 0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
    have hz_eq : (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z :=
      by rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']
    rw [cellular_mean_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr0, hz_eq, ← Real.exp_add]
    congr 1; ring
  have hint_rhs := IntegrableOn.congr_fun ((integrable_voronoiSensorMeasure_iff hld _).mp hint_r)
    hcongr measurableSet_Ioi
  have hnn_z : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun z ↦
      Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ ↦ (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn_r hint_r.aestronglyMeasurable,
    lintegral_voronoiSensorMeasure_eq_exp_lintegral hld,
    setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hcongr z hz],
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_z,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)]

/-- Outer integrability of `r ↦ ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P` under
`voronoiSensorMeasure lam_d` for `0 < ε ≤ 1`. -/
theorem integrable_cellular_inv_mu
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun r ↦ ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P)
      (voronoiSensorMeasure lam_d) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  rw [integrable_voronoiSensorMeasure_iff hld]
  refine (integrableOn_exp_neg_add_const_mul_gTheta ((lam_s / lam_d) * (η / (F : ℝ)))
    hθ hα hε0 hε1 h1β).congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
  have hz0 : 0 < z := hz
  have hr0 : 0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
  have hz_eq : (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']
  dsimp only
  rw [cellular_mean_inv_mu_given_r hlams hld hM hθ hα hε0.le hF hη0 hηF hr0, hz_eq, Real.exp_add]

/-- Unconditional inverse moment `E[(μ₀^Φ)⁻¹]` averaged over `voronoiSensorMeasure lam_d`
for `0 < ε ≤ 1`. -/
theorem cellular_mean_inv_mu
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P) ∂voronoiSensorMeasure lam_d =
      ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z) := by
  have hint_r := integrable_cellular_inv_mu hlams hld hM hθ hα hε0 hε1 hF hη0 hηF
  have hnn_r : 0 ≤ᵐ[voronoiSensorMeasure lam_d]
      fun r ↦ ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P :=
    Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by
      rw [cellularMuOfMeasure_def]; positivity
  have hcongr : ∀ z ∈ Set.Ioi (0 : ℝ),
      Real.exp (-z) * (∫ ω, (cellularMuOfMeasure F η
        (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω))⁻¹ ∂P) =
      Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z) := by
    intro z hz
    have hz0 : 0 < z := hz
    have hr0 : 0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
    have hz_eq : (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z :=
      by rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']
    rw [cellular_mean_inv_mu_given_r hlams hld hM hθ hα hε0.le hF hη0 hηF hr0, hz_eq,
      ← Real.exp_add]
  have hint_rhs := IntegrableOn.congr_fun ((integrable_voronoiSensorMeasure_iff hld _).mp hint_r)
    hcongr measurableSet_Ioi
  have hnn_z : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun z ↦
      Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ ↦ (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn_r hint_r.aestronglyMeasurable,
    lintegral_voronoiSensorMeasure_eq_exp_lintegral hld,
    setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hcongr z hz],
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_z,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)]

/-- Analytical formula for the average AoI over the typical link in a Poisson cellular network
under the Frame Slotted ALOHA protocol. -/
def cellularAvgAoIFormula (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
        Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) +
      ((F : ℝ) / η) *
        Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z))) +
    (1 - (F : ℝ)) / 2

/-- Defining equation for `cellularAvgAoIFormula`. -/
theorem cellularAvgAoIFormula_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularAvgAoIFormula lam_s lam_d θ α ε η F =
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η *
            Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) +
          ((F : ℝ) / η) *
            Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z))) +
        (1 - (F : ℝ)) / 2 := by rfl

private lemma cellular_avg_aoi_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun r ↦ ∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        (voronoiSensorMeasure lam_d) ∧
      ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
          ∂voronoiSensorMeasure lam_d =
        cellularAvgAoIFormula lam_s lam_d θ α ε η F := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η
  let b : ℝ := (F : ℝ) / η
  let c : ℝ := (1 - (F : ℝ)) / 2
  have hint1 : IntegrableOn (fun z : ℝ ↦
      Real.exp (-z) * (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z)))
      (Set.Ioi 0) := by
    have h : IntegrableOn (fun z : ℝ ↦
        a * Real.exp (-z + -(lam_s / lam_d * (η / (F : ℝ))) * gTheta θ α ε 1 z)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_add_const_mul_gTheta
        (-(lam_s / lam_d * (η / (F : ℝ)))) hθ hα hε0 hε1 zero_lt_one).const_mul a
    refine h.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.exp_add]
    have hexp : -(lam_s / lam_d * (η / (F : ℝ))) * gTheta θ α ε 1 z =
        -(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z := by ring
    rw [hexp]; ring
  have hint2 : IntegrableOn (fun z : ℝ ↦
      Real.exp (-z) * (b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
        gTheta θ α ε (1 - η / (F : ℝ)) z))) (Set.Ioi 0) := by
    have h : IntegrableOn (fun z : ℝ ↦
        b * Real.exp (-z + (lam_s / lam_d * (η / (F : ℝ))) *
          gTheta θ α ε (1 - η / (F : ℝ)) z)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_add_const_mul_gTheta
        (lam_s / lam_d * (η / (F : ℝ))) hθ hα hε0 hε1 h1β).const_mul b
    refine h.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.exp_add]
    have hexp : lam_s / lam_d * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z =
        (lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z := rfl
    rw [hexp]; ring
  have hint12 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) *
      (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) +
        b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z)))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hint1.add hint2) (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]; ring
  have hcongr : Set.EqOn (fun z : ℝ ↦ Real.exp (-z) *
        ∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η
          (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω)) ∂P)
      (fun z : ℝ ↦ Real.exp (-z) *
          (a * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) +
            b * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε (1 - η / (F : ℝ)) z)) +
        Real.exp (-z) * c) (Set.Ioi 0) := by
    intro z hz
    dsimp only
    have hz0 : 0 < z := hz
    have hr0 : 0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
    have hz_eq : (5 / 4) * lam_d * Real.pi *
        (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']
    rw [cellular_cond_avg_aoi_given_r hlams hld hM hθ hα hε0.le hF hη0 hηF hr0, hz_eq]
    dsimp only [a, b, c]; ring
  refine ⟨(integrable_voronoiSensorMeasure_iff hld _).mpr
      ((hint12.add ((integrableOn_exp_neg_Ioi 0).mul_const c)).congr_fun hcongr.symm
        measurableSet_Ioi), ?_⟩
  rw [integral_voronoiSensorMeasure_eq_exp_integral hld,
    setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add hint12 ((integrableOn_exp_neg_Ioi 0).mul_const c),
    integral_mul_const, integral_exp_neg_Ioi_zero, one_mul, cellularAvgAoIFormula_def]

/-- Outer integrability of `r ↦ ∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure ...)`
under `voronoiSensorMeasure lam_d` for `0 < ε ≤ 1`. -/
theorem integrable_cellular_avg_aoi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun r ↦ ∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
      (voronoiSensorMeasure lam_d) :=
  (cellular_avg_aoi_aux hlams hld hM hθ hα hε0 hε1 hF hη0 hηF).1

/-- Average AoI over the typical link in a Poisson cellular network under Frame Slotted ALOHA. -/
theorem cellular_avg_aoi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ} (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d =
      cellularAvgAoIFormula lam_s lam_d θ α ε η F :=
  (cellular_avg_aoi_aux hlams hld hM hθ hα hε0 hε1 hF hη0 hηF).2

end Papers.arxiv_2303_03895
