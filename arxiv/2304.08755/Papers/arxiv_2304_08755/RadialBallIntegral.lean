module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.HardyOperator

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Product-Korányi Radial Ball Integrals on $\mathbb{H}^n$

Formalization of the product polar coordinate reduction, positive-orthant ball scaling, and
exact Beta/Gamma evaluation of the radial ball Lebesgue integral used in Section 3 of
`main.tex` (lines 302–357), proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product Korányi radial pushforward**: `radialBallLintegral`,
   `radialBallLintegral_def`, and `lintegral_hardyIntegrand_eq_radialBallLintegral`.
2. **Exact Gamma evaluation and necessity**: `radialBallLintegral_eq` and
   `radialBallLintegral_lt_top_imp_pos`.

Used by `Papers/arxiv_2304_08755/HardyBoundedness.lean` to establish
`integrableOn_hardySharpConst_iff` and `hardySharpConst_eq_gamma`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

/-- Positive-orthant `ℓ²`-ball radial Lebesgue integral
`∫⁻ r in {(∀ i, 0 < r i) ∧ ∑ i, r i ^ 2 < R ^ 2}, ∏ i, ENNReal.ofReal (r i ^ (β i - 1))`. -/
noncomputable def radialBallLintegral (m : ℕ) (β : Fin m → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ r : Fin m → ℝ in {r | (∀ i : Fin m, 0 < r i) ∧ ∑ i : Fin m, r i ^ 2 < R ^ 2},
    ∏ i : Fin m, ENNReal.ofReal (r i ^ (β i - 1))

/-- Definitional unfolding of `radialBallLintegral`. -/
theorem radialBallLintegral_def (m : ℕ) (β : Fin m → ℝ) (R : ℝ) :
    radialBallLintegral m β R =
      ∫⁻ r : Fin m → ℝ in {r | (∀ i : Fin m, 0 < r i) ∧ ∑ i : Fin m, r i ^ 2 < R ^ 2},
        ∏ i : Fin m, ENNReal.ofReal (r i ^ (β i - 1)) := by
  with_unfolding_all rfl

section ProductPolarAndBeta

private theorem continuous_koranyiNorm {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η
    rw [HeisenbergGroupN.dist_one_right]
  rw [heq]
  exact continuous_id.dist continuous_const

private theorem ofReal_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ENNReal.ofReal (x ^ k) = ENNReal.ofReal x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hx _), ih]

private theorem sphereMeasureFormula_nonneg (n : ℕ) : 0 ≤ sphereMeasureFormula n := by
  rw [sphereMeasureFormula_def, unitBallVolFormula_def]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hG1 : 0 ≤ Real.Gamma ((n : ℝ) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
  have hG2 : 0 ≤ Real.Gamma (n : ℝ) := Real.Gamma_nonneg_of_nonneg (by positivity)
  have hG3 : 0 ≤ Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
  have hQ : 0 ≤ homDim n := (homDim_pos n).le
  positivity

private noncomputable def radialMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun r ↦ ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1)))

private instance instSigmaFiniteRadialMeasure (n : ℕ) : SigmaFinite (radialMeasure n) where
  out' := ⟨⟨fun k : ℕ ↦ Set.Iic (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [radialMeasure, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic]
      have hsub : Set.Iic (k : ℝ) ∩ Set.Ioi (0 : ℝ) ⊆ Set.Icc (0 : ℝ) (k : ℝ) := fun r hr ↦
        ⟨hr.2.le, hr.1⟩
      refine (lintegral_mono_set hsub).trans_lt ?_
      have hint : IntegrableOn (fun r : ℝ ↦ sphereMeasureFormula n * r ^ (2 * n + 1))
            (Set.Icc (0 : ℝ) (k : ℝ)) volume :=
        (by fun_prop : Continuous fun r : ℝ ↦
          sphereMeasureFormula n * r ^ (2 * n + 1)).integrableOn_Icc
      have hnn : ∀ r ∈ Set.Icc (0 : ℝ) (k : ℝ),
          0 ≤ sphereMeasureFormula n * r ^ (2 * n + 1) := fun r hr ↦
        mul_nonneg (sphereMeasureFormula_nonneg n) (pow_nonneg hr.1 _)
      have heq_norm : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) (k : ℝ))),
          ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1)) =
            ‖sphereMeasureFormula n * r ^ (2 * n + 1)‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [Real.eNorm_of_nonneg (hnn r hr)]
      rw [lintegral_congr_ae heq_norm]
      exact hint.hasFiniteIntegral,
    Set.iUnion_eq_univ_iff.mpr fun r ↦ by
      have ⟨k, hk⟩ := exists_nat_ge r
      exact ⟨k, hk⟩⟩⟩

private instance instSigmaFiniteVolumeHeisenberg (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private noncomputable def coordKoranyiNorm {n m : ℕ}
    (y : Fin m → HeisenbergGroupN n) : Fin m → ℝ :=
  fun i ↦ HeisenbergGroupN.koranyiNorm (y i)

private theorem measurable_coordKoranyiNorm {n m : ℕ} :
    Measurable (coordKoranyiNorm : (Fin m → HeisenbergGroupN n) → (Fin m → ℝ)) :=
  Measurable.of_eval fun i ↦ (continuous_koranyiNorm.comp (continuous_apply i)).measurable

private theorem map_coordKoranyiNorm_volume {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Measure.map (coordKoranyiNorm : (Fin m → HeisenbergGroupN n) → (Fin m → ℝ)) volume =
      Measure.pi (fun _ : Fin m ↦ radialMeasure n) := by
  induction m with
  | zero =>
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_coordKoranyiNorm hS]
    by_cases h0 : (default : Fin 0 → ℝ) ∈ S
    · have hS_univ : S = Set.univ := by
        ext x
        rw [Subsingleton.elim x default]
        exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h0⟩
      rw [hS_univ, Set.preimage_univ, Measure.pi_univ, Fin.prod_univ_zero,
        show (volume : Measure (Fin 0 → HeisenbergGroupN n)) = Measure.pi (fun _ ↦ volume)
          from rfl, Measure.pi_univ, Fin.prod_univ_zero]
    · have hS_empty : S = ∅ := by
        ext x
        rw [Subsingleton.elim x default]
        exact ⟨fun hx ↦ absurd hx h0, False.elim⟩
      rw [hS_empty, Set.preimage_empty, measure_empty, measure_empty]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) 0
    let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) 0
    have he' : MeasurePreserving e'.symm
        ((radialMeasure n).prod (Measure.pi fun _ : Fin m ↦ radialMeasure n))
        (Measure.pi fun _ : Fin (m + 1) ↦ radialMeasure n) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ radialMeasure n) 0).symm
    have hconj : (coordKoranyiNorm : (Fin (m + 1) → HeisenbergGroupN n) → (Fin (m + 1) → ℝ)) =
        (e'.symm ∘ Prod.map HeisenbergGroupN.koranyiNorm coordKoranyiNorm) ∘ e := by
      funext y i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · rfl
    have hmeas1 : Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) :=
      continuous_koranyiNorm.measurable
    have hmeas2 : Measurable (coordKoranyiNorm : (Fin m → HeisenbergGroupN n) → (Fin m → ℝ)) :=
      measurable_coordKoranyiNorm
    rw [hconj,
      ← Measure.map_map (e'.symm.measurable.comp (hmeas1.prodMap hmeas2)) e.measurable,
      he.map_eq, ← Measure.map_map e'.symm.measurable (hmeas1.prodMap hmeas2),
      Measure.volume_eq_prod,
      ← Measure.map_prod_map (volume : Measure (HeisenbergGroupN n))
        (volume : Measure (Fin m → HeisenbergGroupN n)) hmeas1 hmeas2,
      map_koranyiNorm_volume hn, ih]
    exact he'.map_eq

private theorem lintegral_pi_radialMeasure (n m : ℕ)
    {g : (Fin m → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r : Fin m → ℝ, g r ∂(Measure.pi fun _ : Fin m ↦ radialMeasure n) =
      ∫⁻ r : Fin m → ℝ in {r | ∀ i : Fin m, 0 < r i},
        g r * ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1)) := by
  induction m with
  | zero =>
    have huniv : ({r : Fin 0 → ℝ | ∀ i : Fin 0, 0 < r i} : Set (Fin 0 → ℝ)) = Set.univ := by
      ext r
      simp
    rw [huniv, Measure.restrict_univ]
    have hpi : (Measure.pi fun _ : Fin 0 ↦ radialMeasure n) =
        (volume : Measure (Fin 0 → ℝ)) := by
      refine Measure.ext fun S _ ↦ ?_
      by_cases h0 : (default : Fin 0 → ℝ) ∈ S
      · have hS_univ : S = Set.univ := by
          ext x
          rw [Subsingleton.elim x default]
          exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h0⟩
        rw [hS_univ, Measure.pi_univ, Fin.prod_univ_zero,
          show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
          Measure.pi_univ, Fin.prod_univ_zero]
      · have hS_empty : S = ∅ := by
          ext x
          rw [Subsingleton.elim x default]
          exact ⟨fun hx ↦ absurd hx h0, False.elim⟩
        rw [hS_empty, measure_empty, measure_empty]
    rw [hpi]
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he_pi : MeasurePreserving e
        (Measure.pi fun _ : Fin (m + 1) ↦ radialMeasure n)
        ((radialMeasure n).prod (Measure.pi fun _ : Fin m ↦ radialMeasure n)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ radialMeasure n) 0
    have he_vol : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmeas_dens : Measurable
        (fun t : ℝ ↦ ENNReal.ofReal (sphereMeasureFormula n * t ^ (2 * n + 1))) := by
      fun_prop
    have hlhs : ∫⁻ r : Fin (m + 1) → ℝ, g r ∂(Measure.pi fun _ : Fin (m + 1) ↦ radialMeasure n) =
        ∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
          (∫⁻ u : Fin m → ℝ in {u | ∀ j : Fin m, 0 < u j},
            g (e.symm (t, u)) *
              ∏ j : Fin m, ENNReal.ofReal (sphereMeasureFormula n * u j ^ (2 * n + 1))) *
            ENNReal.ofReal (sphereMeasureFormula n * t ^ (2 * n + 1)) := by
      rw [← he_pi.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun r ↦ g r)]
      have hl : ∫⁻ (p : ℝ × (Fin m → ℝ)), g (e.symm p)
            ∂((radialMeasure n).prod (Measure.pi fun _ : Fin m ↦ radialMeasure n)) =
          ∫⁻ t : ℝ, (∫⁻ u : Fin m → ℝ, g (e.symm (t, u))
            ∂(Measure.pi fun _ : Fin m ↦ radialMeasure n)) ∂(radialMeasure n) :=
        lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ g (e.symm p))
          (hg.comp e.symm.measurable).aemeasurable
      rw [hl, radialMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_dens]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        change ENNReal.ofReal (sphereMeasureFormula n * t ^ (2 * n + 1)) *
          (∫⁻ u : Fin m → ℝ, g (e.symm (t, u)) ∂(Measure.pi fun _ : Fin m ↦ radialMeasure n)) = _
        have hcomp_meas : Measurable (fun u : Fin m → ℝ ↦ g (e.symm (t, u))) :=
          hg.comp (e.symm.measurable.comp measurable_prodMk_left)
        rw [ih hcomp_meas, mul_comm]
      · exact (hg.comp e.symm.measurable).lintegral_prod_right'
    have hpre : e.symm ⁻¹' {r : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), 0 < r i} =
        Set.Ioi (0 : ℝ) ×ˢ {u : Fin m → ℝ | ∀ j : Fin m, 0 < u j} := by
      ext ⟨t, u⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨?_, fun j ↦ ?_⟩
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using h 0
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using h j.succ
      · rintro ⟨ht, hu⟩ i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using ht
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hu j
    have hset_u : MeasurableSet {u : Fin m → ℝ | ∀ j : Fin m, 0 < u j} := by
      have heq : {u : Fin m → ℝ | ∀ j : Fin m, 0 < u j} =
          ⋂ j : Fin m, (fun u : Fin m → ℝ ↦ u j) ⁻¹' Set.Ioi (0 : ℝ) := by
        ext u
        simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) measurableSet_Ioi
    have hrhs : (∫⁻ r : Fin (m + 1) → ℝ in {r | ∀ i : Fin (m + 1), 0 < r i},
          g r * ∏ i : Fin (m + 1), ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1))) =
        ∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
          ∫⁻ u : Fin m → ℝ in {u | ∀ j : Fin m, 0 < u j},
            g (e.symm (t, u)) *
              ENNReal.ofReal (sphereMeasureFormula n * t ^ (2 * n + 1)) *
              ∏ j : Fin m, ENNReal.ofReal (sphereMeasureFormula n * u j ^ (2 * n + 1)) := by
      rw [← he_vol.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
        (fun r ↦ g r *
          ∏ i : Fin (m + 1), ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1)))
        {r | ∀ i : Fin (m + 1), 0 < r i}, hpre]
      have hprod_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
          g (e.symm p) * ∏ i : Fin (m + 1),
            ENNReal.ofReal (sphereMeasureFormula n * e.symm p i ^ (2 * n + 1))) := by
        refine (hg.comp e.symm.measurable).mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
        fun_prop
      have hvolp : (volume : Measure (ℝ × (Fin m → ℝ))) =
          (volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)) := Measure.volume_eq_prod _ _
      rw [hvolp, setLIntegral_prod _ hprod_meas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      refine setLIntegral_congr_fun hset_u fun u _ ↦ ?_
      rw [Fin.prod_univ_succ]
      have h0 : e.symm (t, u) 0 = t := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hs : ∀ j : Fin m, e.symm (t, u) j.succ = u j := fun j ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp_rw [h0, hs, mul_assoc]
    rw [hlhs, hrhs]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hset_u fun u _ ↦ ?_
    ring

private theorem measurableSet_radialBall {m : ℕ} (R : ℝ) :
    MeasurableSet {r : Fin m → ℝ | (∀ i : Fin m, 0 < r i) ∧ ∑ i : Fin m, r i ^ 2 < R ^ 2} := by
  have h1 : MeasurableSet {r : Fin m → ℝ | ∀ i : Fin m, 0 < r i} := by
    have heq : {r : Fin m → ℝ | ∀ i : Fin m, 0 < r i} =
        ⋂ i : Fin m, (fun r : Fin m → ℝ ↦ r i) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext r
      simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioi
  have h2 : MeasurableSet {r : Fin m → ℝ | ∑ i : Fin m, r i ^ 2 < R ^ 2} := by
    have hmeas : Measurable (fun r : Fin m → ℝ ↦ ∑ i : Fin m, r i ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    exact hmeas measurableSet_Iio
  exact h1.inter h2

private theorem map_pi_mul_left_volume (m : ℕ) {R : ℝ} (hR : 0 < R) :
    Measure.map (fun u : Fin m → ℝ ↦ fun i : Fin m ↦ R * u i) (volume : Measure (Fin m → ℝ)) =
      ENNReal.ofReal (R ^ (-(m : ℝ))) • (volume : Measure (Fin m → ℝ)) := by
  induction m with
  | zero =>
    have hid : (fun u : Fin 0 → ℝ ↦ fun i : Fin 0 ↦ R * u i) = id := by
      funext u i
      exact Fin.elim0 i
    rw [hid, Measure.map_id]
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let Φ₁ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u i ↦ R * u i
    let Φ₀ : (Fin m → ℝ) → (Fin m → ℝ) := fun u i ↦ R * u i
    have hΦ₀_meas : Measurable Φ₀ :=
      Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
    have hmul_meas : Measurable (fun t : ℝ ↦ R * t) := measurable_const.mul measurable_id
    have hconj : Φ₁ = (e.symm ∘ Prod.map (fun t : ℝ ↦ R * t) Φ₀) ∘ e := by
      funext u i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · rfl
    have hmap1 : Measure.map (fun t : ℝ ↦ R * t) (volume : Measure ℝ) =
        ENNReal.ofReal (R ^ (-(1 : ℝ))) • (volume : Measure ℝ) := by
      rw [Real.map_volume_mul_left hR.ne', abs_of_pos (inv_pos.mpr hR),
        ← Real.rpow_neg_one R, Real.rpow_neg hR.le]
    have hsmul_prod :
        (ENNReal.ofReal (R ^ (-(1 : ℝ))) • (volume : Measure ℝ)).prod
          (ENNReal.ofReal (R ^ (-(m : ℝ))) • (volume : Measure (Fin m → ℝ))) =
        (ENNReal.ofReal (R ^ (-(1 : ℝ))) * ENNReal.ofReal (R ^ (-(m : ℝ)))) •
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      refine Measure.ext fun E hE ↦ ?_
      rw [Measure.prod_apply hE, lintegral_smul_measure, smul_apply, Measure.prod_apply hE,
        smul_eq_mul, smul_eq_mul]
      simp_rw [smul_apply, smul_eq_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    change Measure.map Φ₁ volume = _
    rw [hconj,
      ← Measure.map_map (e.symm.measurable.comp (hmul_meas.prodMap hΦ₀_meas)) e.measurable,
      he.map_eq, ← Measure.map_map e.symm.measurable (hmul_meas.prodMap hΦ₀_meas),
      Measure.volume_eq_prod,
      ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure (Fin m → ℝ))
        hmul_meas hΦ₀_meas,
      hmap1, ih, hsmul_prod, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR,
      Measure.map_smul, ← Measure.volume_eq_prod, he.symm.map_eq]
    · congr 2
      push_cast
      ring_nf
    · exact e.symm.measurable.aemeasurable

private theorem radialBallLintegral_eq_rpow_mul (m : ℕ) (β : Fin m → ℝ) {R : ℝ} (hR : 0 < R) :
    radialBallLintegral m β R =
      ENNReal.ofReal (R ^ ∑ i : Fin m, β i) * radialBallLintegral m β 1 := by
  let Φ : (Fin m → ℝ) → (Fin m → ℝ) := fun r i ↦ R⁻¹ * r i
  have hΦ_emb : MeasurableEmbedding Φ := by
    let h_homeo : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) :=
      { toFun := Φ
        invFun := fun u i ↦ R * u i
        left_inv := fun r ↦ by
          funext i
          dsimp only [Φ]
          rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
        right_inv := fun u ↦ by
          funext i
          dsimp only [Φ]
          rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
        continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
        continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i) }
    exact h_homeo.measurableEmbedding
  let S_R : Set (Fin m → ℝ) := {r | (∀ i : Fin m, 0 < r i) ∧ ∑ i : Fin m, r i ^ 2 < R ^ 2}
  let S_1 : Set (Fin m → ℝ) := {u | (∀ i : Fin m, 0 < u i) ∧ ∑ i : Fin m, u i ^ 2 < 1 ^ 2}
  have hpre : Φ ⁻¹' S_1 = S_R := by
    ext r
    simp only [Set.mem_preimage, S_R, S_1, Set.mem_ofPred_eq, Φ]
    have hpos : (∀ i : Fin m, 0 < R⁻¹ * r i) ↔ ∀ i : Fin m, 0 < r i :=
      forall_congr' fun i ↦ mul_pos_iff_of_pos_left (inv_pos.mpr hR)
    have hsum : (∑ i : Fin m, (R⁻¹ * r i) ^ 2 < 1 ^ 2) ↔ ∑ i : Fin m, r i ^ 2 < R ^ 2 := by
      have hsq : ∑ i : Fin m, (R⁻¹ * r i) ^ 2 = (R ^ 2)⁻¹ * ∑ i : Fin m, r i ^ 2 := by
        simp only [mul_pow, inv_pow, ← Finset.mul_sum]
      rw [hsq, one_pow, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos hR), ← mul_assoc,
        mul_inv_cancel₀ (sq_pos_of_pos hR).ne', one_mul, mul_one]
    exact and_congr hpos hsum
  have hintegrand_eq : (fun r : Fin m → ℝ ↦
      S_R.indicator (fun r ↦ ∏ i : Fin m, ENNReal.ofReal (r i ^ (β i - 1))) r) =
      fun r ↦
        ENNReal.ofReal (R ^ ∑ i : Fin m, (β i - 1)) *
          S_1.indicator (fun u ↦ ∏ i : Fin m, ENNReal.ofReal (u i ^ (β i - 1))) (Φ r) := by
    ext r
    by_cases hr : r ∈ S_R
    · have hr1 : Φ r ∈ S_1 := by
        change r ∈ Φ ⁻¹' S_1
        rwa [hpre]
      rw [indicator_of_mem hr, indicator_of_mem hr1, Real.rpow_sum_of_pos hR,
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg hR.le _,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hri : 0 < r i := hr.1 i
      have hri_eq : r i = R * (Φ r i) := by
        dsimp only [Φ]
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ← Real.mul_rpow hR.le (mul_pos (inv_pos.mpr hR) hri).le, ← hri_eq]
    · have hr1 : Φ r ∉ S_1 := fun h ↦ hr (hpre ▸ h)
      rw [indicator_of_notMem hr, indicator_of_notMem hr1, mul_zero]
  rw [radialBallLintegral_def, ← lintegral_indicator (measurableSet_radialBall R),
    hintegrand_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← hΦ_emb.lintegral_map, map_pi_mul_left_volume m (inv_pos.mpr hR),
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
    neg_neg, ← Real.rpow_add hR, lintegral_indicator (measurableSet_radialBall 1),
    radialBallLintegral_def]
  congr 2
  have hexp : ∑ i : Fin m, (β i - 1) + (m : ℝ) = ∑ i : Fin m, β i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    ring
  rw [hexp]

private theorem radialBallLintegral_one (β : Fin 1 → ℝ) (hβ : 0 < β 0) :
    radialBallLintegral 1 β 1 =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.Gamma (β 0 / 2) / Real.Gamma (β 0 / 2 + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
  have hpre : e.symm ⁻¹' {r : Fin 1 → ℝ | (∀ i : Fin 1, 0 < r i) ∧ ∑ i : Fin 1, r i ^ 2 < 1 ^ 2} =
      Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Fin 0 → ℝ)) := by
    ext ⟨t, u⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, Set.mem_univ,
      and_true, Fin.forall_fin_one, Fin.sum_univ_one, one_pow]
    have h0 : e.symm (t, u) 0 = t := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [h0]
    refine and_congr_right fun ht0 ↦ ?_
    exact ⟨fun hsq ↦ by nlinarith, fun ht1 ↦ by nlinarith⟩
  have hvolp : (volume : Measure (ℝ × (Fin 0 → ℝ))) =
      (volume : Measure ℝ).prod (volume : Measure (Fin 0 → ℝ)) := Measure.volume_eq_prod _ _
  have hprod_meas : Measurable (fun p : ℝ × (Fin 0 → ℝ) ↦
      ∏ i : Fin 1, ENNReal.ofReal (e.symm p i ^ (β i - 1))) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp e.symm.measurable).pow_const (β i - 1)).ennreal_ofReal
  rw [radialBallLintegral_def,
    ← he.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun r ↦ ∏ i : Fin 1, ENNReal.ofReal (r i ^ (β i - 1)))
      {r : Fin 1 → ℝ | (∀ i : Fin 1, 0 < r i) ∧ ∑ i : Fin 1, r i ^ 2 < 1 ^ 2},
    hpre, hvolp]
  rw [setLIntegral_prod (fun p : ℝ × (Fin 0 → ℝ) ↦
    ∏ i : Fin 1, ENNReal.ofReal (e.symm p i ^ (β i - 1))) hprod_meas.aemeasurable]
  have hint_eq : (∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1,
        ∫⁻ u : Fin 0 → ℝ in Set.univ,
          ∏ i : Fin 1, ENNReal.ofReal (e.symm (t, u) i ^ (β i - 1))) =
      ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (β 0 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have h0 : ∀ u : Fin 0 → ℝ, (∏ i : Fin 1, ENNReal.ofReal (e.symm (t, u) i ^ (β i - 1))) =
        ENNReal.ofReal (t ^ (β 0 - 1)) := fun u ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [h0]
    rw [setLIntegral_const]
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
        Measure.pi_univ, Fin.prod_univ_zero]
    rw [hvol0, mul_one]
  rw [hint_eq]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (β 0 - 1)) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t : ℝ ↦ t ^ (β 0 - 1) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦
      Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < β 0 - 1))]
  have hexp : β 0 - 1 + 1 = β 0 := by ring
  rw [hexp, Real.one_rpow, Real.zero_rpow hβ.ne', sub_zero]
  congr 1
  have hGamma : Real.Gamma (β 0 / 2 + 1) = (β 0 / 2) * Real.Gamma (β 0 / 2) :=
    Real.Gamma_add_one (by positivity : β 0 / 2 ≠ 0)
  have hG_ne : Real.Gamma (β 0 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hGamma]
  field_simp [hβ.ne', hG_ne]

private theorem beta_sq_integral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t ^ 2) ^ (b - 1) =
      (1 / 2 : ℝ) * (Real.Gamma (a / 2) * Real.Gamma b / Real.Gamma (a / 2 + b)) := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 2
  let ψ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (s ^ (a / 2 - 1) * (1 - s) ^ (b - 1))
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hs0.le hs1
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (2 * t) (Set.Ioo 0 1) t := by
    intro t _
    simpa [φ] using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [φ] at hxy
    have hx0 : 0 ≤ x := hx.1.le
    have hy0 : 0 ≤ y := hy.1.le
    nlinarith
  have hchg : ∫ s in Set.Ioo (0 : ℝ) 1, ψ s =
      ∫ t in Set.Ioo (0 : ℝ) 1, |2 * t| • ψ (φ t) := by
    calc ∫ s in Set.Ioo (0 : ℝ) 1, ψ s
        = ∫ s in φ '' Set.Ioo (0 : ℝ) 1, ψ s := by rw [himg]
      _ = ∫ t in Set.Ioo (0 : ℝ) 1, |2 * t| • ψ (φ t) :=
          integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj ψ
  have hlhs : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t ^ 2) ^ (b - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, |2 * t| • ψ (φ t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have habs : |2 * t| = 2 * t := abs_of_pos (by positivity)
    have htpow : (t ^ 2) ^ (a / 2 - 1) * t = t ^ (a - 1) := by
      have h1 : (t ^ 2) ^ (a / 2 - 1) = t ^ (2 * (a / 2 - 1)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
        push_cast
        rfl
      have h2 : t ^ (2 * (a / 2 - 1)) * t = t ^ (2 * (a / 2 - 1) + 1) := by
        calc t ^ (2 * (a / 2 - 1)) * t = t ^ (2 * (a / 2 - 1)) * t ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = t ^ (2 * (a / 2 - 1) + 1) := (Real.rpow_add ht0 _ _).symm
      rw [h1, h2]
      congr 1
      ring
    simp only [smul_eq_mul, habs, ψ, φ]
    calc t ^ (a - 1) * (1 - t ^ 2) ^ (b - 1)
        = ((t ^ 2) ^ (a / 2 - 1) * t) * (1 - t ^ 2) ^ (b - 1) := by rw [htpow]
      _ = 2 * t * (1 / 2 * ((t ^ 2) ^ (a / 2 - 1) * (1 - t ^ 2) ^ (b - 1))) := by ring
  rw [hlhs, ← hchg]
  have hrhs : ∫ s in Set.Ioo (0 : ℝ) 1, ψ s =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (a / 2 - 1) * (1 - s) ^ (b - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_const_mul]
  rw [hrhs]
  congr 1
  let u : ℂ := ((a / 2 : ℝ) : ℂ)
  let v : ℂ := (b : ℂ)
  have hu_re : 0 < u.re := by
    change 0 < a / 2
    positivity
  have hv_re : 0 < v.re := hb
  have hconv := Complex.betaIntegral_convergent hu_re hv_re
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div u v hu_re hv_re
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hconv
  have hre_beta : (Complex.betaIntegral u v).re =
      ∫ s in (0 : ℝ)..1, s ^ (a / 2 - 1) * (1 - s) ^ (b - 1) := by
    calc (Complex.betaIntegral u v).re
        = Complex.reCLM (∫ x : ℝ in (0 : ℝ)..1,
            (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) := rfl
      _ = ∫ x : ℝ in (0 : ℝ)..1,
            Complex.reCLM ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) := hcomm.symm
      _ = ∫ s in (0 : ℝ)..1, s ^ (a / 2 - 1) * (1 - s) ^ (b - 1) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hs0 : 0 < s := hs.1
          have h1s : 0 < 1 - s := sub_pos.mpr hs.2
          simp only [Complex.reCLM_apply, u, v]
          have hcp1 : ((s : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1)) =
              ((s ^ (a / 2 - 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hs0.le]
          have hcp2 : ((1 - (s : ℂ)) ^ ((b : ℂ) - 1)) =
              (((1 - s) ^ (b - 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
              Complex.ofReal_cpow h1s.le]
          rw [hcp1, hcp2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_beta, hbeta]
  have huv : u + v = ((a / 2 + b : ℝ) : ℂ) := by
    simp only [u, v, Complex.ofReal_add]
  rw [huv, Complex.Gamma_ofReal (a / 2), Complex.Gamma_ofReal b,
    Complex.Gamma_ofReal (a / 2 + b), ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re]

private theorem radialBallLintegral_succ {m : ℕ} (β : Fin (m + 1) → ℝ)
    (hβ : ∀ i : Fin (m + 1), 0 < β i)
    (ih : radialBallLintegral m (fun j ↦ β j.succ) 1 =
      ENNReal.ofReal ((1 / 2 ^ m : ℝ) *
        (∏ j : Fin m, Real.Gamma (β j.succ / 2)) /
          Real.Gamma ((∑ j : Fin m, β j.succ) / 2 + 1))) :
    radialBallLintegral (m + 1) β 1 =
      ENNReal.ofReal ((1 / 2 ^ (m + 1) : ℝ) *
        (∏ i : Fin (m + 1), Real.Gamma (β i / 2)) /
          Real.Gamma ((∑ i : Fin (m + 1), β i) / 2 + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let S_prod : Set (ℝ × (Fin m → ℝ)) :=
    {p | (0 < p.1 ∧ p.1 < 1) ∧
      ((∀ j : Fin m, 0 < p.2 j) ∧ ∑ j : Fin m, p.2 j ^ 2 < (Real.sqrt (1 - p.1 ^ 2)) ^ 2)}
  have hpre : e.symm ⁻¹'
      {r : Fin (m + 1) → ℝ | (∀ i : Fin (m + 1), 0 < r i) ∧ ∑ i : Fin (m + 1), r i ^ 2 < 1 ^ 2} =
      S_prod := by
    ext ⟨t, u⟩
    have h0 : e.symm (t, u) 0 = t := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hs : ∀ j : Fin m, e.symm (t, u) j.succ = u j := fun j ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, one_pow]
    constructor
    · rintro ⟨hpos, hsum⟩
      rw [Fin.sum_univ_succ] at hsum
      simp_rw [h0, hs] at hsum
      have ht0 : 0 < t := h0 ▸ hpos 0
      have hu_nonneg : 0 ≤ ∑ j : Fin m, u j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ht1 : t < 1 := by nlinarith
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
      refine ⟨⟨ht0, ht1⟩, ⟨fun j ↦ hs j ▸ hpos j.succ, ?_⟩⟩
      rw [Real.sq_sqrt h1t]
      linarith
    · rintro ⟨⟨ht0, _⟩, ⟨hu, hsum⟩⟩
      have h1t : 0 ≤ 1 - t ^ 2 := by
        have hnonneg : 0 ≤ ∑ j : Fin m, u j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        by_contra hlt
        push Not at hlt
        rw [Real.sqrt_eq_zero_of_nonpos hlt.le, zero_pow (by decide : 2 ≠ 0)] at hsum
        linarith
      rw [Real.sq_sqrt h1t] at hsum
      refine ⟨fun i ↦ Fin.cases (by rwa [h0]) (fun j ↦ by rw [hs]; exact hu j) i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp_rw [h0, hs]
      linarith
  have hS_meas : MeasurableSet S_prod := by
    have h1 : MeasurableSet {p : ℝ × (Fin m → ℝ) | 0 < p.1 ∧ p.1 < 1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (isOpen_lt continuous_fst continuous_const).measurableSet
    have h2 : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j} := by
      have heq : {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j} =
          ⋂ j : Fin m, (fun p : ℝ × (Fin m → ℝ) ↦ p.2 j) ⁻¹' Set.Ioi (0 : ℝ) := by
        ext p
        simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        ((measurable_pi_apply j).comp measurable_snd) measurableSet_Ioi
    have h3 : MeasurableSet {p : ℝ × (Fin m → ℝ) |
        ∑ j : Fin m, p.2 j ^ 2 < (Real.sqrt (1 - p.1 ^ 2)) ^ 2} := by
      have hcontL : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ ∑ j : Fin m, p.2 j ^ 2) := by
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((continuous_apply a).comp continuous_snd |>.pow 2).add ih
      have hcontR : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ (Real.sqrt (1 - p.1 ^ 2)) ^ 2) :=
        (Continuous.sqrt (continuous_const.sub (continuous_fst.pow 2))).pow 2
      exact (isOpen_lt hcontL hcontR).measurableSet
    exact h1.inter (h2.inter h3)
  have hprod_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
      ∏ i : Fin (m + 1), ENNReal.ofReal (e.symm p i ^ (β i - 1))) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp e.symm.measurable).pow_const (β i - 1)).ennreal_ofReal
  rw [radialBallLintegral_def,
    ← he.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun r ↦ ∏ i : Fin (m + 1), ENNReal.ofReal (r i ^ (β i - 1)))
      {r : Fin (m + 1) → ℝ | (∀ i : Fin (m + 1), 0 < r i) ∧ ∑ i : Fin (m + 1), r i ^ 2 < 1 ^ 2},
    hpre, ← lintegral_indicator hS_meas, Measure.volume_eq_prod,
    lintegral_prod _ (hprod_meas.indicator hS_meas).aemeasurable]
  let S_m : ℝ := ∑ j : Fin m, β j.succ
  have hSm_nonneg : 0 ≤ S_m := Finset.sum_nonneg fun j _ ↦ (hβ j.succ).le
  let C_m : ℝ := (1 / 2 ^ m : ℝ) *
    (∏ j : Fin m, Real.Gamma (β j.succ / 2)) / Real.Gamma (S_m / 2 + 1)
  have hCm_pos : 0 < C_m := by
    have hprod_pos : 0 < ∏ j : Fin m, Real.Gamma (β j.succ / 2) :=
      Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by have := hβ j.succ; positivity)
    have hG_pos : 0 < Real.Gamma (S_m / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have houter : (∫⁻ t : ℝ, ∫⁻ u : Fin m → ℝ,
        S_prod.indicator (fun p ↦ ∏ i : Fin (m + 1), ENNReal.ofReal (e.symm p i ^ (β i - 1)))
          (t, u)) =
      ENNReal.ofReal C_m * ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2)) := by
    have hrew : (∫⁻ t : ℝ, ∫⁻ u : Fin m → ℝ,
          S_prod.indicator (fun p ↦ ∏ i : Fin (m + 1), ENNReal.ofReal (e.symm p i ^ (β i - 1)))
            (t, u)) =
        ∫⁻ t : ℝ, (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦
          ENNReal.ofReal C_m * ENNReal.ofReal (t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2))) t := by
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · rw [indicator_of_mem ht]
        let B_t : Set (Fin m → ℝ) :=
          {u | (∀ j : Fin m, 0 < u j) ∧ ∑ j : Fin m, u j ^ 2 < (Real.sqrt (1 - t ^ 2)) ^ 2}
        have hinner_ind : (fun u : Fin m → ℝ ↦
            S_prod.indicator (fun p ↦ ∏ i : Fin (m + 1), ENNReal.ofReal (e.symm p i ^ (β i - 1)))
              (t, u)) =
            B_t.indicator (fun u ↦
              ENNReal.ofReal (t ^ (β 0 - 1)) *
                ∏ j : Fin m, ENNReal.ofReal (u j ^ (β j.succ - 1))) := by
          ext u
          by_cases hu : u ∈ B_t
          · have htu : (t, u) ∈ S_prod := ⟨ht, hu⟩
            rw [indicator_of_mem htu, indicator_of_mem hu, Fin.prod_univ_succ]
            have h0 : e.symm (t, u) 0 = t := by
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            have hs : ∀ j : Fin m, e.symm (t, u) j.succ = u j := fun j ↦ by
              simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            simp_rw [h0, hs]
          · have htu : (t, u) ∉ S_prod := fun h ↦ hu h.2
            rw [indicator_of_notMem htu, indicator_of_notMem hu]
        have hRt_pos : 0 < Real.sqrt (1 - t ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
        rw [hinner_ind, lintegral_indicator (measurableSet_radialBall _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        change ENNReal.ofReal (t ^ (β 0 - 1)) *
          radialBallLintegral m (fun j ↦ β j.succ) (Real.sqrt (1 - t ^ 2)) = _
        rw [radialBallLintegral_eq_rpow_mul m (fun j ↦ β j.succ) hRt_pos, ih]
        change ENNReal.ofReal (t ^ (β 0 - 1)) *
          (ENNReal.ofReal (Real.sqrt (1 - t ^ 2) ^ S_m) * ENNReal.ofReal C_m) = _
        have hsqrt_pow : Real.sqrt (1 - t ^ 2) ^ S_m = (1 - t ^ 2) ^ (S_m / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by nlinarith [ht.1, ht.2])]
          ring_nf
        rw [hsqrt_pow, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
          ← ENNReal.ofReal_mul hCm_pos.le]
        congr 1
        ring
      · rw [indicator_of_notMem ht]
        have hzero : (fun u : Fin m → ℝ ↦
            S_prod.indicator (fun p ↦ ∏ i : Fin (m + 1), ENNReal.ofReal (e.symm p i ^ (β i - 1)))
              (t, u)) = 0 := by
          ext u
          have htu : (t, u) ∉ S_prod := fun h ↦ ht h.1
          simp [htu]
        rw [hzero]
        exact lintegral_zero
    rw [hrew, lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [houter]
  have h1t_int : IntegrableOn (fun t : ℝ ↦ t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2))
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2) 1 :=
      (Set.Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hleft : IntegrableOn (fun t : ℝ ↦ t ^ (β 0 - 1)) (Set.Ioo (0 : ℝ) (1 / 2)) volume := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)]
        linarith [hβ 0]
      have hbd : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))),
          ‖(1 - t ^ 2) ^ (S_m / 2)‖ ≤ (1 : ℝ) := by
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
        have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith [ht.1]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
        exact Real.rpow_le_one h0 h1 (by positivity)
      have hmul := Integrable.bdd_mul hleft
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t ^ 2) ^ (S_m / 2)).aestronglyMeasurable)
        hbd
      exact hmul.congr (Eventually.of_forall fun t ↦ mul_comm _ _)
    · have hsub_int : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (S_m / 2))
          (Set.Ioo (1 / 2 : ℝ) 1) volume := by
        have hcomp : IntegrableOn (fun x : ℝ ↦ x ^ (S_m / 2)) (Set.Ioo 0 (1 / 2)) volume :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
            (by linarith : -1 < S_m / 2)
        have hpre_sub :
            (fun x : ℝ ↦ (1 : ℝ) - x) ⁻¹' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo 0 (1 / 2) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        have hmap : Measure.map (fun x : ℝ ↦ 1 - x) volume = volume :=
          Measure.map_sub_left_eq_self volume 1
        have hmeas_sub : Measurable (fun x : ℝ ↦ (1 : ℝ) - x) := measurable_const.sub measurable_id
        change Integrable (fun t : ℝ ↦ (1 - t) ^ (S_m / 2)) (volume.restrict (Set.Ioo (1 / 2) 1))
        rw [← hmap, Measure.restrict_map hmeas_sub measurableSet_Ioo, hpre_sub]
        refine (integrable_map_measure ?_ hmeas_sub.aemeasurable).mpr ?_
        · exact (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (S_m / 2)).aestronglyMeasurable
        · exact hcomp.congr (Eventually.of_forall fun x ↦ by simp)
      have hico_ioo : IntegrableOn (fun t : ℝ ↦ t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2))
          (Set.Ico (1 / 2 : ℝ) 1) volume ↔
          IntegrableOn (fun t : ℝ ↦ t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2))
            (Set.Ioo (1 / 2 : ℝ) 1) volume :=
        integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm
      rw [hico_ioo]
      refine Integrable.mono' (hsub_int.const_mul
        (max ((1 / 2 : ℝ) ^ (β 0 - 1)) (1 : ℝ) * (2 : ℝ) ^ (S_m / 2))) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        refine (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 1) ↦
          Or.inl (by change t ≠ 0; linarith [ht.1])).mul ?_
        exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (by positivity)
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : 0 < t := by linarith [ht.1]
        have h1t : 0 ≤ 1 - t := by linarith [ht.2]
        have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h1t2 _))]
        have ht_bd : t ^ (β 0 - 1) ≤ max ((1 / 2 : ℝ) ^ (β 0 - 1)) 1 := by
          rcases le_or_gt 0 (β 0 - 1) with hexp | hexp
          · exact (Real.rpow_le_one ht0.le ht.2.le hexp).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1.le hexp.le).trans
              (le_max_left _ _)
        have hfac : 1 - t ^ 2 ≤ 2 * (1 - t) := by nlinarith [ht.2]
        have hfac_pow : (1 - t ^ 2) ^ (S_m / 2) ≤ (2 : ℝ) ^ (S_m / 2) * (1 - t) ^ (S_m / 2) := by
          rw [← Real.mul_rpow zero_le_two h1t]
          exact Real.rpow_le_rpow h1t2 hfac (by positivity)
        calc t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2)
            ≤ max ((1 / 2 : ℝ) ^ (β 0 - 1)) 1 * ((2 : ℝ) ^ (S_m / 2) * (1 - t) ^ (S_m / 2)) :=
              mul_le_mul ht_bd hfac_pow (Real.rpow_nonneg h1t2 _) (by positivity)
          _ = max ((1 / 2 : ℝ) ^ (β 0 - 1)) 1 * (2 : ℝ) ^ (S_m / 2) * (1 - t) ^ (S_m / 2) := by
              ring
  have h1t_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))
  have hexp_shift : ∀ t : ℝ, t ^ (β 0 - 1) * (1 - t ^ 2) ^ (S_m / 2) =
      t ^ (β 0 - 1) * (1 - t ^ 2) ^ ((S_m / 2 + 1) - 1) := fun t ↦ by ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal h1t_int h1t_nn]
  simp_rw [hexp_shift]
  rw [beta_sq_integral_eq (hβ 0) (by positivity : 0 < S_m / 2 + 1),
    ← ENNReal.ofReal_mul hCm_pos.le]
  congr 1
  dsimp only [C_m]
  have hG_Sm1_ne : Real.Gamma (S_m / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsum_eq : β 0 / 2 + (S_m / 2 + 1) = (∑ i : Fin (m + 1), β i) / 2 + 1 := by
    rw [Fin.sum_univ_succ]
    dsimp only [S_m]
    ring
  rw [hsum_eq, Fin.prod_univ_succ, pow_succ]
  field_simp [hG_Sm1_ne]

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

end ProductPolarAndBeta

/-- Product-Korányi radial Lebesgue pushforward identity:
`∫⁻ y in {prodKoranyiNorm y < 1}, ENNReal.ofReal (∏ i, |y_i|_h^{-α_i})` equals
`ENNReal.ofReal (ω_Q ^ m) * radialBallLintegral m (fun i ↦ Q - α_i) 1`. -/
theorem lintegral_hardyIntegrand_eq_radialBallLintegral {n m : ℕ} (hn : 1 ≤ n)
    (α : Fin m → ℝ) :
    (∫⁻ y : Fin m → HeisenbergGroupN n in {y | prodKoranyiNorm y < 1},
      ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))) =
      ENNReal.ofReal (sphereMeasureFormula n ^ m) *
        radialBallLintegral m (fun i ↦ homDim n - α i) 1 := by
  let B : Set (Fin m → ℝ) := {r | ∑ i : Fin m, r i ^ 2 < 1}
  have hB : MeasurableSet B := by
    have hmeas : Measurable (fun r : Fin m → ℝ ↦ ∑ i : Fin m, r i ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    exact hmeas measurableSet_Iio
  let g : (Fin m → ℝ) → ℝ≥0∞ :=
    B.indicator (fun r ↦ ∏ i : Fin m, ENNReal.ofReal (r i ^ (-α i)))
  have hg : Measurable g :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      ((measurable_pi_apply i).pow_const (-α i)).ennreal_ofReal).indicator hB
  have hpre : coordKoranyiNorm ⁻¹' B =
      {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} := by
    ext y
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, coordKoranyiNorm,
      prodKoranyiNorm_lt_iff y zero_le_one, one_pow]
  have hcomp : (fun y : Fin m → HeisenbergGroupN n ↦ g (coordKoranyiNorm y)) =
      {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1}.indicator
        (fun y ↦ ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))) := by
    ext y
    by_cases hy : prodKoranyiNorm y < 1
    · have hyB : coordKoranyiNorm y ∈ B := by
        change y ∈ coordKoranyiNorm ⁻¹' B
        rwa [hpre]
      rw [indicator_of_mem hy]
      dsimp only [g]
      rw [indicator_of_mem hyB]
      dsimp only [coordKoranyiNorm]
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _]
    · have hyB : coordKoranyiNorm y ∉ B := by
        intro h
        apply hy
        change y ∈ coordKoranyiNorm ⁻¹' B at h
        rwa [hpre] at h
      rw [indicator_of_notMem hy]
      dsimp only [g]
      rw [indicator_of_notMem hyB]
  have hlhs : (∫⁻ y : Fin m → HeisenbergGroupN n in {y | prodKoranyiNorm y < 1},
        ENNReal.ofReal (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))) =
      ∫⁻ y : Fin m → HeisenbergGroupN n, g (coordKoranyiNorm y) := by
    rw [hcomp, lintegral_indicator (measurableSet_prodKoranyiNorm_lt 1)]
  rw [hlhs, ← lintegral_map hg measurable_coordKoranyiNorm, map_coordKoranyiNorm_volume hn m,
    lintegral_pi_radialMeasure n m hg]
  have hdom : B ∩ {r : Fin m → ℝ | ∀ i : Fin m, 0 < r i} =
      {r : Fin m → ℝ | (∀ i : Fin m, 0 < r i) ∧ ∑ i : Fin m, r i ^ 2 < 1 ^ 2} := by
    ext r
    simp [B, and_comm]
  have hrewrite : (∫⁻ r : Fin m → ℝ in {r | ∀ i : Fin m, 0 < r i},
        g r * ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1))) =
      ∫⁻ r : Fin m → ℝ in {r | (∀ i : Fin m, 0 < r i) ∧ ∑ i : Fin m, r i ^ 2 < 1 ^ 2},
        ENNReal.ofReal (sphereMeasureFormula n ^ m) *
          ∏ i : Fin m, ENNReal.ofReal (r i ^ (homDim n - α i - 1)) := by
    have hind : ∀ r : Fin m → ℝ,
        g r * ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1)) =
          B.indicator (fun r ↦
            (∏ i : Fin m, ENNReal.ofReal (r i ^ (-α i))) *
              ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1))) r := by
      intro r
      by_cases hr : r ∈ B
      · simp [g, hr]
      · simp [g, hr]
    simp_rw [hind]
    rw [setLIntegral_indicator hB, hdom]
    refine setLIntegral_congr_fun (measurableSet_radialBall 1) fun r hr ↦ ?_
    rw [← Finset.prod_mul_distrib,
      ofReal_pow_of_nonneg (sphereMeasureFormula_pos hn).le m]
    have hsplit :
        (ENNReal.ofReal (sphereMeasureFormula n)) ^ m *
          ∏ i : Fin m, ENNReal.ofReal (r i ^ (homDim n - α i - 1)) =
        ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n) *
          ENNReal.ofReal (r i ^ (homDim n - α i - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsplit]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hri : 0 < r i := hr.1 i
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hri.le _),
      ← ENNReal.ofReal_mul (sphereMeasureFormula_pos hn).le]
    congr 1
    have hpow_eq : r i ^ (2 * n + 1) = r i ^ ((2 * n + 1 : ℕ) : ℝ) :=
      (Real.rpow_natCast (r i) (2 * n + 1)).symm
    rw [hpow_eq, ← mul_assoc, mul_comm (r i ^ (-α i)), mul_assoc, ← Real.rpow_add hri]
    have hexp : homDim n - α i - 1 = -α i + ((2 * n + 1 : ℕ) : ℝ) := by
      rw [homDim_def]
      push_cast
      ring
    rw [← hexp, mul_comm (sphereMeasureFormula n)]
  rw [hrewrite, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radialBallLintegral_def]

/-- Exact Gamma evaluation of `radialBallLintegral m β 1` for `1 ≤ m` and `∀ i, 0 < β i`. -/
theorem radialBallLintegral_eq {m : ℕ} (hm : 1 ≤ m) (β : Fin m → ℝ)
    (hβ : ∀ i : Fin m, 0 < β i) :
    radialBallLintegral m β 1 =
      ENNReal.ofReal ((1 / 2 ^ m : ℝ) *
        (∏ i : Fin m, Real.Gamma (β i / 2)) /
          Real.Gamma ((∑ i : Fin m, β i) / 2 + 1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simpa using radialBallLintegral_one β (hβ 0)
    · exact radialBallLintegral_succ β hβ
        (ih hm_pos (fun j ↦ β j.succ) (fun j ↦ hβ j.succ))

/-- Finiteness of `radialBallLintegral m β 1` (`1 ≤ m`) implies `0 < β i` for every `i`. -/
theorem radialBallLintegral_lt_top_imp_pos {m : ℕ} (hm : 1 ≤ m) (β : Fin m → ℝ)
    (hlt : radialBallLintegral m β 1 < ⊤) :
    ∀ i : Fin m, 0 < β i := by
  intro i₀
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let b : ℝ := 1 / Real.sqrt (k + 1 : ℝ)
  let a : ℝ := 1 / (2 * Real.sqrt (k + 1 : ℝ))
  have hsqrt_pos : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := by positivity
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let I_0 : Set ℝ := Set.Ioo 0 b
  let I_other : Set ℝ := Set.Ioo a b
  let E : Set (Fin (k + 1) → ℝ) :=
    {r | r i₀ ∈ I_0 ∧ ∀ j : Fin k, r (i₀.succAbove j) ∈ I_other}
  have hE_sub : E ⊆ {r : Fin (k + 1) → ℝ |
      (∀ i : Fin (k + 1), 0 < r i) ∧ ∑ i : Fin (k + 1), r i ^ 2 < 1 ^ 2} := by
    rintro r ⟨hi0, hother⟩
    have hpos : ∀ i : Fin (k + 1), 0 < r i := by
      intro i
      rcases eq_or_ne i i₀ with rfl | hne
      · exact hi0.1
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ha_pos.trans (hother j).1
    have hlt_b : ∀ i : Fin (k + 1), r i < b := by
      intro i
      rcases eq_or_ne i i₀ with rfl | hne
      · exact hi0.2
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact (hother j).2
    refine ⟨hpos, ?_⟩
    have hsum_lt : ∑ i : Fin (k + 1), r i ^ 2 < ∑ _i : Fin (k + 1), b ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have hri := hpos i
      have hbi := hlt_b i
      nlinarith
    have hsum_b : (∑ _i : Fin (k + 1), b ^ 2) = 1 ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [b]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    linarith
  have hE_lt : (∫⁻ r : Fin (k + 1) → ℝ in E,
      ∏ i : Fin (k + 1), ENNReal.ofReal (r i ^ (β i - 1))) < ⊤ := by
    rw [radialBallLintegral_def] at hlt
    exact (lintegral_mono_set hE_sub).trans_lt hlt
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i₀
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i₀
  let B_other : Set (Fin k → ℝ) := {u | ∀ j : Fin k, u j ∈ I_other}
  have hB_other_meas : MeasurableSet B_other := by
    have heq : B_other = ⋂ j : Fin k, (fun u : Fin k → ℝ ↦ u j) ⁻¹' I_other := by
      ext u
      simp [B_other]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) measurableSet_Ioo
  have hpre_E : e.symm ⁻¹' E = I_0 ×ˢ B_other := by
    ext ⟨t, u⟩
    have h0 : e.symm (t, u) i₀ = t := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hs : ∀ j : Fin k, e.symm (t, u) (i₀.succAbove j) = u j := fun j ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [Set.mem_preimage, E, B_other, Set.mem_prod, Set.mem_ofPred_eq]
    rw [h0]
    simp_rw [hs]
  have hprod_meas : Measurable (fun p : ℝ × (Fin k → ℝ) ↦
      ∏ i : Fin (k + 1), ENNReal.ofReal (e.symm p i ^ (β i - 1))) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp e.symm.measurable).pow_const (β i - 1)).ennreal_ofReal
  have hsplit_E : (∫⁻ r : Fin (k + 1) → ℝ in E,
        ∏ i : Fin (k + 1), ENNReal.ofReal (r i ^ (β i - 1))) =
      (∫⁻ t : ℝ in I_0, ENNReal.ofReal (t ^ (β i₀ - 1))) *
        (∫⁻ u : Fin k → ℝ in B_other,
          ∏ j : Fin k, ENNReal.ofReal (u j ^ (β (i₀.succAbove j) - 1))) := by
    have hvolp : (volume : Measure (ℝ × (Fin k → ℝ))) =
        (volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)) := Measure.volume_eq_prod _ _
    rw [← he.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun r ↦ ∏ i : Fin (k + 1), ENNReal.ofReal (r i ^ (β i - 1))) E,
      hpre_E, hvolp, setLIntegral_prod _ hprod_meas.aemeasurable]
    have hrewrite : ∀ t ∈ I_0, (∫⁻ u : Fin k → ℝ in B_other,
          ∏ i : Fin (k + 1), ENNReal.ofReal (e.symm (t, u) i ^ (β i - 1))) =
        ENNReal.ofReal (t ^ (β i₀ - 1)) *
          ∫⁻ u : Fin k → ℝ in B_other,
            ∏ j : Fin k, ENNReal.ofReal (u j ^ (β (i₀.succAbove j) - 1)) := by
      intro t _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hB_other_meas fun u _ ↦ ?_
      rw [Fin.prod_univ_succAbove _ i₀]
      have h0 : e.symm (t, u) i₀ = t := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hs : ∀ j : Fin k, e.symm (t, u) (i₀.succAbove j) = u j := fun j ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp_rw [h0, hs]
    have hmeas_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (β i₀ - 1))) := by
      fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioo hrewrite,
      lintegral_mul_const _ hmeas_t]
  rw [hsplit_E] at hE_lt
  have hother_pos : 0 < ∫⁻ u : Fin k → ℝ in B_other,
      ∏ j : Fin k, ENNReal.ofReal (u j ^ (β (i₀.succAbove j) - 1)) := by
    let c : ℝ := ∏ j : Fin k, min (a ^ (β (i₀.succAbove j) - 1)) (b ^ (β (i₀.succAbove j) - 1))
    have hc_pos : 0 < c := by
      refine Finset.prod_pos fun j _ ↦ ?_
      exact lt_min (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
    have hlow : ENNReal.ofReal c * volume B_other ≤
        ∫⁻ u : Fin k → ℝ in B_other,
          ∏ j : Fin k, ENNReal.ofReal (u j ^ (β (i₀.succAbove j) - 1)) := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hB_other_meas] with u hu
      have hprod_le : c ≤ ∏ j : Fin k, u j ^ (β (i₀.succAbove j) - 1) := by
        refine finset_prod_le_prod_nonneg Finset.univ
          (fun j _ ↦ le_min (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _))
          fun j _ ↦ ?_
        have huj := hu j
        rcases le_or_gt 0 (β (i₀.succAbove j) - 1) with hexp | hexp
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha_pos.le huj.1.le hexp)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (ha_pos.trans huj.1) huj.2.le hexp.le)
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        Real.rpow_nonneg (ha_pos.trans (hu j).1).le _]
      exact ENNReal.ofReal_le_ofReal hprod_le
    have hvol_pos : 0 < volume B_other := by
      have hpi : B_other = Set.univ.pi fun _ : Fin k ↦ I_other := by
        ext u
        simp [B_other]
      rw [hpi, show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
        Measure.pi_pi]
      have hne0 : (∏ _i : Fin k, (volume : Measure ℝ) I_other) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j _
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      exact pos_iff_ne_zero.mpr hne0
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hvol_pos.ne') hlow
  have hI0_lt : (∫⁻ t : ℝ in I_0, ENNReal.ofReal (t ^ (β i₀ - 1))) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hother_pos.ne'] at hE_lt
    exact lt_irrefl ⊤ hE_lt
  have hint_I0 : IntegrableOn (fun t : ℝ ↦ t ^ (β i₀ - 1)) (Set.Ioo 0 b) volume := by
    refine ⟨(continuousOn_id.rpow_const fun t (ht : t ∈ Set.Ioo 0 b) ↦
      Or.inl ht.1.ne').aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦
        Real.rpow_nonneg ht.1.le _))]
    exact hI0_lt
  have hexp_gt : -1 < β i₀ - 1 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hb_pos).mp hint_I0
  linarith

end

end Papers.arxiv_2304_08755
