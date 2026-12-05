module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04859.Defs
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Polynomial Concept Classes and L2-Polynomial Regression

Formalization of Section 4 (`generalhypothesis.tex`) and Appendix D of `arXiv:2303.04859v1`:
Lemma 6 (`lem:Pe of sign p-theta`), Algorithm 3 (`alg:L2 poly`), and the VC dimension and
uniform discrepancy bounds for polynomial threshold and error sets (see `PolynomialPAC.lean` and
`PolynomialRefutation.lean` for Theorem 4).

## Main declarations

- `Papers.arxiv_2303_04859.triMeasure_Icc_compl`,
  `Papers.arxiv_2303_04859.lem_pe_of_sign_p_theta`: triangular threshold expectation bound
  (Lemma 6).
- `Papers.arxiv_2303_04859.IsEmpSqMinimizerDeg`,
  `Papers.arxiv_2303_04859.exists_empSqMinimizerDeg`,
  `Papers.arxiv_2303_04859.IsAlgL2PolyOutput`,
  `Papers.arxiv_2303_04859.algL2PolyOutput`,
  `Papers.arxiv_2303_04859.empiricalZeroOneLoss_algL2Poly_le`: specification, existence, and
  empirical 0-1 loss bound for Algorithm 3.
- `Papers.arxiv_2303_04859.hasVCDimLe_polyThresholdSets`,
  `Papers.arxiv_2303_04859.choose_add_le_pow_succ`,
  `Papers.arxiv_2303_04859.polyErrorSets`,
  `Papers.arxiv_2303_04859.hasVCDimLe_polyErrorSets`,
  `Papers.arxiv_2303_04859.hasCountablePointwiseDense_indicatorClass_polyErrorSets`,
  `Papers.arxiv_2303_04859.integral_empiricalSupDiscrepancy_polyErrorSets_le`: VC dimension and
  expected uniform discrepancy bounds for degree-`k` polynomial threshold and error classes.

## Source correspondence

- `generalhypothesis.tex:44-49`, `Proofs/proof_lem_Pe_theta.tex`: `triMeasure_Icc_compl`,
  `lem_pe_of_sign_p_theta`.
- `generalhypothesis.tex:6-17`: `IsEmpSqMinimizerDeg`, `IsAlgL2PolyOutput`, `algL2PolyOutput`,
  `empiricalZeroOneLoss_algL2Poly_le`.
- `Proofs/proof_thm_L2_polynomials.tex:18-45`: `hasVCDimLe_polyThresholdSets`,
  `hasVCDimLe_polyErrorSets`, `integral_empiricalSupDiscrepancy_polyErrorSets_le`.

## Formalization notes

None in this module (see `Papers/arxiv_2303_04859/README.md` (`## Formalization Notes` and
`## Refuted Key Results`) and `PolynomialPAC.lean` for Theorem 4 `thm:L2 polynomials`).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology Papers.arxiv_2303_04859

/-! ### 1. Lemma 6: Triangular Threshold Expectation Bound -/

section TriangularThreshold

/-- The triangular threshold measure `triMeasure` assigns zero mass outside `[-1, 1]`. -/
lemma triMeasure_Icc_compl : triMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [triMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ ?_
  have hnot : ¬ |t| ≤ 1 := fun h ↦ ht (Set.mem_Icc.mpr (abs_le.mp h))
  dsimp only [Pi.zero_apply]
  rw [triDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ENNReal.ofReal_zero]

/-- Almost every point under `triMeasure` lies in `[-1, 1]`. -/
lemma ae_mem_Icc_triMeasure : ∀ᵐ θ ∂triMeasure, θ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  have hset : {a : ℝ | a ∉ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
  rw [hset]
  exact triMeasure_Icc_compl

private lemma triMeasure_singleton (u : ℝ) : triMeasure {u} = 0 := by
  rw [triMeasure_def, withDensity_apply _ (measurableSet_singleton u)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

private lemma triMeasure_map_neg : triMeasure.map Neg.neg = triMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, triMeasure_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have mp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : Neg.neg ⁻¹' s = (MeasurableEquiv.neg ℝ) ⁻¹' s := rfl
  have hcong :
      ∫⁻ (t : ℝ) in (MeasurableEquiv.neg ℝ) ⁻¹' s, ENNReal.ofReal (triDensity t) =
        ∫⁻ (t : ℝ) in (MeasurableEquiv.neg ℝ) ⁻¹' s,
          ENNReal.ofReal (triDensity ((MeasurableEquiv.neg ℝ) t)) :=
    setLIntegral_congr_fun ((MeasurableEquiv.neg ℝ).measurable hs) fun t _ ↦ by
      simp [triDensity_def, abs_neg]
  rw [hpre, hcong, mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t ↦ ENNReal.ofReal (triDensity t)) s]

private lemma triMeasure_real_Ioi_le (u : ℝ) :
    triMeasure.real (Set.Ioi u) ≤ (1 / 2 : ℝ) * (1 - u) ^ 2 := by
  rcases le_or_gt 1 u with hu1 | hu1
  · have hsub : Set.Ioi u ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := fun t ht hcc ↦ by
      have : t ≤ 1 := (Set.mem_Icc.mp hcc).2
      linarith [Set.mem_Ioi.mp ht]
    have h0 : triMeasure (Set.Ioi u) = 0 := measure_mono_null hsub triMeasure_Icc_compl
    rw [measureReal_def, h0, ENNReal.toReal_zero]
    positivity
  · rcases lt_or_ge u (-1) with hum1 | hum1
    · have hle1 : triMeasure.real (Set.Ioi u) ≤ 1 := measureReal_le_one
      have hgt : 2 < 1 - u := by linarith
      nlinarith
    · have hinter : Set.Ioi u ∩ Set.Icc (-1 : ℝ) 1 = Set.Ioc u 1 := by
        ext θ
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hum1.trans h1.le, h3⟩⟩
      have hdiff : triMeasure (Set.Ioi u) = triMeasure (Set.Ioc u 1) := by
        have hnull : triMeasure (Set.Ioi u \ Set.Icc (-1 : ℝ) 1) = 0 :=
          measure_mono_null (fun _ ht ↦ Set.mem_compl ht.2) triMeasure_Icc_compl
        have h1 : triMeasure (Set.Ioi u) = triMeasure (Set.Ioi u ∩ Set.Icc (-1 : ℝ) 1) := by
          rw [← measure_inter_add_sdiff (Set.Ioi u) measurableSet_Icc, hnull, add_zero]
        rwa [hinter] at h1
      have hreal : triMeasure.real (Set.Ioc u 1) = ∫ θ in u..1, (1 - |θ|) := by
        rw [measureReal_def, triMeasure_def, withDensity_apply _ measurableSet_Ioc]
        have hsub_icc : Set.Ioc u 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
          fun θ hθ ↦ ⟨hum1.trans hθ.1.le, hθ.2⟩
        have hint0 : IntegrableOn (fun θ : ℝ ↦ 1 - |θ|) (Set.Ioc u 1) volume :=
          ((continuous_const.sub continuous_abs).integrableOn_Icc).mono_set hsub_icc
        have heqOn : Set.EqOn (fun θ : ℝ ↦ 1 - |θ|) triDensity (Set.Ioc u 1) := fun θ hθ ↦ by
          have habs : |θ| ≤ 1 := abs_le.mpr (hsub_icc hθ)
          rw [triDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd habs h]
        have hint : IntegrableOn triDensity (Set.Ioc u 1) volume :=
          hint0.congr_fun heqOn measurableSet_Ioc
        have hnonneg : ∀ᵐ θ ∂volume.restrict (Set.Ioc u 1), 0 ≤ triDensity θ :=
          ae_of_all _ triDensity_nonneg
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ triDensity_nonneg _),
          ← intervalIntegral.integral_of_le hu1.le]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hu1.le, Set.mem_Icc] at hθ
        have habs : |θ| ≤ 1 := abs_le.mpr ⟨hum1.trans hθ.1, hθ.2⟩
        rw [triDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd habs h]
      rw [measureReal_def, hdiff, ← measureReal_def, hreal]
      rcases le_or_gt 0 u with hu0 | hu0
      · have heq : ∫ θ in u..1, (1 - |θ|) = ∫ θ in u..1, (1 - θ) :=
          intervalIntegral.integral_congr fun θ hθ ↦ by
            rw [Set.uIcc_of_le hu1.le, Set.mem_Icc] at hθ
            rw [abs_of_nonneg (hu0.trans hθ.1)]
        have hsub := intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := id)
          (intervalIntegrable_const (μ := volume)) (continuous_id.intervalIntegrable u 1)
        dsimp only [id] at hsub
        rw [heq, hsub, intervalIntegral.integral_const, smul_eq_mul, integral_id]
        nlinarith
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := fun θ : ℝ ↦ (1 : ℝ) - |θ|)
          ((continuous_const.sub continuous_abs).intervalIntegrable u 0)
          ((continuous_const.sub continuous_abs).intervalIntegrable 0 1)
        have hL : ∫ θ in u..0, (1 - |θ|) = ∫ θ in u..0, (1 + θ) :=
          intervalIntegral.integral_congr fun θ hθ ↦ by
            rw [Set.uIcc_of_le hu0.le, Set.mem_Icc] at hθ
            rw [abs_of_nonpos hθ.2, sub_neg_eq_add]
        have hR : ∫ θ in (0 : ℝ)..1, (1 - |θ|) = ∫ θ in (0 : ℝ)..1, (1 - θ) :=
          intervalIntegral.integral_congr fun θ hθ ↦ by
            rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hθ
            rw [abs_of_nonneg hθ.1]
        have hadd := intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := id)
          (intervalIntegrable_const (μ := volume)) (continuous_id.intervalIntegrable u 0)
        have hsub := intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := id)
          (intervalIntegrable_const (μ := volume)) (continuous_id.intervalIntegrable 0 1)
        dsimp only [id] at hadd hsub
        rw [← hsplit, hL, hR, hadd, hsub, intervalIntegral.integral_const,
          intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, integral_id, integral_id]
        nlinarith

/-- Pointwise threshold-mismatch probability bound under `triMeasure` for `y ∈ {-1, 1}` and
any real score `u`. -/
lemma triMeasure_real_ne_signPred_le {y : ℝ} (hy : y = 1 ∨ y = -1) (u : ℝ) :
    triMeasure.real {θ : ℝ | y ≠ signPred (u - θ)} ≤ (1 / 2 : ℝ) * (y - u) ^ 2 := by
  rcases hy with rfl | rfl
  · have hset : {θ : ℝ | (1 : ℝ) ≠ signPred (u - θ)} = Set.Ioi u := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ne_eq]
      rw [eq_comm, signPred_eq_one_iff, sub_nonneg, not_le]
    rw [hset]
    exact triMeasure_real_Ioi_le u
  · have hset : {θ : ℝ | (-1 : ℝ) ≠ signPred (u - θ)} = Set.Iic u := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, ne_eq]
      rw [eq_comm, signPred_eq_neg_one_iff, sub_neg, not_lt]
    have hmeas : triMeasure (Set.Iic u) = triMeasure (Set.Iio u) := by
      have hu : Set.Iic u = Set.Iio u ∪ {u} := (Set.Iio_union_right (a := u)).symm
      rw [hu]
      exact le_antisymm
        ((measure_union_le _ _).trans (by rw [triMeasure_singleton, add_zero]))
        (measure_mono Set.subset_union_left)
    have hpre : Set.Iio u = Neg.neg ⁻¹' Set.Ioi (-u) := by
      ext θ; simp
    have hmap : triMeasure (Set.Iio u) = triMeasure (Set.Ioi (-u)) := by
      rw [hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, triMeasure_map_neg]
    rw [hset, measureReal_def, hmeas, hmap, ← measureReal_def]
    calc triMeasure.real (Set.Ioi (-u))
        ≤ (1 / 2 : ℝ) * (1 - (-u)) ^ 2 := triMeasure_real_Ioi_le (-u)
      _ = (1 / 2 : ℝ) * (-1 - u) ^ 2 := by ring

/-- **Lemma 6** (`lem:Pe of sign p-theta`, `generalhypothesis.tex:44-49`): for any sample `S` of
size `n` with binary labels `±1` and any polynomial `p`, the expected empirical 0-1 loss of
`signPred (p(x) - θ)` over `θ ~ triMeasure` is at most half the empirical squared loss of `p`. -/
theorem lem_pe_of_sign_p_theta {d n : ℕ} (S : Fin n → (Fin d → ℝ) × ℝ)
    (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1) (p : MvPolynomial (Fin d) ℝ) :
    ∫ θ : ℝ, empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - θ)) ∂triMeasure ≤
      (1 / 2 : ℝ) * empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p) := by
  let E : Fin n → Set ℝ := fun i ↦ {θ : ℝ | (S i).2 ≠ signPred (MvPolynomial.eval (S i).1 p - θ)}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ by
    have hm : Measurable (fun θ : ℝ ↦ signPred (MvPolynomial.eval (S i).1 p - θ)) :=
      measurable_signPred.comp (measurable_const.sub measurable_id)
    exact (measurableSet_eq_fun measurable_const hm).compl
  have hE_int : ∀ i, Integrable (fun θ : ℝ ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) θ) triMeasure :=
    fun i ↦ Integrable.indicator (integrable_const (1 : ℝ)) (hE_meas i)
  have heq : (fun θ : ℝ ↦ empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - θ))) =
      fun θ ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, (E i).indicator (fun _ ↦ (1 : ℝ)) θ := by
    ext θ
    rw [empiricalZeroOneLoss_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_apply]
    simp [E]
  rw [heq, integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hE_int i),
    empiricalSqLoss_def]
  have hsum : ∑ i : Fin n, ∫ θ : ℝ, (E i).indicator (fun _ ↦ (1 : ℝ)) θ ∂triMeasure ≤
      ∑ i : Fin n, (1 / 2 : ℝ) * ((S i).2 - MvPolynomial.eval (S i).1 p) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_indicator (hE_meas i), setIntegral_const, smul_eq_mul, mul_one]
    exact triMeasure_real_ne_signPred_le (hS i) (MvPolynomial.eval (S i).1 p)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine hmul.trans_eq ?_
  rw [← Finset.mul_sum]
  ring

end TriangularThreshold

/-! ### 2. Algorithm 3: Empirical L2-Polynomial Regression -/

section Algorithm3

/-- Predicate asserting that `p ∈ polyDegLE d k` minimizes the empirical squared loss on `S`
over all polynomials of degree at most `k`. -/
def IsEmpSqMinimizerDeg {d n : ℕ} (k : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ)
    (p : MvPolynomial (Fin d) ℝ) : Prop :=
  p ∈ polyDegLE d k ∧
    ∀ q ∈ polyDegLE d k,
      empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p) ≤
        empiricalSqLoss S (fun x ↦ MvPolynomial.eval x q)

/-- Definitional expansion of `IsEmpSqMinimizerDeg`. -/
lemma isEmpSqMinimizerDeg_def {d n : ℕ} (k : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    IsEmpSqMinimizerDeg k S p =
      (p ∈ polyDegLE d k ∧
        ∀ q ∈ polyDegLE d k,
          empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p) ≤
            empiricalSqLoss S (fun x ↦ MvPolynomial.eval x q)) := by rfl

/-- Membership characterization for `IsEmpSqMinimizerDeg`. -/
@[simp, grind =] lemma isEmpSqMinimizerDeg_iff {d n : ℕ} {k : ℕ} {S : Fin n → (Fin d → ℝ) × ℝ}
    {p : MvPolynomial (Fin d) ℝ} :
    IsEmpSqMinimizerDeg k S p ↔
      p ∈ polyDegLE d k ∧
        ∀ q ∈ polyDegLE d k,
          empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p) ≤
            empiricalSqLoss S (fun x ↦ MvPolynomial.eval x q) := by
  rw [isEmpSqMinimizerDeg_def]

/-- Existence of an empirical squared-loss minimizer in `polyDegLE d k` for any sample `S`. -/
theorem exists_empSqMinimizerDeg (d k n : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ) :
    ∃ p : MvPolynomial (Fin d) ℝ, IsEmpSqMinimizerDeg k S p := by
  let evalMap : MvPolynomial (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦ MvPolynomial.eval (S i).1 p)
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun c p ↦ by ext i; simp }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (polyDegLE d k).map evalMap
  have hW_complete : IsComplete (W : Set (EuclideanSpace ℝ (Fin n))) :=
    W.isClosed_of_finiteDimensional.isComplete
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ (S i).2)
  obtain ⟨w, hwW, hw_inf⟩ := W.exists_norm_eq_iInf_of_complete_subspace hW_complete y
  obtain ⟨p, hp_deg, hw_eq⟩ := Submodule.mem_map.mp hwW
  refine ⟨p, isEmpSqMinimizerDeg_iff.mpr ⟨hp_deg, fun q hq_deg ↦ ?_⟩⟩
  have hW_bdd : BddBelow (Set.range fun v : W ↦ ‖y - (v : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hnorm : ‖y - w‖ ≤ ‖y - evalMap q‖ := by
    rw [hw_inf]
    exact ciInf_le hW_bdd ⟨evalMap q, Submodule.mem_map_of_mem hq_deg⟩
  rw [← hw_eq] at hnorm
  have hsq : ‖y - evalMap p‖ ^ 2 ≤ ‖y - evalMap q‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hnorm_sq : ∀ r : MvPolynomial (Fin d) ℝ,
      ‖y - evalMap r‖ ^ 2 = ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 r) ^ 2 := fun r ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hnorm_sq p, hnorm_sq q] at hsq
  rw [empiricalSqLoss_def, empiricalSqLoss_def]
  exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Output specification of Algorithm 3 (`alg:L2 poly`, `generalhypothesis.tex:6-17`):
`g = x ↦ signPred (p̂(x) - θ)` where `p̂` is an empirical squared-loss minimizer of degree `≤ k`
and `θ ∈ [-1, 1]` minimizes the empirical 0-1 loss of `signPred (p̂ - θ)` over `[-1, 1]`. -/
def IsAlgL2PolyOutput {d n : ℕ} (k : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ)
    (g : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin d) ℝ, ∃ θ ∈ Set.Icc (-1 : ℝ) 1,
    IsEmpSqMinimizerDeg k S p ∧
      (∀ φ ∈ Set.Icc (-1 : ℝ) 1,
        empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - θ)) ≤
          empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - φ))) ∧
      g = fun x ↦ signPred (MvPolynomial.eval x p - θ)

/-- Definitional expansion of `IsAlgL2PolyOutput`. -/
lemma isAlgL2PolyOutput_def {d n : ℕ} (k : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    IsAlgL2PolyOutput k S g =
      (∃ p : MvPolynomial (Fin d) ℝ, ∃ θ ∈ Set.Icc (-1 : ℝ) 1,
        IsEmpSqMinimizerDeg k S p ∧
          (∀ φ ∈ Set.Icc (-1 : ℝ) 1,
            empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - θ)) ≤
              empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - φ))) ∧
          g = fun x ↦ signPred (MvPolynomial.eval x p - θ)) := by rfl

/-- Characterization of `IsAlgL2PolyOutput`. -/
@[simp, grind =] lemma isAlgL2PolyOutput_iff {d n : ℕ} {k : ℕ} {S : Fin n → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ} :
    IsAlgL2PolyOutput k S g ↔
      ∃ p : MvPolynomial (Fin d) ℝ, ∃ θ ∈ Set.Icc (-1 : ℝ) 1,
        IsEmpSqMinimizerDeg k S p ∧
          (∀ φ ∈ Set.Icc (-1 : ℝ) 1,
            empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - θ)) ≤
              empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - φ))) ∧
          g = fun x ↦ signPred (MvPolynomial.eval x p - θ) := by
  rw [isAlgL2PolyOutput_def]

/-- Existence of a valid Algorithm 3 output predictor for every sample `S` and degree `k`. -/
theorem exists_algL2PolyOutput (d k n : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ) :
    ∃ g : (Fin d → ℝ) → ℝ, IsAlgL2PolyOutput k S g := by
  classical
  obtain ⟨p, hp⟩ := exists_empSqMinimizerDeg d k n S
  let L : ℝ → ℝ := fun φ ↦ empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - φ))
  let F : Finset ℝ := (Finset.range (n + 1)).image fun m : ℕ ↦ (n : ℝ)⁻¹ * (m : ℝ)
  have hsub : L '' Set.Icc (-1 : ℝ) 1 ⊆ (F : Set ℝ) := by
    rintro _ ⟨φ, _, rfl⟩
    let c : ℕ := ∑ i : Fin n, if (S i).2 ≠ signPred (MvPolynomial.eval (S i).1 p - φ) then 1 else 0
    have hc_le : c ≤ n := by
      calc c ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = n := by simp
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (by omega), ?_⟩)
    rw [show L φ = (n : ℝ)⁻¹ * (c : ℝ) by
      simp only [L, empiricalZeroOneLoss_def, c, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp]
  let V : Finset ℝ := F.filter fun v ↦ v ∈ L '' Set.Icc (-1 : ℝ) 1
  have hV_ne : V.Nonempty := by
    refine ⟨L 0, Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp (hsub ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩),
        ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩⟩
  let v₀ : ℝ := V.min' hV_ne
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := (Finset.mem_filter.mp (V.min'_mem hV_ne)).2
  refine ⟨fun x ↦ signPred (MvPolynomial.eval x p - θ),
    isAlgL2PolyOutput_iff.mpr ⟨p, θ, hθ_mem, hp, fun φ hφ_mem ↦ ?_, rfl⟩⟩
  have hmem : L φ ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_coe.mp (hsub ⟨φ, hφ_mem, rfl⟩), ⟨φ, hφ_mem, rfl⟩⟩
  calc L θ = v₀ := hθ_eq
    _ ≤ L φ := V.min'_le (L φ) hmem

/-- Canonical Algorithm 3 predictor obtained by selecting an empirical squared-loss minimizer and
optimal threshold in `[-1, 1]`. -/
def algL2PolyOutput {d n : ℕ} (k : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ) : (Fin d → ℝ) → ℝ :=
  (exists_algL2PolyOutput d k n S).choose

/-- `algL2PolyOutput k S` satisfies `IsAlgL2PolyOutput k S`. -/
lemma isAlgL2PolyOutput_algL2PolyOutput {d n : ℕ} (k : ℕ) (S : Fin n → (Fin d → ℝ) × ℝ) :
    IsAlgL2PolyOutput k S (algL2PolyOutput k S) :=
  (exists_algL2PolyOutput d k n S).choose_spec

/-- Empirical 0-1 loss bound for any Algorithm 3 output predictor
(`Proofs/proof_thm_L2_polynomials.tex`, `\eqref{eq:pemp norm2 bound}`–`\eqref{eq:Y phat and pstar
2norm}`): for `0 < n` and binary labels, any `g` satisfying `IsAlgL2PolyOutput k S g` has empirical
0-1 loss at most `(1/2)` times the empirical squared loss of any `q ∈ polyDegLE d k`. -/
theorem empiricalZeroOneLoss_algL2Poly_le {d n k : ℕ} (hn : 0 < n)
    {S : Fin n → (Fin d → ℝ) × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    {g : (Fin d → ℝ) → ℝ} (hg : IsAlgL2PolyOutput k S g) {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ polyDegLE d k) :
    empiricalZeroOneLoss S g ≤ (1 / 2 : ℝ) * empiricalSqLoss S (fun x ↦ MvPolynomial.eval x q) := by
  obtain ⟨p, θ, _, hp_min, hθ_min, rfl⟩ := isAlgL2PolyOutput_iff.mp hg
  let f : ℝ → ℝ := fun φ ↦ empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - φ))
  have hf_eq : f = fun φ ↦ ((n : ℝ)⁻¹) *
      ∑ i : Fin n, if (S i).2 ≠ signPred (MvPolynomial.eval (S i).1 p - φ)
        then (1 : ℝ) else 0 := by
    ext φ; dsimp [f]; rw [empiricalZeroOneLoss_def]
  have hf_meas : Measurable f := by
    rw [hf_eq]
    refine measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_)
    have hm : Measurable (fun φ : ℝ ↦ signPred (MvPolynomial.eval (S i).1 p - φ)) :=
      measurable_signPred.comp (measurable_const.sub measurable_id)
    exact Measurable.ite (measurableSet_eq_fun measurable_const hm).compl
      (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
      (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
  have hf_bdd : ∀ φ : ℝ, |f φ| ≤ 1 := fun φ ↦ by
    have hnn : 0 ≤ f φ := by
      dsimp [f]
      rw [empiricalZeroOneLoss_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    have hle : f φ ≤ 1 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum : ∑ i : Fin n, (if (S i).2 ≠ signPred (MvPolynomial.eval (S i).1 p - φ)
          then (1 : ℝ) else 0) ≤ n := by
        calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = n := by simp
      calc f φ = (n : ℝ)⁻¹ * _ := by dsimp [f]; rw [empiricalZeroOneLoss_def]
        _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    exact abs_le.mpr ⟨by linarith, hle⟩
  have hf_int : Integrable f triMeasure :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun φ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd φ))
  have hae : (fun _ : ℝ ↦ f θ) ≤ᵐ[triMeasure] f := by
    filter_upwards [ae_mem_Icc_triMeasure] with φ hφ
    exact hθ_min φ hφ
  have hconst : f θ = ∫ _ : ℝ, f θ ∂triMeasure := by
    rw [integral_const, probReal_univ, one_smul]
  calc empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x p - θ))
      = f θ := rfl
    _ = ∫ _ : ℝ, f θ ∂triMeasure := hconst
    _ ≤ ∫ φ : ℝ, f φ ∂triMeasure := integral_mono_ae (integrable_const _) hf_int hae
    _ ≤ (1 / 2 : ℝ) * empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p) :=
        lem_pe_of_sign_p_theta S hS p
    _ ≤ (1 / 2 : ℝ) * empiricalSqLoss S (fun x ↦ MvPolynomial.eval x q) :=
        mul_le_mul_of_nonneg_left ((isEmpSqMinimizerDeg_iff.mp hp_min).2 q hq) (by norm_num)

end Algorithm3

/-! ### 3. VC Dimension and Uniform Discrepancy of Polynomial Threshold and Error Sets -/

section PolynomialVC

/-- The VC dimension of `polyThresholdSets d k` is at most `(k + d).choose d`. -/
theorem hasVCDimLe_polyThresholdSets (d k : ℕ) :
    HasVCDimLe (polyThresholdSets d k) ((k + d).choose d) := by
  classical
  intro S hcard hshat
  let N : ℕ := Module.finrank ℝ (polyDegLE d k)
  have hN : N = (k + d).choose d := by
    dsimp [N]
    rw [polyDegLE_def, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
  have hN_pos : 0 < N := by
    rw [hN]
    exact Nat.choose_pos (Nat.le_add_left d k)
  have : FiniteDimensional ℝ (polyDegLE d k) := Module.finite_of_finrank_pos hN_pos
  have hcard' : S.card = N + 1 := by rw [hcard, hN]
  let e : Fin (N + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard'])).symm
  let x : Fin (N + 1) → (Fin d → ℝ) := fun i ↦ (e i).1
  let Φ : Fin (N + 1) → Module.Dual ℝ (polyDegLE d k) := fun i ↦
    { toFun := fun p ↦ MvPolynomial.eval (x i) p.1
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp }
  have hnot_li : ¬ LinearIndependent ℝ Φ := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Subspace.dual_finrank_eq] at hle
    exact absurd hle (by change ¬ N + 1 ≤ N; omega)
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c', hc'_sum, i₀, hi₀⟩ := hnot_li
  let sgn : ℝ := if 0 < c' i₀ then 1 else -1
  let c : Fin (N + 1) → ℝ := fun i ↦ sgn * c' i
  have hc_sum : ∑ i : Fin (N + 1), c i • Φ i = 0 := by
    have hsmul : ∑ i : Fin (N + 1), c i • Φ i = sgn • ∑ i : Fin (N + 1), c' i • Φ i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [c]
      rw [smul_smul]
    rw [hsmul, hc'_sum, smul_zero]
  have hi₀_pos : 0 < c i₀ := by
    dsimp [c, sgn]
    split_ifs with h
    · linarith
    · have hlt : c' i₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hi₀
      linarith
  let T : Set (Fin d → ℝ) := {z | ∃ i : Fin (N + 1), z = x i ∧ c i ≤ 0}
  have hT_sub : T ⊆ (S : Set (Fin d → ℝ)) := by
    rintro _ ⟨i, rfl, _⟩
    exact Finset.mem_coe.mpr (e i).2
  obtain ⟨C, hC_mem, hCT⟩ := hshat hT_sub
  obtain ⟨p, hp_deg, rfl⟩ := mem_polyThresholdSets_iff.mp hC_mem
  have hx_inj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hterm_le : ∀ i : Fin (N + 1), c i * MvPolynomial.eval (x i) p ≤ 0 := fun i ↦ by
    rcases le_or_gt (c i) 0 with hci | hci
    · have hmemT : x i ∈ T := ⟨i, rfl, hci⟩
      have hmemC : x i ∈ ({z | 0 ≤ MvPolynomial.eval z p} : Set (Fin d → ℝ)) :=
        (hCT.symm ▸ hmemT).2
      have hnonneg : 0 ≤ MvPolynomial.eval (x i) p := by
        simpa only [Set.mem_ofPred_eq] using hmemC
      exact mul_nonpos_of_nonpos_of_nonneg hci hnonneg
    · have hnmemT : x i ∉ T := by
        rintro ⟨j, hij, hcj⟩
        obtain rfl := hx_inj hij
        linarith
      have hxS : x i ∈ (S : Set (Fin d → ℝ)) := Finset.mem_coe.mpr (e i).2
      have hnmemC : x i ∉ ({z | 0 ≤ MvPolynomial.eval z p} : Set (Fin d → ℝ)) := by
        intro hmem
        exact hnmemT (hCT ▸ ⟨hxS, hmem⟩)
      have hneg : MvPolynomial.eval (x i) p < 0 :=
        not_le.mp (by simpa only [Set.mem_ofPred_eq] using hnmemC)
      exact mul_neg_of_pos_of_neg hci hneg |>.le
  have hi₀_lt : c i₀ * MvPolynomial.eval (x i₀) p < 0 := by
    have hnmemT : x i₀ ∉ T := by
      rintro ⟨j, hij, hcj⟩
      obtain rfl := hx_inj hij
      linarith
    have hxS : x i₀ ∈ (S : Set (Fin d → ℝ)) := Finset.mem_coe.mpr (e i₀).2
    have hnmemC : x i₀ ∉ ({z | 0 ≤ MvPolynomial.eval z p} : Set (Fin d → ℝ)) := by
      intro hmem
      exact hnmemT (hCT ▸ ⟨hxS, hmem⟩)
    have hneg : MvPolynomial.eval (x i₀) p < 0 :=
      not_le.mp (by simpa only [Set.mem_ofPred_eq] using hnmemC)
    exact mul_neg_of_pos_of_neg hi₀_pos hneg
  have hsum_neg : ∑ i : Fin (N + 1), c i * MvPolynomial.eval (x i) p < 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin (N + 1) ↦ c i * MvPolynomial.eval (x i) p) (Finset.mem_univ i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀, c i * MvPolynomial.eval (x i) p ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hterm_le i
    linarith
  have hsum_zero : ∑ i : Fin (N + 1), c i * MvPolynomial.eval (x i) p = 0 := by
    have heval := congrFun (congrArg DFunLike.coe hc_sum) ⟨p, hp_deg⟩
    simpa [Φ] using heval
  linarith

/-- Binomial dimension bound `(k + d).choose d ≤ d ^ (k + 1)` whenever `2 ≤ d`. -/
lemma choose_add_le_pow_succ {d k : ℕ} (hd : 2 ≤ d) : (k + d).choose d ≤ d ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.choose_self, zero_add, pow_one]
    omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [zero_add, ← Nat.choose_symm_add (a := 1) (b := d), Nat.add_comm 1 d,
        Nat.choose_one_right]
      calc d + 1 ≤ d + d := Nat.add_le_add_left (by omega) d
        _ = 2 * d := by ring
        _ ≤ d * d := Nat.mul_le_mul_right d hd
        _ = d ^ 2 := by ring
    · have hmul : (k + 1 + d).choose (k + 1) * (k + 1) = (k + d + 1) * (k + d).choose k := by
        simpa [Nat.add_right_comm] using (Nat.add_one_mul_choose_eq (k + d) k).symm
      have hineq : k + d + 1 ≤ d * (k + 1) := by
        have h2k : k + 1 ≤ 2 * k := by omega
        have hdk : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd
        calc k + d + 1 = (k + 1) + d := by ring
          _ ≤ d * k + d := Nat.add_le_add_right (h2k.trans hdk) d
          _ = d * (k + 1) := by ring
      have hstep : (k + 1 + d).choose (k + 1) * (k + 1) ≤ (d * (k + d).choose k) * (k + 1) := by
        calc (k + 1 + d).choose (k + 1) * (k + 1) = (k + d + 1) * (k + d).choose k := hmul
          _ ≤ (d * (k + 1)) * (k + d).choose k := Nat.mul_le_mul_right _ hineq
          _ = (d * (k + d).choose k) * (k + 1) := by ring
      have hle_k : (k + 1 + d).choose (k + 1) ≤ d * (k + d).choose k :=
        Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos k)
      have ih' : (k + d).choose k ≤ d ^ (k + 1) := by
        rwa [Nat.choose_symm_add (a := k) (b := d)]
      rw [← Nat.choose_symm_add (a := k + 1) (b := d)]
      calc (k + 1 + d).choose (k + 1) ≤ d * (k + d).choose k := hle_k
        _ ≤ d * d ^ (k + 1) := Nat.mul_le_mul_left d ih'
        _ = d ^ (k + 1 + 1) := by ring

/-- Error set family `{ {(x, y) | y ≠ signPred (p(x))} : p ∈ polyDegLE d k }` for degree-`≤ k`
polynomial threshold classifiers. -/
def polyErrorSets (d k : ℕ) : Set (Set ((Fin d → ℝ) × ℝ)) :=
  {E | ∃ p ∈ polyDegLE d k, E = {q : (Fin d → ℝ) × ℝ | q.2 ≠ signPred (MvPolynomial.eval q.1 p)}}

/-- Definitional expansion of `polyErrorSets`. -/
lemma polyErrorSets_def (d k : ℕ) :
    polyErrorSets d k =
      {E | ∃ p ∈ polyDegLE d k,
        E = {q : (Fin d → ℝ) × ℝ | q.2 ≠ signPred (MvPolynomial.eval q.1 p)}} := by rfl

/-- Membership characterization for `polyErrorSets`. -/
@[simp, grind =] lemma mem_polyErrorSets_iff {d k : ℕ} {E : Set ((Fin d → ℝ) × ℝ)} :
    E ∈ polyErrorSets d k ↔
      ∃ p ∈ polyDegLE d k,
        E = {q : (Fin d → ℝ) × ℝ | q.2 ≠ signPred (MvPolynomial.eval q.1 p)} := by
  rw [polyErrorSets_def]; rfl

/-- Every set in `polyErrorSets d k` is Borel measurable. -/
lemma measurableSet_of_mem_polyErrorSets {d k : ℕ} {E : Set ((Fin d → ℝ) × ℝ)}
    (hE : E ∈ polyErrorSets d k) : MeasurableSet E := by
  obtain ⟨p, _, rfl⟩ := mem_polyErrorSets_iff.mp hE
  have hm : Measurable (fun q : (Fin d → ℝ) × ℝ ↦ signPred (MvPolynomial.eval q.1 p)) :=
    measurable_signPred.comp ((measurable_mvPolynomial_eval p).comp measurable_fst)
  exact (measurableSet_eq_fun measurable_snd hm).compl

/-- The VC dimension of `polyErrorSets d k` is at most `(k + d).choose d`. -/
theorem hasVCDimLe_polyErrorSets (d k : ℕ) :
    HasVCDimLe (polyErrorSets d k) ((k + d).choose d) := by
  classical
  intro S hcard hshat
  obtain ⟨E₀, hE₀_mem, hE₀_eq⟩ := hshat (Set.empty_subset (S : Set ((Fin d → ℝ) × ℝ)))
  obtain ⟨E₁, hE₁_mem, hE₁_eq⟩ := hshat (Set.Subset.rfl : (S : Set ((Fin d → ℝ) × ℝ)) ⊆ S)
  obtain ⟨p₀, _, rfl⟩ := mem_polyErrorSets_iff.mp hE₀_mem
  obtain ⟨p₁, _, rfl⟩ := mem_polyErrorSets_iff.mp hE₁_mem
  have hS_bool : ∀ q ∈ S, q.2 = 1 ∨ q.2 = -1 := fun q hq ↦ by
    have hnq : q ∉ (S : Set ((Fin d → ℝ) × ℝ)) ∩
        {r : (Fin d → ℝ) × ℝ | r.2 ≠ signPred (MvPolynomial.eval r.1 p₀)} := by
      rw [hE₀_eq]; exact Set.notMem_empty q
    have hq_not_err : q.2 = signPred (MvPolynomial.eval q.1 p₀) := by
      by_contra hne
      exact hnq ⟨Finset.mem_coe.mpr hq, hne⟩
    rw [hq_not_err]
    exact signPred_eq_one_or_neg_one _
  have hinj : Set.InjOn Prod.fst (S : Set ((Fin d → ℝ) × ℝ)) := fun q₁ hq₁ q₂ hq₂ hfst ↦ by
    by_contra hne
    have h2ne : q₁.2 ≠ q₂.2 := fun h2 ↦ hne (Prod.ext hfst h2)
    have hsub : ({q₁, q₂} : Set ((Fin d → ℝ) × ℝ)) ⊆ (S : Set ((Fin d → ℝ) × ℝ)) := by
      rintro r (rfl | rfl) <;> assumption
    obtain ⟨E, hE_mem, hET⟩ := hshat hsub
    obtain ⟨p, _, rfl⟩ := mem_polyErrorSets_iff.mp hE_mem
    have hq₁E : q₁.2 ≠ signPred (MvPolynomial.eval q₁.1 p) :=
      (hET.symm ▸ Set.mem_insert q₁ {q₂}).2
    have hq₂E : q₂.2 ≠ signPred (MvPolynomial.eval q₂.1 p) :=
      (hET.symm ▸ Set.mem_insert_of_mem q₁ (Set.mem_singleton q₂)).2
    rw [hfst] at hq₁E
    rcases hS_bool q₁ hq₁ with h1 | h1 <;> rcases hS_bool q₂ hq₂ with h2 | h2 <;>
      rcases signPred_eq_one_or_neg_one (MvPolynomial.eval q₂.1 p) with hs | hs
    all_goals simp_all
  let S₀ : Finset (Fin d → ℝ) := S.image Prod.fst
  have hS₀_card : S₀.card = (k + d).choose d + 1 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  refine hasVCDimLe_polyThresholdSets d k S₀ hS₀_card fun T₀ hT₀ ↦ ?_
  let T : Set ((Fin d → ℝ) × ℝ) :=
    {q ∈ (S : Set ((Fin d → ℝ) × ℝ)) | (q.1 ∈ T₀ ∧ q.2 = -1) ∨ (q.1 ∉ T₀ ∧ q.2 = 1)}
  have hT_sub : T ⊆ (S : Set ((Fin d → ℝ) × ℝ)) := fun _ hq ↦ hq.1
  obtain ⟨E, hE_mem, hET⟩ := hshat hT_sub
  obtain ⟨p, hp_deg, rfl⟩ := mem_polyErrorSets_iff.mp hE_mem
  refine ⟨{x | 0 ≤ MvPolynomial.eval x p}, mem_polyThresholdSets_iff.mpr ⟨p, hp_deg, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxS₀, hx_nonneg⟩
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hxS₀
    by_contra hxT₀
    rcases hS_bool q hqS with hq2 | hq2
    · have hqT : q ∈ T := ⟨Finset.mem_coe.mpr hqS, Or.inr ⟨hxT₀, hq2⟩⟩
      have hqE : q.2 ≠ signPred (MvPolynomial.eval q.1 p) := (hET.symm ▸ hqT).2
      rw [hq2, signPred_of_nonneg hx_nonneg] at hqE
      exact hqE rfl
    · have hqT : q ∉ T := by
        rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact hxT₀ h1
        · linarith
      have hqnE : q ∉ (S : Set ((Fin d → ℝ) × ℝ)) ∩
          {r : (Fin d → ℝ) × ℝ | r.2 ≠ signPred (MvPolynomial.eval r.1 p)} := by
        rw [hET]; exact hqT
      have hq_eq : q.2 = signPred (MvPolynomial.eval q.1 p) := by
        by_contra hne; exact hqnE ⟨Finset.mem_coe.mpr hqS, hne⟩
      rw [hq2, signPred_of_nonneg hx_nonneg] at hq_eq
      norm_num at hq_eq
  · intro hxT₀
    have hxS₀ : x ∈ S₀ := hT₀ hxT₀
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hxS₀
    refine ⟨Finset.mem_image_of_mem _ hqS, ?_⟩
    rcases hS_bool q hqS with hq2 | hq2
    · have hqT : q ∉ T := by
        rintro ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
        · linarith
        · exact h2 hxT₀
      have hqnE : q ∉ (S : Set ((Fin d → ℝ) × ℝ)) ∩
          {r : (Fin d → ℝ) × ℝ | r.2 ≠ signPred (MvPolynomial.eval r.1 p)} := by
        rw [hET]; exact hqT
      have hq_eq : q.2 = signPred (MvPolynomial.eval q.1 p) := by
        by_contra hne; exact hqnE ⟨Finset.mem_coe.mpr hqS, hne⟩
      rw [hq2] at hq_eq
      exact signPred_eq_one_iff.mp hq_eq.symm
    · have hqT : q ∈ T := ⟨Finset.mem_coe.mpr hqS, Or.inl ⟨hxT₀, hq2⟩⟩
      have hqE : q.2 ≠ signPred (MvPolynomial.eval q.1 p) := (hET.symm ▸ hqT).2
      rw [hq2] at hqE
      by_contra hlt
      rw [signPred_of_neg (not_le.mp hlt)] at hqE
      exact hqE rfl

private lemma exists_countable_polyErrorSets_approx (d k : ℕ) :
    ∃ 𝒞₀ : Set (Set ((Fin d → ℝ) × ℝ)),
      𝒞₀ ⊆ polyErrorSets d k ∧
      𝒞₀.Countable ∧
      ∀ f ∈ indicatorClass (polyErrorSets d k),
        ∃ u : ℕ → ((Fin d → ℝ) × ℝ) → ℝ,
          (∀ m, u m ∈ indicatorClass 𝒞₀) ∧
          ∀ q, Tendsto (fun m ↦ u m q) atTop (𝓝 (f q)) := by
  classical
  let _ : Countable (MvPolynomial (Fin d) ℚ) :=
    Function.Injective.countable
      (f := fun r : MvPolynomial (Fin d) ℚ ↦ (r : AddMonoidAlgebra ℚ (Fin d →₀ ℕ)))
      (fun _ _ h ↦ h)
  let ratPoly : MvPolynomial (Fin d) ℚ → Set ((Fin d → ℝ) × ℝ) := fun r ↦
    {q : (Fin d → ℝ) × ℝ | q.2 ≠ signPred (MvPolynomial.eval q.1 (r.map (algebraMap ℚ ℝ)))}
  let 𝒞₀ : Set (Set ((Fin d → ℝ) × ℝ)) :=
    ratPoly '' {r : MvPolynomial (Fin d) ℚ | r.totalDegree ≤ k}
  have hsub : 𝒞₀ ⊆ polyErrorSets d k := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_polyErrorSets_iff.mpr ⟨r.map (algebraMap ℚ ℝ), ?_, rfl⟩
    rw [MvPolynomial.as_sum r, map_sum]
    refine Submodule.sum_mem (polyDegLE d k) fun α hα ↦ mem_polyDegLE_iff.mpr ?_
    rw [MvPolynomial.map_monomial]
    exact (MvPolynomial.totalDegree_monomial_le α _).trans
      ((MvPolynomial.le_totalDegree hα).trans hr)
  have hcount : 𝒞₀.Countable := (Set.to_countable _).image ratPoly
  refine ⟨𝒞₀, hsub, hcount, ?_⟩
  rintro _ ⟨_, hE_mem, rfl⟩
  obtain ⟨p, hp_deg, rfl⟩ := mem_polyErrorSets_iff.mp hE_mem
  have hp_le : p.totalDegree ≤ k := mem_polyDegLE_iff.mp hp_deg
  let supp : Finset (Fin d →₀ ℕ) := insert 0 p.support
  have hrat0 : ∀ m : ℕ, ∃ q₀ : ℚ,
      p.coeff 0 + 1 / (2 * ((m : ℝ) + 1)) < (q₀ : ℝ) ∧
        (q₀ : ℝ) < p.coeff 0 + 1 / ((m : ℝ) + 1) := fun m ↦
    exists_rat_btwn (by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h12 : (1 : ℝ) / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) := by
        gcongr; linarith
      linarith)
  have hratα : ∀ m : ℕ, ∀ α : Fin d →₀ ℕ, ∃ qα : ℚ,
      p.coeff α - 1 / (((m : ℝ) + 1) ^ 2 * ((p.support.card : ℝ) + 1)) < (qα : ℝ) ∧
        (qα : ℝ) < p.coeff α + 1 / (((m : ℝ) + 1) ^ 2 * ((p.support.card : ℝ) + 1)) :=
    fun m α ↦ exists_rat_btwn (by
      have hpos : (0 : ℝ) < 1 / (((m : ℝ) + 1) ^ 2 * ((p.support.card : ℝ) + 1)) := by positivity
      linarith)
  let rSeq : ℕ → MvPolynomial (Fin d) ℚ := fun m ↦
    ∑ α ∈ supp, MvPolynomial.monomial α (if α = 0 then (hrat0 m).choose else (hratα m α).choose)
  have hrSeq_deg : ∀ m, (rSeq m).totalDegree ≤ k := fun m ↦ by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    refine Submodule.sum_mem (MvPolynomial.restrictTotalDegree (Fin d) ℚ k) fun α hα ↦ ?_
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_monomial_le α _).trans ?_
    rcases Finset.mem_insert.mp hα with rfl | hα_p
    · simp
    · exact (MvPolynomial.le_totalDegree hα_p).trans hp_le
  refine ⟨fun m ↦ (ratPoly (rSeq m)).indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ),
    fun m ↦ indicator_mem_indicatorClass ⟨rSeq m, hrSeq_deg m, rfl⟩, fun q ↦ ?_⟩
  rcases q with ⟨x, y⟩
  let M : ℝ := ∑ α ∈ p.support.erase 0, |∏ j : Fin d, x j ^ (α j)|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have heval_diff : ∀ m : ℕ,
      MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) - MvPolynomial.eval x p =
        (((hrat0 m).choose : ℝ) - p.coeff 0) +
          ∑ α ∈ p.support.erase 0,
            ((((hratα m α).choose : ℝ) - p.coeff α) * ∏ j : Fin d, x j ^ (α j)) := fun m ↦ by
    have hr_eval : MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) =
        ∑ α ∈ supp, ((if α = 0 then ((hrat0 m).choose : ℝ) else ((hratα m α).choose : ℝ)) *
          ∏ j : Fin d, x j ^ (α j)) := by
      simp only [rSeq, map_sum, MvPolynomial.map_monomial, eq_ratCast]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
      split_ifs <;> simp
    have hp_eval : MvPolynomial.eval x p =
        ∑ α ∈ supp, (p.coeff α * ∏ j : Fin d, x j ^ (α j)) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_subset (Finset.subset_insert 0 p.support) fun α _ hα ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
    rw [hr_eval, hp_eval, ← Finset.sum_sub_distrib]
    have h0_mem : (0 : Fin d →₀ ℕ) ∈ supp := Finset.mem_insert_self 0 p.support
    rw [← Finset.add_sum_erase supp _ h0_mem]
    have herase : supp.erase 0 = p.support.erase 0 := by
      ext α; simp only [supp, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1.resolve_left h0⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inr h1⟩⟩
    rw [herase]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα0), sub_mul]
  have hdiff_bounds : ∀ m : ℕ,
      1 / (2 * ((m : ℝ) + 1)) - M / ((m : ℝ) + 1) ^ 2 <
          MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) - MvPolynomial.eval x p ∧
        MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) - MvPolynomial.eval x p <
          1 / ((m : ℝ) + 1) + M / ((m : ℝ) + 1) ^ 2 := fun m ↦ by
    rw [heval_diff m]
    have h0b := (hrat0 m).choose_spec
    have htail_abs :
        |∑ α ∈ p.support.erase 0,
            ((((hratα m α).choose : ℝ) - p.coeff α) * ∏ j : Fin d, x j ^ (α j))| ≤
          M / ((m : ℝ) + 1) ^ 2 := by
      calc |∑ α ∈ p.support.erase 0, _|
          ≤ ∑ α ∈ p.support.erase 0,
              |(((hratα m α).choose : ℝ) - p.coeff α) * ∏ j : Fin d, x j ^ (α j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ p.support.erase 0,
              (1 / (((m : ℝ) + 1) ^ 2 * ((p.support.card : ℝ) + 1))) *
                |∏ j : Fin d, x j ^ (α j)| := by
              refine Finset.sum_le_sum fun α _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hαb := (hratα m α).choose_spec
              exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le
        _ = (1 / (((m : ℝ) + 1) ^ 2 * ((p.support.card : ℝ) + 1))) * M := by
              rw [← Finset.mul_sum]
        _ ≤ (1 / ((m : ℝ) + 1) ^ 2) * M := by
              refine mul_le_mul_of_nonneg_right ?_ hM_nn
              refine one_div_le_one_div_of_le (by positivity) ?_
              have h1 : (1 : ℝ) ≤ (p.support.card : ℝ) + 1 := by
                linarith [Nat.cast_nonneg (α := ℝ) p.support.card]
              nlinarith [sq_nonneg ((m : ℝ) + 1)]
        _ = M / ((m : ℝ) + 1) ^ 2 := by ring
    have htail := abs_le.mp htail_abs
    constructor <;> linarith
  have hsign_ev : ∀ᶠ m in atTop,
      signPred (MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ))) =
        signPred (MvPolynomial.eval x p) := by
    rcases lt_trichotomy (MvPolynomial.eval x p) 0 with hlt | heq0 | hgt
    · obtain ⟨N, hN⟩ := exists_nat_gt ((1 + M) / (-MvPolynomial.eval x p))
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hlt_m : (1 + M) / (-MvPolynomial.eval x p) < (m : ℝ) + 1 := by
        have : (N : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hneg_eval : MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) < 0 := by
        have hup := (hdiff_bounds m).2
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiv : 1 / ((m : ℝ) + 1) + M / ((m : ℝ) + 1) ^ 2 ≤ (1 + M) / ((m : ℝ) + 1) := by
          have : M / ((m : ℝ) + 1) ^ 2 ≤ M / ((m : ℝ) + 1) := by
            exact div_le_div_of_nonneg_left hM_nn hm_pos (by nlinarith)
          linarith [add_div (1 : ℝ) M ((m : ℝ) + 1)]
        have hlt_eps : (1 + M) / ((m : ℝ) + 1) < -MvPolynomial.eval x p := by
          rw [div_lt_iff₀ hm_pos]
          rw [div_lt_iff₀ (neg_pos.mpr hlt)] at hlt_m
          linarith
        linarith
      rw [signPred_of_neg hlt, signPred_of_neg hneg_eval]
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hgt_m : 2 * M < (m : ℝ) + 1 := by
        have : (N : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hpos_eval : 0 ≤ MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) := by
        have hlo := (hdiff_bounds m).1
        have hpos_diff : 0 < 1 / (2 * ((m : ℝ) + 1)) - M / ((m : ℝ) + 1) ^ 2 := by
          have heq_f : 1 / (2 * ((m : ℝ) + 1)) - M / ((m : ℝ) + 1) ^ 2 =
              (((m : ℝ) + 1) - 2 * M) / (2 * ((m : ℝ) + 1) ^ 2) := by
            field_simp
          rw [heq_f]
          exact div_pos (by linarith) (by positivity)
        linarith
      rw [heq0, signPred_of_nonneg le_rfl, signPred_of_nonneg hpos_eval]
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hgt_m : 2 * M < (m : ℝ) + 1 := by
        have : (N : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hpos_eval : 0 ≤ MvPolynomial.eval x ((rSeq m).map (algebraMap ℚ ℝ)) := by
        have hlo := (hdiff_bounds m).1
        have hpos_diff : 0 < 1 / (2 * ((m : ℝ) + 1)) - M / ((m : ℝ) + 1) ^ 2 := by
          have heq_f : 1 / (2 * ((m : ℝ) + 1)) - M / ((m : ℝ) + 1) ^ 2 =
              (((m : ℝ) + 1) - 2 * M) / (2 * ((m : ℝ) + 1) ^ 2) := by
            field_simp
          rw [heq_f]
          exact div_pos (by linarith) (by positivity)
        linarith
      rw [signPred_of_nonneg hgt.le, signPred_of_nonneg hpos_eval]
  refine tendsto_const_nhds.congr' (hsign_ev.mono fun m hm ↦ ?_)
  dsimp only [ratPoly]
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, hm, Pi.one_apply]

/-- `indicatorClass (polyErrorSets d k)` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_indicatorClass_polyErrorSets (d k : ℕ) :
    HasCountablePointwiseDense (indicatorClass (polyErrorSets d k)) := by
  obtain ⟨𝒞₀, hsub, hcount, happrox⟩ := exists_countable_polyErrorSets_approx d k
  exact ⟨indicatorClass 𝒞₀, indicatorClass_mono hsub, hcount.indicatorClass, happrox⟩

/-- Expected uniform discrepancy bound over `indicatorClass (polyErrorSets d k)` for `0 < n`. -/
theorem integral_empiricalSupDiscrepancy_polyErrorSets_le {d k n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] :
    ∫ S : Fin n → (Fin d → ℝ) × ℝ,
        empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S
          ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      2 * √(2 * (((k + d).choose d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) := by
  obtain ⟨𝒞₀, hsub, hcount, happrox⟩ := exists_countable_polyErrorSets_approx d k
  have heq : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦
        empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S) =
      fun S : Fin n → (Fin d → ℝ) × ℝ ↦
        empiricalSupDiscrepancy D (indicatorClass 𝒞₀) S := funext fun S ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense D (indicatorClass_mono hsub)
      (fun _ hf ↦ measurable_of_mem_indicatorClass
        (fun _ h ↦ measurableSet_of_mem_polyErrorSets h) hf)
      (fun _ hf z ↦ abs_le_one_of_mem_indicatorClass hf z) happrox S
  rw [heq]
  have hvc₀ : HasVCDimLe 𝒞₀ ((k + d).choose d) := (hasVCDimLe_polyErrorSets d k).mono_left hsub
  exact hvc₀.integral_empiricalSupDiscrepancy_indicatorClass_fin_le D hn hcount
    (fun _ h ↦ measurableSet_of_mem_polyErrorSets (hsub h))

end PolynomialVC

end Papers.arxiv_2303_04859
