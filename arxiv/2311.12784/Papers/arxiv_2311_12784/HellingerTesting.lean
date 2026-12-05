module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Hellinger Distance, Scaling Monotonicity, and Sample-Complexity Testing Bounds

This module develops density, scaling-monotonicity, and product-tensorization bounds for the
canonical squared Hellinger distance `InformationTheory.sqHellingerDist` (from
`PaperLib.InformationTheory.FisherInformation.Score.Basic`) for `arXiv:2311.12784`:

* `\label{fact:hellinger}` (`arXiv-main.tex:297-302`): Hellinger tensorization for i.i.d. product
  measures and impossibility of distinguishing distributions with
  `log (1 - InformationTheory.sqHellingerDist p q) ≥ (1 / (2 * n)) * log (4 * δ)` at failure
  probability `δ` using `n` samples, formalized for both general randomized Markov-kernel tests
  and measurable decision sets.
* `\label{lem:hellinger-monotonic}` (`arXiv-main.tex:926-930`): monotonicity of the extended
  squared Hellinger distance when downscaling a finite measure of total mass `≥ 1` to a
  probability measure.

## Main declarations

* `Papers.arxiv_2311_12784.sqHellingerDist_eq_half_hellingerSq`,
  `Papers.arxiv_2311_12784.sqHellingerDist_eq_one_sub_hellingerAffinity`,
  `Papers.arxiv_2311_12784.one_sub_sqHellingerDist_eq_hellingerAffinity`,
  `Papers.arxiv_2311_12784.sqHellingerDist_withDensity`: bridges between
  `InformationTheory.sqHellingerDist`, `InformationTheory.hellingerSq`, and
  `InformationTheory.hellingerAffinity`, plus density representations.
* `Papers.arxiv_2311_12784.sqHellingerDist_smul_le`: scaling monotonicity
  `\label{lem:hellinger-monotonic}`.
* `Papers.arxiv_2311_12784.hellingerAffinity_pi`,
  `Papers.arxiv_2311_12784.hellingerAffinity_pi_const`,
  `Papers.arxiv_2311_12784.one_sub_sqHellingerDist_pi_const`,
  `Papers.arxiv_2311_12784.probTvDist_pi_le_of_hellinger_log`: product tensorization and total
  variation upper bound.
* `Papers.arxiv_2311_12784.indistinguishable_of_hellinger_log`,
  `Papers.arxiv_2311_12784.indistinguishable_of_hellinger_log_set`: sample-complexity
  indistinguishability `\label{fact:hellinger}`.
* `Papers.arxiv_2311_12784.exists_bernoulliMeasure_hellinger_log_witness`: non-vacuity witness
  on `Bool`.

## Source correspondence

* `arXiv-main.tex`:
  `\label{fact:hellinger}` (`L297-302`), `\label{lem:hellinger-monotonic}` (`L926-930`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_12784

/-! ### Squared Hellinger distance bridges and density formulas -/

section SqHellingerDistBridges

variable {X : Type*} [MeasurableSpace X]

/-- Bridge relating `InformationTheory.sqHellingerDist` to
`(1 / 2) * InformationTheory.hellingerSq`. -/
theorem sqHellingerDist_eq_half_hellingerSq (p q : Measure X) :
    InformationTheory.sqHellingerDist p q = (1 / 2 : ℝ) * InformationTheory.hellingerSq p q := by
  rw [InformationTheory.sqHellingerDist_def, InformationTheory.hellingerSq_def]

private lemma sqHellingerDist_eq_add_sub (p q : Measure X)
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    InformationTheory.sqHellingerDist p q =
      (1 / 2 : ℝ) *
        (p.real univ + q.real univ - 2 * InformationTheory.hellingerAffinity p q) := by
  rw [sqHellingerDist_eq_half_hellingerSq,
    InformationTheory.hellingerSq_eq_add_sub_two_mul_hellingerAffinity p q]

/-- For probability measures `p` and `q`, `sqHellingerDist p q = 1 - hellingerAffinity p q`. -/
theorem sqHellingerDist_eq_one_sub_hellingerAffinity (p q : Measure X)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    InformationTheory.sqHellingerDist p q = 1 - InformationTheory.hellingerAffinity p q := by
  rw [sqHellingerDist_eq_half_hellingerSq,
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity p q]
  ring

/-- For probability measures `p` and `q`, `1 - sqHellingerDist p q = hellingerAffinity p q`. -/
theorem one_sub_sqHellingerDist_eq_hellingerAffinity (p q : Measure X)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    1 - InformationTheory.sqHellingerDist p q = InformationTheory.hellingerAffinity p q := by
  rw [sqHellingerDist_eq_one_sub_hellingerAffinity p q]; ring

/-- A density `ENNReal.ofReal (f x)` with `0 ≤ f` a.e. and `Integrable f p` produces a finite
measure `p.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem isFiniteMeasure_withDensity_ofReal (p : Measure X) {f : X → ℝ}
    (hf0 : ∀ᵐ x ∂p, 0 ≤ f x) (hf_int : Integrable f p) :
    IsFiniteMeasure (p.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂p = ENNReal.ofReal (∫ x, f x ∂p) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int hf0).symm
  rw [hlt]
  exact ENNReal.ofReal_lt_top

/-- Hellinger affinity between a finite measure `p` and
`p.withDensity (fun x ↦ ENNReal.ofReal (f x))` equals `∫ x, √(f x) ∂p`. -/
theorem hellingerAffinity_withDensity (p : Measure X) [IsFiniteMeasure p] {f : X → ℝ}
    (hf : AEMeasurable f p) (hf0 : ∀ᵐ x ∂p, 0 ≤ f x) (hf_int : Integrable f p) :
    InformationTheory.hellingerAffinity p (p.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x, √(f x) ∂p := by
  have hfin : IsFiniteMeasure (p.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal p hf0 hf_int
  have hpp : p ≪ p := Measure.AbsolutelyContinuous.rfl
  have hqp : p.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪ p :=
    withDensity_absolutelyContinuous p _
  rw [InformationTheory.hellingerAffinity_eq_integral_of_ac hpp hqp]
  refine integral_congr_ae ?_
  filter_upwards [p.rnDeriv_self, Measure.rnDeriv_withDensity₀ p hf.ennreal_ofReal, hf0]
    with x hx1 hx2 hx0
  rw [hx1, ENNReal.toReal_one, one_mul, hx2, ENNReal.toReal_ofReal hx0]

/-- Squared Hellinger distance between a finite measure `p` and
`p.withDensity (fun x ↦ ENNReal.ofReal (f x))` equals `(1 / 2) * ∫ x, (1 - √(f x)) ^ 2 ∂p`. -/
theorem sqHellingerDist_withDensity (p : Measure X) [IsFiniteMeasure p] {f : X → ℝ}
    (hf : AEMeasurable f p) (hf0 : ∀ᵐ x ∂p, 0 ≤ f x) (hf_int : Integrable f p) :
    InformationTheory.sqHellingerDist p (p.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      (1 / 2 : ℝ) * ∫ x, (1 - √(f x)) ^ 2 ∂p := by
  have hfin : IsFiniteMeasure (p.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal p hf0 hf_int
  have hpp : p ≪ p := Measure.AbsolutelyContinuous.rfl
  have hqp : p.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪ p :=
    withDensity_absolutelyContinuous p _
  rw [InformationTheory.sqHellingerDist_eq_integral_of_ac hpp hqp]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [p.rnDeriv_self, Measure.rnDeriv_withDensity₀ p hf.ennreal_ofReal, hf0]
    with x hx1 hx2 hx0
  rw [hx1, ENNReal.toReal_one, Real.sqrt_one, hx2, ENNReal.toReal_ofReal hx0]

end SqHellingerDistBridges

/-! ### Scaling monotonicity (`lem:hellinger-monotonic`) -/

section ScalingMonotonicity

variable {X : Type*} [MeasurableSpace X]

/-- Rescaling a nonzero finite measure `q` by `(q.real Set.univ)⁻¹` yields a probability
measure. -/
theorem isProbabilityMeasure_smul_inv_real_univ (q : Measure X) [IsFiniteMeasure q]
    (hq : 0 < q.real univ) :
    IsProbabilityMeasure (ENNReal.ofReal (q.real univ)⁻¹ • q) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top q univ),
    ← measureReal_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le),
    inv_mul_cancel₀ hq.ne', ENNReal.ofReal_one]

/-- Scaling the right measure by `ENNReal.ofReal c` scales `hellingerAffinity` by `√c`. -/
theorem hellingerAffinity_smul_right (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q]
    {c : ℝ} (hc : 0 ≤ c) :
    InformationTheory.hellingerAffinity p (ENNReal.ofReal c • q) =
      √c * InformationTheory.hellingerAffinity p q := by
  set ξ := p + q
  have hpξ : p ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right q
  have hqξ : q ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' p
  have hcqξ : ENNReal.ofReal c • q ≪ ξ := Measure.smul_absolutelyContinuous.trans hqξ
  have hcfin : IsFiniteMeasure (ENNReal.ofReal c • q) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top q univ)⟩
  rw [InformationTheory.hellingerAffinity_eq_integral_of_ac hpξ hcqξ,
    InformationTheory.hellingerAffinity_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top q ξ ENNReal.ofReal_ne_top] with x hx
  have htoReal : ((ENNReal.ofReal c • q).rnDeriv ξ x).toReal = c * (q.rnDeriv ξ x).toReal := by
    rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  rw [htoReal]
  calc √((p.rnDeriv ξ x).toReal * (c * (q.rnDeriv ξ x).toReal))
      = √(c * ((p.rnDeriv ξ x).toReal * (q.rnDeriv ξ x).toReal)) := by ring_nf
    _ = √c * √((p.rnDeriv ξ x).toReal * (q.rnDeriv ξ x).toReal) := Real.sqrt_mul hc _

/-- Scaling the left measure by `ENNReal.ofReal c` scales `hellingerAffinity` by `√c`. -/
theorem hellingerAffinity_smul_left (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q]
    {c : ℝ} (hc : 0 ≤ c) :
    InformationTheory.hellingerAffinity (ENNReal.ofReal c • p) q =
      √c * InformationTheory.hellingerAffinity p q := by
  rw [InformationTheory.hellingerAffinity_comm, hellingerAffinity_smul_right q p hc,
    InformationTheory.hellingerAffinity_comm]

/-- **Scaling monotonicity of extended squared Hellinger distance** (`lem:hellinger-monotonic`):
if `p` is a probability measure and `q` is a finite measure with `1 ≤ q.real Set.univ`, then
normalizing `q` to a probability measure does not increase `InformationTheory.sqHellingerDist p q`.
-/
theorem sqHellingerDist_smul_le (p q : Measure X) [IsProbabilityMeasure p] [IsFiniteMeasure q]
    (hq : 1 ≤ q.real univ) :
    InformationTheory.sqHellingerDist p (ENNReal.ofReal (q.real univ)⁻¹ • q) ≤
      InformationTheory.sqHellingerDist p q := by
  set b : ℝ := (q.real univ)⁻¹
  set q₀ : Measure X := ENNReal.ofReal b • q
  have hqpos : 0 < q.real univ := lt_of_lt_of_le zero_lt_one hq
  have hbpos : 0 < b := inv_pos.mpr hqpos
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ hq
  have hq₀ : IsProbabilityMeasure q₀ := isProbabilityMeasure_smul_inv_real_univ q hqpos
  have haff_eq : InformationTheory.hellingerAffinity p q₀ =
      √b * InformationTheory.hellingerAffinity p q :=
    hellingerAffinity_smul_right p q hbpos.le
  have haff_le : InformationTheory.hellingerAffinity p q ≤ (√b)⁻¹ := by
    have hsqrt_pos : 0 < √b := Real.sqrt_pos.mpr hbpos
    calc InformationTheory.hellingerAffinity p q
        = (√b)⁻¹ * (√b * InformationTheory.hellingerAffinity p q) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      _ ≤ (√b)⁻¹ * 1 := by
          gcongr
          rw [← haff_eq]
          exact InformationTheory.hellingerAffinity_le_one p q₀
      _ = (√b)⁻¹ := mul_one _
  have hsqrt_le : √b ≤ 1 := Real.sqrt_le_one.mpr hb1
  have hmul_le : (1 - √b) * InformationTheory.hellingerAffinity p q ≤ (1 - √b) * (√b)⁻¹ :=
    mul_le_mul_of_nonneg_left haff_le (sub_nonneg.mpr hsqrt_le)
  have hmul_eq : (1 - √b) * (√b)⁻¹ = (√b)⁻¹ - 1 := by
    rw [sub_mul, one_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hbpos).ne']
  have hq_univ_eq : q.real univ = ((√b)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hbpos.le, inv_inv]
  have hdiff :
      InformationTheory.sqHellingerDist p q - InformationTheory.sqHellingerDist p q₀ =
        (1 / 2 : ℝ) *
          (q.real univ - 1 - 2 * (1 - √b) * InformationTheory.hellingerAffinity p q) := by
    rw [sqHellingerDist_eq_add_sub p q, probReal_univ,
      sqHellingerDist_eq_one_sub_hellingerAffinity p q₀, haff_eq]
    ring
  have hnonneg : 0 ≤ ((√b)⁻¹ - 1) ^ 2 := sq_nonneg _
  have hbound : 0 ≤ q.real univ - 1 - 2 * (1 - √b) * InformationTheory.hellingerAffinity p q := by
    rw [hq_univ_eq]
    nlinarith [hmul_le, hmul_eq]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hbound]

end ScalingMonotonicity

/-! ### Product tensorization and indistinguishability (`fact:hellinger`) -/

section ProductTensorization

private lemma ehellingerAffinity_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (e : X ≃ᵐ Y) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.ehellingerAffinity (μ.map e) (ν.map e) =
      InformationTheory.ehellingerAffinity μ ν := by
  rw [InformationTheory.ehellingerAffinity_def, InformationTheory.ehellingerAffinity_def]
  apply le_antisymm
  · have hback := InformationTheory.hellingerIntegral_le_map
      (μ := μ.map e) (ν := ν.map e) (g := e.symm) (α := 1 / 2)
      (by norm_num) (by norm_num) e.symm.measurable
    simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using hback
  · exact InformationTheory.hellingerIntegral_le_map (μ := μ) (ν := ν) (g := e) (α := 1 / 2)
      (by norm_num) (by norm_num) e.measurable

/-- Hellinger affinity of finite measures is invariant under measurable equivalences. -/
theorem hellingerAffinity_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (e : X ≃ᵐ Y) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.hellingerAffinity (μ.map e) (ν.map e) =
      InformationTheory.hellingerAffinity μ ν := by
  have h := ehellingerAffinity_map_measurableEquiv e μ ν
  rw [InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (InformationTheory.hellingerAffinity_nonneg _ _)
    (InformationTheory.hellingerAffinity_nonneg _ _)).mp h

/-- Multiplicativity of `hellingerAffinity` on finite product measures. -/
theorem hellingerAffinity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    InformationTheory.hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      InformationTheory.hellingerAffinity μ₁ ν₁ * InformationTheory.hellingerAffinity μ₂ ν₂ := by
  have he : InformationTheory.ehellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      InformationTheory.ehellingerAffinity μ₁ ν₁ *
        InformationTheory.ehellingerAffinity μ₂ ν₂ := by
    simpa only [InformationTheory.ehellingerAffinity_def] using
      InformationTheory.hellingerIntegral_prod_of_le_one (μ₁ := μ₁) (ν₁ := ν₁)
        (μ₂ := μ₂) (ν₂ := ν₂) (α := 1 / 2) (by norm_num) (by norm_num)
  rw [InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ← ENNReal.ofReal_mul (InformationTheory.hellingerAffinity_nonneg μ₁ ν₁)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (InformationTheory.hellingerAffinity_nonneg _ _)
    (mul_nonneg (InformationTheory.hellingerAffinity_nonneg _ _)
      (InformationTheory.hellingerAffinity_nonneg _ _))).mp he

/-- Multiplicativity of `hellingerAffinity` for finite product measures on `Fin n → X`. -/
theorem hellingerAffinity_pi {X : Type*} [MeasurableSpace X] :
    ∀ {n : ℕ} (p q : Fin n → Measure X) [∀ i, IsFiniteMeasure (p i)]
      [∀ i, IsFiniteMeasure (q i)],
      InformationTheory.hellingerAffinity (Measure.pi p) (Measure.pi q) =
        ∏ i : Fin n, InformationTheory.hellingerAffinity (p i) (q i)
  | 0, p, q, _, _ => by
    have hpi : Measure.pi p = Measure.pi q := by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp [Finset.univ_eq_empty]
    rw [hpi, InformationTheory.hellingerAffinity_self, measureReal_def, Measure.pi_univ]
    simp
  | n + 1, p, q, _, _ => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp := measurePreserving_piFinSuccAbove p 0
    have hmq := measurePreserving_piFinSuccAbove q 0
    simp only [Fin.succAbove_zero] at hmp hmq
    calc InformationTheory.hellingerAffinity (Measure.pi p) (Measure.pi q)
        = InformationTheory.hellingerAffinity ((Measure.pi p).map e) ((Measure.pi q).map e) :=
          (hellingerAffinity_map_measurableEquiv e (Measure.pi p) (Measure.pi q)).symm
      _ = InformationTheory.hellingerAffinity ((p 0).prod (Measure.pi fun j : Fin n ↦ p j.succ))
            ((q 0).prod (Measure.pi fun j : Fin n ↦ q j.succ)) := by
          rw [hmp.map_eq, hmq.map_eq]
      _ = InformationTheory.hellingerAffinity (p 0) (q 0) *
            InformationTheory.hellingerAffinity
              (Measure.pi fun j : Fin n ↦ p j.succ) (Measure.pi fun j : Fin n ↦ q j.succ) :=
          hellingerAffinity_prod (p 0) (q 0)
            (Measure.pi fun j : Fin n ↦ p j.succ) (Measure.pi fun j : Fin n ↦ q j.succ)
      _ = InformationTheory.hellingerAffinity (p 0) (q 0) *
            ∏ j : Fin n, InformationTheory.hellingerAffinity (p j.succ) (q j.succ) := by
          rw [hellingerAffinity_pi (fun j : Fin n ↦ p j.succ) (fun j : Fin n ↦ q j.succ)]
      _ = ∏ i : Fin (n + 1), InformationTheory.hellingerAffinity (p i) (q i) :=
          (Fin.prod_univ_succ fun i ↦ InformationTheory.hellingerAffinity (p i) (q i)).symm

/-- Tensorization of `hellingerAffinity` for `n` i.i.d. samples on a general measurable space. -/
theorem hellingerAffinity_pi_const {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q] (n : ℕ) :
    InformationTheory.hellingerAffinity (Measure.pi fun _ : Fin n ↦ p)
        (Measure.pi fun _ : Fin n ↦ q) =
      InformationTheory.hellingerAffinity p q ^ n := by
  rw [hellingerAffinity_pi]
  simp

/-- Tensorization of `1 - InformationTheory.sqHellingerDist` for `n` i.i.d. samples of
probability measures. -/
theorem one_sub_sqHellingerDist_pi_const {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q] (n : ℕ) :
    1 - InformationTheory.sqHellingerDist (Measure.pi fun _ : Fin n ↦ p)
        (Measure.pi fun _ : Fin n ↦ q) =
      (1 - InformationTheory.sqHellingerDist p q) ^ n := by
  rw [one_sub_sqHellingerDist_eq_hellingerAffinity, hellingerAffinity_pi_const,
    one_sub_sqHellingerDist_eq_hellingerAffinity]

/-- Data processing for normalized total-variation distance `probTvDist` along a Markov kernel. -/
theorem probTvDist_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] {μ μ' : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = μ' univ) :
    ProbabilityTheory.probTvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ ProbabilityTheory.probTvDist μ μ' := by
  rw [ProbabilityTheory.probTvDist_def, ProbabilityTheory.probTvDist_def]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.tvDist_comp_le κ h) (by norm_num)

/-- Total-variation upper bound on `n`-sample i.i.d. product measures under the logarithmic
Hellinger closeness condition
`log (1 - InformationTheory.sqHellingerDist p q) ≥ (1 / (2 * n)) * log (4 * δ)`. -/
theorem probTvDist_pi_le_of_hellinger_log {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q)) :
    ProbabilityTheory.probTvDist (Measure.pi fun _ : Fin n ↦ p)
        (Measure.pi fun _ : Fin n ↦ q) ≤ Real.sqrt (1 - 4 * δ) ∧
      ProbabilityTheory.probTvDist (Measure.pi fun _ : Fin n ↦ p)
        (Measure.pi fun _ : Fin n ↦ q) < 1 - 2 * δ := by
  set P : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ p
  set Q : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlog_mul : Real.log (4 * δ) ≤
      (2 * (n : ℝ)) * Real.log (1 - InformationTheory.sqHellingerDist p q) := by
    have hmul := mul_le_mul_of_nonneg_left hlog h2n_pos.le
    rwa [← mul_assoc, mul_one_div_cancel h2n_pos.ne', one_mul] at hmul
  have hpow_le : 4 * δ ≤ (1 - InformationTheory.sqHellingerDist p q) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (by positivity) (pow_pos hpos (2 * n)), Real.log_pow]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hlog_mul
  have haff_sq : InformationTheory.hellingerAffinity P Q ^ 2 =
      (1 - InformationTheory.sqHellingerDist p q) ^ (2 * n) := by
    rw [hellingerAffinity_pi_const, ← one_sub_sqHellingerDist_eq_hellingerAffinity p q,
      ← pow_mul, mul_comm n 2]
  have htv_sq : ProbabilityTheory.probTvDist P Q ^ 2 ≤ 1 - 4 * δ := by
    have hlc := InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity P Q
    rw [ProbabilityTheory.probTvDist_def]
    have hsq : ((1 / 2 : ℝ) * MeasureTheory.tvDist P Q) ^ 2 ≤
        1 - InformationTheory.hellingerAffinity P Q ^ 2 := by
      linarith
    linarith [haff_sq, hpow_le]
  have hle_sqrt : ProbabilityTheory.probTvDist P Q ≤ Real.sqrt (1 - 4 * δ) := by
    calc ProbabilityTheory.probTvDist P Q
        = Real.sqrt (ProbabilityTheory.probTvDist P Q ^ 2) :=
          (Real.sqrt_sq (ProbabilityTheory.probTvDist_nonneg P Q)).symm
      _ ≤ Real.sqrt (1 - 4 * δ) := Real.sqrt_le_sqrt htv_sq
  have hlt_sqrt : Real.sqrt (1 - 4 * δ) < 1 - 2 * δ := by
    refine Real.sqrt_lt' (by linarith) |>.mpr ?_
    nlinarith [sq_pos_of_pos hδ0]
  exact ⟨hle_sqrt, lt_of_le_of_lt hle_sqrt hlt_sqrt⟩

/-- Quantitative sum-of-errors lower bound for any Markov kernel `κ : Kernel (Fin n → X) Y` and
measurable acceptance event `B : Set Y`. -/
theorem two_mul_lt_bind_compl_add_of_hellinger_log {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q))
    (κ : Kernel (Fin n → X) Y) [IsMarkovKernel κ] {B : Set Y} (hB : MeasurableSet B) :
    2 * δ <
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real Bᶜ +
        (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real B := by
  set P : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ p
  set Q : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ q
  have htv_lt : ProbabilityTheory.probTvDist P Q < 1 - 2 * δ :=
    (probTvDist_pi_le_of_hellinger_log p q hn hδ0 hδ1 hpos hlog).2
  have hcomp :
      ProbabilityTheory.probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) ≤ ProbabilityTheory.probTvDist P Q :=
    probTvDist_comp_le κ (by simp)
  have habs : |(κ ∘ₘ P).real B - (κ ∘ₘ Q).real B| ≤
      ProbabilityTheory.probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) :=
    ProbabilityTheory.abs_measureReal_sub_le_probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) hB
  have hsub_lt : (κ ∘ₘ P).real B - (κ ∘ₘ Q).real B < 1 - 2 * δ :=
    lt_of_le_of_lt ((le_abs_self _).trans (habs.trans hcomp)) htv_lt
  rw [probReal_compl_eq_one_sub hB]
  linarith

/-- **Hellinger indistinguishability (`fact:hellinger`, kernel-event form)**: no Markov kernel
`κ : Kernel (Fin n → X) Y` and measurable acceptance region `B : Set Y` can achieve error `≤ δ`
under both `p^n` and `q^n`. -/
theorem indistinguishable_of_hellinger_log_kernel_event {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q))
    (κ : Kernel (Fin n → X) Y) [IsMarkovKernel κ] {B : Set Y} (hB : MeasurableSet B) :
    ¬ ((κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real Bᶜ ≤ δ ∧
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real B ≤ δ) := by
  have hlt := two_mul_lt_bind_compl_add_of_hellinger_log p q hn hδ0 hδ1 hpos hlog κ hB
  rintro ⟨h1, h2⟩
  linarith

/-- Quantitative sum-of-errors lower bound for any Markov-kernel test `κ` between `n`-sample
i.i.d. product distributions satisfying the logarithmic Hellinger condition. -/
theorem two_mul_lt_bind_false_add_true_of_hellinger_log {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q))
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ] :
    2 * δ <
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {false} +
        (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {true} := by
  have hcompl_eq : ({true}ᶜ : Set Bool) = {false} := by
    ext b; cases b <;> simp
  simpa [hcompl_eq] using
    two_mul_lt_bind_compl_add_of_hellinger_log p q hn hδ0 hδ1 hpos hlog κ
      (measurableSet_singleton true)

/-- **Hellinger indistinguishability (`fact:hellinger`, Markov-kernel form)**: if
`log (1 - InformationTheory.sqHellingerDist p q) ≥ (1 / (2 * n)) * log (4 * δ)`, then no
randomized test `κ : Kernel (Fin n → X) Bool` can achieve both Type I error
`(κ ∘ₘ P^n).real {false} ≤ δ` and Type II error `(κ ∘ₘ Q^n).real {true} ≤ δ`. -/
theorem indistinguishable_of_hellinger_log {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q))
    (κ : Kernel (Fin n → X) Bool) [IsMarkovKernel κ] :
    ¬ ((κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {false} ≤ δ ∧
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {true} ≤ δ) := by
  have hlt := two_mul_lt_bind_false_add_true_of_hellinger_log p q hn hδ0 hδ1 hpos hlog κ
  rintro ⟨h1, h2⟩
  linarith

/-- Quantitative sum-of-errors lower bound for any measurable decision set `A : Set (Fin n → X)`:
`2 * δ < P^n.real Aᶜ + Q^n.real A`. -/
theorem two_mul_lt_measureReal_compl_add_of_hellinger_log {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q))
    {A : Set (Fin n → X)} (hA : MeasurableSet A) :
    2 * δ <
      (Measure.pi fun _ : Fin n ↦ p).real Aᶜ + (Measure.pi fun _ : Fin n ↦ q).real A := by
  set P : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ p
  set Q : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ q
  have htv_lt : ProbabilityTheory.probTvDist P Q < 1 - 2 * δ :=
    (probTvDist_pi_le_of_hellinger_log p q hn hδ0 hδ1 hpos hlog).2
  have habs : |P.real A - Q.real A| ≤ ProbabilityTheory.probTvDist P Q :=
    ProbabilityTheory.abs_measureReal_sub_le_probTvDist P Q hA
  have hsub_lt : P.real A - Q.real A < 1 - 2 * δ :=
    lt_of_le_of_lt ((le_abs_self _).trans habs) htv_lt
  rw [probReal_compl_eq_one_sub hA]
  linarith

/-- **Hellinger indistinguishability (`fact:hellinger`, measurable-set form)**: if
`log (1 - InformationTheory.sqHellingerDist p q) ≥ (1 / (2 * n)) * log (4 * δ)`, then no
measurable acceptance set `A : Set (Fin n → X)` can distinguish `p` and `q` with failure
probability `≤ δ` from `n` i.i.d. samples. -/
theorem indistinguishable_of_hellinger_log_set {X : Type*} [MeasurableSpace X]
    (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q))
    {A : Set (Fin n → X)} (hA : MeasurableSet A) :
    ¬ ((Measure.pi fun _ : Fin n ↦ p).real Aᶜ ≤ δ ∧
      (Measure.pi fun _ : Fin n ↦ q).real A ≤ δ) := by
  have hlt := two_mul_lt_measureReal_compl_add_of_hellinger_log p q hn hδ0 hδ1 hpos hlog hA
  rintro ⟨h1, h2⟩
  linarith

end ProductTensorization

/-! ### Non-vacuity check on `Bool` -/

section NonVacuity

/-- Closed-form Hellinger affinity for Bernoulli probability measures on `Bool`. -/
theorem hellingerAffinity_bernoulliMeasure (a b : unitInterval) :
    InformationTheory.hellingerAffinity
        (bernoulliMeasure true false a) (bernoulliMeasure true false b) =
      √((a : ℝ) * b) + √((1 - (a : ℝ)) * (1 - b)) := by
  rw [InformationTheory.hellingerAffinity_eq_sum_sqrt, Fintype.sum_bool]
  have htrue (c : unitInterval) : (bernoulliMeasure true false c).real {true} = (c : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem c (measurableSet_singleton true) rfl (by simp)
  have hfalse (c : unitInterval) :
      (bernoulliMeasure true false c).real {false} = 1 - (c : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem c (measurableSet_singleton false) (by simp) rfl
  rw [htrue a, htrue b, hfalse a, hfalse b]

/-- Non-vacuity witness on `Bool`: distinct Bernoulli probability measures satisfying
`0 < 1 - InformationTheory.sqHellingerDist p q` and the logarithmic Hellinger closeness condition at
`n = 1`, `δ = 1 / 8`, hence indistinguishable by every Markov kernel test. -/
theorem exists_bernoulliMeasure_hellinger_log_witness :
    ∃ (p q : Measure Bool) (_ : IsProbabilityMeasure p) (_ : IsProbabilityMeasure q)
      (n : ℕ) (δ : ℝ),
      p ≠ q ∧ 0 < n ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
      0 < InformationTheory.sqHellingerDist p q ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      ∀ (κ : Kernel (Fin n → Bool) Bool) [IsMarkovKernel κ],
        ¬ ((κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {false} ≤ δ ∧
          (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {true} ≤ δ) := by
  let a : unitInterval := ⟨9 / 25, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨16 / 25, by norm_num, by norm_num⟩
  let p : Measure Bool := bernoulliMeasure true false a
  let q : Measure Bool := bernoulliMeasure true false b
  have haff : InformationTheory.hellingerAffinity p q = 24 / 25 := by
    rw [show p = bernoulliMeasure true false a from rfl,
      show q = bernoulliMeasure true false b from rfl, hellingerAffinity_bernoulliMeasure]
    have h1 : (a : ℝ) * b = (12 / 25 : ℝ) ^ 2 := by dsimp [a, b]; norm_num
    have h2 : (1 - (a : ℝ)) * (1 - b) = (12 / 25 : ℝ) ^ 2 := by dsimp [a, b]; norm_num
    rw [h1, h2, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsq : InformationTheory.sqHellingerDist p q = 1 / 25 := by
    rw [sqHellingerDist_eq_one_sub_hellingerAffinity, haff]
    norm_num
  have h1sub : 1 - InformationTheory.sqHellingerDist p q = 24 / 25 := by rw [hsq]; norm_num
  have hne : p ≠ q := by
    intro heq
    have htrue := congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
    rw [show p = bernoulliMeasure true false a from rfl,
      show q = bernoulliMeasure true false b from rfl,
      bernoulliMeasure_real_apply_of_mem_of_notMem a (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem b (measurableSet_singleton true) rfl (by simp)]
      at htrue
    dsimp [a, b] at htrue
    norm_num at htrue
  have hlog : (1 / (2 * ((1 : ℕ) : ℝ))) * Real.log (4 * (1 / 8 : ℝ)) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q) := by
    rw [h1sub]
    have hpow : (4 * (1 / 8 : ℝ)) ≤ (24 / 25 : ℝ) ^ 2 := by norm_num
    have hlog_pow := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlog_pow
    norm_num at hlog_pow ⊢
    linarith
  refine ⟨p, q, inferInstance, inferInstance, 1, 1 / 8, hne, Nat.one_pos, by norm_num,
    by norm_num, by rw [hsq]; norm_num, by rw [h1sub]; norm_num, hlog, ?_⟩
  intro κ _
  exact indistinguishable_of_hellinger_log p q Nat.one_pos (by norm_num) (by norm_num)
    (by rw [h1sub]; norm_num) hlog κ

end NonVacuity

end Papers.arxiv_2311_12784
