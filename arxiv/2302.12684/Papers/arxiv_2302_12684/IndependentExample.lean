module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12684.MainBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Non-Asymptotic Hypothesis Testing for Independent Sequences

Formalization of Section 3, Example 3 (independent non-identically distributed observations,
equations `\eqref{example1}`–`\eqref{Stein11f}` repaired) of Burnashev (2022). Asymptotic i.i.d.
consequences (`\eqref{Stein01}`) and the Gaussian counterexample to the un-shifted lower bound in
`\eqref{Stein11f}` appear in `Papers.arxiv_2302_12684.IndependentAsymptotics`.

## Main declarations

* `Papers.arxiv_2302_12684.pi_rnDeriv_ae`: Product Radon--Nikodym derivative for `Measure.pi`.
* `Papers.arxiv_2302_12684.pi_llr_ae`: Additive log-likelihood ratio decomposition for
  product measures.
* `Papers.arxiv_2302_12684.equivMeasures_pi`: Standing assumption **I** for finite product
  measures `Measure.pi P` and `Measure.pi Q`.
* `Papers.arxiv_2302_12684.klDivergence_pi_eq_sum`: Tensorization of Kullback--Leibler
  divergence `D(∏ P_i ‖ ∏ Q_i) = ∑ i, D(P_i ‖ Q_i)` (`\eqref{SteinPQ1}`).
* `Papers.arxiv_2302_12684.pi_lower_bound_log_minTypeIIError`: Product lower bound
  `-(D(∏ P_i ‖ ∏ Q_i) + 1) / (1 - α) ≤ ln β(α)` (`\eqref{Stein11aa}`).
* `Papers.arxiv_2302_12684.pi_llrStdDev_sq`: Variance decomposition
  `r₁(∏ P_i, ∏ Q_i)^2 = ∑ i, r₁(P_i, Q_i)^2` (`\eqref{Stein11b}`).
* `Papers.arxiv_2302_12684.pi_rate_bounds` and
  `Papers.arxiv_2302_12684.pi_rate_bounds_sharp`: Repaired two-sided non-asymptotic rate bounds
  for independent sequences under the variance-to-divergence condition
  (`\eqref{Stein11c}`–`\eqref{Stein11f}`).

## Source correspondence

* Section 3, Example 3 (–): independent observations with
  varying coordinate distributions (`arXiv:2302.12684v1`).

## Formalization Notes

* Equation `\eqref{Stein11f}` omits the `+ 1` (or `+ h(α)`) numerator shift from `\eqref{Stein11}`
  and `\eqref{Stein11aa}`; `pi_rate_bounds` includes `+ 1` (and `pi_rate_bounds_sharp` retains
  `Real.binEntropy α`), while `Papers.arxiv_2302_12684.IndependentAsymptotics` supplies the
  explicit counterexample `erratum_stein11f_counterexample_forall_ge_one`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_12684

section ProductTensorization

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

private lemma pi_absolutelyContinuous (P Q : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (P i)] [∀ i, SigmaFinite (Q i)] (hPQ : ∀ i, P i ≪ Q i) :
    Measure.pi P ≪ Measure.pi Q :=
  Measure.AbsolutelyContinuous.pi hPQ

/-- The Radon--Nikodym derivative of finite product probability measures factors almost
everywhere as the coordinatewise product of Radon--Nikodym derivatives. -/
theorem pi_rnDeriv_ae (P Q : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hPQ : ∀ i, P i ≪ Q i) :
    (Measure.pi P).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi P]
      fun x ↦ ∏ i, (P i).rnDeriv (Q i) (x i) := by
  let f : ∀ i, X i → ℝ≥0∞ := fun i ↦ (P i).rnDeriv (Q i)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ Measure.measurable_rnDeriv (P i) (Q i)
  have hwd : ∀ i, (Q i).withDensity (f i) = P i :=
    fun i ↦ Measure.withDensity_rnDeriv_eq (P i) (Q i) (hPQ i)
  have hsf : ∀ i, SigmaFinite ((Q i).withDensity (f i)) := fun i ↦ by
    rw [hwd i]
    infer_instance
  have hpi_eq : Measure.pi P = Measure.pi (fun i ↦ (Q i).withDensity (f i)) := by
    congr 1
    exact funext fun i ↦ (hwd i).symm
  let F : (∀ i, X i) → ℝ≥0∞ := fun x ↦ ∏ i, f i (x i)
  have hF_meas : Measurable F :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hf_meas i).comp (measurable_pi_apply i)
  have hpi_wd : Measure.pi P = (Measure.pi Q).withDensity F := by
    rw [hpi_eq]
    exact TauCeti.pi_withDensity Q hf_meas
  have haeQ : ((Measure.pi Q).withDensity F).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi Q] F :=
    Measure.rnDeriv_withDensity (Measure.pi Q) hF_meas
  rw [← hpi_wd] at haeQ
  exact (pi_absolutelyContinuous P Q hPQ) haeQ

private lemma ae_rnDeriv_ne_zero_and_ne_top {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ∀ᵐ y ∂μ, μ.rnDeriv ν y ≠ 0 ∧ μ.rnDeriv ν y ≠ ⊤ := by
  have hlt : ∀ᵐ y ∂μ, μ.rnDeriv ν y ≠ ⊤ := by
    filter_upwards [hμν (Measure.rnDeriv_lt_top μ ν)] with y hy
    exact ne_of_lt hy
  have hzero_set : μ { y | μ.rnDeriv ν y = 0 } = 0 := by
    have hwd : ν.withDensity (μ.rnDeriv ν) = μ := Measure.withDensity_rnDeriv_eq μ ν hμν
    have hm : MeasurableSet { y | μ.rnDeriv ν y = 0 } :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv μ ν) measurable_const
    nth_rw 1 [← hwd]
    rw [withDensity_apply _ hm]
    exact setLIntegral_eq_zero hm fun _ hy ↦ hy
  have hne0 : ∀ᵐ y ∂μ, μ.rnDeriv ν y ≠ 0 := by
    rw [ae_iff]
    simpa [not_not] using hzero_set
  exact hne0.and hlt

/-- The log-likelihood ratio of finite product probability measures splits almost everywhere
as the sum of coordinate log-likelihood ratios. -/
theorem pi_llr_ae (P Q : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hPQ : ∀ i, P i ≪ Q i) :
    llr (Measure.pi P) (Measure.pi Q) =ᵐ[Measure.pi P]
      fun x ↦ ∑ i, llr (P i) (Q i) (x i) := by
  have hcoord : ∀ᵐ x ∂(Measure.pi P),
      ∀ i, (P i).rnDeriv (Q i) (x i) ≠ 0 ∧ (P i).rnDeriv (Q i) (x i) ≠ ⊤ := by
    rw [eventually_all]
    intro i
    exact Measure.tendsto_eval_ae_ae.eventually
      (ae_rnDeriv_ne_zero_and_ne_top (P i) (Q i) (hPQ i))
  filter_upwards [pi_rnDeriv_ae P Q hPQ, hcoord] with x hx_rn hx_pos
  simp only [llr_def]
  rw [hx_rn, ENNReal.toReal_prod, Real.log_prod]
  intro i _
  exact ENNReal.toReal_ne_zero.mpr (hx_pos i)

private lemma integrable_sum_fun {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {κ : Type*} (s : Finset κ) {f : κ → Y → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {κ : Type*} (s : Finset κ) {f : κ → Y → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- If every coordinate pair `(P i, Q i)` satisfies assumption **I**, then the product
log-likelihood ratio `llr (Measure.pi P) (Measure.pi Q)` is `Measure.pi P`-integrable. -/
theorem pi_integrable_llr (P Q : ∀ i, Measure (X i)) (h : ∀ i, EquivMeasures (P i) (Q i)) :
    Integrable (llr (Measure.pi P) (Measure.pi Q)) (Measure.pi P) := by
  have := fun i ↦ (h i).isProbP
  have := fun i ↦ (h i).isProbQ
  have hsum : Integrable (fun x ↦ ∑ i, llr (P i) (Q i) (x i)) (Measure.pi P) :=
    integrable_sum_fun Finset.univ fun i _ ↦
      (measurePreserving_eval P i).integrable_comp_of_integrable (h i).integrableLLR
  exact hsum.congr (pi_llr_ae P Q fun i ↦ (h i).acPQ).symm

/-- Standing assumption **I** lifts from coordinates `(P i, Q i)` to finite product measures
`Measure.pi P` and `Measure.pi Q` (`\eqref{example1}`). -/
theorem equivMeasures_pi (P Q : ∀ i, Measure (X i)) (h : ∀ i, EquivMeasures (P i) (Q i)) :
    EquivMeasures (Measure.pi P) (Measure.pi Q) where
  isProbP := by
    have := fun i ↦ (h i).isProbP
    infer_instance
  isProbQ := by
    have := fun i ↦ (h i).isProbQ
    infer_instance
  acPQ := by
    have := fun i ↦ (h i).isProbP
    have := fun i ↦ (h i).isProbQ
    exact pi_absolutelyContinuous P Q fun i ↦ (h i).acPQ
  acQP := by
    have := fun i ↦ (h i).isProbP
    have := fun i ↦ (h i).isProbQ
    exact pi_absolutelyContinuous Q P fun i ↦ (h i).acQP
  integrableLLR := pi_integrable_llr P Q h

private lemma integral_eval_pi (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : ι) {g : X i → ℝ} (hg : AEMeasurable g (P i)) :
    ∫ x, g (x i) ∂(Measure.pi P) = ∫ y, g y ∂(P i) := by
  have hmap : (Measure.pi P).map (Function.eval i) = P i := (measurePreserving_eval P i).map_eq
  have hg_map : AEMeasurable g ((Measure.pi P).map (Function.eval i)) := by
    rw [hmap]
    exact hg
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hg_map.aestronglyMeasurable]

/-- Tensorization of Kullback--Leibler divergence (`\eqref{SteinPQ1}`):
`D(∏ P_i ‖ ∏ Q_i) = ∑ i, D(P_i ‖ Q_i)`. -/
theorem klDivergence_pi_eq_sum (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i)) :
    klDivergence (Measure.pi P) (Measure.pi Q) = ∑ i, klDivergence (P i) (Q i) := by
  have := fun i ↦ (h i).isProbP
  have := fun i ↦ (h i).isProbQ
  have hpi := equivMeasures_pi P Q h
  have := hpi.isProbP
  have := hpi.isProbQ
  have hsum_eq :
      ∫ x, (∑ i, llr (P i) (Q i) (x i)) ∂(Measure.pi P) =
        ∑ i, ∫ x, llr (P i) (Q i) (x i) ∂(Measure.pi P) :=
    integral_sum_fun Finset.univ (f := fun i (x : ∀ k, X k) ↦ llr (P i) (Q i) (x i)) fun i _ ↦
      (measurePreserving_eval P i).integrable_comp_of_integrable (h i).integrableLLR
  rw [klDivergence_eq_integral_llr _ _ hpi.acPQ,
    integral_congr_ae (pi_llr_ae P Q fun i ↦ (h i).acPQ), hsum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_eval_pi P i (measurable_llr (P i) (Q i)).aemeasurable,
    klDivergence_eq_integral_llr (P i) (Q i) (h i).acPQ]

end ProductTensorization

section LowerBoundAndVariance

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Non-asymptotic lower bound for independent sequences (`\eqref{Stein11aa}`):
`-(D(∏ P_i ‖ ∏ Q_i) + 1) / (1 - α) ≤ ln β(α)` for `0 < α < 1`. -/
theorem pi_lower_bound_log_minTypeIIError (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence (Measure.pi P) (Measure.pi Q) + 1) / (1 - α) ≤
      Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hb : Real.binEntropy α ≤ 1 := binEntropy_le_one α
  have hlow := lower_bound_log_minTypeIIError (Measure.pi P) (Measure.pi Q)
    (equivMeasures_pi P Q h) hα0 hα1
  have hnum : -(klDivergence (Measure.pi P) (Measure.pi Q) + 1) ≤
      -(klDivergence (Measure.pi P) (Measure.pi Q) + Real.binEntropy α) := by linarith
  exact (div_le_div_of_nonneg_right hnum (le_of_lt h1m)).trans hlow

/-- Coordinate-sum form of the non-asymptotic lower bound (`\eqref{Stein11aa}`). -/
theorem pi_lower_bound_log_minTypeIIError_sum (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -((∑ i, klDivergence (P i) (Q i)) + 1) / (1 - α) ≤
      Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) := by
  rw [← klDivergence_pi_eq_sum P Q h]
  exact pi_lower_bound_log_minTypeIIError P Q h hα0 hα1

/-- Square-integrability of coordinate log-likelihood ratios implies square-integrability
of the product log-likelihood ratio under `Measure.pi P`. -/
theorem pi_integrable_llr_sq (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i)) :
    Integrable (fun x ↦ (llr (Measure.pi P) (Measure.pi Q) x) ^ 2) (Measure.pi P) := by
  have := fun i ↦ (h i).isProbP
  have := fun i ↦ (h i).isProbQ
  let Y : ∀ i, (∀ k, X k) → ℝ := fun i x ↦ llr (P i) (Q i) (x i)
  have hY_int : ∀ i, Integrable (Y i) (Measure.pi P) :=
    fun i ↦ (measurePreserving_eval P i).integrable_comp_of_integrable (h i).integrableLLR
  have hY_sq_int : ∀ i, Integrable (fun x ↦ (Y i x) ^ 2) (Measure.pi P) :=
    fun i ↦ (measurePreserving_eval P i).integrable_comp_of_integrable (hsq i)
  have hY_indep : iIndepFun Y (Measure.pi P) :=
    ProbabilityTheory.iIndepFun_pi fun i ↦ (measurable_llr (P i) (Q i)).aemeasurable
  have hpair_int : ∀ i j, Integrable (fun x ↦ Y i x * Y j x) (Measure.pi P) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [sq] using hY_sq_int i
    · exact (hY_indep.indepFun hij).integrable_mul (hY_int i) (hY_int j)
  have hsum_sq_int : Integrable (fun x ↦ (∑ i, Y i x) ^ 2) (Measure.pi P) := by
    have hexp : (fun x ↦ (∑ i, Y i x) ^ 2) = fun x ↦ ∑ i, ∑ j, Y i x * Y j x := by
      ext x
      rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    exact integrable_sum_fun Finset.univ fun i _ ↦
      integrable_sum_fun Finset.univ fun j _ ↦ hpair_int i j
  have hae_sq :
      (fun x ↦ (∑ i, Y i x) ^ 2) =ᵐ[Measure.pi P]
        fun x ↦ (llr (Measure.pi P) (Measure.pi Q) x) ^ 2 := by
    filter_upwards [pi_llr_ae P Q fun i ↦ (h i).acPQ] with x hx
    rw [hx]
  exact hsum_sq_int.congr hae_sq

/-- Variance decomposition for independent sequences (`\eqref{Stein11b}`):
`r₁(∏ P_i, ∏ Q_i)^2 = ∑ i, r₁(P_i, Q_i)^2`. -/
theorem pi_llrStdDev_sq (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i)) :
    (llrStdDev (Measure.pi P) (Measure.pi Q)) ^ 2 = ∑ i, (llrStdDev (P i) (Q i)) ^ 2 := by
  have := fun i ↦ (h i).isProbP
  have := fun i ↦ (h i).isProbQ
  have hpi := equivMeasures_pi P Q h
  have := hpi.isProbP
  have := hpi.isProbQ
  let Z : ∀ i, (∀ k, X k) → ℝ := fun i x ↦ klDivergence (P i) (Q i) - llr (P i) (Q i) (x i)
  have hZ_meas : ∀ i, Measurable (Z i) :=
    fun i ↦ measurable_const.sub ((measurable_llr (P i) (Q i)).comp (measurable_pi_apply i))
  have hZ_int : ∀ i, Integrable (Z i) (Measure.pi P) := by
    intro i
    exact (integrable_const _).sub
      ((measurePreserving_eval P i).integrable_comp_of_integrable (h i).integrableLLR)
  have hZ_sq_int : ∀ i, Integrable (fun x ↦ (Z i x) ^ 2) (Measure.pi P) := by
    intro i
    have hcoord_sq :
        Integrable (fun y ↦ (klDivergence (P i) (Q i) - llr (P i) (Q i) y) ^ 2) (P i) := by
      have hexp :
          (fun y ↦ (klDivergence (P i) (Q i) - llr (P i) (Q i) y) ^ 2) =
            fun y ↦ ((klDivergence (P i) (Q i)) ^ 2 -
              2 * klDivergence (P i) (Q i) * llr (P i) (Q i) y) +
              (llr (P i) (Q i) y) ^ 2 := by
        ext y
        ring
      rw [hexp]
      exact ((integrable_const _).sub ((h i).integrableLLR.const_mul _)).add (hsq i)
    exact (measurePreserving_eval P i).integrable_comp_of_integrable hcoord_sq
  have hZ_indep : iIndepFun Z (Measure.pi P) :=
    ProbabilityTheory.iIndepFun_pi fun i ↦
      (measurable_const.sub (measurable_llr (P i) (Q i))).aemeasurable
  have hZ_mean : ∀ i, ∫ x, Z i x ∂(Measure.pi P) = 0 := by
    intro i
    have hm : AEMeasurable (fun y ↦ klDivergence (P i) (Q i) - llr (P i) (Q i) y) (P i) :=
      (measurable_const.sub (measurable_llr (P i) (Q i))).aemeasurable
    dsimp [Z]
    rw [integral_eval_pi P i hm, integral_sub (integrable_const _) (h i).integrableLLR,
      integral_const, probReal_univ, one_smul,
      ← klDivergence_eq_integral_llr (P i) (Q i) (h i).acPQ, sub_self]
  have hpair_int : ∀ i j, Integrable (fun x ↦ Z i x * Z j x) (Measure.pi P) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [sq] using hZ_sq_int i
    · exact (hZ_indep.indepFun hij).integrable_mul (hZ_int i) (hZ_int j)
  have hae_center :
      (fun x ↦ (klDivergence (Measure.pi P) (Measure.pi Q) -
        llr (Measure.pi P) (Measure.pi Q) x) ^ 2) =ᵐ[Measure.pi P]
        fun x ↦ ∑ i, ∑ j, Z i x * Z j x := by
    filter_upwards [pi_llr_ae P Q fun i ↦ (h i).acPQ] with x hx
    rw [klDivergence_pi_eq_sum P Q h, hx, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  rw [llrStdDev_sq (Measure.pi P) (Measure.pi Q) hpi (pi_integrable_llr_sq P Q h hsq),
    integral_congr_ae hae_center,
    integral_sum_fun Finset.univ fun i _ ↦
      integrable_sum_fun Finset.univ fun j _ ↦ hpair_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_fun Finset.univ fun j _ ↦ hpair_int i j,
    Finset.sum_eq_single i]
  · simp only [← sq]
    have hm2 : AEMeasurable (fun y ↦ (klDivergence (P i) (Q i) - llr (P i) (Q i) y) ^ 2) (P i) :=
      ((measurable_const.sub (measurable_llr (P i) (Q i))).pow_const 2).aemeasurable
    dsimp [Z]
    rw [integral_eval_pi P i hm2, ← llrStdDev_sq (P i) (Q i) (h i) (hsq i)]
  · intro j _ hji
    have hij : i ≠ j := hji.symm
    rw [(hZ_indep.indepFun hij).integral_fun_mul_eq_mul_integral
      (hZ_meas i).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable,
      hZ_mean i, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Variance decomposition expanded in terms of coordinate second moments and squared
divergences (`\eqref{Stein11b}`). -/
theorem pi_llrStdDev_sq_eq_sum_sub (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i)) :
    (llrStdDev (Measure.pi P) (Measure.pi Q)) ^ 2 =
      ∑ i, (∫ y, (llr (P i) (Q i) y) ^ 2 ∂(P i) - (klDivergence (P i) (Q i)) ^ 2) := by
  rw [pi_llrStdDev_sq P Q h hsq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [llrStdDev_sq (P i) (Q i) (h i) (hsq i), integral_centered_llr_sq (P i) (Q i) (h i) (hsq i)]

end LowerBoundAndVariance

section RateBounds

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Variance-to-divergence upper bound for independent sequences (`\eqref{Stein11d}`). -/
theorem pi_llrStdDev_sq_le_mul_klDivergence (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i))
    {C : ℝ}
    (hcond :
      ∑ i, (∫ y, (llr (P i) (Q i) y) ^ 2 ∂(P i) - (klDivergence (P i) (Q i)) ^ 2) ≤
        C ^ 2 * ∑ i, klDivergence (P i) (Q i)) :
    (llrStdDev (Measure.pi P) (Measure.pi Q)) ^ 2 ≤
      C ^ 2 * klDivergence (Measure.pi P) (Measure.pi Q) := by
  rw [pi_llrStdDev_sq_eq_sum_sub P Q h hsq, klDivergence_pi_eq_sum P Q h]
  exact hcond

/-- Standard deviation upper bound `r₁(∏ P_i, ∏ Q_i) ≤ C √D(∏ P_i ‖ ∏ Q_i)` under
`\eqref{Stein11c}`. -/
theorem pi_llrStdDev_le_mul_sqrt_klDivergence (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i))
    {C : ℝ} (hC : 0 ≤ C)
    (hcond :
      ∑ i, (∫ y, (llr (P i) (Q i) y) ^ 2 ∂(P i) - (klDivergence (P i) (Q i)) ^ 2) ≤
        C ^ 2 * ∑ i, klDivergence (P i) (Q i)) :
    llrStdDev (Measure.pi P) (Measure.pi Q) ≤
      C * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q)) := by
  have hsq_le := pi_llrStdDev_sq_le_mul_klDivergence P Q h hsq hcond
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (llrStdDev_nonneg _ _), Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hsqrt
  exact hsqrt

/-- Repaired upper rate bound for independent sequences (`\eqref{Stein11f}` upper half):
`ln β(α) ≤ -D(∏ P_i ‖ ∏ Q_i) + C α^(-1/2) √D(∏ P_i ‖ ∏ Q_i)`. -/
theorem pi_rate_upper_bound (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i))
    {C : ℝ} (hC : 0 ≤ C)
    (hcond :
      ∑ i, (∫ y, (llr (P i) (Q i) y) ^ 2 ∂(P i) - (klDivergence (P i) (Q i)) ^ 2) ≤
        C ^ 2 * ∑ i, klDivergence (P i) (Q i))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) ≤
      -klDivergence (Measure.pi P) (Measure.pi Q) +
        C * α ^ (-(1 : ℝ) / 2) * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q)) := by
  have hcheb := stein_nonasymptotic_chebyshev_upper_bound (Measure.pi P) (Measure.pi Q)
    (equivMeasures_pi P Q h) (pi_integrable_llr_sq P Q h hsq) hα0 hα1
  have hr := pi_llrStdDev_le_mul_sqrt_klDivergence P Q h hsq hC hcond
  have hα_nonneg : 0 ≤ α ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hα0) _
  have hmul : α ^ (-(1 : ℝ) / 2) * llrStdDev (Measure.pi P) (Measure.pi Q) ≤
      C * α ^ (-(1 : ℝ) / 2) * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q)) := by
    calc
      α ^ (-(1 : ℝ) / 2) * llrStdDev (Measure.pi P) (Measure.pi Q)
          ≤ α ^ (-(1 : ℝ) / 2) *
              (C * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q))) :=
            mul_le_mul_of_nonneg_left hr hα_nonneg
      _ = C * α ^ (-(1 : ℝ) / 2) * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q)) := by
            ring
  linarith

/-- Repaired two-sided non-asymptotic rate bound for independent sequences (`\eqref{Stein11f}`
with the `+ 1` lower-bound numerator shift from `\eqref{Stein11aa}`). -/
theorem pi_rate_bounds (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i))
    {C : ℝ} (hC : 0 ≤ C)
    (hcond :
      ∑ i, (∫ y, (llr (P i) (Q i) y) ^ 2 ∂(P i) - (klDivergence (P i) (Q i)) ^ 2) ≤
        C ^ 2 * ∑ i, klDivergence (P i) (Q i))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence (Measure.pi P) (Measure.pi Q) + 1) / (1 - α) ≤
        Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) ∧
      Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) ≤
        -klDivergence (Measure.pi P) (Measure.pi Q) +
          C * α ^ (-(1 : ℝ) / 2) * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q)) :=
  ⟨pi_lower_bound_log_minTypeIIError P Q h hα0 hα1,
    pi_rate_upper_bound P Q h hsq hC hcond hα0 hα1⟩

/-- Sharper two-sided non-asymptotic rate bound retaining `Real.binEntropy α` in the lower
bound (`\eqref{Stein11}` and `\eqref{Stein11f}`). -/
theorem pi_rate_bounds_sharp (P Q : ∀ i, Measure (X i))
    (h : ∀ i, EquivMeasures (P i) (Q i))
    (hsq : ∀ i, Integrable (fun y ↦ (llr (P i) (Q i) y) ^ 2) (P i))
    {C : ℝ} (hC : 0 ≤ C)
    (hcond :
      ∑ i, (∫ y, (llr (P i) (Q i) y) ^ 2 ∂(P i) - (klDivergence (P i) (Q i)) ^ 2) ≤
        C ^ 2 * ∑ i, klDivergence (P i) (Q i))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence (Measure.pi P) (Measure.pi Q) + Real.binEntropy α) / (1 - α) ≤
        Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) ∧
      Real.log (minTypeIIError (Measure.pi P) (Measure.pi Q) α) ≤
        -klDivergence (Measure.pi P) (Measure.pi Q) +
          C * α ^ (-(1 : ℝ) / 2) * Real.sqrt (klDivergence (Measure.pi P) (Measure.pi Q)) :=
  ⟨lower_bound_log_minTypeIIError (Measure.pi P) (Measure.pi Q)
      (equivMeasures_pi P Q h) hα0 hα1,
    pi_rate_upper_bound P Q h hsq hC hcond hα0 hα1⟩

end RateBounds

end Papers.arxiv_2302_12684
