module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generalized Bernoulli--Exponential Distributions and Exponential Excess Decomposition

Formalization of Definition 2.1 (generalized Bernoulli and generalized Bernoulli--Exponential
distributions), the order-2 Dirichlet Beta marginal erratum and repair (Remark 3.2), independence of
Dirichlet vectors from total Gamma mass (Proposition 3.4), and the exponential minimum/excess and
conditioning identities (Lemma 3.5) of Alejandro F. Ramírez, Santiago Saglietti, and Lingyun Shao,
*A non-oriented first passage percolation model and statistical invariance by time reversal*
(`arXiv:2310.17123`, `nofpp-submitted.tex`).

## Main declarations

- `genBernoulliMeasure`, `isProbabilityMeasure_genBernoulliMeasure`,
  `ae_mem_range_single_genBernoulliMeasure`, `support_genBernoulliMeasure`:
  generalized Bernoulli law $\mathrm{Be}_M(\mathbf{p})$ on `EuclideanSpace ℝ ι`.
- `bernoulliExpMeasure`, `bernoulliExpMeasure_eq_sum`, `hasLaw_bernoulliExpMeasure`,
  `isProbabilityMeasure_bernoulliExpMeasure_iff`, `ae_nonneg_bernoulliExpMeasure`,
  `ae_existsUnique_eq_zero_bernoulliExpMeasure`, `ae_eq_zero_bernoulliExpMeasure_of_subsingleton`:
  generalized Bernoulli--Exponential law $\mathrm{Be\text{-}Exp}_M(\mathbf{a})$.
- `remark_3_2_counterexample`, `remark_3_2_repaired`:
  counterexample to the stated $\mathrm{Beta}(a_i, a_1 + a_2)$ marginal in Remark 3.2 and proof
  of the sharp $\mathrm{Beta}(a_1, a_2)$ / $\mathrm{Beta}(a_2, a_1)$ marginals and
  $U_2 = 1 - U_1$.
- `dirichletNormalize_indepFun_sum_of_hasLaw_gammaMeasure`:
  independence of the normalized Dirichlet vector from the total Gamma mass.
- `expMin`, `expExcess`, `map_expMin_expExcess_pi_expMeasure`, `hasLaw_expMin_expExcess`,
  `indepFun_expMin_expExcess`, `map_add_prod_expMeasure_bernoulliExpMeasure`,
  `hasLaw_add_bernoulliExpMeasure`, `pi_expMeasure_argmin_eq`,
  `pi_expMeasure_excess_inter_argmin_eq`, `cond_genBernoulliMeasure_coord_eq_zero`,
  `cond_bernoulliExpMeasure_coord_eq_zero`:
  minimum and residual excess laws, additive reconstruction, argmin probabilities, and conditioning.

## Source correspondence

- `\label{def:1}`, `\eqref{eq:defX}`, `\eqref{eq:defp}`: `genBernoulliMeasure`,
  `bernoulliExpMeasure`, `bernoulliExpMeasure_eq_sum`, `hasLaw_bernoulliExpMeasure`.
- `\eqref{eq:defU}`: `TauCeti.Probability.dirichletMeasure`,
  `TauCeti.Probability.dirichletNormalize`.
- `\label{rem:m=2}`: `remark_3_2_counterexample`, `remark_3_2_repaired`.
- `\label{prop:ind}`: `dirichletNormalize_indepFun_sum_of_hasLaw_gammaMeasure`.
- `\label{lemma:prelim}`, `\eqref{eq:exp1}`--`\eqref{eq:exp4}`:
  `map_expMin_expExcess_pi_expMeasure`, `indepFun_expMin_expExcess`,
  `map_add_prod_expMeasure_bernoulliExpMeasure`, `pi_expMeasure_argmin_eq`,
  `pi_expMeasure_excess_inter_argmin_eq`, `cond_bernoulliExpMeasure_coord_eq_zero`.

## Formalization notes

- Remark 3.2 (line 391) states $U_i \sim \mathrm{Beta}(a_i, a_1 + a_2)$ for
  $(U_1, U_2) \sim \mathcal{D}_2(a_1, a_2)$; see `remark_3_2_counterexample` and
  `remark_3_2_repaired`.
-/

@[expose] public section


open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2310_17123

private instance instSigmaFiniteExpMeasure (r : ℝ) : SigmaFinite (expMeasure r) := by
  rw [expMeasure]; infer_instance

private instance instNullSingletonClassExpMeasure (r : ℝ) : NullSingletonClass (expMeasure r) :=
  TauCeti.Probability.nullSingletonClass_expMeasure r

private lemma sfinite_finset_sum {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) [∀ i, SFinite (μ i)] : SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

private lemma finset_sum_prod {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (s : Finset α) (μ : α → Measure β) (ν : Measure γ) [∀ i, SFinite (μ i)] [SFinite ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let _ : SFinite (∑ i ∈ s, μ i) := sfinite_finset_sum s μ
    rw [Finset.sum_insert ha, Measure.add_prod, ih, Finset.sum_insert ha]

private lemma prod_finset_sum {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure β) (s : Finset α) (ν : α → Measure γ) [SFinite μ] [∀ i, SFinite (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let _ : SFinite (∑ i ∈ s, ν i) := sfinite_finset_sum s ν
    rw [Finset.sum_insert ha, Measure.prod_add, ih, Finset.sum_insert ha]

private lemma prod_smul_right_measure {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure β) (c : ℝ≥0∞) (ν : Measure γ) [SFinite ν] :
    μ.prod (c • ν) = c • (μ.prod ν) := by
  ext s hs
  rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs, smul_eq_mul]
  simp_rw [smul_apply, smul_eq_mul]
  exact lintegral_const_mul c (measurable_measure_prodMk_left hs)

/-! ### Section 1: Generalized Bernoulli and Bernoulli--Exponential Distributions -/

section GeneralizedBernoulli

private lemma euclideanSingle_one_inj {ι : Type*} [DecidableEq ι] {i j : ι} :
    EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hij
  have hcoord := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h
  simp [hij] at hcoord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized Bernoulli measure $\mathrm{Be}_M(\mathbf{p})$ on `EuclideanSpace ℝ ι`, placing mass
`ENNReal.ofReal (p i)` on each standard basis vector `EuclideanSpace.single i 1`. -/
noncomputable def genBernoulliMeasure (p : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (EuclideanSpace.single i 1)

/-- Defining sum expansion of `genBernoulliMeasure`. -/
theorem genBernoulliMeasure_def (p : ι → ℝ) :
    genBernoulliMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (EuclideanSpace.single i 1) := rfl

/-- Evaluation of `genBernoulliMeasure` on a measurable set `s`. -/
@[grind =]
theorem genBernoulliMeasure_apply (p : ι → ℝ) {s : Set (EuclideanSpace ℝ ι)}
    (hs : MeasurableSet s) :
    genBernoulliMeasure p s =
      ∑ i : ι, ENNReal.ofReal (p i) * s.indicator 1 (EuclideanSpace.single i 1) := by
  simp [genBernoulliMeasure_def, Measure.dirac_apply' _ hs]

/-- Mass assigned by `genBernoulliMeasure p` to `EuclideanSpace.single i 1`. -/
@[simp, grind =]
theorem genBernoulliMeasure_singleton (p : ι → ℝ) (i : ι) :
    genBernoulliMeasure p {EuclideanSpace.single i 1} = ENNReal.ofReal (p i) := by
  rw [genBernoulliMeasure_apply p (measurableSet_singleton _), Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Set.indicator_of_notMem (by simp [euclideanSingle_one_inj, hji]), mul_zero]
  · simp

/-- `genBernoulliMeasure p` is always a finite measure. -/
scoped instance instIsFiniteMeasureGenBernoulliMeasure (p : ι → ℝ) :
    IsFiniteMeasure (genBernoulliMeasure p) :=
  ⟨by rw [genBernoulliMeasure_apply p .univ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩

/-- When `p` consists of nonnegative weights summing to `1`, `genBernoulliMeasure p` is a
probability measure on `EuclideanSpace ℝ ι`. -/
theorem isProbabilityMeasure_genBernoulliMeasure {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : IsProbabilityMeasure (genBernoulliMeasure p) where
  measure_univ := by
    rw [genBernoulliMeasure_apply p .univ]
    simp only [indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp i, hsum, ENNReal.ofReal_one]

/-- Non-tautology witness: at zero weights, `genBernoulliMeasure` is not a probability
measure. -/
theorem not_isProbabilityMeasure_genBernoulliMeasure_zero :
    ¬ IsProbabilityMeasure (genBernoulliMeasure (0 : Fin 2 → ℝ)) := by
  intro hprob; have huniv := hprob.measure_univ
  simp [genBernoulliMeasure_apply _ .univ] at huniv

/-- `genBernoulliMeasure p` gives zero mass to the complement of standard basis vectors. -/
@[simp]
theorem genBernoulliMeasure_compl_range_single (p : ι → ℝ) :
    genBernoulliMeasure p (Set.range fun i : ι ↦ EuclideanSpace.single i (1 : ℝ))ᶜ = 0 := by
  rw [genBernoulliMeasure_apply p (Set.finite_range _).isClosed.measurableSet.compl]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [Set.indicator_of_notMem (by simp), mul_zero]

/-- Almost every draw from `genBernoulliMeasure p` is a standard basis vector. -/
theorem ae_mem_range_single_genBernoulliMeasure (p : ι → ℝ) :
    ∀ᵐ b ∂genBernoulliMeasure p, ∃ i : ι, b = EuclideanSpace.single i 1 := by
  rw [ae_iff]
  have heq : {b : EuclideanSpace ℝ ι | ¬ ∃ i : ι, b = EuclideanSpace.single i (1 : ℝ)} =
      (Set.range fun i : ι ↦ EuclideanSpace.single i (1 : ℝ))ᶜ := by ext b; simp [eq_comm]
  exact heq ▸ genBernoulliMeasure_compl_range_single p

/-- For positive weights `p`, `(genBernoulliMeasure p).support` is the set of standard basis
vectors. -/
theorem support_genBernoulliMeasure {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (genBernoulliMeasure p).support =
      {x : EuclideanSpace ℝ ι | ∃ i : ι, x = EuclideanSpace.single i (1 : ℝ)} := by
  refine Subset.antisymm ?_ ?_
  · have hsub := Measure.support_subset_of_isClosed (μ := genBernoulliMeasure p)
      (Set.finite_range fun i : ι ↦ EuclideanSpace.single i (1 : ℝ)).isClosed
      (by rw [mem_ae_iff]; exact genBernoulliMeasure_compl_range_single p)
    exact fun x hx ↦ let ⟨i, hi⟩ := hsub hx; ⟨i, hi.symm⟩
  · rintro x ⟨i, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    rw [genBernoulliMeasure_singleton]; exact ENNReal.ofReal_pos.mpr (hp i)

end GeneralizedBernoulli

section BernoulliExp

private lemma measurable_bernoulliExpCombine {ι : Type*} [Finite ι] :
    Measurable (fun p : EuclideanSpace ℝ ι × (ι → ℝ) ↦
      WithLp.toLp 2 fun i ↦ (1 - p.1 i) * p.2 i) := by
  let _ := Fintype.ofFinite ι
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp (measurable_pi_iff.mpr ?_)
  intro i
  have hc1 : Measurable fun p : EuclideanSpace ℝ ι × (ι → ℝ) ↦ p.1 i :=
    (measurable_pi_apply i).comp
      ((EuclideanSpace.equiv ι ℝ).continuous.measurable.comp measurable_fst)
  exact (measurable_const.sub hc1).mul ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_zeroCoord {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) :
    Measurable (fun e : ι → ℝ ↦ WithLp.toLp 2 fun j ↦ if j = i then 0 else e j) := by
  let _ := Fintype.ofFinite ι
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp (measurable_pi_iff.mpr ?_)
  intro j; by_cases hji : j = i
  · subst hji; simpa only [↓reduceIte] using measurable_const
  · simpa only [ite_eq_right hji] using measurable_pi_apply j

private lemma ae_pos_pi_expMeasure {ι : Type*} [Fintype ι] {a : ι → ℝ} :
    ∀ᵐ e ∂(Measure.pi fun j ↦ expMeasure (a j)), ∀ j, 0 < e j := by
  by_cases ha : ∀ j, 0 < a j
  · let _ (j : ι) := isProbabilityMeasure_expMeasure (ha j)
    exact ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun k ↦ expMeasure (a k)) j).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure (a j))
  · obtain ⟨j, hj⟩ : ∃ j, a j ≤ 0 := by push Not at ha; exact ha
    have hzero : (Measure.pi fun k ↦ expMeasure (a k)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ Set.univ, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [expMeasure_of_nonpos hj])
    simp [hzero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized Bernoulli--Exponential measure $\mathrm{Be\text{-}Exp}_M(\mathbf{a})$ on
`EuclideanSpace ℝ ι`, defined as the law of `((1 - B_i) E_i)_{i ∈ ι}` where `B` has law
`genBernoulliMeasure (fun i ↦ a i / ∑ k, a k)` independently of `E ~ ∏ i, expMeasure (a i)`. -/
noncomputable def bernoulliExpMeasure (a : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  ((genBernoulliMeasure fun i ↦ a i / ∑ k, a k).prod (Measure.pi fun i ↦ expMeasure (a i))).map
    (fun p ↦ WithLp.toLp 2 fun i ↦ (1 - p.1 i) * p.2 i)

/-- Defining pushforward equation for `bernoulliExpMeasure`. -/
theorem bernoulliExpMeasure_def (a : ι → ℝ) :
    bernoulliExpMeasure a =
      ((genBernoulliMeasure fun i ↦ a i / ∑ k, a k).prod
        (Measure.pi fun i ↦ expMeasure (a i))).map
        (fun p ↦ WithLp.toLp 2 fun i ↦ (1 - p.1 i) * p.2 i) := rfl

/-- Mixture representation of `bernoulliExpMeasure a` as the weighted sum over `i : ι` of the
independent-exponential product measure with coordinate `i` zeroed out. -/
theorem bernoulliExpMeasure_eq_sum (a : ι → ℝ) :
    bernoulliExpMeasure a =
      ∑ i : ι, ENNReal.ofReal (a i / ∑ k, a k) •
        (Measure.pi fun j ↦ expMeasure (a j)).map
          (fun e ↦ WithLp.toLp 2 fun j ↦ if j = i then 0 else e j) := by
  rw [bernoulliExpMeasure_def, genBernoulliMeasure_def, finset_sum_prod,
    Measure.map_finset_sum' measurable_bernoulliExpCombine.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_smul_left, Measure.map_smul _ measurable_bernoulliExpCombine.aemeasurable,
    Measure.dirac_prod, Measure.map_map measurable_bernoulliExpCombine (by fun_prop)]
  congr 2; funext e; ext j; by_cases hji : j = i <;> simp [PiLp.single_apply, hji]

/-- Outside `Nonempty ι ∧ ∀ i, 0 < a i`, `bernoulliExpMeasure a` vanishes. -/
@[simp]
theorem bernoulliExpMeasure_eq_zero_of_invalid {a : ι → ℝ}
    (h : ¬ (Nonempty ι ∧ ∀ i, 0 < a i)) : bernoulliExpMeasure a = 0 := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp [bernoulliExpMeasure_eq_sum]
  · obtain ⟨j, hj⟩ : ∃ j, a j ≤ 0 := by by_contra! hall; exact h ⟨hne, hall⟩
    have hpi_zero : (Measure.pi fun k ↦ expMeasure (a k)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ Set.univ, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [expMeasure_of_nonpos hj])
    simp [bernoulliExpMeasure_eq_sum, hpi_zero]

/-- If `B` has generalized Bernoulli law with weights `a i / ∑ k, a k`, `E i ~ expMeasure (a i)`
are mutually independent, and `B` is independent of `E`, then `((1 - B_i) E_i)_i` has law
`bernoulliExpMeasure a`. -/
theorem hasLaw_bernoulliExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → EuclideanSpace ℝ ι} {E : ι → Ω → ℝ} {a : ι → ℝ}
    (hB : HasLaw B (genBernoulliMeasure fun i ↦ a i / ∑ k, a k) P)
    (hE_indep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure (a i)) P)
    (hBE : IndepFun B (fun ω i ↦ E i ω) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ (1 - B ω i) * E i ω) (bernoulliExpMeasure a) P :=
  (hasLaw_map measurable_bernoulliExpCombine.aemeasurable).comp
    (hBE.hasLaw_prod hB (hE_indep.hasLaw_pi hE))

/-- For nonempty `ι` and positive weights `a`, `bernoulliExpMeasure a` is a probability
measure. -/
theorem isProbabilityMeasure_bernoulliExpMeasure [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) : IsProbabilityMeasure (bernoulliExpMeasure a) := by
  have hsum_pos : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  let instB : IsProbabilityMeasure (genBernoulliMeasure fun i ↦ a i / ∑ k, a k) :=
    isProbabilityMeasure_genBernoulliMeasure (fun i ↦ div_nonneg (ha i).le hsum_pos.le)
      (by rw [← Finset.sum_div, div_self hsum_pos.ne'])
  let instE (i : ι) : IsProbabilityMeasure (expMeasure (a i)) :=
    isProbabilityMeasure_expMeasure (ha i)
  rw [bernoulliExpMeasure_def]; infer_instance

/-- Exact characterization of when `bernoulliExpMeasure a` is a probability measure. -/
@[simp, grind =]
theorem isProbabilityMeasure_bernoulliExpMeasure_iff {a : ι → ℝ} :
    IsProbabilityMeasure (bernoulliExpMeasure a) ↔ Nonempty ι ∧ ∀ i, 0 < a i := by
  refine ⟨fun hprob ↦ ?_, fun ⟨hne, ha⟩ ↦
    @isProbabilityMeasure_bernoulliExpMeasure _ _ _ hne _ ha⟩
  by_contra hinv; have huniv := hprob.measure_univ
  simp [bernoulliExpMeasure_eq_zero_of_invalid hinv] at huniv

/-- Almost every vector drawn from `bernoulliExpMeasure a` has nonnegative coordinates. -/
theorem ae_nonneg_bernoulliExpMeasure (a : ι → ℝ) :
    ∀ᵐ x ∂bernoulliExpMeasure a, ∀ i, 0 ≤ x i := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ k, 0 ≤ x k} := by
    rw [show {x : EuclideanSpace ℝ ι | ∀ k, 0 ≤ x k} = ⋂ k : ι, {x | 0 ≤ x k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦ (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [bernoulliExpMeasure_eq_sum, ae_finsetSum_measure_iff]; intro i _
  apply Measure.ae_smul_measure; rw [ae_map_iff (measurable_zeroCoord i).aemeasurable hmeas]
  filter_upwards [ae_pos_pi_expMeasure (a := a)] with e he k
  by_cases hki : k = i <;> simp [hki, (he k).le]

/-- Almost every vector drawn from `bernoulliExpMeasure a` has a unique coordinate equal to
`0` (with all remaining coordinates strictly positive). -/
theorem ae_existsUnique_eq_zero_bernoulliExpMeasure (a : ι → ℝ) :
    ∀ᵐ x ∂bernoulliExpMeasure a, ∃! i, x i = 0 := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ ι | ∃! i : ι, x i = 0} := by
    rw [show {x : EuclideanSpace ℝ ι | ∃! i : ι, x i = 0} =
        ⋃ i : ι, ({x | x i = 0} ∩ ⋂ j ∈ Finset.univ.erase i, {x | x j ≠ 0}) by
      ext x; simp only [mem_ofPred_eq, ExistsUnique, mem_iUnion, mem_inter_iff, mem_iInter,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨i, hi, huniq⟩ ↦ ⟨i, hi, fun j hji hxj ↦ hji (huniq j hxj)⟩,
        fun ⟨i, hi, hne⟩ ↦ ⟨i, hi, fun j hxj ↦ by by_contra hji; exact hne j hji hxj⟩⟩]
    exact MeasurableSet.iUnion fun i ↦ (isClosed_eq (by fun_prop) continuous_const).measurableSet
      |>.inter (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦
        (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl)
  rw [bernoulliExpMeasure_eq_sum, ae_finsetSum_measure_iff]; intro i _
  apply Measure.ae_smul_measure; rw [ae_map_iff (measurable_zeroCoord i).aemeasurable hmeas]
  filter_upwards [ae_pos_pi_expMeasure (a := a)] with e he
  refine ⟨i, by simp, fun j hj ↦ ?_⟩; by_contra hji; simp [hji, (he j).ne'] at hj

/-- When `Subsingleton ι`, `bernoulliExpMeasure a` concentrates almost surely on `0`. -/
theorem ae_eq_zero_bernoulliExpMeasure_of_subsingleton [Subsingleton ι] (a : ι → ℝ) :
    ∀ᵐ x ∂bernoulliExpMeasure a, ∀ i, x i = 0 := by
  filter_upwards [ae_existsUnique_eq_zero_bernoulliExpMeasure a] with x ⟨i, hi, _⟩ j
  simpa [Subsingleton.elim j i] using hi

/-- On `[Unique ι]` with `0 < a default`, `bernoulliExpMeasure a` equals `Measure.dirac 0`. -/
theorem bernoulliExpMeasure_eq_dirac_zero_of_unique [Unique ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) : bernoulliExpMeasure a = Measure.dirac 0 := by
  rw [bernoulliExpMeasure_eq_sum, Finset.univ_unique, Finset.sum_singleton]
  let _ (j : ι) := isProbabilityMeasure_expMeasure (ha j)
  have hfun : (fun e : ι → ℝ ↦ WithLp.toLp 2 fun j ↦ if j = default then 0 else e j) =
      fun _ ↦ (0 : EuclideanSpace ℝ ι) := by funext e; ext j; simp [Unique.eq_default j]
  simp [div_self (ha default).ne', hfun]

end BernoulliExp

/-! ### Section 2: Remark 3.2 Erratum Counterexample and Repaired Marginal Theorem -/

section Remark32

/-- For *every* `a₁ > 0` and `a₂ > 0`, the first coordinate of `U ~ dirichletMeasure ![a₁, a₂]`
does **not** follow `betaMeasure a₁ (a₁ + a₂)`. -/
theorem remark_3_2_counterexample {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 0) ≠
      betaMeasure a₁ (a₁ + a₂) := by
  have ha : ∀ i : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨ha₁, ha₂⟩
  have hmarg : (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 0) =
      betaMeasure a₁ a₂ := by
    simpa using TauCeti.Probability.map_eval_zero_dirichletMeasure_fin_two ha
  rw [hmarg]; intro heq
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
  rw [TauCeti.Probability.integral_id_betaMeasure ha₁ ha₂,
    TauCeti.Probability.integral_id_betaMeasure ha₁ (add_pos ha₁ ha₂)] at hmean
  have hsum₁ : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  have hsum₂ : 0 < a₁ + (a₁ + a₂) := add_pos ha₁ hsum₁
  field_simp [hsum₁.ne', hsum₂.ne'] at hmean; nlinarith [ha₁, hmean]

/-- For `a₁ > 0` and `a₂ > 0`, under `U ~ dirichletMeasure ![a₁, a₂]`, `U 0 ~ betaMeasure a₁ a₂`,
`U 1 ~ betaMeasure a₂ a₁`, and `U 1 = 1 - U 0` almost surely. -/
theorem remark_3_2_repaired {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 0) = betaMeasure a₁ a₂ ∧
      (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 1) = betaMeasure a₂ a₁ ∧
      (∀ᵐ u ∂TauCeti.Probability.dirichletMeasure ![a₁, a₂], u 1 = 1 - u 0) := by
  have ha : ∀ i : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨ha₁, ha₂⟩
  have h0 : (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 0) =
      betaMeasure a₁ a₂ := by
    simpa using TauCeti.Probability.map_eval_zero_dirichletMeasure_fin_two ha
  have hae : ∀ᵐ u ∂TauCeti.Probability.dirichletMeasure ![a₁, a₂], u 1 = 1 - u 0 := by
    filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := ![a₁, a₂])] with u hu
    rw [Fin.sum_univ_two] at hu; linarith
  refine ⟨h0, ?_, hae⟩
  calc (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 1)
      = (TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ 1 - u 0) :=
        Measure.map_congr hae
    _ = ((TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 0)).map (1 - ·) :=
        (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = betaMeasure a₂ a₁ := by rw [h0, TauCeti.Probability.betaMeasure_map_one_sub]

end Remark32

/-! ### Section 3: Proposition 3.4 — Independence of Dirichlet Vector and Total Gamma Mass -/

section DirichletSumIndependence

/-- If `W : ι → Ω → ℝ` is a nonempty finite family of mutually independent random variables with
`W i ~ gammaMeasure (a i) 1` (`0 < a i`), then `dirichletNormalize (fun i ↦ W i ω)` has law
`dirichletMeasure a`, `∑ i, W i ω` has law `gammaMeasure (∑ i, a i) 1`, and the two are
independent. -/
theorem dirichletNormalize_indepFun_sum_of_hasLaw_gammaMeasure
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → Ω → ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) (h_indep : iIndepFun W P)
    (hW : ∀ i, HasLaw (W i) (gammaMeasure (a i) 1) P) :
    HasLaw (fun ω ↦ TauCeti.Probability.dirichletNormalize (fun i ↦ W i ω))
        (TauCeti.Probability.dirichletMeasure a) P ∧
      HasLaw (fun ω ↦ ∑ i, W i ω) (gammaMeasure (∑ i, a i) 1) P ∧
      IndepFun (fun ω ↦ TauCeti.Probability.dirichletNormalize (fun i ↦ W i ω))
        (fun ω ↦ ∑ i, W i ω) P := by
  let i₀ : ι := Classical.arbitrary ι
  let instProb₀ : IsProbabilityMeasure (gammaMeasure (a i₀) 1) :=
    isProbabilityMeasure_gammaMeasure (ha i₀) one_pos
  let instProbP : IsProbabilityMeasure P := (hW i₀).isProbabilityMeasure
  exact ⟨TauCeti.Probability.hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun
      ha one_pos h_indep hW,
    h_indep.hasLaw_sum_gammaMeasure one_pos Finset.univ_nonempty (fun i _ ↦ ha i) (fun i _ ↦ hW i),
    TauCeti.Probability.indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure ha one_pos
      h_indep hW⟩

end DirichletSumIndependence

/-! ### Section 4: Lemma 3.5 — Minimum, Residual Excesses, Reconstruction, and Conditioning -/

section ExponentialMinExcess

private def strictArgminSet {ι : Type*} (i : ι) : Set (ι → ℝ) :=
  {e : ι → ℝ | ∀ j, j ≠ i → e i < e j}

private lemma measurableSet_strictArgminSet {ι : Type*} [Countable ι] (i : ι) :
    MeasurableSet (strictArgminSet i) := by
  rw [show strictArgminSet i = ⋂ j : {j : ι // j ≠ i}, {e : ι → ℝ | e i < e j.1} by
    ext e; simp [strictArgminSet]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j.1)

private lemma pairwise_disjoint_strictArgminSet {ι : Type*} :
    Pairwise (Disjoint on (strictArgminSet (ι := ι))) := by
  intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_iff]
  exact fun e ⟨h₁, h₂⟩ ↦ lt_asymm (h₁ i₂ hne.symm) (h₂ i₁ hne)

private lemma measurable_shiftAdd {ι : Type*} [Finite ι] :
    Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ fun i : ι ↦ p.1 + p.2 i) := by
  let _ := Fintype.ofFinite ι
  exact measurable_pi_iff.mpr fun i ↦ measurable_fst.add
    ((measurable_pi_apply i).comp
      ((EuclideanSpace.equiv ι ℝ).continuous.measurable.comp measurable_snd))

private lemma map_sub_restrict_Ioi_expMeasure {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    ((expMeasure r).restrict (Ioi u)).map (fun x ↦ x - u) =
      ENNReal.ofReal (Real.exp (-(r * u))) • expMeasure r := by
  let instProb : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmem := TauCeti.Probability.map_sub_cond_expMeasure (r := r) (s := u) hr hu
  rw [ProbabilityTheory.cond, Measure.map_smul _ (by fun_prop)] at hmem
  have htail : expMeasure r (Ioi u) = ENNReal.ofReal (Real.exp (-(r * u))) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr u, ite_eq_left hu]
  have hne0 : ENNReal.ofReal (Real.exp (-(r * u))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  calc ((expMeasure r).restrict (Ioi u)).map (fun x ↦ x - u)
      = (ENNReal.ofReal (Real.exp (-(r * u))) * (expMeasure r (Ioi u))⁻¹) •
          ((expMeasure r).restrict (Ioi u)).map (fun x ↦ x - u) := by
        rw [htail, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
    _ = ENNReal.ofReal (Real.exp (-(r * u))) • expMeasure r := by rw [mul_smul, hmem]

private lemma withDensity_exp_neg_mul_expMeasure {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    (expMeasure r).withDensity (fun u ↦ ENNReal.ofReal (Real.exp (-(b * u)))) =
      ENNReal.ofReal (r / (r + b)) • expMeasure (r + b) := by
  have hrb : 0 < r + b := by linarith
  have hm1 : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hm2 : Measurable (exponentialPDF (r + b)) :=
    (measurable_exponentialPDFReal (r + b)).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity r,
    TauCeti.Probability.expMeasure_eq_withDensity (r + b),
    ← withDensity_mul (μ := volume) hm1 (by fun_prop),
    ← withDensity_smul (μ := volume) (r := ENNReal.ofReal (r / (r + b))) hm2]
  congr 1; funext u
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, exponentialPDF_eq, exponentialPDF_eq]
  by_cases hu : 0 ≤ u
  · rw [ite_eq_left hu, ite_eq_left hu, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc r * Real.exp (-(r * u)) * Real.exp (-(b * u))
        = r * Real.exp (-((r + b) * u)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = r / (r + b) * ((r + b) * Real.exp (-((r + b) * u))) := by field_simp [hrb.ne']
  · simp [hu]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Coordinatewise minimum $E^* = \min_{i \in \iota} e_i$ of a nonempty finite family
`e : ι → ℝ`. -/
def expMin (e : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty e

/-- Function-level unfolding equation for `expMin`. -/
theorem expMin_def : expMin (ι := ι) = fun e ↦ Finset.univ.inf' Finset.univ_nonempty e := rfl

/-- Pointwise unfolding of `expMin e` as `Finset.univ.inf'`. -/
theorem expMin_eq_inf' (e : ι → ℝ) : expMin e = Finset.univ.inf' Finset.univ_nonempty e := rfl

/-- `c ≤ expMin e` iff `c ≤ e i` for every coordinate `i`. -/
@[simp, grind =]
theorem le_expMin_iff {c : ℝ} {e : ι → ℝ} : c ≤ expMin e ↔ ∀ i, c ≤ e i := by simp [expMin_eq_inf']

/-- `c < expMin e` iff `c < e i` for every coordinate `i`. -/
@[simp, grind =]
theorem lt_expMin_iff {c : ℝ} {e : ι → ℝ} : c < expMin e ↔ ∀ i, c < e i := by simp [expMin_eq_inf']

/-- `expMin e` is bounded above by every coordinate `e i`. -/
theorem expMin_le (e : ι → ℝ) (i : ι) : expMin e ≤ e i := Finset.inf'_le e (Finset.mem_univ i)

/-- Continuity of `expMin`. -/
@[fun_prop]
theorem continuous_expMin : Continuous (expMin (ι := ι)) := by
  have heq : expMin (ι := ι) = Finset.univ.inf' Finset.univ_nonempty (fun i (e : ι → ℝ) ↦ e i) :=
    funext fun e ↦ (Finset.inf'_apply Finset.univ_nonempty (fun i (e' : ι → ℝ) ↦ e' i) e).symm
  rw [heq]; exact Continuous.finset_inf' Finset.univ_nonempty fun i _ ↦ continuous_apply i

/-- Measurability of `expMin`. -/
@[fun_prop]
theorem measurable_expMin : Measurable (expMin (ι := ι)) := continuous_expMin.measurable

/-- Residual excess vector $(e_i - E^*)_{i \in \iota}$ in `EuclideanSpace ℝ ι`. -/
noncomputable def expExcess (e : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ e i - expMin e

/-- Function-level unfolding equation for `expExcess`. -/
theorem expExcess_def : expExcess (ι := ι) = fun e ↦ WithLp.toLp 2 fun i ↦ e i - expMin e := rfl

/-- Coordinate evaluation of `expExcess`. -/
@[simp, grind =]
theorem expExcess_apply (e : ι → ℝ) (i : ι) : expExcess e i = e i - expMin e := rfl

/-- Continuity of `expExcess`. -/
@[fun_prop]
theorem continuous_expExcess : Continuous (expExcess (ι := ι)) := by
  rw [expExcess_def]
  exact (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (continuous_apply i).sub continuous_expMin)

/-- Measurability of `expExcess`. -/
@[fun_prop]
theorem measurable_expExcess : Measurable (expExcess (ι := ι)) := continuous_expExcess.measurable

private lemma expMin_eq_of_mem_strictArgminSet {i : ι} {e : ι → ℝ} (he : e ∈ strictArgminSet i) :
    expMin e = e i := by
  refine le_antisymm (expMin_le e i) (le_expMin_iff.mpr fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · exact (he j hji).le

omit [Nonempty ι] in
private lemma pi_expMeasure_eq_coord_zero {a : ι → ℝ} (ha : ∀ k, 0 < a k) {i j : ι}
    (hij : i ≠ j) : (Measure.pi fun k ↦ expMeasure (a k)) {e | e i = e j} = 0 := by
  let μ : ∀ k, Measure ℝ := fun k ↦ expMeasure (a k)
  let instProb (k : ι) : IsProbabilityMeasure (μ k) := isProbabilityMeasure_expMeasure (ha k)
  have hmp := TauCeti.measurePreserving_eval_pair μ hij.symm
  have hpre : {e : ι → ℝ | e i = e j} =
      (fun e : ι → ℝ ↦ (e j, e i)) ⁻¹' {z : ℝ × ℝ | z.2 = z.1} := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_eq_fun measurable_snd measurable_fst),
    hmp.map_eq]
  exact Measure.prod_graph_eq_zero (μ := μ j) (ν := μ i) measurable_id

private lemma pi_expMeasure_compl_iUnion_strictArgminSet {a : ι → ℝ} (ha : ∀ k, 0 < a k) :
    (Measure.pi fun k ↦ expMeasure (a k)) (⋃ i : ι, strictArgminSet i)ᶜ = 0 := by
  have hsub : (⋃ i : ι, strictArgminSet i)ᶜ ⊆
      ⋃ (i : ι) (j : {j : ι // j ≠ i}), {e : ι → ℝ | e i = e j.1} := by
    intro e he
    simp only [mem_compl_iff, mem_iUnion, strictArgminSet, mem_ofPred_eq, not_exists,
      not_forall, not_lt] at he
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
    obtain ⟨j, hjne, hle⟩ := he i₀
    exact mem_iUnion.mpr ⟨i₀, mem_iUnion.mpr ⟨⟨j, hjne⟩,
      le_antisymm (hi₀ j (Finset.mem_univ j)) hle⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun i ↦
    measure_iUnion_null fun j ↦ pi_expMeasure_eq_coord_zero ha j.2.symm)

private lemma strictArgminSet_ae_eq_argmin {a : ι → ℝ} (ha : ∀ k, 0 < a k) (i : ι) :
    (strictArgminSet i : Set (ι → ℝ)) =ᵐ[Measure.pi fun k ↦ expMeasure (a k)]
      {e : ι → ℝ | e i = expMin e} := by
  have hae_ne : ∀ᵐ e ∂(Measure.pi fun k ↦ expMeasure (a k)), ∀ j : {j : ι // j ≠ i},
      e i ≠ e j.1 := by
    rw [ae_all_iff]
    exact fun j ↦ ae_iff.mpr (by simpa using pi_expMeasure_eq_coord_zero ha j.2.symm)
  filter_upwards [hae_ne] with e hne
  exact ⟨fun he ↦ (expMin_eq_of_mem_strictArgminSet he).symm,
    fun hmin j hj ↦ lt_of_le_of_ne (hmin ▸ expMin_le e j) (hne ⟨j, hj⟩)⟩

section DecidableJointLaw

variable [DecidableEq ι]

private lemma map_restrict_strictArgminSet_split {a : ι → ℝ} (ha : ∀ k, 0 < a k) (i : ι) :
    (((Measure.pi fun k ↦ expMeasure (a k)).restrict (strictArgminSet i)).map
      (fun e : ι → ℝ ↦ (e i, fun j : {j : ι // j ≠ i} ↦ e j.1 - e i))) =
      ENNReal.ofReal (a i / ∑ k, a k) •
        (expMeasure (∑ k, a k)).prod
          (Measure.pi fun j : {j : ι // j ≠ i} ↦ expMeasure (a j.1)) := by
  let μ : ∀ k, Measure ℝ := fun k ↦ expMeasure (a k)
  let instProb (k : ι) : IsProbabilityMeasure (μ k) := isProbabilityMeasure_expMeasure (ha k)
  let ν : Measure ({j : ι // j ≠ i} → ℝ) := Measure.pi fun j : {j : ι // j ≠ i} ↦ μ j.1
  have hsum_pos : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  let instProbSum : IsProbabilityMeasure (expMeasure (∑ k, a k)) :=
    isProbabilityMeasure_expMeasure hsum_pos
  have hB_nonneg : 0 ≤ ∑ j : {j : ι // j ≠ i}, a j.1 := Finset.sum_nonneg fun j _ ↦ (ha j.1).le
  have hsum_split : a i + ∑ j : {j : ι // j ≠ i}, a j.1 = ∑ k, a k := by
    rw [(Finset.sum_subtype (Finset.univ.erase i) (fun k ↦ by simp) a).symm,
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hmeas_split :
      Measurable (fun e : ι → ℝ ↦ (e i, fun j : {j : ι // j ≠ i} ↦ e j.1 - e i)) := by fun_prop
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hmeas_split (hA.prod hB),
    Measure.restrict_apply (hmeas_split (hA.prod hB))]
  have hmp := TauCeti.measurePreserving_piSplitAt μ i
  let S_prod : Set (ℝ × ({j : ι // j ≠ i} → ℝ)) :=
    {p | p.1 ∈ A ∧ (∀ j, p.1 < p.2 j) ∧ (fun j ↦ p.2 j - p.1) ∈ B}
  have hS_prod_meas : MeasurableSet S_prod := by
    have h2 : MeasurableSet {p : ℝ × ({j : ι // j ≠ i} → ℝ) | ∀ j, p.1 < p.2 j} := by
      rw [show {p : ℝ × ({j : ι // j ≠ i} → ℝ) | ∀ j, p.1 < p.2 j} =
        ⋂ j : {j : ι // j ≠ i}, {p | p.1 < p.2 j} by ext p; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_fst hA).inter (h2.inter ((by fun_prop :
      Measurable fun p : ℝ × ({j : ι // j ≠ i} → ℝ) ↦ fun j ↦ p.2 j - p.1) hB))
  have hpre_eq : (fun e : ι → ℝ ↦ (e i, fun j : {j : ι // j ≠ i} ↦ e j.1 - e i)) ⁻¹' (A ×ˢ B) ∩
      strictArgminSet i = (Equiv.piSplitAt i fun _ ↦ ℝ) ⁻¹' S_prod := by
    ext e
    simp only [mem_inter_iff, mem_preimage, mem_prod, strictArgminSet, mem_ofPred_eq,
      Equiv.piSplitAt_apply, S_prod, Subtype.forall]
    tauto
  rw [hpre_eq, ← Measure.map_apply hmp.measurable hS_prod_meas, hmp.map_eq,
    Measure.prod_apply hS_prod_meas]
  have h_inner_ae : ∀ᵐ u ∂μ i,
      ν (Prod.mk u ⁻¹' S_prod) =
        A.indicator (fun u ↦ ENNReal.ofReal
          (Real.exp (-((∑ j : {j : ι // j ≠ i}, a j.1) * u))) * ν B) u := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (a i)] with u hu
    by_cases huA : u ∈ A
    · rw [Set.indicator_of_mem huA]
      let shiftU : ({j : ι // j ≠ i} → ℝ) → ({j : ι // j ≠ i} → ℝ) := fun w j ↦ w j - u
      have hmeas_shift : Measurable shiftU := by fun_prop
      have hsec : Prod.mk u ⁻¹' S_prod =
          shiftU ⁻¹' B ∩ Set.univ.pi (fun _ : {j : ι // j ≠ i} ↦ Ioi u) := by
        ext w; simp [S_prod, shiftU, huA, and_comm]
      rw [hsec, ← Measure.restrict_apply (μ := ν) (hmeas_shift hB),
        ← Measure.map_apply hmeas_shift hB]
      have hrest : (ν.restrict (Set.univ.pi fun _ : {j : ι // j ≠ i} ↦ Ioi u)).map shiftU =
          ENNReal.ofReal (Real.exp (-((∑ j : {j : ι // j ≠ i}, a j.1) * u))) • ν := by
        rw [Measure.restrict_pi_pi]
        change (Measure.pi fun j : {j : ι // j ≠ i} ↦ (μ j.1).restrict (Ioi u)).map
          (fun w j ↦ w j - u) = _
        rw [Measure.pi_map_pi (fun _ ↦ (by fun_prop : Measurable fun x : ℝ ↦ x - u).aemeasurable)]
        have hcoord_eq : (fun j : {j : ι // j ≠ i} ↦
            ((μ j.1).restrict (Ioi u)).map (fun x ↦ x - u)) =
            fun j ↦ ENNReal.ofReal (Real.exp (-(a j.1 * u))) • μ j.1 :=
          funext fun j ↦ map_sub_restrict_Ioi_expMeasure (ha j.1) hu.le
        let _ (j : {j : ι // j ≠ i}) :
            IsFiniteMeasure (ENNReal.ofReal (Real.exp (-(a j.1 * u))) • μ j.1) := ⟨by simp⟩
        rw [hcoord_eq]; refine Measure.pi_eq fun s hs ↦ ?_
        dsimp only [ν]
        simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]
        congr 1; rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
        congr 1; rw [Finset.sum_neg_distrib, Finset.sum_mul]
      rw [hrest, smul_apply, smul_eq_mul]
    · rw [Set.indicator_of_notMem huA]
      have hsec : Prod.mk u ⁻¹' S_prod = ∅ := by ext w; simp [S_prod, huA]
      rw [hsec, measure_empty]
  rw [lintegral_congr_ae h_inner_ae, lintegral_indicator hA]
  have hmeas_w : Measurable fun u : ℝ ↦
      ENNReal.ofReal (Real.exp (-((∑ j : {j : ι // j ≠ i}, a j.1) * u))) :=
    (measurable_const.mul measurable_id).neg.exp.ennreal_ofReal
  rw [lintegral_mul_const _ hmeas_w, ← withDensity_apply _ hA]
  dsimp only [μ]
  rw [withDensity_exp_neg_mul_expMeasure (ha i) hB_nonneg, hsum_split,
    smul_apply, smul_eq_mul, smul_apply, Measure.prod_prod, smul_eq_mul, mul_assoc]

/-- On `{e | e k = expMin e}`, the off-`k` residual excesses `(e j - expMin e)_{j ≠ k}` have joint
law `(a k / ∑ i, a i) • ∏_{j ≠ k} expMeasure (a j)`. -/
theorem pi_expMeasure_excess_inter_argmin_eq {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι)
    {C : Set ({j : ι // j ≠ k} → ℝ)} (hC : MeasurableSet C) :
    (Measure.pi fun i ↦ expMeasure (a i))
        ({e | (fun j : {j : ι // j ≠ k} ↦ e j.1 - expMin e) ∈ C} ∩ {e | e k = expMin e}) =
      ENNReal.ofReal (a k / ∑ i, a i) *
        (Measure.pi fun j : {j : ι // j ≠ k} ↦ expMeasure (a j.1)) C := by
  let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ (i : ι) := isProbabilityMeasure_expMeasure (ha i)
  have hae_inter : (((fun e : ι → ℝ ↦ (e k, fun j : {j // j ≠ k} ↦ e j.1 - e k)) ⁻¹'
      (Set.univ ×ˢ C) ∩ strictArgminSet k) : Set (ι → ℝ)) =ᵐ[Measure.pi fun i ↦ expMeasure (a i)]
      ({e | (fun j : {j : ι // j ≠ k} ↦ e j.1 - expMin e) ∈ C} ∩ {e | e k = expMin e}) := by
    filter_upwards [strictArgminSet_ae_eq_argmin ha k] with e he
    have hiff : e ∈ strictArgminSet k ↔ e k = expMin e := he
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hmin := hiff.mp h2; exact ⟨by simpa [hmin] using h1, hmin⟩
    · exact ⟨by simpa [h2] using h1, hiff.mpr h2⟩
  rw [← measure_congr hae_inter]
  have hrect := congrArg (fun ν ↦ ν (Set.univ ×ˢ C)) (map_restrict_strictArgminSet_split ha k)
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hC),
    Measure.restrict_apply ((by fun_prop :
      Measurable fun e : ι → ℝ ↦ (e k, fun j : {j : ι // j ≠ k} ↦ e j.1 - e k))
      (MeasurableSet.univ.prod hC))] at hrect
  simpa [Measure.prod_prod] using hrect

/-- **Joint law of the minimum and residual excesses**: under `∏ i, expMeasure (a i)` (`0 < a i`),
`(expMin e, expExcess e)` has law `(expMeasure (∑ i, a i)).prod (bernoulliExpMeasure a)` for every
nonempty finite `ι`. -/
theorem map_expMin_expExcess_pi_expMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (Measure.pi fun i ↦ expMeasure (a i)).map (fun e ↦ (expMin e, expExcess e)) =
      (expMeasure (∑ i, a i)).prod (bernoulliExpMeasure a) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun i ↦ expMeasure (a i)
  let _ (i : ι) := isProbabilityMeasure_expMeasure (ha i)
  let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  have hdecomp : μ = ∑ i : ι, μ.restrict (strictArgminSet i) := by
    calc μ = μ.restrict (⋃ i : ι, strictArgminSet i) :=
          (Measure.restrict_eq_self_of_ae_mem
            (ae_iff.mpr (pi_expMeasure_compl_iUnion_strictArgminSet ha))).symm
      _ = μ.restrict (⋃ i ∈ (Finset.univ : Finset ι), strictArgminSet i) := by simp
      _ = ∑ i : ι, μ.restrict (strictArgminSet i) := by
          rw [Measure.restrict_biUnion_finset
            (fun i _ j _ hij ↦ pairwise_disjoint_strictArgminSet hij) measurableSet_strictArgminSet,
            Measure.sum_fintype]
          exact Finset.sum_coe_sort Finset.univ fun i ↦ μ.restrict (strictArgminSet i)
  have hmeas_pair : Measurable (fun e : ι → ℝ ↦ (expMin e, expExcess e)) :=
    measurable_expMin.prodMk measurable_expExcess
  change μ.map (fun e ↦ (expMin e, expExcess e)) = _
  rw [hdecomp, Measure.map_finset_sum' hmeas_pair.aemeasurable, bernoulliExpMeasure_eq_sum,
    prod_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let insZero (y : {j : ι // j ≠ i} → ℝ) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun k ↦ if hk : k = i then 0 else y ⟨k, hk⟩
  have hmeas_ins : Measurable insZero := by
    refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp (measurable_pi_iff.mpr ?_)
    intro k; by_cases hki : k = i
    · subst hki; simpa only [↓reduceDIte] using measurable_const
    · simpa only [dite_eq_right hki] using (measurable_pi_apply (⟨k, hki⟩ : {j : ι // j ≠ i}))
  have hcongr : ((μ.restrict (strictArgminSet i)).map (fun e ↦ (expMin e, expExcess e))) =
      ((μ.restrict (strictArgminSet i)).map
        (fun e ↦ (e i, fun j : {j : ι // j ≠ i} ↦ e j.1 - e i))).map (Prod.map id insZero) := by
    symm; rw [Measure.map_map (measurable_id.prodMap hmeas_ins) (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_strictArgminSet i)] with e he
    have hmin := expMin_eq_of_mem_strictArgminSet he
    refine Prod.ext hmin.symm (by ext k; by_cases hki : k = i <;> simp [insZero, hki, hmin])
  rw [hcongr, map_restrict_strictArgminSet_split ha i,
    Measure.map_smul _ (measurable_id.prodMap hmeas_ins).aemeasurable,
    ← Measure.map_prod_map _ _ measurable_id hmeas_ins, Measure.map_id, prod_smul_right_measure]
  congr 2
  have hmp := TauCeti.measurePreserving_piSplitAt (fun k ↦ expMeasure (a k)) i
  have hsnd : (Measure.pi fun j : {j : ι // j ≠ i} ↦ expMeasure (a j.1)) =
      μ.map (fun e : ι → ℝ ↦ fun j : {j : ι // j ≠ i} ↦ e j.1) := by
    calc (Measure.pi fun j : {j : ι // j ≠ i} ↦ expMeasure (a j.1))
        = ((expMeasure (a i)).prod
            (Measure.pi fun j : {j : ι // j ≠ i} ↦ expMeasure (a j.1))).map Prod.snd := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
      _ = (μ.map (Equiv.piSplitAt i fun _ ↦ ℝ)).map Prod.snd := by rw [← hmp.map_eq]
      _ = μ.map (fun e : ι → ℝ ↦ fun j : {j : ι // j ≠ i} ↦ e j.1) := by
          rw [Measure.map_map measurable_snd hmp.measurable]; rfl
  rw [hsnd, Measure.map_map hmeas_ins (by fun_prop)]
  refine congrArg (fun f ↦ μ.map f) ?_
  funext e; ext k; by_cases hki : k = i <;> simp [insZero, hki]

/-- Random-variable joint law of the minimum and residual excesses: for mutually independent
`E i ~ expMeasure (a i)`
(`0 < a i`), `(expMin (E · ω), expExcess (E · ω))` has joint law
`(expMeasure (∑ i, a i)).prod (bernoulliExpMeasure a)`. -/
theorem hasLaw_expMin_expExcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ι → Ω → ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) (h_indep : iIndepFun E P)
    (hE : ∀ i, HasLaw (E i) (expMeasure (a i)) P) :
    HasLaw (fun ω ↦ (expMin (fun i ↦ E i ω), expExcess (fun i ↦ E i ω)))
      ((expMeasure (∑ i, a i)).prod (bernoulliExpMeasure a)) P := by
  let i₀ : ι := Classical.arbitrary ι
  let _ := isProbabilityMeasure_expMeasure (ha i₀)
  let _ : IsProbabilityMeasure P := (hE i₀).isProbabilityMeasure
  exact (HasLaw.mk (measurable_expMin.prodMk measurable_expExcess).aemeasurable
    (map_expMin_expExcess_pi_expMeasure ha)).comp (h_indep.hasLaw_pi hE)

/-- Independence of `expMin (E · ω)` and `expExcess (E · ω)` for mutually independent
`E i ~ expMeasure (a i)` (`0 < a i`), together with both marginal laws. -/
theorem indepFun_expMin_expExcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ι → Ω → ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) (h_indep : iIndepFun E P)
    (hE : ∀ i, HasLaw (E i) (expMeasure (a i)) P) :
    HasLaw (fun ω ↦ expMin (fun i ↦ E i ω)) (expMeasure (∑ i, a i)) P ∧
      HasLaw (fun ω ↦ expExcess (fun i ↦ E i ω)) (bernoulliExpMeasure a) P ∧
      IndepFun (fun ω ↦ expMin (fun i ↦ E i ω)) (fun ω ↦ expExcess (fun i ↦ E i ω)) P := by
  let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ := isProbabilityMeasure_bernoulliExpMeasure ha
  have hjoint := hasLaw_expMin_expExcess ha h_indep hE
  let _ : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  have hfst := (measurePreserving_fst (μ := expMeasure (∑ i, a i))
    (ν := bernoulliExpMeasure a)).hasLaw.comp hjoint
  have hsnd := (measurePreserving_snd (μ := expMeasure (∑ i, a i))
    (ν := bernoulliExpMeasure a)).hasLaw.comp hjoint
  exact ⟨hfst, hsnd, (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr hjoint⟩

/-- **Additive reconstruction identity** (measure form): adding an independent scalar
`expMeasure (∑ i, a i)` shift to every coordinate of `bernoulliExpMeasure a` recovers
`∏ i, expMeasure (a i)`. -/
theorem map_add_prod_expMeasure_bernoulliExpMeasure {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ((expMeasure (∑ i, a i)).prod (bernoulliExpMeasure a)).map (fun p i ↦ p.1 + p.2 i) =
      Measure.pi fun i ↦ expMeasure (a i) := by
  rw [← map_expMin_expExcess_pi_expMeasure ha,
    Measure.map_map measurable_shiftAdd (measurable_expMin.prodMk measurable_expExcess),
    show (fun p : ℝ × EuclideanSpace ℝ ι ↦ fun i : ι ↦ p.1 + p.2 i) ∘
      (fun e : ι → ℝ ↦ (expMin e, expExcess e)) = id by funext e i; simp [expExcess_apply],
    Measure.map_id]

/-- Random-variable additive reconstruction identity: if `EBar ~ expMeasure (∑ i, a i)` and
`Z ~ bernoulliExpMeasure a` are independent (`0 < a i`), then `ω ↦ fun i ↦ EBar ω + Z ω i` has law
`Measure.pi fun i ↦ expMeasure (a i)`. -/
theorem hasLaw_add_bernoulliExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {EBar : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ ι} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hEBar : HasLaw EBar (expMeasure (∑ i, a i)) P) (hZ : HasLaw Z (bernoulliExpMeasure a) P)
    (h_indep : IndepFun EBar Z P) :
    HasLaw (fun ω i ↦ EBar ω + Z ω i) (Measure.pi fun i ↦ expMeasure (a i)) P := by
  let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ : IsProbabilityMeasure P := hEBar.isProbabilityMeasure
  exact (HasLaw.mk measurable_shiftAdd.aemeasurable
    (map_add_prod_expMeasure_bernoulliExpMeasure ha)).comp (h_indep.hasLaw_prod hEBar hZ)

/-- Conditional generalized Bernoulli law: for `[Nontrivial ι]`
and `0 < a i`, conditioning `genBernoulliMeasure (fun i ↦ a i / ∑ m, a m)` on `{b | b k = 0}` and
restricting to `{j : ι // j ≠ k}` yields
`genBernoulliMeasure (fun j : {j // j ≠ k} ↦ a j.1 / ∑ m : {j // j ≠ k}, a m.1)`. -/
theorem cond_genBernoulliMeasure_coord_eq_zero [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (k : ι) :
    (ProbabilityTheory.cond (genBernoulliMeasure fun i ↦ a i / ∑ m, a m) {b | b k = 0}).map
      (fun b ↦ WithLp.toLp 2 fun j : {j : ι // j ≠ k} ↦ b j.1) =
      genBernoulliMeasure
        (fun j : {j : ι // j ≠ k} ↦ a j.1 / ∑ m : {j // j ≠ k}, a m.1) := by
  have hne_sub : Nonempty {j : ι // j ≠ k} := let ⟨j, hj⟩ := exists_ne k; ⟨⟨j, hj⟩⟩
  have hsum_all : 0 < ∑ m, a m := Finset.sum_pos (fun m _ ↦ ha m) Finset.univ_nonempty
  have hsum_sub : 0 < ∑ m : {j : ι // j ≠ k}, a m.1 :=
    Finset.sum_pos (fun m _ ↦ ha m.1) Finset.univ_nonempty
  let proj : EuclideanSpace ℝ ι → EuclideanSpace ℝ {j : ι // j ≠ k} :=
    fun b ↦ WithLp.toLp 2 fun j ↦ b j.1
  have hmeas_proj : Measurable proj :=
    (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ by fun_prop)
  have hmeas_ev : MeasurableSet {b : EuclideanSpace ℝ ι | b k = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hk_notMem : EuclideanSpace.single k (1 : ℝ) ∉ {b : EuclideanSpace ℝ ι | b k = 0} := by simp
  have hm_mem (m : {j : ι // j ≠ k}) :
      EuclideanSpace.single m.1 (1 : ℝ) ∈ {b : EuclideanSpace ℝ ι | b k = 0} := by
    change (EuclideanSpace.single m.1 (1 : ℝ) : ι → ℝ) k = 0
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne m.2.symm]
  have hdrop (S : Set (EuclideanSpace ℝ ι)) (hkS : EuclideanSpace.single k (1 : ℝ) ∉ S) :
      (∑ i : ι, ENNReal.ofReal (a i / ∑ m, a m) *
        S.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (EuclideanSpace.single i (1 : ℝ))) =
      ∑ m : {j : ι // j ≠ k}, ENNReal.ofReal (a m.1 / ∑ n, a n) *
        S.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (EuclideanSpace.single m.1 (1 : ℝ)) := by
    let g (i : ι) : ℝ≥0∞ := ENNReal.ofReal (a i / ∑ m, a m) *
      S.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (EuclideanSpace.single i (1 : ℝ))
    calc ∑ i : ι, g i = g k + ∑ i ∈ Finset.univ.erase k, g i :=
          (Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)).symm
      _ = ∑ i ∈ Finset.univ.erase k, g i := by simp [g, Set.indicator_of_notMem hkS]
      _ = ∑ m : {j : ι // j ≠ k}, g m.1 :=
          Finset.sum_subtype (Finset.univ.erase k) (fun _ ↦ by simp) g
  have hev_prob : (genBernoulliMeasure fun i ↦ a i / ∑ m, a m) {b | b k = 0} =
      ENNReal.ofReal ((∑ m : {j : ι // j ≠ k}, a m.1) / ∑ m, a m) := by
    rw [genBernoulliMeasure_apply _ hmeas_ev, hdrop _ hk_notMem]
    have h_ind (m : {j : ι // j ≠ k}) :
        ({b : EuclideanSpace ℝ ι | b k = 0}).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
          (EuclideanSpace.single m.1 (1 : ℝ)) = 1 := Set.indicator_of_mem (hm_mem m) _
    simp_rw [h_ind, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ div_nonneg (ha m.1).le hsum_all.le,
      ← Finset.sum_div]
  ext s hs
  rw [Measure.map_apply hmeas_proj hs, ProbabilityTheory.cond_apply hmeas_ev, hev_prob,
    genBernoulliMeasure_apply _ (hmeas_ev.inter (hmeas_proj hs)), genBernoulliMeasure_apply _ hs,
    hdrop ({b : EuclideanSpace ℝ ι | b k = 0} ∩ proj ⁻¹' s) (fun h ↦ hk_notMem h.1),
    Finset.mul_sum]
  have hratio_pos : 0 < (∑ m : {j : ι // j ≠ k}, a m.1) / ∑ m, a m := div_pos hsum_sub hsum_all
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hproj_single : proj (EuclideanSpace.single j.1 (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) :=
    by ext ⟨m, _⟩; simp [proj, PiLp.single_apply, Subtype.ext_iff]
  have hmem_iff : EuclideanSpace.single j.1 (1 : ℝ) ∈
      {b : EuclideanSpace ℝ ι | b k = 0} ∩ proj ⁻¹' s ↔ EuclideanSpace.single j (1 : ℝ) ∈ s :=
    ⟨fun h ↦ hproj_single ▸ h.2, fun h ↦ ⟨hm_mem j, by simpa [hproj_single] using h⟩⟩
  have hind_eq : ({b : EuclideanSpace ℝ ι | b k = 0} ∩ proj ⁻¹' s).indicator
      (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (EuclideanSpace.single j.1 (1 : ℝ)) =
      s.indicator (1 : EuclideanSpace ℝ {j : ι // j ≠ k} → ℝ≥0∞)
        (EuclideanSpace.single j (1 : ℝ)) := by
    by_cases hjs : EuclideanSpace.single j (1 : ℝ) ∈ s
    · rw [Set.indicator_of_mem (hmem_iff.mpr hjs), Set.indicator_of_mem hjs]; rfl
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hjs), Set.indicator_of_notMem hjs]
  rw [hind_eq, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hratio_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hratio_pos.le)]
  congr 2; field_simp [hsum_all.ne', hsum_sub.ne']

/-- Conditional generalized Bernoulli--Exponential law: for
`[Nontrivial ι]` and `0 < a i`, conditioning `(B, E)` on `{p | p.1 k = 0}` and forming
`((1 - B_j) E_j)_{j ≠ k}` yields `bernoulliExpMeasure (fun j : {j // j ≠ k} ↦ a j.1)`. -/
theorem cond_bernoulliExpMeasure_coord_eq_zero [Nontrivial ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (k : ι) :
    (ProbabilityTheory.cond ((genBernoulliMeasure fun i ↦ a i / ∑ m, a m).prod
        (Measure.pi fun i ↦ expMeasure (a i))) {p | p.1 k = 0}).map
      (fun p ↦ WithLp.toLp 2 fun j : {j : ι // j ≠ k} ↦ (1 - p.1 j.1) * p.2 j.1) =
      bernoulliExpMeasure (fun j : {j : ι // j ≠ k} ↦ a j.1) := by
  let μB := genBernoulliMeasure fun i ↦ a i / ∑ m, a m
  let μE := Measure.pi fun i ↦ expMeasure (a i)
  have hsum_all : 0 < ∑ m, a m := Finset.sum_pos (fun m _ ↦ ha m) Finset.univ_nonempty
  let _ : IsProbabilityMeasure μB :=
    isProbabilityMeasure_genBernoulliMeasure (fun i ↦ div_nonneg (ha i).le hsum_all.le)
      (by rw [← Finset.sum_div, div_self hsum_all.ne'])
  let _ (i : ι) := isProbabilityMeasure_expMeasure (ha i)
  have hcond_prod : ProbabilityTheory.cond (μB.prod μE) {p | p.1 k = 0} =
      (ProbabilityTheory.cond μB {b | b k = 0}).prod μE := by
    rw [show {p : EuclideanSpace ℝ ι × (ι → ℝ) | p.1 k = 0} =
      {b : EuclideanSpace ℝ ι | b k = 0} ×ˢ Set.univ by ext p; simp,
      ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.restrict_prod_eq_prod_univ, Measure.prod_smul_left]
  let projB : EuclideanSpace ℝ ι → EuclideanSpace ℝ {j : ι // j ≠ k} :=
    fun b ↦ WithLp.toLp 2 fun j ↦ b j.1
  let projE : (ι → ℝ) → ({j : ι // j ≠ k} → ℝ) := fun e j ↦ e j.1
  have hmeas_projB : Measurable projB :=
    (EuclideanSpace.equiv _ ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hmeas_projE : Measurable projE := by fun_prop
  have hmp := TauCeti.measurePreserving_piSplitAt (fun i ↦ expMeasure (a i)) k
  have hmap_projE : μE.map projE = Measure.pi fun j : {j : ι // j ≠ k} ↦ expMeasure (a j.1) := by
    calc μE.map projE = (μE.map (Equiv.piSplitAt k fun _ ↦ ℝ)).map Prod.snd := by
          rw [Measure.map_map measurable_snd hmp.measurable]; rfl
      _ = ((expMeasure (a k)).prod (Measure.pi fun j : {j // j ≠ k} ↦ expMeasure (a j.1))).map
          Prod.snd := by rw [hmp.map_eq]
      _ = Measure.pi fun j : {j : ι // j ≠ k} ↦ expMeasure (a j.1) := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hfactor : (fun p : EuclideanSpace ℝ ι × (ι → ℝ) ↦
      WithLp.toLp 2 fun j : {j : ι // j ≠ k} ↦ (1 - p.1 j.1) * p.2 j.1) =
      (fun q : EuclideanSpace ℝ {j : ι // j ≠ k} × ({j : ι // j ≠ k} → ℝ) ↦
        WithLp.toLp 2 fun j ↦ (1 - q.1 j) * q.2 j) ∘ Prod.map projB projE := rfl
  rw [hcond_prod, hfactor,
    ← Measure.map_map measurable_bernoulliExpCombine (hmeas_projB.prodMap hmeas_projE),
    ← Measure.map_prod_map _ _ hmeas_projB hmeas_projE,
    cond_genBernoulliMeasure_coord_eq_zero ha k, hmap_projE, bernoulliExpMeasure_def]

end DecidableJointLaw

/-- Under `∏ i, expMeasure (a i)` (`0 < a i`), the event `{e | e k = expMin e}` that coordinate `k`
attains the minimum has probability `a k / ∑ i, a i`. -/
theorem pi_expMeasure_argmin_eq {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι) :
    (Measure.pi fun i ↦ expMeasure (a i)) {e | e k = expMin e} =
      ENNReal.ofReal (a k / ∑ i, a i) := by
  classical
  let _ := isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  let _ (i : ι) := isProbabilityMeasure_expMeasure (ha i)
  rw [← measure_congr (strictArgminSet_ae_eq_argmin ha k)]
  have huniv := congrArg (fun ν ↦ ν Set.univ) (map_restrict_strictArgminSet_split ha k)
  rw [Measure.map_apply (by fun_prop) .univ] at huniv; simpa using huniv

end ExponentialMinExcess

end Papers.arxiv_2310_17123
