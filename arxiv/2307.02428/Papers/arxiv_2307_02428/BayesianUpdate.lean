module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miles Bakenhus, Sonja Petrović, "Sampling
   lattice points in a polytope: a Bayesian biased algorithm with random updates",
   arXiv:2307.02428 (v1), https://arxiv.org/abs/2307.02428, DOI:
   https://doi.org/10.2140/astat.2024.15.61. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2307_02428.Fiber
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Measurability
public import TauCeti.Probability.Distributions.Poisson.Measurability
public import TauCeti.Probability.Distributions.Skellam.Basic
public import TauCeti.Probability.Distributions.Skellam.Transforms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Poisson

/-!
# Multivariate Skellam Move Laws, Gamma–Poisson Conjugacy, and Bayesian Update Loops

Under standard Lean axioms, this module formalizes the probabilistic model, Gamma–Poisson
conjugacy, and parameter-updating sampling loops of `arXiv:2307.02428v1` (*Sampling lattice points
in a polytope: a Bayesian biased algorithm with random updates*, by Miles Bakenhus and Sonja
Petrović):

- **Multivariate Skellam move law**: `skellamVecMeasure` as a product of independent Skellam laws
  on `k → ℤ`, its probability-measure instance, strict positivity of singleton probabilities for
  positive rates (`skellamVecMeasure_singleton_pos`), coordinate integrability
  (`integrable_coord_skellamVecMeasure`), coordinate mean (`integral_skellamVecMeasure`), and
  coordinate variance (`variance_skellamVecMeasure`).
- **Bayesian Gamma–Poisson conjugacy**: the i.i.d. Poisson batch likelihood kernel
  `poissonBatchKernel`, the conjugate Gamma posterior kernel `gammaPosteriorKernel` (Markov and
  finite for strictly positive prior parameters via `isMarkovKernel_gammaPosteriorKernel` and
  `isFiniteKernel_gammaPosteriorKernel`), almost-everywhere equality with the disintegration
  posterior (`posterior_poissonBatchKernel_gammaMeasure`), and the posterior mean rate formula
  (`integral_gammaPosteriorKernel`).
- **Fiber sampling loop (\textsc{Sample})**: `SampleState`, `SampleState.ratesPlus`,
  `SampleState.ratesMinus`, `isAcceptedMove`, `sampleSingleStep`, `sampleStateAt`, and
  `sampleLoop`, together with monotone discovery (`subset_discovered_sampleLoop`), fiber invariance
  (`discovered_sampleLoop_subset_fiber`), exact membership (`mem_discovered_sampleLoop_iff`),
  sample-count rate updates (`betaPlus_sampleLoop`, `betaMinus_sampleLoop`), stagnation invariance
  (`sampleLoop_eq_of_discovered_eq`), and parameter positivity (`pos_of_sampleLoop`).
- **Parameter update loop (\textsc{Update}) and centroid identities**: `updateLoop`,
  `updateStateAt`, discovery and positivity invariants (`subset_discovered_updateLoop`,
  `discovered_updateLoop_subset_fiber`, `pos_of_updateLoop`), closed-form rate denominators
  (`beta_updateLoop_eq`), signed move-sum identities (`alphaPlus_sub_alphaMinus_updateLoop`,
  `ratesPlus_sub_ratesMinus_updateLoop`, `ratesPlus_sub_ratesMinus_updateLoop_symmetric`),
  conditional expectation formulas (`integral_candidate_skellamVecMeasure`,
  `integral_candidate_sampleState`, `integral_candidate_updateLoop`,
  `integral_candidate_updateLoop_symmetric`), and a twisted-cubic benchmark witness
  (`twistedCubic_sampleSingleStep_connects`).

## Main declarations

- `skellamVecMeasure`, `skellamVecMeasure_singleton_pos`, `integrable_coord_skellamVecMeasure`,
  `integral_skellamVecMeasure`, `variance_skellamVecMeasure`
- `poissonBatchKernel`, `gammaPosteriorKernel`, `isMarkovKernel_gammaPosteriorKernel`,
  `isFiniteKernel_gammaPosteriorKernel`, `posterior_poissonBatchKernel_gammaMeasure`,
  `integral_gammaPosteriorKernel`
- `SampleState`, `SampleState.ratesPlus`, `SampleState.ratesMinus`, `isAcceptedMove`,
  `sampleSingleStep`, `sampleStateAt`, `sampleLoop`, `subset_discovered_sampleLoop`,
  `discovered_sampleLoop_subset_fiber`, `mem_discovered_sampleLoop_iff`, `betaPlus_sampleLoop`,
  `betaMinus_sampleLoop`, `sampleLoop_eq_of_discovered_eq`, `pos_of_sampleLoop`
- `updateLoop`, `updateStateAt`, `acceptedMoveCoord`, `subset_discovered_updateLoop`,
  `discovered_updateLoop_subset_fiber`, `pos_of_updateLoop`, `beta_updateLoop_eq`,
  `alphaPlus_sub_alphaMinus_updateLoop`, `ratesPlus_sub_ratesMinus_updateLoop`,
  `ratesPlus_sub_ratesMinus_updateLoop_symmetric`, `integral_candidate_skellamVecMeasure`,
  `integral_candidate_sampleState`, `integral_candidate_updateLoop`,
  `integral_candidate_updateLoop_symmetric`, `twistedCubic_sampleSingleStep_connects`

## Source correspondence

Formalizes the Gamma–Poisson conjugate model, the \textsc{Sample} and \textsc{Update} procedures
(Algorithms 2.1 and 2.2, `\label{alg:bfs}` and `\label{alg:ibfs}`), and the conditional
expectation identities from Section 2 (RUMBA: Random Updating Moving Bayesian Algorithm) and the
Appendix (Notation) of
`arXiv:2307.02428v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_02428

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Multivariate Skellam move law -/

/-- The multivariate Skellam distribution on `k → ℤ` with independent coordinate laws
`skellamMeasure (rPlus r) (rMinus r)`. -/
noncomputable def skellamVecMeasure {k : Type*} [Fintype k]
    (rPlus rMinus : k → ℝ≥0) : Measure (k → ℤ) :=
  Measure.pi fun r ↦ TauCeti.Probability.skellamMeasure (rPlus r) (rMinus r)

/-- Definitional equality for `skellamVecMeasure`. -/
lemma skellamVecMeasure_def {k : Type*} [Fintype k] (rPlus rMinus : k → ℝ≥0) :
    skellamVecMeasure rPlus rMinus =
      Measure.pi fun r ↦ TauCeti.Probability.skellamMeasure (rPlus r) (rMinus r) :=
  rfl

/-- Every pair of nonnegative rate vectors defines a multivariate Skellam probability measure. -/
noncomputable instance {k : Type*} [Fintype k] (rPlus rMinus : k → ℝ≥0) :
    IsProbabilityMeasure (skellamVecMeasure rPlus rMinus) := by
  rw [skellamVecMeasure_def]
  infer_instance

/-- Every integer vector `y : k → ℤ` has strictly positive singleton probability mass under
`skellamVecMeasure rPlus rMinus` whenever all coordinate rates are strictly positive. -/
theorem skellamVecMeasure_singleton_pos {k : Type*} [Fintype k]
    {rPlus rMinus : k → ℝ≥0} (hrPlus : ∀ r, 0 < rPlus r) (hrMinus : ∀ r, 0 < rMinus r)
    (y : k → ℤ) :
    0 < skellamVecMeasure rPlus rMinus {y} := by
  rw [skellamVecMeasure_def, Measure.pi_singleton, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro r _
  exact (TauCeti.Probability.skellamMeasure_singleton_pos (hrPlus r) (hrMinus r) (y r)).ne'

/-- Each real-cast coordinate `y ↦ (y r : ℝ)` is integrable under `skellamVecMeasure`. -/
theorem integrable_coord_skellamVecMeasure {k : Type*} [Fintype k]
    (rPlus rMinus : k → ℝ≥0) (r : k) :
    Integrable (fun y : k → ℤ ↦ (y r : ℝ)) (skellamVecMeasure rPlus rMinus) := by
  have hmap :
      (Measure.pi fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)).map
        (Function.eval r) =
      TauCeti.Probability.skellamMeasure (rPlus r) (rMinus r) :=
    (measurePreserving_eval
      (fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)) r).map_eq
  have hint : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 1)
      ((Measure.pi fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)).map
        (Function.eval r)) := by
    rw [hmap]
    exact TauCeti.Probability.integrable_pow_intCast_skellamMeasure (rPlus r) (rMinus r) 1
  have hcomp :
      Integrable ((fun z : ℤ ↦ (z : ℝ) ^ 1) ∘ Function.eval r)
        (Measure.pi fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_pi_apply r).aemeasurable).1 hint
  simpa [skellamVecMeasure_def, Function.comp_def] using hcomp

/-- The expected value of coordinate `r` under `skellamVecMeasure rPlus rMinus` is
`(rPlus r : ℝ) - (rMinus r : ℝ)`. -/
@[simp]
theorem integral_skellamVecMeasure {k : Type*} [Fintype k]
    (rPlus rMinus : k → ℝ≥0) (r : k) :
    ∫ y : k → ℤ, (y r : ℝ) ∂skellamVecMeasure rPlus rMinus =
      (rPlus r : ℝ) - (rMinus r : ℝ) := by
  have hmap :
      (Measure.pi fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)).map
        (Function.eval r) =
      TauCeti.Probability.skellamMeasure (rPlus r) (rMinus r) :=
    (measurePreserving_eval
      (fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)) r).map_eq
  rw [skellamVecMeasure_def, ← TauCeti.Probability.integral_intCast_skellamMeasure, ← hmap,
    integral_map (measurable_pi_apply r).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

/-- The variance of coordinate `r` under `skellamVecMeasure rPlus rMinus` is
`(rPlus r : ℝ) + (rMinus r : ℝ)`. -/
@[simp]
theorem variance_skellamVecMeasure {k : Type*} [Fintype k]
    (rPlus rMinus : k → ℝ≥0) (r : k) :
    ProbabilityTheory.variance (fun y : k → ℤ ↦ (y r : ℝ))
        (skellamVecMeasure rPlus rMinus) =
      (rPlus r : ℝ) + (rMinus r : ℝ) := by
  have hmap := (measurePreserving_eval
    (fun i : k ↦ TauCeti.Probability.skellamMeasure (rPlus i) (rMinus i)) r).map_eq
  have hvar := ProbabilityTheory.variance_map (X := (Int.cast : ℤ → ℝ))
    (Y := Function.eval r) (μ := skellamVecMeasure rPlus rMinus)
    (by fun_prop) (measurable_pi_apply r).aemeasurable
  rw [skellamVecMeasure_def] at hvar ⊢
  rw [hmap, TauCeti.Probability.variance_intCast_skellamMeasure] at hvar
  simpa [Function.comp_def] using hvar.symm

/-! ### Bayesian Gamma–Poisson conjugacy -/

/-- The Markov kernel mapping a rate `λ : ℝ` to the product of `n` independent Poisson
distributions with rate `λ.toNNReal`. -/
noncomputable def poissonBatchKernel (n : ℕ) : Kernel ℝ (Fin n → ℕ) where
  toFun lam := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.poissonMeasure lam.toNNReal
  measurable' := by
    have h :
        (fun lam : ℝ ↦
          Measure.pi fun _ : Fin n ↦ ProbabilityTheory.poissonMeasure lam.toNNReal) =
        (fun r : Fin n → ℝ≥0 ↦
          Measure.pi fun j : Fin n ↦ ProbabilityTheory.poissonMeasure (r j)) ∘
        (fun lam (_ : Fin n) ↦ lam.toNNReal) :=
      rfl
    rw [h]
    exact TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_real_toNNReal)

/-- Evaluation of `poissonBatchKernel` at a rate parameter `λ : ℝ`. -/
@[simp]
theorem poissonBatchKernel_apply (n : ℕ) (lam : ℝ) :
    poissonBatchKernel n lam =
      Measure.pi fun _ : Fin n ↦ ProbabilityTheory.poissonMeasure lam.toNNReal :=
  rfl

/-- Every value of `poissonBatchKernel n` is a probability measure. -/
noncomputable instance (n : ℕ) : IsMarkovKernel (poissonBatchKernel n) :=
  ⟨fun lam ↦ by rw [poissonBatchKernel_apply]; infer_instance⟩

/-- The Gamma posterior kernel updating prior shape `α` and rate `β` with a batch of `n`
Poisson counts `y : Fin n → ℕ` to `gammaMeasure (α + ∑ j : Fin n, (y j : ℝ)) (β + n)`. -/
noncomputable def gammaPosteriorKernel (n : ℕ) (α β : ℝ) : Kernel (Fin n → ℕ) ℝ where
  toFun y := ProbabilityTheory.gammaMeasure (α + ∑ j : Fin n, (y j : ℝ)) (β + (n : ℝ))
  measurable' := by
    have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
    have hsum : Measurable fun y : Fin n → ℕ ↦ ∑ j : Fin n, (y j : ℝ) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ hcast.comp (measurable_pi_apply j)
    have hp : Measurable fun y : Fin n → ℕ ↦ (α + ∑ j : Fin n, (y j : ℝ), β + (n : ℝ)) :=
      (measurable_const.add hsum).prodMk measurable_const
    change Measurable
      ((fun p : ℝ × ℝ ↦ ProbabilityTheory.gammaMeasure p.1 p.2) ∘
        fun y : Fin n → ℕ ↦ (α + ∑ j : Fin n, (y j : ℝ), β + (n : ℝ)))
    exact TauCeti.Probability.measurable_gammaMeasure.comp hp

/-- Evaluation of `gammaPosteriorKernel` at an observed count batch `y : Fin n → ℕ`. -/
@[simp]
theorem gammaPosteriorKernel_apply (n : ℕ) (α β : ℝ) (y : Fin n → ℕ) :
    gammaPosteriorKernel n α β y =
      ProbabilityTheory.gammaMeasure (α + ∑ j : Fin n, (y j : ℝ)) (β + (n : ℝ)) :=
  rfl

/-- When the prior shape `α` and rate `β` are strictly positive, `gammaPosteriorKernel n α β`
is a Markov kernel. -/
theorem isMarkovKernel_gammaPosteriorKernel {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMarkovKernel (gammaPosteriorKernel n α β) := by
  refine ⟨fun y ↦ ?_⟩
  rw [gammaPosteriorKernel_apply]
  have hshape : 0 < α + ∑ j : Fin n, (y j : ℝ) :=
    add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (y j))
  have hrate : 0 < β + (n : ℝ) := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg n)
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure hshape hrate

/-- When the prior shape `α` and rate `β` are strictly positive, `gammaPosteriorKernel n α β`
is a finite kernel. -/
theorem isFiniteKernel_gammaPosteriorKernel {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsFiniteKernel (gammaPosteriorKernel n α β) := by
  let _ := isMarkovKernel_gammaPosteriorKernel (n := n) hα hβ
  infer_instance

/-- Pointwise density-product identity underlying Gamma–Poisson conjugacy: multiplying the prior
Gamma density by the `n`-fold Poisson likelihood yields a constant multiple of the updated
Gamma density almost everywhere with respect to Lebesgue measure. -/
private lemma ae_gammaPDF_mul_poissonBatchKernel_singleton {n : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (y : Fin n → ℕ) :
    let α' := α + ∑ j : Fin n, (y j : ℝ)
    let β' := β + (n : ℝ)
    let C := β ^ α / Real.Gamma α / (∏ j : Fin n, ((y j).factorial : ℝ))
    let D := β' ^ α' / Real.Gamma α'
    ∀ᵐ lam ∂(volume : Measure ℝ),
      ProbabilityTheory.gammaPDF α β lam * poissonBatchKernel n lam {y} =
        ENNReal.ofReal (C / D) * ProbabilityTheory.gammaPDF α' β' lam := by
  intro α' β' C D
  have hα' : 0 < α' :=
    add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (y j))
  have hβ' : 0 < β' := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg n)
  have hD : 0 < D := div_pos (Real.rpow_pos_of_pos hβ' α') (Real.Gamma_pos_of_pos hα')
  have hC : 0 ≤ C := by positivity
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with lam hlam
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [ProbabilityTheory.gammaPDF_of_neg hneg, ProbabilityTheory.gammaPDF_of_neg hneg,
      zero_mul, mul_zero]
  · have hpois :
        poissonBatchKernel n lam {y} =
          ENNReal.ofReal (∏ j : Fin n, Real.exp (-lam) * lam ^ y j / (y j).factorial) := by
      rw [poissonBatchKernel_apply, Measure.pi_singleton]
      have hfac : ∀ j : Fin n,
          ProbabilityTheory.poissonMeasure lam.toNNReal {y j} =
            ENNReal.ofReal (Real.exp (-lam) * lam ^ y j / (y j).factorial) := fun j ↦ by
        rw [ProbabilityTheory.poissonMeasure_singleton, Real.coe_toNNReal lam hpos.le]
      simp_rw [hfac]
      exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity).symm
    rw [ProbabilityTheory.gammaPDF_of_nonneg hpos.le,
      ProbabilityTheory.gammaPDF_of_nonneg hpos.le, hpois,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg hC hD.le)]
    congr 1
    have hker := Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial
      β α (fun _ : Fin n ↦ (1 : ℝ)) y lam
    simp only [one_mul, one_pow, Finset.prod_const_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hker
    rw [hker]
    dsimp only [α', β', C, D]
    field_simp [hD.ne']

/-- **Gamma–Poisson conjugacy**: for strictly positive prior shape `α` and rate `β`,
`gammaPosteriorKernel n α β` is almost everywhere equal to the Bayesian posterior
`(poissonBatchKernel n)†(gammaMeasure α β)` under the marginal count law
`poissonBatchKernel n ∘ₘ gammaMeasure α β`. -/
theorem posterior_poissonBatchKernel_gammaMeasure {n : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    gammaPosteriorKernel n α β =ᵐ[poissonBatchKernel n ∘ₘ ProbabilityTheory.gammaMeasure α β]
      @ProbabilityTheory.posterior ℝ (Fin n → ℕ) _ _ _ _ (poissonBatchKernel n)
        (ProbabilityTheory.gammaMeasure α β)
        (by have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ; infer_instance)
        _ := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  let _ : IsMarkovKernel (gammaPosteriorKernel n α β) :=
    isMarkovKernel_gammaPosteriorKernel hα hβ
  refine ProbabilityTheory.ae_eq_posterior_of_compProd_eq ?_
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hsingle : ∀ y : Fin n → ℕ,
      ((poissonBatchKernel n ∘ₘ ProbabilityTheory.gammaMeasure α β) ⊗ₘ
          gammaPosteriorKernel n α β) ({y} ×ˢ t) =
        ((ProbabilityTheory.gammaMeasure α β) ⊗ₘ poissonBatchKernel n).map
          Prod.swap ({y} ×ˢ t) := by
    intro y
    let α' := α + ∑ j : Fin n, (y j : ℝ)
    let β' := β + (n : ℝ)
    let C := β ^ α / Real.Gamma α / (∏ j : Fin n, ((y j).factorial : ℝ))
    let D := β' ^ α' / Real.Gamma α'
    have hα' : 0 < α' :=
      add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (y j))
    have hβ' : 0 < β' := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg n)
    have hae := ae_gammaPDF_mul_poissonBatchKernel_singleton hα hβ y
    have hset : ∀ u : Set ℝ, MeasurableSet u →
        ∫⁻ lam in u, poissonBatchKernel n lam {y} ∂ProbabilityTheory.gammaMeasure α β =
          ENNReal.ofReal (C / D) * ∫⁻ lam in u, ProbabilityTheory.gammaPDF α' β' lam ∂volume := by
      intro u hu
      have hmeas_y : Measurable fun lam : ℝ ↦ poissonBatchKernel n lam {y} :=
        (Measure.measurable_coe (measurableSet_singleton y)).comp (poissonBatchKernel n).measurable
      rw [ProbabilityTheory.gammaMeasure, ← lintegral_indicator hu,
        lintegral_withDensity_eq_lintegral_mul volume
          (TauCeti.Probability.measurable_gammaPDF α β) (hmeas_y.indicator hu)]
      have hind :
          (ProbabilityTheory.gammaPDF α β *
            u.indicator fun lam ↦ poissonBatchKernel n lam {y}) =
          u.indicator fun lam ↦
            ProbabilityTheory.gammaPDF α β lam * poissonBatchKernel n lam {y} := by
        ext lam
        exact (Set.indicator_mul_right u _ _).symm
      rw [hind, lintegral_indicator hu,
        lintegral_congr_ae (ae_restrict_of_ae hae),
        lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF α' β')]
    have hmarg :
        (poissonBatchKernel n ∘ₘ ProbabilityTheory.gammaMeasure α β) {y} =
          ENNReal.ofReal (C / D) := by
      rw [Measure.bind_apply (measurableSet_singleton y)
          (poissonBatchKernel n).measurable.aemeasurable,
        ← setLIntegral_univ, hset Set.univ MeasurableSet.univ, setLIntegral_univ,
        ProbabilityTheory.lintegral_gammaPDF_eq_one hα' hβ', mul_one]
    rw [Measure.compProd_apply_prod (measurableSet_singleton y) ht,
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      Measure.map_apply measurable_swap ((measurableSet_singleton y).prod ht),
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht (measurableSet_singleton y),
      hset t ht, ← hmarg, gammaPosteriorKernel_apply]
    change (poissonBatchKernel n ∘ₘ ProbabilityTheory.gammaMeasure α β) {y} *
        (volume.withDensity (ProbabilityTheory.gammaPDF α' β')) t =
      (poissonBatchKernel n ∘ₘ ProbabilityTheory.gammaMeasure α β) {y} *
        ∫⁻ lam in t, ProbabilityTheory.gammaPDF α' β' lam ∂volume
    rw [withDensity_apply _ ht]
  have hs_eq : s ×ˢ t = ⋃ y ∈ s, ({y} ×ˢ t) := by
    ext ⟨y, lam⟩
    simp
  have hdisj : s.PairwiseDisjoint (fun y : Fin n → ℕ ↦ ({y} ×ˢ t)) := by
    intro y₁ _ y₂ _ hne
    exact Set.disjoint_left.mpr fun p hp1 hp2 ↦ hne (hp1.1.symm.trans hp2.1)
  rw [hs_eq,
    measure_biUnion (Set.to_countable s) hdisj (fun y _ ↦ (measurableSet_singleton y).prod ht),
    measure_biUnion (Set.to_countable s) hdisj (fun y _ ↦ (measurableSet_singleton y).prod ht)]
  exact tsum_congr fun y ↦ hsingle y.1

/-- For strictly positive prior parameters `α` and `β`, the expected posterior Poisson rate given
count batch `y : Fin n → ℕ` is `(α + ∑ j : Fin n, (y j : ℝ)) / (β + n)`. -/
theorem integral_gammaPosteriorKernel {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (y : Fin n → ℕ) :
    ∫ lam, lam ∂(gammaPosteriorKernel n α β y) =
      (α + ∑ j : Fin n, (y j : ℝ)) / (β + (n : ℝ)) := by
  rw [gammaPosteriorKernel_apply]
  have hshape : 0 < α + ∑ j : Fin n, (y j : ℝ) :=
    add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (y j))
  have hrate : 0 < β + (n : ℝ) := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg n)
  exact TauCeti.Probability.integral_id_gammaMeasure hshape hrate

/-! ### Fiber sampling loop (\textsc{Sample}) -/

/-- State maintained across iterations of the fiber sampling and parameter update loops,
storing the coordinatewise Gamma shape parameters `alphaPlus`, `alphaMinus`, rate parameters
`betaPlus`, `betaMinus`, and the finite set `discovered` of sampled fiber elements. -/
@[ext]
structure SampleState (n k : Type*) where
  /-- Coordinatewise Gamma shape parameters for positive basis-move counts. -/
  alphaPlus : k → ℝ
  /-- Coordinatewise Gamma shape parameters for negative basis-move counts. -/
  alphaMinus : k → ℝ
  /-- Coordinatewise Gamma rate parameters for positive basis-move counts. -/
  betaPlus : k → ℝ
  /-- Coordinatewise Gamma rate parameters for negative basis-move counts. -/
  betaMinus : k → ℝ
  /-- Finite set of fiber points discovered so far. -/
  discovered : Finset (n → ℤ)

/-- Posterior mean rates `alphaPlus r / betaPlus r` for positive basis-move counts. -/
noncomputable def SampleState.ratesPlus {n k : Type*} (st : SampleState n k) : k → ℝ :=
  fun r ↦ st.alphaPlus r / st.betaPlus r

/-- Evaluation of `SampleState.ratesPlus` at coordinate `r`. -/
@[simp]
theorem SampleState.ratesPlus_apply {n k : Type*} (st : SampleState n k) (r : k) :
    st.ratesPlus r = st.alphaPlus r / st.betaPlus r :=
  rfl

/-- Posterior mean rates `alphaMinus r / betaMinus r` for negative basis-move counts. -/
noncomputable def SampleState.ratesMinus {n k : Type*} (st : SampleState n k) : k → ℝ :=
  fun r ↦ st.alphaMinus r / st.betaMinus r

/-- Evaluation of `SampleState.ratesMinus` at coordinate `r`. -/
@[simp]
theorem SampleState.ratesMinus_apply {n k : Type*} (st : SampleState n k) (r : k) :
    st.ratesMinus r = st.alphaMinus r / st.betaMinus r :=
  rfl

/-- Predicate holding when the candidate point `x_t + B *ᵥ (yPlus - yMinus)` is coordinatewise
nonnegative and not yet in `st.discovered`. -/
def isAcceptedMove {n k : Type*} [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) : Prop :=
  let x : n → ℤ := x_t + B *ᵥ (fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ))
  (∀ j, 0 ≤ x j) ∧ x ∉ st.discovered

/-- Decidability of `isAcceptedMove`. -/
instance {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) :
    Decidable (isAcceptedMove x_t B st yPlus yMinus) :=
  inferInstanceAs (Decidable
    ((∀ j, 0 ≤ (x_t + B *ᵥ (fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ))) j) ∧
      (x_t + B *ᵥ (fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ))) ∉ st.discovered))

/-- Single candidate evaluation and Bayesian parameter update step in the fiber sampling loop:
given base point `x_t`, lattice-basis matrix `B`, state `st`, and proposed count vectors
`yPlus`, `yMinus`, if `x = x_t + B *ᵥ (yPlus - yMinus)` is nonnegative and not yet in
`st.discovered`, inserts `x` into `discovered` and increments the Gamma shape and rate parameters;
otherwise leaves `st` unchanged. -/
def sampleSingleStep {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) : SampleState n k :=
  let y : k → ℤ := fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)
  let x : n → ℤ := x_t + B *ᵥ y
  if (∀ j, 0 ≤ x j) ∧ x ∉ st.discovered then
    { alphaPlus := fun r ↦ st.alphaPlus r + (yPlus r : ℝ)
      alphaMinus := fun r ↦ st.alphaMinus r + (yMinus r : ℝ)
      betaPlus := fun r ↦ st.betaPlus r + 1
      betaMinus := fun r ↦ st.betaMinus r + 1
      discovered := by classical exact insert x st.discovered }
  else st

private lemma card_sdiff_add_card_sdiff {α : Type*} [DecidableEq α] {s t u : Finset α}
    (hst : s ⊆ t) (htu : t ⊆ u) :
    (t \ s).card + (u \ t).card = (u \ s).card := by
  have hunion : (t \ s) ∪ (u \ t) = u \ s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨ht, hs⟩ | ⟨hu, ht⟩)
      · exact ⟨htu ht, hs⟩
      · exact ⟨hu, fun hs ↦ ht (hst hs)⟩
    · rintro ⟨hu, hs⟩
      by_cases ht : x ∈ t
      · exact Or.inl ⟨ht, hs⟩
      · exact Or.inr ⟨hu, ht⟩
  have hdisj : Disjoint (t \ s) (u \ t) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma subset_discovered_sampleSingleStep {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) :
    st.discovered ⊆ (sampleSingleStep x_t B st yPlus yMinus).discovered := by
  dsimp only [sampleSingleStep]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private lemma discovered_sampleSingleStep_subset_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hx_t : x_t ∈ fiber A u) (st : SampleState n k)
    (hdisc : ∀ x ∈ st.discovered, x ∈ fiber A u)
    (hB : IsLatticeBasis A B) (yPlus yMinus : k → ℕ) :
    ∀ x ∈ (sampleSingleStep x_t B st yPlus yMinus).discovered, x ∈ fiber A u := by
  dsimp only [sampleSingleStep]
  split_ifs with h
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_old
    · exact (add_mulVec_mem_fiber_iff hB hx_t _).mpr h.1
    · exact hdisc x hx_old
  · exact hdisc

private lemma mem_discovered_sampleSingleStep_iff {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) (x : n → ℤ) :
    x ∈ (sampleSingleStep x_t B st yPlus yMinus).discovered ↔
      x ∈ st.discovered ∨
        (x = x_t + B *ᵥ (fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)) ∧ ∀ i, 0 ≤ x i) := by
  dsimp only [sampleSingleStep]
  split_ifs with h
  · rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr ⟨rfl, h.1⟩
      · exact Or.inl hx
    · rintro (hx | ⟨rfl, _⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
  · constructor
    · exact Or.inl
    · rintro (hx | ⟨rfl, hnonneg⟩)
      · exact hx
      · by_contra hnot
        exact h ⟨hnonneg, hnot⟩

private lemma beta_sampleSingleStep {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) (r : k) :
    let st' := sampleSingleStep x_t B st yPlus yMinus
    st'.betaPlus r = st.betaPlus r + ((st'.discovered \ st.discovered).card : ℝ) ∧
      st'.betaMinus r = st.betaMinus r + ((st'.discovered \ st.discovered).card : ℝ) := by
  dsimp only [sampleSingleStep]
  split_ifs with h
  · simp [Finset.insert_sdiff_of_notMem _ h.2]
  · simp

private lemma sampleSingleStep_eq_of_discovered_eq {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ)
    (h : (sampleSingleStep x_t B st yPlus yMinus).discovered = st.discovered) :
    sampleSingleStep x_t B st yPlus yMinus = st := by
  dsimp only [sampleSingleStep] at h ⊢
  split_ifs at h ⊢ with hcond
  · dsimp only at h
    exfalso
    have hmem :
        x_t + B *ᵥ (fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)) ∈
          insert (x_t + B *ᵥ (fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ))) st.discovered :=
      Finset.mem_insert_self _ _
    rw [h] at hmem
    exact hcond.2 hmem
  · rfl

private lemma le_of_sampleSingleStep {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) (r : k) :
    let st' := sampleSingleStep x_t B st yPlus yMinus
    st.alphaPlus r ≤ st'.alphaPlus r ∧ st.alphaMinus r ≤ st'.alphaMinus r ∧
      st.betaPlus r ≤ st'.betaPlus r ∧ st.betaMinus r ≤ st'.betaMinus r := by
  dsimp only [sampleSingleStep]
  split_ifs
  · refine ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),
      le_add_of_nonneg_right (Nat.cast_nonneg _), by linarith, by linarith⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

private lemma alpha_sampleSingleStep {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : k → ℕ) (r : k) :
    let st' := sampleSingleStep x_t B st yPlus yMinus
    st'.alphaPlus r = st.alphaPlus r +
        (if isAcceptedMove x_t B st yPlus yMinus then (yPlus r : ℝ) else 0) ∧
      st'.alphaMinus r = st.alphaMinus r +
        (if isAcceptedMove x_t B st yPlus yMinus then (yMinus r : ℝ) else 0) := by
  by_cases h : isAcceptedMove x_t B st yPlus yMinus
  · have h' :
        (∀ j, 0 ≤ (x_t + B *ᵥ fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)) j) ∧
          (x_t + B *ᵥ fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)) ∉ st.discovered :=
      h
    dsimp only [sampleSingleStep]
    simp_rw [ite_eq_left h', ite_eq_left h]
    exact ⟨trivial, trivial⟩
  · have h' :
        ¬ ((∀ j, 0 ≤ (x_t + B *ᵥ fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)) j) ∧
          (x_t + B *ᵥ fun r ↦ (yPlus r : ℤ) - (yMinus r : ℤ)) ∉ st.discovered) :=
      h
    dsimp only [sampleSingleStep]
    simp_rw [ite_eq_right h', ite_eq_right h]
    simp

/-- The fiber sampling loop (\textsc{Sample}), iterating `sampleSingleStep` across `J`
proposed count pairs `(yPlus j, yMinus j)`. -/
def sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) : SampleState n k :=
  Fin.foldl J (fun acc j ↦ sampleSingleStep x_t B acc (yPlus j) (yMinus j)) st

private lemma sampleLoop_zero {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (yPlus yMinus : Fin 0 → k → ℕ) :
    sampleLoop x_t B 0 st yPlus yMinus = st :=
  Fin.foldl_zero _ _

private lemma sampleLoop_succ {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin (J + 1) → k → ℕ) :
    sampleLoop x_t B (J + 1) st yPlus yMinus =
      sampleLoop x_t B J (sampleSingleStep x_t B st (yPlus 0) (yMinus 0))
        (fun j ↦ yPlus j.succ) (fun j ↦ yMinus j.succ) :=
  Fin.foldl_succ _ _

private lemma sampleLoop_succ_last {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin (J + 1) → k → ℕ) :
    sampleLoop x_t B (J + 1) st yPlus yMinus =
      sampleSingleStep x_t B
        (sampleLoop x_t B J st (fun j ↦ yPlus j.castSucc) (fun j ↦ yMinus j.castSucc))
        (yPlus (Fin.last J)) (yMinus (Fin.last J)) :=
  Fin.foldl_succ_last _ _

/-- Intermediate state of `sampleLoop` prior to evaluating candidate index `m`. -/
def sampleStateAt {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) : ℕ → SampleState n k
  | 0 => st
  | m + 1 =>
    if hm : m < J then
      sampleSingleStep x_t B (sampleStateAt x_t B J st yPlus yMinus m)
        (yPlus ⟨m, hm⟩) (yMinus ⟨m, hm⟩)
    else
      sampleStateAt x_t B J st yPlus yMinus m

private lemma sampleStateAt_castSucc {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin (J + 1) → k → ℕ) :
    ∀ m ≤ J,
      sampleStateAt x_t B (J + 1) st yPlus yMinus m =
        sampleStateAt x_t B J st (fun j ↦ yPlus j.castSucc) (fun j ↦ yMinus j.castSucc) m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmJ : m < J := Nat.lt_of_succ_le hm
    have hmJ1 : m < J + 1 := Nat.lt_succ_of_lt hmJ
    simp only [sampleStateAt, hmJ1, ↓reduceDIte, hmJ]
    rw [ih hmJ.le]
    rfl

private lemma sampleStateAt_self {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) :
    sampleStateAt x_t B J st yPlus yMinus J = sampleLoop x_t B J st yPlus yMinus := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
    rfl
  | succ J ih =>
    have hlt : J < J + 1 := Nat.lt_succ_self J
    simp only [sampleStateAt, hlt, ↓reduceDIte]
    rw [sampleStateAt_castSucc x_t B J st yPlus yMinus J le_rfl,
      ih st (fun j ↦ yPlus j.castSucc) (fun j ↦ yMinus j.castSucc)]
    exact (sampleLoop_succ_last x_t B J st yPlus yMinus).symm

/-- The discovered set in `sampleLoop` contains `st.discovered`. -/
theorem subset_discovered_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) :
    st.discovered ⊆ (sampleLoop x_t B J st yPlus yMinus).discovered := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
  | succ J ih =>
    rw [sampleLoop_succ]
    exact Finset.Subset.trans (subset_discovered_sampleSingleStep _ _ _ _ _)
      (ih _ _ _)

/-- Every point in `(sampleLoop x_t B J st yPlus yMinus).discovered` lies in `fiber A u` whenever
`x_t ∈ fiber A u`, `st.discovered ⊆ fiber A u`, and `B` is a lattice basis for `A`. -/
theorem discovered_sampleLoop_subset_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hx_t : x_t ∈ fiber A u) (J : ℕ) (st : SampleState n k)
    (hdisc : ∀ x ∈ st.discovered, x ∈ fiber A u)
    (hB : IsLatticeBasis A B) (yPlus yMinus : Fin J → k → ℕ) :
    ∀ x ∈ (sampleLoop x_t B J st yPlus yMinus).discovered, x ∈ fiber A u := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
    exact hdisc
  | succ J ih =>
    rw [sampleLoop_succ]
    exact ih _ (discovered_sampleSingleStep_subset_fiber hx_t st hdisc hB _ _) _ _

/-- Exact membership characterization for `(sampleLoop x_t B J st yPlus yMinus).discovered`. -/
theorem mem_discovered_sampleLoop_iff {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) (x : n → ℤ) :
    x ∈ (sampleLoop x_t B J st yPlus yMinus).discovered ↔
      x ∈ st.discovered ∨
        ∃ j : Fin J,
          x = x_t + B *ᵥ (fun r ↦ (yPlus j r : ℤ) - (yMinus j r : ℤ)) ∧ ∀ i, 0 ≤ x i := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
    simp
  | succ J ih =>
    rw [sampleLoop_succ, ih, mem_discovered_sampleSingleStep_iff, or_assoc, Fin.exists_fin_succ]

private lemma beta_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) (r : k) :
    let st' := sampleLoop x_t B J st yPlus yMinus
    st'.betaPlus r = st.betaPlus r + ((st'.discovered \ st.discovered).card : ℝ) ∧
      st'.betaMinus r = st.betaMinus r + ((st'.discovered \ st.discovered).card : ℝ) := by
  induction J generalizing st with
  | zero =>
    dsimp only
    rw [sampleLoop_zero, Finset.sdiff_self, Finset.card_empty]
    simp
  | succ J ih =>
    dsimp only
    rw [sampleLoop_succ]
    set st₁ := sampleSingleStep x_t B st (yPlus 0) (yMinus 0)
    set st₂ := sampleLoop x_t B J st₁ (fun j ↦ yPlus j.succ) (fun j ↦ yMinus j.succ)
    have h1 : st.discovered ⊆ st₁.discovered := subset_discovered_sampleSingleStep _ _ _ _ _
    have h2 : st₁.discovered ⊆ st₂.discovered := subset_discovered_sampleLoop _ _ _ _ _ _
    have hcard :
        ((st₂.discovered \ st.discovered).card : ℝ) =
          ((st₁.discovered \ st.discovered).card : ℝ) +
            ((st₂.discovered \ st₁.discovered).card : ℝ) := by
      exact_mod_cast (card_sdiff_add_card_sdiff h1 h2).symm
    have hstep := beta_sampleSingleStep x_t B st (yPlus 0) (yMinus 0) r
    have hih := ih st₁ (fun j ↦ yPlus j.succ) (fun j ↦ yMinus j.succ)
    constructor
    · rw [hih.1, hstep.1, hcard]
      ring
    · rw [hih.2, hstep.2, hcard]
      ring

/-- The updated `betaPlus` parameter after `sampleLoop` equals `st.betaPlus r` plus the number
of newly discovered fiber elements. -/
theorem betaPlus_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) (r : k) :
    (sampleLoop x_t B J st yPlus yMinus).betaPlus r =
      st.betaPlus r +
        (((sampleLoop x_t B J st yPlus yMinus).discovered \ st.discovered).card : ℝ) :=
  (beta_sampleLoop x_t B J st yPlus yMinus r).1

/-- The updated `betaMinus` parameter after `sampleLoop` equals `st.betaMinus r` plus the number
of newly discovered fiber elements. -/
theorem betaMinus_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) (r : k) :
    (sampleLoop x_t B J st yPlus yMinus).betaMinus r =
      st.betaMinus r +
        (((sampleLoop x_t B J st yPlus yMinus).discovered \ st.discovered).card : ℝ) :=
  (beta_sampleLoop x_t B J st yPlus yMinus r).2

/-- If no new elements are added to `discovered` during `sampleLoop`, then the entire state
remains unchanged. -/
theorem sampleLoop_eq_of_discovered_eq {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ)
    (h : (sampleLoop x_t B J st yPlus yMinus).discovered = st.discovered) :
    sampleLoop x_t B J st yPlus yMinus = st := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
  | succ J ih =>
    rw [sampleLoop_succ] at h ⊢
    set st₁ := sampleSingleStep x_t B st (yPlus 0) (yMinus 0)
    set st₂ := sampleLoop x_t B J st₁ (fun j ↦ yPlus j.succ) (fun j ↦ yMinus j.succ)
    have h1 : st.discovered ⊆ st₁.discovered := subset_discovered_sampleSingleStep _ _ _ _ _
    have h2 : st₁.discovered ⊆ st₂.discovered := subset_discovered_sampleLoop _ _ _ _ _ _
    have h1_eq : st₁.discovered = st.discovered :=
      Finset.Subset.antisymm (h ▸ h2) h1
    have h2_eq : st₂.discovered = st₁.discovered := by
      rw [h, h1_eq]
    have hst2 : st₂ = st₁ :=
      ih st₁ (fun j ↦ yPlus j.succ) (fun j ↦ yMinus j.succ) h2_eq
    exact hst2.trans (sampleSingleStep_eq_of_discovered_eq x_t B st (yPlus 0) (yMinus 0) h1_eq)

private lemma le_of_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) (r : k) :
    let st' := sampleLoop x_t B J st yPlus yMinus
    st.alphaPlus r ≤ st'.alphaPlus r ∧ st.alphaMinus r ≤ st'.alphaMinus r ∧
      st.betaPlus r ≤ st'.betaPlus r ∧ st.betaMinus r ≤ st'.betaMinus r := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ J ih =>
    rw [sampleLoop_succ]
    have h1 := le_of_sampleSingleStep x_t B st (yPlus 0) (yMinus 0) r
    have h2 := ih (sampleSingleStep x_t B st (yPlus 0) (yMinus 0))
      (fun j ↦ yPlus j.succ) (fun j ↦ yMinus j.succ)
    exact ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1,
      le_trans h1.2.2.1 h2.2.2.1, le_trans h1.2.2.2 h2.2.2.2⟩

/-- Strict positivity of `alphaPlus`, `alphaMinus`, `betaPlus`, and `betaMinus` is preserved
by `sampleLoop`. -/
theorem pos_of_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ)
    (hαP : ∀ r, 0 < st.alphaPlus r) (hαM : ∀ r, 0 < st.alphaMinus r)
    (hβP : ∀ r, 0 < st.betaPlus r) (hβM : ∀ r, 0 < st.betaMinus r) :
    (∀ r, 0 < (sampleLoop x_t B J st yPlus yMinus).alphaPlus r) ∧
      (∀ r, 0 < (sampleLoop x_t B J st yPlus yMinus).alphaMinus r) ∧
      (∀ r, 0 < (sampleLoop x_t B J st yPlus yMinus).betaPlus r) ∧
      (∀ r, 0 < (sampleLoop x_t B J st yPlus yMinus).betaMinus r) := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact lt_of_lt_of_le (hαP r) (le_of_sampleLoop x_t B J st yPlus yMinus r).1
  · exact lt_of_lt_of_le (hαM r) (le_of_sampleLoop x_t B J st yPlus yMinus r).2.1
  · exact lt_of_lt_of_le (hβP r) (le_of_sampleLoop x_t B J st yPlus yMinus r).2.2.1
  · exact lt_of_lt_of_le (hβM r) (le_of_sampleLoop x_t B J st yPlus yMinus r).2.2.2

private lemma alpha_sampleLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st : SampleState n k)
    (yPlus yMinus : Fin J → k → ℕ) (r : k) :
    let st' := sampleLoop x_t B J st yPlus yMinus
    st'.alphaPlus r = st.alphaPlus r +
        ∑ j : Fin J,
          (if isAcceptedMove x_t B (sampleStateAt x_t B J st yPlus yMinus j.val)
              (yPlus j) (yMinus j)
           then (yPlus j r : ℝ) else 0) ∧
      st'.alphaMinus r = st.alphaMinus r +
        ∑ j : Fin J,
          (if isAcceptedMove x_t B (sampleStateAt x_t B J st yPlus yMinus j.val)
              (yPlus j) (yMinus j)
           then (yMinus j r : ℝ) else 0) := by
  induction J generalizing st with
  | zero =>
    rw [sampleLoop_zero]
    simp
  | succ J ih =>
    rw [sampleLoop_succ_last]
    set yPlus' : Fin J → k → ℕ := fun j ↦ yPlus j.castSucc
    set yMinus' : Fin J → k → ℕ := fun j ↦ yMinus j.castSucc
    set stPrev := sampleLoop x_t B J st yPlus' yMinus'
    have hstep := alpha_sampleSingleStep x_t B stPrev (yPlus (Fin.last J)) (yMinus (Fin.last J)) r
    have hih := ih st yPlus' yMinus'
    have hstPrev : sampleStateAt x_t B (J + 1) st yPlus yMinus J = stPrev := by
      rw [sampleStateAt_castSucc x_t B J st yPlus yMinus J le_rfl, sampleStateAt_self]
    have hcast : ∀ j : Fin J,
        sampleStateAt x_t B (J + 1) st yPlus yMinus j.castSucc.val =
          sampleStateAt x_t B J st yPlus' yMinus' j.val := fun j ↦
      sampleStateAt_castSucc x_t B J st yPlus yMinus j.val j.isLt.le
    constructor
    · rw [hstep.1, hih.1, Fin.sum_univ_castSucc]
      simp_rw [hcast, ← hstPrev]
      dsimp only [yPlus', yMinus']
      simp only [Fin.val_last]
      ring
    · rw [hstep.2, hih.2, Fin.sum_univ_castSucc]
      simp_rw [hcast, ← hstPrev]
      dsimp only [yPlus', yMinus']
      simp only [Fin.val_last]
      ring

/-! ### Parameter update loop (\textsc{Update}) and conditional expectations -/

/-- The parameter update loop (\textsc{Update}), iterating `sampleLoop` across `I` batches
of `J` proposed count pairs from base fiber point `x_t`. -/
def updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) : SampleState n k :=
  Fin.foldl I (fun acc i ↦ sampleLoop x_t B J acc (yPlus i) (yMinus i)) st₀

private lemma updateLoop_zero {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin 0 → Fin J → k → ℕ) :
    updateLoop x_t B 0 J st₀ yPlus yMinus = st₀ :=
  Fin.foldl_zero _ _

private lemma updateLoop_succ {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin (I + 1) → Fin J → k → ℕ) :
    updateLoop x_t B (I + 1) J st₀ yPlus yMinus =
      updateLoop x_t B I J (sampleLoop x_t B J st₀ (yPlus 0) (yMinus 0))
        (fun i ↦ yPlus i.succ) (fun i ↦ yMinus i.succ) :=
  Fin.foldl_succ _ _

private lemma updateLoop_succ_last {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin (I + 1) → Fin J → k → ℕ) :
    updateLoop x_t B (I + 1) J st₀ yPlus yMinus =
      sampleLoop x_t B J
        (updateLoop x_t B I J st₀ (fun i ↦ yPlus i.castSucc) (fun i ↦ yMinus i.castSucc))
        (yPlus (Fin.last I)) (yMinus (Fin.last I)) :=
  Fin.foldl_succ_last _ _

/-- Intermediate state of `updateLoop` prior to batch index `m`. -/
def updateStateAt {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) : ℕ → SampleState n k
  | 0 => st₀
  | m + 1 =>
    if hm : m < I then
      sampleLoop x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus m)
        (yPlus ⟨m, hm⟩) (yMinus ⟨m, hm⟩)
    else
      updateStateAt x_t B I J st₀ yPlus yMinus m

private lemma updateStateAt_castSucc {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin (I + 1) → Fin J → k → ℕ) :
    ∀ m ≤ I,
      updateStateAt x_t B (I + 1) J st₀ yPlus yMinus m =
        updateStateAt x_t B I J st₀ (fun i ↦ yPlus i.castSucc) (fun i ↦ yMinus i.castSucc) m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmI : m < I := Nat.lt_of_succ_le hm
    have hmI1 : m < I + 1 := Nat.lt_succ_of_lt hmI
    simp only [updateStateAt, hmI1, ↓reduceDIte, hmI]
    rw [ih hmI.le]
    rfl

private lemma updateStateAt_self {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) :
    updateStateAt x_t B I J st₀ yPlus yMinus I = updateLoop x_t B I J st₀ yPlus yMinus := by
  induction I generalizing st₀ with
  | zero =>
    rw [updateLoop_zero]
    rfl
  | succ I ih =>
    have hlt : I < I + 1 := Nat.lt_succ_self I
    simp only [updateStateAt, hlt, ↓reduceDIte]
    rw [updateStateAt_castSucc x_t B I J st₀ yPlus yMinus I le_rfl,
      ih st₀ (fun i ↦ yPlus i.castSucc) (fun i ↦ yMinus i.castSucc)]
    exact (updateLoop_succ_last x_t B I J st₀ yPlus yMinus).symm

/-- The discovered set in `updateLoop` contains `st₀.discovered`. -/
theorem subset_discovered_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) :
    st₀.discovered ⊆ (updateLoop x_t B I J st₀ yPlus yMinus).discovered := by
  induction I generalizing st₀ with
  | zero =>
    rw [updateLoop_zero]
  | succ I ih =>
    rw [updateLoop_succ]
    exact Finset.Subset.trans (subset_discovered_sampleLoop _ _ _ _ _ _) (ih _ _ _)

/-- Every point in `(updateLoop x_t B I J st₀ yPlus yMinus).discovered` lies in `fiber A u`
whenever `x_t ∈ fiber A u`, `st₀.discovered ⊆ fiber A u`, and `B` is a lattice basis for `A`. -/
theorem discovered_updateLoop_subset_fiber {m n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix m n ℤ} {B : Matrix n k ℤ} {u : m → ℤ} {x_t : n → ℤ}
    (hx_t : x_t ∈ fiber A u) (I J : ℕ) (st₀ : SampleState n k)
    (hdisc : ∀ x ∈ st₀.discovered, x ∈ fiber A u)
    (hB : IsLatticeBasis A B) (yPlus yMinus : Fin I → Fin J → k → ℕ) :
    ∀ x ∈ (updateLoop x_t B I J st₀ yPlus yMinus).discovered, x ∈ fiber A u := by
  induction I generalizing st₀ with
  | zero =>
    rw [updateLoop_zero]
    exact hdisc
  | succ I ih =>
    rw [updateLoop_succ]
    exact ih _ (discovered_sampleLoop_subset_fiber hx_t J st₀ hdisc hB _ _) _ _

private lemma le_of_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) (r : k) :
    let st' := updateLoop x_t B I J st₀ yPlus yMinus
    st₀.alphaPlus r ≤ st'.alphaPlus r ∧ st₀.alphaMinus r ≤ st'.alphaMinus r ∧
      st₀.betaPlus r ≤ st'.betaPlus r ∧ st₀.betaMinus r ≤ st'.betaMinus r := by
  induction I generalizing st₀ with
  | zero =>
    rw [updateLoop_zero]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ I ih =>
    rw [updateLoop_succ]
    have h1 := le_of_sampleLoop x_t B J st₀ (yPlus 0) (yMinus 0) r
    have h2 := ih (sampleLoop x_t B J st₀ (yPlus 0) (yMinus 0))
      (fun i ↦ yPlus i.succ) (fun i ↦ yMinus i.succ)
    exact ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1,
      le_trans h1.2.2.1 h2.2.2.1, le_trans h1.2.2.2 h2.2.2.2⟩

/-- Strict positivity of `alphaPlus`, `alphaMinus`, `betaPlus`, and `betaMinus` is preserved
by `updateLoop`. -/
theorem pos_of_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ)
    (hαP : ∀ r, 0 < st₀.alphaPlus r) (hαM : ∀ r, 0 < st₀.alphaMinus r)
    (hβP : ∀ r, 0 < st₀.betaPlus r) (hβM : ∀ r, 0 < st₀.betaMinus r) :
    (∀ r, 0 < (updateLoop x_t B I J st₀ yPlus yMinus).alphaPlus r) ∧
      (∀ r, 0 < (updateLoop x_t B I J st₀ yPlus yMinus).alphaMinus r) ∧
      (∀ r, 0 < (updateLoop x_t B I J st₀ yPlus yMinus).betaPlus r) ∧
      (∀ r, 0 < (updateLoop x_t B I J st₀ yPlus yMinus).betaMinus r) := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact lt_of_lt_of_le (hαP r) (le_of_updateLoop x_t B I J st₀ yPlus yMinus r).1
  · exact lt_of_lt_of_le (hαM r) (le_of_updateLoop x_t B I J st₀ yPlus yMinus r).2.1
  · exact lt_of_lt_of_le (hβP r) (le_of_updateLoop x_t B I J st₀ yPlus yMinus r).2.2.1
  · exact lt_of_lt_of_le (hβM r) (le_of_updateLoop x_t B I J st₀ yPlus yMinus r).2.2.2

private lemma beta_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) (r : k) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    st.betaPlus r = st₀.betaPlus r + ((st.discovered \ st₀.discovered).card : ℝ) ∧
      st.betaMinus r = st₀.betaMinus r + ((st.discovered \ st₀.discovered).card : ℝ) := by
  induction I generalizing st₀ with
  | zero =>
    dsimp only
    rw [updateLoop_zero, Finset.sdiff_self, Finset.card_empty]
    simp
  | succ I ih =>
    dsimp only
    rw [updateLoop_succ]
    set st₁ := sampleLoop x_t B J st₀ (yPlus 0) (yMinus 0)
    set st₂ := updateLoop x_t B I J st₁ (fun i ↦ yPlus i.succ) (fun i ↦ yMinus i.succ)
    have h1 : st₀.discovered ⊆ st₁.discovered := subset_discovered_sampleLoop _ _ _ _ _ _
    have h2 : st₁.discovered ⊆ st₂.discovered := subset_discovered_updateLoop _ _ _ _ _ _ _
    have hcard :
        ((st₂.discovered \ st₀.discovered).card : ℝ) =
          ((st₁.discovered \ st₀.discovered).card : ℝ) +
            ((st₂.discovered \ st₁.discovered).card : ℝ) := by
      exact_mod_cast (card_sdiff_add_card_sdiff h1 h2).symm
    have hih := ih st₁ (fun i ↦ yPlus i.succ) (fun i ↦ yMinus i.succ)
    constructor
    · rw [hih.1, betaPlus_sampleLoop, hcard]
      ring
    · rw [hih.2, betaMinus_sampleLoop, hcard]
      ring

/-- When `st₀.betaPlus r = 1` and `st₀.betaMinus r = 1` for all `r`, both updated rate
parameters `st.betaPlus r` and `st.betaMinus r` after `updateLoop` equal
`1 + (st.discovered \ st₀.discovered).card`. -/
theorem beta_updateLoop_eq {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ)
    (hβP : ∀ r, st₀.betaPlus r = 1) (hβM : ∀ r, st₀.betaMinus r = 1) (r : k) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    st.betaPlus r = 1 + ((st.discovered \ st₀.discovered).card : ℝ) ∧
      st.betaMinus r = 1 + ((st.discovered \ st₀.discovered).card : ℝ) := by
  have h := beta_updateLoop x_t B I J st₀ yPlus yMinus r
  rw [hβP r, hβM r] at h
  exact h

private lemma alpha_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) (r : k) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    st.alphaPlus r = st₀.alphaPlus r +
        ∑ i : Fin I, ∑ j : Fin J,
          (if isAcceptedMove x_t B
              (sampleStateAt x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus i.val)
                (yPlus i) (yMinus i) j.val)
              (yPlus i j) (yMinus i j)
           then (yPlus i j r : ℝ) else 0) ∧
      st.alphaMinus r = st₀.alphaMinus r +
        ∑ i : Fin I, ∑ j : Fin J,
          (if isAcceptedMove x_t B
              (sampleStateAt x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus i.val)
                (yPlus i) (yMinus i) j.val)
              (yPlus i j) (yMinus i j)
           then (yMinus i j r : ℝ) else 0) := by
  induction I generalizing st₀ with
  | zero =>
    rw [updateLoop_zero]
    simp
  | succ I ih =>
    rw [updateLoop_succ_last]
    set yPlus' : Fin I → Fin J → k → ℕ := fun i ↦ yPlus i.castSucc
    set yMinus' : Fin I → Fin J → k → ℕ := fun i ↦ yMinus i.castSucc
    set stPrev := updateLoop x_t B I J st₀ yPlus' yMinus'
    have hstep := alpha_sampleLoop x_t B J stPrev (yPlus (Fin.last I)) (yMinus (Fin.last I)) r
    have hih := ih st₀ yPlus' yMinus'
    have hstPrev : updateStateAt x_t B (I + 1) J st₀ yPlus yMinus I = stPrev := by
      rw [updateStateAt_castSucc x_t B I J st₀ yPlus yMinus I le_rfl, updateStateAt_self]
    have hcast : ∀ i : Fin I,
        updateStateAt x_t B (I + 1) J st₀ yPlus yMinus i.castSucc.val =
          updateStateAt x_t B I J st₀ yPlus' yMinus' i.val := fun i ↦
      updateStateAt_castSucc x_t B I J st₀ yPlus yMinus i.val i.isLt.le
    constructor
    · rw [hstep.1, hih.1, Fin.sum_univ_castSucc]
      simp_rw [hcast, ← hstPrev]
      dsimp only [yPlus', yMinus']
      simp only [Fin.val_last]
      ring
    · rw [hstep.2, hih.2, Fin.sum_univ_castSucc]
      simp_rw [hcast, ← hstPrev]
      dsimp only [yPlus', yMinus']
      simp only [Fin.val_last]
      ring

/-- Signed move coordinate `(yPlus i j r : ℝ) - (yMinus i j r : ℝ)` contributed by batch `i`
and candidate `j` during `updateLoop` when the proposed point is accepted as a new fiber element,
and `0` otherwise. -/
def acceptedMoveCoord {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) (i : Fin I) (j : Fin J) (r : k) : ℝ :=
  if isAcceptedMove x_t B
      (sampleStateAt x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus i.val)
        (yPlus i) (yMinus i) j.val)
      (yPlus i j) (yMinus i j)
  then (yPlus i j r : ℝ) - (yMinus i j r : ℝ)
  else 0

/-- Definitional unfolding of `acceptedMoveCoord`. -/
@[simp]
theorem acceptedMoveCoord_def {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) (i : Fin I) (j : Fin J) (r : k) :
    acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r =
      if isAcceptedMove x_t B
          (sampleStateAt x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus i.val)
            (yPlus i) (yMinus i) j.val)
          (yPlus i j) (yMinus i j)
      then (yPlus i j r : ℝ) - (yMinus i j r : ℝ)
      else 0 :=
  rfl

/-- After running `updateLoop`, the difference `st.alphaPlus r - st.alphaMinus r` equals
`st₀.alphaPlus r - st₀.alphaMinus r` plus the sum of accepted signed move coordinates
`acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r`. -/
theorem alphaPlus_sub_alphaMinus_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ) (r : k) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    st.alphaPlus r - st.alphaMinus r =
      (st₀.alphaPlus r - st₀.alphaMinus r) +
        ∑ i : Fin I, ∑ j : Fin J, acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r := by
  have h := alpha_updateLoop x_t B I J st₀ yPlus yMinus r
  dsimp only
  rw [h.1, h.2]
  have hsum :
      (∑ i : Fin I, ∑ j : Fin J,
          if isAcceptedMove x_t B
              (sampleStateAt x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus i.val)
                (yPlus i) (yMinus i) j.val)
              (yPlus i j) (yMinus i j)
          then (yPlus i j r : ℝ) else 0) -
        (∑ i : Fin I, ∑ j : Fin J,
          if isAcceptedMove x_t B
              (sampleStateAt x_t B J (updateStateAt x_t B I J st₀ yPlus yMinus i.val)
                (yPlus i) (yMinus i) j.val)
              (yPlus i j) (yMinus i j)
          then (yMinus i j r : ℝ) else 0) =
      ∑ i : Fin I, ∑ j : Fin J, acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [acceptedMoveCoord]
    split_ifs <;> ring
  linarith

/-- When `st₀.betaPlus r = 1` and `st₀.betaMinus r = 1` for all `r`, the difference of updated
posterior mean rates `st.ratesPlus r - st.ratesMinus r` after `updateLoop` equals
`((st₀.alphaPlus r - st₀.alphaMinus r) + ∑ accepted (yPlus - yMinus)) /
  (1 + (st.discovered \ st₀.discovered).card)`. -/
theorem ratesPlus_sub_ratesMinus_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ)
    (hβP : ∀ r, st₀.betaPlus r = 1) (hβM : ∀ r, st₀.betaMinus r = 1) (r : k) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    st.ratesPlus r - st.ratesMinus r =
      ((st₀.alphaPlus r - st₀.alphaMinus r) +
        ∑ i : Fin I, ∑ j : Fin J, acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r) /
        (1 + ((st.discovered \ st₀.discovered).card : ℝ)) := by
  dsimp only
  rw [SampleState.ratesPlus_apply, SampleState.ratesMinus_apply,
    (beta_updateLoop_eq x_t B I J st₀ yPlus yMinus hβP hβM r).1,
    (beta_updateLoop_eq x_t B I J st₀ yPlus yMinus hβP hβM r).2,
    ← sub_div, alphaPlus_sub_alphaMinus_updateLoop]

/-- When the prior is symmetric (`st₀.alphaPlus = st₀.alphaMinus`) and `st₀.betaPlus r = 1`,
`st₀.betaMinus r = 1`, the difference `st.ratesPlus r - st.ratesMinus r` reduces to the
accepted signed move sum divided by `1 + (st.discovered \ st₀.discovered).card`. -/
theorem ratesPlus_sub_ratesMinus_updateLoop_symmetric {n k : Type*}
    [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ)
    (hα : st₀.alphaPlus = st₀.alphaMinus)
    (hβP : ∀ r, st₀.betaPlus r = 1) (hβM : ∀ r, st₀.betaMinus r = 1) (r : k) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    st.ratesPlus r - st.ratesMinus r =
      (∑ i : Fin I, ∑ j : Fin J, acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r) /
        (1 + ((st.discovered \ st₀.discovered).card : ℝ)) := by
  dsimp only
  rw [ratesPlus_sub_ratesMinus_updateLoop x_t B I J st₀ yPlus yMinus hβP hβM r,
    (funext_iff.mp hα) r, sub_self, zero_add]

/-- Expected coordinate value `(x_t + B *ᵥ y) v` when `y : k → ℤ` is distributed according to
`skellamVecMeasure rPlus rMinus`. -/
theorem integral_candidate_skellamVecMeasure {n k : Type*} [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (rPlus rMinus : k → ℝ≥0) (v : n) :
    ∫ y : k → ℤ, ((x_t + B *ᵥ y) v : ℝ) ∂skellamVecMeasure rPlus rMinus =
      (x_t v : ℝ) + ∑ r : k, (B v r : ℝ) * ((rPlus r : ℝ) - (rMinus r : ℝ)) := by
  have hfun :
      (fun y : k → ℤ ↦ ((x_t + B *ᵥ y) v : ℝ)) =
        fun y : k → ℤ ↦ (x_t v : ℝ) + ∑ r : k, (B v r : ℝ) * (y r : ℝ) := by
    ext y
    simp [mulVec, dotProduct]
  have hint_sum :
      Integrable (fun y : k → ℤ ↦ ∑ r : k, (B v r : ℝ) * (y r : ℝ))
        (skellamVecMeasure rPlus rMinus) :=
    integrable_finsetSum Finset.univ fun r _ ↦
      (integrable_coord_skellamVecMeasure rPlus rMinus r).const_mul (B v r : ℝ)
  rw [hfun, integral_add (integrable_const _) hint_sum, integral_const,
    probReal_univ, one_smul, integral_finsetSum Finset.univ
      (fun r _ ↦ (integrable_coord_skellamVecMeasure rPlus rMinus r).const_mul (B v r : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_skellamVecMeasure]

/-- Expected coordinate value `(x_t + B *ᵥ y) v` under the multivariate Skellam law
parametrized by the nonnegative posterior mean rates `(st.ratesPlus r).toNNReal` and
`(st.ratesMinus r).toNNReal` of a `SampleState`. -/
theorem integral_candidate_sampleState {n k : Type*} [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (st : SampleState n k)
    (hPlus : ∀ r, 0 ≤ st.ratesPlus r) (hMinus : ∀ r, 0 ≤ st.ratesMinus r) (v : n) :
    ∫ y : k → ℤ, ((x_t + B *ᵥ y) v : ℝ)
        ∂skellamVecMeasure (fun r ↦ (st.ratesPlus r).toNNReal)
          (fun r ↦ (st.ratesMinus r).toNNReal) =
      (x_t v : ℝ) + ∑ r : k, (B v r : ℝ) * (st.ratesPlus r - st.ratesMinus r) := by
  rw [integral_candidate_skellamVecMeasure]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Real.coe_toNNReal _ (hPlus r), Real.coe_toNNReal _ (hMinus r)]

/-- Conditional expectation centroid identity after `updateLoop`: when `st₀` has nonnegative
prior shapes and unit prior rates `st₀.betaPlus = 1`, `st₀.betaMinus = 1`, the expected next
candidate coordinate `((x_t + B *ᵥ y) v : ℝ)` under the updated Skellam proposal law equals
`(x_t v : ℝ)` plus `B`'s action on the averaged accepted move vector. -/
theorem integral_candidate_updateLoop {n k : Type*} [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ)
    (hαP : ∀ r, 0 ≤ st₀.alphaPlus r) (hαM : ∀ r, 0 ≤ st₀.alphaMinus r)
    (hβP : ∀ r, st₀.betaPlus r = 1) (hβM : ∀ r, st₀.betaMinus r = 1) (v : n) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    ∫ y : k → ℤ, ((x_t + B *ᵥ y) v : ℝ)
        ∂skellamVecMeasure (fun r ↦ (st.ratesPlus r).toNNReal)
          (fun r ↦ (st.ratesMinus r).toNNReal) =
      (x_t v : ℝ) + ∑ r : k, (B v r : ℝ) *
        (((st₀.alphaPlus r - st₀.alphaMinus r) +
          ∑ i : Fin I, ∑ j : Fin J, acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r) /
          (1 + ((st.discovered \ st₀.discovered).card : ℝ))) := by
  intro st
  have hPlus : ∀ r, 0 ≤ st.ratesPlus r := fun r ↦ by
    rw [SampleState.ratesPlus_apply]
    have ha : 0 ≤ st.alphaPlus r :=
      le_trans (hαP r) (le_of_updateLoop x_t B I J st₀ yPlus yMinus r).1
    have hb : 0 ≤ st.betaPlus r := by
      rw [(beta_updateLoop_eq x_t B I J st₀ yPlus yMinus hβP hβM r).1]
      positivity
    exact div_nonneg ha hb
  have hMinus : ∀ r, 0 ≤ st.ratesMinus r := fun r ↦ by
    rw [SampleState.ratesMinus_apply]
    have ha : 0 ≤ st.alphaMinus r :=
      le_trans (hαM r) (le_of_updateLoop x_t B I J st₀ yPlus yMinus r).2.1
    have hb : 0 ≤ st.betaMinus r := by
      rw [(beta_updateLoop_eq x_t B I J st₀ yPlus yMinus hβP hβM r).2]
      positivity
    exact div_nonneg ha hb
  rw [integral_candidate_sampleState x_t B st hPlus hMinus v]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ratesPlus_sub_ratesMinus_updateLoop x_t B I J st₀ yPlus yMinus hβP hβM r]

/-- Symmetric prior specialization of `integral_candidate_updateLoop` when
`st₀.alphaPlus = st₀.alphaMinus` and `st₀.betaPlus r = 1`, `st₀.betaMinus r = 1`. -/
theorem integral_candidate_updateLoop_symmetric {n k : Type*}
    [Fintype n] [Fintype k]
    (x_t : n → ℤ) (B : Matrix n k ℤ) (I J : ℕ) (st₀ : SampleState n k)
    (yPlus yMinus : Fin I → Fin J → k → ℕ)
    (hαP : ∀ r, 0 ≤ st₀.alphaPlus r) (hα : st₀.alphaPlus = st₀.alphaMinus)
    (hβP : ∀ r, st₀.betaPlus r = 1) (hβM : ∀ r, st₀.betaMinus r = 1) (v : n) :
    let st := updateLoop x_t B I J st₀ yPlus yMinus
    ∫ y : k → ℤ, ((x_t + B *ᵥ y) v : ℝ)
        ∂skellamVecMeasure (fun r ↦ (st.ratesPlus r).toNNReal)
          (fun r ↦ (st.ratesMinus r).toNNReal) =
      (x_t v : ℝ) + ∑ r : k, (B v r : ℝ) *
        ((∑ i : Fin I, ∑ j : Fin J, acceptedMoveCoord x_t B I J st₀ yPlus yMinus i j r) /
          (1 + ((st.discovered \ st₀.discovered).card : ℝ))) := by
  have hαM : ∀ r, 0 ≤ st₀.alphaMinus r := fun r ↦ by
    rw [← (funext_iff.mp hα) r]
    exact hαP r
  dsimp only
  rw [integral_candidate_updateLoop x_t B I J st₀ yPlus yMinus hαP hαM hβP hβM v]
  have hzero : ∀ r, st₀.alphaPlus r - st₀.alphaMinus r = 0 := fun r ↦ by
    rw [(funext_iff.mp hα) r, sub_self]
  simp_rw [hzero, zero_add]

/-- Benchmark witness on the $2 \times 4$ twisted cubic lattice basis: starting from
`p₁ = ![1, 0, 0, 1]` with symmetric prior `α₀ = (1/2, 1/2)`, `β₀ = (1, 1)`, a single step with
`(yPlus, yMinus) = (![0, 0], ![1, 1])` discovers `p₂ = ![0, 1, 1, 0]` across the Markov-basis
bottleneck and updates the posterior mean rates to `(1/4, 1/4)` and `(3/4, 3/4)`. -/
theorem twistedCubic_sampleSingleStep_connects :
    let B : Matrix (Fin 4) (Fin 2) ℤ :=
      Matrix.of fun i r ↦
        if r = 0 then ![1, -2, 1, 0] i else ![0, 1, -2, 1] i
    let p₁ : Fin 4 → ℤ := ![1, 0, 0, 1]
    let p₂ : Fin 4 → ℤ := ![0, 1, 1, 0]
    let st₀ : SampleState (Fin 4) (Fin 2) :=
      { alphaPlus := fun _ ↦ 1 / 2
        alphaMinus := fun _ ↦ 1 / 2
        betaPlus := fun _ ↦ 1
        betaMinus := fun _ ↦ 1
        discovered := {p₁} }
    let st₁ := sampleSingleStep p₁ B st₀ ![0, 0] ![1, 1]
    p₂ ∈ st₁.discovered ∧ (∀ r, st₁.ratesPlus r = 1 / 4) ∧ (∀ r, st₁.ratesMinus r = 3 / 4) := by
  intro B p₁ p₂ st₀ st₁
  have hcand : p₁ + B *ᵥ (fun r : Fin 2 ↦ ((![0, 0] r : ℕ) : ℤ) - ((![1, 1] r : ℕ) : ℤ)) = p₂ := by
    ext i
    fin_cases i <;> simp [B, p₁, p₂, mulVec, dotProduct]
  have hcond :
      (∀ j, 0 ≤ (p₁ + B *ᵥ (fun r : Fin 2 ↦ ((![0, 0] r : ℕ) : ℤ) - ((![1, 1] r : ℕ) : ℤ))) j) ∧
        (p₁ + B *ᵥ (fun r : Fin 2 ↦ ((![0, 0] r : ℕ) : ℤ) - ((![1, 1] r : ℕ) : ℤ))) ∉
          st₀.discovered := by
    rw [hcand]
    refine ⟨fun j ↦ by fin_cases j <;> decide, ?_⟩
    simp only [st₀, Finset.mem_singleton]
    intro heq
    have h0 := (funext_iff.mp heq) 0
    simp [p₁, p₂] at h0
  have hst₁ :
      st₁ =
        { alphaPlus := fun r ↦ st₀.alphaPlus r + ((![0, 0] r : ℕ) : ℝ)
          alphaMinus := fun r ↦ st₀.alphaMinus r + ((![1, 1] r : ℕ) : ℝ)
          betaPlus := fun r ↦ st₀.betaPlus r + 1
          betaMinus := fun r ↦ st₀.betaMinus r + 1
          discovered := insert p₂ st₀.discovered } := by
    dsimp only [st₁, sampleSingleStep]
    rw [ite_eq_left hcond, hcand]
  rw [hst₁]
  refine ⟨Finset.mem_insert_self _ _, fun r ↦ ?_, fun r ↦ ?_⟩
  · fin_cases r <;> simp [SampleState.ratesPlus, st₀] <;> norm_num
  · fin_cases r <;> simp [SampleState.ratesMinus, st₀] <;> norm_num

end Papers.arxiv_2307_02428
