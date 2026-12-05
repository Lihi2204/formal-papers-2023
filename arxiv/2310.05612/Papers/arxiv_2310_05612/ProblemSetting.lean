module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Dienstbier, F. Liers, J. Rolfes, "A
   Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
   Determined by Simple Functions", arXiv:2310.05612, https://arxiv.org/abs/2310.05612. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Problem Setting, Simple Functions, and Moment–Confidence Ambiguity Sets

This module formalizes the problem formulation, special cases, academic examples, Radon measure
duality pairing, moment-and-confidence ambiguity constraints, Schur-complement equivalences, and
Urysohn continuous approximations under standard Lean axioms for Dienstbier, Liers, and Rolfes,
*A Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
Determined by Simple Functions* (`arXiv:2310.05612`):

1. **General distributionally robust constraints and stochastic/robust specializations**:
   `IsDROFeasible`, infimum reformulation `isDROFeasible_iff_le_sInf`, singleton stochastic
   reduction `isDROFeasible_singleton_iff`, and Dirac point-mass robust reduction
   `isDROFeasible_diracImage_iff` and `isDROFeasible_diracImage_iff_le_sInf`.
2. **Multivariate simple functions, Case 1, portfolio mean-variance model, and Case 2 hypercubes**:
   `simpleFunc`, Bochner integrability `integrable_simpleFunc`, exact probability-weighted sum
   identity `integral_simpleFunc_eq_sum`, `IsSimpleDROFeasible`, `isDROFeasible_simpleFunc_iff`,
   `IsCase1Feasible`, `portfolioSimplex`, `convex_portfolioSimplex`, `concaveOn_neg_diagQuad`,
   `dotProduct_diagonal_mulVec_eq`, `integral_portfolioReturn_eq`, `hypercube`,
   `isClosed_hypercube`, `isCompact_hypercube`, `measurableSet_hypercube`,
   `hypercube_nonempty_iff`, `case2LinearObj`, `IsCase2Feasible`, and nonconvexity/nonconcavity
   witnesses `not_convexOn_hypercube_indicator` and `not_convexOn_hypercube_indicator_decision`.
3. **Radon measure pairing and probability normalization**:
   `radonPairing` on `C(T, ℝ)` and `MeasureTheory.RadonSignedMeasure T`, together with the two-sided
   unit-function integral characterization `isProbabilityMeasure_iff_integral_one_bounds` and
   `isProbabilityMeasure_iff_radonPairing_one_bounds`.
4. **Moment matrices, Schur complement, covariance decomposition, confidence sets, and Urysohn
   approximators**: `signReal`, `firstMomentSymm`, `posSecondMomentSymm`, `secondMomentSymm`,
   linearity and continuity of the moment maps, exact Schur-complement equivalences
   `posSemidef_fromBlocks_firstMoment_iff_schur` and `posSemidef_integral_firstMoment_iff_schur`,
   centered second-moment decomposition `integral_sub_mul_sub_eq_covMatrix_add`, covariance upper
   bound `posSemidef_covMatrix_bound_of_secondMoment` and mean-matched equivalence
   `posSemidef_secondMoment_iff_covMatrix_of_mean_eq`, confidence-set sign reductions, and
   `SatisfiesUrysohnApprox` with normal-space Urysohn existence theorems
   `exists_urysohn_upper_approx` and `exists_urysohn_lower_approx`.

## Main declarations

- `Papers.arxiv_2310_05612.IsDROFeasible`,
  `Papers.arxiv_2310_05612.isDROFeasible_singleton_iff`,
  `Papers.arxiv_2310_05612.isDROFeasible_diracImage_iff`
- `Papers.arxiv_2310_05612.simpleFunc`,
  `Papers.arxiv_2310_05612.integral_simpleFunc_eq_sum`,
  `Papers.arxiv_2310_05612.IsSimpleDROFeasible`,
  `Papers.arxiv_2310_05612.isDROFeasible_simpleFunc_iff`,
  `Papers.arxiv_2310_05612.IsCase1Feasible`
- `Papers.arxiv_2310_05612.portfolioSimplex`,
  `Papers.arxiv_2310_05612.convex_portfolioSimplex`,
  `Papers.arxiv_2310_05612.concaveOn_neg_diagQuad`,
  `Papers.arxiv_2310_05612.dotProduct_diagonal_mulVec_eq`,
  `Papers.arxiv_2310_05612.integral_portfolioReturn_eq`
- `Papers.arxiv_2310_05612.hypercube`,
  `Papers.arxiv_2310_05612.isCompact_hypercube`,
  `Papers.arxiv_2310_05612.case2LinearObj`,
  `Papers.arxiv_2310_05612.IsCase2Feasible`,
  `Papers.arxiv_2310_05612.not_convexOn_hypercube_indicator`
- `Papers.arxiv_2310_05612.radonPairing`,
  `Papers.arxiv_2310_05612.isProbabilityMeasure_iff_integral_one_bounds`
- `Papers.arxiv_2310_05612.signReal`,
  `Papers.arxiv_2310_05612.firstMomentSymm`,
  `Papers.arxiv_2310_05612.posSecondMomentSymm`,
  `Papers.arxiv_2310_05612.secondMomentSymm`,
  `Papers.arxiv_2310_05612.posSemidef_integral_firstMoment_iff_schur`,
  `Papers.arxiv_2310_05612.erratum_firstMoment_ellipsoid_missing_inv`,
  `Papers.arxiv_2310_05612.integral_sub_mul_sub_eq_covMatrix_add`,
  `Papers.arxiv_2310_05612.posSemidef_covMatrix_bound_of_secondMoment`,
  `Papers.arxiv_2310_05612.posSemidef_secondMoment_iff_covMatrix_of_mean_eq`
- `Papers.arxiv_2310_05612.SatisfiesUrysohnApprox`,
  `Papers.arxiv_2310_05612.exists_urysohn_upper_approx`,
  `Papers.arxiv_2310_05612.exists_urysohn_lower_approx`

## Source correspondence

- `introduction.tex`, `\eqref{Eq: DRO_constraint}` and stochastic/robust specializations:
  `IsDROFeasible`, `isDROFeasible_iff_le_sInf`, `isDROFeasible_singleton_iff`,
  `isDROFeasible_diracImage_iff`, `isDROFeasible_diracImage_iff_le_sInf`.
- `problem-setting.tex`, `\eqref{Eq: DRO_constraint_Prob}`, `\eqref{Prob: Case1}`:
  `simpleFunc`, `integrable_simpleFunc`, `integral_simpleFunc_eq_sum`, `IsSimpleDROFeasible`,
  `isDROFeasible_simpleFunc_iff`, `IsCase1Feasible`.
- `problem-setting.tex`, portfolio mean-variance example (lines 33–49):
  `portfolioSimplex`, `convex_portfolioSimplex`, `concaveOn_neg_diagQuad`,
  `dotProduct_diagonal_mulVec_eq`, `integral_portfolioReturn_eq`,
  `isDROFeasible_portfolioReturn_iff`.
- `problem-setting.tex`, `\eqref{Prob: Case2}` (lines 51–64):
  `hypercube`, `isClosed_hypercube`, `isCompact_hypercube`, `measurableSet_hypercube`,
  `hypercube_nonempty_iff`, `convex_hypercube`, `case2LinearObj`, `IsCase2Feasible`,
  `isCase2Feasible_iff_isDROFeasible`, `not_convexOn_hypercube_indicator`,
  `not_convexOn_hypercube_indicator_decision`.
- `problem-setting.tex`, `\eqref{Prob: DRO_with_undefined_ambiguity_set}` and
  `\eqref{Constr: DRO_with_undefined_ambiguity_set_norm_1}`–
  `\eqref{Constr: DRO_with_undefined_ambiguity_set_norm_2}`:
  `radonPairing`, `isProbabilityMeasure_iff_integral_one_bounds`,
  `isProbabilityMeasure_iff_radonPairing_one_bounds`.
- `problem-setting.tex`, `\eqref{Eq: Sec2_first_moment}`, `\eqref{Eq: Sec2_second_moment}`,
  `\eqref{Eq: Sec2_confidence_sets}`:
  `signReal`, `firstMomentSymm`, `posSecondMomentSymm`, `secondMomentSymm`,
  `posSemidef_fromBlocks_firstMoment_iff_schur`, `posSemidef_integral_firstMoment_iff_schur`,
  `erratum_firstMoment_ellipsoid_missing_inv`, `integral_sub_mul_sub_eq_covMatrix_add`,
  `posSemidef_covMatrix_bound_of_secondMoment`, `posSemidef_secondMoment_iff_covMatrix_of_mean_eq`,
  `confidence_bound_iff_of_pos`, `confidence_bound_iff_of_neg`,
  `confidence_bounds_univ_iff_isProbabilityMeasure`, `isProbabilityMeasure_of_confidence_univ`.
- `dist-rob-indicator-functions.tex`, `\eqref{Eq: Urysohn_approx}`:
  `SatisfiesUrysohnApprox`, `SatisfiesUrysohnApprox.simpleFunc_le`,
  `SatisfiesUrysohnApprox.integral_simpleFunc_le`,
  `SatisfiesUrysohnApprox.integral_confidence_le`, `exists_urysohn_upper_approx`,
  `exists_urysohn_lower_approx`.

## Formalization Notes

- In `problem-setting.tex` (line 118), the prose preceding `\eqref{Eq: Sec2_first_moment}` writes
  the ellipsoidal first-moment bound as
  $\varepsilon_\mu - (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top \Sigma
  (\mathbb{E}_{\mathbb{P}}(t) - \mu) \ge 0$, whereas the Schur complement of the positive
  semidefinite block constraint `\eqref{Eq: Sec2_first_moment}` with positive definite top-left
  block $\Sigma$ is
  $\varepsilon_\mu - (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top \Sigma^{-1}
  (\mathbb{E}_{\mathbb{P}}(t) - \mu) \ge 0$ (`posSemidef_integral_firstMoment_iff_schur`). The
  declaration `erratum_firstMoment_ellipsoid_missing_inv` gives a concrete one-dimensional witness
  ($T = [0, 2]$, $\Sigma = 2$, $\mu = 0$, $\varepsilon_\mu = 1$, $\mathbb{P} = \delta_1$) satisfying
  `\eqref{Eq: Sec2_first_moment}` while violating the uninverted prose inequality.
- In `problem-setting.tex` (lines 130–133), `\eqref{Eq: Sec2_second_moment}` constrains the
  second-moment matrix around the nominal vector $\mu$, which decomposes as
  $\mathrm{Cov}_{\mathbb{P}}(t) + (\mathbb{E}_{\mathbb{P}}(t) - \mu)
  (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top$ (`integral_sub_mul_sub_eq_covMatrix_add`). Thus
  `\eqref{Eq: Sec2_second_moment}` always implies $\mathrm{Cov}_{\mathbb{P}}(t) \preceq
  \varepsilon_\Sigma \Sigma$ (`posSemidef_covMatrix_bound_of_secondMoment`), with equivalence when
  $\mathbb{E}_{\mathbb{P}}(t) = \mu$ (`posSemidef_secondMoment_iff_covMatrix_of_mean_eq`), while
  `erratum_secondMoment_covMatrix_not_iff` exhibits a one-dimensional witness with
  $\mathbb{E}_{\mathbb{P}}(t) \ne \mu$ satisfying $\mathrm{Cov}_{\mathbb{P}}(t) \preceq
  \varepsilon_\Sigma \Sigma$ ($\varepsilon_\Sigma = 1$) but not `\eqref{Eq: Sec2_second_moment}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2310_05612

/-! ### 1. General DRO Constraint and Stochastic / Robust Specializations -/

section GeneralDRO

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Distributionally robust feasibility of a decision `x : α` with lower threshold `b : ℝ`,
ambiguity set `ambig : Set (Measure Ω)`, and integrand `v : α → Ω → ℝ`: `v x` is Bochner integrable
under every `P ∈ ambig` and `b ≤ ∫ t, v x t ∂P` holds for every `P ∈ ambig`. -/
def IsDROFeasible (b : ℝ) (ambig : Set (Measure Ω)) (v : α → Ω → ℝ) (x : α) : Prop :=
  (∀ P ∈ ambig, Integrable (v x) P) ∧ ∀ P ∈ ambig, b ≤ ∫ t, v x t ∂P

lemma isDROFeasible_def (b : ℝ) (ambig : Set (Measure Ω)) (v : α → Ω → ℝ) (x : α) :
    IsDROFeasible b ambig v x =
      ((∀ P ∈ ambig, Integrable (v x) P) ∧ ∀ P ∈ ambig, b ≤ ∫ t, v x t ∂P) := rfl

@[simp, grind =]
lemma isDROFeasible_iff {b : ℝ} {ambig : Set (Measure Ω)} {v : α → Ω → ℝ} {x : α} :
    IsDROFeasible b ambig v x ↔
      (∀ P ∈ ambig, Integrable (v x) P) ∧ ∀ P ∈ ambig, b ≤ ∫ t, v x t ∂P := .rfl

/-- When the ambiguity set `ambig` is nonempty and the expectation values on `ambig` are bounded
below, `IsDROFeasible b ambig v x` is equivalent to integrability on `ambig` together with the
worst-case infimum inequality `b ≤ sInf ((fun P ↦ ∫ t, v x t ∂P) '' ambig)`. -/
theorem isDROFeasible_iff_le_sInf {b : ℝ} {ambig : Set (Measure Ω)} {v : α → Ω → ℝ} {x : α}
    (hNe : ambig.Nonempty) (hBdd : BddBelow ((fun P ↦ ∫ t, v x t ∂P) '' ambig)) :
    IsDROFeasible b ambig v x ↔
      (∀ P ∈ ambig, Integrable (v x) P) ∧ b ≤ sInf ((fun P ↦ ∫ t, v x t ∂P) '' ambig) := by
  rw [isDROFeasible_iff, le_csInf_iff hBdd (hNe.image _)]
  refine and_congr_right fun _ ↦ ⟨?_, fun h P hP ↦ h _ ⟨P, hP, rfl⟩⟩
  rintro h _ ⟨P, hP, rfl⟩
  exact h P hP

/-- **Stochastic specialization**: for a singleton ambiguity set `{P}`, `IsDROFeasible b {P} v x`
reduces to `Integrable (v x) P ∧ b ≤ ∫ t, v x t ∂P`. -/
@[grind =]
theorem isDROFeasible_singleton_iff {b : ℝ} {P : Measure Ω} {v : α → Ω → ℝ} {x : α} :
    IsDROFeasible b {P} v x ↔ Integrable (v x) P ∧ b ≤ ∫ t, v x t ∂P := by
  simp [isDROFeasible_iff]

/-- **Robust specialization**: when `ambig = Measure.dirac '' T` on a space with measurable
singletons, `IsDROFeasible b (Measure.dirac '' T) v x` is equivalent to the deterministic robust
constraint `∀ t ∈ T, b ≤ v x t`. -/
theorem isDROFeasible_diracImage_iff [MeasurableSingletonClass Ω] {b : ℝ} {T : Set Ω}
    {v : α → Ω → ℝ} {x : α} :
    IsDROFeasible b (Measure.dirac '' T) v x ↔ ∀ t ∈ T, b ≤ v x t := by
  rw [isDROFeasible_iff]
  refine ⟨fun ⟨_, hle⟩ t ht ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have hb := hle (Measure.dirac t) ⟨t, ht, rfl⟩
    rwa [integral_dirac] at hb
  · rintro _ ⟨t, _, rfl⟩
    exact integrable_dirac (by simp)
  · rintro _ ⟨t, ht, rfl⟩
    rw [integral_dirac]
    exact h t ht

/-- **Robust infimum specialization**: when `T` is nonempty and `v x '' T` is bounded below on a
space with measurable singletons, `IsDROFeasible b (Measure.dirac '' T) v x` is equivalent to
`b ≤ sInf (v x '' T)`. -/
theorem isDROFeasible_diracImage_iff_le_sInf [MeasurableSingletonClass Ω] {b : ℝ} {T : Set Ω}
    {v : α → Ω → ℝ} {x : α} (hNe : T.Nonempty) (hBdd : BddBelow (v x '' T)) :
    IsDROFeasible b (Measure.dirac '' T) v x ↔ b ≤ sInf (v x '' T) := by
  rw [isDROFeasible_diracImage_iff, le_csInf_iff hBdd (hNe.image _)]
  refine ⟨?_, fun h t ht ↦ h _ ⟨t, ht, rfl⟩⟩
  rintro h _ ⟨t, ht, rfl⟩
  exact h t ht

end GeneralDRO

/-! ### 2. Multivariate Simple Functions, Case 1, Portfolio Example, and Case 2 Hypercubes -/

section SimpleFunctions

variable {k : ℕ} {Ω : Type*}

/-- Multivariate simple function `t ↦ ∑ i : Fin k, x i * (X i).indicator 1 t` determined by scalar
weights `x : Fin k → ℝ` and events `X : Fin k → Set Ω`. -/
def simpleFunc (x : Fin k → ℝ) (X : Fin k → Set Ω) (t : Ω) : ℝ :=
  ∑ i : Fin k, x i * (X i).indicator 1 t

lemma simpleFunc_def (x : Fin k → ℝ) (X : Fin k → Set Ω) :
    simpleFunc x X = fun t ↦ ∑ i : Fin k, x i * (X i).indicator 1 t := rfl

@[simp, grind =]
lemma simpleFunc_apply (x : Fin k → ℝ) (X : Fin k → Set Ω) (t : Ω) :
    simpleFunc x X t = ∑ i : Fin k, x i * (X i).indicator 1 t := rfl

section MeasurableSimple

variable [MeasurableSpace Ω]

/-- Every `simpleFunc x X` with measurable events `X i` is Bochner integrable under any finite
measure `P : Measure Ω`. -/
theorem integrable_simpleFunc (P : Measure Ω) [IsFiniteMeasure P] (x : Fin k → ℝ)
    (X : Fin k → Set Ω) (hX : ∀ i, MeasurableSet (X i)) :
    Integrable (simpleFunc x X) P := by
  rw [simpleFunc_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((integrable_const (1 : ℝ)).indicator (hX i)).const_mul (x i)

/-- **Expectation of a simple function**: for any finite measure `P : Measure Ω` and measurable
events `X : Fin k → Set Ω`, `∫ t, simpleFunc x X t ∂P = ∑ i, x i * P.real (X i)`. -/
theorem integral_simpleFunc_eq_sum (P : Measure Ω) [IsFiniteMeasure P] (x : Fin k → ℝ)
    (X : Fin k → Set Ω) (hX : ∀ i, MeasurableSet (X i)) :
    ∫ t, simpleFunc x X t ∂P = ∑ i : Fin k, x i * P.real (X i) := by
  simp only [simpleFunc_apply]
  have hint (i : Fin k) : Integrable (fun t ↦ x i * (X i).indicator (1 : Ω → ℝ) t) P :=
    ((integrable_const (1 : ℝ)).indicator (hX i)).const_mul (x i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hX i)]

/-- Probability-weighted simple-function DRO feasibility: `b ≤ ∑ i, x i * P.real (X i)` for every
`P ∈ ambig`. -/
def IsSimpleDROFeasible (b : ℝ) (ambig : Set (Measure Ω)) (X : Fin k → Set Ω) (x : Fin k → ℝ) :
    Prop :=
  ∀ P ∈ ambig, b ≤ ∑ i : Fin k, x i * P.real (X i)

lemma isSimpleDROFeasible_def (b : ℝ) (ambig : Set (Measure Ω)) (X : Fin k → Set Ω)
    (x : Fin k → ℝ) :
    IsSimpleDROFeasible b ambig X x = ∀ P ∈ ambig, b ≤ ∑ i : Fin k, x i * P.real (X i) := rfl

@[simp, grind =]
lemma isSimpleDROFeasible_iff {b : ℝ} {ambig : Set (Measure Ω)} {X : Fin k → Set Ω}
    {x : Fin k → ℝ} :
    IsSimpleDROFeasible b ambig X x ↔ ∀ P ∈ ambig, b ≤ ∑ i : Fin k, x i * P.real (X i) := .rfl

/-- Infimum form of `IsSimpleDROFeasible` when `ambig` is nonempty and bounded below. -/
theorem isSimpleDROFeasible_iff_le_sInf {b : ℝ} {ambig : Set (Measure Ω)} {X : Fin k → Set Ω}
    {x : Fin k → ℝ} (hNe : ambig.Nonempty)
    (hBdd : BddBelow ((fun P : Measure Ω ↦ ∑ i : Fin k, x i * P.real (X i)) '' ambig)) :
    IsSimpleDROFeasible b ambig X x ↔
      b ≤ sInf ((fun P : Measure Ω ↦ ∑ i : Fin k, x i * P.real (X i)) '' ambig) := by
  rw [isSimpleDROFeasible_iff, le_csInf_iff hBdd (hNe.image _)]
  refine ⟨?_, fun h P hP ↦ h _ ⟨P, hP, rfl⟩⟩
  rintro h _ ⟨P, hP, rfl⟩
  exact h P hP

/-- Equivalence between `IsDROFeasible` for `simpleFunc · X` and `IsSimpleDROFeasible` whenever
all measures in `ambig` are finite and all events `X i` are measurable. -/
theorem isDROFeasible_simpleFunc_iff {b : ℝ} {ambig : Set (Measure Ω)} {X : Fin k → Set Ω}
    {x : Fin k → ℝ} (hFin : ∀ P ∈ ambig, IsFiniteMeasure P) (hX : ∀ i, MeasurableSet (X i)) :
    IsDROFeasible b ambig (fun y ↦ simpleFunc y X) x ↔ IsSimpleDROFeasible b ambig X x := by
  rw [isDROFeasible_iff, isSimpleDROFeasible_iff]
  refine ⟨fun ⟨_, hle⟩ P hP ↦ ?_, fun h ↦ ⟨fun P hP ↦ ?_, fun P hP ↦ ?_⟩⟩
  · let _ : IsFiniteMeasure P := hFin P hP
    have hleP := hle P hP
    rwa [integral_simpleFunc_eq_sum P x X hX] at hleP
  · let _ : IsFiniteMeasure P := hFin P hP
    exact integrable_simpleFunc P x X hX
  · let _ : IsFiniteMeasure P := hFin P hP
    rw [integral_simpleFunc_eq_sum P x X hX]
    exact h P hP

/-- Feasibility predicate for Case 1 (fixed events `X : Fin k → Set Ω`, decision weights
`x ∈ C ⊆ (Fin k → ℝ)`). -/
def IsCase1Feasible (C : Set (Fin k → ℝ)) (b : ℝ) (ambig : Set (Measure Ω)) (X : Fin k → Set Ω)
    (x : Fin k → ℝ) : Prop :=
  x ∈ C ∧ IsSimpleDROFeasible b ambig X x

lemma isCase1Feasible_def (C : Set (Fin k → ℝ)) (b : ℝ) (ambig : Set (Measure Ω))
    (X : Fin k → Set Ω) (x : Fin k → ℝ) :
    IsCase1Feasible C b ambig X x = (x ∈ C ∧ IsSimpleDROFeasible b ambig X x) := rfl

@[simp, grind =]
lemma isCase1Feasible_iff {C : Set (Fin k → ℝ)} {b : ℝ} {ambig : Set (Measure Ω)}
    {X : Fin k → Set Ω} {x : Fin k → ℝ} :
    IsCase1Feasible C b ambig X x ↔ x ∈ C ∧ IsSimpleDROFeasible b ambig X x := .rfl

end MeasurableSimple

end SimpleFunctions

/-! ### Portfolio Mean-Variance Academic Example -/

section PortfolioExample

/-- Standard portfolio simplex `{x : Fin n → ℝ | (∑ i, x i = 1) ∧ ∀ i, 0 ≤ x i}`. -/
def portfolioSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i}

lemma portfolioSimplex_def (n : ℕ) :
    portfolioSimplex n = {x | (∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i} := rfl

@[simp, grind =]
lemma mem_portfolioSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ portfolioSimplex n ↔ (∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i := .rfl

/-- The portfolio simplex `portfolioSimplex n` is convex. -/
theorem convex_portfolioSimplex (n : ℕ) : Convex ℝ (portfolioSimplex n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_portfolioSimplex_iff] at hx hy ⊢
  refine ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))⟩
  calc ∑ i : Fin n, (a • x + b • y) i
    _ = a * (∑ i : Fin n, x i) + b * (∑ i : Fin n, y i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
    _ = a * 1 + b * 1 := by rw [hx.1, hy.1]
    _ = 1 := by linarith

/-- When all diagonal variance bounds `σ i` are nonnegative, the negated diagonal quadratic risk
`x ↦ -∑ i, σ i * (x i) ^ 2` is concave on `Set.univ`. -/
theorem concaveOn_neg_diagQuad {n : ℕ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    ConcaveOn ℝ Set.univ (fun x : Fin n → ℝ ↦ -∑ i : Fin n, σ i * (x i) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change a * (-∑ i : Fin n, σ i * (x i) ^ 2) + b * (-∑ i : Fin n, σ i * (y i) ^ 2) ≤
    -∑ i : Fin n, σ i * ((a • x + b • y) i) ^ 2
  have hdiff :
      (-∑ i : Fin n, σ i * ((a • x + b • y) i) ^ 2) -
        (a * (-∑ i : Fin n, σ i * (x i) ^ 2) + b * (-∑ i : Fin n, σ i * (y i) ^ 2)) =
      ∑ i : Fin n, a * b * σ i * (x i - y i) ^ 2 := by
    have hb1 : b = 1 - a := by linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (-∑ i : Fin n, σ i * (a * x i + b * y i) ^ 2) -
          (a * (-∑ i : Fin n, σ i * (x i) ^ 2) + b * (-∑ i : Fin n, σ i * (y i) ^ 2))
      _ = (a * ∑ i : Fin n, σ i * (x i) ^ 2) + (b * ∑ i : Fin n, σ i * (y i) ^ 2) -
            ∑ i : Fin n, σ i * (a * x i + b * y i) ^ 2 := by ring
      _ = ∑ i : Fin n, (a * (σ i * (x i) ^ 2) + b * (σ i * (y i) ^ 2) -
            σ i * (a * x i + b * y i) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ i : Fin n, a * b * σ i * (x i - y i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hb1]
          ring
  have hnn : 0 ≤ ∑ i : Fin n, a * b * σ i * (x i - y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg ha hb) (hσ i)) (sq_nonneg _)
  linarith

/-- Quadratic form of a diagonal matrix `Matrix.diagonal σ` equals `∑ i, σ i * (x i) ^ 2`. -/
theorem dotProduct_diagonal_mulVec_eq {n : ℕ} (σ x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.diagonal σ) *ᵥ x = ∑ i : Fin n, σ i * (x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Expected return of a portfolio of binary event-payout assets `A i t = r i * (X i).indicator 1 t`
equals `∑ i, x i * r i * P.real (X i)`. -/
theorem integral_portfolioReturn_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (x r : Fin n → ℝ) (X : Fin n → Set Ω) (hX : ∀ i, MeasurableSet (X i)) :
    ∫ t, (∑ i : Fin n, x i * (r i * (X i).indicator 1 t)) ∂P =
      ∑ i : Fin n, x i * r i * P.real (X i) := by
  have hpt : (fun t ↦ ∑ i : Fin n, x i * (r i * (X i).indicator 1 t)) =
      simpleFunc (fun i ↦ x i * r i) X := by
    ext t
    simp only [simpleFunc_apply, mul_assoc]
  rw [hpt, integral_simpleFunc_eq_sum P (fun i ↦ x i * r i) X hX]

/-- Reduction of the portfolio binary-asset DRO return constraint to `IsSimpleDROFeasible` with
effective weights `i ↦ x i * r i`. -/
theorem isDROFeasible_portfolioReturn_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    {ambig : Set (Measure Ω)} {r : Fin n → ℝ} {X : Fin n → Set Ω} {x : Fin n → ℝ}
    (hFin : ∀ P ∈ ambig, IsFiniteMeasure P) (hX : ∀ i, MeasurableSet (X i)) :
    IsDROFeasible w ambig
        (fun (y : Fin n → ℝ) t ↦ ∑ i : Fin n, y i * (r i * (X i).indicator 1 t)) x ↔
      IsSimpleDROFeasible w ambig X (fun i ↦ x i * r i) := by
  have hfun : (fun (y : Fin n → ℝ) t ↦ ∑ i : Fin n, y i * (r i * (X i).indicator 1 t)) =
      fun y ↦ simpleFunc (fun i ↦ y i * r i) X := by
    ext y t
    simp only [simpleFunc_apply, mul_assoc]
  rw [hfun, ← isDROFeasible_simpleFunc_iff hFin hX]
  rfl

end PortfolioExample

/-! ### Case 2 Hypercubes and Nonconvexity -/

section Case2Hypercube

/-- Axis-aligned closed hypercube `[xMinus, xPlus] ⊆ EuclideanSpace ℝ (Fin m)` defined coordinate
by coordinate via `xMinus.ofLp j ≤ t.ofLp j ∧ t.ofLp j ≤ xPlus.ofLp j`. -/
def hypercube {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {t | ∀ j : Fin m, xMinus.ofLp j ≤ t.ofLp j ∧ t.ofLp j ≤ xPlus.ofLp j}

lemma hypercube_def {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    hypercube xMinus xPlus =
      {t | ∀ j : Fin m, xMinus.ofLp j ≤ t.ofLp j ∧ t.ofLp j ≤ xPlus.ofLp j} := rfl

@[simp, grind =]
lemma mem_hypercube_iff {m : ℕ} {xMinus xPlus t : EuclideanSpace ℝ (Fin m)} :
    t ∈ hypercube xMinus xPlus ↔
      ∀ j : Fin m, xMinus.ofLp j ≤ t.ofLp j ∧ t.ofLp j ≤ xPlus.ofLp j := .rfl

private lemma hypercube_eq_image_Icc {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    hypercube xMinus xPlus =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m ↦ ℝ).symm ''
        Set.Icc xMinus.ofLp xPlus.ofLp := by
  ext t
  simp only [mem_hypercube_iff, Set.mem_image, Set.mem_Icc, Pi.le_def]
  refine ⟨fun h ↦ ⟨t.ofLp, ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, rfl⟩, ?_⟩
  rintro ⟨u, ⟨h1, h2⟩, rfl⟩ j
  exact ⟨h1 j, h2 j⟩

/-- Every Euclidean hypercube `hypercube xMinus xPlus` is closed. -/
theorem isClosed_hypercube {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    IsClosed (hypercube xMinus xPlus) := by
  have heq : hypercube xMinus xPlus =
      ⋂ j : Fin m, (EuclideanSpace.proj j) ⁻¹' Set.Icc (xMinus.ofLp j) (xPlus.ofLp j) := by
    ext t
    simp [mem_hypercube_iff]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

/-- Every Euclidean hypercube `hypercube xMinus xPlus` is compact. -/
theorem isCompact_hypercube {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    IsCompact (hypercube xMinus xPlus) := by
  rw [hypercube_eq_image_Icc]
  exact isCompact_Icc.image (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m ↦ ℝ).symm.continuous

/-- Every Euclidean hypercube `hypercube xMinus xPlus` is Borel measurable. -/
theorem measurableSet_hypercube {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    MeasurableSet (hypercube xMinus xPlus) :=
  (isClosed_hypercube xMinus xPlus).measurableSet

/-- A Euclidean hypercube `hypercube xMinus xPlus` is nonempty if and only if
`xMinus.ofLp j ≤ xPlus.ofLp j` for every coordinate `j : Fin m`. -/
theorem hypercube_nonempty_iff {m : ℕ} {xMinus xPlus : EuclideanSpace ℝ (Fin m)} :
    (hypercube xMinus xPlus).Nonempty ↔ ∀ j : Fin m, xMinus.ofLp j ≤ xPlus.ofLp j :=
  ⟨fun ⟨_, ht⟩ j ↦ (ht j).1.trans (ht j).2, fun h ↦ ⟨xMinus, fun j ↦ ⟨le_rfl, h j⟩⟩⟩

/-- Every Euclidean hypercube `hypercube xMinus xPlus` is convex. -/
theorem convex_hypercube {m : ℕ} (xMinus xPlus : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (hypercube xMinus xPlus) := by
  intro u hu v hv a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * xMinus.ofLp j + b * xMinus.ofLp j = xMinus.ofLp j := by
    rw [← add_mul, hab, one_mul]
  have h2 : a * xPlus.ofLp j + b * xPlus.ofLp j = xPlus.ofLp j := by
    rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu j).1 ha, mul_le_mul_of_nonneg_left (hv j).1 hb],
    by linarith [mul_le_mul_of_nonneg_left (hu j).2 ha, mul_le_mul_of_nonneg_left (hv j).2 hb]⟩

/-- Linear objective function `∑ i, ∑ j, (cMinus i)_j (xMinus i)_j + (cPlus i)_j (xPlus i)_j`
for Case 2 hypercube boundary optimization. -/
def case2LinearObj {k m : ℕ} (cMinus cPlus xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)) :
    ℝ :=
  ∑ i : Fin k, ∑ j : Fin m,
    ((cMinus i).ofLp j * (xMinus i).ofLp j + (cPlus i).ofLp j * (xPlus i).ofLp j)

lemma case2LinearObj_def {k m : ℕ}
    (cMinus cPlus xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)) :
    case2LinearObj cMinus cPlus xMinus xPlus =
      ∑ i : Fin k, ∑ j : Fin m,
        ((cMinus i).ofLp j * (xMinus i).ofLp j + (cPlus i).ofLp j * (xPlus i).ofLp j) := rfl

/-- Feasibility predicate for Case 2 (fixed weights `x : Fin k → ℝ`, decision hypercube endpoints
`(xMinus, xPlus) ∈ C`). -/
def IsCase2Feasible {k m : ℕ}
    (C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m))))
    (b : ℝ) (ambig : Set (Measure (EuclideanSpace ℝ (Fin m)))) (x : Fin k → ℝ)
    (xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)) : Prop :=
  (xMinus, xPlus) ∈ C ∧ IsSimpleDROFeasible b ambig (fun i ↦ hypercube (xMinus i) (xPlus i)) x

lemma isCase2Feasible_def {k m : ℕ}
    (C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m))))
    (b : ℝ) (ambig : Set (Measure (EuclideanSpace ℝ (Fin m)))) (x : Fin k → ℝ)
    (xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)) :
    IsCase2Feasible C b ambig x xMinus xPlus =
      ((xMinus, xPlus) ∈ C ∧
        IsSimpleDROFeasible b ambig (fun i ↦ hypercube (xMinus i) (xPlus i)) x) := rfl

@[simp, grind =]
lemma isCase2Feasible_iff {k m : ℕ}
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b : ℝ} {ambig : Set (Measure (EuclideanSpace ℝ (Fin m)))} {x : Fin k → ℝ}
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)} :
    IsCase2Feasible C b ambig x xMinus xPlus ↔
      (xMinus, xPlus) ∈ C ∧
        IsSimpleDROFeasible b ambig (fun i ↦ hypercube (xMinus i) (xPlus i)) x := .rfl

/-- Equivalence between `IsCase2Feasible` and `IsDROFeasible` for the hypercube simple function
whenever all measures in `ambig` are finite. -/
theorem isCase2Feasible_iff_isDROFeasible {k m : ℕ}
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b : ℝ} {ambig : Set (Measure (EuclideanSpace ℝ (Fin m)))} {x : Fin k → ℝ}
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    (hFin : ∀ P ∈ ambig, IsFiniteMeasure P) :
    IsCase2Feasible C b ambig x xMinus xPlus ↔
      (xMinus, xPlus) ∈ C ∧
        IsDROFeasible b ambig
          (fun p : (Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)) ↦
            simpleFunc x (fun i ↦ hypercube (p.1 i) (p.2 i)))
          (xMinus, xPlus) := by
  rw [isCase2Feasible_iff]
  refine and_congr_right fun _ ↦ ?_
  have hmeas : ∀ i : Fin k, MeasurableSet (hypercube (xMinus i) (xPlus i)) :=
    fun i ↦ measurableSet_hypercube (xMinus i) (xPlus i)
  rw [← isDROFeasible_simpleFunc_iff hFin hmeas]
  simp only [isDROFeasible_iff]

/-- Even with fixed uncertainty `t = 0` in dimension `m = 1`, the hypercube indicator map
`(xMinus, xPlus) ↦ (hypercube xMinus xPlus).indicator 1 0` is neither convex nor concave on
`Set.univ`. -/
theorem not_convexOn_hypercube_indicator_decision :
    ¬ ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (hypercube p.1 p.2).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) 0) ∧
      ¬ ConcaveOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (hypercube p.1 p.2).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) 0) := by
  let v (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r
  refine ⟨fun hconv ↦ ?_, fun hconc ↦ ?_⟩
  · let p₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (v (-2), v (-1))
    let p₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (v 1, v 2)
    have hle := hconv.2 (Set.mem_univ p₀) (Set.mem_univ p₁)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hle
    have hp₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∉ hypercube p₀.1 p₀.2 := by
      rw [mem_hypercube_iff]
      intro h; have := (h 0).2; simp [p₀, v] at this; linarith
    have hp₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∉ hypercube p₁.1 p₁.2 := by
      rw [mem_hypercube_iff]
      intro h; have := (h 0).1; simp [p₁, v] at this; linarith
    have hmid : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        hypercube (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).1)
          (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).2) := by
      rw [mem_hypercube_iff]
      intro j
      simp only [p₀, p₁, v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      norm_num
    rw [Set.indicator_of_mem hmid, Set.indicator_of_notMem hp₀,
      Set.indicator_of_notMem hp₁] at hle
    simp only [Pi.one_apply, smul_eq_mul] at hle
    linarith
  · let q₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (v 0, v 0)
    let q₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (v 2, v 2)
    have hge := hconc.2 (Set.mem_univ q₀) (Set.mem_univ q₁)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hge
    have hq₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ hypercube q₀.1 q₀.2 := by
      rw [mem_hypercube_iff]
      intro j; simp [q₀, v]
    have hq₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∉ hypercube q₁.1 q₁.2 := by
      rw [mem_hypercube_iff]
      intro h; have h1 := (h 0).1; simp [q₁, v] at h1; linarith
    have hmid : (0 : EuclideanSpace ℝ (Fin 1)) ∉
        hypercube (((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).1)
          (((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).2) := by
      rw [mem_hypercube_iff]
      intro h
      have h0 := (h 0).1
      simp only [q₀, q₁, v, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul] at h0
      linarith
    rw [Set.indicator_of_notMem hmid, Set.indicator_of_mem hq₀,
      Set.indicator_of_notMem hq₁] at hge
    simp only [Pi.one_apply, smul_eq_mul] at hge
    linarith

/-- On `m = 1`, the joint hypercube indicator function
`(xMinus, xPlus, t) ↦ (hypercube xMinus xPlus).indicator 1 t` is neither convex nor concave on
`Set.univ`. -/
theorem not_convexOn_hypercube_indicator :
    ¬ ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (hypercube z.1 z.2.1).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) z.2.2) ∧
      ¬ ConcaveOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (hypercube z.1 z.2.1).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) z.2.2) := by
  obtain ⟨hncv, hncc⟩ := not_convexOn_hypercube_indicator_decision
  let embed : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun p ↦ (p.1, p.2, 0)
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp }
  refine ⟨fun h ↦ hncv ?_, fun h ↦ hncc ?_⟩
  · refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    simpa [embed] using h.2 (Set.mem_univ (embed p)) (Set.mem_univ (embed q)) ha hb hab
  · refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    simpa [embed] using h.2 (Set.mem_univ (embed p)) (Set.mem_univ (embed q)) ha hb hab

end Case2Hypercube

/-! ### 3. Radon Measure Pairing and Probability Normalization -/

section RadonNormalization

/-- For any measure `P` on a measurable space `T`, the two-sided constant-integral bounds
`1 ≤ ∫ _, (1 : ℝ) ∂P` and `-1 ≤ ∫ _, (-1 : ℝ) ∂P` hold if and only if `P` is a probability
measure (since `P.real Set.univ = 0` whenever `P Set.univ = ⊤`). -/
theorem isProbabilityMeasure_iff_integral_one_bounds {T : Type*} [MeasurableSpace T]
    (P : Measure T) :
    ((1 : ℝ) ≤ ∫ _, (1 : ℝ) ∂P ∧ (-1 : ℝ) ≤ ∫ _, (-1 : ℝ) ∂P) ↔ IsProbabilityMeasure P := by
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_neg_one]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_⟩, fun _ ↦ ?_⟩
  · have hreal : P.real Set.univ = 1 := by linarith
    rw [measureReal_def] at hreal
    exact (ENNReal.toReal_eq_one_iff (P Set.univ)).mp hreal
  · rw [probReal_univ]
    exact ⟨le_rfl, le_rfl⟩

/-- Canonical Radon duality pairing `⟨f, μ⟩ = μ.toContinuousMapDual f` between continuous
functions `f : C(T, ℝ)` and signed Radon measures `μ : RadonSignedMeasure T` on a compact metric
Borel space `T`. -/
def radonPairing {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (f : C(T, ℝ)) (μ : RadonSignedMeasure T) : ℝ :=
  μ.toContinuousMapDual f

lemma radonPairing_def {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] (f : C(T, ℝ)) (μ : RadonSignedMeasure T) :
    radonPairing f μ = μ.toContinuousMapDual f := rfl

/-- On any finite nonnegative measure `P : Measure T`, `radonPairing f (.ofMeasure P)` equals the
Bochner integral `∫ t, f t ∂P`. -/
@[simp, grind =]
theorem radonPairing_ofMeasure {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] (f : C(T, ℝ)) (P : Measure T) [IsFiniteMeasure P] :
    radonPairing f (RadonSignedMeasure.ofMeasure P) = ∫ t, f t ∂P := by
  rw [radonPairing_def, RadonSignedMeasure.toContinuousMapDual_ofMeasure]

/-- Probability normalization in terms of `radonPairing` on a compact metric Borel space `T`:
`1 ≤ ⟨1, P⟩` and `-1 ≤ ⟨-1, P⟩` hold if and only if `P` is a probability measure. -/
theorem isProbabilityMeasure_iff_radonPairing_one_bounds {T : Type*} [MetricSpace T]
    [CompactSpace T] [MeasurableSpace T] [BorelSpace T] (P : Measure T) [IsFiniteMeasure P] :
    ((1 : ℝ) ≤ radonPairing 1 (RadonSignedMeasure.ofMeasure P) ∧
      (-1 : ℝ) ≤ radonPairing (-1) (RadonSignedMeasure.ofMeasure P)) ↔
      IsProbabilityMeasure P := by
  rw [radonPairing_ofMeasure, radonPairing_ofMeasure]
  exact isProbabilityMeasure_iff_integral_one_bounds P

end RadonNormalization

/-! ### 4. Moment Matrices, Schur Complement, Second Moment, Confidence Sets, and Urysohn -/

section SignReal

/-- Real-valued sign function `signReal r ∈ {-1, 0, 1}`. -/
def signReal (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

lemma signReal_def (r : ℝ) :
    signReal r = if 0 < r then 1 else if r < 0 then -1 else 0 := rfl

@[simp, grind =]
lemma signReal_of_pos {r : ℝ} (hr : 0 < r) : signReal r = 1 := by
  rw [signReal_def]
  split_ifs
  rfl

@[simp, grind =]
lemma signReal_of_neg {r : ℝ} (hr : r < 0) : signReal r = -1 := by
  rw [signReal_def]
  have hnp : ¬ (0 < r) := not_lt.mpr hr.le
  split_ifs
  linarith

@[simp, grind =]
lemma signReal_zero : signReal 0 = 0 := by
  rw [signReal_def]
  split_ifs <;> linarith

/-- Oddness `signReal (-r) = -signReal r`. -/
@[simp]
theorem signReal_neg (r : ℝ) : signReal (-r) = -signReal r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [signReal_of_neg hr, signReal_of_pos (neg_pos.mpr hr), neg_neg]
  · simp
  · rw [signReal_of_pos hr, signReal_of_neg (neg_neg_of_pos hr)]

/-- Product `signReal r * r = |r|` for all `r : ℝ`. -/
@[simp]
theorem signReal_mul_self_eq_abs (r : ℝ) : signReal r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [signReal_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [signReal_of_pos hr, abs_of_pos hr, one_mul]

end SignReal

section FirstAndSecondMoments

/-- Symmetric `(m + 1) × (m + 1)` first-moment block matrix in `Matrix.SymmFrobenius (Fin m ⊕ Unit)`
with top-left block `S`, off-diagonal vector `t - μ`, and bottom-right scalar `epsMu`. -/
def firstMomentSymm {m : ℕ} (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) : Matrix.SymmFrobenius (Fin m ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.fromBlocks S.toMatrix
      (Matrix.replicateCol Unit fun j ↦ t.ofLp j - μ.ofLp j)
      (Matrix.replicateRow Unit fun j ↦ t.ofLp j - μ.ofLp j)
      (Matrix.of fun _ _ ↦ epsMu))
    (by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · exact S.toMatrix_apply_comm j i
      · rfl
      · rfl
      · rfl)

lemma firstMomentSymm_def {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    (firstMomentSymm S μ epsMu t).toMatrix =
      Matrix.fromBlocks S.toMatrix
        (Matrix.replicateCol Unit fun j ↦ t.ofLp j - μ.ofLp j)
        (Matrix.replicateRow Unit fun j ↦ t.ofLp j - μ.ofLp j)
        (Matrix.of fun _ _ ↦ epsMu) := rfl

/-- Underlying block matrix of `firstMomentSymm S μ epsMu t`. -/
theorem toMatrix_firstMomentSymm {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    (firstMomentSymm S μ epsMu t).toMatrix =
      Matrix.fromBlocks S.toMatrix
        (Matrix.replicateCol Unit fun j ↦ t.ofLp j - μ.ofLp j)
        (Matrix.replicateRow Unit fun j ↦ t.ofLp j - μ.ofLp j)
        (Matrix.of fun _ _ ↦ epsMu) := rfl

@[simp, grind =]
lemma toMatrix_firstMomentSymm_inl_inl {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    (firstMomentSymm S μ epsMu t).toMatrix (.inl i) (.inl j) = S.toMatrix i j := rfl

@[simp, grind =]
lemma toMatrix_firstMomentSymm_inl_inr {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (u : Unit) :
    (firstMomentSymm S μ epsMu t).toMatrix (.inl i) (.inr u) = t.ofLp i - μ.ofLp i := rfl

@[simp, grind =]
lemma toMatrix_firstMomentSymm_inr_inl {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m))
    (u : Unit) (j : Fin m) :
    (firstMomentSymm S μ epsMu t).toMatrix (.inr u) (.inl j) = t.ofLp j - μ.ofLp j := rfl

@[simp, grind =]
lemma toMatrix_firstMomentSymm_inr_inr {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) (u v : Unit) :
    (firstMomentSymm S μ epsMu t).toMatrix (.inr u) (.inr v) = epsMu := rfl

/-- Joint `ℝ`-linear map sending `(S, δ, epsMu)` to the block symmetric matrix
`firstMomentSymm S 0 epsMu δ`. -/
def firstMomentTotalLinear (m : ℕ) :
    (Matrix.SymmFrobenius (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) →ₗ[ℝ]
      Matrix.SymmFrobenius (Fin m ⊕ Unit) where
  toFun z := firstMomentSymm z.1 0 z.2.2 z.2.1
  map_add' z₁ z₂ := by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  map_smul' r z := by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp

/-- Representation `firstMomentSymm S μ epsMu t = firstMomentTotalLinear m (S, t - μ, epsMu)`. -/
theorem firstMomentSymm_eq_totalLinear {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    firstMomentSymm S μ epsMu t = firstMomentTotalLinear m (S, t - μ, epsMu) := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [firstMomentTotalLinear]

/-- Affine preservation of convex combinations in `t` by `firstMomentSymm S μ epsMu`. -/
theorem firstMomentSymm_one_sub_smul_add_smul {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu α : ℝ) (t₁ t₂ : EuclideanSpace ℝ (Fin m)) :
    firstMomentSymm S μ epsMu ((1 - α) • t₁ + α • t₂) =
      (1 - α) • firstMomentSymm S μ epsMu t₁ + α • firstMomentSymm S μ epsMu t₂ := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp <;> ring

/-- Continuity of `t ↦ firstMomentSymm S μ epsMu t` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_firstMomentSymm {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) :
    Continuous (firstMomentSymm S μ epsMu) := by
  have hlin : Continuous (firstMomentTotalLinear m) :=
    LinearMap.continuous_of_finiteDimensional (firstMomentTotalLinear m)
  have harg : Continuous (fun t : EuclideanSpace ℝ (Fin m) ↦ (S, t - μ, epsMu)) :=
    continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk continuous_const)
  have heq : firstMomentSymm S μ epsMu =
      (firstMomentTotalLinear m) ∘ (fun t : EuclideanSpace ℝ (Fin m) ↦ (S, t - μ, epsMu)) := by
    ext t : 1
    exact firstMomentSymm_eq_totalLinear S μ epsMu t
  rw [heq]
  exact hlin.comp harg

/-- Positive rank-one centered outer product `(t - μ)(t - μ)ᵀ ∈ Matrix.SymmFrobenius (Fin m)`. -/
def posSecondMomentSymm {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin m) :=
  Matrix.SymmFrobenius.outerSelf (t - μ)

lemma posSecondMomentSymm_def {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) :
    posSecondMomentSymm μ t = Matrix.SymmFrobenius.outerSelf (t - μ) := rfl

@[simp, grind =]
lemma toMatrix_posSecondMomentSymm_apply {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    (posSecondMomentSymm μ t).toMatrix i j = (t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) := by
  rw [posSecondMomentSymm_def, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.sub_apply,
    PiLp.sub_apply]

/-- Negated rank-one centered outer product `-(t - μ)(t - μ)ᵀ ∈ Matrix.SymmFrobenius (Fin m)` used
in the conic second-moment constraint. -/
def secondMomentSymm {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin m) :=
  -Matrix.SymmFrobenius.outerSelf (t - μ)

lemma secondMomentSymm_def {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) :
    secondMomentSymm μ t = -Matrix.SymmFrobenius.outerSelf (t - μ) := rfl

/-- `secondMomentSymm μ t` equals `-posSecondMomentSymm μ t`. -/
theorem secondMomentSymm_eq_neg_posSecondMomentSymm {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) :
    secondMomentSymm μ t = -posSecondMomentSymm μ t := rfl

@[simp, grind =]
lemma toMatrix_secondMomentSymm_apply {m : ℕ} (μ t : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    (secondMomentSymm μ t).toMatrix i j = -((t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j)) := by
  rw [secondMomentSymm_eq_neg_posSecondMomentSymm, map_neg, Matrix.neg_apply,
    toMatrix_posSecondMomentSymm_apply]

private lemma outerSelf_eq_sum_symmSingle {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius.outerSelf v =
      (∑ i : Fin m, (v.ofLp i ^ 2) • Matrix.SymmFrobenius.symmSingle i i) +
        (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (v.ofLp i * v.ofLp j) • Matrix.SymmFrobenius.symmSingle i j := by
  ext k l
  have hlhs : (Matrix.SymmFrobenius.outerSelf v).toMatrix k l = v.ofLp k * v.ofLp l := rfl
  have hrhs :
      (((∑ i : Fin m, (v.ofLp i ^ 2) • Matrix.SymmFrobenius.symmSingle i i) +
        (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (v.ofLp i * v.ofLp j) • Matrix.SymmFrobenius.symmSingle i j)).toMatrix k l =
      (∑ i : Fin m, v.ofLp i ^ 2 * (Matrix.SymmFrobenius.symmSingle i i).toMatrix k l) +
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          v.ofLp i * v.ofLp j * (Matrix.SymmFrobenius.symmSingle i j).toMatrix k l := by
    simp only [map_add, map_sum, map_smul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hlhs, hrhs]
  by_cases hkl : k = l
  · subst hkl
    have hdiag : ∑ i : Fin m, v.ofLp i ^ 2 * (Matrix.SymmFrobenius.symmSingle i i).toMatrix k k =
        v.ofLp k * v.ofLp k := by
      rw [Finset.sum_eq_single k]
      · rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left, mul_one, sq]
      · intro i _ hik
        rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hik.symm) (.inl hik.symm),
          mul_zero]
      · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
    have hoff : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        v.ofLp i * v.ofLp j * (Matrix.SymmFrobenius.symmSingle i j).toMatrix k k = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have h0 : (Matrix.SymmFrobenius.symmSingle i j).toMatrix k k = 0 := by
        by_cases hki : k = i
        · subst hki; exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne
            (.inr hji.symm) (.inl hji.symm)
        · exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hki) (.inr hki)
      rw [h0, mul_zero]
    rw [hdiag, hoff, mul_zero, add_zero]
  · have hdiag : ∑ i : Fin m, v.ofLp i ^ 2 * (Matrix.SymmFrobenius.symmSingle i i).toMatrix k l =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : (Matrix.SymmFrobenius.symmSingle i i).toMatrix k l = 0 := by
        by_cases hki : k = i
        · subst hki; exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne
            (.inr (Ne.symm hkl)) (.inr (Ne.symm hkl))
        · exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hki) (.inl hki)
      rw [h0, mul_zero]
    let f (i : Fin m) : ℝ := ∑ j ∈ Finset.univ.erase i,
      v.ofLp i * v.ofLp j * (Matrix.SymmFrobenius.symmSingle i j).toMatrix k l
    have hoff : ∑ i : Fin m, f i = 2 * (v.ofLp k * v.ofLp l) := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k),
        ← Finset.add_sum_erase (Finset.univ.erase k) f
          (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
      have h1 : f k = v.ofLp k * v.ofLp l := by
        dsimp only [f]; rw [Finset.sum_eq_single l]
        · rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left, mul_one]
        · intro j _ hjl
          rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inr hjl.symm)
            (.inr (Ne.symm hkl)), mul_zero]
        · exact fun hl ↦ False.elim (hl (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩))
      have h2 : f l = v.ofLp l * v.ofLp k := by
        dsimp only [f]; rw [Finset.sum_eq_single k]
        · rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_right, mul_one]
        · intro j _ hjk
          rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hkl)
            (.inl (Ne.symm hjk)), mul_zero]
        · exact fun hk ↦ False.elim (hk (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩))
      have h3 : ∑ i ∈ (Finset.univ.erase k).erase l, f i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hil : i ≠ l := Finset.ne_of_mem_erase hi
        have hik : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (.inl hik.symm) (.inr hil.symm),
          mul_zero]
      rw [h1, h2, h3, add_zero]; ring
    have hfsum : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        v.ofLp i * v.ofLp j * (Matrix.SymmFrobenius.symmSingle i j).toMatrix k l) =
        ∑ i : Fin m, f i := rfl
    rw [hdiag, hfsum, hoff, zero_add]; ring

/-- Continuity of `t ↦ posSecondMomentSymm μ t` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_posSecondMomentSymm {m : ℕ} (μ : EuclideanSpace ℝ (Fin m)) :
    Continuous (posSecondMomentSymm μ) := by
  have hout : Continuous (Matrix.SymmFrobenius.outerSelf : EuclideanSpace ℝ (Fin m) → _) := by
    have heq : (Matrix.SymmFrobenius.outerSelf : EuclideanSpace ℝ (Fin m) → _) =
        fun v : EuclideanSpace ℝ (Fin m) ↦
          (∑ i : Fin m, (v.ofLp i ^ 2) • Matrix.SymmFrobenius.symmSingle i i) +
            (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              (v.ofLp i * v.ofLp j) • Matrix.SymmFrobenius.symmSingle i j :=
      funext outerSelf_eq_sum_symmSingle
    rw [heq]
    have hc1 : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin m, (v.ofLp i ^ 2) • Matrix.SymmFrobenius.symmSingle i i) :=
      continuous_finsetSum _ fun i _ ↦
        (((EuclideanSpace.proj i).continuous.pow 2)).smul continuous_const
    have hc2 : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (v.ofLp i * v.ofLp j) • Matrix.SymmFrobenius.symmSingle i j) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous).smul
          continuous_const
    exact hc1.add (hc2.const_smul (1 / 2 : ℝ))
  exact hout.comp (continuous_id.sub continuous_const)

/-- Continuity of `t ↦ secondMomentSymm μ t` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_secondMomentSymm {m : ℕ} (μ : EuclideanSpace ℝ (Fin m)) :
    Continuous (secondMomentSymm μ) :=
  (continuous_posSecondMomentSymm μ).neg

end FirstAndSecondMoments

/-! ### Exact Schur Complement for First Moment and Discrepancy Counterexample -/

section FirstMomentSchur

private lemma toMatrixEntryCLM {n : Type*} [Fintype n] (i j : n) :
    ∃ L : Matrix.SymmFrobenius n →L[ℝ] ℝ, ∀ X, L X = X.toMatrix i j :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.toMatrix i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    fun _ ↦ rfl⟩

/-- **Algebraic Schur-complement equivalence for the first-moment block matrix**: when
`S.toMatrix.PosDef`, the block matrix with top-left `S.toMatrix`, off-diagonal `d`, and
bottom-right `epsMu` is positive semidefinite if and only if `d ⬝ᵥ S.toMatrix⁻¹ *ᵥ d ≤ epsMu`. -/
theorem posSemidef_fromBlocks_firstMoment_iff_schur {m : ℕ} {S : Matrix.SymmFrobenius (Fin m)}
    (hS : S.toMatrix.PosDef) (d : Fin m → ℝ) (epsMu : ℝ) :
    (Matrix.fromBlocks S.toMatrix
      (Matrix.replicateCol Unit d)
      (Matrix.replicateRow Unit d)
      (Matrix.of fun _ _ ↦ epsMu)).PosSemidef ↔
      d ⬝ᵥ S.toMatrix⁻¹ *ᵥ d ≤ epsMu := by
  let _ : Invertible S.toMatrix := hS.isUnit.invertible
  have hrow : Matrix.replicateRow Unit d = (Matrix.replicateCol Unit d)ᴴ := by ext ⟨⟩ j; simp
  rw [hrow, hS.fromBlocks₁₁ (Matrix.replicateCol Unit d) (Matrix.of fun _ _ ↦ epsMu)]
  set q : ℝ := d ⬝ᵥ (S.toMatrix⁻¹ *ᵥ d) with hq
  have hprod : (Matrix.replicateCol Unit d)ᴴ * S.toMatrix⁻¹ * Matrix.replicateCol Unit d =
      Matrix.of fun (_ _ : Unit) ↦ q := by
    ext ⟨⟩ ⟨⟩
    rw [← hrow, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
      Matrix.replicateRow_mul_replicateCol_apply, Matrix.of_apply, ← hq]
  rw [hprod, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hle ↦ ⟨?_, fun w ↦ ?_⟩⟩
  · have h1 := h (fun _ ↦ 1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.sub_apply,
      Matrix.of_apply, mul_one, one_mul] at h1
    linarith
  · rw [Matrix.isHermitian_iff_isSymm]; ext ⟨⟩ ⟨⟩; rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Matrix.sub_apply, Matrix.of_apply]
    have hsq : 0 ≤ w () * w () := mul_self_nonneg (w ())
    nlinarith

/-- Under any finite measure `P` on `EuclideanSpace ℝ (Fin m)` with integrable identity,
`firstMomentSymm S μ epsMu` is Bochner integrable. -/
theorem integrable_firstMomentSymm {m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure P] (hInt : Integrable id P) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) :
    Integrable (firstMomentSymm S μ epsMu) P := by
  let L : (Matrix.SymmFrobenius (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
      Matrix.SymmFrobenius (Fin m ⊕ Unit) :=
    LinearMap.toContinuousLinearMap (firstMomentTotalLinear m)
  have heq : firstMomentSymm S μ epsMu = fun t ↦ L (S, t - μ, epsMu) :=
    funext (firstMomentSymm_eq_totalLinear S μ epsMu)
  rw [heq]
  exact L.integrable_comp
    ((integrable_const S).prodMk ((hInt.sub (integrable_const μ)).prodMk (integrable_const epsMu)))

/-- For a probability measure `P` on `EuclideanSpace ℝ (Fin m)` with integrable identity, the
Bochner integral `∫ t, firstMomentSymm S μ epsMu t ∂P` has top-left block `S.toMatrix`,
off-diagonal vector `j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j`, and bottom-right scalar `epsMu`. -/
theorem toMatrix_integral_firstMomentSymm {m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure P] (hInt : Integrable id P) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) :
    (∫ t, firstMomentSymm S μ epsMu t ∂P).toMatrix =
      Matrix.fromBlocks S.toMatrix
        (Matrix.replicateCol Unit fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j)
        (Matrix.replicateRow Unit fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j)
        (Matrix.of fun _ _ ↦ epsMu) := by
  have hintF := integrable_firstMomentSymm P hInt S μ epsMu
  have hcoord (j : Fin m) : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦ t.ofLp j) P := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp hInt
  ext k l
  obtain ⟨L, hL⟩ := toMatrixEntryCLM k l
  have hcomm : (∫ t, firstMomentSymm S μ epsMu t ∂P).toMatrix k l =
      ∫ t, (firstMomentSymm S μ epsMu t).toMatrix k l ∂P := by
    rw [← hL, ← L.integral_comp_comm hintF]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ hL _)
  rw [hcomm]
  rcases k with i | ⟨⟩ <;> rcases l with j | ⟨⟩
  · simp only [toMatrix_firstMomentSymm_inl_inl, Matrix.fromBlocks_apply₁₁, integral_const,
      probReal_univ, one_smul]
  · simp only [toMatrix_firstMomentSymm_inl_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.replicateCol_apply]
    rw [integral_sub (hcoord i) (integrable_const _), integral_const, probReal_univ, one_smul]
  · simp only [toMatrix_firstMomentSymm_inr_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.replicateRow_apply]
    rw [integral_sub (hcoord j) (integrable_const _), integral_const, probReal_univ, one_smul]
  · simp only [toMatrix_firstMomentSymm_inr_inr, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      integral_const, probReal_univ, one_smul]

/-- **Exact Schur-complement characterization of the integrated first-moment LMI**: for a
probability measure `P` on `EuclideanSpace ℝ (Fin m)` with integrable identity and
`hS : S.toMatrix.PosDef`, `(∫ t, firstMomentSymm S μ epsMu t ∂P).toMatrix.PosSemidef` holds if
and only if `(E_P[t] - μ)ᵀ S⁻¹ (E_P[t] - μ) ≤ epsMu`. -/
theorem posSemidef_integral_firstMoment_iff_schur {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] (hInt : Integrable id P)
    {S : Matrix.SymmFrobenius (Fin m)} (hS : S.toMatrix.PosDef)
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) :
    (∫ t, firstMomentSymm S μ epsMu t ∂P).toMatrix.PosSemidef ↔
      ((fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j) ⬝ᵥ
        S.toMatrix⁻¹ *ᵥ (fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j)) ≤ epsMu := by
  rw [toMatrix_integral_firstMomentSymm P hInt S μ epsMu]
  exact posSemidef_fromBlocks_firstMoment_iff_schur hS _ epsMu

/-- **Counterexample to the uninverted first-moment ellipsoid formula**: on `m = 1` with compact
domain `T = hypercube 0 2`, `S = 2 • E₀₀` (`PosDef`), `μ = 0`, `epsMu = 1 > 0`, and probability
measure `P = Measure.dirac 1` supported on `T`, the integrated first-moment block matrix is
positive semidefinite (since `1 - 1 * 2⁻¹ * 1 = 1 / 2 ≥ 0`), yet the uninverted quadratic
expression `epsMu - (E_P[t] - μ)ᵀ S (E_P[t] - μ) = 1 - 2 = -1` is strictly negative. -/
theorem erratum_firstMoment_ellipsoid_missing_inv :
    let t₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let t₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
    let T : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 0 t₂
    let S : Matrix.SymmFrobenius (Fin 1) :=
      (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0
    let μ : EuclideanSpace ℝ (Fin 1) := 0
    let epsMu : ℝ := 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac t₁
    IsCompact T ∧ IsProbabilityMeasure P ∧ P Tᶜ = 0 ∧ Integrable id P ∧
      S.toMatrix.PosDef ∧ 0 < epsMu ∧
      (∫ t, firstMomentSymm S μ epsMu t ∂P).toMatrix.PosSemidef ∧
      epsMu - ((fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j) ⬝ᵥ
        S.toMatrix *ᵥ (fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j)) < 0 := by
  intro t₁ t₂ T S μ epsMu P
  have ht₁T : t₁ ∈ T := by rw [mem_hypercube_iff]; intro j; simp [t₁, t₂]
  have hPTc : P Tᶜ = 0 := by
    rw [Measure.dirac_apply' t₁ (measurableSet_hypercube 0 t₂).compl]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht₁T) 1
  have hInt : Integrable id P := integrable_dirac (by simp)
  have hSeq : S.toMatrix = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hSpd : S.toMatrix.PosDef := hSeq ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hd : (fun j : Fin 1 ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j) = fun _ ↦ 1 := by
    ext j; rw [integral_dirac]; simp [t₁, μ]
  have hpsd : (∫ t, firstMomentSymm S μ epsMu t ∂P).toMatrix.PosSemidef := by
    rw [posSemidef_integral_firstMoment_iff_schur P hInt hSpd μ epsMu, hd, hSeq]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      have hdet : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 2 := by simp
      rw [Matrix.inv_def, hdet]; simp
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, epsMu]
    norm_num
  have hneg : epsMu - ((fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j) ⬝ᵥ
      S.toMatrix *ᵥ (fun j ↦ (∫ t, t.ofLp j ∂P) - μ.ofLp j)) < 0 := by
    rw [hd, hSeq]
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, epsMu]
    norm_num
  exact ⟨isCompact_hypercube 0 t₂, inferInstance, hPTc, hInt, hSpd, by norm_num, hpsd, hneg⟩

end FirstMomentSchur

/-! ### Centered Second-Moment Decomposition and Covariance Comparison -/

section SecondMomentCovariance

/-- **Centered second-moment decomposition**: for any probability measure `P` on
`EuclideanSpace ℝ (Fin m)` with finite second moment (`MemLp id 2 P`) and any nominal vector `μ`,
the `(i, j)` second moment around `μ` decomposes into `TauCeti.covMatrix P i j` plus the mean-shift
outer product `((∫ t, t ∂P)_i - μ_i) * ((∫ t, t ∂P)_j - μ_j)`. -/
theorem integral_sub_mul_sub_eq_covMatrix_add {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (μ : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    ∫ t, (t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) ∂P =
      TauCeti.covMatrix P i j +
        ((∫ t, t ∂P).ofLp i - μ.ofLp i) * ((∫ t, t ∂P).ofLp j - μ.ofLp j) := by
  set mVec : EuclideanSpace ℝ (Fin m) := ∫ t, t ∂P
  have hcoord (k : Fin m) : MemLp (fun t : EuclideanSpace ℝ (Fin m) ↦ t.ofLp k) 2 P := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hmean (k : Fin m) : mVec.ofLp k = ∫ t, t.ofLp k ∂P :=
    eval_integral_piLp (q := 2) (fun l ↦ (hcoord l).integrable one_le_two) k
  have hc (k : Fin m) : MemLp (fun t : EuclideanSpace ℝ (Fin m) ↦ t.ofLp k - mVec.ofLp k) 2 P :=
    (hcoord k).sub (memLp_const _)
  let f₁ (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (t.ofLp i - mVec.ofLp i) * (t.ofLp j - mVec.ofLp j)
  let f₂ (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (t.ofLp i - mVec.ofLp i) * (mVec.ofLp j - μ.ofLp j)
  let f₃ (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
    (mVec.ofLp i - μ.ofLp i) * (t.ofLp j - mVec.ofLp j)
  let c₀ : ℝ := (mVec.ofLp i - μ.ofLp i) * (mVec.ofLp j - μ.ofLp j)
  have hf₁ : Integrable f₁ P := (hc i).integrable_mul (hc j)
  have hf₂ : Integrable f₂ P := (hc i).integrable one_le_two |>.mul_const _
  have hf₃ : Integrable f₃ P := (hc j).integrable one_le_two |>.const_mul _
  have hzero (k : Fin m) : ∫ t, (t.ofLp k - mVec.ofLp k) ∂P = 0 := by
    rw [integral_sub ((hcoord k).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, ← hmean k, sub_self]
  have hexpand : ∀ t, (t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) =
      ((f₁ t + f₂ t) + f₃ t) + c₀ := fun t ↦ by dsimp only [f₁, f₂, f₃, c₀]; ring
  calc ∫ t, (t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j) ∂P
    _ = ∫ t, (((f₁ t + f₂ t) + f₃ t) + c₀) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall hexpand)
    _ = ((∫ t, f₁ t ∂P + ∫ t, f₂ t ∂P) + ∫ t, f₃ t ∂P) + ∫ _, c₀ ∂P := by
        rw [integral_add (f := fun t ↦ (f₁ t + f₂ t) + f₃ t) (g := fun _ ↦ c₀)
            ((hf₁.add hf₂).add hf₃) (integrable_const c₀),
          integral_add (f := fun t ↦ f₁ t + f₂ t) (g := f₃) (hf₁.add hf₂) hf₃,
          integral_add (f := f₁) (g := f₂) hf₁ hf₂]
    _ = TauCeti.covMatrix P i j + c₀ := by
        have h2 : ∫ t, f₂ t ∂P = 0 := by dsimp only [f₂]; rw [integral_mul_const, hzero i, zero_mul]
        have h3 : ∫ t, f₃ t ∂P = 0 := by dsimp only [f₃]; rw [integral_const_mul, hzero j, mul_zero]
        have h1 : ∫ t, f₁ t ∂P = TauCeti.covMatrix P i j := by
          dsimp only [f₁]; rw [TauCeti.covMatrix_apply, covariance, ← hmean i, ← hmean j]
        rw [h1, h2, h3, integral_const, probReal_univ, one_smul, add_zero, add_zero]

/-- Under any finite measure `P` on `EuclideanSpace ℝ (Fin m)` with finite second moment,
`posSecondMomentSymm μ` is Bochner integrable. -/
theorem integrable_posSecondMomentSymm {m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure P] (hP : MemLp id 2 P) (μ : EuclideanSpace ℝ (Fin m)) :
    Integrable (posSecondMomentSymm μ) P := by
  have hcoord (k : Fin m) : MemLp (fun t : EuclideanSpace ℝ (Fin m) ↦ t.ofLp k - μ.ofLp k) 2 P := by
    have hk : MemLp (fun t : EuclideanSpace ℝ (Fin m) ↦ t.ofLp k) 2 P := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    exact hk.sub (memLp_const _)
  have heq : posSecondMomentSymm μ = fun t ↦
      (∑ i : Fin m, ((t.ofLp i - μ.ofLp i) ^ 2) • Matrix.SymmFrobenius.symmSingle i i) +
        (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          ((t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j)) •
            Matrix.SymmFrobenius.symmSingle i j :=
    funext fun t ↦ outerSelf_eq_sum_symmSingle (t - μ)
  rw [heq]
  have hpart1 : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin m, ((t.ofLp i - μ.ofLp i) ^ 2) • Matrix.SymmFrobenius.symmSingle i i) P := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hmul : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦
        (t.ofLp i - μ.ofLp i) * (t.ofLp i - μ.ofLp i)) P :=
      (hcoord i).integrable_mul (hcoord i)
    exact (hmul.congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)).smul_const _
  have hpart2 : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        ((t.ofLp i - μ.ofLp i) * (t.ofLp j - μ.ofLp j)) •
          Matrix.SymmFrobenius.symmSingle i j) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j _ ↦
        ((hcoord i).integrable_mul (hcoord j)).smul_const _
  exact Integrable.add hpart1 (Integrable.smul (1 / 2 : ℝ) hpart2)

/-- Under any finite measure `P` on `EuclideanSpace ℝ (Fin m)` with finite second moment,
`secondMomentSymm μ` is Bochner integrable. -/
theorem integrable_secondMomentSymm {m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure P] (hP : MemLp id 2 P) (μ : EuclideanSpace ℝ (Fin m)) :
    Integrable (secondMomentSymm μ) P :=
  (integrable_posSecondMomentSymm P hP μ).neg

/-- Matrix form of the integrated positive second moment:
`(∫ t, posSecondMomentSymm μ t ∂P).toMatrix = TauCeti.covMatrix P + outerSelf (E_P[t] - μ)`. -/
theorem toMatrix_integral_posSecondMomentSymm {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (μ : EuclideanSpace ℝ (Fin m)) :
    (∫ t, posSecondMomentSymm μ t ∂P).toMatrix =
      TauCeti.covMatrix P + (Matrix.SymmFrobenius.outerSelf ((∫ t, t ∂P) - μ)).toMatrix := by
  have hint := integrable_posSecondMomentSymm P hP μ
  ext i j
  obtain ⟨L, hL⟩ := toMatrixEntryCLM i j
  have hcomm : (∫ t, posSecondMomentSymm μ t ∂P).toMatrix i j =
      ∫ t, (posSecondMomentSymm μ t).toMatrix i j ∂P := by
    rw [← hL, ← L.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ hL _)
  rw [hcomm]
  simp only [toMatrix_posSecondMomentSymm_apply, Matrix.add_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.sub_apply]
  exact integral_sub_mul_sub_eq_covMatrix_add P hP μ i j

/-- Matrix form of the integrated negated second moment:
`(∫ t, secondMomentSymm μ t ∂P).toMatrix = -(TauCeti.covMatrix P + outerSelf (E_P[t] - μ))`. -/
theorem toMatrix_integral_secondMomentSymm {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (μ : EuclideanSpace ℝ (Fin m)) :
    (∫ t, secondMomentSymm μ t ∂P).toMatrix =
      -(TauCeti.covMatrix P + (Matrix.SymmFrobenius.outerSelf ((∫ t, t ∂P) - μ)).toMatrix) := by
  simp_rw [secondMomentSymm_eq_neg_posSecondMomentSymm]
  rw [integral_neg, map_neg, toMatrix_integral_posSecondMomentSymm P hP μ]

/-- **Second-moment constraint implies covariance upper bound**: for any probability measure `P`
with finite second moment, if `∫ secondMomentSymm μ dP - (-epsSigma • S) ⪰ 0` holds, then
`epsSigma • S - TauCeti.covMatrix P ⪰ 0`. -/
theorem posSemidef_covMatrix_bound_of_secondMoment {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsSigma : ℝ)
    (hSec : ((∫ t, secondMomentSymm μ t ∂P).toMatrix - (-(epsSigma • S.toMatrix))).PosSemidef) :
    (epsSigma • S.toMatrix - TauCeti.covMatrix P).PosSemidef := by
  rw [toMatrix_integral_secondMomentSymm P hP μ] at hSec
  have hsum := hSec.add (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf ((∫ t, t ∂P) - μ))
  have halg : -(TauCeti.covMatrix P + (Matrix.SymmFrobenius.outerSelf ((∫ t, t ∂P) - μ)).toMatrix) -
      -(epsSigma • S.toMatrix) +
      (Matrix.SymmFrobenius.outerSelf ((∫ t, t ∂P) - μ)).toMatrix =
      epsSigma • S.toMatrix - TauCeti.covMatrix P := by abel
  rwa [halg] at hsum

/-- **Exact equivalence when the mean matches `μ`**: when `∫ t, t ∂P = μ`, the second-moment LMI
`∫ secondMomentSymm μ dP - (-epsSigma • S) ⪰ 0` is equivalent to the covariance bound
`epsSigma • S - TauCeti.covMatrix P ⪰ 0`. -/
theorem posSemidef_secondMoment_iff_covMatrix_of_mean_eq {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsSigma : ℝ)
    (hMean : ∫ t, t ∂P = μ) :
    ((∫ t, secondMomentSymm μ t ∂P).toMatrix - (-(epsSigma • S.toMatrix))).PosSemidef ↔
      (epsSigma • S.toMatrix - TauCeti.covMatrix P).PosSemidef := by
  rw [toMatrix_integral_secondMomentSymm P hP μ, hMean, sub_self,
    Matrix.SymmFrobenius.outerSelf_zero, map_zero, add_zero]
  have halg : -TauCeti.covMatrix P - -(epsSigma • S.toMatrix) =
      epsSigma • S.toMatrix - TauCeti.covMatrix P := by abel
  rw [halg]

/-- **Sharpness witness when `E_P[t] ≠ μ`**: on `m = 1` with compact `T = hypercube 0 2`,
`P = Measure.dirac 2`, `μ = 0`, `S = E₀₀`, and `epsSigma = 1 ≥ 1`, the covariance bound
`epsSigma • S - TauCeti.covMatrix P ⪰ 0` holds (`Cov_P(t) = 0`), whereas the uncentered
second-moment LMI around `μ` fails (`-4 - (-1) = -3 < 0`). -/
theorem erratum_secondMoment_covMatrix_not_iff :
    let t₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
    let T : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 0 t₂
    let S : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0
    let μ : EuclideanSpace ℝ (Fin 1) := 0
    let epsSigma : ℝ := 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac t₂
    IsCompact T ∧ IsProbabilityMeasure P ∧ P Tᶜ = 0 ∧ MemLp id 2 P ∧
      S.toMatrix.PosDef ∧ 1 ≤ epsSigma ∧
      (epsSigma • S.toMatrix - TauCeti.covMatrix P).PosSemidef ∧
      ¬ ((∫ t, secondMomentSymm μ t ∂P).toMatrix - (-(epsSigma • S.toMatrix))).PosSemidef := by
  intro t₂ T S μ epsSigma P
  have ht₂T : t₂ ∈ T := by rw [mem_hypercube_iff]; intro j; simp [t₂]
  have hPTc : P Tᶜ = 0 := by
    rw [Measure.dirac_apply' t₂ (measurableSet_hypercube 0 t₂).compl]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht₂T) 1
  have hMem : MemLp id 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_dirac (by simp))
  have hSeq : S.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hcov : TauCeti.covMatrix P = 0 := by
    ext i j
    rw [TauCeti.covMatrix_apply, Matrix.zero_apply, covariance, integral_dirac, integral_dirac,
      integral_dirac]
    ring
  have hpsd_cov : (epsSigma • S.toMatrix - TauCeti.covMatrix P).PosSemidef := by
    rw [hSeq, hcov, one_smul, sub_zero]; exact Matrix.PosSemidef.one
  have hnot_sec :
      ¬ ((∫ t, secondMomentSymm μ t ∂P).toMatrix - (-(epsSigma • S.toMatrix))).PosSemidef := by
    intro hsec
    have hdiag := hsec.diag_nonneg (i := (0 : Fin 1))
    rw [integral_dirac, hSeq, one_smul] at hdiag
    simp only [Matrix.sub_apply, Matrix.neg_apply, toMatrix_secondMomentSymm_apply,
      Matrix.one_apply_eq, t₂, μ, PiLp.zero_apply] at hdiag
    norm_num at hdiag
  exact ⟨isCompact_hypercube 0 t₂, inferInstance, hPTc, hMem, hSeq ▸ Matrix.PosDef.one, le_rfl,
    hpsd_cov, hnot_sec⟩

end SecondMomentCovariance

/-! ### Confidence Sets and Urysohn Continuous Approximations -/

section ConfidenceAndUrysohn

/-- For `0 < ε`, the signed confidence constraint `ε ≤ signReal ε * P.real s` is equivalent to the
lower probability bound `ε ≤ P.real s`. -/
theorem confidence_bound_iff_of_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Set Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ε ≤ signReal ε * P.real s ↔ ε ≤ P.real s := by
  rw [signReal_of_pos hε, one_mul]

/-- For `ε < 0`, the signed confidence constraint `ε ≤ signReal ε * P.real s` is equivalent to the
upper probability bound `P.real s ≤ -ε`. -/
theorem confidence_bound_iff_of_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Set Ω)
    {ε : ℝ} (hε : ε < 0) :
    ε ≤ signReal ε * P.real s ↔ P.real s ≤ -ε := by
  rw [signReal_of_neg hε, neg_one_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `ε = 0`, the signed confidence constraint `0 ≤ signReal 0 * P.real s` holds trivially. -/
theorem confidence_bound_of_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Set Ω) :
    (0 : ℝ) ≤ signReal 0 * P.real s := by simp

/-- Pairing `Set.univ` with `ε₁ = -1` and `ε₂ = 1` in the signed confidence constraint characterizes
`P.real Set.univ = 1` (and hence `IsProbabilityMeasure P`) for any measure `P`. -/
theorem confidence_bounds_univ_iff_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    ((-1 : ℝ) ≤ signReal (-1) * P.real Set.univ ∧ (1 : ℝ) ≤ signReal 1 * P.real Set.univ) ↔
      IsProbabilityMeasure P := by
  rw [confidence_bound_iff_of_neg P Set.univ (by norm_num),
    confidence_bound_iff_of_pos P Set.univ (by norm_num), neg_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_⟩, fun _ ↦ ?_⟩
  · have hreal : P.real Set.univ = 1 := le_antisymm h1 h2
    rw [measureReal_def] at hreal
    exact (ENNReal.toReal_eq_one_iff (P Set.univ)).mp hreal
  · rw [probReal_univ]
    exact ⟨le_rfl, le_rfl⟩

/-- If an indexed family of confidence constraints `∀ i, ε i ≤ signReal (ε i) * P.real (TSet i)`
includes `i₁` with `(TSet i₁, ε i₁) = (Set.univ, -1)` and `i₂` with
`(TSet i₂, ε i₂) = (Set.univ, 1)` on a measure `P`, then `P` is a probability measure. -/
theorem isProbabilityMeasure_of_confidence_univ {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ε : I → ℝ} {TSet : I → Set Ω}
    (hConf : ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i))
    {i₁ i₂ : I} (hT₁ : TSet i₁ = Set.univ) (hε₁ : ε i₁ = -1)
    (hT₂ : TSet i₂ = Set.univ) (hε₂ : ε i₂ = 1) :
    IsProbabilityMeasure P := by
  refine (confidence_bounds_univ_iff_isProbabilityMeasure P).mp ⟨?_, ?_⟩
  · have h1 := hConf i₁; rwa [hT₁, hε₁] at h1
  · have h2 := hConf i₂; rwa [hT₂, hε₂] at h2

/-- Pointwise Urysohn continuous approximation property for simple-function objective weights
`x : Fin k → ℝ` on events `X : Fin k → Set Ω` and confidence-set thresholds `ε : I → ℝ` on sets
`TSet : I → Set Ω`. -/
def SatisfiesUrysohnApprox {Ω : Type*} [TopologicalSpace Ω] {k : ℕ} {I : Type*}
    (x : Fin k → ℝ) (X : Fin k → Set Ω) (Xc : Fin k → C(Ω, ℝ))
    (ε : I → ℝ) (TSet : I → Set Ω) (Tc : I → C(Ω, ℝ)) : Prop :=
  (∀ i t, x i * (X i).indicator 1 t ≤ x i * Xc i t) ∧
    (∀ i t, signReal (ε i) * Tc i t ≤ signReal (ε i) * (TSet i).indicator 1 t)

lemma satisfiesUrysohnApprox_def {Ω : Type*} [TopologicalSpace Ω] {k : ℕ} {I : Type*}
    (x : Fin k → ℝ) (X : Fin k → Set Ω) (Xc : Fin k → C(Ω, ℝ))
    (ε : I → ℝ) (TSet : I → Set Ω) (Tc : I → C(Ω, ℝ)) :
    SatisfiesUrysohnApprox x X Xc ε TSet Tc =
      ((∀ i t, x i * (X i).indicator 1 t ≤ x i * Xc i t) ∧
        (∀ i t, signReal (ε i) * Tc i t ≤ signReal (ε i) * (TSet i).indicator 1 t)) := rfl

@[simp, grind =]
lemma satisfiesUrysohnApprox_iff {Ω : Type*} [TopologicalSpace Ω] {k : ℕ} {I : Type*}
    {x : Fin k → ℝ} {X : Fin k → Set Ω} {Xc : Fin k → C(Ω, ℝ)}
    {ε : I → ℝ} {TSet : I → Set Ω} {Tc : I → C(Ω, ℝ)} :
    SatisfiesUrysohnApprox x X Xc ε TSet Tc ↔
      (∀ i t, x i * (X i).indicator 1 t ≤ x i * Xc i t) ∧
        (∀ i t, signReal (ε i) * Tc i t ≤ signReal (ε i) * (TSet i).indicator 1 t) := .rfl

/-- Under `SatisfiesUrysohnApprox`, `simpleFunc x X` is bounded above pointwise by the continuous
sum `t ↦ ∑ i, x i * Xc i t`. -/
theorem SatisfiesUrysohnApprox.simpleFunc_le {Ω : Type*} [TopologicalSpace Ω] {k : ℕ} {I : Type*}
    {x : Fin k → ℝ} {X : Fin k → Set Ω} {Xc : Fin k → C(Ω, ℝ)}
    {ε : I → ℝ} {TSet : I → Set Ω} {Tc : I → C(Ω, ℝ)}
    (h : SatisfiesUrysohnApprox x X Xc ε TSet Tc) (t : Ω) :
    simpleFunc x X t ≤ ∑ i : Fin k, x i * Xc i t :=
  Finset.sum_le_sum fun i _ ↦ h.1 i t

/-- Under `SatisfiesUrysohnApprox` on a compact Borel space, the simple-function expectation is
bounded above by the continuous approximator expectation. -/
theorem SatisfiesUrysohnApprox.integral_simpleFunc_le {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {k : ℕ} {I : Type*}
    (P : Measure Ω) [IsFiniteMeasure P] {x : Fin k → ℝ} {X : Fin k → Set Ω}
    (hX : ∀ i, MeasurableSet (X i)) {Xc : Fin k → C(Ω, ℝ)}
    {ε : I → ℝ} {TSet : I → Set Ω} {Tc : I → C(Ω, ℝ)}
    (h : SatisfiesUrysohnApprox x X Xc ε TSet Tc) :
    ∫ t, simpleFunc x X t ∂P ≤ ∫ t, (∑ i : Fin k, x i * Xc i t) ∂P := by
  have hint_rhs : Integrable (fun t ↦ ∑ i : Fin k, x i * Xc i t) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (Xc i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (Xc i)) |>.const_mul (x i)
  exact integral_mono (integrable_simpleFunc P x X hX) hint_rhs h.simpleFunc_le

/-- Under `SatisfiesUrysohnApprox` on a compact Borel space, each continuous confidence pairing is
bounded above by `signReal (ε i) * P.real (TSet i)`. -/
theorem SatisfiesUrysohnApprox.integral_confidence_le {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {k : ℕ} {I : Type*}
    (P : Measure Ω) [IsFiniteMeasure P] {x : Fin k → ℝ} {X : Fin k → Set Ω}
    {Xc : Fin k → C(Ω, ℝ)} {ε : I → ℝ} {TSet : I → Set Ω}
    {Tc : I → C(Ω, ℝ)} (h : SatisfiesUrysohnApprox x X Xc ε TSet Tc) (i : I)
    (hTi : MeasurableSet (TSet i)) :
    ∫ t, signReal (ε i) * Tc i t ∂P ≤ signReal (ε i) * P.real (TSet i) := by
  have hint_lhs : Integrable (fun t ↦ signReal (ε i) * Tc i t) P :=
    (Tc i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (Tc i)) |>.const_mul (signReal (ε i))
  have hint_rhs : Integrable (fun t ↦ signReal (ε i) * (TSet i).indicator (1 : Ω → ℝ) t) P :=
    ((integrable_const (1 : ℝ)).indicator hTi).const_mul (signReal (ε i))
  calc ∫ t, signReal (ε i) * Tc i t ∂P
    _ ≤ ∫ t, signReal (ε i) * (TSet i).indicator (1 : Ω → ℝ) t ∂P :=
        integral_mono hint_lhs hint_rhs (h.2 i)
    _ = signReal (ε i) * P.real (TSet i) := by
        rw [integral_const_mul, integral_indicator_one hTi]

/-- **Urysohn upper indicator approximator**: in any normal topological space `Ω`, for every closed
set `A ⊆ Ω` and open neighborhood `U ⊇ A`, there exists a continuous function `f : C(Ω, ℝ)` with
values in `[0, 1]` equal to `1` on `A` (so `A.indicator 1 ≤ f` everywhere) and vanishing outside
`U`. -/
theorem exists_urysohn_upper_approx {Ω : Type*} [TopologicalSpace Ω] [NormalSpace Ω]
    {A U : Set Ω} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ f : C(Ω, ℝ), (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ (∀ t ∈ A, f t = 1) ∧
      (∀ t, A.indicator (1 : Ω → ℝ) t ≤ f t) ∧ ∀ t ∉ U, f t = 0 := by
  obtain ⟨f, hf0, hf1, hfIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hA
      (disjoint_compl_left_iff_subset.mpr hAU)
  have hfA : ∀ t ∈ A, f t = 1 := fun t ht ↦ hf1 ht
  refine ⟨f, fun t ↦ hfIcc t, hfA, fun t ↦ ?_, fun t htU ↦ hf0 htU⟩
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht, Pi.one_apply, hfA t ht]
  · rw [Set.indicator_of_notMem ht]
    exact (hfIcc t).1

/-- **Urysohn lower indicator approximator**: in any normal topological space `Ω`, for every subset
`A ⊆ Ω`, open subset `V ⊆ A`, and closed subset `K ⊆ V`, there exists a continuous function
`f : C(Ω, ℝ)` with values in `[0, 1]` equal to `1` on `K`, vanishing outside `V`, and satisfying
`f ≤ A.indicator 1` everywhere. -/
theorem exists_urysohn_lower_approx {Ω : Type*} [TopologicalSpace Ω] [NormalSpace Ω]
    {A V K : Set Ω} (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) (hVA : V ⊆ A) :
    ∃ f : C(Ω, ℝ), (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ (∀ t ∈ K, f t = 1) ∧
      (∀ t ∉ V, f t = 0) ∧ ∀ t, f t ≤ A.indicator (1 : Ω → ℝ) t := by
  obtain ⟨f, hfIcc, hfK, -, hfV⟩ := exists_urysohn_upper_approx hK hV hKV
  refine ⟨f, hfIcc, hfK, hfV, fun t ↦ ?_⟩
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    exact (hfIcc t).2
  · have htV : t ∉ V := fun hv ↦ ht (hVA hv)
    rw [Set.indicator_of_notMem ht, hfV t htV]

end ConfidenceAndUrysohn

end Papers.arxiv_2310_05612

end
