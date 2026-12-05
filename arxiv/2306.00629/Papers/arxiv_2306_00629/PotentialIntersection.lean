module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_00629.Identifiability

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Transition Kernel Perturbations and Potential-Shaping Subspace Intersection

Formalization of the Euclidean transition-law embedding and the technical steps (Steps 1, 3, and 4)
of Theorem 4.12 (`\label{thm:intersection}`, Appendix C.6 `\label{app:subsec:thm:intersection}`)
and its density remark `\eqref{app:eq:intersection}` from Schlaginhaufen and Kamgarpour,
*"Identifiability and Generalizability in Constrained Inverse Reinforcement Learning"*
(`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.transitionToEuclid`,
  `Papers.arxiv_2306_00629.convexCombTransition`: Euclidean embedding of Markov transition laws
  $\mathbf{P} \in \mathbb{R}^{nm \times n}$ and convex combinations in the transition polytope
  $\mathfrak{P}$.
- `Papers.arxiv_2306_00629.sum_abs_stateSum_occupancyMeasure_sub_le`,
  `Papers.arxiv_2306_00629.sum_abs_stateSum_occupancyMeasure_extractedPolicy_sub_le`,
  `Papers.arxiv_2306_00629.norm_occupancyMeasure_sub_le`,
  `Papers.arxiv_2306_00629.continuous_occupancyMeasure_transition`,
  `Papers.arxiv_2306_00629.exists_ball_hasStrictSlater`,
  `Papers.arxiv_2306_00629.exists_ball_inter_interior_nonempty`: explicit $\ell_1 / \ell_2$
  occupancy-measure perturbation bounds and neighborhood persistence of `HasStrictSlater` and
  $\mathcal{M}^{\mathbf{P}} \cap \mathbf{int}\,\mathcal{X} \neq \emptyset$ (Step 1).
- `Papers.arxiv_2306_00629.potentialShapingSubspace_eq_span_onesVec_of_subsingleton`,
  `Papers.arxiv_2306_00629.exists_inf_potentialShapingSubspace_eq_span_onesVec_near_pair`,
  `Papers.arxiv_2306_00629.exists_inf_potentialShapingSubspace_eq_span_onesVec`: explicit
  witnesses $\bar{\mathbf{P}}_1, \bar{\mathbf{P}}_2$ and polynomial-determinant perturbation
  showing pairs $(\mathbf{P}_1, \mathbf{P}_2)$ with $\mathcal{U}^{\mathbf{P}_1} \cap
  \mathcal{U}^{\mathbf{P}_2} = \mathrm{span}(\mathbf{1}_{nm})$ are dense in
  $\mathfrak{P} \times \mathfrak{P}$ (Steps 3–4 and `\eqref{app:eq:intersection}`).

## Source correspondence

- Appendix C.6: Step 1 (`exists_ball_hasStrictSlater`,
  `exists_ball_inter_interior_nonempty`), Step 3 (`pbar_eq_const_of_sum_eq`), Step 4
  (`exists_inf_potentialShapingSubspace_eq_span_onesVec`), and the density remark around
  `\eqref{app:eq:intersection}` (`exists_inf_potentialShapingSubspace_eq_span_onesVec_near_pair`).

## Formalization Notes

None (see `FeasibleGeometry.lean` and `Generalizability.lean` for the repaired strict Slater and
interior-qualification conditions).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Transition-Law Euclidean Embedding and Convex Combinations -/

section TransitionEmbedding

variable {S A : Type*}

/-- Euclidean embedding $\mathbf{P} \in \mathbb{R}^{\mathcal{S} \times \mathcal{A} \times
\mathcal{S}}$ of a Markov transition law `P : S → A → PMF S`. -/
def transitionToEuclid (P : S → A → PMF S) : EuclideanSpace ℝ (S × A × S) :=
  toEuclid fun sas ↦ (P sas.1 sas.2.1 sas.2.2).toReal

/-- Definitional unfolding of `transitionToEuclid`. -/
lemma transitionToEuclid_def (P : S → A → PMF S) :
    transitionToEuclid P = toEuclid fun sas ↦ (P sas.1 sas.2.1 sas.2.2).toReal := rfl

/-- Coordinate evaluation of `transitionToEuclid`. -/
@[simp, grind =] lemma transitionToEuclid_apply (P : S → A → PMF S) (sas : S × A × S) :
    transitionToEuclid P sas = (P sas.1 sas.2.1 sas.2.2).toReal := rfl

/-- `transitionToEuclid` is injective on transition kernels. -/
lemma transitionToEuclid_injective : Function.Injective (transitionToEuclid (S := S) (A := A)) := by
  intro P₁ P₂ h; funext s a; ext s'
  have hreal : (P₁ s a s').toReal = (P₂ s a s').toReal := by
    simpa only [transitionToEuclid_apply] using congr_arg (fun x ↦ x (s, a, s')) h
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (P₁ s a) s'),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (P₂ s a) s'), hreal]

lemma convexCombTransition_sum_eq_one [Fintype S] (p₁ p₂ : PMF S) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∑ s' : S, ENNReal.ofReal ((1 - t) * (p₁ s').toReal + t * (p₂ s').toReal) = 1 := by
  have hnn : ∀ s' : S, 0 ≤ (1 - t) * (p₁ s').toReal + t * (p₂ s').toReal := fun _ ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 ht₁) ENNReal.toReal_nonneg)
      (mul_nonneg ht₀ ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ hnn s', Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one,
    mul_one, mul_one, sub_add_cancel, ENNReal.ofReal_one]

/-- Convex combination $(1 - t)\mathbf{P}_1 + t\mathbf{P}_2$ of transition kernels for
$t \in [0, 1]$. -/
def convexCombTransition [Fintype S] (P₁ P₂ : S → A → PMF S) (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : S → A → PMF S := fun s a ↦
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal ((1 - t) * (P₁ s a s').toReal + t * (P₂ s a s').toReal))
    (convexCombTransition_sum_eq_one (P₁ s a) (P₂ s a) ht₀ ht₁)

/-- Definitional unfolding of `convexCombTransition`. -/
lemma convexCombTransition_def [Fintype S] (P₁ P₂ : S → A → PMF S) (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    convexCombTransition P₁ P₂ t ht₀ ht₁ = fun s a ↦
      PMF.ofFintype
        (fun s' ↦ ENNReal.ofReal ((1 - t) * (P₁ s a s').toReal + t * (P₂ s a s').toReal))
        (convexCombTransition_sum_eq_one (P₁ s a) (P₂ s a) ht₀ ht₁) := rfl

/-- Real transition probability under `convexCombTransition P₁ P₂ t ht₀ ht₁`. -/
@[simp, grind =] lemma convexCombTransition_toReal [Fintype S] (P₁ P₂ : S → A → PMF S) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (s : S) (a : A) (s' : S) :
    (convexCombTransition P₁ P₂ t ht₀ ht₁ s a s').toReal =
      (1 - t) * (P₁ s a s').toReal + t * (P₂ s a s').toReal := by
  rw [convexCombTransition_def, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (sub_nonneg.2 ht₁) ENNReal.toReal_nonneg)
    (mul_nonneg ht₀ ENNReal.toReal_nonneg))

/-- `transitionToEuclid` respects convex combinations of transition kernels. -/
@[simp] lemma transitionToEuclid_convexCombTransition [Fintype S] (P₁ P₂ : S → A → PMF S)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    transitionToEuclid (convexCombTransition P₁ P₂ t ht₀ ht₁) =
      (1 - t) • transitionToEuclid P₁ + t • transitionToEuclid P₂ := by
  ext ⟨s, a, s'⟩; simp

/-- Distance from `transitionToEuclid P₁` along `convexCombTransition`. -/
lemma norm_transitionToEuclid_convexCombTransition_sub [Fintype S] [Fintype A]
    (P₁ P₂ : S → A → PMF S) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖transitionToEuclid (convexCombTransition P₁ P₂ t ht₀ ht₁) - transitionToEuclid P₁‖ =
      t * ‖transitionToEuclid P₂ - transitionToEuclid P₁‖ := by
  rw [transitionToEuclid_convexCombTransition,
    show (1 - t) • transitionToEuclid P₁ + t • transitionToEuclid P₂ - transitionToEuclid P₁ =
      t • (transitionToEuclid P₂ - transitionToEuclid P₁) by module,
    norm_smul, Real.norm_of_nonneg ht₀]

end TransitionEmbedding

/-! ### Step 1: Occupancy Perturbation Bounds and Neighborhood Persistence -/

section StepOnePerturbation

variable {S A K : Type*}

private lemma norm_euclid_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) (abs_nonneg (x i))

/-- Explicit $\ell_1$ perturbation bound for discounted state occupancy marginals under transition
kernel perturbations. -/
theorem sum_abs_stateSum_occupancyMeasure_sub_le [Fintype S] [Fintype A]
    (P P₀ : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    (1 - γ) * ∑ s' : S,
        |stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s' -
          stateSum (occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π) s'| ≤
      γ * ∑ s' : S, ∑ s : S, ∑ a : A,
        occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π (s, a) * |(P s a s').toReal - (P₀ s a s').toReal| := by
  let b₀ : S → ℝ := fun s' ↦ (1 - γ) * (ν₀ s').toReal
  let ρ := stateOccupancy P hγ₀ hγ₁ b₀ π
  let ρ₀ := stateOccupancy P₀ hγ₀ hγ₁ b₀ π
  let μ₀ := occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π
  have hμ₀_mem := occupancyMeasure_mem_bellmanFlowSet P₀ ν₀ hγ₀ hγ₁ π
  have hpt : ∀ s' : S, |ρ s' - ρ₀ s'| ≤
      |occupancyAdjointOp P γ b₀ π ρ s' - occupancyAdjointOp P γ b₀ π ρ₀ s'| +
        γ * ∑ s : S, ∑ a : A, μ₀ (s, a) * |(P s a s').toReal - (P₀ s a s').toReal| := fun s' ↦ by
    have hsplit : ρ s' - ρ₀ s' =
        (occupancyAdjointOp P γ b₀ π ρ s' - occupancyAdjointOp P γ b₀ π ρ₀ s') +
          (occupancyAdjointOp P γ b₀ π ρ₀ s' - occupancyAdjointOp P₀ γ b₀ π ρ₀ s') := by
      dsimp only [ρ, ρ₀]
      rw [← congr_fun (occupancyAdjointOp_stateOccupancy P hγ₀ hγ₁ b₀ π) s',
        ← congr_fun (occupancyAdjointOp_stateOccupancy P₀ hγ₀ hγ₁ b₀ π) s']; ring
    have hdiff_P : occupancyAdjointOp P γ b₀ π ρ₀ s' - occupancyAdjointOp P₀ γ b₀ π ρ₀ s' =
        γ * ∑ s : S, ∑ a : A, μ₀ (s, a) * ((P s a s').toReal - (P₀ s a s').toReal) := by
      simp only [occupancyAdjointOp_apply, add_sub_add_left_eq_sub, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hμ₀_sa : μ₀ (s, a) = ρ₀ s * (π s a).toReal := by
        dsimp only [μ₀, ρ₀]; rw [occupancyMeasure_def, toEuclid_apply, policyOccupancyFlow_apply]
      rw [hμ₀_sa]
    refine (hsplit ▸ abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [hdiff_P, abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)) hγ₀
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg (hμ₀_mem.1 (s, a))]
  have hsum : ∑ s' : S, |ρ s' - ρ₀ s'| ≤ γ * ∑ s : S, |ρ s - ρ₀ s| +
      γ * ∑ s' : S, ∑ s : S, ∑ a : A, μ₀ (s, a) * |(P s a s').toReal - (P₀ s a s').toReal| := by
    refine (Finset.sum_le_sum fun s' _ ↦ hpt s').trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (sum_abs_occupancyAdjointOp_sub_le P hγ₀ b₀ π ρ ρ₀) le_rfl
  dsimp only [μ₀, ρ, ρ₀, b₀] at hsum
  simp_rw [← stateSum_occupancyMeasure P ν₀ hγ₀ hγ₁ π,
    ← stateSum_occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π] at hsum
  linarith

/-- Explicit $\ell_1$ state-marginal perturbation bound for `extractedPolicy μ₀` starting from any
$\boldsymbol{\mu}_0 \in \mathcal{M}^{\mathbf{P}_0}$. -/
theorem sum_abs_stateSum_occupancyMeasure_extractedPolicy_sub_le [Fintype S] [Fintype A]
    [Nonempty A] (P P₀ : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ₀ : EuclideanSpace ℝ (S × A)} (hμ₀ : μ₀ ∈ bellmanFlowSet P₀ ν₀ γ) :
    (1 - γ) * ∑ s' : S,
        |stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ (extractedPolicy μ₀)) s' - stateSum μ₀ s'| ≤
      γ * ∑ s' : S, ∑ s : S, ∑ a : A, μ₀ (s, a) * |(P s a s').toReal - (P₀ s a s').toReal| := by
  have h := sum_abs_stateSum_occupancyMeasure_sub_le P P₀ ν₀ hγ₀ hγ₁ (extractedPolicy μ₀)
  rwa [occupancyMeasure_extractedPolicy P₀ ν₀ hγ₀ hγ₁ hμ₀] at h

/-- Explicit Euclidean Lipschitz bound between policy occupancy measures under `P` and `P₀`. -/
theorem norm_occupancyMeasure_sub_le [Fintype S] [Fintype A] (P P₀ : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    ‖occupancyMeasure P ν₀ hγ₀ hγ₁ π - occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π‖ ≤
      (γ * Fintype.card S / (1 - γ)) * ‖transitionToEuclid P - transitionToEuclid P₀‖ := by
  let μ := occupancyMeasure P ν₀ hγ₀ hγ₁ π
  let μ₀ := occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π
  have hμ₀_prob := bellmanFlowSet_subset_probSimplex P₀ ν₀ hγ₁
    (occupancyMeasure_mem_bellmanFlowSet P₀ ν₀ hγ₀ hγ₁ π)
  have hnorm_sum : ‖μ - μ₀‖ ≤ ∑ s : S, |stateSum μ s - stateSum μ₀ s| := by
    refine (norm_euclid_le_sum_abs (μ - μ₀)).trans_eq ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsa : ∀ Q : S → A → PMF S, ∀ a : A,
        occupancyMeasure Q ν₀ hγ₀ hγ₁ π (s, a) =
          stateSum (occupancyMeasure Q ν₀ hγ₀ hγ₁ π) s * (π s a).toReal := fun Q a ↦ by
      rw [stateSum_occupancyMeasure Q ν₀ hγ₀ hγ₁ π s, occupancyMeasure_def, toEuclid_apply,
        policyOccupancyFlow_apply]
    have hcoord : ∀ a : A, |(μ - μ₀) (s, a)| = |stateSum μ s - stateSum μ₀ s| * (π s a).toReal :=
      fun a ↦ by
        rw [PiLp.sub_apply, show μ (s, a) = stateSum μ s * (π s a).toReal from hsa P a,
          show μ₀ (s, a) = stateSum μ₀ s * (π s a).toReal from hsa P₀ a,
          ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    simp_rw [hcoord, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have hrhs_le : ∑ s' : S, ∑ s : S, ∑ a : A, μ₀ (s, a) * |(P s a s').toReal - (P₀ s a s').toReal| ≤
      (Fintype.card S : ℝ) * ‖transitionToEuclid P - transitionToEuclid P₀‖ := by
    have hterm : ∀ s : S, ∀ a : A, ∀ s' : S,
        |(P s a s').toReal - (P₀ s a s').toReal| ≤ ‖transitionToEuclid P - transitionToEuclid P₀‖ :=
      fun s a s' ↦ by
        rw [← transitionToEuclid_apply P (s, a, s'), ← transitionToEuclid_apply P₀ (s, a, s'),
          ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le _ (s, a, s')
    have hinner : ∀ s : S, ∀ a : A, ∑ s' : S, |(P s a s').toReal - (P₀ s a s').toReal| ≤
        (Fintype.card S : ℝ) * ‖transitionToEuclid P - transitionToEuclid P₀‖ := fun s a ↦
      (Finset.sum_le_sum fun s' _ ↦ hterm s a s').trans_eq (by simp)
    rw [Finset.sum_comm]
    calc ∑ s : S, ∑ s' : S, ∑ a : A, μ₀ (s, a) * |(P s a s').toReal - (P₀ s a s').toReal|
      _ = ∑ s : S, ∑ a : A, μ₀ (s, a) * ∑ s' : S, |(P s a s').toReal - (P₀ s a s').toReal| :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ s : S, ∑ a : A,
            μ₀ (s, a) * ((Fintype.card S : ℝ) * ‖transitionToEuclid P - transitionToEuclid P₀‖) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hinner s a) (hμ₀_prob.1 (s, a))
      _ = (∑ sa : S × A, μ₀ sa) *
            ((Fintype.card S : ℝ) * ‖transitionToEuclid P - transitionToEuclid P₀‖) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (Fintype.card S : ℝ) * ‖transitionToEuclid P - transitionToEuclid P₀‖ := by
          rw [hμ₀_prob.2, one_mul]
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  have hl1 := (sum_abs_stateSum_occupancyMeasure_sub_le P P₀ ν₀ hγ₀ hγ₁ π).trans
    (mul_le_mul_of_nonneg_left hrhs_le hγ₀)
  refine hnorm_sum.trans ?_; rw [div_mul_eq_mul_div, le_div_iff₀' h1γ]; linarith

/-- Continuity of `P ↦ occupancyMeasure P ν₀ hγ₀ hγ₁ π` with respect to `transitionToEuclid`. -/
theorem continuous_occupancyMeasure_transition [Fintype S] [Fintype A] (P₀ : S → A → PMF S)
    (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    ∀ ε > 0, ∃ δ > 0, ∀ P : S → A → PMF S,
      ‖transitionToEuclid P - transitionToEuclid P₀‖ < δ →
        ‖occupancyMeasure P ν₀ hγ₀ hγ₁ π - occupancyMeasure P₀ ν₀ hγ₀ hγ₁ π‖ < ε := by
  intro ε hε
  let L : ℝ := γ * Fintype.card S / (1 - γ)
  have hL : 0 ≤ L := div_nonneg (mul_nonneg hγ₀ (Nat.cast_nonneg _)) (sub_nonneg.2 hγ₁.le)
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hL1, fun P hP ↦ ?_⟩
  have hle := norm_occupancyMeasure_sub_le P P₀ ν₀ hγ₀ hγ₁ π
  have hmul : L * ‖transitionToEuclid P - transitionToEuclid P₀‖ ≤ L * (ε / (L + 1)) :=
    mul_le_mul_of_nonneg_left hP.le hL
  have hlt : L * (ε / (L + 1)) < (L + 1) * (ε / (L + 1)) :=
    mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε hL1)
  have heq : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε hL1.ne'
  linarith

private lemma exists_ball_hasStrictSlater_aux [Fintype S] [Fintype A] [Finite K] [Nonempty A]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Ψ : K → EuclideanSpace ℝ (S × A)} {b₀ : K → ℝ} (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) :
    ∃ ρ > 0, ∀ P : S → A → PMF S, ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ →
      HasStrictSlater P ν₀ γ Ψ b₀ := by
  classical
  cases nonempty_fintype K
  obtain ⟨μ₀, hμ₀, hpos₀, hslack₀⟩ := hs
  let rset : Finset ℝ := insert 1 ((Finset.univ.image (fun sa : S × A ↦ μ₀ sa)) ∪
    (Finset.univ.image (fun k : K ↦ (b₀ k - ⟪Ψ k, μ₀⟫_ℝ) / (‖Ψ k‖ + 1))))
  have hr_ne : rset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let ε : ℝ := rset.min' hr_ne
  have hε_pos : 0 < ε := (Finset.lt_min'_iff rset hr_ne).2 fun x hx ↦ by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact one_pos
    · rcases Finset.mem_union.1 hx' with hsa | hk
      · rcases Finset.mem_image.1 hsa with ⟨sa, _, rfl⟩; exact hpos₀ sa
      · rcases Finset.mem_image.1 hk with ⟨k, _, rfl⟩
        exact div_pos (sub_pos.2 (hslack₀ k)) (by positivity)
  obtain ⟨ρ, hρ_pos, hcont⟩ :=
    continuous_occupancyMeasure_transition P₀ ν₀ hγ₀ hγ₁ (extractedPolicy μ₀) ε hε_pos
  refine ⟨ρ, hρ_pos, fun P hP ↦ ?_⟩
  let μ := occupancyMeasure P ν₀ hγ₀ hγ₁ (extractedPolicy μ₀)
  have hdist : ‖μ - μ₀‖ < ε := by
    simpa only [μ, occupancyMeasure_extractedPolicy P₀ ν₀ hγ₀ hγ₁ hμ₀.1] using hcont P hP
  have hμ_pos : ∀ sa : S × A, 0 < μ sa := fun sa ↦ by
    have hε_le : ε ≤ μ₀ sa := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ sa))))
    have hcoord : |μ sa - μ₀ sa| ≤ ‖μ - μ₀‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (μ - μ₀) sa
    linarith [(abs_lt.1 (hcoord.trans_lt hdist)).1]
  have hμ_slack : ∀ k : K, ⟪Ψ k, μ⟫_ℝ < b₀ k := fun k ↦ by
    have hε_le : ε ≤ (b₀ k - ⟪Ψ k, μ₀⟫_ℝ) / (‖Ψ k‖ + 1) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    have hcs : ⟪Ψ k, μ - μ₀⟫_ℝ ≤ ‖Ψ k‖ * ‖μ - μ₀‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hnorm : ‖Ψ k‖ * ‖μ - μ₀‖ ≤ ‖Ψ k‖ * ε := mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
    have hmul : (‖Ψ k‖ + 1) * ε ≤ b₀ k - ⟪Ψ k, μ₀⟫_ℝ :=
      mul_comm ε _ ▸ (le_div_iff₀ (by positivity : 0 < ‖Ψ k‖ + 1)).1 hε_le
    rw [← add_sub_cancel μ₀ μ, inner_add_right]; nlinarith [hε_pos]
  exact ⟨μ, ⟨occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ _, fun k ↦ (hμ_slack k).le⟩,
    hμ_pos, hμ_slack⟩

/-- `HasStrictSlater` persists on an open Euclidean ball around `P₀`. -/
theorem exists_ball_hasStrictSlater [Fintype S] [Fintype A] [Finite K] {P₀ : S → A → PMF S}
    {ν₀ : PMF S} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Ψ : K → EuclideanSpace ℝ (S × A)}
    {b₀ : K → ℝ} (hs : HasStrictSlater P₀ ν₀ γ Ψ b₀) :
    ∃ ρ > 0, ∀ P : S → A → PMF S, ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ →
      HasStrictSlater P ν₀ γ Ψ b₀ := by
  have ⟨μ₀, hμ₀, _⟩ := hs
  have hsum := (bellmanFlowSet_subset_probSimplex P₀ ν₀ hγ₁ hμ₀.1).2
  have hne : (Finset.univ : Finset (S × A)).Nonempty :=
    Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hsum
  obtain ⟨⟨_, a₀⟩, _⟩ := hne
  exact @exists_ball_hasStrictSlater_aux S A K _ _ _ ⟨a₀⟩ P₀ ν₀ γ hγ₀ hγ₁ Ψ b₀ hs

private lemma exists_ball_inter_interior_nonempty_aux [Fintype S] [Fintype A] [Nonempty A]
    {P₀ : S → A → PMF S} {ν₀ : PMF S} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {X : Set (EuclideanSpace ℝ (S × A))}
    (hqual : (bellmanFlowSet P₀ ν₀ γ ∩ interior X).Nonempty) :
    ∃ ρ > 0, ∀ P : S → A → PMF S, ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ →
      (bellmanFlowSet P ν₀ γ ∩ interior X).Nonempty := by
  obtain ⟨μ₀, hμ₀, hμ₀_int⟩ := hqual
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hμ₀_int)
  obtain ⟨ρ, hρ_pos, hcont⟩ :=
    continuous_occupancyMeasure_transition P₀ ν₀ hγ₀ hγ₁ (extractedPolicy μ₀) ε hε_pos
  refine ⟨ρ, hρ_pos, fun P hP ↦ ?_⟩
  let μ := occupancyMeasure P ν₀ hγ₀ hγ₁ (extractedPolicy μ₀)
  have hdist : dist μ μ₀ < ε := by
    rw [dist_eq_norm]
    simpa only [μ, occupancyMeasure_extractedPolicy P₀ ν₀ hγ₀ hγ₁ hμ₀] using hcont P hP
  exact ⟨μ, occupancyMeasure_mem_bellmanFlowSet P ν₀ hγ₀ hγ₁ _, hball hdist⟩

/-- `(bellmanFlowSet P ν₀ γ ∩ interior X).Nonempty` persists on an open Euclidean ball around
`P₀`. -/
theorem exists_ball_inter_interior_nonempty [Fintype S] [Fintype A] {P₀ : S → A → PMF S}
    {ν₀ : PMF S} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {X : Set (EuclideanSpace ℝ (S × A))}
    (hqual : (bellmanFlowSet P₀ ν₀ γ ∩ interior X).Nonempty) :
    ∃ ρ > 0, ∀ P : S → A → PMF S, ‖transitionToEuclid P - transitionToEuclid P₀‖ < ρ →
      (bellmanFlowSet P ν₀ γ ∩ interior X).Nonempty := by
  have ⟨μ₀, hμ₀, _⟩ := hqual
  have hsum := (bellmanFlowSet_subset_probSimplex P₀ ν₀ hγ₁ hμ₀).2
  have hne : (Finset.univ : Finset (S × A)).Nonempty :=
    Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hsum
  obtain ⟨⟨_, a₀⟩, _⟩ := hne
  exact @exists_ball_inter_interior_nonempty_aux S A _ _ ⟨a₀⟩ P₀ ν₀ γ hγ₀ hγ₁ X hqual

end StepOnePerturbation

/-! ### Steps 3 & 4: Potential-Shaping Subspace Intersection and Density -/

section PotentialSubspaceIntersection

variable {S A : Type*}

/-- When $|\mathcal{S}| \le 1$ (`[Subsingleton S]`) and $\gamma \neq 1$, the potential-shaping
subspace equals $\mathrm{span}(\mathbf{1}_{nm})$ for every transition kernel `P`. -/
theorem potentialShapingSubspace_eq_span_onesVec_of_subsingleton [Finite S] [Subsingleton S]
    (P : S → A → PMF S) {γ : ℝ} (hγ : γ ≠ 1) :
    potentialShapingSubspace P γ = Submodule.span ℝ {onesVec (S × A)} := by
  cases nonempty_fintype S
  refine le_antisymm ?_
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (onesVec_mem_potentialShapingSubspace P hγ)))
  rw [potentialShapingSubspace_def, Submodule.span_le]
  rintro _ ⟨s₀, rfl⟩
  have hsum : ∑ s' : S, flowCol P γ s' = flowCol P γ s₀ :=
    Finset.sum_eq_single s₀ (fun s _ hs ↦ False.elim (hs (Subsingleton.elim s s₀)))
      (fun h ↦ False.elim (h (Finset.mem_univ s₀)))
  rw [← hsum, sum_flowCol_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma sum_euclid_apply {ι κ : Type*} [Fintype ι] (f : ι → EuclideanSpace ℝ κ) (x : κ) :
    (∑ i : ι, f i) x = ∑ i : ι, f i x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, PiLp.add_apply, ih]

private lemma sum_smul_flowCol_apply [Fintype S] (P : S → A → PMF S) (γ : ℝ) (η : S → ℝ)
    (s : S) (a : A) :
    (∑ s' : S, η s' • flowCol P γ s') (s, a) =
      η s - γ * ∑ s' : S, (P s a s').toReal * η s' := by
  classical
  rw [sum_euclid_apply (fun s' ↦ η s' • flowCol P γ s') (s, a)]
  simp only [PiLp.smul_apply, smul_eq_mul, flowCol_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

private lemma sum_pure_toReal_mul [Fintype S] (t : S) (η : S → ℝ) :
    ∑ s' : S, (PMF.pure t s').toReal * η s' = η t :=
  (Finset.sum_eq_single t (fun _ _ hs ↦ by simp [PMF.pure_apply, hs])
    (fun h ↦ False.elim (h (Finset.mem_univ t)))).trans (by simp)

private def stepState {S : Type*} (n : ℕ) (hn : 2 ≤ n) (eS : S ≃ Fin n) (s : S) : S :=
  eS.symm ⟨min ((eS s : ℕ) + 1) (n - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) one_pos)⟩

private lemma stepState_last {S : Type*} (n : ℕ) (hn : 2 ≤ n) (eS : S ≃ Fin n) :
    stepState n hn eS (eS.symm ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩) =
      eS.symm ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ := by
  apply eS.injective; ext; simp [stepState]

private lemma eq_zero_of_mul_stepState [Fintype S] (hS : 2 ≤ Fintype.card S)
    (eS : S ≃ Fin (Fintype.card S)) (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (u : S → ℝ)
    (hu : ∀ s : S, c₁ * u s = c₂ * u (stepState (Fintype.card S) hS eS s))
    (hlast : u (eS.symm ⟨Fintype.card S - 1, Nat.sub_lt (by omega) one_pos⟩) = 0) :
    ∀ s : S, u s = 0 := by
  let n := Fintype.card S
  have hdown : ∀ d ≤ n - 1, ∀ (hidx : n - 1 - d < n), u (eS.symm ⟨n - 1 - d, hidx⟩) = 0 := by
    intro d; induction d with
    | zero => intro _ hidx; convert hlast using 2
    | succ d ih =>
      intro hd hidx
      have hidx_succ : n - 1 - d < n := by dsimp [n] at *; omega
      have hstep : stepState n hS eS (eS.symm ⟨n - 1 - (d + 1), hidx⟩) =
          eS.symm ⟨n - 1 - d, hidx_succ⟩ := by
        apply eS.injective; ext
        simp only [stepState, Equiv.apply_symm_apply, Fin.val_mk]; dsimp [n] at *; omega
      have h := hu (eS.symm ⟨n - 1 - (d + 1), hidx⟩)
      change c₁ * u _ = c₂ * u (stepState n hS eS _) at h
      rw [hstep, ih (by omega) hidx_succ, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hc₁
  intro s
  have hidx : n - 1 - (n - 1 - (eS s : ℕ)) < n := by dsimp [n]; omega
  have hs_eq : eS.symm ⟨n - 1 - (n - 1 - (eS s : ℕ)), hidx⟩ = s := by
    rw [show (⟨n - 1 - (n - 1 - (eS s : ℕ)), hidx⟩ : Fin n) = eS s from
      Fin.ext (by dsimp [n]; have := (eS s).2; omega), eS.symm_apply_apply]
  exact hs_eq ▸ hdown (n - 1 - (eS s : ℕ)) (by omega) hidx

private def pbar₁ {S A : Type*} (n : ℕ) (hn : 2 ≤ n) (eS : S ≃ Fin n) (a₁ : A)
    [DecidableEq A] : S → A → PMF S :=
  fun s a ↦ if a = a₁ then PMF.pure s else PMF.pure (stepState n hn eS s)

private def pbar₂ {S A : Type*} (n : ℕ) (hn : 2 ≤ n) (eS : S ≃ Fin n) (a₁ : A)
    [DecidableEq A] : S → A → PMF S :=
  fun s a ↦ if a = a₁ then PMF.pure (stepState n hn eS s) else PMF.pure s

private lemma pbar_eq_const_of_sum_eq [Fintype S] (eS : S ≃ Fin (Fintype.card S))
    (hS : 2 ≤ Fintype.card S) {a₁ a₂ : A} (ha : a₁ ≠ a₂) [DecidableEq A]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {η ζ : S → ℝ}
    (heq : ∑ s : S, η s • flowCol (pbar₁ (Fintype.card S) hS eS a₁) γ s =
      ∑ s : S, ζ s • flowCol (pbar₂ (Fintype.card S) hS eS a₁) γ s) :
    η = ζ ∧ ∃ c : ℝ, ∀ s : S, η s = c := by
  have heq₁ : ∀ s : S, (1 - γ) * η s = ζ s - γ * ζ (stepState (Fintype.card S) hS eS s) :=
    fun s ↦ by
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (s, a₁)) heq
      rw [sum_smul_flowCol_apply, sum_smul_flowCol_apply] at hcoord
      simp only [pbar₁, pbar₂, ↓reduceIte, sum_pure_toReal_mul] at hcoord
      linarith
  have heq₂ : ∀ s : S, η s - γ * η (stepState (Fintype.card S) hS eS s) = (1 - γ) * ζ s :=
    fun s ↦ by
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (s, a₂)) heq
      rw [sum_smul_flowCol_apply, sum_smul_flowCol_apply] at hcoord
      simp only [pbar₁, pbar₂, ite_eq_right ha.symm, sum_pure_toReal_mul] at hcoord
      linarith
  let sLast : S := eS.symm ⟨Fintype.card S - 1, Nat.sub_lt (by omega) one_pos⟩
  have hδ_last : η sLast - ζ sLast = 0 := by
    have h1 := heq₁ sLast; have h2 := heq₂ sLast
    dsimp only [sLast] at h1 h2; rw [stepState_last] at h1 h2
    exact (mul_eq_zero.1 (by linarith : 2 * (1 - γ) * (η sLast - ζ sLast) = 0)).resolve_left
      (by linarith)
  have hδ_zero := eq_zero_of_mul_stepState hS eS (2 - γ) γ (by linarith) (fun s ↦ η s - ζ s)
    (fun s ↦ by linarith [heq₁ s, heq₂ s]) hδ_last
  have hηζ : η = ζ := funext fun s ↦ sub_eq_zero.1 (hδ_zero s)
  subst hηζ
  have hη_zero := eq_zero_of_mul_stepState hS eS 1 1 one_ne_zero (fun s ↦ η s - η sLast)
    (fun s ↦ by
      have hstep : η s = η (stepState (Fintype.card S) hS eS s) :=
        mul_left_cancel₀ hγ₀.ne' (by linarith [heq₁ s])
      linarith) (sub_self _)
  exact ⟨rfl, η sLast, fun s ↦ sub_eq_zero.1 (hη_zero s)⟩

private def pairFlowCols (P₁ P₂ : S → A → PMF S) (γ : ℝ) (s₀ : S) :
    (S ⊕ {s : S // s ≠ s₀}) → EuclideanSpace ℝ (S × A) :=
  Sum.elim (flowCol P₁ γ) (fun j ↦ flowCol P₂ γ j.1)

private lemma sum_subtype_ne {S E : Type*} [Fintype S] [DecidableEq S] [AddCommMonoid E] (s₀ : S)
    (g : S → E) (hg : g s₀ = 0) :
    ∑ k : {s : S // s ≠ s₀}, g k.1 = ∑ s : S, g s := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun s : S ↦ s ≠ s₀) (fun _ ↦ by simp) g]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ by
    have hs0 : s = s₀ := by simpa using hs
    simp [hs0, hg]

private lemma inf_potentialShapingSubspace_eq_span_of_linearIndependent [Finite S]
    (P₁ P₂ : S → A → PMF S) {γ : ℝ} (hγ : γ ≠ 1) (s₀ : S)
    (hli : LinearIndependent ℝ (pairFlowCols P₁ P₂ γ s₀)) :
    potentialShapingSubspace P₁ γ ⊓ potentialShapingSubspace P₂ γ =
      Submodule.span ℝ {onesVec (S × A)} := by
  classical
  cases nonempty_fintype S
  refine le_antisymm ?_ (le_inf
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (onesVec_mem_potentialShapingSubspace P₁ hγ)))
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (onesVec_mem_potentialShapingSubspace P₂ hγ))))
  rintro u ⟨hu₁, hu₂⟩
  obtain ⟨η, hη⟩ := (mem_potentialShapingSubspace_iff P₁ γ u).1 hu₁
  obtain ⟨ζ, hζ⟩ := (mem_potentialShapingSubspace_iff P₂ γ u).1 hu₂
  let c : ℝ := ζ s₀
  have h1 : ∑ s : S, (η s - c) • flowCol P₁ γ s = u - (c * (1 - γ)) • onesVec (S × A) := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_flowCol_eq, smul_smul, hη]
  have h2 : ∑ j : {s : S // s ≠ s₀}, (-(ζ j.1 - c)) • flowCol P₂ γ j.1 =
      (c * (1 - γ)) • onesVec (S × A) - u := by
    have hfull := sum_subtype_ne s₀ (fun s ↦ (ζ s - c) • flowCol P₂ γ s) (by simp [c])
    have h2' : ∑ s : S, (ζ s - c) • flowCol P₂ γ s = u - (c * (1 - γ)) • onesVec (S × A) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_flowCol_eq, smul_smul, hζ]
    simp_rw [neg_smul, Finset.sum_neg_distrib, hfull, h2', neg_sub]
  have hzero : (∑ x : S ⊕ {s : S // s ≠ s₀},
      Sum.elim (fun s ↦ η s - c) (fun j ↦ -(ζ j.1 - c)) x • pairFlowCols P₁ P₂ γ s₀ x) = 0 := by
    rw [Fintype.sum_sum_type]
    change ∑ s : S, (η s - c) • flowCol P₁ γ s +
        ∑ j : {s : S // s ≠ s₀}, (-(ζ j.1 - c)) • flowCol P₂ γ j.1 = 0
    rw [h1, h2]; abel_nf
  have hηc : ∀ s : S, η s = c := fun s ↦
    sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli _ hzero) (Sum.inl s))
  have hu_eq : u = (c * (1 - γ)) • onesVec (S × A) := by
    rw [← hη]; simp_rw [hηc, ← Finset.smul_sum, sum_flowCol_eq, smul_smul]
  exact hu_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma exists_submatrix_det_ne_zero_of_linearIndependent {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Finite κ] {v : ι → EuclideanSpace ℝ κ} (hv : LinearIndependent ℝ v) :
    ∃ rowIdx : ι → κ, (Matrix.of fun i j : ι ↦ v j (rowIdx i)).det ≠ 0 := by
  classical
  cases nonempty_fintype κ
  let M : Matrix κ ι ℝ := Matrix.of fun k j ↦ v j k
  have hcol : LinearIndependent ℝ M.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hv_zero : ∑ i : ι, c i • v i = 0 := by
      ext k; rw [sum_euclid_apply]
      simpa only [PiLp.smul_apply, smul_eq_mul, Matrix.col_apply, M, Matrix.of_apply,
        PiLp.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congr_fun hc k
    exact Fintype.linearIndependent_iff.1 hv c hv_zero j
  have hrank : M.rank = Fintype.card ι := by
    rw [← Matrix.rank_transpose]; exact LinearIndependent.rank_matrix (M := M.transpose) hcol
  rw [Matrix.rank_eq_finrank_span_row] at hrank
  have hspan_top : Submodule.span ℝ (Set.range M.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fintype_fun_eq_card])
  let idxSet := (linearIndepOn_empty ℝ id).extend (Set.empty_subset (Set.range M.row))
  let b := Module.Basis.ofSpan (le_of_eq hspan_top.symm)
  have hfin : Finite ↥idxSet :=
    Set.Finite.to_subtype ((Set.finite_range M.row).subset
      ((linearIndepOn_empty ℝ id).extend_subset (Set.empty_subset _)))
  cases nonempty_fintype ↥idxSet
  have hcard : Fintype.card ↥idxSet = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let e : ι ≃ ↥idxSet := Fintype.equivOfCardEq hcard.symm
  choose rowIdx hrowIdx using fun i : ι ↦
    (linearIndepOn_empty ℝ id).extend_subset (Set.empty_subset (Set.range M.row)) (e i).2
  refine ⟨rowIdx, ?_⟩
  let B : Matrix ι ι ℝ := Matrix.of fun i j ↦ v j (rowIdx i)
  have hBrow : B.row = fun i ↦ b (e i) := by
    ext i j
    have hrow : M.row (rowIdx i) j = b (e i) j := by
      rw [hrowIdx i]; dsimp only [b]; rw [Module.Basis.ofSpan_apply_self]
    simpa [B, M] using hrow
  exact Matrix.nonsingular_iff_det_ne_zero.1
    (Matrix.Nonsingular.of_linearIndependent_row (hBrow ▸ b.linearIndependent.comp e e.injective))

private lemma linearIndependent_pairFlowCols_of_submatrix [Fintype S] [DecidableEq S]
    (P₁ P₂ : S → A → PMF S) (γ : ℝ) (s₀ : S) (rowIdx : (S ⊕ {s : S // s ≠ s₀}) → S × A)
    (hdet : (Matrix.of fun i j ↦ pairFlowCols P₁ P₂ γ s₀ j (rowIdx i)).det ≠ 0) :
    LinearIndependent ℝ (pairFlowCols P₁ P₂ γ s₀) := by
  let B : Matrix (S ⊕ {s : S // s ≠ s₀}) (S ⊕ {s : S // s ≠ s₀}) ℝ :=
    Matrix.of fun i j ↦ pairFlowCols P₁ P₂ γ s₀ j (rowIdx i)
  have hcol : LinearIndependent ℝ B.col :=
    (Matrix.nonsingular_iff_det_ne_zero.2 hdet).linearIndependent_col
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hBc : ∑ k, c k • B.col k = 0 := by
    ext i; simpa [B] using congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (rowIdx i)) hc
  exact Fintype.linearIndependent_iff.1 hcol c hBc j

private lemma exists_inf_potentialShapingSubspace_eq_span_near_pair_aux [Fintype S] [Fintype A]
    (P₁₀ P₂₀ : S → A → PMF S) (hS : 2 ≤ Fintype.card S) (hA : 2 ≤ Fintype.card A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ P₁ P₂ : S → A → PMF S,
      ‖transitionToEuclid P₁ - transitionToEuclid P₁₀‖ < δ₁ ∧
      ‖transitionToEuclid P₂ - transitionToEuclid P₂₀‖ < δ₂ ∧
      potentialShapingSubspace P₁ γ ⊓ potentialShapingSubspace P₂ γ =
        Submodule.span ℝ {onesVec (S × A)} := by
  classical
  let eS := Fintype.equivFin S
  obtain ⟨a₁, a₂, ha⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le one_lt_two hA)
  let Pbar₁ := pbar₁ (Fintype.card S) hS eS a₁
  let Pbar₂ := pbar₂ (Fintype.card S) hS eS a₁
  let s₀ : S := eS.symm ⟨Fintype.card S - 1, Nat.sub_lt (by omega) one_pos⟩
  have hli_bar : LinearIndependent ℝ (pairFlowCols Pbar₁ Pbar₂ γ s₀) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    let η : S → ℝ := fun s ↦ c (Sum.inl s)
    let ζ : S → ℝ := fun s ↦ if h : s = s₀ then 0 else -c (Sum.inr ⟨s, h⟩)
    have hsum_eq : ∑ s : S, η s • flowCol Pbar₁ γ s = ∑ s : S, ζ s • flowCol Pbar₂ γ s := by
      rw [Fintype.sum_sum_type] at hc
      have hsub := sum_subtype_ne s₀ (fun s ↦ ζ s • flowCol Pbar₂ γ s) (by simp [ζ])
      have h2 : ∑ s : S, ζ s • flowCol Pbar₂ γ s =
          -∑ k : {s : S // s ≠ s₀}, c (Sum.inr k) • flowCol Pbar₂ γ k.1 := by
        rw [← hsub, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [ζ, dite_eq_right k.2]
      exact h2.symm ▸ eq_neg_of_add_eq_zero_left hc
    obtain ⟨hηζ, constVal, hconst⟩ := pbar_eq_const_of_sum_eq eS hS ha hγ₀ hγ₁ hsum_eq
    have hc0 : constVal = 0 := by
      have h2 : η s₀ = 0 := by rw [hηζ]; simp [ζ]
      linarith [hconst s₀]
    rcases j with s | k
    · change η s = 0; rw [hconst s, hc0]
    · simpa [ζ, dite_eq_right k.2] using show ζ k.1 = 0 by rw [← hηζ, hconst k.1, hc0]
  obtain ⟨rowIdx, hdet_bar⟩ := exists_submatrix_det_ne_zero_of_linearIndependent hli_bar
  let Mpoly : Matrix (S ⊕ {s : S // s ≠ s₀}) (S ⊕ {s : S // s ≠ s₀}) (Polynomial ℝ) :=
    Matrix.of fun i j ↦
      (1 - Polynomial.X) * Polynomial.C (pairFlowCols P₁₀ P₂₀ γ s₀ j (rowIdx i)) +
        Polynomial.X * Polynomial.C (pairFlowCols Pbar₁ Pbar₂ γ s₀ j (rowIdx i))
  have hpoly_eval : ∀ (τ : ℝ) (ht₀ : 0 ≤ τ) (ht₁ : τ ≤ 1),
      Polynomial.eval τ Mpoly.det = (Matrix.of fun i j ↦
        pairFlowCols (convexCombTransition P₁₀ Pbar₁ τ ht₀ ht₁)
          (convexCombTransition P₂₀ Pbar₂ τ ht₀ ht₁) γ s₀ j (rowIdx i)).det := fun τ ht₀ ht₁ ↦ by
    have hmap : Polynomial.eval τ Mpoly.det = (Mpoly.map (Polynomial.evalRingHom τ)).det := by
      simpa [Polynomial.coe_evalRingHom] using RingHom.map_det (Polynomial.evalRingHom τ) Mpoly
    rw [hmap]; congr 1; ext i j
    simp only [Mpoly, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    rcases j with s | k <;>
      · simp only [pairFlowCols, Sum.elim_inl, Sum.elim_inr, flowCol_apply,
          convexCombTransition_toReal]; ring
  have hdet_ne : Mpoly.det ≠ 0 := fun h0 ↦ by
    have hev := hpoly_eval 1 zero_le_one le_rfl
    have hmat : (Matrix.of fun i j ↦
        pairFlowCols (convexCombTransition P₁₀ Pbar₁ 1 zero_le_one le_rfl)
          (convexCombTransition P₂₀ Pbar₂ 1 zero_le_one le_rfl) γ s₀ j (rowIdx i)) =
        Matrix.of fun i j ↦ pairFlowCols Pbar₁ Pbar₂ γ s₀ j (rowIdx i) := by
      ext i j; rcases j with s | k <;> simp [pairFlowCols, flowCol_apply]
    exact hdet_bar ((hmat ▸ hev).symm.trans (by simp [h0]))
  let ε : ℝ := min 1
    (min (δ₁ / (‖transitionToEuclid Pbar₁ - transitionToEuclid P₁₀‖ + 1))
      (δ₂ / (‖transitionToEuclid Pbar₂ - transitionToEuclid P₂₀‖ + 1)))
  have hε_pos : 0 < ε := lt_min one_pos (lt_min (div_pos hδ₁ (by positivity))
    (div_pos hδ₂ (by positivity)))
  obtain ⟨τ, hτ_Ioo, hτ_notMem⟩ :=
    ((Set.Ioo_infinite hε_pos).sdiff Mpoly.det.roots.toFinset.finite_toSet).nonempty
  have hτ₀ : 0 ≤ τ := hτ_Ioo.1.le
  have hτ₁ : τ ≤ 1 := hτ_Ioo.2.le.trans (min_le_left _ _)
  let P₁ := convexCombTransition P₁₀ Pbar₁ τ hτ₀ hτ₁
  let P₂ := convexCombTransition P₂₀ Pbar₂ τ hτ₀ hτ₁
  have hdet_τ : (Matrix.of fun i j ↦ pairFlowCols P₁ P₂ γ s₀ j (rowIdx i)).det ≠ 0 := by
    rw [← hpoly_eval τ hτ₀ hτ₁]
    exact fun h ↦ hτ_notMem (by simpa [Polynomial.mem_roots hdet_ne] using h)
  have hbd : ∀ (Q₁ Q₂ : S → A → PMF S) {δ : ℝ}, 0 < δ →
      τ < δ / (‖transitionToEuclid Q₂ - transitionToEuclid Q₁‖ + 1) →
      ‖transitionToEuclid (convexCombTransition Q₁ Q₂ τ hτ₀ hτ₁) - transitionToEuclid Q₁‖ < δ :=
    fun Q₁ Q₂ {δ} _ hlt ↦ by
      rw [norm_transitionToEuclid_convexCombTransition_sub Q₁ Q₂ hτ₀ hτ₁]
      have hmul := (lt_div_iff₀ (by positivity :
        0 < ‖transitionToEuclid Q₂ - transitionToEuclid Q₁‖ + 1)).1 hlt
      nlinarith [hτ_Ioo.1]
  exact ⟨P₁, P₂, hbd P₁₀ Pbar₁ hδ₁ (hτ_Ioo.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    hbd P₂₀ Pbar₂ hδ₂ (hτ_Ioo.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
    inf_potentialShapingSubspace_eq_span_of_linearIndependent P₁ P₂ hγ₁.ne s₀
      (linearIndependent_pairFlowCols_of_submatrix P₁ P₂ γ s₀ rowIdx hdet_τ)⟩

/-- **Density of trivial potential-shaping intersection**: for any pair of transition kernels
`(P₁₀, P₂₀)` and any radii `δ₁, δ₂ > 0`, there exist nearby kernels `P₁, P₂` with
$\mathcal{U}^{\mathbf{P}_1} \cap \mathcal{U}^{\mathbf{P}_2} = \mathrm{span}(\mathbf{1}_{nm})$
assuming $|\mathcal{A}| \ge 2$ and $\gamma \in (0, 1)$. -/
theorem exists_inf_potentialShapingSubspace_eq_span_onesVec_near_pair [Fintype S] [Fintype A]
    (P₁₀ P₂₀ : S → A → PMF S) (hA : 2 ≤ Fintype.card A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ P₁ P₂ : S → A → PMF S,
      ‖transitionToEuclid P₁ - transitionToEuclid P₁₀‖ < δ₁ ∧
      ‖transitionToEuclid P₂ - transitionToEuclid P₂₀‖ < δ₂ ∧
      potentialShapingSubspace P₁ γ ⊓ potentialShapingSubspace P₂ γ =
        Submodule.span ℝ {onesVec (S × A)} := by
  by_cases hS : Fintype.card S ≤ 1
  · have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 hS
    refine ⟨P₁₀, P₂₀, by simpa using hδ₁, by simpa using hδ₂, ?_⟩
    rw [potentialShapingSubspace_eq_span_onesVec_of_subsingleton P₁₀ hγ₁.ne,
      potentialShapingSubspace_eq_span_onesVec_of_subsingleton P₂₀ hγ₁.ne, inf_idem]
  · exact exists_inf_potentialShapingSubspace_eq_span_near_pair_aux P₁₀ P₂₀ (by omega) hA
      hγ₀ hγ₁ hδ₁ hδ₂

/-- **Neighborhood trivial potential-shaping intersection**: in any neighborhood `O` of
`transitionToEuclid P₀`, there exist `P₁, P₂` whose potential-shaping subspaces intersect solely
along $\mathrm{span}(\mathbf{1}_{nm})$ assuming $|\mathcal{A}| \ge 2$ and $\gamma \in (0, 1)$. -/
theorem exists_inf_potentialShapingSubspace_eq_span_onesVec [Finite S] [Fintype A]
    {P₀ : S → A → PMF S} (hA : 2 ≤ Fintype.card A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {O : Set (EuclideanSpace ℝ (S × A × S))} (hO : O ∈ 𝓝 (transitionToEuclid P₀)) :
    ∃ P₁ P₂ : S → A → PMF S,
      transitionToEuclid P₁ ∈ O ∧ transitionToEuclid P₂ ∈ O ∧
      potentialShapingSubspace P₁ γ ⊓ potentialShapingSubspace P₂ γ =
        Submodule.span ℝ {onesVec (S × A)} := by
  cases nonempty_fintype S
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨P₁, P₂, h₁, h₂, hinf⟩ :=
    exists_inf_potentialShapingSubspace_eq_span_onesVec_near_pair P₀ P₀ hA hγ₀ hγ₁ hδ hδ
  exact ⟨P₁, P₂, hball (by simpa [Metric.mem_ball, dist_eq_norm] using h₁),
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using h₂), hinf⟩

end PotentialSubspaceIntersection

end Papers.arxiv_2306_00629
end
