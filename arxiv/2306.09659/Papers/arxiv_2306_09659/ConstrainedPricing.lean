module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_09659.FinitePriceCuttingPlanes
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Analysis.Convex.Continuous

/-!
# Constrained Price Distributions, LP Duality, and Moment-Constrained RRPO

This module formalizes Section 5.6 (`subsec:finitePcal_convexUcal_constrained`) and Section EC.5
(`sec:constrained`, `subsec:constrained_model`, `subsec:constrained_results`) of Xinyi Guan and
Velibor V. Mišić, "Randomized Robust Price Optimization" (`arXiv:2306.09659v2`), covering
randomized robust price optimization with equality and inequality moment constraints (`RRPO-C`):

1. **Constrained simplex and `RRPO-C` value**: `constrainedSimplex`, convexity, closedness, and
   compactness in `E → ℝ`, `rrpoConstrainedValue`, upper boundedness, monotonicity with respect to
   `rrpoDiscreteValue`, and specialization to zero constraints.
2. **Sion minimax swap (`eq:min_ub_max_pib_tildeDelta`)**: `EReal`-valued and guarded real-valued
   minimax swap and outer-supremum attainment under convex, continuous (or globally convex) revenue
   slices on `U`, including compact-`U` corollaries.
3. **Inner LP strong duality (`eq:min_lambda_max_pb`)**: `constrainedDualObj`, weak duality,
   standard-form LP reduction via
   `LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow` yielding nonpositive
   inequality multipliers `ρ ≤ 0`, `-ν = sSup_{p ∈ P} (...)`, primal and dual attainment, and
   `sSup = sInf` duality.
4. **Full epigraph reformulation**: `IsConstrainedEpigraphFeasible`, convexity of the joint
   epigraph feasible region, and equivalence between `rrpoConstrainedValue` and the convex
   epigraph program.
5. **First and second moment constraints (`eq:moment_first`, `eq:moment_second`)**: `firstMomentFn`,
   `secondMomentFn`, variance equivalence, Dirac feasibility when `μ ∈ P` (including Cartesian
   price sets), moment-constrained epigraph specialization, and a concrete two-product witness
   separating deterministic pricing, constrained RRPO, and unconstrained RRPO.

## Main declarations

- **Constrained simplex & value**: `constrainedSimplex`, `constrainedSimplex_def`,
  `mem_constrainedSimplex_iff`, `nonempty_constrainedSimplex_iff`,
  `constrainedSimplex_subset_unitCube`, `convex_constrainedSimplex`,
  `isClosed_constrainedSimplex`, `isCompact_constrainedSimplex`, `rrpoConstrainedValue`,
  `rrpoConstrainedValue_def`, `bddAbove_rrpoConstrainedValue`,
  `rrpoConstrainedValue_eq_sSup_unrestricted`, `rrpoConstrainedValue_le_rrpoDiscreteValue`,
  `rrpoConstrainedValue_zero_constraints`.
- **Sion minimax swap**: `rrpoConstrainedValue_eq_minimax_ereal`,
  `rrpoConstrainedValue_eq_inf_sup_of_convexOn`,
  `exists_rrpoConstrainedValue_attained_of_convexOn`,
  `rrpoConstrainedValue_eq_inf_sup_of_convexOn_isCompact`,
  `rrpoConstrainedValue_eq_inf_sup_of_convexOn_univ`,
  `rrpoConstrainedValue_eq_inf_sup_of_convexOn_univ_isCompact`.
- **Inner LP strong duality**: `constrainedDualObj`, `constrainedDualObj_def`,
  `constrainedDualObj_eq_sup'`, `sum_mul_le_constrainedDualObj`,
  `exists_constrainedSimplex_dual_optimal_eq`, `sSup_constrainedSimplex_eq_sInf_dualObj`,
  `exists_isGreatest_constrainedSimplex`, `exists_isLeast_constrainedDualObj`.
- **Epigraph reformulation**: `IsConstrainedEpigraphFeasible`, `isConstrainedEpigraphFeasible_def`,
  `isConstrainedEpigraphFeasible_iff`, `convex_isConstrainedEpigraphFeasible`,
  `iInf_sSup_constrainedSimplex_eq_dual`, `iInf_sSup_constrainedSimplex_eq_epigraph`,
  `rrpoConstrainedValue_eq_dual_iInf`, `rrpoConstrainedValue_eq_epigraph`,
  `rrpoConstrainedValue_eq_epigraph_of_isCompact`,
  `rrpoConstrainedValue_eq_epigraph_of_convexOn_univ`,
  `rrpoConstrainedValue_eq_epigraph_of_convexOn_univ_isCompact`.
- **Moment constraints & witness**: `firstMomentFn`, `firstMomentFn_def`, `firstMomentFn_apply`,
  `secondMomentFn`, `secondMomentFn_def`, `secondMomentFn_apply`,
  `sum_sq_sub_eq_secondMoment_sub_sq`, `moment_second_le_iff_variance_le`,
  `diracWeight_mem_momentConstrainedSimplex`, `nonempty_momentConstrainedSimplex_of_mem`,
  `nonempty_momentConstrainedSimplex_of_cartesian`, `rrpoConstrainedValue_moment_eq_epigraph`,
  `rrpoConstrainedValue_moment_eq_epigraph_of_isCompact`,
  `rrpoConstrainedValue_moment_eq_epigraph_of_convexOn_univ_isCompact`,
  `constrainedPricing_two_product_witness`.

## Source correspondence

Formalizes Section 5.6 (`subsec:finitePcal_convexUcal_constrained`) and Section EC.5
(`sec:constrained`, `subsec:constrained_model`, `eq:min_ub_max_pib_tildeDelta`,
`eq:min_lambda_max_pb`, `eq:moment_first`, `eq:moment_second`, and the feasibility claim in
`subsec:constrained_results`) of `arXiv:2306.09659v2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_09659

open scoped Matrix

/-! ### Private helpers -/

section PrivateHelpers

private lemma sSup_finset_image_eq_sup' {E : Type*} {P : Finset E} (hP : P.Nonempty)
    (f : E → ℝ) :
    sSup (f '' (P : Set E)) = P.sup' hP f := by
  obtain ⟨p₀, hp₀, hmax⟩ := P.exists_mem_eq_sup' hP f
  exact IsGreatest.csSup_eq ⟨⟨p₀, hp₀, hmax.symm⟩, by
    rintro _ ⟨p, hp, rfl⟩
    exact Finset.le_sup' f hp⟩

private lemma bddBelow_finset_sum_mul {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    {π : E → ℝ} (hπ : P.IsSimplexWeightOn π) :
    BddBelow ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U) := by
  choose b hb using fun p : {p : E // p ∈ P} ↦ hbdd p.1 p.2
  refine ⟨∑ p : {p : E // p ∈ P}, π p.1 * b p, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [← Finset.sum_attach P (fun p ↦ π p * R p u), ← Finset.univ_eq_attach]
  exact Finset.sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (hb p ⟨u, hu, rfl⟩) (hπ.1 p.1 p.2)

private lemma convexOn_finset_sum_mul_left {E Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    (P : Finset E) {U : Set Θ} (hU : Convex ℝ U) {π : E → ℝ} (hπ : ∀ p ∈ P, 0 ≤ π p)
    {R : E → Θ → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    ConvexOn ℝ U (fun u ↦ ∑ p ∈ P, π p * R p u) := by
  classical
  induction P using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hU
  | insert a t ha ih =>
    have hhead : ConvexOn ℝ U (fun u ↦ π a * R a u) :=
      (hconv a (Finset.mem_insert_self a t)).smul (hπ a (Finset.mem_insert_self a t))
    have htail : ConvexOn ℝ U (fun u ↦ ∑ p ∈ t, π p * R p u) :=
      ih (fun p hp ↦ hπ p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hconv p (Finset.mem_insert_of_mem hp))
    exact (hhead.add htail).congr fun u _ ↦ by simp [Finset.sum_insert ha]

private lemma concaveOn_finset_sum_mul_set {E : Type*} (P : Finset E) {Y : Set (E → ℝ)}
    (hY : Convex ℝ Y) (f : E → ℝ) :
    ConcaveOn ℝ Y (fun π : E → ℝ ↦ ∑ p ∈ P, π p * f p) :=
  ⟨hY, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib]
    refine le_of_eq (congrArg₂ (· + ·) ?_ ?_) <;> rw [Finset.mul_sum]⟩

private lemma continuous_finset_sum_mul_set {E : Type*} (P : Finset E) (f : E → ℝ) :
    Continuous (fun π : E → ℝ ↦ ∑ p ∈ P, π p * f p) :=
  continuous_finsetSum P fun p _ ↦ (continuous_apply p).mul continuous_const

private noncomputable def padOutsideZero {E : Type*} (P : Finset E) (π : E → ℝ) (p : E) : ℝ := by
  classical exact if p ∈ P then π p else 0

private lemma padOutsideZero_of_mem {E : Type*} {P : Finset E} (π : E → ℝ) {p : E} (hp : p ∈ P) :
    padOutsideZero P π p = π p := by classical simp [padOutsideZero, hp]

private lemma padOutsideZero_of_not_mem {E : Type*} {P : Finset E} (π : E → ℝ) {p : E}
    (hp : p ∉ P) : padOutsideZero P π p = 0 := by classical simp [padOutsideZero, hp]

private lemma sum_finset_mul_padOutsideZero {E : Type*} (P : Finset E) (f π : E → ℝ) :
    ∑ p ∈ P, f p * padOutsideZero P π p = ∑ p ∈ P, f p * π p :=
  Finset.sum_congr rfl fun p hp ↦ by rw [padOutsideZero_of_mem π hp]

private lemma sum_finset_padOutsideZero_mul {E : Type*} (P : Finset E) (π f : E → ℝ) :
    ∑ p ∈ P, padOutsideZero P π p * f p = ∑ p ∈ P, π p * f p :=
  Finset.sum_congr rfl fun p hp ↦ by rw [padOutsideZero_of_mem π hp]

private lemma isSimplexWeightOn_padOutsideZero {E : Type*} {P : Finset E} {π : E → ℝ}
    (hπ : P.IsSimplexWeightOn π) : P.IsSimplexWeightOn (padOutsideZero P π) :=
  ⟨fun p hp ↦ by rw [padOutsideZero_of_mem π hp]; exact hπ.1 p hp,
    (Finset.sum_congr rfl fun p hp ↦ padOutsideZero_of_mem π hp).trans hπ.2⟩

private noncomputable def constrainedLPMatrix {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ) :
    Matrix (Unit ⊕ Fin K₁ ⊕ Fin K₂) ({p : E // p ∈ P} ⊕ Fin K₂) ℝ :=
  Matrix.of fun r j ↦
    match r, j with
    | .inl (), .inl _ => 1
    | .inl (), .inr _ => 0
    | .inr (.inl k), .inl p => g k p.1
    | .inr (.inl _), .inr _ => 0
    | .inr (.inr k), .inl p => h k p.1
    | .inr (.inr k), .inr k' => if k = k' then 1 else 0

private def constrainedLPRhs {K₁ K₂ : ℕ} (c : Fin K₁ → ℝ) (d : Fin K₂ → ℝ) :
    Unit ⊕ Fin K₁ ⊕ Fin K₂ → ℝ
  | .inl () => 1
  | .inr (.inl k) => c k
  | .inr (.inr k) => d k

private def constrainedLPCost {E Θ : Type*} (P : Finset E) (R : E → Θ → ℝ) (u : Θ)
    (K₂ : ℕ) : {p : E // p ∈ P} ⊕ Fin K₂ → ℝ
  | .inl p => -R p.1 u
  | .inr _ => 0

private lemma constrainedLP_mulVec_inl {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (x : {p : E // p ∈ P} ⊕ Fin K₂ → ℝ) :
    (constrainedLPMatrix P g h *ᵥ x) (.inl ()) = ∑ p : {p : E // p ∈ P}, x (.inl p) := by
  simp [constrainedLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma constrainedLP_mulVec_inr_inl {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (x : {p : E // p ∈ P} ⊕ Fin K₂ → ℝ) (k : Fin K₁) :
    (constrainedLPMatrix P g h *ᵥ x) (.inr (.inl k)) =
      ∑ p : {p : E // p ∈ P}, g k p.1 * x (.inl p) := by
  simp [constrainedLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma constrainedLP_mulVec_inr_inr {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (x : {p : E // p ∈ P} ⊕ Fin K₂ → ℝ) (k : Fin K₂) :
    (constrainedLPMatrix P g h *ᵥ x) (.inr (.inr k)) =
      (∑ p : {p : E // p ∈ P}, h k p.1 * x (.inl p)) + x (.inr k) := by
  simp [constrainedLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma constrainedLP_transpose_mulVec_inl {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (y : Unit ⊕ Fin K₁ ⊕ Fin K₂ → ℝ) (p : {p : E // p ∈ P}) :
    ((constrainedLPMatrix P g h)ᵀ *ᵥ y) (.inl p) =
      y (.inl ()) + (∑ k : Fin K₁, g k p.1 * y (.inr (.inl k))) +
        ∑ k : Fin K₂, h k p.1 * y (.inr (.inr k)) := by
  simp [constrainedLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

private lemma constrainedLP_transpose_mulVec_inr {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (y : Unit ⊕ Fin K₁ ⊕ Fin K₂ → ℝ) (k : Fin K₂) :
    ((constrainedLPMatrix P g h)ᵀ *ᵥ y) (.inr k) = y (.inr (.inr k)) := by
  simp [constrainedLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, eq_comm]

private lemma constrainedLP_cost_dotProduct {E Θ : Type*} (P : Finset E) (R : E → Θ → ℝ)
    (u : Θ) (K₂ : ℕ) (x : {p : E // p ∈ P} ⊕ Fin K₂ → ℝ) :
    constrainedLPCost P R u K₂ ⬝ᵥ x =
      - ∑ p : {p : E // p ∈ P}, x (.inl p) * R p.1 u := by
  simp [constrainedLPCost, dotProduct, Fintype.sum_sum_type, mul_comm, Finset.sum_neg_distrib]

private lemma constrainedLP_rhs_dotProduct {K₁ K₂ : ℕ} (c : Fin K₁ → ℝ) (d : Fin K₂ → ℝ)
    (y : Unit ⊕ Fin K₁ ⊕ Fin K₂ → ℝ) :
    constrainedLPRhs c d ⬝ᵥ y =
      y (.inl ()) + (∑ k : Fin K₁, y (.inr (.inl k)) * c k) +
        ∑ k : Fin K₂, y (.inr (.inr k)) * d k := by
  simp [constrainedLPRhs, dotProduct, Fintype.sum_sum_type, mul_comm, add_assoc]

private lemma sum_sub_eq_finset {E : Type*} (P : Finset E) (f : E → ℝ) :
    ∑ p : {p : E // p ∈ P}, f p.1 = ∑ p ∈ P, f p := by
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach P f

end PrivateHelpers

/-! ### Section 1: Constrained simplex and `RRPO-C` value -/

section ConstrainedSimplex

/-- The constrained probability simplex $\tilde{\Delta}_{\mathcal{P}}$ of weights supported on
`P` satisfying equality moment conditions $\sum_{p \in P} g_k(p)\pi_p = c_k$ and inequality
moment conditions $\sum_{p \in P} h_k(p)\pi_p \le d_k$. -/
@[expose]
def constrainedSimplex {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    Set (E → ℝ) :=
  {π | P.IsSimplexWeightOn π ∧ (∀ p ∉ P, π p = 0) ∧
    (∀ k, ∑ p ∈ P, g k p * π p = c k) ∧ (∀ k, ∑ p ∈ P, h k p * π p ≤ d k)}

/-- Definitional expansion of `constrainedSimplex`. -/
lemma constrainedSimplex_def {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    constrainedSimplex P g c h d =
      {π | P.IsSimplexWeightOn π ∧ (∀ p ∉ P, π p = 0) ∧
        (∀ k, ∑ p ∈ P, g k p * π p = c k) ∧ (∀ k, ∑ p ∈ P, h k p * π p ≤ d k)} :=
  rfl

/-- Membership characterization for `constrainedSimplex`. -/
@[simp, grind =]
lemma mem_constrainedSimplex_iff {E : Type*} {P : Finset E} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    {π : E → ℝ} :
    π ∈ constrainedSimplex P g c h d ↔
      P.IsSimplexWeightOn π ∧ (∀ p ∉ P, π p = 0) ∧
        (∀ k, ∑ p ∈ P, g k p * π p = c k) ∧ (∀ k, ∑ p ∈ P, h k p * π p ≤ d k) :=
  Iff.rfl

/-- Nonemptiness of `constrainedSimplex P g c h d` is equivalent to the existence of any simplex
weight on `P` satisfying the equality and inequality moment constraints. -/
theorem nonempty_constrainedSimplex_iff {E : Type*} {P : Finset E} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ} :
    (constrainedSimplex P g c h d).Nonempty ↔
      ∃ π : E → ℝ, P.IsSimplexWeightOn π ∧
        (∀ k, ∑ p ∈ P, g k p * π p = c k) ∧ (∀ k, ∑ p ∈ P, h k p * π p ≤ d k) := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, hπ.1, hπ.2.2.1, hπ.2.2.2⟩
  · rintro ⟨π, hπ, hg, hh⟩
    refine ⟨padOutsideZero P π, isSimplexWeightOn_padOutsideZero hπ,
      fun p hp ↦ padOutsideZero_of_not_mem π hp, ?_, ?_⟩
    · intro k
      rw [sum_finset_mul_padOutsideZero]
      exact hg k
    · intro k
      rw [sum_finset_mul_padOutsideZero]
      exact hh k

/-- Every weight vector in `constrainedSimplex P g c h d` lies in the unit hypercube
`Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)`. -/
theorem constrainedSimplex_subset_unitCube {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    constrainedSimplex P g c h d ⊆ Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1 := by
  classical
  intro π hπ p _
  by_cases hp : p ∈ P
  · exact ⟨hπ.1.1 p hp, hπ.1.2 ▸ Finset.single_le_sum (fun q hq ↦ hπ.1.1 q hq) hp⟩
  · rw [hπ.2.1 p hp]
    exact ⟨le_rfl, zero_le_one⟩

/-- `constrainedSimplex P g c h d` is convex in `E → ℝ`. -/
theorem convex_constrainedSimplex {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    Convex ℝ (constrainedSimplex P g c h d) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  rw [mem_constrainedSimplex_iff] at hπ₁ hπ₂ ⊢
  refine ⟨⟨fun p hp ↦ add_nonneg (mul_nonneg ha (hπ₁.1.1 p hp)) (mul_nonneg hb (hπ₂.1.1 p hp)),
    ?_⟩, fun p hp ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hπ₁.1.2, hπ₂.1.2, mul_one, hab]
  · simp [hπ₁.2.1 p hp, hπ₂.2.1 p hp]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h₁ : ∑ p ∈ P, g k p * (a * π₁ p) = a * c k := by
      calc ∑ p ∈ P, g k p * (a * π₁ p)
          = a * ∑ p ∈ P, g k p * π₁ p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = a * c k := by rw [hπ₁.2.2.1 k]
    have h₂ : ∑ p ∈ P, g k p * (b * π₂ p) = b * c k := by
      calc ∑ p ∈ P, g k p * (b * π₂ p)
          = b * ∑ p ∈ P, g k p * π₂ p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = b * c k := by rw [hπ₂.2.2.1 k]
    rw [h₁, h₂, ← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h₁ : ∑ p ∈ P, h k p * (a * π₁ p) ≤ a * d k := by
      calc ∑ p ∈ P, h k p * (a * π₁ p)
          = a * ∑ p ∈ P, h k p * π₁ p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ a * d k := mul_le_mul_of_nonneg_left (hπ₁.2.2.2 k) ha
    have h₂ : ∑ p ∈ P, h k p * (b * π₂ p) ≤ b * d k := by
      calc ∑ p ∈ P, h k p * (b * π₂ p)
          = b * ∑ p ∈ P, h k p * π₂ p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ b * d k := mul_le_mul_of_nonneg_left (hπ₂.2.2.2 k) hb
    calc ∑ p ∈ P, h k p * (a * π₁ p) + ∑ p ∈ P, h k p * (b * π₂ p)
        ≤ a * d k + b * d k := add_le_add h₁ h₂
      _ = d k := by rw [← add_mul, hab, one_mul]

/-- `constrainedSimplex P g c h d` is closed in `E → ℝ`. -/
theorem isClosed_constrainedSimplex {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    IsClosed (constrainedSimplex P g c h d) := by
  classical
  have heq : constrainedSimplex P g c h d =
      (⋂ p ∈ P, {π : E → ℝ | 0 ≤ π p}) ∩
      {π : E → ℝ | ∑ p ∈ P, π p = 1} ∩
      (⋂ p : E, ⋂ (_ : p ∉ P), {π : E → ℝ | π p = 0}) ∩
      (⋂ k : Fin K₁, {π : E → ℝ | ∑ p ∈ P, g k p * π p = c k}) ∩
      (⋂ k : Fin K₂, {π : E → ℝ | ∑ p ∈ P, h k p * π p ≤ d k}) := by
    ext π
    simp only [mem_constrainedSimplex_iff, Finset.isSimplexWeightOn_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_)
  · exact isClosed_biInter fun p _ ↦ isClosed_le continuous_const (continuous_apply p)
  · exact isClosed_eq (continuous_finsetSum P fun p _ ↦ continuous_apply p) continuous_const
  · exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply p) continuous_const
  · exact isClosed_iInter fun k ↦ isClosed_eq
      (continuous_finsetSum P fun p _ ↦ continuous_const.mul (continuous_apply p)) continuous_const
  · exact isClosed_iInter fun k ↦ isClosed_le
      (continuous_finsetSum P fun p _ ↦ continuous_const.mul (continuous_apply p)) continuous_const

/-- `constrainedSimplex P g c h d` is compact in `E → ℝ`. -/
theorem isCompact_constrainedSimplex {E : Type*} (P : Finset E) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    IsCompact (constrainedSimplex P g c h d) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact IsCompact.of_isClosed_subset hbox (isClosed_constrainedSimplex P g c h d)
    (constrainedSimplex_subset_unitCube P g c h d)

/-- Optimal value $\sup_{\pi \in \tilde{\Delta}_P} \inf_{u \in U} \sum_{p \in P} \pi_p R(p, u)$
of the constrained randomized robust price optimization (`RRPO-C`) problem. -/
@[expose]
noncomputable def rrpoConstrainedValue {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) : ℝ :=
  sSup ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
    constrainedSimplex P g c h d)

/-- Definitional expansion of `rrpoConstrainedValue`. -/
lemma rrpoConstrainedValue_def {E Θ : Type*} (P : Finset E) (U : Set Θ) (R : E → Θ → ℝ)
    {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    rrpoConstrainedValue P U R g c h d =
      sSup ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
        constrainedSimplex P g c h d) :=
  rfl

/-- The worst-case expected revenue over `constrainedSimplex P g c h d` is bounded above. -/
theorem bddAbove_rrpoConstrainedValue {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    BddAbove ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
      constrainedSimplex P g c h d) := by
  have hsub : ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
      constrainedSimplex P g c h d) ⊆
      ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U)) ''
        {π | P.IsSimplexWeightOn π}) := by
    rintro _ ⟨π, hπ, rfl⟩
    refine ⟨π, hπ.1, congrArg sInf (Set.ext fun r ↦ ?_)⟩
    simp only [Set.mem_image]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      rw [Finset.sum_congr rfl fun p _ ↦ mul_comm (R p u) (π p)]
  exact (bddAbove_rrpoDiscreteValue P U R).mono hsub

/-- `rrpoConstrainedValue` agrees with the supremum over all simplex weights `P.IsSimplexWeightOn`
satisfying the moment constraints without requiring zero-padding outside `P`. -/
theorem rrpoConstrainedValue_eq_sSup_unrestricted {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) :
    rrpoConstrainedValue P U R g c h d =
      sSup ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
        {π | P.IsSimplexWeightOn π ∧
          (∀ k, ∑ p ∈ P, g k p * π p = c k) ∧ (∀ k, ∑ p ∈ P, h k p * π p ≤ d k)}) := by
  have himg : ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
      constrainedSimplex P g c h d) =
      ((fun π : E → ℝ ↦ sInf ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U)) ''
        {π | P.IsSimplexWeightOn π ∧
          (∀ k, ∑ p ∈ P, g k p * π p = c k) ∧ (∀ k, ∑ p ∈ P, h k p * π p ≤ d k)}) := by
    ext z
    simp only [Set.mem_image, mem_constrainedSimplex_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, ⟨hπ, _, hg, hh⟩, rfl⟩
      exact ⟨π, ⟨hπ, hg, hh⟩, rfl⟩
    · rintro ⟨π, ⟨hπ, hg, hh⟩, rfl⟩
      refine ⟨padOutsideZero P π, ⟨isSimplexWeightOn_padOutsideZero hπ,
        fun p hp ↦ padOutsideZero_of_not_mem π hp, fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
      · rw [sum_finset_mul_padOutsideZero]; exact hg k
      · rw [sum_finset_mul_padOutsideZero]; exact hh k
      · exact congrArg sInf (Set.ext fun r ↦ by
          simp only [Set.mem_image]
          exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
            rw [sum_finset_padOutsideZero_mul])
  rw [rrpoConstrainedValue_def, himg]

/-- When `constrainedSimplex P g c h d` is nonempty, `rrpoConstrainedValue` does not exceed the
unconstrained discrete RRPO value `rrpoDiscreteValue P U R`. -/
theorem rrpoConstrainedValue_le_rrpoDiscreteValue {E Θ : Type*} {P : Finset E}
    {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ} {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ}
    {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) :
    rrpoConstrainedValue P U R g c h d ≤ rrpoDiscreteValue P U R := by
  rw [rrpoConstrainedValue_def, rrpoDiscreteValue_def]
  refine csSup_le_csSup (bddAbove_rrpoDiscreteValue P U R) (hne.image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine ⟨π, hπ.1, congrArg sInf (Set.ext fun r ↦ ?_)⟩
  simp only [Set.mem_image]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
    rw [Finset.sum_congr rfl fun p _ ↦ mul_comm (R p u) (π p)]

/-- With zero equality and zero inequality constraints (`K₁ = 0`, `K₂ = 0`), `rrpoConstrainedValue`
reduces to the unconstrained discrete RRPO value `rrpoDiscreteValue`. -/
theorem rrpoConstrainedValue_zero_constraints {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) :
    rrpoConstrainedValue P U R Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 =
      rrpoDiscreteValue P U R := by
  rw [rrpoConstrainedValue_eq_sSup_unrestricted, rrpoDiscreteValue_def]
  refine congrArg sSup (Set.ext fun z ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, ⟨hπ, _⟩, rfl⟩
    refine ⟨π, hπ, congrArg sInf (Set.ext fun r ↦ ?_)⟩
    simp only [Set.mem_image]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      rw [Finset.sum_congr rfl fun p _ ↦ mul_comm (R p u) (π p)]
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨π, ⟨hπ, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩, congrArg sInf (Set.ext fun r ↦ ?_)⟩
    simp only [Set.mem_image]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      rw [Finset.sum_congr rfl fun p _ ↦ mul_comm (R p u) (π p)]

end ConstrainedSimplex

/-! ### Section 2: Sion minimax swap for constrained RRPO -/

section MinimaxSwap

/-- **`EReal` Sion minimax swap for constrained RRPO (`eq:min_ub_max_pib_tildeDelta`)**: when
$\tilde{\Delta}_P$ is nonempty and each revenue slice `R p` is continuous and convex on `U`, the
maximin and minimax values over $\tilde{\Delta}_P$ and `U` coincide in `EReal`. -/
theorem rrpoConstrainedValue_eq_minimax_ereal {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U) (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    (⨆ π ∈ constrainedSimplex P g c h d,
        ⨅ u ∈ U, ((∑ p ∈ P, π p * R p u : ℝ) : EReal)) =
      ⨅ u ∈ U, ⨆ π ∈ constrainedSimplex P g c h d,
        ((∑ p ∈ P, π p * R p u : ℝ) : EReal) := by
  obtain ⟨π₀, hπ₀⟩ := hne
  have hP : P.Nonempty := hπ₀.1.nonempty
  have hU_conv : Convex ℝ U := (hconv hP.choose hP.choose_spec).1
  have hminmax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (E := Θ) (F := E → ℝ) (X := U) (Y := constrainedSimplex P g c h d)
    (L := fun u π ↦ ∑ p ∈ P, π p * R p u)
    ⟨π₀, hπ₀⟩ (convex_constrainedSimplex P g c h d) (isCompact_constrainedSimplex P g c h d)
    (fun π _ ↦ continuousOn_finsetSum P fun p hp ↦ continuousOn_const.mul (hcont p hp))
    (fun π hπ ↦ convexOn_finset_sum_mul_left P hU_conv (fun p hp ↦ hπ.1.1 p hp) hconv)
    (fun u _ ↦ (continuous_finset_sum_mul_set P (fun p ↦ R p u)).continuousOn)
    (fun u _ ↦ concaveOn_finset_sum_mul_set P (convex_constrainedSimplex P g c h d)
      (fun p ↦ R p u))
  exact hminmax

/-- **Sion minimax swap for constrained RRPO (`eq:min_ub_max_pib_tildeDelta`)**: when
$\tilde{\Delta}_P$ and `U` are nonempty and each slice `R p` is continuous, convex, and bounded
below on `U`, `rrpoConstrainedValue P U R g c h d` equals
$\inf_{u \in U} \sup_{\pi \in \tilde{\Delta}_P} \sum_{p \in P} \pi_p R(p, u)$. -/
theorem rrpoConstrainedValue_eq_inf_sup_of_convexOn {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf ((fun u ↦ sSup ((fun π ↦ ∑ p ∈ P, π p * R p u) ''
        constrainedSimplex P g c h d)) '' U) := by
  obtain ⟨π₀, hπ₀⟩ := hne
  have hP : P.Nonempty := hπ₀.1.nonempty
  have hU_conv : Convex ℝ U := (hconv hP.choose hP.choose_spec).1
  have hminmax := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    (E := Θ) (F := E → ℝ) (X := U) (Y := constrainedSimplex P g c h d)
    (L := fun u π ↦ ∑ p ∈ P, π p * R p u)
    hU ⟨π₀, hπ₀⟩ (isCompact_constrainedSimplex P g c h d)
    (fun π hπ ↦ bddBelow_finset_sum_mul hbdd hπ.1)
    (fun π _ ↦ continuousOn_finsetSum P fun p hp ↦ continuousOn_const.mul (hcont p hp))
    (fun π hπ ↦ convexOn_finset_sum_mul_left P hU_conv (fun p hp ↦ hπ.1.1 p hp) hconv)
    (fun u _ ↦ (continuous_finset_sum_mul_set P (fun p ↦ R p u)).continuousOn)
    (fun u _ ↦ concaveOn_finset_sum_mul_set P (convex_constrainedSimplex P g c h d)
      (fun p ↦ R p u))
  simpa only [rrpoConstrainedValue_def, GameTheory.maximinValue_def, GameTheory.minimaxValue_def]
    using hminmax

/-- **Outer attainment for constrained RRPO**: under the hypotheses of
`rrpoConstrainedValue_eq_inf_sup_of_convexOn`, there exists $\pi^* \in \tilde{\Delta}_P$ attaining
`rrpoConstrainedValue P U R g c h d`. -/
theorem exists_rrpoConstrainedValue_attained_of_convexOn {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    ∃ πStar ∈ constrainedSimplex P g c h d,
      sInf ((fun u ↦ ∑ p ∈ P, πStar p * R p u) '' U) = rrpoConstrainedValue P U R g c h d := by
  obtain ⟨π₀, hπ₀⟩ := hne
  have hP : P.Nonempty := hπ₀.1.nonempty
  have hU_conv : Convex ℝ U := (hconv hP.choose hP.choose_spec).1
  obtain ⟨πStar, hπStar, hmin, heq⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      (E := Θ) (F := E → ℝ) (X := U) (Y := constrainedSimplex P g c h d)
      (L := fun u π ↦ ∑ p ∈ P, π p * R p u)
      hU ⟨π₀, hπ₀⟩ (isCompact_constrainedSimplex P g c h d)
      (fun π hπ ↦ bddBelow_finset_sum_mul hbdd hπ.1)
      (fun π _ ↦ (continuousOn_finsetSum P fun p hp ↦
        continuousOn_const.mul (hcont p hp)).lowerSemicontinuousOn)
      (fun π hπ ↦ (convexOn_finset_sum_mul_left P hU_conv
        (fun p hp ↦ hπ.1.1 p hp) hconv).quasiconvexOn)
      (fun u _ ↦ (continuous_finset_sum_mul_set P
        (fun p ↦ R p u)).continuousOn.upperSemicontinuousOn)
      (fun u _ ↦ (concaveOn_finset_sum_mul_set P (convex_constrainedSimplex P g c h d)
        (fun p ↦ R p u)).quasiconcaveOn)
  refine ⟨πStar, hπStar, hmin.trans ?_⟩
  simpa only [rrpoConstrainedValue_def, GameTheory.maximinValue_def] using heq.symm

/-- Compact-`U` specialization of `rrpoConstrainedValue_eq_inf_sup_of_convexOn`, discharging
lower boundedness automatically. -/
theorem rrpoConstrainedValue_eq_inf_sup_of_convexOn_isCompact {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) (hUc : IsCompact U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U) (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf ((fun u ↦ sSup ((fun π ↦ ∑ p ∈ P, π p * R p u) ''
        constrainedSimplex P g c h d)) '' U) :=
  rrpoConstrainedValue_eq_inf_sup_of_convexOn hne hU hcont
    (fun p hp ↦ (hUc.image_of_continuousOn (hcont p hp)).bddBelow) hconv

/-- Finite-dimensional globally-convex specialization of
`rrpoConstrainedValue_eq_inf_sup_of_convexOn`, obtaining continuity automatically from
`ConvexOn.continuousOn` on `Set.univ`. -/
theorem rrpoConstrainedValue_eq_inf_sup_of_convexOn_univ {E Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) (hU_conv : Convex ℝ U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf ((fun u ↦ sSup ((fun π ↦ ∑ p ∈ P, π p * R p u) ''
        constrainedSimplex P g c h d)) '' U) :=
  rrpoConstrainedValue_eq_inf_sup_of_convexOn hne hU
    (fun p hp ↦ ((hconv p hp).continuousOn isOpen_univ).mono (Set.subset_univ U))
    hbdd (fun p hp ↦ (hconv p hp).subset (Set.subset_univ U) hU_conv)

/-- Compact-`U`, finite-dimensional globally-convex specialization of
`rrpoConstrainedValue_eq_inf_sup_of_convexOn`. -/
theorem rrpoConstrainedValue_eq_inf_sup_of_convexOn_univ_isCompact {E Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) (hUc : IsCompact U)
    (hU_conv : Convex ℝ U) (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf ((fun u ↦ sSup ((fun π ↦ ∑ p ∈ P, π p * R p u) ''
        constrainedSimplex P g c h d)) '' U) :=
  rrpoConstrainedValue_eq_inf_sup_of_convexOn_isCompact hne hU hUc
    (fun p hp ↦ ((hconv p hp).continuousOn isOpen_univ).mono (Set.subset_univ U))
    (fun p hp ↦ (hconv p hp).subset (Set.subset_univ U) hU_conv)

end MinimaxSwap

/-! ### Section 3: Inner LP strong duality -/

section InnerLPDuality

/-- Lagrangian dual objective for the inner maximization over $\tilde{\Delta}_P$ at fixed `u`:
$\max_{p \in P}(R(p, u) + \sum_k \lambda_k g_k(p) + \sum_k \rho_k h_k(p))
- \sum_k \lambda_k c_k - \sum_k \rho_k d_k$. -/
@[expose]
noncomputable def constrainedDualObj {E Θ : Type*} (P : Finset E) (R : E → Θ → ℝ)
    {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ)
    (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) : ℝ :=
  sSup ((fun p ↦ R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p) '' (P : Set E)) -
    ∑ k, lam k * c k - ∑ k, rho k * d k

/-- Definitional expansion of `constrainedDualObj`. -/
lemma constrainedDualObj_def {E Θ : Type*} (P : Finset E) (R : E → Θ → ℝ)
    {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ) (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ)
    (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) :
    constrainedDualObj P R g c h d u lam rho =
      sSup ((fun p ↦ R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p) '' (P : Set E)) -
        ∑ k, lam k * c k - ∑ k, rho k * d k :=
  rfl

/-- On a nonempty finite set `P`, `constrainedDualObj` replaces `sSup` by `Finset.sup'`. -/
theorem constrainedDualObj_eq_sup' {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) :
    constrainedDualObj P R g c h d u lam rho =
      P.sup' hP (fun p ↦ R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p) -
        ∑ k, lam k * c k - ∑ k, rho k * d k := by
  rw [constrainedDualObj_def, sSup_finset_image_eq_sup' hP]

/-- **Inner LP weak duality**: for any $\pi \in \tilde{\Delta}_P$, any
$\lambda \in \mathbb{R}^{K_1}$, and any $\rho \le 0$,
$\sum_{p \in P} \pi_p R(p, u) \le \mathrm{constrainedDualObj}(u, \lambda, \rho)$. -/
theorem sum_mul_le_constrainedDualObj {E Θ : Type*} {P : Finset E} {R : E → Θ → ℝ}
    {K₁ K₂ : ℕ} {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    {u : Θ} {π : E → ℝ} (hπ : π ∈ constrainedSimplex P g c h d)
    (lam : Fin K₁ → ℝ) {rho : Fin K₂ → ℝ} (hrho : ∀ k, rho k ≤ 0) :
    ∑ p ∈ P, π p * R p u ≤ constrainedDualObj P R g c h d u lam rho := by
  have hP : P.Nonempty := hπ.1.nonempty
  rw [constrainedDualObj_eq_sup' hP]
  let F : E → ℝ := fun p ↦ R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p
  have hsup : ∑ p ∈ P, π p * F p ≤ P.sup' hP F := by
    calc ∑ p ∈ P, π p * F p
        ≤ ∑ p ∈ P, π p * P.sup' hP F :=
          Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' F hp) (hπ.1.1 p hp)
      _ = P.sup' hP F := by rw [← Finset.sum_mul, hπ.1.2, one_mul]
  have hsum_F : ∑ p ∈ P, π p * F p =
      (∑ p ∈ P, π p * R p u) + (∑ k, lam k * c k) +
        ∑ k, rho k * (∑ p ∈ P, h k p * π p) := by
    have h1 : ∀ p ∈ P, π p * F p = π p * R p u +
        (∑ k, lam k * (g k p * π p)) + ∑ k, rho k * (h k p * π p) := fun p _ ↦ by
      simp only [F, mul_add, Finset.mul_sum]
      congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := P) (t := Finset.univ), Finset.sum_comm (s := P) (t := Finset.univ)]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hπ.2.2.1 k]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
  have hineq : ∑ k, rho k * (∑ p ∈ P, h k p * π p) ≥ ∑ k, rho k * d k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonpos_left (hπ.2.2.2 k) (hrho k)
  linarith

/-- **Inner LP strong duality with multiplier attainment (`eq:min_lambda_max_pb`)**: whenever
$\tilde{\Delta}_P$ is nonempty, the standard-form LP over $(\pi, s)$ admits primal and dual
optima $(\pi^*, \nu, \lambda^*, \rho^*)$ with $\rho^* \le 0$,
$-\nu = \max_{p \in P}(R(p, u) + \sum_k \lambda^*_k g_k(p) + \sum_k \rho^*_k h_k(p))$,
and zero duality gap. -/
theorem exists_constrainedSimplex_dual_optimal_eq {E Θ : Type*} {P : Finset E}
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) (u : Θ)
    (hne : (constrainedSimplex P g c h d).Nonempty) :
    ∃ πStar ∈ constrainedSimplex P g c h d,
      ∃ (nu : ℝ) (lamStar : Fin K₁ → ℝ) (rhoStar : Fin K₂ → ℝ),
        (∀ k, rhoStar k ≤ 0) ∧
        (∀ p ∈ P, R p u + ∑ k, lamStar k * g k p + ∑ k, rhoStar k * h k p ≤ -nu) ∧
        -nu = sSup ((fun p ↦ R p u + ∑ k, lamStar k * g k p +
          ∑ k, rhoStar k * h k p) '' (P : Set E)) ∧
        ∑ p ∈ P, πStar p * R p u = constrainedDualObj P R g c h d u lamStar rhoStar := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hne
  have hP : P.Nonempty := hπ₀.1.nonempty
  let A := constrainedLPMatrix P g h
  let b := constrainedLPRhs c d
  let cost := constrainedLPCost P R u K₂
  have hP_feas : ∃ x, LinearProgramming.IsPrimalFeasible A b x := by
    let x₀ : {p : E // p ∈ P} ⊕ Fin K₂ → ℝ :=
      Sum.elim (fun p ↦ π₀ p.1) (fun k ↦ d k - ∑ p ∈ P, h k p * π₀ p)
    refine ⟨x₀, funext fun r ↦ ?_, fun j ↦ ?_⟩
    · rcases r with ⟨⟩ | (k | k)
      · rw [constrainedLP_mulVec_inl]; simp only [x₀, b, constrainedLPRhs, Sum.elim_inl]
        rw [sum_sub_eq_finset]; exact hπ₀.1.2
      · rw [constrainedLP_mulVec_inr_inl]; simp only [x₀, b, constrainedLPRhs, Sum.elim_inl]
        rw [sum_sub_eq_finset P (fun p ↦ g k p * π₀ p)]; exact hπ₀.2.2.1 k
      · rw [constrainedLP_mulVec_inr_inr]
        simp only [x₀, b, constrainedLPRhs, Sum.elim_inl, Sum.elim_inr]
        rw [sum_sub_eq_finset P (fun p ↦ h k p * π₀ p)]; exact add_sub_cancel _ _
    · rcases j with p | k
      · exact hπ₀.1.1 p.1 p.2
      · exact sub_nonneg.mpr (hπ₀.2.2.2 k)
  let M : ℝ := P.sup' hP (fun p ↦ R p u)
  have hP_bdd : BddBelow ((cost ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A b x}) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change -M ≤ cost ⬝ᵥ x; dsimp only [cost]; rw [constrainedLP_cost_dotProduct]
    have hsum1 : ∑ p : {p : E // p ∈ P}, x (.inl p) = 1 := by
      rw [← constrainedLP_mulVec_inl P g h x, hx.mulVec_eq]; rfl
    have hle : ∑ p : {p : E // p ∈ P}, x (.inl p) * R p.1 u ≤ M := by
      calc ∑ p : {p : E // p ∈ P}, x (.inl p) * R p.1 u
          ≤ ∑ p : {p : E // p ∈ P}, x (.inl p) * M := Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q ↦ R q u) p.2) (hx.nonneg (.inl p))
        _ = M := by rw [← Finset.sum_mul, hsum1, one_mul]
    linarith
  obtain ⟨xStar, yStar, hxStar, hyStar, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP_feas hP_bdd
  let πStar : E → ℝ := fun p ↦ if hp : p ∈ P then xStar (.inl ⟨p, hp⟩) else 0
  have hπStar_sub : ∀ p : {p : E // p ∈ P}, πStar p.1 = xStar (.inl p) := fun p ↦ by
    simp [πStar, p.2]
  have hπStar_sum : ∀ f : E → ℝ, ∑ p ∈ P, f p * πStar p =
      ∑ p : {p : E // p ∈ P}, f p.1 * xStar (.inl p) := fun f ↦ by
    rw [← sum_sub_eq_finset P (fun p ↦ f p * πStar p)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hπStar_sub p]
  have hπStar_mem : πStar ∈ constrainedSimplex P g c h d := by
    refine ⟨⟨fun p hp ↦ by simpa [πStar, hp] using hxStar.isPrimalFeasible.nonneg (.inl ⟨p, hp⟩),
      ?_⟩, fun p hp ↦ by simp [πStar, hp], fun k ↦ ?_, fun k ↦ ?_⟩
    · have h1 : ∑ p ∈ P, πStar p = ∑ p : {p : E // p ∈ P}, xStar (.inl p) := by
        rw [← sum_sub_eq_finset P πStar]; exact Finset.sum_congr rfl fun p _ ↦ hπStar_sub p
      rw [h1, ← constrainedLP_mulVec_inl P g h xStar, hxStar.isPrimalFeasible.mulVec_eq]; rfl
    · rw [hπStar_sum (g k), ← constrainedLP_mulVec_inr_inl P g h xStar k,
        hxStar.isPrimalFeasible.mulVec_eq]; rfl
    · have hk : (∑ p ∈ P, h k p * πStar p) + xStar (.inr k) = d k := by
        rw [hπStar_sum (h k), ← constrainedLP_mulVec_inr_inr P g h xStar k,
          hxStar.isPrimalFeasible.mulVec_eq]; rfl
      linarith [hxStar.isPrimalFeasible.nonneg (.inr k)]
  let nu : ℝ := yStar (.inl ())
  let lamStar : Fin K₁ → ℝ := fun k ↦ yStar (.inr (.inl k))
  let rhoStar : Fin K₂ → ℝ := fun k ↦ yStar (.inr (.inr k))
  have hrho_nonpos : ∀ k, rhoStar k ≤ 0 := fun k ↦ by
    have hk := hyStar.isDualFeasible.le (.inr k); rw [constrainedLP_transpose_mulVec_inr] at hk
    simpa [rhoStar, cost, constrainedLPCost] using hk
  have hdual_le : ∀ p ∈ P, R p u + ∑ k, lamStar k * g k p + ∑ k, rhoStar k * h k p ≤ -nu := by
    intro p hp
    have hp' := hyStar.isDualFeasible.le (.inl ⟨p, hp⟩)
    rw [constrainedLP_transpose_mulVec_inl] at hp'
    have h1 : nu + (∑ k, lamStar k * g k p) + ∑ k, rhoStar k * h k p ≤ -R p u := by
      have hc1 : ∑ k : Fin K₁, g k p * lamStar k = ∑ k : Fin K₁, lamStar k * g k p :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hc2 : ∑ k : Fin K₂, h k p * rhoStar k = ∑ k : Fin K₂, rhoStar k * h k p :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      simpa [nu, lamStar, rhoStar, cost, constrainedLPCost, hc1, hc2] using hp'
    linarith
  have hprimal_val : cost ⬝ᵥ xStar = - ∑ p ∈ P, πStar p * R p u := by
    rw [constrainedLP_cost_dotProduct]; congr 1
    rw [← sum_sub_eq_finset P (fun p ↦ πStar p * R p u)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hπStar_sub p]
  have hdual_val : b ⬝ᵥ yStar = nu + ∑ k, lamStar k * c k + ∑ k, rhoStar k * d k := by
    rw [constrainedLP_rhs_dotProduct]
  have hS_le : sSup ((fun p ↦ R p u + ∑ k, lamStar k * g k p +
      ∑ k, rhoStar k * h k p) '' (P : Set E)) ≤ -nu :=
    csSup_le ((Finset.coe_nonempty.mpr hP).image _) fun _ ⟨p, hp, h⟩ ↦ h ▸ hdual_le p hp
  have hweak := sum_mul_le_constrainedDualObj (R := R) (u := u) hπStar_mem lamStar hrho_nonpos
  have hobj_le : constrainedDualObj P R g c h d u lamStar rhoStar ≤ ∑ p ∈ P, πStar p * R p u := by
    rw [constrainedDualObj_def]; linarith
  have hEq := le_antisymm hweak hobj_le
  have hnu_eq : -nu = sSup ((fun p ↦ R p u + ∑ k, lamStar k * g k p +
      ∑ k, rhoStar k * h k p) '' (P : Set E)) := by rw [constrainedDualObj_def] at hEq; linarith
  exact ⟨πStar, hπStar_mem, nu, lamStar, rhoStar, hrho_nonpos, hdual_le, hnu_eq, hEq⟩

/-- **Inner LP strong duality (`eq:min_lambda_max_pb`)**: for fixed `u`, whenever
$\tilde{\Delta}_P$ is nonempty,
$\sup_{\pi \in \tilde{\Delta}_P} \sum_{p \in P} \pi_p R(p, u) =
\inf_{\lambda \in \mathbb{R}^{K_1},\, \rho \le 0} \mathrm{constrainedDualObj}(u, \lambda, \rho)$. -/
theorem sSup_constrainedSimplex_eq_sInf_dualObj {E Θ : Type*} {P : Finset E}
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) (u : Θ)
    (hne : (constrainedSimplex P g c h d).Nonempty) :
    sSup ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) '' constrainedSimplex P g c h d) =
      sInf {z | ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
        (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho} := by
  obtain ⟨πStar, hπStar, _, lamStar, rhoStar, hrhoStar, _, _, hEq⟩ :=
    exists_constrainedSimplex_dual_optimal_eq R g c h d u hne
  have hP_greatest : IsGreatest
      ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) '' constrainedSimplex P g c h d)
      (∑ p ∈ P, πStar p * R p u) := by
    refine ⟨⟨πStar, hπStar, rfl⟩, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact (sum_mul_le_constrainedDualObj hπ lamStar hrhoStar).trans_eq hEq.symm
  have hD_least : IsLeast
      {z | ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
        (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho}
      (constrainedDualObj P R g c h d u lamStar rhoStar) := by
    refine ⟨⟨lamStar, rhoStar, hrhoStar, rfl⟩, ?_⟩
    rintro _ ⟨lam, rho, hrho, rfl⟩
    exact hEq.symm.trans_le (sum_mul_le_constrainedDualObj hπStar lam hrho)
  rw [hP_greatest.csSup_eq, hD_least.csInf_eq, hEq]

/-- Primal attainment for the inner maximization over $\tilde{\Delta}_P$ at fixed `u`. -/
theorem exists_isGreatest_constrainedSimplex {E Θ : Type*} {P : Finset E}
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) (u : Θ)
    (hne : (constrainedSimplex P g c h d).Nonempty) :
    ∃ πStar ∈ constrainedSimplex P g c h d,
      IsGreatest ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) '' constrainedSimplex P g c h d)
        (∑ p ∈ P, πStar p * R p u) := by
  obtain ⟨πStar, hπStar, _, lamStar, rhoStar, hrhoStar, _, _, hEq⟩ :=
    exists_constrainedSimplex_dual_optimal_eq R g c h d u hne
  refine ⟨πStar, hπStar, ⟨πStar, hπStar, rfl⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact (sum_mul_le_constrainedDualObj hπ lamStar hrhoStar).trans_eq hEq.symm

/-- Dual attainment for the inner minimization of `constrainedDualObj` over $(\lambda, \rho \le 0)$
at fixed `u`. -/
theorem exists_isLeast_constrainedDualObj {E Θ : Type*} {P : Finset E}
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (c : Fin K₁ → ℝ)
    (h : Fin K₂ → E → ℝ) (d : Fin K₂ → ℝ) (u : Θ)
    (hne : (constrainedSimplex P g c h d).Nonempty) :
    ∃ (lamStar : Fin K₁ → ℝ) (rhoStar : Fin K₂ → ℝ), (∀ k, rhoStar k ≤ 0) ∧
      IsLeast {z | ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
        (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho}
        (constrainedDualObj P R g c h d u lamStar rhoStar) := by
  obtain ⟨πStar, hπStar, _, lamStar, rhoStar, hrhoStar, _, _, hEq⟩ :=
    exists_constrainedSimplex_dual_optimal_eq R g c h d u hne
  refine ⟨lamStar, rhoStar, hrhoStar, ⟨lamStar, rhoStar, hrhoStar, rfl⟩, ?_⟩
  rintro _ ⟨lam, rho, hrho, rfl⟩
  exact hEq.symm.trans_le (sum_mul_le_constrainedDualObj hπStar lam hrho)

end InnerLPDuality

/-! ### Section 4: Full epigraph reformulation -/

section EpigraphReformulation

/-- Feasibility predicate for the constrained RRPO epigraph convex program: `u ∈ U`,
$\rho_k \le 0$ for all $k$, and $R(p, u) + \sum_k \lambda_k g_k(p) + \sum_k \rho_k h_k(p) \le t$
for all $p \in P$. -/
@[expose]
def IsConstrainedEpigraphFeasible {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ) : Prop :=
  u ∈ U ∧ (∀ k, rho k ≤ 0) ∧
    ∀ p ∈ P, R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p ≤ t

/-- Definitional expansion of `IsConstrainedEpigraphFeasible`. -/
lemma isConstrainedEpigraphFeasible_def {E Θ : Type*} (P : Finset E) (U : Set Θ)
    (R : E → Θ → ℝ) {K₁ K₂ : ℕ} (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ)
    (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ) :
    IsConstrainedEpigraphFeasible P U R g h u lam rho t =
      (u ∈ U ∧ (∀ k, rho k ≤ 0) ∧
        ∀ p ∈ P, R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p ≤ t) :=
  rfl

/-- Unfolding equivalence characterizing `IsConstrainedEpigraphFeasible`. -/
@[simp, grind =]
lemma isConstrainedEpigraphFeasible_iff {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} {K₁ K₂ : ℕ} {g : Fin K₁ → E → ℝ} {h : Fin K₂ → E → ℝ}
    {u : Θ} {lam : Fin K₁ → ℝ} {rho : Fin K₂ → ℝ} {t : ℝ} :
    IsConstrainedEpigraphFeasible P U R g h u lam rho t ↔
      u ∈ U ∧ (∀ k, rho k ≤ 0) ∧
        ∀ p ∈ P, R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p ≤ t :=
  Iff.rfl

/-- When `U` is convex and each revenue slice `R p` is convex on `U`, the epigraph feasible set
over `(u, λ, ρ, t)` is convex. -/
theorem convex_isConstrainedEpigraphFeasible {E Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    {P : Finset E} {U : Set Θ} (hU : Convex ℝ U) {R : E → Θ → ℝ}
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) {K₁ K₂ : ℕ}
    (g : Fin K₁ → E → ℝ) (h : Fin K₂ → E → ℝ) :
    Convex ℝ {x : Θ × (Fin K₁ → ℝ) × (Fin K₂ → ℝ) × ℝ |
      IsConstrainedEpigraphFeasible P U R g h x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  rintro ⟨u₁, lam₁, rho₁, t₁⟩ ⟨hu₁, hrho₁, hepi₁⟩
    ⟨u₂, lam₂, rho₂, t₂⟩ ⟨hu₂, hrho₂, hepi₂⟩ a b ha hb hab
  change IsConstrainedEpigraphFeasible P U R g h (a • u₁ + b • u₂) (a • lam₁ + b • lam₂)
    (a • rho₁ + b • rho₂) (a * t₁ + b * t₂)
  refine ⟨hU hu₁ hu₂ ha hb hab, fun k ↦ ?_, fun p hp ↦ ?_⟩
  · change a * rho₁ k + b * rho₂ k ≤ 0
    nlinarith [hrho₁ k, hrho₂ k]
  · have hRp : R p (a • u₁ + b • u₂) ≤ a * R p u₁ + b * R p u₂ :=
      (hconv p hp).2 hu₁ hu₂ ha hb hab
    have hlam : ∑ k, (a • lam₁ + b • lam₂) k * g k p =
        a * (∑ k, lam₁ k * g k p) + b * (∑ k, lam₂ k * g k p) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrho : ∑ k, (a • rho₁ + b • rho₂) k * h k p =
        a * (∑ k, rho₁ k * h k p) + b * (∑ k, rho₂ k * h k p) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlam, hrho]
    nlinarith [hepi₁ p hp, hepi₂ p hp]

/-- Unconditional equivalence between $\inf_{u \in U} \sup_{\pi \in \tilde{\Delta}_P} \sum \pi_p
R(p, u)$ and the joint infimum of `constrainedDualObj` over $u \in U$, $\lambda$, and $\rho \le 0$,
valid even without lower boundedness on `U`. -/
theorem iInf_sSup_constrainedSimplex_eq_dual {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} {K₁ K₂ : ℕ} {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ}
    {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) :
    sInf ((fun u ↦ sSup ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) ''
        constrainedSimplex P g c h d)) '' U) =
      sInf {z | ∃ u ∈ U, ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
        (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho} := by
  let S₁ : Set ℝ := (fun u ↦ sSup ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) ''
    constrainedSimplex P g c h d)) '' U
  let S₂ : Set ℝ := {z | ∃ u ∈ U, ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
    (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho}
  have hS₁_sub : S₁ ⊆ S₂ := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨lamStar, rhoStar, hrhoStar, hleast⟩ :=
      exists_isLeast_constrainedDualObj R g c h d u hne
    refine ⟨u, hu, lamStar, rhoStar, hrhoStar, ?_⟩
    dsimp only
    rw [sSup_constrainedSimplex_eq_sInf_dualObj R g c h d u hne, hleast.csInf_eq]
  have hlower : ∀ z ∈ S₂, ∃ y ∈ S₁, y ≤ z := by
    rintro _ ⟨u, hu, lam, rho, hrho, rfl⟩
    refine ⟨sSup ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) ''
      constrainedSimplex P g c h d), ⟨u, hu, rfl⟩, ?_⟩
    obtain ⟨_, _, _, hleast⟩ := exists_isLeast_constrainedDualObj R g c h d u hne
    rw [sSup_constrainedSimplex_eq_sInf_dualObj R g c h d u hne, hleast.csInf_eq]
    exact hleast.2 ⟨lam, rho, hrho, rfl⟩
  by_cases hbdd : BddBelow S₁
  · have hbdd₂ : BddBelow S₂ := by
      obtain ⟨b, hb⟩ := hbdd
      refine ⟨b, fun z hz ↦ ?_⟩
      obtain ⟨y, hy, hyz⟩ := hlower z hz
      exact (hb hy).trans hyz
    refine le_antisymm ?_ (csInf_le_csInf hbdd₂ (hU.image _) hS₁_sub)
    refine le_csInf (Set.Nonempty.mono hS₁_sub (hU.image _)) fun z hz ↦ ?_
    obtain ⟨y, hy, hyz⟩ := hlower z hz
    exact (csInf_le hbdd hy).trans hyz
  · have hnbdd₂ : ¬ BddBelow S₂ := fun hb ↦ hbdd (hb.mono hS₁_sub)
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnbdd₂]

/-- Unconditional equivalence between $\inf_{u \in U} \sup_{\pi \in \tilde{\Delta}_P} \sum \pi_p
R(p, u)$ and the epigraph minimization over $(u, \lambda, \rho, t)$. -/
theorem iInf_sSup_constrainedSimplex_eq_epigraph {E Θ : Type*} {P : Finset E} {U : Set Θ}
    {R : E → Θ → ℝ} {K₁ K₂ : ℕ} {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ}
    {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) :
    sInf ((fun u ↦ sSup ((fun π : E → ℝ ↦ ∑ p ∈ P, π p * R p u) ''
        constrainedSimplex P g c h d)) '' U) =
      sInf {z | ∃ (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ),
        IsConstrainedEpigraphFeasible P U R g h u lam rho t ∧
        z = t - ∑ k, lam k * c k - ∑ k, rho k * d k} := by
  rw [iInf_sSup_constrainedSimplex_eq_dual hne hU]
  obtain ⟨π₀, hπ₀⟩ := hne
  have hP : P.Nonempty := hπ₀.1.nonempty
  let S₂ : Set ℝ := {z | ∃ u ∈ U, ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
    (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho}
  let S₃ : Set ℝ := {z | ∃ (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ),
    IsConstrainedEpigraphFeasible P U R g h u lam rho t ∧
    z = t - ∑ k, lam k * c k - ∑ k, rho k * d k}
  have hS₂_sub : S₂ ⊆ S₃ := by
    rintro _ ⟨u, hu, lam, rho, hrho, rfl⟩
    let F : E → ℝ := fun p ↦ R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p
    refine ⟨u, lam, rho, P.sup' hP F, ⟨hu, hrho, fun p hp ↦ Finset.le_sup' F hp⟩, ?_⟩
    exact constrainedDualObj_eq_sup' hP R g c h d u lam rho
  have hlower : ∀ z ∈ S₃, ∃ y ∈ S₂, y ≤ z := by
    rintro _ ⟨u, lam, rho, t, ⟨hu, hrho, hle⟩, rfl⟩
    refine ⟨constrainedDualObj P R g c h d u lam rho, ⟨u, hu, lam, rho, hrho, rfl⟩, ?_⟩
    rw [constrainedDualObj_eq_sup' hP]
    have hsup : P.sup' hP (fun p ↦ R p u + ∑ k, lam k * g k p + ∑ k, rho k * h k p) ≤ t :=
      Finset.sup'_le hP _ hle
    linarith
  obtain ⟨u₀, hu₀⟩ := hU
  have hS₂_ne : S₂.Nonempty :=
    ⟨constrainedDualObj P R g c h d u₀ 0 0, u₀, hu₀, 0, 0, fun _ ↦ le_rfl, rfl⟩
  by_cases hbdd : BddBelow S₂
  · have hbdd₃ : BddBelow S₃ := by
      obtain ⟨b, hb⟩ := hbdd
      refine ⟨b, fun z hz ↦ ?_⟩
      obtain ⟨y, hy, hyz⟩ := hlower z hz
      exact (hb hy).trans hyz
    refine le_antisymm ?_ (csInf_le_csInf hbdd₃ hS₂_ne hS₂_sub)
    refine le_csInf (hS₂_ne.mono hS₂_sub) fun z hz ↦ ?_
    obtain ⟨y, hy, hyz⟩ := hlower z hz
    exact (csInf_le hbdd hy).trans hyz
  · have hnbdd₃ : ¬ BddBelow S₃ := fun hb ↦ hbdd (hb.mono hS₂_sub)
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hnbdd₃]

/-- **Joint dual reformulation of `RRPO-C`**: under the Sion minimax hypotheses and slice lower
boundedness, `rrpoConstrainedValue` equals the joint infimum of `constrainedDualObj` over
$u \in U$, $\lambda \in \mathbb{R}^{K_1}$, and $\rho \le 0$. -/
theorem rrpoConstrainedValue_eq_dual_iInf {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf {z | ∃ u ∈ U, ∃ (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ),
        (∀ k, rho k ≤ 0) ∧ z = constrainedDualObj P R g c h d u lam rho} :=
  (rrpoConstrainedValue_eq_inf_sup_of_convexOn hne hU hcont hbdd hconv).trans
    (iInf_sSup_constrainedSimplex_eq_dual hne hU)

/-- **Full epigraph reformulation of `RRPO-C` (`guan_misic_RRPO_2025Feb.tex` lines 2316–2326)**:
under the Sion minimax hypotheses and slice lower boundedness, `rrpoConstrainedValue` equals the
optimal value of the joint epigraph convex program. -/
theorem rrpoConstrainedValue_eq_epigraph {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf {z | ∃ (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ),
        IsConstrainedEpigraphFeasible P U R g h u lam rho t ∧
        z = t - ∑ k, lam k * c k - ∑ k, rho k * d k} :=
  (rrpoConstrainedValue_eq_inf_sup_of_convexOn hne hU hcont hbdd hconv).trans
    (iInf_sSup_constrainedSimplex_eq_epigraph hne hU)

/-- Compact-`U` specialization of `rrpoConstrainedValue_eq_epigraph`. -/
theorem rrpoConstrainedValue_eq_epigraph_of_isCompact {E Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) (hUc : IsCompact U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U) (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf {z | ∃ (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ),
        IsConstrainedEpigraphFeasible P U R g h u lam rho t ∧
        z = t - ∑ k, lam k * c k - ∑ k, rho k * d k} :=
  (rrpoConstrainedValue_eq_inf_sup_of_convexOn_isCompact hne hU hUc hcont hconv).trans
    (iInf_sSup_constrainedSimplex_eq_epigraph hne hU)

/-- Finite-dimensional globally-convex specialization of `rrpoConstrainedValue_eq_epigraph`. -/
theorem rrpoConstrainedValue_eq_epigraph_of_convexOn_univ {E Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) (hU_conv : Convex ℝ U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf {z | ∃ (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ),
        IsConstrainedEpigraphFeasible P U R g h u lam rho t ∧
        z = t - ∑ k, lam k * c k - ∑ k, rho k * d k} :=
  (rrpoConstrainedValue_eq_inf_sup_of_convexOn_univ hne hU hU_conv hbdd hconv).trans
    (iInf_sSup_constrainedSimplex_eq_epigraph hne hU)

/-- Compact-`U`, finite-dimensional globally-convex specialization of
`rrpoConstrainedValue_eq_epigraph`. -/
theorem rrpoConstrainedValue_eq_epigraph_of_convexOn_univ_isCompact {E Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset E} {U : Set Θ} {R : E → Θ → ℝ} {K₁ K₂ : ℕ}
    {g : Fin K₁ → E → ℝ} {c : Fin K₁ → ℝ} {h : Fin K₂ → E → ℝ} {d : Fin K₂ → ℝ}
    (hne : (constrainedSimplex P g c h d).Nonempty) (hU : U.Nonempty) (hUc : IsCompact U)
    (hU_conv : Convex ℝ U) (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    rrpoConstrainedValue P U R g c h d =
      sInf {z | ∃ (u : Θ) (lam : Fin K₁ → ℝ) (rho : Fin K₂ → ℝ) (t : ℝ),
        IsConstrainedEpigraphFeasible P U R g h u lam rho t ∧
        z = t - ∑ k, lam k * c k - ∑ k, rho k * d k} :=
  (rrpoConstrainedValue_eq_inf_sup_of_convexOn_univ_isCompact hne hU hUc hU_conv hconv).trans
    (iInf_sSup_constrainedSimplex_eq_epigraph hne hU)

end EpigraphReformulation

/-! ### Section 5: First and second moment specialization and 2-product witness -/

section MomentConstraints

/-- First-moment coordinate function $g_i(\mathbf{p}) = p_i$ (`eq:moment_first`). -/
@[expose]
def firstMomentFn {I : ℕ} (i : Fin I) (p : Fin I → ℝ) : ℝ :=
  p i

/-- Definitional expansion of `firstMomentFn`. -/
lemma firstMomentFn_def {I : ℕ} (i : Fin I) (p : Fin I → ℝ) :
    firstMomentFn i p = p i := rfl

@[simp]
lemma firstMomentFn_apply {I : ℕ} (i : Fin I) (p : Fin I → ℝ) :
    firstMomentFn i p = p i := rfl

/-- Second-moment coordinate function $h_i(\mathbf{p}) = p_i^2$ (`eq:moment_second`). -/
@[expose]
def secondMomentFn {I : ℕ} (i : Fin I) (p : Fin I → ℝ) : ℝ :=
  (p i) ^ 2

/-- Definitional expansion of `secondMomentFn`. -/
lemma secondMomentFn_def {I : ℕ} (i : Fin I) (p : Fin I → ℝ) :
    secondMomentFn i p = (p i) ^ 2 := rfl

@[simp]
lemma secondMomentFn_apply {I : ℕ} (i : Fin I) (p : Fin I → ℝ) :
    secondMomentFn i p = (p i) ^ 2 := rfl

/-- Variance identity $\mathbb{E}_\pi[(p_i - \mu_i)^2] = \mathbb{E}_\pi[p_i^2] - \mu_i^2$
whenever $\pi$ is a simplex weight on `P` with mean $\mathbb{E}_\pi[p_i] = \mu_i$. -/
theorem sum_sq_sub_eq_secondMoment_sub_sq {I : ℕ} {P : Finset (Fin I → ℝ)} {π : (Fin I → ℝ) → ℝ}
    (hπ : P.IsSimplexWeightOn π) {μ : Fin I → ℝ} {i : Fin I}
    (hmean : ∑ p ∈ P, firstMomentFn i p * π p = μ i) :
    ∑ p ∈ P, (p i - μ i) ^ 2 * π p = ∑ p ∈ P, secondMomentFn i p * π p - (μ i) ^ 2 := by
  have hexp : ∀ p ∈ P, (p i - μ i) ^ 2 * π p =
      secondMomentFn i p * π p - 2 * μ i * (firstMomentFn i p * π p) + (μ i) ^ 2 * π p :=
    fun p _ ↦ by simp only [firstMomentFn_apply, secondMomentFn_apply]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hmean, hπ.2]
  ring

/-- Equivalence between the second-moment bound $\mathbb{E}_\pi[p_i^2] \le \mu_i^2 + \sigma_i^2$
(`eq:moment_second`) and the variance bound $\mathbb{E}_\pi[(p_i - \mu_i)^2] \le \sigma_i^2$. -/
theorem moment_second_le_iff_variance_le {I : ℕ} {P : Finset (Fin I → ℝ)} {π : (Fin I → ℝ) → ℝ}
    (hπ : P.IsSimplexWeightOn π) {μ σ : Fin I → ℝ} {i : Fin I}
    (hmean : ∑ p ∈ P, firstMomentFn i p * π p = μ i) :
    ∑ p ∈ P, secondMomentFn i p * π p ≤ (μ i) ^ 2 + (σ i) ^ 2 ↔
      ∑ p ∈ P, (p i - μ i) ^ 2 * π p ≤ (σ i) ^ 2 := by
  rw [sum_sq_sub_eq_secondMoment_sub_sq hπ hmean]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When the target mean vector `μ` belongs to `P`, the Dirac weight at `μ` lies in the
first-and-second-moment constrained simplex for any standard deviation vector `σ`. -/
theorem diracWeight_mem_momentConstrainedSimplex {I : ℕ} {P : Finset (Fin I → ℝ)}
    {μ : Fin I → ℝ} (hμ : μ ∈ P) (σ : Fin I → ℝ) :
    (fun p : Fin I → ℝ ↦ @ite ℝ (p = μ) (Classical.propDecidable _) 1 0) ∈
      constrainedSimplex P firstMomentFn μ secondMomentFn (fun i ↦ (μ i) ^ 2 + (σ i) ^ 2) := by
  classical
  refine ⟨⟨fun p _ ↦ by dsimp only; by_cases h : p = μ <;> simp [h], ?_⟩,
    fun p hp ↦ by simp [show p ≠ μ from fun h ↦ hp (h ▸ hμ)], fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Finset.sum_eq_single μ] <;>
      [simp; (intro p _ hp; simp [hp]); (intro habs; exact False.elim (habs hμ))]
  · rw [Finset.sum_eq_single μ] <;>
      [simp; (intro p _ hp; simp [hp]); (intro habs; exact False.elim (habs hμ))]
  · rw [Finset.sum_eq_single μ] <;>
      [simp [sq_nonneg (σ i)]; (intro p _ hp; simp [hp]); (intro habs; exact False.elim (habs hμ))]

/-- Feasibility of the first- and second-moment constrained simplex whenever `μ ∈ P`
(`guan_misic_RRPO_2025Feb.tex` line 2353). -/
theorem nonempty_momentConstrainedSimplex_of_mem {I : ℕ} {P : Finset (Fin I → ℝ)}
    {μ : Fin I → ℝ} (hμ : μ ∈ P) (σ : Fin I → ℝ) :
    (constrainedSimplex P firstMomentFn μ secondMomentFn
      (fun i ↦ (μ i) ^ 2 + (σ i) ^ 2)).Nonempty :=
  ⟨_, diracWeight_mem_momentConstrainedSimplex hμ σ⟩

/-- Feasibility of the first- and second-moment constrained simplex on a Cartesian price grid
`cartesianPriceSet Pgrid` when `μ i ∈ Pgrid i` for every product `i` (matching
`subsec:constrained_results`, line 2346 and line 2353). -/
theorem nonempty_momentConstrainedSimplex_of_cartesian {I : ℕ} {Pgrid : Fin I → Finset ℝ}
    {μ : Fin I → ℝ} (hμ : ∀ i, μ i ∈ Pgrid i) (σ : Fin I → ℝ) :
    (constrainedSimplex (cartesianPriceSet Pgrid) firstMomentFn μ secondMomentFn
      (fun i ↦ (μ i) ^ 2 + (σ i) ^ 2)).Nonempty :=
  nonempty_momentConstrainedSimplex_of_mem (mem_cartesianPriceSet_iff.mpr hμ) σ

/-- **Moment-constrained epigraph reformulation (`eq:moment_first`, `eq:moment_second`)**:
when `μ ∈ P`, `U` is nonempty, and each slice `R p` is continuous, convex, and bounded below on
`U`, `rrpoConstrainedValue` with first-moment equality `μ` and second-moment bound `μ^2 + σ^2`
equals its convex epigraph reformulation. -/
theorem rrpoConstrainedValue_moment_eq_epigraph {I : ℕ} {Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset (Fin I → ℝ)} {U : Set Θ} {R : (Fin I → ℝ) → Θ → ℝ}
    {μ : Fin I → ℝ} (hμ : μ ∈ P) (σ : Fin I → ℝ) (hU : U.Nonempty)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ R p u) '' U))
    (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R firstMomentFn μ secondMomentFn
        (fun i ↦ (μ i) ^ 2 + (σ i) ^ 2) =
      sInf {z | ∃ (u : Θ) (lam rho : Fin I → ℝ) (t : ℝ),
        u ∈ U ∧ (∀ i, rho i ≤ 0) ∧
        (∀ p ∈ P, R p u + (∑ i, lam i * p i) + ∑ i, rho i * (p i) ^ 2 ≤ t) ∧
        z = t - (∑ i, lam i * μ i) - ∑ i, rho i * ((μ i) ^ 2 + (σ i) ^ 2)} := by
  rw [rrpoConstrainedValue_eq_epigraph (nonempty_momentConstrainedSimplex_of_mem hμ σ)
    hU hcont hbdd hconv]
  simp only [isConstrainedEpigraphFeasible_iff, firstMomentFn_apply, secondMomentFn_apply,
    and_assoc]

/-- Compact-`U` specialization of `rrpoConstrainedValue_moment_eq_epigraph`. -/
theorem rrpoConstrainedValue_moment_eq_epigraph_of_isCompact {I : ℕ} {Θ : Type*}
    [TopologicalSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [IsTopologicalAddGroup Θ]
    [ContinuousSMul ℝ Θ] {P : Finset (Fin I → ℝ)} {U : Set Θ} {R : (Fin I → ℝ) → Θ → ℝ}
    {μ : Fin I → ℝ} (hμ : μ ∈ P) (σ : Fin I → ℝ) (hU : U.Nonempty) (hUc : IsCompact U)
    (hcont : ∀ p ∈ P, ContinuousOn (R p) U) (hconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    rrpoConstrainedValue P U R firstMomentFn μ secondMomentFn
        (fun i ↦ (μ i) ^ 2 + (σ i) ^ 2) =
      sInf {z | ∃ (u : Θ) (lam rho : Fin I → ℝ) (t : ℝ),
        u ∈ U ∧ (∀ i, rho i ≤ 0) ∧
        (∀ p ∈ P, R p u + (∑ i, lam i * p i) + ∑ i, rho i * (p i) ^ 2 ≤ t) ∧
        z = t - (∑ i, lam i * μ i) - ∑ i, rho i * ((μ i) ^ 2 + (σ i) ^ 2)} := by
  rw [rrpoConstrainedValue_eq_epigraph_of_isCompact (nonempty_momentConstrainedSimplex_of_mem hμ σ)
    hU hUc hcont hconv]
  simp only [isConstrainedEpigraphFeasible_iff, firstMomentFn_apply, secondMomentFn_apply,
    and_assoc]

/-- Compact-`U`, finite-dimensional globally-convex specialization of
`rrpoConstrainedValue_moment_eq_epigraph`. -/
theorem rrpoConstrainedValue_moment_eq_epigraph_of_convexOn_univ_isCompact {I : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {P : Finset (Fin I → ℝ)} {U : Set Θ} {R : (Fin I → ℝ) → Θ → ℝ}
    {μ : Fin I → ℝ} (hμ : μ ∈ P) (σ : Fin I → ℝ) (hU : U.Nonempty) (hUc : IsCompact U)
    (hU_conv : Convex ℝ U) (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (R p)) :
    rrpoConstrainedValue P U R firstMomentFn μ secondMomentFn
        (fun i ↦ (μ i) ^ 2 + (σ i) ^ 2) =
      sInf {z | ∃ (u : Θ) (lam rho : Fin I → ℝ) (t : ℝ),
        u ∈ U ∧ (∀ i, rho i ≤ 0) ∧
        (∀ p ∈ P, R p u + (∑ i, lam i * p i) + ∑ i, rho i * (p i) ^ 2 ≤ t) ∧
        z = t - (∑ i, lam i * μ i) - ∑ i, rho i * ((μ i) ^ 2 + (σ i) ^ 2)} := by
  rw [rrpoConstrainedValue_eq_epigraph_of_convexOn_univ_isCompact
    (nonempty_momentConstrainedSimplex_of_mem hμ σ) hU hUc hU_conv hconv]
  simp only [isConstrainedEpigraphFeasible_iff, firstMomentFn_apply, secondMomentFn_apply,
    and_assoc]

/-- **Concrete two-product moment-constrained witness**: on `P = {![1, 1], ![2, 2], ![3, 3]}` and
`U = [0, 1]` with linear-demand revenue `linearRevenue (uParam u) p` (strictly positive demand at
all `(p, u) ∈ P × U`), target mean `μ = ![2, 2] ∈ P`, and standard deviation `σ = ![1 / 2, 1 / 2]`:
1. The constrained simplex is nonempty and strictly contained in the unconstrained simplex (the
   mean-preserving distribution `(1/2, 0, 1/2)` violates the second-moment bound).
2. Both `rrpoConstrainedValue = 193 / 4` and the epigraph dual optimum at `u* = 1`,
   `λ* = ![-11, -11]`, `ρ* = ![-1 / 2, -1 / 2]`, `t* = 0` equal `193 / 4`.
3. Constrained randomization strictly improves on deterministic pricing at `μ` (`48 < 193 / 4`)
   while strictly trading off worst-case revenue relative to unconstrained RRPO (`193 / 4 < 75`). -/
theorem constrainedPricing_two_product_witness :
    let p₁ : Fin 2 → ℝ := ![1, 1]
    let p₂ : Fin 2 → ℝ := ![2, 2]
    let p₃ : Fin 2 → ℝ := ![3, 3]
    let P : Finset (Fin 2 → ℝ) := {p₁, p₂, p₃}
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    let uParam : ℝ → DemandParams 2 := fun u ↦
      ⟨fun _ ↦ 10 + u, fun _ ↦ 1 + u / 2, fun i j ↦ if i = j then 0 else 2⟩
    let R : (Fin 2 → ℝ) → ℝ → ℝ := fun p u ↦ linearRevenue (uParam u) p
    let μ : Fin 2 → ℝ := ![2, 2]
    let σ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let d : Fin 2 → ℝ := fun i ↦ (μ i) ^ 2 + (σ i) ^ 2
    let πUnc : (Fin 2 → ℝ) → ℝ := fun p ↦ if p = p₁ then 1 / 2 else if p = p₃ then 1 / 2 else 0
    P.card = 3 ∧ μ ∈ P ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < linearDemand (uParam u) p i) ∧
      (constrainedSimplex P firstMomentFn μ secondMomentFn d).Nonempty ∧
      P.IsSimplexWeightOn πUnc ∧
      πUnc ∉ constrainedSimplex P firstMomentFn μ secondMomentFn d ∧
      sInf ((fun u ↦ R μ u) '' U) = 48 ∧
      rrpoConstrainedValue P U R firstMomentFn μ secondMomentFn d = 193 / 4 ∧
      rrpoDiscreteValue P U R = 75 ∧
      IsConstrainedEpigraphFeasible P U R firstMomentFn secondMomentFn
        (1 : ℝ) ![-11, -11] ![-1 / 2, -1 / 2] 0 ∧
      (0 : ℝ) - (∑ i : Fin 2, (![-11, -11] : Fin 2 → ℝ) i * μ i) -
        (∑ i : Fin 2, (![-1 / 2, -1 / 2] : Fin 2 → ℝ) i * d i) = 193 / 4 := by
  classical
  intro p₁ p₂ p₃ P U uParam R μ σ d πUnc
  have h12 : p₁ ≠ p₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₂] at h0
  have h13 : p₁ ≠ p₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₁, p₃] at h0
  have h23 : p₂ ≠ p₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₂, p₃] at h0
  have hp1_not : p₁ ∉ ({p₂, p₃} : Finset (Fin 2 → ℝ)) := by simp [h12, h13]
  have hp2_not : p₂ ∉ ({p₃} : Finset (Fin 2 → ℝ)) := by simp [h23]
  have hsumP : ∀ f : (Fin 2 → ℝ) → ℝ, ∑ p ∈ P, f p = f p₁ + f p₂ + f p₃ := fun f ↦ by
    simp only [P, Finset.sum_insert hp1_not, Finset.sum_insert hp2_not, Finset.sum_singleton]
    ring
  have hcard : P.card = 3 := by
    simp [P, Finset.card_insert_of_notMem hp1_not, Finset.card_insert_of_notMem hp2_not]
  have hμ_eq : μ = p₂ := rfl
  have hμP : μ ∈ P := by simp [P, hμ_eq]
  have hp1_c : ∀ i : Fin 2, p₁ i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hp2_c : ∀ i : Fin 2, p₂ i = 2 := fun i ↦ by fin_cases i <;> rfl
  have hp3_c : ∀ i : Fin 2, p₃ i = 3 := fun i ↦ by fin_cases i <;> rfl
  have hdem_const : ∀ (p : Fin 2 → ℝ) (x : ℝ), (∀ i, p i = x) → ∀ (u : ℝ) (i : Fin 2),
      linearDemand (uParam u) p i = 10 + u + (1 - u / 2) * x := fun p x hp u i ↦ by
    fin_cases i
    · have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      simp [linearDemand_def, uParam, h0, hp 0, hp 1]; ring
    · have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      simp [linearDemand_def, uParam, h1, hp 0, hp 1]; ring
  have hR_const : ∀ (p : Fin 2 → ℝ) (x : ℝ), (∀ i, p i = x) → ∀ u : ℝ,
      R p u = 20 * x + 2 * u * x + (2 - u) * x ^ 2 := fun p x hp u ↦ by
    simp only [R, linearRevenue_def, revenue_def, Fin.sum_univ_two,
      hdem_const p x hp u 0, hdem_const p x hp u 1, hp 0, hp 1]; ring
  have hRp1 : ∀ u : ℝ, R p₁ u = 22 + u := fun u ↦ by rw [hR_const p₁ 1 hp1_c u]; ring
  have hRp2 : ∀ u : ℝ, R p₂ u = 48 := fun u ↦ by rw [hR_const p₂ 2 hp2_c u]; ring
  have hRp3 : ∀ u : ℝ, R p₃ u = 78 - 3 * u := fun u ↦ by rw [hR_const p₃ 3 hp3_c u]; ring
  have hdem_pos : ∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < linearDemand (uParam u) p i := by
    intro p hp u hu i
    simp only [U, Set.mem_Icc] at hu; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hdem_const p₁ 1 hp1_c u i]; linarith
    · rw [hdem_const p₂ 2 hp2_c u i]; linarith
    · rw [hdem_const p₃ 3 hp3_c u i]; linarith
  have hne : (constrainedSimplex P firstMomentFn μ secondMomentFn d).Nonempty :=
    nonempty_momentConstrainedSimplex_of_mem hμP σ
  have hπUnc_simplex : P.IsSimplexWeightOn πUnc := by
    refine ⟨fun p _ ↦ by dsimp [πUnc]; split_ifs <;> norm_num, ?_⟩
    rw [hsumP]; simp [πUnc, h12.symm, h23]; norm_num
  have hπUnc_not_mem : πUnc ∉ constrainedSimplex P firstMomentFn μ secondMomentFn d := by
    intro hmem; have hle := hmem.2.2.2 0; rw [hsumP] at hle
    simp only [secondMomentFn_apply, πUnc, h12.symm, h13.symm, h23, ↓reduceIte] at hle
    norm_num [p₁, p₂, p₃, d, μ, σ] at hle
  have hsInf_mu : sInf ((fun u ↦ R μ u) '' U) = 48 := by
    have himg : ((fun u ↦ R μ u) '' U) = {48} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff, hμ_eq, hRp2]
      exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hz.symm⟩⟩
    rw [himg, csInf_singleton]
  let lam₀ : Fin 2 → ℝ := ![-11, -11]
  let rho₀ : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
  have hrho₀ : ∀ k, rho₀ k ≤ 0 := fun k ↦ by fin_cases k <;> norm_num [rho₀]
  have hzero_dual : ∀ p ∈ P, R p 1 + (∑ k, lam₀ k * firstMomentFn k p) +
      ∑ k, rho₀ k * secondMomentFn k p = 0 := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hRp1]; simp [Fin.sum_univ_two, lam₀, rho₀, p₁]; norm_num
    · rw [hRp2]; simp [Fin.sum_univ_two, lam₀, rho₀, p₂]; norm_num
    · rw [hRp3]; simp [Fin.sum_univ_two, lam₀, rho₀, p₃]; norm_num
  have hdual_val : constrainedDualObj P R firstMomentFn μ secondMomentFn d 1 lam₀ rho₀ =
      193 / 4 := by
    have hP_ne : P.Nonempty := ⟨p₁, by simp [P]⟩
    rw [constrainedDualObj_eq_sup' hP_ne]
    let F : (Fin 2 → ℝ) → ℝ := fun p ↦
      R p 1 + (∑ k, lam₀ k * firstMomentFn k p) + ∑ k, rho₀ k * secondMomentFn k p
    have hsup0 : P.sup' hP_ne F = 0 :=
      le_antisymm (Finset.sup'_le hP_ne F fun p hp ↦ (hzero_dual p hp).le)
        ((hzero_dual p₁ (by simp [P])).ge.trans (Finset.le_sup' F (by simp [P])))
    change P.sup' hP_ne F - ∑ k, lam₀ k * μ k - ∑ k, rho₀ k * d k = 193 / 4
    rw [hsup0]; simp [Fin.sum_univ_two, lam₀, rho₀, d, μ, σ]; norm_num
  let πStar : (Fin 2 → ℝ) → ℝ := fun p ↦
    if p = p₁ then 1 / 8 else if p = p₂ then 3 / 4 else if p = p₃ then 1 / 8 else 0
  have hπStar_mem : πStar ∈ constrainedSimplex P firstMomentFn μ secondMomentFn d := by
    refine ⟨⟨fun p _ ↦ by dsimp [πStar]; split_ifs <;> norm_num, ?_⟩, fun p hp ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hsumP]; simp [πStar, h12.symm, h13.symm, h23.symm]; norm_num
    · have hp1 : p ≠ p₁ := fun h ↦ hp (by simp [P, h])
      have hp2 : p ≠ p₂ := fun h ↦ hp (by simp [P, h])
      have hp3 : p ≠ p₃ := fun h ↦ hp (by simp [P, h])
      simp [πStar, hp1, hp2, hp3]
    · rw [hsumP]; fin_cases i <;>
        [simp [πStar, p₁, p₂, p₃, μ, h12.symm, h13.symm, h23.symm];
          simp [πStar, p₁, p₂, p₃, μ, h12.symm, h13.symm, h23.symm]] <;> norm_num
    · rw [hsumP]; fin_cases i <;>
        [simp [πStar, p₁, p₂, p₃, d, μ, σ, h12.symm, h13.symm, h23.symm];
          simp [πStar, p₁, p₂, p₃, d, μ, σ, h12.symm, h13.symm, h23.symm]] <;> norm_num
  have hR_ge22 : ∀ p ∈ P, ∀ u ∈ U, (22 : ℝ) ≤ R p u := by
    intro p hp u hu
    simp only [U, Set.mem_Icc] at hu; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hRp1]; linarith
    · rw [hRp2]; norm_num
    · rw [hRp3]; linarith
  have hrrpoC : rrpoConstrainedValue P U R firstMomentFn μ secondMomentFn d = 193 / 4 := by
    refine le_antisymm ?_ ?_
    · rw [rrpoConstrainedValue_def]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨π, hπ, rfl⟩
      have hbdd : BddBelow ((fun u ↦ ∑ p ∈ P, π p * R p u) '' U) := ⟨22, fun _ ⟨u, hu, h⟩ ↦ by
        rw [← h]; calc (22 : ℝ) = ∑ p ∈ P, π p * 22 := by rw [← Finset.sum_mul, hπ.1.2, one_mul]
          _ ≤ ∑ p ∈ P, π p * R p u := Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_left (hR_ge22 p hp u hu) (hπ.1.1 p hp)⟩
      exact (csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩).trans
        ((sum_mul_le_constrainedDualObj hπ lam₀ hrho₀).trans_eq hdual_val)
    · have hle_inf : 193 / 4 ≤ sInf ((fun u ↦ ∑ p ∈ P, πStar p * R p u) '' U) := by
        refine le_csInf ⟨∑ p ∈ P, πStar p * R p 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        dsimp only; simp only [U, Set.mem_Icc] at hu; rw [hsumP]
        simp only [πStar, h12.symm, h13.symm, h23.symm, ↓reduceIte]
        rw [hRp1, hRp2, hRp3]; linarith
      exact hle_inf.trans (le_csSup (bddAbove_rrpoConstrainedValue P U R _ _ _ _)
        ⟨πStar, hπStar_mem, rfl⟩)
  have hrrpoUnc : rrpoDiscreteValue P U R = 75 := by
    refine le_antisymm ?_ ?_
    · rw [rrpoDiscreteValue_def]
      refine csSup_le
        ⟨sInf ((fun u ↦ ∑ p ∈ P, R p u * πUnc p) '' U), πUnc, hπUnc_simplex, rfl⟩ ?_
      rintro _ ⟨π, hπ, rfl⟩
      have hbdd : BddBelow ((fun u ↦ ∑ p ∈ P, R p u * π p) '' U) := ⟨22, fun _ ⟨u, hu, h⟩ ↦ by
        rw [← h]; calc (22 : ℝ) = ∑ p ∈ P, 22 * π p := by rw [← Finset.mul_sum, hπ.2, mul_one]
          _ ≤ ∑ p ∈ P, R p u * π p := Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_right (hR_ge22 p hp u hu) (hπ.1 p hp)⟩
      have hle75 : ∀ p ∈ P, R p 1 ≤ 75 := fun p hp ↦ by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> [rw [hRp1]; rw [hRp2]; rw [hRp3]] <;> norm_num
      have hsum75 : ∑ p ∈ P, R p 1 * π p ≤ 75 := by
        calc ∑ p ∈ P, R p 1 * π p ≤ ∑ p ∈ P, 75 * π p := Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_right (hle75 p hp) (hπ.1 p hp)
          _ = 75 := by rw [← Finset.mul_sum, hπ.2, mul_one]
      exact (csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩).trans hsum75
    · let π₃ : (Fin 2 → ℝ) → ℝ := fun p ↦ if p = p₃ then 1 else 0
      have hπ₃ : P.IsSimplexWeightOn π₃ :=
        ⟨fun p _ ↦ by dsimp [π₃]; split_ifs <;> norm_num, by rw [hsumP]; simp [π₃, h13, h23]⟩
      have h75_inf : 75 ≤ sInf ((fun u ↦ ∑ p ∈ P, R p u * π₃ p) '' U) := by
        refine le_csInf ⟨∑ p ∈ P, R p 0 * π₃ p, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        dsimp only; simp only [U, Set.mem_Icc] at hu; rw [hsumP]
        simp only [π₃, h13, h23, ↓reduceIte, mul_zero, zero_add, mul_one]; rw [hRp3]; linarith
      exact h75_inf.trans (le_csSup (bddAbove_rrpoDiscreteValue P U R) ⟨π₃, hπ₃, rfl⟩)
  have hepi_feas : IsConstrainedEpigraphFeasible P U R firstMomentFn secondMomentFn
      (1 : ℝ) lam₀ rho₀ 0 := ⟨⟨zero_le_one, le_rfl⟩, hrho₀, fun p hp ↦ (hzero_dual p hp).le⟩
  have hepi_val : (0 : ℝ) - (∑ i : Fin 2, lam₀ i * μ i) - (∑ i : Fin 2, rho₀ i * d i) =
      193 / 4 := by simp [Fin.sum_univ_two, lam₀, rho₀, d, μ, σ]; norm_num
  exact ⟨hcard, hμP, hdem_pos, hne, hπUnc_simplex, hπUnc_not_mem, hsInf_mu, hrrpoC, hrrpoUnc,
    hepi_feas, hepi_val⟩

end MomentConstraints

end Papers.arxiv_2306_09659
