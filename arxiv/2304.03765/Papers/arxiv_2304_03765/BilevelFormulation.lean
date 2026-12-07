module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v4), https://arxiv.org/abs/2304.03765v4. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.DesignModel

/-!
# MDP Design: Multi-Follower and Single-Follower Bilevel Formulations

Formalization of Section 2.1 (`\label{sec:bilevel}`, `\eqref{eqn:bilevel}`) of
Seth Brown, Saumya Sinha, and Andrew Schaefer,
*Markov Decision Process Design: A Framework for Integrating Strategic and Operational Decisions*
(`arXiv:2304.03765v4`), built on `Papers.arxiv_2304_03765.DesignModel`:

1. **Multi-follower bilevel formulation (`\eqref{eqn:bilevel}`)**:
   - `MdpDesignProgram.bilevelObj`, `MdpDesignProgram.IsBilevelFeasible`,
     `MdpDesignProgram.bilevelFeasibleSet`, and `MdpDesignProgram.IsBilevelOptimal`.
   - Exact equivalence with the integrated design program (`isBilevelFeasible_iff_eq_optValue`,
     `bilevelObj_eq_designObjective_of_isBilevelFeasible`,
     `isBilevelOptimal_iff_isDesignOptimal`, `isDesignOptimal_iff_exists_isBilevelOptimal`,
     `bilevelObj_image_eq_designObjective_image`, `sInf_bilevelObj_eq_sInf_designObjective`).
2. **Optimistic vs. pessimistic coincidence**:
   - `MdpDesignProgram.followerResponseSet`, `MdpDesignProgram.optimisticBilevelObj`, and
     `MdpDesignProgram.pessimisticBilevelObj`.
   - Singleton lower-level response (`followerResponseSet_eq_singleton`) and coincidence of
     optimistic and pessimistic objectives with `designObjective`
     (`optimisticBilevelObj_eq_designObjective`, `pessimisticBilevelObj_eq_designObjective`,
     `optimisticBilevelObj_eq_pessimisticBilevelObj`).
   - Concrete witness
     `Papers.arxiv_2304_03765.exists_nonunique_optimal_policy_unique_bellmanLPArgmax`
     exhibiting two distinct optimal deterministic rules alongside a singleton Bellman LP argmax.
3. **Single-follower reformulation**:
   - `MdpDesignProgram.IsSingleFollowerLPFeasible`, `MdpDesignProgram.singleFollowerArgmax`,
     `MdpDesignProgram.singleFollowerObj`, `MdpDesignProgram.IsSingleFollowerBilevelFeasible`,
     `MdpDesignProgram.singleFollowerBilevelFeasibleSet`, and
     `MdpDesignProgram.IsSingleFollowerBilevelOptimal`.
   - Uniqueness of the scalar follower variable `z.1` across the entire single-follower argmax even
     when some initial state weights vanish
     (`fst_eq_expected_recourse_of_mem_singleFollowerArgmax`), attainment by the optimal-value
     tuple (`mem_singleFollowerArgmax_optTuple`), objective invariance and optimistic/pessimistic
     coincidence (`singleFollowerObj_eq_designObjective_of_mem`,
     `singleFollowerOptimistic_eq_pessimistic`), and equivalence with `IsDesignOptimal`
     (`isSingleFollowerBilevelOptimal_iff_isDesignOptimal`,
     `isDesignOptimal_iff_exists_isSingleFollowerBilevelOptimal`,
     `singleFollowerObj_image_eq_designObjective_image`,
     `sInf_singleFollowerObj_eq_sInf_designObjective`).

   - Optimistic/pessimistic single-follower objectives and equivalence with multi-follower bilevel
     optimality (`singleFollowerOptimisticObj`, `singleFollowerPessimisticObj`,
     `singleFollowerOptimisticObj_eq_pessimisticObj`,
     `singleFollowerOptimisticObj_eq_optimisticBilevelObj`,
     `exists_isSingleFollowerBilevelOptimal_iff_exists_isBilevelOptimal`,
     `isSingleFollowerBilevelOptimal_optTuple_iff_isBilevelOptimal_optValue`), plus
     `Papers.arxiv_2304_03765.exists_nonunique_optimal_policy_bilevel_coincidence`.

## Main declarations

- `MdpDesignProgram.bilevelObj`, `MdpDesignProgram.IsBilevelFeasible`,
  `MdpDesignProgram.bilevelFeasibleSet`, `MdpDesignProgram.IsBilevelOptimal`,
  `MdpDesignProgram.isBilevelFeasible_iff_eq_optValue`,
  `MdpDesignProgram.bilevelObj_eq_designObjective_of_isBilevelFeasible`,
  `MdpDesignProgram.isBilevelOptimal_iff_isDesignOptimal`,
  `MdpDesignProgram.isDesignOptimal_iff_exists_isBilevelOptimal`,
  `MdpDesignProgram.bilevelObj_image_eq_designObjective_image`,
  `MdpDesignProgram.sInf_bilevelObj_eq_sInf_designObjective`.
- `MdpDesignProgram.followerResponseSet`, `MdpDesignProgram.optimisticBilevelObj`,
  `MdpDesignProgram.pessimisticBilevelObj`, `MdpDesignProgram.followerResponseSet_eq_singleton`,
  `MdpDesignProgram.optimisticBilevelObj_eq_designObjective`,
  `MdpDesignProgram.pessimisticBilevelObj_eq_designObjective`,
  `MdpDesignProgram.optimisticBilevelObj_eq_pessimisticBilevelObj`,
  `Papers.arxiv_2304_03765.exists_nonunique_optimal_policy_unique_bellmanLPArgmax`,
  `Papers.arxiv_2304_03765.exists_nonunique_optimal_policy_bilevel_coincidence`.
- `MdpDesignProgram.IsSingleFollowerLPFeasible`, `MdpDesignProgram.singleFollowerArgmax`,
  `MdpDesignProgram.singleFollowerObj`, `MdpDesignProgram.IsSingleFollowerBilevelFeasible`,
  `MdpDesignProgram.singleFollowerBilevelFeasibleSet`,
  `MdpDesignProgram.IsSingleFollowerBilevelOptimal`,
  `MdpDesignProgram.singleFollowerOptimisticObj`, `MdpDesignProgram.singleFollowerPessimisticObj`,
  `MdpDesignProgram.fst_eq_expected_recourse_of_mem_singleFollowerArgmax`,
  `MdpDesignProgram.mem_singleFollowerArgmax_optTuple`,
  `MdpDesignProgram.singleFollowerObj_eq_designObjective_of_mem`,
  `MdpDesignProgram.singleFollowerOptimistic_eq_pessimistic`,
  `MdpDesignProgram.singleFollowerOptimisticObj_eq_pessimisticObj`,
  `MdpDesignProgram.singleFollowerOptimisticObj_eq_optimisticBilevelObj`,
  `MdpDesignProgram.isSingleFollowerBilevelOptimal_iff_isDesignOptimal`,
  `MdpDesignProgram.isDesignOptimal_iff_exists_isSingleFollowerBilevelOptimal`,
  `MdpDesignProgram.exists_isSingleFollowerBilevelOptimal_iff_exists_isBilevelOptimal`,
  `MdpDesignProgram.isSingleFollowerBilevelOptimal_optTuple_iff_isBilevelOptimal_optValue`,
  `MdpDesignProgram.singleFollowerObj_image_eq_designObjective_image`,
  `MdpDesignProgram.sInf_singleFollowerObj_eq_sInf_designObjective`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 2.1, `\eqref{eqn:bilevel}` (lines 214–230):
    `MdpDesignProgram.bilevelObj`, `MdpDesignProgram.IsBilevelFeasible`,
    `MdpDesignProgram.bilevelFeasibleSet`, `MdpDesignProgram.IsBilevelOptimal`,
    `MdpDesignProgram.isBilevelFeasible_iff_eq_optValue`,
    `MdpDesignProgram.bilevelObj_eq_designObjective_of_isBilevelFeasible`,
    `MdpDesignProgram.isBilevelOptimal_iff_isDesignOptimal`,
    `MdpDesignProgram.isDesignOptimal_iff_exists_isBilevelOptimal`,
    `MdpDesignProgram.bilevelObj_image_eq_designObjective_image`,
    `MdpDesignProgram.sInf_bilevelObj_eq_sInf_designObjective`.
  - Single-follower reformulation (line 245):
    `MdpDesignProgram.IsSingleFollowerLPFeasible`, `MdpDesignProgram.singleFollowerArgmax`,
    `MdpDesignProgram.singleFollowerObj`, `MdpDesignProgram.IsSingleFollowerBilevelFeasible`,
    `MdpDesignProgram.singleFollowerBilevelFeasibleSet`,
    `MdpDesignProgram.IsSingleFollowerBilevelOptimal`,
    `MdpDesignProgram.singleFollowerOptimisticObj`,
    `MdpDesignProgram.singleFollowerPessimisticObj`,
    `MdpDesignProgram.fst_eq_expected_recourse_of_mem_singleFollowerArgmax`,
    `MdpDesignProgram.mem_singleFollowerArgmax_optTuple`,
    `MdpDesignProgram.singleFollowerObj_eq_designObjective_of_mem`,
    `MdpDesignProgram.singleFollowerOptimistic_eq_pessimistic`,
    `MdpDesignProgram.singleFollowerOptimisticObj_eq_pessimisticObj`,
    `MdpDesignProgram.singleFollowerOptimisticObj_eq_optimisticBilevelObj`,
    `MdpDesignProgram.isSingleFollowerBilevelOptimal_iff_isDesignOptimal`,
    `MdpDesignProgram.isDesignOptimal_iff_exists_isSingleFollowerBilevelOptimal`,
    `MdpDesignProgram.exists_isSingleFollowerBilevelOptimal_iff_exists_isBilevelOptimal`,
    `MdpDesignProgram.isSingleFollowerBilevelOptimal_optTuple_iff_isBilevelOptimal_optValue`,
    `MdpDesignProgram.singleFollowerObj_image_eq_designObjective_image`,
    `MdpDesignProgram.sInf_singleFollowerObj_eq_sInf_designObjective`.
  - Optimistic vs. pessimistic equivalence despite non-unique optimal policies (line 246):
    `MdpDesignProgram.followerResponseSet`, `MdpDesignProgram.optimisticBilevelObj`,
    `MdpDesignProgram.pessimisticBilevelObj`, `MdpDesignProgram.followerResponseSet_eq_singleton`,
    `MdpDesignProgram.optimisticBilevelObj_eq_designObjective`,
    `MdpDesignProgram.pessimisticBilevelObj_eq_designObjective`,
    `MdpDesignProgram.optimisticBilevelObj_eq_pessimisticBilevelObj`,
    `Papers.arxiv_2304_03765.exists_nonunique_optimal_policy_unique_bellmanLPArgmax`,
    `Papers.arxiv_2304_03765.exists_nonunique_optimal_policy_bilevel_coincidence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

namespace MdpDesignProgram

/-! ### 1. Multi-Follower Bilevel Formulation -/

section MultiFollowerDefs

variable {M N K : Type*} {S A : K → Type*}

/-- Bilevel leader objective `cᵀ x + ∑ k, q_k (α^k)ᵀ v^k` evaluated at strategic design
decision `x` and follower value-vector family `v`. -/
def bilevelObj [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) : ℝ :=
  P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ v k)

/-- Definitional formula for `bilevelObj`. -/
lemma bilevelObj_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.bilevelObj = fun x v ↦ P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ v k) := by
  rfl

/-- Pointwise evaluation of `bilevelObj` at `(x, v)`. -/
@[simp, grind =]
lemma bilevelObj_apply [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.bilevelObj x v = P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ v k) := by
  rfl

/-- Feasibility predicate for the multi-follower bilevel program: `x` satisfies first-stage design
feasibility and each `v k` lies in the scenario-`k` lower-level Bellman LP argmax. -/
def IsBilevelFeasible [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) : Prop :=
  P.IsDesignFeasible x ∧ ∀ k, v k ∈ P.bellmanLPArgmax k x

/-- Definitional formula for `IsBilevelFeasible`. -/
lemma isBilevelFeasible_def [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelFeasible x v =
      (P.IsDesignFeasible x ∧ ∀ k, v k ∈ P.bellmanLPArgmax k x) := by
  rfl

/-- Characterization of `IsBilevelFeasible`. -/
@[simp, grind =]
lemma isBilevelFeasible_iff [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelFeasible x v ↔ P.IsDesignFeasible x ∧ ∀ k, v k ∈ P.bellmanLPArgmax k x := Iff.rfl

/-- Feasible region of the multi-follower bilevel program in `(x, v)`. -/
def bilevelFeasibleSet [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) : Set ((N → ℝ) × (∀ k, S k → ℝ)) :=
  {p | P.IsBilevelFeasible p.1 p.2}

/-- Definitional formula for `bilevelFeasibleSet`. -/
lemma bilevelFeasibleSet_def [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.bilevelFeasibleSet = {p | P.IsBilevelFeasible p.1 p.2} := by
  rfl

/-- Membership characterization for `bilevelFeasibleSet`. -/
@[simp, grind =]
lemma mem_bilevelFeasibleSet_iff [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (p : (N → ℝ) × (∀ k, S k → ℝ)) :
    p ∈ P.bilevelFeasibleSet ↔ P.IsBilevelFeasible p.1 p.2 := Iff.rfl

/-- Global optimality predicate for the multi-follower bilevel program at `(x, v)`. -/
def IsBilevelOptimal [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) : Prop :=
  P.IsBilevelFeasible x v ∧
    IsMinOn (fun p ↦ P.bilevelObj p.1 p.2) P.bilevelFeasibleSet (x, v)

/-- Definitional formula for `IsBilevelOptimal`. -/
lemma isBilevelOptimal_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelOptimal x v =
      (P.IsBilevelFeasible x v ∧
        IsMinOn (fun p ↦ P.bilevelObj p.1 p.2) P.bilevelFeasibleSet (x, v)) := by
  rfl

/-- Characterization of `IsBilevelOptimal`. -/
@[simp, grind =]
lemma isBilevelOptimal_iff [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelOptimal x v ↔
      P.IsBilevelFeasible x v ∧
        IsMinOn (fun p ↦ P.bilevelObj p.1 p.2) P.bilevelFeasibleSet (x, v) := Iff.rfl

/-- Set of optimal lower-level response families `{v | ∀ k, v k ∈ P.bellmanLPArgmax k x}` in the
multi-follower bilevel program at design vector `x`. -/
def followerResponseSet [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : Set (∀ k, S k → ℝ) :=
  {v | ∀ k, v k ∈ P.bellmanLPArgmax k x}

/-- Definitional formula for `followerResponseSet`. -/
lemma followerResponseSet_def [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.followerResponseSet x = {v | ∀ k, v k ∈ P.bellmanLPArgmax k x} := by
  rfl

/-- Membership characterization for `followerResponseSet`. -/
@[simp, grind =]
lemma mem_followerResponseSet_iff [Fintype N] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    v ∈ P.followerResponseSet x ↔ ∀ k, v k ∈ P.bellmanLPArgmax k x := Iff.rfl

/-- Optimistic multi-follower bilevel objective at design vector `x`, minimizing the leader
objective over lower-level argmax responses. -/
noncomputable def optimisticBilevelObj [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : ℝ :=
  sInf ((fun v ↦ P.bilevelObj x v) '' P.followerResponseSet x)

/-- Definitional formula for `optimisticBilevelObj`. -/
lemma optimisticBilevelObj_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.optimisticBilevelObj =
      fun x ↦ sInf ((fun v ↦ P.bilevelObj x v) '' P.followerResponseSet x) := by
  rfl

/-- Pointwise evaluation of `optimisticBilevelObj` at `x`. -/
@[simp, grind =]
lemma optimisticBilevelObj_apply [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.optimisticBilevelObj x =
      sInf ((fun v ↦ P.bilevelObj x v) '' P.followerResponseSet x) := by
  rfl

/-- Pessimistic multi-follower bilevel objective at design vector `x`, maximizing the leader
objective over lower-level argmax responses. -/
noncomputable def pessimisticBilevelObj [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : ℝ :=
  sSup ((fun v ↦ P.bilevelObj x v) '' P.followerResponseSet x)

/-- Definitional formula for `pessimisticBilevelObj`. -/
lemma pessimisticBilevelObj_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.pessimisticBilevelObj =
      fun x ↦ sSup ((fun v ↦ P.bilevelObj x v) '' P.followerResponseSet x) := by
  rfl

/-- Pointwise evaluation of `pessimisticBilevelObj` at `x`. -/
@[simp, grind =]
lemma pessimisticBilevelObj_apply [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.pessimisticBilevelObj x =
      sSup ((fun v ↦ P.bilevelObj x v) '' P.followerResponseSet x) := by
  rfl

end MultiFollowerDefs

section MultiFollowerEquivalence

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
variable [∀ k, Nonempty (A k)]

/-- For a well-formed program, `(x, v)` is multi-follower bilevel feasible if and only if `x` is
design-feasible and `v k = P.optValue k x` in every scenario `k`. -/
theorem isBilevelFeasible_iff_eq_optValue {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelFeasible x v ↔ P.IsDesignFeasible x ∧ ∀ k, v k = P.optValue k x := by
  rw [isBilevelFeasible_iff]
  simp_rw [mem_bellmanLPArgmax_iff_eq_optValue hP]

/-- On every multi-follower bilevel-feasible pair `(x, v)` of a well-formed program, the bilevel
objective equals `P.designObjective x`. -/
theorem bilevelObj_eq_designObjective_of_isBilevelFeasible {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {x : N → ℝ} {v : ∀ k, S k → ℝ} (h : P.IsBilevelFeasible x v) :
    P.bilevelObj x v = P.designObjective x := by
  have hv : ∀ k, v k = P.optValue k x := ((isBilevelFeasible_iff_eq_optValue hP x v).mp h).2
  rw [bilevelObj_apply, designObjective_apply]
  simp_rw [hv]

/-- For a well-formed program, `(x, v)` is multi-follower bilevel optimal if and only if `x` is
design-optimal and `v k = P.optValue k x` for every scenario `k`. -/
theorem isBilevelOptimal_iff_isDesignOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelOptimal x v ↔ P.IsDesignOptimal x ∧ ∀ k, v k = P.optValue k x := by
  rw [isBilevelOptimal_def, isDesignOptimal_def]
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hx, hv⟩ := (isBilevelFeasible_iff_eq_optValue hP x v).mp hfeas
    refine ⟨⟨hx, fun y hy ↦ ?_⟩, hv⟩
    have hy_feas : P.IsBilevelFeasible y (fun k ↦ P.optValue k y) :=
      (isBilevelFeasible_iff_eq_optValue hP y (fun k ↦ P.optValue k y)).mpr
        ⟨(mem_designFeasibleSet_iff_isDesignFeasible P y).mp hy, fun _ ↦ rfl⟩
    have hle : P.bilevelObj x v ≤ P.bilevelObj y (fun k ↦ P.optValue k y) :=
      hmin ((mem_bilevelFeasibleSet_iff P (y, fun k ↦ P.optValue k y)).mpr hy_feas)
    rw [bilevelObj_eq_designObjective_of_isBilevelFeasible hP hfeas,
      bilevelObj_eq_designObjective_of_isBilevelFeasible hP hy_feas] at hle
    exact hle
  · rintro ⟨⟨hx, hmin⟩, hv⟩
    have hfeas : P.IsBilevelFeasible x v :=
      (isBilevelFeasible_iff_eq_optValue hP x v).mpr ⟨hx, hv⟩
    refine ⟨hfeas, fun p hp ↦ ?_⟩
    have hp_feas : P.IsBilevelFeasible p.1 p.2 := (mem_bilevelFeasibleSet_iff P p).mp hp
    have hp1 : p.1 ∈ P.designFeasibleSet :=
      (mem_designFeasibleSet_iff_isDesignFeasible P p.1).mpr
        ((isBilevelFeasible_iff_eq_optValue hP p.1 p.2).mp hp_feas).1
    have hle : P.designObjective x ≤ P.designObjective p.1 := hmin hp1
    change P.bilevelObj x v ≤ P.bilevelObj p.1 p.2
    rwa [bilevelObj_eq_designObjective_of_isBilevelFeasible hP hfeas,
      bilevelObj_eq_designObjective_of_isBilevelFeasible hP hp_feas]

/-- A design decision `x` is design-optimal for a well-formed program if and only if there exists
a follower value family `v` making `(x, v)` multi-follower bilevel optimal. -/
theorem isDesignOptimal_iff_exists_isBilevelOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.IsDesignOptimal x ↔ ∃ v, P.IsBilevelOptimal x v := by
  constructor
  · intro hx
    refine ⟨fun k ↦ P.optValue k x,
      (isBilevelOptimal_iff_isDesignOptimal hP x (fun k ↦ P.optValue k x)).mpr ⟨hx, fun _ ↦ rfl⟩⟩
  · rintro ⟨v, hv⟩
    exact ((isBilevelOptimal_iff_isDesignOptimal hP x v).mp hv).1

/-- Exact image identity between the multi-follower bilevel feasible objective values and the
integrated design objective values over `P.designFeasibleSet`. -/
theorem bilevelObj_image_eq_designObjective_image {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) :
    (fun p ↦ P.bilevelObj p.1 p.2) '' P.bilevelFeasibleSet =
      P.designObjective '' P.designFeasibleSet := by
  ext r
  simp only [Set.mem_image, mem_bilevelFeasibleSet_iff, mem_designFeasibleSet_iff_isDesignFeasible]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, ((isBilevelFeasible_iff_eq_optValue hP p.1 p.2).mp hp).1,
      (bilevelObj_eq_designObjective_of_isBilevelFeasible hP hp).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hfeas : P.IsBilevelFeasible x (fun k ↦ P.optValue k x) :=
      (isBilevelFeasible_iff_eq_optValue hP x (fun k ↦ P.optValue k x)).mpr ⟨hx, fun _ ↦ rfl⟩
    exact ⟨(x, fun k ↦ P.optValue k x), hfeas,
      bilevelObj_eq_designObjective_of_isBilevelFeasible hP hfeas⟩

/-- Exact equality of optimal values (`sInf`) for the multi-follower bilevel program and the
integrated MDP design program. -/
theorem sInf_bilevelObj_eq_sInf_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) :
    sInf ((fun p ↦ P.bilevelObj p.1 p.2) '' P.bilevelFeasibleSet) =
      sInf (P.designObjective '' P.designFeasibleSet) :=
  congrArg sInf (bilevelObj_image_eq_designObjective_image hP)

/-! ### 2. Optimistic vs. Pessimistic Coincidence -/

/-- For a well-formed program, the lower-level argmax response set at `x` is the singleton
`{fun k ↦ P.optValue k x}`. -/
theorem followerResponseSet_eq_singleton {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.followerResponseSet x = {fun k ↦ P.optValue k x} := by
  ext v
  simp only [mem_followerResponseSet_iff, Set.mem_singleton_iff]
  simp_rw [mem_bellmanLPArgmax_iff_eq_optValue hP]
  exact funext_iff.symm

/-- For a well-formed program, the optimistic multi-follower bilevel objective at `x` equals
`P.designObjective x`. -/
theorem optimisticBilevelObj_eq_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.optimisticBilevelObj x = P.designObjective x := by
  rw [optimisticBilevelObj_apply, followerResponseSet_eq_singleton hP x, Set.image_singleton,
    csInf_singleton, bilevelObj_apply, designObjective_apply]

/-- For a well-formed program, the pessimistic multi-follower bilevel objective at `x` equals
`P.designObjective x`. -/
theorem pessimisticBilevelObj_eq_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.pessimisticBilevelObj x = P.designObjective x := by
  rw [pessimisticBilevelObj_apply, followerResponseSet_eq_singleton hP x, Set.image_singleton,
    csSup_singleton, bilevelObj_apply, designObjective_apply]

end MultiFollowerEquivalence

section OptimisticPessimisticCoincidence

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
variable [∀ k, Finite (A k)] [∀ k, Nonempty (A k)]

/-- For a well-formed program, the optimistic and pessimistic multi-follower bilevel objectives
coincide identically at every design vector `x`. -/
theorem optimisticBilevelObj_eq_pessimisticBilevelObj {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.optimisticBilevelObj x = P.pessimisticBilevelObj x := by
  let instA : ∀ k, Fintype (A k) := fun k ↦ Fintype.ofFinite (A k)
  exact (optimisticBilevelObj_eq_designObjective hP x).trans
    (pessimisticBilevelObj_eq_designObjective hP x).symm

end OptimisticPessimisticCoincidence

/-! ### 3. Single-Follower Reformulation -/

section SingleFollowerDefs

variable {M N K : Type*} {S A : K → Type*}

/-- Lower-level LP feasibility predicate for the single-follower reformulation: `z.1` equals the
expected recourse `∑ k, q_k (α^k)ᵀ z.2 k` and each scenario vector `z.2 k` is Bellman LP feasible.
-/
def IsSingleFollowerLPFeasible [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) : Prop :=
  z.1 = ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ z.2 k) ∧
    ∀ k, P.IsBellmanLPFeasible k x (z.2 k)

/-- Definitional formula for `IsSingleFollowerLPFeasible`. -/
lemma isSingleFollowerLPFeasible_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerLPFeasible x z =
      (z.1 = ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ z.2 k) ∧
        ∀ k, P.IsBellmanLPFeasible k x (z.2 k)) := by
  rfl

/-- Characterization of `IsSingleFollowerLPFeasible`. -/
@[simp, grind =]
lemma isSingleFollowerLPFeasible_iff [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerLPFeasible x z ↔
      z.1 = ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ z.2 k) ∧
        ∀ k, P.IsBellmanLPFeasible k x (z.2 k) := Iff.rfl

/-- Optimal solution set of the single-follower lower-level LP maximizing `z.1` over
`IsSingleFollowerLPFeasible x`. -/
def singleFollowerArgmax [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : Set (ℝ × (∀ k, S k → ℝ)) :=
  {z | P.IsSingleFollowerLPFeasible x z ∧
    IsMaxOn Prod.fst {w | P.IsSingleFollowerLPFeasible x w} z}

/-- Definitional formula for `singleFollowerArgmax`. -/
lemma singleFollowerArgmax_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.singleFollowerArgmax x = {z | P.IsSingleFollowerLPFeasible x z ∧
      IsMaxOn Prod.fst {w | P.IsSingleFollowerLPFeasible x w} z} := by
  rfl

/-- Membership characterization for `singleFollowerArgmax`. -/
@[simp, grind =]
lemma mem_singleFollowerArgmax_iff [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    z ∈ P.singleFollowerArgmax x ↔
      P.IsSingleFollowerLPFeasible x z ∧
        IsMaxOn Prod.fst {w | P.IsSingleFollowerLPFeasible x w} z := Iff.rfl

/-- Leader objective `cᵀ x + v` in the single-follower bilevel reformulation. -/
def singleFollowerObj [Fintype N] (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ℝ) : ℝ :=
  P.designCost ⬝ᵥ x + v

/-- Definitional formula for `singleFollowerObj`. -/
lemma singleFollowerObj_def [Fintype N] (P : MdpDesignProgram M N K S A) :
    P.singleFollowerObj = fun x v ↦ P.designCost ⬝ᵥ x + v := by
  rfl

/-- Pointwise evaluation of `singleFollowerObj` at `(x, v)`. -/
@[simp, grind =]
lemma singleFollowerObj_apply [Fintype N] (P : MdpDesignProgram M N K S A) (x : N → ℝ) (v : ℝ) :
    P.singleFollowerObj x v = P.designCost ⬝ᵥ x + v := by
  rfl

/-- Feasibility predicate for the single-follower bilevel reformulation: `x` is design-feasible
and `z` lies in `P.singleFollowerArgmax x`. -/
def IsSingleFollowerBilevelFeasible [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) : Prop :=
  P.IsDesignFeasible x ∧ z ∈ P.singleFollowerArgmax x

/-- Definitional formula for `IsSingleFollowerBilevelFeasible`. -/
lemma isSingleFollowerBilevelFeasible_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerBilevelFeasible x z =
      (P.IsDesignFeasible x ∧ z ∈ P.singleFollowerArgmax x) := by
  rfl

/-- Characterization of `IsSingleFollowerBilevelFeasible`. -/
@[simp, grind =]
lemma isSingleFollowerBilevelFeasible_iff [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerBilevelFeasible x z ↔
      P.IsDesignFeasible x ∧ z ∈ P.singleFollowerArgmax x := Iff.rfl

/-- Feasible region of the single-follower bilevel reformulation. -/
def singleFollowerBilevelFeasibleSet [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) : Set ((N → ℝ) × (ℝ × (∀ k, S k → ℝ))) :=
  {p | P.IsSingleFollowerBilevelFeasible p.1 p.2}

/-- Definitional formula for `singleFollowerBilevelFeasibleSet`. -/
lemma singleFollowerBilevelFeasibleSet_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.singleFollowerBilevelFeasibleSet = {p | P.IsSingleFollowerBilevelFeasible p.1 p.2} := by
  rfl

/-- Membership characterization for `singleFollowerBilevelFeasibleSet`. -/
@[simp, grind =]
lemma mem_singleFollowerBilevelFeasibleSet_iff [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (p : (N → ℝ) × (ℝ × (∀ k, S k → ℝ))) :
    p ∈ P.singleFollowerBilevelFeasibleSet ↔ P.IsSingleFollowerBilevelFeasible p.1 p.2 := Iff.rfl

/-- Global optimality predicate for the single-follower bilevel reformulation at `(x, z)`. -/
def IsSingleFollowerBilevelOptimal [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) : Prop :=
  P.IsSingleFollowerBilevelFeasible x z ∧
    IsMinOn (fun p ↦ P.singleFollowerObj p.1 p.2.1) P.singleFollowerBilevelFeasibleSet (x, z)

/-- Definitional formula for `IsSingleFollowerBilevelOptimal`. -/
lemma isSingleFollowerBilevelOptimal_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerBilevelOptimal x z =
      (P.IsSingleFollowerBilevelFeasible x z ∧
        IsMinOn (fun p ↦ P.singleFollowerObj p.1 p.2.1)
          P.singleFollowerBilevelFeasibleSet (x, z)) := by
  rfl

/-- Characterization of `IsSingleFollowerBilevelOptimal`. -/
@[simp, grind =]
lemma isSingleFollowerBilevelOptimal_iff [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerBilevelOptimal x z ↔
      P.IsSingleFollowerBilevelFeasible x z ∧
        IsMinOn (fun p ↦ P.singleFollowerObj p.1 p.2.1)
          P.singleFollowerBilevelFeasibleSet (x, z) := Iff.rfl

/-- Optimistic single-follower bilevel objective at design vector `x`, minimizing the leader
objective over single-follower lower-level argmax tuples. -/
noncomputable def singleFollowerOptimisticObj [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : ℝ :=
  sInf ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x)

/-- Definitional formula for `singleFollowerOptimisticObj`. -/
lemma singleFollowerOptimisticObj_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.singleFollowerOptimisticObj =
      fun x ↦ sInf ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x) := by
  rfl

/-- Pointwise evaluation of `singleFollowerOptimisticObj` at `x`. -/
@[simp, grind =]
lemma singleFollowerOptimisticObj_apply [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.singleFollowerOptimisticObj x =
      sInf ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x) := by
  rfl

/-- Pessimistic single-follower bilevel objective at design vector `x`, maximizing the leader
objective over single-follower lower-level argmax tuples. -/
noncomputable def singleFollowerPessimisticObj [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) : ℝ :=
  sSup ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x)

/-- Definitional formula for `singleFollowerPessimisticObj`. -/
lemma singleFollowerPessimisticObj_def [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) :
    P.singleFollowerPessimisticObj =
      fun x ↦ sSup ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x) := by
  rfl

/-- Pointwise evaluation of `singleFollowerPessimisticObj` at `x`. -/
@[simp, grind =]
lemma singleFollowerPessimisticObj_apply [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
    (P : MdpDesignProgram M N K S A) (x : N → ℝ) :
    P.singleFollowerPessimisticObj x =
      sSup ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x) := by
  rfl

end SingleFollowerDefs

section SingleFollowerEquivalence

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
variable [∀ k, Nonempty (A k)]

private lemma isSingleFollowerLPFeasible_optTuple {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.IsSingleFollowerLPFeasible x
      (∑ k, P.scenarioProb k * P.scenarioRecourse k x, fun k ↦ P.optValue k x) := by
  rw [isSingleFollowerLPFeasible_iff]
  refine ⟨Finset.sum_congr rfl fun k _ ↦ ?_, fun k ↦ P.isBellmanLPFeasible_optValue hP k x⟩
  rw [scenarioRecourse_apply]

private lemma fst_le_expected_recourse_of_isSingleFollowerLPFeasible
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) {x : N → ℝ} {w : ℝ × (∀ k, S k → ℝ)}
    (hw : P.IsSingleFollowerLPFeasible x w) :
    w.1 ≤ ∑ k, P.scenarioProb k * P.scenarioRecourse k x := by
  obtain ⟨hw1, hw2⟩ := (isSingleFollowerLPFeasible_iff P x w).mp hw
  rw [hw1]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.scenarioProb_nonneg k)
  rw [scenarioRecourse_apply]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hP.initDist_nonneg k s)
  exact P.le_optValue_of_isBellmanLPFeasible hP k x (hw2 k) s

/-- For a well-formed program, every single-follower argmax tuple `z ∈ P.singleFollowerArgmax x`
has unique scalar value `z.1 = ∑ k, P.scenarioProb k * P.scenarioRecourse k x`, even when some
initial state probabilities `P.initDist k s` vanish. -/
theorem fst_eq_expected_recourse_of_mem_singleFollowerArgmax {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {x : N → ℝ} {z : ℝ × (∀ k, S k → ℝ)}
    (hz : z ∈ P.singleFollowerArgmax x) :
    z.1 = ∑ k, P.scenarioProb k * P.scenarioRecourse k x := by
  obtain ⟨hfeas, hmax⟩ := (mem_singleFollowerArgmax_iff P x z).mp hz
  refine le_antisymm (fst_le_expected_recourse_of_isSingleFollowerLPFeasible hP hfeas) ?_
  exact hmax (isSingleFollowerLPFeasible_optTuple hP x)

/-- The canonical optimal-value tuple `(∑ k, q_k u^k(x), fun k ↦ v^k(x))` belongs to
`P.singleFollowerArgmax x` for every well-formed program. -/
theorem mem_singleFollowerArgmax_optTuple {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    (∑ k, P.scenarioProb k * P.scenarioRecourse k x, fun k ↦ P.optValue k x) ∈
      P.singleFollowerArgmax x := by
  rw [mem_singleFollowerArgmax_iff]
  refine ⟨isSingleFollowerLPFeasible_optTuple hP x, fun w hw ↦ ?_⟩
  exact fst_le_expected_recourse_of_isSingleFollowerLPFeasible hP hw

/-- On every `z ∈ P.singleFollowerArgmax x` of a well-formed program, the single-follower leader
objective `P.singleFollowerObj x z.1` equals `P.designObjective x`. -/
theorem singleFollowerObj_eq_designObjective_of_mem {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {x : N → ℝ} {z : ℝ × (∀ k, S k → ℝ)}
    (hz : z ∈ P.singleFollowerArgmax x) :
    P.singleFollowerObj x z.1 = P.designObjective x := by
  rw [singleFollowerObj_apply, fst_eq_expected_recourse_of_mem_singleFollowerArgmax hP hz,
    designObjective_def]

private lemma singleFollowerObj_image_argmax_eq_singleton {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    (fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x = {P.designObjective x} := by
  ext r
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact singleFollowerObj_eq_designObjective_of_mem hP hz
  · rintro rfl
    exact ⟨_, mem_singleFollowerArgmax_optTuple hP x,
      singleFollowerObj_eq_designObjective_of_mem hP (mem_singleFollowerArgmax_optTuple hP x)⟩

/-- Optimistic and pessimistic evaluations of `fun z ↦ P.singleFollowerObj x z.1` over
`P.singleFollowerArgmax x` both equal `P.designObjective x`. -/
theorem singleFollowerOptimistic_eq_pessimistic {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    sInf ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x) =
        P.designObjective x ∧
      sSup ((fun z ↦ P.singleFollowerObj x z.1) '' P.singleFollowerArgmax x) =
        P.designObjective x := by
  rw [singleFollowerObj_image_argmax_eq_singleton hP x, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl⟩

/-- For a well-formed program, `(x, z)` is single-follower bilevel optimal if and only if `x` is
design-optimal and `z ∈ P.singleFollowerArgmax x`. -/
theorem isSingleFollowerBilevelOptimal_iff_isDesignOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) (z : ℝ × (∀ k, S k → ℝ)) :
    P.IsSingleFollowerBilevelOptimal x z ↔
      P.IsDesignOptimal x ∧ z ∈ P.singleFollowerArgmax x := by
  rw [isSingleFollowerBilevelOptimal_def, isSingleFollowerBilevelFeasible_def, isDesignOptimal_def]
  constructor
  · rintro ⟨⟨hx, hz⟩, hmin⟩
    refine ⟨⟨hx, fun y hy ↦ ?_⟩, hz⟩
    let w := (∑ k, P.scenarioProb k * P.scenarioRecourse k y, fun k ↦ P.optValue k y)
    have hw : w ∈ P.singleFollowerArgmax y := mem_singleFollowerArgmax_optTuple hP y
    have hy_feas : P.IsSingleFollowerBilevelFeasible y w :=
      ⟨(mem_designFeasibleSet_iff_isDesignFeasible P y).mp hy, hw⟩
    have hle : P.singleFollowerObj x z.1 ≤ P.singleFollowerObj y w.1 :=
      hmin ((mem_singleFollowerBilevelFeasibleSet_iff P (y, w)).mpr hy_feas)
    rw [singleFollowerObj_eq_designObjective_of_mem hP hz,
      singleFollowerObj_eq_designObjective_of_mem hP hw] at hle
    exact hle
  · rintro ⟨⟨hx, hmin⟩, hz⟩
    refine ⟨⟨hx, hz⟩, fun p hp ↦ ?_⟩
    obtain ⟨hp1, hp2⟩ :=
      (isSingleFollowerBilevelFeasible_iff P p.1 p.2).mp
        ((mem_singleFollowerBilevelFeasibleSet_iff P p).mp hp)
    have hle : P.designObjective x ≤ P.designObjective p.1 :=
      hmin ((mem_designFeasibleSet_iff_isDesignFeasible P p.1).mpr hp1)
    change P.singleFollowerObj x z.1 ≤ P.singleFollowerObj p.1 p.2.1
    rwa [singleFollowerObj_eq_designObjective_of_mem hP hz,
      singleFollowerObj_eq_designObjective_of_mem hP hp2]

/-- A design decision `x` is design-optimal for a well-formed program if and only if there exists
a single-follower variable `z` making `(x, z)` single-follower bilevel optimal. -/
theorem isDesignOptimal_iff_exists_isSingleFollowerBilevelOptimal
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (x : N → ℝ) :
    P.IsDesignOptimal x ↔ ∃ z, P.IsSingleFollowerBilevelOptimal x z := by
  constructor
  · intro hx
    exact ⟨_, (isSingleFollowerBilevelOptimal_iff_isDesignOptimal hP x _).mpr
      ⟨hx, mem_singleFollowerArgmax_optTuple hP x⟩⟩
  · rintro ⟨z, hz⟩
    exact ((isSingleFollowerBilevelOptimal_iff_isDesignOptimal hP x z).mp hz).1

/-- Exact image identity between the single-follower bilevel feasible objective values and the
integrated design objective values over `P.designFeasibleSet`. -/
theorem singleFollowerObj_image_eq_designObjective_image {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) :
    (fun p ↦ P.singleFollowerObj p.1 p.2.1) '' P.singleFollowerBilevelFeasibleSet =
      P.designObjective '' P.designFeasibleSet := by
  ext r
  simp only [Set.mem_image, mem_singleFollowerBilevelFeasibleSet_iff,
    isSingleFollowerBilevelFeasible_iff, mem_designFeasibleSet_iff_isDesignFeasible]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p.1, hp1, (singleFollowerObj_eq_designObjective_of_mem hP hp2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, (∑ k, P.scenarioProb k * P.scenarioRecourse k x, fun k ↦ P.optValue k x)),
      ⟨hx, mem_singleFollowerArgmax_optTuple hP x⟩,
      singleFollowerObj_eq_designObjective_of_mem hP (mem_singleFollowerArgmax_optTuple hP x)⟩

/-- Exact equality of optimal values (`sInf`) for the single-follower bilevel reformulation and the
integrated MDP design program. -/
theorem sInf_singleFollowerObj_eq_sInf_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) :
    sInf ((fun p ↦ P.singleFollowerObj p.1 p.2.1) '' P.singleFollowerBilevelFeasibleSet) =
      sInf (P.designObjective '' P.designFeasibleSet) :=
  congrArg sInf (singleFollowerObj_image_eq_designObjective_image hP)

/-- The canonical single-follower optimal-value tuple is single-follower bilevel optimal at `x` if
and only if the optimal-value family `fun k ↦ P.optValue k x` is multi-follower bilevel optimal
at `x`. -/
theorem isSingleFollowerBilevelOptimal_optTuple_iff_isBilevelOptimal_optValue
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (x : N → ℝ) :
    P.IsSingleFollowerBilevelOptimal x
        (∑ k, P.scenarioProb k * P.scenarioRecourse k x, fun k ↦ P.optValue k x) ↔
      P.IsBilevelOptimal x (fun k ↦ P.optValue k x) := by
  rw [isSingleFollowerBilevelOptimal_iff_isDesignOptimal hP x _,
    isBilevelOptimal_iff_isDesignOptimal hP x _]
  exact ⟨fun h ↦ ⟨h.1, fun _ ↦ rfl⟩,
    fun h ↦ ⟨h.1, mem_singleFollowerArgmax_optTuple hP x⟩⟩

end SingleFollowerEquivalence

section SingleFollowerCoincidence

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)]
variable [∀ k, Finite (A k)] [∀ k, Nonempty (A k)]

/-- For a well-formed program, the optimistic and pessimistic single-follower bilevel objectives
coincide identically at every design vector `x`. -/
theorem singleFollowerOptimisticObj_eq_pessimisticObj {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.singleFollowerOptimisticObj x = P.singleFollowerPessimisticObj x := by
  let instA : ∀ k, Fintype (A k) := fun k ↦ Fintype.ofFinite (A k)
  obtain ⟨h1, h2⟩ := singleFollowerOptimistic_eq_pessimistic hP x
  rw [singleFollowerOptimisticObj_apply, singleFollowerPessimisticObj_apply, h1, h2]

/-- For a well-formed program, the optimistic single-follower bilevel objective equals the
optimistic multi-follower bilevel objective at every design vector `x`. -/
theorem singleFollowerOptimisticObj_eq_optimisticBilevelObj {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    P.singleFollowerOptimisticObj x = P.optimisticBilevelObj x := by
  let instA : ∀ k, Fintype (A k) := fun k ↦ Fintype.ofFinite (A k)
  rw [singleFollowerOptimisticObj_apply, (singleFollowerOptimistic_eq_pessimistic hP x).1,
    optimisticBilevelObj_eq_designObjective hP x]

/-- A design vector `x` admits a single-follower bilevel-optimal pair `(x, z)` if and only if
it admits a multi-follower bilevel-optimal pair `(x, v)`. -/
theorem exists_isSingleFollowerBilevelOptimal_iff_exists_isBilevelOptimal
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (x : N → ℝ) :
    (∃ z, P.IsSingleFollowerBilevelOptimal x z) ↔ ∃ v, P.IsBilevelOptimal x v := by
  let instA : ∀ k, Fintype (A k) := fun k ↦ Fintype.ofFinite (A k)
  exact (isDesignOptimal_iff_exists_isSingleFollowerBilevelOptimal hP x).symm.trans
    (isDesignOptimal_iff_exists_isBilevelOptimal hP x)

end SingleFollowerCoincidence

end MdpDesignProgram

/-! ### 4. Concrete Witness -/

section Witnesses

/-- Concrete well-formed MDP design program illustrating that two distinct deterministic optimal
decision rules `d₁ ≠ d₂` can both attain the optimal value vector `P.optValue 0 x` while the
Bellman LP argmax `P.bellmanLPArgmax 0 x` remains a singleton. -/
theorem exists_nonunique_optimal_policy_unique_bellmanLPArgmax :
    ∃ (P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (x : Fin 1 → ℝ) (d₁ d₂ : Fin 2 → Fin 2),
      P.WellFormed ∧ P.IsDesignFeasible x ∧ d₁ ≠ d₂ ∧
        P.policyValue 0 d₁ x = P.optValue 0 x ∧
        P.policyValue 0 d₂ x = P.optValue 0 x ∧
        P.bellmanLPArgmax 0 x = {P.optValue 0 x} := by
  let P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
    { designCost := fun _ ↦ 3
      constraintMat := Matrix.of fun _ _ ↦ 1
      constraintRhs := fun _ ↦ 1
      feasibleSet := intPoints (Fin 1)
      intIndices := Set.univ
      scenarioProb := fun _ ↦ 1
      transition := fun _ s a s' ↦
        if s = 0 then
          if a = 0 then (1 / 2 : ℝ) else (if s' = 0 then 3 / 4 else 1 / 4)
        else
          if a = 0 then (if s' = 0 then 1 / 4 else 3 / 4) else (if s' = 1 then 1 else 0)
      costCoeff := fun _ _ a _ ↦ if a = 0 then 1 else -1
      costConst := fun _ _ a ↦ if a = 0 then 1 else 3
      discount := fun _ ↦ 1 / 2
      initDist := fun _ s ↦ if s = 0 then 1 / 3 else 2 / 3 }
  let x : Fin 1 → ℝ := fun _ ↦ 1
  let d₁ : Fin 2 → Fin 2 := fun _ ↦ 0
  let d₂ : Fin 2 → Fin 2 := fun _ ↦ 1
  have hwf : P.WellFormed :=
    { feasible_subset_mixedInt := fun _ hy j _ ↦ mem_intPoints_iff.mp hy j
      scenarioProb_pos := fun _ ↦ zero_lt_one
      sum_scenarioProb_eq_one := by simp [P]
      discount_pos := fun _ ↦ by norm_num [P]
      discount_lt_one := fun _ ↦ by norm_num [P]
      transition_kernel := fun k ↦ by
        rw [ProbabilityTheory.isMDPTransitionKernel_iff]
        intro a
        refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
        · fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [P]
        · fin_cases s <;> fin_cases a <;> norm_num [P, Fin.sum_univ_two]
      initDist_nonneg := fun _ s ↦ by fin_cases s <;> norm_num [P]
      sum_initDist_eq_one := fun _ ↦ by norm_num [P, Fin.sum_univ_two] }
  have hfeas : P.IsDesignFeasible x := by
    rw [MdpDesignProgram.isDesignFeasible_iff]
    refine ⟨?_, ⟨fun _ ↦ 1, funext fun i ↦ by simp [x]⟩⟩
    ext i
    fin_cases i
    simp [P, x, Matrix.mulVec, dotProduct]
  have hcost : ∀ s a : Fin 2, P.immediateCost 0 s a x = 2 := fun s a ↦ by
    rw [MdpDesignProgram.immediateCost_apply, dotProduct]
    fin_cases a <;> simp [P, x] <;> norm_num
  have hopt : P.optValue 0 x = fun _ ↦ 4 := by
    rw [MdpDesignProgram.optValue_def]
    refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt (hwf.transition_kernel 0) _
      (hwf.discount_nonneg 0) (hwf.discount_lt_one 0) ?_).symm
    ext s
    rw [ProbabilityTheory.mdpBellmanValueOp_apply]
    have hd_eq : P.discount 0 = 1 / 2 := rfl
    have hrow : ∀ a : Fin 2, ∑ s' : Fin 2, P.transition 0 s a s' * (4 : ℝ) = 4 := fun a ↦ by
      rw [← Finset.sum_mul, (hwf.transition_kernel 0).sum_eq_one s a, one_mul]
    simp_rw [hcost, hrow, hd_eq]
    norm_num
  have hpol : ∀ d : Fin 2 → Fin 2, P.policyValue 0 d x = fun _ ↦ 4 := fun d ↦ by
    rw [MdpDesignProgram.policyValue_def]
    refine (ProbabilityTheory.eq_mdpPolicyValue_of_fixedPt (hwf.transition_kernel 0) _
      (hwf.discount_nonneg 0) (hwf.discount_lt_one 0)
      (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d) ?_).symm
    ext s
    rw [ProbabilityTheory.mdpPolicyBellmanOp_apply,
      ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix, hcost]
    have hd_eq : P.discount 0 = 1 / 2 := rfl
    have htr : ∀ s' : Fin 2,
        ProbabilityTheory.mdpPolicyTransitionMatrix (P.transition 0)
          (ProbabilityTheory.deterministicPolicyMatrix d) s s' =
        P.transition 0 s (d s) s' :=
      ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix (P.transition 0) d s
    simp_rw [htr, hd_eq]
    rw [← Finset.sum_mul, (hwf.transition_kernel 0).sum_eq_one s (d s), one_mul]
    norm_num
  have hne : d₁ ≠ d₂ := fun h ↦ by
    have h0 := congr_fun h 0
    simp [d₁, d₂] at h0
  exact ⟨P, x, d₁, d₂, hwf, hfeas, hne,
    (hpol d₁).trans hopt.symm, (hpol d₂).trans hopt.symm,
    MdpDesignProgram.bellmanLPArgmax_eq_singleton hwf 0 x⟩

/-- Concrete well-formed MDP design program with two distinct optimal deterministic decision
rules `d₁ ≠ d₂` where both multi-follower and single-follower optimistic and pessimistic bilevel
objectives coincide. -/
theorem exists_nonunique_optimal_policy_bilevel_coincidence :
    ∃ (P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (x : Fin 1 → ℝ) (d₁ d₂ : Fin 2 → Fin 2),
      P.WellFormed ∧ P.IsDesignFeasible x ∧ d₁ ≠ d₂ ∧
        P.policyValue 0 d₁ x = P.optValue 0 x ∧
        P.policyValue 0 d₂ x = P.optValue 0 x ∧
        P.optimisticBilevelObj x = P.pessimisticBilevelObj x ∧
        P.singleFollowerOptimisticObj x = P.singleFollowerPessimisticObj x := by
  obtain ⟨P, x, d₁, d₂, hwf, hfeas, hne, hp1, hp2, _⟩ :=
    exists_nonunique_optimal_policy_unique_bellmanLPArgmax
  exact ⟨P, x, d₁, d₂, hwf, hfeas, hne, hp1, hp2,
    MdpDesignProgram.optimisticBilevelObj_eq_pessimisticBilevelObj hwf x,
    MdpDesignProgram.singleFollowerOptimisticObj_eq_pessimisticObj hwf x⟩

end Witnesses

end Papers.arxiv_2304_03765
