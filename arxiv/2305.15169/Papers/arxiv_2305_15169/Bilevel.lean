/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Ricardo Gázquez, Juan
   Miguel Morales, Salvador Pineda, "The Cooperative Maximal Covering Location Problem with
   ordered partial attractions", arXiv:2305.15169, https://arxiv.org/abs/2305.15169, DOI:
   https://doi.org/10.1016/j.cor.2024.106782. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2305_15169.OrderedMedian

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Bilevel OCMCLP and Single-Level MINLP Reformulation

Bilevel formulation `\eqref{BL1}` and single-level mixed-integer nonlinear programming (MINLP)
reformulation `\eqref{SingleLevelNoLineal}` of the Cooperative Maximal Covering Location Problem
with ordered partial attractions (OCMCLP), together with Proposition 1 and the binary-to-continuous
relaxation of customer covering variables `z_i^{ts}`.

## Main declarations

- **Bilevel and single-level plans**: `Papers.arxiv_2305_15169.BilevelPlan`,
  `Papers.arxiv_2305_15169.BilevelPlan.toLocationPlan`,
  `Papers.arxiv_2305_15169.SingleLevelPlan`,
  `Papers.arxiv_2305_15169.SingleLevelPlan.toLocationPlan`.
- **Feasibility and optimality predicates**: `Papers.arxiv_2305_15169.IsBilevelFeasible`,
  `Papers.arxiv_2305_15169.IsBilevelOptimal`,
  `Papers.arxiv_2305_15169.IsBilevelRelaxedZFeasible`,
  `Papers.arxiv_2305_15169.IsBilevelRelaxedZOptimal`,
  `Papers.arxiv_2305_15169.IsSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.IsSingleLevelOptimal`.
- **Proposition 1**:
  `Papers.arxiv_2305_15169.IsBilevelFeasible.exists_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.exists_isBilevelFeasible_ge_of_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.sSup_isSingleLevelFeasible_eq_sSup_isBilevelFeasible`,
  `Papers.arxiv_2305_15169.isBilevelOptimal_iff_isSingleLevelOptimal_location`,
  `Papers.arxiv_2305_15169.isBilevelOptimal_iff_isBilevelRelaxedZOptimal_location`.

## Source correspondence

Section 2 and Section 3 of
`04_arxiv.tex` (`arXiv:2305.15169`):
- `\eqref{BL1}` (`\eqref{BL1_OF1}`–`\eqref{BL1_sigmabinary}`):
  `Papers.arxiv_2305_15169.BilevelPlan`, `Papers.arxiv_2305_15169.IsBilevelFeasible`,
  `Papers.arxiv_2305_15169.IsBilevelOptimal`.
- `\eqref{SingleLevelNoLineal}`
  (`\eqref{SingleLevelNoLineal_OF}`–`\eqref{SingleLevelNoLineal_zcontinuas}`):
  `Papers.arxiv_2305_15169.SingleLevelPlan`, `Papers.arxiv_2305_15169.IsSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.IsSingleLevelOptimal`.
- Proposition 1: relaxation inclusion, objective supremum
  equality, `(x, z)` optimal solution-set equivalence, and continuous-`z` equivalence in
  `\eqref{BL1}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

/-! ### 1. Bilevel OCMCLP and relaxed-`z` formulations -/

section BilevelDefs

/-- Decision variables `(x, z, u, U)` of the bilevel OCMCLP formulation. -/
@[ext]
structure BilevelPlan {I S : Type*} (inst : OcmclpInstance I S) where
  /-- Binary facility location/type variables `x_{jk}^t`. -/
  x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ
  /-- Customer coverage decisions `z_i^{ts}`. -/
  z : I → Fin inst.numPeriods → S → ℝ
  /-- Partial attraction variables `u_{ij}^{ts}`. -/
  u : I → Fin inst.numLocations → Fin inst.numPeriods → S → ℝ
  /-- Total ordered attraction variables `U_i^{ts}`. -/
  U : I → Fin inst.numPeriods → S → ℝ

/-- Forget auxiliary variables `(u, U)` to recover the first-level `(x, z)` plan. -/
def BilevelPlan.toLocationPlan {I S : Type*} {inst : OcmclpInstance I S}
    (p : BilevelPlan inst) : LocationPlan inst :=
  ⟨p.x, p.z⟩

theorem BilevelPlan.toLocationPlan_def {I S : Type*} {inst : OcmclpInstance I S}
    (p : BilevelPlan inst) :
    p.toLocationPlan = ⟨p.x, p.z⟩ := rfl

@[simp, grind =]
theorem BilevelPlan.toLocationPlan_x {I S : Type*} {inst : OcmclpInstance I S}
    (p : BilevelPlan inst) : p.toLocationPlan.x = p.x := rfl

@[simp, grind =]
theorem BilevelPlan.toLocationPlan_z {I S : Type*} {inst : OcmclpInstance I S}
    (p : BilevelPlan inst) : p.toLocationPlan.z = p.z := rfl

/-- Existence of a maximizer among binary assignment matrices for arbitrary weights `lam` and
partial attractions `u`. -/
theorem exists_isGreatest_isBinaryAssignment {n : ℕ} (lam u : Fin n → ℝ) :
    ∃ U : ℝ, IsGreatest
      (assignmentWeightedSum lam u '' {σ | IsBinaryAssignment σ}) U := by
  obtain ⟨π₀, -, hmax⟩ := Finset.univ.exists_max_image
    (fun π : Equiv.Perm (Fin n) ↦ assignmentWeightedSum lam u (permAssignment π))
    Finset.univ_nonempty
  refine ⟨assignmentWeightedSum lam u (permAssignment π₀),
    ⟨permAssignment π₀, isBinaryAssignment_permAssignment π₀, rfl⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨π, rfl⟩ := (isBinaryAssignment_iff_exists_perm σ).mp hσ
  exact hmax π (Finset.mem_univ π)

/-- Feasibility for the bilevel OCMCLP model: first-level location feasibility, binary
coverage `z_i^{ts}`, threshold `T_i^{ts} z_i^{ts} ≤ U_i^{ts} z_i^{ts}`, induced partial
attractions, and inner maximization over `IsBinaryAssignment`. -/
def IsBilevelFeasible {I S : Type*} (inst : OcmclpInstance I S) (p : BilevelPlan inst) : Prop :=
  IsLocationFeasible inst p.x ∧
  (∀ i t s, inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s) ∧
  (∀ i t s, IsBinary (p.z i t s)) ∧
  (∀ i j t s, p.u i j t s = partialAttraction inst p.x i j t s) ∧
  (∀ i t s, IsGreatest
    (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
      {σ | IsBinaryAssignment σ})
    (p.U i t s))

theorem isBilevelFeasible_def {I S : Type*} (inst : OcmclpInstance I S) (p : BilevelPlan inst) :
    IsBilevelFeasible inst p =
      (IsLocationFeasible inst p.x ∧
       (∀ i t s, inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s) ∧
       (∀ i t s, IsBinary (p.z i t s)) ∧
       (∀ i j t s, p.u i j t s = partialAttraction inst p.x i j t s) ∧
       (∀ i t s, IsGreatest
         (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
           {σ | IsBinaryAssignment σ})
         (p.U i t s))) := rfl

@[simp, grind =]
theorem isBilevelFeasible_iff {I S : Type*} (inst : OcmclpInstance I S) (p : BilevelPlan inst) :
    IsBilevelFeasible inst p ↔
      IsLocationFeasible inst p.x ∧
      (∀ i t s, inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s) ∧
      (∀ i t s, IsBinary (p.z i t s)) ∧
      (∀ i j t s, p.u i j t s = partialAttraction inst p.x i j t s) ∧
      (∀ i t s, IsGreatest
        (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
          {σ | IsBinaryAssignment σ})
        (p.U i t s)) := Iff.rfl

section BilevelFeasibleAPI

variable {I S : Type*} {inst : OcmclpInstance I S} {p : BilevelPlan inst}

theorem IsBilevelFeasible.locationFeasible (hp : IsBilevelFeasible inst p) :
    IsLocationFeasible inst p.x := hp.1

theorem IsBilevelFeasible.covering_le (hp : IsBilevelFeasible inst p) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s := hp.2.1 i t s

theorem IsBilevelFeasible.z_binary (hp : IsBilevelFeasible inst p) (i : I)
    (t : Fin inst.numPeriods) (s : S) : IsBinary (p.z i t s) := hp.2.2.1 i t s

theorem IsBilevelFeasible.u_eq (hp : IsBilevelFeasible inst p) (i : I) (j : Fin inst.numLocations)
    (t : Fin inst.numPeriods) (s : S) :
    p.u i j t s = partialAttraction inst p.x i j t s := hp.2.2.2.1 i j t s

theorem IsBilevelFeasible.U_isGreatest (hp : IsBilevelFeasible inst p) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    IsGreatest
      (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
        {σ | IsBinaryAssignment σ})
      (p.U i t s) := hp.2.2.2.2 i t s

/-- Under antitone OMf weights, every bilevel-feasible `p.U i t s` equals
`orderedMedian (inst.omfWeight i) (fun j ↦ p.u i j t s)`. -/
theorem IsBilevelFeasible.U_eq_orderedMedian (hp : IsBilevelFeasible inst p)
    (hanti : HasAntitoneOmfWeight inst) (i : I) (t : Fin inst.numPeriods) (s : S) :
    p.U i t s = orderedMedian (inst.omfWeight i) (fun j ↦ p.u i j t s) :=
  (hp.U_isGreatest i t s).csSup_eq.symm.trans
    (sSup_isBinaryAssignment_eq_orderedMedian (hanti i) (fun j ↦ p.u i j t s))

end BilevelFeasibleAPI

/-- Optimality for the bilevel OCMCLP model maximizing `coveringObjective` over
`IsBilevelFeasible`. -/
def IsBilevelOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) : Prop :=
  IsBilevelFeasible inst p ∧
    ∀ p' : BilevelPlan inst, IsBilevelFeasible inst p' →
      coveringObjective inst p'.z ≤ coveringObjective inst p.z

theorem isBilevelOptimal_def {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) :
    IsBilevelOptimal inst p =
      (IsBilevelFeasible inst p ∧
        ∀ p' : BilevelPlan inst, IsBilevelFeasible inst p' →
          coveringObjective inst p'.z ≤ coveringObjective inst p.z) := rfl

@[simp, grind =]
theorem isBilevelOptimal_iff {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) :
    IsBilevelOptimal inst p ↔
      IsBilevelFeasible inst p ∧
        ∀ p' : BilevelPlan inst, IsBilevelFeasible inst p' →
          coveringObjective inst p'.z ≤ coveringObjective inst p.z := Iff.rfl

/-- Bilevel OCMCLP feasibility with continuous relaxation `z_i^{ts} ∈ [0, 1]`. -/
def IsBilevelRelaxedZFeasible {I S : Type*} (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) : Prop :=
  IsLocationFeasible inst p.x ∧
  (∀ i t s, inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s) ∧
  (∀ i t s, p.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i j t s, p.u i j t s = partialAttraction inst p.x i j t s) ∧
  (∀ i t s, IsGreatest
    (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
      {σ | IsBinaryAssignment σ})
    (p.U i t s))

theorem isBilevelRelaxedZFeasible_def {I S : Type*} (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) :
    IsBilevelRelaxedZFeasible inst p =
      (IsLocationFeasible inst p.x ∧
       (∀ i t s, inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s) ∧
       (∀ i t s, p.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ i j t s, p.u i j t s = partialAttraction inst p.x i j t s) ∧
       (∀ i t s, IsGreatest
         (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
           {σ | IsBinaryAssignment σ})
         (p.U i t s))) := rfl

@[simp, grind =]
theorem isBilevelRelaxedZFeasible_iff {I S : Type*} (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) :
    IsBilevelRelaxedZFeasible inst p ↔
      IsLocationFeasible inst p.x ∧
      (∀ i t s, inst.threshold i t s * p.z i t s ≤ p.U i t s * p.z i t s) ∧
      (∀ i t s, p.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j t s, p.u i j t s = partialAttraction inst p.x i j t s) ∧
      (∀ i t s, IsGreatest
        (assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) ''
          {σ | IsBinaryAssignment σ})
        (p.U i t s)) := Iff.rfl

/-- Every bilevel-feasible plan is feasible for the continuous-`z` bilevel relaxation. -/
theorem IsBilevelFeasible.isBilevelRelaxedZFeasible {I S : Type*} {inst : OcmclpInstance I S}
    {p : BilevelPlan inst} (hp : IsBilevelFeasible inst p) :
    IsBilevelRelaxedZFeasible inst p :=
  ⟨hp.1, hp.2.1, fun i t s ↦ (hp.2.2.1 i t s).mem_Icc, hp.2.2.2.1, hp.2.2.2.2⟩

/-- Optimality for the continuous-`z` relaxation of the bilevel OCMCLP model. -/
def IsBilevelRelaxedZOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (p : BilevelPlan inst) : Prop :=
  IsBilevelRelaxedZFeasible inst p ∧
    ∀ p' : BilevelPlan inst, IsBilevelRelaxedZFeasible inst p' →
      coveringObjective inst p'.z ≤ coveringObjective inst p.z

theorem isBilevelRelaxedZOptimal_def {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (p : BilevelPlan inst) :
    IsBilevelRelaxedZOptimal inst p =
      (IsBilevelRelaxedZFeasible inst p ∧
        ∀ p' : BilevelPlan inst, IsBilevelRelaxedZFeasible inst p' →
          coveringObjective inst p'.z ≤ coveringObjective inst p.z) := rfl

@[simp, grind =]
theorem isBilevelRelaxedZOptimal_iff {I S : Type*} [Fintype I] [Fintype S]
    (inst : OcmclpInstance I S) (p : BilevelPlan inst) :
    IsBilevelRelaxedZOptimal inst p ↔
      IsBilevelRelaxedZFeasible inst p ∧
        ∀ p' : BilevelPlan inst, IsBilevelRelaxedZFeasible inst p' →
          coveringObjective inst p'.z ≤ coveringObjective inst p.z := Iff.rfl

end BilevelDefs

/-! ### 2. Single-level MINLP formulation `\eqref{SingleLevelNoLineal}` -/

section SingleLevelDefs

/-- Decision variables `(x, z, u, U, σ)` of the single-level MINLP OCMCLP formulation. -/
@[ext]
structure SingleLevelPlan {I S : Type*} (inst : OcmclpInstance I S) where
  /-- Binary facility location/type variables `x_{jk}^t`. -/
  x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ
  /-- Customer coverage decisions `z_i^{ts}`. -/
  z : I → Fin inst.numPeriods → S → ℝ
  /-- Partial attraction variables `u_{ij}^{ts}`. -/
  u : I → Fin inst.numLocations → Fin inst.numPeriods → S → ℝ
  /-- Total ordered attraction variables `U_i^{ts}`. -/
  U : I → Fin inst.numPeriods → S → ℝ
  /-- Doubly-substochastic assignment matrices `σ_{ijr}^{ts}`. -/
  σ : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ

/-- Forget `(u, U, σ)` to recover the first-level `(x, z)` decision pair. -/
def SingleLevelPlan.toLocationPlan {I S : Type*} {inst : OcmclpInstance I S}
    (q : SingleLevelPlan inst) : LocationPlan inst :=
  ⟨q.x, q.z⟩

theorem SingleLevelPlan.toLocationPlan_def {I S : Type*} {inst : OcmclpInstance I S}
    (q : SingleLevelPlan inst) :
    q.toLocationPlan = ⟨q.x, q.z⟩ := rfl

@[simp, grind =]
theorem SingleLevelPlan.toLocationPlan_x {I S : Type*} {inst : OcmclpInstance I S}
    (q : SingleLevelPlan inst) : q.toLocationPlan.x = q.x := rfl

@[simp, grind =]
theorem SingleLevelPlan.toLocationPlan_z {I S : Type*} {inst : OcmclpInstance I S}
    (q : SingleLevelPlan inst) : q.toLocationPlan.z = q.z := rfl

/-- Feasibility for the single-level MINLP formulation using doubly-substochastic assignment
matrices `σ` and continuous coverage `z_i^{ts} ∈ [0, 1]`. -/
def IsSingleLevelFeasible {I S : Type*} (inst : OcmclpInstance I S)
    (q : SingleLevelPlan inst) : Prop :=
  IsLocationFeasible inst q.x ∧
  (∀ i j t s, q.u i j t s = partialAttraction inst q.x i j t s) ∧
  (∀ i t s, inst.threshold i t s * q.z i t s ≤ q.U i t s * q.z i t s) ∧
  (∀ i t s, q.U i t s =
    assignmentWeightedSum (inst.omfWeight i) (fun j ↦ q.u i j t s) (q.σ i t s)) ∧
  (∀ i t s, IsSubstochasticAssignment (q.σ i t s)) ∧
  (∀ i t s, q.z i t s ∈ Set.Icc (0 : ℝ) 1)

theorem isSingleLevelFeasible_def {I S : Type*} (inst : OcmclpInstance I S)
    (q : SingleLevelPlan inst) :
    IsSingleLevelFeasible inst q =
      (IsLocationFeasible inst q.x ∧
       (∀ i j t s, q.u i j t s = partialAttraction inst q.x i j t s) ∧
       (∀ i t s, inst.threshold i t s * q.z i t s ≤ q.U i t s * q.z i t s) ∧
       (∀ i t s, q.U i t s =
         assignmentWeightedSum (inst.omfWeight i) (fun j ↦ q.u i j t s) (q.σ i t s)) ∧
       (∀ i t s, IsSubstochasticAssignment (q.σ i t s)) ∧
       (∀ i t s, q.z i t s ∈ Set.Icc (0 : ℝ) 1)) := rfl

@[simp, grind =]
theorem isSingleLevelFeasible_iff {I S : Type*} (inst : OcmclpInstance I S)
    (q : SingleLevelPlan inst) :
    IsSingleLevelFeasible inst q ↔
      IsLocationFeasible inst q.x ∧
      (∀ i j t s, q.u i j t s = partialAttraction inst q.x i j t s) ∧
      (∀ i t s, inst.threshold i t s * q.z i t s ≤ q.U i t s * q.z i t s) ∧
      (∀ i t s, q.U i t s =
        assignmentWeightedSum (inst.omfWeight i) (fun j ↦ q.u i j t s) (q.σ i t s)) ∧
      (∀ i t s, IsSubstochasticAssignment (q.σ i t s)) ∧
      (∀ i t s, q.z i t s ∈ Set.Icc (0 : ℝ) 1) := Iff.rfl

section SingleLevelFeasibleAPI

variable {I S : Type*} {inst : OcmclpInstance I S} {q : SingleLevelPlan inst}

theorem IsSingleLevelFeasible.locationFeasible (hq : IsSingleLevelFeasible inst q) :
    IsLocationFeasible inst q.x := hq.1

theorem IsSingleLevelFeasible.u_eq (hq : IsSingleLevelFeasible inst q) (i : I)
    (j : Fin inst.numLocations) (t : Fin inst.numPeriods) (s : S) :
    q.u i j t s = partialAttraction inst q.x i j t s := hq.2.1 i j t s

theorem IsSingleLevelFeasible.covering_le (hq : IsSingleLevelFeasible inst q) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    inst.threshold i t s * q.z i t s ≤ q.U i t s * q.z i t s := hq.2.2.1 i t s

theorem IsSingleLevelFeasible.U_eq (hq : IsSingleLevelFeasible inst q) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    q.U i t s = assignmentWeightedSum (inst.omfWeight i) (fun j ↦ q.u i j t s) (q.σ i t s) :=
  hq.2.2.2.1 i t s

theorem IsSingleLevelFeasible.sigma_substochastic (hq : IsSingleLevelFeasible inst q) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    IsSubstochasticAssignment (q.σ i t s) := hq.2.2.2.2.1 i t s

theorem IsSingleLevelFeasible.z_mem_Icc (hq : IsSingleLevelFeasible inst q) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    q.z i t s ∈ Set.Icc (0 : ℝ) 1 := hq.2.2.2.2.2 i t s

/-- Under nonnegative attractions and nonnegative antitone OMf weights, every single-level
feasible `q.U i t s` is bounded above by `orderedMedian`. -/
theorem IsSingleLevelFeasible.U_le_orderedMedian (hq : IsSingleLevelFeasible inst q)
    (ha : HasNonnegAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (i : I) (t : Fin inst.numPeriods) (s : S) :
    q.U i t s ≤ orderedMedian (inst.omfWeight i) (fun j ↦ q.u i j t s) := by
  rw [hq.U_eq i t s]
  refine assignmentWeightedSum_le_orderedMedian_of_isSubstochasticAssignment
    (hlam0 i) (hanti i) (fun j ↦ ?_) (hq.sigma_substochastic i t s)
  rw [hq.u_eq i j t s]
  exact partialAttraction_nonneg ha hq.locationFeasible.x_nonneg i j t s

end SingleLevelFeasibleAPI

/-- Optimality for the single-level MINLP OCMCLP formulation. -/
def IsSingleLevelOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (q : SingleLevelPlan inst) : Prop :=
  IsSingleLevelFeasible inst q ∧
    ∀ q' : SingleLevelPlan inst, IsSingleLevelFeasible inst q' →
      coveringObjective inst q'.z ≤ coveringObjective inst q.z

theorem isSingleLevelOptimal_def {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (q : SingleLevelPlan inst) :
    IsSingleLevelOptimal inst q =
      (IsSingleLevelFeasible inst q ∧
        ∀ q' : SingleLevelPlan inst, IsSingleLevelFeasible inst q' →
          coveringObjective inst q'.z ≤ coveringObjective inst q.z) := rfl

@[simp, grind =]
theorem isSingleLevelOptimal_iff {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (q : SingleLevelPlan inst) :
    IsSingleLevelOptimal inst q ↔
      IsSingleLevelFeasible inst q ∧
        ∀ q' : SingleLevelPlan inst, IsSingleLevelFeasible inst q' →
          coveringObjective inst q'.z ≤ coveringObjective inst q.z := Iff.rfl

end SingleLevelDefs

/-! ### 3. Proposition 1 and continuous-`z` equivalence -/

section Proposition1

/-- Strict increase of `coveringObjective` when increasing one entry `z i₀ t₀ s₀` under strictly
positive class weight `0 < inst.weight i₀ t₀` and nonempty scenario set. -/
theorem coveringObjective_lt_of_lt {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    {inst : OcmclpInstance I S} (hw : HasNonnegWeight inst)
    {z₁ z₂ : I → Fin inst.numPeriods → S → ℝ}
    (hle : ∀ i t s, z₁ i t s ≤ z₂ i t s)
    {i₀ : I} {t₀ : Fin inst.numPeriods} {s₀ : S}
    (hposw : 0 < inst.weight i₀ t₀) (hlt : z₁ i₀ t₀ s₀ < z₂ i₀ t₀ s₀) :
    coveringObjective inst z₁ < coveringObjective inst z₂ := by
  simp only [coveringObjective_apply]
  refine Finset.sum_lt_sum (fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s _ ↦ hle i t s) (by positivity)) (hw i t)
  · refine ⟨t₀, Finset.mem_univ t₀, Finset.sum_lt_sum (fun i _ ↦ ?_) ?_⟩
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ ↦ hle i t₀ s) (by positivity)) (hw i t₀)
    · refine ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left ?_ hposw⟩
      have hcardPos : (0 : ℝ) < 1 / (Fintype.card S : ℝ) :=
        div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
      refine mul_lt_mul_of_pos_left ?_ hcardPos
      exact Finset.sum_lt_sum (fun s _ ↦ hle i₀ t₀ s) ⟨s₀, Finset.mem_univ s₀, hlt⟩

/-- Every feasible plan `p` of the continuous-`z` bilevel relaxation extends to a single-level
MINLP feasible plan `q` with `q.toLocationPlan = p.toLocationPlan`. -/
theorem IsBilevelRelaxedZFeasible.exists_isSingleLevelFeasible {I S : Type*}
    {inst : OcmclpInstance I S} {p : BilevelPlan inst} (hp : IsBilevelRelaxedZFeasible inst p) :
    ∃ q : SingleLevelPlan inst,
      IsSingleLevelFeasible inst q ∧ q.toLocationPlan = p.toLocationPlan := by
  classical
  have hex : ∀ i t s, ∃ σ₀, IsBinaryAssignment σ₀ ∧
      assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) σ₀ = p.U i t s := by
    intro i t s
    obtain ⟨σ₀, hσ₀, hEq⟩ := (hp.2.2.2.2 i t s).1
    exact ⟨σ₀, hσ₀, hEq⟩
  let σ : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s ↦ Classical.choose (hex i t s)
  refine ⟨⟨p.x, p.z, p.u, p.U, σ⟩,
    ⟨hp.1, hp.2.2.2.1, hp.2.1, fun i t s ↦ (Classical.choose_spec (hex i t s)).2.symm,
      fun i t s ↦ (Classical.choose_spec (hex i t s)).1.isSubstochasticAssignment, hp.2.2.1⟩,
    rfl⟩

/-- Every bilevel-feasible plan `p` lifts to a single-level MINLP feasible plan `q` with
`q.toLocationPlan = p.toLocationPlan`. -/
theorem IsBilevelFeasible.exists_isSingleLevelFeasible {I S : Type*}
    {inst : OcmclpInstance I S} {p : BilevelPlan inst} (hp : IsBilevelFeasible inst p) :
    ∃ q : SingleLevelPlan inst,
      IsSingleLevelFeasible inst q ∧ q.toLocationPlan = p.toLocationPlan :=
  hp.isBilevelRelaxedZFeasible.exists_isSingleLevelFeasible

/-- Explicit canonical single-level lifting of a bilevel plan under `HasAntitoneOmfWeight inst`,
using `sortDescAssignment` at every `(i, t, s)`. -/
theorem IsBilevelFeasible.isSingleLevelFeasible_sortDesc {I S : Type*}
    {inst : OcmclpInstance I S} (hanti : HasAntitoneOmfWeight inst) {p : BilevelPlan inst}
    (hp : IsBilevelFeasible inst p) :
    IsSingleLevelFeasible inst
      ⟨p.x, p.z, p.u, p.U, fun i t s ↦ sortDescAssignment (fun j ↦ p.u i j t s)⟩ := by
  refine ⟨hp.locationFeasible, hp.u_eq, hp.covering_le, fun i t s ↦ ?_, fun i t s ↦
    (isOrderedAssignment_sortDescAssignment
      (fun j ↦ p.u i j t s)).isBinaryAssignment.isSubstochasticAssignment,
    fun i t s ↦ (hp.z_binary i t s).mem_Icc⟩
  dsimp only
  rw [hp.U_eq_orderedMedian hanti i t s, assignmentWeightedSum_sortDescAssignment]

/-- Given a first-level `x` satisfying `IsLocationFeasible inst x` and any binary `z` obeying
`T_i^{ts} z_i^{ts} ≤ Φ_{λ_i}(u_i^{ts}) z_i^{ts}`, there exists a bilevel-feasible completion `p`
with `p.toLocationPlan = ⟨x, z⟩`. -/
theorem exists_isBilevelFeasible_of_le_orderedMedian {I S : Type*} {inst : OcmclpInstance I S}
    (hanti : HasAntitoneOmfWeight inst)
    {x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ}
    (hx : IsLocationFeasible inst x) {z : I → Fin inst.numPeriods → S → ℝ}
    (hzbin : ∀ i t s, IsBinary (z i t s))
    (hcov : ∀ i t s,
      inst.threshold i t s * z i t s ≤
        orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst x i j t s) * z i t s) :
    ∃ p : BilevelPlan inst, IsBilevelFeasible inst p ∧ p.toLocationPlan = ⟨x, z⟩ := by
  refine ⟨⟨x, z, fun i j t s ↦ partialAttraction inst x i j t s,
      fun i t s ↦ orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst x i j t s)⟩,
    ⟨hx, hcov, hzbin, fun _ _ _ _ ↦ rfl, fun i t s ↦ ?_⟩, rfl⟩
  refine ⟨⟨sortDescAssignment (fun j ↦ partialAttraction inst x i j t s),
    (isOrderedAssignment_sortDescAssignment _).isBinaryAssignment,
    assignmentWeightedSum_sortDescAssignment _ _⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact assignmentWeightedSum_le_orderedMedian_of_isBinaryAssignment (hanti i) hσ

/-- Under nonnegative attractions and nonnegative antitone OMf weights, every single-level
feasible plan `q` induces a bilevel-feasible plan `p` with `p.x = q.x` and `q.z ≤ p.z`. -/
theorem exists_isBilevelFeasible_ge_of_isSingleLevelFeasible {I S : Type*}
    {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    {q : SingleLevelPlan inst} (hq : IsSingleLevelFeasible inst q) :
    ∃ p : BilevelPlan inst, IsBilevelFeasible inst p ∧ p.x = q.x ∧
      ∀ i t s, q.z i t s ≤ p.z i t s := by
  classical
  let Umax : I → Fin inst.numPeriods → S → ℝ := fun i t s ↦
    orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst q.x i j t s)
  let zmax : I → Fin inst.numPeriods → S → ℝ := fun i t s ↦
    if inst.threshold i t s ≤ Umax i t s then 1 else 0
  have hcov : ∀ i t s, inst.threshold i t s * zmax i t s ≤ Umax i t s * zmax i t s := by
    intro i t s
    dsimp [zmax]
    split_ifs with hle
    · linarith
    · simp
  obtain ⟨p, hp, hloc⟩ := exists_isBilevelFeasible_of_le_orderedMedian hanti hq.locationFeasible
    (fun _ _ _ ↦ isBinary_ite _) hcov
  have hpx : p.x = q.x := congrArg LocationPlan.x hloc
  have hpz : p.z = zmax := congrArg LocationPlan.z hloc
  refine ⟨p, hp, hpx, fun i t s ↦ ?_⟩
  rw [hpz]
  dsimp [zmax]
  split_ifs with hle
  · exact (hq.z_mem_Icc i t s).2
  · have hUle : q.U i t s ≤ Umax i t s := by
      have h := hq.U_le_orderedMedian ha hlam0 hanti i t s
      simpa [Umax, hq.u_eq] using h
    have hlt : q.U i t s < inst.threshold i t s := lt_of_le_of_lt hUle (not_le.mp hle)
    have hqcov := hq.covering_le i t s
    have hz0 : q.z i t s ≤ 0 := by nlinarith [(hq.z_mem_Icc i t s).1]
    exact hz0

/-- Under nonnegative attractions, nonnegative antitone OMf weights, and nonnegative customer
weights, the bilevel model and single-level MINLP share the same optimal objective supremum. -/
theorem sSup_isSingleLevelFeasible_eq_sSup_isBilevelFeasible {I S : Type*} [Fintype I] [Fintype S]
    {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    (hw : HasNonnegWeight inst) :
    sSup ((fun q : SingleLevelPlan inst ↦ coveringObjective inst q.z) ''
        {q | IsSingleLevelFeasible inst q}) =
      sSup ((fun p : BilevelPlan inst ↦ coveringObjective inst p.z) ''
        {p | IsBilevelFeasible inst p}) := by
  by_cases hneB : {p : BilevelPlan inst | IsBilevelFeasible inst p}.Nonempty
  · have hneS : {q : SingleLevelPlan inst | IsSingleLevelFeasible inst q}.Nonempty := by
      obtain ⟨p, hp⟩ := hneB
      obtain ⟨q, hq, -⟩ := hp.exists_isSingleLevelFeasible
      exact ⟨q, hq⟩
    have hbddB : BddAbove ((fun p : BilevelPlan inst ↦ coveringObjective inst p.z) ''
        {p | IsBilevelFeasible inst p}) := by
      refine ⟨∑ t : Fin inst.numPeriods, ∑ i : I, inst.weight i t, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact coveringObjective_le_of_le_one hw fun i t s ↦ (hp.z_binary i t s).le_one
    have hbddS : BddAbove ((fun q : SingleLevelPlan inst ↦ coveringObjective inst q.z) ''
        {q | IsSingleLevelFeasible inst q}) := by
      refine ⟨∑ t : Fin inst.numPeriods, ∑ i : I, inst.weight i t, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact coveringObjective_le_of_le_one hw fun i t s ↦ (hq.z_mem_Icc i t s).2
    refine le_antisymm ?_ ?_
    · refine csSup_le (hneS.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, -, hle⟩ :=
        exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq
      dsimp only
      exact (coveringObjective_mono hw hle).trans (le_csSup hbddB ⟨p, hp, rfl⟩)
    · refine csSup_le (hneB.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hloc⟩ := hp.exists_isSingleLevelFeasible
      have hz : q.z = p.z := congrArg LocationPlan.z hloc
      dsimp only
      rw [← hz]
      exact le_csSup hbddS ⟨q, hq, rfl⟩
  · have hneS : ¬ {q : SingleLevelPlan inst | IsSingleLevelFeasible inst q}.Nonempty := by
      rintro ⟨q, hq⟩
      obtain ⟨p, hp, -⟩ := exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq
      exact hneB ⟨p, hp⟩
    have hEB : {p : BilevelPlan inst | IsBilevelFeasible inst p} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hneB
    have hES : {q : SingleLevelPlan inst | IsSingleLevelFeasible inst q} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hneS
    rw [hES, hEB, Set.image_empty, Set.image_empty]

private lemma isBinary_z_of_cov_le_of_maximal {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    {inst : OcmclpInstance I S} (hwpos : HasPosWeight inst)
    {z : I → Fin inst.numPeriods → S → ℝ} {U : I → Fin inst.numPeriods → S → ℝ}
    (hzIcc : ∀ i t s, z i t s ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ i t s, inst.threshold i t s * z i t s ≤ U i t s * z i t s)
    (hmax : ∀ z' : I → Fin inst.numPeriods → S → ℝ,
      (∀ i t s, inst.threshold i t s * z' i t s ≤ U i t s * z' i t s) →
      (∀ i t s, z' i t s ∈ Set.Icc (0 : ℝ) 1) →
      coveringObjective inst z' ≤ coveringObjective inst z) :
    ∀ i t s, IsBinary (z i t s) := by
  classical
  intro i₀ t₀ s₀
  have hIcc := hzIcc i₀ t₀ s₀
  by_contra hnb
  have hposz : 0 < z i₀ t₀ s₀ :=
    lt_of_le_of_ne hIcc.1 (fun h0 ↦ hnb (Or.inl h0.symm))
  have hlt1 : z i₀ t₀ s₀ < 1 :=
    lt_of_le_of_ne hIcc.2 (fun h1 ↦ hnb (Or.inr h1))
  let z' : I → Fin inst.numPeriods → S → ℝ :=
    fun i t s ↦ if i = i₀ ∧ t = t₀ ∧ s = s₀ then 1 else z i t s
  have hcov' : ∀ i t s, inst.threshold i t s * z' i t s ≤ U i t s * z' i t s := fun i t s ↦ by
    dsimp [z']
    split_ifs with h
    · rw [h.1, h.2.1, h.2.2]
      have hcov0 := hcov i₀ t₀ s₀
      have hTU : inst.threshold i₀ t₀ s₀ ≤ U i₀ t₀ s₀ :=
        le_of_mul_le_mul_right (by simpa [mul_comm] using hcov0) hposz
      simpa using hTU
    · exact hcov i t s
  have hzIcc' : ∀ i t s, z' i t s ∈ Set.Icc (0 : ℝ) 1 := fun i t s ↦ by
    dsimp [z']
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hzIcc i t s
  have hle : ∀ i t s, z i t s ≤ z' i t s := fun i t s ↦ by
    dsimp [z']
    split_ifs
    · exact (hzIcc i t s).2
    · exact le_rfl
  have hlt_entry : z i₀ t₀ s₀ < z' i₀ t₀ s₀ := by
    dsimp [z']
    simpa using hlt1
  have hobjlt : coveringObjective inst z < coveringObjective inst z' :=
    coveringObjective_lt_of_lt (i₀ := i₀) (t₀ := t₀) (s₀ := s₀) hwpos.hasNonnegWeight hle
      (hwpos i₀ t₀) hlt_entry
  exact (not_le_of_gt hobjlt) (hmax z' hcov' hzIcc')

/-- If `q` is optimal for the single-level MINLP under nonnegative attractions, nonnegative
antitone OMf weights, positive customer weights, and nonempty scenarios, then `q.toLocationPlan`
lifts to a bilevel-feasible plan. -/
theorem IsSingleLevelOptimal.exists_isBilevelFeasible {I S : Type*} [Fintype I] [Fintype S]
    [Nonempty S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    (hwpos : HasPosWeight inst) {q : SingleLevelPlan inst} (hq : IsSingleLevelOptimal inst q) :
    ∃ p : BilevelPlan inst, IsBilevelFeasible inst p ∧ p.toLocationPlan = q.toLocationPlan := by
  have hfeas := hq.1
  have hzbin : ∀ i t s, IsBinary (q.z i t s) :=
    isBinary_z_of_cov_le_of_maximal hwpos hfeas.z_mem_Icc hfeas.covering_le fun z' hcov' hz' ↦
      hq.2 ⟨q.x, z', q.u, q.U, q.σ⟩
        ⟨hfeas.locationFeasible, hfeas.u_eq, hcov', hfeas.U_eq, hfeas.sigma_substochastic, hz'⟩
  have hcov : ∀ i t s,
      inst.threshold i t s * q.z i t s ≤
        orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst q.x i j t s) *
          q.z i t s := fun i t s ↦ by
    have h1 := hfeas.covering_le i t s
    have h2 : q.U i t s ≤
        orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst q.x i j t s) := by
      have h := hfeas.U_le_orderedMedian ha hlam0 hanti i t s
      simpa [hfeas.u_eq] using h
    have h3 : q.U i t s * q.z i t s ≤
        orderedMedian (inst.omfWeight i) (fun j ↦ partialAttraction inst q.x i j t s) *
          q.z i t s :=
      mul_le_mul_of_nonneg_right h2 (hfeas.z_mem_Icc i t s).1
    exact h1.trans h3
  exact exists_isBilevelFeasible_of_le_orderedMedian hanti hfeas.locationFeasible hzbin hcov

/-- Under nonnegative attractions, nonnegative antitone OMf weights, positive customer weights,
and nonempty scenarios, a location-coverage pair `lp = (x, z)` extends to an optimal bilevel plan
iff it extends to an optimal single-level MINLP plan. -/
theorem isBilevelOptimal_iff_isSingleLevelOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    [Nonempty S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hlam0 : HasNonnegOmfWeight inst) (hanti : HasAntitoneOmfWeight inst)
    (hwpos : HasPosWeight inst) (lp : LocationPlan inst) :
    (∃ p : BilevelPlan inst, IsBilevelOptimal inst p ∧ p.toLocationPlan = lp) ↔
      (∃ q : SingleLevelPlan inst, IsSingleLevelOptimal inst q ∧ q.toLocationPlan = lp) := by
  constructor
  · rintro ⟨p, ⟨hp, hpmax⟩, hloc⟩
    obtain ⟨q, hq, hqloc⟩ := hp.exists_isSingleLevelFeasible
    refine ⟨q, ⟨hq, fun q' hq' ↦ ?_⟩, hqloc.trans hloc⟩
    obtain ⟨p', hp', -, hle⟩ :=
      exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq'
    have hqz : q.z = p.z := congrArg LocationPlan.z hqloc
    rw [hqz]
    exact (coveringObjective_mono hwpos.hasNonnegWeight hle).trans (hpmax p' hp')
  · rintro ⟨q, hq, hloc⟩
    obtain ⟨p, hp, hploc⟩ := hq.exists_isBilevelFeasible ha hlam0 hanti hwpos
    refine ⟨p, ⟨hp, fun p' hp' ↦ ?_⟩, hploc.trans hloc⟩
    obtain ⟨q', hq', hq'loc⟩ := hp'.exists_isSingleLevelFeasible
    have hpz : p.z = q.z := congrArg LocationPlan.z hploc
    have hq'z : q'.z = p'.z := congrArg LocationPlan.z hq'loc
    rw [hpz, ← hq'z]
    exact hq.2 q' hq'

/-- Under positive customer weights and nonempty scenarios, relaxing `z_i^{ts} ∈ {0, 1}` to
`[0, 1]` in the bilevel formulation preserves the set of optimal `(x, z)` solutions. -/
theorem isBilevelOptimal_iff_isBilevelRelaxedZOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    [Nonempty S] {inst : OcmclpInstance I S} (hwpos : HasPosWeight inst) (lp : LocationPlan inst) :
    (∃ p : BilevelPlan inst, IsBilevelOptimal inst p ∧ p.toLocationPlan = lp) ↔
      (∃ p : BilevelPlan inst, IsBilevelRelaxedZOptimal inst p ∧ p.toLocationPlan = lp) := by
  classical
  constructor
  · rintro ⟨p, ⟨hp, hpmax⟩, hloc⟩
    refine ⟨p, ⟨hp.isBilevelRelaxedZFeasible, fun p' hp' ↦ ?_⟩, hloc⟩
    let z' : I → Fin inst.numPeriods → S → ℝ :=
      fun i t s ↦ if inst.threshold i t s ≤ p'.U i t s then 1 else 0
    have hz'ge : ∀ i t s, p'.z i t s ≤ z' i t s := fun i t s ↦ by
      dsimp [z']
      split_ifs with hle
      · exact (hp'.2.2.1 i t s).2
      · have hlt : p'.U i t s < inst.threshold i t s := not_le.mp hle
        exact le_of_not_gt fun hpos ↦
          absurd (mul_lt_mul_of_pos_right hlt hpos) (not_lt.mpr (hp'.2.1 i t s))
    have hp'bin : IsBilevelFeasible inst ⟨p'.x, z', p'.u, p'.U⟩ := by
      refine ⟨hp'.1, fun i t s ↦ ?_, fun _ _ _ ↦ isBinary_ite _, hp'.2.2.2.1, hp'.2.2.2.2⟩
      dsimp [z']
      split_ifs with hle
      · simpa using hle
      · simp
    exact (coveringObjective_mono hwpos.hasNonnegWeight hz'ge).trans
      (hpmax ⟨p'.x, z', p'.u, p'.U⟩ hp'bin)
  · rintro ⟨p, ⟨hp, hpmax⟩, hloc⟩
    have hzbin : ∀ i t s, IsBinary (p.z i t s) :=
      isBinary_z_of_cov_le_of_maximal hwpos hp.2.2.1 hp.2.1 fun z' hcov' hz' ↦
        hpmax ⟨p.x, z', p.u, p.U⟩ ⟨hp.1, hcov', hz', hp.2.2.2.1, hp.2.2.2.2⟩
    refine ⟨p, ⟨⟨hp.1, hp.2.1, hzbin, hp.2.2.2.1, hp.2.2.2.2⟩, fun p' hp' ↦
      hpmax p' hp'.isBilevelRelaxedZFeasible⟩, hloc⟩

end Proposition1

end Papers.arxiv_2305_15169
