module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Parity
public import CslibFrontier.Logics.Propositional.ParitySystem
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

/-!
# Parity Constraints, Subset Sums, Clausal Encodings, and Reason Clauses

This module formalizes the propositional parity-constraint algebra and CDCL(T) parity reasoning
primitives from Sections 1, 2, and 2.2 of Mate Soos and Randal E. Bryant, *Proof Generation for
CDCL Solvers Using Gauss-Jordan Elimination* (`arXiv:2304.04292`, `main.tex`,
Equation (1) `eqn:parity` and lines 395–435, 478–496).

## Main definitions

- `Papers.arxiv_2304_04292.satisfiesParity`: satisfaction of a `Cslib.Logic.PL.ParityEquation`
  by a Boolean assignment.
- `Papers.arxiv_2304_04292.paritySum`: the XOR sum `P₁ ⊕ P₂` of two parity constraints via
  symmetric difference of variable sets and XOR of phases.
- `Papers.arxiv_2304_04292.subsetParitySum`: the subset sum `Σ(S)` of an indexed family of
  parity constraints over a finite index set `S`.
- `Papers.arxiv_2304_04292.TraceConsistent`, `Papers.arxiv_2304_04292.traceVars`,
  `Papers.arxiv_2304_04292.tracePhase`: consistent partial-assignment traces of literals.
- `Papers.arxiv_2304_04292.IsParityConflict`, `Papers.arxiv_2304_04292.conflictReasonClause`:
  parity conflicts and their conflict reason clauses.
- `Papers.arxiv_2304_04292.IsParityUnitProp`, `Papers.arxiv_2304_04292.unitPropReasonClause`:
  parity unit propagations, implied literals, and their reason clauses.

## Main results

- `Papers.arxiv_2304_04292.satisfiesParity_paritySum`: semantic soundness of summing two parity
  constraints.
- `Papers.arxiv_2304_04292.satisfiesParity_subsetParitySum`: semantic soundness of `Σ(S)`.
- `Papers.arxiv_2304_04292.length_parityOnEq_eq_two_pow_pred`: a `k`-way parity constraint
  (`k ≥ 1`) is encoded by exactly `2 ^ (k - 1)` clauses in `Cslib.Logic.PL.CNF.parityOnEq`.
- `Papers.arxiv_2304_04292.conflictReasonClause_sound` and
  `Papers.arxiv_2304_04292.unitPropReasonClause_sound`: soundness of parity conflict and unit
  propagation reason clauses, and membership in the clausal encoding of `Σ(S)`.
-/

public section

namespace Papers.arxiv_2304_04292

open Finset
open scoped symmDiff
open Cslib (parityOn)
open Cslib.Logic.PL (Literal Clause CNF ParityEquation ParitySystem)

/-! ### Parity Constraints and Pairwise XOR Sums -/

section ParityAlgebra

variable {V : Type*}

/-- An assignment `σ : V → Bool` satisfies the parity constraint `P` (Equation (1), `eqn:parity`,
`main.tex:157-163`) when the XOR of `σ` over `P.vars` equals `P.rhs`. -/
def satisfiesParity (P : ParityEquation V) (σ : V → Bool) : Prop :=
  parityOn P.vars σ = P.rhs

theorem satisfiesParity_iff (P : ParityEquation V) (σ : V → Bool) :
    satisfiesParity P σ ↔ parityOn P.vars σ = P.rhs := by
  rfl

instance instDecidableSatisfiesParity (P : ParityEquation V) (σ : V → Bool) :
    Decidable (satisfiesParity P σ) :=
  decidable_of_iff (parityOn P.vars σ = P.rhs) (satisfiesParity_iff P σ).symm

/-- Satisfaction of a list-based `ParitySystem` is equivalent to satisfying each constituent
parity constraint. -/
theorem paritySystem_holds_iff (P : ParitySystem V) (σ : V → Bool) :
    P.Holds σ ↔ ∀ e ∈ P, satisfiesParity e σ := by
  rfl

/-- Equality criterion for `ParityEquation` via variable sets and phases. -/
theorem parityEquation_ext {P₁ P₂ : ParityEquation V}
    (hv : P₁.vars = P₂.vars) (hr : P₁.rhs = P₂.rhs) : P₁ = P₂ := by
  cases P₁
  cases P₂
  simp only [ParityEquation.mk.injEq]
  exact ⟨hv, hr⟩

/-- The trivial parity constraint `0 = 0`, with empty variable set and even phase `false`. -/
def emptyParity (V : Type*) : ParityEquation V :=
  ⟨∅, false⟩

/-- The infeasible parity constraint `0 = 1`, with empty variable set and odd phase `true`. -/
def infeasibleParity (V : Type*) : ParityEquation V :=
  ⟨∅, true⟩

@[simp] theorem emptyParity_vars : (emptyParity V).vars = ∅ := by rfl
@[simp] theorem emptyParity_rhs : (emptyParity V).rhs = false := by rfl
@[simp] theorem infeasibleParity_vars : (infeasibleParity V).vars = ∅ := by rfl
@[simp] theorem infeasibleParity_rhs : (infeasibleParity V).rhs = true := by rfl

/-- Every assignment satisfies the trivial parity constraint `0 = 0`. -/
@[simp] theorem satisfiesParity_empty (σ : V → Bool) :
    satisfiesParity (emptyParity V) σ := by
  simp [satisfiesParity, emptyParity, Cslib.parityOn_empty]

/-- No assignment satisfies the infeasible parity constraint `0 = 1`. -/
theorem not_satisfiesParity_infeasible (σ : V → Bool) :
    ¬ satisfiesParity (infeasibleParity V) σ := by
  simp [satisfiesParity, infeasibleParity, Cslib.parityOn_empty]

variable [DecidableEq V]

/-- The sum `P₁ ⊕ P₂` of two parity constraints (`main.tex:400-403`): its variable set is the
symmetric difference `P₁.vars ∆ P₂.vars` and its phase is `P₁.rhs ^^ P₂.rhs`. -/
def paritySum (P₁ P₂ : ParityEquation V) : ParityEquation V :=
  ⟨P₁.vars ∆ P₂.vars, P₁.rhs ^^ P₂.rhs⟩

@[simp] theorem paritySum_vars (P₁ P₂ : ParityEquation V) :
    (paritySum P₁ P₂).vars = P₁.vars ∆ P₂.vars := by rfl

@[simp] theorem paritySum_rhs (P₁ P₂ : ParityEquation V) :
    (paritySum P₁ P₂).rhs = (P₁.rhs ^^ P₂.rhs) := by rfl

/-- Summing parity constraints is commutative. -/
theorem paritySum_comm (P₁ P₂ : ParityEquation V) :
    paritySum P₁ P₂ = paritySum P₂ P₁ :=
  parityEquation_ext (symmDiff_comm P₁.vars P₂.vars) (Bool.xor_comm P₁.rhs P₂.rhs)

/-- Summing parity constraints is associative. -/
theorem paritySum_assoc (P₁ P₂ P₃ : ParityEquation V) :
    paritySum (paritySum P₁ P₂) P₃ = paritySum P₁ (paritySum P₂ P₃) :=
  parityEquation_ext (symmDiff_assoc P₁.vars P₂.vars P₃.vars)
    (Bool.xor_assoc P₁.rhs P₂.rhs P₃.rhs)

/-- Adding a parity constraint to itself cancels it out (`main.tex:512`), yielding `0 = 0`. -/
@[simp] theorem paritySum_self (P : ParityEquation V) :
    paritySum P P = emptyParity V :=
  parityEquation_ext (symmDiff_self P.vars) (Bool.xor_self P.rhs)

@[simp] theorem paritySum_empty (P : ParityEquation V) :
    paritySum P (emptyParity V) = P :=
  parityEquation_ext (symmDiff_bot P.vars) (Bool.xor_false P.rhs)

@[simp] theorem empty_paritySum (P : ParityEquation V) :
    paritySum (emptyParity V) P = P :=
  parityEquation_ext (bot_symmDiff P.vars) (Bool.false_xor P.rhs)

/-- **Soundness of pairwise parity summation** (`main.tex:400-403`): any assignment satisfying both
`P₁` and `P₂` also satisfies `P₁ ⊕ P₂`. -/
theorem satisfiesParity_paritySum {P₁ P₂ : ParityEquation V} {σ : V → Bool}
    (h₁ : satisfiesParity P₁ σ) (h₂ : satisfiesParity P₂ σ) :
    satisfiesParity (paritySum P₁ P₂) σ := by
  rw [satisfiesParity_iff, paritySum_vars, paritySum_rhs, Cslib.parityOn_symmDiff]
  rw [satisfiesParity_iff] at h₁ h₂
  rw [h₁, h₂]

/-- The sum `P₁ ⊕ P₂` equals `0 = 1` if and only if `P₁` and `P₂` have the same variables and
opposite phases. -/
theorem paritySum_eq_infeasible_iff (P₁ P₂ : ParityEquation V) :
    paritySum P₁ P₂ = infeasibleParity V ↔ P₁.vars = P₂.vars ∧ P₁.rhs ≠ P₂.rhs := by
  constructor
  · intro h
    have hv : P₁.vars ∆ P₂.vars = ∅ := congrArg ParityEquation.vars h
    have hr : (P₁.rhs ^^ P₂.rhs) = true := congrArg ParityEquation.rhs h
    refine ⟨symmDiff_eq_bot.mp hv, ?_⟩
    cases h1 : P₁.rhs <;> cases h2 : P₂.rhs <;> simp_all
  · rintro ⟨hv, hr⟩
    refine parityEquation_ext ?_ ?_
    · simp [hv]
    · cases h1 : P₁.rhs <;> cases h2 : P₂.rhs <;> simp_all

end ParityAlgebra

/-! ### Subset Parity Sums `Σ(S)` -/

section SubsetParitySum

variable {ι V : Type*} [DecidableEq V]

/-- The subset sum `Σ(S)` of an indexed family of parity constraints `P : ι → ParityEquation V`
over a finite index set `S : Finset ι` (`main.tex:405-409`). A variable occurs in `Σ(S)` precisely
when it occurs in an odd number of constraints `P i` with `i ∈ S`, and the phase of `Σ(S)` is the
XOR of `(P i).rhs` over `i ∈ S`. -/
def subsetParitySum (P : ι → ParityEquation V) (S : Finset ι) : ParityEquation V :=
  ⟨(S.biUnion fun i => (P i).vars).filter fun v => Odd #{i ∈ S | v ∈ (P i).vars},
    parityOn S fun i => (P i).rhs⟩

/-- A variable lies in `Σ(S)` if and only if it appears in an odd number of `P i` (`i ∈ S`). -/
theorem mem_subsetParitySum_vars_iff (P : ι → ParityEquation V) (S : Finset ι) (v : V) :
    v ∈ (subsetParitySum P S).vars ↔ Odd #{i ∈ S | v ∈ (P i).vars} := by
  simp only [subsetParitySum, mem_filter, mem_biUnion, and_iff_right_iff_imp]
  intro hodd
  have hpos : 0 < #{i ∈ S | v ∈ (P i).vars} := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

@[simp] theorem subsetParitySum_rhs (P : ι → ParityEquation V) (S : Finset ι) :
    (subsetParitySum P S).rhs = parityOn S fun i => (P i).rhs := by rfl

/-- The empty subset sum `Σ(∅)` is the trivial constraint `0 = 0`. -/
@[simp] theorem subsetParitySum_empty (P : ι → ParityEquation V) :
    subsetParitySum P ∅ = emptyParity V := by
  refine parityEquation_ext ?_ ?_
  · ext v
    simp [mem_subsetParitySum_vars_iff]
  · simp [subsetParitySum_rhs, Cslib.parityOn_empty]

/-- The singleton subset sum `Σ({i})` is `P i`. -/
@[simp] theorem subsetParitySum_singleton (P : ι → ParityEquation V) (i : ι) :
    subsetParitySum P {i} = P i := by
  refine parityEquation_ext ?_ ?_
  · ext v
    rw [mem_subsetParitySum_vars_iff]
    by_cases hv : v ∈ (P i).vars
    · simp [hv, Finset.filter_singleton]
    · simp [hv, Finset.filter_singleton]
  · simp [subsetParitySum_rhs, Cslib.parityOn_singleton]

/-- Inserting a fresh index `i ∉ S` into `Σ(S)` adds `P i` to `Σ(S)`. -/
theorem subsetParitySum_insert [DecidableEq ι] (P : ι → ParityEquation V) {i : ι} {S : Finset ι}
    (hi : i ∉ S) :
    subsetParitySum P (insert i S) = paritySum (P i) (subsetParitySum P S) := by
  refine parityEquation_ext ?_ ?_
  · ext v
    rw [mem_subsetParitySum_vars_iff, paritySum_vars, Finset.mem_symmDiff,
      mem_subsetParitySum_vars_iff]
    by_cases hv : v ∈ (P i).vars
    · have hfilt : {j ∈ insert i S | v ∈ (P j).vars} = insert i {j ∈ S | v ∈ (P j).vars} := by
        ext j
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hjS, hjv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hjS, hjv⟩
        · rintro (rfl | ⟨hjS, hjv⟩)
          · exact ⟨Or.inl rfl, hv⟩
          · exact ⟨Or.inr hjS, hjv⟩
      have hni : i ∉ {j ∈ S | v ∈ (P j).vars} := fun h => hi (mem_filter.mp h).1
      rw [hfilt, card_insert_of_notMem hni, Nat.odd_add_one]
      simp [hv]
    · have hfilt : {j ∈ insert i S | v ∈ (P j).vars} = {j ∈ S | v ∈ (P j).vars} := by
        ext j
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hjS, hjv⟩
          · exact (hv hjv).elim
          · exact ⟨hjS, hjv⟩
        · rintro ⟨hjS, hjv⟩
          exact ⟨Or.inr hjS, hjv⟩
      rw [hfilt]
      simp [hv]
  · simp only [subsetParitySum_rhs, paritySum_rhs]
    exact Cslib.parityOn_insert hi _

/-- Summing `Σ(S)` and `Σ(T)` gives `Σ(S ∆ T)` (`main.tex:510-512`), reflecting mod-2
cancellation of constraints added an even number of times. -/
theorem subsetParitySum_symmDiff [DecidableEq ι] (P : ι → ParityEquation V) (S T : Finset ι) :
    subsetParitySum P (S ∆ T) = paritySum (subsetParitySum P S) (subsetParitySum P T) := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    rw [← Finset.bot_eq_empty, bot_symmDiff, Finset.bot_eq_empty,
      subsetParitySum_empty, empty_paritySum]
  | @insert i S hi ih =>
    by_cases hiT : i ∈ T
    · have hsd : insert i S ∆ T = S ∆ T.erase i := by
        ext x
        simp only [Finset.mem_symmDiff, mem_insert, mem_erase]
        by_cases hxi : x = i
        · subst hxi
          simp [hi, hiT]
        · simp [hxi]
      have hT : T = insert i (T.erase i) := (insert_erase hiT).symm
      rw [hsd, ih (T.erase i), subsetParitySum_insert P hi]
      conv_rhs => rw [hT, subsetParitySum_insert P (notMem_erase i T)]
      have hcancel : ∀ A B C : ParityEquation V,
          paritySum (paritySum A B) (paritySum A C) = paritySum B C := by
        intro A B C
        rw [paritySum_comm A B, paritySum_assoc B A (paritySum A C),
          ← paritySum_assoc A A C, paritySum_self, empty_paritySum]
      exact (hcancel (P i) (subsetParitySum P S) (subsetParitySum P (T.erase i))).symm
    · have hsd : insert i S ∆ T = insert i (S ∆ T) := by
        ext x
        simp only [Finset.mem_symmDiff, mem_insert]
        by_cases hxi : x = i
        · subst hxi
          simp [hi, hiT]
        · simp [hxi]
      have hiST : i ∉ S ∆ T := by
        simp [Finset.mem_symmDiff, hi, hiT]
      rw [hsd, subsetParitySum_insert P hiST, ih T, subsetParitySum_insert P hi, paritySum_assoc]

/-- The parity of `σ` on the variables of `Σ(S)` equals the XOR over `i ∈ S` of the parities of
`σ` on `(P i).vars`. -/
theorem parityOn_subsetParitySum (P : ι → ParityEquation V) (S : Finset ι) (σ : V → Bool) :
    parityOn (subsetParitySum P S).vars σ = parityOn S fun i => parityOn (P i).vars σ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Cslib.parityOn_empty]
  | @insert i S hi ih =>
    rw [subsetParitySum_insert P hi, paritySum_vars, Cslib.parityOn_symmDiff, ih,
      Cslib.parityOn_insert hi]

/-- **Soundness of subset parity sums** (`main.tex:405-409`): if `σ` satisfies every constraint
`P i` for `i ∈ S`, then `σ` satisfies `Σ(S)`. -/
theorem satisfiesParity_subsetParitySum {P : ι → ParityEquation V} {S : Finset ι} {σ : V → Bool}
    (h : ∀ i ∈ S, satisfiesParity (P i) σ) :
    satisfiesParity (subsetParitySum P S) σ := by
  rw [satisfiesParity_iff, parityOn_subsetParitySum, subsetParitySum_rhs]
  exact Cslib.parityOn_congr fun i hi => h i hi

end SubsetParitySum

/-! ### Exact `2 ^ (k - 1)` Clausal Encoding of a `k`-Way Parity Constraint -/

section ClausalEncoding

variable {V : Type*} [DecidableEq V]

/-- Semantic equivalence of `Cslib.Logic.PL.CNF.parityOnEq` with `satisfiesParity`
(`main.tex:482-486`). -/
theorem eval_parityOnEq_iff (P : ParityEquation V) (σ : V → Bool) :
    (CNF.parityOnEq P.vars P.rhs).eval σ = true ↔ satisfiesParity P σ :=
  CNF.eval_parityOnEq_eq_true_iff P.vars P.rhs σ

/-- For any nonempty finite set `B` of variables (`k = #B ≥ 1`), the number of subsets of `B`
whose indicator assignment has parity `b` is exactly `2 ^ (#B - 1)`. -/
private theorem card_powerset_filter_parityOn_eq {B : Finset V} (hB : B.Nonempty) (b : Bool) :
    #{A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) = b} = 2 ^ (#B - 1) := by
  let e : {A : Finset V // A ∈ B.powerset} ≃ (B → Bool) :=
    { toFun := fun A i => decide (i.1 ∈ A.1)
      invFun := fun f =>
        ⟨B.filter fun i => if hi : i ∈ B then f ⟨i, hi⟩ else false,
          mem_powerset.mpr (filter_subset _ _)⟩
      left_inv := fun ⟨A, hA⟩ => by
        ext v
        simp only [mem_filter]
        constructor
        · rintro ⟨hvB, h⟩
          simpa [hvB] using h
        · intro hvA
          have hvB : v ∈ B := mem_powerset.mp hA hvA
          exact ⟨hvB, by simp [hvB, hvA]⟩
      right_inv := fun f => by
        funext ⟨v, hv⟩
        simp [hv] }
  have hcard1 : #{A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) = b} =
      Fintype.card {A : {A : Finset V // A ∈ B.powerset} //
        parityOn B (fun i => decide (i ∈ A.1)) = b} := by
    rw [Fintype.card_subtype]
    have h1 : #{A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) = b} =
        #{A : {A : Finset V // A ∈ B.powerset} |
          parityOn B (fun i => decide (i ∈ A.1)) = b} := by
      refine Finset.card_bij (fun A hA => ⟨A, (mem_filter.mp hA).1⟩) ?_ ?_ ?_
      · intro A hA
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨A, hA⟩ h
        exact ⟨A, mem_filter.mpr ⟨hA, (mem_filter.mp h).2⟩, rfl⟩
    exact h1
  have hpar (A : {A : Finset V // A ∈ B.powerset}) :
      parityOn B (fun i => decide (i ∈ A.1)) = parityOn (univ : Finset B) (e A) := by
    rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
    refine (Finset.sum_attach B (fun i => decide (i ∈ A.1))).symm
  have hcard2 :
      Fintype.card {A : {A : Finset V // A ∈ B.powerset} //
        parityOn B (fun i => decide (i ∈ A.1)) = b} =
      Fintype.card {f : B → Bool // parityOn (univ : Finset B) f = b} :=
    Fintype.card_congr
      { toFun := fun ⟨A, hA⟩ => ⟨e A, by rw [← hpar A]; exact hA⟩
        invFun := fun ⟨f, hf⟩ => ⟨e.symm f, by rw [hpar, e.apply_symm_apply]; exact hf⟩
        left_inv := fun ⟨A, _⟩ => Subtype.ext (e.symm_apply_apply A)
        right_inv := fun ⟨f, _⟩ => Subtype.ext (e.apply_symm_apply f) }
  rw [hcard1, hcard2, Fintype.card_subtype]
  have huniv : (univ : Finset B).Nonempty := by
    obtain ⟨v, hv⟩ := hB
    exact ⟨⟨v, hv⟩, mem_univ _⟩
  simpa [Fintype.card_coe] using Cslib.card_filter_parityOn_eq huniv b

/-- **Exact clausal encoding size (`2 ^ (k - 1)`)** (`main.tex:482-486`): a `k`-way parity
constraint with `k = #P.vars ≥ 1` is encoded by exactly `2 ^ (k - 1)` clauses in
`Cslib.Logic.PL.CNF.parityOnEq P.vars P.rhs`. -/
theorem length_parityOnEq_eq_two_pow_pred {P : ParityEquation V} (hP : P.vars.Nonempty) :
    (CNF.parityOnEq P.vars P.rhs).length = 2 ^ (#P.vars - 1) := by
  simp only [CNF.parityOnEq, List.length_map, Finset.length_toList]
  have hneq : ∀ A : Finset V,
      (parityOn P.vars (fun i => decide (i ∈ A)) ≠ P.rhs) ↔
      (parityOn P.vars (fun i => decide (i ∈ A)) = !P.rhs) := by
    intro A
    cases parityOn P.vars (fun i => decide (i ∈ A)) <;> cases P.rhs <;> decide
  have hfilt :
      {A ∈ P.vars.powerset | parityOn P.vars (fun i => decide (i ∈ A)) ≠ P.rhs} =
      {A ∈ P.vars.powerset | parityOn P.vars (fun i => decide (i ∈ A)) = !P.rhs} := by
    ext A
    simp only [mem_filter, hneq]
  rw [hfilt]
  exact card_powerset_filter_parityOn_eq hP (!P.rhs)

/-- Every clause `Clause.exclude P.vars y` for an assignment `y` failing `P` belongs to
`CNF.parityOnEq P.vars P.rhs`. -/
theorem exclude_mem_parityOnEq {P : ParityEquation V} {y : V → Bool}
    (hy : parityOn P.vars y ≠ P.rhs) :
    Clause.exclude P.vars y ∈ CNF.parityOnEq P.vars P.rhs := by
  simp only [CNF.parityOnEq, List.mem_map, mem_toList, mem_filter, mem_powerset]
  refine ⟨P.vars.filter fun i => y i = true, ⟨filter_subset _ _, ?_⟩, ?_⟩
  · have hcongr : ∀ i ∈ P.vars, decide (i ∈ P.vars.filter fun j => y j = true) = y i := by
      intro i hi
      cases hyi : y i <;> simp [hi, hyi]
    rwa [Cslib.parityOn_congr hcongr]
  · simp only [Clause.exclude]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i ∈ P.vars := mem_toList.mp hi
    cases hyi : y i <;> simp [hi', hyi]

end ClausalEncoding

/-! ### Traces, Conflicts, Unit Propagation, and Reason Clauses -/

section TraceAndReason

variable {V : Type*} [DecidableEq V]

/-- A literal trace `T : List (Literal V)` is *consistent* if it assigns at most one phase to any
variable (`main.tex:416-419`). -/
def TraceConsistent (T : List (Literal V)) : Prop :=
  ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.1 = l₂.1 → l₁.2 = l₂.2

/-- An assignment `σ` satisfies trace `T` when every literal in `T` evaluates to `true` under
`σ`. -/
def TraceSatisfiedBy (T : List (Literal V)) (σ : V → Bool) : Prop :=
  ∀ l ∈ T, Literal.eval σ l = true

/-- The finite set of variables occurring in trace `T`. -/
def traceVars (T : List (Literal V)) : Finset V :=
  (T.map Prod.fst).toFinset

/-- The phase assigned to variable `v` in trace `T` (`false` if `v` does not occur in `T`). -/
def tracePhase (T : List (Literal V)) (v : V) : Bool :=
  match T.find? fun l => l.1 == v with
  | some l => l.2
  | none => false

theorem mem_traceVars_iff {T : List (Literal V)} {v : V} :
    v ∈ traceVars T ↔ ∃ b : Bool, (v, b) ∈ T := by
  simp only [traceVars, List.mem_toFinset, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨b, hab⟩
  · rintro ⟨b, hvb⟩
    exact ⟨v, b, hvb, rfl⟩

/-- If `(v, b) ∈ T` and `T` is consistent, then `tracePhase T v = b`. -/
theorem tracePhase_eq_of_mem {T : List (Literal V)} (hT : TraceConsistent T)
    {v : V} {b : Bool} (hvb : (v, b) ∈ T) : tracePhase T v = b := by
  unfold tracePhase
  cases hf : T.find? (fun l => l.1 == v) with
  | none =>
    have := List.find?_eq_none.mp hf (v, b) hvb
    simp at this
  | some l =>
    have hlmem : l ∈ T := List.mem_of_find?_eq_some hf
    have hlv : l.1 = v := by
      have := List.find?_some hf
      simpa using this
    exact hT l hlmem (v, b) hvb hlv

/-- If `v ∈ traceVars T`, then `(v, tracePhase T v) ∈ T`. -/
theorem mk_tracePhase_mem_of_mem_traceVars {T : List (Literal V)} (hT : TraceConsistent T)
    {v : V} (hv : v ∈ traceVars T) : (v, tracePhase T v) ∈ T := by
  obtain ⟨b, hvb⟩ := mem_traceVars_iff.mp hv
  rwa [tracePhase_eq_of_mem hT hvb]

/-- If `σ` satisfies a consistent trace `T`, then `σ` agrees with `tracePhase T` on `traceVars T`.
-/
theorem eq_tracePhase_of_traceSatisfiedBy {T : List (Literal V)} (hT : TraceConsistent T)
    {σ : V → Bool} (hσ : TraceSatisfiedBy T σ) {v : V} (hv : v ∈ traceVars T) :
    σ v = tracePhase T v := by
  have hmem := mk_tracePhase_mem_of_mem_traceVars hT hv
  exact (Literal.eval_eq_true_iff σ (v, tracePhase T v)).mp (hσ _ hmem)

/-- **Parity conflict** (`main.tex:419-422`): a parity constraint `Q` conflicts with trace `T`
when every variable of `Q` appears in `T` and the XOR of the trace phases on `Q.vars` differs from
`Q.rhs`. -/
def IsParityConflict (Q : ParityEquation V) (T : List (Literal V)) : Prop :=
  Q.vars ⊆ traceVars T ∧ parityOn Q.vars (tracePhase T) ≠ Q.rhs

theorem IsParityConflict.subset_traceVars {Q : ParityEquation V} {T : List (Literal V)}
    (hc : IsParityConflict Q T) : Q.vars ⊆ traceVars T :=
  hc.1

theorem IsParityConflict.parityOn_ne {Q : ParityEquation V} {T : List (Literal V)}
    (hc : IsParityConflict Q T) : parityOn Q.vars (tracePhase T) ≠ Q.rhs :=
  hc.2

/-- The **conflict reason clause** (`main.tex:426-430`): the clause consisting of the complements
of the trace literals whose variables appear in `Q.vars`. -/
noncomputable def conflictReasonClause (Q : ParityEquation V) (T : List (Literal V)) : Clause V :=
  Clause.exclude Q.vars (tracePhase T)

theorem mem_conflictReasonClause_iff {Q : ParityEquation V} {T : List (Literal V)}
    {l : Literal V} :
    l ∈ conflictReasonClause Q T ↔ l.1 ∈ Q.vars ∧ l.2 = !(tracePhase T l.1) :=
  Clause.mem_exclude

/-- Every literal of `conflictReasonClause Q T` is the complement of a literal in `T`. -/
theorem mem_conflictReasonClause_is_neg_trace {Q : ParityEquation V} {T : List (Literal V)}
    (hT : TraceConsistent T) (hsub : Q.vars ⊆ traceVars T) {l : Literal V}
    (hl : l ∈ conflictReasonClause Q T) : l.negate ∈ T := by
  obtain ⟨hv, hpol⟩ := Clause.mem_exclude.mp hl
  have hmem := mk_tracePhase_mem_of_mem_traceVars hT (hsub hv)
  have heq : l.negate = (l.1, tracePhase T l.1) := by
    cases l with
    | mk v b =>
      simp only [Std.Sat.Literal.negate, Prod.mk.injEq, true_and]
      simp only at hpol
      rw [hpol, Bool.not_not]
  rwa [heq]

/-- The conflict reason clause belongs to the `2 ^ (k - 1)` clausal encoding `CNF.parityOnEq` of
`Q`. -/
theorem conflictReasonClause_mem_parityOnEq {Q : ParityEquation V} {T : List (Literal V)}
    (hc : IsParityConflict Q T) :
    conflictReasonClause Q T ∈ CNF.parityOnEq Q.vars Q.rhs :=
  exclude_mem_parityOnEq hc.2

/-- **Soundness of conflict reason clauses** (`main.tex:427-430`): every assignment satisfying `Q`
satisfies `conflictReasonClause Q T`, and therefore contradicts at least one literal of `T`. -/
theorem conflictReasonClause_sound {Q : ParityEquation V} {T : List (Literal V)}
    (hc : IsParityConflict Q T) {σ : V → Bool} (hQ : satisfiesParity Q σ) :
    (conflictReasonClause Q T).eval σ = true := by
  have hev := (eval_parityOnEq_iff Q σ).mpr hQ
  exact (CNF.eval_eq_true_iff σ _).mp hev _ (conflictReasonClause_mem_parityOnEq hc)

/-- No assignment satisfying both `Q` and a consistent conflicting trace `T` exists. -/
theorem not_traceSatisfiedBy_of_conflict {Q : ParityEquation V} {T : List (Literal V)}
    (hT : TraceConsistent T) (hc : IsParityConflict Q T) {σ : V → Bool}
    (hQ : satisfiesParity Q σ) : ¬ TraceSatisfiedBy T σ := by
  intro hsat
  have hev := conflictReasonClause_sound hc hQ
  rw [conflictReasonClause, Clause.eval_exclude_eq_true_iff] at hev
  obtain ⟨v, hvQ, hne⟩ := hev
  exact hne (eq_tracePhase_of_traceSatisfiedBy hT hsat (hc.1 hvQ))

/-- The implied phase for unassigned variable `u` in a parity unit propagation
(`main.tex:422-426`). -/
def unitPropPhase (Q : ParityEquation V) (T : List (Literal V)) (u : V) : Bool :=
  Q.rhs ^^ parityOn (Q.vars.erase u) (tracePhase T)

/-- The implied literal `(u, unitPropPhase Q T u)` of a parity unit propagation. -/
def unitPropLiteral (Q : ParityEquation V) (T : List (Literal V)) (u : V) : Literal V :=
  (u, unitPropPhase Q T u)

/-- **Parity unit propagation** (`main.tex:422-426`): all variables of `Q` except `u` occur in
trace `T`, while `u` itself does not occur in `T`. -/
def IsParityUnitProp (Q : ParityEquation V) (T : List (Literal V)) (u : V) : Prop :=
  u ∈ Q.vars ∧ u ∉ traceVars T ∧ Q.vars.erase u ⊆ traceVars T

theorem IsParityUnitProp.mem_vars {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hup : IsParityUnitProp Q T u) : u ∈ Q.vars :=
  hup.1

theorem IsParityUnitProp.not_mem_traceVars {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hup : IsParityUnitProp Q T u) : u ∉ traceVars T :=
  hup.2.1

theorem IsParityUnitProp.erase_subset_traceVars {Q : ParityEquation V} {T : List (Literal V)}
    {u : V} (hup : IsParityUnitProp Q T u) : Q.vars.erase u ⊆ traceVars T :=
  hup.2.2

/-- The **unit-propagation reason clause** (`main.tex:430-434`): the clause consisting of the
implied literal `(u, unitPropPhase Q T u)` together with the complements of the trace literals on
`Q.vars.erase u`. -/
noncomputable def unitPropReasonClause (Q : ParityEquation V) (T : List (Literal V)) (u : V) :
    Clause V :=
  Clause.exclude Q.vars (Function.update (tracePhase T) u !(unitPropPhase Q T u))

/-- The assignment falsifying `unitPropReasonClause Q T u` falsifies the parity constraint `Q`. -/
theorem unitProp_falsifying_parity_ne {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hup : IsParityUnitProp Q T u) :
    parityOn Q.vars (Function.update (tracePhase T) u !(unitPropPhase Q T u)) ≠ Q.rhs := by
  rw [Cslib.parityOn_eq_xor_erase hup.1, Function.update_self]
  have herase :
      parityOn (Q.vars.erase u) (Function.update (tracePhase T) u !(unitPropPhase Q T u)) =
      parityOn (Q.vars.erase u) (tracePhase T) :=
    Cslib.parityOn_congr fun v hv => Function.update_of_ne (mem_erase.mp hv).1 _ _
  rw [herase, unitPropPhase]
  cases Q.rhs <;> cases parityOn (Q.vars.erase u) (tracePhase T) <;> decide

/-- Characterization of literals in `unitPropReasonClause Q T u` in terms of the falsifying
assignment `Function.update (tracePhase T) u !(unitPropPhase Q T u)`. -/
theorem mem_unitPropReasonClause_update_iff {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    {l : Literal V} :
    l ∈ unitPropReasonClause Q T u ↔
      l.1 ∈ Q.vars ∧ l.2 = !(Function.update (tracePhase T) u (!(unitPropPhase Q T u)) l.1) :=
  Clause.mem_exclude

/-- Every literal of `unitPropReasonClause Q T u` is either the implied literal or the complement
of a trace literal on `Q.vars.erase u`. -/
theorem mem_unitPropReasonClause_iff {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hu : u ∈ Q.vars) {l : Literal V} :
    l ∈ unitPropReasonClause Q T u ↔
      l = unitPropLiteral Q T u ∨ (l.1 ∈ Q.vars.erase u ∧ l.2 = !(tracePhase T l.1)) := by
  rw [unitPropReasonClause, Clause.mem_exclude]
  by_cases hlu : l.1 = u
  · constructor
    · rintro ⟨_, hpol⟩
      left
      cases l with
      | mk v b =>
        simp only at hlu hpol
        subst hlu
        simp only [Function.update_self, Bool.not_not] at hpol
        simp [unitPropLiteral, hpol]
    · rintro (rfl | ⟨hmem, _⟩)
      · exact ⟨hu, by simp [unitPropLiteral]⟩
      · exact ((mem_erase.mp hmem).1 hlu).elim
  · constructor
    · rintro ⟨hv, hpol⟩
      right
      refine ⟨mem_erase.mpr ⟨hlu, hv⟩, ?_⟩
      simpa [Function.update_of_ne hlu] using hpol
    · rintro (rfl | ⟨hmem, hpol⟩)
      · exact (hlu rfl).elim
      · exact ⟨(mem_erase.mp hmem).2, by simpa [Function.update_of_ne hlu] using hpol⟩

/-- The unit-propagation reason clause belongs to `CNF.parityOnEq Q.vars Q.rhs`. -/
theorem unitPropReasonClause_mem_parityOnEq {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hup : IsParityUnitProp Q T u) :
    unitPropReasonClause Q T u ∈ CNF.parityOnEq Q.vars Q.rhs := by
  refine exclude_mem_parityOnEq ?_
  rw [Cslib.parityOn_eq_xor_erase hup.1, Function.update_self]
  have herase :
      parityOn (Q.vars.erase u) (Function.update (tracePhase T) u !(unitPropPhase Q T u)) =
      parityOn (Q.vars.erase u) (tracePhase T) :=
    Cslib.parityOn_congr fun v hv => Function.update_of_ne (mem_erase.mp hv).1 _ _
  rw [herase, unitPropPhase]
  cases Q.rhs <;> cases parityOn (Q.vars.erase u) (tracePhase T) <;> decide

/-- **Soundness of unit-propagation reason clauses** (`main.tex:430-434`): every assignment
satisfying `Q` satisfies `unitPropReasonClause Q T u`. -/
theorem unitPropReasonClause_sound {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hup : IsParityUnitProp Q T u) {σ : V → Bool} (hQ : satisfiesParity Q σ) :
    (unitPropReasonClause Q T u).eval σ = true := by
  have hev := (eval_parityOnEq_iff Q σ).mpr hQ
  exact (CNF.eval_eq_true_iff σ _).mp hev _ (unitPropReasonClause_mem_parityOnEq hup)

/-- **Soundness of parity unit propagation** (`main.tex:432-434`): any assignment satisfying `Q`
and consistent with trace `T` must satisfy the implied literal `unitPropLiteral Q T u`. -/
theorem unitProp_implies_literal {Q : ParityEquation V} {T : List (Literal V)} {u : V}
    (hT : TraceConsistent T) (hup : IsParityUnitProp Q T u) {σ : V → Bool}
    (hQ : satisfiesParity Q σ) (hsat : TraceSatisfiedBy T σ) :
    Literal.eval σ (unitPropLiteral Q T u) = true := by
  have hev := unitPropReasonClause_sound hup hQ
  rw [unitPropReasonClause, Clause.eval_exclude_eq_true_iff] at hev
  obtain ⟨v, hvQ, hne⟩ := hev
  by_cases hvu : v = u
  · subst hvu
    simp only [Function.update_self] at hne
    rw [Literal.eval_eq_true_iff, unitPropLiteral]
    cases hσ : σ v <;> cases hp : unitPropPhase Q T v <;> simp_all
  · exfalso
    have hve : v ∈ Q.vars.erase u := mem_erase.mpr ⟨hvu, hvQ⟩
    rw [Function.update_of_ne hvu] at hne
    exact hne (eq_tracePhase_of_traceSatisfiedBy hT hsat (hup.2.2 hve))

/-- End-to-end semantic soundness of a conflict reason clause derived from a subset `S` of parity
constraints encoded by `φ` (`main.tex:419-434`). -/
theorem conflictReasonClause_of_subsetSum {ι : Type*} {φ : CNF V} {P : ι → ParityEquation V}
    {S : Finset ι} {T : List (Literal V)}
    (hφ : ∀ σ, φ.eval σ = true → ∀ i ∈ S, satisfiesParity (P i) σ)
    (hc : IsParityConflict (subsetParitySum P S) T)
    {σ : V → Bool} (hσ : φ.eval σ = true) :
    (conflictReasonClause (subsetParitySum P S) T).eval σ = true :=
  conflictReasonClause_sound hc (satisfiesParity_subsetParitySum (hφ σ hσ))

/-- End-to-end semantic soundness of a unit-propagation reason clause derived from a subset `S` of
parity constraints encoded by `φ` (`main.tex:422-434`). -/
theorem unitPropReasonClause_of_subsetSum {ι : Type*} {φ : CNF V} {P : ι → ParityEquation V}
    {S : Finset ι} {T : List (Literal V)} {u : V}
    (hφ : ∀ σ, φ.eval σ = true → ∀ i ∈ S, satisfiesParity (P i) σ)
    (hup : IsParityUnitProp (subsetParitySum P S) T u)
    {σ : V → Bool} (hσ : φ.eval σ = true) :
    (unitPropReasonClause (subsetParitySum P S) T u).eval σ = true :=
  unitPropReasonClause_sound hup (satisfiesParity_subsetParitySum (hφ σ hσ))

end TraceAndReason

end Papers.arxiv_2304_04292
