module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivasan Arunachalam, Joao F. Doriguello,
   Rahul Jain, "A note on the partition bound for one-way classical communication complexity",
   arXiv:2302.10431, https://arxiv.org/abs/2302.10431. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10431.Defs
public import Papers.arxiv_2302_10431.Duality
public import Papers.arxiv_2302_10431.Efficiency
public import Papers.arxiv_2302_10431.Simulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Theorem: Characterization of One-Way Randomized Communication Complexity

This module proves Theorem 1 (`\label{thr:main}`, `main.tex:176-179`) of `arXiv:2302.10431` as a
direct corollary of Lemmas 2, 3, and 4 (`main.tex:333`):

* `main_theorem` (Theorem 1): for all `δ, ε ∈ (0, 1/2)` and every partial function
  `f : X → Y → Option Z` on finite nonempty `X, Z` (and finite `Y`),
  `R^1_ε(f) ≥ log₂(prt^1_ε(f))` and `R^1_{ε + δ}(f) ≤ log₂(prt^1_ε(f)) + log₂(log₂(1 / δ))`.
* `main_theorem_bit` and `main_theorem_bit_add_one`: the corresponding characterization for
  fixed-length bitstring protocols (`oneWayBitComplexity`).
* Concrete non-degenerate benchmark witnesses (`boolId_partitionBound_eq`, `boolId_commComplexity`,
  `partial_nonvacuity_witness`) verifying non-vacuity and exact LP/communication values.
-/

public section

namespace Papers.arxiv_2302_10431

section MainTheorem

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z] [Nonempty X] [Nonempty Z]

/-- **Theorem 1 (`\label{thr:main}`, `main.tex:176-179`)**:
for all `δ, ε ∈ (0, 1/2)` and every partial function `f : X → Y → Option Z`,
`R^1_ε(f) ≥ log₂(prt^1_ε(f))` and `R^1_{ε + δ}(f) ≤ log₂(prt^1_ε(f)) + log₂(log₂(1 / δ))`. -/
theorem main_theorem (f : X → Y → Option Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.logb 2 (oneWayPartitionBound ε f) ≤ oneWayCommComplexity ε f ∧
    oneWayCommComplexity (ε + δ) f ≤
      Real.logb 2 (oneWayPartitionBound ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) := by
  have h1 := lemma_partition_eq_inv_efficiency f hε0 hε1
  have h2 := lemma_comm_ge_log_inv_efficiency f hε0 hε1
  have h3 := lemma_comm_le_log_inv_efficiency f hε0 hε1 hδ0 hδ1
  rw [← h1] at h2 h3
  exact ⟨h2, h3⟩

/-- Fixed-length bitstring ceiling form of Theorem 1:
`log₂(prt^1_ε(f)) ≤ R^{1,bit}_ε(f)` and
`R^{1,bit}_{ε + δ}(f) ≤ ⌈log₂(prt^1_ε(f)) + log₂(log₂(1 / δ))⌉`. -/
theorem main_theorem_bit (f : X → Y → Option Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.logb 2 (oneWayPartitionBound ε f) ≤ (oneWayBitComplexity ε f : ℝ) ∧
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      ((⌈Real.logb 2 (oneWayPartitionBound ε f) + Real.logb 2 (Real.logb 2 (1 / δ))⌉ : ℤ) : ℝ) :=
  by
  have h1 := lemma_partition_eq_inv_efficiency f hε0 hε1
  have h2 := lemma_bit_comm_ge_log_inv_efficiency f hε0 hε1
  have h3 := lemma_bit_comm_le_ceil_log_inv_efficiency f hε0 hε1 hδ0 hδ1
  rw [← h1] at h2 h3
  exact ⟨h2, h3⟩

/-- Fixed-length bitstring additive-`+1` form of Theorem 1:
`log₂(prt^1_ε(f)) ≤ R^{1,bit}_ε(f)` and
`R^{1,bit}_{ε + δ}(f) ≤ log₂(prt^1_ε(f)) + log₂(log₂(1 / δ)) + 1`. -/
theorem main_theorem_bit_add_one (f : X → Y → Option Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.logb 2 (oneWayPartitionBound ε f) ≤ (oneWayBitComplexity ε f : ℝ) ∧
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      Real.logb 2 (oneWayPartitionBound ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) + 1 := by
  have h1 := lemma_partition_eq_inv_efficiency f hε0 hε1
  have h2 := lemma_bit_comm_ge_log_inv_efficiency f hε0 hε1
  have h3 := lemma_bit_comm_le_log_inv_efficiency_add_one f hε0 hε1 hδ0 hδ1
  rw [← h1] at h2 h3
  exact ⟨h2, h3⟩

end MainTheorem

/-! ### Concrete benchmark & non-vacuity witnesses -/

section Witnesses

/-- One-bit identity function `f(x, ()) = some x` on `Bool × Unit → Option Bool`. -/
def boolId (x : Bool) (_ : Unit) : Option Bool := some x

/-- Exact partition bound of `boolId` at `ε = 1 / 4`: `prt^1_{1/4}(boolId) = 3 / 2`. -/
theorem boolId_partitionBound_eq : oneWayPartitionBound (1 / 4) boolId = 3 / 2 := by
  apply le_antisymm
  · -- Upper bound via explicit primal feasible solution:
    -- w_{false} = 1/2, w_{true} = 1/2, w_{univ} = 1/2, w_∅ = 0.
    let s : PrimalSolution Bool Unit Bool :=
      { wSet := fun A => if A = ∅ then 0 else 1 / 2
        wOut := fun A _ z =>
          if A = {false} then (if z = false then 1 / 2 else 0)
          else if A = {true} then (if z = true then 1 / 2 else 0)
          else if A = Finset.univ then 1 / 4
          else 0 }
    have huniv : (Finset.univ : Finset (Finset Bool)) =
        {∅, {false}, {true}, Finset.univ} := by decide
    have hs : s.IsFeasible (1 / 4) boolId := by
      classical
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x
        dsimp only
        rw [Finset.sum_filter, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        cases x <;> simp [s] <;> norm_num
      · intro A y
        have hA : A = ∅ ∨ A = {false} ∨ A = {true} ∨ A = Finset.univ := by
          revert A; decide
        rcases hA with rfl | rfl | rfl | rfl
        · have hne : (∅ : Finset Bool) ≠ {true, false} := by decide
          simp [s, hne]
        · simp [s]
        · simp [s]
        · simp [s]; norm_num
      · intro x y z hxyz
        simp only [boolId, Option.some.injEq] at hxyz
        subst hxyz
        dsimp only
        rw [Finset.sum_filter, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have hne : ({true, false} : Finset Bool) ≠ {true} := by decide
        cases x <;> simp [s, hne] <;> norm_num
      · intro A
        simp only [s]
        split_ifs <;> norm_num
      · intro A y z
        simp only [s]
        split_ifs <;> norm_num
    have hobj : s.obj = 3 / 2 := by
      rw [PrimalSolution.obj_eq, huniv, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [s]
      norm_num
    exact (oneWayPartitionBound_le_obj (by norm_num) hs).trans_eq hobj
  · -- Lower bound via explicit dual feasible solution: μ = 1, λ_{A, ()} = 1 (A ≠ ∅), λ_x = 0.
    let d : DualSolution Bool Unit Bool :=
      { mu := fun _ _ => 1
        lamSet := fun A _ => if A = ∅ then 0 else 1
        lamX := fun _ => 0 }
    have hd : d.IsFeasible boolId := by
      classical
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A y z
        dsimp only
        rw [Finset.sum_filter]
        have hA : A = ∅ ∨ A = {false} ∨ A = {true} ∨ A = Finset.univ := by
          revert A; decide
        rcases hA with rfl | rfl | rfl | rfl
        · simp [d]
        · cases z <;> simp [d, boolId]
        · cases z <;> simp [d, boolId]
        · rw [Fintype.sum_bool]
          cases z <;> simp [d, boolId]
      · intro A
        simp only [d, Fintype.sum_unique, Finset.sum_const_zero, add_zero]
        split_ifs <;> norm_num
      · intro _ _; norm_num [d]
      · intro A _; simp only [d]; split_ifs <;> norm_num
    have hobj : d.obj (1 / 4) boolId = 3 / 2 := by
      have hfilt : (Finset.univ.filter fun p : Bool × Unit => (boolId p.1 p.2).isSome) =
          Finset.univ := by decide
      rw [DualSolution.obj_eq, hfilt]
      simp [d]
      norm_num
    obtain ⟨s, hs, hsobj⟩ := (oneWayPartitionBound_isLeast (ε := 1 / 4) (by norm_num) boolId).1
    rw [← hsobj, ← hobj]
    exact dual_obj_le_primal_obj hs hd

/-- Exact one-way efficiency and communication complexity of `boolId` at `ε = 1 / 4`:
`eff^1_{1/4}(boolId) = 2 / 3`, `oneWayMinMessages (1/4) boolId = 2`,
`oneWayCommComplexity (1/4) boolId = 1`, and `oneWayBitComplexity (1/4) boolId = 1`. -/
theorem boolId_complexity_values :
    oneWayEfficiency (1 / 4) boolId = 2 / 3 ∧
    oneWayMinMessages (1 / 4) boolId = 2 ∧
    oneWayCommComplexity (1 / 4) boolId = 1 ∧
    oneWayBitComplexity (1 / 4) boolId = 1 := by
  have heff : oneWayEfficiency (1 / 4) boolId = 2 / 3 := by
    rw [oneWayEfficiency_eq_inv_partitionBound (by norm_num) boolId, boolId_partitionBound_eq]
    norm_num
  have hM_le : oneWayMinMessages (1 / 4) boolId ≤ 2 := by
    obtain ⟨μ, hμ⟩ := exists_oneWaySolves_card (ε := 1 / 4) (by norm_num) boolId
    exact oneWayMinMessages_le (by decide) μ hμ
  have hM_ge : 2 ≤ oneWayMinMessages (1 / 4) boolId := by
    have hmain := (main_theorem boolId (ε := 1 / 4) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [boolId_partitionBound_eq, oneWayCommComplexity_eq_logb] at hmain
    have hpos : 0 < oneWayMinMessages (1 / 4) boolId :=
      (oneWayMinMessages_spec (by norm_num) boolId).1
    have hle : (3 / 2 : ℝ) ≤ (oneWayMinMessages (1 / 4) boolId : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hlog : Real.logb 2 (oneWayMinMessages (1 / 4) boolId : ℝ) <
          Real.logb 2 (3 / 2 : ℝ) :=
        Real.logb_lt_logb (by norm_num) (Nat.cast_pos.mpr hpos) hlt
      linarith
    have hnat : (1 : ℝ) < (oneWayMinMessages (1 / 4) boolId : ℝ) := by linarith
    have : 1 < oneWayMinMessages (1 / 4) boolId := by exact_mod_cast hnat
    omega
  have hM_eq : oneWayMinMessages (1 / 4) boolId = 2 := le_antisymm hM_le hM_ge
  have hcomm : oneWayCommComplexity (1 / 4) boolId = 1 := by
    rw [oneWayCommComplexity_eq_logb, hM_eq]
    norm_num
  have hbit : oneWayBitComplexity (1 / 4) boolId = 1 := by
    rw [oneWayBitComplexity_eq_clog (by norm_num) boolId, hM_eq]
    decide
  exact ⟨heff, hM_eq, hcomm, hbit⟩

/-- A non-degenerate partial function on `Fin 3 × Fin 2 → Option Bool` having both defined (`some`)
and undefined (`none`) entries, witnessing joint satisfiability of `main_theorem` and
`oneWayPartitionBound_eq_dual` on genuine partial functions. -/
def partialSample (x : Fin 3) (y : Fin 2) : Option Bool :=
  match x.val, y.val with
  | 0, 0 => some false
  | 1, 0 => some true
  | 2, 0 => none
  | 0, 1 => none
  | 1, 1 => some false
  | _, _ => some true

/-- Joint non-vacuity witness for `main_theorem`, `main_theorem_bit`, and strong LP duality on
the non-degenerate partial function `partialSample : Fin 3 → Fin 2 → Option Bool`. -/
theorem partial_nonvacuity_witness :
    (partialSample 2 0 = none) ∧
    (partialSample 0 0 = some false) ∧
    (partialSample 1 0 = some true) ∧
    (oneWayPartitionBound (1 / 4) partialSample = oneWayPartitionDual (1 / 4) partialSample) ∧
    (1 < oneWayPartitionBound (1 / 4) partialSample) ∧
    (Real.logb 2 (oneWayPartitionBound (1 / 4) partialSample) ≤
      oneWayCommComplexity (1 / 4) partialSample) ∧
    (oneWayCommComplexity (1 / 4 + 1 / 8) partialSample ≤
      Real.logb 2 (oneWayPartitionBound (1 / 4) partialSample) +
        Real.logb 2 (Real.logb 2 (1 / (1 / 8 : ℝ)))) := by
  have hdual := oneWayPartitionBound_eq_dual (by norm_num : (0 : ℝ) ≤ 1 / 4) partialSample
  have hmain := main_theorem partialSample (ε := 1 / 4) (δ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgt1 : 1 < oneWayPartitionBound (1 / 4) partialSample := by
    let d : DualSolution (Fin 3) (Fin 2) Bool :=
      { mu := fun x y => if y = 0 ∧ (x = 0 ∨ x = 1) then 1 else 0
        lamSet := fun A y => if y = 0 ∧ (0 ∈ A ∨ 1 ∈ A) then 1 else 0
        lamX := fun _ => 0 }
    have hd : d.IsFeasible partialSample := by
      classical
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A y z
        have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
        rcases hy with rfl | rfl
        · dsimp only
          rw [Finset.sum_filter]
          cases z
          · by_cases h0 : (0 : Fin 3) ∈ A
            · refine (Finset.sum_le_univ_sum_of_nonneg fun x => by
                dsimp only [d]; split_ifs <;> norm_num).trans ?_
              simp [Fin.sum_univ_three, partialSample, d, h0]
            · rw [Finset.sum_eq_zero]
              · simp only [d]
                split_ifs <;> norm_num
              · intro x hx
                fin_cases x
                · exact absurd hx h0
                · simp [partialSample]
                · simp [partialSample]
          · by_cases h1 : (1 : Fin 3) ∈ A
            · refine (Finset.sum_le_univ_sum_of_nonneg fun x => by
                dsimp only [d]; split_ifs <;> norm_num).trans ?_
              simp [Fin.sum_univ_three, partialSample, d, h1]
            · rw [Finset.sum_eq_zero]
              · simp only [d]
                split_ifs <;> norm_num
              · intro x hx
                fin_cases x
                · simp [partialSample]
                · exact absurd hx h1
                · simp [partialSample]
        · dsimp only
          rw [Finset.sum_filter, Finset.sum_eq_zero (fun x _ => by simp [d])]
          simp [d]
      · intro A
        simp only [d, Fin.sum_univ_two, Fin.isValue, true_and, one_ne_zero, false_and, ↓reduceIte,
          add_zero, Finset.sum_const_zero]
        split_ifs <;> norm_num
      · intro x y; simp only [d]; split_ifs <;> norm_num
      · intro A y; simp only [d]; split_ifs <;> norm_num
    have hobj : d.obj (1 / 4) partialSample = 3 / 2 := by
      have hsum :
          (∑ p : Fin 3 × Fin 2 with (partialSample p.1 p.2).isSome,
            (1 - (1 / 4 : ℝ)) * d.mu p.1 p.2) =
          (1 - 1 / 4 : ℝ) * 1 + (1 - 1 / 4 : ℝ) * 1 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp [Fin.sum_univ_three, Fin.sum_univ_two, partialSample, d]
      rw [DualSolution.obj_eq, hsum]
      simp [d]
      norm_num
    obtain ⟨s, hs, hsobj⟩ :=
      (oneWayPartitionBound_isLeast (ε := 1 / 4) (by norm_num) partialSample).1
    have hle := dual_obj_le_primal_obj hs hd
    linarith
  exact ⟨rfl, rfl, rfl, hdual, hgt1, hmain.1, hmain.2⟩

end Witnesses

end Papers.arxiv_2302_10431
