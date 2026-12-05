module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.LowerBound
import Papers.lipics_mfcs_2023_85.CircuitBuilders
import CslibFrontier.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Tactic.NormNum

/-!
# Concrete Counterexample and Non-Vacuity Witnesses for Section 3

Provides explicit, zero-sorry concrete witnesses supporting Section 3 of Kei Uchizawa and Haruki
Abe, "Exponential Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy"
(LIPIcs MFCS 2023, `doi:10.4230/LIPIcs.MFCS.2023.85`):

* `claim8_literal_counterexample`: a 3-gate depth-2 energy-2 integer-weight threshold circuit
  proving that the literal Claim 8 inclusion-exclusion cutoff `|T| ≤ e - 1` fails when `e` gates
  fire at level `1` while the top gate outputs `0`.
* `lowerBound_nonvacuity_witness`: a 10-gate depth-2 energy-10 weight-1 threshold circuit on
  `2 * 1` variables computing `CD_1`, establishing joint non-vacuity of Theorem 1 / Theorem 6
  and Corollary 9.
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Matrix

/-! ### Counterexample to Literal Claim 8 (`|T| ≤ e - 1`) -/

private noncomputable def claim8Wx : Fin 3 → Fin (2 * 1) → ℤ
  | ⟨0, _⟩ => combineWeights (fun _ ↦ 1) (fun _ ↦ 0)
  | ⟨1, _⟩ => combineWeights (fun _ ↦ 0) (fun _ ↦ 1)
  | ⟨2, _⟩ => fun _ ↦ 0

private def claim8Wg : ∀ k : Fin 3, Fin k.val → ℤ
  | ⟨0, _⟩ => Fin.elim0
  | ⟨1, _⟩ => fun _ ↦ 0
  | ⟨2, _⟩ => fun _ ↦ -1

private def claim8Theta : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private noncomputable def claim8Program : Program WeightedThreshold.signature (2 * 1) 3 :=
  buildSparseProgram (2 * 1) 3 claim8Wx claim8Wg claim8Theta

/-- **Counterexample to literal Claim 8 (`|T| ≤ e - 1`)**: there exists a valid integer-weight
threshold circuit of size `3`, depth `2`, energy `2`, weight `1` and an attainable output-`1`
profile `P` (arising on `(0, 0)`) such that over `ZMod 2`, the Hadamard product with the literal
cutoff `|T| ≤ e - 1 = 1` differs from `M_P` at input `(1, 1)` (where `2 = e` gates fire at
level `1` while `g^{clf} = 0`). -/
theorem claim8_literal_counterexample :
    ∃ (c : Circuit WeightedThreshold.signature (2 * 1) 1) (g_clf : Fin c.size)
      (P : Finset (Fin c.size)),
      c.outputs 0 = .gate g_clf ∧
      c.size = 3 ∧
      c.depth = 2 ∧
      WeightedThreshold.gateActivity c.program = 2 ∧
      HasIntWeightsLe c.program 1 ∧
      (∃ a₀ b₀, activeProfile c g_clf a₀ b₀ = P ∧ g_clf ∈ P) ∧
      profileIndicatorMatrix (ZMod 2) c g_clf P ≠
        hadamardList (List.ofFn fun l : Fin (c.program.depths g_clf) ↦
          levelInclusionExclusion (ZMod 2) c g_clf P l
            (WeightedThreshold.gateActivity c.program - 1)) := by
  classical
  let g0 : Fin 3 := 0
  let g1 : Fin 3 := 1
  let g2 : Fin 3 := 2
  let c : Circuit WeightedThreshold.signature (2 * 1) 1 :=
    ⟨claim8Program, fun _ ↦ .gate g2⟩
  let a0 : BitString 1 := fun _ ↦ false
  let a1 : BitString 1 := fun _ ↦ true
  let lvl : Fin 3 → ℕ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  have hdep_le : ∀ k : Fin 3, claim8Program.depths k ≤ lvl k :=
    depths_buildSparseProgram_le claim8Wx claim8Wg claim8Theta lvl
      (fun k ↦ by fin_cases k <;> decide)
      (fun k j hj ↦ by
        fin_cases k
        · exact j.elim0
        · exact (hj rfl).elim
        · fin_cases j <;> decide)
  have hdep_ge : ∀ k : Fin 3, lvl k ≤ claim8Program.depths k :=
    le_depths_buildSparseProgram claim8Wx claim8Wg claim8Theta lvl fun k ↦ by
      fin_cases k
      · exact Or.inl le_rfl
      · exact Or.inl le_rfl
      · exact Or.inr ⟨⟨0, by decide⟩, by decide, rfl⟩
  have hdep0 : claim8Program.depths g0 = 1 := le_antisymm (hdep_le g0) (hdep_ge g0)
  have hdep1 : claim8Program.depths g1 = 1 := le_antisymm (hdep_le g1) (hdep_ge g1)
  have hdep2 : claim8Program.depths g2 = 2 := le_antisymm (hdep_le g2) (hdep_ge g2)
  have hc_depth : c.depth = 2 := by
    rw [circuit_depth_eq_of_output_eq_gate c (g := g2) rfl]
    exact hdep2
  have heval0 : ∀ (a b : BitString 1),
      claim8Program.eval WeightedThreshold.interpretation (combineInputs a b) g0 = a 0 :=
    fun a b ↦ by
      rw [claim8Program, eval_buildSparseProgram]
      simp only [g0, claim8Wx, claim8Theta, sum_combineWeights_combineInputs, Fin.sum_univ_one,
        Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
      cases a 0 <;> norm_num
  have heval1 : ∀ (a b : BitString 1),
      claim8Program.eval WeightedThreshold.interpretation (combineInputs a b) g1 = b 0 :=
    fun a b ↦ by
      rw [claim8Program, eval_buildSparseProgram]
      simp only [g1, claim8Wx, claim8Wg, claim8Theta, sum_combineWeights_combineInputs,
        Fin.sum_univ_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add]
      cases b 0 <;> norm_num
  have heval2 : ∀ (a b : BitString 1),
      claim8Program.eval WeightedThreshold.interpretation (combineInputs a b) g2 =
        !(a 0 || b 0) := by
    intro a b
    rw [claim8Program, eval_buildSparseProgram]
    have hsum :
        (∑ j : Fin g2.val, (claim8Wg g2 j : ℝ) *
          ((claim8Program.eval WeightedThreshold.interpretation (combineInputs a b)
            ⟨j.val, lt_trans j.isLt g2.isLt⟩).toNat : ℝ)) =
        (-1 : ℝ) * ((a 0).toNat : ℝ) + (-1 : ℝ) * ((b 0).toNat : ℝ) := by
      change ∑ j : Fin 2, (claim8Wg g2 j : ℝ) *
        ((claim8Program.eval WeightedThreshold.interpretation (combineInputs a b)
          ⟨j.val, lt_trans j.isLt g2.isLt⟩).toNat : ℝ) = _
      rw [Fin.sum_univ_two]
      have h0 : (⟨(0 : Fin 2).val, lt_trans (0 : Fin 2).isLt g2.isLt⟩ : Fin 3) = g0 := rfl
      have h1 : (⟨(1 : Fin 2).val, lt_trans (1 : Fin 2).isLt g2.isLt⟩ : Fin 3) = g1 := rfl
      rw [h0, h1, heval0, heval1]
      simp [g2, claim8Wg]
    change decide (claim8Theta g2 ≤
      (∑ i : Fin (2 * 1), (claim8Wx g2 i : ℝ) * ((combineInputs a b i).toNat : ℝ)) +
      (∑ j : Fin g2.val, (claim8Wg g2 j : ℝ) *
        ((claim8Program.eval WeightedThreshold.interpretation (combineInputs a b)
          ⟨j.val, lt_trans j.isLt g2.isLt⟩).toNat : ℝ))) = !(a 0 || b 0)
    rw [hsum]
    simp only [g2, claim8Wx, claim8Theta, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    cases a 0 <;> cases b 0 <;> norm_num
  have hact_eq : WeightedThreshold.gateActivity claim8Program = 2 := by
    apply le_antisymm
    · rw [WeightedThreshold.gateActivity_le_iff]
      intro x
      let a : BitString 1 := fun i ↦ x ((inputSplit 1).symm (.inl i))
      let b : BitString 1 := fun i ↦ x ((inputSplit 1).symm (.inr i))
      have hx : combineInputs a b = x := by
        funext i
        obtain ⟨s, rfl⟩ := (inputSplit 1).symm.surjective i
        cases s with
        | inl j => exact combineInputs_inl a b j
        | inr j => exact combineInputs_inr a b j
      rw [← hx, BitString.weight_eq_sum_toNat, Fin.sum_univ_three]
      change (claim8Program.eval WeightedThreshold.interpretation (combineInputs a b) g0).toNat +
        (claim8Program.eval WeightedThreshold.interpretation (combineInputs a b) g1).toNat +
        (claim8Program.eval WeightedThreshold.interpretation (combineInputs a b) g2).toNat ≤ 2
      rw [heval0, heval1, heval2]
      cases a 0 <;> cases b 0 <;> decide
    · have hle := (WeightedThreshold.gateActivity_le_iff claim8Program).mp le_rfl
        (combineInputs a1 a1)
      have hwt : BitString.weight (claim8Program.eval WeightedThreshold.interpretation
          (combineInputs a1 a1)) = 2 := by
        rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_three]
        change (claim8Program.eval WeightedThreshold.interpretation
            (combineInputs a1 a1) g0).toNat +
          (claim8Program.eval WeightedThreshold.interpretation
            (combineInputs a1 a1) g1).toNat +
          (claim8Program.eval WeightedThreshold.interpretation
            (combineInputs a1 a1) g2).toNat = 2
        rw [heval0, heval1, heval2]
        decide
      omega
  have hw : HasIntWeightsLe claim8Program 1 :=
    hasIntWeightsLe_buildSparseProgram claim8Wx claim8Wg claim8Theta
      (fun k i ↦ by
        fin_cases k
        · exact natAbs_combineWeights_le (fun _ ↦ by decide) (fun _ ↦ by decide) i
        · exact natAbs_combineWeights_le (fun _ ↦ by decide) (fun _ ↦ by decide) i
        · simp [claim8Wx])
      (fun k j ↦ by
        fin_cases k
        · exact j.elim0
        · simp [claim8Wg]
        · simp [claim8Wg])
  have hrel : relevantGates c g2 = Finset.univ := by
    ext g
    rw [relevantGates_eq]
    fin_cases g
    · simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_filter, true_and, c]
      exact Or.inl (show claim8Program.depths g0 < claim8Program.depths g2 by omega)
    · simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_filter, true_and, c]
      exact Or.inl (show claim8Program.depths g1 < claim8Program.depths g2 by omega)
    · simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_singleton]
      exact Or.inr rfl
  have hprof00 : activeProfile c g2 a0 a0 = {g2} := by
    ext g
    rw [activeProfile_eq, hrel]
    fin_cases g
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c]
      rw [show (⟨0, by decide⟩ : Fin 3) = g0 from rfl, heval0]; decide
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, c]
      rw [show (⟨1, by decide⟩ : Fin 3) = g1 from rfl, heval1]; decide
    · simp [c, show (2 : Fin 3) = g2 from rfl, heval2, a0]
  have hprof11 : activeProfile c g2 a1 a1 = {g0, g1} := by
    ext g
    rw [activeProfile_eq, hrel]
    fin_cases g
    · simp [c, show (0 : Fin 3) = g0 from rfl, heval0, a1]
    · simp [c, show (1 : Fin 3) = g1 from rfl, heval1, a1]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, c]
      rw [show (⟨2, by decide⟩ : Fin 3) = g2 from rfl, heval2]; decide
  refine ⟨c, g2, {g2}, rfl, rfl, hc_depth, hact_eq, hw,
    ⟨a0, a0, hprof00, Finset.mem_singleton_self _⟩, ?_⟩
  intro hEq
  have hentry := congrArg (fun M : Matrix (BitString 1) (BitString 1) (ZMod 2) ↦ M a1 a1) hEq
  have hlhs : profileIndicatorMatrix (ZMod 2) c g2 {g2} a1 a1 = 0 := by
    rw [profileIndicatorMatrix_apply, hprof11]
    have hne : ({g0, g1} : Finset (Fin 3)) ≠ {g2} := by decide
    simp [hne]
  rw [hlhs, hadamardList_apply, List.map_ofFn] at hentry
  change (0 : ZMod 2) =
    (List.ofFn fun l : Fin (claim8Program.depths g2) ↦
      levelInclusionExclusion (ZMod 2) c g2 {g2} l
        (WeightedThreshold.gateActivity claim8Program - 1) a1 a1).prod at hentry
  rw [hact_eq] at hentry
  let l0 : Fin (claim8Program.depths g2) := ⟨0, by omega⟩
  let l1 : Fin (claim8Program.depths g2) := ⟨1, by omega⟩
  have hG0 : levelGates c g2 l0 = {g0, g1} := by
    ext g
    rw [levelGates_eq]
    have hlt0 : l0.val + 1 < c.program.depths g2 := by
      change l0.val + 1 < claim8Program.depths g2; dsimp [l0]; omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hlt0).elim)]
    fin_cases g
    · simp [c, show (0 : Fin 3) = g0 from rfl, hdep0, l0]
    · simp [c, show (1 : Fin 3) = g1 from rfl, hdep1, l0]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, c]
      exact ⟨fun h ↦ by
          change claim8Program.depths g2 = l0.val + 1 at h
          dsimp [l0] at h; omega,
        fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
  have hG1 : levelGates c g2 l1 = {g2} := by
    rw [levelGates_eq]
    have hnot : ¬ (l1.val + 1 < c.program.depths g2) := by
      change ¬ (l1.val + 1 < claim8Program.depths g2); dsimp [l1]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  have hfro0 : frozenGateEval c {g2} g0 a1 a1 = true := by
    have := frozenGateEval_eq_eval_of_agree_below c g2 {g2} l0 a1 a1
      (fun l' hl' ↦ (Nat.not_lt_zero l'.val hl').elim) (g := g0) (by rw [hG0]; simp)
    rw [this]; exact heval0 a1 a1
  have hfro1 : frozenGateEval c {g2} g1 a1 a1 = true := by
    have := frozenGateEval_eq_eval_of_agree_below c g2 {g2} l0 a1 a1
      (fun l' hl' ↦ (Nat.not_lt_zero l'.val hl').elim) (g := g1) (by rw [hG0]; simp)
    rw [this]; exact heval1 a1 a1
  have hfro2 : frozenGateEval c {g2} g2 a1 a1 = true := by
    rw [frozenGateEval_eq]
    have hin : ∀ i : Fin 2, WeightedThreshold.inputWeight claim8Program g2 i = 0 := fun i ↦ by
      rw [claim8Program, inputWeight_buildSparseProgram]; simp [g2, claim8Wx]
    have hthr : (claim8Program.lines g2).op.threshold = 0 := by
      rw [claim8Program, threshold_buildSparseProgram]; simp [g2, claim8Theta]
    simp [c, hin, hthr, Finset.filter_singleton]
  have hH0 : levelInclusionExclusion (ZMod 2) c g2 {g2} l0 1 a1 a1 = 1 := by
    rw [levelInclusionExclusion_apply, hG0]
    have hP0 : ({g2} : Finset (Fin 3)) ∩ {g0, g1} = ∅ := by decide
    rw [hP0]
    have hfam :
        ({g0, g1} : Finset (Fin 3)).powerset.filter (fun T ↦ ∅ ⊆ T ∧ T.card ≤ 1) =
          {∅, {g0}, {g1}} := by decide
    rw [hfam]
    have hne01 : (∅ : Finset (Fin 3)) ≠ {g0} := by decide
    have hne02 : (∅ : Finset (Fin 3)) ≠ {g1} := by decide
    have hne12 : ({g0} : Finset (Fin 3)) ≠ {g1} := by decide
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton]
    simp only [Finset.card_empty, Finset.card_singleton, Nat.sub_zero, pow_zero, pow_one,
      Finset.notMem_empty, IsEmpty.forall_iff, imp_true_iff, ↓reduceIte, mul_one,
      Finset.mem_singleton, forall_eq, hfro0, hfro1]
    decide
  have hH1 : levelInclusionExclusion (ZMod 2) c g2 {g2} l1 1 a1 a1 = 1 := by
    rw [levelInclusionExclusion_apply, hG1]
    have hP1 : ({g2} : Finset (Fin 3)) ∩ {g2} = {g2} := by decide
    rw [hP1]
    have hfam :
        ({g2} : Finset (Fin 3)).powerset.filter (fun T ↦ {g2} ⊆ T ∧ T.card ≤ 1) = {{g2}} := by
      decide
    rw [hfam]
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, pow_zero, one_mul,
      Finset.mem_singleton, forall_eq, hfro2, ↓reduceIte]
  have hprod :
      (List.ofFn (fun l : Fin (claim8Program.depths g2) ↦
          levelInclusionExclusion (ZMod 2) c g2 {g2} l (2 - 1) a1 a1)).prod = 1 := by
    have hlist :
        List.ofFn (fun l : Fin (claim8Program.depths g2) ↦
            levelInclusionExclusion (ZMod 2) c g2 {g2} l 1 a1 a1) =
          [levelInclusionExclusion (ZMod 2) c g2 {g2} l0 1 a1 a1,
           levelInclusionExclusion (ZMod 2) c g2 {g2} l1 1 a1 a1] := by
      refine List.ext_getElem (by simp [hdep2]) fun i hi _ ↦ ?_
      simp only [List.getElem_ofFn]
      have hi2 : i < 2 := by simpa [hdep2] using hi
      interval_cases i
      · rfl
      · rfl
    change (List.ofFn (fun l : Fin (claim8Program.depths g2) ↦
        levelInclusionExclusion (ZMod 2) c g2 {g2} l 1 a1 a1)).prod = 1
    rw [hlist, hH0, hH1]
    decide
  rw [hprod] at hentry
  exact absurd hentry (by decide)

/-! ### Joint Non-Vacuity Witness for Theorem 1 / Theorem 6 and Corollary 9 -/

private noncomputable def nonvacWx : Fin 10 → Fin (2 * 1) → ℤ :=
  fun k ↦ if k.val < 9 then combineWeights (fun _ ↦ 1) (fun _ ↦ 1) else fun _ ↦ 0

private def nonvacWg : ∀ k : Fin 10, Fin k.val → ℤ :=
  fun k j ↦ if k.val = 9 ∧ j.val = 0 then 1 else 0

private def nonvacTheta : Fin 10 → ℝ :=
  fun k ↦ if k.val < 9 then 2 else 1

private noncomputable def nonvacProgram : Program WeightedThreshold.signature (2 * 1) 10 :=
  buildSparseProgram (2 * 1) 10 nonvacWx nonvacWg nonvacTheta

/-- **Joint non-vacuity witness** for Theorem 1 / Theorem 6 and Corollary 9: there exists a
concrete non-degenerate threshold circuit on `2 * 1` inputs of exact size `10`, exact depth `2`,
exact energy `10`, and integer weights `≤ 1` computing `CD_1` (9 parallel `x_1 ∧ y_1` gates at
level 1 feeding into a top classifier at level 2). -/
theorem lowerBound_nonvacuity_witness :
    ∃ c : Circuit WeightedThreshold.signature (2 * 1) 1,
      c.size = 10 ∧
      c.depth = 2 ∧
      WeightedThreshold.gateActivity c.program = 10 ∧
      HasIntWeightsLe c.program 1 ∧
      ComputesTwoPart c (coincidenceDetection 1) := by
  let c : Circuit WeightedThreshold.signature (2 * 1) 1 :=
    ⟨nonvacProgram, fun _ ↦ .gate ⟨9, by decide⟩⟩
  let lvl : Fin 10 → ℕ := fun k ↦ if k.val < 9 then 1 else 2
  have hdep_le : ∀ k : Fin 10, nonvacProgram.depths k ≤ lvl k :=
    depths_buildSparseProgram_le nonvacWx nonvacWg nonvacTheta lvl
      (fun k ↦ by dsimp [lvl]; split_ifs <;> omega)
      (fun k j hj ↦ by
        dsimp only [nonvacWg] at hj
        split_ifs at hj with hkj
        · dsimp [lvl]; split_ifs <;> omega
        · exact (hj rfl).elim)
  have hdep_ge : ∀ k : Fin 10, lvl k ≤ nonvacProgram.depths k :=
    le_depths_buildSparseProgram nonvacWx nonvacWg nonvacTheta lvl fun k ↦ by
      by_cases hk : k.val < 9
      · exact Or.inl (by simp [lvl, hk])
      · have hk9 : k.val = 9 := by omega
        refine Or.inr ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp [nonvacWg, hk9]
        · simp [lvl, hk9]
  have hdep : c.depth = 2 := by
    rw [circuit_depth_eq_of_output_eq_gate c (g := ⟨9, by decide⟩) rfl]
    exact le_antisymm (hdep_le ⟨9, by decide⟩) (hdep_ge ⟨9, by decide⟩)
  have heval_lt : ∀ (a b : BitString 1) (k : Fin 10), k.val < 9 →
      nonvacProgram.eval WeightedThreshold.interpretation (combineInputs a b) k =
        (a 0 && b 0) := by
    intro a b k hk
    rw [nonvacProgram, eval_buildSparseProgram]
    have hwg0 : ∀ j : Fin k.val, nonvacWg k j = 0 := fun j ↦ by
      simp [nonvacWg, show k.val ≠ 9 by omega]
    simp only [nonvacWx, nonvacTheta, hk, ↓reduceIte, sum_combineWeights_combineInputs,
      Fin.sum_univ_one, hwg0, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Int.cast_one, one_mul]
    cases a 0 <;> cases b 0 <;> norm_num
  have heval9 : ∀ (a b : BitString 1),
      nonvacProgram.eval WeightedThreshold.interpretation (combineInputs a b) ⟨9, by decide⟩ =
        (a 0 && b 0) := by
    intro a b
    rw [nonvacProgram, eval_buildSparseProgram]
    have hsum :
        ∑ j : Fin 9, (nonvacWg ⟨9, by decide⟩ j : ℝ) *
          ((nonvacProgram.eval WeightedThreshold.interpretation (combineInputs a b)
            ⟨j.val, by omega⟩).toNat : ℝ) =
        ((a 0 && b 0).toNat : ℝ) := by
      rw [Finset.sum_eq_single (0 : Fin 9)]
      · have h0 := heval_lt a b (0 : Fin 10) (by decide)
        simp [nonvacWg, h0]
      · intro j _ hj
        have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [nonvacWg, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hwx0 : nonvacWx ⟨9, by decide⟩ = fun _ ↦ 0 := by simp [nonvacWx]
    have hth1 : nonvacTheta ⟨9, by decide⟩ = 1 := by simp [nonvacTheta]
    rw [hwx0, hth1]
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    change decide ((1 : ℝ) ≤ ∑ j : Fin 9, (nonvacWg ⟨9, by decide⟩ j : ℝ) *
      ((nonvacProgram.eval WeightedThreshold.interpretation (combineInputs a b)
        ⟨j.val, by omega⟩).toNat : ℝ)) = (a 0 && b 0)
    rw [hsum]
    cases a 0 <;> cases b 0 <;> norm_num
  have hcomp : ComputesTwoPart c (coincidenceDetection 1) := by
    rw [computesTwoPart_iff]
    intro a b
    rw [thresholdCircuitOutput_eq_gate (g := ⟨9, by decide⟩) rfl]
    change nonvacProgram.eval WeightedThreshold.interpretation (combineInputs a b) ⟨9, by decide⟩ =
      coincidenceDetection 1 a b
    rw [heval9, coincidenceDetection_eq_not_disjointness]
    simp only [Communication.disjointness, Fin.forall_fin_one]
    cases a 0 <;> cases b 0 <;> decide
  have hact : WeightedThreshold.gateActivity nonvacProgram = 10 := by
    apply le_antisymm
    · exact WeightedThreshold.gateActivity_le nonvacProgram
    · let a1 : BitString 1 := fun _ ↦ true
      have hle := (WeightedThreshold.gateActivity_le_iff nonvacProgram).mp le_rfl
        (combineInputs a1 a1)
      have hall : ∀ k : Fin 10, nonvacProgram.eval WeightedThreshold.interpretation
          (combineInputs a1 a1) k = true := fun k ↦ by
        by_cases hk : k.val < 9
        · rw [heval_lt a1 a1 k hk]; rfl
        · have hk9 : k = ⟨9, by decide⟩ := Fin.ext (by have := k.isLt; change k.val = 9; omega)
          rw [hk9, heval9]; rfl
      have hwt : BitString.weight (nonvacProgram.eval WeightedThreshold.interpretation
          (combineInputs a1 a1)) = 10 := by
        simp [BitString.weight_eq_sum_toNat, hall]
      omega
  have hw : HasIntWeightsLe nonvacProgram 1 :=
    hasIntWeightsLe_buildSparseProgram nonvacWx nonvacWg nonvacTheta
      (fun k i ↦ by
        dsimp only [nonvacWx]
        split_ifs
        · exact natAbs_combineWeights_le (fun _ ↦ by decide) (fun _ ↦ by decide) i
        · simp)
      (fun k j ↦ by
        dsimp only [nonvacWg]
        split_ifs <;> decide)
  exact ⟨c, rfl, hdep, hact, hw, hcomp⟩

end Papers.lipics_mfcs_2023_85
