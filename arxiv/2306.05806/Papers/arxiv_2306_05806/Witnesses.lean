module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarPSpaceOracle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Concrete Joint Witnesses

Provides concrete, non-degenerate finite fractional-probability witnesses on a 3-state DTMC
demonstrating an intermediate robustness truth value (`0111 ∈ 𝔹₄`, strictly between `0000` and
`1111`), together with positive and negative membership witnesses for `rPCTLModelChecking`,
`rPCTLStarModelChecking`, `pctlStarModelChecking`, and the polynomial-time backward DAG
translation `rpctlStarToPCTLStarDAG` from **Theorem 2**.

## Main definitions

* `Papers.arxiv_2306_05806.witnessDTMC`: 3-state DTMC transitioning from `s₀` to absorbing
  `a`-state `s₁` with probability `2/3` and to absorbing `b`-state `s₂` with probability `1/3`.
* `Papers.arxiv_2306_05806.witnessRPCTLFormula`: `P_{≥ 1/2}(□̇ a)`.
* `Papers.arxiv_2306_05806.witnessStarDAG`: equivalent 4-node `PCTL*(◇,□)`/`rPCTL*` formula DAG.

## Main results

* `Papers.arxiv_2306_05806.witnessDTMC_valid`
* `Papers.arxiv_2306_05806.witnessRPCTLFormula_rEval`
* `Papers.arxiv_2306_05806.witness_rPCTLModelChecking_pos`
* `Papers.arxiv_2306_05806.witness_rPCTLModelChecking_neg`
* `Papers.arxiv_2306_05806.witness_rPCTLStarModelChecking_pos`
* `Papers.arxiv_2306_05806.witness_rPCTLStarModelChecking_neg`
* `Papers.arxiv_2306_05806.witness_pctlStarModelChecking_pos_and_neg`
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset

/-- A concrete 3-state fractional DTMC: from `s₀` (unlabeled), transition with probability `2/3`
to absorbing state `s₁` (labeled `{0}`) and with probability `1/3` to absorbing state `s₂`
(labeled `{1}`). -/
@[expose] def witnessDTMC : RatDTMC where
  numStates := 3
  init := 0
  trans := [[0, 2 / 3, 1 / 3], [0, 1, 0], [0, 0, 1]]
  numAP := 2
  label := [[false, false], [true, false], [false, true]]

/-- `witnessDTMC` is a valid rational DTMC. -/
theorem witnessDTMC_valid : witnessDTMC.Valid := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide, ?_⟩
  · intro r hr
    simp only [witnessDTMC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · intro i hi j hj
    dsimp only [witnessDTMC] at hi hj
    interval_cases i <;> interval_cases j <;> norm_num [witnessDTMC, RatDTMC.transEntry_eq_getD]
  · intro i hi
    dsimp only [witnessDTMC] at hi
    change (∑ j : Fin 3, witnessDTMC.transEntry i j.1) = 1
    interval_cases i <;>
      norm_num [witnessDTMC, RatDTMC.transEntry_eq_getD, Fin.sum_univ_three]
  · intro r hr
    simp only [witnessDTMC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

private abbrev wM : DTMC (Fin 3) ℕ := witnessDTMC.toNatDTMC witnessDTMC_valid
private abbrev w0 : Fin 3 := ⟨0, by decide⟩
private abbrev w1 : Fin 3 := ⟨1, by decide⟩
private abbrev w2 : Fin 3 := ⟨2, by decide⟩

private theorem wM_trans (i j : Fin 3) :
    wM.trans i j = (witnessDTMC.transEntry i.1 j.1 : ℝ) :=
  RatDTMC.toNatDTMC_trans witnessDTMC witnessDTMC_valid i j

private theorem wM_label (i : Fin 3) (p : ℕ) :
    p ∈ wM.label i ↔ p < witnessDTMC.numAP ∧ witnessDTMC.labelAt i.1 p = true := by
  change p ∈ (witnessDTMC.toNatDTMC witnessDTMC_valid).label i ↔ _
  rw [RatDTMC.toNatDTMC_label witnessDTMC witnessDTMC_valid i]
  rfl

private theorem wM_graphReach_w1 (v : Fin 3) : wM.GraphReach w1 v ↔ v = w1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      fin_cases c
      · simp [DTMC.stepRel_iff, wM_trans, witnessDTMC, RatDTMC.transEntry_eq_getD] at hbc
      · rfl
      · simp [DTMC.stepRel_iff, wM_trans, witnessDTMC, RatDTMC.transEntry_eq_getD] at hbc
  · rintro rfl; exact Relation.ReflTransGen.refl

private theorem wM_graphReach_w2 (v : Fin 3) : wM.GraphReach w2 v ↔ v = w2 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      fin_cases c
      · simp [DTMC.stepRel_iff, wM_trans, witnessDTMC, RatDTMC.transEntry_eq_getD] at hbc
      · simp [DTMC.stepRel_iff, wM_trans, witnessDTMC, RatDTMC.transEntry_eq_getD] at hbc
      · rfl
  · rintro rfl; exact Relation.ReflTransGen.refl

private theorem wM_reach_w1 : wM.prob w0 (DTMC.ReachEvent {w1}) = 2 / 3 := by
  have h1 : wM.prob w1 (DTMC.ReachEvent {w1}) = 1 :=
    wM.prob_reachEvent_eq_one_of_mem rfl
  have h2 : wM.prob w2 (DTMC.ReachEvent {w1}) = 0 :=
    wM.prob_reachEvent_eq_zero_of_not_reach fun t ht => by
      subst ht; rw [wM_graphReach_w2]; decide
  rw [wM.prob_reachEvent_eq_sum_of_notMem (by decide : w0 ∉ ({w1} : Set (Fin 3)))]
  rw [Fin.sum_univ_three]
  change wM.trans w0 w0 * wM.prob w0 (DTMC.ReachEvent {w1}) +
    wM.trans w0 w1 * wM.prob w1 (DTMC.ReachEvent {w1}) +
    wM.trans w0 w2 * wM.prob w2 (DTMC.ReachEvent {w1}) = 2 / 3
  rw [h1, h2]
  simp [wM_trans, witnessDTMC, RatDTMC.transEntry_eq_getD]

private theorem wM_safe_w1 : wM.prob w0 (DTMC.SafeEvent {w1}) = 0 := by
  have hdisj : DTMC.SafeEvent {w1} ∩ wM.ValidPaths w0 = ∅ := by
    ext π
    simp only [Set.mem_inter_iff, DTMC.mem_safeEvent_iff, DTMC.mem_validPaths_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hsafe, h0, _⟩
    have := hsafe 0
    rw [h0] at this
    exact (by decide : w0 ≠ w1) this
  rw [← wM.prob_inter_validPaths w0 (DTMC.SafeEvent {w1}), hdisj, wM.prob_empty]

private theorem wM_bscc_eq :
    wM.BSCCSub {w1} = {w1} ∧ wM.BSCCInter {w1} = {w1} := by
  have h01 : wM.GraphReach w0 w1 := Relation.ReflTransGen.single (by
    simp [DTMC.stepRel_iff, wM_trans, witnessDTMC, RatDTMC.transEntry_eq_getD])
  have hnot_bscc0 : ¬ wM.InBSCC w0 := fun h => by
    have h10 := h w1 h01
    rw [wM_graphReach_w1] at h10
    exact (by decide : w0 ≠ w1) h10
  have hbscc1 : wM.InBSCC w1 := fun v hv => by
    rw [(wM_graphReach_w1 v).mp hv]; exact Relation.ReflTransGen.refl
  constructor
  · ext s
    fin_cases s
    · exact ⟨fun h => False.elim (hnot_bscc0 h.1), fun h => by simp at h⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨hbscc1, fun v hv => (wM_graphReach_w1 v).mp hv⟩⟩
    · exact ⟨fun h => by have := h.2 w2 Relation.ReflTransGen.refl; simp at this,
        fun h => by simp at h⟩
  · ext s
    fin_cases s
    · exact ⟨fun h => False.elim (hnot_bscc0 h.1), fun h => by simp at h⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨hbscc1, w1, Relation.ReflTransGen.refl, rfl⟩⟩
    · refine ⟨fun ⟨_, v, hv, hv1⟩ => ?_, fun h => by simp at h⟩
      rw [wM_graphReach_w2] at hv
      rw [hv] at hv1
      exact False.elim ((by decide : w2 ≠ w1) hv1)

/-- Concrete `rPCTL` formula `P_{≥ 1/2}(□̇ a₀)`. -/
@[expose] def witnessRPCTLFormula : RPCTLFormula ℕ :=
  .probAlways .ge (1 / 2) (.atom 0)

/-- Exact 5-valued robust evaluation of `witnessRPCTLFormula` on `witnessDTMC`:
`□ a₀` has probability `0 < 1/2`, whereas `◇□ a₀`, `□◇ a₀`, and `◇ a₀` all have probability
`2/3 ≥ 1/2`, yielding the intermediate robustness value `0111 ∈ 𝔹₄`. -/
theorem witnessRPCTLFormula_rEval :
    witnessRPCTLFormula.rEval (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩ =
      TruthVal.v0111 := by
  classical
  change witnessRPCTLFormula.rEval wM w0 = TruthVal.v0111
  have hlab : ∀ s' : Fin 3, (0 : ℕ) ∈ wM.label s' ↔ s' = w1 := fun s' => by
    fin_cases s' <;> simp [wM_label, witnessDTMC, RatDTMC.labelAt_eq_getD]
  have hset : ∀ k : Fin 4,
      {s' : Fin 3 | (PCTLFormula.rEval wM s' (.atom 0)).bit k = true} = {w1} := by
    intro k
    ext s'
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, PCTLFormula.rEval_atom]
    fin_cases k <;> by_cases h : s' = w1 <;>
      simp only [hlab, h, ↓reduceIte] <;> decide
  have hcoB : wM.prob w0 (DTMC.CoBuchiEvent {w1}) = 2 / 3 := by
    rw [wM.prob_coBuchiEvent_eq_reach, wM_bscc_eq.1, wM_reach_w1]
  rw [witnessRPCTLFormula, PCTLFormula.rEval_probAlways]
  apply TruthVal.ofBits_of_b1
  · simp only [hset 0, wM_safe_w1, CompOp.eval_ge, decide_eq_false_iff_not]; norm_num
  · simp only [hset 1, hcoB, CompOp.eval_ge, decide_eq_true_eq]; norm_num

/-- Positive joint witness for `rPCTLModelChecking` (`Theorem 1`). -/
theorem witness_rPCTLModelChecking_pos :
    (⟨witnessDTMC, witnessRPCTLFormula, TruthVal.v0111⟩ : RPCTLMCInstance) ∈
      rPCTLModelChecking := by
  refine ⟨witnessDTMC_valid, ?_, ?_, ?_⟩
  · simp [witnessRPCTLFormula, PCTLFormula.validThresholds_probAlways]; norm_num
  · simp [witnessRPCTLFormula, PCTLFormula.validAP_probAlways, PCTLFormula.validAP_atom,
      witnessDTMC]
  · change TruthVal.v0111 ≤ witnessRPCTLFormula.rEval
      (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩
    rw [witnessRPCTLFormula_rEval]

/-- Negative joint witness for `rPCTLModelChecking` (`Theorem 1`). -/
theorem witness_rPCTLModelChecking_neg :
    (⟨witnessDTMC, witnessRPCTLFormula, TruthVal.v1111⟩ : RPCTLMCInstance) ∉
      rPCTLModelChecking := by
  rintro ⟨_, _, _, hle⟩
  change TruthVal.v1111 ≤ witnessRPCTLFormula.rEval
    (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩ at hle
  rw [witnessRPCTLFormula_rEval] at hle
  exact (by decide : ¬ TruthVal.v1111 ≤ TruthVal.v0111) hle

/-- Equivalent 4-node `PCTL*(◇,□)`/`rPCTL*` formula DAG for `P_{≥ 1/2}(□̇ a₀)`. -/
@[expose] def witnessStarDAG : PCTLStarDAG :=
  ⟨[.stateAtom 0, .pathOfState 0, .pathAlways 1, .stateProb .ge (1 / 2) 2], 3⟩

/-- `witnessStarDAG` is a valid formula DAG over `2` atomic propositions. -/
theorem witnessStarDAG_valid : witnessStarDAG.Valid 2 := by
  refine ⟨by decide, by decide, fun k hk => ?_⟩
  simp only [witnessStarDAG, List.length_cons, List.length_nil] at hk
  interval_cases k
  · simp [witnessStarDAG]
  · simp [witnessStarDAG, StarDAGNode.validAt_pathOfState]
  · simp [witnessStarDAG, StarDAGNode.validAt_pathAlways]
  · simp [witnessStarDAG, StarDAGNode.validAt_stateProb]; norm_num

/-- `witnessStarDAG` unfolds to the exact `rPCTL*` embedding of `witnessRPCTLFormula`. -/
theorem witnessStarDAG_toFormula :
    witnessStarDAG.toFormula = witnessRPCTLFormula.toStar := by
  rw [PCTLStarDAG.toFormula_eq_unfoldState, witnessRPCTLFormula, PCTLFormula.toStar_probAlways,
    PCTLFormula.toStar_atom]
  rw [PCTLStarDAG.unfoldState]
  simp only [witnessStarDAG, List.getD_cons_succ, List.getD_cons_zero,
    show (2 : ℕ) < 3 by decide, ↓reduceDIte]
  rw [PCTLStarDAG.unfoldPath]
  simp only [List.getD_cons_succ, List.getD_cons_zero, show (1 : ℕ) < 2 by decide, ↓reduceDIte]
  rw [PCTLStarDAG.unfoldPath]
  simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 1 by decide, ↓reduceDIte]
  rw [PCTLStarDAG.unfoldState]
  rfl

/-- Exact 5-valued evaluation of `witnessStarDAG` on `witnessDTMC`. -/
theorem witnessStarDAG_rEval :
    witnessStarDAG.toFormula.rEval (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩ =
      TruthVal.v0111 := by
  rw [witnessStarDAG_toFormula, PCTLFormula.toStar_rEval, witnessRPCTLFormula_rEval]

/-- Positive joint witness for `rPCTLStarModelChecking` (`Theorem 3`). -/
theorem witness_rPCTLStarModelChecking_pos :
    (⟨witnessDTMC, witnessStarDAG, TruthVal.v0111⟩ : RPCTLStarMCInstance) ∈
      rPCTLStarModelChecking := by
  refine ⟨witnessDTMC_valid, witnessStarDAG_valid, ?_⟩
  change TruthVal.v0111 ≤ witnessStarDAG.toFormula.rEval
    (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩
  rw [witnessStarDAG_rEval]

/-- Negative joint witness for `rPCTLStarModelChecking` (`Theorem 3`). -/
theorem witness_rPCTLStarModelChecking_neg :
    (⟨witnessDTMC, witnessStarDAG, TruthVal.v1111⟩ : RPCTLStarMCInstance) ∉
      rPCTLStarModelChecking := by
  rintro ⟨_, _, hle⟩
  change TruthVal.v1111 ≤ witnessStarDAG.toFormula.rEval
    (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩ at hle
  rw [witnessStarDAG_rEval] at hle
  exact (by decide : ¬ TruthVal.v1111 ≤ TruthVal.v0111) hle

/-- Joint positive and negative witnesses for `pctlStarModelChecking` and Theorem 2's backward
DAG translation `rpctlStarToPCTLStarDAG`: `witnessStarDAG` fails classical `PCTL*(◇,□)` at `s₀`,
whereas its Theorem 2 translation at threshold `0111` holds at `s₀`. -/
theorem witness_pctlStarModelChecking_pos_and_neg :
    (⟨witnessDTMC, rpctlStarToPCTLStarDAG 0 witnessStarDAG TruthVal.v0111⟩ : PCTLStarMCInstance) ∈
      pctlStarModelChecking ∧
    (⟨witnessDTMC, witnessStarDAG⟩ : PCTLStarMCInstance) ∉ pctlStarModelChecking := by
  constructor
  · refine ⟨witnessDTMC_valid,
      rpctlStarToPCTLStarDAG_valid 0 (by decide) witnessStarDAG witnessStarDAG_valid .v0111, ?_⟩
    change (rpctlStarToPCTLStarDAG 0 witnessStarDAG TruthVal.v0111).toFormula.Sat
      (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩
    rw [← rpctlStarToPCTLStarDAG_sem 0 witnessStarDAG witnessStarDAG_valid .v0111,
      witnessStarDAG_rEval]
  · rintro ⟨_, _, hsat⟩
    change witnessStarDAG.toFormula.Sat
      (witnessDTMC.toNatDTMC witnessDTMC_valid) ⟨0, by decide⟩ at hsat
    have himp : witnessStarDAG.toFormula.ImplicationFree := by
      rw [witnessStarDAG_toFormula]; trivial
    have htop := (witnessStarDAG.toFormula.sat_iff_rEval_eq_top
      (witnessDTMC.toNatDTMC witnessDTMC_valid) himp ⟨0, by decide⟩).mp hsat
    rw [witnessStarDAG_rEval] at htop
    exact (by decide : TruthVal.v0111 ≠ TruthVal.v1111) htop

end Papers.arxiv_2306_05806
