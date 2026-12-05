module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukáš Holík, Jiří Šimáček, "Optimizing an
   LTS-Simulation Algorithm (Technical Report)", arXiv:2307.04235,
   https://arxiv.org/abs/2307.04235. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04235.Complexity
public import Papers.arxiv_2307_04235.TreeAutomataComplexity
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Joint Witnesses for `arXiv:2307.04235`

This module constructs concrete, non-degenerate finite LTS and finite bottom-up tree automaton
witnesses simultaneously inhabiting the hypotheses and verifying non-trivial conclusions of the
main theorems in this formalization:

- `lts_joint_nonvacuity_witness`: a 3-state, 2-label LTS with a strict nontrivial preorder `I`
  jointly instantiating Theorem 1 (`theorem_LRT`), Claim 1 (`claim1_skip_not_in`), Claim 2
  (`claim2_restrict_remove`), OLRT correctness (`olrt_correct`), OLRT space and overall time
  complexity (`olrt_space_bound`, `olrt_overall_time_bound`), and LRT complexity comparison
  (`lrt_whileLoop_time_and_space_bound`), while strictly separating `I`, `maxSim T I`, and `=`.
- `tree_automaton_joint_nonvacuity_witness`: a 3-state, 2-symbol, 7-rule bottom-up tree automaton
  with maximum rank `2` jointly instantiating Theorem 2 (`tree_sim_theorem`), downward OLRT/LRT
  complexity (`downward_olrt_complexity`, `downward_lrt_complexity`), and both unconditional and
  regime-specialized upward OLRT/LRT complexity (`upward_olrt_complexity`,
  `upward_olrt_complexity_of_le`, `upward_lrt_complexity`), with strict nontrivial downward and
  upward simulations.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section LTSWitness

/-- Concrete 3-state, 2-label witness LTS: `0 -0-> 1`, `1 -1-> 2`, `2 -0-> 2`, `2 -1-> 2`. -/
def witnessLTS : LTS (Fin 3) (Fin 2) where
  Tr u a v :=
    (u = 0 ∧ a = 0 ∧ v = 1) ∨
    (u = 1 ∧ a = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 2)

/-- Concrete strict nontrivial initial preorder `x ≤ y` on `Fin 3`. -/
def witnessPreorder (x y : Fin 3) : Prop := x ≤ y

/-- `witnessPreorder` is a preorder on `Fin 3`. -/
instance witnessPreorder_isPreorder : IsPreorder (Fin 3) witnessPreorder where
  refl := fun _ ↦ le_rfl
  trans := fun _ _ _ ↦ le_trans

/-- **Joint non-vacuity witness for LTS algorithms and complexity bounds**:
on the 3-state, 2-label LTS `witnessLTS` with nontrivial preorder `witnessPreorder`, the hypotheses
of Theorem 1 (`theorem_LRT`), Claim 1 (`claim1_skip_not_in`), Claim 2 (`claim2_restrict_remove`),
OLRT correctness (`olrt_correct`), OLRT space/time bounds (`olrt_space_bound`,
`olrt_overall_time_bound`), and LRT complexity bounds (`lrt_whileLoop_time_and_space_bound`) are
simultaneously satisfied, with `witnessPreorder 0 1`, `¬maxSim witnessLTS witnessPreorder 0 1`,
`maxSim witnessLTS witnessPreorder 0 2`, and `¬maxSim witnessLTS witnessPreorder 2 0`. -/
theorem lts_joint_nonvacuity_witness :
    let T := witnessLTS
    let I := witnessPreorder
    let pr₀_I := coarsestPairOfRel I
    let pr₀ := coarsestPairOfRel (interOut T I)
    (I 0 1 ∧ ¬maxSim T I 0 1 ∧ maxSim T I 0 2 ∧ ¬maxSim T I 2 0) ∧
    (∃ stLRT, LRTReachable T pr₀_I stLRT ∧ LRTTerminal stLRT ∧
      stLRT.pr.IsCoarsestInducing (maxSim T I) ∧
      ∃ trLRT : LRTTrace T pr₀_I,
        lrtLines14to16Work trLRT + lrtLines17to20Work trLRT ≤
          2 * ((coarsestPairOfRel (maxSim T I)).partition.parts.card * totalTransCard T)) ∧
    (∃ stIn, LRTInReachable T pr₀_I stIn ∧ LRTInTerminal T stIn ∧
      stIn.pr.IsCoarsestInducing (maxSim T I)) ∧
    (∀ B ∈ pr₀.partition.parts, ∀ a : Fin 2,
      lrtRestrictedStepState T (LRTState.init T pr₀) B a =
        lrtStepState T (LRTState.init T pr₀) B a) ∧
    (∃ stOLRT, OLRTReachable T pr₀ stOLRT ∧ OLRTTerminal T stOLRT ∧
      stOLRT.pr.IsCoarsestInducing (maxSim T I) ∧
      olrtStateSpace T stOLRT ≤ 2 * olrtSpaceExpr T I ∧
      ∃ trOLRT : OLRTTrace T pr₀,
        initOutRefinementWork T pr₀_I [0, 1] +
          Fintype.card (Fin 2) * Fintype.card (Fin 3) +
          (trOLRT.state (Fin.last trOLRT.len)).pr.partition.parts.card ^ 2 +
          olrtCounterAllocWork trOLRT +
          olrtLines14to16Work trOLRT +
          olrtLines17to20Work trOLRT ≤
          olrtTimeExpr T I) := by
  let T := witnessLTS
  let I := witnessPreorder
  let pr₀_I := coarsestPairOfRel I
  let pr₀ := coarsestPairOfRel (interOut T I)
  have hc_I : pr₀_I.IsCoarsestInducing I := coarsestPairOfRel_isCoarsestInducing I
  have hc : pr₀.IsCoarsestInducing (interOut T I) :=
    coarsestPairOfRel_isCoarsestInducing (interOut T I)
  -- Non-triviality of `I` and `maxSim T I`.
  have hI01 : I 0 1 := by unfold I witnessPreorder; decide
  have hn01 : ¬maxSim T I 0 1 := by
    intro h01
    have htr : T.Tr 0 0 1 := Or.inl ⟨rfl, rfl, rfl⟩
    obtain ⟨v, hv, _⟩ := maxSim_isHomSimulation T I h01 0 1 htr
    rcases hv with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> simp at h
  have h02 : maxSim T I 0 2 := by
    refine le_maxSim (ρ := fun x y ↦ x = y ∨ y = 2) ?_ ?_ (Or.inr rfl)
    · rintro x y (rfl | rfl)
      · exact le_rfl
      · unfold I witnessPreorder; fin_cases x <;> decide
    · rintro x y (rfl | rfl) a x' htr
      · exact ⟨x', htr, Or.inl rfl⟩
      · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr rfl⟩
  have hn20 : ¬maxSim T I 2 0 := fun h ↦ by
    have hle : (2 : Fin 3) ≤ 0 := maxSim_subset h
    exact (by decide : ¬((2 : Fin 3) ≤ 0)) hle
  -- Theorem 1 + LRT complexity.
  have hLRT := theorem_LRT T hc_I
  obtain ⟨stLRT, hrLRT, htLRT⟩ := hLRT.2.1
  obtain ⟨trLRT, _⟩ := exists_lrtTrace_of_reachable hrLRT
  -- Claim 1.
  have hC1 := claim1_skip_not_in T hc_I
  obtain ⟨stIn, hrIn, htIn⟩ := hC1.2.1
  -- Claim 2 at initial state of LRT on `I ∩ Out`.
  have hout0 : LRTOutInvariant T (LRTState.init T pr₀) :=
    lrtOutInvariant_of_reachable T hc ((lrtReachable_iff T pr₀ _).mpr Relation.ReflTransGen.refl)
  -- OLRT correctness, space bound, and overall time bound.
  have hOLRT := olrt_correct T hc
  obtain ⟨stOLRT, hrOLRT, htOLRT⟩ := hOLRT.2.1
  obtain ⟨trOLRT, _⟩ := exists_olrtTrace_of_reachable hrOLRT
  refine ⟨⟨hI01, hn01, h02, hn20⟩,
    ⟨stLRT, hrLRT, htLRT, hLRT.2.2 stLRT hrLRT htLRT,
      ⟨trLRT, (lrt_whileLoop_time_and_space_bound hc_I trLRT).1⟩⟩,
    ⟨stIn, hrIn, htIn, hC1.2.2 stIn hrIn htIn⟩,
    fun B hB a ↦ (claim2_restrict_remove T hout0 (by simpa using hB) a).2,
    ⟨stOLRT, hrOLRT, htOLRT, hOLRT.2.2 stOLRT hrOLRT htOLRT,
      olrt_space_bound hc hrOLRT,
      ⟨trOLRT, olrt_overall_time_bound hc_I hc (labels := [0, 1]) (by rfl) trOLRT⟩⟩⟩

end LTSWitness

section TreeAutomatonWitness

/-- Ranking function for the witness tree automaton: `0` has rank 0, `1` has rank 2. -/
private def witnessRank : Fin 2 → ℕ
  | 0 => 0
  | 1 => 2

private def rLeaf0 : TARule (Fin 3) (Fin 2) witnessRank := ⟨0, Fin.elim0, 0⟩
private def rLeaf1 : TARule (Fin 3) (Fin 2) witnessRank := ⟨0, Fin.elim0, 1⟩
private def rBin00 : TARule (Fin 3) (Fin 2) witnessRank :=
  ⟨1, fun i ↦ if i.1 = 0 then 0 else 0, 1⟩
private def rBin11_1 : TARule (Fin 3) (Fin 2) witnessRank :=
  ⟨1, fun i ↦ if i.1 = 0 then 1 else 1, 1⟩
private def rBin01 : TARule (Fin 3) (Fin 2) witnessRank :=
  ⟨1, fun i ↦ if i.1 = 0 then 0 else 1, 2⟩
private def rBin10 : TARule (Fin 3) (Fin 2) witnessRank :=
  ⟨1, fun i ↦ if i.1 = 0 then 1 else 0, 2⟩
private def rBin11_2 : TARule (Fin 3) (Fin 2) witnessRank :=
  ⟨1, fun i ↦ if i.1 = 0 then 1 else 1, 2⟩

/-- Concrete 3-state, 2-symbol, 7-rule bottom-up tree automaton with `maxRank = 2`,
`final = {2}`, and strict nontrivial downward and upward simulations. -/
def witnessTA : TreeAutomaton (Fin 3) (Fin 2) where
  rank := witnessRank
  rules := {rLeaf0, rLeaf1, rBin00, rBin11_1, rBin01, rBin10, rBin11_2}
  final := {2}

private theorem mem_witnessTA_rules (t : TARule (Fin 3) (Fin 2) witnessRank) :
    t ∈ witnessTA.rules ↔
      t = rLeaf0 ∨ t = rLeaf1 ∨ t = rBin00 ∨ t = rBin11_1 ∨
      t = rBin01 ∨ t = rBin10 ∨ t = rBin11_2 := by
  change t ∈ ({rLeaf0, rLeaf1, rBin00, rBin11_1, rBin01, rBin10, rBin11_2} :
    Finset (TARule (Fin 3) (Fin 2) witnessRank)) ↔ _
  simp

/-- **Joint non-vacuity witness for tree-automaton simulation and complexity theorems**:
on the 3-state, 2-symbol, 7-rule automaton `witnessTA`, all hypotheses of Theorem 2
(`tree_sim_theorem`), downward OLRT/LRT complexity (`downward_olrt_complexity`,
`downward_lrt_complexity`), and both unconditional and regime-specialized upward OLRT/LRT
complexity (`upward_olrt_complexity`, `upward_olrt_complexity_of_le`, `upward_lrt_complexity`)
hold jointly, with strict nontrivial downward and upward simulations (`D 0 1 ∧ ¬D 1 0`,
`U 0 1 ∧ ¬U 1 0 ∧ ¬U 2 0`) and `|Q| ≤ |Env|`, `|Q/U| ≤ |Env/U|`, `r_m ≤ |Σ|`. -/
theorem tree_automaton_joint_nonvacuity_witness :
    let A := witnessTA
    (maxDownwardSim A 0 1 ∧ ¬maxDownwardSim A 1 0) ∧
    (maxUpwardSim A (maxDownwardSim A) 0 1 ∧
      ¬maxUpwardSim A (maxDownwardSim A) 1 0 ∧
      ¬maxUpwardSim A (maxDownwardSim A) 2 0) ∧
    (Fintype.card (Fin 3) ≤ A.envSet.card ∧ qQuotU A ≤ envQuotU A ∧
      A.maxRank ≤ Fintype.card (Fin 2)) ∧
    (∀ q r : Fin 3,
      (maxSim (downwardLTS A) (downwardInit A) (Sum.inl q) (Sum.inl r) ↔ maxDownwardSim A q r) ∧
      (maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A)) (Sum.inl q) (Sum.inl r) ↔
        maxUpwardSim A (maxDownwardSim A) q r)) ∧
    (olrtSpaceExpr (downwardLTS A) (downwardInit A) ≤ spaceD A ∧
      olrtDownwardSpecializedTime A ≤ 5 * timeD A) ∧
    (lrtSpaceExpr (downwardLTS A) (downwardInit A) = spaceDOld A ∧
      lrtTimeExpr (downwardLTS A) (downwardInit A) ≤ 2 * timeDOld A) ∧
    (olrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 4 * spaceU A ∧
      olrtUpwardSpecializedTime A ≤ 8 * timeU A) ∧
    (lrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 8 * spaceUOld A ∧
      lrtTimeExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 12 * timeUOld A) := by
  classical
  let A := witnessTA
  have hrLeaf0 : rLeaf0 ∈ A.rules := (mem_witnessTA_rules _).mpr (Or.inl rfl)
  have hrLeaf1 : rLeaf1 ∈ A.rules := (mem_witnessTA_rules _).mpr (Or.inr (Or.inl rfl))
  have hrBin00 : rBin00 ∈ A.rules := (mem_witnessTA_rules _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hrBin11_1 : rBin11_1 ∈ A.rules :=
    (mem_witnessTA_rules _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hrBin01 : rBin01 ∈ A.rules :=
    (mem_witnessTA_rules _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hrBin11_2 : rBin11_2 ∈ A.rules :=
    (mem_witnessTA_rules _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  -- 1. Downward simulation separation: `D 0 1 ∧ ¬D 1 0`.
  have hD01 : maxDownwardSim A 0 1 := by
    refine le_maxDownwardSim (D := fun q r ↦ q = r ∨ (q = 0 ∧ r = 1))
      ((isDownwardSimulation_iff A _).mpr ?_) (Or.inr ⟨rfl, rfl⟩)
    rintro q r (rfl | ⟨rfl, rfl⟩) t ht hrhs
    · exact ⟨t.lhs, by subst hrhs; cases t; exact ht, fun _ ↦ Or.inl rfl⟩
    · have ht0 : t = rLeaf0 := by
        have ht' := (mem_witnessTA_rules t).mp ht
        rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        all_goals (exfalso; exact (by decide : ¬(_ = (0 : Fin 3))) hrhs)
      subst ht0
      exact ⟨Fin.elim0, hrLeaf1, fun i ↦ Fin.elim0 i⟩
  have hnD10 : ¬maxDownwardSim A 1 0 := by
    intro h10
    obtain ⟨lhs', ht', _⟩ :=
      (isDownwardSimulation_iff A _).mp (maxDownwardSim_isDownwardSimulation A) 1 0 h10
        rBin00 hrBin00 rfl
    have ht'' := (mem_witnessTA_rules _).mp ht'
    rcases ht'' with h | h | h | h | h | h | h
    all_goals
      have hsym := congrArg TARule.sym h
      have hrhs := congrArg TARule.rhs h
      first
        | exact (by decide : (1 : Fin 2) ≠ 0) hsym
        | exact (by decide : (0 : Fin 3) ≠ 1) hrhs
        | exact (by decide : (0 : Fin 3) ≠ 2) hrhs
  -- 2. Upward simulation separation: `U 0 1 ∧ ¬U 1 0 ∧ ¬U 2 0`.
  have hU01 : maxUpwardSim A (maxDownwardSim A) 0 1 := by
    refine le_maxUpwardSim (U := fun q r ↦ q = r ∨ (q = 0 ∧ r = 1))
      ((isUpwardSimulation_iff A _ _).mpr ?_) (Or.inr ⟨rfl, rfl⟩)
    rintro q r (rfl | ⟨rfl, rfl⟩)
    · refine ⟨fun t ht i hi ↦ ⟨t.lhs, t.rhs, by cases t; exact ht, hi, Or.inl rfl, fun _ _ ↦
        refl_of (maxDownwardSim A) _⟩, id⟩
    · refine ⟨fun t ht i hlhs ↦ ?_, fun h0F ↦ by
        exact ((by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))) h0F).elim⟩
      have ht' := (mem_witnessTA_rules t).mp ht
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · refine ⟨rBin11_1.lhs, 1, hrBin11_1, by fin_cases i <;> rfl, Or.inl rfl, fun j _ ↦ ?_⟩
        fin_cases j <;> exact hD01
      · exfalso; fin_cases i <;> exact (by decide : (1 : Fin 3) ≠ 0) hlhs
      · refine ⟨rBin11_2.lhs, 2, hrBin11_2, by fin_cases i <;> rfl, Or.inl rfl, fun j hji ↦ ?_⟩
        fin_cases i
        · fin_cases j
          · exact (hji rfl).elim
          · exact refl_of (maxDownwardSim A) 1
        · exact ((by decide : (1 : Fin 3) ≠ 0) hlhs).elim
      · refine ⟨rBin11_2.lhs, 2, hrBin11_2, by fin_cases i <;> rfl, Or.inl rfl, fun j hji ↦ ?_⟩
        fin_cases i
        · exact ((by decide : (1 : Fin 3) ≠ 0) hlhs).elim
        · fin_cases j
          · exact refl_of (maxDownwardSim A) 1
          · exact (hji rfl).elim
      · exfalso; fin_cases i <;> exact (by decide : (1 : Fin 3) ≠ 0) hlhs
  have hnU12 : ¬maxUpwardSim A (maxDownwardSim A) 1 2 := by
    intro h12
    obtain ⟨lhs', r', ht', hlhs0, _, _⟩ :=
      ((isUpwardSimulation_iff A _ _).mp
        (maxUpwardSim_isUpwardSimulation A (maxDownwardSim A)) 1 2 h12).1
        rBin11_1 hrBin11_1 ⟨0, by decide⟩ rfl
    have ht'' := (mem_witnessTA_rules _).mp ht'
    rcases ht'' with h | h | h | h | h | h | h
    · exact (by decide : (1 : Fin 2) ≠ 0) (congrArg TARule.sym h)
    · exact (by decide : (1 : Fin 2) ≠ 0) (congrArg TARule.sym h)
    all_goals
      cases h
      first
        | exact (by decide : (0 : Fin 3) ≠ 2) hlhs0
        | exact (by decide : (1 : Fin 3) ≠ 2) hlhs0
  have hnU10 : ¬maxUpwardSim A (maxDownwardSim A) 1 0 := by
    intro h10
    obtain ⟨lhs', r', ht', hlhs0, hUr', hDj⟩ :=
      ((isUpwardSimulation_iff A _ _).mp
        (maxUpwardSim_isUpwardSimulation A (maxDownwardSim A)) 1 0 h10).1
        rBin11_1 hrBin11_1 ⟨0, by decide⟩ rfl
    have hD1 : maxDownwardSim A 1 (lhs' ⟨1, by decide⟩) :=
      hDj ⟨1, by decide⟩ (by decide)
    have ht'' := (mem_witnessTA_rules _).mp ht'
    rcases ht'' with h | h | h | h | h | h | h
    · exact (by decide : (1 : Fin 2) ≠ 0) (congrArg TARule.sym h)
    · exact (by decide : (1 : Fin 2) ≠ 0) (congrArg TARule.sym h)
    · cases h; exact hnD10 hD1
    · have heq : lhs' ⟨0, by decide⟩ = 1 := by cases h; rfl
      exact (by decide : (0 : Fin 3) ≠ 1) (hlhs0.symm.trans heq)
    · cases h; exact hnU12 hUr'
    · have heq : lhs' ⟨0, by decide⟩ = 1 := by cases h; rfl
      exact (by decide : (0 : Fin 3) ≠ 1) (hlhs0.symm.trans heq)
    · have heq : lhs' ⟨0, by decide⟩ = 1 := by cases h; rfl
      exact (by decide : (0 : Fin 3) ≠ 1) (hlhs0.symm.trans heq)
  have hnU20 : ¬maxUpwardSim A (maxDownwardSim A) 2 0 := by
    intro h20
    have h0F : (0 : Fin 3) ∈ A.final :=
      ((isUpwardSimulation_iff A _ _).mp
        (maxUpwardSim_isUpwardSimulation A (maxDownwardSim A)) 2 0 h20).2 (by decide)
    exact (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))) h0F
  -- 3. Regime bounds: `A.maxRank ≤ |Σ|`, `|Q| ≤ |Env|`, and `|Q/U| ≤ |Env/U|`.
  have hrm : A.maxRank ≤ Fintype.card (Fin 2) := by
    rw [A.maxRank_le_iff]
    intro t _
    have hsym : t.sym = 0 ∨ t.sym = 1 := by
      generalize t.sym = s
      fin_cases s <;> simp
    rcases hsym with h | h <;> simp [A, witnessTA, witnessRank, h]
  -- Four distinct environments separating `(holePos ∈ {0, 1}) × (rhs ∈ {1, 2})`.
  let e1 : EnvNode A := ⟨rBin00.toEnv ⟨0, by decide⟩,
    (A.mem_envSet _).mpr ⟨rBin00, hrBin00, ⟨0, by decide⟩, rfl⟩⟩
  let e2 : EnvNode A := ⟨rBin00.toEnv ⟨1, by decide⟩,
    (A.mem_envSet _).mpr ⟨rBin00, hrBin00, ⟨1, by decide⟩, rfl⟩⟩
  let e3 : EnvNode A := ⟨rBin01.toEnv ⟨0, by decide⟩,
    (A.mem_envSet _).mpr ⟨rBin01, hrBin01, ⟨0, by decide⟩, rfl⟩⟩
  let e4 : EnvNode A := ⟨rBin01.toEnv ⟨1, by decide⟩,
    (A.mem_envSet _).mpr ⟨rBin01, hrBin01, ⟨1, by decide⟩, rfl⟩⟩
  have hlen1 : 0 < e1.1.ctx.length := by
    change 0 < (rBin00.toEnv ⟨0, by decide⟩).ctx.length
    rw [TARule.toEnv_ctx_length]; decide
  have hlen2 : 0 < e2.1.ctx.length := by
    change 0 < (rBin00.toEnv ⟨1, by decide⟩).ctx.length
    rw [TARule.toEnv_ctx_length]; decide
  have hlen3 : 0 < e3.1.ctx.length := by
    change 0 < (rBin01.toEnv ⟨0, by decide⟩).ctx.length
    rw [TARule.toEnv_ctx_length]; decide
  have hlen4 : 0 < e4.1.ctx.length := by
    change 0 < (rBin01.toEnv ⟨1, by decide⟩).ctx.length
    rw [TARule.toEnv_ctx_length]; decide
  have hctx1_0 : e1.1.ctx[0]'hlen1 = none := by
    change (rBin00.toEnv ⟨0, by decide⟩).ctx[0]'hlen1 = none
    rw [TARule.toEnv_ctx_getElem]; rfl
  have hctx2_0 : e2.1.ctx[0]'hlen2 = some 0 := by
    change (rBin00.toEnv ⟨1, by decide⟩).ctx[0]'hlen2 = some 0
    rw [TARule.toEnv_ctx_getElem]; rfl
  have hctx3_0 : e3.1.ctx[0]'hlen3 = none := by
    change (rBin01.toEnv ⟨0, by decide⟩).ctx[0]'hlen3 = none
    rw [TARule.toEnv_ctx_getElem]; rfl
  have hctx4_0 : e4.1.ctx[0]'hlen4 = some 0 := by
    change (rBin01.toEnv ⟨1, by decide⟩).ctx[0]'hlen4 = some 0
    rw [TARule.toEnv_ctx_getElem]; rfl
  have hne_ctx : ∀ (a b : EnvNode A) (ha : 0 < a.1.ctx.length) (hb : 0 < b.1.ctx.length),
      a.1.ctx[0]'ha = none → b.1.ctx[0]'hb = some 0 →
      ¬maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A)) (Sum.inr a) (Sum.inr b) := by
    intro a b ha hb h0a h0b hsim
    have hinit := (upwardInit_inr_iff A (maxDownwardSim A) a b).mp (maxSim_subset hsim)
    have hm := hinit.2.2 0 ha hb
    rw [h0a, h0b] at hm
    exact hm
  have hne_rhs : ∀ (a b : EnvNode A), a.1.rhs = 2 → b.1.rhs = 1 →
      ¬maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A)) (Sum.inr a) (Sum.inr b) := by
    intro a b ha hb hsim
    have htr : (upwardLTS A).Tr (Sum.inr a) (Sum.inl a.1.sym) (Sum.inl a.1.rhs) :=
      (upwardLTS_tr_iff A _ _ _).mpr ⟨rfl, rfl⟩
    obtain ⟨w, hw, hsim_w⟩ :=
      maxSim_isHomSimulation (upwardLTS A) (upwardInit A (maxDownwardSim A)) hsim
        (Sum.inl a.1.sym) (Sum.inl a.1.rhs) htr
    rw [upwardLTS_tr_iff] at hw
    cases w with
    | inr _ => exact hw.elim
    | inl q =>
      have hq : q = 1 := hw.2.symm.trans hb
      subst hq
      rw [ha] at hsim_w
      have h1F : (1 : Fin 3) ∈ A.final :=
        ((upwardInit_inl_iff A (maxDownwardSim A) 2 1).mp (maxSim_subset hsim_w)) (by decide)
      exact (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))) h1F
  have hQE : Fintype.card (Fin 3) ≤ A.envSet.card := by
    have hsub : ({e1.1, e2.1, e3.1, e4.1} : Finset (TAEnv (Fin 3) (Fin 2))) ⊆ A.envSet := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact e1.2
      · exact e2.2
      · exact e3.2
      · exact e4.2
    have hcard4 : ({e1.1, e2.1, e3.1, e4.1} : Finset (TAEnv (Fin 3) (Fin 2))).card = 4 := by
      have h12 : e1.1 ≠ e2.1 := fun h ↦ by
        have hget := congrArg (fun e : TAEnv (Fin 3) (Fin 2) ↦ e.ctx[0]?) h
        rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
          hctx1_0, hctx2_0] at hget
        cases hget
      have h13 : e1.1 ≠ e3.1 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (by simpa [e1, e3, rBin00, rBin01] using congrArg TAEnv.rhs h)
      have h14 : e1.1 ≠ e4.1 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (by simpa [e1, e4, rBin00, rBin01] using congrArg TAEnv.rhs h)
      have h23 : e2.1 ≠ e3.1 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (by simpa [e2, e3, rBin00, rBin01] using congrArg TAEnv.rhs h)
      have h24 : e2.1 ≠ e4.1 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 2) (by simpa [e2, e4, rBin00, rBin01] using congrArg TAEnv.rhs h)
      have h34 : e3.1 ≠ e4.1 := fun h ↦ by
        have hget := congrArg (fun e : TAEnv (Fin 3) (Fin 2) ↦ e.ctx[0]?) h
        rw [List.getElem?_eq_getElem hlen3, List.getElem?_eq_getElem hlen4,
          hctx3_0, hctx4_0] at hget
        cases hget
      simp [h12, h13, h14, h23, h24, h34]
    have hle := Finset.card_le_card hsub
    rw [hcard4] at hle
    have : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  have hQU : qQuotU A ≤ envQuotU A := by
    obtain ⟨_, hQeq, hEeq, _⟩ := upward_quotient_split A
    let simUp := maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A))
    let Pup := (coarsestPairOfRel simUp).partition
    have hQeq' : (Pup.parts.filter (fun B ↦ ∃ q : Fin 3, Sum.inl q ∈ B)).card = qQuotU A := by
      convert hQeq
    have hEeq' : (Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)).card = envQuotU A := by
      convert hEeq
    have hQle : qQuotU A ≤ 3 := by
      rw [← hQeq']
      have hsub : Pup.parts.filter (fun B ↦ ∃ q : Fin 3, Sum.inl q ∈ B) ⊆
          (Finset.univ : Finset (Fin 3)).image (fun q ↦ Pup.part (Sum.inl q)) := by
        intro B hB
        obtain ⟨hBmem, q, hqB⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, Pup.part_eq_of_mem hBmem hqB⟩
      calc (Pup.parts.filter (fun B ↦ ∃ q : Fin 3, Sum.inl q ∈ B)).card
          ≤ ((Finset.univ : Finset (Fin 3)).image (fun q ↦ Pup.part (Sum.inl q))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := by simp
    have hEle : 4 ≤ envQuotU A := by
      rw [← hEeq']
      let B1 := Pup.part (Sum.inr e1)
      let B2 := Pup.part (Sum.inr e2)
      let B3 := Pup.part (Sum.inr e3)
      let B4 := Pup.part (Sum.inr e4)
      have hmemE : ∀ e : EnvNode A,
          Pup.part (Sum.inr e) ∈ Pup.parts.filter (fun B ↦ ∃ e' : EnvNode A, Sum.inr e' ∈ B) :=
        fun e ↦ Finset.mem_filter.mpr ⟨Pup.part_mem.mpr (Finset.mem_univ _), e,
          Pup.mem_part_self.mpr (Finset.mem_univ _)⟩
      have hsub : ({B1, B2, B3, B4} : Finset (Finset (UpwardState A))) ⊆
          Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B) := by
        intro B hB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact hmemE e1
        · exact hmemE e2
        · exact hmemE e3
        · exact hmemE e4
      have hpeq_sim : ∀ a b : EnvNode A,
          Pup.part (Sum.inr a) = Pup.part (Sum.inr b) →
          simUp (Sum.inr a) (Sum.inr b) ∧ simUp (Sum.inr b) (Sum.inr a) :=
        fun a b h ↦
          ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv _ _).mp h
      have hB12 : B1 ≠ B2 := fun h ↦ hne_ctx e1 e2 hlen1 hlen2 hctx1_0 hctx2_0 (hpeq_sim e1 e2 h).1
      have hB13 : B1 ≠ B3 := fun h ↦
        hne_rhs e3 e1 (by simp [e3, rBin01]) (by simp [e1, rBin00]) (hpeq_sim e1 e3 h).2
      have hB14 : B1 ≠ B4 := fun h ↦
        hne_rhs e4 e1 (by simp [e4, rBin01]) (by simp [e1, rBin00]) (hpeq_sim e1 e4 h).2
      have hB23 : B2 ≠ B3 := fun h ↦
        hne_rhs e3 e2 (by simp [e3, rBin01]) (by simp [e2, rBin00]) (hpeq_sim e2 e3 h).2
      have hB24 : B2 ≠ B4 := fun h ↦
        hne_rhs e4 e2 (by simp [e4, rBin01]) (by simp [e2, rBin00]) (hpeq_sim e2 e4 h).2
      have hB34 : B3 ≠ B4 := fun h ↦ hne_ctx e3 e4 hlen3 hlen4 hctx3_0 hctx4_0 (hpeq_sim e3 e4 h).1
      have hcard4 : ({B1, B2, B3, B4} : Finset (Finset (UpwardState A))).card = 4 := by
        simp [hB12, hB13, hB14, hB23, hB24, hB34]
      calc 4 = ({B1, B2, B3, B4} : Finset (Finset (UpwardState A))).card := hcard4.symm
        _ ≤ (Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)).card :=
            Finset.card_le_card hsub
    omega
  exact ⟨⟨hD01, hnD10⟩, ⟨hU01, hnU10, hnU20⟩, ⟨hQE, hQU, hrm⟩,
    fun q r ↦ tree_sim_theorem A q r,
    downward_olrt_complexity A,
    downward_lrt_complexity A,
    upward_olrt_complexity_of_le A hQE hQU,
    upward_lrt_complexity A hQE hQU hrm⟩

end TreeAutomatonWitness

end Papers.arxiv_2307_04235
