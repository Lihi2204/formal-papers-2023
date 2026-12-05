module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.DynamicVsStatic
public import Papers.arxiv_2307_05076.Elimination
public import Papers.arxiv_2307_05076.ENashUpperBoundPolyTime

/-!
# Non-Degenerate Intended-Domain Witnesses

Constructs concrete, non-degenerate witnesses (multi-state, multi-agent, non-trivial LTL goals)
inhabiting the core mathematical carriers and decision-problem sets of the formalization:

* `FinGame` (2-agent, 2-state, 2-action, 2-proposition coordination game with non-trivial LTL goals)
  membership in `NEExistenceProblem`, `ENashProblem`, `ENashImplProblem`, and
  `StaticENashImplProblem`;
* `ConcurrentGame`, `DynamicTax`, `ANI`, `ENI`, and `Eliminable` via the 4-state, 2-agent
  Figure 2(a) game `sepGame` and Figure 2(b) taxation scheme `sepDynamicTax`;
* `ParityGame` on a 2-vertex arena with mixed ownership and distinct priorities.

## Main results

* `Papers.arxiv_2307_05076.witnessFinGame_mem_all_problems`: joint non-vacuity of the encoded
  decision problems on a concrete 2-agent, 2-state, 2-action `FinGame`.
* `Papers.arxiv_2307_05076.sepGame_joint_witness`: joint non-vacuity of `ENI`, `ANI`, and
  `Eliminable (NE_{¬Υ}(𝒢⁰))` on the 4-state, 2-agent game `sepGame`.
* `Papers.arxiv_2307_05076.witnessParityGame_nondegenerate`: concrete 2-vertex mixed-ownership
  parity game witness.
-/

namespace Papers.arxiv_2307_05076

public section

/-! ### Non-Degenerate `FinGame` Witness for Decision Problems -/

/-- A 2-state, 2-proposition, 2-agent, 2-action coordination game: from state `0` (`{p₀}`),
matching actions `(0, 0)` or `(1, 1)` move to state `1` (`{p₀, p₁}`), while mismatched actions
stay at state `0`; state `1` loops to itself under all profiles. Both agents have goal
`F p₁` and the principal's goal is `G F (p₀ ∧ p₁)`. -/
abbrev witnessFinGame : FinGame where
  statesMinusOne := 1
  propsMinusOne := 1
  actionCounts := [1, 1]
  transTable := [[1, 0, 0, 1], [1, 1, 1, 1]]
  labelTable := [[true, false], [true, true]]
  costTable := []
  goals := [LTL.eventually (.var 1), LTL.eventually (.var 1)]

/-- Non-trivial principal LTL goal `G F (p₀ ∧ p₁)` for `witnessFinGame`. -/
abbrev witnessPrincipalGoal : LTL ℕ :=
  LTL.always (LTL.eventually (LTL.and (.var 0) (.var 1)))

private noncomputable def witnessStrat :
    StrategyProfile witnessFinGame.toConcurrentGame.toArenaStructure :=
  fun _ => Strategy.const 0

private lemma witnessStrat_enc (t : ℕ) :
    encodeProfile witnessFinGame.actionCounts (profileAction witnessStrat t) = 0 := by
  have hact : ∀ i : Fin witnessFinGame.actionCounts.length,
      (profileAction witnessStrat t i).val = 0 := fun i => by
    rw [profileAction_apply]
    exact congrArg Fin.val
      (Strategy.const_act (A := witnessFinGame.toConcurrentGame.toArenaStructure) (i := i) 0 _)
  change encodeProfile [1, 1] (profileAction witnessStrat t) = 0
  rw [encodeProfile_cons, encodeProfile_cons, encodeProfile_nil]
  have h0 : (profileAction witnessStrat t 0).val = 0 := hact 0
  have h1 : (profileAction witnessStrat t 1).val = 0 := hact 1
  simp only [Nat.mul_zero, Nat.add_zero]
  change (profileAction witnessStrat t 0).val + 2 * (profileAction witnessStrat t 1).val = 0
  omega

private lemma witnessStrat_state_pos (t : ℕ) :
    (runOf witnessFinGame.toConcurrentGame.toArenaStructure witnessStrat).states (t + 1) =
      (1 : Fin 2) := by
  induction t with
  | zero =>
    rw [runOf_states_succ, runOf_states_zero]
    apply Fin.ext
    change witnessFinGame.transRaw 0
      (encodeProfile witnessFinGame.actionCounts (profileAction witnessStrat 0)) = 1
    rw [witnessStrat_enc 0, FinGame.transRaw_eq]
    rfl
  | succ t ih =>
    rw [runOf_states_succ, ih]
    apply Fin.ext
    change witnessFinGame.transRaw 1
      (encodeProfile witnessFinGame.actionCounts (profileAction witnessStrat (t + 1))) = 1
    rw [witnessStrat_enc (t + 1), FinGame.transRaw_eq]
    rfl

private lemma witnessStrat_sat_goal :
    (runOf witnessFinGame.toConcurrentGame.toArenaStructure witnessStrat).Satisfies
      (witnessFinGame.interpretLTL witnessPrincipalGoal) := by
  rw [Run.satisfies_iff, FinGame.sat_interpretLTL]
  unfold witnessPrincipalGoal
  rw [LTL.sat_always_iff]
  intro t _
  rw [LTL.sat_eventually_iff]
  refine ⟨t + 1, by omega, ?_⟩
  rw [LTL.sat_and]
  have hst := witnessStrat_state_pos t
  constructor
  · simp only [LTL.sat_var, Set.mem_preimage, Run.trace_apply, hst]
    change witnessFinGame.labelRaw 1 0 = true
    rw [FinGame.labelRaw_eq]; rfl
  · simp only [LTL.sat_var, Set.mem_preimage, Run.trace_apply, hst]
    change witnessFinGame.labelRaw 1 1 = true
    rw [FinGame.labelRaw_eq]; rfl

private lemma witnessStrat_sat_agent (i : Fin witnessFinGame.actionCounts.length) :
    (runOf witnessFinGame.toConcurrentGame.toArenaStructure witnessStrat).Satisfies
      (witnessFinGame.toConcurrentGame.goal i) := by
  change (runOf _ witnessStrat).Satisfies
    (witnessFinGame.interpretLTL (witnessFinGame.goals.getD i.val .top))
  have hgi : witnessFinGame.goals.getD i.val .top = LTL.eventually (.var 1) := by
    fin_cases i <;> rfl
  rw [hgi, Run.satisfies_iff, FinGame.sat_interpretLTL, LTL.sat_eventually_iff]
  refine ⟨1, Nat.zero_le 1, ?_⟩
  have hst := witnessStrat_state_pos 0
  simp only [LTL.sat_var, Set.mem_preimage, Run.trace_apply, hst]
  change witnessFinGame.labelRaw 1 1 = true
  rw [FinGame.labelRaw_eq]; rfl

private lemma witnessStrat_mem_nashEqCostFree :
    witnessStrat ∈ witnessFinGame.toConcurrentGame.NashEqCostFree := by
  rw [witnessFinGame.toConcurrentGame.mem_nashEqCostFree_iff]
  intro i _ _
  exact witnessStrat_sat_agent i

/-- Joint non-vacuity of the encoded decision problems on the concrete 2-agent, 2-state,
2-action, 2-proposition game `witnessFinGame` with non-trivial principal goal
`G F (p₀ ∧ p₁)`. -/
theorem witnessFinGame_mem_all_problems :
    witnessFinGame ∈ NEExistenceProblem ∧
    (witnessFinGame, witnessPrincipalGoal) ∈ ENashProblem ∧
    (witnessFinGame, witnessPrincipalGoal) ∈ ENashImplProblem ∧
    (witnessFinGame, witnessPrincipalGoal) ∈ StaticENashImplProblem := by
  have hNE : witnessFinGame ∈ NEExistenceProblem :=
    (mem_NEExistenceProblem_iff _).mpr ⟨witnessStrat, witnessStrat_mem_nashEqCostFree⟩
  have hEN : (witnessFinGame, witnessPrincipalGoal) ∈ ENashProblem :=
    (mem_ENashProblem_iff _).mpr ⟨witnessStrat,
      (witnessFinGame.toConcurrentGame.mem_nashEqCostFreeGoal_iff _ _).mpr
        ⟨witnessStrat_mem_nashEqCostFree, witnessStrat_sat_goal⟩⟩
  refine ⟨hNE, hEN, ?_, ?_⟩
  · rwa [eNashImpl_eq_eNash]
  · rwa [staticENashImpl_eq_eNash]

/-! ### Joint Witness for `ConcurrentGame`, `ANI`, `ENI`, and `Eliminable` -/

/-- Joint non-vacuity of `ANI`, `ENI`, and `Eliminable (NE_{¬Υ}(𝒢⁰))` on the 4-state, 2-agent,
2-action concurrent game `sepGame` of Figure 2(a) with non-trivial goal `G (p ↔ q)`. -/
theorem sepGame_joint_witness :
    (sepGame.ANI sepGoal).Nonempty ∧
    (sepGame.ENI sepGoal).Nonempty ∧
    sepGame.Eliminable (sepGame.NashEqCostFreeGoal (LTL.neg sepGoal)) := by
  have hANI : (sepGame.ANI sepGoal).Nonempty := ⟨sepDynamicTax, sepDynamicTax_mem_ANI⟩
  obtain ⟨hENI, hElim⟩ := (ani_nonempty_iff sepGame sepGoal).mp hANI
  exact ⟨hANI, hENI, hElim⟩

/-! ### Non-Degenerate `ParityGame` Witness -/

/-- A 2-vertex parity game with mixed ownership (`owner 0 = false`, `owner 1 = true`), distinct
priorities (`prio 0 = 0`, `prio 1 = 1`), self-loop on vertex `0`, and edge `1 → 0`. -/
abbrev witnessParityGame : ParityGame where
  numVerts := 2
  owner u := decide (u.val = 1)
  prio u := u.val
  edge _ v := decide (v.val = 0)

/-- The 2-vertex mixed-ownership parity game `witnessParityGame` is a valid arena on `Finset.univ`
and has Player 0 winning from vertex `0` via Zielonka's algorithm. -/
theorem witnessParityGame_nondegenerate :
    witnessParityGame.IsArena Finset.univ ∧
    witnessParityGame.owner 0 = false ∧
    witnessParityGame.owner 1 = true ∧
    (0 : Fin 2) ∈ witnessParityGame.zielonkaWin0 Finset.univ := by
  have hArena : witnessParityGame.IsArena Finset.univ := by
    intro u _
    exact ⟨0, Finset.mem_univ _, rfl⟩
  refine ⟨hArena, rfl, rfl, ?_⟩
  by_contra hnot
  obtain ⟨-, ⟨σ₁, hσ₁⟩⟩ := witnessParityGame.zielonka_determinacy Finset.univ hArena
  have hmem : (0 : Fin 2) ∈ Finset.univ \ witnessParityGame.zielonkaWin0 Finset.univ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
  have hPlay : witnessParityGame.IsPlay Finset.univ (fun _ => (0 : Fin 2)) :=
    ⟨fun _ => Finset.mem_univ _, fun _ => rfl⟩
  have hConf : witnessParityGame.Conforms true σ₁ (fun _ => (0 : Fin 2)) := by
    intro t ho
    change false = true at ho
    cases ho
  have hWin1 := hσ₁.2.2.2 (fun _ => (0 : Fin 2)) hPlay hmem hConf
  rw [ParityGame.playerWins_true_iff] at hWin1
  obtain ⟨m, hmOdd, hmInf, -⟩ := hWin1
  obtain ⟨t, -, ht⟩ := hmInf 0
  have hm0 : m = 0 := ht.symm
  subst hm0
  exact absurd hmOdd (by decide)

end

end Papers.arxiv_2307_05076
