module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Wu, "Learning Deterministic Finite
   Automata from Confidence Oracles", arXiv:2311.10963, https://arxiv.org/abs/2311.10963.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10963.Encodings
public import Papers.arxiv_2311_10963.PropositionOne

import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

Constructs concrete non-degenerate intended-domain witnesses (binary alphabet `Fin 2`, 3-state
modular language `L_3`, geometric oracle with `λ = 2 > 1`, positive noise budget `η > 0`, and
single-transition perturbations) jointly inhabiting all main definitions and hypotheses of
`arXiv:2311.10963` (`OracleMetric`, `GeometricLemmas`, `EpsClosure`, `PropositionOne`, and
`Encodings`).

## Main results

- `witness_joint_learning_instance`: concrete binary-alphabet 3-state instance jointly satisfying
  summability, geometric decay, optimal feasibility, repaired Proposition 1, and SAT/SMT/MIP
  encoding satisfiability.
- `witness_single_transition_binary`: concrete binary-alphabet 3-state witness jointly inhabiting
  `DiffersOnSingleTransition`, `IsShortestAccessString`, and repaired Lemma 2 with nonzero
  symmetric-difference distances.
-/

public section

namespace Papers.arxiv_2311_10963

/-- Concrete binary-alphabet 3-state instance jointly satisfying all hypotheses of the
confidence-oracle metric space, truncation, repaired Proposition 1, `L_3` minimality, and
the forward/backward SAT, SMT, and `0/1` real MIP encodings. -/
theorem witness_joint_learning_instance :
    ∃ (Q : ConfidenceOracle (Fin 2)) (Astar : DFA (Fin 2) (Fin 3)) (alphabet : List (Fin 2)),
      Q.IsSummable ∧
      IsGeometricOracle Q 2 ∧
      minDFAStateCount Astar.accepts = 3 ∧
      langDist Q (oracleLanguage Q) Astar.accepts ≤ (1 / 16 : ℝ) ∧
      alphabet.Nodup ∧
      (∀ a : Fin 2, a ∈ alphabet) ∧
      (∃ (hClosed : (epsClosureFinalState Q (repairedThreshold 2 (1 / 16))
            alphabet).IsTransitionClosed),
        (epsClosureFinalState Q (repairedThreshold 2 (1 / 16)) alphabet).states.length ≤ 3 ∧
        langDist Q (oracleLanguage Q)
          ((epsClosureFinalState Q (repairedThreshold 2 (1 / 16)) alphabet).toDFA Q
            hClosed).accepts ≤
          (2 * (1 + 2 * (2 - 1 : ℝ)⁻¹ * (2 * (Fintype.card (Fin 2) : ℝ)) ^ 3) ^
              (Fintype.card (Fin 2) * 3) - 1) * (1 / 16 : ℝ)) ∧
      SMTEtaSat Q 2 3 (1 / 16) ∧
      MIPEtaSat Q 2 3 (1 / 16) ∧
      ForwardHVSat ({[], [1, 1, 1]} : Set (List (Fin 2)))
        ({[1], [1, 1]} : Set (List (Fin 2))) 3 ∧
      BackwardHVSat ({[], [1, 1, 1]} : Set (List (Fin 2)))
        ({[1], [1, 1]} : Set (List (Fin 2))) 3 := by
  let L3 : Language (Fin 2) := modLanguage (1 : Fin 2) 3
  let Q : ConfidenceOracle (Fin 2) := mkGeometricOracle L3 2 (by norm_num)
  let Astar : DFA (Fin 2) (Fin 3) := modDFA (1 : Fin 2) 3 (by norm_num)
  let alphabet : List (Fin 2) := [0, 1]
  have hgeom : IsGeometricOracle Q 2 := mkGeometricOracle_isGeometric L3 (by norm_num)
  have hQ : Q.IsSummable := hgeom.isSummable (by norm_num)
  have hLQ : oracleLanguage Q = L3 := oracleLanguage_mkGeometricOracle L3 (by norm_num)
  have hacc : Astar.accepts = L3 := modDFA_accepts (1 : Fin 2) 3 (by norm_num)
  have hmin : minDFAStateCount Astar.accepts = 3 := by
    rw [hacc]
    exact modLanguage_minDFAStateCount (1 : Fin 2) (by norm_num)
  have hdist0 : langDist Q (oracleLanguage Q) Astar.accepts = 0 := by
    rw [hLQ, hacc, langDist_self]
  have hfeas : langDist Q (oracleLanguage Q) Astar.accepts ≤ (1 / 16 : ℝ) := by
    rw [hdist0]; norm_num
  have hnodup : alphabet.Nodup := by decide
  have hall : ∀ a : Fin 2, a ∈ alphabet := by
    intro a; fin_cases a <;> simp [alphabet]
  have hprop1 := proposition_one_explicit hgeom (by norm_num) hfeas hnodup hall
  have htrunc : truncDist Q 2 (oracleLanguage Q) Astar.accepts ≤ (1 / 16 : ℝ) :=
    (truncDist_le_langDist hQ 2 _ _).trans hfeas
  have hsmt : SMTEtaSat Q 2 3 (1 / 16) :=
    (smtEtaSat_iff_exists_dfa Q 2 3 (1 / 16)).mpr ⟨Astar, htrunc⟩
  have hmip : MIPEtaSat Q 2 3 (1 / 16) :=
    (mipEtaSat_iff_smtEtaSat Q 2 3 (1 / 16)).mpr hsmt
  have hcons : (∀ x ∈ ({[], [1, 1, 1]} : Set (List (Fin 2))), x ∈ Astar.accepts) ∧
      (∀ x ∈ ({[1], [1, 1]} : Set (List (Fin 2))), x ∉ Astar.accepts) := by
    rw [hacc]
    constructor
    · rintro x (rfl | rfl) <;> change _ % 3 = 0 <;> decide
    · rintro x (rfl | rfl) <;> change ¬ (_ % 3 = 0) <;> decide
  have hne : (({[], [1, 1, 1]} : Set (List (Fin 2))) ∪
      ({[1], [1, 1]} : Set (List (Fin 2)))).Nonempty :=
    ⟨[], Or.inl (Or.inl rfl)⟩
  have hfwd := (forwardHVSat_iff_exists_dfa hne 3).mpr ⟨Astar, hcons⟩
  have hbwd := (backwardHVSat_iff_exists_dfa _ _ 3).mpr ⟨Astar, hcons⟩
  refine ⟨Q, Astar, alphabet, hQ, hgeom, hmin, hfeas, hnodup, hall, ?_, hsmt, hmip, hfwd, hbwd⟩
  simpa using hprop1

/-- Concrete binary-alphabet 3-state witness jointly inhabiting `DiffersOnSingleTransition`,
`IsShortestAccessString`, and repaired Lemma 2 with nonzero language distance. -/
theorem witness_single_transition_binary :
    ∃ (Q : ConfidenceOracle (Fin 2)) (A A' : DFA (Fin 2) (Fin 3))
      (t s s' : Fin 3) (a : Fin 2) (u u' v : List (Fin 2)),
      IsGeometricOracle Q 2 ∧
      DiffersOnSingleTransition A A' t s s' a ∧
      A.eval u = s ∧
      A.eval u' = s' ∧
      IsShortestAccessString A t v ∧
      0 < langDist Q A.accepts A'.accepts ∧
      langDist Q A.accepts A'.accepts ≤
        (2 - 1 : ℝ)⁻¹ * ((2 : ℝ) ^ v.length)⁻¹ *
          langDist Q (A.accepts.leftQuotient u) (A.accepts.leftQuotient u') := by
  let A : DFA (Fin 2) (Fin 3) := modDFA (1 : Fin 2) 3 (by norm_num)
  let A' : DFA (Fin 2) (Fin 3) :=
    { step := fun q c ↦ if q = 1 ∧ c = 1 then (0 : Fin 3) else A.step q c
      start := A.start
      accept := A.accept }
  let Q : ConfidenceOracle (Fin 2) := mkGeometricOracle A.accepts 2 (by norm_num)
  have hgeom : IsGeometricOracle Q 2 := mkGeometricOracle_isGeometric A.accepts (by norm_num)
  have hQ : Q.IsSummable := hgeom.isSummable (by norm_num)
  have hdiff : DiffersOnSingleTransition A A' 1 2 0 1 := by
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro q c hqc
    have hnot : ¬ (q = 1 ∧ c = 1) := by
      rintro ⟨rfl, rfl⟩
      exact hqc.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    simp [A', hnot]
  have hv : IsShortestAccessString A 1 [1] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    cases x with
    | nil =>
      rw [DFA.eval_nil] at hx
      exact absurd (congrArg Fin.val hx) (by simp [A])
    | cons _ _ => simp
  have hpos : 0 < langDist Q A.accepts A'.accepts := by
    have hmem : ([1, 1] : List (Fin 2)) ∈ symmDiff (langSet A.accepts) (langSet A'.accepts) := by
      refine Or.inr ⟨?_, ?_⟩
      · change A'.eval [1, 1] = 0
        rfl
      · change A.eval [1, 1] ≠ 0
        decide
    have hle : |Q.score [1, 1]| ≤ langDist Q A.accepts A'.accepts :=
      abs_score_le_oracleMeasure hQ hmem
    have hscore : |Q.score [1, 1]| = ((2 * (Fintype.card (Fin 2) : ℝ)) ^ 2)⁻¹ := by
      simpa using hgeom [1, 1]
    have hscore_pos : 0 < |Q.score [1, 1]| := by
      rw [hscore]
      norm_num
    linarith
  have hbound := lemma_two_repaired hgeom (by norm_num) hdiff
    (u := [1, 1]) (u' := []) (v := [1]) rfl rfl hv
  exact ⟨Q, A, A', 1, 2, 0, 1, [1, 1], [], [1], hgeom, hdiff, rfl, rfl, hv, hpos, hbound⟩

end Papers.arxiv_2311_10963
