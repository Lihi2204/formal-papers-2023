module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.SingleSwitchingWitness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness Tester CNF and Counting Bounds for Single Switching (Section 5)

Formalizes the witness tester CNF and witness-counting bounds used in Section 5 of Lyu's paper:
- Collecting outside-`Λ` CNF witness requirements (`collectDNFWitnessReqs`, `buildReqsCNF`,
  `witnessTesterCNF`) with clause count bounded by `max 1 (dnfLeafCount G)`.
- Exact binomial generating sum for `PWStep k` (`pwStep_generating_sum_le_half`) and
  self-delimiting wire-trace counting (`card_validCompleteWitnesses_le`).
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Witness Tester CNF (`witnessTesterCNF`) -/

/-- Collect `(K_kill, K_keep, γ_final)` of term indices in `G` whose `T \ Λ` part must be killed vs
kept for `runDNFWitnessAux G js ps (mkHybridRestr Λ γ x)` to succeed; returns `none` if
any `x`-independent structural or `γ`-consistency condition fails. -/
@[expose] def collectDNFWitnessReqs {n k : ℕ} (G : DNF n) (Λ : Finset (Fin n)) :
    List (Fin G.length) → List (PWStep k) → Restriction n →
      Option (Finset (Fin G.length) × Finset (Fin G.length) × Restriction n)
  | [], [], γ => some (∅, ∅, γ)
  | j :: js, step :: ps, γ =>
    let ρ₀ := mkHybridRestr Λ γ (fun _ => false)
    let L := termFreeLits ρ₀ (G.get j)
    let bs := List.ofFn step.2.2
    if relPosSet ρ₀ (G.get j) k = step.2.1.val ∧
        (ps = [] ∨ evalAllLitMatch L bs = false) ∧
        termKilled γ (G.get j) = false then
      let killedHere : Finset (Fin G.length) :=
        Finset.univ.filter fun j' : Fin G.length => j' < j ∧ termKilled γ (G.get j') = false
      let γ_next := applyLitBits L bs γ
      match collectDNFWitnessReqs G Λ js ps γ_next with
      | none => none
      | some (K_kill_tl, K_keep_tl, γ_fin) =>
        some (killedHere ∪ K_kill_tl, insert j K_keep_tl, γ_fin)
    else
      none
  | _, _, _ => none

/-- Exact specification of `collectDNFWitnessReqs`. -/
theorem collectDNFWitnessReqs_spec {n k : ℕ} (G : DNF n) (Λ : Finset (Fin n)) :
    ∀ (ps : List (PWStep k)) (js : List (Fin G.length)) (γ : Restriction n),
      (∀ i : Fin n, γ i ≠ none → i ∈ Λ) →
      match collectDNFWitnessReqs G Λ js ps γ with
      | none => ∀ x : Assignment n, runDNFWitnessAux G js ps (mkHybridRestr Λ γ x) = none
      | some (K_kill, K_keep, γ_fin) =>
        (∀ i : Fin n, γ_fin i ≠ none → i ∈ Λ) ∧
        ∀ x : Assignment n,
          (runDNFWitnessAux G js ps (mkHybridRestr Λ γ x) ≠ none ↔
            (∀ j' ∈ K_kill, Cslib.Logic.PL.Clause.eval x (killOutClause Λ (G.get j')) = true) ∧
            (∀ j' ∈ K_keep, Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ (G.get j')) = true)) ∧
          (∀ ρ_f L_a,
            runDNFWitnessAux G js ps (mkHybridRestr Λ γ x) = some (ρ_f, L_a) →
            ρ_f = mkHybridRestr Λ γ_fin x) := by
  intro ps
  induction ps with
  | nil =>
    intro js γ hγ_dom
    cases js with
    | nil =>
      dsimp only [collectDNFWitnessReqs]
      refine ⟨hγ_dom, fun x => ⟨?_, fun ρ_f L_a h => ?_⟩⟩
      · simp
      · simp only [runDNFWitnessAux_nil_nil, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1.symm
    | cons _ _ =>
      dsimp only [collectDNFWitnessReqs]
      intro x; rfl
  | cons step ps ih =>
    intro js γ hγ_dom
    cases js with
    | nil =>
      dsimp only [collectDNFWitnessReqs]
      intro x; rfl
    | cons j js_tl =>
      dsimp only [collectDNFWitnessReqs]
      set ρ₀ := mkHybridRestr Λ γ (fun _ => false)
      set L := termFreeLits ρ₀ (G.get j)
      set bs := List.ofFn step.2.2
      have hL_in_Λ : ∀ v ∈ L.map litVar, v ∈ Λ := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        have hnone : ρ₀ l.1 = none := by simpa [L] using (List.mem_filter.mp hl).2
        dsimp only [ρ₀] at hnone
        rw [mkHybridRestr_eval] at hnone
        cases hγl : γ l.1 with
        | some _ => rw [hγl] at hnone; cases hnone
        | none =>
          rw [hγl] at hnone
          by_cases hΛ : l.1 ∈ Λ
          · exact hΛ
          · simp only [hΛ, ↓reduceIte] at hnone; cases hnone
      have hγ_next_dom : ∀ i : Fin n, applyLitBits L bs γ i ≠ none → i ∈ Λ := by
        have happ_dom : ∀ (M : List (Literal n)) (cs : List Bool) (τ : Restriction n),
            (∀ v ∈ M.map litVar, v ∈ Λ) →
            (∀ i : Fin n, τ i ≠ none → i ∈ Λ) →
            ∀ i : Fin n, applyLitBits M cs τ i ≠ none → i ∈ Λ := by
          intro M
          induction M with
          | nil => intro _ τ _ hτ; exact hτ
          | cons m ms ihM =>
            intro cs τ hM hτ
            cases cs with
            | nil => exact hτ
            | cons c cs' =>
              rw [applyLitBits_cons_cons]
              refine ihM cs' _ (fun v hv => hM v (List.mem_cons_of_mem _ hv)) ?_
              intro i hi
              by_cases him : i = m.1
              · rw [him]; exact hM m.1 List.mem_cons_self
              · exact hτ i (by simpa [him] using hi)
        exact happ_dom L bs γ hL_in_Λ hγ_dom
      by_cases hstruct :
          relPosSet ρ₀ (G.get j) k = step.2.1.val ∧
          (ps = [] ∨ evalAllLitMatch L bs = false) ∧
          termKilled γ (G.get j) = false
      · simp only [hstruct]
        rcases hstruct with ⟨hrel₀, hcont₀, hnk_γ⟩
        have hih := ih js_tl (applyLitBits L bs γ) hγ_next_dom
        cases hcol : collectDNFWitnessReqs G Λ js_tl ps (applyLitBits L bs γ) with
        | none =>
          rw [hcol] at hih
          intro x
          rw [runDNFWitnessAux_cons_cons]
          split_ifs with hc
          · have hL_eq : termFreeLits (mkHybridRestr Λ γ x) (G.get j) = L :=
              termFreeLits_mkHybridRestr_indep Λ γ (G.get j) x
            rw [hL_eq, mkHybridRestr_applyLitBits Λ L bs γ x, hih x]
          · rfl
        | some out_tl =>
          rcases out_tl with ⟨K_kill_tl, K_keep_tl, γ_fin⟩
          rw [hcol] at hih
          rcases hih with ⟨hγ_fin_dom, hih_x⟩
          refine ⟨hγ_fin_dom, fun x => ?_⟩
          have hrel_x : relPosSet (mkHybridRestr Λ γ x) (G.get j) k = relPosSet ρ₀ (G.get j) k :=
            relPosSet_mkHybridRestr_indep Λ γ (G.get j) k x
          have hL_x : termFreeLits (mkHybridRestr Λ γ x) (G.get j) = L :=
            termFreeLits_mkHybridRestr_indep Λ γ (G.get j) x
          have halive_iff :
              firstAliveTerm G (mkHybridRestr Λ γ x) = some j ↔
                Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ (G.get j)) = true ∧
                ∀ j' : Fin G.length, j' < j → termKilled γ (G.get j') = false →
                  Cslib.Logic.PL.Clause.eval x (killOutClause Λ (G.get j')) = true := by
            rw [firstAliveTerm_some_iff, not_termKilled_mkHybridRestr_iff hγ_dom (G.get j) x]
            simp only [hnk_γ, true_and]
            refine and_congr_right fun _ => ?_
            constructor
            · intro hprev j' hj' hnk'
              have hk := hprev j' hj'
              rw [termKilled_mkHybridRestr_iff hγ_dom (G.get j') x, hnk', Bool.false_or] at hk
              exact hk
            · intro hprev j' hj'
              rw [termKilled_mkHybridRestr_iff hγ_dom (G.get j') x]
              cases htk : termKilled γ (G.get j')
              · rw [Bool.false_or]; exact hprev j' hj' htk
              · simp
          obtain ⟨hih_iff, hih_fin⟩ := hih_x x
          refine ⟨?_, ?_⟩
          · constructor
            · intro hne
              rw [runDNFWitnessAux_cons_cons] at hne
              split_ifs at hne with hc
              swap
              · exact absurd rfl hne
              have hL_eq := hL_x
              rw [hL_eq, mkHybridRestr_applyLitBits Λ L bs γ x] at hne
              have htl_ne :
                  runDNFWitnessAux G js_tl ps (mkHybridRestr Λ (applyLitBits L bs γ) x) ≠ none := by
                intro hnone; rw [hnone] at hne; exact hne rfl
              obtain ⟨hkeep_j, hkill_j⟩ := halive_iff.mp hc.1
              obtain ⟨hkill_tl, hkeep_tl⟩ := hih_iff.mp htl_ne
              refine ⟨?_, ?_⟩
              · intro j' hj'
                rcases Finset.mem_union.mp hj' with hj1 | hj2
                · rcases (Finset.mem_filter.mp hj1).2 with ⟨hlt, hnk'⟩
                  exact hkill_j j' hlt hnk'
                · exact hkill_tl j' hj2
              · intro j' hj'
                rcases Finset.mem_insert.mp hj' with rfl | hj2
                · exact hkeep_j
                · exact hkeep_tl j' hj2
            · rintro ⟨hkill_all, hkeep_all⟩
              have hkeep_j : Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ (G.get j)) = true :=
                hkeep_all j (Finset.mem_insert_self _ _)
              have hkill_here : ∀ j' : Fin G.length, j' < j → termKilled γ (G.get j') = false →
                  Cslib.Logic.PL.Clause.eval x (killOutClause Λ (G.get j')) = true :=
                fun j' hlt hnk' =>
                  hkill_all j' (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnk'⟩))
              have halive_x : firstAliveTerm G (mkHybridRestr Λ γ x) = some j :=
                halive_iff.mpr ⟨hkeep_j, hkill_here⟩
              have htl_ne :
                  runDNFWitnessAux G js_tl ps (mkHybridRestr Λ (applyLitBits L bs γ) x) ≠ none :=
                hih_iff.mpr
                  ⟨fun j' hj' => hkill_all j' (Finset.mem_union_right _ hj'),
                   fun j' hj' => hkeep_all j' (Finset.mem_insert_of_mem hj')⟩
              rw [runDNFWitnessAux_cons_cons]
              simp only [halive_x, hrel_x, hrel₀, hL_x]
              have hcont_b : ps = [] ∨ evalAllLitMatch L (List.ofFn step.2.2) = false := hcont₀
              simp only [hcont_b, and_self, ↓reduceIte]
              change (match runDNFWitnessAux G js_tl ps
                  (applyLitBits L bs (mkHybridRestr Λ γ x)) with
                | none => none
                | some (ρ_fin, L_rest) => some (ρ_fin, L ++ L_rest)) ≠ none
              rw [mkHybridRestr_applyLitBits Λ L bs γ x]
              obtain ⟨o_tl, ho_tl⟩ := Option.ne_none_iff_exists'.mp htl_ne
              rw [ho_tl]
              simp
          · intro ρ_f L_a hsome
            rw [runDNFWitnessAux_cons_cons] at hsome
            split_ifs at hsome with hc
            rw [hL_x, mkHybridRestr_applyLitBits Λ L bs γ x] at hsome
            cases htl : runDNFWitnessAux G js_tl ps (mkHybridRestr Λ (applyLitBits L bs γ) x) with
            | none => rw [htl] at hsome; cases hsome
            | some o_tl =>
              rw [htl, Option.some.injEq, Prod.mk.injEq] at hsome
              exact hih_fin o_tl.1 o_tl.2 htl ▸ hsome.1.symm
      · simp only [hstruct, ↓reduceIte]
        intro x
        rw [runDNFWitnessAux_cons_cons]
        split_ifs with hc
        · exfalso
          apply hstruct
          have hrel_x := relPosSet_mkHybridRestr_indep Λ γ (G.get j) k x
          have hL_x := termFreeLits_mkHybridRestr_indep Λ γ (G.get j) x
          rcases (firstAliveTerm_some_iff G _ j).mp hc.1 with ⟨hnk_x, _⟩
          have hnk_γ : termKilled γ (G.get j) = false :=
            ((not_termKilled_mkHybridRestr_iff hγ_dom (G.get j) x).mp hnk_x).1
          rw [hrel_x, hL_x] at hc
          exact ⟨hc.2.1, hc.2.2, hnk_γ⟩
        · rfl

/-- Build a deduplicated `CNF n` from `(K_kill, K_keep)` over `G : DNF n`. -/
@[expose] def buildReqsCNF {n : ℕ} (G : DNF n) (Λ : Finset (Fin n))
    (K_kill K_keep : Finset (Fin G.length)) : CNF n :=
  if (K_kill ∩ K_keep).Nonempty then
    [[]]
  else
    ((List.finRange G.length).filter (· ∈ K_kill)).map (fun j => killOutClause Λ (G.get j)) ++
      ((List.finRange G.length).filter (· ∈ K_keep)).flatMap
        (fun j => keepOutClauses Λ (G.get j))

/-- `buildReqsCNF` returns the contradiction `[[]]` when `K_kill` and `K_keep` intersect. -/
theorem buildReqsCNF_of_inter_nonempty {n : ℕ} (G : DNF n) (Λ : Finset (Fin n))
    {K_kill K_keep : Finset (Fin G.length)} (h : (K_kill ∩ K_keep).Nonempty) :
    buildReqsCNF G Λ K_kill K_keep = [[]] := by
  simp [buildReqsCNF, h]

/-- Explicit clause-list formula for `buildReqsCNF` when `K_kill` and `K_keep` are disjoint. -/
theorem buildReqsCNF_of_not_inter_nonempty {n : ℕ} (G : DNF n) (Λ : Finset (Fin n))
    {K_kill K_keep : Finset (Fin G.length)} (h : ¬(K_kill ∩ K_keep).Nonempty) :
    buildReqsCNF G Λ K_kill K_keep =
      ((List.finRange G.length).filter (· ∈ K_kill)).map (fun j => killOutClause Λ (G.get j)) ++
        ((List.finRange G.length).filter (· ∈ K_keep)).flatMap
          (fun j => keepOutClauses Λ (G.get j)) := by
  simp [buildReqsCNF, h]

/-- Exact evaluation characterization of `buildReqsCNF`. -/
theorem buildReqsCNF_eval_iff {n : ℕ} (G : DNF n) (Λ : Finset (Fin n))
    (K_kill K_keep : Finset (Fin G.length)) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (buildReqsCNF G Λ K_kill K_keep) = true ↔
      (∀ j ∈ K_kill, Cslib.Logic.PL.Clause.eval x (killOutClause Λ (G.get j)) = true) ∧
      (∀ j ∈ K_keep, Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ (G.get j)) = true) := by
  unfold buildReqsCNF
  by_cases hne : (K_kill ∩ K_keep).Nonempty
  · simp only [hne, ↓reduceIte]
    rcases hne with ⟨j₀, hj₀⟩
    rcases Finset.mem_inter.mp hj₀ with ⟨h1, h2⟩
    have hfalseL : Cslib.Logic.PL.CNF.eval x ([[]] : CNF n) = false := rfl
    rw [hfalseL]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hk1, hk2⟩
    exact contradiction_kill_and_keep Λ (G.get j₀) x ⟨hk1 j₀ h1, hk2 j₀ h2⟩
  · simp only [hne, ↓reduceIte, Cslib.Logic.PL.CNF.eval_append, Bool.and_eq_true,
      Cslib.Logic.PL.CNF.eval_map_eq_true_iff, Cslib.Logic.PL.CNF.eval_flatMap_eq_true_iff]
    constructor
    · rintro ⟨hk1, hk2⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · exact hk1 j (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩)
      · exact hk2 j (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩)
    · rintro ⟨hk1, hk2⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · exact hk1 j (of_decide_eq_true (List.mem_filter.mp hj).2)
      · exact hk2 j (of_decide_eq_true (List.mem_filter.mp hj).2)

/-- Clause-count bound for `buildReqsCNF`. -/
theorem buildReqsCNF_length_le {n : ℕ} {G : DNF n} (hnonempty : ∀ T ∈ G, 1 ≤ T.length)
    (Λ : Finset (Fin n)) (K_kill K_keep : Finset (Fin G.length)) :
    (buildReqsCNF G Λ K_kill K_keep).length ≤ max 1 (dnfLeafCount G) := by
  unfold buildReqsCNF
  by_cases hne : (K_kill ∩ K_keep).Nonempty
  · simp [hne]
  · simp only [hne, ↓reduceIte, List.length_append, List.length_map]
    refine le_trans ?_ (Nat.le_max_right 1 _)
    have hdisj : ∀ j : Fin G.length, ¬(j ∈ K_kill ∧ j ∈ K_keep) := fun j h =>
      hne ⟨j, Finset.mem_inter.mpr h⟩
    have hper : ∀ L : List (Fin G.length),
        (L.filter (· ∈ K_kill)).length +
          (L.filter (· ∈ K_keep) |>.flatMap (fun j => keepOutClauses Λ (G.get j))).length ≤
        (L.map fun j => (G.get j).length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons j tl ihl =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hj_pos : 1 ≤ (G.get j).length := hnonempty (G.get j) (List.get_mem G j)
        have hkeep_len : (keepOutClauses Λ (G.get j)).length ≤ (G.get j).length :=
          keepOutClauses_length_le Λ (G.get j)
        by_cases h1 : j ∈ K_kill
        · have h2 : j ∉ K_keep := fun h => hdisj j ⟨h1, h⟩
          simp only [decide_eq_true h1, decide_eq_false h2, ↓reduceIte, Bool.false_eq_true,
            List.length_cons]
          omega
        · by_cases h2 : j ∈ K_keep
          · simp only [decide_eq_false h1, decide_eq_true h2, ↓reduceIte, Bool.false_eq_true,
              List.flatMap_cons, List.length_append]
            omega
          · simp only [decide_eq_false h1, decide_eq_false h2, ↓reduceIte, Bool.false_eq_true]
            omega
    have hfin_sum :
        ((List.finRange G.length).map fun j => (G.get j).length).sum = dnfLeafCount G := by
      rw [dnfLeafCount_eq_sum]
      have hmap_eq : ((List.finRange G.length).map fun j => G.get j) = G := by
        apply List.ext_getElem (by simp)
        intro idx h1 h2; simp
      conv_rhs => rw [← hmap_eq, List.map_map]
      rfl
    rw [← hfin_sum]
    exact hper (List.finRange G.length)

/-- **Lyu §5.3 Witness Tester CNF**:
tests whether `(js, ps)` is a valid `dnfCDT` witness for `setStrRestr Λ x` (`Λ[x, *]`). -/
@[expose] def witnessTesterCNF {n k : ℕ} (G : DNF n) (Λ : Finset (Fin n))
    (js : List (Fin G.length)) (ps : List (PWStep k)) : CNF n :=
  match collectDNFWitnessReqs G Λ js ps (fun _ => none) with
  | none => [[]]
  | some (K_kill, K_keep, _) => buildReqsCNF G Λ K_kill K_keep

/-- Exact evaluation characterization of `witnessTesterCNF`. -/
theorem witnessTesterCNF_eval_iff {n k : ℕ} (G : DNF n) (Λ : Finset (Fin n))
    (js : List (Fin G.length)) (ps : List (PWStep k)) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (witnessTesterCNF G Λ js ps) = true ↔
      runDNFWitnessAux G js ps (setStrRestr Λ x) ≠ none := by
  unfold witnessTesterCNF
  have hsp := collectDNFWitnessReqs_spec G Λ ps js (fun _ => none) (fun _ h => absurd rfl h)
  rw [← mkHybridRestr_none Λ x]
  cases hcol : collectDNFWitnessReqs G Λ js ps (fun _ => none) with
  | none =>
    rw [hcol] at hsp
    have hfalse : Cslib.Logic.PL.CNF.eval x ([[]] : CNF n) = false := rfl
    rw [hfalse, hsp x]
    simp
  | some out =>
    rcases out with ⟨K_kill, K_keep, γ_fin⟩
    rw [hcol] at hsp
    rw [buildReqsCNF_eval_iff, (hsp.2 x).1]

/-- Clause-count bound for `witnessTesterCNF`: at most `max 1 (dnfLeafCount G)`. -/
theorem witnessTesterCNF_length_le {n k : ℕ} {G : DNF n} (hnonempty : ∀ T ∈ G, 1 ≤ T.length)
    (Λ : Finset (Fin n)) (js : List (Fin G.length)) (ps : List (PWStep k)) :
    (witnessTesterCNF G Λ js ps).length ≤ max 1 (dnfLeafCount G) := by
  unfold witnessTesterCNF
  cases collectDNFWitnessReqs G Λ js ps (fun _ => none) with
  | none => simp
  | some out => exact buildReqsCNF_length_le hnonempty Λ out.1 out.2.1

/-! ### Geometric Sums, Binomial Generating Sum, and Wire-Trace Counting -/

/-- Partial geometric sum `∑_{m=1}^N (1/2)^m ≤ 1`. -/
theorem sum_half_pow_Icc_le_one (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ m) ≤ 1 := by
  have hclosed : (∑ m ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ m) = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hsplit, Finset.sum_insert hnot, ih, pow_succ]
      ring
  rw [hclosed]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Numerical bound `exp (2 / 5) ≤ 3 / 2`. -/
theorem exp_two_fifths_le_three_halves : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have h1 : (73 / 75 : ℝ) ≤ Real.exp (-(2 / 75 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(2 / 75 : ℝ))]
  have h2 : (73 / 75 : ℝ) ^ 15 ≤ Real.exp (-(2 / 5 : ℝ)) := by
    calc
      (73 / 75 : ℝ) ^ 15
        ≤ (Real.exp (-(2 / 75 : ℝ))) ^ 15 := pow_le_pow_left₀ (by norm_num) h1 15
      _ = Real.exp ((15 : ℝ) * (-(2 / 75 : ℝ))) := (Real.exp_nat_mul _ 15).symm
      _ = Real.exp (-(2 / 5 : ℝ)) := by ring_nf
  have h3 : (1 : ℝ) ≤ (3 / 2 : ℝ) * (73 / 75 : ℝ) ^ 15 := by norm_num
  have hexp_pos : 0 < Real.exp (2 / 5 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (2 / 5 : ℝ) * Real.exp (-(2 / 5 : ℝ)) = 1 := by
    rw [Real.exp_neg]
    exact mul_inv_cancel₀ hexp_pos.ne'
  have h4 : Real.exp (2 / 5 : ℝ) * (73 / 75 : ℝ) ^ 15 ≤ 1 := by
    calc
      Real.exp (2 / 5 : ℝ) * (73 / 75 : ℝ) ^ 15
        ≤ Real.exp (2 / 5 : ℝ) * Real.exp (-(2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hexp_pos.le
      _ = 1 := hprod
  nlinarith

/-- Exact binomial generating sum bound for a single prewitness step `PWStep k`. -/
theorem pwStep_generating_sum_le_half {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ step : PWStep k, (1 / (5 * (k : ℝ))) ^ (step.1.val + 1)) ≤ (1 / 2 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  rw [Fintype.sum_sigma]
  have hfiber : ∀ u : Fin k,
      (∑ _pair : ((Finset.univ : Finset (Fin k)).powersetCard (u.val + 1)) ×
          (Fin (u.val + 1) → Bool),
        (1 / (5 * (k : ℝ))) ^ (u.val + 1)) =
      (Nat.choose k (u.val + 1) : ℝ) * (2 / (5 * (k : ℝ))) ^ (u.val + 1) := by
    intro u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc, ← mul_pow]
    congr 2
    ring
  simp_rw [hfiber]
  set x : ℝ := 2 / (5 * (k : ℝ))
  have hbinom : 1 + (∑ u : Fin k, (Nat.choose k (u.val + 1) : ℝ) * x ^ (u.val + 1)) =
      (1 + x) ^ k := by
    rw [add_comm 1 x, add_pow]
    have hrange : Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hm
        rcases m with _ | m'
        · exact Or.inl rfl
        · exact Or.inr ⟨m', by omega, rfl⟩
      · rintro (rfl | ⟨m', hm', rfl⟩) <;> omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one,
      Nat.choose_zero_right, Nat.cast_one]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun a => (Nat.choose k (a + 1) : ℝ) * x ^ (a + 1)) k]
    refine Finset.sum_congr rfl fun u _ => mul_comm _ _
  have h1x_exp : (1 + x) ^ k ≤ Real.exp (2 / 5 : ℝ) := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hx_nn : 0 ≤ 1 + x := by dsimp only [x]; positivity
    calc
      (1 + x) ^ k ≤ (Real.exp x) ^ k := pow_le_pow_left₀ hx_nn h1 k
      _ = Real.exp ((k : ℝ) * x) := (Real.exp_nat_mul x k).symm
      _ = Real.exp (2 / 5 : ℝ) := by
          congr 1; dsimp only [x]; field_simp [hk_pos.ne']
  have hexp32 := exp_two_fifths_le_three_halves
  linarith

/-- Self-delimiting block-prefix lemma: if nonempty lists `xs₁, xs₂` both have `tag = false`
on every element except the last, where `tag = true`, then `xs₁ ++ ys₁ = xs₂ ++ ys₂`
forces `xs₁ = xs₂ ∧ ys₁ = ys₂`. -/
theorem self_delimiting_append_inj {α : Type*} (tag : α → Bool) :
    ∀ (xs₁ xs₂ ys₁ ys₂ : List α) (h₁ : xs₁ ≠ []) (h₂ : xs₂ ≠ []),
      (∀ a ∈ xs₁.dropLast, tag a = false) →
      tag (xs₁.getLast h₁) = true →
      (∀ a ∈ xs₂.dropLast, tag a = false) →
      tag (xs₂.getLast h₂) = true →
      xs₁ ++ ys₁ = xs₂ ++ ys₂ →
      xs₁ = xs₂ ∧ ys₁ = ys₂ := by
  intro xs₁
  induction xs₁ with
  | nil => intro _ _ _ h₁; exact absurd rfl h₁
  | cons a₁ tl₁ ih =>
    intro xs₂ ys₁ ys₂ h₁ h₂ hdl₁ hlast₁ hdl₂ hlast₂ heq
    cases xs₂ with
    | nil => exact absurd rfl h₂
    | cons a₂ tl₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      cases tl₁ with
      | nil =>
        cases tl₂ with
        | nil => exact ⟨rfl, htail⟩
        | cons b₂ tl₂' =>
          exfalso
          have ht1 : tag a₁ = true := by simpa using hlast₁
          have ht2 : tag a₁ = false := hdl₂ a₁ (by simp)
          rw [ht1] at ht2; cases ht2
      | cons b₁ tl₁' =>
        cases tl₂ with
        | nil =>
          exfalso
          have ht2 : tag a₁ = true := by simpa using hlast₂
          have ht1 : tag a₁ = false := hdl₁ a₁ (by simp)
          rw [ht1] at ht2; cases ht2
        | cons b₂ tl₂' =>
          have hdl₁' : ∀ a ∈ (b₁ :: tl₁').dropLast, tag a = false := fun a ha =>
            hdl₁ a (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b₁ tl₁'), ha])
          have hdl₂' : ∀ a ∈ (b₂ :: tl₂').dropLast, tag a = false := fun a ha =>
            hdl₂ a (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b₂ tl₂'), ha])
          have hlast₁' : tag ((b₁ :: tl₁').getLast (List.cons_ne_nil _ _)) = true := by
            simpa using hlast₁
          have hlast₂' : tag ((b₂ :: tl₂').getLast (List.cons_ne_nil _ _)) = true := by
            simpa using hlast₂
          obtain ⟨hxs, hys⟩ := ih (b₂ :: tl₂') ys₁ ys₂
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            hdl₁' hlast₁' hdl₂' hlast₂' htail
          exact ⟨congrArg (a₁ :: ·) hxs, hys⟩

/-- Literal-wire index `(termIdx, litIdx)` inside a DNF `G`, of cardinality `dnfLeafCount G`. -/
abbrev WireIdx {n : ℕ} (G : DNF n) : Type :=
  Sigma fun j : Fin G.length => Fin (G.get j).length

/-- Cardinality of `WireIdx G` equals `dnfLeafCount G`. -/
theorem card_wireIdx_eq_dnfLeafCount {n : ℕ} (G : DNF n) :
    Fintype.card (WireIdx G) = dnfLeafCount G := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [dnfLeafCount_eq_sum]
  have hmap_eq : ((List.finRange G.length).map fun j => G.get j) = G := by
    apply List.ext_getElem (by simp)
    intro idx h1 h2; simp
  conv_rhs => rw [← hmap_eq, List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange G.length)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp

/-- Finite pool of candidate complete `t`-witnesses `(P, js)` for `G : DNF n`. -/
abbrev CompleteWitnessPool {n : ℕ} (G : DNF n) (t k : ℕ) : Type :=
  Sigma fun P : PrewitnessPool t k => Fin (P.1.val + 1) → Fin G.length

/-- Structural range filter on `CompleteWitnessPool G t k` independent of `ρ`:
size lies in `[t, t + k - 1]` and every position in `B_c` lies within `(G.get (js c)).length`. -/
@[expose] def validCompleteWitnesses {n : ℕ} (G : DNF n) (t k : ℕ) :
    Finset (CompleteWitnessPool G t k) :=
  Finset.univ.filter fun W =>
    t ≤ prewitnessSize W.1 ∧
    prewitnessSize W.1 ≤ t + k - 1 ∧
    ∀ c : Fin (W.1.1.val + 1), ∀ u ∈ (W.1.2 c).2.1.val, u.val < (G.get (W.2 c)).length

/-- Any running witness in size `[t, t + k - 1]` belongs to `validCompleteWitnesses G t k`. -/
theorem mem_validCompleteWitnesses_of_run {n : ℕ} {G : DNF n} {t k : ℕ}
    {W : CompleteWitnessPool G t k} {ρ : Restriction n}
    (hlo : t ≤ prewitnessSize W.1) (hhi : prewitnessSize W.1 ≤ t + k - 1)
    (hrun : runDNFWitnessAux G (List.ofFn W.2) (prewitnessSteps W.1) ρ ≠ none) :
    W ∈ validCompleteWitnesses G t k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, hlo, hhi, ?_⟩
  have hall : ∀ (ps : List (PWStep k)) (js : List (Fin G.length)) (σ : Restriction n),
      runDNFWitnessAux G js ps σ ≠ none →
      ∀ (idx : ℕ) (h1 : idx < ps.length) (h2 : idx < js.length),
        ∀ u ∈ (ps[idx]'h1).2.1.val, u.val < (G.get (js[idx]'h2)).length := by
    intro ps
    induction ps with
    | nil => intro _ _ _ idx h1; simp at h1
    | cons step ps_tl ih =>
      intro js σ hr idx h1 h2 u hu
      cases js with
      | nil => exact absurd rfl hr
      | cons j js_tl =>
        rw [runDNFWitnessAux_cons_cons] at hr
        split_ifs at hr with hc
        swap
        · exact absurd rfl hr
        have htl_ne : runDNFWitnessAux G js_tl ps_tl
            (applyLitBits (termFreeLits σ (G.get j)) (List.ofFn step.2.2) σ) ≠ none := by
          intro hn; rw [hn] at hr; exact hr rfl
        cases idx with
        | zero =>
          simp only [List.getElem_cons_zero] at hu ⊢
          rw [← hc.2.1] at hu
          exact (Finset.mem_filter.mp hu).2.1
        | succ idx' =>
          simp only [List.length_cons] at h1 h2
          exact ih js_tl _ htl_ne idx' (by omega) (by omega) u hu
  intro c u hu
  let ps := List.ofFn W.1.2
  change runDNFWitnessAux G (List.ofFn W.2) ps ρ ≠ none at hrun
  have h1 : c.val < ps.length := by
    rw [List.length_ofFn]; exact c.isLt
  have h2 : c.val < (List.ofFn W.2).length := by
    rw [List.length_ofFn]; exact c.isLt
  have hu' : u ∈ (ps[c.val]'h1).2.1.val := by
    dsimp only [ps]
    rw [List.getElem_ofFn]
    exact hu
  have hres := hall ps (List.ofFn W.2) ρ hrun c.val h1 h2 u hu'
  rwa [List.getElem_ofFn] at hres

/-- Encode one valid round `(j, step)` as a self-delimiting nonempty list in
`WireIdx G × Bool × Bool` (`isLast = true` iff final element of round). -/
@[expose] def encodeSingleRound {n k : ℕ} (G : DNF n) (j : Fin G.length) (step : PWStep k)
    (hub : ∀ u ∈ step.2.1.val, u.val < (G.get j).length) :
    List (WireIdx G × Bool × Bool) :=
  let s_c := step.1.val + 1
  let B_list := (List.finRange k).filter (· ∈ step.2.1.val)
  have hB_len : B_list.length = s_c := by
    have hnd : B_list.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
    have htf : B_list.toFinset = step.2.1.val := by
      ext u; simp [B_list]
    rw [← List.toFinset_card_of_nodup hnd, htf]
    exact (Finset.mem_powersetCard.mp step.2.1.2).2
  List.ofFn fun idx : Fin s_c =>
    let u := B_list[idx.val]'(by rw [hB_len]; exact idx.isLt)
    have hu_mem : u ∈ step.2.1.val := by
      have hm : u ∈ B_list := List.getElem_mem _
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    (⟨j, ⟨u.val, hub u hu_mem⟩⟩, step.2.2 idx, decide (idx.val + 1 = s_c))

/-- Length and self-delimiting boundary properties of `encodeSingleRound`. -/
theorem encodeSingleRound_props {n k : ℕ} (G : DNF n) (j : Fin G.length) (step : PWStep k)
    (hub : ∀ u ∈ step.2.1.val, u.val < (G.get j).length) :
    let enc := encodeSingleRound G j step hub
    enc.length = step.1.val + 1 ∧
    (∃ hne : enc ≠ [],
      (∀ x ∈ enc.dropLast, x.2.2 = false) ∧
      (enc.getLast hne).2.2 = true) := by
  intro enc
  have hlen : enc.length = step.1.val + 1 := by simp [enc, encodeSingleRound]
  have hne : enc ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨hlen, hne, ?_, ?_⟩
  · intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨idx, hidx, rfl⟩
    rw [List.length_dropLast, hlen] at hidx
    rw [List.getElem_dropLast]
    simp only [enc, encodeSingleRound, List.getElem_ofFn, decide_eq_false_iff_not]
    omega
  · dsimp only [enc, encodeSingleRound] at hne ⊢
    rw [List.getLast_eq_getElem, List.getElem_ofFn]
    simp only [List.length_ofFn, Nat.add_sub_cancel, decide_true]

/-- Injectivity of `encodeSingleRound`. -/
theorem encodeSingleRound_inj {n k : ℕ} (G : DNF n)
    {j₁ j₂ : Fin G.length} {step₁ step₂ : PWStep k}
    (hub₁ : ∀ u ∈ step₁.2.1.val, u.val < (G.get j₁).length)
    (hub₂ : ∀ u ∈ step₂.2.1.val, u.val < (G.get j₂).length)
    (heq : encodeSingleRound G j₁ step₁ hub₁ = encodeSingleRound G j₂ step₂ hub₂) :
    j₁ = j₂ ∧ step₁ = step₂ := by
  have hlen1 : (encodeSingleRound G j₁ step₁ hub₁).length = step₁.1.val + 1 := by
    simp [encodeSingleRound]
  have hlen2 : (encodeSingleRound G j₂ step₂ hub₂).length = step₂.1.val + 1 := by
    simp [encodeSingleRound]
  have hlen_eq := congrArg List.length heq
  have hu_eq : step₁.1 = step₂.1 := Fin.ext (by omega)
  rcases step₁ with ⟨u₁, B₁, α₁⟩
  rcases step₂ with ⟨u₂, B₂, α₂⟩
  dsimp only at hu_eq
  subst hu_eq
  have h0 := congrArg (fun L => L[0]?) heq
  simp only [encodeSingleRound, List.getElem?_ofFn, Nat.zero_lt_succ, ↓reduceDIte,
    Option.some.injEq, Prod.mk.injEq] at h0
  have hj : j₁ = j₂ := Sigma.ext_iff.mp h0.1 |>.1
  subst hj
  refine ⟨rfl, congrArg (Sigma.mk u₁) (Prod.ext ?_ ?_)⟩
  · apply Subtype.ext
    ext v
    let B1_list := (List.finRange k).filter (· ∈ B₁.val)
    let B2_list := (List.finRange k).filter (· ∈ B₂.val)
    have hB1_len : B1_list.length = u₁.val + 1 := by
      have hnd : B1_list.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
      have htf : B1_list.toFinset = B₁.val := by ext w; simp [B1_list]
      rw [← List.toFinset_card_of_nodup hnd, htf]
      exact (Finset.mem_powersetCard.mp B₁.2).2
    have hB2_len : B2_list.length = u₁.val + 1 := by
      have hnd : B2_list.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
      have htf : B2_list.toFinset = B₂.val := by ext w; simp [B2_list]
      rw [← List.toFinset_card_of_nodup hnd, htf]
      exact (Finset.mem_powersetCard.mp B₂.2).2
    have hvals_eq : B1_list.map Fin.val = B2_list.map Fin.val := by
      apply List.ext_getElem (by simp [hB1_len, hB2_len])
      intro idx hi1 hi2
      have hidx : idx < u₁.val + 1 := by rw [List.length_map, hB1_len] at hi1; exact hi1
      have hget := congrArg (fun L => L[idx]?) heq
      simp only [encodeSingleRound, List.getElem?_ofFn, hidx, ↓reduceDIte,
        Option.some.injEq, Prod.mk.injEq] at hget
      have hsig := hget.1
      have hv_eq := congrArg (fun w : WireIdx G => w.2.val) hsig
      simpa [B1_list, B2_list] using hv_eq
    have hlist_eq : B1_list = B2_list :=
      List.map_injective_iff.mpr Fin.val_injective hvals_eq
    have hmem_iff : v ∈ B1_list ↔ v ∈ B2_list := by rw [hlist_eq]
    simpa [B1_list, B2_list] using hmem_iff
  · funext idx
    have hget := congrArg (fun L => L[idx.val]?) heq
    simp only [encodeSingleRound, List.getElem?_ofFn, idx.isLt, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq] at hget
    exact hget.2.1

/-- Bound `#(validCompleteWitnesses G t k) ≤ (4 * m) ^ (t + k)` whenever `dnfLeafCount G ≤ m`. -/
theorem card_validCompleteWitnesses_le {n : ℕ} (G : DNF n) {m t k : ℕ}
    (hm1 : 1 ≤ m) (hk1 : 1 ≤ k) (hleaf : dnfLeafCount G ≤ m) :
    (validCompleteWitnesses G t k).card ≤ (4 * m) ^ (t + k) := by
  let TracePool := Sigma fun δ : Fin k => Fin (t + δ.val) → WireIdx G × Bool × Bool
  let encList : ∀ (r : ℕ) (js : Fin r → Fin G.length) (ps : Fin r → PWStep k),
      (∀ c : Fin r, ∀ u ∈ (ps c).2.1.val, u.val < (G.get (js c)).length) →
      List (WireIdx G × Bool × Bool) := by
    intro r
    induction r with
    | zero => exact fun _ _ _ => []
    | succ r' ihr =>
      exact fun js ps hub =>
        encodeSingleRound G (js 0) (ps 0) (hub 0) ++
          ihr (fun c => js c.succ) (fun c => ps c.succ) (fun c => hub c.succ)
  have henc_len : ∀ (r : ℕ) (js : Fin r → Fin G.length) (ps : Fin r → PWStep k)
      (hub : ∀ c : Fin r, ∀ u ∈ (ps c).2.1.val, u.val < (G.get (js c)).length),
      (encList r js ps hub).length = ((List.ofFn ps).map fun s => s.1.val + 1).sum := by
    intro r
    induction r with
    | zero => intro _ _ _; simp [encList]
    | succ r' ihr =>
      intro js ps hub
      simp only [encList, List.length_append,
        (encodeSingleRound_props G (js 0) (ps 0) (hub 0)).1,
        ihr (fun c => js c.succ) (fun c => ps c.succ) (fun c => hub c.succ),
        List.ofFn_succ, List.map_cons, List.sum_cons]
  have henc_inj : ∀ (r₁ r₂ : ℕ)
      (js₁ : Fin r₁ → Fin G.length) (ps₁ : Fin r₁ → PWStep k)
      (hub₁ : ∀ c : Fin r₁, ∀ u ∈ (ps₁ c).2.1.val, u.val < (G.get (js₁ c)).length)
      (js₂ : Fin r₂ → Fin G.length) (ps₂ : Fin r₂ → PWStep k)
      (hub₂ : ∀ c : Fin r₂, ∀ u ∈ (ps₂ c).2.1.val, u.val < (G.get (js₂ c)).length),
      encList r₁ js₁ ps₁ hub₁ = encList r₂ js₂ ps₂ hub₂ →
      r₁ = r₂ ∧ HEq js₁ js₂ ∧ HEq ps₁ ps₂ := by
    intro r₁
    induction r₁ with
    | zero =>
      intro r₂ js₁ ps₁ _ js₂ ps₂ hub₂ heq
      cases r₂ with
      | zero =>
        exact ⟨rfl, heq_of_eq (funext fun c => c.elim0), heq_of_eq (funext fun c => c.elim0)⟩
      | succ r₂' =>
        exfalso
        have hlen := congrArg List.length heq
        rw [henc_len, henc_len] at hlen
        simp only [List.ofFn_zero, List.ofFn_succ, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons] at hlen
        omega
    | succ r₁' ihr =>
      intro r₂ js₁ ps₁ hub₁ js₂ ps₂ hub₂ heq
      cases r₂ with
      | zero =>
        exfalso
        have hlen := congrArg List.length heq
        rw [henc_len, henc_len] at hlen
        simp only [List.ofFn_zero, List.ofFn_succ, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons] at hlen
        omega
      | succ r₂' =>
        simp only [encList] at heq
        obtain ⟨_, hne₁, hdl₁, hl₁⟩ := encodeSingleRound_props G (js₁ 0) (ps₁ 0) (hub₁ 0)
        obtain ⟨_, hne₂, hdl₂, hl₂⟩ := encodeSingleRound_props G (js₂ 0) (ps₂ 0) (hub₂ 0)
        obtain ⟨hhead, htail⟩ := self_delimiting_append_inj (fun x => x.2.2)
          _ _ _ _ hne₁ hne₂ hdl₁ hl₁ hdl₂ hl₂ heq
        obtain ⟨hj0, hp0⟩ := encodeSingleRound_inj G (hub₁ 0) (hub₂ 0) hhead
        obtain ⟨hr_eq, hjs_tl, hps_tl⟩ := ihr r₂'
          (fun c => js₁ c.succ) (fun c => ps₁ c.succ) (fun c => hub₁ c.succ)
          (fun c => js₂ c.succ) (fun c => ps₂ c.succ) (fun c => hub₂ c.succ) htail
        subst hr_eq
        have hjs_tl' : (fun c : Fin r₁' => js₁ c.succ) = (fun c => js₂ c.succ) := eq_of_heq hjs_tl
        have hps_tl' : (fun c : Fin r₁' => ps₁ c.succ) = (fun c => ps₂ c.succ) := eq_of_heq hps_tl
        refine ⟨rfl, heq_of_eq (funext fun c => ?_), heq_of_eq (funext fun c => ?_)⟩
        · refine Fin.cases hj0 (fun c' => congrFun hjs_tl' c') c
        · refine Fin.cases hp0 (fun c' => congrFun hps_tl' c') c
  let toTrace (W : {W // W ∈ validCompleteWitnesses G t k}) : TracePool :=
    let hmem := (Finset.mem_filter.mp W.2).2
    let L := encList (W.1.1.1.val + 1) W.1.2 W.1.1.2 hmem.2.2
    have hL_len : L.length = prewitnessSize W.1.1 :=
      henc_len (W.1.1.1.val + 1) W.1.2 W.1.1.2 hmem.2.2
    let δ_val := prewitnessSize W.1.1 - t
    have hδ_lt : δ_val < k := by have := hmem.1; have := hmem.2.1; omega
    ⟨⟨δ_val, hδ_lt⟩, fun idx =>
      L[idx.val]'(by have := hmem.1; have hlt := idx.isLt; simp only [δ_val] at hlt; omega)⟩
  have htoTrace_inj : Function.Injective toTrace := by
    rintro ⟨⟨⟨r₁, ps₁⟩, js₁⟩, hW₁⟩ ⟨⟨⟨r₂, ps₂⟩, js₂⟩, hW₂⟩ heq
    have hm₁ := (Finset.mem_filter.mp hW₁).2
    have hm₂ := (Finset.mem_filter.mp hW₂).2
    dsimp only at hm₁ hm₂
    have hδ_eq : prewitnessSize ⟨r₁, ps₁⟩ - t = prewitnessSize ⟨r₂, ps₂⟩ - t :=
      congrArg (fun x : TracePool => x.1.val) heq
    have hsize_eq : prewitnessSize ⟨r₁, ps₁⟩ = prewitnessSize ⟨r₂, ps₂⟩ := by
      have := hm₁.1; have := hm₂.1; omega
    let L₁ := encList (r₁.val + 1) js₁ ps₁ hm₁.2.2
    let L₂ := encList (r₂.val + 1) js₂ ps₂ hm₂.2.2
    have hL1_len : L₁.length = prewitnessSize ⟨r₁, ps₁⟩ := henc_len _ _ _ _
    have hL2_len : L₂.length = prewitnessSize ⟨r₂, ps₂⟩ := henc_len _ _ _ _
    have hL_eq : L₁ = L₂ := by
      apply List.ext_getElem (by omega)
      intro idx hi1 hi2
      have hlt1 : idx < t + (prewitnessSize ⟨r₁, ps₁⟩ - t) := by
        have := hm₁.1; omega
      have hlt2 : idx < t + (prewitnessSize ⟨r₂, ps₂⟩ - t) := by
        have := hm₂.1; omega
      have hget := congrArg
        (fun T : TracePool => if h : idx < t + T.1.val then some (T.2 ⟨idx, h⟩) else none) heq
      dsimp only [toTrace] at hget
      simp only [hlt1, hlt2, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    obtain ⟨hr_val, hjs_heq, hps_heq⟩ :=
      henc_inj (r₁.val + 1) (r₂.val + 1) js₁ ps₁ hm₁.2.2 js₂ ps₂ hm₂.2.2 hL_eq
    have hr_fin : r₁ = r₂ := Fin.ext (Nat.succ.inj hr_val)
    subst hr_fin
    have hps_eq : ps₁ = ps₂ := eq_of_heq hps_heq
    have hjs_eq : js₁ = js₂ := eq_of_heq hjs_heq
    subst hps_eq; subst hjs_eq
    rfl
  have hcard_le_trace : (validCompleteWitnesses G t k).card ≤ Fintype.card TracePool := by
    rw [← Fintype.card_coe (validCompleteWitnesses G t k)]
    exact Fintype.card_le_of_injective toTrace htoTrace_inj
  have htrace_card : Fintype.card TracePool = ∑ δ : Fin k, (4 * dnfLeafCount G) ^ (t + δ.val) := by
    dsimp only [TracePool]
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      card_wireIdx_eq_dnfLeafCount, Fintype.card_bool]
    congr 1
    ring
  rw [htrace_card] at hcard_le_trace
  refine le_trans hcard_le_trace ?_
  calc
    (∑ δ : Fin k, (4 * dnfLeafCount G) ^ (t + δ.val))
      ≤ ∑ δ : Fin k, (4 * m) ^ (t + δ.val) :=
        Finset.sum_le_sum fun δ _ => Nat.pow_le_pow_left (by omega) _
    _ = (4 * m) ^ t * ∑ r ∈ Finset.range k, (4 * m) ^ r := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => by rw [pow_add]
    _ ≤ (4 * m) ^ t * (4 * m) ^ k := by
        refine Nat.mul_le_mul_left _ ?_
        have hgeom : ∀ K : ℕ, (∑ r ∈ Finset.range K, (4 * m) ^ r) < (4 * m) ^ K := by
          intro K
          induction K with
          | zero => simp
          | succ K ihK =>
            rw [Finset.sum_range_succ, pow_succ]
            have h4m : 2 ≤ 4 * m := by omega
            have h2X : (4 * m) ^ K * 2 ≤ (4 * m) ^ K * (4 * m) :=
              Nat.mul_le_mul_left _ h4m
            omega
        exact le_of_lt (hgeom k)
    _ = (4 * m) ^ (t + k) := (pow_add _ t k).symm


end Papers.arxiv_2301_10102
