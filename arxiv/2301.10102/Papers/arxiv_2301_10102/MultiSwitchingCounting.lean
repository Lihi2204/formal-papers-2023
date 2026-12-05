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

public import Papers.arxiv_2301_10102.MultiSwitchingRefutation
public import Papers.arxiv_2301_10102.SingleSwitching
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Witness Tester CNF and Counting Bounds (Section 6.3)

Formalizes the global witness tester CNF and witness-counting bounds for Lyu's multi-switching
lemma (Section 6.3):
- Deduplicated global outside-`Λ` requirements (`GlobalTermIdx`, `collectGlobalWitnessReqs`,
  `buildGlobalReqsCNF`, `globalWitnessTesterCNF`) with clause count bounded by
  `max 1 ((Gs.map dnfLeafCount).sum) ≤ m ^ 2`.
- Exact generating sums for `GlobalPWStep k` (`globalPWStep_generating_sum_le`,
  `sum_four_ninths_pow_le`, `sum_four_fifths_pow_le`).
- Flat wire offset injection (`flatWireOffset`, `encodeGlobalStep`, `encodeGlobalRound`,
  `encodeAllGlobalRounds`) proving
  `#(validGlobalCompleteWitnesses Gs R_max t k) ≤ m ^ R_max * (24 * m) ^ (t + k)`.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Deduplicated Global Witness Tester CNF (`globalWitnessTesterCNF`) -/

/-- Global term identifier `(formulaIdx, termIdx)` across `Gs : List (DNF n)`. -/
abbrev GlobalTermIdx {n : ℕ} (Gs : List (DNF n)) : Type :=
  Sigma fun i : Fin Gs.length => Fin (Gs.get i).length

/-- Collect deduplicated `(K_kill, K_keep)` requirements across all rounds of a global witness. -/
@[expose] def collectGlobalWitnessReqs {n k : ℕ} (Gs : List (DNF n)) (Λ : Finset (Fin n)) :
    List (GlobalExecRound Gs k) → Restriction n →
      Option (Finset (GlobalTermIdx Gs) × Finset (GlobalTermIdx Gs))
  | [], _ => some (∅, ∅)
  | ⟨i, js, gs⟩ :: rest, γ =>
    match collectDNFWitnessReqs (Gs.get i) Λ js (gs.map Sigma.fst) γ with
    | none => none
    | some (K_kill_c, K_keep_c, _) =>
      let L_pos := (List.zipWith
        (fun j g => selectPosLits k g.1.2.1.val ((Gs.get i).get j)) js gs).flatten
      let β_bits := (gs.map fun g => List.ofFn g.2).flatten
      if L_pos.all (fun l => decide (l.1 ∈ Λ)) then
        let γ_next := applyLitBits L_pos β_bits γ
        match collectGlobalWitnessReqs Gs Λ rest γ_next with
        | none => none
        | some (K_kill_tl, K_keep_tl) =>
          let lift (S : Finset (Fin (Gs.get i).length)) : Finset (GlobalTermIdx Gs) :=
            S.image (fun j => ⟨i, j⟩)
          some (lift K_kill_c ∪ K_kill_tl, lift K_keep_c ∪ K_keep_tl)
      else
        none

/-- Exact specification of `collectGlobalWitnessReqs`. -/
theorem collectGlobalWitnessReqs_spec {n k : ℕ} {Gs : List (DNF n)}
    (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (hnodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup)
    (Λ : Finset (Fin n)) :
    ∀ (rds : List (GlobalExecRound Gs k)) (γ : Restriction n),
      (∀ v : Fin n, γ v ≠ none → v ∈ Λ) →
      match collectGlobalWitnessReqs Gs Λ rds γ with
      | none => ∀ x : Assignment n, runGlobalWitnessAux Gs rds (mkHybridRestr Λ γ x) = none
      | some (K_kill, K_keep) =>
        ∀ x : Assignment n,
          runGlobalWitnessAux Gs rds (mkHybridRestr Λ γ x) ≠ none ↔
            (∀ gt ∈ K_kill,
              Cslib.Logic.PL.Clause.eval x (killOutClause Λ ((Gs.get gt.1).get gt.2)) = true) ∧
            (∀ gt ∈ K_keep,
              Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ ((Gs.get gt.1).get gt.2)) = true) := by
  intro rds
  induction rds with
  | nil =>
    intro γ _
    dsimp only [collectGlobalWitnessReqs]
    intro x
    simp
  | cons rd rest ih =>
    rcases rd with ⟨i, js, gs⟩
    intro γ hγ_dom
    dsimp only [collectGlobalWitnessReqs]
    have hsp_c := collectDNFWitnessReqs_spec (Gs.get i) Λ (gs.map Sigma.fst) js γ hγ_dom
    cases hcol_c : collectDNFWitnessReqs (Gs.get i) Λ js (gs.map Sigma.fst) γ with
    | none =>
      rw [hcol_c] at hsp_c
      intro x
      rw [runGlobalWitnessAux_cons]
      rw [hsp_c x]
    | some out_c =>
      rcases out_c with ⟨K_kill_c, K_keep_c, _⟩
      rw [hcol_c] at hsp_c
      dsimp only
      rcases hsp_c with ⟨_, hc_x⟩
      set L_pos := (List.zipWith
        (fun j g => selectPosLits k g.1.2.1.val ((Gs.get i).get j)) js gs).flatten
      set β_bits := (gs.map fun g => List.ofFn g.2).flatten
      have hGi : Gs.get i ∈ Gs := List.get_mem Gs i
      cases hLinΛ : L_pos.all (fun l => decide (l.1 ∈ Λ))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro x
        rw [runGlobalWitnessAux_cons]
        cases hd : runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) (mkHybridRestr Λ γ x) with
        | none => rfl
        | some o_c =>
          exfalso
          have hLp_eq : L_pos = o_c.2 :=
            selectPosLits_zipWith_eq_of_run (hwidth _ hGi) gs js _ o_c hd
          obtain ⟨_, _, _, hfree, _, _⟩ :=
            runDNFWitnessAux_invariants (hwidth _ hGi) (hnodup _ hGi)
              (gs.map Sigma.fst) js (mkHybridRestr Λ γ x) o_c.1 o_c.2 hd
          have hall_t : L_pos.all (fun l => decide (l.1 ∈ Λ)) = true := by
            rw [hLp_eq, List.all_eq_true]
            intro l hl
            have hnone := hfree l.1 (List.mem_map_of_mem hl)
            rw [mkHybridRestr_eval] at hnone
            cases hγl : γ l.1 with
            | some _ => rw [hγl] at hnone; cases hnone
            | none =>
              rw [hγl] at hnone
              by_cases hΛ : l.1 ∈ Λ
              · exact decide_eq_true hΛ
              · simp only [hΛ, ↓reduceIte] at hnone; cases hnone
          rw [hall_t] at hLinΛ
          cases hLinΛ
      · simp only [↓reduceIte]
        have hγ_next_dom : ∀ v : Fin n, applyLitBits L_pos β_bits γ v ≠ none → v ∈ Λ := by
          have hM_in : ∀ v ∈ L_pos.map litVar, v ∈ Λ := by
            intro v hv
            rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
            exact of_decide_eq_true ((List.all_eq_true.mp hLinΛ) l hl)
          have happ : ∀ (M : List (Literal n)) (cs : List Bool) (τ : Restriction n),
              (∀ v ∈ M.map litVar, v ∈ Λ) →
              (∀ v : Fin n, τ v ≠ none → v ∈ Λ) →
              ∀ v : Fin n, applyLitBits M cs τ v ≠ none → v ∈ Λ := by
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
                intro v hv
                by_cases hvm : v = m.1
                · rw [hvm]; exact hM m.1 List.mem_cons_self
                · exact hτ v (by simpa [hvm] using hv)
          exact happ L_pos β_bits γ hM_in hγ_dom
        have hih := ih (applyLitBits L_pos β_bits γ) hγ_next_dom
        cases hcol_tl : collectGlobalWitnessReqs Gs Λ rest (applyLitBits L_pos β_bits γ) with
        | none =>
          rw [hcol_tl] at hih
          intro x
          rw [runGlobalWitnessAux_cons]
          cases hd : runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) (mkHybridRestr Λ γ x) with
          | none => rfl
          | some o_c =>
            dsimp only
            have hLp_eq : L_pos = o_c.2 :=
              selectPosLits_zipWith_eq_of_run (hwidth _ hGi) gs js _ o_c hd
            rw [← hLp_eq, mkHybridRestr_applyLitBits Λ L_pos β_bits γ x, hih x]
        | some out_tl =>
          rcases out_tl with ⟨K_kill_tl, K_keep_tl⟩
          rw [hcol_tl] at hih
          intro x
          have hc_iff := (hc_x x).1
          have htl_iff := hih x
          constructor
          · intro hne
            rw [runGlobalWitnessAux_cons] at hne
            cases hd : runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) (mkHybridRestr Λ γ x) with
            | none => rw [hd] at hne; exact absurd rfl hne
            | some o_c =>
              rw [hd] at hne
              dsimp only at hne
              have hLp_eq : L_pos = o_c.2 :=
                selectPosLits_zipWith_eq_of_run (hwidth _ hGi) gs js _ o_c hd
              rw [← hLp_eq, mkHybridRestr_applyLitBits Λ L_pos β_bits γ x] at hne
              have htl_ne :
                  runGlobalWitnessAux Gs rest (mkHybridRestr Λ (applyLitBits L_pos β_bits γ) x) ≠
                    none := by
                intro hn; rw [hn] at hne; exact hne rfl
              have hc_ne :
                  runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst)
                    (mkHybridRestr Λ γ x) ≠ none := by
                rw [hd]; simp
              obtain ⟨hk1_c, hk2_c⟩ := hc_iff.mp hc_ne
              obtain ⟨hk1_tl, hk2_tl⟩ := htl_iff.mp htl_ne
              refine ⟨?_, ?_⟩
              · intro gt hgt
                rcases Finset.mem_union.mp hgt with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
                  exact hk1_c j hj
                · exact hk1_tl gt h2
              · intro gt hgt
                rcases Finset.mem_union.mp hgt with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
                  exact hk2_c j hj
                · exact hk2_tl gt h2
          · rintro ⟨hk1_all, hk2_all⟩
            have hc_ne :
                runDNFWitnessAux (Gs.get i) js (gs.map Sigma.fst) (mkHybridRestr Λ γ x) ≠ none :=
              hc_iff.mpr
                ⟨fun j hj => hk1_all ⟨i, j⟩
                    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)),
                 fun j hj => hk2_all ⟨i, j⟩
                    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))⟩
            have htl_ne :
                runGlobalWitnessAux Gs rest (mkHybridRestr Λ (applyLitBits L_pos β_bits γ) x) ≠
                  none :=
              htl_iff.mpr
                ⟨fun gt hgt => hk1_all gt (Finset.mem_union_right _ hgt),
                 fun gt hgt => hk2_all gt (Finset.mem_union_right _ hgt)⟩
            obtain ⟨o_c, hd⟩ := Option.ne_none_iff_exists'.mp hc_ne
            obtain ⟨o_tl, hgtl⟩ := Option.ne_none_iff_exists'.mp htl_ne
            have hLp_eq : L_pos = o_c.2 :=
              selectPosLits_zipWith_eq_of_run (hwidth _ hGi) gs js _ o_c hd
            rw [runGlobalWitnessAux_cons, hd]
            dsimp only
            rw [← hLp_eq, mkHybridRestr_applyLitBits Λ L_pos β_bits γ x, hgtl]
            simp

/-- Build a deduplicated `CNF n` across `Gs : List (DNF n)` from `(K_kill, K_keep)`. -/
@[expose] def buildGlobalReqsCNF {n : ℕ} (Gs : List (DNF n)) (Λ : Finset (Fin n))
    (K_kill K_keep : Finset (GlobalTermIdx Gs)) : CNF n :=
  if (K_kill ∩ K_keep).Nonempty then
    [[]]
  else
    (List.finRange Gs.length).flatMap fun i =>
      let Ki_kill := Finset.univ.filter fun j : Fin (Gs.get i).length =>
        (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_kill
      let Ki_keep := Finset.univ.filter fun j : Fin (Gs.get i).length =>
        (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_keep
      ((List.finRange (Gs.get i).length).filter (· ∈ Ki_kill)).map
          (fun j => killOutClause Λ ((Gs.get i).get j)) ++
        ((List.finRange (Gs.get i).length).filter (· ∈ Ki_keep)).flatMap
          (fun j => keepOutClauses Λ ((Gs.get i).get j))

/-- Exact evaluation characterization of `buildGlobalReqsCNF`. -/
theorem buildGlobalReqsCNF_eval_iff {n : ℕ} (Gs : List (DNF n)) (Λ : Finset (Fin n))
    (K_kill K_keep : Finset (GlobalTermIdx Gs)) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (buildGlobalReqsCNF Gs Λ K_kill K_keep) = true ↔
      (∀ gt ∈ K_kill,
        Cslib.Logic.PL.Clause.eval x (killOutClause Λ ((Gs.get gt.1).get gt.2)) = true) ∧
      (∀ gt ∈ K_keep,
        Cslib.Logic.PL.CNF.eval x (keepOutClauses Λ ((Gs.get gt.1).get gt.2)) = true) := by
  unfold buildGlobalReqsCNF
  by_cases hne : (K_kill ∩ K_keep).Nonempty
  · simp only [hne, ↓reduceIte]
    rcases hne with ⟨gt₀, hgt₀⟩
    rcases Finset.mem_inter.mp hgt₀ with ⟨h1, h2⟩
    have hfalse : Cslib.Logic.PL.CNF.eval x ([[]] : CNF n) = false := rfl
    rw [hfalse]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hk1, hk2⟩
    exact contradiction_kill_and_keep Λ ((Gs.get gt₀.1).get gt₀.2) x ⟨hk1 gt₀ h1, hk2 gt₀ h2⟩
  · simp only [hne, ↓reduceIte]
    rw [Cslib.Logic.PL.CNF.eval_eq_true_iff]
    constructor
    · intro hall
      refine ⟨fun gt hgt => ?_, fun gt hgt => ?_⟩
      · refine hall _ (List.mem_flatMap.mpr ⟨gt.1, List.mem_finRange gt.1,
          List.mem_append_left _ (List.mem_map.mpr ⟨gt.2,
            List.mem_filter.mpr ⟨List.mem_finRange gt.2,
              decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)⟩, rfl⟩)⟩)
      · rw [Cslib.Logic.PL.CNF.eval_eq_true_iff]
        intro cl hcl
        refine hall cl (List.mem_flatMap.mpr ⟨gt.1, List.mem_finRange gt.1,
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨gt.2,
            List.mem_filter.mpr ⟨List.mem_finRange gt.2,
              decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)⟩, hcl⟩)⟩)
    · rintro ⟨hk1, hk2⟩ cl hcl
      rcases List.mem_flatMap.mp hcl with ⟨i, _, hi⟩
      rcases List.mem_append.mp hi with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
        have hjK := (Finset.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hj).2)).2
        exact hk1 ⟨i, j⟩ hjK
      · rcases List.mem_flatMap.mp h2 with ⟨j, hj, hclj⟩
        have hjK := (Finset.mem_filter.mp (of_decide_eq_true (List.mem_filter.mp hj).2)).2
        exact (Cslib.Logic.PL.CNF.eval_eq_true_iff x _).mp (hk2 ⟨i, j⟩ hjK) cl hclj

/-- Clause-count upper bound for `buildGlobalReqsCNF`: at most
`max 1 ((Gs.map dnfLeafCount).sum)`. -/
theorem buildGlobalReqsCNF_length_le {n : ℕ} {Gs : List (DNF n)}
    (hnonempty : ∀ G ∈ Gs, ∀ T ∈ G, 1 ≤ T.length)
    (Λ : Finset (Fin n)) (K_kill K_keep : Finset (GlobalTermIdx Gs)) :
    (buildGlobalReqsCNF Gs Λ K_kill K_keep).length ≤ max 1 ((Gs.map dnfLeafCount).sum) := by
  unfold buildGlobalReqsCNF
  by_cases hne : (K_kill ∩ K_keep).Nonempty
  · simp only [hne, ↓reduceIte, List.length_singleton, le_max_left]
  · simp only [hne, ↓reduceIte]
    refine le_trans ?_ (Nat.le_max_right 1 _)
    rw [List.length_flatMap]
    have hper_i : ∀ i : Fin Gs.length,
        (let Ki_kill := Finset.univ.filter fun j : Fin (Gs.get i).length =>
            (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_kill
         let Ki_keep := Finset.univ.filter fun j : Fin (Gs.get i).length =>
            (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_keep
         (((List.finRange (Gs.get i).length).filter (· ∈ Ki_kill)).map
            (fun j => killOutClause Λ ((Gs.get i).get j)) ++
          ((List.finRange (Gs.get i).length).filter (· ∈ Ki_keep)).flatMap
            (fun j => keepOutClauses Λ ((Gs.get i).get j))).length) ≤
          dnfLeafCount (Gs.get i) := by
      intro i
      dsimp only
      set Ki_kill := Finset.univ.filter fun j : Fin (Gs.get i).length =>
        (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_kill
      set Ki_keep := Finset.univ.filter fun j : Fin (Gs.get i).length =>
        (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_keep
      have hdisj_i : ¬(Ki_kill ∩ Ki_keep).Nonempty := by
        rintro ⟨j, hj⟩
        rcases Finset.mem_inter.mp hj with ⟨h1, h2⟩
        exact hne ⟨⟨i, j⟩, Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩
      have hb := buildReqsCNF_length_le (hnonempty (Gs.get i) (List.get_mem Gs i)) Λ Ki_kill Ki_keep
      rw [buildReqsCNF_of_not_inter_nonempty _ _ hdisj_i] at hb
      by_cases hG0 : dnfLeafCount (Gs.get i) = 0
      · have hemp_G : Gs.get i = [] := by
          cases hG : Gs.get i with
          | nil => rfl
          | cons T tl =>
            have hT1 := hnonempty (Gs.get i) (List.get_mem Gs i) T
              (by rw [hG]; exact List.mem_cons_self)
            rw [dnfLeafCount_eq_sum] at hG0
            rw [hG] at hG0
            simp only [List.map_cons, List.sum_cons] at hG0
            omega
        have hfr0 : List.finRange (Gs.get i).length = [] := by
          rw [List.finRange_eq_nil_iff, hemp_G]; rfl
        simp only [List.length_append, List.length_map, hfr0, List.filter_nil,
          List.flatMap_nil, List.length_nil]
        omega
      · have hmax : max 1 (dnfLeafCount (Gs.get i)) = dnfLeafCount (Gs.get i) :=
          max_eq_right (by omega)
        rwa [hmax] at hb
    have hmap_sum :
        ((List.finRange Gs.length).map fun i => dnfLeafCount (Gs.get i)).sum =
          (Gs.map dnfLeafCount).sum := by
      have hmap_eq : ((List.finRange Gs.length).map fun i => Gs.get i) = Gs := by
        apply List.ext_getElem (by simp)
        intro idx _ _; simp
      conv_rhs => rw [← hmap_eq, List.map_map]
      rfl
    rw [← hmap_sum]
    have hsum_le : ∀ L : List (Fin Gs.length),
        (L.map fun i =>
          (let Ki_kill := Finset.univ.filter fun j : Fin (Gs.get i).length =>
              (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_kill
           let Ki_keep := Finset.univ.filter fun j : Fin (Gs.get i).length =>
              (⟨i, j⟩ : GlobalTermIdx Gs) ∈ K_keep
           (((List.finRange (Gs.get i).length).filter (· ∈ Ki_kill)).map
              (fun j => killOutClause Λ ((Gs.get i).get j)) ++
            ((List.finRange (Gs.get i).length).filter (· ∈ Ki_keep)).flatMap
              (fun j => keepOutClauses Λ ((Gs.get i).get j))).length)).sum ≤
        (L.map fun i => dnfLeafCount (Gs.get i)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i tl ihl =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hper_i i) ihl
    exact hsum_le (List.finRange Gs.length)

/-- **Global Witness Tester CNF (Section 6.3)**:
tests whether `rds` is a valid global witness for `Gs` under `setStrRestr Λ x` (`Λ[x, *]`). -/
@[expose] def globalWitnessTesterCNF {n k : ℕ} (Gs : List (DNF n)) (Λ : Finset (Fin n))
    (rds : List (GlobalExecRound Gs k)) : CNF n :=
  match collectGlobalWitnessReqs Gs Λ rds (fun _ => none) with
  | none => [[]]
  | some (K_kill, K_keep) => buildGlobalReqsCNF Gs Λ K_kill K_keep

/-- Exact evaluation equivalence for `globalWitnessTesterCNF`. -/
theorem globalWitnessTesterCNF_eval_iff {n k : ℕ} {Gs : List (DNF n)}
    (hwidth : ∀ G ∈ Gs, G.WidthAtMost k)
    (hnodup : ∀ G ∈ Gs, ∀ T ∈ G, (T.map litVar).Nodup)
    (Λ : Finset (Fin n)) (rds : List (GlobalExecRound Gs k)) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (globalWitnessTesterCNF Gs Λ rds) = true ↔
      runGlobalWitnessAux Gs rds (setStrRestr Λ x) ≠ none := by
  unfold globalWitnessTesterCNF
  have hsp := collectGlobalWitnessReqs_spec hwidth hnodup Λ rds (fun _ => none)
    (fun _ h => absurd rfl h)
  rw [← mkHybridRestr_none Λ x]
  cases hcol : collectGlobalWitnessReqs Gs Λ rds (fun _ => none) with
  | none =>
    rw [hcol] at hsp
    have hfalse : Cslib.Logic.PL.CNF.eval x ([[]] : CNF n) = false := rfl
    rw [hfalse, hsp x]
    simp
  | some out =>
    rcases out with ⟨K_kill, K_keep⟩
    rw [hcol] at hsp
    rw [buildGlobalReqsCNF_eval_iff, hsp x]

/-- Clause count of `globalWitnessTesterCNF` is at most `max 1 ((Gs.map dnfLeafCount).sum)`. -/
theorem globalWitnessTesterCNF_length_le {n k : ℕ} {Gs : List (DNF n)}
    (hnonempty : ∀ G ∈ Gs, ∀ T ∈ G, 1 ≤ T.length)
    (Λ : Finset (Fin n)) (rds : List (GlobalExecRound Gs k)) :
    (globalWitnessTesterCNF Gs Λ rds).length ≤ max 1 ((Gs.map dnfLeafCount).sum) := by
  unfold globalWitnessTesterCNF
  cases collectGlobalWitnessReqs Gs Λ rds (fun _ => none) with
  | none => simp
  | some out => exact buildGlobalReqsCNF_length_le hnonempty Λ out.1 out.2

/-! ### Generating Sums and Self-Delimiting Global Witness Counting -/

/-- Elementary rational exponential bound `exp (1 / 3) ≤ 13 / 9`. -/
theorem exp_one_third_le_thirteen_ninths : Real.exp (1 / 3 : ℝ) ≤ 13 / 9 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : (5 / 6 : ℝ) ^ 2 ≤ Real.exp (-(1 / 3 : ℝ)) := by
    calc
      (5 / 6 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp ((2 : ℝ) * (-(1 / 6 : ℝ))) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (-(1 / 3 : ℝ)) := by ring_nf
  have h3 : (1 : ℝ) ≤ (13 / 9 : ℝ) * (5 / 6 : ℝ) ^ 2 := by norm_num
  have hexp_pos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (1 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) = 1 := by
    rw [Real.exp_neg]
    exact mul_inv_cancel₀ hexp_pos.ne'
  have h4 : Real.exp (1 / 3 : ℝ) * (5 / 6 : ℝ) ^ 2 ≤ 1 := by
    calc
      Real.exp (1 / 3 : ℝ) * (5 / 6 : ℝ) ^ 2
        ≤ Real.exp (1 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hexp_pos.le
      _ = 1 := hprod
  nlinarith

/-- Generating-function sum over `GlobalPWStep k` is at most `4 / 9`. -/
theorem globalPWStep_generating_sum_le {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ g : GlobalPWStep k, (1 / (12 * (k : ℝ))) ^ (g.1.1.val + 1)) ≤ 4 / 9 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  rw [Fintype.sum_sigma]
  have hfiber1 : ∀ step : PWStep k,
      (∑ _β : Fin (step.1.val + 1) → Bool, (1 / (12 * (k : ℝ))) ^ (step.1.val + 1)) =
        (1 / (6 * (k : ℝ))) ^ (step.1.val + 1) := by
    intro step
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    congr 1; ring
  simp_rw [hfiber1]
  rw [Fintype.sum_sigma]
  have hfiber2 : ∀ u : Fin k,
      (∑ _pair : ((Finset.univ : Finset (Fin k)).powersetCard (u.val + 1)) ×
          (Fin (u.val + 1) → Bool),
        (1 / (6 * (k : ℝ))) ^ (u.val + 1)) =
      (Nat.choose k (u.val + 1) : ℝ) * (1 / (3 * (k : ℝ))) ^ (u.val + 1) := by
    intro u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc, ← mul_pow]
    congr 2; ring
  simp_rw [hfiber2]
  set x : ℝ := 1 / (3 * (k : ℝ))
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
  have h1x_exp : (1 + x) ^ k ≤ Real.exp (1 / 3 : ℝ) := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hx_nn : 0 ≤ 1 + x := by dsimp only [x]; positivity
    calc
      (1 + x) ^ k ≤ (Real.exp x) ^ k := pow_le_pow_left₀ hx_nn h1 k
      _ = Real.exp ((k : ℝ) * x) := (Real.exp_nat_mul x k).symm
      _ = Real.exp (1 / 3 : ℝ) := by
          congr 1; dsimp only [x]; field_simp [hk_pos.ne']
  have hexp13 := exp_one_third_le_thirteen_ninths
  linarith

/-- Geometric sum bound `∑_{a < K} (4 / 9)^(a + 1) ≤ 4 / 5`. -/
theorem sum_four_ninths_pow_le (K : ℕ) :
    (∑ a : Fin K, (4 / 9 : ℝ) ^ (a.val + 1)) ≤ 4 / 5 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (4 / 9 : ℝ) ^ (a + 1)) K]
  have hexact : ∀ m : ℕ,
      (∑ a ∈ Finset.range m, (4 / 9 : ℝ) ^ (a + 1)) = 4 / 5 - (4 / 5) * (4 / 9 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, pow_succ]
      ring
  rw [hexact K]
  have hnn : 0 ≤ (4 / 5 : ℝ) * (4 / 9 : ℝ) ^ K := by positivity
  linarith

/-- Geometric sum bound `∑_{a < K} (4 / 5)^(a + 1) ≤ 4`. -/
theorem sum_four_fifths_pow_le (K : ℕ) :
    (∑ a : Fin K, (4 / 5 : ℝ) ^ (a.val + 1)) ≤ 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (4 / 5 : ℝ) ^ (a + 1)) K]
  have hexact : ∀ m : ℕ,
      (∑ a ∈ Finset.range m, (4 / 5 : ℝ) ^ (a + 1)) = 4 - 4 * (4 / 5 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, pow_succ]
      ring
  rw [hexact K]
  have hnn : 0 ≤ (4 : ℝ) * (4 / 5 : ℝ) ^ K := by positivity
  linarith

/-- Flat wire offset `∑_{j' < j} (G.get j').length` mapping `(j, u)` injectively into `Fin m`
whenever `dnfLeafCount G ≤ m`. -/
@[expose] def flatWireOffset {n : ℕ} (G : DNF n) (j_val : ℕ) : ℕ :=
  ((G.take j_val).map List.length).sum

/-- `flatWireOffset G j.val + u < dnfLeafCount G` when `u < (G.get j).length`. -/
theorem flatWireOffset_add_lt {n : ℕ} (G : DNF n) (j : Fin G.length) (u : ℕ)
    (hu : u < (G.get j).length) :
    flatWireOffset G j.val + u < dnfLeafCount G := by
  unfold flatWireOffset
  rw [dnfLeafCount_eq_sum]
  have hsplit : G = G.take j.val ++ (G.get j :: G.drop (j.val + 1)) := by
    conv_lhs => rw [← List.take_append_drop j.val G]
    congr 1
    exact List.drop_eq_getElem_cons j.isLt
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- Injectivity of `flatWireOffset G j.val + u` on pairs `(j, u)` with `u < (G.get j).length`. -/
theorem flatWireOffset_inj {n : ℕ} (G : DNF n)
    {j₁ j₂ : Fin G.length} {u₁ u₂ : ℕ}
    (hu₁ : u₁ < (G.get j₁).length) (hu₂ : u₂ < (G.get j₂).length)
    (heq : flatWireOffset G j₁.val + u₁ = flatWireOffset G j₂.val + u₂) :
    j₁ = j₂ ∧ u₁ = u₂ := by
  have hlt_imp : ∀ (a b : Fin G.length) (ua ub : ℕ),
      a < b → ua < (G.get a).length →
      flatWireOffset G a.val + ua < flatWireOffset G b.val + ub := by
    intro a b ua ub hab hua
    unfold flatWireOffset
    have htake : G.take b.val =
        G.take a.val ++ (G.get a :: (G.drop (a.val + 1)).take (b.val - (a.val + 1))) := by
      have h1 : b.val = a.val + ((b.val - (a.val + 1)) + 1) := by
        rw [Fin.lt_def] at hab; omega
      rw [h1, List.take_add, List.drop_eq_getElem_cons a.isLt, List.take_succ_cons]
      simp only [List.get_eq_getElem]
      congr 3
      omega
    rw [htake]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso; have := hlt_imp j₁ j₂ u₁ u₂ hlt hu₁; omega
  · exact ⟨rfl, by omega⟩
  · exfalso; have := hlt_imp j₂ j₁ u₂ u₁ hgt hu₂; omega

/-- Structural validity filter on `GlobalCompleteWitnessPool Gs R_max t k`. -/
@[expose] def validGlobalCompleteWitnesses {n : ℕ} (Gs : List (DNF n)) (R_max t k : ℕ) :
    Finset (GlobalCompleteWitnessPool Gs R_max t k) :=
  Finset.univ.filter fun W =>
    t ≤ globalPrewitnessSize W.1 ∧
    globalPrewitnessSize W.1 ≤ t + k - 1 ∧
    ∀ (c : Fin (W.1.1.val + 1)) (idx : Fin (((W.1.2 c).2).1.val + 1)),
      ∀ u ∈ (((W.1.2 c).2).2 idx).1.2.1.val,
        u.val < ((Gs.get (W.1.2 c).1).get (W.2 c idx)).length

/-- Any succeeding global execution of size in `[t, t + k - 1]` belongs to
`validGlobalCompleteWitnesses`. -/
theorem mem_validGlobalCompleteWitnesses_of_run {n R_max t k : ℕ} {Gs : List (DNF n)}
    {W : GlobalCompleteWitnessPool Gs R_max t k} {σ : Restriction n}
    (hlo : t ≤ globalPrewitnessSize W.1) (hhi : globalPrewitnessSize W.1 ≤ t + k - 1)
    (hrun : runGlobalWitnessAux Gs (mkGlobalExecRounds Gs W.1 W.2) σ ≠ none) :
    W ∈ validGlobalCompleteWitnesses Gs R_max t k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, hlo, hhi, ?_⟩
  have hrd_ub : ∀ (rds : List (GlobalExecRound Gs k)) (τ : Restriction n),
      runGlobalWitnessAux Gs rds τ ≠ none →
      ∀ rd ∈ rds,
        ∀ (idx : ℕ) (h1 : idx < (rd.2.2.map Sigma.fst).length) (h2 : idx < rd.2.1.length),
          ∀ u ∈ ((rd.2.2.map Sigma.fst)[idx]'h1).2.1.val,
            u.val < ((Gs.get rd.1).get (rd.2.1[idx]'h2)).length := by
    intro rds
    induction rds with
    | nil => intro _ _ rd hrd; cases hrd
    | cons rd₀ rest ih =>
      rcases rd₀ with ⟨i₀, js₀, gs₀⟩
      intro τ hr
      rw [runGlobalWitnessAux_cons] at hr
      cases hd : runDNFWitnessAux (Gs.get i₀) js₀ (gs₀.map Sigma.fst) τ with
      | none => rw [hd] at hr; exact absurd rfl hr
      | some o₀ =>
        rw [hd] at hr
        dsimp only at hr
        have htl_ne : runGlobalWitnessAux Gs rest
            (applyLitBits o₀.2 ((gs₀.map fun g => List.ofFn g.2).flatten) τ) ≠ none := by
          intro hn; rw [hn] at hr; exact hr rfl
        have hstep_ub : ∀ (ps : List (PWStep k)) (js : List (Fin (Gs.get i₀).length))
            (τ' : Restriction n),
            runDNFWitnessAux (Gs.get i₀) js ps τ' ≠ none →
            ∀ (idx : ℕ) (h1 : idx < ps.length) (h2 : idx < js.length),
              ∀ u ∈ (ps[idx]'h1).2.1.val,
                u.val < ((Gs.get i₀).get (js[idx]'h2)).length := by
          intro ps
          induction ps with
          | nil => intro _ _ _ idx h1; simp at h1
          | cons step ps_tl ihp =>
            intro js τ' hr' idx h1 h2 u hu
            cases js with
            | nil => exact absurd rfl hr'
            | cons j js_tl =>
              rw [runDNFWitnessAux_cons_cons] at hr'
              split_ifs at hr' with hc
              swap
              · exact absurd rfl hr'
              have htl' : runDNFWitnessAux (Gs.get i₀) js_tl ps_tl
                  (applyLitBits (termFreeLits τ' ((Gs.get i₀).get j)) (List.ofFn step.2.2) τ') ≠
                    none := by
                intro hn; rw [hn] at hr'; exact hr' rfl
              cases idx with
              | zero =>
                simp only [List.getElem_cons_zero] at hu ⊢
                rw [← hc.2.1] at hu
                exact (Finset.mem_filter.mp hu).2.1
              | succ idx' =>
                simp only [List.length_cons] at h1 h2
                exact ihp js_tl _ htl' idx' (by omega) (by omega) u hu
        intro rd hrd
        rcases List.mem_cons.mp hrd with rfl | hmem
        · exact hstep_ub (gs₀.map Sigma.fst) js₀ τ (by rw [hd]; simp)
        · exact ih _ htl_ne rd hmem
  intro c idx u hu
  let gs_c := List.ofFn (W.1.2 c).2.2
  let js_c := List.ofFn (W.2 c)
  let rd_c : GlobalExecRound Gs k := ⟨(W.1.2 c).1, js_c, gs_c⟩
  have hrd_mem : rd_c ∈ mkGlobalExecRounds Gs W.1 W.2 := by
    rw [mkGlobalExecRounds_eq_ofFn]
    rw [List.mem_ofFn]
    exact ⟨c, rfl⟩
  let ps_c := gs_c.map Sigma.fst
  have h1 : idx.val < ps_c.length := by
    rw [List.length_map, List.length_ofFn]
    exact idx.isLt
  have h2 : idx.val < js_c.length := by
    rw [List.length_ofFn]
    exact idx.isLt
  have hu' : u ∈ (ps_c[idx.val]'h1).2.1.val := by
    rw [List.getElem_map, List.getElem_ofFn]
    exact hu
  have hres := hrd_ub _ σ hrun rd_c hrd_mem idx.val h1 h2 u hu'
  dsimp only [rd_c, js_c] at hres
  rwa [List.getElem_ofFn] at hres

/-- Encode one global inner step `(j, g)` on `G : DNF n` (`dnfLeafCount G ≤ m`) as a self-delimiting
nonempty list in `Fin m × Bool × Bool × Fin 3`, where tag `0` = interior wire, tag `1` = end of
non-final inner step, tag `2` = end of outer round (`isLastStep = true`). -/
@[expose] def encodeGlobalStep {n k : ℕ} (G : DNF n) (m : ℕ) (hleaf : dnfLeafCount G ≤ m)
    (j : Fin G.length) (g : GlobalPWStep k) (isLastStep : Bool)
    (hub : ∀ u ∈ g.1.2.1.val, u.val < (G.get j).length) :
    List (Fin m × Bool × Bool × Fin 3) :=
  let s := g.1.1.val + 1
  let B_list := (List.finRange k).filter (· ∈ g.1.2.1.val)
  have hB_len : B_list.length = s := by
    have hnd : B_list.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
    have htf : B_list.toFinset = g.1.2.1.val := by ext u; simp [B_list]
    rw [← List.toFinset_card_of_nodup hnd, htf]
    exact (Finset.mem_powersetCard.mp g.1.2.1.2).2
  List.ofFn fun idx : Fin s =>
    have hidx_B : idx.val < B_list.length := by rw [hB_len]; exact idx.isLt
    let u := B_list[idx.val]'hidx_B
    have hu_mem : u ∈ g.1.2.1.val := by
      have hm : u ∈ B_list := List.getElem_mem hidx_B
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have hflat_lt : flatWireOffset G j.val + u.val < m :=
      lt_of_lt_of_le (flatWireOffset_add_lt G j u.val (hub u hu_mem)) hleaf
    let tag : Fin 3 :=
      if idx.val + 1 = s then (if isLastStep then 2 else 1) else 0
    (⟨flatWireOffset G j.val + u.val, hflat_lt⟩, g.1.2.2 idx, g.2 idx, tag)

/-- Delimiter properties of `encodeGlobalStep`. -/
theorem encodeGlobalStep_props {n k : ℕ} (G : DNF n) (m : ℕ) (hleaf : dnfLeafCount G ≤ m)
    (j : Fin G.length) (g : GlobalPWStep k) (isLastStep : Bool)
    (hub : ∀ u ∈ g.1.2.1.val, u.val < (G.get j).length) :
    let enc := encodeGlobalStep G m hleaf j g isLastStep hub
    enc.length = g.1.1.val + 1 ∧
    enc ≠ [] ∧
    (∀ x ∈ enc.dropLast, decide (x.2.2.2 ≠ 0) = false) ∧
    (∀ hne : enc ≠ [], decide ((enc.getLast hne).2.2.2 ≠ 0) = true) ∧
    (∀ x ∈ enc.dropLast, decide (x.2.2.2 = 2) = false) ∧
    (∀ hne : enc ≠ [], decide ((enc.getLast hne).2.2.2 = 2) = isLastStep) := by
  intro enc
  have hlen : enc.length = g.1.1.val + 1 := by simp [enc, encodeGlobalStep]
  have hne : enc ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨hlen, hne, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨idx, hidx, rfl⟩
    rw [List.length_dropLast, hlen] at hidx
    rw [List.getElem_dropLast]
    have hget : enc[idx]'(by omega) = (encodeGlobalStep G m hleaf j g isLastStep hub)[idx]'(by
        simp only [encodeGlobalStep, List.length_ofFn]; omega) := rfl
    rw [hget]
    unfold encodeGlobalStep
    simp only [List.getElem_ofFn]
    have hnot : ¬(idx + 1 = g.1.1.val + 1) := by omega
    simp only [hnot, ↓reduceIte]
    decide
  · intro hne'
    have hlast_eq : enc.getLast hne' =
        (encodeGlobalStep G m hleaf j g isLastStep hub)[g.1.1.val]'(by
          simp [encodeGlobalStep]) := by
      rw [List.getLast_eq_getElem]
      dsimp only [enc]
      congr 1
      rw [hlen, Nat.add_sub_cancel]
    rw [hlast_eq]
    unfold encodeGlobalStep
    simp only [List.getElem_ofFn, ↓reduceIte]
    cases isLastStep <;> decide
  · intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨idx, hidx, rfl⟩
    rw [List.length_dropLast, hlen] at hidx
    rw [List.getElem_dropLast]
    have hget : enc[idx]'(by omega) = (encodeGlobalStep G m hleaf j g isLastStep hub)[idx]'(by
        simp only [encodeGlobalStep, List.length_ofFn]; omega) := rfl
    rw [hget]
    unfold encodeGlobalStep
    simp only [List.getElem_ofFn]
    have hnot : ¬(idx + 1 = g.1.1.val + 1) := by omega
    simp only [hnot, ↓reduceIte]
    decide
  · intro hne'
    have hlast_eq : enc.getLast hne' =
        (encodeGlobalStep G m hleaf j g isLastStep hub)[g.1.1.val]'(by
          simp [encodeGlobalStep]) := by
      rw [List.getLast_eq_getElem]
      dsimp only [enc]
      congr 1
      rw [hlen, Nat.add_sub_cancel]
    rw [hlast_eq]
    unfold encodeGlobalStep
    simp only [List.getElem_ofFn, ↓reduceIte]
    cases isLastStep <;> decide

/-- Injectivity of `encodeGlobalStep`. -/
theorem encodeGlobalStep_inj {n k : ℕ} (G : DNF n) (m : ℕ) (hleaf : dnfLeafCount G ≤ m)
    {j₁ j₂ : Fin G.length} {g₁ g₂ : GlobalPWStep k} {last₁ last₂ : Bool}
    (hub₁ : ∀ u ∈ g₁.1.2.1.val, u.val < (G.get j₁).length)
    (hub₂ : ∀ u ∈ g₂.1.2.1.val, u.val < (G.get j₂).length)
    (heq : encodeGlobalStep G m hleaf j₁ g₁ last₁ hub₁ =
           encodeGlobalStep G m hleaf j₂ g₂ last₂ hub₂) :
    j₁ = j₂ ∧ g₁ = g₂ ∧ last₁ = last₂ := by
  obtain ⟨hlen1, hne1, _, _, _, hlast1⟩ := encodeGlobalStep_props G m hleaf j₁ g₁ last₁ hub₁
  obtain ⟨hlen2, hne2, _, _, _, hlast2⟩ := encodeGlobalStep_props G m hleaf j₂ g₂ last₂ hub₂
  have hlen_eq := congrArg List.length heq
  have hlast_eq : last₁ = last₂ := by
    rw [← hlast1 hne1, ← hlast2 hne2]
    have hgl := congrArg List.getLast? heq
    rw [List.getLast?_eq_getLast_of_ne_nil hne1,
        List.getLast?_eq_getLast_of_ne_nil hne2, Option.some.injEq] at hgl
    exact congrArg (fun x => decide (x.2.2.2 = 2)) hgl
  rcases g₁ with ⟨⟨u₁, B₁, α₁⟩, β₁⟩
  rcases g₂ with ⟨⟨u₂, B₂, α₂⟩, β₂⟩
  dsimp only at hlen1 hlen2
  have hu_eq : u₁ = u₂ := Fin.ext (by omega)
  subst hu_eq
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
  have h0 := congrArg (fun L => L[0]?) heq
  simp only [encodeGlobalStep, List.getElem?_ofFn, Nat.zero_lt_succ, ↓reduceDIte,
    Option.some.injEq, Prod.mk.injEq] at h0
  have hflat0 := congrArg Fin.val h0.1
  dsimp only at hflat0
  have hB1_pos : 0 < B1_list.length := by omega
  have hB2_pos : 0 < B2_list.length := by omega
  have hu0_1 : B1_list[0]'hB1_pos ∈ B₁.val :=
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hB1_pos)).2
  have hu0_2 : B2_list[0]'hB2_pos ∈ B₂.val :=
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hB2_pos)).2
  obtain ⟨hj, _⟩ := flatWireOffset_inj G (hub₁ _ hu0_1) (hub₂ _ hu0_2) hflat0
  subst hj
  have hvals_eq : B1_list.map Fin.val = B2_list.map Fin.val := by
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hB1_len, hB2_len])
    intro idx hi1 _
    have hidx : idx < u₁.val + 1 := by rw [List.length_map, hB1_len] at hi1; exact hi1
    have hi_B1 : idx < B1_list.length := by omega
    have hi_B2 : idx < B2_list.length := by omega
    have hget := congrArg (fun L => L[idx]?) heq
    simp only [encodeGlobalStep, List.getElem?_ofFn, hidx, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq] at hget
    have hf := congrArg Fin.val hget.1
    dsimp only at hf
    have hm1 : B1_list[idx]'hi_B1 ∈ B₁.val :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi_B1)).2
    have hm2 : B2_list[idx]'hi_B2 ∈ B₂.val :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi_B2)).2
    rw [List.getElem_map, List.getElem_map]
    exact (flatWireOffset_inj G (hub₁ _ hm1) (hub₂ _ hm2) hf).2
  have hB_eq : B₁ = B₂ := by
    apply Subtype.ext; ext v
    have hlist_eq := List.map_injective_iff.mpr Fin.val_injective hvals_eq
    have hm : v ∈ B1_list ↔ v ∈ B2_list := by rw [hlist_eq]
    simpa [B1_list, B2_list] using hm
  subst hB_eq
  have hα_eq : α₁ = α₂ := by
    funext idx
    have hget := congrArg (fun L => L[idx.val]?) heq
    simp only [encodeGlobalStep, List.getElem?_ofFn, idx.isLt, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq] at hget
    exact hget.2.1
  have hβ_eq : β₁ = β₂ := by
    funext idx
    have hget := congrArg (fun L => L[idx.val]?) heq
    simp only [encodeGlobalStep, List.getElem?_ofFn, idx.isLt, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq] at hget
    exact hget.2.2.1
  subst hα_eq; subst hβ_eq; subst hlast_eq
  exact ⟨rfl, rfl, rfl⟩

/-- Encode one outer round of `s_cnt` inner steps into `Fin m × Bool × Bool × Fin 3`. -/
@[expose] def encodeGlobalRound {n k : ℕ} (G : DNF n) (m : ℕ) (hG : dnfLeafCount G ≤ m) :
    (s_cnt : ℕ) → (js : Fin s_cnt → Fin G.length) → (gs : Fin s_cnt → GlobalPWStep k) →
      (∀ idx : Fin s_cnt, ∀ u ∈ (gs idx).1.2.1.val, u.val < (G.get (js idx)).length) →
      List (Fin m × Bool × Bool × Fin 3)
  | 0, _, _, _ => []
  | s' + 1, js, gs, hub =>
    encodeGlobalStep G m hG (js 0) (gs 0) (decide (s' = 0)) (hub 0) ++
      encodeGlobalRound G m hG s' (fun idx => js idx.succ) (fun idx => gs idx.succ)
        (fun idx => hub idx.succ)

/-- Concatenate `R` outer global rounds into a single self-delimiting wire trace. -/
@[expose] def encodeAllGlobalRounds {n t k : ℕ} (Gs : List (DNF n)) (m : ℕ)
    (hleaf : ∀ G ∈ Gs, dnfLeafCount G ≤ m) :
    (R : ℕ) → (is_fn : Fin R → Fin Gs.length) →
      (rss : Fin R → GlobalRoundStepsPool t k) →
      (jss : ∀ c : Fin R, Fin ((rss c).1.val + 1) → Fin (Gs.get (is_fn c)).length) →
      (∀ (c : Fin R) (idx : Fin ((rss c).1.val + 1)),
        ∀ u ∈ ((rss c).2 idx).1.2.1.val,
          u.val < ((Gs.get (is_fn c)).get (jss c idx)).length) →
      List (Fin m × Bool × Bool × Fin 3)
  | 0, _, _, _, _ => []
  | R' + 1, is_fn, rss, jss, hub =>
    encodeGlobalRound (Gs.get (is_fn 0)) m (hleaf _ (List.get_mem Gs (is_fn 0)))
      ((rss 0).1.val + 1) (jss 0) (rss 0).2 (hub 0) ++
    encodeAllGlobalRounds Gs m hleaf R'
      (fun c => is_fn c.succ) (fun c => rss c.succ) (fun c => jss c.succ)
      (fun c => hub c.succ)

/-- Cardinality bound
`#(validGlobalCompleteWitnesses Gs R_max t k) ≤ m ^ R_max * (24 * m) ^ (t + k)`
whenever `Gs.length ≤ m` and `∀ G ∈ Gs, dnfLeafCount G ≤ m` (`1 ≤ Gs.length`, `1 ≤ m`, `1 ≤ k`). -/
theorem card_validGlobalCompleteWitnesses_le {n : ℕ} (Gs : List (DNF n)) {m R_max t k : ℕ}
    (hGs_pos : 1 ≤ Gs.length) (hm1 : 1 ≤ m) (hk1 : 1 ≤ k)
    (hGs_len : Gs.length ≤ m) (hleaf : ∀ G ∈ Gs, dnfLeafCount G ≤ m) :
    (validGlobalCompleteWitnesses Gs R_max t k).card ≤ m ^ R_max * (24 * m) ^ (t + k) := by
  let WireSym := Fin m × Bool × Bool × Fin 3
  have hencRound_spec : ∀ (G : DNF n) (hG : dnfLeafCount G ≤ m) (s_cnt : ℕ)
      (js : Fin s_cnt → Fin G.length) (gs : Fin s_cnt → GlobalPWStep k)
      (hub : ∀ idx : Fin s_cnt, ∀ u ∈ (gs idx).1.2.1.val, u.val < (G.get (js idx)).length),
      (encodeGlobalRound G m hG s_cnt js gs hub).length =
        ((List.ofFn gs).map fun g => g.1.1.val + 1).sum ∧
      (1 ≤ s_cnt →
        encodeGlobalRound G m hG s_cnt js gs hub ≠ [] ∧
        (∀ x ∈ (encodeGlobalRound G m hG s_cnt js gs hub).dropLast,
          decide (x.2.2.2 = 2) = false) ∧
        ∀ hne : encodeGlobalRound G m hG s_cnt js gs hub ≠ [],
          decide (((encodeGlobalRound G m hG s_cnt js gs hub).getLast hne).2.2.2 = 2) = true) := by
    intro G hG s_cnt
    induction s_cnt with
    | zero => intro _ _ _; simp [encodeGlobalRound]
    | succ s' ihs =>
      intro js gs hub
      dsimp only [encodeGlobalRound]
      obtain ⟨hl0, hne0, _, _, hdl2_0, hlast2_0⟩ :=
        encodeGlobalStep_props G m hG (js 0) (gs 0) (decide (s' = 0)) (hub 0)
      obtain ⟨hl_tl, htag_tl⟩ :=
        ihs (fun idx => js idx.succ) (fun idx => gs idx.succ) (fun idx => hub idx.succ)
      refine ⟨?_, fun _ => ?_⟩
      · rw [List.length_append, hl0, hl_tl, List.ofFn_succ, List.map_cons, List.sum_cons]
      · cases s' with
        | zero =>
          dsimp only [encodeGlobalRound]
          simp only [List.append_nil, decide_true] at hdl2_0 hlast2_0 ⊢
          exact ⟨hne0, hdl2_0, fun hne' => hlast2_0 hne'⟩
        | succ s'' =>
          obtain ⟨hne_tl, hdl_tl, hlast_tl⟩ := htag_tl (by omega)
          have hne_app : encodeGlobalStep G m hG (js 0) (gs 0) (decide (s'' + 1 = 0)) (hub 0) ++
              encodeGlobalRound G m hG (s'' + 1)
                (fun idx => js idx.succ) (fun idx => gs idx.succ) (fun idx => hub idx.succ) ≠ [] :=
            List.append_ne_nil_of_left_ne_nil hne0 _
          refine ⟨hne_app, ?_, fun hne' => ?_⟩
          · rw [List.dropLast_append_of_ne_nil hne_tl]
            intro x hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · rw [← List.dropLast_concat_getLast hne0] at hx1
              rcases List.mem_append.mp hx1 with hxd | hxl
              · exact hdl2_0 x hxd
              · simp only [List.mem_singleton] at hxl
                subst hxl
                simpa using hlast2_0 hne0
            · exact hdl_tl x hx2
          · have hgl_eq :
                (encodeGlobalStep G m hG (js 0) (gs 0) (decide (s'' + 1 = 0)) (hub 0) ++
                  encodeGlobalRound G m hG (s'' + 1)
                    (fun idx => js idx.succ) (fun idx => gs idx.succ)
                    (fun idx => hub idx.succ)).getLast hne' =
                (encodeGlobalRound G m hG (s'' + 1)
                  (fun idx => js idx.succ) (fun idx => gs idx.succ)
                  (fun idx => hub idx.succ)).getLast hne_tl :=
              List.getLast_append_of_ne_nil _ hne_tl
            simpa only [hgl_eq] using hlast_tl hne_tl
  have hencRound_inj : ∀ (G : DNF n) (hG : dnfLeafCount G ≤ m) (s₁ s₂ : ℕ)
      (js₁ : Fin s₁ → Fin G.length) (gs₁ : Fin s₁ → GlobalPWStep k)
      (hub₁ : ∀ idx : Fin s₁, ∀ u ∈ (gs₁ idx).1.2.1.val, u.val < (G.get (js₁ idx)).length)
      (js₂ : Fin s₂ → Fin G.length) (gs₂ : Fin s₂ → GlobalPWStep k)
      (hub₂ : ∀ idx : Fin s₂, ∀ u ∈ (gs₂ idx).1.2.1.val, u.val < (G.get (js₂ idx)).length),
      encodeGlobalRound G m hG s₁ js₁ gs₁ hub₁ = encodeGlobalRound G m hG s₂ js₂ gs₂ hub₂ →
      s₁ = s₂ ∧ HEq js₁ js₂ ∧ HEq gs₁ gs₂ := by
    intro G hG s₁
    induction s₁ with
    | zero =>
      intro s₂ js₁ gs₁ _ js₂ gs₂ hub₂ heq
      cases s₂ with
      | zero =>
        exact ⟨rfl, heq_of_eq (funext fun c => Fin.elim0 c),
          heq_of_eq (funext fun c => Fin.elim0 c)⟩
      | succ s₂' =>
        exfalso
        have hlen := congrArg List.length heq
        rw [(hencRound_spec G hG 0 _ _ _).1, (hencRound_spec G hG (s₂' + 1) _ _ _).1] at hlen
        simp only [List.ofFn_zero, List.ofFn_succ, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons] at hlen
        omega
    | succ s₁' ihs =>
      intro s₂ js₁ gs₁ hub₁ js₂ gs₂ hub₂ heq
      cases s₂ with
      | zero =>
        exfalso
        have hlen := congrArg List.length heq
        rw [(hencRound_spec G hG (s₁' + 1) _ _ _).1, (hencRound_spec G hG 0 _ _ _).1] at hlen
        simp only [List.ofFn_zero, List.ofFn_succ, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons] at hlen
        omega
      | succ s₂' =>
        dsimp only [encodeGlobalRound] at heq
        obtain ⟨_, hne₁, hdl₁, hl₁, _, _⟩ :=
          encodeGlobalStep_props G m hG (js₁ 0) (gs₁ 0) (decide (s₁' = 0)) (hub₁ 0)
        obtain ⟨_, hne₂, hdl₂, hl₂, _, _⟩ :=
          encodeGlobalStep_props G m hG (js₂ 0) (gs₂ 0) (decide (s₂' = 0)) (hub₂ 0)
        obtain ⟨hhead, htail⟩ :=
          self_delimiting_append_inj (fun x : WireSym => decide (x.2.2.2 ≠ 0))
            _ _ _ _ hne₁ hne₂ hdl₁ (hl₁ hne₁) hdl₂ (hl₂ hne₂) heq
        obtain ⟨hj0, hg0, _⟩ := encodeGlobalStep_inj G m hG (hub₁ 0) (hub₂ 0) hhead
        obtain ⟨hs_eq, hjs_tl, hgs_tl⟩ := ihs s₂'
          (fun c => js₁ c.succ) (fun c => gs₁ c.succ) (fun c => hub₁ c.succ)
          (fun c => js₂ c.succ) (fun c => gs₂ c.succ) (fun c => hub₂ c.succ) htail
        subst hs_eq
        have hjs_tl' : (fun c : Fin s₁' => js₁ c.succ) = (fun c => js₂ c.succ) := eq_of_heq hjs_tl
        have hgs_tl' : (fun c : Fin s₁' => gs₁ c.succ) = (fun c => gs₂ c.succ) := eq_of_heq hgs_tl
        refine ⟨rfl, heq_of_eq (funext fun c => Fin.cases hj0 (congrFun hjs_tl') c),
          heq_of_eq (funext fun c => Fin.cases hg0 (congrFun hgs_tl') c)⟩
  have hencAll_len : ∀ (R : ℕ) (is_fn : Fin R → Fin Gs.length)
      (rss : Fin R → GlobalRoundStepsPool t k)
      (jss : ∀ c : Fin R, Fin ((rss c).1.val + 1) → Fin (Gs.get (is_fn c)).length)
      (hub : ∀ (c : Fin R) (idx : Fin ((rss c).1.val + 1)),
        ∀ u ∈ ((rss c).2 idx).1.2.1.val,
          u.val < ((Gs.get (is_fn c)).get (jss c idx)).length),
      (encodeAllGlobalRounds Gs m hleaf R is_fn rss jss hub).length =
        ((List.ofFn rss).map fun rs =>
          ((globalRoundStepsList rs).map fun g => g.1.1.val + 1).sum).sum := by
    intro R
    induction R with
    | zero => intro _ _ _ _; simp [encodeAllGlobalRounds]
    | succ R' ihR =>
      intro is_fn rss jss hub
      dsimp only [encodeAllGlobalRounds]
      rw [List.length_append,
        (hencRound_spec (Gs.get (is_fn 0)) _ ((rss 0).1.val + 1) (jss 0) (rss 0).2 (hub 0)).1,
        ihR (fun c => is_fn c.succ) (fun c => rss c.succ) (fun c => jss c.succ)
          (fun c => hub c.succ)]
      conv_rhs =>
        rw [List.ofFn_succ, List.map_cons, List.sum_cons, globalRoundStepsList_eq_ofFn]
  have hencAll_inj : ∀ (R₁ R₂ : ℕ)
      (is₁ : Fin R₁ → Fin Gs.length) (rss₁ : Fin R₁ → GlobalRoundStepsPool t k)
      (jss₁ : ∀ c : Fin R₁, Fin ((rss₁ c).1.val + 1) → Fin (Gs.get (is₁ c)).length)
      (hub₁ : ∀ (c : Fin R₁) (idx : Fin ((rss₁ c).1.val + 1)),
        ∀ u ∈ ((rss₁ c).2 idx).1.2.1.val, u.val < ((Gs.get (is₁ c)).get (jss₁ c idx)).length)
      (is₂ : Fin R₂ → Fin Gs.length) (rss₂ : Fin R₂ → GlobalRoundStepsPool t k)
      (jss₂ : ∀ c : Fin R₂, Fin ((rss₂ c).1.val + 1) → Fin (Gs.get (is₂ c)).length)
      (hub₂ : ∀ (c : Fin R₂) (idx : Fin ((rss₂ c).1.val + 1)),
        ∀ u ∈ ((rss₂ c).2 idx).1.2.1.val, u.val < ((Gs.get (is₂ c)).get (jss₂ c idx)).length),
      (∀ c₁ : Fin R₁, ∀ c₂ : Fin R₂, c₁.val = c₂.val → is₁ c₁ = is₂ c₂) →
      encodeAllGlobalRounds Gs m hleaf R₁ is₁ rss₁ jss₁ hub₁ =
        encodeAllGlobalRounds Gs m hleaf R₂ is₂ rss₂ jss₂ hub₂ →
      R₁ = R₂ ∧ HEq rss₁ rss₂ ∧ HEq jss₁ jss₂ := by
    intro R₁
    induction R₁ with
    | zero =>
      intro R₂ is₁ rss₁ jss₁ _ is₂ rss₂ jss₂ hub₂ _ heq
      cases R₂ with
      | zero =>
        have his0 : is₁ = is₂ := funext fun c => Fin.elim0 c
        subst his0
        have hrss0 : rss₁ = rss₂ := funext fun c => Fin.elim0 c
        subst hrss0
        exact ⟨rfl, HEq.rfl, heq_of_eq (funext fun c => Fin.elim0 c)⟩
      | succ R₂' =>
        exfalso
        have hlen := congrArg List.length heq
        rw [hencAll_len, hencAll_len] at hlen
        simp only [List.ofFn_zero, List.ofFn_succ, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons] at hlen
        have h0_pos : 1 ≤ (((globalRoundStepsList (rss₂ 0)).map fun g => g.1.1.val + 1).sum) := by
          rw [globalRoundStepsList_eq_ofFn, List.ofFn_succ, List.map_cons, List.sum_cons]
          omega
        omega
    | succ R₁' ihR =>
      intro R₂ is₁ rss₁ jss₁ hub₁ is₂ rss₂ jss₂ hub₂ his_eq heq
      cases R₂ with
      | zero =>
        exfalso
        have hlen := congrArg List.length heq
        rw [hencAll_len, hencAll_len] at hlen
        simp only [List.ofFn_zero, List.ofFn_succ, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons] at hlen
        have h0_pos : 1 ≤ (((globalRoundStepsList (rss₁ 0)).map fun g => g.1.1.val + 1).sum) := by
          rw [globalRoundStepsList_eq_ofFn, List.ofFn_succ, List.map_cons, List.sum_cons]
          omega
        omega
      | succ R₂' =>
        dsimp only [encodeAllGlobalRounds] at heq
        obtain ⟨_, htag₁⟩ := hencRound_spec (Gs.get (is₁ 0)) _ ((rss₁ 0).1.val + 1)
          (jss₁ 0) (rss₁ 0).2 (hub₁ 0)
        obtain ⟨_, htag₂⟩ := hencRound_spec (Gs.get (is₂ 0)) _ ((rss₂ 0).1.val + 1)
          (jss₂ 0) (rss₂ 0).2 (hub₂ 0)
        obtain ⟨hne₁, hdl₁, hl₁⟩ := htag₁ (by omega)
        obtain ⟨hne₂, hdl₂, hl₂⟩ := htag₂ (by omega)
        obtain ⟨hhead, htail⟩ :=
          self_delimiting_append_inj (fun x : WireSym => decide (x.2.2.2 = 2))
            _ _ _ _ hne₁ hne₂ hdl₁ (hl₁ hne₁) hdl₂ (hl₂ hne₂) heq
        obtain ⟨hR'_eq, hrss_tl, hjss_tl⟩ := ihR R₂'
          (fun c => is₁ c.succ) (fun c => rss₁ c.succ) (fun c => jss₁ c.succ) (fun c => hub₁ c.succ)
          (fun c => is₂ c.succ) (fun c => rss₂ c.succ) (fun c => jss₂ c.succ) (fun c => hub₂ c.succ)
          (fun c₁ c₂ hc => his_eq c₁.succ c₂.succ (congrArg Nat.succ hc)) htail
        subst hR'_eq
        have his_all : is₁ = is₂ := funext fun c => his_eq c c rfl
        subst his_all
        obtain ⟨hs0_eq, hjs0_heq, hgs0_heq⟩ :=
          hencRound_inj (Gs.get (is₁ 0)) _ ((rss₁ 0).1.val + 1) ((rss₂ 0).1.val + 1)
            (jss₁ 0) (rss₁ 0).2 (hub₁ 0) (jss₂ 0) (rss₂ 0).2 (hub₂ 0) hhead
        have hr0_eq : rss₁ 0 = rss₂ 0 := by
          rcases h1 : rss₁ 0 with ⟨r0_1, gs0_1⟩
          rcases h2 : rss₂ 0 with ⟨r0_2, gs0_2⟩
          rw [h1] at hs0_eq hgs0_heq
          rw [h2] at hs0_eq hgs0_heq
          dsimp only at hs0_eq hgs0_heq
          have hr0 : r0_1 = r0_2 := Fin.ext (Nat.succ.inj hs0_eq)
          subst hr0
          exact congrArg (Sigma.mk r0_1) (eq_of_heq hgs0_heq)
        have hrss_tl' : (fun c : Fin R₁' => rss₁ c.succ) = (fun c => rss₂ c.succ) :=
          eq_of_heq hrss_tl
        have hrss_all : rss₁ = rss₂ := funext fun c => Fin.cases hr0_eq (congrFun hrss_tl') c
        subst hrss_all
        have hj0_eq : jss₁ 0 = jss₂ 0 := eq_of_heq hjs0_heq
        have hjss_tl' : (fun c : Fin R₁' => jss₁ c.succ) = (fun c : Fin R₁' => jss₂ c.succ) :=
          eq_of_heq hjss_tl
        refine ⟨rfl, HEq.rfl, heq_of_eq (funext fun c => Fin.cases hj0_eq (congrFun hjss_tl') c)⟩
  let TracePool := (Fin R_max → Fin Gs.length) ×
    (Sigma fun δ : Fin k => Fin (t + δ.val) → WireSym)
  let i0_def : Fin Gs.length := ⟨0, by omega⟩
  let toTrace (W : {W // W ∈ validGlobalCompleteWitnesses Gs R_max t k}) : TracePool :=
    let hm := (Finset.mem_filter.mp W.2).2
    let P := W.1.1
    let R := P.1.val + 1
    let is_pad : Fin R_max → Fin Gs.length := fun c =>
      if hc : c.val < R then (P.2 ⟨c.val, hc⟩).1 else i0_def
    let L := encodeAllGlobalRounds Gs m hleaf R (fun c => (P.2 c).1) (fun c => (P.2 c).2)
      W.1.2 hm.2.2
    have hL_len : L.length = globalPrewitnessSize P := by
      dsimp only [L]
      rw [hencAll_len, globalPrewitnessSize_eq_sum]
      rw [List.map_ofFn, List.map_ofFn]
      rfl
    let δ_val := globalPrewitnessSize P - t
    have hδ_lt : δ_val < k := by
      dsimp only [δ_val, P]
      have hlo_P := hm.1
      have hhi_P := hm.2.1
      have _ := hk1
      omega
    (is_pad, ⟨⟨δ_val, hδ_lt⟩, fun idx =>
      L[idx.val]'(by
        rw [hL_len]
        dsimp only [δ_val, P]
        have hlo_P := hm.1
        have hlt := idx.isLt
        dsimp only [δ_val, P] at hlt
        omega)⟩)
  have htoTrace_inj : Function.Injective toTrace := by
    rintro ⟨⟨⟨R₁_idx, rds₁⟩, jss₁⟩, hW₁⟩ ⟨⟨⟨R₂_idx, rds₂⟩, jss₂⟩, hW₂⟩ heq
    have hm₁ := (Finset.mem_filter.mp hW₁).2
    have hm₂ := (Finset.mem_filter.mp hW₂).2
    dsimp only at hm₁ hm₂
    have his_pad_eq : (toTrace ⟨⟨⟨R₁_idx, rds₁⟩, jss₁⟩, hW₁⟩).1 =
        (toTrace ⟨⟨⟨R₂_idx, rds₂⟩, jss₂⟩, hW₂⟩).1 := congrArg Prod.fst heq
    have hδ_eq : globalPrewitnessSize ⟨R₁_idx, rds₁⟩ - t =
        globalPrewitnessSize ⟨R₂_idx, rds₂⟩ - t :=
      congrArg (fun x : TracePool => x.2.1.val) heq
    have hsize_eq : globalPrewitnessSize ⟨R₁_idx, rds₁⟩ =
        globalPrewitnessSize ⟨R₂_idx, rds₂⟩ := by
      have := hm₁.1; have := hm₂.1; omega
    let L₁ := encodeAllGlobalRounds Gs m hleaf (R₁_idx.val + 1)
      (fun c => (rds₁ c).1) (fun c => (rds₁ c).2) jss₁ hm₁.2.2
    let L₂ := encodeAllGlobalRounds Gs m hleaf (R₂_idx.val + 1)
      (fun c => (rds₂ c).1) (fun c => (rds₂ c).2) jss₂ hm₂.2.2
    have hL1_len : L₁.length = globalPrewitnessSize ⟨R₁_idx, rds₁⟩ := by
      dsimp only [L₁]; rw [hencAll_len, globalPrewitnessSize_eq_sum]
      rw [List.map_ofFn, List.map_ofFn]; rfl
    have hL2_len : L₂.length = globalPrewitnessSize ⟨R₂_idx, rds₂⟩ := by
      dsimp only [L₂]; rw [hencAll_len, globalPrewitnessSize_eq_sum]
      rw [List.map_ofFn, List.map_ofFn]; rfl
    have hL_eq : L₁ = L₂ := by
      apply List.ext_getElem (by rw [hL1_len, hL2_len, hsize_eq])
      intro idx hi1 _
      have hlt1 : idx < t + (globalPrewitnessSize ⟨R₁_idx, rds₁⟩ - t) := by
        rw [hL1_len] at hi1; have := hm₁.1; omega
      have hlt2 : idx < t + (globalPrewitnessSize ⟨R₂_idx, rds₂⟩ - t) := by
        rw [hL1_len] at hi1; have := hm₂.1; omega
      have hget := congrArg
        (fun T : TracePool =>
          if h : idx < t + T.2.1.val then some (T.2.2 ⟨idx, h⟩) else none) heq
      dsimp only [toTrace] at hget
      simp only [hlt1, hlt2, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    have his_match : ∀ (c₁ : Fin (R₁_idx.val + 1)) (c₂ : Fin (R₂_idx.val + 1)),
        c₁.val = c₂.val → (rds₁ c₁).1 = (rds₂ c₂).1 := by
      intro c₁ c₂ hc
      have hlt_R : c₁.val < R_max := lt_of_lt_of_le c₁.isLt R₁_idx.isLt
      have hpad := congrFun his_pad_eq ⟨c₁.val, hlt_R⟩
      dsimp only [toTrace] at hpad
      have hc1 : c₁.val < R₁_idx.val + 1 := c₁.isLt
      have hc2 : c₁.val < R₂_idx.val + 1 := by rw [hc]; exact c₂.isLt
      simp only [hc1, hc2, ↓reduceDIte] at hpad
      have hc_fin : (⟨c₁.val, hc2⟩ : Fin (R₂_idx.val + 1)) = c₂ := Fin.ext hc
      rwa [hc_fin] at hpad
    obtain ⟨hR_val, hrss_heq, hjss_heq⟩ :=
      hencAll_inj (R₁_idx.val + 1) (R₂_idx.val + 1)
        (fun c => (rds₁ c).1) (fun c => (rds₁ c).2) jss₁ hm₁.2.2
        (fun c => (rds₂ c).1) (fun c => (rds₂ c).2) jss₂ hm₂.2.2
        his_match hL_eq
    have hR_fin : R₁_idx = R₂_idx := Fin.ext (Nat.succ.inj hR_val)
    subst hR_fin
    have hrss_eq : (fun c => (rds₁ c).2) = (fun c => (rds₂ c).2) := eq_of_heq hrss_heq
    have hrds_eq : rds₁ = rds₂ := funext fun c =>
      Prod.ext (his_match c c rfl) (congrFun hrss_eq c)
    subst hrds_eq
    have hjss_eq : jss₁ = jss₂ := eq_of_heq hjss_heq
    subst hjss_eq
    rfl
  have hcard_le : (validGlobalCompleteWitnesses Gs R_max t k).card ≤ Fintype.card TracePool := by
    rw [← Fintype.card_coe (validGlobalCompleteWitnesses Gs R_max t k)]
    exact Fintype.card_le_of_injective toTrace htoTrace_inj
  have htrace_card : Fintype.card TracePool =
      Gs.length ^ R_max * ∑ δ : Fin k, (12 * m) ^ (t + δ.val) := by
    dsimp only [TracePool, WireSym]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_sigma]
    congr 1
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    congr 1
    ring
  rw [htrace_card] at hcard_le
  refine le_trans hcard_le ?_
  calc
    Gs.length ^ R_max * ∑ δ : Fin k, (12 * m) ^ (t + δ.val)
      ≤ m ^ R_max * ∑ δ : Fin k, (24 * m) ^ (t + δ.val) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hGs_len R_max)
          (Finset.sum_le_sum fun δ _ => Nat.pow_le_pow_left (by omega) _)
    _ = m ^ R_max * ((24 * m) ^ t * ∑ r ∈ Finset.range k, (24 * m) ^ r) := by
        congr 1
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => by rw [pow_add]
    _ ≤ m ^ R_max * ((24 * m) ^ t * (24 * m) ^ k) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        have hgeom : ∀ K : ℕ, (∑ r ∈ Finset.range K, (24 * m) ^ r) < (24 * m) ^ K := by
          intro K
          induction K with
          | zero => simp
          | succ K ihK =>
            rw [Finset.sum_range_succ, pow_succ]
            have h24m : 2 ≤ 24 * m := by omega
            have h2X : (24 * m) ^ K * 2 ≤ (24 * m) ^ K * (24 * m) :=
              Nat.mul_le_mul_left _ h24m
            omega
        exact le_of_lt (hgeom k)
    _ = m ^ R_max * (24 * m) ^ (t + k) := by rw [← pow_add]

end Papers.arxiv_2301_10102
