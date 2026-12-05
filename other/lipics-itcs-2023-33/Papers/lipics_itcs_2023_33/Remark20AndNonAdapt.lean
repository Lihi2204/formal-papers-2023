module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_33.SimulationAlg

/-!
# Delayed-Query and Non-Adaptive Simulations (`Remark 20`, `Theorem 21`)

This module formalizes the two extensions of Algorithm 1 from "Lifting to Parity Decision Trees via
Stifling" (`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`):

* `Papers.lipics_itcs_2023_33.simRemark20`: delayed-query simulation proving the tight
  `DT(f) * k + 1 ≤ PDT(f ∘ g)` bound whenever `0 < DT(f)` (`Remark 20`).
* `Papers.lipics_itcs_2023_33.nonAdaptSimDT`: non-adaptive simulation preserving non-adaptivity
  (`Section 2.7`, `Theorem 21`).
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Finset

/-! ### Delayed-Query Simulation (`Remark 20`) -/

/-- Auxiliary loop for `Remark 20`: queries `x_j` only when a new parity attempts to mark a block
`j` that already has `k` marks, then reprocesses the parity with updated `free`. -/
noncomputable def simRemark20Loop {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (P : Fin n × Fin m → Bool)
    (rec0 rec1 : (st : SimState n m) → ValidState k st →
      (Fin n → PartialAssignment (Fin m)) → DecisionTree (Fin n) R)
    (st : SimState n m) (hst : ValidState k st)
    (pa : Fin n → PartialAssignment (Fin m)) : DecisionTree (Fin n) R :=
  let res := rowReduce st P
  match hmark : res.2.2 with
  | none =>
    let ans' := evalOnPa pa res.1
    let st' := pushUnmarkedState st P ans'
    if ans' + res.2.1 then rec1 st' (hst.pushUnmarked ans' hmark) pa
    else rec0 st' (hst.pushUnmarked ans' hmark) pa
  | some j =>
    have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
    if hcard : (st.mark j).card = k then
      let hv := linearIndependent_validBlockBasisVecs hst hj_nq
      let S := findVars hv
      have hS : S.card ≤ k := by rw [card_findVars hv, Fintype.card_coe]; exact hcard.le
      let st' : SimState n m :=
        { entries := st.entries
          mark := st.mark
          free := Function.update st.free j S
          queried := insert j st.queried }
      have hst' : ValidState k st' := hst.shrinkBlock hj_nq hcard
      have hdec : (Finset.univ \ st'.queried).card < (Finset.univ \ st.queried).card := by
        have hss : Finset.univ \ st'.queried ⊂ Finset.univ \ st.queried := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_nq⟩,
              fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self j _)⟩
          · intro a ha
            have ha' := Finset.mem_sdiff.mp ha
            exact Finset.mem_sdiff.mpr ⟨ha'.1, fun h => ha'.2 (Finset.mem_insert_of_mem h)⟩
        exact Finset.card_lt_card hss
      .node j
        (simRemark20Loop hg P rec0 rec1 st' hst' (Function.update pa j (stifle hg hS false)))
        (simRemark20Loop hg P rec0 rec1 st' hst' (Function.update pa j (stifle hg hS true)))
    else
      have hlt_k : (st.mark j).card < k := lt_of_le_of_ne (hst.mark_card_le j) hcard
      let st' := pushMarkedState st P res.2.1 j
      rec0 st' (hst.pushMarked res.2.1 hmark hlt_k) pa
termination_by (Finset.univ \ st.queried).card

/-- Delayed-query simulation (`Remark 20`). -/
noncomputable def simRemark20 {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) :
    ParityDecisionTree (Fin n × Fin m) R →
    (st : SimState n m) → ValidState k st →
    (Fin n → PartialAssignment (Fin m)) → DecisionTree (Fin n) R
  | .leaf r, _, _, _ => .leaf r
  | .node P t₀ t₁, st, hst, pa =>
    simRemark20Loop hg P (simRemark20 hg t₀) (simRemark20 hg t₁) st hst pa

private theorem simRemark20Loop_correct {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (P : Fin n × Fin m → Bool)
    (t₀ t₁ : ParityDecisionTree (Fin n × Fin m) R)
    (rec0 rec1 : (st : SimState n m) → ValidState k st →
      (Fin n → PartialAssignment (Fin m)) → DecisionTree (Fin n) R)
    (ih₀ : ∀ (st' : SimState n m) (hst' : ValidState k st')
      (pa' : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool),
      PaValid g st' pa' x →
      ∃ y : Fin n × Fin m → Bool,
        (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
        MatchesEntries st'.entries y ∧
        pdtEval t₀ y = (rec0 st' hst' pa').eval x)
    (ih₁ : ∀ (st' : SimState n m) (hst' : ValidState k st')
      (pa' : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool),
      PaValid g st' pa' x →
      ∃ y : Fin n × Fin m → Bool,
        (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
        MatchesEntries st'.entries y ∧
        pdtEval t₁ y = (rec1 st' hst' pa').eval x)
    (st : SimState n m) (hst : ValidState k st)
    (pa : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool) (hpa : PaValid g st pa x) :
    ∃ y : Fin n × Fin m → Bool,
      (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
      MatchesEntries st.entries y ∧
      pdtEval (.node P t₀ t₁) y =
        (simRemark20Loop hg P rec0 rec1 st hst pa).eval x := by
  classical
  have ih_child : ∀ (ansP : Bool) (st' : SimState n m) (hst' : ValidState k st')
      (pa' : Fin n → PartialAssignment (Fin m)), PaValid g st' pa' x →
      ∃ y : Fin n × Fin m → Bool,
        (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
        MatchesEntries st'.entries y ∧
        cond ansP (pdtEval t₁ y) (pdtEval t₀ y) =
          (if ansP then rec1 st' hst' pa' else rec0 st' hst' pa').eval x := by
    intro ansP st' hst' pa' hpa'
    cases ansP
    · simpa using ih₀ st' hst' pa' x hpa'
    · simpa using ih₁ st' hst' pa' x hpa'
  rw [simRemark20Loop]
  dsimp only
  split
  · next hmark =>
    let res := rowReduce st P
    let ans' := evalOnPa pa res.1
    let ansP := ans' + res.2.1
    let st' := pushUnmarkedState st P ans'
    have hst' := hst.pushUnmarked ans' hmark
    have hpa' := hpa.pushUnmarked P
    obtain ⟨y, hy, hent', hev⟩ := ih_child ansP st' hst' pa hpa'
    have hent : MatchesEntries st.entries y := fun e he =>
      hent' e (List.mem_append_left _ he)
    have hlast : res.1 ⬝ᵥ y = ans' :=
      hent' ⟨res.1, ans', none⟩ (by simp [st', pushUnmarkedState_entries, res])
    have h14 := (claim14_rowReduce hst P y hent).2
    have hPy : P ⬝ᵥ y = ansP := by
      dsimp only [res, ansP] at h14 hlast ⊢
      rw [h14, hlast]
    refine ⟨y, hy, hent, ?_⟩
    rw [pdtEval_node, hPy]
    exact hev
  · next j hmark =>
    let res := rowReduce st P
    have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
    split_ifs with hcard
    · let hv := linearIndependent_validBlockBasisVecs hst hj_nq
      let S := findVars hv
      have hS : S.card ≤ k := by rw [card_findVars hv, Fintype.card_coe]; exact hcard.le
      let st' : SimState n m :=
        { entries := st.entries
          mark := st.mark
          free := Function.update st.free j S
          queried := insert j st.queried }
      have hst' := hst.shrinkBlock hj_nq hcard
      have hdec : (Finset.univ \ st'.queried).card < (Finset.univ \ st.queried).card := by
        have hss : Finset.univ \ st'.queried ⊂ Finset.univ \ st.queried := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_nq⟩,
              fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self j _)⟩
          · intro a ha
            have ha' := Finset.mem_sdiff.mp ha
            exact Finset.mem_sdiff.mpr ⟨ha'.1, fun h => ha'.2 (Finset.mem_insert_of_mem h)⟩
        exact Finset.card_lt_card hss
      have hpa'_raw := hpa.shrinkBlock hg hst hj_nq hcard
      cases hxj : x j
      · have hpa' : PaValid g st' (Function.update pa j (stifle hg hS false)) x := by
          simpa [st', hv, S, hxj] using hpa'_raw
        obtain ⟨y, hy, hent, hev⟩ :=
          simRemark20Loop_correct hg P t₀ t₁ rec0 rec1 ih₀ ih₁ st' hst' _ x hpa'
        refine ⟨y, hy, hent, ?_⟩
        simpa [DecisionTree.eval_node, hxj] using hev
      · have hpa' : PaValid g st' (Function.update pa j (stifle hg hS true)) x := by
          simpa [st', hv, S, hxj] using hpa'_raw
        obtain ⟨y, hy, hent, hev⟩ :=
          simRemark20Loop_correct hg P t₀ t₁ rec0 rec1 ih₀ ih₁ st' hst' _ x hpa'
        refine ⟨y, hy, hent, ?_⟩
        simpa [DecisionTree.eval_node, hxj] using hev
    · have hlt_k : (st.mark j).card < k := lt_of_le_of_ne (hst.mark_card_le j) hcard
      let st' := pushMarkedState st P res.2.1 j
      have hst' := hst.pushMarked res.2.1 hmark hlt_k
      have hpa' := hpa.pushMarked P res.2.1 j
      obtain ⟨y, hy, hent', hev⟩ := ih₀ st' hst' pa x hpa'
      have hent : MatchesEntries st.entries y := fun e he =>
        hent' e (List.mem_append_left _ he)
      have hlast : res.1 ⬝ᵥ y = res.2.1 :=
        hent' ⟨res.1, res.2.1, some j⟩ (by simp [st', pushMarkedState_entries, res])
      have h14 := (claim14_rowReduce hst P y hent).2
      have hPy : P ⬝ᵥ y = false := by
        dsimp only [res] at h14 hlast ⊢
        rw [h14, hlast]
        cases (rowReduce st P).2.1 <;> decide
      refine ⟨y, hy, hent, ?_⟩
      simpa [pdtEval_node, hPy] using hev
termination_by (Finset.univ \ st.queried).card

/-- Correctness of `simRemark20` (`Remark 20`). -/
theorem simRemark20_correct {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (t : ParityDecisionTree (Fin n × Fin m) R)
    (st : SimState n m) (hst : ValidState k st)
    (pa : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool) (hpa : PaValid g st pa x) :
    ∃ y : Fin n × Fin m → Bool,
      (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
      MatchesEntries st.entries y ∧
      pdtEval t y = (simRemark20 hg t st hst pa).eval x := by
  induction t generalizing st pa x with
  | leaf r =>
    obtain ⟨y, hy, hent⟩ := claim17_completion hg hst hpa x (fun _ _ => rfl)
    exact ⟨y, hy, hent, rfl⟩
  | node P t₀ t₁ ih₀ ih₁ =>
    rw [simRemark20]
    exact simRemark20Loop_correct hg P t₀ t₁ (simRemark20 hg t₀) (simRemark20 hg t₁)
      (fun st' hst' pa' x' hpa' => ih₀ st' hst' pa' x' hpa')
      (fun st' hst' pa' x' hpa' => ih₁ st' hst' pa' x' hpa') st hst pa x hpa

theorem queried_card_mul_le_entries_length {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) : st.queried.card * k ≤ st.entries.length := by
  have hq : st.queried.card * k = ∑ _j ∈ st.queried, k := by simp
  have hsum : ∑ _j ∈ st.queried, k = ∑ j ∈ st.queried, (st.mark j).card :=
    Finset.sum_congr rfl fun j hj => (hst.queried_spec j hj).1.symm
  have hle : ∑ j ∈ st.queried, (st.mark j).card ≤ markedTotal st :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  exact (hq.trans hsum).trans_le (hle.trans (markedTotal_le_entries_length hst))

private theorem queried_card_mul_add_one_le_of_notMem {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) {j : Fin n} (hj : j ∉ st.queried) (hpos : 1 ≤ (st.mark j).card) :
    st.queried.card * k + 1 ≤ st.entries.length := by
  have hq : st.queried.card * k = ∑ j' ∈ st.queried, (st.mark j').card := by
    calc
      st.queried.card * k = ∑ _j' ∈ st.queried, k := by simp
      _ = ∑ j' ∈ st.queried, (st.mark j').card :=
        Finset.sum_congr rfl fun j' hj' => (hst.queried_spec j' hj').1.symm
  have hsum : (∑ j' ∈ st.queried, (st.mark j').card) + (st.mark j).card =
      ∑ j' ∈ insert j st.queried, (st.mark j').card := by
    rw [Finset.sum_insert hj, add_comm]
  have hle : ∑ j' ∈ insert j st.queried, (st.mark j').card ≤ markedTotal st :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have htot := markedTotal_le_entries_length hst
  omega

private theorem simRemark20Loop_depth_bound {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (P : Fin n × Fin m → Bool)
    (t₀ t₁ : ParityDecisionTree (Fin n × Fin m) R)
    (rec0 rec1 : (st : SimState n m) → ValidState k st →
      (Fin n → PartialAssignment (Fin m)) → DecisionTree (Fin n) R)
    (ih₀ : ∀ (st' : SimState n m) (hst' : ValidState k st')
      (pa' : Fin n → PartialAssignment (Fin m)),
      st'.queried.card * k + 1 ≤ st'.entries.length →
      ((rec0 st' hst' pa').depth + st'.queried.card) * k + 1 ≤
        st'.entries.length + t₀.depth)
    (ih₁ : ∀ (st' : SimState n m) (hst' : ValidState k st')
      (pa' : Fin n → PartialAssignment (Fin m)),
      st'.queried.card * k + 1 ≤ st'.entries.length →
      ((rec1 st' hst' pa').depth + st'.queried.card) * k + 1 ≤
        st'.entries.length + t₁.depth)
    (st : SimState n m) (hst : ValidState k st)
    (pa : Fin n → PartialAssignment (Fin m)) :
    ((simRemark20Loop hg P rec0 rec1 st hst pa).depth + st.queried.card) * k + 1 ≤
      st.entries.length + (DecisionTree.node P t₀ t₁).depth := by
  classical
  rw [simRemark20Loop]
  dsimp only
  split
  · next hmark =>
    let ans' := evalOnPa pa (rowReduce st P).1
    let st' := pushUnmarkedState st P ans'
    have hst' := hst.pushUnmarked ans' hmark
    have hinv : st'.queried.card * k + 1 ≤ st'.entries.length := by
      have hq := queried_card_mul_le_entries_length hst
      have hlen : st'.entries.length = st.entries.length + 1 := by
        simp [st', pushUnmarkedState_entries]
      have hqc : st'.queried.card = st.queried.card := rfl
      rw [hqc, hlen]
      exact Nat.succ_le_succ hq
    have hchild : ((if ans' + (rowReduce st P).2.1 then rec1 st' hst' pa
          else rec0 st' hst' pa).depth + st'.queried.card) * k + 1 ≤
        st'.entries.length + max t₀.depth t₁.depth := by
      cases ans' + (rowReduce st P).2.1
      · exact (ih₀ st' hst' pa hinv).trans (Nat.add_le_add_left (le_max_left _ _) _)
      · exact (ih₁ st' hst' pa hinv).trans (Nat.add_le_add_left (le_max_right _ _) _)
    have hq : st'.queried.card = st.queried.card := rfl
    have hlen_eq : st'.entries.length = st.entries.length + 1 := by
      simp [st', pushUnmarkedState_entries]
    rw [hq, hlen_eq] at hchild
    rw [DecisionTree.depth_node]
    dsimp only [ans', st'] at hchild
    omega
  · next j hmark =>
    have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
    split_ifs with hcard
    · let hv := linearIndependent_validBlockBasisVecs hst hj_nq
      let S := findVars hv
      have hS : S.card ≤ k := by rw [card_findVars hv, Fintype.card_coe]; exact hcard.le
      let st' : SimState n m :=
        { entries := st.entries
          mark := st.mark
          free := Function.update st.free j S
          queried := insert j st.queried }
      have hst' := hst.shrinkBlock hj_nq hcard
      have hdec : (Finset.univ \ st'.queried).card < (Finset.univ \ st.queried).card := by
        have hss : Finset.univ \ st'.queried ⊂ Finset.univ \ st.queried := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_nq⟩,
              fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self j _)⟩
          · intro a ha
            have ha' := Finset.mem_sdiff.mp ha
            exact Finset.mem_sdiff.mpr ⟨ha'.1, fun h => ha'.2 (Finset.mem_insert_of_mem h)⟩
        exact Finset.card_lt_card hss
      have hF := simRemark20Loop_depth_bound hg P t₀ t₁ rec0 rec1 ih₀ ih₁ st' hst'
        (Function.update pa j (stifle hg hS false))
      have hT := simRemark20Loop_depth_bound hg P t₀ t₁ rec0 rec1 ih₀ ih₁ st' hst'
        (Function.update pa j (stifle hg hS true))
      have hq : st'.queried.card = st.queried.card + 1 :=
        Finset.card_insert_of_notMem hj_nq
      have hlen_eq : st'.entries.length = st.entries.length := rfl
      rw [hq, hlen_eq] at hF hT
      simp only [DecisionTree.depth_node]
      rcases max_cases
        (simRemark20Loop hg P rec0 rec1 st' hst' (Function.update pa j (stifle hg hS false))).depth
        (simRemark20Loop hg P rec0 rec1 st' hst' (Function.update pa j (stifle hg hS true))).depth
        with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]
        have heq : (simRemark20Loop hg P rec0 rec1 st' hst'
              (Function.update pa j (stifle hg hS false))).depth + 1 + st.queried.card =
            (simRemark20Loop hg P rec0 rec1 st' hst'
              (Function.update pa j (stifle hg hS false))).depth + (st.queried.card + 1) := by
          omega
        rw [heq]
        exact hF
      · rw [hmax]
        have heq : (simRemark20Loop hg P rec0 rec1 st' hst'
              (Function.update pa j (stifle hg hS true))).depth + 1 + st.queried.card =
            (simRemark20Loop hg P rec0 rec1 st' hst'
              (Function.update pa j (stifle hg hS true))).depth + (st.queried.card + 1) := by
          omega
        rw [heq]
        exact hT
    · have hlt_k : (st.mark j).card < k := lt_of_le_of_ne (hst.mark_card_le j) hcard
      let st' := pushMarkedState st P (rowReduce st P).2.1 j
      have hst' := hst.pushMarked (rowReduce st P).2.1 hmark hlt_k
      have hpos : 1 ≤ (st'.mark j).card := by
        refine Finset.card_pos.mpr ⟨st.entries.length, ?_⟩
        simp [st', pushMarkedState_mark]
      have hinv : st'.queried.card * k + 1 ≤ st'.entries.length :=
        queried_card_mul_add_one_le_of_notMem hst' hj_nq hpos
      have hchild := (ih₀ st' hst' pa hinv).trans
        (Nat.add_le_add_left (le_max_left t₀.depth t₁.depth) _)
      have hq : st'.queried.card = st.queried.card := rfl
      have hlen_eq : st'.entries.length = st.entries.length + 1 := by
        simp [st', pushMarkedState_entries]
      rw [hq, hlen_eq] at hchild
      rw [DecisionTree.depth_node]
      dsimp only [st'] at hchild
      omega
termination_by (Finset.univ \ st.queried).card

private theorem simRemark20_depth_aux {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (t : ParityDecisionTree (Fin n × Fin m) R)
    (st : SimState n m) (hst : ValidState k st)
    (pa : Fin n → PartialAssignment (Fin m))
    (hinv : st.queried.card * k + 1 ≤ st.entries.length) :
    ((simRemark20 hg t st hst pa).depth + st.queried.card) * k + 1 ≤
      st.entries.length + t.depth := by
  induction t generalizing st pa with
  | leaf r =>
    simp only [simRemark20, DecisionTree.depth_leaf, zero_add]
    exact hinv
  | node P t₀ t₁ ih₀ ih₁ =>
    rw [simRemark20]
    exact simRemark20Loop_depth_bound hg P t₀ t₁ (simRemark20 hg t₀) (simRemark20 hg t₁)
      (fun st' hst' pa' hinv' => ih₀ st' hst' pa' hinv')
      (fun st' hst' pa' hinv' => ih₁ st' hst' pa' hinv') st hst pa

/-- Depth bound for `simRemark20` (`Remark 20`): whenever `0 < t.depth`,
`(simRemark20 ...).depth * k + 1 ≤ t.depth`. -/
theorem simRemark20_depth_mul_add_one_le {n m k : ℕ} {R : Type*}
    {g : (Fin m → Bool) → Bool} (hg : Stifled k g)
    (t : ParityDecisionTree (Fin n × Fin m) R) (ht : 0 < t.depth) :
    (simRemark20 hg t (SimState.init n m) (validState_init k) (fun _ _ => none)).depth * k + 1 ≤
      t.depth := by
  cases t with
  | leaf r => simp at ht
  | node P t₀ t₁ =>
    have hloop := simRemark20Loop_depth_bound hg P t₀ t₁
      (simRemark20 hg t₀) (simRemark20 hg t₁)
      (fun st' hst' pa' hinv' => simRemark20_depth_aux hg t₀ st' hst' pa' hinv')
      (fun st' hst' pa' hinv' => simRemark20_depth_aux hg t₁ st' hst' pa' hinv')
      (SimState.init n m) (validState_init k) (fun _ _ => none)
    simpa [simRemark20] using hloop

/-! ### Non-Adaptive Simulation (`Section 2.7`, `Theorem 21`) -/

/-- History-independent simulation state update along a fixed list of parity vectors, used to
extract the non-adaptive query set in `Theorem 21`. -/
noncomputable def nonAdaptState {n m k : ℕ} (hk : 1 ≤ k) :
    List (Fin n × Fin m → Bool) → (st : SimState n m) → ValidState k st →
    (∀ j ∉ st.queried, (st.mark j).card < k) → SimState n m
  | [], st, _, _ => st
  | P :: rest, st, hst, hnq =>
    let res := rowReduce st P
    match hmark : res.2.2 with
    | none =>
      let st' := pushUnmarkedState st P false
      nonAdaptState hk rest st' (hst.pushUnmarked false hmark) hnq
    | some j =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let st₁ := pushMarkedState st P false j
      have hst₁ := hst.pushMarked false hmark hlt_k
      if hcard : (st.mark j).card + 1 = k then
        let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState_mark, Finset.card_insert_of_notMem hidx] using hcard
        let st₂ : SimState n m :=
          { entries := st₁.entries
            mark := st₁.mark
            free := Function.update st₁.free j S
            queried := insert j st₁.queried }
        have hst₂ := hst₁.shrinkBlock hj_nq hm_eq
        have hnq₂ : ∀ j' ∉ st₂.queried, (st₂.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · exact absurd (Finset.mem_insert_self j' _) hj'
          · have hj'_nq : j' ∉ st.queried := fun h => hj' (Finset.mem_insert_of_mem h)
            simpa [st₂, st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'_nq
        nonAdaptState hk rest st₂ hst₂ hnq₂
      else
        have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt' := hnq j' hj'
            simp only [st₁, pushMarkedState_mark, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'
        nonAdaptState hk rest st₁ hst₁ hnq₁

/-- Same list pass as `nonAdaptState`, simultaneously updating `pa` for an outer assignment `x` and
recording real unmarked answers from `evalOnPa pa res.1`. -/
noncomputable def nonAdaptReplay {n m k : ℕ} (hk : 1 ≤ k) {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (x : Fin n → Bool) :
    List (Fin n × Fin m → Bool) → (st : SimState n m) → ValidState k st →
    (∀ j ∉ st.queried, (st.mark j).card < k) →
    (Fin n → PartialAssignment (Fin m)) →
    PSigma fun stF : SimState n m =>
      PLift (ValidState k stF) × (Fin n → PartialAssignment (Fin m))
  | [], st, hst, _, pa => ⟨st, ⟨hst⟩, pa⟩
  | P :: rest, st, hst, hnq, pa =>
    let res := rowReduce st P
    match hmark : res.2.2 with
    | none =>
      let ans' := evalOnPa pa res.1
      let st' := pushUnmarkedState st P ans'
      nonAdaptReplay hk hg x rest st' (hst.pushUnmarked ans' hmark) hnq pa
    | some j =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let ans' := res.2.1
      let st₁ := pushMarkedState st P ans' j
      have hst₁ := hst.pushMarked ans' hmark hlt_k
      if hcard : (st.mark j).card + 1 = k then
        let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState_mark, Finset.card_insert_of_notMem hidx] using hcard
        have hS : S.card ≤ k := by rw [card_findVars hv, Fintype.card_coe]; exact hm_eq.le
        let st₂ : SimState n m :=
          { entries := st₁.entries
            mark := st₁.mark
            free := Function.update st₁.free j S
            queried := insert j st₁.queried }
        have hst₂ := hst₁.shrinkBlock hj_nq hm_eq
        have hnq₂ : ∀ j' ∉ st₂.queried, (st₂.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · exact absurd (Finset.mem_insert_self j' _) hj'
          · have hj'_nq : j' ∉ st.queried := fun h => hj' (Finset.mem_insert_of_mem h)
            simpa [st₂, st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'_nq
        nonAdaptReplay hk hg x rest st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS (x j)))
      else
        have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt' := hnq j' hj'
            simp only [st₁, pushMarkedState_mark, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'
        nonAdaptReplay hk hg x rest st₁ hst₁ hnq₁ pa

private def SameStruct {n m : ℕ} (s₁ s₂ : SimState n m) : Prop :=
  s₁.entries.length = s₂.entries.length ∧
  (∀ i, s₁.parityAt i = s₂.parityAt i) ∧
  s₁.mark = s₂.mark ∧
  s₁.free = s₂.free ∧
  s₁.queried = s₂.queried

private theorem rowReduce_eq_of_sameStruct {n m : ℕ} {s₁ s₂ : SimState n m}
    (hs : SameStruct s₁ s₂) (P : Fin n × Fin m → Bool) :
    (rowReduce s₁ P).1 = (rowReduce s₂ P).1 ∧
    (rowReduce s₁ P).2.2 = (rowReduce s₂ P).2.2 :=
  rowReduce_indep (funext hs.2.1) hs.2.2.1 hs.2.2.2.1 P

private theorem parityAt_append_singleton {n m : ℕ} (l : List (SimEntry n m))
    (e : SimEntry n m) (i : ℕ) :
    ((l ++ [e]).getD i ⟨0, false, none⟩).parity =
      if i < l.length then (l.getD i ⟨0, false, none⟩).parity
      else if i = l.length then e.parity else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i l.length with hi | rfl | hi
  · simp [List.getElem?_append_left hi, hi]
  · simp
  · have hge : (l ++ [e]).length ≤ i := by simp; omega
    rw [List.getElem?_eq_none hge]
    simp [not_lt.mpr hi.le, hi.ne']

private theorem sameStruct_pushUnmarked {n m : ℕ} {s₁ s₂ : SimState n m}
    (hs : SameStruct s₁ s₂) (P : Fin n × Fin m → Bool) (a₁ a₂ : Bool) :
    SameStruct (pushUnmarkedState s₁ P a₁) (pushUnmarkedState s₂ P a₂) := by
  have hrr := (rowReduce_eq_of_sameStruct hs P).1
  refine ⟨by simp [pushUnmarkedState_entries, hs.1], fun i => ?_,
    hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  rw [SimState.parityAt_eq, SimState.parityAt_eq, pushUnmarkedState_entries,
    pushUnmarkedState_entries]
  rw [parityAt_append_singleton, parityAt_append_singleton, hs.1]
  split_ifs
  · exact hs.2.1 i
  · exact hrr
  · rfl

private theorem sameStruct_pushMarked {n m : ℕ} {s₁ s₂ : SimState n m}
    (hs : SameStruct s₁ s₂) (P : Fin n × Fin m → Bool) (a₁ a₂ : Bool) (j : Fin n) :
    SameStruct (pushMarkedState s₁ P a₁ j) (pushMarkedState s₂ P a₂ j) := by
  have hrr := (rowReduce_eq_of_sameStruct hs P).1
  refine ⟨by simp [pushMarkedState_entries, hs.1], fun i => ?_, ?_, hs.2.2.2.1, hs.2.2.2.2⟩
  · rw [SimState.parityAt_eq, SimState.parityAt_eq, pushMarkedState_entries,
      pushMarkedState_entries]
    rw [parityAt_append_singleton, parityAt_append_singleton, hs.1]
    split_ifs
    · exact hs.2.1 i
    · exact hrr
    · rfl
  · ext j' x
    simp only [pushMarkedState_mark]
    rw [hs.1, hs.2.2.1]

private theorem findVars_congr_aux {n m : ℕ} (j : Fin n)
    (mk₁ mk₂ : Finset ℕ) (hmk : mk₁ = mk₂)
    (par₁ par₂ : ℕ → Fin n × Fin m → Bool) (hpar : par₁ = par₂)
    (hv₁ : LinearIndependent (ZMod 2)
      (fun (i : Fin (Fintype.card mk₁)) =>
        toZModSpace (Fin m) (blockVec j (par₁ ((Fintype.equivFin mk₁).symm i).1))))
    (hv₂ : LinearIndependent (ZMod 2)
      (fun (i : Fin (Fintype.card mk₂)) =>
        toZModSpace (Fin m) (blockVec j (par₂ ((Fintype.equivFin mk₂).symm i).1)))) :
    findVars hv₁ = findVars hv₂ := by
  subst hmk
  subst hpar
  rfl

private theorem findVars_congr {n m k : ℕ} {st₁ st₂ : SimState n m}
    (hs₁ : ValidState k st₁) (hs₂ : ValidState k st₂) {j : Fin n}
    (hq₁ : j ∉ st₁.queried) (hq₂ : j ∉ st₂.queried)
    (hm : st₁.mark = st₂.mark) (hp : ∀ i, st₁.parityAt i = st₂.parityAt i) :
    findVars (linearIndependent_validBlockBasisVecs hs₁ hq₁) =
      findVars (linearIndependent_validBlockBasisVecs hs₂ hq₂) :=
  findVars_congr_aux j (st₁.mark j) (st₂.mark j) (congrFun hm j)
    st₁.parityAt st₂.parityAt (funext hp)
    (linearIndependent_validBlockBasisVecs hs₁ hq₁)
    (linearIndependent_validBlockBasisVecs hs₂ hq₂)

private theorem nonAdaptReplay_struct_and_valid {n m k : ℕ} (hk : 1 ≤ k)
    {g : (Fin m → Bool) → Bool} (hg : Stifled k g) (qs : List (Fin n × Fin m → Bool))
    (s₁ s₂ : SimState n m) (hs₁ : ValidState k s₁) (hs₂ : ValidState k s₂)
    (hnq₁ : ∀ j ∉ s₁.queried, (s₁.mark j).card < k)
    (hnq₂ : ∀ j ∉ s₂.queried, (s₂.mark j).card < k)
    (hss : SameStruct s₁ s₂)
    (pa : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool) (hpa : PaValid g s₂ pa x) :
    SameStruct (nonAdaptState hk qs s₁ hs₁ hnq₁) (nonAdaptReplay hk hg x qs s₂ hs₂ hnq₂ pa).1 ∧
    PaValid g (nonAdaptReplay hk hg x qs s₂ hs₂ hnq₂ pa).1
      (nonAdaptReplay hk hg x qs s₂ hs₂ hnq₂ pa).2.2 x := by
  induction qs generalizing s₁ s₂ pa with
  | nil => exact ⟨hss, hpa⟩
  | cons P rest ih =>
    obtain ⟨_, hrr2⟩ := rowReduce_eq_of_sameStruct hss P
    rw [nonAdaptState]
    dsimp only
    split
    · next hmark₁ =>
      have hmark₂ : (rowReduce s₂ P).2.2 = none := hrr2 ▸ hmark₁
      have hrep : nonAdaptReplay hk hg x (P :: rest) s₂ hs₂ hnq₂ pa =
          nonAdaptReplay hk hg x rest (pushUnmarkedState s₂ P (evalOnPa pa (rowReduce s₂ P).1))
            (hs₂.pushUnmarked _ hmark₂) hnq₂ pa := by
        rw [nonAdaptReplay]
        dsimp only
        split
        · rfl
        · next h => exact absurd (hmark₂.symm.trans h) (by simp)
      rw [hrep]
      exact ih _ _ (hs₁.pushUnmarked false hmark₁) (hs₂.pushUnmarked _ hmark₂)
        hnq₁ hnq₂ (sameStruct_pushUnmarked hss P false _) pa (hpa.pushUnmarked P)
    · next j hmark₁ =>
      have hmark₂ : (rowReduce s₂ P).2.2 = some j := hrr2 ▸ hmark₁
      have hnq₁j : j ∉ s₁.queried := fun hq => rowReduce_ne_some_of_queried hs₁ P hq hmark₁
      have hnq₂j : j ∉ s₂.queried := fun hq => rowReduce_ne_some_of_queried hs₂ P hq hmark₂
      have hcard_eq : (s₁.mark j).card + 1 = k ↔ (s₂.mark j).card + 1 = k := by
        rw [hss.2.2.1]
      split
      · next hc₁ =>
        have hc₂ : (s₂.mark j).card + 1 = k := hcard_eq.mp hc₁
        have hss' := sameStruct_pushMarked hss P false (rowReduce s₂ P).2.1 j
        have hpa' := hpa.pushMarked P (rowReduce s₂ P).2.1 j
        let st₁A := pushMarkedState s₁ P false j
        let st₁B := pushMarkedState s₂ P (rowReduce s₂ P).2.1 j
        have hst₁A := hs₁.pushMarked false hmark₁ (hnq₁ j hnq₁j)
        have hst₁B := hs₂.pushMarked (rowReduce s₂ P).2.1 hmark₂ (hnq₂ j hnq₂j)
        have hidx₁ : s₁.entries.length ∉ s₁.mark j :=
          fun hm => Nat.lt_irrefl _ (hs₁.mark_lt j _ hm)
        have hm₁ : (st₁A.mark j).card = k := by
          simpa [st₁A, pushMarkedState_mark, Finset.card_insert_of_notMem hidx₁] using hc₁
        have hidx₂ : s₂.entries.length ∉ s₂.mark j :=
          fun hm => Nat.lt_irrefl _ (hs₂.mark_lt j _ hm)
        have hm₂ : (st₁B.mark j).card = k := by
          simpa [st₁B, pushMarkedState_mark, Finset.card_insert_of_notMem hidx₂] using hc₂
        let hv₁ := linearIndependent_validBlockBasisVecs hst₁A hnq₁j
        let hv₂ := linearIndependent_validBlockBasisVecs hst₁B hnq₂j
        have hS₂ : (findVars hv₂).card ≤ k := by
          rw [card_findVars hv₂, Fintype.card_coe]; exact hm₂.le
        let st₂A : SimState n m :=
          { entries := st₁A.entries, mark := st₁A.mark,
            free := Function.update st₁A.free j (findVars hv₁),
            queried := insert j st₁A.queried }
        let st₂B : SimState n m :=
          { entries := st₁B.entries, mark := st₁B.mark,
            free := Function.update st₁B.free j (findVars hv₂),
            queried := insert j st₁B.queried }
        have hnq₂' : ∀ j' ∉ st₂B.queried, (st₂B.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · exact absurd (Finset.mem_insert_self j' _) hj'
          · have hj'_nq : j' ∉ s₂.queried := fun h => hj' (Finset.mem_insert_of_mem h)
            simpa [st₂B, st₁B, pushMarkedState_mark, pushMarkedState_queried, hne] using
              hnq₂ j' hj'_nq
        have hrep : nonAdaptReplay hk hg x (P :: rest) s₂ hs₂ hnq₂ pa =
            nonAdaptReplay hk hg x rest st₂B (hst₁B.shrinkBlock hnq₂j hm₂) hnq₂'
              (Function.update pa j (stifle hg hS₂ (x j))) := by
          rw [nonAdaptReplay]
          dsimp only
          split
          · next h => exact absurd (hmark₂.symm.trans h) (by simp)
          · next j₃ h₃ =>
            have hj₃ : j₃ = j := Option.some.inj (h₃.symm.trans hmark₂)
            subst j₃
            split_ifs
            rfl
        rw [hrep]
        have hpa'' := hpa'.shrinkBlock hg hst₁B hnq₂j hm₂
        have hfv_eq : findVars hv₁ = findVars hv₂ :=
          findVars_congr hst₁A hst₁B hnq₁j hnq₂j hss'.2.2.1 hss'.2.1
        have hss'' : SameStruct st₂A st₂B := by
          refine ⟨hss'.1, hss'.2.1, hss'.2.2.1, ?_, by dsimp only [st₂A, st₂B]; rw [hss'.2.2.2.2]⟩
          funext j'
          rcases eq_or_ne j' j with rfl | hne
          · simp only [st₂A, st₂B, Function.update_self, hfv_eq]
          · simp only [st₂A, st₂B, Function.update_of_ne hne]
            exact congrFun hss'.2.2.2.1 j'
        exact ih st₂A st₂B (hst₁A.shrinkBlock hnq₁j hm₁) (hst₁B.shrinkBlock hnq₂j hm₂)
          _ hnq₂' hss'' _ hpa''
      · next hc₁ =>
        have hc₂ : ¬ (s₂.mark j).card + 1 = k := fun h => hc₁ (hcard_eq.mpr h)
        let st₁B := pushMarkedState s₂ P (rowReduce s₂ P).2.1 j
        have hst₁B := hs₂.pushMarked (rowReduce s₂ P).2.1 hmark₂ (hnq₂ j hnq₂j)
        have hidx₂ : s₂.entries.length ∉ s₂.mark j :=
          fun hm => Nat.lt_irrefl _ (hs₂.mark_lt j _ hm)
        have hnq₁' : ∀ j' ∉ st₁B.queried, (st₁B.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hlt' := hnq₂ j' hj'
            simp only [st₁B, pushMarkedState_mark, Function.update_self,
              Finset.card_insert_of_notMem hidx₂]
            omega
          · simpa [st₁B, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq₂ j' hj'
        have hrep : nonAdaptReplay hk hg x (P :: rest) s₂ hs₂ hnq₂ pa =
            nonAdaptReplay hk hg x rest st₁B hst₁B hnq₁' pa := by
          rw [nonAdaptReplay]
          dsimp only
          split
          · next h => exact absurd (hmark₂.symm.trans h) (by simp)
          · next j₃ h₃ =>
            have hj₃ : j₃ = j := Option.some.inj (h₃.symm.trans hmark₂)
            subst j₃
            split_ifs
            rfl
        rw [hrep]
        have hss' := sameStruct_pushMarked hss P false (rowReduce s₂ P).2.1 j
        have hpa' := hpa.pushMarked P (rowReduce s₂ P).2.1 j
        exact ih _ st₁B _ hst₁B _ hnq₁' hss' pa hpa'

private theorem nonAdaptState_entries_length_le {n m k : ℕ} (hk : 1 ≤ k)
    (qs : List (Fin n × Fin m → Bool)) (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k) :
    (nonAdaptState hk qs st hst hnq).entries.length ≤ st.entries.length + qs.length := by
  induction qs generalizing st with
  | nil => simp [nonAdaptState]
  | cons P rest ih =>
    rw [nonAdaptState]
    dsimp only
    split
    · next hmark =>
      have h1 := ih (pushUnmarkedState st P false) (hst.pushUnmarked false hmark) hnq
      have hl : (pushUnmarkedState st P false).entries.length = st.entries.length + 1 := by
        simp [pushUnmarkedState_entries]
      refine h1.trans ?_
      rw [hl]
      simp only [List.length_cons]
      omega
    · next j hmark =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let st₁ := pushMarkedState st P false j
      have hst₁ := hst.pushMarked false hmark hlt_k
      have hidx : st.entries.length ∉ st.mark j :=
        fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
      split_ifs with hcard
      · let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          simpa [st₁, pushMarkedState_mark, Finset.card_insert_of_notMem hidx] using hcard
        let st₂ : SimState n m :=
          { entries := st₁.entries
            mark := st₁.mark
            free := Function.update st₁.free j S
            queried := insert j st₁.queried }
        have hnq₂ : ∀ j' ∉ st₂.queried, (st₂.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · exact absurd (Finset.mem_insert_self j' _) hj'
          · have hj'_nq : j' ∉ st.queried := fun h => hj' (Finset.mem_insert_of_mem h)
            simpa [st₂, st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'_nq
        have h1 := ih st₂ (hst₁.shrinkBlock hj_nq hm_eq) hnq₂
        have hl : st₂.entries.length = st.entries.length + 1 := by
          simp [st₂, st₁, pushMarkedState_entries]
        refine h1.trans ?_
        rw [hl]
        simp only [List.length_cons]
        omega
      · have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hlt' := hnq j' hj'
            simp only [st₁, pushMarkedState_mark, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'
        have h1 := ih st₁ hst₁ hnq₁
        have hl : st₁.entries.length = st.entries.length + 1 := by
          simp [st₁, pushMarkedState_entries]
        refine h1.trans ?_
        rw [hl]
        simp only [List.length_cons]
        omega

private theorem nonAdaptReplay_entries_prefix_and_parity {n m k : ℕ} (hk : 1 ≤ k)
    {g : (Fin m → Bool) → Bool} (hg : Stifled k g) (x : Fin n → Bool)
    (qs : List (Fin n × Fin m → Bool)) (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k)
    (pa : Fin n → PartialAssignment (Fin m)) :
    let rep := nonAdaptReplay hk hg x qs st hst hnq pa
    st.entries ⊆ rep.1.entries ∧
    (∀ y₁ y₂ : Fin n × Fin m → Bool,
      MatchesEntries rep.1.entries y₁ → MatchesEntries rep.1.entries y₂ →
      ∀ Q ∈ qs, Q ⬝ᵥ y₁ = Q ⬝ᵥ y₂) := by
  induction qs generalizing st pa with
  | nil =>
    simp [nonAdaptReplay]
  | cons P rest ih =>
    rw [nonAdaptReplay]
    dsimp only
    split
    · next hmark =>
      let ans' := evalOnPa pa (rowReduce st P).1
      let st' := pushUnmarkedState st P ans'
      obtain ⟨hsub', hpar'⟩ := ih st' (hst.pushUnmarked ans' hmark) hnq pa
      have hsub : st.entries ⊆ (nonAdaptReplay hk hg x rest st' _ hnq pa).1.entries :=
        fun e he => hsub' (List.mem_append_left _ he)
      refine ⟨hsub, fun y₁ y₂ hy₁ hy₂ Q hQ => ?_⟩
      simp only [List.mem_cons] at hQ
      rcases hQ with rfl | hQrest
      · have hent1 : MatchesEntries st.entries y₁ := fun e he => hy₁ e (hsub he)
        have hent2 : MatchesEntries st.entries y₂ := fun e he => hy₂ e (hsub he)
        have hlast1 : (rowReduce st Q).1 ⬝ᵥ y₁ = ans' :=
          hy₁ ⟨(rowReduce st Q).1, ans', none⟩ (hsub' (by simp [st', pushUnmarkedState_entries]))
        have hlast2 : (rowReduce st Q).1 ⬝ᵥ y₂ = ans' :=
          hy₂ ⟨(rowReduce st Q).1, ans', none⟩ (hsub' (by simp [st', pushUnmarkedState_entries]))
        rw [(claim14_rowReduce hst Q y₁ hent1).2, (claim14_rowReduce hst Q y₂ hent2).2,
          hlast1, hlast2]
      · exact hpar' y₁ y₂ hy₁ hy₂ Q hQrest
    · next j hmark =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let ans' := (rowReduce st P).2.1
      let st₁ := pushMarkedState st P ans' j
      have hst₁ := hst.pushMarked ans' hmark hlt_k
      split_ifs with hcard
      · let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState_mark, Finset.card_insert_of_notMem hidx] using hcard
        have hS : S.card ≤ k := by rw [card_findVars hv, Fintype.card_coe]; exact hm_eq.le
        let st₂ : SimState n m :=
          { entries := st₁.entries
            mark := st₁.mark
            free := Function.update st₁.free j S
            queried := insert j st₁.queried }
        have hst₂ := hst₁.shrinkBlock hj_nq hm_eq
        have hnq₂ : ∀ j' ∉ st₂.queried, (st₂.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · exact absurd (Finset.mem_insert_self j' _) hj'
          · have hj'_nq : j' ∉ st.queried := fun h => hj' (Finset.mem_insert_of_mem h)
            simpa [st₂, st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'_nq
        have ih' := ih st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS (x j)))
        have hsub : st.entries ⊆
            (nonAdaptReplay hk hg x rest st₂ hst₂ hnq₂
              (Function.update pa j (stifle hg hS (x j)))).1.entries :=
          fun e he => ih'.1 (List.mem_append_left _ he)
        refine ⟨hsub, fun y₁ y₂ hy₁ hy₂ Q hQ => ?_⟩
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | hQrest
        · have hent1 : MatchesEntries st.entries y₁ := fun e he => hy₁ e (hsub he)
          have hent2 : MatchesEntries st.entries y₂ := fun e he => hy₂ e (hsub he)
          have hlast1 : (rowReduce st Q).1 ⬝ᵥ y₁ = (rowReduce st Q).2.1 :=
            hy₁ ⟨(rowReduce st Q).1, (rowReduce st Q).2.1, some j⟩
              (ih'.1 (by simp [st₂, st₁, pushMarkedState_entries, ans']))
          have hlast2 : (rowReduce st Q).1 ⬝ᵥ y₂ = (rowReduce st Q).2.1 :=
            hy₂ ⟨(rowReduce st Q).1, (rowReduce st Q).2.1, some j⟩
              (ih'.1 (by simp [st₂, st₁, pushMarkedState_entries, ans']))
          rw [(claim14_rowReduce hst Q y₁ hent1).2, (claim14_rowReduce hst Q y₂ hent2).2,
            hlast1, hlast2]
        · exact ih'.2 y₁ y₂ hy₁ hy₂ Q hQrest
      · have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt' := hnq j' hj'
            simp only [st₁, pushMarkedState_mark, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState_mark, pushMarkedState_queried, hne] using hnq j' hj'
        have ih' := ih st₁ hst₁ hnq₁ pa
        have hsub : st.entries ⊆ (nonAdaptReplay hk hg x rest st₁ hst₁ hnq₁ pa).1.entries :=
          fun e he => ih'.1 (List.mem_append_left _ he)
        refine ⟨hsub, fun y₁ y₂ hy₁ hy₂ Q hQ => ?_⟩
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | hQrest
        · have hent1 : MatchesEntries st.entries y₁ := fun e he => hy₁ e (hsub he)
          have hent2 : MatchesEntries st.entries y₂ := fun e he => hy₂ e (hsub he)
          have hlast1 : (rowReduce st Q).1 ⬝ᵥ y₁ = (rowReduce st Q).2.1 :=
            hy₁ ⟨(rowReduce st Q).1, (rowReduce st Q).2.1, some j⟩
              (ih'.1 (by simp [st₁, pushMarkedState_entries, ans']))
          have hlast2 : (rowReduce st Q).1 ⬝ᵥ y₂ = (rowReduce st Q).2.1 :=
            hy₂ ⟨(rowReduce st Q).1, (rowReduce st Q).2.1, some j⟩
              (ih'.1 (by simp [st₁, pushMarkedState_entries, ans']))
          rw [(claim14_rowReduce hst Q y₁ hent1).2, (claim14_rowReduce hst Q y₂ hent2).2,
            hlast1, hlast2]
        · exact ih'.2 y₁ y₂ hy₁ hy₂ Q hQrest

/-- Non-adaptive simulation construction (`Section 2.7`, `Theorem 21`): converts a non-adaptive
parity decision tree over `Fin n × Fin m` into a non-adaptive decision tree over `Fin n` making
at most `t.queries.card / k` queries. -/
noncomputable def nonAdaptSimDT {n m k : ℕ} {R : Type*} (hk : 1 ≤ k)
    {g : (Fin m → Bool) → Bool} (hg : Stifled k g)
    (t : NonAdaptivePDT (Fin n × Fin m) R) : NonAdaptiveDT (Fin n) R :=
  let hnq₀ : ∀ j ∉ (SimState.init n m).queried, ((SimState.init n m).mark j).card < k :=
    fun j _ => by
      simp only [SimState.init_mark, Finset.card_empty]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  let stF := nonAdaptState hk t.queries.toList (SimState.init n m) (validState_init k) hnq₀
  { queries := stF.queried
    out := fun v =>
      let xV : Fin n → Bool := fun j => if h : j ∈ stF.queried then v ⟨j, h⟩ else false
      let rep := nonAdaptReplay hk hg xV t.queries.toList (SimState.init n m)
        (validState_init k) hnq₀ (fun _ _ => none)
      let hinv := nonAdaptReplay_struct_and_valid hk hg t.queries.toList
        (SimState.init n m) (SimState.init n m) (validState_init k) (validState_init k)
        hnq₀ hnq₀ ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩ (fun _ _ => none) xV (paValid_init g xV)
      let yV := Classical.choose
        (claim17_completion hg rep.2.1.down hinv.2 xV (fun _ _ => rfl))
      t.eval yV }

/-- Correctness and query-count bound for `nonAdaptSimDT` (`Theorem 21`). -/
theorem nonAdaptSimDT_spec {n m k : ℕ} {R : Type*} (hk : 1 ≤ k)
    {g : (Fin m → Bool) → Bool} (hg : Stifled k g)
    (t : NonAdaptivePDT (Fin n × Fin m) R) :
    (∀ x : Fin n → Bool,
      ∃ y : Fin n × Fin m → Bool,
        (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
        t.eval y = (nonAdaptSimDT hk hg t).eval x) ∧
    (nonAdaptSimDT hk hg t).queries.card * k ≤ t.queries.card := by
  have hnq₀ : ∀ j ∉ (SimState.init n m).queried, ((SimState.init n m).mark j).card < k :=
    fun j _ => by
      simp only [SimState.init_mark, Finset.card_empty]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  let stF := nonAdaptState hk t.queries.toList (SimState.init n m) (validState_init k) hnq₀
  constructor
  · intro x
    let v : stF.queried → Bool := fun j => x j.1
    let xV : Fin n → Bool := fun j => if h : j ∈ stF.queried then v ⟨j, h⟩ else false
    let rep := nonAdaptReplay hk hg xV t.queries.toList (SimState.init n m)
      (validState_init k) hnq₀ (fun _ _ => none)
    have hinv := nonAdaptReplay_struct_and_valid hk hg t.queries.toList
      (SimState.init n m) (SimState.init n m) (validState_init k) (validState_init k)
      hnq₀ hnq₀ ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩ (fun _ _ => none) xV (paValid_init g xV)
    have hcompV := Classical.choose_spec
      (claim17_completion hg rep.2.1.down hinv.2 xV (fun _ _ => rfl))
    have hw : ∀ j ∈ rep.1.queried, x j = xV j := fun j hj => by
      have hj' : j ∈ stF.queried := by
        rw [hinv.1.2.2.2.2]
        exact hj
      simp [xV, v, hj']
    obtain ⟨y, hy, hent_y⟩ := claim17_completion hg rep.2.1.down hinv.2 x hw
    have hpar := (nonAdaptReplay_entries_prefix_and_parity hk hg xV t.queries.toList
      (SimState.init n m) (validState_init k) hnq₀ (fun _ _ => none)).2
    have hev : t.eval y = (nonAdaptSimDT hk hg t).eval x := by
      rw [NonAdaptivePDT.eval_def, NonAdaptiveDT.eval_def]
      dsimp only [nonAdaptSimDT]
      rw [NonAdaptivePDT.eval_def]
      congr 1
      ext P
      exact hpar y _ hent_y hcompV.2 P.1 (Finset.mem_toList.mpr P.2)
    exact ⟨y, hy, hev⟩
  · have hss := (nonAdaptReplay_struct_and_valid hk hg t.queries.toList
      (SimState.init n m) (SimState.init n m) (validState_init k) (validState_init k)
      hnq₀ hnq₀ ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩ (fun _ _ => none) (fun _ => false)
      (paValid_init g (fun _ => false))).1
    let rep := nonAdaptReplay hk hg (fun _ => false) t.queries.toList (SimState.init n m)
      (validState_init k) hnq₀ (fun _ _ => none)
    have hq : stF.queried.card * k ≤ stF.entries.length := by
      rw [hss.2.2.2.2, hss.1]
      exact queried_card_mul_le_entries_length rep.2.1.down
    have hlen : stF.entries.length ≤ (SimState.init n m).entries.length + t.queries.toList.length :=
      nonAdaptState_entries_length_le hk t.queries.toList (SimState.init n m)
        (validState_init k) hnq₀
    have hcard : t.queries.toList.length = t.queries.card := Finset.length_toList _
    change stF.queried.card * k ≤ t.queries.card
    exact hq.trans (hlen.trans (by simp [hcard]))

end Papers.lipics_itcs_2023_33
