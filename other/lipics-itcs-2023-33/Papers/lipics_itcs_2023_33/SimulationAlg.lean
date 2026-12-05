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

public import Papers.lipics_itcs_2023_33.Simulation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Adaptive Simulation Trees (`Sections 2.5 - 2.6`)

This module formalizes Algorithm 1 (`simBuildDT`), the potential-based depth and leaf-count
analyses (`Theorem 2`, `Theorem 4`, `Observation 18`, `Observation 19`), and parity-constraint
simulation for subspace decision trees (`Theorem 3`) from "Lifting to Parity Decision Trees via
Stifling" (`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`).
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Finset

/-! ### Potential Accounting on `SimState` -/

/-- Total number of marks across all blocks in a simulation state. -/
@[expose] def markedTotal {n m : ℕ} (st : SimState n m) : ℕ :=
  ∑ j : Fin n, (st.mark j).card

/-- For any valid state, `markedTotal st ≤ st.entries.length`. -/
theorem markedTotal_le_entries_length {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) : markedTotal st ≤ st.entries.length := by
  classical
  have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin n)),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin n)), j₁ ≠ j₂ →
      Disjoint (st.mark j₁) (st.mark j₂) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hlt := hst.mark_lt j₁ i hi₁
    have hm₁ := (hst.mark_spec i hlt j₁).mp hi₁
    have hm₂ := (hst.mark_spec i hlt j₂).mp hi₂
    rw [hm₁] at hm₂
    exact hne (Option.some.inj hm₂)
  have hsub : Finset.univ.biUnion st.mark ⊆ Finset.range st.entries.length := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨j, _, hij⟩ := hi
    exact Finset.mem_range.mpr (hst.mark_lt j i hij)
  calc
    markedTotal st = (Finset.univ.biUnion st.mark).card :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.range st.entries.length).card := Finset.card_le_card hsub
    _ = st.entries.length := Finset.card_range _

/-- Total marks on blocks that have not yet been queried (`extraMarks`). -/
@[expose] def extraMarks {n m : ℕ} (st : SimState n m) : ℕ :=
  ∑ j ∈ Finset.univ \ st.queried, (st.mark j).card

theorem extraMarks_init (n m : ℕ) : extraMarks (SimState.init n m) = 0 := by
  simp only [extraMarks, SimState.init_queried, SimState.init_mark, Finset.sdiff_empty,
    Finset.card_empty, Finset.sum_const_zero]

theorem extraMarks_pushUnmarked {n m : ℕ} (st : SimState n m) (P : Fin n × Fin m → Bool)
    (ans' : Bool) :
    extraMarks
      { entries := st.entries ++ [⟨P, ans', none⟩]
        mark := st.mark
        free := st.free
        queried := st.queried } = extraMarks st := rfl

theorem extraMarks_pushMarked {n m : ℕ} (st : SimState n m) (P : Fin n × Fin m → Bool)
    (ans' : Bool) {j : Fin n} (hj_nq : j ∉ st.queried) (hidx : st.entries.length ∉ st.mark j) :
    extraMarks
      { entries := st.entries ++ [⟨P, ans', some j⟩]
        mark := Function.update st.mark j (insert st.entries.length (st.mark j))
        free := st.free
        queried := st.queried } = extraMarks st + 1 := by
  classical
  have hj_mem : j ∈ Finset.univ \ st.queried := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_nq⟩
  simp only [extraMarks]
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase (s := Finset.univ \ st.queried)
    (fun j' => (st.mark j').card) hj_mem]
  have hsum : ∑ x ∈ (Finset.univ \ st.queried).erase j,
      (Function.update st.mark j (insert st.entries.length (st.mark j)) x).card =
      ∑ x ∈ (Finset.univ \ st.queried).erase j, (st.mark x).card := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hsum, Function.update_self, Finset.card_insert_of_notMem hidx]
  omega

theorem extraMarks_pushAndShrink {n m k : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) {j : Fin n} (hj_nq : j ∉ st.queried)
    (hcard : (st.mark j).card + 1 = k) (newFree : Finset (Fin m)) :
    extraMarks
      { entries := st.entries ++ [⟨P, ans', some j⟩]
        mark := Function.update st.mark j (insert st.entries.length (st.mark j))
        free := Function.update st.free j newFree
        queried := insert j st.queried } + (k - 1) = extraMarks st := by
  classical
  have hj_mem : j ∈ Finset.univ \ st.queried := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_nq⟩
  have hsdiff : Finset.univ \ insert j st.queried = (Finset.univ \ st.queried).erase j := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, Finset.mem_erase]
    tauto
  simp only [extraMarks, hsdiff]
  have hsum : ∑ x ∈ (Finset.univ \ st.queried).erase j,
      (Function.update st.mark j (insert st.entries.length (st.mark j)) x).card =
      ∑ x ∈ (Finset.univ \ st.queried).erase j, (st.mark x).card := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hsum, ← Finset.add_sum_erase (s := Finset.univ \ st.queried) (fun x => (st.mark x).card)
    hj_mem]
  omega

/-- State transition pushing an unmarked reduced parity entry onto `st`. -/
@[expose] noncomputable def pushUnmarkedState {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) : SimState n m :=
  { entries := st.entries ++ [⟨(rowReduce st P).1, ans', none⟩]
    mark := st.mark
    free := st.free
    queried := st.queried }

theorem pushUnmarkedState_entries {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) :
    (pushUnmarkedState st P ans').entries = st.entries ++ [⟨(rowReduce st P).1, ans', none⟩] :=
  rfl

theorem pushUnmarkedState_mark {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) :
    (pushUnmarkedState st P ans').mark = st.mark := rfl

theorem pushUnmarkedState_free {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) :
    (pushUnmarkedState st P ans').free = st.free := rfl

theorem pushUnmarkedState_queried {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) :
    (pushUnmarkedState st P ans').queried = st.queried := rfl

@[simp] theorem extraMarks_pushUnmarkedState {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) :
    extraMarks (pushUnmarkedState st P ans') = extraMarks st := rfl

/-- State transition pushing a marked reduced parity entry onto `st`. -/
@[expose] noncomputable def pushMarkedState {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) : SimState n m :=
  { entries := st.entries ++ [⟨(rowReduce st P).1, ans', some j⟩]
    mark := Function.update st.mark j (insert st.entries.length (st.mark j))
    free := st.free
    queried := st.queried }

theorem pushMarkedState_entries {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) :
    (pushMarkedState st P ans' j).entries =
      st.entries ++ [⟨(rowReduce st P).1, ans', some j⟩] :=
  rfl

theorem pushMarkedState_mark {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) :
    (pushMarkedState st P ans' j).mark =
      Function.update st.mark j (insert st.entries.length (st.mark j)) :=
  rfl

theorem pushMarkedState_free {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) :
    (pushMarkedState st P ans' j).free = st.free := rfl

theorem pushMarkedState_queried {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) :
    (pushMarkedState st P ans' j).queried = st.queried := rfl

theorem extraMarks_pushMarked_shrink {n m k : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) (ans' : Bool) {j : Fin n} (hj_nq : j ∉ st.queried)
    (hcard : (st.mark j).card + 1 = k) (newFree : Finset (Fin m)) :
    extraMarks
      { entries := (pushMarkedState st P ans' j).entries
        mark := (pushMarkedState st P ans' j).mark
        free := Function.update (pushMarkedState st P ans' j).free j newFree
        queried := insert j (pushMarkedState st P ans' j).queried } + k =
      extraMarks st + 1 := by
  have h := extraMarks_pushAndShrink st (rowReduce st P).1 ans' hj_nq hcard newFree
  dsimp only [pushMarkedState] at *
  omega

private theorem mark_card_pushMarked_self {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) :
    ((pushMarkedState st P ans' j).mark j).card = (st.mark j).card + 1 := by
  have hidx : st.entries.length ∉ st.mark j := fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
  simp [pushMarkedState, Finset.card_insert_of_notMem hidx]

private theorem hnq_pushMarked {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) (hnq : ∀ j' ∉ st.queried, (st.mark j').card < k)
    (P : Fin n × Fin m → Bool) (ans' : Bool) {j : Fin n} (hcard : (st.mark j).card + 1 ≠ k) :
    ∀ j' ∉ (pushMarkedState st P ans' j).queried,
      ((pushMarkedState st P ans' j).mark j').card < k := by
  intro j' hj'
  rcases eq_or_ne j' j with rfl | hne
  · have hlt := hnq j' hj'
    rw [mark_card_pushMarked_self hst]
    omega
  · simpa [pushMarkedState, hne] using hnq j' hj'

private theorem hnq_pushMarked_shrink {n m k : ℕ} {st : SimState n m}
    (hnq : ∀ j' ∉ st.queried, (st.mark j').card < k)
    (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) (S : Finset (Fin m)) :
    let st₁ := pushMarkedState st P ans' j
    let st₂ : SimState n m :=
      { entries := st₁.entries, mark := st₁.mark,
        free := Function.update st₁.free j S, queried := insert j st₁.queried }
    ∀ j' ∉ st₂.queried, (st₂.mark j').card < k := by
  intro st₁ st₂ j' hj'
  rcases eq_or_ne j' j with rfl | hne
  · exact absurd (Finset.mem_insert_self j' _) hj'
  · simpa [st₂, st₁, pushMarkedState, hne] using hnq j' (fun h => hj' (Finset.mem_insert_of_mem h))

/-! ### Algorithm 1: Adaptive PDT Simulation (`Section 2.5`) -/

/-- Branch-choice rule used to prove `Theorem 2` by always entering the smaller subtree. -/
@[expose] def sizeChoose {ι R : Type*} (t₀ t₁ : ParityDecisionTree ι R) : Bool :=
  decide (t₁.leafCount < t₀.leafCount)

theorem leafCount_sizeChoose_le {ι R : Type*} (P : ι → Bool)
    (t₀ t₁ : ParityDecisionTree ι R) :
    2 * (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount ≤
      (DecisionTree.node P t₀ t₁).leafCount := by
  simp only [sizeChoose, DecisionTree.leafCount]
  by_cases h : decide (t₁.leafCount < t₀.leafCount) = true
  · have hlt : t₁.leafCount < t₀.leafCount := of_decide_eq_true h
    simp [h]
    omega
  · have hge : t₀.leafCount ≤ t₁.leafCount := Nat.le_of_not_lt (by simpa using h)
    simp [h]
    omega

/-- `Algorithm 1`: compile a parity decision tree over `Fin n × Fin m` into an ordinary decision
tree over `Fin n`, parameterized by the branch-choice rule `choose` on marked queries. -/
noncomputable def simBuildDT {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (choose : ParityDecisionTree (Fin n × Fin m) R →
      ParityDecisionTree (Fin n × Fin m) R → Bool) :
    ParityDecisionTree (Fin n × Fin m) R →
    (st : SimState n m) → ValidState k st → (∀ j ∉ st.queried, (st.mark j).card < k) →
    (Fin n → PartialAssignment (Fin m)) → DecisionTree (Fin n) R
  | .leaf r, _, _, _, _ => .leaf r
  | .node P t₀ t₁, st, hst, hnq, pa =>
    let res := rowReduce st P
    match hmark : res.2.2 with
    | none =>
      let ans' := evalOnPa pa res.1
      let st' := pushUnmarkedState st P ans'
      have hst' : ValidState k st' := hst.pushUnmarked ans' hmark
      if ans' + res.2.1 then
        simBuildDT hg choose t₁ st' hst' hnq pa
      else
        simBuildDT hg choose t₀ st' hst' hnq pa
    | some j =>
      let ansP := choose t₀ t₁
      let ans' := ansP + res.2.1
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let st₁ := pushMarkedState st P ans' j
      have hst₁ : ValidState k st₁ := hst.pushMarked ans' hmark hlt_k
      if hcard : (st.mark j).card + 1 = k then
        let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState, Finset.card_insert_of_notMem hidx] using hcard
        have hS : S.card ≤ k := by
          rw [card_findVars hv, Fintype.card_coe]
          exact hm_eq.le
        let st₂ : SimState n m :=
          { entries := st₁.entries
            mark := st₁.mark
            free := Function.update st₁.free j S
            queried := insert j st₁.queried }
        have hst₂ : ValidState k st₂ := hst₁.shrinkBlock hj_nq hm_eq
        have hnq₂ : ∀ j' ∉ st₂.queried, (st₂.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · exact absurd (Finset.mem_insert_self j' _) hj'
          · have hj'_nq : j' ∉ st.queried := fun h => hj' (Finset.mem_insert_of_mem h)
            simpa [st₂, st₁, pushMarkedState, hne] using hnq j' hj'_nq
        .node j
          (if ansP then
            simBuildDT hg choose t₁ st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS false))
          else
            simBuildDT hg choose t₀ st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS false)))
          (if ansP then
            simBuildDT hg choose t₁ st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS true))
          else
            simBuildDT hg choose t₀ st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS true)))
      else
        have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt' := hnq j' hj'
            simp only [st₁, pushMarkedState, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState, hne] using hnq j' hj'
        if ansP then
          simBuildDT hg choose t₁ st₁ hst₁ hnq₁ pa
        else
          simBuildDT hg choose t₀ st₁ hst₁ hnq₁ pa

/-- Correctness of `simBuildDT` (`Observation 18` / `Claim 17` combined with `Claim 14`). -/
theorem simBuildDT_correct {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (choose : ParityDecisionTree (Fin n × Fin m) R →
      ParityDecisionTree (Fin n × Fin m) R → Bool)
    (t : ParityDecisionTree (Fin n × Fin m) R) (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k)
    (pa : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool)
    (hpa : PaValid g st pa x) :
    ∃ y : Fin n × Fin m → Bool,
      (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
      MatchesEntries st.entries y ∧
      pdtEval t y = (simBuildDT hg choose t st hst hnq pa).eval x := by
  induction t generalizing st pa with
  | leaf r =>
    obtain ⟨y, hy, hent⟩ := claim17_completion hg hst hpa x (fun _ _ => rfl)
    exact ⟨y, hy, hent, rfl⟩
  | node P t₀ t₁ ih₀ ih₁ =>
    let res := rowReduce st P
    have ih_child : ∀ (ansP : Bool) (st' : SimState n m) (hst' : ValidState k st')
        (hnq' : ∀ j ∉ st'.queried, (st'.mark j).card < k)
        (pa' : Fin n → PartialAssignment (Fin m)),
        PaValid g st' pa' x →
        ∃ y : Fin n × Fin m → Bool,
          (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
          MatchesEntries st'.entries y ∧
          (cond ansP (pdtEval t₁ y) (pdtEval t₀ y) =
            (if ansP then simBuildDT hg choose t₁ st' hst' hnq' pa'
              else simBuildDT hg choose t₀ st' hst' hnq' pa').eval x) := by
      intro ansP st' hst' hnq' pa' hpa'
      cases ansP
      · simpa using ih₀ st' hst' hnq' pa' hpa'
      · simpa using ih₁ st' hst' hnq' pa' hpa'
    rw [simBuildDT]
    dsimp only
    split
    · next hmark =>
      let ans' := evalOnPa pa res.1
      let ansP := ans' + res.2.1
      let st' := pushUnmarkedState st P ans'
      have hst' := hst.pushUnmarked ans' hmark
      have hpa' : PaValid g st' pa x := hpa.pushUnmarked P
      obtain ⟨y, hy, hent', hev⟩ := ih_child ansP st' hst' hnq pa hpa'
      have hent : MatchesEntries st.entries y := fun e he =>
        hent' e (List.mem_append_left _ he)
      have hlast : res.1 ⬝ᵥ y = ans' :=
        hent' ⟨res.1, ans', none⟩ (by simp [st', pushUnmarkedState, res])
      have h14 := (claim14_rowReduce hst P y hent).2
      have hPy : P ⬝ᵥ y = ansP := by
        dsimp only [res, ansP] at h14 hlast ⊢
        rw [h14, hlast]
      refine ⟨y, hy, hent, ?_⟩
      rw [pdtEval_node, hPy]
      exact hev
    · next j hmark =>
      let ansP := choose t₀ t₁
      let ans' := ansP + res.2.1
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let st₁ := pushMarkedState st P ans' j
      have hst₁ := hst.pushMarked ans' hmark hlt_k
      have hpa₁ : PaValid g st₁ pa x := hpa.pushMarked P ans' j
      by_cases hcard : (st.mark j).card + 1 = k
      · simp only [eq_true hcard, ↓reduceDIte]
        let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState, Finset.card_insert_of_notMem hidx] using hcard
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
            simpa [st₂, st₁, pushMarkedState, hne] using hnq j' hj'_nq
        have hpa₂_raw := hpa₁.shrinkBlock hg hst₁ hj_nq hm_eq
        cases hxj : x j
        · have hpa₂ : PaValid g st₂ (Function.update pa j (stifle hg hS false)) x := by
            dsimp only [st₂, hv, S, st₁, pushMarkedState]
            simpa [hxj] using hpa₂_raw
          obtain ⟨y, hy, hent', hev⟩ := ih_child ansP st₂ hst₂ hnq₂ _ hpa₂
          have hent : MatchesEntries st.entries y := fun e he =>
            hent' e (List.mem_append_left _ he)
          have hlast : res.1 ⬝ᵥ y = ans' :=
            hent' ⟨res.1, ans', some j⟩ (by simp [st₂, st₁, pushMarkedState, res])
          have h14 := (claim14_rowReduce hst P y hent).2
          have hPy : P ⬝ᵥ y = ansP := by
            dsimp only [res, ans'] at h14 hlast ⊢
            rw [h14, hlast]
            cases ansP <;> cases (rowReduce st P).2.1 <;> decide
          refine ⟨y, hy, hent, ?_⟩
          rw [pdtEval_node, hPy, DecisionTree.eval_node, hxj, Bool.cond_false]
          exact hev
        · have hpa₂ : PaValid g st₂ (Function.update pa j (stifle hg hS true)) x := by
            dsimp only [st₂, hv, S, st₁, pushMarkedState]
            simpa [hxj] using hpa₂_raw
          obtain ⟨y, hy, hent', hev⟩ := ih_child ansP st₂ hst₂ hnq₂ _ hpa₂
          have hent : MatchesEntries st.entries y := fun e he =>
            hent' e (List.mem_append_left _ he)
          have hlast : res.1 ⬝ᵥ y = ans' :=
            hent' ⟨res.1, ans', some j⟩ (by simp [st₂, st₁, pushMarkedState, res])
          have h14 := (claim14_rowReduce hst P y hent).2
          have hPy : P ⬝ᵥ y = ansP := by
            dsimp only [res, ans'] at h14 hlast ⊢
            rw [h14, hlast]
            cases ansP <;> cases (rowReduce st P).2.1 <;> decide
          refine ⟨y, hy, hent, ?_⟩
          rw [pdtEval_node, hPy, DecisionTree.eval_node, hxj, Bool.cond_true]
          exact hev
      · simp only [eq_false hcard, ↓reduceDIte]
        have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt_j : (st.mark j').card < k := hlt_k
            have hcard_j : (st.mark j').card + 1 ≠ k := hcard
            simp only [st₁, pushMarkedState, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState, hne] using hnq j' hj'
        obtain ⟨y, hy, hent', hev⟩ := ih_child ansP st₁ hst₁ hnq₁ pa hpa₁
        have hent : MatchesEntries st.entries y := fun e he =>
          hent' e (List.mem_append_left _ he)
        have hlast : res.1 ⬝ᵥ y = ans' :=
          hent' ⟨res.1, ans', some j⟩ (by simp [st₁, pushMarkedState, res])
        have h14 := (claim14_rowReduce hst P y hent).2
        have hPy : P ⬝ᵥ y = ansP := by
          dsimp only [res, ans'] at h14 hlast ⊢
          rw [h14, hlast]
          cases ansP <;> cases (rowReduce st P).2.1 <;> decide
        refine ⟨y, hy, hent, ?_⟩
        rw [pdtEval_node, hPy]
        exact hev

private theorem pushMarked_shrink_bounds {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) (hnq : ∀ j' ∉ st.queried, (st.mark j').card < k)
    (P : Fin n × Fin m → Bool) (ans' : Bool) {j : Fin n}
    (hmark : (rowReduce st P).2.2 = some j) (hj_nq : j ∉ st.queried)
    (hcard : (st.mark j).card + 1 = k) :
    let st₁ := pushMarkedState st P ans' j
    let hst₁ := hst.pushMarked ans' hmark (hnq j hj_nq)
    let S := findVars (linearIndependent_validBlockBasisVecs hst₁ hj_nq)
    let st₂ : SimState n m :=
      { entries := st₁.entries, mark := st₁.mark,
        free := Function.update st₁.free j S, queried := insert j st₁.queried }
    S.card ≤ k ∧ ValidState k st₂ ∧ (∀ j' ∉ st₂.queried, (st₂.mark j').card < k) ∧
      extraMarks st₂ + k = extraMarks st + 1 := by
  intro st₁ hst₁ S st₂
  have hm_eq : (st₁.mark j).card = k := (mark_card_pushMarked_self hst P ans' j).trans hcard
  have hS : S.card ≤ k := by
    rw [card_findVars (linearIndependent_validBlockBasisVecs hst₁ hj_nq), Fintype.card_coe]
    exact hm_eq.le
  exact ⟨hS, hst₁.shrinkBlock hj_nq hm_eq, hnq_pushMarked_shrink hnq P ans' j S,
    extraMarks_pushMarked_shrink st P ans' hj_nq hcard S⟩

/-- Depth bound for `simBuildDT` (`Observation 19` / `Theorem 4`). -/
theorem simBuildDT_depth_mul_le {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (choose : ParityDecisionTree (Fin n × Fin m) R →
      ParityDecisionTree (Fin n × Fin m) R → Bool)
    (t : ParityDecisionTree (Fin n × Fin m) R) (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k)
    (pa : Fin n → PartialAssignment (Fin m)) :
    (simBuildDT hg choose t st hst hnq pa).depth * k ≤ t.depth + extraMarks st := by
  induction t generalizing st pa with
  | leaf r =>
    simp [simBuildDT]
  | node P t₀ t₁ ih₀ ih₁ =>
    have ih_child : ∀ (ansP : Bool) (st' : SimState n m) (hst' : ValidState k st')
        (hnq' : ∀ j ∉ st'.queried, (st'.mark j).card < k)
        (pa' : Fin n → PartialAssignment (Fin m)),
        (if ansP then simBuildDT hg choose t₁ st' hst' hnq' pa'
          else simBuildDT hg choose t₀ st' hst' hnq' pa').depth * k ≤
          max t₀.depth t₁.depth + extraMarks st' := by
      intro ansP st' hst' hnq' pa'
      cases ansP
      · exact (ih₀ st' hst' hnq' pa').trans (Nat.add_le_add_right (le_max_left _ _) _)
      · exact (ih₁ st' hst' hnq' pa').trans (Nat.add_le_add_right (le_max_right _ _) _)
    rw [simBuildDT]
    dsimp only
    split
    · next hmark =>
      have h1 := ih_child (evalOnPa pa (rowReduce st P).1 + (rowReduce st P).2.1)
        (pushUnmarkedState st P (evalOnPa pa (rowReduce st P).1)) (hst.pushUnmarked _ hmark) hnq pa
      rw [extraMarks_pushUnmarkedState] at h1
      simpa only [DecisionTree.depth_node] using h1.trans (by omega)
    · next j hmark =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hidx : st.entries.length ∉ st.mark j :=
        fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
      by_cases hcard : (st.mark j).card + 1 = k
      · simp only [eq_true hcard, ↓reduceDIte]
        let ans' := choose t₀ t₁ + (rowReduce st P).2.1
        obtain ⟨hS, hst₂, hnq₂, hex'⟩ :=
          pushMarked_shrink_bounds hst hnq P ans' hmark hj_nq hcard
        have hF := ih_child (choose t₀ t₁) _ hst₂ hnq₂ (Function.update pa j (stifle hg hS false))
        have hT := ih_child (choose t₀ t₁) _ hst₂ hnq₂ (Function.update pa j (stifle hg hS true))
        simp only [DecisionTree.depth_node, Nat.add_mul, Nat.one_mul, max_mul]
        refine (Nat.add_le_add_right (max_le hF hT) k).trans ?_
        omega
      · simp only [eq_false hcard, ↓reduceDIte]
        let ans' := choose t₀ t₁ + (rowReduce st P).2.1
        let st₁ := pushMarkedState st P ans' j
        have hst₁ := hst.pushMarked ans' hmark (hnq j hj_nq)
        have hnq₁ := hnq_pushMarked hst hnq P ans' hcard
        have hex := extraMarks_pushMarked st (rowReduce st P).1 ans' hj_nq hidx
        have h1 := ih_child (choose t₀ t₁) st₁ hst₁ hnq₁ pa
        refine h1.trans ?_
        have hex₁ : extraMarks st₁ = extraMarks st + 1 := hex
        simp only [DecisionTree.depth_node]
        omega

/-- Leaf-count bound for `simBuildDT` with `sizeChoose` (`Theorem 2`). -/
theorem simBuildDT_two_pow_depth_mul_le {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (t : ParityDecisionTree (Fin n × Fin m) R)
    (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k)
    (pa : Fin n → PartialAssignment (Fin m)) :
    2 ^ ((simBuildDT hg sizeChoose t st hst hnq pa).depth * k) ≤
      t.leafCount * 2 ^ extraMarks st := by
  induction t generalizing st pa with
  | leaf r =>
    simp only [simBuildDT, DecisionTree.depth_leaf, zero_mul, pow_zero,
      DecisionTree.leafCount, one_mul]
    exact Nat.one_le_two_pow
  | node P t₀ t₁ ih₀ ih₁ =>
    have ih_child : ∀ (st' : SimState n m) (hst' : ValidState k st')
        (hnq' : ∀ j ∉ st'.queried, (st'.mark j).card < k)
        (pa' : Fin n → PartialAssignment (Fin m)),
        2 ^ ((if sizeChoose t₀ t₁ then simBuildDT hg sizeChoose t₁ st' hst' hnq' pa'
          else simBuildDT hg sizeChoose t₀ st' hst' hnq' pa').depth * k) ≤
          (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount * 2 ^ extraMarks st' := by
      intro st' hst' hnq' pa'
      cases hch : sizeChoose t₀ t₁
      · simpa [hch] using ih₀ st' hst' hnq' pa'
      · simpa [hch] using ih₁ st' hst' hnq' pa'
    have h2leaf := leafCount_sizeChoose_le P t₀ t₁
    rw [simBuildDT]
    dsimp only
    split
    · next hmark =>
      cases h : evalOnPa pa (rowReduce st P).1 + (rowReduce st P).2.1
      · have h1' := ih₀ (pushUnmarkedState st P (evalOnPa pa (rowReduce st P).1))
          (hst.pushUnmarked _ hmark) hnq pa
        rw [extraMarks_pushUnmarkedState] at h1'
        have hl : t₀.leafCount ≤ (DecisionTree.node P t₀ t₁).leafCount := by
          simp [DecisionTree.leafCount]
        simpa [h] using h1'.trans (Nat.mul_le_mul_right _ hl)
      · have h1' := ih₁ (pushUnmarkedState st P (evalOnPa pa (rowReduce st P).1))
          (hst.pushUnmarked _ hmark) hnq pa
        rw [extraMarks_pushUnmarkedState] at h1'
        have hl : t₁.leafCount ≤ (DecisionTree.node P t₀ t₁).leafCount := by
          simp [DecisionTree.leafCount]
        simpa [h] using h1'.trans (Nat.mul_le_mul_right _ hl)
    · next j hmark =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hidx : st.entries.length ∉ st.mark j :=
        fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
      by_cases hcard : (st.mark j).card + 1 = k
      · simp only [eq_true hcard, ↓reduceDIte]
        let ans' := sizeChoose t₀ t₁ + (rowReduce st P).2.1
        obtain ⟨hS, hst₂, hnq₂, hex'⟩ :=
          pushMarked_shrink_bounds hst hnq P ans' hmark hj_nq hcard
        have hF := ih_child _ hst₂ hnq₂ (Function.update pa j (stifle hg hS false))
        have hT := ih_child _ hst₂ hnq₂ (Function.update pa j (stifle hg hS true))
        simp only [DecisionTree.depth_node, Nat.add_mul, Nat.one_mul, max_mul, pow_add]
        have hmono : Monotone (fun d : ℕ => 2 ^ d) :=
          fun _ _ h => Nat.pow_le_pow_right (by decide) h
        rw [hmono.map_max]
        refine (Nat.mul_le_mul_right (2 ^ k) (max_le hF hT)).trans ?_
        calc
          ((if sizeChoose t₀ t₁ then t₁ else t₀).leafCount * 2 ^ extraMarks _) * 2 ^ k
            = (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount * 2 ^ (extraMarks _ + k) := by
              rw [mul_assoc, ← pow_add]
          _ = (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount * 2 ^ (extraMarks st + 1) := by
              rw [hex']
          _ = (2 * (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount) * 2 ^ extraMarks st := by
              rw [pow_succ]; ring
          _ ≤ (DecisionTree.node P t₀ t₁).leafCount * 2 ^ extraMarks st :=
              Nat.mul_le_mul_right _ h2leaf
      · simp only [eq_false hcard, ↓reduceDIte]
        let ans' := sizeChoose t₀ t₁ + (rowReduce st P).2.1
        let st₁ := pushMarkedState st P ans' j
        have hst₁ := hst.pushMarked ans' hmark (hnq j hj_nq)
        have hnq₁ := hnq_pushMarked hst hnq P ans' hcard
        have hex : extraMarks st₁ = extraMarks st + 1 :=
          extraMarks_pushMarked st (rowReduce st P).1 ans' hj_nq hidx
        have h1 := ih_child st₁ hst₁ hnq₁ pa
        refine h1.trans ?_
        rw [hex]
        calc
          (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount * 2 ^ (extraMarks st + 1)
            = (2 * (if sizeChoose t₀ t₁ then t₁ else t₀).leafCount) * 2 ^ extraMarks st := by
              rw [pow_succ]; ring
          _ ≤ (DecisionTree.node P t₀ t₁).leafCount * 2 ^ extraMarks st :=
              Nat.mul_le_mul_right _ h2leaf

/-! ### Parity-Constraint Protocols and Subspace Decision Tree Simulation (`Theorem 3`) -/

/-- A parity-constraint query protocol tree (`Section 2.6`): each node tests `⟨P, x⟩ = !wrongBit`,
branching to `ifWrong` when `⟨P, x⟩ = wrongBit` ("Wrong") and `ifRight` otherwise ("Right"). -/
inductive ConstraintTree (ι R : Type*) where
  /-- Output `r`. -/
  | leaf (r : R)
  /-- Test parity `P`, taking `ifWrong` when `⟨P, x⟩ = wrongBit`. -/
  | node (P : ι → Bool) (wrongBit : Bool) (ifRight ifWrong : ConstraintTree ι R)

namespace ConstraintTree

variable {ι R : Type*}

/-- Evaluation of a parity-constraint tree on input `x`. -/
@[expose] def eval [Fintype ι] : ConstraintTree ι R → (ι → Bool) → R
  | leaf r, _ => r
  | node P wrongBit ifRight ifWrong, x =>
    if P ⬝ᵥ x = wrongBit then ifWrong.eval x else ifRight.eval x

/-- Worst-case number of "Wrong" answers along any path. -/
@[expose] def wrongCost : ConstraintTree ι R → ℕ
  | leaf _ => 0
  | node _ _ ifRight ifWrong => max ifRight.wrongCost (ifWrong.wrongCost + 1)

end ConstraintTree

/-- Chain a list of parity constraints `(P, rightBit)` into a `ConstraintTree`, failing to
`ctFalse` on the first constraint where `⟨P, x⟩ ≠ rightBit` and proceeding to `ctTrue` if all
pass. -/
def listToConstraintTree {ι R : Type*} :
    List ((ι → Bool) × Bool) → ConstraintTree ι R → ConstraintTree ι R → ConstraintTree ι R
  | [], ctTrue, _ => ctTrue
  | (P, rightBit) :: rest, ctTrue, ctFalse =>
    .node P (!rightBit) (listToConstraintTree rest ctTrue ctFalse) ctFalse

theorem eval_listToConstraintTree {ι R : Type*} [Fintype ι] (L : List ((ι → Bool) × Bool))
    (ctTrue ctFalse : ConstraintTree ι R) (x : ι → Bool) :
    (listToConstraintTree L ctTrue ctFalse).eval x =
      if ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 then ctTrue.eval x else ctFalse.eval x := by
  classical
  induction L with
  | nil => simp [listToConstraintTree]
  | cons p rest ih =>
    rcases p with ⟨P, rightBit⟩
    simp only [listToConstraintTree, ConstraintTree.eval, ih, List.mem_cons, forall_eq_or_imp]
    by_cases hP : P ⬝ᵥ x = rightBit
    · have hne : P ⬝ᵥ x ≠ !rightBit := by cases rightBit <;> simp_all
      simp [hP]
    · have heq : P ⬝ᵥ x = !rightBit := by cases rightBit <;> cases h : P ⬝ᵥ x <;> simp_all
      simp [heq]

theorem wrongCost_listToConstraintTree {ι R : Type*} (L : List ((ι → Bool) × Bool))
    (ctTrue ctFalse : ConstraintTree ι R) :
    (listToConstraintTree L ctTrue ctFalse).wrongCost ≤
      max ctTrue.wrongCost (ctFalse.wrongCost + 1) := by
  induction L with
  | nil => exact le_max_left _ _
  | cons p rest ih =>
    rcases p with ⟨P, rightBit⟩
    simp only [listToConstraintTree, ConstraintTree.wrongCost]
    exact max_le ih (le_max_right _ _)

/-- Convert a subspace decision tree into a parity-constraint tree without increasing cost
(`Section 2.6`). -/
noncomputable def sdtToConstraintTree {ι R : Type*} [Fintype ι] :
    SubspaceDecisionTree ι R → ConstraintTree ι R
  | .leaf r => .leaf r
  | .node A t₀ t₁ =>
    let L := Classical.choose (affineSubspace_eq_parity_constraints A)
    listToConstraintTree L (sdtToConstraintTree t₁) (sdtToConstraintTree t₀)

theorem eval_sdtToConstraintTree {ι R : Type*} [Fintype ι] (t : SubspaceDecisionTree ι R)
    (x : ι → Bool) : (sdtToConstraintTree t).eval x = t.eval x := by
  induction t with
  | leaf r => rfl
  | node A t₀ t₁ ih₀ ih₁ =>
    classical
    have hL := (Classical.choose_spec (affineSubspace_eq_parity_constraints A)).2 x
    simp only [sdtToConstraintTree, eval_listToConstraintTree, SubspaceDecisionTree.eval_node]
    rw [ih₀, ih₁]
    split_ifs with h₁ h₂ <;> simp_all

theorem wrongCost_sdtToConstraintTree {ι R : Type*} [Fintype ι] (t : SubspaceDecisionTree ι R) :
    (sdtToConstraintTree t).wrongCost ≤ t.depth := by
  induction t with
  | leaf r => rfl
  | node A t₀ t₁ ih₀ ih₁ =>
    simp only [sdtToConstraintTree, SubspaceDecisionTree.depth_node]
    refine (wrongCost_listToConstraintTree _ _ _).trans ?_
    exact max_le (ih₁.trans (Nat.le_succ_of_le (le_max_right _ _)))
      (Nat.add_le_add_right (ih₀.trans (le_max_left _ _)) 1)

/-- Simulation algorithm on parity-constraint trees (`Proof of Theorem 3`), always forcing marked
parities onto the "Wrong" branch. -/
noncomputable def simConstraintDT {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) :
    ConstraintTree (Fin n × Fin m) R →
    (st : SimState n m) → ValidState k st → (∀ j ∉ st.queried, (st.mark j).card < k) →
    (Fin n → PartialAssignment (Fin m)) → DecisionTree (Fin n) R
  | .leaf r, _, _, _, _ => .leaf r
  | .node P wrongBit ifRight ifWrong, st, hst, hnq, pa =>
    let res := rowReduce st P
    match hmark : res.2.2 with
    | none =>
      let ans' := evalOnPa pa res.1
      let ansP := ans' + res.2.1
      let st' := pushUnmarkedState st P ans'
      have hst' := hst.pushUnmarked ans' hmark
      if ansP = wrongBit then
        simConstraintDT hg ifWrong st' hst' hnq pa
      else
        simConstraintDT hg ifRight st' hst' hnq pa
    | some j =>
      let ansP := wrongBit
      let ans' := ansP + res.2.1
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let st₁ := pushMarkedState st P ans' j
      have hst₁ := hst.pushMarked ans' hmark hlt_k
      if hcard : (st.mark j).card + 1 = k then
        let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState, Finset.card_insert_of_notMem hidx] using hcard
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
            simpa [st₂, st₁, pushMarkedState, hne] using hnq j' hj'_nq
        .node j
          (simConstraintDT hg ifWrong st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS false)))
          (simConstraintDT hg ifWrong st₂ hst₂ hnq₂ (Function.update pa j (stifle hg hS true)))
      else
        have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt' := hnq j' hj'
            simp only [st₁, pushMarkedState, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState, hne] using hnq j' hj'
        simConstraintDT hg ifWrong st₁ hst₁ hnq₁ pa

/-- Correctness of `simConstraintDT` (`Proof of Theorem 3` / `Observation 18`). -/
theorem simConstraintDT_correct {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (ct : ConstraintTree (Fin n × Fin m) R)
    (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k)
    (pa : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool)
    (hpa : PaValid g st pa x) :
    ∃ y : Fin n × Fin m → Bool,
      (∀ j : Fin n, g (fun c => y (j, c)) = x j) ∧
      MatchesEntries st.entries y ∧
      ct.eval y = (simConstraintDT hg ct st hst hnq pa).eval x := by
  induction ct generalizing st pa with
  | leaf r =>
    obtain ⟨y, hy, hent⟩ := claim17_completion hg hst hpa x (fun _ _ => rfl)
    exact ⟨y, hy, hent, rfl⟩
  | node P wrongBit ifRight ifWrong ihR ihW =>
    rw [simConstraintDT]
    dsimp only
    split
    · next hmark =>
      let res := rowReduce st P
      let ans' := evalOnPa pa res.1
      let ansP := ans' + res.2.1
      let st' := pushUnmarkedState st P ans'
      have hst' := hst.pushUnmarked ans' hmark
      have hpa' := hpa.pushUnmarked P
      by_cases hwb : ansP = wrongBit
      · obtain ⟨y, hy, hent', hev⟩ := ihW st' hst' hnq pa hpa'
        have hent : MatchesEntries st.entries y := fun e he =>
          hent' e (List.mem_append_left _ he)
        have hlast : res.1 ⬝ᵥ y = ans' :=
          hent' ⟨res.1, ans', none⟩ (by simp [st', pushUnmarkedState, res])
        have h14 := (claim14_rowReduce hst P y hent).2
        have hPy : P ⬝ᵥ y = wrongBit := by
          rw [← hwb]
          dsimp only [res, ansP] at h14 hlast ⊢
          rw [h14, hlast]
        refine ⟨y, hy, hent, ?_⟩
        dsimp only [res, ans', ansP] at hwb
        split_ifs
        simpa [ConstraintTree.eval, hPy] using hev
      · obtain ⟨y, hy, hent', hev⟩ := ihR st' hst' hnq pa hpa'
        have hent : MatchesEntries st.entries y := fun e he =>
          hent' e (List.mem_append_left _ he)
        have hlast : res.1 ⬝ᵥ y = ans' :=
          hent' ⟨res.1, ans', none⟩ (by simp [st', pushUnmarkedState, res])
        have h14 := (claim14_rowReduce hst P y hent).2
        have hPy : P ⬝ᵥ y ≠ wrongBit := by
          intro heq
          apply hwb
          dsimp only [res, ansP] at h14 hlast ⊢
          rw [← heq, h14, hlast]
        refine ⟨y, hy, hent, ?_⟩
        dsimp only [res, ans', ansP] at hwb
        split_ifs
        simpa [ConstraintTree.eval, hPy] using hev
    · next j hmark =>
      let res := rowReduce st P
      let ansP := wrongBit
      let ans' := ansP + res.2.1
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hlt_k : (st.mark j).card < k := hnq j hj_nq
      let st₁ := pushMarkedState st P ans' j
      have hst₁ := hst.pushMarked ans' hmark hlt_k
      have hpa₁ := hpa.pushMarked P ans' j
      by_cases hcard : (st.mark j).card + 1 = k
      · simp only [eq_true hcard, ↓reduceDIte]
        let hv := linearIndependent_validBlockBasisVecs hst₁ hj_nq
        let S := findVars hv
        have hm_eq : (st₁.mark j).card = k := by
          have hidx : st.entries.length ∉ st.mark j :=
            fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
          simpa [st₁, pushMarkedState, Finset.card_insert_of_notMem hidx] using hcard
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
            simpa [st₂, st₁, pushMarkedState, hne] using hnq j' hj'_nq
        have hpa₂_raw := hpa₁.shrinkBlock hg hst₁ hj_nq hm_eq
        cases hxj : x j
        · have hpa₂ : PaValid g st₂ (Function.update pa j (stifle hg hS false)) x := by
            dsimp only [st₂, hv, S, st₁, pushMarkedState]
            simpa [hxj] using hpa₂_raw
          obtain ⟨y, hy, hent', hev⟩ := ihW st₂ hst₂ hnq₂ _ hpa₂
          have hent : MatchesEntries st.entries y := fun e he =>
            hent' e (List.mem_append_left _ he)
          have hlast : res.1 ⬝ᵥ y = ans' :=
            hent' ⟨res.1, ans', some j⟩ (by simp [st₂, st₁, pushMarkedState, res])
          have h14 := (claim14_rowReduce hst P y hent).2
          have hPy : P ⬝ᵥ y = wrongBit := by
            dsimp only [res, ans', ansP] at h14 hlast ⊢
            rw [h14, hlast]
            cases wrongBit <;> cases (rowReduce st P).2.1 <;> decide
          refine ⟨y, hy, hent, ?_⟩
          simpa [ConstraintTree.eval, hPy, DecisionTree.eval_node, hxj] using hev
        · have hpa₂ : PaValid g st₂ (Function.update pa j (stifle hg hS true)) x := by
            dsimp only [st₂, hv, S, st₁, pushMarkedState]
            simpa [hxj] using hpa₂_raw
          obtain ⟨y, hy, hent', hev⟩ := ihW st₂ hst₂ hnq₂ _ hpa₂
          have hent : MatchesEntries st.entries y := fun e he =>
            hent' e (List.mem_append_left _ he)
          have hlast : res.1 ⬝ᵥ y = ans' :=
            hent' ⟨res.1, ans', some j⟩ (by simp [st₂, st₁, pushMarkedState, res])
          have h14 := (claim14_rowReduce hst P y hent).2
          have hPy : P ⬝ᵥ y = wrongBit := by
            dsimp only [res, ans', ansP] at h14 hlast ⊢
            rw [h14, hlast]
            cases wrongBit <;> cases (rowReduce st P).2.1 <;> decide
          refine ⟨y, hy, hent, ?_⟩
          simpa [ConstraintTree.eval, hPy, DecisionTree.eval_node, hxj] using hev
      · simp only [eq_false hcard, ↓reduceDIte]
        have hnq₁ : ∀ j' ∉ st₁.queried, (st₁.mark j').card < k := by
          intro j' hj'
          rcases eq_or_ne j' j with rfl | hne
          · have hidx : st.entries.length ∉ st.mark j' :=
              fun hm => Nat.lt_irrefl _ (hst.mark_lt j' _ hm)
            have hlt_j : (st.mark j').card < k := hlt_k
            have hcard_j : (st.mark j').card + 1 ≠ k := hcard
            simp only [st₁, pushMarkedState, Function.update_self,
              Finset.card_insert_of_notMem hidx]
            omega
          · simpa [st₁, pushMarkedState, hne] using hnq j' hj'
        obtain ⟨y, hy, hent', hev⟩ := ihW st₁ hst₁ hnq₁ pa hpa₁
        have hent : MatchesEntries st.entries y := fun e he =>
          hent' e (List.mem_append_left _ he)
        have hlast : res.1 ⬝ᵥ y = ans' :=
          hent' ⟨res.1, ans', some j⟩ (by simp [st₁, pushMarkedState, res])
        have h14 := (claim14_rowReduce hst P y hent).2
        have hPy : P ⬝ᵥ y = wrongBit := by
          dsimp only [res, ans', ansP] at h14 hlast ⊢
          rw [h14, hlast]
          cases wrongBit <;> cases (rowReduce st P).2.1 <;> decide
        refine ⟨y, hy, hent, ?_⟩
        simpa [ConstraintTree.eval, hPy] using hev

/-- Depth bound for `simConstraintDT` (`Proof of Theorem 3`). -/
theorem simConstraintDT_depth_mul_le {n m k : ℕ} {R : Type*} {g : (Fin m → Bool) → Bool}
    (hg : Stifled k g) (ct : ConstraintTree (Fin n × Fin m) R)
    (st : SimState n m) (hst : ValidState k st)
    (hnq : ∀ j ∉ st.queried, (st.mark j).card < k)
    (pa : Fin n → PartialAssignment (Fin m)) :
    (simConstraintDT hg ct st hst hnq pa).depth * k ≤ ct.wrongCost + extraMarks st := by
  induction ct generalizing st pa with
  | leaf r =>
    simp [simConstraintDT]
  | node P wrongBit ifRight ifWrong ihR ihW =>
    rw [simConstraintDT]
    dsimp only
    split
    · next hmark =>
      by_cases hwb : evalOnPa pa (rowReduce st P).1 + (rowReduce st P).2.1 = wrongBit
      · simp only [eq_true hwb, ↓reduceIte]
        have h1 := ihW (pushUnmarkedState st P (evalOnPa pa (rowReduce st P).1))
          (hst.pushUnmarked _ hmark) hnq pa
        rw [extraMarks_pushUnmarkedState] at h1
        exact h1.trans (Nat.add_le_add_right (le_trans (Nat.le_succ _) (le_max_right _ _)) _)
      · simp only [eq_false hwb, ↓reduceIte]
        have h1 := ihR (pushUnmarkedState st P (evalOnPa pa (rowReduce st P).1))
          (hst.pushUnmarked _ hmark) hnq pa
        rw [extraMarks_pushUnmarkedState] at h1
        exact h1.trans (Nat.add_le_add_right (le_max_left _ _) _)
    · next j hmark =>
      have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hmark
      have hidx : st.entries.length ∉ st.mark j :=
        fun hm => Nat.lt_irrefl _ (hst.mark_lt j _ hm)
      by_cases hcard : (st.mark j).card + 1 = k
      · simp only [eq_true hcard, ↓reduceDIte]
        let ans' := wrongBit + (rowReduce st P).2.1
        obtain ⟨hS, hst₂, hnq₂, hex'⟩ :=
          pushMarked_shrink_bounds hst hnq P ans' hmark hj_nq hcard
        have hF := ihW _ hst₂ hnq₂ (Function.update pa j (stifle hg hS false))
        have hT := ihW _ hst₂ hnq₂ (Function.update pa j (stifle hg hS true))
        simp only [DecisionTree.depth_node, Nat.add_mul, Nat.one_mul, max_mul,
          ConstraintTree.wrongCost]
        refine (Nat.add_le_add_right (max_le hF hT) k).trans ?_
        omega
      · simp only [eq_false hcard, ↓reduceDIte]
        let ans' := wrongBit + (rowReduce st P).2.1
        let st₁ := pushMarkedState st P ans' j
        have hst₁ := hst.pushMarked ans' hmark (hnq j hj_nq)
        have hnq₁ := hnq_pushMarked hst hnq P ans' hcard
        have hex : extraMarks st₁ = extraMarks st + 1 :=
          extraMarks_pushMarked st (rowReduce st P).1 ans' hj_nq hidx
        have h1 := ihW st₁ hst₁ hnq₁ pa
        refine h1.trans ?_
        simp only [ConstraintTree.wrongCost]
        omega

end Papers.lipics_itcs_2023_33
