module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.SymmetricLineUpperCore

/-!
# Symmetric Line Growth Upper Bound: Alternating Row/Column Branching Exploration

This module constructs and analyzes the adaptive row/column branching exploration (`exploreTree`)
used in the general symmetric line-growth upper bound for $\mathcal{Z} = [0, r - 1]^2$ with $r
\ge 2$ and $\rho \ge r$:

1. Starting from the bottom row of an $m \times m$ grid of $(r - 1) \times (r - 1)$ lots
   (`initExploreState`), each generation inspects unstamped lots along active rows or columns,
   halting immediately once $\lfloor m / 5 \rfloor$ distinct lots are marked and otherwise
   doubling the frontier size up to $G = \lfloor \log_2 m \rfloor + 1$ generations.
2. Freshness and structural validity invariants (`StateInv`, `OptLotInv`, `freshWith_exploreTree`,
   `eval_exploreTree_lotsValid`) guarantee that every queried lot is fresh and every returned
   marked-lot list satisfies `LotsValid` with at least $\lfloor m / 5 \rfloor$ distinct lots of
   generation $\le G$.
3. Applying the adaptive Chernoff bound (`lotTree_chernoff_bound`) and leaf disintegration
   (`stateTree_leaf_union_bound`) yields the exponentially small failure probability bound
   `prob_exploreTree_eval_none_le`.

## Main declarations

- `Papers.arxiv_2305_04378.ExploreState`, `Papers.arxiv_2305_04378.GenOutcome`,
  `Papers.arxiv_2305_04378.initExploreState`, `Papers.arxiv_2305_04378.exploreTree`.
- `Papers.arxiv_2305_04378.StateInv`, `Papers.arxiv_2305_04378.stateInv_init`,
  `Papers.arxiv_2305_04378.OptLotInv`, `Papers.arxiv_2305_04378.freshWith_exploreTree`,
  `Papers.arxiv_2305_04378.eval_exploreTree_lotsValid`.
- `Papers.arxiv_2305_04378.measurableSet_stateTree_eval_none`,
  `Papers.arxiv_2305_04378.prob_exploreTree_eval_none_le`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-line-sym-upper}`, and `\label{fig-line-supercr}`
  (lines 1411–1582).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### Alternating row/column branching exploration (`StateTree`) -/

section BranchingExploration

/-- State maintained between generations of the alternating row/column branching exploration on an
$m \times m$ grid of $(r - 1) \times (r - 1)$ lots. -/
structure ExploreState where
  /-- Current generation index $g \ge 0$. -/
  gen : ℕ
  /-- Orientation of the current generation: `true` for row inspection, `false` for column
  inspection. -/
  isRow : Bool
  /-- Marked lots accumulated so far across all previous generations. -/
  marked : List MarkedLot
  /-- Row indices already inspected (stamped). -/
  inspectedRows : Finset ℕ
  /-- Column indices already inspected (stamped). -/
  inspectedCols : Finset ℕ
  /-- Active frontier entries `(idx, parentCol, parentRow)` to inspect in the current generation. -/
  frontier : List (ℕ × ℕ × ℕ)

/-- Outcome of a single generation of the alternating row/column branching exploration. -/
inductive GenOutcome where
  /-- The target number of marked lots was reached early. -/
  | reached (lots : List MarkedLot)
  /-- The generation succeeded in at least doubling the frontier and continues from `st`. -/
  | cont (st : ExploreState)
  /-- The generation failed to double the frontier before reaching the target count. -/
  | failed

private def GenOutcome.isOk : GenOutcome → Bool
  | .failed => false
  | _ => true

private def candIndices (m : ℕ) (isRow : Bool) (R C : Finset ℕ) (marked : List MarkedLot) :
    List ℕ :=
  if isRow then
    (List.range (m - 1)).filter fun c ↦
      decide (c ∉ C ∧ c + 1 ∉ C ∧ ∀ v ∈ marked, v.col ≠ c)
  else
    (List.range (m - 1)).filter fun l ↦
      decide (l ∉ R ∧ l + 1 ∉ R ∧ ∀ v ∈ marked, v.row ≠ l)

private lemma candIndices_nodup (m : ℕ) (isRow : Bool) (R C : Finset ℕ)
    (marked : List MarkedLot) : (candIndices m isRow R C marked).Nodup := by
  dsimp only [candIndices]
  split_ifs <;> exact List.nodup_range.filter _

private lemma mem_candIndices_true {m : ℕ} {R C : Finset ℕ} {marked : List MarkedLot} {c : ℕ} :
    c ∈ candIndices m true R C marked ↔
      c < m - 1 ∧ c ∉ C ∧ c + 1 ∉ C ∧ ∀ v ∈ marked, v.col ≠ c := by
  simp [candIndices]

private lemma mem_candIndices_false {m : ℕ} {R C : Finset ℕ} {marked : List MarkedLot} {l : ℕ} :
    l ∈ candIndices m false R C marked ↔
      l < m - 1 ∧ l ∉ R ∧ l + 1 ∉ R ∧ ∀ v ∈ marked, v.row ≠ l := by
  simp [candIndices]

private lemma length_candIndices_ge {m : ℕ} (hm : 10 ≤ m) (isRow : Bool) {R C : Finset ℕ}
    {marked : List MarkedLot} (hlt : marked.length < m / 5)
    (hR : #R ≤ marked.length + 1) (hC : #C ≤ marked.length) :
    m / 3 ≤ (candIndices m isRow R C marked).length := by
  classical
  have hnodup := candIndices_nodup m isRow R C marked
  rw [← List.toFinset_card_of_nodup hnodup]
  cases isRow
  · let bad : Finset ℕ := R ∪ R.image (· - 1) ∪ (marked.map MarkedLot.row).toFinset
    have hsub : Finset.range (m - 1) \ bad ⊆ (candIndices m false R C marked).toFinset := by
      intro l hl
      rw [Finset.mem_sdiff, Finset.mem_range] at hl
      rw [List.mem_toFinset, mem_candIndices_false]
      refine ⟨hl.1, fun h ↦ hl.2 ?_, fun h ↦ hl.2 ?_, fun v hv hveq ↦ hl.2 ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l + 1, h, rfl⟩))
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        exact List.mem_map.mpr ⟨v, hv, hveq⟩
    have hcard_bad : #bad ≤ 3 * marked.length + 2 := by
      have h1 : #(R ∪ R.image (· - 1)) ≤ #R + #R :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have h2 : #(marked.map MarkedLot.row).toFinset ≤ marked.length :=
        (List.toFinset_card_le _).trans (by simp)
      have h3 : #bad ≤ #R + #R + marked.length :=
        (Finset.card_union_le (R ∪ R.image (· - 1)) _).trans (Nat.add_le_add h1 h2)
      omega
    have hle_sub : m - 1 ≤ #(Finset.range (m - 1) \ bad) + #bad := by
      have hu : Finset.range (m - 1) ⊆ (Finset.range (m - 1) \ bad) ∪ bad := by
        intro x hx
        by_cases hxb : x ∈ bad
        · exact Finset.mem_union_right _ hxb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
      have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
      simpa using hc
    have hcard_ge := Finset.card_le_card hsub
    omega
  · let bad : Finset ℕ := C ∪ C.image (· - 1) ∪ (marked.map MarkedLot.col).toFinset
    have hsub : Finset.range (m - 1) \ bad ⊆ (candIndices m true R C marked).toFinset := by
      intro c hc
      rw [Finset.mem_sdiff, Finset.mem_range] at hc
      rw [List.mem_toFinset, mem_candIndices_true]
      refine ⟨hc.1, fun h ↦ hc.2 ?_, fun h ↦ hc.2 ?_, fun v hv hveq ↦ hc.2 ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c + 1, h, rfl⟩))
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        exact List.mem_map.mpr ⟨v, hv, hveq⟩
    have hcard_bad : #bad ≤ 3 * marked.length := by
      have h1 : #(C ∪ C.image (· - 1)) ≤ #C + #C :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have h2 : #(marked.map MarkedLot.col).toFinset ≤ marked.length :=
        (List.toFinset_card_le _).trans (by simp)
      have h3 : #bad ≤ #C + #C + marked.length :=
        (Finset.card_union_le (C ∪ C.image (· - 1)) _).trans (Nat.add_le_add h1 h2)
      omega
    have hle_sub : m - 1 ≤ #(Finset.range (m - 1) \ bad) + #bad := by
      have hu : Finset.range (m - 1) ⊆ (Finset.range (m - 1) \ bad) ∪ bad := by
        intro x hx
        by_cases hxb : x ∈ bad
        · exact Finset.mem_union_right _ hxb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
      have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
      simpa using hc
    have hcard_ge := Finset.card_le_card hsub
    omega

private def scanCands (target g : ℕ) (isRow : Bool) (idx pCol pRow : ℕ) :
    List ℕ → List MarkedLot → List (ℕ × ℕ × ℕ) →
      (List MarkedLot → List (ℕ × ℕ × ℕ) → StateTree GenOutcome) → StateTree GenOutcome
  | [], marked, newF, contK => contK marked newF
  | k :: ks, marked, newF, contK =>
    let c := if isRow then k else idx
    let l := if isRow then idx else k
    let v : MarkedLot := ⟨c, l, isRow, g, pCol, pRow⟩
    let marked' := v :: marked
    let newF' := (k + 1, c, l) :: newF
    let leftTree :=
      if target ≤ marked'.length then .leaf (.reached marked')
      else scanCands target g isRow idx pCol pRow ks marked' newF' contK
    let rightTree := scanCands target g isRow idx pCol pRow ks marked newF contK
    .branch c l isRow leftTree rightTree

private def scanFrontier (m target g origLen : ℕ) (isRow : Bool) :
    List (ℕ × ℕ × ℕ) → Finset ℕ → Finset ℕ → List MarkedLot → List (ℕ × ℕ × ℕ) →
      StateTree GenOutcome
  | [], R, C, marked, newF =>
    if 2 * origLen ≤ newF.length then
      .leaf (.cont ⟨g + 1, !isRow, marked, R, C, newF⟩)
    else
      .leaf .failed
  | (idx, pCol, pRow) :: fs, R, C, marked, newF =>
    if target ≤ marked.length then
      .leaf (.reached marked)
    else
      let cs := candIndices m isRow R C marked
      let R' := if isRow then insert idx R else R
      let C' := if isRow then C else insert idx C
      scanCands target g isRow idx pCol pRow cs marked newF
        (fun marked₁ newF₁ ↦ scanFrontier m target g origLen isRow fs R' C' marked₁ newF₁)

private def genTree (m target : ℕ) (st : ExploreState) : StateTree GenOutcome :=
  scanFrontier m target st.gen st.frontier.length st.isRow st.frontier
    st.inspectedRows st.inspectedCols st.marked []

/-- Initial exploration state at generation `0`: inspecting row `0` with no marked lots or stamped
rows/columns. -/
def initExploreState : ExploreState :=
  ⟨0, true, [], ∅, ∅, [(0, 0, 0)]⟩

/-- Initial generation of `initExploreState` is `0`. -/
@[simp]
theorem initExploreState_gen : initExploreState.gen = 0 := by rfl

/-- Initial orientation of `initExploreState` is row inspection (`true`). -/
@[simp]
theorem initExploreState_isRow : initExploreState.isRow = true := by rfl

/-- Initial marked-lot list of `initExploreState` is empty. -/
@[simp]
theorem initExploreState_marked : initExploreState.marked = [] := by rfl

/-- Initial inspected-row set of `initExploreState` is empty. -/
@[simp]
theorem initExploreState_inspectedRows : initExploreState.inspectedRows = ∅ := by rfl

/-- Initial inspected-column set of `initExploreState` is empty. -/
@[simp]
theorem initExploreState_inspectedCols : initExploreState.inspectedCols = ∅ := by rfl

/-- Initial frontier of `initExploreState` consists of row `0`. -/
@[simp]
theorem initExploreState_frontier : initExploreState.frontier = [(0, 0, 0)] := by rfl

/-- Multi-generation adaptive exploration tree running up to `rem` generations until `target`
distinct lots are marked (returning `some L`) or a generation fails (returning `none`). -/
def exploreTree (m target : ℕ) : ℕ → GenOutcome → StateTree (Option (List MarkedLot))
  | _, .reached L => .leaf (some L)
  | _, .failed => .leaf none
  | 0, .cont _ => .leaf none
  | rem + 1, .cont st => (genTree m target st).bind (exploreTree m target rem)

private def ParentEntryValid (g : ℕ) (isRow : Bool) (marked : List MarkedLot)
    (e : ℕ × ℕ × ℕ) : Prop :=
  (g = 0 → isRow = true ∧ e.1 = 0) ∧
    (0 < g → ∃ p ∈ marked, p.gen + 1 = g ∧ p.isRow = !isRow ∧
      p.col = e.2.1 ∧ p.row = e.2.2 ∧
      (isRow = true → e.1 = p.row + 1) ∧ (isRow = false → e.1 = p.col + 1))

private lemma ParentEntryValid.mono {g : ℕ} {isRow : Bool} {L₁ L₂ : List MarkedLot}
    (hsub : ∀ x ∈ L₁, x ∈ L₂) {e : ℕ × ℕ × ℕ} (h : ParentEntryValid g isRow L₁ e) :
    ParentEntryValid g isRow L₂ e :=
  ⟨h.1, fun hg ↦ let ⟨p, hp, hrest⟩ := h.2 hg; ⟨p, hsub p hp, hrest⟩⟩

/-- Structural invariant linking an `ExploreState` to the finite set `U` of previously queried lot
coordinates in $[0, m - 1]^2$. -/
def StateInv (m : ℕ) (st : ExploreState) (U : Finset (ℕ × ℕ)) : Prop :=
  (∀ u ∈ U, u.2 ∈ st.inspectedRows ∨ u.1 ∈ st.inspectedCols) ∧
    (∀ v ∈ st.marked, (v.col, v.row) ∈ U ∧ v.gen < st.gen) ∧
    (st.marked.map fun v ↦ (v.col, v.row)).Nodup ∧
    #st.inspectedRows + (if st.isRow then st.frontier.length else 0) ≤
      (st.marked.filter fun v ↦ !v.isRow).length + 1 ∧
    #st.inspectedCols + (if st.isRow then 0 else st.frontier.length) ≤
      (st.marked.filter fun v ↦ v.isRow).length ∧
    (st.frontier.map Prod.fst).Nodup ∧
    (∀ e ∈ st.frontier, e.1 < m ∧
      (if st.isRow then e.1 ∉ st.inspectedRows else e.1 ∉ st.inspectedCols) ∧
      ParentEntryValid st.gen st.isRow st.marked e)

/-- The initial state `initExploreState` satisfies `StateInv m · ∅` whenever $m \ge 1$. -/
theorem stateInv_init {m : ℕ} (hm : 1 ≤ m) : StateInv m initExploreState ∅ := by
  dsimp only [StateInv, initExploreState]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨hm, by simp, ?_, by simp⟩
  intro _
  exact ⟨rfl, rfl⟩

private lemma frontier_length_le_of_stateInv {m : ℕ} {st : ExploreState} {U : Finset (ℕ × ℕ)}
    (hst : StateInv m st U) : st.frontier.length ≤ m := by
  classical
  obtain ⟨_, _, _, _, _, hnodup, hval⟩ := hst
  have hsub : (st.frontier.map Prod.fst).toFinset ⊆ Finset.range m := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact Finset.mem_range.mpr (hval e he).1
  calc
    st.frontier.length = (st.frontier.map Prod.fst).length := (List.length_map _).symm
    _ = #(st.frontier.map Prod.fst).toFinset := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ #(Finset.range m) := Finset.card_le_card hsub
    _ = m := Finset.card_range m

private def OutcomeInv (m target g origLen : ℕ) : GenOutcome → Finset (ℕ × ℕ) → Prop
  | .failed, _ => True
  | .reached L, _ =>
    target ≤ L.length ∧ (L.map fun v ↦ (v.col, v.row)).Nodup ∧ ∀ v ∈ L, v.gen ≤ g
  | .cont st', U' =>
    StateInv m st' U' ∧ st'.gen = g + 1 ∧ 2 * origLen ≤ st'.frontier.length

private lemma newEntry_valid (g : ℕ) (isRow : Bool) (k idx pCol pRow : ℕ)
    (marked : List MarkedLot) :
    ParentEntryValid (g + 1) (!isRow)
      (⟨if isRow then k else idx, if isRow then idx else k, isRow, g, pCol, pRow⟩ :: marked)
      (k + 1, if isRow then k else idx, if isRow then idx else k) := by
  refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
  refine ⟨⟨if isRow then k else idx, if isRow then idx else k, isRow, g, pCol, pRow⟩,
    List.mem_cons_self, rfl, by simp, rfl, rfl, ?_, ?_⟩
  · intro h; cases isRow <;> simp_all
  · intro h; cases isRow <;> simp_all

private lemma freshWith_scanCands {m target g origLen : ℕ} {isRow : Bool}
    {idx pCol pRow : ℕ} (hidx : idx < m) {R' C' : Finset ℕ}
    (hRC_idx : if isRow then idx ∈ R' else idx ∈ C')
    {cs : List ℕ} (hcs_nodup : cs.Nodup)
    (hcs_lt : ∀ k ∈ cs, k + 1 < m)
    (hcs_notSt : ∀ k ∈ cs, if isRow then k + 1 ∉ C' else k + 1 ∉ R')
    {marked : List MarkedLot} {newF : List (ℕ × ℕ × ℕ)} {U : Finset (ℕ × ℕ)}
    {contK : List MarkedLot → List (ℕ × ℕ × ℕ) → StateTree GenOutcome}
    (hU : ∀ u ∈ U, u.2 ∈ R' ∨ u.1 ∈ C')
    (hcs_fresh : ∀ k ∈ cs, (if isRow then (k, idx) else (idx, k)) ∉ U)
    (hmarkedU : ∀ v ∈ marked, (v.col, v.row) ∈ U ∧ v.gen ≤ g)
    (hnodup : (marked.map fun v ↦ (v.col, v.row)).Nodup)
    (hF_nodup : (newF.map Prod.fst).Nodup)
    (hcs_ne_F : ∀ k ∈ cs, ∀ e ∈ newF, e.1 ≠ k + 1)
    (hnewF_valid : ∀ e ∈ newF, e.1 < m ∧
      (if !isRow then e.1 ∉ R' else e.1 ∉ C') ∧
      ParentEntryValid (g + 1) (!isRow) marked e)
    {rBud cBud : ℕ}
    (hR_bud : rBud + (if isRow then 0 else newF.length) ≤
      (marked.filter fun v ↦ !v.isRow).length + 1)
    (hC_bud : cBud + (if isRow then newF.length else 0) ≤
      (marked.filter fun v ↦ v.isRow).length)
    (hcont : ∀ marked₁ newF₁ U₁,
      (∀ v ∈ marked, v ∈ marked₁) →
      (∀ u ∈ U₁, u.2 ∈ R' ∨ u.1 ∈ C') →
      (∀ v ∈ marked₁, (v.col, v.row) ∈ U₁ ∧ v.gen ≤ g) →
      (marked₁.map fun v ↦ (v.col, v.row)).Nodup →
      rBud + (if isRow then 0 else newF₁.length) ≤
        (marked₁.filter fun v ↦ !v.isRow).length + 1 →
      cBud + (if isRow then newF₁.length else 0) ≤
        (marked₁.filter fun v ↦ v.isRow).length →
      (newF₁.map Prod.fst).Nodup →
      (∀ e ∈ newF₁, e.1 < m ∧ (if !isRow then e.1 ∉ R' else e.1 ∉ C') ∧
        ParentEntryValid (g + 1) (!isRow) marked₁ e) →
      (contK marked₁ newF₁).FreshWith m (OutcomeInv m target g origLen) U₁) :
    (scanCands target g isRow idx pCol pRow cs marked newF contK).FreshWith m
      (OutcomeInv m target g origLen) U := by
  induction cs generalizing marked newF U with
  | nil =>
    exact hcont marked newF U (fun _ h ↦ h) hU hmarkedU hnodup hR_bud hC_bud hF_nodup hnewF_valid
  | cons k ks ih =>
    obtain ⟨hk_not_ks, hks_nodup⟩ := List.nodup_cons.mp hcs_nodup
    let c := if isRow then k else idx
    let l := if isRow then idx else k
    have hk_lt : k + 1 < m := hcs_lt k List.mem_cons_self
    have hc_lt : c < m := by dsimp only [c]; split_ifs <;> omega
    have hl_lt : l < m := by dsimp only [l]; split_ifs <;> omega
    have hcl_notU : (c, l) ∉ U := by
      have hf := hcs_fresh k List.mem_cons_self
      cases isRow <;> simpa [c, l] using hf
    have hU_ins : ∀ u ∈ insert (c, l) U, u.2 ∈ R' ∨ u.1 ∈ C' := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huU
      · cases isRow
        · right; simpa [c] using hRC_idx
        · left; simpa [l] using hRC_idx
      · exact hU u huU
    have hks_fresh : ∀ k' ∈ ks, (if isRow then (k', idx) else (idx, k')) ∉ insert (c, l) U := by
      intro k' hk' hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemU
      · have hkne : k' ≠ k := fun h ↦ hk_not_ks (h ▸ hk')
        cases isRow <;> simp only [c, l, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
        · exact hkne heq.2
        · exact hkne heq.1
      · exact hcs_fresh k' (List.mem_cons_of_mem k hk') hmemU
    let v : MarkedLot := ⟨c, l, isRow, g, pCol, pRow⟩
    let marked' := v :: marked
    let newF' := (k + 1, c, l) :: newF
    have hv_not_map : (c, l) ∉ marked.map fun w ↦ (w.col, w.row) := by
      intro hmem
      obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hmem
      exact hcl_notU (hweq ▸ (hmarkedU w hw).1)
    have hnodup' : (marked'.map fun w ↦ (w.col, w.row)).Nodup :=
      List.nodup_cons.mpr ⟨hv_not_map, hnodup⟩
    have hmarkedU' : ∀ w ∈ marked', (w.col, w.row) ∈ insert (c, l) U ∧ w.gen ≤ g := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwm
      · exact ⟨Finset.mem_insert_self _ _, le_rfl⟩
      · exact ⟨Finset.mem_insert_of_mem (hmarkedU w hwm).1, (hmarkedU w hwm).2⟩
    have hmarkedU_R : ∀ w ∈ marked, (w.col, w.row) ∈ insert (c, l) U ∧ w.gen ≤ g :=
      fun w hw ↦ ⟨Finset.mem_insert_of_mem (hmarkedU w hw).1, (hmarkedU w hw).2⟩
    have hk1_not_F : k + 1 ∉ newF.map Prod.fst := by
      intro hmem
      obtain ⟨e, he, heeq⟩ := List.mem_map.mp hmem
      exact hcs_ne_F k List.mem_cons_self e he heeq
    have hF_nodup' : (newF'.map Prod.fst).Nodup :=
      List.nodup_cons.mpr ⟨hk1_not_F, hF_nodup⟩
    have hks_ne_F' : ∀ k' ∈ ks, ∀ e ∈ newF', e.1 ≠ k' + 1 := by
      intro k' hk' e he
      rcases List.mem_cons.mp he with rfl | heF
      · intro heq
        exact hk_not_ks ((by omega : k' = k) ▸ hk')
      · exact hcs_ne_F k' (List.mem_cons_of_mem k hk') e heF
    have hnewF'_valid : ∀ e ∈ newF', e.1 < m ∧
        (if !isRow then e.1 ∉ R' else e.1 ∉ C') ∧
        ParentEntryValid (g + 1) (!isRow) marked' e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | heF
      · refine ⟨hk_lt, ?_, newEntry_valid g isRow k idx pCol pRow marked⟩
        have hnst := hcs_notSt k List.mem_cons_self
        cases isRow <;> simpa using hnst
      · obtain ⟨h1, h2, h3⟩ := hnewF_valid e heF
        exact ⟨h1, h2, h3.mono fun x hx ↦ List.mem_cons_of_mem v hx⟩
    have hR_bud' : rBud + (if isRow then 0 else newF'.length) ≤
        (marked'.filter fun w ↦ !w.isRow).length + 1 := by
      cases isRow <;> simp only [marked', v, newF', List.filter_cons, Bool.not_false,
        Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hR_bud ⊢ <;> omega
    have hC_bud' : cBud + (if isRow then newF'.length else 0) ≤
        (marked'.filter fun w ↦ w.isRow).length := by
      cases isRow <;> simp only [marked', v, newF', List.filter_cons, ↓reduceIte,
        Bool.false_eq_true, List.length_cons] at hC_bud ⊢ <;> omega
    dsimp only [scanCands]
    rw [StateTree.freshWith_branch]
    refine ⟨hc_lt, hl_lt, hcl_notU, ?_, ?_⟩
    · change StateTree.FreshWith m (OutcomeInv m target g origLen) (insert (c, l) U)
        (if target ≤ marked'.length then StateTree.leaf (GenOutcome.reached marked')
          else scanCands target g isRow idx pCol pRow ks marked' newF' contK)
      by_cases htar : target ≤ marked'.length
      · simp only [htar, ↓reduceIte]
        rw [StateTree.freshWith_leaf]
        exact ⟨htar, hnodup', fun w hw ↦ (hmarkedU' w hw).2⟩
      · simp only [htar, ↓reduceIte]
        exact ih hks_nodup (fun k' hk' ↦ hcs_lt k' (List.mem_cons_of_mem k hk'))
          (fun k' hk' ↦ hcs_notSt k' (List.mem_cons_of_mem k hk'))
          hU_ins hks_fresh hmarkedU' hnodup' hF_nodup' hks_ne_F' hnewF'_valid
          hR_bud' hC_bud'
          (fun m₁ f₁ u₁ hsub ↦ hcont m₁ f₁ u₁ (fun x hx ↦ hsub x (List.mem_cons_of_mem v hx)))
    · exact ih hks_nodup (fun k' hk' ↦ hcs_lt k' (List.mem_cons_of_mem k hk'))
        (fun k' hk' ↦ hcs_notSt k' (List.mem_cons_of_mem k hk'))
        hU_ins hks_fresh hmarkedU_R hnodup hF_nodup
        (fun k' hk' ↦ hcs_ne_F k' (List.mem_cons_of_mem k hk')) hnewF_valid
        hR_bud hC_bud hcont

private lemma freshWith_scanFrontier {m target g origLen : ℕ} (isRow : Bool) :
    ∀ (fs : List (ℕ × ℕ × ℕ)) (R C : Finset ℕ) (marked : List MarkedLot)
      (newF : List (ℕ × ℕ × ℕ)) (U : Finset (ℕ × ℕ)),
      (∀ u ∈ U, u.2 ∈ R ∨ u.1 ∈ C) →
      (∀ v ∈ marked, (v.col, v.row) ∈ U ∧ v.gen ≤ g) →
      (marked.map fun v ↦ (v.col, v.row)).Nodup →
      #R + (if isRow then fs.length else newF.length) ≤
        (marked.filter fun v ↦ !v.isRow).length + 1 →
      #C + (if isRow then newF.length else fs.length) ≤
        (marked.filter fun v ↦ v.isRow).length →
      (fs.map Prod.fst).Nodup →
      (∀ e ∈ fs, e.1 < m ∧ (if isRow then e.1 ∉ R else e.1 ∉ C) ∧
        ParentEntryValid g isRow marked e) →
      (newF.map Prod.fst).Nodup →
      (∀ e ∈ newF, e.1 < m ∧ (if !isRow then e.1 ∉ R else e.1 ∉ C) ∧
        (∃ v ∈ marked, (if isRow then e.1 = v.col + 1 else e.1 = v.row + 1)) ∧
        ParentEntryValid (g + 1) (!isRow) marked e) →
      (scanFrontier m target g origLen isRow fs R C marked newF).FreshWith m
        (OutcomeInv m target g origLen) U := by
  intro fs
  induction fs with
  | nil =>
    intro R C marked newF U hU hmarkedU hnodup hR hC _ _ hnewF_nodup hnewF_valid
    dsimp only [scanFrontier]
    split_ifs with hlen
    · rw [StateTree.freshWith_leaf]
      dsimp only [OutcomeInv, StateInv]
      refine ⟨⟨hU, fun v hv ↦ ⟨(hmarkedU v hv).1, Nat.lt_succ_of_le (hmarkedU v hv).2⟩,
        hnodup, ?_, ?_, hnewF_nodup, fun e he ↦ ?_⟩, rfl, hlen⟩
      · cases isRow <;> simpa using hR
      · cases isRow <;> simpa using hC
      · obtain ⟨h1, h2, _, h4⟩ := hnewF_valid e he
        exact ⟨h1, h2, h4⟩
    · simp [OutcomeInv]
  | cons hd fs ih =>
    rcases hd with ⟨idx, pCol, pRow⟩
    intro R C marked newF U hU hmarkedU hnodup hR hC hfs_nodup hfs_valid hnewF_nodup hnewF_valid
    dsimp only [scanFrontier]
    by_cases htar : target ≤ marked.length
    · simp only [htar, ↓reduceIte]
      rw [StateTree.freshWith_leaf]
      exact ⟨htar, hnodup, fun v hv ↦ (hmarkedU v hv).2⟩
    · simp only [htar, ↓reduceIte]
      obtain ⟨hidx_not_fs, hfs'_nodup⟩ := List.nodup_cons.mp hfs_nodup
      obtain ⟨hidx_lt, hidx_notRC, _⟩ := hfs_valid (idx, pCol, pRow) List.mem_cons_self
      let R' := if isRow then insert idx R else R
      let C' := if isRow then C else insert idx C
      let cs := candIndices m isRow R C marked
      have hRC_idx : if isRow then idx ∈ R' else idx ∈ C' := by
        cases isRow <;> simp [R', C']
      have hU' : ∀ u ∈ U, u.2 ∈ R' ∨ u.1 ∈ C' := by
        intro u hu
        rcases hU u hu with huR | huC
        · left; dsimp only [R']; split_ifs
          · exact Finset.mem_insert_of_mem huR
          · exact huR
        · right; dsimp only [C']; split_ifs
          · exact huC
          · exact Finset.mem_insert_of_mem huC
      have hcs_lt : ∀ k ∈ cs, k + 1 < m := by
        intro k hk
        cases isRow
        · have h := (mem_candIndices_false.mp hk).1; omega
        · have h := (mem_candIndices_true.mp hk).1; omega
      have hcs_notSt : ∀ k ∈ cs, if isRow then k + 1 ∉ C' else k + 1 ∉ R' := by
        intro k hk
        cases isRow
        · simpa [R'] using (mem_candIndices_false.mp hk).2.2.1
        · simpa [C'] using (mem_candIndices_true.mp hk).2.2.1
      have hcs_fresh : ∀ k ∈ cs, (if isRow then (k, idx) else (idx, k)) ∉ U := by
        intro k hk hmem
        cases isRow
        · have hkR := (mem_candIndices_false.mp hk).2.1
          have hidxC : idx ∉ C := by simpa using hidx_notRC
          rcases hU (idx, k) hmem with h1 | h2
          · exact hkR h1
          · exact hidxC h2
        · have hkC := (mem_candIndices_true.mp hk).2.1
          have hidxR : idx ∉ R := by simpa using hidx_notRC
          rcases hU (k, idx) hmem with h1 | h2
          · exact hidxR h1
          · exact hkC h2
      have hcs_ne_F : ∀ k ∈ cs, ∀ e ∈ newF, e.1 ≠ k + 1 := by
        intro k hk e he heq
        obtain ⟨_, _, ⟨v, hv, hveq⟩, _⟩ := hnewF_valid e he
        cases isRow
        · have hne := (mem_candIndices_false.mp hk).2.2.2 v hv
          simp only [Bool.false_eq_true, ↓reduceIte] at hveq
          omega
        · have hne := (mem_candIndices_true.mp hk).2.2.2 v hv
          simp only [↓reduceIte] at hveq
          omega
      have hnewF_valid' : ∀ e ∈ newF, e.1 < m ∧
          (if !isRow then e.1 ∉ R' else e.1 ∉ C') ∧
          ParentEntryValid (g + 1) (!isRow) marked e := by
        intro e he
        obtain ⟨h1, h2, _, h4⟩ := hnewF_valid e he
        refine ⟨h1, ?_, h4⟩
        cases isRow <;> simpa [R', C'] using h2
      have hR_bud : (#R' + if isRow then fs.length else 0) +
          (if isRow then 0 else newF.length) ≤
          (marked.filter fun v ↦ !v.isRow).length + 1 := by
        cases isRow
        · simpa [R'] using hR
        · have hcard : #(insert idx R) ≤ #R + 1 := Finset.card_insert_le idx R
          simp only [R', ↓reduceIte, List.length_cons] at hR ⊢
          omega
      have hC_bud : (#C' + if isRow then 0 else fs.length) +
          (if isRow then newF.length else 0) ≤
          (marked.filter fun v ↦ v.isRow).length := by
        cases isRow
        · have hcard : #(insert idx C) ≤ #C + 1 := Finset.card_insert_le idx C
          simp only [C', Bool.false_eq_true, ↓reduceIte, List.length_cons] at hC ⊢
          omega
        · simpa [C'] using hC
      refine freshWith_scanCands hidx_lt hRC_idx (candIndices_nodup m isRow R C marked)
        hcs_lt hcs_notSt hU' hcs_fresh hmarkedU hnodup hnewF_nodup hcs_ne_F hnewF_valid'
        hR_bud hC_bud ?_
      intro marked₁ newF₁ U₁ hsub hU₁ hmarkedU₁ hnodup₁ hR₁ hC₁ hnewF₁_nodup hnewF₁_val
      refine ih R' C' marked₁ newF₁ U₁ hU₁ hmarkedU₁ hnodup₁
        (by cases isRow <;> simpa using hR₁)
        (by cases isRow <;> simpa using hC₁)
        hfs'_nodup ?_ hnewF₁_nodup ?_
      · intro e he
        obtain ⟨h1, h2, h3⟩ := hfs_valid e (List.mem_cons_of_mem _ he)
        have hne_idx : e.1 ≠ idx := fun h ↦ hidx_not_fs (List.mem_map.mpr ⟨e, he, h⟩)
        refine ⟨h1, ?_, h3.mono hsub⟩
        cases isRow <;>
          simp only [R', C', ↓reduceIte, Bool.false_eq_true, Finset.mem_insert, hne_idx,
            false_or] at h2 ⊢ <;>
          exact h2
      · intro e he
        obtain ⟨h1, h2, h3⟩ := hnewF₁_val e he
        refine ⟨h1, h2, ?_, h3⟩
        obtain ⟨p, hp, _, _, _, _, hrl, hcl⟩ := h3.2 (Nat.succ_pos g)
        refine ⟨p, hp, ?_⟩
        cases isRow
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hrl rfl
        · simp only [↓reduceIte]
          exact hcl rfl

private lemma freshWith_genTree {m target : ℕ} {st : ExploreState}
    {U : Finset (ℕ × ℕ)} (hst : StateInv m st U) :
    (genTree m target st).FreshWith m (OutcomeInv m target st.gen st.frontier.length) U := by
  obtain ⟨hU, hmarkedU, hnodup, hR, hC, hF_nodup, hF_val⟩ := hst
  exact freshWith_scanFrontier st.isRow st.frontier st.inspectedRows st.inspectedCols
    st.marked [] U hU (fun v hv ↦ ⟨(hmarkedU v hv).1, (hmarkedU v hv).2.le⟩)
    hnodup (by cases h : st.isRow <;> simpa [h] using hR)
    (by cases h : st.isRow <;> simpa [h] using hC)
    hF_nodup hF_val List.nodup_nil (by simp)

private def OutcomeLotsValid (r m : ℕ) (S₁ : Set (ℤ × ℤ)) : GenOutcome → Prop
  | .failed => True
  | .reached L => LotsValid r m L S₁
  | .cont st' => LotsValid r m st'.marked S₁

private lemma eval_scanCands_lotsValid {r m target g : ℕ} {isRow : Bool} {idx pCol pRow : ℕ}
    (hidx : idx < m) {marked : List MarkedLot}
    (hparent : ParentEntryValid g isRow marked (idx, pCol, pRow))
    {cs : List ℕ} (hcs_lt : ∀ k ∈ cs, k + 1 < m)
    {newF : List (ℕ × ℕ × ℕ)} {S₁ : Set (ℤ × ℤ)}
    (hL : LotsValid r m marked S₁)
    {contK : List MarkedLot → List (ℕ × ℕ × ℕ) → StateTree GenOutcome}
    (hcont : ∀ marked₁ newF₁, (∀ x ∈ marked, x ∈ marked₁) → LotsValid r m marked₁ S₁ →
      OutcomeLotsValid r m S₁ ((contK marked₁ newF₁).eval r S₁)) :
    OutcomeLotsValid r m S₁
      ((scanCands target g isRow idx pCol pRow cs marked newF contK).eval r S₁) := by
  classical
  induction cs generalizing marked newF with
  | nil => exact hcont marked newF (fun _ h ↦ h) hL
  | cons k ks ih =>
    let c := if isRow then k else idx
    let l := if isRow then idx else k
    let v : MarkedLot := ⟨c, l, isRow, g, pCol, pRow⟩
    let marked' := v :: marked
    dsimp only [scanCands]
    by_cases hseg : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁
    · rw [StateTree.eval_branch_of_subset r _ _ hseg]
      have hL' : LotsValid r m marked' S₁ := by
        rw [lotsValid_def]
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwm
        · refine ⟨?_, hseg, ?_⟩
          · have hk := hcs_lt k List.mem_cons_self
            cases isRow <;> simp [v, c, l, hidx, hk]
          · rcases Nat.eq_zero_or_pos g with rfl | hg
            · obtain ⟨his, h0⟩ := hparent.1 rfl
              exact Or.inl ⟨rfl, his, by simpa [v, l, his] using h0⟩
            · obtain ⟨p, hp, hp1, hp2, hp3, hp4, hp5, hp6⟩ := hparent.2 hg
              refine Or.inr ⟨p, List.mem_cons_of_mem v hp, hp1, hp2, hp3.symm, hp4.symm, ?_, ?_⟩
              · intro hv_row
                change isRow = true at hv_row
                simpa [v, l, hv_row] using hp5 hv_row
              · intro hv_col
                change isRow = false at hv_col
                simpa [v, c, hv_col] using hp6 hv_col
        · obtain ⟨hb, hs, hanc⟩ := (lotsValid_def r m marked S₁).mp hL w hwm
          refine ⟨hb, hs, ?_⟩
          rcases hanc with h0 | ⟨p, hp, hprest⟩
          · exact Or.inl h0
          · exact Or.inr ⟨p, List.mem_cons_of_mem v hp, hprest⟩
      change OutcomeLotsValid r m S₁
        ((if target ≤ marked'.length then StateTree.leaf (GenOutcome.reached marked')
          else scanCands target g isRow idx pCol pRow ks marked' ((k + 1, c, l) :: newF)
            contK).eval r S₁)
      by_cases htar : target ≤ marked'.length
      · simp only [htar, ↓reduceIte, StateTree.eval_leaf]
        exact hL'
      · simp only [htar, ↓reduceIte]
        exact ih (hparent.mono fun x hx ↦ List.mem_cons_of_mem v hx)
          (fun k' hk' ↦ hcs_lt k' (List.mem_cons_of_mem k hk')) hL'
          (fun m₁ f₁ hsub ↦ hcont m₁ f₁ (fun x hx ↦ hsub x (List.mem_cons_of_mem v hx)))
    · rw [StateTree.eval_branch_of_not_subset r _ _ hseg]
      exact ih hparent (fun k' hk' ↦ hcs_lt k' (List.mem_cons_of_mem k hk')) hL hcont

private lemma eval_genTree_lotsValid {r m target : ℕ} {st : ExploreState} {U : Finset (ℕ × ℕ)}
    (hst : StateInv m st U) {S₁ : Set (ℤ × ℤ)} (hL : LotsValid r m st.marked S₁) :
    OutcomeLotsValid r m S₁ ((genTree m target st).eval r S₁) := by
  obtain ⟨_, _, _, _, _, _, hF_val⟩ := hst
  suffices ∀ (fs : List (ℕ × ℕ × ℕ)) (R C : Finset ℕ) (marked : List MarkedLot)
      (newF : List (ℕ × ℕ × ℕ)),
      (∀ e ∈ fs, e.1 < m ∧ ParentEntryValid st.gen st.isRow marked e) →
      LotsValid r m marked S₁ →
      OutcomeLotsValid r m S₁
        ((scanFrontier m target st.gen st.frontier.length st.isRow fs R C marked newF).eval r S₁) by
    exact this st.frontier st.inspectedRows st.inspectedCols st.marked []
      (fun e he ↦ ⟨(hF_val e he).1, (hF_val e he).2.2⟩) hL
  intro fs
  induction fs with
  | nil =>
    intro R C marked newF _ hLm
    dsimp only [scanFrontier]
    split_ifs <;> simp [OutcomeLotsValid, hLm]
  | cons hd fs ih =>
    rcases hd with ⟨idx, pCol, pRow⟩
    intro R C marked newF hfs hLm
    dsimp only [scanFrontier]
    by_cases htar : target ≤ marked.length
    · simp [htar, OutcomeLotsValid, hLm]
    · simp only [htar, ↓reduceIte]
      obtain ⟨hidx, hpar⟩ := hfs (idx, pCol, pRow) List.mem_cons_self
      have hcs_lt : ∀ k ∈ candIndices m st.isRow R C marked, k + 1 < m := by
        intro k hk
        cases h : st.isRow <;> rw [h] at hk
        · have hlt := (mem_candIndices_false.mp hk).1; omega
        · have hlt := (mem_candIndices_true.mp hk).1; omega
      refine eval_scanCands_lotsValid hidx hpar hcs_lt hLm ?_
      intro marked₁ newF₁ hsub hLm₁
      exact ih _ _ marked₁ newF₁
        (fun e he ↦ let ⟨h1, h2⟩ := hfs e (List.mem_cons_of_mem _ he); ⟨h1, h2.mono hsub⟩) hLm₁

private lemma hasFailBounds_scanCands {minSteps maxLefts target g rBud cBud : ℕ} {isRow : Bool}
    {idx pCol pRow : ℕ} (cs : List ℕ) {marked : List MarkedLot} {newF : List (ℕ × ℕ × ℕ)}
    (steps : ℕ)
    (hR_bud : rBud + (if isRow then 0 else newF.length) ≤
      (marked.filter fun v ↦ !v.isRow).length + 1)
    (hC_bud : cBud + (if isRow then newF.length else 0) ≤
      (marked.filter fun v ↦ v.isRow).length)
    {contK : List MarkedLot → List (ℕ × ℕ × ℕ) → StateTree GenOutcome}
    (hcont : ∀ marked₁ newF₁,
      rBud + (if isRow then 0 else newF₁.length) ≤
        (marked₁.filter fun v ↦ !v.isRow).length + 1 →
      cBud + (if isRow then newF₁.length else 0) ≤
        (marked₁.filter fun v ↦ v.isRow).length →
      HasFailBounds minSteps maxLefts (steps + cs.length) newF₁.length
        ((contK marked₁ newF₁).map GenOutcome.isOk)) :
    HasFailBounds minSteps maxLefts steps newF.length
      ((scanCands target g isRow idx pCol pRow cs marked newF contK).map GenOutcome.isOk) := by
  induction cs generalizing marked newF steps with
  | nil =>
    dsimp only [scanCands]
    simpa using hcont marked newF hR_bud hC_bud
  | cons k ks ih =>
    dsimp only [scanCands]
    rw [StateTree.map_branch, hasFailBounds_branch]
    have hstep_eq : steps + 1 + ks.length = steps + (k :: ks).length := by simp; omega
    let v : MarkedLot := ⟨if isRow then k else idx, if isRow then idx else k, isRow, g, pCol, pRow⟩
    let marked' := v :: marked
    let newF' := (k + 1, if isRow then k else idx, if isRow then idx else k) :: newF
    have hR_bud' : rBud + (if isRow then 0 else newF'.length) ≤
        (marked'.filter fun w ↦ !w.isRow).length + 1 := by
      cases isRow <;> simp only [marked', v, newF', List.filter_cons, Bool.not_false,
        Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hR_bud ⊢ <;> omega
    have hC_bud' : cBud + (if isRow then newF'.length else 0) ≤
        (marked'.filter fun w ↦ w.isRow).length := by
      cases isRow <;> simp only [marked', v, newF', List.filter_cons, ↓reduceIte,
        Bool.false_eq_true, List.length_cons] at hC_bud ⊢ <;> omega
    refine ⟨?_, ?_⟩
    · change HasFailBounds minSteps maxLefts (steps + 1) newF'.length
        ((if target ≤ marked'.length then StateTree.leaf (GenOutcome.reached marked')
          else scanCands target g isRow idx pCol pRow ks marked' newF' contK).map GenOutcome.isOk)
      by_cases htar : target ≤ marked'.length
      · simp only [htar, ↓reduceIte, StateTree.map_leaf]
        exact hasFailBounds_leaf_true _ _ _ _
      · simp only [htar, ↓reduceIte]
        exact ih (steps + 1) hR_bud' hC_bud' (fun m₁ f₁ h1 h2 ↦ hstep_eq ▸ hcont m₁ f₁ h1 h2)
    · exact ih (steps + 1) hR_bud hC_bud (fun m₁ f₁ h1 h2 ↦ hstep_eq ▸ hcont m₁ f₁ h1 h2)

private lemma hasFailBounds_genTree {m : ℕ} (hm : 10 ≤ m) {st : ExploreState}
    {U : Finset (ℕ × ℕ)} (hst : StateInv m st U) :
    HasFailBounds (st.frontier.length * (m / 3)) (2 * st.frontier.length) 0 0
      ((genTree m (m / 5) st).map GenOutcome.isOk) := by
  obtain ⟨_, _, _, hR, hC, _, _⟩ := hst
  let origLen := st.frontier.length
  suffices ∀ (fs : List (ℕ × ℕ × ℕ)) (R C : Finset ℕ) (marked : List MarkedLot)
      (newF : List (ℕ × ℕ × ℕ)) (steps : ℕ),
      origLen * (m / 3) ≤ steps + fs.length * (m / 3) →
      #R + (if st.isRow then fs.length else newF.length) ≤
        (marked.filter fun v ↦ !v.isRow).length + 1 →
      #C + (if st.isRow then newF.length else fs.length) ≤
        (marked.filter fun v ↦ v.isRow).length →
      HasFailBounds (origLen * (m / 3)) (2 * origLen) steps newF.length
        ((scanFrontier m (m / 5) st.gen origLen st.isRow fs R C marked newF).map
          GenOutcome.isOk) by
    exact this st.frontier st.inspectedRows st.inspectedCols st.marked [] 0 (by simp [origLen])
      (by cases h : st.isRow <;> simpa [h] using hR)
      (by cases h : st.isRow <;> simpa [h] using hC)
  intro fs
  induction fs with
  | nil =>
    intro R C marked newF steps hsteps _ _
    dsimp only [scanFrontier]
    split_ifs with hlen
    · simp [GenOutcome.isOk]
    · simp only [StateTree.map_leaf, GenOutcome.isOk, hasFailBounds_leaf_false]
      simp only [List.length_nil, Nat.zero_mul, add_zero] at hsteps
      exact ⟨hsteps, by omega⟩
  | cons hd fs ih =>
    rcases hd with ⟨idx, pCol, pRow⟩
    intro R C marked newF steps hsteps hRb hCb
    dsimp only [scanFrontier]
    by_cases htar : m / 5 ≤ marked.length
    · simp [htar, GenOutcome.isOk]
    · simp only [htar, ↓reduceIte]
      have hlt : marked.length < m / 5 := Nat.lt_of_not_ge htar
      have hlen_split : (marked.filter fun v ↦ !v.isRow).length +
          (marked.filter fun v ↦ v.isRow).length = marked.length := by
        have := List.length_eq_length_filter_add (l := marked) (fun v : MarkedLot ↦ v.isRow)
        simpa [add_comm] using this.symm
      have hR_le : #R ≤ marked.length + 1 := by omega
      have hC_le : #C ≤ marked.length := by omega
      have hcs_ge : m / 3 ≤ (candIndices m st.isRow R C marked).length :=
        length_candIndices_ge hm st.isRow hlt hR_le hC_le
      let R' := if st.isRow then insert idx R else R
      let C' := if st.isRow then C else insert idx C
      have hR_bud : (#R' + if st.isRow then fs.length else 0) +
          (if st.isRow then 0 else newF.length) ≤
          (marked.filter fun v ↦ !v.isRow).length + 1 := by
        cases h : st.isRow
        · simpa [R', h] using hRb
        · have hc := Finset.card_insert_le idx R
          simp only [R', h, ↓reduceIte, List.length_cons] at hRb ⊢; omega
      have hC_bud : (#C' + if st.isRow then 0 else fs.length) +
          (if st.isRow then newF.length else 0) ≤
          (marked.filter fun v ↦ v.isRow).length := by
        cases h : st.isRow
        · have hc := Finset.card_insert_le idx C
          simp only [C', h, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hCb ⊢; omega
        · simpa [C', h] using hCb
      refine hasFailBounds_scanCands (candIndices m st.isRow R C marked) steps hR_bud hC_bud ?_
      intro marked₁ newF₁ hR₁ hC₁
      have hsteps₁ : origLen * (m / 3) ≤
          steps + (candIndices m st.isRow R C marked).length + fs.length * (m / 3) := by
        simp only [List.length_cons] at hsteps
        nlinarith
      exact ih R' C' marked₁ newF₁ _ hsteps₁
        (by cases h : st.isRow <;> simpa [h] using hR₁)
        (by cases h : st.isRow <;> simpa [h] using hC₁)

/-- Leaf postcondition for `exploreTree`: any `some L` leaf yields at least $\lfloor m / 5 \rfloor$
distinct marked lots, all of generation at most $G$. -/
def OptLotInv (m G : ℕ) : Option (List MarkedLot) → Finset (ℕ × ℕ) → Prop
  | none, _ => True
  | some L, _ =>
    m / 5 ≤ L.length ∧ (L.map fun v ↦ (v.col, v.row)).Nodup ∧ ∀ v ∈ L, v.gen ≤ G

/-- Freshness and postcondition theorem for `exploreTree`: starting from any valid state with
`st.gen + rem = Nat.log 2 m + 1` and `2 ^ st.gen ≤ st.frontier.length`, `exploreTree` queries
only fresh lots in $[0, m - 1]^2 \setminus U$ and satisfies `OptLotInv m (Nat.log 2 m + 1)`. -/
theorem freshWith_exploreTree {m : ℕ} :
    ∀ (rem : ℕ) {st : ExploreState} {U : Finset (ℕ × ℕ)},
      StateInv m st U → st.gen + rem = Nat.log 2 m + 1 → 2 ^ st.gen ≤ st.frontier.length →
      (exploreTree m (m / 5) rem (.cont st)).FreshWith m (OptLotInv m (Nat.log 2 m + 1)) U := by
  intro rem
  induction rem with
  | zero =>
    intro st U hst hgen hpow
    have hle : st.frontier.length ≤ m := frontier_length_le_of_stateInv hst
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    rw [Nat.add_zero] at hgen
    rw [hgen] at hpow
    omega
  | succ rem ih =>
    intro st U hst hgen hpow
    dsimp only [exploreTree]
    refine StateTree.freshWith_bind (freshWith_genTree hst) ?_
    intro a U' ha
    cases a with
    | failed => simp [exploreTree, OptLotInv]
    | reached L =>
      obtain ⟨h1, h2, h3⟩ := ha
      rw [exploreTree, StateTree.freshWith_leaf]
      exact ⟨h1, h2, fun v hv ↦ (h3 v hv).trans (by omega)⟩
    | cont st' =>
      obtain ⟨hst', hgen', hlen'⟩ := ha
      refine ih hst' (by omega) ?_
      rw [hgen', pow_succ']
      omega

private lemma freshWith_eval_exists {α : Type*} {r m : ℕ} {P : α → Finset (ℕ × ℕ) → Prop}
    {U₀ : Finset (ℕ × ℕ)} {t : StateTree α} (ht : t.FreshWith m P U₀) (S : Set (ℤ × ℤ)) :
    ∃ U₁, P (t.eval r S) U₁ := by
  classical
  induction t generalizing U₀ with
  | leaf a =>
    rw [StateTree.freshWith_leaf] at ht
    rw [StateTree.eval_leaf]
    exact ⟨U₀, ht⟩
  | branch c l isRow Lt Rt ihL ihR =>
    rw [StateTree.freshWith_branch] at ht
    obtain ⟨_, _, _, hL, hR⟩ := ht
    rw [StateTree.eval_branch]
    split_ifs
    · exact ihL hL
    · exact ihR hR

/-- Soundness of `exploreTree`: whenever `exploreTree` returns `some L` on a configuration $S_1$,
$L$ is a valid marked-lot list in $S_1$ with at least $\lfloor m / 5 \rfloor$ distinct lots, all
of generation at most $\lfloor \log_2 m \rfloor + 1$. -/
theorem eval_exploreTree_lotsValid {r m : ℕ} :
    ∀ (rem : ℕ) {st : ExploreState} {U : Finset (ℕ × ℕ)} {S₁ : Set (ℤ × ℤ)}
      {L : List MarkedLot},
      StateInv m st U → st.gen + rem = Nat.log 2 m + 1 → 2 ^ st.gen ≤ st.frontier.length →
      LotsValid r m st.marked S₁ →
      (exploreTree m (m / 5) rem (.cont st)).eval r S₁ = some L →
      LotsValid r m L S₁ ∧ m / 5 ≤ L.length ∧
        (L.map fun v ↦ (v.col, v.row)).Nodup ∧ ∀ v ∈ L, v.gen ≤ Nat.log 2 m + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro st U _ _ hst hgen hpow _ _
    have hle : st.frontier.length ≤ m := frontier_length_le_of_stateInv hst
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    rw [Nat.add_zero] at hgen
    rw [hgen] at hpow
    omega
  | succ rem ih =>
    intro st U S₁ L hst hgen hpow hL hev
    have hopt : ∃ U₁, OptLotInv m (Nat.log 2 m + 1)
        ((exploreTree m (m / 5) (rem + 1) (.cont st)).eval r S₁) U₁ :=
      freshWith_eval_exists (freshWith_exploreTree (rem + 1) hst hgen hpow) S₁
    rw [hev] at hopt
    obtain ⟨_, hlen, hnodup, hgen_le⟩ := hopt
    refine ⟨?_, hlen, hnodup, hgen_le⟩
    dsimp only [exploreTree] at hev
    rw [StateTree.eval_bind] at hev
    have hgen_lv := eval_genTree_lotsValid (target := m / 5) hst hL
    have hgen_fw := freshWith_eval_exists (r := r) (freshWith_genTree (target := m / 5) hst) S₁
    rcases hg_eq : (genTree m (m / 5) st).eval r S₁ with L' | st' | _
    · rw [hg_eq] at hev hgen_lv
      simp only [exploreTree, StateTree.eval_leaf, Option.some.injEq] at hev
      exact hev ▸ hgen_lv
    · rw [hg_eq] at hev hgen_lv hgen_fw
      obtain ⟨U₁, hst', hgen', hlen'⟩ := hgen_fw
      have hpow' : 2 ^ st'.gen ≤ st'.frontier.length := by rw [hgen', pow_succ']; omega
      exact (ih hst' (by omega) hpow' hgen_lv hev).1
    · rw [hg_eq] at hev
      simp [exploreTree] at hev

/-- The failure event `{S₁ | tr.eval r S₁ = none}` of any `Option`-valued `StateTree` is
measurable. -/
theorem measurableSet_stateTree_eval_none {α : Type*} (r : ℕ)
    (tr : StateTree (Option α)) :
    MeasurableSet {S₁ : Set (ℤ × ℤ) | tr.eval r S₁ = none} := by
  have heq : {S₁ : Set (ℤ × ℤ) | tr.eval r S₁ = none} =
      {S₁ : Set (ℤ × ℤ) | (tr.map Option.isSome).eval r S₁ = false} := by
    ext S₁
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, StateTree.eval_map]
    cases tr.eval r S₁ <;> simp
  rw [heq]
  exact measurableSet_stateTree_eval_false r (tr.map Option.isSome)

/-- Exponential failure-probability upper bound for the alternating row/column branching
exploration `exploreTree`: conditioned on any measurable $U$-box event $E$, the failure event
has probability at most $\mathbb{P}(E) \sum_{k = 0}^{\mathrm{rem} - 1} e^{-2^{g + k} c_0}$ with
$c_0 = \lfloor m / 3 \rfloor (p')^{r - 1} / 7$. -/
theorem prob_exploreTree_eval_none_le {r m : ℕ} (hm : 10 ≤ m) (p' : unitInterval)
    (h4 : 4 ≤ ((m / 3 : ℕ) : ℝ) * (p' : ℝ) ^ (r - 1)) :
    let c₀ : ℝ := ((m / 3 : ℕ) : ℝ) * (p' : ℝ) ^ (r - 1) / 7
    ∀ (rem : ℕ) {st : ExploreState} {U : Finset (ℕ × ℕ)} {E : Set (Set (ℤ × ℤ))},
      StateInv m st U → st.gen + rem = Nat.log 2 m + 1 → 2 ^ st.gen ≤ st.frontier.length →
      MeasurableSet E → DependsOnBoxes r U E →
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real
          (E ∩ {S₁ | (exploreTree m (m / 5) rem (.cont st)).eval r S₁ = none}) ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E *
          ∑ k ∈ Finset.range rem, Real.exp (-((2 ^ (st.gen + k) : ℕ) : ℝ) * c₀) := by
  intro c₀ rem
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; linarith
  induction rem with
  | zero =>
    intro st U _ hst hgen hpow _ _
    have hle : st.frontier.length ≤ m := frontier_length_le_of_stateInv hst
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    rw [Nat.add_zero] at hgen
    rw [hgen] at hpow
    omega
  | succ rem ih =>
    intro st U E hst hgen hpow hmE hE
    let t := genTree m (m / 5) st
    let failLeaf : GenOutcome → Set (ℤ × ℤ) → Prop := fun a S₁ ↦
      GenOutcome.isOk a = true ∧ (exploreTree m (m / 5) rem a).eval r S₁ = none
    let E₁ : Set (Set (ℤ × ℤ)) := E ∩ {S₁ | (t.map GenOutcome.isOk).eval r S₁ = false}
    let E₂ : Set (Set (ℤ × ℤ)) := E ∩ {S₁ | failLeaf (t.eval r S₁) S₁}
    have hsub : E ∩ {S₁ | (exploreTree m (m / 5) (rem + 1) (.cont st)).eval r S₁ = none} ⊆
        E₁ ∪ E₂ := by
      intro S₁ ⟨hSE, hnone⟩
      simp only [Set.mem_ofPred_eq, exploreTree, StateTree.eval_bind] at hnone
      by_cases hok : GenOutcome.isOk (t.eval r S₁) = true
      · exact Or.inr ⟨hSE, hok, hnone⟩
      · refine Or.inl ⟨hSE, ?_⟩
        rw [Set.mem_ofPred_eq, StateTree.eval_map]
        exact Bool.eq_false_iff.mpr hok
    have hle_union :
        μ.real (E ∩ {S₁ | (exploreTree m (m / 5) (rem + 1) (.cont st)).eval r S₁ = none}) ≤
          μ.real E₁ + μ.real E₂ :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
        (measureReal_union_le E₁ E₂)
    have hfresh_ok : (t.map GenOutcome.isOk).FreshWith m (fun _ _ ↦ True) U :=
      StateTree.freshWith_map (freshWith_genTree hst) fun _ _ _ ↦ trivial
    have hb_ok := hasFailBounds_genTree hm hst
    have hmax_ok : ((2 * st.frontier.length : ℕ) : ℝ) ≤
        ((st.frontier.length * (m / 3) : ℕ) : ℝ) * (p' : ℝ) ^ (r - 1) / 2 := by
      push_cast
      have hf_nn : (0 : ℝ) ≤ (st.frontier.length : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hE₁ : μ.real E₁ ≤ μ.real E * Real.exp (-((2 ^ st.gen : ℕ) : ℝ) * c₀) := by
      have hch := lotTree_chernoff_bound p' hfresh_ok hb_ok hmax_ok hmE hE
      refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg)
      have hpow_r : ((2 ^ st.gen : ℕ) : ℝ) ≤ (st.frontier.length : ℝ) := Nat.cast_le.mpr hpow
      have heq_c : -(((st.frontier.length * (m / 3) : ℕ) : ℝ) * (p' : ℝ) ^ (r - 1)) / 7 =
          -(st.frontier.length : ℝ) * c₀ := by
        dsimp only [c₀]; push_cast; ring
      rw [heq_c]
      nlinarith
    let δ_rem : ℝ :=
      ∑ k ∈ Finset.range rem, Real.exp (-((2 ^ (st.gen + 1 + k) : ℕ) : ℝ) * c₀)
    have hδ_nn : 0 ≤ δ_rem := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hmfail : ∀ a, MeasurableSet {S₁ | failLeaf a S₁} := by
      intro a
      by_cases ha : GenOutcome.isOk a = true
      · convert measurableSet_stateTree_eval_none r (exploreTree m (m / 5) rem a) using 1
        ext S₁; simp [failLeaf, ha]
      · convert MeasurableSet.empty using 1
        ext S₁; simp [failLeaf, ha]
    have hE₂ : μ.real E₂ ≤ μ.real E * δ_rem := by
      refine stateTree_leaf_union_bound p' (freshWith_genTree hst) hmE hE failLeaf hmfail ?_
      intro a U' ha E' hmE' hE'
      cases a with
      | failed =>
        have hemp : E' ∩ {S₁ | failLeaf .failed S₁} = ∅ := by
          ext S₁; simp [failLeaf, GenOutcome.isOk]
        rw [hemp, measureReal_empty]
        exact mul_nonneg measureReal_nonneg hδ_nn
      | reached L =>
        have hemp : E' ∩ {S₁ | failLeaf (.reached L) S₁} = ∅ := by
          ext S₁; simp [failLeaf, exploreTree]
        rw [hemp, measureReal_empty]
        exact mul_nonneg measureReal_nonneg hδ_nn
      | cont st' =>
        obtain ⟨hst', hgen', hlen'⟩ := ha
        have hpow' : 2 ^ st'.gen ≤ st'.frontier.length := by rw [hgen', pow_succ']; omega
        have heq_set : E' ∩ {S₁ | failLeaf (.cont st') S₁} =
            E' ∩ {S₁ | (exploreTree m (m / 5) rem (.cont st')).eval r S₁ = none} := by
          ext S₁; simp [failLeaf, GenOutcome.isOk]
        rw [heq_set]
        have hih := ih hst' (by omega) hpow' hmE' hE'
        simpa [δ_rem, hgen'] using hih
    have hsum_eq : Real.exp (-((2 ^ st.gen : ℕ) : ℝ) * c₀) + δ_rem =
        ∑ k ∈ Finset.range (rem + 1), Real.exp (-((2 ^ (st.gen + k) : ℕ) : ℝ) * c₀) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show st.gen + (k + 1) = st.gen + 1 + k by omega]
    calc
      μ.real (E ∩ {S₁ | (exploreTree m (m / 5) (rem + 1) (.cont st)).eval r S₁ = none})
        ≤ μ.real E₁ + μ.real E₂ := hle_union
      _ ≤ μ.real E * Real.exp (-((2 ^ st.gen : ℕ) : ℝ) * c₀) + μ.real E * δ_rem :=
          add_le_add hE₁ hE₂
      _ = μ.real E * (Real.exp (-((2 ^ st.gen : ℕ) : ℝ) * c₀) + δ_rem) := (mul_add _ _ _).symm
      _ = μ.real E *
            ∑ k ∈ Finset.range (rem + 1), Real.exp (-((2 ^ (st.gen + k) : ℕ) : ℝ) * c₀) := by
          rw [hsum_eq]

end BranchingExploration

end Papers.arxiv_2305_04378
