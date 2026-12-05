module

/- Source paper attribution (adapted work): Adapted from "A universal right tail upper bound for
supercritical Galton-Watson processes with bounded offspring" by John Fernley and Emmanuel Jacob,
arXiv:2307.07241 (v2), https://arxiv.org/abs/2307.07241, Copyright © 2023 John Fernley and
Emmanuel Jacob, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided "as is" without warranties (see
Section 5 of CC BY 4.0). Modifications: adapted into an AI-generated Lean 4 formalization; no
endorsement by the original authors is implied. -/

public import «Papers».arxiv_2307_07241.BfsTrace

/-!
# Depth-Truncated Exploration Tree and Recursive Generation Bound

This module constructs the multitype breadth-first exploration tree
`Papers.arxiv_2307_07241.ExploreTree` and its depth-truncated realization
`Papers.arxiv_2307_07241.gwExploreDepth` from `Papers.arxiv_2307_07241.BfsTrace`:

1. **Exploration tree type and invariants**:
   `Papers.arxiv_2307_07241.ExploreTree` (`leaf` and `node` constructors), `Countable` and
   `DiscreteMeasurableSpace` instances, `numInternal`, `depth`, `leaves`, `exploredPairs`, and the
   structural inequality `T.depth ≤ T.numInternal`.
2. **Depth stabilization and leaf-cylinder geometry**:
   measurability of `{ω | gwExploreDepth a d m D w k₀ ω = T}`, depth stabilization for
   `T.depth < D`, monotonicity of `numInternal` in `D`,
   `{r ≤ (gwExploreDepth ... r ...).numInternal} =`
   `{∃ D, r ≤ (gwExploreDepth ... D ...).numInternal}`,
   pairwise prefix-freeness of leaf words, disjointness from `T.exploredPairs`, and the exact
   cylinder/non-triggering characterization when `T.depth < D`.
3. **Recursive generation bound and bounded-offspring leaf-weight inequality**:
   `Papers.arxiv_2307_07241.ulamHarrisGenSize_le_exploreTree` (equation (3)) and
   `Papers.arxiv_2307_07241.leafWeightSum_le_of_isBounded` (`∑_{j ∈ ℓ_T} m^{-k_j} ≤ 3 a d |i_T|`
   for `1 ≤ |i_T|`; the `1 ≤ |i_T|` hypothesis handles the `|i_T| = 0` boundary case where the root
   is a leaf of type `0` and the sum equals `1`).

## Main declarations

- `Papers.arxiv_2307_07241.ExploreTree`, `Papers.arxiv_2307_07241.ExploreTree.numInternal`,
  `Papers.arxiv_2307_07241.ExploreTree.depth`, `Papers.arxiv_2307_07241.ExploreTree.leaves`,
  `Papers.arxiv_2307_07241.ExploreTree.exploredPairs`,
  `Papers.arxiv_2307_07241.ExploreTree.IsBounded`.
- `Papers.arxiv_2307_07241.gwExploreDepth`,
  `Papers.arxiv_2307_07241.ExploreTree.depth_le_numInternal`,
  `Papers.arxiv_2307_07241.measurableSet_gwExploreDepth_eq`,
  `Papers.arxiv_2307_07241.gwExploreDepth_congr_of_depth_lt`,
  `Papers.arxiv_2307_07241.monotone_numInternal_gwExploreDepth`,
  `Papers.arxiv_2307_07241.exists_le_numInternal_iff`.
- `Papers.arxiv_2307_07241.leaves_nodup_fst_of_gwExploreDepth`,
  `Papers.arxiv_2307_07241.leaves_prefixFree_of_gwExploreDepth`,
  `Papers.arxiv_2307_07241.leaves_disjoint_exploredPairs_of_gwExploreDepth`,
  `Papers.arxiv_2307_07241.gwExploreDepth_eq_iff_of_depth_lt`,
  `Papers.arxiv_2307_07241.leafWeightSum_le_of_isBounded`,
  `Papers.arxiv_2307_07241.ulamHarrisGenSize_le_exploreTree`.

## Source correspondence

- `main.tex` (`arXiv:2307.07241v2`), Section 2:
  - Recursive multitype branching tree $T$ with internal nodes $i_T$ and leaves $L_T$:
    `Papers.arxiv_2307_07241.ExploreTree`, `Papers.arxiv_2307_07241.gwExploreDepth`.
  - Equation (3): `Papers.arxiv_2307_07241.ulamHarrisGenSize_le_exploreTree`.
  - Leaf-weight bound `\sum_{\ell \in L_T} m^{-|\ell|} \le 3 a d |i_T|` (for `1 ≤ |i_T|`, line 441):
    `Papers.arxiv_2307_07241.leafWeightSum_le_of_isBounded`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2307_07241

open ProbabilityTheory

/-! ### 1. Exploration tree type, countability, and structural invariants -/

section ExploreTreeDefs

/-- Finite multitype breadth-first exploration tree constructed by witnessing `W_l > a d` on
remaining subtrees up to bounded depth. -/
inductive ExploreTree : Type
  | leaf (word : List ℕ) (nodeType : ℕ)
  | node (word : List ℕ) (nodeType : ℕ) (trace : GWTriggerTrace) (children : List ExploreTree)

private inductive ExploreToken : Type
  | leafTok (word : List ℕ) (nodeType : ℕ)
  | nodeTok (word : List ℕ) (nodeType : ℕ) (trace : GWTriggerTrace) (arity : ℕ)

private def encodeExploreToken :
    ExploreToken → List ℕ ⊕ (List ℕ × ℕ × GWTriggerTrace × ℕ)
  | .leafTok w k => Sum.inl (k :: w)
  | .nodeTok w k tr n => Sum.inr (w, k, tr, n)

private lemma encodeExploreToken_injective : Function.Injective encodeExploreToken := by
  intro a b h
  cases a <;> cases b <;> simp only [encodeExploreToken, Sum.inl.injEq, Sum.inr.injEq,
    List.cons.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private instance : Countable ExploreToken := encodeExploreToken_injective.countable

private def serializeExploreTree : ExploreTree → List ExploreToken
  | .leaf w k => [.leafTok w k]
  | .node w k tr ch => .nodeTok w k tr ch.length :: serializeList ch
where
  serializeList : List ExploreTree → List ExploreToken
    | [] => []
    | t :: ts => serializeExploreTree t ++ serializeList ts

private def treeFuel : ExploreTree → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ ch => 1 + listFuel ch
where
  listFuel : List ExploreTree → ℕ
    | [] => 0
    | t :: ts => treeFuel t + listFuel ts

private def parseTree : ℕ → List ExploreToken → Option (ExploreTree × List ExploreToken)
  | 0, _ => none
  | _ + 1, .leafTok w k :: rest => some (.leaf w k, rest)
  | n + 1, .nodeTok w k tr m :: rest =>
    match parseList n m rest with
    | none => none
    | some (ch, rest') => some (.node w k tr ch, rest')
  | _ + 1, [] => none
where
  parseList : ℕ → ℕ → List ExploreToken → Option (List ExploreTree × List ExploreToken)
    | _, 0, toks => some ([], toks)
    | n, m + 1, toks =>
      match parseTree n toks with
      | none => none
      | some (t, rest) =>
        match parseList n m rest with
        | none => none
        | some (ts, rest') => some (t :: ts, rest')

private lemma parseTree_serialize (t : ExploreTree) (n : ℕ) (rest : List ExploreToken)
    (hn : treeFuel t ≤ n) :
    parseTree n (serializeExploreTree t ++ rest) = some (t, rest) := by
  refine ExploreTree.rec (motive_1 := fun t ↦ ∀ n rest, treeFuel t ≤ n →
      parseTree n (serializeExploreTree t ++ rest) = some (t, rest))
    (motive_2 := fun l ↦ ∀ n rest, treeFuel.listFuel l ≤ n →
      parseTree.parseList n l.length (serializeExploreTree.serializeList l ++ rest) =
        some (l, rest))
    ?_ ?_ ?_ ?_ t n rest hn
  · intro w k n rest hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [treeFuel] at hn; omega⟩
    simp [parseTree, serializeExploreTree]
  · intro w k tr ch ih n rest hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [treeFuel] at hn; omega⟩
    have hm : treeFuel.listFuel ch ≤ m := by simp only [treeFuel] at hn; omega
    simp [parseTree, serializeExploreTree, ih m rest hm]
  · intro n rest _
    simp [parseTree.parseList, serializeExploreTree.serializeList]
  · intro t ts iht ihts n rest hn
    have ht : treeFuel t ≤ n := by simp only [treeFuel.listFuel] at hn; omega
    have hts : treeFuel.listFuel ts ≤ n := by simp only [treeFuel.listFuel] at hn; omega
    simp only [List.length_cons, serializeExploreTree.serializeList, List.append_assoc,
      parseTree.parseList]
    rw [iht n (serializeExploreTree.serializeList ts ++ rest) ht]
    dsimp only
    rw [ihts n rest hts]

private lemma serializeExploreTree_injective : Function.Injective serializeExploreTree := by
  intro t₁ t₂ h
  let n := max (treeFuel t₁) (treeFuel t₂)
  have h1 := parseTree_serialize t₁ n [] (le_max_left _ _)
  have h2 := parseTree_serialize t₂ n [] (le_max_right _ _)
  rw [List.append_nil] at h1 h2
  rw [h, h2] at h1
  exact congrArg Prod.fst (Option.some.inj h1).symm

instance instCountableExploreTree : Countable ExploreTree :=
  serializeExploreTree_injective.countable

instance instMeasurableSpaceExploreTree : MeasurableSpace ExploreTree := ⊤

instance instDiscreteMeasurableSpaceExploreTree : DiscreteMeasurableSpace ExploreTree :=
  ⟨fun _ ↦ trivial⟩

/-- Number of internal nodes `|i_T|` of an `ExploreTree`. -/
def ExploreTree.numInternal : ExploreTree → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ ch => 1 + numInternalList ch
where
  numInternalList : List ExploreTree → ℕ
    | [] => 0
    | t :: ts => t.numInternal + numInternalList ts

private lemma numInternalList_eq (ch : List ExploreTree) :
    ExploreTree.numInternal.numInternalList ch = (ch.map ExploreTree.numInternal).sum := by
  induction ch with
  | nil => rfl
  | cons t ts ih => simp [ExploreTree.numInternal.numInternalList, ih]

@[simp, grind =]
theorem ExploreTree.numInternal_leaf (w : List ℕ) (k : ℕ) :
    (ExploreTree.leaf w k).numInternal = 0 := by rfl

@[simp, grind =]
theorem ExploreTree.numInternal_node (w : List ℕ) (k : ℕ) (tr : GWTriggerTrace)
    (ch : List ExploreTree) :
    (ExploreTree.node w k tr ch).numInternal = 1 + (ch.map ExploreTree.numInternal).sum := by
  rw [ExploreTree.numInternal, numInternalList_eq]

/-- Depth of an `ExploreTree`. -/
def ExploreTree.depth : ExploreTree → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ ch => 1 + depthList ch
where
  depthList : List ExploreTree → ℕ
    | [] => 0
    | t :: ts => max t.depth (depthList ts)

private lemma depthList_eq (ch : List ExploreTree) :
    ExploreTree.depth.depthList ch = (ch.map ExploreTree.depth).foldr max 0 := by
  induction ch with
  | nil => rfl
  | cons t ts ih => simp [ExploreTree.depth.depthList, ih]

@[simp, grind =]
theorem ExploreTree.depth_leaf (w : List ℕ) (k : ℕ) :
    (ExploreTree.leaf w k).depth = 0 := by rfl

@[simp, grind =]
theorem ExploreTree.depth_node (w : List ℕ) (k : ℕ) (tr : GWTriggerTrace)
    (ch : List ExploreTree) :
    (ExploreTree.node w k tr ch).depth = 1 + (ch.map ExploreTree.depth).foldr max 0 := by
  rw [ExploreTree.depth, depthList_eq]

private lemma foldr_max_le_sum (l : List ℕ) : l.foldr max 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, List.sum_cons]
    exact max_le (Nat.le_add_right _ _) (ih.trans (Nat.le_add_left _ _))

/-- Depth is always bounded above by the number of internal nodes: `T.depth ≤ T.numInternal`. -/
theorem ExploreTree.depth_le_numInternal (T : ExploreTree) : T.depth ≤ T.numInternal := by
  refine ExploreTree.rec (motive_1 := fun t ↦ t.depth ≤ t.numInternal)
    (motive_2 := fun l ↦ (l.map ExploreTree.depth).sum ≤ (l.map ExploreTree.numInternal).sum)
    (fun _ _ ↦ le_rfl) ?_ le_rfl ?_ T
  · intro _ _ _ ch hch
    simp only [ExploreTree.depth_node, ExploreTree.numInternal_node]
    exact Nat.add_le_add_left ((foldr_max_le_sum (ch.map ExploreTree.depth)).trans hch) 1
  · intro t ts iht ihts
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add iht ihts

/-- List of leaf `(word, type)` pairs of an `ExploreTree`. -/
def ExploreTree.leaves : ExploreTree → List (List ℕ × ℕ)
  | .leaf w k => [(w, k)]
  | .node _ _ _ ch => leavesList ch
where
  leavesList : List ExploreTree → List (List ℕ × ℕ)
    | [] => []
    | t :: ts => t.leaves ++ leavesList ts

private lemma leavesList_eq (ch : List ExploreTree) :
    ExploreTree.leaves.leavesList ch = ch.flatMap ExploreTree.leaves := by
  induction ch with
  | nil => rfl
  | cons t ts ih => simp [ExploreTree.leaves.leavesList, ih]

@[simp, grind =]
theorem ExploreTree.leaves_leaf (w : List ℕ) (k : ℕ) :
    (ExploreTree.leaf w k).leaves = [(w, k)] := by rfl

@[simp, grind =]
theorem ExploreTree.leaves_node (w : List ℕ) (k : ℕ) (tr : GWTriggerTrace)
    (ch : List ExploreTree) :
    (ExploreTree.node w k tr ch).leaves = ch.flatMap ExploreTree.leaves := by
  rw [ExploreTree.leaves, leavesList_eq]

/-- List of all explored `(word, offspringCount)` pairs recorded across internal nodes of `T`. -/
def ExploreTree.exploredPairs : ExploreTree → List (List ℕ × ℕ)
  | .leaf _ _ => []
  | .node w _ tr ch => tr.explored.map (fun p ↦ (w ++ p.1, p.2)) ++ exploredList ch
where
  exploredList : List ExploreTree → List (List ℕ × ℕ)
    | [] => []
    | t :: ts => t.exploredPairs ++ exploredList ts

private lemma exploredList_eq (ch : List ExploreTree) :
    ExploreTree.exploredPairs.exploredList ch = ch.flatMap ExploreTree.exploredPairs := by
  induction ch with
  | nil => rfl
  | cons t ts ih => simp [ExploreTree.exploredPairs.exploredList, ih]

@[simp, grind =]
theorem ExploreTree.exploredPairs_leaf (w : List ℕ) (k : ℕ) :
    (ExploreTree.leaf w k).exploredPairs = [] := by rfl

@[simp, grind =]
theorem ExploreTree.exploredPairs_node (w : List ℕ) (k : ℕ) (tr : GWTriggerTrace)
    (ch : List ExploreTree) :
    (ExploreTree.node w k tr ch).exploredPairs =
      tr.explored.map (fun p ↦ (w ++ p.1, p.2)) ++ ch.flatMap ExploreTree.exploredPairs := by
  rw [ExploreTree.exploredPairs, exploredList_eq]

/-- Bounded-offspring property of an exploration tree: every recorded offspring count in
`T.exploredPairs` is `≤ d`. -/
def ExploreTree.IsBounded (d : ℕ) (T : ExploreTree) : Prop :=
  ∀ p ∈ T.exploredPairs, p.2 ≤ d

@[simp, grind =]
theorem ExploreTree.isBounded_iff (d : ℕ) (T : ExploreTree) :
    T.IsBounded d ↔ ∀ p ∈ T.exploredPairs, p.2 ≤ d := by rfl

end ExploreTreeDefs

/-! ### 2. Depth-truncated exploration, measurability, and stabilization -/

section ExploreDepth

/-- Depth-`D` breadth-first exploration tree rooted at `(rootWord, k₀)` for configuration `ω`. -/
def gwExploreDepth (a : ℝ) (d : ℕ) (m : ℝ) : ℕ → List ℕ → ℕ → (List ℕ → ℕ) → ExploreTree
  | 0, rootWord, k₀, _ => ExploreTree.leaf rootWord k₀
  | D + 1, rootWord, k₀, ω =>
    match gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none => ExploreTree.leaf rootWord k₀
    | some tr =>
      ExploreTree.node rootWord k₀ tr
        (tr.children.map fun c ↦ gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω)

@[simp, grind =]
theorem gwExploreDepth_zero (a : ℝ) (d : ℕ) (m : ℝ) (rootWord : List ℕ) (k₀ : ℕ)
    (ω : List ℕ → ℕ) :
    gwExploreDepth a d m 0 rootWord k₀ ω = ExploreTree.leaf rootWord k₀ := by rfl

@[simp, grind =]
theorem gwExploreDepth_succ (a : ℝ) (d : ℕ) (m : ℝ) (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ)
    (ω : List ℕ → ℕ) :
    gwExploreDepth a d m (D + 1) rootWord k₀ ω =
      match gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
      | none => ExploreTree.leaf rootWord k₀
      | some tr =>
        ExploreTree.node rootWord k₀ tr
          (tr.children.map fun c ↦ gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω) := by rfl

private lemma gwExploreDepth_eq_leaf_iff (a : ℝ) (d : ℕ) (m : ℝ) (D : ℕ) (rootWord : List ℕ)
    (k₀ : ℕ) (ω : List ℕ → ℕ) (w : List ℕ) (k : ℕ) :
    gwExploreDepth a d m D rootWord k₀ ω = ExploreTree.leaf w k → w = rootWord ∧ k = k₀ := by
  cases D with
  | zero =>
    intro h
    simp only [gwExploreDepth_zero, ExploreTree.leaf.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | succ D =>
    intro h
    rw [gwExploreDepth_succ] at h
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none =>
      simp only [htr, ExploreTree.leaf.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    | some tr =>
      simp only [htr] at h
      exact False.elim (ExploreTree.noConfusion h)

/-- Measurability of `{ω | gwExploreDepth a d m D rootWord k₀ ω = T}` for every tree `T`. -/
theorem measurableSet_gwExploreDepth_eq {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    ∀ (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (T : ExploreTree),
      MeasurableSet {ω : List ℕ → ℕ | gwExploreDepth a d m D rootWord k₀ ω = T} := by
  intro D
  induction D with
  | zero =>
    intro rootWord k₀ T
    cases T with
    | leaf w k =>
      by_cases h : w = rootWord ∧ k = k₀
      · rcases h with ⟨rfl, rfl⟩; simp
      · have heq : {ω : List ℕ → ℕ | gwExploreDepth a d m 0 rootWord k₀ ω =
            ExploreTree.leaf w k} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, gwExploreDepth_zero,
            ExploreTree.leaf.injEq]
          exact fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
        rw [heq]; exact MeasurableSet.empty
    | node _ _ _ _ => simp
  | succ D ih =>
    intro rootWord k₀ T
    cases T with
    | leaf w k =>
      by_cases h : w = rootWord ∧ k = k₀
      · rcases h with ⟨rfl, rfl⟩
        have heq : {ω : List ℕ → ℕ | gwExploreDepth a d m (D + 1) w k ω =
            ExploreTree.leaf w k} =
            (ulamHarrisShift w) ⁻¹' {ω' | gwBfsTrace a d m k ω' = none} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, gwExploreDepth_succ]
          cases gwBfsTrace a d m k (ulamHarrisShift w ω) <;> simp
        rw [heq]
        exact (measurable_ulamHarrisShift w) (measurableSet_gwBfsTrace_eq_none a d m k)
      · have heq : {ω : List ℕ → ℕ | gwExploreDepth a d m (D + 1) rootWord k₀ ω =
            ExploreTree.leaf w k} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h' ↦ h (gwExploreDepth_eq_leaf_iff a d m (D + 1) rootWord k₀ ω w k h')
        rw [heq]; exact MeasurableSet.empty
    | node w k tr ch =>
      by_cases h : w = rootWord ∧ k = k₀ ∧ ch.length = tr.children.length
      · rcases h with ⟨rfl, rfl, hlen⟩
        have heq : {ω : List ℕ → ℕ | gwExploreDepth a d m (D + 1) w k ω =
            ExploreTree.node w k tr ch} =
            ((ulamHarrisShift w) ⁻¹' {ω' | gwBfsTrace a d m k ω' = some tr}) ∩
              ⋂ i : Fin ch.length, {ω | gwExploreDepth a d m D
                (w ++ (tr.children[i.1]'(hlen ▸ i.2)).1)
                (tr.children[i.1]'(hlen ▸ i.2)).2 ω = ch[i.1]} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
            gwExploreDepth_succ]
          cases htr : gwBfsTrace a d m k (ulamHarrisShift w ω) with
          | none => simp
          | some tr' =>
            simp only [ExploreTree.node.injEq, true_and]
            refine ⟨fun ⟨htr_eq, hch_eq⟩ ↦ ?_, fun ⟨htr_eq, hch_eq⟩ ↦ ?_⟩
            · subst htr_eq
              refine ⟨rfl, fun i ↦ ?_⟩
              have hget := congrArg (fun l : List ExploreTree ↦ l[i.1]?) hch_eq
              rw [List.getElem?_eq_getElem (by simpa [hlen] using i.2),
                List.getElem?_eq_getElem i.2] at hget
              simpa using Option.some.inj hget
            · have htr' : tr' = tr := Option.some.inj htr_eq
              subst htr'
              refine ⟨rfl, List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
              simpa using hch_eq ⟨i, hi₂⟩
        rw [heq]
        refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i ↦ ih _ _ _)
        exact (measurable_ulamHarrisShift w) (measurableSet_gwBfsTrace_eq_some ha hm tr)
      · have heq : {ω : List ℕ → ℕ | gwExploreDepth a d m (D + 1) rootWord k₀ ω =
            ExploreTree.node w k tr ch} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, gwExploreDepth_succ]
          cases gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
          | none => simp
          | some tr' =>
            simp only [ExploreTree.node.injEq]
            rintro ⟨rfl, rfl, rfl, hch_eq⟩
            have hlen_eq := congrArg List.length hch_eq
            simp at hlen_eq
            exact h ⟨rfl, rfl, hlen_eq.symm⟩
        rw [heq]; exact MeasurableSet.empty

/-- Measurability of `ω ↦ gwExploreDepth a d m D rootWord k₀ ω`. -/
@[fun_prop]
theorem measurable_gwExploreDepth {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) :
    Measurable (gwExploreDepth a d m D rootWord k₀) := by
  intro s _
  have heq : (gwExploreDepth a d m D rootWord k₀) ⁻¹' s =
      ⋃ T ∈ s, {ω : List ℕ → ℕ | gwExploreDepth a d m D rootWord k₀ ω = T} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable s) fun T _ ↦
    measurableSet_gwExploreDepth_eq ha hm D rootWord k₀ T

private lemma mem_depth_lt_of_foldr_max_lt {l : List ℕ} {M : ℕ} (h : l.foldr max 0 < M) :
    ∀ x ∈ l, x < M := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact lt_of_le_of_lt (le_max_left _ _) h
    · exact ih (lt_of_le_of_lt (le_max_right _ _) h) x hx'

/-- Stabilization in depth: if `T = gwExploreDepth a d m D rootWord k₀ ω` satisfies `T.depth < D`,
then every `D' ≥ D` produces the exact same tree `T`. -/
theorem gwExploreDepth_congr_of_depth_lt (a : ℝ) (d : ℕ) (m : ℝ) :
    ∀ {D D' : ℕ} (rootWord : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ),
      (gwExploreDepth a d m D rootWord k₀ ω).depth < D →
      D ≤ D' →
      gwExploreDepth a d m D' rootWord k₀ ω = gwExploreDepth a d m D rootWord k₀ ω := by
  intro D
  induction D with
  | zero =>
    intro _ _ _ _ hlt _
    omega
  | succ D ih =>
    intro D' rootWord k₀ ω hlt hDD'
    obtain ⟨D'', rfl⟩ : ∃ D'', D' = D'' + 1 := ⟨D' - 1, by omega⟩
    have hDD'' : D ≤ D'' := by omega
    rw [gwExploreDepth_succ, gwExploreDepth_succ]
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none => rfl
    | some tr =>
      simp only [ExploreTree.node.injEq, true_and]
      refine List.map_congr_left fun c hc ↦ ?_
      rw [gwExploreDepth_succ, htr, ExploreTree.depth_node] at hlt
      have hlt' : (List.map ExploreTree.depth
          (tr.children.map fun c ↦ gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω)).foldr
          max 0 < D := by omega
      exact ih (rootWord ++ c.1) c.2 ω
        (mem_depth_lt_of_foldr_max_lt hlt' _
          (List.mem_map_of_mem (f := ExploreTree.depth) (List.mem_map_of_mem hc))) hDD''

/-- Monotonicity of `numInternal` with respect to the depth bound `D`. -/
theorem monotone_numInternal_gwExploreDepth (a : ℝ) (d : ℕ) (m : ℝ) (rootWord : List ℕ) (k₀ : ℕ)
    (ω : List ℕ → ℕ) :
    Monotone (fun D ↦ (gwExploreDepth a d m D rootWord k₀ ω).numInternal) := by
  refine monotone_nat_of_le_succ fun D ↦ ?_
  induction D generalizing rootWord k₀ with
  | zero => simp
  | succ D ih =>
    rw [gwExploreDepth_succ, gwExploreDepth_succ]
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none => simp
    | some tr =>
      simp only [ExploreTree.numInternal_node, Nat.add_le_add_iff_left, List.map_map]
      clear htr
      induction tr.children with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        exact Nat.add_le_add (ih (rootWord ++ c.1) c.2) ihc

/-- The event `{|i_T| ≥ r}` at depth `r` equals `{∃ D, |i_T^{(D)}| ≥ r}`. -/
theorem exists_le_numInternal_iff (a : ℝ) (d : ℕ) (m : ℝ) (r : ℕ) (ω : List ℕ → ℕ) :
    r ≤ (gwExploreDepth a d m r [] 0 ω).numInternal ↔
      ∃ D : ℕ, r ≤ (gwExploreDepth a d m D [] 0 ω).numInternal := by
  refine ⟨fun h ↦ ⟨r, h⟩, fun ⟨D, hD⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hdepth : (gwExploreDepth a d m r [] 0 ω).depth < r :=
    lt_of_le_of_lt (ExploreTree.depth_le_numInternal _) hlt
  rcases le_total D r with hDr | hrD
  · have hmono : (gwExploreDepth a d m D [] 0 ω).numInternal ≤
        (gwExploreDepth a d m r [] 0 ω).numInternal :=
      monotone_numInternal_gwExploreDepth a d m [] 0 ω hDr
    omega
  · have heq := gwExploreDepth_congr_of_depth_lt a d m [] 0 ω hdepth hrD
    rw [heq] at hD
    omega

end ExploreDepth

/-! ### 3. Leaf geometry, exact cylinder equivalence, leaf-weight bound, and recursive bound -/

section GeometryAndBounds

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private lemma list_sum_map_nonneg {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private lemma list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma cast_list_sum (l : List ℕ) : (l.sum : ℝ) = (l.map Nat.cast).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma leaf_word_prefix_of_gwExploreDepth (a : ℝ) (d : ℕ) (m : ℝ) :
    ∀ (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ),
      (∀ j ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves, rootWord <+: j.1) ∧
      (∀ p ∈ (gwExploreDepth a d m D rootWord k₀ ω).exploredPairs, rootWord <+: p.1) := by
  intro D
  induction D with
  | zero =>
    intro rootWord k₀ ω
    simp [gwExploreDepth_zero]
  | succ D ih =>
    intro rootWord k₀ ω
    rw [gwExploreDepth_succ]
    cases gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none => simp
    | some tr =>
      simp only [ExploreTree.leaves_node, ExploreTree.exploredPairs_node, List.mem_flatMap,
        List.mem_map, List.mem_append]
      refine ⟨?_, ?_⟩
      · rintro j ⟨t, ⟨c, _, rfl⟩, hj⟩
        exact List.IsPrefix.trans ⟨c.1, rfl⟩ ((ih (rootWord ++ c.1) c.2 ω).1 j hj)
      · rintro p (⟨q, _, rfl⟩ | ⟨t, ⟨c, _, rfl⟩, hp⟩)
        · exact ⟨q.1, rfl⟩
        · exact List.IsPrefix.trans ⟨c.1, rfl⟩ ((ih (rootWord ++ c.1) c.2 ω).2 p hp)

private lemma prefixFree_children_disjoint_append {tr : GWTriggerTrace}
    (hch_pf : ∀ c₁ ∈ tr.children, ∀ c₂ ∈ tr.children, c₁ ≠ c₂ → ¬ (c₁.1 <+: c₂.1))
    {c₁ c₂ : List ℕ × ℕ} (hc₁ : c₁ ∈ tr.children) (hc₂ : c₂ ∈ tr.children) (hne : c₁ ≠ c₂)
    {z₁ z₂ : List ℕ} (heq : c₁.1 ++ z₁ = c₂.1 ++ z₂) : False := by
  rcases List.append_eq_append_iff.mp heq with ⟨u, hpf, _⟩ | ⟨u, hpf, _⟩
  · exact hch_pf c₁ hc₁ c₂ hc₂ hne ⟨u, hpf.symm⟩
  · exact hch_pf c₂ hc₂ c₁ hc₁ hne.symm ⟨u, hpf.symm⟩

private lemma exploreTree_leaf_geometry {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    ∀ (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ),
      ((gwExploreDepth a d m D rootWord k₀ ω).leaves.map Prod.fst).Nodup ∧
      (∀ j₁ ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves,
        ∀ j₂ ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves, j₁ ≠ j₂ → ¬ (j₁.1 <+: j₂.1)) ∧
      (∀ j ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves,
        ∀ p ∈ (gwExploreDepth a d m D rootWord k₀ ω).exploredPairs,
        ∀ w : List ℕ, j.1 ++ w ≠ p.1) := by
  intro D
  induction D with
  | zero =>
    intro rootWord k₀ ω
    simp only [gwExploreDepth_zero, ExploreTree.leaves_leaf, List.map_cons, List.map_nil,
      List.nodup_singleton, ExploreTree.exploredPairs_leaf, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, List.mem_singleton, true_and]
    intro j₁ hj₁ j₂ hj₂ hne
    rw [hj₁, hj₂] at hne
    exact (hne rfl).elim
  | succ D ih =>
    intro rootWord k₀ ω
    rw [gwExploreDepth_succ]
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none =>
      simp only [ExploreTree.leaves_leaf, List.map_cons, List.map_nil, List.nodup_singleton,
        ExploreTree.exploredPairs_leaf, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, List.mem_singleton, true_and]
      intro j₁ hj₁ j₂ hj₂ hne
      rw [hj₁, hj₂] at hne
      exact (hne rfl).elim
    | some tr =>
      have hch_nodup := children_nodup_fst_of_gwBfsTrace ha hm htr
      have hch_pf := children_prefixFree_of_gwBfsTrace ha hm htr
      have hch_disj := children_disjoint_explored_of_gwBfsTrace ha hm htr
      have hsub_ih := fun c : List ℕ × ℕ ↦ ih (rootWord ++ c.1) c.2 ω
      have hsub_pref := fun c : List ℕ × ℕ ↦
        leaf_word_prefix_of_gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω
      refine ⟨?_, ?_, ?_⟩
      · simp only [ExploreTree.leaves_node, List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · rcases List.mem_map.mp ht with ⟨c, _, rfl⟩
          exact (hsub_ih c).1
        · rw [List.pairwise_map, List.pairwise_iff_getElem]
          intro i j hi hj hij
          have hc_fst_ne : tr.children[i].1 ≠ tr.children[j].1 := by
            have hpw := List.pairwise_iff_getElem.mp hch_nodup i j (by simpa using hi)
              (by simpa using hj) hij
            simpa using hpw
          have hc_ne : tr.children[i] ≠ tr.children[j] := fun h ↦ hc_fst_ne (congrArg Prod.fst h)
          refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
          rcases List.mem_map.mp hw₁ with ⟨j₁, hj₁, rfl⟩
          rcases List.mem_map.mp hw₂ with ⟨j₂, hj₂, heq⟩
          rcases (hsub_pref tr.children[i]).1 j₁ hj₁ with ⟨z₁, hz₁⟩
          rcases (hsub_pref tr.children[j]).1 j₂ hj₂ with ⟨z₂, hz₂⟩
          rw [← hz₁, ← hz₂, List.append_assoc, List.append_assoc,
            List.append_cancel_left_eq] at heq
          exact prefixFree_children_disjoint_append hch_pf (List.getElem_mem hi)
            (List.getElem_mem hj) hc_ne heq.symm
      · intro j₁ hj₁ j₂ hj₂ hne hpref
        simp only [ExploreTree.leaves_node, List.mem_flatMap, List.mem_map] at hj₁ hj₂
        rcases hj₁ with ⟨_, ⟨c₁, hc₁, rfl⟩, hj₁⟩
        rcases hj₂ with ⟨_, ⟨c₂, hc₂, rfl⟩, hj₂⟩
        by_cases hc : c₁ = c₂
        · subst hc
          exact (hsub_ih c₁).2.1 j₁ hj₁ j₂ hj₂ hne hpref
        · rcases (hsub_pref c₁).1 j₁ hj₁ with ⟨z₁, hz₁⟩
          rcases (hsub_pref c₂).1 j₂ hj₂ with ⟨z₂, hz₂⟩
          rcases hpref with ⟨w, hw⟩
          rw [← hz₁, ← hz₂, List.append_assoc, List.append_assoc, List.append_assoc,
            List.append_cancel_left_eq] at hw
          exact prefixFree_children_disjoint_append hch_pf hc₁ hc₂ hc hw
      · intro j hj p hp w heq
        simp only [ExploreTree.leaves_node, ExploreTree.exploredPairs_node, List.mem_flatMap,
          List.mem_map, List.mem_append] at hj hp
        rcases hj with ⟨_, ⟨c₁, hc₁, rfl⟩, hj⟩
        rcases (hsub_pref c₁).1 j hj with ⟨z₁, hz₁⟩
        rcases hp with ⟨q, hq, rfl⟩ | ⟨_, ⟨c₂, hc₂, rfl⟩, hp⟩
        · rw [← hz₁, List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
          exact hch_disj c₁ hc₁ q hq (z₁ ++ w) heq
        · rcases (hsub_pref c₂).2 p hp with ⟨z₂, hz₂⟩
          by_cases hc : c₁ = c₂
          · subst hc
            exact (hsub_ih c₁).2.2 j hj p hp w heq
          · rw [← hz₁, ← hz₂, List.append_assoc, List.append_assoc, List.append_assoc,
              List.append_cancel_left_eq] at heq
            exact prefixFree_children_disjoint_append hch_pf hc₁ hc₂ hc heq

/-- Leaf words in a realized exploration tree are duplicate-free. -/
theorem leaves_nodup_fst_of_gwExploreDepth {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ) :
    ((gwExploreDepth a d m D rootWord k₀ ω).leaves.map Prod.fst).Nodup :=
  (exploreTree_leaf_geometry ha hm D rootWord k₀ ω).1

/-- Distinct leaves in a realized exploration tree are pairwise prefix-free. -/
theorem leaves_prefixFree_of_gwExploreDepth {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ) :
    ∀ j₁ ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves,
      ∀ j₂ ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves, j₁ ≠ j₂ → ¬ (j₁.1 <+: j₂.1) :=
  (exploreTree_leaf_geometry ha hm D rootWord k₀ ω).2.1

/-- No word inside any leaf subtree of a realized exploration tree appears in `T.exploredPairs`. -/
theorem leaves_disjoint_exploredPairs_of_gwExploreDepth {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a)
    (hm : 0 ≤ m) (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω : List ℕ → ℕ) :
    ∀ j ∈ (gwExploreDepth a d m D rootWord k₀ ω).leaves,
      ∀ p ∈ (gwExploreDepth a d m D rootWord k₀ ω).exploredPairs,
      ∀ w : List ℕ, j.1 ++ w ≠ p.1 :=
  (exploreTree_leaf_geometry ha hm D rootWord k₀ ω).2.2

/-- Exact characterization of `{ω | gwExploreDepth a d m D rootWord k₀ ω = T}` whenever
`T = gwExploreDepth a d m D rootWord k₀ ω₀` satisfies `T.depth < D`: it equals the finite
explored cylinder intersected with non-triggering at every leaf. -/
theorem gwExploreDepth_eq_iff_of_depth_lt {a : ℝ} {d : ℕ} {m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    ∀ (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω₀ : List ℕ → ℕ) (T : ExploreTree),
      T = gwExploreDepth a d m D rootWord k₀ ω₀ →
      T.depth < D →
      ∀ ω : List ℕ → ℕ,
        gwExploreDepth a d m D rootWord k₀ ω = T ↔
          (∀ p ∈ T.exploredPairs, ω p.1 = p.2) ∧
            (∀ j ∈ T.leaves, ¬ gwTriggers a d m j.2 (ulamHarrisShift j.1 ω)) := by
  intro D
  induction D with
  | zero =>
    intro _ _ _ _ _ hlt
    omega
  | succ D ih =>
    intro rootWord k₀ ω₀ T hT hlt ω
    rw [gwExploreDepth_succ] at hT
    rw [gwExploreDepth_succ]
    cases htr₀ : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω₀) with
    | none =>
      simp only [htr₀] at hT
      subst hT
      simp only [ExploreTree.leaves_leaf, ExploreTree.exploredPairs_leaf, List.not_mem_nil,
        false_implies, implies_true, List.mem_singleton, forall_eq, true_and]
      rw [← gwBfsTrace_eq_none_iff]
      cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
      | none => simp
      | some tr => simp
    | some tr =>
      simp only [htr₀] at hT hlt
      subst hT
      simp only [ExploreTree.depth_node] at hlt
      have hlt' : (List.map ExploreTree.depth
          (tr.children.map fun c ↦ gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀)).foldr
          max 0 < D := by omega
      have hch_lt : ∀ c ∈ tr.children,
          (gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).depth < D := fun c hc ↦
        mem_depth_lt_of_foldr_max_lt hlt' _
          (List.mem_map_of_mem (f := ExploreTree.depth) (List.mem_map_of_mem hc))
      refine ⟨fun h ↦ ?_, fun ⟨hexp, hleaf⟩ ↦ ?_⟩
      · cases htr' : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
        | none => simp [htr'] at h
        | some tr' =>
          simp only [htr'] at h
          rcases ExploreTree.node.inj h with ⟨_, _, rfl, hch_eq⟩
          have hforall : ∀ x ∈ tr'.children,
              gwExploreDepth a d m D (rootWord ++ x.1) x.2 ω =
                gwExploreDepth a d m D (rootWord ++ x.1) x.2 ω₀ := by
            intro x hx
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            have hget := congrArg (fun l : List ExploreTree ↦ l[i]?) hch_eq
            rw [List.getElem?_eq_getElem (by simpa using hi),
              List.getElem?_eq_getElem (by simpa using hi)] at hget
            simpa using Option.some.inj hget
          refine ⟨?_, ?_⟩
          · intro p hp
            rw [ExploreTree.exploredPairs_node, List.mem_append] at hp
            rcases hp with hp | hp
            · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
              exact mem_explored_of_gwBfsTrace_eq_some ha hm htr' q hq
            · simp only [List.mem_flatMap, List.mem_map] at hp
              rcases hp with ⟨_, ⟨c, hc, rfl⟩, hp'⟩
              exact ((ih (rootWord ++ c.1) c.2 ω₀ _ rfl (hch_lt c hc) ω).mp
                (hforall c hc)).1 p hp'
          · intro j hj
            simp only [ExploreTree.leaves_node, List.mem_flatMap, List.mem_map] at hj
            rcases hj with ⟨_, ⟨c, hc, rfl⟩, hj'⟩
            exact ((ih (rootWord ++ c.1) c.2 ω₀ _ rfl (hch_lt c hc) ω).mp
              (hforall c hc)).2 j hj'
      · have htr_eq : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) = some tr := by
          rw [gwBfsTrace_eq_some_iff_of_realized ha hm htr₀]
          intro q hq
          exact hexp (rootWord ++ q.1, q.2)
            (ExploreTree.exploredPairs_node _ _ _ _ ▸
              List.mem_append_left _ (List.mem_map_of_mem hq))
        simp only [htr_eq, ExploreTree.node.injEq, true_and]
        refine List.map_congr_left fun c hc ↦ ?_
        refine (ih (rootWord ++ c.1) c.2 ω₀ _ rfl (hch_lt c hc) ω).mpr ⟨?_, ?_⟩
        · intro p hp
          exact hexp p (ExploreTree.exploredPairs_node _ _ _ _ ▸
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hc, hp⟩))
        · intro j hj
          exact hleaf j (ExploreTree.leaves_node _ _ _ _ ▸
            List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hc, hj⟩)

/-- Bounded-offspring leaf-weight bound: if `1 ≤ T.numInternal` and `T` is realized by a bounded
exploration trace (`T.IsBounded d`), then
`∑ j ∈ T.leaves, m^(-(j.2 : ℤ)) ≤ 3 * a * d * T.numInternal`. -/
theorem leafWeightSum_le_of_isBounded {a : ℝ} {d : ℕ} {m : ℝ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ∀ (D : ℕ) (rootWord : List ℕ) (k₀ : ℕ) (ω₀ : List ℕ → ℕ),
      1 ≤ (gwExploreDepth a d m D rootWord k₀ ω₀).numInternal →
      (gwExploreDepth a d m D rootWord k₀ ω₀).IsBounded d →
      ((gwExploreDepth a d m D rootWord k₀ ω₀).leaves.map fun j ↦ m ^ (-(j.2 : ℤ))).sum ≤
        3 * a * (d : ℝ) * ((gwExploreDepth a d m D rootWord k₀ ω₀).numInternal : ℝ) := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  intro D
  induction D with
  | zero =>
    intro rootWord k₀ ω₀ hnum _
    simp at hnum
  | succ D ih =>
    intro rootWord k₀ ω₀ hnum hbdd
    rw [gwExploreDepth_succ] at hnum hbdd ⊢
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω₀) with
    | none => simp [htr] at hnum
    | some tr =>
      simp only [htr] at hbdd ⊢
      have htr_bdd : tr.IsBounded d := fun p hp ↦
        hbdd (rootWord ++ p.1, p.2)
          (ExploreTree.exploredPairs_node _ _ _ _ ▸ List.mem_append_left _ (List.mem_map_of_mem hp))
      have hch_bdd : ∀ c ∈ tr.children,
          (gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).IsBounded d := by
        intro c hc p hp
        exact hbdd p (ExploreTree.exploredPairs_node _ _ _ _ ▸
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hc, hp⟩))
      set f : ℕ → ℝ := fun k ↦ m ^ (-(k : ℤ))
      have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by positivity
      have hchild_sum := sum_children_weight_le_of_isBounded ha0 hm0 htr htr_bdd f hf_nn
      have h3ad : (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) + (d : ℝ)) * f (k₀ + tr.gen + 1) +
          (a * (d : ℝ) * m ^ (k₀ + tr.gen)) * f (k₀ + tr.gen) ≤ 3 * a * (d : ℝ) := by
        have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
        have hpow_ge : (1 : ℝ) ≤ m ^ (k₀ + tr.gen + 1) := one_le_pow₀ hm
        have hmul_c : ∀ k : ℕ, m ^ k * f k = 1 := fun k ↦ by
          dsimp [f]
          rw [← zpow_natCast, ← zpow_add₀ hm_pos.ne', add_neg_cancel, zpow_zero]
        have hle_d : (d : ℝ) * f (k₀ + tr.gen + 1) ≤ a * (d : ℝ) := by
          have hf_le : f (k₀ + tr.gen + 1) ≤ 1 := by
            dsimp [f]
            rw [zpow_neg, inv_le_one₀ (by positivity)]
            exact_mod_cast hpow_ge
          calc (d : ℝ) * f (k₀ + tr.gen + 1) ≤ (d : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hf_le (Nat.cast_nonneg d)
            _ ≤ a * (d : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
        calc (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) + (d : ℝ)) * f (k₀ + tr.gen + 1) +
              (a * (d : ℝ) * m ^ (k₀ + tr.gen)) * f (k₀ + tr.gen)
            = a * (d : ℝ) * (m ^ (k₀ + tr.gen + 1) * f (k₀ + tr.gen + 1)) +
                (d : ℝ) * f (k₀ + tr.gen + 1) +
                a * (d : ℝ) * (m ^ (k₀ + tr.gen) * f (k₀ + tr.gen)) := by ring
          _ = 2 * a * (d : ℝ) + (d : ℝ) * f (k₀ + tr.gen + 1) := by
                rw [hmul_c, hmul_c]; ring
          _ ≤ 3 * a * (d : ℝ) := by linarith
      have hterm_le : ∀ c ∈ tr.children,
          ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).leaves.map fun j ↦ f j.2).sum ≤
            f c.2 + 3 * a * (d : ℝ) *
              ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).numInternal : ℝ) := by
        intro c hc
        by_cases hzero : (gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).numInternal = 0
        · cases hTc : gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀ with
          | leaf w k =>
            have hck := (gwExploreDepth_eq_leaf_iff a d m D (rootWord ++ c.1) c.2 ω₀ w k hTc).2
            simp [hck]
          | node _ _ _ _ => simp [hTc] at hzero
        · have hge : 1 ≤ (gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).numInternal :=
            Nat.pos_of_ne_zero hzero
          have hih := ih (rootWord ++ c.1) c.2 ω₀ hge (hch_bdd c hc)
          linarith [hf_nn c.2]
      rw [ExploreTree.leaves_node, ExploreTree.numInternal_node, list_sum_map_flatMap, List.map_map]
      have hsum_step := list_sum_map_le tr.children
        (fun c ↦ ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).leaves.map fun j ↦ f j.2).sum)
        (fun c ↦ f c.2 + 3 * a * (d : ℝ) *
          ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).numInternal : ℝ))
        hterm_le
      have hsplit_sum : (tr.children.map fun c ↦ f c.2 + 3 * a * (d : ℝ) *
          ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).numInternal : ℝ)).sum =
          (tr.children.map fun c ↦ f c.2).sum +
            3 * a * (d : ℝ) *
              ((tr.children.map fun c ↦
                (gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω₀).numInternal).sum : ℝ) := by
        clear htr htr_bdd hch_bdd hchild_sum h3ad hterm_le hsum_step hnum hbdd
        induction tr.children with
        | nil => simp
        | cons c cs ihs =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          rw [ihs]
          ring
      refine hsum_step.trans ?_
      rw [hsplit_sum, List.map_map, Nat.cast_add, Nat.cast_one]
      simp only [Function.comp_def]
      have hfin := hchild_sum.trans h3ad
      linarith

/-- Recursive generation bound (equation (3)): for every depth `D`, configuration `ω`,
and `n ≥ k₀`,
`Z_{n - k₀}(θ_{rootWord} ω) ≤ |i_T| a d m^n + ∑_{j ∈ ℓ_T, j.2 ≤ n} Z_{n - j.2}(θ_{j.1} ω)`. -/
theorem ulamHarrisGenSize_le_exploreTree {a : ℝ} {d : ℕ} {m : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hm : 1 ≤ m) :
    ∀ (D : ℕ) (rootWord : List ℕ) (k₀ n : ℕ) (ω : List ℕ → ℕ),
      k₀ ≤ n →
      (ulamHarrisGenSize (ulamHarrisShift rootWord ω) (n - k₀) : ℝ) ≤
        ((gwExploreDepth a d m D rootWord k₀ ω).numInternal : ℝ) * a * (d : ℝ) * m ^ n +
          (((gwExploreDepth a d m D rootWord k₀ ω).leaves.filter fun j ↦ j.2 ≤ n).map
            fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ)).sum := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  intro D
  induction D with
  | zero =>
    intro rootWord k₀ n ω hkn
    simp [gwExploreDepth_zero, hkn]
  | succ D ih =>
    intro rootWord k₀ n ω hkn
    rw [gwExploreDepth_succ]
    cases htr : gwBfsTrace a d m k₀ (ulamHarrisShift rootWord ω) with
    | none => simp [hkn]
    | some tr =>
      by_cases hle : n ≤ k₀ + tr.gen
      · have hzero_le : (ulamHarrisGenSize (ulamHarrisShift rootWord ω) (n - k₀) : ℝ) ≤
            a * (d : ℝ) * m ^ n := by
          rcases eq_or_lt_of_le hkn with rfl | hk_lt
          · simp only [Nat.sub_self, ulamHarrisGenSize_zero, Nat.cast_one]
            have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
            have hm_pow : (1 : ℝ) ≤ m ^ k₀ := one_le_pow₀ hm
            nlinarith [mul_le_mul ha hd_real zero_le_one ha0]
          · set l := n - k₀ - 1
            have hn_eq : n - k₀ = l + 1 := by omega
            have hl_lt : l < tr.gen := by omega
            have hnt := not_gwTriggersAt_of_lt_gen htr hl_lt
            rw [gwTriggersAt_def, not_lt] at hnt
            rw [hn_eq]
            simpa [show k₀ + l + 1 = n by omega] using hnt
        have hnode_ge : (1 : ℝ) ≤ ((ExploreTree.node rootWord k₀ tr
            (tr.children.map fun c ↦ gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω)).numInternal :
              ℝ) := by
          simp only [ExploreTree.numInternal_node, Nat.cast_add, Nat.cast_one]
          exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        have hleaf_nn : 0 ≤ (((ExploreTree.node rootWord k₀ tr
            (tr.children.map fun c ↦ gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω)).leaves.filter
              fun j ↦ j.2 ≤ n).map
            fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ)).sum :=
          list_sum_map_nonneg _ _ fun j _ ↦ Nat.cast_nonneg _
        have hadm_nn : 0 ≤ a * (d : ℝ) * m ^ n := by positivity
        have h1 := mul_le_mul_of_nonneg_right hnode_ge hadm_nn
        linarith
      · push Not at hle
        have hs_ge : tr.gen + 1 ≤ n - k₀ := by omega
        have hpart := children_gen_partition_of_gwBfsTrace ha0 hm0 htr hs_ge
        rw [show k₀ + (n - k₀) = n by omega] at hpart
        have hch_ih : ∀ c ∈ tr.children,
            (ulamHarrisGenSize (ulamHarrisShift (rootWord ++ c.1) ω) (n - c.2) : ℝ) ≤
              ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω).numInternal : ℝ) *
                a * (d : ℝ) * m ^ n +
              (((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω).leaves.filter
                  fun j ↦ j.2 ≤ n).map
                fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ)).sum := by
          intro c hc
          rcases child_type_mem_of_gwBfsTrace ha0 hm0 htr c hc with hc_ty | hc_ty
          · exact ih (rootWord ++ c.1) c.2 n ω (by omega)
          · exact ih (rootWord ++ c.1) c.2 n ω (by omega)
        rw [hpart, cast_list_sum, List.map_map]
        have hsum_cast : (tr.children.map (Nat.cast ∘ fun c ↦
            ulamHarrisGenSize (ulamHarrisShift c.1 (ulamHarrisShift rootWord ω)) (n - c.2))).sum =
            (tr.children.map fun c ↦
              (ulamHarrisGenSize (ulamHarrisShift (rootWord ++ c.1) ω) (n - c.2) : ℝ)).sum := by
          congr 1
          refine List.map_congr_left fun c _ ↦ ?_
          simp only [Function.comp_apply, ulamHarrisShift_append]
        rw [hsum_cast]
        refine (list_sum_map_le tr.children _ _ hch_ih).trans ?_
        have hsplit : (tr.children.map fun c ↦
            ((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω).numInternal : ℝ) *
              a * (d : ℝ) * m ^ n +
            (((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω).leaves.filter
                fun j ↦ j.2 ≤ n).map
              fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ)).sum).sum =
            ((tr.children.map fun c ↦
              (gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω).numInternal).sum : ℝ) *
              a * (d : ℝ) * m ^ n +
            (tr.children.map fun c ↦
              (((gwExploreDepth a d m D (rootWord ++ c.1) c.2 ω).leaves.filter
                  fun j ↦ j.2 ≤ n).map
                fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ)).sum).sum := by
          clear htr hkn hle hs_ge hpart hch_ih hsum_cast
          induction tr.children with
          | nil => simp
          | cons c cs ihc =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            rw [ihc]
            ring
        rw [hsplit]
        simp only [ExploreTree.numInternal_node, ExploreTree.leaves_node, List.filter_flatMap,
          list_sum_map_flatMap, List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_one]
        have hadm_nn : 0 ≤ a * (d : ℝ) * m ^ n := by positivity
        linarith

end GeometryAndBounds

end Papers.arxiv_2307_07241
