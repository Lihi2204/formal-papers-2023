module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2310_13498.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Muller Conditions and Zielonka Trees

Formalizes Section 2.4 (`def:Zielonkatree`, `lem:zielonka-automata`) of Keya Prakash, *"Checking
History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`).

## Main definitions

* `Papers.arxiv_2310_13498.MullerCondition`, `Papers.arxiv_2310_13498.SatisfiesMuller`:
  Muller acceptance conditions on a finite colour set `C`.
* `Papers.arxiv_2310_13498.zielonkaChildren`, `Papers.arxiv_2310_13498.zielonkaLeaves`,
  `Papers.arxiv_2310_13498.zielonkaHeight`, `Papers.arxiv_2310_13498.zielonkaTree`:
  the Zielonka tree `Z_{C, F}` of a Muller condition (Definition `def:Zielonkatree`).
* `Papers.arxiv_2310_13498.zielonkaStep`, `Papers.arxiv_2310_13498.zielonkaPrio`:
  deterministic parity automaton transition and priority functions induced by `Z_{C, F}`.

## Main results

* `Papers.arxiv_2310_13498.zielonkaAutomaton_accepts_iff`: the Zielonka-tree parity automaton
  recognises the `(C, F)`-Muller language with `zielonkaLeaves` states and `zielonkaHeight + 1`
  priorities (`lem:zielonka-automata`, Casares–Colcombet–Fijalkow 2021).
* `Papers.arxiv_2310_13498.productMullerParityGame_equiv`: product reduction from a Muller game
  to an equivalent parity game (`lem:Muller to Parity reduction`).
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Cslib

/-! ### Muller Conditions (§2.4) -/

/-- A Muller condition `(C, F)` on a finite colour set `C` consists of a family `accept` of
subsets of `C` (§2.4). -/
@[ext]
structure MullerCondition (C : Type*) [Fintype C] [DecidableEq C] where
  /-- The family `F ⊆ P(C)` of accepting sets of infinitely-occurring colours. -/
  accept : Finset (Finset C)

/-- An infinite colour sequence `w : ℕ → C` satisfies the `(C, F)`-Muller condition iff the set
of colours occurring infinitely often in `w` belongs to `M.accept`. -/
@[expose] def SatisfiesMuller {C : Type*} [Fintype C] [DecidableEq C]
    (M : MullerCondition C) (w : ℕ → C) : Prop :=
  ∃ F ∈ M.accept, (∀ c ∈ F, ∃ᶠ k in atTop, w k = c) ∧ ∀ᶠ k in atTop, w k ∈ F

/-- The finite set of colours occurring infinitely often in `w : ℕ → C`. -/
@[expose] noncomputable def infOccFinset {C : Type*} [Fintype C]
    (w : ℕ → C) : Finset C := by
  classical
  exact Finset.univ.filter fun c ↦ ∃ᶠ k in atTop, w k = c

/-- Membership in `infOccFinset w` characterizes colours occurring infinitely often in `w`. -/
theorem mem_infOccFinset_iff {C : Type*} [Fintype C] (w : ℕ → C) (c : C) :
    c ∈ infOccFinset w ↔ ∃ᶠ k in atTop, w k = c := by
  classical
  simp [infOccFinset]

/-- Membership in `infOccFinset w` matches `Cslib.ωSequence.infOcc`. -/
theorem mem_infOccFinset {C : Type*} [Fintype C] (w : ℕ → C) (c : C) :
    c ∈ infOccFinset w ↔ c ∈ (⟨w⟩ : ωSequence C).infOcc :=
  mem_infOccFinset_iff w c

/-- For a finite colour type `C`, `infOccFinset w` is nonempty and eventually contains all terms
of `w`. -/
theorem infOccFinset_spec {C : Type*} [Fintype C] (w : ℕ → C) :
    (infOccFinset w).Nonempty ∧ ∀ᶠ k in atTop, w k ∈ infOccFinset w := by
  classical
  have hnot : ∀ c ∈ Finset.univ \ infOccFinset w, ∀ᶠ k in atTop, w k ≠ c := by
    intro c hc
    have hnc : ¬ ∃ᶠ k in atTop, w k = c := by
      simpa [infOccFinset] using (Finset.mem_sdiff.mp hc).2
    exact not_frequently.mp hnc
  have hev : ∀ᶠ k in atTop, w k ∈ infOccFinset w :=
    ((Filter.eventually_all_finset _).mpr hnot).mono fun k hk ↦ by
      by_contra hmem
      exact hk (w k) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩) rfl
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨⟨w k, hk⟩, hev⟩

/-- `SatisfiesMuller M w` holds iff `infOccFinset w ∈ M.accept`. -/
theorem satisfiesMuller_iff_infOccFinset_mem {C : Type*} [Fintype C] [DecidableEq C]
    (M : MullerCondition C) (w : ℕ → C) :
    SatisfiesMuller M w ↔ infOccFinset w ∈ M.accept := by
  classical
  constructor
  · rintro ⟨F, hF, hinf, hev⟩
    have heq : infOccFinset w = F := by
      ext c
      simp only [infOccFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hfreq
        obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
        exact hk1 ▸ hk2
      · exact hinf c
    rwa [heq]
  · intro hmem
    refine ⟨infOccFinset w, hmem, fun c hc ↦ ?_, (infOccFinset_spec w).2⟩
    simpa [infOccFinset] using hc

/-! ### Zielonka Trees (Definition `def:Zielonkatree`, §2.4) -/

/-- A finitely branching rooted tree with node labels in `α`. -/
inductive LabeledTree (α : Type*) where
  /-- A node with label and ordered list of child subtrees. -/
  | node (label : α) (children : List (LabeledTree α))

/-- Number of leaves of a `LabeledTree`. -/
@[expose] def LabeledTree.leaves {α : Type*} : LabeledTree α → ℕ
  | .node _ [] => 1
  | .node _ (c :: cs) => c.leaves + (cs.map LabeledTree.leaves).sum

/-- Height of a `LabeledTree` (a leaf has height `0`). -/
@[expose] def LabeledTree.height {α : Type*} : LabeledTree α → ℕ
  | .node _ [] => 0
  | .node _ (c :: cs) => 1 + (cs.map LabeledTree.height).foldr max c.height

/-- Children labels of a node labelled `X` in the Zielonka tree of `F`: the maximal nonempty
proper subsets `X' ⊂ X` with opposite `F`-membership (`X ∈ F ↔ X' ∉ F`). -/
@[expose] def zielonkaChildren {C : Type*} [DecidableEq C]
    (F : Finset (Finset C)) (X : Finset C) : Finset (Finset C) :=
  X.powerset.filter fun X' ↦
    X'.Nonempty ∧ X' ⊂ X ∧ (X ∈ F ↔ X' ∉ F) ∧
      ∀ Y ∈ X.powerset, X' ⊂ Y → Y ⊂ X → ¬ (X ∈ F ↔ Y ∉ F)

/-- Characterization of membership in `zielonkaChildren F X`. -/
theorem mem_zielonkaChildren_iff {C : Type*} [DecidableEq C]
    {F : Finset (Finset C)} {X X' : Finset C} :
    X' ∈ zielonkaChildren F X ↔
      X' ⊆ X ∧ X'.Nonempty ∧ X' ⊂ X ∧ (X ∈ F ↔ X' ∉ F) ∧
        ∀ Y ∈ X.powerset, X' ⊂ Y → Y ⊂ X → ¬ (X ∈ F ↔ Y ∉ F) := by
  simp only [zielonkaChildren, Finset.mem_filter, Finset.mem_powerset]

/-- Every child of `X` in the Zielonka tree has strictly smaller cardinality than `X`. -/
theorem card_lt_of_mem_zielonkaChildren {C : Type*} [DecidableEq C]
    {F : Finset (Finset C)} {X X' : Finset C} (h : X' ∈ zielonkaChildren F X) :
    X'.card < X.card :=
  Finset.card_lt_card (Finset.mem_filter.mp h).2.2.1

/-- Canonical order-independent number of leaves of the Zielonka tree rooted at `X`. -/
@[expose] def zielonkaLeaves {C : Type*} [DecidableEq C]
    (F : Finset (Finset C)) (X : Finset C) : ℕ :=
  let cs := zielonkaChildren F X
  if cs = ∅ then 1
  else cs.attach.sum fun Y ↦ zielonkaLeaves F Y.1
termination_by X.card
decreasing_by exact card_lt_of_mem_zielonkaChildren Y.2

/-- Canonical order-independent height of the Zielonka tree rooted at `X` (leaf height `0`). -/
@[expose] def zielonkaHeight {C : Type*} [DecidableEq C]
    (F : Finset (Finset C)) (X : Finset C) : ℕ :=
  let cs := zielonkaChildren F X
  if h : cs = ∅ then 0
  else 1 + cs.attach.sup fun Y ↦ zielonkaHeight F Y.1
termination_by X.card
decreasing_by exact card_lt_of_mem_zielonkaChildren Y.2

/-- Unfolding equation for `zielonkaLeaves`. -/
theorem zielonkaLeaves_eq {C : Type*} [DecidableEq C] (F : Finset (Finset C)) (X : Finset C) :
    zielonkaLeaves F X =
      if zielonkaChildren F X = ∅ then 1
      else (zielonkaChildren F X).sum (zielonkaLeaves F) := by
  rw [zielonkaLeaves]
  split_ifs
  · rfl
  · exact Finset.sum_attach _ _

/-- Unfolding equation for `zielonkaHeight`. -/
theorem zielonkaHeight_eq {C : Type*} [DecidableEq C] (F : Finset (Finset C)) (X : Finset C) :
    zielonkaHeight F X =
      if zielonkaChildren F X = ∅ then 0
      else 1 + (zielonkaChildren F X).sup (zielonkaHeight F) := by
  rw [zielonkaHeight]
  split_ifs
  · rfl
  · simp [Finset.sup_attach]

/-- Every Zielonka subtree has at least `1` leaf. -/
theorem zielonkaLeaves_pos {C : Type*} [DecidableEq C] (F : Finset (Finset C)) (X : Finset C) :
    0 < zielonkaLeaves F X := by
  rw [zielonkaLeaves_eq]
  split_ifs with hemp
  · omega
  · obtain ⟨Y, hY⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hlt : Y.card < X.card := card_lt_of_mem_zielonkaChildren hY
    have ih : 0 < zielonkaLeaves F Y := zielonkaLeaves_pos F Y
    exact Nat.lt_of_lt_of_le ih (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hY)
termination_by X.card

/-- Every nonempty proper subset `I ⊂ X` with opposite `F`-membership is contained in some
Zielonka child of `X`. -/
theorem exists_mem_zielonkaChildren_superset {C : Type*} [DecidableEq C]
    {F : Finset (Finset C)} {X I : Finset C}
    (hIne : I.Nonempty) (hIX : I ⊂ X) (hopp : X ∈ F ↔ I ∉ F) :
    ∃ X' ∈ zielonkaChildren F X, I ⊆ X' := by
  classical
  let cand : Finset (Finset C) :=
    X.powerset.filter fun Y ↦ I ⊆ Y ∧ Y ⊂ X ∧ (X ∈ F ↔ Y ∉ F)
  have hcand_ne : cand.Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIX.subset, Finset.Subset.rfl, hIX, hopp⟩⟩
  obtain ⟨X', hX'mem, hX'max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  obtain ⟨hX'pow, hIX', hX'lt, hX'opp⟩ := Finset.mem_filter.mp hX'mem
  refine ⟨X', Finset.mem_filter.mpr ⟨hX'pow, hIne.mono hIX', hX'lt, hX'opp, ?_⟩, hIX'⟩
  intro Y hYpow hX'Y hYX hYopp
  have hYcand : Y ∈ cand :=
    Finset.mem_filter.mpr ⟨hYpow, hIX'.trans hX'Y.subset, hYX, hYopp⟩
  have hle := hX'max Y hYcand
  have hlt := Finset.card_lt_card hX'Y
  omega

/-- An ordered Zielonka tree `Z_{C, F}` built by sorting children using any linear order on
`Finset C` (induced from a `List` enumeration). -/
@[expose] noncomputable def zielonkaTree {C : Type*} [DecidableEq C]
    (F : Finset (Finset C)) (X : Finset C) : LabeledTree (Finset C) := by
  classical
  exact .node X ((zielonkaChildren F X).toList.attach.map fun Y ↦
    zielonkaTree F Y.1)
termination_by X.card
decreasing_by exact card_lt_of_mem_zielonkaChildren (Finset.mem_toList.mp Y.2)

/-- `zielonkaTree` has `zielonkaLeaves` leaves. -/
theorem zielonkaTree_leaves {C : Type*} [DecidableEq C] (F : Finset (Finset C)) (X : Finset C) :
    (zielonkaTree F X).leaves = zielonkaLeaves F X := by
  classical
  rw [zielonkaTree, zielonkaLeaves_eq]
  have hsum : ∀ (l : List (Finset C)),
      (∀ Y ∈ l, Y ∈ zielonkaChildren F X) →
      (LabeledTree.node X (l.attach.map fun Y ↦ zielonkaTree F Y.1)).leaves =
        if l = [] then 1 else (l.map (zielonkaLeaves F)).sum := by
    intro l hl
    cases l with
    | nil => simp [LabeledTree.leaves]
    | cons a as =>
      simp only [List.attach_cons, List.map_cons, LabeledTree.leaves, List.sum_cons,
        List.map_map]
      have ha_lt : a.card < X.card := card_lt_of_mem_zielonkaChildren (hl a List.mem_cons_self)
      have ha_eq : (zielonkaTree F a).leaves = zielonkaLeaves F a := zielonkaTree_leaves F a
      rw [ha_eq]
      congr 1
      have hmap : ((as.attach.map fun Y ↦ ⟨Y.1, List.mem_cons_of_mem a Y.2⟩).map
          (fun Y : { x // x ∈ a :: as } ↦ (zielonkaTree F Y.1).leaves)) =
          as.map (zielonkaLeaves F) := by
        rw [List.map_map]
        have heq : ∀ (Y : { x // x ∈ as }),
            (zielonkaTree F Y.1).leaves = zielonkaLeaves F Y.1 := fun Y ↦ by
          have : Y.1.card < X.card :=
            card_lt_of_mem_zielonkaChildren (hl Y.1 (List.mem_cons_of_mem _ Y.2))
          exact zielonkaTree_leaves F Y.1
        calc (as.attach.map fun Y ↦ (zielonkaTree F Y.1).leaves)
            = as.attach.map fun Y ↦ zielonkaLeaves F Y.1 :=
                List.map_congr_left fun Y _ ↦ heq Y
          _ = as.map (zielonkaLeaves F) := List.attach_map_val
      simpa [List.map_map, Function.comp_def] using congrArg List.sum hmap
  rw [hsum _ (fun Y hY ↦ Finset.mem_toList.mp hY)]
  by_cases hemp : zielonkaChildren F X = ∅
  · simp [hemp]
  · have hne : (zielonkaChildren F X).toList ≠ [] := by
      intro h; apply hemp; ext x; rw [← Finset.mem_toList, h]; simp
    rw [ite_eq_right hne, ite_eq_right hemp]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
termination_by X.card

/-! ### Zielonka-Tree Deterministic Parity Automaton (`lem:zielonka-automata`, `[CCF21]`) -/

mutual
/-- Auxiliary leaf-path enumerator over a list of sibling subtrees starting at child index `k`. -/
@[expose] def LabeledTree.leafPathsAux {α : Type*} (k : ℕ) :
    List (LabeledTree α) → List (List ℕ)
  | [] => []
  | c :: cs => (c.leafPaths.map (k :: ·)) ++ leafPathsAux (k + 1) cs

/-- A leaf path in a `LabeledTree`: sequence of child indices leading from the root to a leaf. -/
@[expose] def LabeledTree.leafPaths {α : Type*} : LabeledTree α → List (List ℕ)
  | .node _ [] => [[]]
  | .node _ (c :: cs) => leafPathsAux 0 (c :: cs)
end

/-- Membership characterisation for `LabeledTree.leafPathsAux`. -/
theorem LabeledTree.mem_leafPathsAux_iff {α : Type*} (k : ℕ) (cs : List (LabeledTree α))
    (p : List ℕ) :
    p ∈ leafPathsAux k cs ↔
      ∃ (j : Fin cs.length) (rest : List ℕ), p = (k + j.1) :: rest ∧ rest ∈ (cs[j]).leafPaths := by
  induction cs generalizing k with
  | nil => simp [leafPathsAux]
  | cons c cs ih =>
    simp only [leafPathsAux, List.mem_append, List.mem_map, ih (k + 1)]
    constructor
    · rintro (⟨rest, hrest, rfl⟩ | ⟨j, rest, rfl, hrest⟩)
      · exact ⟨⟨0, by simp⟩, rest, by simp, hrest⟩
      · exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, rest, by congr 1; dsimp only; omega, hrest⟩
    · rintro ⟨j, rest, rfl, hrest⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨rest, hrest, by simp⟩
      | succ j => exact Or.inr ⟨j, rest, by congr 1; simp only [Fin.val_succ]; omega, hrest⟩

/-- Membership characterisation for `LabeledTree.leafPaths` on an internal node. -/
theorem LabeledTree.mem_leafPaths_node_cons_iff {α : Type*} (l : α) (c : LabeledTree α)
    (cs : List (LabeledTree α)) (p : List ℕ) :
    p ∈ (LabeledTree.node l (c :: cs)).leafPaths ↔
      ∃ (i : ℕ) (hi : i < (c :: cs).length) (rest : List ℕ),
        p = i :: rest ∧ rest ∈ ((c :: cs)[i]).leafPaths := by
  simp only [leafPaths, mem_leafPathsAux_iff, Nat.zero_add]
  constructor
  · rintro ⟨j, rest, rfl, hrest⟩
    exact ⟨j.1, j.2, rest, rfl, hrest⟩
  · rintro ⟨i, hi, rest, rfl, hrest⟩
    exact ⟨⟨i, hi⟩, rest, rfl, hrest⟩

/-- Size bound for child subtrees of a `LabeledTree.node`. -/
private theorem LabeledTree.sizeOf_child_lt {α : Type*} [SizeOf α]
    (l : α) (cs : List (LabeledTree α))
    {c : LabeledTree α} (hc : c ∈ cs) : sizeOf c < sizeOf (LabeledTree.node l cs) := by
  have h1 := List.sizeOf_lt_of_mem hc
  simp only [LabeledTree.node.sizeOf_spec]
  omega

/-- Node label reached along a path of child indices in a `LabeledTree`. -/
@[expose] def LabeledTree.labelAt {α : Type*} : LabeledTree α → List ℕ → α
  | .node l _, [] => l
  | .node l cs, i :: rest =>
    if h : i < cs.length then (cs[i]).labelAt rest else l

/-- Subtree rooted at a path of child indices in a `LabeledTree`. -/
@[expose] def LabeledTree.subtreeAt {α : Type*} : LabeledTree α → List ℕ → LabeledTree α
  | t, [] => t
  | .node l cs, i :: rest =>
    if h : i < cs.length then (cs[i]).subtreeAt rest else .node l cs

/-- Leftmost leaf path of a `LabeledTree`. -/
@[expose] def LabeledTree.leftmostPath {α : Type*} : LabeledTree α → List ℕ
  | .node _ [] => []
  | .node _ (c :: _) => 0 :: c.leftmostPath

/-- Length of `leafPaths` equals `leaves`. -/
theorem LabeledTree.length_leafPaths {α : Type*} (t : LabeledTree α) :
    t.leafPaths.length = t.leaves := by
  match t with
  | .node l [] => simp [leafPaths, leaves]
  | .node l (c :: cs) =>
    have haux : ∀ (k : ℕ) (ls : List (LabeledTree α)),
        (∀ x ∈ ls, x.leafPaths.length = x.leaves) →
        (leafPathsAux k ls).length = (ls.map LabeledTree.leaves).sum := by
      intro k ls hls
      induction ls generalizing k with
      | nil => rfl
      | cons a as ih =>
        simp only [leafPathsAux, List.length_append, List.length_map, List.map_cons, List.sum_cons]
        rw [hls a List.mem_cons_self, ih (k + 1) fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)]
    have hch : ∀ x ∈ c :: cs, x.leafPaths.length = x.leaves := fun x hx ↦ by
      have : sizeOf x < sizeOf (LabeledTree.node l (c :: cs)) := sizeOf_child_lt l (c :: cs) hx
      exact length_leafPaths x
    have heq := haux 0 (c :: cs) hch
    simpa only [leafPaths, leaves, List.map_cons, List.sum_cons] using heq
termination_by sizeOf t

/-- One transition step `(nextLeafPath, depthVisited)` of the Zielonka-tree deterministic parity
automaton `D_{C, F}` (§2.4, `[CCF21]`) from a leaf path `p` on colour `c`.
Walks down from the root along `p` as long as the next child's label contains `c`; at the deepest
ancestor `u` containing `c`, if `u` is a leaf we stay at `p` (depth `p.length`), otherwise we
advance the child index cyclically `(i + 1) % k` and descend to the leftmost leaf of that child. -/
@[expose] def zielonkaStep {C : Type*} [DecidableEq C] :
    LabeledTree (Finset C) → List ℕ → C → List ℕ × ℕ
  | .node _ [], _, _ => ([], 0)
  | .node _ cs, [], _ => ([], 0)
  | .node _ cs, i :: rest, c =>
    if hi : i < cs.length then
      let child := cs[i]
      if c ∈ child.labelAt [] then
        let (p', d') := zielonkaStep child rest c
        (i :: p', d' + 1)
      else
        let j := (i + 1) % cs.length
        have hj : j < cs.length := Nat.mod_lt _ (by omega)
        (j :: (cs[j]).leftmostPath, 0)
    else ([], 0)

/-- Priority assigned to a visited depth `d ≤ h` in a Zielonka tree of height `h` with root
membership `rootInF : Bool`: strictly decreasing in `d`, with `Even (prio) ↔ (Even d ↔ rootInF)`. -/
@[expose] def zielonkaPrio (h : ℕ) (rootInF : Bool) (d : ℕ) : ℕ :=
  if rootInF then (h + h % 2) - d
  else (h + 1 - h % 2) - d

/-- `zielonkaPrio h rootInF d` is even iff `(Even d ↔ rootInF = true)` (for `d ≤ h`). -/
theorem even_zielonkaPrio_iff {h d : ℕ} {rootInF : Bool} (hd : d ≤ h) :
    Even (zielonkaPrio h rootInF d) ↔ (Even d ↔ rootInF = true) := by
  unfold zielonkaPrio
  cases rootInF <;> simp only [↓reduceIte, Bool.false_eq_true, iff_false, iff_true,
    Nat.even_iff] <;> omega

/-- `zielonkaPrio h rootInF d` lies in an interval of length `h + 1` (so at most `h + 1`
priorities). -/
theorem zielonkaPrio_range {h d : ℕ} {rootInF : Bool} (hd : d ≤ h) :
    (if rootInF then h % 2 else 1 - h % 2) ≤ zielonkaPrio h rootInF d ∧
      zielonkaPrio h rootInF d ≤ (if rootInF then h + h % 2 else h + 1 - h % 2) := by
  unfold zielonkaPrio
  cases rootInF <;> simp <;> omega

/-- Validity predicate for a `LabeledTree (Finset C)` being a Zielonka tree for `F` rooted at
`X`: root label is `X`, children are `Nodup` and their root labels are exactly
`zielonkaChildren F X`, and every child is recursively valid. -/
@[expose] def IsZielonkaTree {C : Type*} [DecidableEq C]
    (F : Finset (Finset C)) : LabeledTree (Finset C) → Prop
  | .node X cs =>
    (cs.map (·.labelAt [])).Nodup ∧
    (∀ Y, Y ∈ zielonkaChildren F X ↔ Y ∈ cs.map (·.labelAt [])) ∧
    ∀ c ∈ cs, IsZielonkaTree F c

/-- `zielonkaTree F X` satisfies `IsZielonkaTree F`. -/
theorem isZielonkaTree_zielonkaTree {C : Type*} [DecidableEq C]
    (F : Finset (Finset C)) (X : Finset C) : IsZielonkaTree F (zielonkaTree F X) := by
  classical
  rw [zielonkaTree, IsZielonkaTree]
  refine ⟨?_, ?_, ?_⟩
  · have hmap : ((zielonkaChildren F X).toList.attach.map
        (fun Y ↦ (zielonkaTree F Y.1).labelAt [])) = (zielonkaChildren F X).toList := by
      have hl : ∀ Y : { x // x ∈ (zielonkaChildren F X).toList },
          (zielonkaTree F Y.1).labelAt [] = Y.1 := fun Y ↦ by
        rw [zielonkaTree]; rfl
      calc _ = (zielonkaChildren F X).toList.attach.map Subtype.val :=
            List.map_congr_left fun Y _ ↦ hl Y
        _ = (zielonkaChildren F X).toList := List.attach_map_subtype_val _
    rw [List.map_map]
    change ((zielonkaChildren F X).toList.attach.map
      fun Y ↦ (zielonkaTree F Y.1).labelAt []).Nodup
    rw [hmap]; exact Finset.nodup_toList _
  · intro Y
    have hmap : ((zielonkaChildren F X).toList.attach.map
        (fun Z ↦ (zielonkaTree F Z.1).labelAt [])) = (zielonkaChildren F X).toList := by
      have hl : ∀ Z : { x // x ∈ (zielonkaChildren F X).toList },
          (zielonkaTree F Z.1).labelAt [] = Z.1 := fun Z ↦ by
        rw [zielonkaTree]; rfl
      calc _ = (zielonkaChildren F X).toList.attach.map Subtype.val :=
            List.map_congr_left fun Z _ ↦ hl Z
        _ = (zielonkaChildren F X).toList := List.attach_map_subtype_val _
    rw [List.map_map]
    simp [Function.comp_def, hmap, Finset.mem_toList]
  · intro c hc
    obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hc
    have : Y.1.card < X.card := card_lt_of_mem_zielonkaChildren (Finset.mem_toList.mp Y.2)
    exact isZielonkaTree_zielonkaTree F Y.1
termination_by X.card

/-- `leftmostPath` is always a member of `leafPaths`. -/
theorem leftmostPath_mem_leafPaths {α : Type*} (t : LabeledTree α) :
    t.leftmostPath ∈ t.leafPaths := by
  match t with
  | .node _ [] => simp [LabeledTree.leftmostPath, LabeledTree.leafPaths]
  | .node l (c :: cs) =>
    rw [LabeledTree.leftmostPath, LabeledTree.mem_leafPaths_node_cons_iff]
    exact ⟨0, by simp, c.leftmostPath, rfl, leftmostPath_mem_leafPaths c⟩

/-- `zielonkaStep` preserves membership in `leafPaths` and returns depth `≤ t.height`. -/
theorem zielonkaStep_mem_leafPaths {C : Type*} [DecidableEq C]
    (t : LabeledTree (Finset C)) {p : List ℕ} (hp : p ∈ t.leafPaths) (c : C) :
    (zielonkaStep t p c).1 ∈ t.leafPaths ∧ (zielonkaStep t p c).2 ≤ t.height := by
  match t, p with
  | .node _ [], _ =>
    simp [zielonkaStep, LabeledTree.leafPaths, LabeledTree.height]
  | .node l (a :: as), [] =>
    rw [LabeledTree.mem_leafPaths_node_cons_iff] at hp
    rcases hp with ⟨_, _, _, h, _⟩
    cases h
  | .node X (a :: as), i :: rest =>
    rw [LabeledTree.mem_leafPaths_node_cons_iff] at hp
    obtain ⟨i', hi, rest', heq, hrest⟩ := hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    simp only [zielonkaStep, hi, ↓reduceDIte]
    split_ifs with hc
    · have hsz : sizeOf (a :: as)[i] < sizeOf (LabeledTree.node X (a :: as)) :=
        LabeledTree.sizeOf_child_lt X (a :: as) (List.getElem_mem hi)
      have ih := zielonkaStep_mem_leafPaths (a :: as)[i] hrest c
      refine ⟨?_, ?_⟩
      · rw [LabeledTree.mem_leafPaths_node_cons_iff]
        exact ⟨i, hi, (zielonkaStep (a :: as)[i] rest c).1, rfl, ih.1⟩
      · have hle_fold : ∀ (ls : List (LabeledTree (Finset C))) (init : ℕ)
            (x : LabeledTree (Finset C)),
            x ∈ ls → x.height ≤ (ls.map LabeledTree.height).foldr max init := by
          intro ls init x hx
          induction ls with
          | nil => simp at hx
          | cons b bs ihb =>
            simp only [List.map_cons, List.foldr_cons]
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact le_max_left _ _
            · exact (ihb hmem).trans (le_max_right _ _)
        have hle_init : ∀ (ls : List (LabeledTree (Finset C))) (init : ℕ),
            init ≤ (ls.map LabeledTree.height).foldr max init := by
          intro ls init; induction ls with
          | nil => exact le_rfl
          | cons _ _ ihb => exact ihb.trans (le_max_right _ _)
        have hch_le : (a :: as)[i].height ≤
            (as.map LabeledTree.height).foldr max a.height := by
          cases i with
          | zero => exact hle_init as a.height
          | succ j => exact hle_fold as a.height _ (List.getElem_mem (by simpa using hi))
        simp only [LabeledTree.height]
        omega
    · refine ⟨?_, Nat.zero_le _⟩
      set j := (i + 1) % (a :: as).length
      have hj : j < (a :: as).length := Nat.mod_lt _ (by simp)
      rw [LabeledTree.mem_leafPaths_node_cons_iff]
      exact ⟨j, hj, (a :: as)[j].leftmostPath, rfl, leftmostPath_mem_leafPaths _⟩
termination_by sizeOf t
decreasing_by
  simpa only [LabeledTree.node.sizeOf_spec, List.cons.sizeOf_spec] using hsz

/-- Run of `zielonkaStep` on an infinite colour word `w : ℕ → C` starting from a leaf path `p₀`. -/
@[expose] def zielonkaRunState {C : Type*} [DecidableEq C]
    (t : LabeledTree (Finset C)) (p₀ : List ℕ) (w : ℕ → C) : ℕ → List ℕ
  | 0 => p₀
  | n + 1 => (zielonkaStep t (zielonkaRunState t p₀ w n) (w n)).1

/-- Depth visited at step `n` along the Zielonka-tree run on `w`. -/
@[expose] def zielonkaRunDepth {C : Type*} [DecidableEq C]
    (t : LabeledTree (Finset C)) (p₀ : List ℕ) (w : ℕ → C) (n : ℕ) : ℕ :=
  (zielonkaStep t (zielonkaRunState t p₀ w n) (w n)).2

/-- Key inductive theorem for the Zielonka-tree automaton (`[CCF21]`):
for any valid Zielonka tree `t` rooted at `X`, any starting leaf path `p₀ ∈ t.leafPaths`, and any
colour sequence `w : ℕ → C` whose terms all eventually lie in `X` (in fact all terms in `X` or
shifted), the **minimum depth** visited infinitely often along `zielonkaRunDepth t p₀ w` has even
parity iff `(infOccFinset w ∈ F ↔ X ∈ F)`! -/
theorem zielonkaRun_minDepth_parity {C : Type*} [Fintype C] [DecidableEq C]
    (F : Finset (Finset C)) (t : LabeledTree (Finset C)) (ht : IsZielonkaTree F t)
    (p₀ : List ℕ) (hp₀ : p₀ ∈ t.leafPaths)
    (w : ℕ → C) (hw : ∀ n, w n ∈ t.labelAt []) :
    ∃ d ≤ t.height,
      (∃ᶠ n in atTop, zielonkaRunDepth t p₀ w n = d) ∧
      (∀ᶠ n in atTop, d ≤ zielonkaRunDepth t p₀ w n) ∧
      (Even d ↔ (infOccFinset w ∈ F ↔ t.labelAt [] ∈ F)) := by
  match t with
  | .node X [] =>
    rw [IsZielonkaTree] at ht
    refine ⟨0, Nat.zero_le _,
      Frequently.of_forall (fun _ ↦ by simp [zielonkaRunDepth, zielonkaStep]),
      Eventually.of_forall (fun _ ↦ Nat.zero_le _), ?_⟩
    simp only [Even.zero, true_iff, LabeledTree.labelAt]
    have hI_sub : infOccFinset w ⊆ X := by
      intro c hc
      have hfreq : ∃ᶠ k in atTop, w k = c := by simpa [infOccFinset] using hc
      obtain ⟨k, hk⟩ := hfreq.exists
      exact hk ▸ hw k
    have hI_ne : (infOccFinset w).Nonempty := (infOccFinset_spec w).1
    by_contra hdiff
    have hopp : X ∈ F ↔ infOccFinset w ∉ F := by tauto
    have hne : infOccFinset w ≠ X := fun heq ↦ by rw [heq] at hopp; tauto
    obtain ⟨X', hX'child, _⟩ :=
      exists_mem_zielonkaChildren_superset hI_ne (Finset.ssubset_iff_subset_ne.mpr ⟨hI_sub, hne⟩)
        hopp
    have hmem := (ht.2.1 X').mp hX'child
    simp at hmem
  | .node X (a :: as) =>
    rw [IsZielonkaTree] at ht
    set cs := a :: as
    have hcs_pos : 0 < cs.length := by simp [cs]
    -- Every `zielonkaRunState` stays in `leafPaths`, hence has shape `idx :: rest`.
    have hstate_mem : ∀ n,
        zielonkaRunState (.node X cs) p₀ w n ∈ (LabeledTree.node X cs).leafPaths := by
      intro n
      induction n with
      | zero => exact hp₀
      | succ n ih => exact (zielonkaStep_mem_leafPaths _ ih (w n)).1
    -- Check whether depth `0` is visited infinitely often!
    by_cases hfreq0 : ∃ᶠ n in atTop, zielonkaRunDepth (.node X cs) p₀ w n = 0
    · -- Depth 0 is visited infinitely often!
      refine ⟨0, Nat.zero_le _, hfreq0, Eventually.of_forall (fun _ ↦ Nat.zero_le _), ?_⟩
      simp only [Even.zero, true_iff, LabeledTree.labelAt]
      have hI_sub : infOccFinset w ⊆ X := by
        intro c hc
        have hfreq : ∃ᶠ k in atTop, w k = c := by simpa [infOccFinset] using hc
        obtain ⟨k, hk⟩ := hfreq.exists
        exact hk ▸ hw k
      have hI_ne : (infOccFinset w).Nonempty := (infOccFinset_spec w).1
      -- Suppose for contradiction `infOccFinset w` has opposite `F`-status from `X`.
      by_contra hdiff
      have hopp : X ∈ F ↔ infOccFinset w ∉ F := by tauto
      have hne : infOccFinset w ≠ X := fun heq ↦ by rw [heq] at hopp; tauto
      obtain ⟨X', hX'child, hIX'⟩ :=
        exists_mem_zielonkaChildren_superset hI_ne (Finset.ssubset_iff_subset_ne.mpr ⟨hI_sub, hne⟩)
          hopp
      have hX'mem : X' ∈ cs.map (·.labelAt []) := (ht.2.1 X').mp hX'child
      obtain ⟨j, hlabel_j⟩ : ∃ j : Fin cs.length, (cs[j]).labelAt [] = X' := by
        obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hX'mem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hch
        exact ⟨⟨j, hj⟩, rfl⟩
      -- Pick `N` after which `w n ∈ infOccFinset w ⊆ X'`.
      obtain ⟨N, hN⟩ := eventually_atTop.mp (infOccFinset_spec w).2
      -- Whenever depth 0 is visited at step `n`, the head index advances by `+1 mod cs.length`;
      -- otherwise the head child index stays unchanged!
      let headIdx : ℕ → ℕ := fun n ↦ (zielonkaRunState (.node X cs) p₀ w n).headD 0
      have hhead_step : ∀ n,
          headIdx n < cs.length ∧
          headIdx (n + 1) =
            if zielonkaRunDepth (.node X cs) p₀ w n = 0 then (headIdx n + 1) % cs.length
            else headIdx n := by
        intro n
        have hmem := hstate_mem n
        cases hp : zielonkaRunState (.node X cs) p₀ w n with
        | nil =>
          rw [hp, LabeledTree.mem_leafPaths_node_cons_iff] at hmem
          rcases hmem with ⟨_, _, _, h, _⟩; cases h
        | cons i rest =>
          have hi : i < cs.length := by
            rw [hp, LabeledTree.mem_leafPaths_node_cons_iff] at hmem
            obtain ⟨_, hi', _, heq, _⟩ := hmem
            obtain ⟨rfl, _⟩ := List.cons.inj heq
            exact hi'
          refine ⟨by simp [headIdx, hp, hi], ?_⟩
          have hstep_eq : zielonkaStep (.node X cs) (i :: rest) (w n) =
              if w n ∈ (cs[i]).labelAt [] then
                let res := zielonkaStep (cs[i]) rest (w n)
                (i :: res.1, res.2 + 1)
              else ((i + 1) % cs.length ::
                (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).leftmostPath, 0) := by
            change zielonkaStep (.node X (a :: as)) (i :: rest) (w n) = _
            rw [zielonkaStep, dite_eq_left hi]
            exact List.cons_ne_nil a as
          change (zielonkaStep (.node X cs)
            (zielonkaRunState (.node X cs) p₀ w n) (w n)).1.headD 0 = _
          simp only [headIdx, zielonkaRunDepth, hp, List.headD_cons]
          rw [hstep_eq]
          by_cases hc : w n ∈ (cs[i]).labelAt []
          · simp [hc]
          · simp [hc]
      -- Show that if `headIdx n = j.1` and `n ≥ N`, then `zielonkaRunDepth n ≠ 0` and
      -- `headIdx (n + 1) = j.1`, so depth `0` is NEVER visited again!
      have htrap : ∀ n ≥ N, headIdx n = j.1 →
          ∀ m, headIdx (n + m) = j.1 ∧ zielonkaRunDepth (.node X cs) p₀ w (n + m) ≠ 0 := by
        intro n hn hj_eq m
        induction m with
        | zero =>
          refine ⟨hj_eq, ?_⟩
          have hmem := hstate_mem n
          cases hp : zielonkaRunState (.node X cs) p₀ w n with
          | nil =>
            rw [hp, LabeledTree.mem_leafPaths_node_cons_iff] at hmem
            rcases hmem with ⟨_, _, _, h, _⟩; cases h
          | cons i rest =>
            have hi_eq : i = j.1 := by simpa [headIdx, hp] using hj_eq
            subst hi_eq
            have hwn : w n ∈ (cs[j.1]'j.2).labelAt [] := hlabel_j.symm ▸ hIX' (hN n hn)
            simp [zielonkaRunDepth, hp, zielonkaStep, j.2, hwn]
        | succ m ih =>
          have hnext_head : headIdx (n + (m + 1)) = j.1 := by
            rw [show n + (m + 1) = (n + m) + 1 by omega, (hhead_step (n + m)).2,
              ite_eq_right ih.2, ih.1]
          refine ⟨hnext_head, ?_⟩
          have hmem := hstate_mem (n + (m + 1))
          cases hp : zielonkaRunState (.node X cs) p₀ w (n + (m + 1)) with
          | nil =>
            rw [hp, LabeledTree.mem_leafPaths_node_cons_iff] at hmem
            rcases hmem with ⟨_, _, _, h, _⟩; cases h
          | cons i rest =>
            have hi_eq : i = j.1 := by simpa [headIdx, hp] using hnext_head
            subst hi_eq
            have hwn : w (n + (m + 1)) ∈ (cs[j.1]'j.2).labelAt [] :=
              hlabel_j.symm ▸ hIX' (hN (n + (m + 1)) (by omega))
            simp [zielonkaRunDepth, hp, zielonkaStep, j.2, hwn]
      -- Since depth 0 occurs infinitely often, `headIdx` advances by `+1 mod cs.length` infinitely
      -- often after `N`, so it MUST hit `j.1` at some `n ≥ N`!
      have hhit : ∀ d, ∃ n ≥ N, headIdx n = (headIdx N + d) % cs.length := by
        intro d
        induction d with
        | zero =>
          exact ⟨N, le_rfl, by rw [Nat.add_zero, Nat.mod_eq_of_lt (hhead_step N).1]⟩
        | succ d ih =>
          obtain ⟨n₁, hn₁, hEq⟩ := ih
          have hex : ∃ m, zielonkaRunDepth (.node X cs) p₀ w (n₁ + m) = 0 := by
            obtain ⟨k, hk, hk0⟩ := frequently_atTop.mp hfreq0 n₁
            exact ⟨k - n₁, by rwa [Nat.add_sub_of_le hk]⟩
          let m := Nat.find hex
          have hm0 : zielonkaRunDepth (.node X cs) p₀ w (n₁ + m) = 0 := Nat.find_spec hex
          have hsame : ∀ k ≤ m, headIdx (n₁ + k) = headIdx n₁ := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ihk =>
              have hne0 : zielonkaRunDepth (.node X cs) p₀ w (n₁ + k) ≠ 0 :=
                Nat.find_min hex (by omega)
              rw [show n₁ + (k + 1) = (n₁ + k) + 1 by omega, (hhead_step _).2, ite_eq_right hne0]
              exact ihk (by omega)
          refine ⟨n₁ + m + 1, by omega, ?_⟩
          rw [(hhead_step (n₁ + m)).2, ite_eq_left hm0, hsame m le_rfl, hEq, Nat.mod_add_mod,
            ← Nat.add_assoc]
      let d := (j.1 + cs.length - headIdx N) % cs.length
      obtain ⟨n, hn, hnh⟩ := hhit d
      have hnj : headIdx n = j.1 := by
        rw [hnh]
        dsimp only [d]
        have hlt := (hhead_step N).1
        rw [Nat.add_mod_mod,
          show headIdx N + (j.1 + cs.length - headIdx N) = j.1 + cs.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      obtain ⟨k, hk, hk0⟩ := frequently_atTop.mp hfreq0 n
      have hcontr := (htrap n hn hnj (k - n)).2
      rw [Nat.add_sub_of_le hk] at hcontr
      exact hcontr hk0
    · -- Depth 0 occurs only finitely often! From some `N` onward, depth is always `≥ 1`,
      -- so the run stays inside one fixed child subtree `cs[i]`!
      rw [not_frequently, eventually_atTop] at hfreq0
      obtain ⟨N, hN⟩ := hfreq0
      have hmemN := hstate_mem N
      cases hpN : zielonkaRunState (.node X cs) p₀ w N with
      | nil =>
        rw [hpN, LabeledTree.mem_leafPaths_node_cons_iff] at hmemN
        rcases hmemN with ⟨_, _, _, h, _⟩; cases h
      | cons idx rest₀ =>
        have hidx_rest : ∃ (hidx : idx < cs.length), rest₀ ∈ (cs[idx]).leafPaths := by
          rw [hpN, LabeledTree.mem_leafPaths_node_cons_iff] at hmemN
          obtain ⟨_, hlt, _, heq, hp'⟩ := hmemN
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact ⟨hlt, hp'⟩
        obtain ⟨hidx, hrest₀⟩ := hidx_rest
        let child := cs[idx]
        let w' : ℕ → C := fun m ↦ w (N + m)
        -- By induction on `m`, for every `m`:
        -- `zielonkaRunState (.node X cs) p₀ w (N + m) = idx :: zielonkaRunState child rest₀ w' m`
        -- with `w' m ∈ child.labelAt []` and `zielonkaRunDepth (N + m) = childDepth + 1`.
        have hsync : ∀ m,
            zielonkaRunState (.node X cs) p₀ w (N + m) =
              idx :: zielonkaRunState child rest₀ w' m ∧
            w' m ∈ child.labelAt [] ∧
            zielonkaRunDepth (.node X cs) p₀ w (N + m) =
              zielonkaRunDepth child rest₀ w' m + 1 := by
          intro m
          induction m with
          | zero =>
            have hne0 := hN N le_rfl
            have hstep : w N ∈ child.labelAt [] := by
              by_contra hnot
              apply hne0
              simp [zielonkaRunDepth, hpN, zielonkaStep, hidx, child, hnot]
            refine ⟨by simpa [zielonkaRunState] using hpN, hstep, ?_⟩
            simp [zielonkaRunDepth, zielonkaRunState, hpN, zielonkaStep, hidx, child, hstep, w']
          | succ m ih =>
            have hst_next : zielonkaRunState (.node X cs) p₀ w (N + (m + 1)) =
                idx :: zielonkaRunState child rest₀ w' (m + 1) := by
              rw [show N + (m + 1) = (N + m) + 1 by omega]
              change (zielonkaStep (.node X (a :: as)) (zielonkaRunState (.node X cs) p₀ w (N + m))
                (w (N + m))).1 = _
              rw [ih.1, zielonkaStep, dite_eq_left hidx,
                ite_eq_left (show w (N + m) ∈ (cs[idx]).labelAt [] from ih.2.1)]
              · rfl
              · exact List.cons_ne_nil a as
            have hne0 := hN (N + (m + 1)) (by omega)
            have hstep : w' (m + 1) ∈ child.labelAt [] := by
              by_contra hnot
              apply hne0
              simp [zielonkaRunDepth, hst_next, zielonkaStep, hidx, child, hnot, w']
            refine ⟨hst_next, hstep, ?_⟩
            simp [zielonkaRunDepth, hst_next, zielonkaStep, hidx, child, hstep, w']
        have hchild_valid : IsZielonkaTree F child := ht.2.2 child (List.getElem_mem hidx)
        have hsz : sizeOf child < sizeOf (LabeledTree.node X (a :: as)) :=
          LabeledTree.sizeOf_child_lt X (a :: as) (List.getElem_mem hidx)
        obtain ⟨d', hd'_le, hd'_freq, hd'_ev, hd'_par⟩ :=
          zielonkaRun_minDepth_parity F child hchild_valid rest₀ hrest₀ w' (fun m ↦ (hsync m).2.1)
        -- Height bound: `d' + 1 ≤ height (.node X cs)`
        have hd1_le : d' + 1 ≤ (LabeledTree.node X cs).height := by
          have hle_fold : ∀ (ls : List (LabeledTree (Finset C))) (init : ℕ)
              (x : LabeledTree (Finset C)),
              x ∈ ls → x.height ≤ (ls.map LabeledTree.height).foldr max init := by
            intro ls init x hx; induction ls with
            | nil => simp at hx
            | cons b bs ihb =>
              simp only [List.map_cons, List.foldr_cons]
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact le_max_left _ _
              · exact (ihb hmem).trans (le_max_right _ _)
          have hle_init : ∀ (ls : List (LabeledTree (Finset C))) (init : ℕ),
              init ≤ (ls.map LabeledTree.height).foldr max init := by
            intro ls init; induction ls with
            | nil => exact le_rfl
            | cons _ _ ihb => exact ihb.trans (le_max_right _ _)
          have hch_le : child.height ≤ (as.map LabeledTree.height).foldr max a.height := by
            cases idx with
            | zero => exact hle_init as a.height
            | succ j => exact hle_fold as a.height _ (List.getElem_mem (by simpa [cs] using hidx))
          simp only [LabeledTree.height, cs]
          omega
        -- `infOccFinset w' = infOccFinset w`
        have hinf_eq : infOccFinset w' = infOccFinset w := by
          ext c
          simp only [infOccFinset, Finset.mem_filter, Finset.mem_univ, true_and, frequently_atTop]
          constructor
          · intro h K; obtain ⟨m, hm, hcm⟩ := h K; exact ⟨N + m, by omega, hcm⟩
          · intro h K; obtain ⟨k, hk, hck⟩ := h (N + K)
            exact ⟨k - N, by omega, by dsimp only [w']; rwa [Nat.add_sub_of_le (by omega)]⟩
        -- `child.labelAt [] ∈ F ↔ X ∉ F` (child flips `F`-membership!)
        have hchild_mem : child.labelAt [] ∈ zielonkaChildren F X :=
          (ht.2.1 _).mpr (List.mem_map.mpr ⟨child, List.getElem_mem hidx, rfl⟩)
        have hflip : X ∈ F ↔ child.labelAt [] ∉ F := (Finset.mem_filter.mp hchild_mem).2.2.2.1
        refine ⟨d' + 1, hd1_le, ?_, ?_, ?_⟩
        · rw [frequently_atTop] at hd'_freq ⊢
          intro K
          obtain ⟨m, hm, hdm⟩ := hd'_freq K
          exact ⟨N + m, by omega, by rw [(hsync m).2.2, hdm]⟩
        · rw [eventually_atTop] at hd'_ev ⊢
          obtain ⟨K, hK⟩ := hd'_ev
          exact ⟨N + K, fun k hk ↦ by
            have := (hsync (k - N)).2.2
            rw [Nat.add_sub_of_le (by omega)] at this
            rw [this]
            have := hK (k - N) (by omega)
            omega⟩
        · rw [hinf_eq] at hd'_par
          have hpar1 : Even (d' + 1) ↔ ¬ Even d' := by
            rw [Nat.even_iff, Nat.even_iff]; omega
          simp only [LabeledTree.labelAt]
          tauto
termination_by sizeOf t
decreasing_by
  simpa only [LabeledTree.node.sizeOf_spec, List.cons.sizeOf_spec] using hsz

/-- **Lemma `lem:zielonka-automata` (`[CCF21]`, §2.4):**
Given a finite nonempty Muller condition `(C, F)` whose Zielonka tree `Z_{C, F}` has `n` leaves
and height `h`, the deterministic Zielonka-tree parity automaton has `n` states and `h + 1`
priorities, and accepts a colour sequence `w : ℕ → C` iff `w` satisfies `(C, F)`. -/
theorem zielonkaAutomaton_accepts_iff {C : Type*} [Fintype C] [DecidableEq C]
    (M : MullerCondition C) (w : ℕ → C) :
    let t := zielonkaTree M.accept Finset.univ
    let p₀ := t.leftmostPath
    t.leafPaths.length = zielonkaLeaves M.accept Finset.univ ∧
      (∀ n, zielonkaPrio t.height (decide (Finset.univ ∈ M.accept))
        (zielonkaRunDepth t p₀ w n) ≤ t.height + 1) ∧
      (SatisfiesParity (fun n ↦ zielonkaPrio t.height (decide (Finset.univ ∈ M.accept))
        (zielonkaRunDepth t p₀ w n)) ↔ SatisfiesMuller M w) := by
  intro t p₀
  have ht : IsZielonkaTree M.accept t := isZielonkaTree_zielonkaTree M.accept Finset.univ
  have hlab : t.labelAt [] = Finset.univ := by dsimp only [t]; rw [zielonkaTree]; rfl
  have hp₀ : p₀ ∈ t.leafPaths := leftmostPath_mem_leafPaths t
  have hlen : t.leafPaths.length = zielonkaLeaves M.accept Finset.univ := by
    rw [t.length_leafPaths, zielonkaTree_leaves]
  have hbdd_depth : ∀ n, zielonkaRunDepth t p₀ w n ≤ t.height := fun n ↦ by
    have hst : zielonkaRunState t p₀ w n ∈ t.leafPaths := by
      induction n with
      | zero => exact hp₀
      | succ n ih => exact (zielonkaStep_mem_leafPaths t ih (w n)).1
    exact (zielonkaStep_mem_leafPaths t hst (w n)).2
  have hbdd_prio : ∀ n, zielonkaPrio t.height (decide (Finset.univ ∈ M.accept))
      (zielonkaRunDepth t p₀ w n) ≤ t.height + 1 := fun n ↦ by
    have := (zielonkaPrio_range (rootInF := decide (Finset.univ ∈ M.accept)) (hbdd_depth n)).2
    split_ifs at this <;> omega
  refine ⟨hlen, hbdd_prio, ?_⟩
  obtain ⟨d, hd_le, hd_freq, hd_ev, hd_par⟩ :=
    zielonkaRun_minDepth_parity M.accept t ht p₀ hp₀ w
      (fun n ↦ by rw [hlab]; exact Finset.mem_univ _)
  rw [hlab] at hd_par
  have hpfreq : ∃ᶠ n in atTop,
      zielonkaPrio t.height (decide (Finset.univ ∈ M.accept)) (zielonkaRunDepth t p₀ w n) =
        zielonkaPrio t.height (decide (Finset.univ ∈ M.accept)) d :=
    hd_freq.mono fun n hn ↦ by rw [hn]
  have hpev : ∀ᶠ n in atTop,
      zielonkaPrio t.height (decide (Finset.univ ∈ M.accept)) (zielonkaRunDepth t p₀ w n) ≤
        zielonkaPrio t.height (decide (Finset.univ ∈ M.accept)) d :=
    hd_ev.mono fun n hn ↦ by
      unfold zielonkaPrio
      split_ifs <;> omega
  rw [satisfiesMuller_iff_infOccFinset_mem]
  constructor
  · rintro ⟨m, hm_ev, hmf, hmb⟩
    have hm_eq : m = zielonkaPrio t.height (decide (Finset.univ ∈ M.accept)) d :=
      eq_of_max_infOcc hmf hmb hpfreq hpev
    rw [hm_eq, even_zielonkaPrio_iff hd_le] at hm_ev
    simp only [decide_eq_true_eq] at hm_ev
    tauto
  · intro hmem
    refine ⟨zielonkaPrio t.height (decide (Finset.univ ∈ M.accept)) d, ?_, hpfreq, hpev⟩
    rw [even_zielonkaPrio_iff hd_le]
    simp only [decide_eq_true_eq]
    tauto

end Papers.arxiv_2310_13498
