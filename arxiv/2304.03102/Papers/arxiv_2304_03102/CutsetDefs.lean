module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.Model

/-!
# Type-Changing Cutsets and the Pushout Algorithm

Finite rooted subtrees on locally finite trees, cutset edges and boundaries, both the literal
leaf-parity and the repaired parity-saturated definitions of type-changing cutsets, configuration
adaptation to a cutset, the pushout operation and derivation relation, the characterization of
repaired type-changing subtrees via pushouts, and a counterexample showing that the literal
leaf-parity definition fails for every tree of minimum degree at least `3`, proved under standard
Lean axioms.

## Main declarations

- `dist_child_eq`, `mem_ball_iff_dist`: tree-distance helper lemmas for children and graph balls.
- `IsRootedSubtree`, `cutsetEdges`, `cutsetBdy`, `cutsetClosure`: rooted subtrees and their
  outgoing cutset edges, outer vertex boundary, and closure.
- `IsLiteralTypeChangingSubtree`, `IsTypeChangingSubtree`,
  `isTypeChangingSubtree_iff_cutset_parity`: literal leaf-parity versus repaired parity-saturated
  type-changing subtrees.
- `IsAdaptedToCutset`: adaptation of a spin configuration to a cutset.
- `initialCutsetSubtree`, `pushoutSubtree`, `PushoutDerives`, `lem_pushoutAlgorithm`: pushout
  generation of repaired type-changing subtrees.
- `exists_literalType0_counterexample_of_degree_ge_three`: counterexample separating the literal
  leaf-parity condition from the repaired parity-saturated condition on every tree with minimum
  degree at least `3`.

## Source correspondence

Formalizes Section 4 (Definition 1, Lemma 2, and the pushout operation in Definition 2) of
`main.tex` (`arXiv:2304.03102`).
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter

/-- Every element of `Fin 2` equals `0` or `1`. -/
theorem fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp

/-- If `y` is a child of `x` relative to root `o` in a tree, then `dist o y = dist o x + 1`. -/
theorem dist_child_eq {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o x y : V}
    (h : hG.IsChild o x y) : G.dist o y = G.dist o x + 1 := by
  simpa [SimpleGraph.vertexLength_def] using h.vertexLength_eq

/-- Membership in `hG.ballFinset ρ M` is equivalent to graph distance at most `M` from `ρ`. -/
theorem mem_ball_iff_dist {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} [G.LocallyFinite]
    {ρ x : V} {M : ℕ} : x ∈ hG.ballFinset ρ M ↔ G.dist ρ x ≤ M := by
  rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def]

/-- The type-`s` ground state rooted at `o` takes value `false` at `x` iff `dist o x % 2 = s`. -/
theorem groundState_eq_false_iff {V : Type*} (G : SimpleGraph V) (o x : V) (s : Fin 2) :
    (if s.val = 0 then groundState0 G o x else groundState1 G o x) = false ↔
      G.dist o x % 2 = s.val := by
  rcases fin2_cases s with rfl | rfl <;>
    simp [groundState0_apply_eq_false, groundState1_apply_eq_false, Nat.even_iff, Nat.odd_iff]

/-- The type-`s` ground state rooted at `o` takes value `true` at `x` iff `dist o x % 2 ≠ s`. -/
theorem groundState_eq_true_iff {V : Type*} (G : SimpleGraph V) (o x : V) (s : Fin 2) :
    (if s.val = 0 then groundState0 G o x else groundState1 G o x) = true ↔
      G.dist o x % 2 ≠ s.val := by
  rcases fin2_cases s with rfl | rfl <;>
    simp [groundState0_apply_eq_true, groundState1_apply_eq_true, Nat.odd_iff, Nat.even_iff]

section CutsetsAndLiteralVsRepaired

variable {V : Type*} {G : SimpleGraph V}

/-- Finite vertex subset `Λ` forming a connected rooted subtree at `o` (closed under taking
ancestors/parents toward `o`). -/
def IsRootedSubtree (hG : G.IsTree) (o : V) (Λ : Finset V) : Prop :=
  o ∈ Λ ∧ ∀ x ∈ Λ, x ≠ o → hG.treeParent o x ∈ Λ

/-- Definitional unfolding of `IsRootedSubtree`. -/
theorem isRootedSubtree_def (hG : G.IsTree) (o : V) (Λ : Finset V) :
    IsRootedSubtree hG o Λ ↔ o ∈ Λ ∧ ∀ x ∈ Λ, x ≠ o → hG.treeParent o x ∈ Λ := by rfl

/-- The root `o` belongs to every rooted subtree at `o`. -/
theorem IsRootedSubtree.mem_root {hG : G.IsTree} {o : V} {Λ : Finset V}
    (hΛ : IsRootedSubtree hG o Λ) : o ∈ Λ := hΛ.1

/-- Every non-root vertex of a rooted subtree has its parent in the subtree. -/
theorem IsRootedSubtree.treeParent_mem {hG : G.IsTree} {o : V} {Λ : Finset V}
    (hΛ : IsRootedSubtree hG o Λ) {x : V} (hx : x ∈ Λ) (hne : x ≠ o) :
    hG.treeParent o x ∈ Λ := hΛ.2 x hx hne

/-- Every vertex in a rooted subtree `Λ` is reachable from `o` inside `G.induce Λ`, so
`G.induce Λ` is connected. -/
theorem IsRootedSubtree.induce_connected {hG : G.IsTree} {o : V} {Λ : Finset V}
    (hΛ : IsRootedSubtree hG o Λ) : (G.induce (Λ : Set V)).Connected := by
  have hreach : ∀ d : ℕ, ∀ x (hx : x ∈ Λ), G.dist o x = d →
      (G.induce (Λ : Set V)).Reachable ⟨o, hΛ.mem_root⟩ ⟨x, hx⟩ := by
    intro d; induction d with
    | zero =>
      intro x _ hd
      obtain rfl := hG.vertexLength_eq_zero_iff.mp (by rw [SimpleGraph.vertexLength_def, hd])
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro x hx hd; have hne : x ≠ o := by rintro rfl; simp at hd
      have hp := hΛ.treeParent_mem hx hne
      have hdp : G.dist o (hG.treeParent o x) = d := by
        have := hG.vertexLength_treeParent_add_one hne
        simp only [SimpleGraph.vertexLength_def] at this; omega
      exact (ih _ hp hdp).trans (SimpleGraph.Adj.reachable
        (show (G.induce (Λ : Set V)).Adj ⟨_, hp⟩ ⟨_, hx⟩ from hG.adj_treeParent hne))
  have : Nonempty (Λ : Set V) := ⟨⟨o, hΛ.mem_root⟩⟩
  exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hreach _ u hu rfl).symm.trans (hreach _ v hv rfl)⟩

/-- If `x` lies strictly inside the sector below `o` relative to `ρ`, then any `(G, o)`-child
`y` of `x` is also a `(G, ρ)`-child of `x` and lies in `hG.sector ρ o`. -/
theorem isChild_root_of_mem_sector {hG : G.IsTree} {ρ o x y : V}
    (hx : x ∈ hG.sector ρ o) (hxne : x ≠ o) (hxy : hG.IsChild o x y) :
    hG.IsChild ρ x y ∧ y ∈ hG.sector ρ o := by
  have hdist_ox := hG.isAncestor_iff_dist_add_dist_eq.mp hx
  have hdist_oy := dist_child_eq hxy
  have hpos_ox : 0 < G.dist o x := hG.connected.pos_dist_of_ne hxne.symm
  rcases adj_dist_cases hG hxy.adj with hinc | hdec
  · have hc := hG.isChild_iff_adj_and_dist_eq.mpr ⟨hxy.adj, hinc⟩
    exact ⟨hc, hG.isAncestor_trans hx hc.isAncestor⟩
  · exfalso
    have hy_supp : y ∈ (hG.uniquePath ρ x).support :=
      (hG.isChild_iff_adj_and_dist_eq.mpr ⟨hxy.adj.symm, hdec⟩).isAncestor
    rw [← hG.uniquePath_append_of_mem_support hx, SimpleGraph.Walk.mem_support_append_iff]
      at hy_supp
    rcases hy_supp with hy_ro | hy_ox
    · have := hG.dist_add_dist_eq_of_mem_uniquePath_support hy_ro
      obtain rfl : y = o := hG.connected.dist_eq_zero_iff.mp (by omega)
      simp at hdist_oy
    · have hle : G.dist o y ≤ G.dist o x := by
        simpa [SimpleGraph.vertexLength_def] using hG.vertexLength_le_of_isAncestor hy_ox
      omega

/-- Directed cutset edges leaving a finite vertex set `Λ` away from root `o`. -/
noncomputable def cutsetEdges (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    Finset (V × V) := by
  classical
  exact Λ.biUnion fun x ↦ (hG.childrenFinset o x \ Λ).map
    ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Membership characterization for `cutsetEdges`. -/
@[simp, grind =]
theorem mem_cutsetEdges_iff (hG : G.IsTree) [G.LocallyFinite] {o : V} {Λ : Finset V}
    {e : V × V} : e ∈ cutsetEdges hG o Λ ↔ e.1 ∈ Λ ∧ hG.IsChild o e.1 e.2 ∧ e.2 ∉ Λ := by
  classical
  rw [cutsetEdges]
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_sdiff, hG.mem_childrenFinset_iff]
  rcases e with ⟨a, b⟩
  exact ⟨fun ⟨_, hx, _, ⟨hyc, hyΛ⟩, hxy⟩ ↦ by cases hxy; exact ⟨hx, hyc, hyΛ⟩,
    fun ⟨ha, hab, hb⟩ ↦ ⟨a, ha, b, ⟨hab, hb⟩, rfl⟩⟩

/-- Definitional unfolding of `cutsetEdges`. -/
theorem cutsetEdges_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (Λ : Finset V) :
    cutsetEdges hG o Λ = Λ.biUnion fun x ↦ (hG.childrenFinset o x \ Λ).map
      ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
  ext ⟨a, b⟩; simp only [mem_cutsetEdges_iff, Finset.mem_biUnion, Finset.mem_map,
    Finset.mem_sdiff, hG.mem_childrenFinset_iff]
  exact ⟨fun ⟨ha, hab, hb⟩ ↦ ⟨a, ha, b, ⟨hab, hb⟩, rfl⟩,
    fun ⟨_, hx, _, ⟨hyc, hyΛ⟩, hxy⟩ ↦ by cases hxy; exact ⟨hx, hyc, hyΛ⟩⟩

/-- Outer vertex boundary `∂L` consisting of target endpoints of `cutsetEdges`. -/
noncomputable def cutsetBdy (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    Finset V := by
  classical
  exact (cutsetEdges hG o Λ).image Prod.snd

/-- Membership characterization for `cutsetBdy`. -/
@[simp, grind =]
theorem mem_cutsetBdy_iff (hG : G.IsTree) [G.LocallyFinite] {o : V} {Λ : Finset V} {y : V} :
    y ∈ cutsetBdy hG o Λ ↔ ∃ x ∈ Λ, hG.IsChild o x y ∧ y ∉ Λ := by
  classical
  rw [cutsetBdy]; simp only [Finset.mem_image, mem_cutsetEdges_iff, Prod.exists]
  exact ⟨fun ⟨x, _, ⟨hx, hxb, hb⟩, hby⟩ ↦ by subst hby; exact ⟨x, hx, hxb, hb⟩,
    fun ⟨x, hx, hxy, hy⟩ ↦ ⟨x, y, ⟨hx, hxy, hy⟩, rfl⟩⟩

/-- Definitional unfolding of `cutsetBdy`. -/
theorem cutsetBdy_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    cutsetBdy hG o Λ = (cutsetEdges hG o Λ).image Prod.snd := by ext y; simp [mem_cutsetBdy_iff]

/-- The outer boundary `cutsetBdy hG o Λ` is disjoint from `Λ`. -/
theorem disjoint_cutsetBdy (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    Disjoint Λ (cutsetBdy hG o Λ) :=
  Finset.disjoint_left.mpr fun _ hyΛ hyB ↦ ((mem_cutsetBdy_iff hG).mp hyB).choose_spec.2.2 hyΛ

/-- Cutset closure `cl(L) = Λ ∪ ∂L`. -/
noncomputable def cutsetClosure (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    Finset V := by
  classical
  exact Λ ∪ cutsetBdy hG o Λ

/-- Membership characterization for `cutsetClosure`. -/
@[simp, grind =]
theorem mem_cutsetClosure_iff (hG : G.IsTree) [G.LocallyFinite] {o : V} {Λ : Finset V} {x : V} :
    x ∈ cutsetClosure hG o Λ ↔ x ∈ Λ ∨ x ∈ cutsetBdy hG o Λ := by
  classical
  rw [cutsetClosure, Finset.mem_union]

/-- Definitional unfolding of `cutsetClosure`. -/
theorem cutsetClosure_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (Λ : Finset V) : cutsetClosure hG o Λ = Λ ∪ cutsetBdy hG o Λ := by ext x; simp

/-- Every vertex of `Λ` belongs to `cutsetClosure hG o Λ`. -/
theorem subset_cutsetClosure (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    Λ ⊆ cutsetClosure hG o Λ := fun _ hx ↦ (mem_cutsetClosure_iff hG).mpr (Or.inl hx)

/-- Every vertex of `cutsetBdy hG o Λ` belongs to `cutsetClosure hG o Λ`. -/
theorem cutsetBdy_subset_cutsetClosure (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V) :
    cutsetBdy hG o Λ ⊆ cutsetClosure hG o Λ :=
  fun _ hx ↦ (mem_cutsetClosure_iff hG).mpr (Or.inr hx)

/-- Literal leaf-parity condition for a type-`s` cutset subtree: a rooted finite subtree `Λ`
whose leaves in `Λ` all lie at distance `≡ s (mod 2)` from `o`. Note that this does not prevent
internal vertices at distance `≢ s (mod 2)` from having children outside `Λ`. -/
def IsLiteralTypeChangingSubtree (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (Λ : Finset V) : Prop :=
  IsRootedSubtree hG o Λ ∧
    ∀ x ∈ Λ, (∀ y ∈ hG.childrenFinset o x, y ∉ Λ) → G.dist o x % 2 = s.val

/-- Definitional unfolding of `IsLiteralTypeChangingSubtree`. -/
theorem isLiteralTypeChangingSubtree_def (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (Λ : Finset V) :
    IsLiteralTypeChangingSubtree hG o s Λ ↔ IsRootedSubtree hG o Λ ∧
      ∀ x ∈ Λ, (∀ y ∈ hG.childrenFinset o x, y ∉ Λ) → G.dist o x % 2 = s.val := by rfl

/-- Repaired parity-saturated definition of a type-`s` cutset subtree `Λ`: a rooted finite
subtree such that every `x ∈ Λ` with `G.dist o x % 2 ≠ s.val` has all children in `Λ`. -/
def IsTypeChangingSubtree (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (Λ : Finset V) : Prop :=
  IsRootedSubtree hG o Λ ∧ ∀ x ∈ Λ, G.dist o x % 2 ≠ s.val → hG.childrenFinset o x ⊆ Λ

/-- Definitional unfolding of `IsTypeChangingSubtree`. -/
theorem isTypeChangingSubtree_def (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (Λ : Finset V) :
    IsTypeChangingSubtree hG o s Λ ↔ IsRootedSubtree hG o Λ ∧
      ∀ x ∈ Λ, G.dist o x % 2 ≠ s.val → hG.childrenFinset o x ⊆ Λ := by rfl

/-- Characterization of `IsTypeChangingSubtree` via source-endpoint parity of cutset edges. -/
theorem isTypeChangingSubtree_iff_cutset_parity (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (s : Fin 2) (Λ : Finset V) :
    IsTypeChangingSubtree hG o s Λ ↔
      IsRootedSubtree hG o Λ ∧ ∀ e ∈ cutsetEdges hG o Λ, G.dist o e.1 % 2 = s.val := by
  rw [isTypeChangingSubtree_def]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨x, y⟩ he ↦ ?_, fun h x hx hpar y hy ↦ ?_⟩
  · rw [mem_cutsetEdges_iff, ← hG.mem_childrenFinset_iff] at he
    by_contra hne; exact he.2.2 (h x he.1 hne he.2.1)
  · by_contra hyΛ
    exact hpar (h (x, y) ((mem_cutsetEdges_iff hG).mpr
      ⟨hx, hG.mem_childrenFinset_iff.mp hy, hyΛ⟩))

/-- On any tree without terminal children, every repaired type-changing subtree satisfies the
literal leaf-parity definition. -/
theorem isTypeChangingSubtree_implies_literal (hG : G.IsTree) [G.LocallyFinite] {o : V}
    {s : Fin 2} {Λ : Finset V} (hnonterm : ∀ x, (hG.childrenFinset o x).Nonempty)
    (hΛ : IsTypeChangingSubtree hG o s Λ) : IsLiteralTypeChangingSubtree hG o s Λ :=
  ⟨hΛ.1, fun x hx hleaf ↦ by
    by_contra hne; obtain ⟨y, hy⟩ := hnonterm x; exact hleaf y hy (hΛ.2 x hx hne hy)⟩

/-- Configuration `ω` adapted to a cutset `Λ` of type `s` rooted at `o`: `ω` agrees with the
type-`s` ground state rooted at `o` on `Λ` and is `false` on `cutsetBdy hG o Λ`. -/
def IsAdaptedToCutset (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2) (Λ : Finset V)
    (ω : V → Bool) : Prop :=
  (∀ x ∈ Λ, ω x = if s.val = 0 then groundState0 G o x else groundState1 G o x) ∧
    ∀ y ∈ cutsetBdy hG o Λ, ω y = false

/-- Definitional unfolding of `IsAdaptedToCutset`. -/
theorem isAdaptedToCutset_def (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (Λ : Finset V) (ω : V → Bool) :
    IsAdaptedToCutset hG o s Λ ω ↔
      (∀ x ∈ Λ, ω x = if s.val = 0 then groundState0 G o x else groundState1 G o x) ∧
        ∀ y ∈ cutsetBdy hG o Λ, ω y = false := by rfl

/-- Adaptation to a cutset depends only on the configuration values on `cutsetClosure`. -/
theorem IsAdaptedToCutset.congr (hG : G.IsTree) [G.LocallyFinite] {o : V} {s : Fin 2}
    {Λ : Finset V} {ω₁ ω₂ : V → Bool} (h : ∀ x ∈ cutsetClosure hG o Λ, ω₁ x = ω₂ x) :
    IsAdaptedToCutset hG o s Λ ω₁ ↔ IsAdaptedToCutset hG o s Λ ω₂ := by
  simp only [isAdaptedToCutset_def]
  exact and_congr (forall₂_congr fun x hx ↦ by rw [h x (subset_cutsetClosure hG o Λ hx)])
    (forall₂_congr fun y hy ↦ by rw [h y (cutsetBdy_subset_cutsetClosure hG o Λ hy)])

end CutsetsAndLiteralVsRepaired

section PushoutMethod

variable {V : Type*} {G : SimpleGraph V}

/-- Initial cutset interior `Λ₀` for type `s ∈ Fin 2`: `{o}` for `s = 0` and
`insert o (hG.childrenFinset o o)` for `s = 1`. -/
noncomputable def initialCutsetSubtree (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2) :
    Finset V := by
  classical
  exact if s.val = 0 then {o} else insert o (hG.childrenFinset o o)

/-- Membership characterization for `initialCutsetSubtree`. -/
@[simp, grind =]
theorem mem_initialCutsetSubtree_iff (hG : G.IsTree) [G.LocallyFinite] {o x : V} {s : Fin 2} :
    x ∈ initialCutsetSubtree hG o s ↔ x = o ∨ (s.val = 1 ∧ hG.IsChild o o x) := by
  classical
  rw [initialCutsetSubtree]; rcases fin2_cases s with rfl | rfl <;> simp [hG.mem_childrenFinset_iff]

/-- Definitional unfolding of `initialCutsetSubtree`. -/
theorem initialCutsetSubtree_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (s : Fin 2) :
    initialCutsetSubtree hG o s =
      if s.val = 0 then {o} else insert o (hG.childrenFinset o o) := by
  ext x; rcases fin2_cases s with rfl | rfl <;> simp [hG.mem_childrenFinset_iff]

/-- The initial type-`0` cutset subtree is the singleton `{o}`. -/
@[simp]
theorem initialCutsetSubtree_zero (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    initialCutsetSubtree hG o 0 = {o} := by ext x; simp

/-- The initial type-`1` cutset subtree consists of `o` together with its children. -/
theorem initialCutsetSubtree_one_eq_insert [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    (o : V) : initialCutsetSubtree hG o 1 = insert o (hG.childrenFinset o o) := by
  rw [initialCutsetSubtree_def]; simp

/-- Cardinality of the initial type-`0` cutset subtree. -/
theorem initialCutsetSubtree_card_zero (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    (initialCutsetSubtree hG o 0).card = 1 := by simp

/-- Cardinality of the initial type-`1` cutset subtree. -/
theorem initialCutsetSubtree_card_one (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    (initialCutsetSubtree hG o 1).card = 1 + (hG.childrenFinset o o).card := by
  classical
  rw [initialCutsetSubtree_one_eq_insert, Finset.card_insert_of_notMem
    (fun h ↦ ((hG.mem_childrenFinset_iff).mp h).ne rfl)]; omega

/-- The initial subtree `initialCutsetSubtree hG o s` is a repaired type-`s` subtree. -/
theorem isTypeChangingSubtree_initialCutsetSubtree (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (s : Fin 2) : IsTypeChangingSubtree hG o s (initialCutsetSubtree hG o s) := by
  refine ⟨⟨(mem_initialCutsetSubtree_iff hG).mpr (Or.inl rfl), fun x hx hne ↦ ?_⟩,
    fun x hx hpar y hy ↦ ?_⟩
  · rcases (mem_initialCutsetSubtree_iff hG).mp hx with rfl | ⟨_, hc⟩
    · exact absurd rfl hne
    · rw [hG.isAncestor_treeParent_of_isChild hc]; simp
  · rcases (mem_initialCutsetSubtree_iff hG).mp hx with rfl | ⟨hs, hc⟩
    · exact (mem_initialCutsetSubtree_iff hG).mpr
        (Or.inr ⟨by simp at hpar; omega, (hG.mem_childrenFinset_iff).mp hy⟩)
    · have := dist_child_eq hc; rw [hs, this, SimpleGraph.dist_self] at hpar; exact absurd rfl hpar

/-- Every repaired type-`s` subtree contains `initialCutsetSubtree hG o s`. -/
theorem initialCutsetSubtree_subset_of_isTypeChangingSubtree (hG : G.IsTree) [G.LocallyFinite]
    {o : V} {s : Fin 2} {Λ : Finset V} (hΛ : IsTypeChangingSubtree hG o s Λ) :
    initialCutsetSubtree hG o s ⊆ Λ := fun _ hx ↦ by
  rcases (mem_initialCutsetSubtree_iff hG).mp hx with rfl | ⟨hs, hc⟩
  · exact hΛ.1.mem_root
  · exact hΛ.2 o hΛ.1.mem_root (by simp [hs]) ((hG.mem_childrenFinset_iff).mpr hc)

/-- Pushout operation along `(treeParent o y, y)`, adjoining `y` and all its children when
`(treeParent o y, y)` is a cutset edge of `Λ`. -/
noncomputable def pushoutSubtree (hG : G.IsTree) [G.LocallyFinite] (o : V) (Λ : Finset V)
    (y : V) : Finset V := by
  classical
  exact if (hG.treeParent o y, y) ∈ cutsetEdges hG o Λ then Λ ∪ insert y (hG.childrenFinset o y)
    else Λ

/-- Membership characterization for `pushoutSubtree`. -/
theorem mem_pushoutSubtree_iff (hG : G.IsTree) [G.LocallyFinite] {o : V} {Λ : Finset V}
    {y v : V} :
    v ∈ pushoutSubtree hG o Λ y ↔
      v ∈ Λ ∨ ((hG.treeParent o y, y) ∈ cutsetEdges hG o Λ ∧ (v = y ∨ hG.IsChild o y v)) := by
  classical
  rw [pushoutSubtree]; split_ifs with h <;>
    simp [Finset.mem_union, Finset.mem_insert, hG.mem_childrenFinset_iff, h, or_left_comm]

/-- Definitional unfolding of `pushoutSubtree`. -/
theorem pushoutSubtree_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (Λ : Finset V) (y : V) :
    pushoutSubtree hG o Λ y =
      if (hG.treeParent o y, y) ∈ cutsetEdges hG o Λ then Λ ∪ insert y (hG.childrenFinset o y)
      else Λ := by
  ext z; split_ifs with h <;>
    simp [mem_pushoutSubtree_iff, h, hG.mem_childrenFinset_iff, or_left_comm]

/-- Pushing along a non-cutset edge leaves `Λ` unchanged. -/
theorem pushoutSubtree_of_notMem (hG : G.IsTree) [G.LocallyFinite] {o : V} {Λ : Finset V}
    {y : V} (hy : (hG.treeParent o y, y) ∉ cutsetEdges hG o Λ) :
    pushoutSubtree hG o Λ y = Λ := by ext z; simp [mem_pushoutSubtree_iff, hy]

/-- Pushing along an active cutset edge adjoins `insert y (hG.childrenFinset o y)`. -/
theorem pushoutSubtree_of_mem [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] {o : V}
    {Λ : Finset V} {y : V} (hy : (hG.treeParent o y, y) ∈ cutsetEdges hG o Λ) :
    pushoutSubtree hG o Λ y = Λ ∪ insert y (hG.childrenFinset o y) := by
  rw [pushoutSubtree_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- The pushout operation preserves `IsTypeChangingSubtree`. -/
theorem isTypeChangingSubtree_pushoutSubtree (hG : G.IsTree) [G.LocallyFinite] {o : V}
    {s : Fin 2} {Λ : Finset V} {x y : V}
    (hΛ : IsTypeChangingSubtree hG o s Λ) (he : (x, y) ∈ cutsetEdges hG o Λ) :
    IsTypeChangingSubtree hG o s (pushoutSubtree hG o Λ y) := by
  classical
  obtain ⟨hx, hxy, _⟩ := (mem_cutsetEdges_iff hG).mp he
  have hpx : hG.treeParent o y = x := hG.isAncestor_treeParent_of_isChild hxy
  have hpx_par : G.dist o x % 2 = s.val :=
    ((isTypeChangingSubtree_iff_cutset_parity hG o s Λ).mp hΛ).2 (x, y) he
  have hdy := dist_child_eq hxy; rw [pushoutSubtree_of_mem hG (hpx ▸ he)]
  refine ⟨⟨Finset.mem_union_left _ hΛ.1.mem_root, fun u hu hne ↦ ?_⟩, fun u hu hpar z hz ↦ ?_⟩
  · rcases Finset.mem_union.mp hu with huΛ | huI
    · exact Finset.mem_union_left _ (hΛ.1.treeParent_mem huΛ hne)
    · rcases Finset.mem_insert.mp huI with rfl | huc
      · rw [hpx]; exact Finset.mem_union_left _ hx
      · rw [hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp huc)]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  · rcases Finset.mem_union.mp hu with huΛ | huI
    · exact Finset.mem_union_left _ (hΛ.2 u huΛ hpar hz)
    · rcases Finset.mem_insert.mp huI with rfl | huc
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hz)
      · have hdu := dist_child_eq ((hG.mem_childrenFinset_iff).mp huc)
        have hu_par : G.dist o u % 2 = s.val := by
          rw [hdu, hdy, Nat.add_assoc, Nat.add_mod_right, hpx_par]
        exact absurd hu_par hpar

/-- `n`-step pushout derivation from `initialCutsetSubtree hG o s` to `Λ`. -/
inductive PushoutDerives (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2) :
    ℕ → Finset V → Prop
  | base : PushoutDerives hG o s 0 (initialCutsetSubtree hG o s)
  | step {n : ℕ} {Λ : Finset V} {x y : V} :
      PushoutDerives hG o s n Λ → (x, y) ∈ cutsetEdges hG o Λ →
      PushoutDerives hG o s (n + 1) (pushoutSubtree hG o Λ y)

/-- Every subtree derivable by pushouts is a repaired type-changing subtree. -/
theorem PushoutDerives.isTypeChangingSubtree {hG : G.IsTree} [G.LocallyFinite] {o : V}
    {s : Fin 2} {n : ℕ} {Λ : Finset V} (hder : PushoutDerives hG o s n Λ) :
    IsTypeChangingSubtree hG o s Λ := by
  induction hder with
  | base => exact isTypeChangingSubtree_initialCutsetSubtree hG o s
  | step _ he ih => exact isTypeChangingSubtree_pushoutSubtree hG ih he

/-- In a rooted subtree `Λ` with `(x, y) ∈ cutsetEdges hG o Λ`, `insert y (childrenFinset o y)`
is disjoint from `Λ`. -/
theorem disjoint_insert_childrenFinset_of_mem_cutsetEdges [DecidableEq V] {hG : G.IsTree}
    [G.LocallyFinite] {o : V} {Λ : Finset V} {x y : V} (hΛ : IsRootedSubtree hG o Λ)
    (he : (x, y) ∈ cutsetEdges hG o Λ) : Disjoint Λ (insert y (hG.childrenFinset o y)) := by
  obtain ⟨_, _, hyΛ⟩ := (mem_cutsetEdges_iff hG).mp he
  refine Finset.disjoint_left.mpr fun z hzΛ hzI ↦ (Finset.mem_insert.mp hzI).elim
    (fun h ↦ hyΛ (h ▸ hzΛ)) fun hzc ↦ by
      have hzc' := (hG.mem_childrenFinset_iff).mp hzc
      have hpar := hΛ.treeParent_mem hzΛ hzc'.ne_root
      rw [hG.isAncestor_treeParent_of_isChild hzc'] at hpar; exact hyΛ hpar

/-- The number of pushout steps in a derivation is bounded by the cardinality of the resulting
subtree. -/
theorem PushoutDerives.card_ge_steps {hG : G.IsTree} [G.LocallyFinite] {o : V} {s : Fin 2}
    {n : ℕ} {Λ : Finset V} (hder : PushoutDerives hG o s n Λ) : n ≤ Λ.card := by
  classical
  induction hder with
  | base => rcases fin2_cases s with rfl | rfl <;>
    [rw [initialCutsetSubtree_card_zero]; rw [initialCutsetSubtree_card_one]] <;> omega
  | @step n Λ x y hder he ih =>
    obtain ⟨_, hxy, _⟩ := (mem_cutsetEdges_iff hG).mp he
    rw [pushoutSubtree_of_mem hG ((hG.isAncestor_treeParent_of_isChild hxy) ▸ he),
      Finset.card_union_of_disjoint
        (disjoint_insert_childrenFinset_of_mem_cutsetEdges hder.isTypeChangingSubtree.1 he)]
    have : 1 ≤ (insert y (hG.childrenFinset o y)).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_insert_self _ _⟩
    omega

private lemma lem_pushoutAlgorithm_aux (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2) :
    ∀ m : ℕ, ∀ Λ : Finset V, Λ.card = m → IsTypeChangingSubtree hG o s Λ →
      ∃ n, PushoutDerives hG o s n Λ := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Λ hm hΛ; let Λ₀ := initialCutsetSubtree hG o s
    have hsub := initialCutsetSubtree_subset_of_isTypeChangingSubtree hG hΛ
    by_cases heq : Λ = Λ₀
    · subst heq; exact ⟨0, PushoutDerives.base⟩
    have hdiff : (Λ \ Λ₀).Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
        at hne; exact heq (Finset.Subset.antisymm hne hsub)
    obtain ⟨w, hw_diff, hw_max⟩ := Finset.exists_max_image (Λ \ Λ₀) (G.dist o) hdiff
    obtain ⟨hwΛ, hwΛ₀⟩ := Finset.mem_sdiff.mp hw_diff
    have hwne : w ≠ o := fun h ↦ hwΛ₀ (h ▸ (mem_initialCutsetSubtree_iff hG).mpr (Or.inl rfl))
    have hdist_ge : s.val + 1 ≤ G.dist o w := by
      rcases fin2_cases s with rfl | rfl
      · exact hG.connected.pos_dist_of_ne hwne.symm
      · have hd0 : G.dist o w ≠ 0 := fun h0 ↦ hwne
          (hG.vertexLength_eq_zero_iff.mp (by rw [SimpleGraph.vertexLength_def, h0]))
        have hd1 : G.dist o w ≠ 1 := fun h1 ↦ hwΛ₀ ((mem_initialCutsetSubtree_iff hG).mpr
          (Or.inr ⟨rfl, hG.isChild_iff_adj_and_dist_eq.mpr
            ⟨SimpleGraph.dist_eq_one_iff_adj.mp h1, by simp [h1]⟩⟩))
        simp only [Fin.val_one]; omega
    have hw_all_max : ∀ z ∈ Λ, G.dist o z ≤ G.dist o w := fun z hz ↦
      if hz₀ : z ∈ Λ₀ then match (mem_initialCutsetSubtree_iff hG).mp hz₀ with
        | Or.inl rfl => by simp only [SimpleGraph.dist_self]; omega
        | Or.inr ⟨hs, hc⟩ => by
            have := dist_child_eq hc; simp only [SimpleGraph.dist_self] at this; omega
      else hw_max z (Finset.mem_sdiff.mpr ⟨hz, hz₀⟩)
    by_cases hpar_w : G.dist o w % 2 = s.val
    · have hdw2 : 2 ≤ G.dist o w := by
        rcases fin2_cases s with rfl | rfl <;> simp at hpar_w hdist_ge <;> omega
      let y := hG.treeParent o w
      have hdw_eq : G.dist o w = G.dist o y + 1 := dist_child_eq (hG.isChild_treeParent hwne)
      have hyne : y ≠ o := fun hyo ↦ by rw [hyo, SimpleGraph.dist_self] at hdw_eq; omega
      let x := hG.treeParent o y; have hxy : hG.IsChild o x y := hG.isChild_treeParent hyne
      have hyΛ := hΛ.1.treeParent_mem hwΛ hwne; have hxΛ := hΛ.1.treeParent_mem hyΛ hyne
      let S := insert y (hG.childrenFinset o y); let Λ' := Λ \ S
      have hS_sub : S ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hyΛ, hΛ.2 y hyΛ (by omega)⟩
      have hoS : o ∉ S := fun ho ↦ (Finset.mem_insert.mp ho).elim
        (fun h ↦ hyne h.symm) fun h ↦ ((hG.mem_childrenFinset_iff).mp h).ne_root rfl
      have hxS : x ∉ S := fun hx ↦ by
        have hdx_eq : G.dist o y = G.dist o x + 1 := dist_child_eq hxy
        rcases Finset.mem_insert.mp hx with hx' | hxc
        · exact hxy.ne hx'
        · have hdx2 : G.dist o x = G.dist o y + 1 :=
            dist_child_eq ((hG.mem_childrenFinset_iff).mp hxc)
          omega
      have hΛ'_sub : IsTypeChangingSubtree hG o s Λ' :=
        ⟨⟨Finset.mem_sdiff.mpr ⟨hΛ.1.mem_root, hoS⟩, fun u hu hune ↦ by
          obtain ⟨huΛ, huS⟩ := Finset.mem_sdiff.mp hu
          refine Finset.mem_sdiff.mpr ⟨hΛ.1.treeParent_mem huΛ hune, fun hpS ↦ ?_⟩
          rcases Finset.mem_insert.mp hpS with hpy | hpc
          · exact huS (Finset.mem_insert_of_mem
              ((hG.mem_childrenFinset_iff).mpr (hpy ▸ hG.isChild_treeParent hune)))
          · have hdz : G.dist o (hG.treeParent o u) = G.dist o y + 1 :=
              dist_child_eq ((hG.mem_childrenFinset_iff).mp hpc)
            have hdu : G.dist o u = G.dist o (hG.treeParent o u) + 1 :=
              dist_child_eq (hG.isChild_treeParent hune)
            have := hw_all_max u huΛ; omega⟩, fun u hu hupar c hc ↦ by
          obtain ⟨huΛ, huS⟩ := Finset.mem_sdiff.mp hu
          refine Finset.mem_sdiff.mpr ⟨hΛ.2 u huΛ hupar hc, fun hcS ↦ ?_⟩
          have hc_ch := (hG.mem_childrenFinset_iff).mp hc
          rcases Finset.mem_insert.mp hcS with hcy | hcc
          · have hux : u = x := (hG.isAncestor_treeParent_of_isChild
              (hcy ▸ hc_ch)).symm.trans (hG.isAncestor_treeParent_of_isChild hxy)
            have hdx_eq : G.dist o y = G.dist o x + 1 := dist_child_eq hxy
            rw [hux] at hupar; exact hupar (by omega)
          · exact huS (((hG.isAncestor_treeParent_of_isChild hc_ch).symm.trans
              (hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp hcc))) ▸
              Finset.mem_insert_self _ _)⟩
      have hcard_lt : Λ'.card < m := by
        rw [← hm]; exact Finset.card_lt_card
          (Finset.sdiff_ssubset hS_sub ⟨y, Finset.mem_insert_self _ _⟩)
      obtain ⟨n, hn⟩ := ih Λ'.card hcard_lt Λ' rfl hΛ'_sub
      have he : (x, y) ∈ cutsetEdges hG o Λ' := (mem_cutsetEdges_iff hG).mpr
        ⟨Finset.mem_sdiff.mpr ⟨hxΛ, hxS⟩, hxy,
          fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)⟩
      exact ⟨n + 1, by rw [← Finset.sdiff_union_of_subset hS_sub, ← pushoutSubtree_of_mem hG
        ((hG.isAncestor_treeParent_of_isChild hxy) ▸ he)]; exact PushoutDerives.step hn he⟩
    · have hno_ch : hG.childrenFinset o w = ∅ := by
        by_contra hne_ch; obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne_ch
        have := hw_all_max c (hΛ.2 w hwΛ hpar_w hc)
        have := dist_child_eq ((hG.mem_childrenFinset_iff).mp hc); omega
      let x := hG.treeParent o w; have hxw : hG.IsChild o x w := hG.isChild_treeParent hwne
      have hxΛ := hΛ.1.treeParent_mem hwΛ hwne; let Λ' := Λ.erase w
      have hΛ'_sub : IsTypeChangingSubtree hG o s Λ' :=
        ⟨⟨Finset.mem_erase.mpr ⟨hwne.symm, hΛ.1.mem_root⟩, fun u hu hune ↦ by
          have huΛ := Finset.mem_of_mem_erase hu
          refine Finset.mem_erase.mpr ⟨fun hpw ↦ ?_, hΛ.1.treeParent_mem huΛ hune⟩
          have hdu : G.dist o u = G.dist o w + 1 :=
            dist_child_eq (hpw ▸ hG.isChild_treeParent hune)
          have := hw_all_max u huΛ; omega⟩, fun u hu hupar c hc ↦ by
          have huΛ := Finset.mem_of_mem_erase hu
          refine Finset.mem_erase.mpr ⟨fun hcw ↦ ?_, hΛ.2 u huΛ hupar hc⟩
          have hux : u = x := (hG.isAncestor_treeParent_of_isChild
            (hcw ▸ (hG.mem_childrenFinset_iff).mp hc)).symm.trans
            (hG.isAncestor_treeParent_of_isChild hxw)
          have hdw : G.dist o w = G.dist o x + 1 := dist_child_eq hxw
          rw [hux] at hupar
          exact hupar (by rcases fin2_cases s with rfl | rfl <;> simp at hpar_w ⊢ <;> omega)⟩
      obtain ⟨n, hn⟩ := ih Λ'.card (by rw [← hm]; exact Finset.card_erase_lt_of_mem hwΛ)
        Λ' rfl hΛ'_sub
      have he : (x, w) ∈ cutsetEdges hG o Λ' := (mem_cutsetEdges_iff hG).mpr
        ⟨Finset.mem_erase.mpr ⟨hxw.ne, hxΛ⟩, hxw, Finset.notMem_erase w Λ⟩
      have hpush : pushoutSubtree hG o Λ' w = Λ := by
        rw [pushoutSubtree_of_mem hG ((hG.isAncestor_treeParent_of_isChild hxw) ▸ he), hno_ch]
        ext z; simp [Λ', hwΛ]
      exact ⟨n + 1, hpush ▸ PushoutDerives.step hn he⟩

/-- A finite vertex set `Λ` is a repaired type-`s` cutset subtree iff it can be obtained from
`initialCutsetSubtree hG o s` by finitely many pushout operations. -/
theorem lem_pushoutAlgorithm (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (Λ : Finset V) : IsTypeChangingSubtree hG o s Λ ↔ ∃ n, PushoutDerives hG o s n Λ :=
  ⟨lem_pushoutAlgorithm_aux hG o s Λ.card Λ rfl, fun ⟨_, hn⟩ ↦ hn.isTypeChangingSubtree⟩

/-- For every locally finite tree `(hG : G.IsTree)` with every vertex of degree at least `3` and
any root `ρ : V`, `IsLiteralTypeChangingSubtree hG ρ 0 Λ` admits a finite rooted subtree `Λ` whose
leaves all lie at distance `2` (even), yet with an outgoing cutset edge at distance `1` (odd),
failing `IsTypeChangingSubtree` and unreachable via pushout operations. -/
theorem exists_literalType0_counterexample_of_degree_ge_three (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (hdeg : ∀ x, 3 ≤ G.degree x) :
    ∃ Λ : Finset V, IsLiteralTypeChangingSubtree hG ρ 0 Λ ∧
      ¬ IsTypeChangingSubtree hG ρ 0 Λ ∧
      (∃ e ∈ cutsetEdges hG ρ Λ, G.dist ρ e.1 = 1) ∧
      (∀ n, ¬ PushoutDerives hG ρ 0 n Λ) := by
  classical
  let C := hG.childrenFinset ρ ρ
  have hC_card : 3 ≤ C.card := by dsimp [C]; rw [childrenFinset_card_root hG ρ]; exact hdeg ρ
  have hchild_ne : ∀ u ∈ C, 2 ≤ (hG.childrenFinset ρ u).card := fun u hu ↦ by
    rw [childrenFinset_card_ne_root hG ((hG.mem_childrenFinset_iff).mp hu).ne_root]
    have := hdeg u; omega
  have hchild_pos : ∀ u ∈ C, 0 < (hG.childrenFinset ρ u).card := fun u hu ↦ by
    have := hchild_ne u hu; omega
  let pick : V → V := fun u ↦ if hu : u ∈ C then
    Classical.choose (Finset.card_pos.mp (hchild_pos u hu)) else u
  have hpick : ∀ u ∈ C, pick u ∈ hG.childrenFinset ρ u := fun u hu ↦ by
    simp only [pick, hu, ↓reduceDIte]
    exact Classical.choose_spec (Finset.card_pos.mp (hchild_pos u hu))
  let Λ : Finset V := insert ρ C ∪ C.image pick
  have hmem : ∀ x, x ∈ Λ ↔ x = ρ ∨ x ∈ C ∨ ∃ u ∈ C, pick u = x := fun x ↦ by simp [Λ]
  have hd1 : ∀ u ∈ C, G.dist ρ u = 1 := fun u hu ↦ by
    simpa using dist_child_eq ((hG.mem_childrenFinset_iff).mp hu)
  have hd2 : ∀ u ∈ C, G.dist ρ (pick u) = 2 := fun u hu ↦ by
    have := hd1 u hu; have := dist_child_eq ((hG.mem_childrenFinset_iff).mp (hpick u hu)); omega
  have hroot : IsRootedSubtree hG ρ Λ := ⟨(hmem ρ).mpr (Or.inl rfl), fun x hx hne ↦ by
    rcases (hmem x).mp hx with rfl | hxC | ⟨u, huC, rfl⟩
    · exact absurd rfl hne
    · rw [hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp hxC)]
      exact (hmem ρ).mpr (Or.inl rfl)
    · rw [hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp (hpick u huC))]
      exact (hmem u).mpr (Or.inr (Or.inl huC))⟩
  have hlit : IsLiteralTypeChangingSubtree hG ρ 0 Λ := ⟨hroot, fun x hx hleaf ↦ by
    rcases (hmem x).mp hx with rfl | hxC | ⟨u, huC, rfl⟩
    · simp
    · exact absurd ((hmem (pick x)).mpr (Or.inr (Or.inr ⟨x, hxC, rfl⟩)))
        (hleaf (pick x) (hpick x hxC))
    · simp [hd2 u huC]⟩
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  obtain ⟨w₁, hw₁, hw₁_ne⟩ := Finset.exists_mem_ne
    (by have := hchild_ne u₁ hu₁; omega : 1 < (hG.childrenFinset ρ u₁).card) (pick u₁)
  have hw₁_notMem : w₁ ∉ Λ := fun hwΛ ↦ by
    have hw_ch := (hG.mem_childrenFinset_iff).mp hw₁
    have hdw : G.dist ρ w₁ = 2 := by have := hd1 u₁ hu₁; have := dist_child_eq hw_ch; omega
    rcases (hmem w₁).mp hwΛ with rfl | hwC | ⟨u', hu'C, hu'eq⟩
    · simp at hdw
    · have := hd1 w₁ hwC; omega
    · have hu_eq : u₁ = u' := by
        rw [← hG.isAncestor_treeParent_of_isChild hw_ch,
          ← hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp
            (hpick u' hu'C)), hu'eq]
      subst hu_eq; exact hw₁_ne hu'eq.symm
  have he_cut : (u₁, w₁) ∈ cutsetEdges hG ρ Λ := (mem_cutsetEdges_iff hG).mpr
    ⟨(hmem u₁).mpr (Or.inr (Or.inl hu₁)), (hG.mem_childrenFinset_iff).mp hw₁, hw₁_notMem⟩
  have hnot_rep : ¬ IsTypeChangingSubtree hG ρ 0 Λ := fun hrep ↦ by
    have hpar := ((isTypeChangingSubtree_iff_cutset_parity hG ρ 0 Λ).mp hrep).2 (u₁, w₁) he_cut
    have := hd1 u₁ hu₁; simp only [Fin.val_zero] at hpar; omega
  exact ⟨Λ, hlit, hnot_rep, ⟨(u₁, w₁), he_cut, hd1 u₁ hu₁⟩,
    fun n hn ↦ hnot_rep ((lem_pushoutAlgorithm hG ρ 0 Λ).mpr ⟨n, hn⟩)⟩

end PushoutMethod

end Papers.arxiv_2304_03102

end
