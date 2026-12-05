module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza
   Gilani, "Generalized T-Edge Distance-Balanced Graphs", arXiv:2312.14863 (v1),
   https://arxiv.org/abs/2312.14863. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeDistanceBalanced

/-!
# Generalized $t$-Balanced Graph Predicates and Base Witnesses

This module defines the generalized $t$-distance-balanced and generalized $t$-edge
distance-balanced graph predicates of Zohreh Aliannejadi, Mehdi Alaeiyan, and Alireza Gilani,
*Generalized $t$-Edge Distance-Balanced Graphs* (`arXiv:2312.14863v1`), inside
`namespace Papers.arxiv_2312_14863` under standard Lean axioms, together with `t = 1`
reductions, hierarchy implications, graph-isomorphism invariance, and foundational complete
bipartite and cycle separation witnesses.

## Main declarations

* **Section 1 & Section 4 generalized `t`-balanced predicates**:
  `Papers.arxiv_2312_14863.IsGenDistBalanced`,
  `Papers.arxiv_2312_14863.IsGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.IsNicelyGenDistBalanced`,
  `Papers.arxiv_2312_14863.IsNicelyGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.IsCoorientedGenBalanced`,
  `Papers.arxiv_2312_14863.IsStronglyGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.IsStronglyRatioEdgeDistBalanced`.
* **Hierarchy and `t = 1` reductions**:
  `Papers.arxiv_2312_14863.isGenDistBalanced_one_iff`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_one_iff`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_one_iff`,
  `Papers.arxiv_2312_14863.isCoorientedGenBalanced_one_iff`,
  `Papers.arxiv_2312_14863.IsNicelyGenDistBalanced.isGenDistBalanced`,
  `Papers.arxiv_2312_14863.IsNicelyGenEdgeDistBalanced.isGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.IsCoorientedGenBalanced.isGenDistBalanced`,
  `Papers.arxiv_2312_14863.IsCoorientedGenBalanced.isGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.isStronglyRatioEdgeDistBalanced_one_of_isStronglyEdgeDistBalanced`.
* **Isomorphism invariance**:
  `Papers.arxiv_2312_14863.isGenDistBalanced_iff_of_iso`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_iff_of_iso`,
  `Papers.arxiv_2312_14863.isNicelyGenDistBalanced_iff_of_iso`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_iff_of_iso`,
  `Papers.arxiv_2312_14863.isCoorientedGenBalanced_iff_of_iso`,
  `Papers.arxiv_2312_14863.isStronglyGenEdgeDistBalanced_iff_of_iso`,
  `Papers.arxiv_2312_14863.isStronglyRatioEdgeDistBalanced_iff_of_iso`.
* **Complete bipartite and cycle witnesses**:
  `Papers.arxiv_2312_14863.ediam_completeBipartiteGraph_eq_two`,
  `Papers.arxiv_2312_14863.diam_completeBipartiteGraph_eq_two`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_completeBipartiteGraph`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_completeBipartite_fin_two_three`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_completeBipartite_fin_two_three`,
  `Papers.arxiv_2312_14863.not_isGenDistBalanced_completeBipartite_fin_two_three_two`,
  `Papers.arxiv_2312_14863.isGenDistBalanced_completeBipartite_fin_two_four`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_completeBipartite_fin_two_four_two`,
  `Papers.arxiv_2312_14863.not_isStronglyGenEdgeDistBalanced_completeBipartite_fin_two_three_two`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_cycleGraph_four_two`.

## Source correspondence

Corresponds to Section 1 (`template.tex:86`) and Section 4 (`template.tex:285, 326, 331`) of
`template.tex` (`arXiv:2312.14863v1`).

See `README.md#formalization-notes` for detailed notes on co-orientation in Section 3
(`IsCoorientedGenBalanced`) and shifted vs ratio shell conditions in Section 4
(`IsStronglyGenEdgeDistBalanced` vs `IsStronglyRatioEdgeDistBalanced`).
-/

public section

namespace Papers.arxiv_2312_14863

open SimpleGraph

/-! ### 1. Generalized `t`-balanced predicates -/

section Predicates

variable {V W : Type*}

/-- A simple graph `G` is *generalized `t`-distance-balanced* (`Gt-DB`) if for every edge `a ~ b`,
one of `G.closerVertexCard a b` and `G.closerVertexCard b a` equals `t` times the other. -/
def IsGenDistBalanced (G : SimpleGraph V) (t : ℕ) : Prop := ∀ ⦃a b : V⦄, G.Adj a b →
  G.closerVertexCard a b = t * G.closerVertexCard b a ∨
    G.closerVertexCard b a = t * G.closerVertexCard a b

/-- Definitional expansion of `IsGenDistBalanced`. -/
theorem isGenDistBalanced_def (G : SimpleGraph V) (t : ℕ) : IsGenDistBalanced G t ↔
    ∀ ⦃a b : V⦄, G.Adj a b → G.closerVertexCard a b = t * G.closerVertexCard b a ∨
      G.closerVertexCard b a = t * G.closerVertexCard a b := by rfl

/-- A simple graph `G` is *generalized `t`-edge distance-balanced* (`Gt-EDB`) if for every edge
`a ~ b`, one of `G.closerEdgeCard a b` and `G.closerEdgeCard b a` equals `t` times the other. -/
def IsGenEdgeDistBalanced (G : SimpleGraph V) (t : ℕ) : Prop := ∀ ⦃a b : V⦄, G.Adj a b →
  G.closerEdgeCard a b = t * G.closerEdgeCard b a ∨
    G.closerEdgeCard b a = t * G.closerEdgeCard a b

/-- Definitional expansion of `IsGenEdgeDistBalanced`. -/
theorem isGenEdgeDistBalanced_def (G : SimpleGraph V) (t : ℕ) : IsGenEdgeDistBalanced G t ↔
    ∀ ⦃a b : V⦄, G.Adj a b → G.closerEdgeCard a b = t * G.closerEdgeCard b a ∨
      G.closerEdgeCard b a = t * G.closerEdgeCard a b := by rfl

/-- A simple graph `G` is *nicely generalized `t`-distance-balanced* (`Gt-NDB`) if there exists
`0 < γ` such that for every edge `a ~ b`, `(G.closerVertexCard a b, G.closerVertexCard b a)` is
`(t * γ, γ)` or `(γ, t * γ)`. -/
def IsNicelyGenDistBalanced (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ γ : ℕ, 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
    (G.closerVertexCard a b = t * γ ∧ G.closerVertexCard b a = γ) ∨
      (G.closerVertexCard b a = t * γ ∧ G.closerVertexCard a b = γ)

/-- Definitional expansion of `IsNicelyGenDistBalanced`. -/
theorem isNicelyGenDistBalanced_def (G : SimpleGraph V) (t : ℕ) : IsNicelyGenDistBalanced G t ↔
    ∃ γ : ℕ, 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
      (G.closerVertexCard a b = t * γ ∧ G.closerVertexCard b a = γ) ∨
        (G.closerVertexCard b a = t * γ ∧ G.closerVertexCard a b = γ) := by rfl

/-- A simple graph `G` is *nicely generalized `t`-edge distance-balanced* (`Gt-NEDB`) if there
exists `0 < γ` such that for every edge `a ~ b`, `(G.closerEdgeCard a b, G.closerEdgeCard b a)` is
`(t * γ, γ)` or `(γ, t * γ)`. -/
def IsNicelyGenEdgeDistBalanced (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ γ : ℕ, 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
    (G.closerEdgeCard a b = t * γ ∧ G.closerEdgeCard b a = γ) ∨
      (G.closerEdgeCard b a = t * γ ∧ G.closerEdgeCard a b = γ)

/-- Definitional expansion of `IsNicelyGenEdgeDistBalanced`. -/
theorem isNicelyGenEdgeDistBalanced_def (G : SimpleGraph V) (t : ℕ) :
    IsNicelyGenEdgeDistBalanced G t ↔ ∃ γ : ℕ, 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
      (G.closerEdgeCard a b = t * γ ∧ G.closerEdgeCard b a = γ) ∨
        (G.closerEdgeCard b a = t * γ ∧ G.closerEdgeCard a b = γ) := by rfl

/-- A simple graph `G` is *co-oriented generalized `t`-balanced* if for every edge `a ~ b`,
both `G.closerVertexCard` and `G.closerEdgeCard` achieve the `t`-multiple in the same
orientation. -/
def IsCoorientedGenBalanced (G : SimpleGraph V) (t : ℕ) : Prop := ∀ ⦃a b : V⦄, G.Adj a b →
  (G.closerVertexCard a b = t * G.closerVertexCard b a ∧
    G.closerEdgeCard a b = t * G.closerEdgeCard b a) ∨
  (G.closerVertexCard b a = t * G.closerVertexCard a b ∧
    G.closerEdgeCard b a = t * G.closerEdgeCard a b)

/-- Definitional expansion of `IsCoorientedGenBalanced`. -/
theorem isCoorientedGenBalanced_def (G : SimpleGraph V) (t : ℕ) : IsCoorientedGenBalanced G t ↔
    ∀ ⦃a b : V⦄, G.Adj a b →
      (G.closerVertexCard a b = t * G.closerVertexCard b a ∧
        G.closerEdgeCard a b = t * G.closerEdgeCard b a) ∨
      (G.closerVertexCard b a = t * G.closerVertexCard a b ∧
        G.closerEdgeCard b a = t * G.closerEdgeCard a b) := by rfl

/-- Orientation-symmetric strongly generalized `t`-edge distance-balanced condition (`Gt-SEDB`)
over `1 ≤ i ≤ G.diam - 1` with the `+(t - 1)` shell offset. -/
def IsStronglyGenEdgeDistBalanced (G : SimpleGraph V) (t : ℕ) : Prop := ∀ ⦃a b : V⦄, G.Adj a b →
  (∀ i ∈ Set.Icc 1 (G.diam - 1),
    G.edgeDistShellCard a b (i - 1) i = t * G.edgeDistShellCard a b i (i - 1) + (t - 1)) ∨
  (∀ i ∈ Set.Icc 1 (G.diam - 1),
    G.edgeDistShellCard a b i (i - 1) = t * G.edgeDistShellCard a b (i - 1) i + (t - 1))

/-- Definitional expansion of `IsStronglyGenEdgeDistBalanced`. -/
theorem isStronglyGenEdgeDistBalanced_def (G : SimpleGraph V) (t : ℕ) :
    IsStronglyGenEdgeDistBalanced G t ↔ ∀ ⦃a b : V⦄, G.Adj a b →
      (∀ i ∈ Set.Icc 1 (G.diam - 1),
        G.edgeDistShellCard a b (i - 1) i = t * G.edgeDistShellCard a b i (i - 1) + (t - 1)) ∨
      (∀ i ∈ Set.Icc 1 (G.diam - 1),
        G.edgeDistShellCard a b i (i - 1) =
          t * G.edgeDistShellCard a b (i - 1) i + (t - 1)) := by rfl

/-- Full-range (`1 ≤ i ≤ G.diam`) orientation-symmetric ratio form of strongly generalized
`t`-edge distance-balancedness without the `+(t - 1)` offset. -/
def IsStronglyRatioEdgeDistBalanced (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj a b →
    (∀ i ∈ Set.Icc 1 G.diam,
      G.edgeDistShellCard a b (i - 1) i = t * G.edgeDistShellCard a b i (i - 1)) ∨
    (∀ i ∈ Set.Icc 1 G.diam,
      G.edgeDistShellCard a b i (i - 1) = t * G.edgeDistShellCard a b (i - 1) i)

/-- Definitional expansion of `IsStronglyRatioEdgeDistBalanced`. -/
theorem isStronglyRatioEdgeDistBalanced_def (G : SimpleGraph V) (t : ℕ) :
    IsStronglyRatioEdgeDistBalanced G t ↔ ∀ ⦃a b : V⦄, G.Adj a b →
      (∀ i ∈ Set.Icc 1 G.diam,
        G.edgeDistShellCard a b (i - 1) i = t * G.edgeDistShellCard a b i (i - 1)) ∨
      (∀ i ∈ Set.Icc 1 G.diam,
        G.edgeDistShellCard a b i (i - 1) = t * G.edgeDistShellCard a b (i - 1) i) := by rfl

@[simp] theorem isGenDistBalanced_one_iff (G : SimpleGraph V) :
    IsGenDistBalanced G 1 ↔ G.IsDistBalanced := by
  simp [IsGenDistBalanced, isDistBalanced_def, eq_comm]

@[simp] theorem isGenEdgeDistBalanced_one_iff (G : SimpleGraph V) :
    IsGenEdgeDistBalanced G 1 ↔ G.IsEdgeDistBalanced := by
  simp [IsGenEdgeDistBalanced, isEdgeDistBalanced_def, eq_comm]

@[simp] theorem isNicelyGenEdgeDistBalanced_one_iff (G : SimpleGraph V) :
    IsNicelyGenEdgeDistBalanced G 1 ↔ G.IsNicelyEdgeDistBalanced := by
  simp [IsNicelyGenEdgeDistBalanced, isNicelyEdgeDistBalanced_def, and_comm]

@[simp] theorem isCoorientedGenBalanced_one_iff (G : SimpleGraph V) :
    IsCoorientedGenBalanced G 1 ↔ G.IsDistBalanced ∧ G.IsEdgeDistBalanced := by
  rw [isDistBalanced_def, isEdgeDistBalanced_def]
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩, fun ⟨h1, h2⟩ a b hab ↦ ?_⟩
  · rcases h hab with ⟨hv, _⟩ | ⟨hv, _⟩
    · simpa using hv
    · simpa using hv.symm
  · rcases h hab with ⟨_, he⟩ | ⟨_, he⟩
    · simpa using he
    · simpa using he.symm
  · exact Or.inl ⟨by simpa using h1 hab, by simpa using h2 hab⟩

/-- Every nicely generalized `t`-distance-balanced graph is generalized `t`-distance-balanced. -/
theorem IsNicelyGenDistBalanced.isGenDistBalanced {G : SimpleGraph V} {t : ℕ}
    (h : IsNicelyGenDistBalanced G t) : IsGenDistBalanced G t := by
  obtain ⟨_, _, hγ⟩ := h; intro _ _ hab
  rcases hγ hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl (by rw [ha, hb])
  · exact Or.inr (by rw [ha, hb])

/-- Every nicely generalized `t`-edge distance-balanced graph is generalized `t`-edge
distance-balanced. -/
theorem IsNicelyGenEdgeDistBalanced.isGenEdgeDistBalanced {G : SimpleGraph V} {t : ℕ}
    (h : IsNicelyGenEdgeDistBalanced G t) : IsGenEdgeDistBalanced G t := by
  obtain ⟨_, _, hγ⟩ := h; intro _ _ hab
  rcases hγ hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl (by rw [ha, hb])
  · exact Or.inr (by rw [ha, hb])

/-- Every co-oriented generalized `t`-balanced graph is generalized `t`-distance-balanced. -/
theorem IsCoorientedGenBalanced.isGenDistBalanced {G : SimpleGraph V} {t : ℕ}
    (h : IsCoorientedGenBalanced G t) : IsGenDistBalanced G t := fun _ _ hab ↦
  (h hab).elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)

/-- Every co-oriented generalized `t`-balanced graph is generalized `t`-edge
distance-balanced. -/
theorem IsCoorientedGenBalanced.isGenEdgeDistBalanced {G : SimpleGraph V} {t : ℕ}
    (h : IsCoorientedGenBalanced G t) : IsGenEdgeDistBalanced G t := fun _ _ hab ↦
  (h hab).elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.2)

/-- Every strongly edge distance-balanced graph satisfies the `t = 1` ratio shell condition. -/
theorem isStronglyRatioEdgeDistBalanced_one_of_isStronglyEdgeDistBalanced {G : SimpleGraph V}
    (h : G.IsStronglyEdgeDistBalanced) : IsStronglyRatioEdgeDistBalanced G 1 := fun a b hadj ↦
  Or.inl fun i hi ↦ by simpa using isStronglyEdgeDistBalanced_def G |>.mp h hadj i hi.1

private lemma iso_forall_adj_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {P : V → V → Prop} {Q : W → W → Prop} (hPQ : ∀ a b, Q (f a) (f b) ↔ P a b) :
    (∀ ⦃x y : W⦄, H.Adj x y → Q x y) ↔ ∀ ⦃a b : V⦄, G.Adj a b → P a b :=
  ⟨fun h a b hab ↦ (hPQ a b).mp (h (f.map_rel_iff.mpr hab)), fun h x y hxy ↦ by
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, hPQ]; exact h (f.symm.map_rel_iff.mpr hxy)⟩

private lemma iso_diam_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.diam = G.diam := by
  have hed : H.ediam = G.ediam := by
    simp only [ediam, eccent]
    rw [← f.surjective.iSup_comp]
    exact iSup_congr fun u ↦ (f.surjective.iSup_comp _).symm.trans
      (iSup_congr fun v ↦ f.edist_eq u v)
  rw [diam, diam, hed]

/-- Graph isomorphisms preserve `IsGenDistBalanced`. -/
theorem isGenDistBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (t : ℕ) : IsGenDistBalanced H t ↔ IsGenDistBalanced G t :=
  iso_forall_adj_iff f fun a b ↦ by simp [f.closerVertexCard_eq]

/-- Graph isomorphisms preserve `IsGenEdgeDistBalanced`. -/
theorem isGenEdgeDistBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (t : ℕ) : IsGenEdgeDistBalanced H t ↔ IsGenEdgeDistBalanced G t :=
  iso_forall_adj_iff f fun a b ↦ by simp [f.closerEdgeCard_eq]

/-- Graph isomorphisms preserve `IsNicelyGenDistBalanced`. -/
theorem isNicelyGenDistBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (t : ℕ) : IsNicelyGenDistBalanced H t ↔ IsNicelyGenDistBalanced G t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    iso_forall_adj_iff f fun a b ↦ by simp [f.closerVertexCard_eq]

/-- Graph isomorphisms preserve `IsNicelyGenEdgeDistBalanced`. -/
theorem isNicelyGenEdgeDistBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (t : ℕ) :
    IsNicelyGenEdgeDistBalanced H t ↔ IsNicelyGenEdgeDistBalanced G t :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    iso_forall_adj_iff f fun a b ↦ by simp [f.closerEdgeCard_eq]

/-- Graph isomorphisms preserve `IsCoorientedGenBalanced`. -/
theorem isCoorientedGenBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (t : ℕ) : IsCoorientedGenBalanced H t ↔ IsCoorientedGenBalanced G t :=
  iso_forall_adj_iff f fun a b ↦ by simp [f.closerVertexCard_eq, f.closerEdgeCard_eq]

/-- Graph isomorphisms preserve `IsStronglyGenEdgeDistBalanced`. -/
theorem isStronglyGenEdgeDistBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (t : ℕ) :
    IsStronglyGenEdgeDistBalanced H t ↔ IsStronglyGenEdgeDistBalanced G t :=
  iso_forall_adj_iff f fun a b ↦ by simp [iso_diam_eq f, f.edgeDistShellCard_eq]

/-- Graph isomorphisms preserve `IsStronglyRatioEdgeDistBalanced`. -/
theorem isStronglyRatioEdgeDistBalanced_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (t : ℕ) :
    IsStronglyRatioEdgeDistBalanced H t ↔ IsStronglyRatioEdgeDistBalanced G t :=
  iso_forall_adj_iff f fun a b ↦ by simp [iso_diam_eq f, f.edgeDistShellCard_eq]

end Predicates

/-! ### 2. Base complete bipartite and cycle witnesses -/

section BaseWitnesses

variable {α β : Type*}

/-- `K_{α, β}` with nonempty parts and at least one nontrivial part has extended diameter `2`. -/
theorem ediam_completeBipartiteGraph_eq_two [Nonempty α] [Nonempty β]
    (h : Nontrivial α ∨ Nontrivial β) : (completeBipartiteGraph α β).ediam = 2 := by
  refine le_antisymm (ediam_le_iff.mpr fun x y ↦ ?_) ?_
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
      · obtain ⟨b⟩ := ‹Nonempty β›
        exact (edist_eq_two_iff.mpr ⟨hne, by simp,
          ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩).le
      · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by decide)
      · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by decide)
      · obtain ⟨a⟩ := ‹Nonempty α›
        exact (edist_eq_two_iff.mpr ⟨hne, by simp,
          ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩).le
  · rcases h with _ | _
    · obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne α
      obtain ⟨b⟩ := ‹Nonempty β›
      calc (2 : ℕ∞) = (completeBipartiteGraph α β).edist (.inl a₁) (.inl a₂) :=
            (edist_eq_two_iff.mpr ⟨Sum.inl_injective.ne hne, by simp,
              ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩).symm
        _ ≤ (completeBipartiteGraph α β).ediam := edist_le_ediam
    · obtain ⟨b₁, b₂, hne⟩ := exists_pair_ne β
      obtain ⟨a⟩ := ‹Nonempty α›
      calc (2 : ℕ∞) = (completeBipartiteGraph α β).edist (.inr b₁) (.inr b₂) :=
            (edist_eq_two_iff.mpr ⟨Sum.inr_injective.ne hne, by simp,
              ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩).symm
        _ ≤ (completeBipartiteGraph α β).ediam := edist_le_ediam

/-- `K_{α, β}` with nonempty parts and at least one nontrivial part has diameter `2`. -/
theorem diam_completeBipartiteGraph_eq_two [Nonempty α] [Nonempty β]
    (h : Nontrivial α ∨ Nontrivial β) : (completeBipartiteGraph α β).diam = 2 := by
  rw [diam, ediam_completeBipartiteGraph_eq_two h]; rfl

/-- When `1 < Nat.card α` and `Nat.card β - 1 = t * (Nat.card α - 1)`,
`completeBipartiteGraph α β` is nicely generalized `t`-edge distance-balanced. -/
theorem isNicelyGenEdgeDistBalanced_completeBipartiteGraph [Finite α] [Finite β] {t : ℕ}
    (ha : 1 < Nat.card α) (hrel : Nat.card β - 1 = t * (Nat.card α - 1)) :
    IsNicelyGenEdgeDistBalanced (completeBipartiteGraph α β) t := by
  refine ⟨Nat.card α - 1, Nat.sub_pos_of_lt ha, fun u v huv ↦ ?_⟩
  rcases u with i | j <;> rcases v with i' | j'
  · simp at huv
  · exact Or.inl ⟨by rw [closerEdgeCard_completeBipartiteGraph_inl_inr, hrel],
      by rw [closerEdgeCard_completeBipartiteGraph_inr_inl]⟩
  · exact Or.inr ⟨by rw [closerEdgeCard_completeBipartiteGraph_inl_inr, hrel],
      by rw [closerEdgeCard_completeBipartiteGraph_inr_inl]⟩
  · simp at huv

/-- `completeBipartiteGraph (Fin 2) (Fin 3)` is nicely generalized `2`-edge distance-balanced
with balance parameter `γ = 1`. -/
theorem isNicelyGenEdgeDistBalanced_completeBipartite_fin_two_three :
    IsNicelyGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 :=
  isNicelyGenEdgeDistBalanced_completeBipartiteGraph
    (α := Fin 2) (β := Fin 3) (by simp) (by simp)

/-- `completeBipartiteGraph (Fin 2) (Fin 3)` is generalized `2`-edge distance-balanced. -/
theorem isGenEdgeDistBalanced_completeBipartite_fin_two_three :
    IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 :=
  isNicelyGenEdgeDistBalanced_completeBipartite_fin_two_three.isGenEdgeDistBalanced

/-- Separation witness: `completeBipartiteGraph (Fin 2) (Fin 3)` is generalized `2`-edge
distance-balanced but not generalized `2`-distance-balanced (`3` vs `2` closer vertices). -/
theorem not_isGenDistBalanced_completeBipartite_fin_two_three_two :
    ¬ IsGenDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 := by
  intro h
  rcases h (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr 0)) with
    h1 | h1 <;>
    simp [closerVertexCard_completeBipartiteGraph_inl_inr,
      closerVertexCard_completeBipartiteGraph_inr_inl] at h1

/-- Positive vertex witness: `completeBipartiteGraph (Fin 2) (Fin 4)` is generalized
`2`-distance-balanced (`4 = 2 * 2`). -/
theorem isGenDistBalanced_completeBipartite_fin_two_four :
    IsGenDistBalanced (completeBipartiteGraph (Fin 2) (Fin 4)) 2 := by
  rintro (i | j) (i' | j') huv
  · simp at huv
  · exact Or.inl (by simp [closerVertexCard_completeBipartiteGraph_inl_inr,
      closerVertexCard_completeBipartiteGraph_inr_inl])
  · exact Or.inr (by simp [closerVertexCard_completeBipartiteGraph_inl_inr,
      closerVertexCard_completeBipartiteGraph_inr_inl])
  · simp at huv

/-- Separation witness: `completeBipartiteGraph (Fin 2) (Fin 4)` is generalized `2`-distance-
balanced but not generalized `2`-edge distance-balanced (`3` vs `1` closer edges). -/
theorem not_isGenEdgeDistBalanced_completeBipartite_fin_two_four_two :
    ¬ IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 4)) 2 := by
  intro h
  rcases h (by simp : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (.inl 0) (.inr 0)) with
    h1 | h1 <;>
    simp [closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl] at h1

/-- Separation witness: `completeBipartiteGraph (Fin 2) (Fin 3)` does not satisfy the `+(t - 1)`
shifted shell form `IsStronglyGenEdgeDistBalanced _ 2`. -/
theorem not_isStronglyGenEdgeDistBalanced_completeBipartite_fin_two_three_two :
    ¬ IsStronglyGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 := by
  intro h
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  have hconn : K.Connected :=
    connected_iff_ediam_ne_top.mpr
      (by rw [ediam_completeBipartiteGraph_eq_two (Or.inl inferInstance)]; simp)
  have hdiam : K.diam = 2 := diam_completeBipartiteGraph_eq_two (Or.inl inferInstance)
  have he_le1 : ∀ v : Fin 2 ⊕ Fin 3, ∀ e : K.edgeSet, K.edgeEDist v e.1 ≤ 1 := fun v e ↦ by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u w =>
      rw [mem_edgeSet] at hs
      change K.edgeEDist v s(u, w) ≤ 1
      rcases v with i | j <;> rcases u with i' | j' <;> rcases w with i'' | j''
      · simp [K] at hs
      · exact (min_le_right _ _).trans (edist_eq_one_iff_adj.mpr (by simp [K])).le
      · exact (min_le_left _ _).trans (edist_eq_one_iff_adj.mpr (by simp [K])).le
      · simp [K] at hs
      · simp [K] at hs
      · exact (min_le_left _ _).trans (edist_eq_one_iff_adj.mpr (by simp [K])).le
      · exact (min_le_right _ _).trans (edist_eq_one_iff_adj.mpr (by simp [K])).le
      · simp [K] at hs
  have hshell2 : ∀ a b : Fin 2 ⊕ Fin 3, K.edgeDistShellCard a b 1 2 = 0 := fun a b ↦ by
    have hempty : K.edgeDistShell a b 1 2 = ∅ := by
      ext e; simp only [mem_edgeDistShell, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hb; have := he_le1 b e; rw [hb] at this; exact absurd this (by decide)
    simp [edgeDistShellCard_def, hempty]
  have hadj : K.Adj (.inl 0) (.inr 0) := by simp [K]
  have hc01 : K.edgeDistShellCard (.inl 0) (.inr 0) 0 1 = 2 := by
    have hsum := closerEdgeCard_eq_sum_edgeDistShell hconn hadj
    rw [hdiam, show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
      hshell2, add_zero] at hsum
    simpa [K, closerEdgeCard_completeBipartiteGraph_inl_inr] using hsum.symm
  have hc10 : K.edgeDistShellCard (.inl 0) (.inr 0) 1 0 = 1 := by
    have hsum := closerEdgeCard_eq_sum_edgeDistShell hconn hadj.symm
    rw [hdiam, show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
      hshell2, add_zero, edgeDistShellCard_swap] at hsum
    simpa [K, closerEdgeCard_completeBipartiteGraph_inr_inl] using hsum.symm
  have h1mem : (1 : ℕ) ∈ Set.Icc 1 (K.diam - 1) := by rw [hdiam]; simp
  rcases h hadj with hleft | hright
  · have := hleft 1 h1mem; rw [hc01, hc10] at this; omega
  · have := hright 1 h1mem; rw [hc01, hc10] at this; omega

/-- Negative witness: `cycleGraph 4` is not generalized `2`-edge distance-balanced (each edge has
equal positive closer-edge counts on both sides). -/
theorem not_isGenEdgeDistBalanced_cycleGraph_four_two :
    ¬ IsGenEdgeDistBalanced (cycleGraph 4) 2 := by
  intro h
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  have heq := (isEdgeDistBalanced_def (cycleGraph 4)).mp isEdgeDistBalanced_cycleGraph_four hadj
  have hpos : 1 ≤ (cycleGraph 4).closerEdgeCard 0 1 := by
    rw [closerEdgeCard_def]
    refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨s(3, 0), by decide⟩, ?_⟩
    rw [mem_closerEdgeSet]
    have h0 : (cycleGraph 4).edgeEDist 0 s(3, 0) = 0 :=
      (edgeEDist_eq_zero_iff (cycleGraph 4)).mpr (by decide)
    have h1 : 0 < (cycleGraph 4).edgeEDist 1 s(3, 0) :=
      pos_iff_ne_zero.mpr fun hz ↦
        absurd ((edgeEDist_eq_zero_iff (cycleGraph 4)).mp hz) (by decide)
    exact h0.symm ▸ h1
  rcases h hadj with hL | hR <;> omega

end BaseWitnesses

end Papers.arxiv_2312_14863
