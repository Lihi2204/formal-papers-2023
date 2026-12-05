module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.ThetaGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.FinCases

/-!
# Core Definitions for $i$-Graphs, $\alpha$-Graphs, and Theta Graphs

This module defines the token-sliding reconfiguration graphs $\mathscr{I}(G)$ (`iGraph`) and
$\mathscr{A}(G)$ (`alphaGraph`) of minimum independent dominating sets and maximum independent
sets of a finite simple graph $G$, realizability predicates `IsIGraph` and `IsAlphaGraph`,
private neighbourhoods, the named small target graphs ($\mathcal{H}$, $\kappa$, $\mathfrak{T}$),
and the complement-triangle bridge relating maximal cliques of $\overline{G}$ to $i(G)$-sets and
$\alpha(G)$-sets.

All declarations live in `namespace Papers.arxiv_2305_17814` and operate on canonical `Mathlib`
and `PaperLib` graph carriers (`SimpleGraph`, `SimpleGraph.IsIndepDominatingSet`,
`SimpleGraph.indepDominationNumber`, `SimpleGraph.thetaGraph`, `SimpleGraph.wheelGraph`,
`SimpleGraph.diamondGraph`).
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {V W U : Type*}

/-! ## Token-Sliding Adjacency, $i$-Graphs, and $\alpha$-Graphs -/

/-- Token-sliding adjacency between vertex subsets `X` and `Y` in `G`:
`Y` is obtained from `X` by sliding a single token along an edge `x ~ y` of `G`
from `x ∈ X` to `y ∉ X`. -/
def SlideAdj (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∃ x ∈ X, ∃ y, y ∉ X ∧ G.Adj x y ∧ ∀ z, z ∈ Y ↔ z = y ∨ (z ∈ X ∧ z ≠ x)

lemma slideAdj_def (G : SimpleGraph V) (X Y : Finset V) :
    SlideAdj G X Y =
      ∃ x ∈ X, ∃ y, y ∉ X ∧ G.Adj x y ∧ ∀ z, z ∈ Y ↔ z = y ∨ (z ∈ X ∧ z ≠ x) := by
  rfl

lemma slideAdj_iff {G : SimpleGraph V} {X Y : Finset V} :
    SlideAdj G X Y ↔
      ∃ x ∈ X, ∃ y, y ∉ X ∧ G.Adj x y ∧ ∀ z, z ∈ Y ↔ z = y ∨ (z ∈ X ∧ z ≠ x) := by
  rfl

lemma slideAdj_iff_insert_erase [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V} :
    SlideAdj G X Y ↔ ∃ x ∈ X, ∃ y, y ∉ X ∧ G.Adj x y ∧ Y = insert y (X.erase x) := by
  simp only [slideAdj_iff, Finset.ext_iff, Finset.mem_insert, Finset.mem_erase]
  constructor <;> rintro ⟨x, hx, y, hy, hadj, h⟩ <;> exact ⟨x, hx, y, hy, hadj, fun z ↦ by
    simpa [and_comm] using h z⟩

lemma SlideAdj.ne {G : SimpleGraph V} {X Y : Finset V} (h : SlideAdj G X Y) : X ≠ Y := by
  rcases h with ⟨x, _, y, hy, _, hY⟩
  intro heq
  exact hy (heq ▸ (hY y).mpr (Or.inl rfl))

lemma SlideAdj.symm {G : SimpleGraph V} {X Y : Finset V} (h : SlideAdj G X Y) :
    SlideAdj G Y X := by
  rcases h with ⟨x, hx, y, hy, hadj, hY⟩
  refine ⟨y, (hY y).mpr (Or.inl rfl), x, ?_, hadj.symm, ?_⟩
  · intro hxY
    rcases (hY x).mp hxY with hxy | ⟨_, hxx⟩
    · exact hadj.ne hxy
    · exact hxx rfl
  · intro z
    constructor
    · intro hzX
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨(hY z).mpr (Or.inr ⟨hzX, hzx⟩), fun hzy ↦ hy (hzy ▸ hzX)⟩
    · rintro (rfl | ⟨hzY, hzy⟩)
      · exact hx
      · rcases (hY z).mp hzY with hzy' | ⟨hzX, _⟩
        · exact (hzy hzy').elim
        · exact hzX

lemma SlideAdj.card_eq {G : SimpleGraph V} {X Y : Finset V} (h : SlideAdj G X Y) :
    Y.card = X.card := by
  classical
  rcases (slideAdj_iff_insert_erase.mp h) with ⟨x, hx, y, hy, _, rfl⟩
  rw [Finset.card_insert_of_notMem (fun hmem ↦ hy (Finset.mem_of_mem_erase hmem))]
  have hpos : 0 < X.card := Finset.card_pos.mpr ⟨x, hx⟩
  rw [Finset.card_erase_of_mem hx]
  omega

lemma SlideAdj.sdiff_eq [DecidableEq V] {X Y : Finset V}
    {x y : V} (hx : x ∈ X) (hy : y ∉ X) (hY : Y = insert y (X.erase x)) :
    X \ Y = {x} ∧ Y \ X = {y} := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  constructor
  · ext z
    simp only [Finset.mem_sdiff, hY, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hzX, hnot⟩
      by_contra hzx
      exact hnot (Or.inr ⟨hzx, hzX⟩)
    · rintro rfl
      exact ⟨hx, by simp [hxy]⟩
  · ext z
    simp only [Finset.mem_sdiff, hY, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hzX⟩, hznotX⟩
      · rfl
      · exact (hznotX hzX).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hy⟩

lemma SlideAdj.card_sdiff [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (h : SlideAdj G X Y) : (X \ Y).card = 1 ∧ (Y \ X).card = 1 := by
  rcases (slideAdj_iff_insert_erase.mp h) with ⟨x, hx, y, hy, _, hY⟩
  obtain ⟨h1, h2⟩ := SlideAdj.sdiff_eq hx hy hY
  simp [h1, h2]

lemma SlideAdj.unique_witness [DecidableEq V] {X Y : Finset V}
    {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ X) (hy₁ : y₁ ∉ X) (hY₁ : Y = insert y₁ (X.erase x₁))
    (hx₂ : x₂ ∈ X) (hy₂ : y₂ ∉ X) (hY₂ : Y = insert y₂ (X.erase x₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨hs1, ht1⟩ := SlideAdj.sdiff_eq hx₁ hy₁ hY₁
  obtain ⟨hs2, ht2⟩ := SlideAdj.sdiff_eq hx₂ hy₂ hY₂
  have hx : ({x₁} : Finset V) = {x₂} := hs1.symm.trans hs2
  have hy : ({y₁} : Finset V) = {y₂} := ht1.symm.trans ht2
  exact ⟨Finset.singleton_injective hx, Finset.singleton_injective hy⟩

lemma slideAdj_of_card_sdiff_one [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    {x y : V} (hx : X \ Y = {x}) (hy : Y \ X = {y}) (hadj : G.Adj x y) :
    SlideAdj G X Y := by
  rw [slideAdj_iff_insert_erase]
  have hxX : x ∈ X := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hyX : y ∉ X := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
  refine ⟨x, hxX, y, hyX, hadj, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hzX : z ∈ X
  · by_cases hzx : z = x
    · subst hzx
      have hxY : z ∉ Y := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self z)).2
      simp [hxY, hadj.ne]
    · have hzY : z ∈ Y := by
        by_contra hznotY
        have : z ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hzX, hznotY⟩
        rw [hx, Finset.mem_singleton] at this
        exact hzx this
      simp [hzX, hzx, hzY]
  · by_cases hzy : z = y
    · subst hzy
      have hyY : z ∈ Y := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self z)).1
      simp [hyY]
    · have hzY : z ∉ Y := by
        intro hzY
        have : z ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hzY, hzX⟩
        rw [hy, Finset.mem_singleton] at this
        exact hzy this
      simp [hzX, hzy, hzY]

lemma SlideAdj.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {X Y : Finset V} (h : SlideAdj G X Y) :
    SlideAdj H (X.map e.toEquiv.toEmbedding) (Y.map e.toEquiv.toEmbedding) := by
  rcases h with ⟨x, hx, y, hy, hadj, hY⟩
  refine ⟨e x, Finset.mem_map_of_mem _ hx, e y, ?_, e.map_rel_iff.mpr hadj, ?_⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨u, hu, heq⟩
    exact hy (e.injective heq ▸ hu)
  · intro w
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨z, hzY, rfl⟩
      rcases (hY z).mp hzY with rfl | ⟨hzX, hzx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨z, hzX, rfl⟩, fun h ↦ hzx (e.injective h)⟩
    · rintro (rfl | ⟨⟨z, hzX, rfl⟩, hw⟩)
      · exact ⟨y, (hY y).mpr (Or.inl rfl), rfl⟩
      · exact ⟨z, (hY z).mpr (Or.inr ⟨hzX, fun h ↦ hw (congrArg e h)⟩), rfl⟩

/-- The subtype of minimum independent dominating sets ($i(G)$-sets) of `G`. -/
abbrev ISet (G : SimpleGraph V) : Type _ :=
  {X : Finset V // G.IsIndepDominatingSet (X : Set V) ∧ X.card = G.indepDominationNumber}

/-- The $i$-graph $\mathscr{I}(G)$ of `G`: vertices are $i(G)$-sets and two $i(G)$-sets are
adjacent iff one is obtained from the other by sliding a single token along an edge of `G`. -/
def iGraph (G : SimpleGraph V) : SimpleGraph (ISet G) where
  Adj X Y := SlideAdj G X.1 Y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

lemma iGraph_def (G : SimpleGraph V) :
    (iGraph G).Adj = fun X Y ↦ SlideAdj G X.1 Y.1 := by
  rfl

@[simp]
lemma iGraph_adj {G : SimpleGraph V} {X Y : ISet G} :
    (iGraph G).Adj X Y ↔ SlideAdj G X.1 Y.1 := by
  rfl

/-- The subtype of maximum independent sets ($\alpha(G)$-sets) of `G`. -/
abbrev AlphaSet (G : SimpleGraph V) : Type _ :=
  {X : Finset V // G.IsNIndepSet G.indepNum X}

/-- The $\alpha$-graph $\mathscr{A}(G)$ of `G`: vertices are $\alpha(G)$-sets and two
$\alpha(G)$-sets are adjacent iff one is obtained from the other by sliding a single token along
an edge of `G`. -/
def alphaGraph (G : SimpleGraph V) : SimpleGraph (AlphaSet G) where
  Adj X Y := SlideAdj G X.1 Y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

lemma alphaGraph_def (G : SimpleGraph V) :
    (alphaGraph G).Adj = fun X Y ↦ SlideAdj G X.1 Y.1 := by
  rfl

@[simp]
lemma alphaGraph_adj {G : SimpleGraph V} {X Y : AlphaSet G} :
    (alphaGraph G).Adj X Y ↔ SlideAdj G X.1 Y.1 := by
  rfl

private lemma finset_map_iso_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X : Finset V) :
    (X.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = X := by
  ext v
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    rw [e.symm_apply_apply] at h
    exact h ▸ hu
  · intro hv
    exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩

private lemma exists_isNIndepSet_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {n : ℕ} (h : ∃ S : Finset V, G.IsNIndepSet n S) :
    ∃ T : Finset W, H.IsNIndepSet n T := by
  rcases h with ⟨S, hS⟩
  refine ⟨S.map e.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hS.card_eq]⟩
  intro a ha b hb hab
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv] at ha hb
  rcases ha with ⟨u, hu, rfl⟩
  rcases hb with ⟨v, hv, rfl⟩
  intro hadj
  exact hS.1 hu hv (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)

private lemma iso_indepNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  have hset : {n : ℕ | ∃ S : Finset V, G.IsNIndepSet n S} =
      {n : ℕ | ∃ T : Finset W, H.IsNIndepSet n T} := by
    ext n
    exact ⟨exists_isNIndepSet_of_iso e, exists_isNIndepSet_of_iso e.symm⟩
  simp only [SimpleGraph.indepNum]
  exact congrArg sSup hset

/-- An isomorphism of base graphs induces an isomorphism of $i$-graphs. -/
def iGraphIsoOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    iGraph G ≃g iGraph H where
  toFun X :=
    ⟨X.1.map e.toEquiv.toEmbedding,
      by
        have himg : ((X.1.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (X.1 : Set V) := by
          simp
        rw [himg, e.isIndepDominatingSet_image_iff]
        exact X.2.1,
      by rw [Finset.card_map, X.2.2, e.indepDominationNumber_eq]⟩
  invFun Y :=
    ⟨Y.1.map e.symm.toEquiv.toEmbedding,
      by
        have himg :
            ((Y.1.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) = e.symm '' (Y.1 : Set W) :=
          by simp
        rw [himg, e.symm.isIndepDominatingSet_image_iff]
        exact Y.2.1,
      by rw [Finset.card_map, Y.2.2, e.symm.indepDominationNumber_eq]⟩
  left_inv X := Subtype.ext (finset_map_iso_symm e X.1)
  right_inv Y := Subtype.ext (finset_map_iso_symm e.symm Y.1)
  map_rel_iff' {X Y} := by
    simp only [iGraph_adj, Equiv.coe_fn_mk]
    constructor
    · intro h
      have h' := h.map_iso e.symm
      rwa [finset_map_iso_symm, finset_map_iso_symm] at h'
    · intro h
      exact h.map_iso e

/-- An isomorphism of base graphs induces an isomorphism of $\alpha$-graphs. -/
def alphaGraphIsoOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    alphaGraph G ≃g alphaGraph H where
  toFun X :=
    ⟨X.1.map e.toEquiv.toEmbedding,
      by
        refine ⟨?_, by rw [Finset.card_map, X.2.card_eq, iso_indepNum_eq e]⟩
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
          RelIso.coe_fn_toEquiv] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        intro hadj
        exact X.2.1 hu hv (fun h ↦ hab (congrArg e h)) (e.map_rel_iff.mp hadj)⟩
  invFun Y :=
    ⟨Y.1.map e.symm.toEquiv.toEmbedding,
      by
        refine ⟨?_, by rw [Finset.card_map, Y.2.card_eq, iso_indepNum_eq e.symm]⟩
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
          RelIso.coe_fn_toEquiv] at ha hb
        rcases ha with ⟨u, hu, rfl⟩
        rcases hb with ⟨v, hv, rfl⟩
        intro hadj
        exact Y.2.1 hu hv (fun h ↦ hab (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)⟩
  left_inv X := Subtype.ext (finset_map_iso_symm e X.1)
  right_inv Y := Subtype.ext (finset_map_iso_symm e.symm Y.1)
  map_rel_iff' {X Y} := by
    simp only [alphaGraph_adj, Equiv.coe_fn_mk]
    constructor
    · intro h
      have h' := h.map_iso e.symm
      rwa [finset_map_iso_symm, finset_map_iso_symm] at h'
    · intro h
      exact h.map_iso e

/-- A graph `H` is an $i$-graph ($i$-graph realizable) if `H ≃g iGraph G` for some finite
seed graph `G`. -/
def IsIGraph (H : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (H ≃g iGraph G)

lemma isIGraph_def (H : SimpleGraph V) :
    IsIGraph H = ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (H ≃g iGraph G) := by
  rfl

lemma isIGraph_iff {H : SimpleGraph V} :
    IsIGraph H ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (H ≃g iGraph G) := by
  rfl

/-- A graph `H` is an $\alpha$-graph ($\alpha$-graph realizable) if `H ≃g alphaGraph G` for some
finite seed graph `G`. -/
def IsAlphaGraph (H : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (H ≃g alphaGraph G)

lemma isAlphaGraph_def (H : SimpleGraph V) :
    IsAlphaGraph H = ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (H ≃g alphaGraph G) := by
  rfl

lemma isAlphaGraph_iff {H : SimpleGraph V} :
    IsAlphaGraph H ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (H ≃g alphaGraph G) := by
  rfl

lemma isIGraph_of_iso {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂)
    (h : IsIGraph H₁) : IsIGraph H₂ := by
  rcases h with ⟨n, G, ⟨f⟩⟩
  exact ⟨n, G, ⟨e.symm.trans f⟩⟩

lemma Iso.isIGraph_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    IsIGraph H₁ ↔ IsIGraph H₂ :=
  ⟨isIGraph_of_iso e, isIGraph_of_iso e.symm⟩

lemma isAlphaGraph_of_iso {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂)
    (h : IsAlphaGraph H₁) : IsAlphaGraph H₂ := by
  rcases h with ⟨n, G, ⟨f⟩⟩
  exact ⟨n, G, ⟨e.symm.trans f⟩⟩

lemma Iso.isAlphaGraph_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    IsAlphaGraph H₁ ↔ IsAlphaGraph H₂ :=
  ⟨isAlphaGraph_of_iso e, isAlphaGraph_of_iso e.symm⟩

lemma isIGraph_of_finite_seed {H : SimpleGraph V} [Finite W] (G : SimpleGraph W)
    (e : H ≃g iGraph G) : IsIGraph H := by
  have : Fintype W := Fintype.ofFinite W
  let eqv := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) := G.comap eqv.symm
  have isoG : G ≃g G' := {
    toEquiv := eqv
    map_rel_iff' := by
      intro a b
      simp [G', SimpleGraph.comap_adj]
  }
  exact ⟨Fintype.card W, G', ⟨e.trans (iGraphIsoOfIso isoG)⟩⟩

lemma isAlphaGraph_of_finite_seed {H : SimpleGraph V} [Finite W] (G : SimpleGraph W)
    (e : H ≃g alphaGraph G) : IsAlphaGraph H := by
  have : Fintype W := Fintype.ofFinite W
  let eqv := Fintype.equivFin W
  let G' : SimpleGraph (Fin (Fintype.card W)) := G.comap eqv.symm
  have isoG : G ≃g G' := {
    toEquiv := eqv
    map_rel_iff' := by
      intro a b
      simp [G', SimpleGraph.comap_adj]
  }
  exact ⟨Fintype.card W, G', ⟨e.trans (alphaGraphIsoOfIso isoG)⟩⟩

/-- If `G` is well-covered (i.e. `i(G) = α(G)`), then `iGraph G ≃g alphaGraph G`. -/
def iGraphIsoAlphaGraphOfWellCovered [Finite V] {G : SimpleGraph V}
    (hwc : G.indepDominationNumber = G.indepNum) : iGraph G ≃g alphaGraph G where
  toFun X := ⟨X.1, ⟨X.2.1.isIndepSet, X.2.2.trans hwc⟩⟩
  invFun X := ⟨X.1, ⟨X.2.isIndepDominatingSet_of_indepNum, X.2.card_eq.trans hwc.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ## Private Neighbourhoods -/

/-- The private neighbourhood $\mathrm{pn}(v, S) = N[v] \setminus N[S \setminus \{v\}]$. -/
def privateNbr (G : SimpleGraph V) (v : V) (S : Set V) : Set V :=
  G.closedNeighborSet v \ G.setClosedNeighborSet (S \ {v})

lemma privateNbr_def (G : SimpleGraph V) (v : V) (S : Set V) :
    privateNbr G v S = G.closedNeighborSet v \ G.setClosedNeighborSet (S \ {v}) := by
  rfl

lemma mem_privateNbr {G : SimpleGraph V} {v u : V} {S : Set V} :
    u ∈ privateNbr G v S ↔
      (u = v ∨ G.Adj v u) ∧ ¬ ((u ∈ S ∧ u ≠ v) ∨ ∃ w ∈ S, w ≠ v ∧ G.Adj w u) := by
  simp [privateNbr, SimpleGraph.mem_closedNeighborSet, SimpleGraph.mem_setClosedNeighborSet]

/-- The external private neighbourhood $\mathrm{epn}(v, S) = \mathrm{pn}(v, S) \setminus \{v\}$. -/
def extPrivateNbr (G : SimpleGraph V) (v : V) (S : Set V) : Set V :=
  privateNbr G v S \ {v}

lemma extPrivateNbr_def (G : SimpleGraph V) (v : V) (S : Set V) :
    extPrivateNbr G v S = privateNbr G v S \ {v} := by
  rfl

lemma mem_extPrivateNbr {G : SimpleGraph V} {v u : V} {S : Set V} :
    u ∈ extPrivateNbr G v S ↔
      G.Adj v u ∧ u ∉ S ∧ ∀ w ∈ S, w ≠ v → ¬ G.Adj w u := by
  simp only [extPrivateNbr, Set.mem_sdiff, Set.mem_singleton_iff, mem_privateNbr]
  constructor
  · rintro ⟨⟨rfl | hadj, hnot⟩, hne⟩
    · exact (hne rfl).elim
    · refine ⟨hadj, fun huS ↦ hnot (Or.inl ⟨huS, hne⟩), fun w hwS hwv hwu ↦
        hnot (Or.inr ⟨w, hwS, hwv, hwu⟩)⟩
  · rintro ⟨hadj, huS, hno⟩
    refine ⟨⟨Or.inr hadj, ?_⟩, hadj.ne.symm⟩
    rintro (⟨hu, _⟩ | ⟨w, hwS, hwv, hwu⟩)
    · exact huS hu
    · exact hno w hwS hwv hwu

/-! ## Theta Graphs, Fans, and Named Small Graphs -/

/-- The 3-branch theta graph $\Theta\langle j, k, \ell\rangle$, defined on the canonical
`PaperLib` carrier `SimpleGraph.thetaGraph ![j, k, l]`. -/
abbrev theta3 (j k l : ℕ) :
    SimpleGraph (Fin 2 ⊕ Σ e : Fin 3, Fin ((![j, k, l] : Fin 3 → ℕ) e - 1)) :=
  SimpleGraph.thetaGraph ![j, k, l]

/-- The $k$-fan graph $K_1 \vee P_k$ on `Option (Fin k)`, with apex `none` adjacent to every
vertex of `pathGraph k`. -/
def fanGraph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (pathGraph k).Adj i j
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact (pathGraph k).loopless.irrefl i h⟩

lemma fanGraph_adj_none_none {k : ℕ} : ¬ (fanGraph k).Adj none none := by
  intro h; exact h

@[simp]
lemma fanGraph_adj_none_some {k : ℕ} (i : Fin k) : (fanGraph k).Adj none (some i) := by
  trivial

@[simp]
lemma fanGraph_adj_some_none {k : ℕ} (i : Fin k) : (fanGraph k).Adj (some i) none := by
  trivial

@[simp]
lemma fanGraph_adj_some_some {k : ℕ} (i j : Fin k) :
    (fanGraph k).Adj (some i) (some j) ↔ (pathGraph k).Adj i j := by
  rfl

instance instDecidableRelFanGraphAdj (k : ℕ) : DecidableRel (fanGraph k).Adj := by
  intro u v
  cases u with
  | none =>
    cases v with
    | none => exact isFalse fanGraph_adj_none_none
    | some j => exact isTrue (fanGraph_adj_none_some j)
  | some i =>
    cases v with
    | none => exact isTrue (fanGraph_adj_some_none i)
    | some j => exact decidable_of_iff ((pathGraph k).Adj i j) (fanGraph_adj_some_some i j).symm

/-- The house graph $\mathcal{H} \cong \Theta\langle 1, 2, 3\rangle$. -/
abbrev houseGraph := theta3 1 2 3

/-- The graph $\kappa \cong \Theta\langle 2, 2, 3\rangle$ ($K_{2,3}$ with one edge subdivided). -/
abbrev kappaGraph := theta3 2 2 3

/-- The 9-vertex non-theta non-$i$-graph $\mathfrak{T}$ of Figure 19 (`fig:c:nonThetnonI`).
Vertices: `0 = X`, `1 = A₁`, `2 = A₂`, `3 = B₁`, `4 = B₂`, `5 = Y`, `6 = D₁`, `7 = D₂`,
`8 = D₃`. -/
def nonThetaNonIGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 5), s(0, 3), s(3, 4), s(4, 5), s(1, 4),
     s(0, 6), s(6, 7), s(7, 8), s(8, 5)}

lemma nonThetaNonIGraph_adj_iff (u v : Fin 9) :
    nonThetaNonIGraph.Adj u v ↔
      u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 5) ∨
        s(u, v) = s(0, 3) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(1, 4) ∨
        s(u, v) = s(0, 6) ∨ s(u, v) = s(6, 7) ∨ s(u, v) = s(7, 8) ∨ s(u, v) = s(8, 5)) := by
  unfold nonThetaNonIGraph
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

instance instDecidableRelNonThetaNonIGraphAdj : DecidableRel nonThetaNonIGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (nonThetaNonIGraph_adj_iff u v).symm

/-! ## Complement-Triangle Bridge Engine -/

lemma isIndepSet_compl_iff_isClique (C : SimpleGraph V) (S : Set V) :
    Cᶜ.IsIndepSet S ↔ C.IsClique S := by
  simp only [SimpleGraph.isIndepSet_iff, SimpleGraph.isClique_iff, Set.Pairwise,
    SimpleGraph.compl_adj, not_and, not_not]
  constructor
  · intro h u hu v hv huv
    exact h hu hv huv huv
  · intro h u hu v hv huv _
    exact h hu hv huv

/-- A set `S` is an independent dominating set of `Cᶜ` iff it is a maximal clique of `C`. -/
lemma isIndepDominatingSet_compl_iff_maximal_isClique (C : SimpleGraph V) (S : Set V) :
    Cᶜ.IsIndepDominatingSet S ↔ Maximal C.IsClique S := by
  rw [SimpleGraph.isIndepDominatingSet_iff_maximal_isIndepSet]
  have h : Cᶜ.IsIndepSet = C.IsClique :=
    funext (fun T ↦ propext (isIndepSet_compl_iff_isClique C T))
  rw [h]

/-- Characterization of maximal cliques of `C`: `S` is a clique and every external vertex has a
non-neighbor in `S`. -/
lemma maximal_isClique_iff {C : SimpleGraph V} {S : Set V} :
    Maximal C.IsClique S ↔ C.IsClique S ∧ ∀ v, v ∉ S → ∃ u ∈ S, ¬ C.Adj v u := by
  constructor
  · intro h
    refine ⟨h.prop, fun v hv ↦ ?_⟩
    by_contra hall
    push Not at hall
    have hins : C.IsClique (insert v S) :=
      SimpleGraph.isClique_insert.mpr ⟨h.prop, fun u hu _ ↦ hall u hu⟩
    have hsub : insert v S ⊆ S := h.le_of_ge hins (Set.subset_insert v S)
    exact hv (hsub (Set.mem_insert v S))
  · rintro ⟨hcl, hmax⟩
    refine ⟨hcl, fun T hTcl hST v hvT ↦ ?_⟩
    by_contra hvS
    rcases hmax v hvS with ⟨u, huS, hnot⟩
    have hne : v ≠ u := fun h ↦ hvS (h ▸ huS)
    exact hnot (hTcl hvT (hST huS) hne)

/-- Two distinct maximal 3-cliques of `C` are slide-adjacent in `Cᶜ` iff they share 2 vertices. -/
lemma slideAdj_compl_iff_card_inter_eq_two [DecidableEq V] {C : SimpleGraph V}
    {S T : Finset V} (hS : Maximal C.IsClique (S : Set V)) (hT : C.IsClique (T : Set V))
    (hS3 : S.card = 3) (hT3 : T.card = 3) :
    SlideAdj Cᶜ S T ↔ (S ∩ T).card = 2 := by
  constructor
  · intro h
    rcases (slideAdj_iff_insert_erase.mp h) with ⟨x, hx, y, hy, _, rfl⟩
    have hinter : S ∩ insert y (S.erase x) = S.erase x := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, rfl | ⟨hzx, _⟩⟩
        · exact (hy hzS).elim
        · exact ⟨hzx, hzS⟩
      · rintro ⟨hzx, hzS⟩
        exact ⟨hzS, Or.inr ⟨hzx, hzS⟩⟩
    rw [hinter, Finset.card_erase_of_mem hx, hS3]
  · intro hinter
    have hsdiffS : (S \ T).card = 1 := by
      have := Finset.card_sdiff_add_card_inter S T
      omega
    have hsdiffT : (T \ S).card = 1 := by
      have := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at this
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiffS
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiffT
    have hxS : x ∈ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hyT : y ∈ T := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
    have hxy : x ≠ y := fun h ↦ hyS (h ▸ hxS)
    have hnotadj : ¬ C.Adj x y := by
      intro hadj
      obtain ⟨u, huS, hnu⟩ := (maximal_isClique_iff.mp hS).2 y hyS
      by_cases hux : u = x
      · subst hux; exact hnu hadj.symm
      · have huT : u ∈ T := by
          by_contra huT
          have : u ∈ S \ T := Finset.mem_sdiff.mpr ⟨huS, huT⟩
          rw [hx, Finset.mem_singleton] at this
          exact hux this
        exact hnu (hT hyT huT (fun h ↦ hyS (h ▸ huS)))
    exact slideAdj_of_card_sdiff_one hx hy ⟨hxy, hnotadj⟩

/-- Master complement-triangle isomorphism theorem: if `φ : U ↪ Finset W` lists all maximal
cliques of `C` of size `≤ 3` (all of which have size `3`), and `H.Adj u v ↔ (φ u ∩ φ v).card = 2`,
then `H ≃g iGraph Cᶜ`. -/
noncomputable def iGraphComplIsoOfMaxTriangles [Fintype W] [DecidableEq W] [Nonempty U]
    (C : SimpleGraph W) (H : SimpleGraph U) (φ : U ↪ Finset W)
    (hmax : ∀ u, Maximal C.IsClique (φ u : Set W))
    (hcard : ∀ u, (φ u).card = 3)
    (hcomplete : ∀ T : Finset W, Maximal C.IsClique (T : Set W) → T.card ≤ 3 →
      ∃ u, φ u = T)
    (hadj : ∀ u v, H.Adj u v ↔ (φ u ∩ φ v).card = 2) :
    H ≃g iGraph Cᶜ := by
  have hi : Cᶜ.indepDominationNumber = 3 := by
    apply le_antisymm
    · obtain ⟨u₀⟩ := ‹Nonempty U›
      calc Cᶜ.indepDominationNumber
          ≤ (φ u₀).card :=
            SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet
              ((isIndepDominatingSet_compl_iff_maximal_isClique C _).mpr (hmax u₀))
        _ = 3 := hcard u₀
    · rw [SimpleGraph.le_indepDominationNumber_iff]
      intro T hT
      by_contra hlt
      push Not at hlt
      have hTmax := (isIndepDominatingSet_compl_iff_maximal_isClique C _).mp hT
      obtain ⟨u, hu⟩ := hcomplete T hTmax (Nat.le_of_lt hlt)
      have h3 := hcard u
      rw [hu] at h3
      omega
  refine
    { toFun := fun u ↦
        ⟨φ u, (isIndepDominatingSet_compl_iff_maximal_isClique C _).mpr (hmax u),
          (hcard u).trans hi.symm⟩
      invFun := fun X ↦
        (hcomplete X.1 ((isIndepDominatingSet_compl_iff_maximal_isClique C _).mp X.2.1)
          (by rw [X.2.2, hi])).choose
      left_inv := fun u ↦ by
        apply φ.injective
        exact (hcomplete (φ u) (hmax u) (by rw [hcard u])).choose_spec
      right_inv := fun X ↦ by
        ext1
        exact (hcomplete X.1 ((isIndepDominatingSet_compl_iff_maximal_isClique C _).mp X.2.1)
          (by rw [X.2.2, hi])).choose_spec
      map_rel_iff' := fun {u v} ↦ by
        simp only [iGraph_adj, Equiv.coe_fn_mk]
        rw [hadj u v]
        exact slideAdj_compl_iff_card_inter_eq_two (hmax u) (hmax v).prop
          (hcard u) (hcard v) }

lemma indepNum_compl_eq_three_of_cliqueFree_four [Finite W] [Nonempty U]
    (C : SimpleGraph W) (φ : U ↪ Finset W)
    (hmax : ∀ u, Maximal C.IsClique (φ u : Set W))
    (hcard : ∀ u, (φ u).card = 3)
    (hk4 : C.CliqueFree 4) :
    Cᶜ.indepNum = 3 := by
  have : Fintype W := Fintype.ofFinite W
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, ∅, by simp⟩
    · rintro n ⟨T, hTind, rfl⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨S, hST, hS4⟩ := Finset.exists_subset_card_eq hlt
      have hTcl : C.IsClique (T : Set W) :=
        (isIndepSet_compl_iff_isClique C _).mp hTind
      exact hk4 S ⟨hTcl.subset (Finset.coe_subset.mpr hST), hS4⟩
  · obtain ⟨u₀⟩ := ‹Nonempty U›
    have hcl : Cᶜ.IsNIndepSet 3 (φ u₀) :=
      ⟨(isIndepSet_compl_iff_isClique C _).mpr (hmax u₀).prop, hcard u₀⟩
    apply le_csSup
    · refine ⟨Fintype.card W, ?_⟩
      rintro n ⟨T, _, rfl⟩
      exact Finset.card_le_univ T
    · exact ⟨φ u₀, hcl⟩

/-- When `C` is `K₄`-free, the same maximal-triangle bijection gives `H ≃g alphaGraph Cᶜ`. -/
noncomputable def alphaGraphComplIsoOfMaxTriangles [Fintype W] [DecidableEq W] [Nonempty U]
    (C : SimpleGraph W) (H : SimpleGraph U) (φ : U ↪ Finset W)
    (hmax : ∀ u, Maximal C.IsClique (φ u : Set W))
    (hcard : ∀ u, (φ u).card = 3)
    (hcomplete : ∀ T : Finset W, Maximal C.IsClique (T : Set W) → T.card ≤ 3 →
      ∃ u, φ u = T)
    (hadj : ∀ u v, H.Adj u v ↔ (φ u ∩ φ v).card = 2)
    (hk4 : C.CliqueFree 4) :
    H ≃g alphaGraph Cᶜ := by
  have hi : Cᶜ.indepDominationNumber = 3 := by
    apply le_antisymm
    · obtain ⟨u₀⟩ := ‹Nonempty U›
      calc Cᶜ.indepDominationNumber
          ≤ (φ u₀).card :=
            SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet
              ((isIndepDominatingSet_compl_iff_maximal_isClique C _).mpr (hmax u₀))
        _ = 3 := hcard u₀
    · rw [SimpleGraph.le_indepDominationNumber_iff]
      intro T hT
      by_contra hlt
      push Not at hlt
      have hTmax := (isIndepDominatingSet_compl_iff_maximal_isClique C _).mp hT
      obtain ⟨u, hu⟩ := hcomplete T hTmax (Nat.le_of_lt hlt)
      have h3 := hcard u
      rw [hu] at h3
      omega
  have ha : Cᶜ.indepNum = 3 := indepNum_compl_eq_three_of_cliqueFree_four C φ hmax hcard hk4
  exact (iGraphComplIsoOfMaxTriangles C H φ hmax hcard hcomplete hadj).trans
    (iGraphIsoAlphaGraphOfWellCovered (hi.trans ha.symm))

end

end Papers.arxiv_2305_17814
