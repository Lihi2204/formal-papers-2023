module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.Defs

/-!
# Polynomial-Time Recognition of Perfect Transfer Networks

Formalization of the PTN recognition algorithm (`findLabeling`) and its correctness and
complexity analysis from Section *Algorithmic Problems — Recognizing perfect transfer networks*
of Alitzel López Sánchez and Manuel Lafond, *Predicting Horizontal Gene Transfers with Perfect
Transfer Networks* (`arXiv:2312.02962v1`).

## Main declarations

- `Papers.arxiv_2312_02962.not_mem_of_ancestor_of_not_mem`: ancestor closure of `V̄_c(l)` in
  `𝒯_G`.
- `Papers.arxiv_2312_02962.forbiddenVerts`, `Papers.arxiv_2312_02962.forbiddenFinset`:
  forbidden vertex set `F_c(G, σ)`.
- `Papers.arxiv_2312_02962.isPTN_iff_exists_origin_in_minus_forbidden`: PTN characterization via
  reachability in `G - F_c`.
- `Papers.arxiv_2312_02962.findLabeling`, `Papers.arxiv_2312_02962.findLabeling_spec`,
  `Papers.arxiv_2312_02962.findLabeling_isSome_iff`,
  recognition algorithm and soundness/completeness (`\label{alg:explain}`;
  executable step-counted implementation in `Papers.arxiv_2312_02962.RecognitionExec`).

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section *Algorithmic
  Problems — Recognizing perfect transfer networks*):
  - `\label{lem:Fzero}`: `not_mem_of_ancestor_of_not_mem`.
  - Forbidden set `F_c(G, σ)`: `forbiddenVerts`, `forbiddenFinset`,
    `forbiddenVerts_subset_compl_charVerts`, `not_mem_forbiddenVerts_of_support_adj`,
    `leaf_mem_forbiddenVerts_iff`.
  - `\label{lem:g-fc}`: `isPTN_iff_exists_origin_in_minus_forbidden`.
  - `\label{alg:explain}` & `\label{thm:display}`: `findLabeling`, `findLabeling_spec`,
    `findLabeling_isSome_iff`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section AncestorClosureAndForbiddenSet

variable {V C : Type*} [Fintype V]

/-- Lemma 3: if a `C`-labeling `l` explains `leafChars` on a tree-based
network `G`, `u ∈ V̄_c(l)`, and `v` is an ancestor of `u` in the support tree `𝒯_G`, then
`v ∈ V̄_c(l)` as well. -/
theorem not_mem_of_ancestor_of_not_mem {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {l : CharLabeling V C} (hl : Explains G leafChars l) {c : C} {u v : V}
    (hu : c ∉ l u) (hvu : ReflTransGen G.support.Adj v u) : c ∉ l v :=
  fun hv ↦ hu (hl.2.1.subset_of_reflTransGen hvu hv)

/-- The set `F_c(G, σ) = {v ∈ V(G) : ∃ w ∈ L(𝒯_G(v)), c ∉ σ(w)}` of vertices forced to lack
character `c` in any valid explanation. -/
def forbiddenVerts (G : TreeBasedNetwork V) (leafChars : V → Finset C) (c : C) : Set V :=
  {v : V | ∃ w ∈ networkLeaves G.digraph, ReflTransGen G.support.Adj v w ∧ c ∉ leafChars w}

/-- Definitional unfolding of `forbiddenVerts`. -/
lemma forbiddenVerts_def (G : TreeBasedNetwork V) (leafChars : V → Finset C) (c : C) :
    forbiddenVerts G leafChars c =
      {v : V | ∃ w ∈ networkLeaves G.digraph,
        ReflTransGen G.support.Adj v w ∧ c ∉ leafChars w} := rfl

/-- Membership characterization for `forbiddenVerts`. -/
@[simp, grind =]
theorem mem_forbiddenVerts_iff {G : TreeBasedNetwork V} {leafChars : V → Finset C} {c : C}
    {v : V} :
    v ∈ forbiddenVerts G leafChars c ↔
      ∃ w ∈ networkLeaves G.digraph, ReflTransGen G.support.Adj v w ∧ c ∉ leafChars w := .rfl

/-- Finite set representation of `F_c(G, σ)`. -/
noncomputable def forbiddenFinset (G : TreeBasedNetwork V) (leafChars : V → Finset C) (c : C) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ forbiddenVerts G leafChars c

/-- Membership characterization for `forbiddenFinset`. -/
@[simp, grind =]
theorem mem_forbiddenFinset_iff {G : TreeBasedNetwork V} {leafChars : V → Finset C} {c : C}
    {v : V} :
    v ∈ forbiddenFinset G leafChars c ↔ v ∈ forbiddenVerts G leafChars c := by
  classical simp [forbiddenFinset]

/-- Coercion of `forbiddenFinset` to `Set V` equals `forbiddenVerts`. -/
@[simp]
theorem coe_forbiddenFinset (G : TreeBasedNetwork V) (leafChars : V → Finset C) (c : C) :
    (forbiddenFinset G leafChars c : Set V) = forbiddenVerts G leafChars c := by
  ext v; simp

/-- Every vertex in `F_c(G, σ)` must belong to `V̄_c(l)` under any explaining labeling `l`. -/
theorem forbiddenVerts_subset_compl_charVerts {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {l : CharLabeling V C} (hl : Explains G leafChars l) (c : C) :
    forbiddenVerts G leafChars c ⊆ charComplVerts l c := by
  rintro v ⟨w, hw_leaf, hvw, hc_not⟩
  have hlw : c ∉ l w := by rwa [hl.1 w hw_leaf]
  exact not_mem_of_ancestor_of_not_mem hl hlw hvw

/-- If `v ∈ F_c(G, σ)` and `(u, v)` is a support edge, then `u ∈ F_c(G, σ)`. -/
theorem mem_forbiddenVerts_of_support_adj {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {c : C} {u v : V} (huv : G.support.Adj u v) (hv : v ∈ forbiddenVerts G leafChars c) :
    u ∈ forbiddenVerts G leafChars c := by
  obtain ⟨w, hw_leaf, hvw, hc_not⟩ := hv
  exact ⟨w, hw_leaf, ReflTransGen.head huv hvw, hc_not⟩

/-- Complement of `F_c(G, σ)` is downward closed along support edges: if `u ∉ F_c(G, σ)` and
`(u, v) ∈ E_S`, then `v ∉ F_c(G, σ)`. -/
theorem not_mem_forbiddenVerts_of_support_adj {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {c : C} {u v : V} (hu : u ∉ forbiddenVerts G leafChars c) (huv : G.support.Adj u v) :
    v ∉ forbiddenVerts G leafChars c :=
  fun hv ↦ hu (mem_forbiddenVerts_of_support_adj huv hv)

/-- For a leaf `w ∈ L(G)`, `w ∈ F_c(G, σ)` holds if and only if `c ∉ leafChars w`. -/
theorem leaf_mem_forbiddenVerts_iff {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {c : C} {w : V} (hw : w ∈ networkLeaves G.digraph) :
    w ∈ forbiddenVerts G leafChars c ↔ c ∉ leafChars w := by
  refine ⟨?_, fun hc ↦ ⟨w, hw, ReflTransGen.refl, hc⟩⟩
  rintro ⟨u, _, hwu, hc⟩
  have hw_supp : w ∈ networkLeaves G.support := G.leaves_eq ▸ hw
  have heq : w = u := by
    by_cases hcard : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      exact Subsingleton.elim w u
    · rw [mem_networkLeaves_iff_of_card_ne_one hcard] at hw_supp
      have hsink : G.support.IsSink w := Digraph.isSink_iff_outDegree_eq_zero.mpr hw_supp.2
      rcases reflTransGen_iff_eq_or_transGen.mp hwu with rfl | htr
      · rfl
      · obtain ⟨z, hwz, _⟩ := TransGen.head'_iff.mp htr
        exact (hsink z hwz).elim
  rwa [heq]

/-- Every vertex in a finite tree-based network reaches at least one leaf along support edges. -/
theorem exists_leaf_reachable_support (G : TreeBasedNetwork V) (v : V) :
    ∃ w ∈ networkLeaves G.digraph, ReflTransGen G.support.Adj v w := by
  obtain ⟨w, hwsink, hvw⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen
    G.isRootedTree_support.isAcyclic v
  refine ⟨w, ?_, hvw⟩
  rw [← G.leaves_eq]
  by_cases hcard : Fintype.card V = 1
  · rw [networkLeaves_eq_univ_of_card_eq_one hcard]
    exact Set.mem_univ w
  · rw [mem_networkLeaves_iff_of_card_ne_one hcard]
    refine ⟨?_, Digraph.isSink_iff_outDegree_eq_zero.mp hwsink⟩
    have hroot_spec := networkRoot_spec G.isBinaryNetwork_digraph
    rcases hroot_spec with ⟨h1, _⟩ | ⟨_, _, hroot_out2⟩
    · exact (hcard h1).elim
    · have hne_root : w ≠ networkRoot G.isBinaryNetwork_digraph := by
        intro hwr
        have hpos : 0 < G.support.outDegree (networkRoot G.isBinaryNetwork_digraph) := by
          -- Root has out-degree 2 in G.digraph, and in G.support it is the root of a rooted tree
          -- on ≥ 2 vertices, so it cannot be a sink of G.support
            obtain ⟨u, hu_ne⟩ : ∃ u : V, u ≠ networkRoot G.isBinaryNetwork_digraph := by
              by_contra hall
              push Not at hall
              have hsub : Subsingleton V := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
              have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
              have hpos : 0 < Fintype.card V :=
                Fintype.card_pos_iff.mpr ⟨networkRoot G.isBinaryNetwork_digraph⟩
              omega
            have hreach := G.reflTransGen_support_networkRoot u
            rcases reflTransGen_iff_eq_or_transGen.mp hreach with heq | htr
            · exact (hu_ne heq).elim
            · obtain ⟨z, hrz, _⟩ := TransGen.head'_iff.mp htr
              exact Digraph.outDegree_pos_iff.mpr ⟨z, hrz⟩
        have hw0 : G.support.outDegree w = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hwsink
        rw [hwr] at hw0
        omega
      have hreach_w := G.reflTransGen_support_networkRoot w
      rcases reflTransGen_iff_eq_or_transGen.mp hreach_w with heq | htr
      · exact (hne_root heq).elim
      · obtain ⟨p, _, hpw⟩ := TransGen.tail'_iff.mp htr
        have hle1 : G.support.inDegree w ≤ 1 := by
          rw [Digraph.inDegree_def, Set.ncard_le_one_iff_eq]
          rcases (G.support.inNeighborSet w).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
          · exact .inl hemp
          · exact .inr ⟨x, Set.Subset.antisymm
              (fun y hy ↦ G.isRootedTree_support.2 w hy hx) (Set.singleton_subset_iff.mpr hx)⟩
        have hpos1 : 0 < G.support.inDegree w := Digraph.inDegree_pos_iff.mpr ⟨p, hpw⟩
        omega

/-- Every vertex outside `F_c(G, σ)` reaches at least one leaf outside `F_c(G, σ)` in
`G - F_c(G, σ)` along support edges. -/
theorem exists_leaf_reachable_in_minus_forbidden {G : TreeBasedNetwork V}
    {leafChars : V → Finset C} {c : C} {u : V} (hu : u ∉ forbiddenVerts G leafChars c) :
    ∃ (w : V) (_ : w ∈ networkLeaves G.digraph)
      (hw : w ∉ forbiddenVerts G leafChars c),
      ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
  obtain ⟨w, hw_leaf, huw⟩ := exists_leaf_reachable_support G u
  have hpath : ∀ {x y : V}, ReflTransGen G.support.Adj x y →
      ∀ (hx : x ∉ forbiddenVerts G leafChars c),
        ∃ hy : y ∉ forbiddenVerts G leafChars c,
          ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy hx
    induction hxy with
    | refl => exact ⟨hx, ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨ha, hxa⟩ := ih
      have hb := not_mem_forbiddenVerts_of_support_adj ha hab
      refine ⟨hb, hxa.tail ?_⟩
      rw [Digraph.induce_adj]
      exact Or.inl hab
  obtain ⟨hw, huw'⟩ := hpath huw hu
  exact ⟨w, hw_leaf, hw, huw'⟩

end AncestorClosureAndForbiddenSet

section RecognitionCharacterizationAndAlgorithm

variable {V C : Type*} [Fintype V]

omit [Fintype V] in
private lemma lift_induced_reflTransGen {D : Digraph V} {S T : Set V} (hST : S ⊆ T)
    {p q : S} (hpq : ReflTransGen (D.induce S).Adj p q) :
    ReflTransGen (D.induce T).Adj ⟨p.1, hST p.2⟩ ⟨q.1, hST q.2⟩ := by
  induction hpq with
  | refl => exact ReflTransGen.refl
  | @tail _ _ _ hab ih =>
    refine ih.tail ?_
    rw [Digraph.induce_adj] at hab ⊢
    exact hab

omit [Fintype V] in
private lemma forget_induced_reflTransGen {D : Digraph V} {S : Set V}
    {p q : S} (hpq : ReflTransGen (D.induce S).Adj p q) :
    ReflTransGen D.Adj p.1 q.1 := by
  induction hpq with
  | refl => exact ReflTransGen.refl
  | @tail _ _ _ hab ih => exact ih.tail (Digraph.induce_adj.mp hab)

/-- Lemma 4: a tree-based network `(G, leafChars)` is a PTN if and only if
for every character `c : C`, `G - F_c` contains a vertex `v` that reaches every remaining leaf of
`G - F_c` inside `G - F_c`. -/
theorem isPTN_iff_exists_origin_in_minus_forbidden (G : TreeBasedNetwork V)
    (leafChars : V → Finset C) :
    IsPTN G leafChars ↔
      ∀ c : C, ∃ v : {u : V // u ∉ forbiddenVerts G leafChars c},
        ∀ w ∈ networkLeaves G.digraph,
          ∀ hw : w ∉ forbiddenVerts G leafChars c,
            ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj v ⟨w, hw⟩ := by
  constructor
  · rintro ⟨l, hl⟩ c
    obtain ⟨r, ⟨hr_mem, hr_reach⟩, _⟩ := hl.2.2 c
    have hsub : charVerts l c ⊆ (forbiddenVerts G leafChars c)ᶜ := by
      intro x hx hfx
      exact forbiddenVerts_subset_compl_charVerts hl c hfx hx
    refine ⟨⟨r, hsub hr_mem⟩, fun w hw_leaf hw ↦ ?_⟩
    have hcw : c ∈ leafChars w := by
      by_contra hncw
      exact hw ((leaf_mem_forbiddenVerts_iff hw_leaf).mpr hncw)
    have hlw : w ∈ charVerts l c := by
      rw [mem_charVerts_iff, hl.1 w hw_leaf]; exact hcw
    exact lift_induced_reflTransGen hsub (hr_reach w hlw)
  · intro hex
    classical
    choose orig horig using hex
    let allLeafChars : Finset C :=
      Finset.univ.biUnion fun w ↦ if w ∈ networkLeaves G.digraph then leafChars w else ∅
    let l : CharLabeling V C := fun u ↦
      allLeafChars.filter fun c ↦
        ∃ hu : u ∉ forbiddenVerts G leafChars c,
          ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj (orig c) ⟨u, hu⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · -- Condition 1: leaf agreement
      intro w hw_leaf
      ext c
      simp only [l, Finset.mem_filter]
      constructor
      · rintro ⟨_, hw, _⟩
        by_contra hnc
        exact hw ((leaf_mem_forbiddenVerts_iff hw_leaf).mpr hnc)
      · intro hc
        have hw : w ∉ forbiddenVerts G leafChars c := by
          rw [leaf_mem_forbiddenVerts_iff hw_leaf]; exact not_not.mpr hc
        have hall_mem : c ∈ allLeafChars := by
          simp only [allLeafChars, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨w, by simp [hw_leaf, hc]⟩
        exact ⟨hall_mem, hw, horig c w hw_leaf hw⟩
    · -- Condition 2: no-loss along support edges
      intro u w huw c hcu
      simp only [l, Finset.mem_filter] at hcu ⊢
      obtain ⟨hall_mem, hu, hreach⟩ := hcu
      have hw := not_mem_forbiddenVerts_of_support_adj hu huw
      refine ⟨hall_mem, hw, hreach.tail ?_⟩
      rw [Digraph.induce_adj]
      exact Or.inl huw
    · -- Condition 3: unique origin in `G[V_c(l)]`
      intro c
      have horig_mem : (orig c).1 ∈ charVerts l c := by
        simp only [mem_charVerts_iff, l, Finset.mem_filter]
        refine ⟨?_, (orig c).2, ReflTransGen.refl⟩
        obtain ⟨w, hw_leaf, hw, _⟩ := exists_leaf_reachable_in_minus_forbidden (orig c).2
        have hcw : c ∈ leafChars w := by
          by_contra hnc
          exact hw ((leaf_mem_forbiddenVerts_iff hw_leaf).mpr hnc)
        simp only [allLeafChars, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨w, by simp [hw_leaf, hcw]⟩
      refine ⟨(orig c).1, ⟨horig_mem, fun u hu ↦ ?_⟩, ?_⟩
      · simp only [mem_charVerts_iff, l, Finset.mem_filter] at hu
        obtain ⟨hall_mem, hu_not, hreach⟩ := hu
        have hlift : ∀ {y : {z : V // z ∉ forbiddenVerts G leafChars c}},
            ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj (orig c) y →
            ∃ hy : y.1 ∈ charVerts l c,
              ReflTransGen (G.digraph.induce (charVerts l c)).Adj
                ⟨(orig c).1, horig_mem⟩ ⟨y.1, hy⟩ := by
          intro y hxy
          induction hxy with
          | refl => exact ⟨horig_mem, ReflTransGen.refl⟩
          | @tail a b hxa hab ih =>
            obtain ⟨ha, hxa'⟩ := ih
            have hb : b.1 ∈ charVerts l c := by
              simp only [mem_charVerts_iff, l, Finset.mem_filter]
              exact ⟨hall_mem, b.2, hxa.tail hab⟩
            refine ⟨hb, hxa'.tail ?_⟩
            rw [Digraph.induce_adj] at hab ⊢
            exact hab
        exact (hlift hreach).2
      · rintro r' ⟨hr'_mem, hr'_reach⟩
        have h1 : ReflTransGen G.digraph.Adj (orig c).1 r' := by
          simp only [mem_charVerts_iff, l, Finset.mem_filter] at hr'_mem
          obtain ⟨_, _, hreach⟩ := hr'_mem
          exact forget_induced_reflTransGen hreach
        have h2 : ReflTransGen G.digraph.Adj r' (orig c).1 :=
          forget_induced_reflTransGen (hr'_reach (orig c).1 horig_mem)
        exact G.isBinaryNetwork_digraph.isAcyclic.eq_of_reflTransGen h2 h1

/-- Auxiliary predicate checked by Algorithm 1 (`\label{alg:explain}`, lines 523–527) for a single
character `c`: `G - F_c` is weakly connected and has a source `v` (in-degree `0` in `G - F_c`)
reaching all remaining leaves in `G - F_c`. -/
def ValidCharacterOrigin (G : TreeBasedNetwork V) (leafChars : V → Finset C) (c : C)
    (v : V) : Prop :=
  isWeaklyConnected (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ) ∧
  ∃ hv : v ∉ forbiddenVerts G leafChars c,
    (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).IsSource ⟨v, hv⟩ ∧
    ∀ w ∈ networkLeaves G.digraph,
      ∀ hw : w ∉ forbiddenVerts G leafChars c,
        ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩

/-- Existence of a valid source origin in `G - F_c` is equivalent to the condition of Lemma 4. -/
theorem exists_validCharacterOrigin_iff (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (c : C) :
    (∃ v : V, ValidCharacterOrigin G leafChars c v) ↔
      ∃ v : {u : V // u ∉ forbiddenVerts G leafChars c},
        ∀ w ∈ networkLeaves G.digraph,
          ∀ hw : w ∉ forbiddenVerts G leafChars c,
            ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj v ⟨w, hw⟩ := by
  constructor
  · rintro ⟨v, _, hv, _, hreach⟩
    exact ⟨⟨v, hv⟩, hreach⟩
  · rintro ⟨y, hy_reach⟩
    let H := G.digraph.induce (forbiddenVerts G leafChars c)ᶜ
    have hH_acyc : H.IsAcyclic := G.isBinaryNetwork_digraph.isAcyclic.induce _
    obtain ⟨v, hv_src, hvy⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen hH_acyc y
    have hv_reach : ∀ w ∈ networkLeaves G.digraph,
        ∀ hw : w ∉ forbiddenVerts G leafChars c, ReflTransGen H.Adj v ⟨w, hw⟩ :=
      fun w hw_leaf hw ↦ ReflTransGen.trans hvy (hy_reach w hw_leaf hw)
    have hconn : isWeaklyConnected H := by
      refine { nonempty := ⟨v⟩, preconnected := fun a b ↦ ?_ }
      have hto_v : ∀ x : {u : V // u ∉ forbiddenVerts G leafChars c},
          H.toSimpleGraphInclusive.Reachable v x := by
        intro x
        obtain ⟨w, hw_leaf, hw, hxw⟩ := exists_leaf_reachable_in_minus_forbidden x.2
        have hvw : ReflTransGen H.Adj v ⟨w, hw⟩ := hv_reach w hw_leaf hw
        have hpath_of : ∀ {p q : {u : V // u ∉ forbiddenVerts G leafChars c}},
            ReflTransGen H.Adj p q → H.toSimpleGraphInclusive.Reachable p q := by
          intro p q hpq
          induction hpq with
          | refl => exact SimpleGraph.Reachable.refl _
          | @tail s t _ hst ih =>
            refine ih.trans (SimpleGraph.Adj.reachable ?_)
            rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨hH_acyc.isLoopless.ne_of_adj hst, .inl hst⟩
        exact (hpath_of hvw).trans (hpath_of hxw).symm
      exact (hto_v a).symm.trans (hto_v b)
    exact ⟨v.1, hconn, v.2, hv_src, hv_reach⟩

/-- Algorithm 1 (`findLabeling`): given a tree-based network `G` and leaf
character assignment `leafChars`, checks for every character `c : C` whether `G - F_c` is weakly
connected and has an in-degree-`0` vertex `v` reaching all remaining leaves in `G - F_c`; if so,
returns the induced `C`-labeling assigning `c` to `R_v(G - F_c)`, and otherwise returns `none`. -/
noncomputable def findLabeling [Fintype C] (G : TreeBasedNetwork V)
    (leafChars : V → Finset C) : Option (CharLabeling V C) := by
  classical
  by_cases hall : ∀ c : C, ∃ v : V, ValidCharacterOrigin G leafChars c v
  · exact some fun u ↦ Finset.univ.filter fun c ↦
      ∃ (hv : Classical.choose (hall c) ∉ forbiddenVerts G leafChars c)
        (hu : u ∉ forbiddenVerts G leafChars c),
        ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj
          ⟨Classical.choose (hall c), hv⟩ ⟨u, hu⟩
  · exact none

/-- Theorem 5, soundness: whenever `findLabeling G leafChars` returns
`some l`, the labeling `l` explains `leafChars` on `G`. -/
theorem findLabeling_spec [Fintype C] {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {l : CharLabeling V C} (h : findLabeling G leafChars = some l) :
    Explains G leafChars l := by
  classical
  simp only [findLabeling] at h
  split_ifs at h with hall
  cases h
  let orig : C → V := fun c ↦ Classical.choose (hall c)
  have horig_spec : ∀ c : C, ValidCharacterOrigin G leafChars c (orig c) :=
    fun c ↦ Classical.choose_spec (hall c)
  let l_fn : CharLabeling V C := fun u ↦ Finset.univ.filter fun c ↦
    ∃ (hv : orig c ∉ forbiddenVerts G leafChars c)
      (hu : u ∉ forbiddenVerts G leafChars c),
      ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj
        ⟨orig c, hv⟩ ⟨u, hu⟩
  change Explains G leafChars l_fn
  refine ⟨?_, ?_, ?_⟩
  · intro w hw_leaf
    ext c
    simp only [l_fn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hw, _⟩
      by_contra hnc
      exact hw ((leaf_mem_forbiddenVerts_iff hw_leaf).mpr hnc)
    · intro hc
      have hw : w ∉ forbiddenVerts G leafChars c := by
        rw [leaf_mem_forbiddenVerts_iff hw_leaf]; exact not_not.mpr hc
      obtain ⟨_, hv, _, hreach⟩ := horig_spec c
      exact ⟨hv, hw, hreach w hw_leaf hw⟩
  · intro u w huw c hcu
    simp only [l_fn, Finset.mem_filter, Finset.mem_univ, true_and] at hcu ⊢
    obtain ⟨hv, hu, hreach⟩ := hcu
    have hw := not_mem_forbiddenVerts_of_support_adj hu huw
    refine ⟨hv, hw, hreach.tail ?_⟩
    rw [Digraph.induce_adj]
    exact Or.inl huw
  · intro c
    obtain ⟨_, hv, _, _⟩ := horig_spec c
    let v₀ : {u : V // u ∉ forbiddenVerts G leafChars c} := ⟨orig c, hv⟩
    have hv₀_mem : v₀.1 ∈ charVerts l_fn c := by
      simp only [mem_charVerts_iff, l_fn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv, hv, ReflTransGen.refl⟩
    refine ⟨v₀.1, ⟨hv₀_mem, fun u hu ↦ ?_⟩, ?_⟩
    · simp only [mem_charVerts_iff, l_fn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨_, _, hreach⟩ := hu
      have hlift : ∀ {y : {z : V // z ∉ forbiddenVerts G leafChars c}},
          ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj v₀ y →
          ∃ hy : y.1 ∈ charVerts l_fn c,
            ReflTransGen (G.digraph.induce (charVerts l_fn c)).Adj ⟨v₀.1, hv₀_mem⟩ ⟨y.1, hy⟩ := by
        intro y hxy
        induction hxy with
        | refl => exact ⟨hv₀_mem, ReflTransGen.refl⟩
        | @tail a b hxa hab ih =>
          obtain ⟨ha, hxa'⟩ := ih
          have hb : b.1 ∈ charVerts l_fn c := by
            simp only [mem_charVerts_iff, l_fn, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hv, b.2, hxa.tail hab⟩
          refine ⟨hb, hxa'.tail ?_⟩
          rw [Digraph.induce_adj] at hab ⊢
          exact hab
      exact (hlift hreach).2
    · rintro r' ⟨hr'_mem, hr'_reach⟩
      have h1 : ReflTransGen G.digraph.Adj v₀.1 r' := by
        simp only [mem_charVerts_iff, l_fn, Finset.mem_filter, Finset.mem_univ, true_and] at hr'_mem
        obtain ⟨_, _, hreach⟩ := hr'_mem
        exact forget_induced_reflTransGen hreach
      have h2 : ReflTransGen G.digraph.Adj r' v₀.1 :=
        forget_induced_reflTransGen (hr'_reach v₀.1 hv₀_mem)
      exact G.isBinaryNetwork_digraph.isAcyclic.eq_of_reflTransGen h2 h1

/-- Theorem 5, completeness: `findLabeling G leafChars` succeeds
(`isSome`) if and only if `(G, leafChars)` is a perfect transfer network. -/
theorem findLabeling_isSome_iff [Fintype C] (G : TreeBasedNetwork V)
    (leafChars : V → Finset C) :
    (findLabeling G leafChars).isSome ↔ IsPTN G leafChars := by
  classical
  rw [isPTN_iff_exists_origin_in_minus_forbidden]
  simp only [findLabeling]
  split_ifs with hall
  · simp only [Option.isSome_some, true_iff]
    exact fun c ↦ (exists_validCharacterOrigin_iff G leafChars c).mp (hall c)
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hex
    exact hall fun c ↦ (exists_validCharacterOrigin_iff G leafChars c).mpr (hex c)


end RecognitionCharacterizationAndAlgorithm

end Papers.arxiv_2312_02962
