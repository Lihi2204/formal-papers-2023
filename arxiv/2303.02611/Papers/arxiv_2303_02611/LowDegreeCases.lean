module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2303_02611.Preparations
import PaperLib.Combinatorics.SimpleGraph.EdgeLabelingGlue
import Papers.arxiv_2303_02611.BasicSituations

/-!
# Low-Degree Cases of the 1-2-3 Conjecture Proof

Formalizes the low-degree connected reductions from Ralph Keusch,
*A Solution to the 1-2-3 Conjecture* (`arXiv:2303.02611`), Section 3 (proof of Theorem 1),
under standard Lean axioms:

1. **Degree-1 vertex case (`exists_edgeWeighting_of_deg_one`,
   `exists_edgeWeighting_of_degree_eq_one`)**: if a finite connected graph `G` on at least `3`
   vertices has a vertex `x` of degree `1` with unique neighbor `y`, an alternating red-blue
   partition of `G[V \ {x}]` with `y ∈ R` yields either a good `R`-`B`-partition of `G` (when
   `|B|` is odd) or a `3`-edge-weighting of `G[V \ {x}]` extended by `ω({x, y}) = 2` (when `|B|`
   is even).
2. **Adjacent pair of degree-2 vertices (`exists_edgeWeighting_of_pair_deg_two`,
   `exists_edgeWeighting_of_pair_degree_eq_two`)**: if `x, y` are adjacent vertices of degree `2`
   whose deletion leaves a connected subgraph `G'' = G[V \ {x, y}]`, an alternating red-blue
   partition of `G''` with `z_x ∈ R` resolves all four parity-and-membership subcases of
   `(|B|, z_y)`, including the auxiliary-graph subcase when `|B|` is odd and `z_y ∈ R` (for
   both `z_x ≠ z_y` and `z_x = z_y`).
3. **Combined low-degree reduction (`exists_edgeWeighting_of_deg_one_or_pair_deg_two`)** and
   **concrete `[Nontrivial]` witnesses** on `pathGraph 3`, `⊤ : SimpleGraph (Fin 3)`,
   `cycleGraph 4`, and `cycleGraph 5`.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Private Structural and Weight-Transfer Helpers -/

section Helpers

variable {V : Type*}

private lemma isIndepSet_singleton (G : SimpleGraph V) (x : V) : G.IsIndepSet ({x} : Set V) :=
  fun _ hu _ hv huv ↦
    absurd ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm) huv

private lemma between_induce_reachable {G : SimpleGraph V} {W R₀ B₀ R B : Set V}
    (hRW : R₀ ⊆ R) (hBW : B₀ ⊆ B) {u v : W}
    (h : ((G.between R₀ B₀).induce W).Reachable u v) : (G.between R B).Reachable u.1 v.1 :=
  h.map (⟨Subtype.val, fun hadj ↦ between_adj.mpr ⟨hadj.1, hadj.2.elim
    (fun h1 ↦ Or.inl ⟨hRW h1.1, hBW h1.2⟩) (fun h2 ↦ Or.inr ⟨hBW h2.1, hRW h2.2⟩)⟩⟩ :
      (G.between R₀ B₀).induce W →g G.between R B)

private lemma between_induce_reachable_sub {G : SimpleGraph V} {W W' R₀ B₀ R B : Set V}
    (hW : W ⊆ W') (hRW : R₀ ⊆ R) (hBW : B₀ ⊆ B) {u v : W}
    (h : ((G.between R₀ B₀).induce W).Reachable u v) :
    ((G.between R B).induce W').Reachable ⟨u.1, hW u.2⟩ ⟨v.1, hW v.2⟩ :=
  h.map (⟨fun w ↦ ⟨w.1, hW w.2⟩, fun hadj ↦ between_adj.mpr ⟨hadj.1, hadj.2.elim
    (fun h1 ↦ Or.inl ⟨hRW h1.1, hBW h1.2⟩) (fun h2 ↦ Or.inr ⟨hBW h2.1, hRW h2.2⟩)⟩⟩ :
      (G.between R₀ B₀).induce W →g (G.between R B).induce W')

private lemma between_induce_image {G : SimpleGraph V} {W : Set V} {R₀ : Set W}
    (hR₀_ind : (G.induce W).IsIndepSet R₀) (hR₀_conn : ((G.induce W).between R₀ R₀ᶜ).Connected) :
    Disjoint (Subtype.val '' R₀) (Subtype.val '' R₀ᶜ) ∧
      (Subtype.val '' R₀) ∪ (Subtype.val '' R₀ᶜ) = W ∧
      G.IsIndepSet (Subtype.val '' R₀) ∧
      ((G.between (Subtype.val '' R₀) (Subtype.val '' R₀ᶜ)).induce W).Connected := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩; exact hv (Subtype.ext heq ▸ hu)
  · ext v
    refine ⟨fun h ↦ h.elim (fun hr ↦ Subtype.coe_image_subset W R₀ hr)
      (fun hb ↦ Subtype.coe_image_subset W R₀ᶜ hb), fun hv ↦ ?_⟩
    by_cases hvR : (⟨v, hv⟩ : W) ∈ R₀
    · exact Or.inl ⟨⟨v, hv⟩, hvR, rfl⟩
    · exact Or.inr ⟨⟨v, hv⟩, hvR, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv; exact hR₀_ind hu hv (fun h ↦ huv (congrArg _ h))
  · have hpreR : Subtype.val ⁻¹' (Subtype.val '' R₀) = R₀ :=
      Set.preimage_image_eq R₀ Subtype.val_injective
    have hpreB : Subtype.val ⁻¹' (Subtype.val '' R₀ᶜ) = R₀ᶜ :=
      Set.preimage_image_eq R₀ᶜ Subtype.val_injective
    exact (induceBetweenIso G W _ _).connected_iff.mp (by rwa [hpreR, hpreB])

private lemma connected_induce_compl_of_neighborSet_eq_singleton {G : SimpleGraph V}
    (hG : G.Connected) {x y : V} (hxN : G.neighborSet x = {y}) :
    (G.induce ({x}ᶜ : Set V)).Connected := by
  classical
  let V' : Set V := ({x}ᶜ : Set V)
  have hxy : G.Adj x y := by rw [← mem_neighborSet, hxN]; exact Set.mem_singleton y
  have hyx : y ≠ x := hxy.ne.symm
  refine @Connected.mk _ (G.induce V') (fun a b ↦ ?_) ⟨⟨y, hyx⟩⟩
  suffices hreach : ∀ u : V', (G.induce V').Reachable u ⟨y, hyx⟩ from
    (hreach a).trans (hreach b).symm
  intro u; obtain ⟨q⟩ := hG u.1 y; let p := q.toPath
  refine ⟨p.1.induce V' fun z hz hzx ↦ ?_⟩
  rw [Walk.mem_support_iff_exists_getVert] at hz
  obtain ⟨i, hi_eq, _⟩ := hz; rw [Set.mem_singleton_iff.mp hzx] at hi_eq
  have hi0 : i ≠ 0 := fun h0 ↦ u.2 (by rw [← p.1.getVert_zero, ← h0]; exact hi_eq)
  have hil : i ≠ p.1.length := fun hl ↦ hyx (by rw [← p.1.getVert_length, ← hl]; exact hi_eq)
  have hadj1 : p.1.getVert (i - 1) ∈ G.neighborSet x := by
    have h := p.1.adj_getVert_succ (by omega : i - 1 < p.1.length)
    rw [show i - 1 + 1 = i from by omega, hi_eq] at h; exact h.symm
  have hadj2 : p.1.getVert (i + 1) ∈ G.neighborSet x := by
    have h := p.1.adj_getVert_succ (by omega : i < p.1.length); rwa [hi_eq] at h
  rw [hxN, Set.mem_singleton_iff] at hadj1 hadj2
  have hinj := p.2.getVert_injOn (by simp; omega : i - 1 ∈ Set.Iic p.1.length)
    (by simp; omega : i + 1 ∈ Set.Iic p.1.length) (hadj1.trans hadj2.symm)
  omega

private lemma exists_other_neighbor_of_ncard_eq_two {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (hx : (G.neighborSet x).ncard = 2) :
    ∃ z : V, z ≠ y ∧ G.Adj x z ∧ G.neighborSet x = {y, z} := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hx
  have hym : y ∈ ({a, b} : Set V) := hset ▸ ((mem_neighborSet G x y).mpr hxy)
  rcases hym with rfl | rfl
  · exact ⟨b, hab.symm, by rw [← mem_neighborSet, hset]; exact Set.mem_insert_of_mem _ rfl, hset⟩
  · exact ⟨a, hab, by rw [← mem_neighborSet, hset]; exact Set.mem_insert _ _,
      by rw [hset, Set.pair_comm]⟩

private def auxGraph (G : SimpleGraph V) (W : Set V) (z : W) : SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some u, some v => (G.induce W).Adj u v
    | none, some v => v = z | some u, none => u = z | none, none => False
  symm := ⟨fun a b hab ↦ by cases a <;> cases b <;> first | exact hab | exact hab.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with | none => exact h | some u => exact (G.induce W).loopless.irrefl u h⟩

private def auxSomeHom (G : SimpleGraph V) (W : Set V) (z : W) :
    G.induce W →g auxGraph G W z where
  toFun := Option.some; map_rel' h := h

private lemma auxGraph_isGoodRBPartition [Finite V] {G : SimpleGraph V} {W : Set V} {z : W}
    {R₀ : Set W} (hR₀_ind : (G.induce W).IsIndepSet R₀)
    (hR₀_conn : ((G.induce W).between R₀ R₀ᶜ).Connected) (hzR₀ : z ∈ R₀)
    (hBeven : ¬ Even (Subtype.val '' R₀ᶜ : Set V).ncard) :
    IsGoodRBPartition (auxGraph G W z) (Option.some '' R₀)
      (insert none (Option.some '' R₀ᶜ)) := by
  let Gtilde := auxGraph G W z
  refine isGoodRBPartition_iff.mpr ⟨Set.disjoint_left.mpr fun a ha hb ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rcases ha with ⟨u, hu, rfl⟩
    rcases hb with hnone | ⟨v, hv, heq⟩
    · exact Option.some_ne_none _ hnone
    · exact hv (Option.some.inj heq ▸ hu)
  · ext a; simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff,
      Set.mem_compl_iff, Set.mem_univ, iff_true]
    cases a with
    | none => exact Or.inr (Or.inl rfl)
    | some u => by_cases hu : u ∈ R₀ <;>
        [exact Or.inl ⟨u, hu, rfl⟩; exact Or.inr (Or.inr ⟨u, hu, rfl⟩)]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hR₀_ind hu hv (fun h ↦ huv (congrArg Option.some h))
  · refine @Connected.mk _ (Gtilde.between (Option.some '' R₀) (insert none (Option.some '' R₀ᶜ)))
      (fun a b ↦ ?_) ⟨none⟩
    suffices hreach : ∀ w : Option W,
        (Gtilde.between (Option.some '' R₀) (insert none (Option.some '' R₀ᶜ))).Reachable
          (some z) w from (hreach a).symm.trans (hreach b)
    let f : (G.induce W).between R₀ R₀ᶜ →g
        Gtilde.between (Option.some '' R₀) (insert none (Option.some '' R₀ᶜ)) :=
      ⟨Option.some, fun hadj ↦ between_adj.mpr ⟨hadj.1, hadj.2.elim
        (fun h1 ↦ Or.inl ⟨⟨_, h1.1, rfl⟩, Set.mem_insert_of_mem _ ⟨_, h1.2, rfl⟩⟩)
        (fun h2 ↦ Or.inr ⟨Set.mem_insert_of_mem _ ⟨_, h2.1, rfl⟩, ⟨_, h2.2, rfl⟩⟩)⟩⟩
    rintro (_ | u)
    · exact Adj.reachable ⟨show Gtilde.Adj (some z) none from rfl,
        Or.inl ⟨⟨z, hzR₀, rfl⟩, Set.mem_insert none _⟩⟩
    · exact (hR₀_conn z u).some.reachable.map f
  · have hnot : (none : Option W) ∉ Option.some '' R₀ᶜ := fun ⟨_, _, h⟩ ↦ Option.some_ne_none _ h
    have hB_eq : (R₀ᶜ : Set W).ncard = (Subtype.val '' R₀ᶜ : Set V).ncard :=
      (Set.ncard_image_of_injective R₀ᶜ Subtype.val_injective).symm
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      Set.ncard_image_of_injective R₀ᶜ (Option.some_injective _), hB_eq]
    exact (Nat.not_even_iff_odd.mp hBeven).add_one

private lemma auxGraph_inducedWeight_none [Finite V] {G : SimpleGraph V} {W : Set V} (z : W)
    (ω : (auxGraph G W z).EdgeLabeling ℕ) :
    (auxGraph G W z).inducedWeight ω none =
      ω ⟨s(none, some z), (auxGraph G W z).mem_edgeSet.mpr rfl⟩ := by
  refine inducedWeight_of_isLeaf (v := none) (w := some z) ω ⟨some z, rfl, fun w hw ↦ ?_⟩ rfl
  cases w with | none => exact False.elim hw | some u => exact congrArg Option.some hw

private lemma auxGraph_inducedWeight_some [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {W : Set V} (z : W) (ω : (auxGraph G W z).EdgeLabeling ℕ) (v : W) :
    (auxGraph G W z).inducedWeight ω (some v) =
      (G.induce W).inducedWeight (ω.pullback (auxSomeHom G W z)) v +
        if v = z then ω ⟨s(none, some z), (auxGraph G W z).mem_edgeSet.mpr rfl⟩ else 0 := by
  classical
  let Gtilde := auxGraph G W z; let G'' := G.induce W; let h := auxSomeHom G W z
  let ew : Gtilde.edgeSet := ⟨s(none, some z), Gtilde.mem_edgeSet.mpr rfl⟩
  let S := (Set.toFinite {e : Gtilde.edgeSet | e.1 ∈ Gtilde.incidenceSet (some v)}).toFinset
  let S₀ := (Set.toFinite {e : G''.edgeSet | e.1 ∈ G''.incidenceSet v}).toFinset
  have hew_not : ew ∉ S₀.image h.mapEdgeSet := fun hmem ↦ by
    obtain ⟨⟨e₁, _⟩, _, heq⟩ := Finset.mem_image.mp hmem
    induction e₁ using Sym2.ind with
    | _ a b =>
      have hval : Sym2.map Option.some s(a, b) = s(none, some z) := congrArg Subtype.val heq
      rw [Sym2.map_mk, Sym2.eq_iff] at hval
      rcases hval with ⟨ha, _⟩ | ⟨_, ha⟩ <;> exact Option.some_ne_none _ ha
  have hS : S = if v = z then insert ew (S₀.image h.mapEdgeSet) else S₀.image h.mapEdgeSet := by
    ext e; simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hmem_img : e ∈ S₀.image h.mapEdgeSet ↔
        e.1 ∈ Gtilde.incidenceSet (some v) ∧ e ≠ ew := by
      simp only [Finset.mem_image, S₀, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨e', he', heq⟩ ↦ ⟨heq ▸ ⟨(h.mapEdgeSet e').2, Sym2.mem_map.mpr ⟨v, he'.2, rfl⟩⟩,
          fun hew ↦ hew_not (Finset.mem_image.mpr ⟨e', by simpa [S₀] using he', heq.trans hew⟩)⟩,
        fun ⟨he, hne⟩ ↦ ?_⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      have hadj : Gtilde.Adj (some v) w := Gtilde.mem_edgeSet.mp (hw ▸ e.2)
      cases w with
      | none =>
        have hvz : v = z := hadj
        exact False.elim (hne (Subtype.ext (by rw [hw, hvz]; exact Sym2.eq_swap)))
      | some u =>
        exact ⟨⟨s(v, u), G''.mem_edgeSet.mpr hadj⟩, ⟨G''.mem_edgeSet.mpr hadj,
          Sym2.mem_mk_left v u⟩, Subtype.ext (by
            change Sym2.map Option.some s(v, u) = e.1; rw [Sym2.map_mk, ← hw])⟩
    by_cases hv : v = z <;> simp only [hv, ↓reduceIte, Finset.mem_insert]
    · subst hv; rw [hmem_img]
      refine ⟨fun he ↦ if hne : e = ew then Or.inl hne else Or.inr ⟨he, hne⟩, fun h1 ↦ ?_⟩
      rcases h1 with rfl | ⟨he, _⟩
      · exact ⟨Gtilde.mem_edgeSet.mpr rfl, Sym2.mem_mk_right _ _⟩
      · exact he
    · rw [hmem_img]; refine ⟨fun he ↦ ⟨he, fun heq ↦ ?_⟩, And.left⟩
      have hmem : (some v : Option W) ∈ s(none, some z) := by
        change (some v : Option W) ∈ ew.1; rw [← heq]; exact he.2
      rcases Sym2.mem_iff.mp hmem with h1 | h1
      · exact Option.some_ne_none _ h1
      · exact hv (Option.some.inj h1)
  let f : Gtilde.edgeSet → ℕ := ω
  have hsum_img : ∑ e ∈ S₀.image h.mapEdgeSet, f e =
      G''.inducedWeight (ω.pullback h) v := by
    rw [Finset.sum_image (fun _ _ _ _ heq ↦
      Hom.mapEdgeSet.injective h (fun _ _ he ↦ Option.some.inj he) heq), inducedWeight_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp [S₀]
  have hS_eq : (Set.toFinite {e : Gtilde.edgeSet | e.1 ∈ Gtilde.incidenceSet (some v)}).toFinset =
      S := by
    ext e; simp [S]
  rw [inducedWeight_def, hS_eq]; change ∑ e ∈ S, f e = _; rw [hS]
  by_cases hv : v = z
  · simp only [hv, ↓reduceIte, Finset.sum_insert hew_not]
    rw [hsum_img, Nat.add_comm, hv]
  · simp only [hv, ↓reduceIte, add_zero]
    exact hsum_img

private def pairAdjGraph (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u = x ∨ u = y ∨ v = x ∨ v = y)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

private lemma eq_spanningCoe_induce_sup_pairAdjGraph (G : SimpleGraph V) (x y : V) :
    G = (G.induce ({x, y}ᶜ : Set V)).spanningCoe ⊔ pairAdjGraph G x y := by
  ext u v; simp only [sup_adj, map_adj, Function.Embedding.coe_subtype, Subtype.exists, comap_adj,
    Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, pairAdjGraph]
  refine ⟨fun huv ↦ ?_, fun h ↦ h.elim (fun ⟨_, _, _, _, huv, rfl, rfl⟩ ↦ huv) And.left⟩
  by_cases hu : u = x ∨ u = y
  · exact Or.inr ⟨huv, hu.elim Or.inl (Or.inr ∘ Or.inl)⟩
  · by_cases hv : v = x ∨ v = y
    · exact Or.inr ⟨huv, hv.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)⟩
    · exact Or.inl ⟨u, hu, v, hv, huv, rfl, rfl⟩

private lemma disjoint_edgeSet_spanningCoe_pairAdjGraph (G : SimpleGraph V) (x y : V) :
    Disjoint (G.induce ({x, y}ᶜ : Set V)).spanningCoe.edgeSet (pairAdjGraph G x y).edgeSet := by
  rw [Set.disjoint_left]; intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, map_adj] at h1; rw [mem_edgeSet] at h2
    obtain ⟨u', v', _, hu', hv'⟩ := h1; simp only [Function.Embedding.coe_subtype] at hu' hv'
    rcases h2.2 with rfl | rfl | rfl | rfl
    · exact u'.2 (by rw [hu']; simp)
    · exact u'.2 (by rw [hu']; simp)
    · exact v'.2 (by rw [hv']; simp)
    · exact v'.2 (by rw [hv']; simp)

private lemma pairAdjGraph_inducedWeight [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {x y z_x z_y : V} (hxy : G.Adj x y) (hzx : G.Adj x z_x) (hzy : G.Adj y z_y)
    (hzx_ne : z_x ≠ y) (hzy_ne : z_y ≠ x)
    (hxN : G.neighborSet x = {y, z_x}) (hyN : G.neighborSet y = {x, z_y})
    (ω : (pairAdjGraph G x y).EdgeLabeling ℕ) (v : V) :
    (pairAdjGraph G x y).inducedWeight ω v =
      (if v = x ∨ v = y then
        ω ⟨s(x, y), (pairAdjGraph G x y).mem_edgeSet.mpr ⟨hxy, Or.inl rfl⟩⟩ else 0) +
      (if v = x ∨ v = z_x then
        ω ⟨s(x, z_x), (pairAdjGraph G x y).mem_edgeSet.mpr ⟨hzx, Or.inl rfl⟩⟩ else 0) +
      (if v = y ∨ v = z_y then
        ω ⟨s(y, z_y), (pairAdjGraph G x y).mem_edgeSet.mpr
          ⟨hzy, Or.inr (Or.inl rfl)⟩⟩ else 0) := by
  classical
  let G₂ := pairAdjGraph G x y; let _ : Fintype G₂.edgeSet := Fintype.ofFinite _
  let e₁ : G₂.edgeSet := ⟨s(x, y), G₂.mem_edgeSet.mpr ⟨hxy, Or.inl rfl⟩⟩
  let e₂ : G₂.edgeSet := ⟨s(x, z_x), G₂.mem_edgeSet.mpr ⟨hzx, Or.inl rfl⟩⟩
  let e₃ : G₂.edgeSet := ⟨s(y, z_y), G₂.mem_edgeSet.mpr ⟨hzy, Or.inr (Or.inl rfl)⟩⟩
  have huniv : (Finset.univ : Finset G₂.edgeSet) = {e₁, e₂, e₃} := by
    ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G₂.Adj a b := G₂.mem_edgeSet.mp he
      rcases hab.2 with rfl | rfl | rfl | rfl
      · have hm : b ∈ G.neighborSet a := hab.1; rw [hxN] at hm
        rcases hm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hm : b ∈ G.neighborSet a := hab.1; rw [hyN] at hm
        rcases hm with rfl | rfl
        · exact Or.inl (Subtype.ext Sym2.eq_swap)
        · exact Or.inr (Or.inr rfl)
      · have hm : a ∈ G.neighborSet b := hab.1.symm; rw [hxN] at hm
        rcases hm with rfl | rfl
        · exact Or.inl (Subtype.ext Sym2.eq_swap)
        · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
      · have hm : a ∈ G.neighborSet b := hab.1.symm; rw [hyN] at hm
        rcases hm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
  have h12 : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, y) = s(x, z_x)) with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact hzx_ne h'.symm
    · exact hxy.ne h'.symm
  have h13 : e₁ ≠ e₃ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, y) = s(y, z_y)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxy.ne h'
    · exact hzy_ne h'.symm
  have h23 : e₂ ≠ e₃ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, z_x) = s(y, z_y)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxy.ne h'
    · exact hzy_ne h'.symm
  let f : G₂.edgeSet → ℕ := ω
  have hfilt : (Set.toFinite {e : G₂.edgeSet | e.1 ∈ G₂.incidenceSet v}).toFinset =
      Finset.univ.filter (fun e : G₂.edgeSet ↦ v ∈ (e : Sym2 V)) := by
    ext e; simp [G₂.edge_mem_incidenceSet_iff]
  rw [inducedWeight_def, hfilt]
  change ∑ e ∈ Finset.univ.filter (fun e : G₂.edgeSet ↦ v ∈ (e : Sym2 V)), f e = _
  rw [Finset.sum_filter, huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
    ← add_assoc]
  simp only [e₁, e₂, e₃, Sym2.mem_iff, f]

end Helpers

/-! ### 2. Degree-1 Vertex Case -/

section DegreeOne

/-- **Degree-1 vertex case:** every finite connected simple graph on at least `3` vertices
containing a vertex of degree `1` admits a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_deg_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V)
    (hdeg : ∃ x : V, (G.neighborSet x).ncard = 1) :
    G.HasVertexColoringWeighting 3 := by
  classical
  obtain ⟨x, hx⟩ := hdeg; obtain ⟨y, hxN⟩ := Set.ncard_eq_one.mp hx
  have hxy : G.Adj x y := by rw [← mem_neighborSet, hxN]; exact Set.mem_singleton y
  have hyx : y ≠ x := hxy.ne.symm
  let V' : Set V := ({x}ᶜ : Set V)
  have hG' : (G.induce V').Connected := connected_induce_compl_of_neighborSet_eq_singleton hG hxN
  obtain ⟨R₀, hR₀_ind, hR₀_conn, hyR₀⟩ :=
    exists_isIndepSet_between_connected_mem hG' ⟨y, hyx⟩
  let R : Set V := Subtype.val '' R₀; let B₀ : Set V := Subtype.val '' R₀ᶜ
  obtain ⟨hdisj, hunion, hR_ind, hbetween_conn⟩ := between_induce_image hR₀_ind hR₀_conn
  have hxR : x ∉ R := fun h ↦ Subtype.coe_image_subset V' R₀ h rfl
  have hxB₀ : x ∉ B₀ := fun h ↦ Subtype.coe_image_subset V' R₀ᶜ h rfl
  have hyR : y ∈ R := ⟨⟨y, hyx⟩, hyR₀, rfl⟩
  by_cases hBeven : Even B₀.ncard
  · have hR₀c_even : Even (R₀ᶜ : Set V').ncard := by
      rwa [← Set.ncard_image_of_injective R₀ᶜ Subtype.val_injective]
    obtain ⟨ω', hω'_bd, hω'_col, hpar'⟩ := exists_edgeWeighting_of_isGoodRBPartition
      (IsGoodRBPartition.of_compl hR₀_ind hR₀_conn hR₀c_even)
    let G₁ := (G.induce V').spanningCoe; let G₂ := G.between {x} V'
    have hsup : G = G₁ ⊔ G₂ := eq_spanningCoe_induce_sup_between (isIndepSet_singleton G x)
    have hdisjG : Disjoint G₁.edgeSet G₂.edgeSet :=
      disjoint_edgeSet_spanningCoe_induce_between G {x}
    let ω₂ : G₂.EdgeLabeling ℕ := fun _ ↦ 2
    let ω : G.EdgeLabeling ℕ := EdgeLabeling.glue hsup hdisjG ω'.liftSpanningCoe ω₂
    have hω_bd : ω.IsKWeighting 3 := by
      rw [EdgeLabeling.isKWeighting_glue_iff, EdgeLabeling.isKWeighting_liftSpanningCoe_iff]
      exact ⟨hω'_bd, EdgeLabeling.isKWeighting_const (by omega) (by omega)⟩
    have hω_x : G.inducedWeight ω x = 2 := by
      have hleaf : G₂.IsLeaf x := ⟨y, ⟨hxy, Or.inl ⟨rfl, hyx⟩⟩, fun w hw ↦ by
        have hm : w ∈ G.neighborSet x := hw.1; rwa [hxN, Set.mem_singleton_iff] at hm⟩
      rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_notMem ω' (fun h ↦ h rfl),
        zero_add, inducedWeight_of_isLeaf ω₂ hleaf ⟨hxy, Or.inl ⟨rfl, hyx⟩⟩]
    have hω_y : G.inducedWeight ω y = (G.induce V').inducedWeight ω' ⟨y, hyx⟩ + 2 := by
      have hleaf : G₂.IsLeaf y := ⟨x, ⟨hxy.symm, Or.inr ⟨hyx, rfl⟩⟩, fun w hw ↦
        hw.2.elim (fun h ↦ absurd h.1 hyx) (fun h ↦ Set.mem_singleton_iff.mp h.2)⟩
      rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_mem ω' hyx,
        inducedWeight_of_isLeaf ω₂ hleaf ⟨hxy.symm, Or.inr ⟨hyx, rfl⟩⟩]
    have hω_other : ∀ (v : V) (hv : v ∈ V'), v ≠ y →
        G.inducedWeight ω v = (G.induce V').inducedWeight ω' ⟨v, hv⟩ := fun v hv hvy ↦ by
      rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_mem ω' hv,
        inducedWeight_eq_zero_of_forall_not_adj ω₂ fun w hw ↦ hw.2.elim (fun h ↦ hv h.1)
          (fun h ↦ hvy (by
            have hm : v ∈ G.neighborSet x := (Set.mem_singleton_iff.mp h.2) ▸ hw.1.symm
            rwa [hxN, Set.mem_singleton_iff] at hm)), add_zero]
    have hpar : ∀ (v : V) (hv : v ∈ V'), Even (G.inducedWeight ω v) ↔ ⟨v, hv⟩ ∈ R₀ :=
      fun v hv ↦ by
        by_cases hvy : v = y
        · rw [show (⟨v, hv⟩ : V') = ⟨y, hyx⟩ from Subtype.ext hvy]; simp only [hvy, hω_y]
          exact ⟨fun _ ↦ hyR₀, fun _ ↦ ((hpar' ⟨y, hyx⟩).mpr hyR₀).add ⟨1, rfl⟩⟩
        · rw [hω_other v hv hvy]; exact hpar' ⟨v, hv⟩
    have hy_deg_pos : 1 ≤ (G.induce V').inducedWeight ω' ⟨y, hyx⟩ := by
      let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype V' := Fintype.ofFinite V'
      let _ : DecidableRel (G.induce V').Adj := Classical.decRel _
      rw [Nat.card_eq_fintype_card] at hcard
      have hcardV' : 2 ≤ Fintype.card V' := by
        rw [Fintype.card_compl_set, show Fintype.card ({x} : Set V) = 1 from Fintype.card_unique]
        omega
      have _ : Nontrivial V' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨z, hz⟩ := exists_ne (⟨y, hyx⟩ : V'); obtain ⟨p⟩ := hG' ⟨y, hyx⟩ z
      cases p with
      | nil => exact absurd rfl hz.symm
      | @cons _ w _ hdw _ =>
        exact (Nat.succ_le_of_lt hdw.degree_pos_left).trans
          (hω'_bd.degree_le_inducedWeight _)
    refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω, hω_bd, fun u v huv ↦ ?_⟩
    by_cases hux : u = x
    · rw [hux] at huv ⊢
      have hvy : v = y := by have hm : v ∈ G.neighborSet x := huv; rwa [hxN] at hm
      rw [hvy, hω_x, hω_y]; omega
    · by_cases hvx : v = x
      · rw [hvx] at huv ⊢
        have huy : u = y := by have hm : u ∈ G.neighborSet x := huv.symm; rwa [hxN] at hm
        rw [huy, hω_x, hω_y]; omega
      · by_cases huR₀ : ⟨u, hux⟩ ∈ R₀ <;> by_cases hvR₀ : ⟨v, hvx⟩ ∈ R₀
        · exact absurd (show (G.induce V').Adj ⟨u, hux⟩ ⟨v, hvx⟩ from huv)
            (hR₀_ind huR₀ hvR₀ (fun h ↦ huv.ne (congrArg Subtype.val h)))
        · exact fun h ↦ absurd (h ▸ (hpar u hux).mpr huR₀) ((hpar v hvx).not.mpr hvR₀)
        · exact fun h ↦ absurd (h.symm ▸ (hpar v hvx).mpr hvR₀) ((hpar u hux).not.mpr huR₀)
        · rw [hω_other u hux (fun h ↦ huR₀ (by subst h; exact hyR₀)),
            hω_other v hvx (fun h ↦ hvR₀ (by subst h; exact hyR₀))]
          exact hω'_col huv
  · let B : Set V := insert x B₀
    have hunion' : R ∪ B = Set.univ := by
      ext v; simp only [B, Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
      by_cases hvx : v = x
      · exact Or.inr (Or.inl hvx)
      · rcases (show v ∈ R ∪ B₀ by rw [hunion]; exact hvx) with h | h <;>
          [exact Or.inl h; exact Or.inr (Or.inr h)]
    have hBeven' : Even B.ncard := by
      rw [Set.ncard_insert_of_notMem hxB₀ (Set.toFinite B₀)]
      exact (Nat.not_even_iff_odd.mp hBeven).add_one
    have hconn' : (G.between R B).Connected := by
      refine @Connected.mk _ (G.between R B) (fun a b ↦ ?_) ⟨x⟩
      suffices hreach : ∀ v : V, (G.between R B).Reachable y v from
        (hreach a).symm.trans (hreach b)
      intro v; by_cases hvx : v = x
      · rw [hvx]; exact Adj.reachable ⟨hxy.symm, Or.inl ⟨hyR, Set.mem_insert x B₀⟩⟩
      · exact between_induce_reachable (Set.Subset.refl R) (Set.subset_insert x B₀)
          (hbetween_conn ⟨y, hyx⟩ ⟨v, hvx⟩).some.reachable
    exact hasVertexColoringWeighting_of_isGoodRBPartition
      (isGoodRBPartition_iff.mpr
        ⟨Set.disjoint_insert_right.mpr ⟨hxR, hdisj⟩, hunion', hR_ind, hconn', hBeven'⟩)

/-- Degree wrapper for `exists_edgeWeighting_of_deg_one` assuming `[Fintype V]` and
`[DecidableRel G.Adj]`. -/
theorem exists_edgeWeighting_of_degree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {x : V} (hx : G.degree x = 1) :
    G.HasVertexColoringWeighting 3 := by
  refine exists_edgeWeighting_of_deg_one hG (by rwa [Nat.card_eq_fintype_card]) ⟨x, ?_⟩
  rwa [← G.coe_neighborFinset x, Set.ncard_coe_finset, card_neighborFinset_eq_degree]

end DegreeOne

/-! ### 3. Adjacent Pair of Degree-2 Vertices Case -/

section PairDegreeTwo

/-- **Adjacent degree-`2` pair case:** if `x` and `y` are adjacent vertices of degree `2` whose
deletion leaves a connected graph `G[V \ {x, y}]`, then `G` admits a vertex-coloring
`3`-edge-weighting. -/
theorem exists_edgeWeighting_of_pair_deg_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (hconn'' : (G.induce ({x, y}ᶜ : Set V)).Connected)
    (hx : (G.neighborSet x).ncard = 2) (hy : (G.neighborSet y).ncard = 2) :
    G.HasVertexColoringWeighting 3 := by
  classical
  obtain ⟨z_x, hzx_ne, hzx, hxN⟩ := exists_other_neighbor_of_ncard_eq_two hxy hx
  obtain ⟨z_y, hzy_ne, hzy, hyN⟩ := exists_other_neighbor_of_ncard_eq_two hxy.symm hy
  let V'' : Set V := ({x, y}ᶜ : Set V)
  have hzxV'' : z_x ∈ V'' := not_or.mpr ⟨hzx.ne.symm, hzx_ne⟩
  have hzyV'' : z_y ∈ V'' := not_or.mpr ⟨hzy_ne, hzy.ne.symm⟩
  obtain ⟨R₀, hR₀_ind, hR₀_conn, hzxR₀⟩ :=
    exists_isIndepSet_between_connected_mem hconn'' ⟨z_x, hzxV''⟩
  let R : Set V := Subtype.val '' R₀; let B : Set V := Subtype.val '' R₀ᶜ
  have hRW : R ⊆ V'' := Subtype.coe_image_subset V'' R₀
  have hBW : B ⊆ V'' := Subtype.coe_image_subset V'' R₀ᶜ
  obtain ⟨hdisj, hunion, hR_ind, hbetween_conn⟩ := between_induce_image hR₀_ind hR₀_conn
  have hxR : x ∉ R := fun h ↦ hRW h (Set.mem_insert x {y})
  have hyR : y ∉ R := fun h ↦ hRW h (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hxB : x ∉ B := fun h ↦ hBW h (Set.mem_insert x {y})
  have hyB : y ∉ B := fun h ↦ hBW h (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hzxR : z_x ∈ R := ⟨⟨z_x, hzxV''⟩, hzxR₀, rfl⟩
  have hzy_nR_indep : z_y ∉ R → G.IsIndepSet (insert y R) := fun hzyR ↦ by
    rw [isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hR_ind, fun u huR _ ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩⟩
    · have hm : u ∈ G.neighborSet y := huv; rw [hyN] at hm
      rcases hm with rfl | rfl <;> [exact hxR huR; exact hzyR huR]
    · have hm : u ∈ G.neighborSet y := huv.symm; rw [hyN] at hm
      rcases hm with rfl | rfl <;> [exact hxR huR; exact hzyR huR]
  by_cases hBeven : Even B.ncard
  · by_cases hzyR : z_y ∈ R
    · -- Subcase 1: `|B|` is even and `z_y ∈ R`.
      let B' : Set V := insert x (insert y B)
      have hunion' : R ∪ B' = Set.univ := by
        ext v; simp only [B', Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
        by_cases hvx : v = x
        · exact Or.inr (Or.inl hvx)
        · by_cases hvy : v = y
          · exact Or.inr (Or.inr (Or.inl hvy))
          · rcases (show v ∈ R ∪ B by rw [hunion]; exact not_or.mpr ⟨hvx, hvy⟩) with h | h <;>
              [exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))]
      have hBeven' : Even B'.ncard := by
        rw [Set.ncard_insert_of_notMem (by simp [hxy.ne, hxB]) (Set.toFinite _),
          Set.ncard_insert_of_notMem hyB (Set.toFinite B)]
        exact hBeven.add ⟨1, rfl⟩
      have hconn' : (G.between R B').Connected := by
        refine @Connected.mk _ (G.between R B') (fun a b ↦ ?_) ⟨x⟩
        suffices hreach : ∀ v : V, (G.between R B').Reachable z_x v from
          (hreach a).symm.trans (hreach b)
        intro v
        have hB_sub : B ⊆ B' := (Set.subset_insert y B).trans (Set.subset_insert x (insert y B))
        by_cases hvx : v = x
        · rw [hvx]; exact Adj.reachable ⟨hzx.symm, Or.inl ⟨hzxR, Set.mem_insert x (insert y B)⟩⟩
        · by_cases hvy : v = y
          · rw [hvy]
            exact (between_induce_reachable (Set.Subset.refl R) hB_sub
              (hbetween_conn ⟨z_x, hzxV''⟩ ⟨z_y, hzyV''⟩).some.reachable).trans
              (Adj.reachable
                ⟨hzy.symm, Or.inl ⟨hzyR, Set.mem_insert_of_mem x (Set.mem_insert y B)⟩⟩)
          · exact between_induce_reachable (Set.Subset.refl R) hB_sub
              (hbetween_conn ⟨z_x, hzxV''⟩ ⟨v, not_or.mpr ⟨hvx, hvy⟩⟩).some.reachable
      exact hasVertexColoringWeighting_of_isGoodRBPartition
        (isGoodRBPartition_iff.mpr
          ⟨Set.disjoint_insert_right.mpr ⟨hxR, Set.disjoint_insert_right.mpr ⟨hyR, hdisj⟩⟩,
            hunion', hR_ind, hconn', hBeven'⟩)
    · -- Subcase 2: `|B|` is even and `z_y ∈ B`.
      have hzyB : z_y ∈ B := (show z_y ∈ R ∪ B by rwa [hunion]).resolve_left hzyR
      let R' : Set V := insert y R
      have hV''sub : V'' ⊆ ({x}ᶜ : Set V) :=
        Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (Set.mem_insert x {y}))
      have hR'sub : R' ⊆ ({x}ᶜ : Set V) := Set.insert_subset hxy.ne.symm (hRW.trans hV''sub)
      have hBsub : B ⊆ ({x}ᶜ : Set V) := hBW.trans hV''sub
      have hRB' : IsGoodRBPartition (G.induce ({x}ᶜ : Set V))
          (Subtype.val ⁻¹' R') (Subtype.val ⁻¹' B) := by
        rw [isGoodRBPartition_induce_iff hR'sub hBsub]
        refine ⟨Set.disjoint_insert_left.mpr ⟨hyB, hdisj⟩, ?_, hzy_nR_indep hzyR, ?_, hBeven⟩
        · ext v; simp only [R', Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff,
            Set.mem_singleton_iff]
          refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (· ▸ hxy.ne.symm) (fun r ↦ hR'sub (Or.inr r)))
            (fun b ↦ hBsub b), fun hvx ↦ ?_⟩
          by_cases hvy : v = y
          · exact Or.inl (Or.inl hvy)
          · rcases (show v ∈ R ∪ B by rw [hunion]; exact not_or.mpr ⟨hvx, hvy⟩) with h | h <;>
              [exact Or.inl (Or.inr h); exact Or.inr h]
        · refine @Connected.mk _ ((G.between R' B).induce ({x}ᶜ : Set V))
            (fun a b ↦ ?_) ⟨⟨y, hxy.ne.symm⟩⟩
          suffices hreach : ∀ u : ({x}ᶜ : Set V),
              ((G.between R' B).induce ({x}ᶜ : Set V)).Reachable ⟨z_y, hBsub hzyB⟩ u from
            (hreach a).symm.trans (hreach b)
          rintro ⟨u, hu⟩; by_cases huy : u = y
          · simp only [huy]; exact Adj.reachable ⟨hzy.symm, Or.inr ⟨hzyB, Set.mem_insert y R⟩⟩
          · exact between_induce_reachable_sub hV''sub (Set.subset_insert y R) (Set.Subset.refl B)
              (hbetween_conn ⟨z_y, hzyV''⟩ ⟨u, not_or.mpr ⟨hu, huy⟩⟩).some.reachable
      have hinterR' : G.neighborSet x ∩ R' = {y, z_x} := by
        ext v; simp only [Set.mem_inter_iff, mem_neighborSet, R', Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hxv, _⟩ ↦ by have hm : v ∈ G.neighborSet x := hxv; rwa [hxN] at hm, ?_⟩
        rintro (rfl | rfl) <;> [exact ⟨hxy, Or.inl rfl⟩; exact ⟨hzx, Or.inr hzxR⟩]
      exact exists_edgeWeighting_of_remaining_vertex (Set.union_subset hR'sub hBsub) hRB'
        (by rw [hinterR', Set.ncard_pair hzx_ne.symm])
        (Or.inl (by rw [hinterR', Set.ncard_pair hzx_ne.symm]; exact ⟨1, rfl⟩))
  · by_cases hzyR : z_y ∈ R
    · -- Subcase 4: `|B|` is odd and `z_y ∈ R`.
      let z_x'' : V'' := ⟨z_x, hzxV''⟩; let G'' := G.induce V''
      let Gtilde := auxGraph G V'' z_x''
      obtain ⟨ωtilde, hωtilde_bd, hωtilde_col, hpar_tilde⟩ :=
        exists_edgeWeighting_of_isGoodRBPartition
          (auxGraph_isGoodRBPartition hR₀_ind hR₀_conn hzxR₀ hBeven)
      let ω'' : G''.EdgeLabeling ℕ := ωtilde.pullback (auxSomeHom G V'' z_x'')
      have hω''_bd : ω''.IsKWeighting 3 := EdgeLabeling.isKWeighting_iff.mpr fun e ↦
        ⟨hωtilde_bd.one_le _, hωtilde_bd.le _⟩
      have hnone_odd : Odd (ωtilde ⟨s(none, some z_x''), Gtilde.mem_edgeSet.mpr rfl⟩) := by
        have hnot : (none : Option V'') ∉ Option.some '' R₀ :=
          fun ⟨_, _, h⟩ ↦ Option.some_ne_none _ h
        have hodd := Nat.not_even_iff_odd.mp ((hpar_tilde none).not.mpr hnot)
        rwa [auxGraph_inducedWeight_none] at hodd
      have hzx_odd : Odd (G''.inducedWeight ω'' z_x'') := by
        have hev : Even (Gtilde.inducedWeight ωtilde (some z_x'')) :=
          (hpar_tilde (some z_x'')).mpr ⟨z_x'', hzxR₀, rfl⟩
        rw [auxGraph_inducedWeight_some] at hev; simp only [↓reduceIte] at hev
        by_contra hnot
        exact (Nat.not_even_iff_odd.mpr ((Nat.not_odd_iff_even.mp hnot).add_odd hnone_odd)) hev
      have hpar_ne : ∀ {v : V''}, v ≠ z_x'' → (Even (G''.inducedWeight ω'' v) ↔ v ∈ R₀) :=
        fun {v} hv ↦ by
          have heq := auxGraph_inducedWeight_some z_x'' ωtilde v
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h)), add_zero] at heq
          rw [← heq, hpar_tilde (some _)]
          exact ⟨fun ⟨u, hu, he⟩ ↦ Option.some.inj he ▸ hu, fun hvR ↦ ⟨_, hvR, rfl⟩⟩
      let G₁ := G''.spanningCoe; let G₂ := pairAdjGraph G x y
      have hsup : G = G₁ ⊔ G₂ := eq_spanningCoe_induce_sup_pairAdjGraph G x y
      have hdisjG : Disjoint G₁.edgeSet G₂.edgeSet :=
        disjoint_edgeSet_spanningCoe_pairAdjGraph G x y
      let S_zx : ℕ := G''.inducedWeight ω'' z_x'' + 1 + (if z_x = z_y then 2 else 0)
      let c_xy : ℕ := if S_zx = 2 then 3 else 1
      let ω₂ : G₂.EdgeLabeling ℕ := fun e ↦
        if e.1 = s(x, z_x) then 1 else if e.1 = s(y, z_y) then 2 else c_xy
      have hω₂_xz : ω₂ ⟨s(x, z_x), G₂.mem_edgeSet.mpr ⟨hzx, Or.inl rfl⟩⟩ = 1 := by simp [ω₂]
      have hω₂_yz : ω₂ ⟨s(y, z_y), G₂.mem_edgeSet.mpr ⟨hzy, Or.inr (Or.inl rfl)⟩⟩ = 2 := by
        have hne : s(y, z_y) ≠ s(x, z_x) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hxy.ne.symm h'
          · exact hzy_ne h'
        simp [ω₂, hne]
      have hω₂_xy : ω₂ ⟨s(x, y), G₂.mem_edgeSet.mpr ⟨hxy, Or.inl rfl⟩⟩ = c_xy := by
        have hne1 : s(x, y) ≠ s(x, z_x) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            [exact hzx_ne h'.symm; exact hxy.ne h'.symm]
        have hne2 : s(x, y) ≠ s(y, z_y) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            [exact hxy.ne h'; exact hzy_ne h'.symm]
        simp [ω₂, hne1, hne2]
      let ω : G.EdgeLabeling ℕ := EdgeLabeling.glue hsup hdisjG ω''.liftSpanningCoe ω₂
      have hω_bd : ω.IsKWeighting 3 := by
        rw [EdgeLabeling.isKWeighting_glue_iff, EdgeLabeling.isKWeighting_liftSpanningCoe_iff]
        refine ⟨hω''_bd, EdgeLabeling.isKWeighting_iff.mpr fun e ↦ ?_⟩
        dsimp only [ω₂, c_xy]; split_ifs <;> omega
      have hG₂_w : ∀ v : V, G₂.inducedWeight ω₂ v =
          (if v = x ∨ v = y then c_xy else 0) + (if v = x ∨ v = z_x then 1 else 0) +
            (if v = y ∨ v = z_y then 2 else 0) := fun v ↦ by
        rw [pairAdjGraph_inducedWeight hxy hzx hzy hzx_ne hzy_ne hxN hyN ω₂ v,
          hω₂_xy, hω₂_xz, hω₂_yz]
      have hω_x : G.inducedWeight ω x = c_xy + 1 := by
        rw [inducedWeight_glue,
          inducedWeight_liftSpanningCoe_of_notMem ω'' (fun h ↦ h (Set.mem_insert x {y})),
          zero_add, hG₂_w x]; simp [hxy.ne, hzy_ne.symm]
      have hω_y : G.inducedWeight ω y = c_xy + 2 := by
        rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_notMem ω''
            (fun h ↦ h (Set.mem_insert_of_mem x (Set.mem_singleton y))),
          zero_add, hG₂_w y]; simp [hxy.ne.symm, hzx_ne.symm]
      have hω_x_even : Even (G.inducedWeight ω x) := by
        rw [hω_x]; dsimp only [c_xy]; split_ifs <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
      have hω_y_odd : Odd (G.inducedWeight ω y) := by
        rw [hω_y]; dsimp only [c_xy]; split_ifs <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
      have hω_compl : ∀ (v : V) (hv : v ∈ V''), G.inducedWeight ω v =
          G''.inducedWeight ω'' ⟨v, hv⟩ + (if v = z_x then 1 else 0) +
            (if v = z_y then 2 else 0) := fun v hv ↦ by
        have hvx : v ≠ x := fun h ↦ hv (h ▸ Set.mem_insert x {y})
        have hvy : v ≠ y := fun h ↦
          hv (by rw [h]; exact Set.mem_insert_of_mem x (Set.mem_singleton y))
        rw [inducedWeight_glue, inducedWeight_liftSpanningCoe_of_mem ω'' hv, hG₂_w v]
        simp [hvx, hvy, add_assoc]
      have hω_zx : G.inducedWeight ω z_x = S_zx := by simpa [S_zx] using hω_compl z_x hzxV''
      have hω_V''_par : ∀ (v : V) (hv : v ∈ V''), Even (G.inducedWeight ω v) ↔ ⟨v, hv⟩ ∈ R₀ :=
        fun v hv ↦ by
          rw [hω_compl v hv]
          by_cases hvzx : v = z_x
          · subst hvzx; simp only [↓reduceIte]
            have h1 : Even (G''.inducedWeight ω'' z_x'' + 1) := hzx_odd.add_odd ⟨0, rfl⟩
            refine ⟨fun _ ↦ hzxR₀, fun _ ↦ ?_⟩
            split_ifs <;> [exact h1.add ⟨1, rfl⟩; exact h1.add ⟨0, rfl⟩]
          · simp only [hvzx, ↓reduceIte, add_zero]
            have hiff := hpar_ne (fun h ↦ hvzx (congrArg Subtype.val h) : (⟨v, hv⟩ : V'') ≠ z_x'')
            by_cases hvzy : v = z_y
            · subst hvzy; simp only [↓reduceIte, Nat.even_add]
              exact ⟨fun h ↦ hiff.mp (h.mpr ⟨1, rfl⟩),
                fun h ↦ ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ hiff.mpr h⟩⟩
            · simp only [hvzy, ↓reduceIte, add_zero, hiff]
      have hω_B_eq : ∀ (v : V) (hv : v ∈ V''), (⟨v, hv⟩ : V'') ∉ R₀ →
          G.inducedWeight ω v = Gtilde.inducedWeight ωtilde (some ⟨v, hv⟩) := fun v hv hvR₀ ↦ by
        have hvzx : v ≠ z_x := fun h ↦ hvR₀ (by subst h; exact hzxR₀)
        have hvzy : v ≠ z_y := fun h ↦ hvR₀ <| by
          obtain ⟨u, hu, heq⟩ := hzyR
          exact (Subtype.ext (heq.trans h.symm) : u = ⟨v, hv⟩) ▸ hu
        have heq := auxGraph_inducedWeight_some z_x'' ωtilde ⟨v, hv⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hvzx (congrArg Subtype.val h))),
          add_zero] at heq
        rw [hω_compl v hv, ite_eq_right_iff.mpr (fun h ↦ False.elim (hvzx h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hvzy h)), add_zero, add_zero, heq]
      have hcol_aux : ∀ {a b : V}, G.Adj a b → (a = x ∨ a = y ∨ a ∈ R) →
          G.inducedWeight ω a ≠ G.inducedWeight ω b := fun {a b} hab ha ↦ by
        rcases ha with rfl | rfl | haR
        · by_cases hby : b = y
          · exact fun h ↦ (Nat.not_even_iff_odd.mpr hω_y_odd) (hby ▸ h ▸ hω_x_even)
          · have hbz : b = z_x := by
              rw [← mem_neighborSet, hxN] at hab
              rcases hab with rfl | rfl
              · exact absurd rfl hby
              · rfl
            rw [hbz, hω_x, hω_zx]; dsimp only [c_xy]; split_ifs <;> omega
        · by_cases hbx : b = x
          · exact fun h ↦ by
              rw [hbx] at h; exact (Nat.not_even_iff_odd.mpr hω_y_odd) (h ▸ hω_x_even)
          · have hbz : b = z_y := by
              rw [← mem_neighborSet, hyN] at hab
              rcases hab with rfl | rfl
              · exact absurd rfl hbx
              · rfl
            obtain ⟨u, hu, heq⟩ := hzyR
            have hev : Even (G.inducedWeight ω b) :=
              hbz ▸ (hω_V''_par z_y hzyV'').mpr ((Subtype.ext heq : u = ⟨z_y, hzyV''⟩) ▸ hu)
            exact fun h ↦ (Nat.not_even_iff_odd.mpr hω_y_odd) (h ▸ hev)
        · have haV'' : a ∈ V'' := hRW haR; obtain ⟨u, hu, heq⟩ := haR
          have ha_ev : Even (G.inducedWeight ω a) :=
            (hω_V''_par a haV'').mpr ((Subtype.ext heq : u = ⟨a, haV''⟩) ▸ hu)
          by_cases hbx : b = x
          · have haz : a = z_x := by
              have hm : a ∈ G.neighborSet x := hbx ▸ hab.symm; rw [hxN] at hm
              exact (Set.mem_insert_iff.mp hm).resolve_left fun h ↦ hyR (h ▸ ⟨u, hu, heq⟩)
            rw [hbx, haz, hω_x, hω_zx]; dsimp only [c_xy]; split_ifs <;> omega
          · by_cases hby : b = y
            · exact fun h ↦ (Nat.not_even_iff_odd.mpr hω_y_odd) (hby ▸ h.symm ▸ ha_ev)
            · have hbV'' : b ∈ V'' := not_or.mpr ⟨hbx, hby⟩
              by_cases hbR₀ : ⟨b, hbV''⟩ ∈ R₀
              · exact absurd (show G''.Adj ⟨a, haV''⟩ ⟨b, hbV''⟩ from hab)
                  (hR₀_ind ((Subtype.ext heq : u = ⟨a, haV''⟩) ▸ hu) hbR₀
                    (fun h ↦ hab.ne (congrArg Subtype.val h)))
              · exact fun h ↦ absurd (h ▸ ha_ev) ((hω_V''_par b hbV'').not.mpr hbR₀)
      refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω, hω_bd, fun u v huv ↦ ?_⟩
      by_cases hu : u = x ∨ u = y ∨ u ∈ R
      · exact hcol_aux huv hu
      · by_cases hv : v = x ∨ v = y ∨ v ∈ R
        · exact (hcol_aux huv.symm hv).symm
        · have huV'' : u ∈ V'' :=
            not_or.mpr ⟨fun h ↦ hu (Or.inl h), fun h ↦ hu (Or.inr (Or.inl h))⟩
          have hvV'' : v ∈ V'' :=
            not_or.mpr ⟨fun h ↦ hv (Or.inl h), fun h ↦ hv (Or.inr (Or.inl h))⟩
          have huR₀ : ⟨u, huV''⟩ ∉ R₀ := fun h ↦ hu (Or.inr (Or.inr ⟨⟨u, huV''⟩, h, rfl⟩))
          have hvR₀ : ⟨v, hvV''⟩ ∉ R₀ := fun h ↦ hv (Or.inr (Or.inr ⟨⟨v, hvV''⟩, h, rfl⟩))
          rw [hω_B_eq u huV'' huR₀, hω_B_eq v hvV'' hvR₀]
          exact hωtilde_col (show Gtilde.Adj (some ⟨u, huV''⟩) (some ⟨v, hvV''⟩) from huv)
    · -- Subcase 3: `|B|` is odd and `z_y ∈ B`.
      have hzyB : z_y ∈ B := (show z_y ∈ R ∪ B by rwa [hunion]).resolve_left hzyR
      let R' : Set V := insert y R; let B' : Set V := insert x B
      have hdisj' : Disjoint R' B' := Set.disjoint_insert_left.mpr
        ⟨fun h ↦ (Set.mem_insert_iff.mp h).elim hxy.ne.symm hyB,
          Set.disjoint_insert_right.mpr ⟨hxR, hdisj⟩⟩
      have hunion' : R' ∪ B' = Set.univ := by
        ext v; simp only [R', B', Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
        by_cases hvx : v = x
        · exact Or.inr (Or.inl hvx)
        · by_cases hvy : v = y
          · exact Or.inl (Or.inl hvy)
          · rcases (show v ∈ R ∪ B by rw [hunion]; exact not_or.mpr ⟨hvx, hvy⟩) with h | h <;>
              [exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]
      have hBeven' : Even B'.ncard := by
        rw [Set.ncard_insert_of_notMem hxB (Set.toFinite B)]
        exact (Nat.not_even_iff_odd.mp hBeven).add_one
      have hconn' : (G.between R' B').Connected := by
        refine @Connected.mk _ (G.between R' B') (fun a b ↦ ?_) ⟨x⟩
        suffices hreach : ∀ v : V, (G.between R' B').Reachable z_x v from
          (hreach a).symm.trans (hreach b)
        intro v; by_cases hvx : v = x
        · rw [hvx]; exact Adj.reachable ⟨hzx.symm, Or.inl ⟨Or.inr hzxR, Set.mem_insert x B⟩⟩
        · by_cases hvy : v = y
          · rw [hvy]
            exact (between_induce_reachable (Set.subset_insert y R) (Set.subset_insert x B)
              (hbetween_conn ⟨z_x, hzxV''⟩ ⟨z_y, hzyV''⟩).some.reachable).trans
              (Adj.reachable
                ⟨hzy.symm, Or.inr ⟨Set.mem_insert_of_mem x hzyB, Set.mem_insert y R⟩⟩)
          · exact between_induce_reachable (Set.subset_insert y R) (Set.subset_insert x B)
              (hbetween_conn ⟨z_x, hzxV''⟩ ⟨v, not_or.mpr ⟨hvx, hvy⟩⟩).some.reachable
      exact hasVertexColoringWeighting_of_isGoodRBPartition
        (isGoodRBPartition_iff.mpr ⟨hdisj', hunion', hzy_nR_indep hzyR, hconn', hBeven'⟩)

/-- Degree wrapper for `exists_edgeWeighting_of_pair_deg_two` assuming `[Fintype V]` and
`[DecidableRel G.Adj]`. -/
theorem exists_edgeWeighting_of_pair_degree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hconn'' : (G.induce ({x, y}ᶜ : Set V)).Connected)
    (hx : G.degree x = 2) (hy : G.degree y = 2) :
    G.HasVertexColoringWeighting 3 := by
  refine exists_edgeWeighting_of_pair_deg_two hxy hconn'' ?_ ?_
  · rwa [← G.coe_neighborFinset x, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  · rwa [← G.coe_neighborFinset y, Set.ncard_coe_finset, card_neighborFinset_eq_degree]

end PairDegreeTwo

/-! ### 4. Combined Low-Degree Reduction and Concrete `[Nontrivial]` Witnesses -/

section CombinedAndWitnesses

/-- **Combined low-degree reduction:** any finite connected simple graph on at least `3` vertices
that either has a vertex of degree `1` or has an adjacent pair of degree-`2` vertices whose
deletion leaves a connected graph admits a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_deg_one_or_pair_deg_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 3 ≤ Nat.card V)
    (hlow : (∃ x : V, (G.neighborSet x).ncard = 1) ∨
      (∃ x y : V, G.Adj x y ∧ (G.induce ({x, y}ᶜ : Set V)).Connected ∧
        (G.neighborSet x).ncard = 2 ∧ (G.neighborSet y).ncard = 2)) :
    G.HasVertexColoringWeighting 3 := by
  rcases hlow with hdeg1 | ⟨x, y, hxy, hconn'', hx, hy⟩
  · exact exists_edgeWeighting_of_deg_one hG hcard hdeg1
  · exact exists_edgeWeighting_of_pair_deg_two hxy hconn'' hx hy

/-- Positive `[Nontrivial]` witness for the degree-`1` case on `pathGraph 3`. -/
theorem hasVertexColoringWeighting_pathGraph_three_deg_one :
    (pathGraph 3).HasVertexColoringWeighting 3 :=
  exists_edgeWeighting_of_degree_eq_one
    (isTree_pathGraph.mpr (by decide)).connected (by decide) (x := (0 : Fin 3))
    (by rw [← card_neighborFinset_eq_degree]; decide)

/-- Positive `[Nontrivial]` witness for the degree-`2` pair case with `z_x = z_y` on
`⊤ : SimpleGraph (Fin 3)`. -/
theorem hasVertexColoringWeighting_top_fin3_pair_deg_two :
    (⊤ : SimpleGraph (Fin 3)).HasVertexColoringWeighting 3 := by
  refine exists_edgeWeighting_of_pair_degree_eq_two (x := (0 : Fin 3)) (y := (1 : Fin 3))
    (by decide) ?_ (by rw [← card_neighborFinset_eq_degree]; decide)
    (by rw [← card_neighborFinset_eq_degree]; decide)
  refine @Connected.mk _ ((⊤ : SimpleGraph (Fin 3)).induce ({(0 : Fin 3), 1}ᶜ : Set (Fin 3)))
    (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_) ⟨⟨2, by decide⟩⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- Positive `[Nontrivial]` witness for the degree-`2` pair case on `cycleGraph 4`. -/
theorem hasVertexColoringWeighting_cycleGraph_four :
    (cycleGraph 4).HasVertexColoringWeighting 3 := by
  refine exists_edgeWeighting_of_pair_degree_eq_two (x := (0 : Fin 4)) (y := (1 : Fin 4))
    (by decide) ?_ (by rw [← card_neighborFinset_eq_degree]; decide)
    (by rw [← card_neighborFinset_eq_degree]; decide)
  let V'' : Set (Fin 4) := ({(0 : Fin 4), 1}ᶜ : Set (Fin 4))
  let G'' := (cycleGraph 4).induce V''
  refine @Connected.mk _ G'' (fun a b ↦ ?_) ⟨⟨2, by decide⟩⟩
  suffices hreach : ∀ w : V'', G''.Reachable ⟨2, by decide⟩ w from
    (hreach a).symm.trans (hreach b)
  rintro ⟨w, hw⟩; fin_cases w
  · exact absurd (Set.mem_insert 0 {1}) hw
  · exact absurd (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)) hw
  · exact Reachable.refl _
  · exact Adj.reachable (show (cycleGraph 4).Adj 2 3 from by decide)

/-- Positive `[Nontrivial]` witness for the odd-`|B|` / `z_y ∈ R` auxiliary-graph subcase on
`cycleGraph 5` (`x = 0`, `y = 1`, `z_x = 4`, `z_y = 2`). -/
theorem hasVertexColoringWeighting_cycleGraph_five_aux :
    (cycleGraph 5).HasVertexColoringWeighting 3 ∧
      ∀ R₀ : Set ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)),
        ((cycleGraph 5).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).IsIndepSet R₀ →
        (((cycleGraph 5).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).between R₀ R₀ᶜ).Connected →
        (⟨4, by decide⟩ : ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))) ∈ R₀ →
        Odd (Subtype.val '' R₀ᶜ : Set (Fin 5)).ncard ∧
          (2 : Fin 5) ∈ (Subtype.val '' R₀ : Set (Fin 5)) := by
  let V'' : Set (Fin 5) := ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))
  let G'' := (cycleGraph 5).induce V''
  have h23 : G''.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by decide
  have h34 : G''.Adj ⟨3, by decide⟩ ⟨4, by decide⟩ := by decide
  have hconn'' : G''.Connected := by
    refine @Connected.mk _ G'' (fun a b ↦ ?_) ⟨⟨2, by decide⟩⟩
    suffices hreach : ∀ w : V'', G''.Reachable ⟨2, by decide⟩ w from
      (hreach a).symm.trans (hreach b)
    rintro ⟨w, hw⟩; fin_cases w
    · exact absurd (Set.mem_insert 0 {1}) hw
    · exact absurd (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)) hw
    · exact Reachable.refl _
    · exact Adj.reachable h23
    · exact (Adj.reachable h23).trans (Adj.reachable h34)
  refine ⟨exists_edgeWeighting_of_pair_degree_eq_two (x := (0 : Fin 5)) (y := (1 : Fin 5))
    (by decide) hconn'' (by rw [← card_neighborFinset_eq_degree]; decide)
    (by rw [← card_neighborFinset_eq_degree]; decide), ?_⟩
  intro R₀ hR₀_ind hR₀_conn h4
  have h3_not : (⟨3, by decide⟩ : V'') ∉ R₀ := fun h3 ↦ hR₀_ind h3 h4 (by decide) h34
  have h2 : (⟨2, by decide⟩ : V'') ∈ R₀ := by
    by_contra h2_not
    have hne : (⟨2, by decide⟩ : V'') ≠ ⟨4, by decide⟩ := by decide
    obtain ⟨p⟩ := hR₀_conn ⟨2, by decide⟩ ⟨4, by decide⟩
    have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
    rcases hadj.2 with ⟨h2R, _⟩ | ⟨_, hpR⟩
    · exact h2_not h2R
    · have hp_adj : G''.Adj ⟨2, by decide⟩ p.snd := hadj.1
      rcases hp_eq : p.snd with ⟨w, hw⟩; rw [hp_eq] at hp_adj hpR
      fin_cases w
      · exact absurd (Set.mem_insert 0 {1}) hw
      · exact absurd (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)) hw
      · exact absurd rfl hp_adj.ne
      · exact h3_not hpR
      · exact absurd (show (cycleGraph 5).Adj 2 4 from hp_adj) (by decide)
  have hR₀c : (Subtype.val '' R₀ᶜ : Set (Fin 5)) = {3} := by
    ext v; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨w, hw⟩, hwR₀, heq⟩ ↦ ?_, fun h ↦ ⟨⟨3, by decide⟩, h3_not, h.symm⟩⟩
    fin_cases w
    · exact absurd (Set.mem_insert 0 {1}) hw
    · exact absurd (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)) hw
    · exact absurd h2 hwR₀
    · exact heq.symm
    · exact absurd h4 hwR₀
  exact ⟨by rw [hR₀c, Set.ncard_singleton]; exact ⟨0, rfl⟩, ⟨⟨2, by decide⟩, h2, rfl⟩⟩

end CombinedAndWitnesses

end Papers.arxiv_2303_02611
