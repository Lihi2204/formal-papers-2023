module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.EMD

/-!
# Dynamic Programming Transition for Join Nodes (`arXiv:2303.10646`, Section 3.2.2)

This module formalizes Section 3.2.2 (`compatible_pair`, `calcul_pair_ineq1`, `calcul_pair_ineq2`,
`node_pair_main`) of Bousquet–Deschamps–Parreau (`arXiv:2303.10646`):

- `resolve_dec_join`: specialization of Corollary `resolve_dec` to `NiceCliqueTree.join l r` via
  clique-separator isometry and `IsNiceCliqueTreeOf.toIsNiceCliqueTreeDecomp_join`.
- `JoinCompat` (repaired Definition `compatible_pair`, `main.tex:432-449`, restricting `(J5)` to
  vertices strictly outside the shared bag `X_i` so `1 ≤ d(x, X_i), d(y, X_i) ≤ 2`).
- **Lemma `calcul_pair_ineq1`** (`main.tex:463-486`): `isEMDSolution_join_of_compat` and
  `emdDim_join_le`.
- **Lemma `calcul_pair_ineq2`** (`main.tex:487-532`): `exists_joinCompat_of_isEMDSolution` and
  `emdDim_join_ge`.
- **Lemma `node_pair_main`** (`main.tex:457-460`): `emdDim_join_eq`.
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

/-! ### Join-node specialization of Corollary `resolve_dec` -/

section JoinResolveDec

variable {V : Type*} [DecidableEq V]

private def restrictTree {G : SimpleGraph V} {s : Finset V} :
    (t : NiceCliqueTree V) → t.LocalValid G → t.subtreeVerts ⊆ s → NiceCliqueTree {x : V // x ∈ s}
  | .leaf v, _, h => .leaf ⟨v, h (Finset.mem_singleton_self v)⟩
  | .introduce v c, hval, h =>
      .introduce ⟨v, h (Finset.mem_insert_self v _)⟩
        (restrictTree c hval.2.2 ((Finset.subset_insert v _).trans h))
  | .forget v c, hval, h =>
      .forget ⟨v, h (c.bag_subset_subtreeVerts hval.1)⟩ (restrictTree c hval.2.2 h)
  | .join l r, hval, h =>
      .join (restrictTree l hval.2.2.1 (Finset.subset_union_left.trans h))
        (restrictTree r hval.2.2.2 (Finset.subset_union_right.trans h))

private lemma mem_bag_restrictTree {G : SimpleGraph V} {s : Finset V} {t : NiceCliqueTree V}
    (hval : t.LocalValid G) (hs : t.subtreeVerts ⊆ s) (x : {v : V // v ∈ s}) :
    x ∈ (restrictTree t hval hs).bag ↔ x.1 ∈ t.bag := by
  induction t with
  | leaf v => simp [restrictTree, Subtype.ext_iff]
  | introduce v c ih =>
    simp only [restrictTree, NiceCliqueTree.bag_introduce, Finset.mem_insert, Subtype.ext_iff]
    rw [ih]
  | forget v c ih =>
    simp only [NiceCliqueTree.subtreeVerts_forget] at hs
    simp only [restrictTree, NiceCliqueTree.bag_forget, Finset.mem_erase]
    rw [ne_eq, Subtype.ext_iff, ih hval.2.2 hs]
  | join l r ihl _ =>
    simp only [restrictTree, NiceCliqueTree.bag_join]
    exact ihl hval.2.2.1 _

private lemma mem_subtreeVerts_restrictTree {G : SimpleGraph V} {s : Finset V}
    {t : NiceCliqueTree V} (hval : t.LocalValid G) (hs : t.subtreeVerts ⊆ s)
    (x : {v : V // v ∈ s}) :
    x ∈ (restrictTree t hval hs).subtreeVerts ↔ x.1 ∈ t.subtreeVerts := by
  induction t with
  | leaf v => simp [restrictTree, Subtype.ext_iff]
  | introduce v c ih =>
    simp only [restrictTree, NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert,
      Subtype.ext_iff]
    rw [ih]
  | forget v c ih =>
    simp only [restrictTree, NiceCliqueTree.subtreeVerts_forget]
    exact ih hval.2.2 _
  | join l r ihl ihr =>
    simp only [restrictTree, NiceCliqueTree.subtreeVerts_join, Finset.mem_union]
    rw [ihl, ihr]

private lemma localValid_restrictTree {G : SimpleGraph V} {s : Finset V} {t : NiceCliqueTree V}
    (hval : t.LocalValid G) (hs : t.subtreeVerts ⊆ s) :
    (restrictTree t hval hs).LocalValid (G.induce (s : Set V)) := by
  induction t with
  | leaf v => trivial
  | introduce v c ih =>
    obtain ⟨hv_not, hv_adj, hc⟩ := hval
    refine ⟨?_, ?_, ih hc _⟩
    · rw [mem_subtreeVerts_restrictTree]; exact hv_not
    · intro u hu
      rw [mem_bag_restrictTree] at hu
      exact hv_adj u.1 hu
  | forget v c ih =>
    obtain ⟨hv_bag, hcard, hc⟩ := hval
    refine ⟨(mem_bag_restrictTree hc _ _).mpr hv_bag, ?_, ih hc _⟩
    have hcard_eq : (restrictTree c hc hs).bag.card = c.bag.card := by
      have hmap : (restrictTree c hc hs).bag.map ⟨Subtype.val, Subtype.val_injective⟩ = c.bag := by
        ext y
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (mem_bag_restrictTree hc hs x).mp hx
        · intro hy
          exact ⟨⟨y, hs (c.bag_subset_subtreeVerts hy)⟩,
            (mem_bag_restrictTree hc hs _).mpr hy, rfl⟩
      rw [← hmap, Finset.card_map]
    omega
  | join l r ihl ihr =>
    obtain ⟨hbag, hdisj, hl, hr⟩ := hval
    refine ⟨?_, ?_, ihl hl _, ihr hr _⟩
    · ext x
      rw [mem_bag_restrictTree, mem_bag_restrictTree, hbag]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_sdiff, mem_subtreeVerts_restrictTree, mem_bag_restrictTree] at hx1
      rw [mem_subtreeVerts_restrictTree] at hx2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr hx1) hx2

private lemma coversPair_restrictTree {G : SimpleGraph V} {s : Finset V} {t : NiceCliqueTree V}
    (hval : t.LocalValid G) (hs : t.subtreeVerts ⊆ s) {u w : {v : V // v ∈ s}}
    (h : t.CoversPair u.1 w.1) : (restrictTree t hval hs).CoversPair u w := by
  induction t with
  | leaf v =>
    exact ⟨(mem_bag_restrictTree hval hs u).mpr h.1, (mem_bag_restrictTree hval hs w).mpr h.2⟩
  | introduce v c ih =>
    rcases h with ⟨hu, hw⟩ | hc
    · exact Or.inl ⟨(mem_bag_restrictTree hval hs u).mpr hu,
        (mem_bag_restrictTree hval hs w).mpr hw⟩
    · exact Or.inr (ih hval.2.2 _ hc)
  | forget v c ih =>
    rcases h with ⟨hu, hw⟩ | hc
    · exact Or.inl ⟨(mem_bag_restrictTree hval hs u).mpr hu,
        (mem_bag_restrictTree hval hs w).mpr hw⟩
    · exact Or.inr (ih hval.2.2 _ hc)
  | join l r ihl ihr =>
    rcases h with ⟨hu, hw⟩ | hl | hr
    · exact Or.inl ⟨(mem_bag_restrictTree hval hs u).mpr hu,
        (mem_bag_restrictTree hval hs w).mpr hw⟩
    · exact Or.inr (Or.inl (ihl hval.2.2.1 _ hl))
    · exact Or.inr (Or.inr (ihr hval.2.2.2 _ hr))

omit [DecidableEq V] in
private lemma sector_eq_connectedComponent_supp {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {root c : I} (hc : hT.IsChild root root c) :
    hT.sector root c =
      Subtype.val '' ((T.induce {root}ᶜ).connectedComponentMk ⟨c, hc.ne.symm⟩).supp := by
  ext i
  constructor
  · intro hi
    have hi_ne : i ≠ root := fun h ↦ hT.notMem_sector_of_isChild hc (h ▸ hi)
    have h1 : (hT.uniquePath root c).append (hT.uniquePath c i) = hT.uniquePath root i :=
      hT.uniquePath_append_of_mem_support hi
    have hroot_not : root ∉ (hT.uniquePath c i).support := by
      intro hmem
      have hnod := (hT.uniquePath_isPath root i).support_nodup
      rw [← h1, Walk.support_append] at hnod
      have htail : root ∈ (hT.uniquePath c i).support.tail := by
        cases hp' : hT.uniquePath c i with
        | nil => rw [hp', Walk.support_nil, List.mem_singleton] at hmem; exact (hc.ne hmem).elim
        | cons _ q' =>
          rw [hp', Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | h'
          · exact (hc.ne rfl).elim
          · simpa using h'
      exact (List.nodup_append.mp hnod).2.2 root (Walk.start_mem_support _) root htail rfl
    have hreach : (T.induce {root}ᶜ).Reachable ⟨c, hc.ne.symm⟩ ⟨i, hi_ne⟩ := by
      have hwalk : ∀ (u w : I) (p : T.Walk u w), root ∉ p.support →
          ∀ (hu : u ≠ root) (hw : w ≠ root), (T.induce {root}ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
        intro u w p hp hu hw
        induction p with
        | nil => exact Reachable.refl _
        | @cons u₁ u₂ u₃ hadj q ih =>
          have hu₂ : u₂ ≠ root := fun h ↦ hp (by
            rw [Walk.support_cons]
            exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support q))
          have hq : root ∉ q.support := fun h ↦
            hp (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h)
          have hadj' : (T.induce {root}ᶜ).Adj ⟨u₁, hu⟩ ⟨u₂, hu₂⟩ := hadj
          exact (Adj.reachable hadj').trans (ih hq hu₂ hw)
      exact hwalk c i (hT.uniquePath c i) hroot_not hc.ne.symm hi_ne
    exact ⟨⟨i, hi_ne⟩, ConnectedComponent.eq.mpr hreach.symm, rfl⟩
  · classical
    rintro ⟨⟨i, hi_ne⟩, hcomp, rfl⟩
    have hreach : (T.induce {root}ᶜ).Reachable ⟨c, hc.ne.symm⟩ ⟨i, hi_ne⟩ :=
      (ConnectedComponent.eq.mp hcomp).symm
    obtain ⟨p⟩ := hreach
    let emb : T.induce {root}ᶜ →g T := { toFun := Subtype.val, map_rel' := id }
    let q := (p.map emb).toPath
    have hroot_not : root ∉ q.val.support := by
      intro hmem
      have hm := (p.map emb).support_toPath_subset_support hmem
      rw [Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨v, -, hv⟩
      exact v.2 hv
    have hpath : (Walk.cons hc.adj q.val).IsPath := Walk.IsPath.cons q.property hroot_not
    have heq := hT.uniquePath_eq_of_isPath hpath
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_def]
    change c ∈ (hT.uniquePath root (emb ⟨i, hi_ne⟩)).support
    rw [← heq, Walk.support_cons]
    exact List.mem_cons_of_mem _ (Walk.start_mem_support _)

/-- **Join-node specialization of Corollary `resolve_dec`**: in a connected graph `G` with a
join subtree `NiceCliqueTree.join l r` satisfying `SubtreeSpec G (.join l r)` and common bag
`K = l.bag`, if every pair `(u, v) ∈ l.subtreeVerts × r.subtreeVerts` with `d(u, K) ≤ 2` and
`d(v, K) ≤ 2` is resolved by `S ⊆ (l.join r).subtreeVerts` or by a shift-invariant external
relation `R`, then every pair `(u, v) ∈ l.subtreeVerts × r.subtreeVerts` with
`|d(u, K) - d(v, K)| ≤ 1` is resolved by `S` or `R`. -/
theorem resolve_dec_join {G : SimpleGraph V} (hG : G.Connected) {l r : NiceCliqueTree V}
    (hSpec : SubtreeSpec G (.join l r))
    {S : Set V} (hS : S ⊆ ((NiceCliqueTree.join l r).subtreeVerts : Set V))
    {R : V → V → Prop}
    (hR_shift : ∀ x y x' y',
      (∀ u ∈ (l.bag : Set V), G.dist x u = G.dist x' u + 1 ∧ G.dist y u = G.dist y' u + 1) →
      R x' y' → R x y)
    (hbase : ∀ u v, u ∈ l.subtreeVerts → v ∈ r.subtreeVerts → u ≠ v →
      distToSet G u (l.bag : Set V) ≤ 2 → distToSet G v (l.bag : Set V) ≤ 2 →
      SetResolves G S u v ∨ R u v) :
    ∀ u v, u ∈ l.subtreeVerts → v ∈ r.subtreeVerts → u ≠ v →
      distToSet G u (l.bag : Set V) ≤ distToSet G v (l.bag : Set V) + 1 →
      distToSet G v (l.bag : Set V) ≤ distToSet G u (l.bag : Set V) + 1 →
      SetResolves G S u v ∨ R u v := by
  let A : Finset V := (NiceCliqueTree.join l r).subtreeVerts
  let G' := G.induce (A : Set V)
  have hKA : (l.bag : Set V) ⊆ (A : Set V) := by
    intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (l.bag_subset_subtreeVerts hx))
  have hKcl : G.IsClique (l.bag : Set V) := hSpec.1.bag_isClique
  have hKne : (l.bag : Set V).Nonempty := Finset.coe_nonempty.mpr hSpec.1.bag_nonempty
  have hno : ∀ ⦃u w : V⦄, u ∈ (A : Set V) \ (l.bag : Set V) → w ∉ (A : Set V) → ¬ G.Adj u w := by
    intro u w hu hw
    exact hSpec.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hu.1, Finset.mem_coe.not.mp hu.2⟩)
      (Finset.mem_coe.not.mp hw)
  have hG' : G'.Connected :=
    connected_induce_of_clique_sep hG hKA hKcl (hKne.mono hKA) hno
  have hdist_eq : ∀ (x y : {v : V // v ∈ A}), G'.dist x y = G.dist x.1 y.1 :=
    fun x y ↦ dist_induce_eq_dist_of_clique_sep hG hKA hKcl hno x.2 y.2
  let l' := restrictTree (s := A) l hSpec.1.2.2.1 Finset.subset_union_left
  let r' := restrictTree (s := A) r hSpec.1.2.2.2 Finset.subset_union_right
  have ht'_of : (NiceCliqueTree.join l' r').IsNiceCliqueTreeOf G' := by
    refine ⟨localValid_restrictTree hSpec.1 Finset.Subset.rfl, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_univ, iff_true]
      exact (mem_subtreeVerts_restrictTree hSpec.1 Finset.Subset.rfl x).mpr x.2
    · intro x y hadj
      exact coversPair_restrictTree hSpec.1 Finset.Subset.rfl (hSpec.2.2 x.2 y.2 hadj)
  obtain ⟨tree, X', hNice, c₁, c₂, hc₁, hc₂, hc_ne, hXroot, hU₁, hU₂⟩ :=
    ht'_of.toIsNiceCliqueTreeDecomp_join
  let root : Fin (NiceCliqueTree.join l' r').size := ⟨0, (NiceCliqueTree.join l' r').size_pos⟩
  let C₁ := (tree.induce {root}ᶜ).connectedComponentMk ⟨c₁, hc₁.ne.symm⟩
  let C₂ := (tree.induce {root}ᶜ).connectedComponentMk ⟨c₂, hc₂.ne.symm⟩
  have hC₁_eq : Subtype.val '' C₁.supp = hNice.1.isTree.sector root c₁ :=
    (sector_eq_connectedComponent_supp hNice.1.isTree hc₁).symm
  have hC₂_eq : Subtype.val '' C₂.supp = hNice.1.isTree.sector root c₂ :=
    (sector_eq_connectedComponent_supp hNice.1.isTree hc₂).symm
  have hCne : C₁ ≠ C₂ := by
    intro heq
    have hmem : c₁ ∈ hNice.1.isTree.sector root c₂ := by
      rw [← hC₂_eq, ← heq, hC₁_eq]; exact hNice.1.isTree.self_mem_sector root c₁
    exact Set.disjoint_left.mp
      (hNice.1.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne)
      (hNice.1.isTree.self_mem_sector root c₁) hmem
  have hl'_bag : ∀ x : {v : V // v ∈ A}, x ∈ l'.bag ↔ x.1 ∈ l.bag :=
    mem_bag_restrictTree hSpec.1.2.2.1 Finset.subset_union_left
  have hl'_sub : ∀ x : {v : V // v ∈ A}, x ∈ l'.subtreeVerts ↔ x.1 ∈ l.subtreeVerts :=
    mem_subtreeVerts_restrictTree hSpec.1.2.2.1 Finset.subset_union_left
  have hr'_sub : ∀ x : {v : V // v ∈ A}, x ∈ r'.subtreeVerts ↔ x.1 ∈ r.subtreeVerts :=
    mem_subtreeVerts_restrictTree hSpec.1.2.2.2 Finset.subset_union_right
  have hdistSet_eq : ∀ x : {v : V // v ∈ A},
      distToSet G' x (X' root) = distToSet G x.1 (l.bag : Set V) := by
    intro x
    have hset : G'.dist x '' X' root = G.dist x.1 '' (l.bag : Set V) := by
      ext d
      simp only [Set.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hXroot, Finset.mem_coe, hl'_bag] at hw
        exact ⟨w.1, Finset.mem_coe.mpr hw, (hdist_eq x w).symm⟩
      · rintro ⟨w, hw, rfl⟩
        have hwA : w ∈ A := hKA hw
        refine ⟨⟨w, hwA⟩, ?_, hdist_eq x ⟨w, hwA⟩⟩
        rw [hXroot, Finset.mem_coe, hl'_bag]
        exact Finset.mem_coe.mp hw
    rw [distToSet_eq_sInf, distToSet_eq_sInf, hset]
  let S' : Set {v : V // v ∈ A} := {x | x.1 ∈ S}
  have hres_iff : ∀ x y : {v : V // v ∈ A}, SetResolves G' S' x y ↔ SetResolves G S x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨s, hs, hne⟩
      refine ⟨s.1, hs, ?_⟩
      rw [resolves_iff] at hne ⊢
      rwa [← hdist_eq, ← hdist_eq]
    · rintro ⟨s, hs, hne⟩
      refine ⟨⟨s, Finset.mem_coe.mp (hS hs)⟩, hs, ?_⟩
      rw [resolves_iff] at hne ⊢
      rwa [hdist_eq, hdist_eq]
  have hXroot_ne : (X' root).Nonempty := by
    rw [hXroot]; exact Finset.coe_nonempty.mpr ht'_of.1.bag_nonempty
  have hmain := resolve_dec_components hG' hNice hXroot_ne hCne
    (S := S') (R := fun x y ↦ R x.1 y.1)
    (fun x y x' y' hsh hR' ↦ hR_shift x.1 y.1 x'.1 y'.1 (fun u hu ↦ by
      have huA : u ∈ A := hKA hu
      have hu' : (⟨u, huA⟩ : {v : V // v ∈ A}) ∈ X' root := by
        rw [hXroot, Finset.mem_coe, hl'_bag]; exact Finset.mem_coe.mp hu
      have h' := hsh ⟨u, huA⟩ hu'
      rwa [hdist_eq, hdist_eq, hdist_eq, hdist_eq] at h') hR')
    (fun x y hx hy hne hdx hdy ↦ by
      rw [hC₁_eq, hU₁, hXroot] at hx
      rw [hC₂_eq, hU₂, hXroot] at hy
      have hxl : x.1 ∈ l.subtreeVerts := by
        rcases hx with h | h
        · exact (hl'_sub x).mp (Finset.mem_coe.mp h)
        · exact l.bag_subset_subtreeVerts ((hl'_bag x).mp (Finset.mem_coe.mp h))
      have hyr : y.1 ∈ r.subtreeVerts := by
        rcases hy with h | h
        · exact (hr'_sub y).mp (Finset.mem_coe.mp h)
        · exact r.bag_subset_subtreeVerts (hSpec.1.1 ▸ (hl'_bag y).mp (Finset.mem_coe.mp h))
      rw [hdistSet_eq] at hdx hdy
      rw [hres_iff]
      exact hbase x.1 y.1 hxl hyr (fun h ↦ hne (Subtype.ext h)) hdx hdy)
  intro u v hu hv hne h1 h2
  have huA : u ∈ A := Finset.mem_union_left _ hu
  have hvA : v ∈ A := Finset.mem_union_right _ hv
  have hu' : (⟨u, huA⟩ : {v : V // v ∈ A}) ∈ ⋃ i ∈ Subtype.val '' C₁.supp, X' i := by
    rw [hC₁_eq, hU₁, Finset.mem_coe, hl'_sub]; exact hu
  have hv' : (⟨v, hvA⟩ : {v : V // v ∈ A}) ∈ ⋃ j ∈ Subtype.val '' C₂.supp, X' j := by
    rw [hC₂_eq, hU₂, Finset.mem_coe, hr'_sub]; exact hv
  have h1' : distToSet G' ⟨u, huA⟩ (X' root) ≤ distToSet G' ⟨v, hvA⟩ (X' root) + 1 := by
    rwa [hdistSet_eq, hdistSet_eq]
  have h2' : distToSet G' ⟨v, hvA⟩ (X' root) ≤ distToSet G' ⟨u, huA⟩ (X' root) + 1 := by
    rwa [hdistSet_eq, hdistSet_eq]
  have hres := hmain ⟨u, huA⟩ ⟨v, hvA⟩ hu' hv' (fun h ↦ hne (congrArg Subtype.val h)) h1' h2'
  rwa [hres_iff] at hres

end JoinResolveDec

/-! ### Repaired join-node compatibility and Lemmas `calcul_pair_ineq1`, `calcul_pair_ineq2`,
`node_pair_main` (`main.tex:432-535`) -/

section JoinDP

variable {V : Type*} [DecidableEq V]

/-- Transport an `EMDData K₁` along a bag equality `h : K₁ = K₂`. -/
@[expose, nolint defsWithUnderscore]
def castEMDData {K₁ K₂ : Finset V} (h : K₁ = K₂) (I : EMDData K₁) : EMDData K₂ where
  sI := I.sI
  dInt := I.dInt.image (castVec h)
  dExt := I.dExt.image (castVec h)
  dPair := I.dPair.image fun pq ↦ (castVec h pq.1, castVec h pq.2)

/-- Coerce a `Fin 5` distance vector to `Fin 4` by clamping at `3` (exact when `min ≤ 2` on a
clique). -/
@[expose, nolint defsWithUnderscore]
def fin5ToFin4 {K : Finset V} (p : K → Fin 5) : K → Fin 4 :=
  fun u ↦ ⟨min (p u).1 3, by omega⟩

/-- Exact computable set of `Fin 4` distance vectors of vertices in `t.subtreeVerts` at distance
`≤ 2` from `t.bag` (`D_≤2(X_i)`). -/
@[expose, nolint defsWithUnderscore]
def insideDist2 (t : NiceCliqueTree V) : Finset (t.bag → Fin 4) :=
  ((insideDist3 t).filter fun p ↦ vecMin (toNat5 p) ≤ 2).image fin5ToFin4

/-- Exact computable set of `Fin 4` distance vectors of vertices strictly outside `t.bag` in
`t.subtreeVerts \ t.bag` at distance `1` or `2` from `t.bag`. -/
@[expose, nolint defsWithUnderscore]
def insideDist2Strict (t : NiceCliqueTree V) : Finset (t.bag → Fin 4) :=
  (insideDist2 t).filter fun p ↦ 1 ≤ vecMin (toNat4 p)

theorem mem_insideDist2_iff {G : SimpleGraph V} (hG : G.Connected) {t : NiceCliqueTree V}
    (hSpec : SubtreeSpec G t) (p : t.bag → Fin 4) :
    p ∈ insideDist2 t ↔
      ∃ x ∈ t.subtreeVerts, distToSet G x (t.bag : Set V) ≤ 2 ∧ distVec G t.bag x = toNat4 p := by
  have ht_ne : t.bag.Nonempty := hSpec.1.bag_nonempty
  have hKcl : G.IsClique (t.bag : Set V) := hSpec.1.bag_isClique
  simp only [insideDist2, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p', ⟨hp'_in, hp'_le⟩, rfl⟩
    obtain ⟨x, hx, -, hpx⟩ := (mem_insideDist3_iff hG hSpec p').mp hp'_in
    have hdx2 : distToSet G x (t.bag : Set V) ≤ 2 := by
      rw [← vecMin_distVec ht_ne x, hpx]; exact hp'_le
    refine ⟨x, hx, hdx2, ?_⟩
    ext ⟨u, hu⟩
    have h1 := congrFun hpx ⟨u, hu⟩
    have hup := dist_le_distToSet_add_one hG hKcl (Finset.coe_nonempty.mpr ht_ne)
      (x := x) (Finset.mem_coe.mpr hu)
    simp only [distVec_apply, toNat5_apply] at h1
    simp only [distVec_apply, toNat4_apply, fin5ToFin4]
    omega
  · rintro ⟨x, hx, hdx2, hpx⟩
    have hp5_in : fin4ToFin5 p ∈ insideDist3 t :=
      (mem_insideDist3_iff hG hSpec (fin4ToFin5 p)).mpr ⟨x, hx, by omega, hpx⟩
    have hp5_le : vecMin (toNat5 (fin4ToFin5 p)) ≤ 2 := by
      rw [toNat5_fin4ToFin5, ← hpx, vecMin_distVec ht_ne]; exact hdx2
    refine ⟨fin4ToFin5 p, ⟨hp5_in, hp5_le⟩, ?_⟩
    ext ⟨u, hu⟩
    simp only [fin5ToFin4, fin4ToFin5_val]
    have := (p ⟨u, hu⟩).2
    omega

theorem mem_insideDist2Strict_iff {G : SimpleGraph V} (hG : G.Connected) {t : NiceCliqueTree V}
    (hSpec : SubtreeSpec G t) (p : t.bag → Fin 4) :
    p ∈ insideDist2Strict t ↔
      ∃ x ∈ t.subtreeVerts \ t.bag,
        distToSet G x (t.bag : Set V) ≤ 2 ∧ distVec G t.bag x = toNat4 p := by
  have ht_ne : t.bag.Nonempty := hSpec.1.bag_nonempty
  simp only [insideDist2Strict, Finset.mem_filter, mem_insideDist2_iff hG hSpec]
  constructor
  · rintro ⟨⟨x, hx, hdx2, hpx⟩, hpos⟩
    have hx_not_bag : x ∉ t.bag := by
      intro hxb
      have h0 : distToSet G x (t.bag : Set V) = 0 :=
        (distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr ht_ne)).mpr
          (Finset.mem_coe.mpr hxb)
      rw [← hpx, vecMin_distVec ht_ne] at hpos
      omega
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx_not_bag⟩, hdx2, hpx⟩
  · rintro ⟨x, hx, hdx2, hpx⟩
    obtain ⟨hx_sub, hx_nb⟩ := Finset.mem_sdiff.mp hx
    refine ⟨⟨x, hx_sub, hdx2, hpx⟩, ?_⟩
    rw [← hpx, vecMin_distVec ht_ne]
    exact distToSet_pos_of_notMem hG (Finset.coe_nonempty.mpr ht_ne)
      (Finset.mem_coe.not.mpr hx_nb)

/-- **Repaired Definition `compatible_pair` (`arXiv:2303.10646`, `main.tex:432-449`)**:
decidable compatibility of child instances `(I₁, I₂)` at `(l, r)` with parent instance `I` at
`NiceCliqueTree.join l r` (where `hbag : l.bag = r.bag`).
Condition `(J5)` is restricted to `insideDist2Strict` (vertices strictly outside `X_i`). -/
@[expose, nolint defsWithUnderscore]
def JoinCompat (l r : NiceCliqueTree V) (hbag : l.bag = r.bag)
    (I : EMDData l.bag) (I₁ : EMDData l.bag) (I₂ : EMDData r.bag) : Prop :=
  let I₂' := castEMDData hbag.symm I₂
  I₁.sI = I.sI ∧ I₂'.sI = I.sI ∧
  I₁.dExt ⊆ I.dExt ∪ I₂'.dInt ∧
  I₂'.dExt ⊆ I.dExt ∪ I₁.dInt ∧
  I.dInt ⊆ I₁.dInt ∪ I₂'.dInt ∧
  (∀ pq ∈ I.dPair,
    (pq.1 ∉ insideDist2 l ∨ pq ∈ I₁.dPair ∨
      SetResolvesVec I₂'.dInt (toNat4 pq.1) (toNat5 pq.2)) ∧
    (castVec hbag pq.1 ∉ insideDist2 r ∨ pq ∈ I₂'.dPair ∨
      SetResolvesVec I₁.dInt (toNat4 pq.1) (toNat5 pq.2))) ∧
  (∀ p₁ ∈ insideDist2Strict l, ∀ p₂ ∈ insideDist2Strict r,
    (p₁, fin4ToFin5 (castVec hbag.symm p₂)) ∈ I₁.dPair ∨
    (castVec hbag.symm p₂, fin4ToFin5 p₁) ∈ I₂'.dPair ∨
    SetResolvesVec I.dExt (toNat4 p₁) (toNat4 (castVec hbag.symm p₂)))

@[nolint defsWithUnderscore]
instance instDecidableJoinCompat (l r : NiceCliqueTree V) (hbag : l.bag = r.bag)
    (I : EMDData l.bag) (I₁ : EMDData l.bag) (I₂ : EMDData r.bag) :
    Decidable (JoinCompat l r hbag I I₁ I₂) := by
  dsimp only [JoinCompat]
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance ?_)))))
  let _ : ∀ p₁ ∈ insideDist2Strict l,
      Decidable (∀ p₂ ∈ insideDist2Strict r,
        (p₁, fin4ToFin5 (castVec hbag.symm p₂)) ∈ I₁.dPair ∨
        (castVec hbag.symm p₂, fin4ToFin5 p₁) ∈ (castEMDData hbag.symm I₂).dPair ∨
        SetResolvesVec I.dExt (toNat4 p₁) (toNat4 (castVec hbag.symm p₂))) :=
    fun _ _ ↦ Finset.decidableDforallFinset
  exact Finset.decidableDforallFinset

omit [DecidableEq V] in
private lemma traceVec_castVec {G : SimpleGraph V} {K₁ K₂ : Finset V} (h : K₁ = K₂) (s : V) :
    castVec h (traceVec G K₁ s) = traceVec G K₂ s := by
  subst h; rfl

omit [DecidableEq V] in
private lemma distVec_castVec {G : SimpleGraph V} {K₁ K₂ : Finset V} (h : K₁ = K₂) (x : V) :
    castVec h (distVec G K₁ x) = distVec G K₂ x := by
  subst h; rfl

omit [DecidableEq V] in
private lemma resolvesVec_castVec {K₁ K₂ : Finset V} (h : K₁ = K₂)
    (r : K₁ → Bool) (p q : K₁ → ℕ) :
    ResolvesVec (castVec h r) (castVec h p) (castVec h q) ↔ ResolvesVec r p q := by
  subst h; rfl

/-- **Lemma `calcul_pair_ineq1`, solution part (`arXiv:2303.10646`, `main.tex:463-486`)**:
if `(I₁, I₂)` is join-compatible with `I`, `S₁` solves `I₁`, and `S₂` solves `I₂`, then
`S₁ ∪ S₂` solves `I` and `(S₁ ∪ S₂).card + I.sI.card = S₁.card + S₂.card`. -/
theorem isEMDSolution_join_of_compat {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {I : EMDData (NiceCliqueTree.join l r).bag} (hI : IsValidEMDInstance G (.join l r) I)
    {I₁ : EMDData l.bag} {I₂ : EMDData r.bag}
    (hcompat : JoinCompat l r hSpec.1.1 I I₁ I₂)
    {S₁ S₂ : Finset V} (hS₁ : IsEMDSolution G l I₁ S₁) (hS₂ : IsEMDSolution G r I₂ S₂) :
    IsEMDSolution G (.join l r) I (S₁ ∪ S₂) ∧
      (S₁ ∪ S₂).card + I.sI.card = S₁.card + S₂.card := by
  have hbag : l.bag = r.bag := hSpec.1.1
  have hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts := hSpec.1.2.1
  have hSpec_l := hSpec.join_left
  have hSpec_r := hSpec.join_right
  have hl_ne : l.bag.Nonempty := hSpec_l.1.bag_nonempty
  have hr_ne : r.bag.Nonempty := hSpec_r.1.bag_nonempty
  have hKcl : G.IsClique (l.bag : Set V) := hSpec.1.bag_isClique
  obtain ⟨hSI₁, hSI₂, hDext₁, hDext₂, hDint, hJ4, hJ5⟩ := hcompat
  let I₂' := castEMDData hbag.symm I₂
  -- Helper: traces in `I₂'.dInt` come from `S₂`, and traces in `I₁.dInt` come from `S₁`.
  have htrace₂ : ∀ u ∈ I₂'.dInt, ∃ s ∈ S₂, traceVec G l.bag s = u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    obtain ⟨s, hs, htr⟩ := hS₂.2.2.1 u' hu'
    exact ⟨s, hs, by rw [← htr, traceVec_castVec]⟩
  have hpair₂ : ∀ pq ∈ I₂'.dPair, ∀ x ∈ r.subtreeVerts, distVec G l.bag x = toNat4 pq.1 →
      ∀ y ∉ r.subtreeVerts, distVec G l.bag y = toNat5 pq.2 → SetResolves G (S₂ : Set V) x y := by
    intro pq hpq x hx hxp y hy hyq
    rcases Finset.mem_image.mp hpq with ⟨pq', hpq', hEq⟩
    subst hEq
    refine hS₂.2.2.2.1 pq' hpq' x hx ?_ y hy ?_
    · ext ⟨w, hw⟩; exact congrFun hxp ⟨w, hbag.symm ▸ hw⟩
    · ext ⟨w, hw⟩; exact congrFun hyq ⟨w, hbag.symm ▸ hw⟩
  -- Helper: resolution by `S₁` or `S₂` gives resolution by `S₁ ∪ S₂`.
  have hres_mono₁ : ∀ {x y}, SetResolves G (S₁ : Set V) x y →
      SetResolves G ((S₁ ∪ S₂ : Finset V) : Set V) x y :=
    fun ⟨s, hs, hne⟩ ↦
      ⟨s, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hs)), hne⟩
  have hres_mono₂ : ∀ {x y}, SetResolves G (S₂ : Set V) x y →
      SetResolves G ((S₁ ∪ S₂ : Finset V) : Set V) x y :=
    fun ⟨s, hs, hne⟩ ↦
      ⟨s, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hs)), hne⟩
  -- (S4) and intersection `S₁ ∩ S₂ = I.sI`.
  have hinter_S₁S₂ : S₁ ∩ S₂ = I.sI := by
    ext v
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hv₁, hv₂⟩
      have hvl : v ∈ l.subtreeVerts := hS₁.1 hv₁
      have hvr : v ∈ r.subtreeVerts := hS₂.1 hv₂
      have hv_bag : v ∈ l.bag := by
        by_contra hnb
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hvl, hnb⟩) hvr
      rw [← hSI₁, ← hS₁.2.2.2.2]
      exact Finset.mem_inter.mpr ⟨hv₁, hv_bag⟩
    · intro hv
      have hv₁ : v ∈ S₁ ∩ l.bag := by rw [hS₁.2.2.2.2, hSI₁]; exact hv
      have hv₂ : v ∈ S₂ ∩ r.bag := by rw [hS₂.2.2.2.2]; exact hSI₂.symm ▸ hv
      exact ⟨(Finset.mem_inter.mp hv₁).1, (Finset.mem_inter.mp hv₂).1⟩
  have hS4 : (S₁ ∪ S₂) ∩ (NiceCliqueTree.join l r).bag = I.sI := by
    change (S₁ ∪ S₂) ∩ l.bag = I.sI
    rw [Finset.union_inter_distrib_right, hS₁.2.2.2.2, hSI₁]
    have h2 : S₂ ∩ l.bag = I.sI := by rw [hbag, hS₂.2.2.2.2]; exact hSI₂
    rw [h2, Finset.union_idempotent]
  have hcard_eq : (S₁ ∪ S₂).card + I.sI.card = S₁.card + S₂.card := by
    rw [← hinter_S₁S₂]; exact Finset.card_union_add_card_inter S₁ S₂
  -- Helper: pairs inside `l.subtreeVerts` are resolved by `S₁ ∪ S₂` or `I.dExt`.
  have hres_left : ∀ x ∈ l.subtreeVerts, ∀ y ∈ l.subtreeVerts, x ≠ y →
      SetResolves G ((S₁ ∪ S₂ : Finset V) : Set V) x y ∨
        SetResolvesVec I.dExt (distVec G l.bag x) (distVec G l.bag y) := by
    intro x hx y hy hne
    rcases hS₁.2.1 x hx y hy hne with hres | ⟨u, hu_ext, hu_res⟩
    · exact Or.inl (hres_mono₁ hres)
    · rcases Finset.mem_union.mp (hDext₁ hu_ext) with huI | hu₂
      · exact Or.inr ⟨u, huI, hu_res⟩
      · obtain ⟨s, hs₂, htr⟩ := htrace₂ u hu₂
        have hsep_sx : Separates G (l.bag : Set V) s x :=
          (hSpec.separates_join hx (hS₂.1 hs₂)).symm
        have hsep_sy : Separates G (l.bag : Set V) s y :=
          (hSpec.separates_join hy (hS₂.1 hs₂)).symm
        have hs_res : Resolves G s x y :=
          (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne hsep_sx hsep_sy).mpr
            (htr.symm ▸ hu_res)
        exact Or.inl ⟨s, Finset.mem_coe.mpr (Finset.mem_union_right _ hs₂), hs_res⟩
  have hres_right : ∀ x ∈ r.subtreeVerts, ∀ y ∈ r.subtreeVerts, x ≠ y →
      SetResolves G ((S₁ ∪ S₂ : Finset V) : Set V) x y ∨
        SetResolvesVec I.dExt (distVec G l.bag x) (distVec G l.bag y) := by
    intro x hx y hy hne
    rcases hS₂.2.1 x hx y hy hne with hres | ⟨u, hu_ext, hu_res⟩
    · exact Or.inl (hres_mono₂ hres)
    · have hu'_mem : castVec hbag.symm u ∈ I₂'.dExt := Finset.mem_image_of_mem _ hu_ext
      have hu'_res : ResolvesVec (castVec hbag.symm u)
          (distVec G l.bag x) (distVec G l.bag y) := by
        have h := (resolvesVec_castVec hbag.symm u
          (distVec G r.bag x) (distVec G r.bag y)).mpr hu_res
        simpa [distVec_castVec] using h
      rcases Finset.mem_union.mp (hDext₂ hu'_mem) with huI | hu₁
      · exact Or.inr ⟨castVec hbag.symm u, huI, hu'_res⟩
      · obtain ⟨s, hs₁, htr⟩ := hS₁.2.2.1 _ hu₁
        have hsep_sx : Separates G (l.bag : Set V) s x := hSpec.separates_join (hS₁.1 hs₁) hx
        have hsep_sy : Separates G (l.bag : Set V) s y := hSpec.separates_join (hS₁.1 hs₁) hy
        have hs_res : Resolves G s x y :=
          (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne hsep_sx hsep_sy).mpr
            (htr.symm ▸ hu'_res)
        exact Or.inl ⟨s, Finset.mem_coe.mpr (Finset.mem_union_left _ hs₁), hs_res⟩
  -- Helper: pairs `(x, y) ∈ l.subtreeVerts × r.subtreeVerts` with `x ≠ y`.
  have hres_cross : ∀ x ∈ l.subtreeVerts, ∀ y ∈ r.subtreeVerts, x ≠ y →
      SetResolves G ((S₁ ∪ S₂ : Finset V) : Set V) x y ∨
        SetResolvesVec I.dExt (distVec G l.bag x) (distVec G l.bag y) := by
    -- First handle all pairs with `u ≠ v`, `d(x, K) ≤ 2`, and `d(y, K) ≤ 2`.
    have hbase : ∀ u v, u ∈ l.subtreeVerts → v ∈ r.subtreeVerts → u ≠ v →
        distToSet G u (l.bag : Set V) ≤ 2 → distToSet G v (l.bag : Set V) ≤ 2 →
        SetResolves G ((S₁ ∪ S₂ : Finset V) : Set V) u v ∨
          SetResolvesVec I.dExt (distVec G l.bag u) (distVec G l.bag v) := by
      intro u v hu hv huv hdu2 hdv2
      by_cases huK : u ∈ l.bag
      · have hu_r : u ∈ r.subtreeVerts := r.bag_subset_subtreeVerts (hbag ▸ huK)
        exact hres_right u hu_r v hv huv
      · by_cases hvK : v ∈ r.bag
        · have hv_l : v ∈ l.subtreeVerts := l.bag_subset_subtreeVerts (hbag.symm ▸ hvK)
          exact hres_left u hu v hv_l huv
        · -- `u ∈ l.subtreeVerts \ l.bag` and `v ∈ r.subtreeVerts \ r.bag`: apply `(J5)`.
          let p₁ : l.bag → Fin 4 := fun w ↦ ⟨G.dist u w.1, by
            have := dist_le_distToSet_add_one hG hKcl (Finset.coe_nonempty.mpr hl_ne)
              (x := u) (Finset.mem_coe.mpr w.2)
            omega⟩
          let p₂ : r.bag → Fin 4 := fun w ↦ ⟨G.dist v w.1, by
            have hdv2' : distToSet G v (r.bag : Set V) ≤ 2 := by rwa [← hbag]
            have := dist_le_distToSet_add_one hG (hbag ▸ hKcl)
              (Finset.coe_nonempty.mpr hr_ne) (x := v) (Finset.mem_coe.mpr w.2)
            omega⟩
          have hp₁_eq : distVec G l.bag u = toNat4 p₁ := rfl
          have hp₂_eq : distVec G r.bag v = toNat4 p₂ := rfl
          have hp₂'_eq : distVec G l.bag v = toNat4 (castVec hbag.symm p₂) := rfl
          have hp₁_in : p₁ ∈ insideDist2Strict l :=
            (mem_insideDist2Strict_iff hG hSpec_l p₁).mpr
              ⟨u, Finset.mem_sdiff.mpr ⟨hu, huK⟩, hdu2, hp₁_eq⟩
          have hp₂_in : p₂ ∈ insideDist2Strict r :=
            (mem_insideDist2Strict_iff hG hSpec_r p₂).mpr
              ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvK⟩, by rwa [← hbag], hp₂_eq⟩
          have hv_not_l : v ∉ l.subtreeVerts := fun hvl ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hvl, hbag.symm ▸ hvK⟩) hv
          have hu_not_r : u ∉ r.subtreeVerts := fun hur ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hu, huK⟩) hur
          rcases hJ5 p₁ hp₁_in p₂ hp₂_in with h1 | h2 | h3
          · exact Or.inl (hres_mono₁ (hS₁.2.2.2.1 _ h1 u hu hp₁_eq v hv_not_l hp₂'_eq))
          · have hres_vu := hpair₂ _ h2 v hv hp₂'_eq u hu_not_r hp₁_eq
            obtain ⟨s, hs, hne⟩ := hres_vu
            exact Or.inl (hres_mono₂ ⟨s, hs, Ne.symm hne⟩)
          · exact Or.inr (by simpa [hp₁_eq, hp₂'_eq] using h3)
    -- Apply `resolve_dec_join` for `|d(x, K) - d(y, K)| ≤ 1` and `resolve_far` for gap `≥ 2`.
    intro x hx y hy hne
    by_cases hgap : distToSet G x (l.bag : Set V) + 2 ≤ distToSet G y (l.bag : Set V) ∨
        distToSet G y (l.bag : Set V) + 2 ≤ distToSet G x (l.bag : Set V)
    · rcases hI.2.2.2.1 with ⟨u, hu_ext⟩ | ⟨s, hs_SI⟩
      · exact Or.inr ⟨u, hu_ext, resolvesVec_of_dist_gap hG hKcl hl_ne
          (hI.2.2.1 u hu_ext) hgap⟩
      · have hs_mem : s ∈ S₁ ∪ S₂ := (Finset.mem_inter.mp (hS4.symm ▸ hs_SI)).1
        have hs_bag : s ∈ l.bag := hI.1 hs_SI
        have hsep_x : Separates G (l.bag : Set V) x s :=
          separates_of_mem_right (Finset.mem_coe.mpr hs_bag)
        have hsep_y : Separates G (l.bag : Set V) y s :=
          separates_of_mem_right (Finset.mem_coe.mpr hs_bag)
        exact Or.inl ⟨s, Finset.mem_coe.mpr hs_mem,
          resolve_far_of_separates_symm hG hKcl (Finset.coe_nonempty.mpr hl_ne)
            hsep_x hsep_y hgap⟩
    · have h1 : distToSet G x (l.bag : Set V) ≤ distToSet G y (l.bag : Set V) + 1 := by omega
      have h2 : distToSet G y (l.bag : Set V) ≤ distToSet G x (l.bag : Set V) + 1 := by omega
      have hS_sub : ((S₁ ∪ S₂ : Finset V) : Set V) ⊆
          ((NiceCliqueTree.join l r).subtreeVerts : Set V) := by
        rw [NiceCliqueTree.subtreeVerts_join, Finset.coe_subset]
        exact Finset.union_subset (hS₁.1.trans Finset.subset_union_left)
          (hS₂.1.trans Finset.subset_union_right)
      exact resolve_dec_join hG hSpec hS_sub
        (R := fun u v ↦ SetResolvesVec I.dExt (distVec G l.bag u) (distVec G l.bag v))
        (fun a b a' b' hsh ⟨u, hu_ext, hu_res⟩ ↦
          ⟨u, hu_ext, resolvesVec_shift_add_one hl_ne u
            (fun w ↦ (hsh w.1 (Finset.mem_coe.mpr w.2)).1)
            (fun w ↦ (hsh w.1 (Finset.mem_coe.mpr w.2)).2) hu_res⟩)
        hbase x y hx hy hne h1 h2
  refine ⟨⟨?_, ?_, ?_, ?_, hS4⟩, hcard_eq⟩
  · rw [NiceCliqueTree.subtreeVerts_join]
    exact Finset.union_subset (hS₁.1.trans Finset.subset_union_left)
      (hS₂.1.trans Finset.subset_union_right)
  · intro x hx y hy hne
    rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union] at hx hy
    rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
    · exact hres_left x hxl y hyl hne
    · exact hres_cross x hxl y hyr hne
    · rcases hres_cross y hyl x hxr hne.symm with ⟨s, hs, hres⟩ | ⟨u, hu, hres⟩
      · exact Or.inl ⟨s, hs, Ne.symm hres⟩
      · exact Or.inr ⟨u, hu, hres.symm⟩
    · exact hres_right x hxr y hyr hne
  · intro u hu
    rcases Finset.mem_union.mp (hDint hu) with hu₁ | hu₂
    · obtain ⟨s, hs₁, htr⟩ := hS₁.2.2.1 u hu₁
      exact ⟨s, Finset.mem_union_left _ hs₁, htr⟩
    · obtain ⟨s, hs₂, htr⟩ := htrace₂ u hu₂
      exact ⟨s, Finset.mem_union_right _ hs₂, htr⟩
  · intro pq hpq x hx hxp y hy hyq
    simp only [NiceCliqueTree.bag_join] at hxp hyq
    obtain ⟨hJ4l, hJ4r⟩ := hJ4 pq hpq
    rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union] at hx
    have hdx2 : distToSet G x (l.bag : Set V) ≤ 2 := by
      obtain ⟨⟨x₀, -, hdx₀, hx₀p⟩, -⟩ := hI.2.2.2.2 pq hpq
      simp only [NiceCliqueTree.bag_join] at hdx₀ hx₀p
      rw [← vecMin_distVec hl_ne x, hxp, ← hx₀p, vecMin_distVec hl_ne]
      exact hdx₀
    rcases hx with hxl | hxr
    · have hp_in : pq.1 ∈ insideDist2 l :=
        (mem_insideDist2_iff hG hSpec_l pq.1).mpr ⟨x, hxl, hdx2, hxp⟩
      rcases hJ4l with hnot | hpq₁ | ⟨u, hu₂, hu_res⟩
      · exact (hnot hp_in).elim
      · exact hres_mono₁ (hS₁.2.2.2.1 pq hpq₁ x hxl hxp y
          (fun hyl ↦ hy (Finset.mem_union_left _ hyl)) hyq)
      · obtain ⟨s, hs₂, htr⟩ := htrace₂ u hu₂
        have hsep_sx : Separates G (l.bag : Set V) s x :=
          (hSpec.separates_join hxl (hS₂.1 hs₂)).symm
        have hsep_sy : Separates G (l.bag : Set V) s y :=
          hSpec.separates_of_mem_notMem (Finset.mem_union_right _ (hS₂.1 hs₂)) hy
        have hs_res : Resolves G s x y :=
          (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne hsep_sx hsep_sy).mpr
            (by simpa [htr, hxp, hyq] using hu_res)
        exact ⟨s, Finset.mem_coe.mpr (Finset.mem_union_right _ hs₂), hs_res⟩
    · have hp_in : castVec hbag pq.1 ∈ insideDist2 r :=
        (mem_insideDist2_iff hG hSpec_r (castVec hbag pq.1)).mpr
          ⟨x, hxr, by rwa [← hbag], by ext ⟨w, hw⟩; exact congrFun hxp ⟨w, hbag.symm ▸ hw⟩⟩
      rcases hJ4r with hnot | hpq₂ | ⟨u, hu₁, hu_res⟩
      · exact (hnot hp_in).elim
      · exact hres_mono₂ (hpair₂ pq hpq₂ x hxr hxp y
          (fun hyr ↦ hy (Finset.mem_union_right _ hyr)) hyq)
      · obtain ⟨s, hs₁, htr⟩ := hS₁.2.2.1 u hu₁
        have hsep_sx : Separates G (l.bag : Set V) s x :=
          hSpec.separates_join (hS₁.1 hs₁) hxr
        have hsep_sy : Separates G (l.bag : Set V) s y :=
          hSpec.separates_of_mem_notMem (Finset.mem_union_left _ (hS₁.1 hs₁)) hy
        have hs_res : Resolves G s x y :=
          (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne hsep_sx hsep_sy).mpr
            (by simpa [htr, hxp, hyq] using hu_res)
        exact ⟨s, Finset.mem_coe.mpr (Finset.mem_union_left _ hs₁), hs_res⟩

/-- **Lemma `calcul_pair_ineq1`, dimension inequality (`arXiv:2303.10646`, `main.tex:463-486`)**. -/
theorem emdDim_join_le {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {I : EMDData (NiceCliqueTree.join l r).bag} (hI : IsValidEMDInstance G (.join l r) I) :
    emdDim G (.join l r) I ≤
      ⨅ (I₁ : EMDData l.bag) (I₂ : EMDData r.bag)
        (_ : IsValidEMDInstance G l I₁ ∧ IsValidEMDInstance G r I₂ ∧
          JoinCompat l r hSpec.1.1 I I₁ I₂),
        (emdDim G l I₁ + emdDim G r I₂ - (I.sI.card : ℕ∞)) := by
  refine le_iInf₂ fun I₁ I₂ ↦ le_iInf fun ⟨_, _, hcompat⟩ ↦ ?_
  by_cases h1 : emdDim G l I₁ = ⊤
  · simp [h1]
  · by_cases h2 : emdDim G r I₂ = ⊤
    · simp [h2]
    · obtain ⟨S₁, hS₁, hcard₁⟩ := exists_isEMDSolution_card_eq_emdDim h1
      obtain ⟨S₂, hS₂, hcard₂⟩ := exists_isEMDSolution_card_eq_emdDim h2
      obtain ⟨hsol, hcard⟩ := isEMDSolution_join_of_compat hG hSpec hI hcompat hS₁ hS₂
      rw [← hcard₁, ← hcard₂]
      have hle : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card - I.sI.card := by omega
      calc emdDim G (.join l r) I ≤ ((S₁ ∪ S₂).card : ℕ∞) := emdDim_le_of_isEMDSolution hsol
        _ ≤ ((S₁.card + S₂.card - I.sI.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
        _ = (S₁.card : ℕ∞) + (S₂.card : ℕ∞) - (I.sI.card : ℕ∞) := by
          rw [← Nat.cast_add, ENat.natCast_sub]

/-- **Lemma `calcul_pair_ineq2`, construction part (`arXiv:2303.10646`, `main.tex:487-532`)**:
any solution `S` of a valid instance `I` at `NiceCliqueTree.join l r` splits into solutions
`S₁ = S ∩ l.subtreeVerts` and `S₂ = S ∩ r.subtreeVerts` of valid join-compatible instances
`(I₁, I₂)` with `S₁.card + S₂.card = S.card + I.sI.card`. -/
theorem exists_joinCompat_of_isEMDSolution {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {I : EMDData (NiceCliqueTree.join l r).bag} (hI : IsValidEMDInstance G (.join l r) I)
    {S : Finset V} (hS : IsEMDSolution G (.join l r) I S) :
    ∃ (I₁ : EMDData l.bag) (I₂ : EMDData r.bag),
      IsValidEMDInstance G l I₁ ∧ IsValidEMDInstance G r I₂ ∧
      JoinCompat l r hSpec.1.1 I I₁ I₂ ∧
      IsEMDSolution G l I₁ (S ∩ l.subtreeVerts) ∧
      IsEMDSolution G r I₂ (S ∩ r.subtreeVerts) ∧
      (S ∩ l.subtreeVerts).card + (S ∩ r.subtreeVerts).card = S.card + I.sI.card := by
  classical
  have hbag : l.bag = r.bag := hSpec.1.1
  have hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts := hSpec.1.2.1
  have hdisj' := NiceCliqueTree.disjoint_join_right hbag hdisj
  have hSpec_l := hSpec.join_left
  have hSpec_r := hSpec.join_right
  have hl_ne : l.bag.Nonempty := hSpec_l.1.bag_nonempty
  have hr_ne : r.bag.Nonempty := hSpec_r.1.bag_nonempty
  have hKcl : G.IsClique (l.bag : Set V) := hSpec.1.bag_isClique
  let S₁ : Finset V := S ∩ l.subtreeVerts
  let S₂ : Finset V := S ∩ r.subtreeVerts
  -- Construct `D_pair` for `I₁` and `I₂` as all valid pairs resolved by `S₁` (resp. `S₂`).
  let D_pair₁ : Finset ((l.bag → Fin 4) × (l.bag → Fin 5)) :=
    Finset.univ.filter fun pq ↦
      (∃ x ∈ l.subtreeVerts, distToSet G x (l.bag : Set V) ≤ 2 ∧ distVec G l.bag x = toNat4 pq.1) ∧
      (∃ y ∉ l.subtreeVerts,
        distToSet G y (l.bag : Set V) ≤ vecMin (toNat4 pq.1) + 1 ∧
        distVec G l.bag y = toNat5 pq.2) ∧
      (∀ x ∈ l.subtreeVerts, distVec G l.bag x = toNat4 pq.1 →
        ∀ y ∉ l.subtreeVerts, distVec G l.bag y = toNat5 pq.2 → SetResolves G (S₁ : Set V) x y)
  let D_pair₂ : Finset ((r.bag → Fin 4) × (r.bag → Fin 5)) :=
    Finset.univ.filter fun pq ↦
      (∃ x ∈ r.subtreeVerts, distToSet G x (r.bag : Set V) ≤ 2 ∧ distVec G r.bag x = toNat4 pq.1) ∧
      (∃ y ∉ r.subtreeVerts,
        distToSet G y (r.bag : Set V) ≤ vecMin (toNat4 pq.1) + 1 ∧
        distVec G r.bag y = toNat5 pq.2) ∧
      (∀ x ∈ r.subtreeVerts, distVec G r.bag x = toNat4 pq.1 →
        ∀ y ∉ r.subtreeVerts, distVec G r.bag y = toNat5 pq.2 → SetResolves G (S₂ : Set V) x y)
  let I₁ : EMDData l.bag :=
    ⟨I.sI, traceSet G l.bag S₁, I.dExt ∪ traceSet G l.bag S₂, D_pair₁⟩
  let I₂ : EMDData r.bag :=
    ⟨I.sI, traceSet G r.bag S₂, (I.dExt.image (castVec hbag)) ∪ traceSet G r.bag S₁, D_pair₂⟩
  -- Basic set identities on `S₁`, `S₂`.
  have hS_eq : S₁ ∪ S₂ = S := by
    ext v
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hmem := hS.1 hv
      rw [NiceCliqueTree.subtreeVerts_join, Finset.mem_union] at hmem
      rcases hmem with hl | hr
      · exact Or.inl ⟨hv, hl⟩
      · exact Or.inr ⟨hv, hr⟩
  have hS_inter : S₁ ∩ S₂ = I.sI := by
    ext v
    simp only [S₁, S₂, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hv, hvl⟩, ⟨-, hvr⟩⟩
      have hv_bag : v ∈ l.bag := by
        by_contra hnb
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hvl, hnb⟩) hvr
      rw [← hS.2.2.2.2, NiceCliqueTree.bag_join]
      exact Finset.mem_inter.mpr ⟨hv, hv_bag⟩
    · intro hv
      have hv_in : v ∈ S ∩ l.bag := by rwa [← NiceCliqueTree.bag_join, hS.2.2.2.2]
      obtain ⟨hvS, hv_bag⟩ := Finset.mem_inter.mp hv_in
      exact ⟨⟨hvS, l.bag_subset_subtreeVerts hv_bag⟩,
        ⟨hvS, r.bag_subset_subtreeVerts (hbag ▸ hv_bag)⟩⟩
  have hcard_eq : S₁.card + S₂.card = S.card + I.sI.card := by
    rw [← hS_eq, ← hS_inter]; exact (Finset.card_union_add_card_inter S₁ S₂).symm
  -- Validity of `I₁` and `I₂`.
  have hval₁ : IsValidEMDInstance G l I₁ := by
    refine ⟨hI.1, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨s, -, rfl⟩
      exact isValidTrace_traceVec hl_ne s
    · intro u hu
      rcases Finset.mem_union.mp hu with huI | huS
      · exact hI.2.2.1 u huI
      · rcases Finset.mem_image.mp huS with ⟨s, -, rfl⟩
        exact isValidTrace_traceVec hl_ne s
    · rcases hI.2.2.2.1 with ⟨u, hu⟩ | hSI
      · exact Or.inl ⟨u, Finset.mem_union_left _ hu⟩
      · exact Or.inr hSI
    · intro pq hpq
      have hf := (Finset.mem_filter.mp hpq).2
      exact ⟨hf.1, hf.2.1⟩
  have hval₂ : IsValidEMDInstance G r I₂ := by
    have hI1_r : I.sI ⊆ r.bag := by rw [← hbag]; exact hI.1
    refine ⟨hI1_r, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨s, -, rfl⟩
      exact isValidTrace_traceVec hr_ne s
    · intro u hu
      rcases Finset.mem_union.mp hu with huI | huS
      · rcases Finset.mem_image.mp huI with ⟨u', hu', rfl⟩
        obtain ⟨w, hw⟩ := hI.2.2.1 u' hu'
        exact ⟨⟨w.1, hbag ▸ w.2⟩, hw⟩
      · rcases Finset.mem_image.mp huS with ⟨s, -, rfl⟩
        exact isValidTrace_traceVec hr_ne s
    · rcases hI.2.2.2.1 with ⟨u, hu⟩ | hSI
      · exact Or.inl ⟨castVec hbag u, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩
      · exact Or.inr hSI
    · intro pq hpq
      have hf := (Finset.mem_filter.mp hpq).2
      exact ⟨hf.1, hf.2.1⟩
  -- Solutions `S₁` of `I₁` and `S₂` of `I₂` (Claim 2).
  have hsol₁ : IsEMDSolution G l I₁ S₁ := by
    refine ⟨Finset.inter_subset_right, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hne
      rcases hS.2.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hne with
          ⟨s, hs, hres⟩ | ⟨u, hu, hres⟩
      · have hs' : s ∈ S := Finset.mem_coe.mp hs
        rw [← hS_eq, Finset.mem_union] at hs'
        rcases hs' with hs₁ | hs₂
        · exact Or.inl ⟨s, Finset.mem_coe.mpr hs₁, hres⟩
        · have hsep_x : Separates G (l.bag : Set V) s x :=
            (hSpec.separates_join hx (Finset.mem_inter.mp hs₂).2).symm
          have hsep_y : Separates G (l.bag : Set V) s y :=
            (hSpec.separates_join hy (Finset.mem_inter.mp hs₂).2).symm
          exact Or.inr ⟨traceVec G l.bag s,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₂),
            (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne hsep_x hsep_y).mp hres⟩
      · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hres⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨s, hs₁, rfl⟩
      exact ⟨s, hs₁, rfl⟩
    · intro pq hpq
      exact (Finset.mem_filter.mp hpq).2.2.2
    · ext v
      simp only [S₁, Finset.mem_inter]
      rw [← hS.2.2.2.2, NiceCliqueTree.bag_join, Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, l.bag_subset_subtreeVerts h3⟩, h3⟩⟩
  have hsol₂ : IsEMDSolution G r I₂ S₂ := by
    refine ⟨Finset.inter_subset_right, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hne
      rcases hS.2.1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hne with
          ⟨s, hs, hres⟩ | ⟨u, hu, hres⟩
      · have hs' : s ∈ S := Finset.mem_coe.mp hs
        rw [← hS_eq, Finset.mem_union] at hs'
        rcases hs' with hs₁ | hs₂
        · have hsep_x : Separates G (r.bag : Set V) s x :=
            hbag ▸ hSpec.separates_join (Finset.mem_inter.mp hs₁).2 hx
          have hsep_y : Separates G (r.bag : Set V) s y :=
            hbag ▸ hSpec.separates_join (Finset.mem_inter.mp hs₁).2 hy
          exact Or.inr ⟨traceVec G r.bag s,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₁),
            (resolves_iff_resolvesVec_of_separates hG (hbag ▸ hKcl) hr_ne hsep_x hsep_y).mp
              hres⟩
        · exact Or.inl ⟨s, Finset.mem_coe.mpr hs₂, hres⟩
      · refine Or.inr ⟨castVec hbag u, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu), ?_⟩
        have h := (resolvesVec_castVec hbag u
          (distVec G l.bag x) (distVec G l.bag y)).mpr hres
        simpa [distVec_castVec] using h
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨s, hs₂, rfl⟩
      exact ⟨s, hs₂, rfl⟩
    · intro pq hpq
      exact (Finset.mem_filter.mp hpq).2.2.2
    · ext v
      simp only [S₂, Finset.mem_inter]
      rw [← hS.2.2.2.2, NiceCliqueTree.bag_join, hbag, Finset.mem_inter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, r.bag_subset_subtreeVerts h3⟩, h3⟩⟩
  -- Helper: `(castEMDData hbag.symm I₂).dInt = traceSet G l.bag S₂`.
  have hcast_Dint : (castEMDData hbag.symm I₂).dInt = traceSet G l.bag S₂ := by
    ext u
    simp only [castEMDData, I₂, traceSet_eq_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, (traceVec_castVec hbag.symm s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨traceVec G r.bag s, ⟨s, hs, rfl⟩, traceVec_castVec hbag.symm s⟩
  -- Compatibility `(J1)`–`(J5)` (Claim 1).
  have hcompat : JoinCompat l r hbag I I₁ I₂ := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcast_Dint]
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_union.mp hu' with huI | huS
      · rcases Finset.mem_image.mp huI with ⟨u₀, hu₀, rfl⟩
        have heq : castVec hbag.symm (castVec hbag u₀) = u₀ := by ext ⟨w, hw⟩; rfl
        rw [heq]; exact Finset.mem_union_left _ hu₀
      · rcases Finset.mem_image.mp huS with ⟨s, hs, rfl⟩
        rw [traceVec_castVec]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    · intro u hu
      rw [hcast_Dint]
      obtain ⟨s, hs, rfl⟩ := hS.2.2.1 u hu
      rw [← hS_eq, Finset.mem_union] at hs
      rcases hs with hs₁ | hs₂
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₁)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₂)
    · -- (J4)
      intro pq hpq
      rw [hcast_Dint]
      obtain ⟨⟨x₀, -, hdx₀, hx₀p⟩, ⟨y₀, hy₀_not, hdy₀, hy₀q⟩⟩ := hI.2.2.2.2 pq hpq
      simp only [NiceCliqueTree.bag_join] at hdx₀ hx₀p hdy₀ hy₀q
      constructor
      · by_cases hpin : pq.1 ∈ insideDist2 l
        · right
          by_cases hres₂ : SetResolvesVec (traceSet G l.bag S₂)
              (toNat4 pq.1) (toNat5 pq.2)
          · exact Or.inr hres₂
          · left
            obtain ⟨xl, hxl, hdxl, hxlp⟩ := (mem_insideDist2_iff hG hSpec_l pq.1).mp hpin
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨xl, hxl, hdxl, hxlp⟩,
              ⟨y₀, fun h ↦ hy₀_not (Finset.mem_union_left _ h), hdy₀, hy₀q⟩, ?_⟩
            intro x hx hxp y hy hyq
            have hS_res := hS.2.2.2.1 pq hpq x (Finset.mem_union_left _ hx) hxp y₀ hy₀_not hy₀q
            obtain ⟨s, hs, hs_res⟩ := hS_res
            have hs' : s ∈ S := Finset.mem_coe.mp hs
            rw [← hS_eq, Finset.mem_union] at hs'
            rcases hs' with hs₁ | hs₂
            · have hsep₁ : Separates G (l.bag : Set V) s y :=
                hSpec_l.separates_of_mem_notMem (Finset.mem_inter.mp hs₁).2 hy
              have hsep₂ : Separates G (l.bag : Set V) s y₀ :=
                hSpec_l.separates_of_mem_notMem (Finset.mem_inter.mp hs₁).2
                  (fun h ↦ hy₀_not (Finset.mem_union_left _ h))
              have hdist_yy₀ := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂
                (hyq.trans hy₀q.symm)
              exact ⟨s, Finset.mem_coe.mpr hs₁, by rw [resolves_iff] at hs_res ⊢; omega⟩
            · exfalso
              have hsep_x : Separates G (l.bag : Set V) s x :=
                (hSpec.separates_join hx (Finset.mem_inter.mp hs₂).2).symm
              have hsep_y₀ : Separates G (l.bag : Set V) s y₀ :=
                hSpec.separates_of_mem_notMem
                  (Finset.mem_union_right _ (Finset.mem_inter.mp hs₂).2) hy₀_not
              have hrv := (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne
                hsep_x hsep_y₀).mp hs_res
              exact hres₂ ⟨traceVec G l.bag s, Finset.mem_image_of_mem _ hs₂,
                by simpa [hxp, hy₀q] using hrv⟩
        · exact Or.inl hpin
      · by_cases hpin : castVec hbag pq.1 ∈ insideDist2 r
        · right
          by_cases hres₁ : SetResolvesVec (traceSet G l.bag S₁)
              (toNat4 pq.1) (toNat5 pq.2)
          · exact Or.inr hres₁
          · left
            obtain ⟨xr, hxr, hdxr, hxrp⟩ :=
              (mem_insideDist2_iff hG hSpec_r (castVec hbag pq.1)).mp hpin
            refine Finset.mem_image.mpr ⟨(castVec hbag pq.1, castVec hbag pq.2), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨xr, hxr, hdxr, hxrp⟩,
                ⟨y₀, fun h ↦ hy₀_not (Finset.mem_union_right _ h), by
                  have hmin_eq : vecMin (toNat4 (castVec hbag pq.1)) =
                      vecMin (toNat4 pq.1) := by
                    have hcast : ∀ {K₁ K₂ : Finset V} (h : K₁ = K₂) (f : K₁ → ℕ),
                        vecMin (castVec h f) = vecMin f := by
                      intro _ _ h _; subst h; rfl
                    exact hcast hbag (toNat4 pq.1)
                  rw [hmin_eq, ← hbag]; exact hdy₀,
                  by ext ⟨w, hw⟩; exact congrFun hy₀q ⟨w, hbag.symm ▸ hw⟩⟩, ?_⟩
              intro x hx hxp y hy hyq
              have hxp' : distVec G l.bag x = toNat4 pq.1 := by
                ext ⟨w, hw⟩; exact congrFun hxp ⟨w, hbag ▸ hw⟩
              have hS_res := hS.2.2.2.1 pq hpq x (Finset.mem_union_right _ hx) hxp' y₀ hy₀_not hy₀q
              obtain ⟨s, hs, hs_res⟩ := hS_res
              have hs' : s ∈ S := Finset.mem_coe.mp hs
              rw [← hS_eq, Finset.mem_union] at hs'
              rcases hs' with hs₁ | hs₂
              · exfalso
                have hsep_x : Separates G (l.bag : Set V) s x :=
                  hSpec.separates_join (Finset.mem_inter.mp hs₁).2 hx
                have hsep_y₀ : Separates G (l.bag : Set V) s y₀ :=
                  hSpec.separates_of_mem_notMem
                    (Finset.mem_union_left _ (Finset.mem_inter.mp hs₁).2) hy₀_not
                have hrv := (resolves_iff_resolvesVec_of_separates hG hKcl hl_ne
                  hsep_x hsep_y₀).mp hs_res
                exact hres₁ ⟨traceVec G l.bag s, Finset.mem_image_of_mem _ hs₁,
                  by simpa [hxp', hy₀q] using hrv⟩
              · have hsep₁ : Separates G (r.bag : Set V) s y :=
                  hSpec_r.separates_of_mem_notMem (Finset.mem_inter.mp hs₂).2 hy
                have hsep₂ : Separates G (r.bag : Set V) s y₀ :=
                  hSpec_r.separates_of_mem_notMem (Finset.mem_inter.mp hs₂).2
                    (fun h ↦ hy₀_not (Finset.mem_union_right _ h))
                have hy₀q' : distVec G r.bag y₀ = toNat5 (castVec hbag pq.2) := by
                  ext ⟨w, hw⟩; exact congrFun hy₀q ⟨w, hbag.symm ▸ hw⟩
                have hdist_yy₀ := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂
                  (hyq.trans hy₀q'.symm)
                exact ⟨s, Finset.mem_coe.mpr hs₂, by rw [resolves_iff] at hs_res ⊢; omega⟩
            · ext ⟨w, hw⟩ <;> rfl
        · exact Or.inl hpin
    · -- (J5)
      intro p₁ hp₁ p₂ hp₂
      let p₂' : l.bag → Fin 4 := castVec hbag.symm p₂
      by_cases hext : SetResolvesVec I.dExt (toNat4 p₁) (toNat4 p₂')
      · exact Or.inr (Or.inr hext)
      · obtain ⟨x₀, hx₀, hdx₀, hx₀p⟩ := (mem_insideDist2Strict_iff hG hSpec_l p₁).mp hp₁
        obtain ⟨y₀, hy₀, hdy₀, hy₀p⟩ := (mem_insideDist2Strict_iff hG hSpec_r p₂).mp hp₂
        obtain ⟨hx₀_l, hx₀_nb⟩ := Finset.mem_sdiff.mp hx₀
        obtain ⟨hy₀_r, hy₀_nb⟩ := Finset.mem_sdiff.mp hy₀
        have hy₀_not_l : y₀ ∉ l.subtreeVerts := fun hyl ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hyl, hbag.symm ▸ hy₀_nb⟩) hy₀_r
        have hx₀_not_r : x₀ ∉ r.subtreeVerts := fun hxr ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hx₀_l, hx₀_nb⟩) hxr
        have hy₀p' : distVec G l.bag y₀ = toNat4 p₂' := by
          ext ⟨w, hw⟩; exact congrFun hy₀p ⟨w, hbag ▸ hw⟩
        have hdx₀_pos : 1 ≤ distToSet G x₀ (l.bag : Set V) :=
          distToSet_pos_of_notMem hG (Finset.coe_nonempty.mpr hl_ne)
            (Finset.mem_coe.not.mpr hx₀_nb)
        have hdy₀_pos : 1 ≤ distToSet G y₀ (r.bag : Set V) :=
          distToSet_pos_of_notMem hG (Finset.coe_nonempty.mpr hr_ne)
            (Finset.mem_coe.not.mpr hy₀_nb)
        by_cases h1 : (p₁, fin4ToFin5 p₂') ∈ D_pair₁
        · exact Or.inl h1
        · right; left
          have hval_pair₁ : (∃ x ∈ l.subtreeVerts, distToSet G x (l.bag : Set V) ≤ 2 ∧
                distVec G l.bag x = toNat4 p₁) ∧
              (∃ y ∉ l.subtreeVerts,
                distToSet G y (l.bag : Set V) ≤ vecMin (toNat4 p₁) + 1 ∧
                distVec G l.bag y = toNat5 (fin4ToFin5 p₂')) := by
            refine ⟨⟨x₀, hx₀_l, hdx₀, hx₀p⟩, ⟨y₀, hy₀_not_l, ?_, hy₀p'⟩⟩
            rw [← hx₀p, vecMin_distVec hl_ne]
            have hdy₀_l : distToSet G y₀ (l.bag : Set V) = distToSet G y₀ (r.bag : Set V) := by
              rw [hbag]
            omega
          have hex_fail : ∃ x₁ ∈ l.subtreeVerts, distVec G l.bag x₁ = toNat4 p₁ ∧
              ∃ y₁ ∉ l.subtreeVerts, distVec G l.bag y₁ = toNat4 p₂' ∧
                ¬ SetResolves G (S₁ : Set V) x₁ y₁ := by
            by_contra hall
            push Not at hall
            exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_pair₁.1, hval_pair₁.2,
              fun x hx hxp y hy hyq ↦ hall x hx hxp y hy hyq⟩)
          obtain ⟨x₁, hx₁_l, hx₁p, y₁, hy₁_not, hy₁p, hnot_S₁⟩ := hex_fail
          have hx₁_nb : x₁ ∉ l.bag := by
            intro hxb
            have h0 : distToSet G x₁ (l.bag : Set V) = 0 :=
              (distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hl_ne)).mpr
                (Finset.mem_coe.mpr hxb)
            have : distToSet G x₁ (l.bag : Set V) = distToSet G x₀ (l.bag : Set V) := by
              rw [← vecMin_distVec hl_ne x₁, ← vecMin_distVec hl_ne x₀, hx₁p, hx₀p]
            omega
          refine Finset.mem_image.mpr ⟨(p₂, fin4ToFin5 (castVec hbag p₁)), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₀, hy₀_r, hdy₀, hy₀p⟩,
              ⟨x₀, hx₀_not_r, ?_, by ext ⟨w, hw⟩; exact congrFun hx₀p ⟨w, hbag.symm ▸ hw⟩⟩, ?_⟩
            · rw [← hy₀p, vecMin_distVec hr_ne]
              have hdx₀_r : distToSet G x₀ (r.bag : Set V) = distToSet G x₀ (l.bag : Set V) := by
                rw [hbag]
              omega
            · intro y hy_r hyp x hx_not_r hxp
              have hyp' : distVec G l.bag y = toNat4 p₂' := by
                ext ⟨w, hw⟩; exact congrFun hyp ⟨w, hbag ▸ hw⟩
              have hxp' : distVec G l.bag x = toNat4 p₁ := by
                ext ⟨w, hw⟩; exact congrFun hxp ⟨w, hbag ▸ hw⟩
              have hy_not_l : y ∉ l.subtreeVerts := by
                intro hyl
                have hy_nb : y ∉ r.bag := by
                  intro hyb
                  have h0 : distToSet G y (r.bag : Set V) = 0 :=
                    (distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hr_ne)).mpr
                      (Finset.mem_coe.mpr hyb)
                  have : distToSet G y (r.bag : Set V) = distToSet G y₀ (r.bag : Set V) := by
                    rw [← vecMin_distVec hr_ne y, ← vecMin_distVec hr_ne y₀,
                      hyp, hy₀p]
                  omega
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_sdiff.mpr ⟨hyl, hbag.symm ▸ hy_nb⟩) hy_r
              have hx₁_ne_y : x₁ ≠ y := fun h ↦ hy_not_l (h ▸ hx₁_l)
              rcases hS.2.1 x₁ (Finset.mem_union_left _ hx₁_l) y (Finset.mem_union_right _ hy_r)
                  hx₁_ne_y with ⟨s, hs, hs_res⟩ | hDext_res
              · have hs' : s ∈ S := Finset.mem_coe.mp hs
                rw [← hS_eq, Finset.mem_union] at hs'
                rcases hs' with hs₁ | hs₂
                · exfalso
                  have hsep₁ : Separates G (l.bag : Set V) s y :=
                    hSpec_l.separates_of_mem_notMem (Finset.mem_inter.mp hs₁).2 hy_not_l
                  have hsep₂ : Separates G (l.bag : Set V) s y₁ :=
                    hSpec_l.separates_of_mem_notMem (Finset.mem_inter.mp hs₁).2 hy₁_not
                  have hd_eq := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂
                    (hyp'.trans hy₁p.symm)
                  exact hnot_S₁ ⟨s, Finset.mem_coe.mpr hs₁, by rw [resolves_iff] at hs_res ⊢; omega⟩
                · have hsep₁ : Separates G (l.bag : Set V) s x₁ :=
                    (hSpec.separates_join hx₁_l (Finset.mem_inter.mp hs₂).2).symm
                  have hsep₂ : Separates G (l.bag : Set V) s x :=
                    hbag ▸ hSpec_r.separates_of_mem_notMem (Finset.mem_inter.mp hs₂).2 hx_not_r
                  have hd_eq := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂
                    (hx₁p.trans hxp'.symm)
                  exact ⟨s, Finset.mem_coe.mpr hs₂, by rw [resolves_iff] at hs_res ⊢; omega⟩
              · exact (hext (by simpa [hx₁p, hyp'] using hDext_res)).elim
          · ext ⟨w, hw⟩ <;> rfl
  exact ⟨I₁, I₂, hval₁, hval₂, hcompat, hsol₁, hsol₂, hcard_eq⟩

/-- **Lemma `calcul_pair_ineq2`, dimension inequality (`arXiv:2303.10646`, `main.tex:487-490`)**. -/
theorem emdDim_join_ge {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {I : EMDData (NiceCliqueTree.join l r).bag} (hI : IsValidEMDInstance G (.join l r) I) :
    ⨅ (I₁ : EMDData l.bag) (I₂ : EMDData r.bag)
      (_ : IsValidEMDInstance G l I₁ ∧ IsValidEMDInstance G r I₂ ∧
        JoinCompat l r hSpec.1.1 I I₁ I₂),
      (emdDim G l I₁ + emdDim G r I₂ - (I.sI.card : ℕ∞)) ≤ emdDim G (.join l r) I := by
  by_cases htop : emdDim G (.join l r) I = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨S, hS, hcard⟩ := exists_isEMDSolution_card_eq_emdDim htop
    obtain ⟨I₁, I₂, hval₁, hval₂, hcompat, hS₁, hS₂, hcard_eq⟩ :=
      exists_joinCompat_of_isEMDSolution hG hSpec hI hS
    refine (iInf₂_le I₁ I₂).trans ((iInf_le _ ⟨hval₁, hval₂, hcompat⟩).trans ?_)
    have hle₁ := emdDim_le_of_isEMDSolution hS₁
    have hle₂ := emdDim_le_of_isEMDSolution hS₂
    have hsum : emdDim G l I₁ + emdDim G r I₂ ≤
        ((S ∩ l.subtreeVerts).card : ℕ∞) + ((S ∩ r.subtreeVerts).card : ℕ∞) :=
      add_le_add hle₁ hle₂
    rw [← Nat.cast_add, hcard_eq, Nat.cast_add] at hsum
    rw [← hcard]
    calc emdDim G l I₁ + emdDim G r I₂ - (I.sI.card : ℕ∞)
        ≤ ((S.card : ℕ∞) + (I.sI.card : ℕ∞)) - (I.sI.card : ℕ∞) := tsub_le_tsub_right hsum _
      _ = (S.card : ℕ∞) := by rw [← Nat.cast_add, ← ENat.natCast_sub, Nat.add_sub_cancel]

/-- **Lemma `node_pair_main` (`arXiv:2303.10646`, `main.tex:457-460`)**: exact join-node
recurrence for the extended metric dimension. -/
theorem emdDim_join_eq {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (.join l r))
    {I : EMDData (NiceCliqueTree.join l r).bag} (hI : IsValidEMDInstance G (.join l r) I) :
    emdDim G (.join l r) I =
      ⨅ (I₁ : EMDData l.bag) (I₂ : EMDData r.bag)
        (_ : IsValidEMDInstance G l I₁ ∧ IsValidEMDInstance G r I₂ ∧
          JoinCompat l r hSpec.1.1 I I₁ I₂),
        (emdDim G l I₁ + emdDim G r I₂ - (I.sI.card : ℕ∞)) :=
  le_antisymm (emdDim_join_le hG hSpec hI) (emdDim_join_ge hG hSpec hI)

end JoinDP

end Papers.arxiv_2303_10646
