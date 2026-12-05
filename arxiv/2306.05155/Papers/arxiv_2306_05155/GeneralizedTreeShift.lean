module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "A note on
   the distance and distance signless Laplacian spectral radius of complements of trees",
   arXiv:2306.05155, https://arxiv.org/abs/2306.05155, DOI:
   https://doi.org/10.1016/j.laa.2023.06.029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Papers.arxiv_2306_05155.ComplTree

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Generalized Tree Shift (GTS), Complement Metric Shifts, and Path-to-Tree Chains

Formalizes Csikvári's generalized tree shift (GTS), pendant/diameter invariants, complement
distance shifts, and the poset-minimality theorem (`GTSChain`) from `pathGraph`.

## Main declarations

- **Definition**: `gtsNeighbor`, `gtsNeighbor_def`, `gtsNeighbor_adj`,
  `gtsNeighbor_eq_left_of_adj`, `IsGTSPair`, `isGTSPair_def`, `isGTSPair_iff_degree_eq_two`,
  `genTreeShift`, `genTreeShift_def`, `genTreeShift_eq_rotateEdges`, `genTreeShift_adj_of_ne`,
  `IsProperGTSPair`, `isProperGTSPair_def`, `isProperGTSPair_symm`.
- **Invariants & shifts**: `isTree_genTreeShift`, `isTerminalVertex_genTreeShift_v`,
  `not_isTerminalVertex_genTreeShift_u`, `card_pendantFinset_genTreeShift`, `diam_genTreeShift_le`,
  `three_le_diam_genTreeShift_of_four_le_diam`, `connected_compl_genTreeShift_of_four_le_diam`,
  `compl_dist_genTreeShift_cases`.
- **Poset minimality**: `exists_properGTS_eq_of_not_iso_pathGraph`,
  `GTSChain`, `exists_gtsChain_from_pathGraph`.

## Source correspondence

Section 2 of `15-04-2023.tex` (`arXiv:2306.05155`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_05155

open SimpleGraph

/-! ### 1. Definition of Generalized Tree Shift -/

section Definition

/-- The neighbor of `v` on the unique `u–v` path in `T` (returning `v` if `u = v`). -/
noncomputable def gtsNeighbor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : V :=
  (hT.uniquePath v u).getVert 1

/-- Definitional unfolding of `gtsNeighbor`. -/
theorem gtsNeighbor_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    gtsNeighbor hT u v = (hT.uniquePath v u).getVert 1 := by unfold gtsNeighbor; rfl

/-- When `u ≠ v`, `gtsNeighbor hT u v` is adjacent to `v` in `T`. -/
theorem gtsNeighbor_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    T.Adj v (gtsNeighbor hT u v) := by
  have hpos : 0 < (hT.uniquePath v u).length := by
    rw [hT.uniquePath_length_eq_dist]; exact hT.connected.pos_dist_of_ne huv.symm
  simpa [gtsNeighbor_def] using (hT.uniquePath v u).adj_getVert_succ hpos

/-- When `u` and `v` are adjacent in `T`, `gtsNeighbor hT u v = u`. -/
theorem gtsNeighbor_eq_left_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) : gtsNeighbor hT u v = u := by
  have hp : (Walk.cons hadj.symm .nil : T.Walk v u).IsPath :=
    Walk.IsPath.cons .nil (by simp [hadj.ne.symm])
  rw [gtsNeighbor_def, ← hT.uniquePath_eq_of_isPath hp]; rfl

private lemma walk_snd_eq_getVert_one {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : p.snd = p.getVert 1 := by cases p <;> rfl

private lemma walk_getVert_one_transfer {V : Type*} {G H : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (h : ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    (p.transfer H h).getVert 1 = p.getVert 1 := by
  cases p with | nil => rfl | cons _ q => cases q <;> rfl

private lemma gtsNeighbor_mem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    gtsNeighbor hT u v ∈ (hT.uniquePath u v).support := by
  have hm := Walk.getVert_mem_support (hT.uniquePath v u) 1
  rw [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse] at hm
  rwa [gtsNeighbor_def, ← hT.uniquePath_reverse u v]

private lemma gtsNeighbor_eq_treeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) : gtsNeighbor hT u v = hT.treeParent u v :=
  ((hT.treeParent_eq_iff huv.symm).mpr
    ⟨(gtsNeighbor_adj hT huv).symm, gtsNeighbor_mem_support hT u v⟩).symm

private lemma not_adj_left_of_mem_sdiff_gtsNeighbor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v y : V} (huv : u ≠ v) (hy : y ∈ T.neighborSet v \ {gtsNeighbor hT u v}) :
    y ≠ u ∧ ¬ T.Adj u y := by
  refine ⟨fun h ↦ hy.2 (by subst h; exact (gtsNeighbor_eq_left_of_adj hT hy.1.symm).symm),
    fun huy ↦ ?_⟩
  have hp : (Walk.cons huy (Walk.cons hy.1.symm .nil) : T.Walk u v).IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hy.1.ne'])) (by simp [huy.ne, huv])
  exact hy.2 (by
    rw [gtsNeighbor_def, ← hT.uniquePath_reverse u v, ← hT.uniquePath_eq_of_isPath hp]; rfl)

private lemma sdiff_gtsNeighbor_subset {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) :
    T.neighborSet v \ {gtsNeighbor hT u v} ⊆ T.neighborSet v \ insert u (T.neighborSet u) :=
  fun _ hy ↦ ⟨hy.1, fun hm ↦ hm.elim (not_adj_left_of_mem_sdiff_gtsNeighbor hT huv hy).1
    (not_adj_left_of_mem_sdiff_gtsNeighbor hT huv hy).2⟩

/-- An ordered pair `(u, v)` is a **GTS pair** in `T` if `u ≠ v`, `T` is a tree, and every
strictly interior vertex of the unique `u–v` path has exactly two neighbors in `T`. -/
def IsGTSPair {V : Type*} (T : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ hT : T.IsTree, ∀ x ∈ (hT.uniquePath u v).support,
    x ≠ u → x ≠ v → ∃ a b : V, a ≠ b ∧ ∀ z, T.Adj x z ↔ z = a ∨ z = b

/-- Definitional characterization of `IsGTSPair`. -/
theorem isGTSPair_def {V : Type*} (T : SimpleGraph V) (u v : V) :
    IsGTSPair T u v ↔ u ≠ v ∧ ∃ hT : T.IsTree, ∀ x ∈ (hT.uniquePath u v).support,
      x ≠ u → x ≠ v → ∃ a b : V, a ≠ b ∧ ∀ z, T.Adj x z ↔ z = a ∨ z = b := by
  unfold IsGTSPair; rfl

/-- Degree characterization of `IsGTSPair` on finite graphs. -/
theorem isGTSPair_iff_degree_eq_two {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (u v : V) :
    IsGTSPair T u v ↔ u ≠ v ∧ ∃ hT : T.IsTree, ∀ x ∈ (hT.uniquePath u v).support,
      x ≠ u → x ≠ v → T.degree x = 2 := by
  rw [isGTSPair_def]
  refine ⟨fun ⟨huv, hT, hd⟩ ↦ ⟨huv, hT, fun x hx hxu hxv ↦ ?_⟩,
    fun ⟨huv, hT, hd⟩ ↦ ⟨huv, hT, fun x hx hxu hxv ↦ ?_⟩⟩
  · obtain ⟨a, b, hab, hadj⟩ := hd x hx hxu hxv
    rw [← ncard_neighborSet, show T.neighborSet x = {a, b} from Set.ext hadj, Set.ncard_pair hab]
  · obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp ((ncard_neighborSet T x).trans (hd x hx hxu hxv))
    exact ⟨a, b, hab, fun z ↦ by change z ∈ T.neighborSet x ↔ _; rw [hs]; rfl⟩

/-- The **generalized tree shift** `genTreeShift T u v`: rotates all edges incident to `v`
other than `{v, gtsNeighbor hT u v}` to be incident to `u` when `hT : T.IsTree`. -/
noncomputable def genTreeShift {V : Type*} (T : SimpleGraph V) (u v : V) : SimpleGraph V := by
  classical
  exact if hT : T.IsTree then T.rotateEdges u v (T.neighborSet v \ {gtsNeighbor hT u v}) else T

/-- Definitional unfolding of `genTreeShift`. -/
theorem genTreeShift_def {V : Type*} (T : SimpleGraph V) (u v : V) [Decidable T.IsTree] :
    genTreeShift T u v = if hT : T.IsTree then
      T.rotateEdges u v (T.neighborSet v \ {gtsNeighbor hT u v}) else T := by
  by_cases hT : T.IsTree <;> simp [genTreeShift, hT]

/-- When `hT : T.IsTree`, `genTreeShift T u v` equals `T.rotateEdges u v (N_T(v) \ {w})`. -/
theorem genTreeShift_eq_rotateEdges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    genTreeShift T u v = T.rotateEdges u v (T.neighborSet v \ {gtsNeighbor hT u v}) := by
  classical simp [genTreeShift_def, hT]

/-- Adjacency between vertices outside `{u, v}` is unchanged by `genTreeShift T u v`. -/
theorem genTreeShift_adj_of_ne {V : Type*} (T : SimpleGraph V) {u v x y : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    (genTreeShift T u v).Adj x y ↔ T.Adj x y := by
  classical rw [genTreeShift_def]; split_ifs <;> simp [rotateEdges_adj, hxu, hxv, hyu, hyv]

/-- A generalized tree shift `(u, v)` is **proper** when `(u, v)` is a GTS pair and neither `u`
nor `v` is a pendant vertex (`IsTerminalVertex`) of `T`. -/
def IsProperGTSPair {V : Type*} (T : SimpleGraph V) (u v : V) : Prop :=
  IsGTSPair T u v ∧ ¬ T.IsTerminalVertex u ∧ ¬ T.IsTerminalVertex v

/-- Definitional characterization of `IsProperGTSPair`. -/
theorem isProperGTSPair_def {V : Type*} (T : SimpleGraph V) (u v : V) :
    IsProperGTSPair T u v ↔ IsGTSPair T u v ∧ ¬ T.IsTerminalVertex u ∧ ¬ T.IsTerminalVertex v := by
  unfold IsProperGTSPair; rfl

/-- Symmetry of `IsProperGTSPair`. -/
theorem isProperGTSPair_symm {V : Type*} {T : SimpleGraph V} {u v : V}
    (h : IsProperGTSPair T u v) : IsProperGTSPair T v u := by
  refine ⟨⟨h.1.1.symm, h.1.2.choose, fun x hx hxv hxu ↦ ?_⟩, h.2.2, h.2.1⟩
  rw [← h.1.2.choose.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse] at hx
  exact h.1.2.choose_spec x hx hxu hxv

private lemma genTreeShift_neighborSet_v {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) : (genTreeShift T u v).neighborSet v = {gtsNeighbor hT u v} := by
  rw [genTreeShift_eq_rotateEdges hT, rotateEdges_neighborSet_v,
    Set.inter_eq_left.mpr (sdiff_gtsNeighbor_subset hT huv)]
  ext z; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
  exact ⟨fun ⟨hvz, hn⟩ ↦ by by_contra hne; exact hn ⟨hvz, hne⟩,
    fun h ↦ by subst h; exact ⟨gtsNeighbor_adj hT huv, fun h1 ↦ h1.2 rfl⟩⟩

private lemma genTreeShift_neighborSet_u {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) : (genTreeShift T u v).neighborSet u =
      T.neighborSet u ∪ (T.neighborSet v \ {gtsNeighbor hT u v}) := by
  rw [genTreeShift_eq_rotateEdges hT, rotateEdges_neighborSet_u,
    Set.inter_eq_left.mpr (sdiff_gtsNeighbor_subset hT huv)]

private lemma mem_edgeSet_genTreeShift_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (hadj : T.Adj x y)
    (hnot : ∀ z ∈ T.neighborSet v \ {gtsNeighbor hT u v}, s(x, y) ≠ s(v, z)) :
    (genTreeShift T u v).Adj x y := by
  rw [genTreeShift_eq_rotateEdges hT, rotateEdges_adj]
  refine Or.inl ⟨hadj, ?_⟩
  rintro (⟨rfl, hyS, -⟩ | ⟨rfl, hxS, -⟩) <;> [exact hnot y hyS rfl; exact hnot x hxS Sym2.eq_swap]

end Definition

/-! ### 2. Invariants and Metric Shifts under Proper GTS -/

section InvariantsAndShifts

private lemma mem_support_of_mem_edges_sym2 {V : Type*} {G : SimpleGraph V} {a b x y : V}
    {q : G.Walk a b} {e : Sym2 V} (he : e ∈ q.edges) (hxy : e = s(x, y)) : y ∈ q.support := by
  have hy : y ∈ e := hxy ▸ Sym2.mem_mk_right x y
  induction e using Sym2.ind with | _ u v =>
    rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
      [exact q.fst_mem_support_of_mem_edges he; exact q.snd_mem_support_of_mem_edges he]

private lemma walk_genTreeShift_of_edges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (q : T.Walk a b)
    (hnot : ∀ e ∈ q.edges, ∀ z ∈ T.neighborSet v \ {gtsNeighbor hT u v}, e ≠ s(v, z)) :
    ∃ q₁ : (genTreeShift T u v).Walk a b, q₁.length = q.length :=
  ⟨q.transfer (genTreeShift T u v) fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y => exact mem_edgeSet_genTreeShift_of_ne hT (q.adj_of_mem_edges he) (hnot _ he),
   Walk.length_transfer q ..⟩

private lemma uniquePath_edges_avoid_sdiff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) {e : Sym2 V} (he : e ∈ (hT.uniquePath u v).edges)
    {z : V} (hz : z ∈ T.neighborSet v \ {gtsNeighbor hT u v}) : e ≠ s(v, z) := fun heq ↦ by
  have he_rev : s(v, z) ∈ (hT.uniquePath v u).edges := by
    rw [← hT.uniquePath_reverse u v, Walk.edges_reverse, List.mem_reverse]; exact heq ▸ he
  have hsnd := (hT.uniquePath_isPath v u).eq_snd_of_mem_edges he_rev
  rw [walk_snd_eq_getVert_one] at hsnd; exact hz.2 hsnd

private lemma isTree_rotateEdges_of_reachable {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {u v : V} {S : Set V} (huv : (G.rotateEdges u v S).Reachable u v) :
    (G.rotateEdges u v S).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H := G.rotateEdges u v S; have : Nonempty V := ⟨u⟩
  have hadj : ∀ {a b : V}, G.Adj a b → H.Reachable a b := fun {a b} hab ↦ by
    by_cases hH : H.Adj a b
    · exact Adj.reachable hH
    · have hmem : ∀ {z}, z ∈ S → G.Adj v z → z ≠ u → ¬ G.Adj u z → H.Adj u z :=
        fun {z} hzS hvz hzu hnuz ↦ by
          change z ∈ (G.rotateEdges u v S).neighborSet u
          rw [rotateEdges_neighborSet_u]; exact Or.inr ⟨hzS, hvz, fun h ↦ h.elim hzu hnuz⟩
      rcases not_not.mp fun hnd ↦ hH (Or.inl ⟨hab, hnd⟩) with
        ⟨hav, hbS, hvb, hbu, hnub⟩ | ⟨hbv, haS, hva, hau, hnua⟩
      · exact hav ▸ huv.symm.trans (Adj.reachable (hmem hbS hvb hbu hnub))
      · exact hbv ▸ (Adj.reachable (hmem haS hva hau hnua).symm).trans huv
  have hconn : H.Connected := ⟨fun a b ↦ by
    obtain ⟨q⟩ := hG.connected a b
    induction q with | nil => exact .refl _ | @cons _ _ _ hxy _ ih => exact (hadj hxy).trans ih⟩
  have hcard : Nat.card H.edgeSet + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      show H.edgeFinset.card = G.edgeFinset.card from G.rotateEdges_card_edgeFinset u v S,
      hG.card_edgeFinset]
  exact isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

/-- A generalized tree shift of a tree is again a tree. -/
theorem isTree_genTreeShift {V : Type*} [Finite V] {T : SimpleGraph V} {u v : V}
    (h : IsGTSPair T u v) : (genTreeShift T u v).IsTree := by
  have hT := h.2.choose
  obtain ⟨q₁, -⟩ := walk_genTreeShift_of_edges hT (hT.uniquePath u v)
    (fun _ he _ hz ↦ uniquePath_edges_avoid_sdiff hT u v he hz)
  rw [genTreeShift_eq_rotateEdges hT] at q₁ ⊢; exact isTree_rotateEdges_of_reachable hT q₁.reachable

/-- Under a proper GTS, `v` becomes a pendant (`IsTerminalVertex`) vertex in `genTreeShift T u v`.
-/
theorem isTerminalVertex_genTreeShift_v {V : Type*} {T : SimpleGraph V} {u v : V}
    (h : IsProperGTSPair T u v) : (genTreeShift T u v).IsTerminalVertex v :=
  isTerminalVertex_iff_exists_neighborSet_eq_singleton.mpr
    ⟨gtsNeighbor h.1.2.choose u v, genTreeShift_neighborSet_v h.1.2.choose h.1.1⟩

/-- Under a proper GTS, `u` remains a non-pendant vertex in `genTreeShift T u v`. -/
theorem not_isTerminalVertex_genTreeShift_u {V : Type*} {T : SimpleGraph V} {u v : V}
    (h : IsProperGTSPair T u v) : ¬ (genTreeShift T u v).IsTerminalVertex u := by
  have hT := h.1.2.choose
  have hua : T.Adj u (hT.uniquePath u v).snd :=
    (hT.uniquePath u v).adj_snd (Walk.not_nil_of_ne h.1.1)
  obtain ⟨b, hub, hba⟩ := exists_adj_ne_of_not_isTerminalVertex h.2.1 hua
  have hsub : T.neighborSet u ⊆ (genTreeShift T u v).neighborSet u := by
    rw [genTreeShift_neighborSet_u hT h.1.1]; exact Set.subset_union_left
  exact not_isTerminalVertex_of_adj_ne (hsub hua) (hsub hub) hba.symm

/-- A proper GTS increases the number of pendant vertices by exactly `1`. -/
theorem card_pendantFinset_genTreeShift {V : Type*} [Fintype V] {T : SimpleGraph V} {u v : V}
    (h : IsProperGTSPair T u v) :
    (pendantFinset (genTreeShift T u v)).card = (pendantFinset T).card + 1 := by
  classical
  have hT := h.1.2.choose; have huv := h.1.1; set T₁ := genTreeShift T u v
  have hleaf_eq : pendantFinset T₁ = insert v (pendantFinset T) := by
    ext x; simp only [mem_pendantFinset, Finset.mem_insert]
    by_cases hxv : x = v
    · subst x; simp only [true_or, iff_true]; exact isTerminalVertex_genTreeShift_v h
    · simp only [hxv, false_or]
      by_cases hxu : x = u
      · subst x; exact iff_of_false (not_isTerminalVertex_genTreeShift_u h) h.2.1
      · by_cases hxS : x ∈ T.neighborSet v \ {gtsNeighbor hT u v}
        · have hvx : T.Adj v x := hxS.1
          obtain ⟨-, hnadj_u⟩ := not_adj_left_of_mem_sdiff_gtsNeighbor hT huv hxS
          have hnbr : T₁.neighborFinset x = insert u ((T.neighborFinset x).erase v) := by
            ext y; simp only [T₁, genTreeShift_eq_rotateEdges hT, mem_neighborFinset,
              rotateEdges_adj, Finset.mem_insert, Finset.mem_erase]
            by_cases hyu : y = u <;> by_cases hyv : y = v <;> simp [hxu, hxv, hyu, hyv, hxS,
              hvx, hvx.symm, hnadj_u, show ¬ T.Adj x u from fun h1 ↦ hnadj_u h1.symm]
          have hu_not : u ∉ (T.neighborFinset x).erase v := fun hm ↦
            hnadj_u ((T.mem_neighborFinset x u).mp (Finset.mem_erase.mp hm).2).symm
          have hv_mem : v ∈ T.neighborFinset x := (T.mem_neighborFinset x v).mpr hvx.symm
          have := Finset.card_pos.mpr ⟨v, hv_mem⟩
          rw [isTerminalVertex_iff_degree_eq_one, isTerminalVertex_iff_degree_eq_one,
            ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbr,
            Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hv_mem]; omega
        · have hnbr : T₁.neighborSet x = T.neighborSet x := by
            ext y; by_cases hyu : y = u <;> by_cases hyv : y = v <;>
              simp [T₁, genTreeShift_eq_rotateEdges hT, mem_neighborSet, rotateEdges_adj,
                hxu, hxv, hyu, hyv, hxS]
          rw [isTerminalVertex_iff_exists_neighborSet_eq_singleton,
            isTerminalVertex_iff_exists_neighborSet_eq_singleton, hnbr]
  rw [hleaf_eq, Finset.card_insert_of_notMem (fun hm ↦ h.2.2 (mem_pendantFinset.mp hm))]

private lemma mem_uniquePath_v_of_notMem_sector_sdiff_of_mem {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v x z : V} (hx : x ∉ hT.sector u v \ {v}) (hz : z ∈ hT.sector u v \ {v}) :
    v ∈ (hT.uniquePath x z).support := by
  classical
  by_cases hxv : x = v
  · subst hxv; exact Walk.start_mem_support _
  · let q := (hT.uniquePath u x).append (hT.uniquePath x z)
    have hsub : (hT.uniquePath u z).support ⊆ q.support := by
      rw [← hT.uniquePath_eq_of_isPath q.toPath.isPath]; exact q.support_toPath_subset_support
    exact ((Walk.mem_support_append_iff _ _).mp
      (hsub ((hT.isAncestor_def u v z).mp (hT.mem_sector_iff.mp hz.1)))).resolve_left
      (fun hm ↦ hx ⟨hT.mem_sector_iff.mpr ((hT.isAncestor_def u v x).mpr hm), hxv⟩)

private lemma uniquePath_disjoint_sector_sdiff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (ha : a ∉ hT.sector u v \ {v}) (hb : b ∉ hT.sector u v \ {v})
    {z : V} (hz : z ∈ (hT.uniquePath a b).support) : z ∉ hT.sector u v \ {v} := by
  classical
  intro hzB
  have hva := mem_uniquePath_v_of_notMem_sector_sdiff_of_mem hT ha hzB
  have hvb : v ∈ (hT.uniquePath z b).support := by
    rw [← hT.uniquePath_reverse b z, Walk.support_reverse, List.mem_reverse]
    exact mem_uniquePath_v_of_notMem_sector_sdiff_of_mem hT hb hzB
  have hpath : ((hT.uniquePath a z).append (hT.uniquePath z b)).IsPath :=
    (hT.uniquePath_append_of_mem_support hz) ▸ hT.uniquePath_isPath a b
  rw [Walk.isPath_append] at hpath
  have hv_tail : v ∈ (hT.uniquePath z b).support.tail := by
    cases hq : hT.uniquePath z b with
    | nil => rw [hq, Walk.support_nil, List.mem_singleton] at hvb; exact absurd hvb.symm hzB.2
    | cons _ _ =>
      rw [hq, Walk.support_cons, List.mem_cons] at hvb; rw [Walk.support_cons, List.tail_cons]
      exact hvb.resolve_left (fun h ↦ hzB.2 h.symm)
  exact List.disjoint_left.mp hpath.2.2 hva hv_tail

private lemma walk_genTreeShift_of_notMem_v {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (hv : v ∉ (hT.uniquePath a b).support) :
    ∃ q₁ : (genTreeShift T u v).Walk a b, q₁.length = T.dist a b := by
  obtain ⟨q₁, hl⟩ := walk_genTreeShift_of_edges hT (hT.uniquePath a b)
    (fun _ he z _ heq ↦ hv (mem_support_of_mem_edges_sym2 he (heq.trans Sym2.eq_swap)))
  exact ⟨q₁, hl.trans (hT.uniquePath_length_eq_dist a b)⟩

private lemma dist_genTreeShift_le_of_notMem_sector_sdiff {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v a b : V} (ha : a ∉ hT.sector u v \ {v}) (hb : b ∉ hT.sector u v \ {v}) :
    (genTreeShift T u v).dist a b ≤ T.dist a b := by
  obtain ⟨q₁, hlen⟩ := walk_genTreeShift_of_edges hT (hT.uniquePath a b) fun _ he z hz heq ↦ by
    have hchild : hT.IsChild u v z := by
      rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hz.1 with hvc | hcv
      · exact hvc
      · exfalso; have huv : u ≠ v := fun h ↦ by
          rw [← h] at hcv; exact hcv.ne (hT.isAncestor_root_iff.mp hcv.isAncestor)
        exact hz.2 (by
          rw [gtsNeighbor_eq_treeParent hT huv, hT.isAncestor_treeParent_of_isChild hcv]; rfl)
    exact uniquePath_disjoint_sector_sdiff hT ha hb (mem_support_of_mem_edges_sym2 he heq)
      ⟨hT.mem_sector_iff.mpr hchild.isAncestor, hchild.ne.symm⟩
  exact (hlen.trans (hT.uniquePath_length_eq_dist a b)) ▸ dist_le q₁

private lemma dist_genTreeShift_u_le_of_mem_sector_sdiff {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v y : V} (huv : u ≠ v) (hy : y ∈ hT.sector u v \ {v}) :
    (genTreeShift T u v).dist u y ≤ T.dist v y := by
  let q := hT.uniquePath v y; let c := q.snd
  have hvc : T.Adj v c := q.adj_snd (Walk.not_nil_of_ne (fun h ↦ hy.2 h.symm))
  have hd_vy : T.dist c y + 1 = T.dist v y := by
    rw [← dist_eq_one_iff_adj.mpr hvc, add_comm]
    exact hT.dist_add_dist_eq_of_mem_uniquePath_support (q.getVert_mem_support 1)
  have hv_not : v ∉ (hT.uniquePath c y).support := fun hm ↦ by
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hm
    have := dist_eq_one_iff_adj.mpr hvc.symm; omega
  have hc_ne : c ≠ gtsNeighbor hT u v := fun hcw ↦ by
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support (hcw ▸ gtsNeighbor_mem_support hT u v)
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((hT.isAncestor_def u v y).mp (hT.mem_sector_iff.mp hy.1))
    have := dist_eq_one_iff_adj.mpr hvc.symm
    have := hT.connected.dist_triangle (u := u) (v := c) (w := y); omega
  have huc : (genTreeShift T u v).Adj u c := by
    change c ∈ (genTreeShift T u v).neighborSet u
    rw [genTreeShift_neighborSet_u hT huv]; exact Or.inr ⟨hvc, hc_ne⟩
  obtain ⟨q₁, hq₁⟩ := walk_genTreeShift_of_notMem_v hT (u := u) (v := v) hv_not
  exact le_trans (dist_le (Walk.cons huc q₁)) (by simp [hq₁, hd_vy])

private lemma exists_boundary_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∉ S →
      ∃ x ∈ S, ∃ y ∉ S, x ∈ q.support ∧ G.Adj x y ∧ s(x, y) ∈ q.edges
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, .cons (v := w) haw tail, ha, hb => by
    by_cases hw : w ∈ S
    · obtain ⟨x, hxS, y, hyS, hxs, hxy, he⟩ := exists_boundary_walk tail hw hb
      exact ⟨x, hxS, y, hyS, List.mem_cons_of_mem _ hxs, hxy, List.mem_cons_of_mem _ he⟩
    · exact ⟨a, ha, w, hw, Walk.start_mem_support _, haw, List.mem_cons_self ..⟩

private lemma exists_two_adj_mem_support_of_uniquePath {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v a : V} (ha : a ∈ (hT.uniquePath u v).support)
    (hau : a ≠ u) (hav : a ≠ v) :
    ∃ p₁ ∈ (hT.uniquePath u v).support, ∃ p₂ ∈ (hT.uniquePath u v).support,
      p₁ ≠ p₂ ∧ T.Adj a p₁ ∧ T.Adj a p₂ := by
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ hau (hi.symm.trans (by simp [h]))
  have hilt : i < (hT.uniquePath u v).length :=
    lt_of_le_of_ne hile fun h ↦ hav (hi.symm.trans (by simp [h]))
  refine ⟨(hT.uniquePath u v).getVert (i - 1), Walk.getVert_mem_support _ _,
    (hT.uniquePath u v).getVert (i + 1), Walk.getVert_mem_support _ _, fun h ↦ ?_, ?_, ?_⟩
  · have := (hT.uniquePath_isPath u v).getVert_injOn
      (show i - 1 ∈ {m | m ≤ (hT.uniquePath u v).length} by dsimp; omega)
      (show i + 1 ∈ {m | m ≤ (hT.uniquePath u v).length} by dsimp; omega) h; omega
  · rw [← hi]; simpa [Nat.sub_add_cancel hi0] using
      ((hT.uniquePath u v).adj_getVert_succ (i := i - 1) (by omega)).symm
  · rw [← hi]; exact (hT.uniquePath u v).adj_getVert_succ hilt

private lemma mem_uniquePath_or_u_mem_of_notMem_sector_sdiff {V : Type*} {T : SimpleGraph V}
    {u v : V} (hGTS : IsGTSPair T u v) (hT : T.IsTree) {x : V} (hx : x ∉ hT.sector u v \ {v}) :
    x ∈ (hT.uniquePath u v).support ∨ u ∈ (hT.uniquePath x v).support := by
  by_contra hno; push Not at hno; obtain ⟨hx_supp, _⟩ := hno
  have hu_q : u ∉ (hT.uniquePath v x).support := by
    rwa [← hT.uniquePath_reverse x v, Walk.support_reverse, List.mem_reverse]
  obtain ⟨a, haP, b, hbP, haq, hab, hmem_e⟩ :=
    exists_boundary_walk (S := {z | z ∈ (hT.uniquePath u v).support}) (hT.uniquePath v x)
      (Walk.end_mem_support _) hx_supp
  change a ∈ (hT.uniquePath u v).support at haP; change b ∉ (hT.uniquePath u v).support at hbP
  have hau : a ≠ u := fun h ↦ hu_q (h ▸ haq)
  have hav : a = v := by
    by_contra hav'; obtain ⟨c, d, -, hadj⟩ := hGTS.2.choose_spec a haP hau hav'
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12, hap₁, hap₂⟩ :=
      exists_two_adj_mem_support_of_uniquePath hT haP hau hav'
    have hb_mem : b = p₁ ∨ b = p₂ := by
      rcases (hadj b).mp hab with h | h <;> rcases (hadj p₁).mp hap₁ with h1 | h1 <;>
        rcases (hadj p₂).mp hap₂ with h2 | h2 <;> simp_all
    exact hb_mem.elim (fun h ↦ hbP (h ▸ hp₁)) (fun h ↦ hbP (h ▸ hp₂))
  subst a
  have hb_vx : b ∈ (hT.uniquePath v x).support := by
    rw [(hT.uniquePath_isPath v x).eq_snd_of_mem_edges hmem_e, walk_snd_eq_getVert_one]
    exact (hT.uniquePath v x).getVert_mem_support 1
  have hchild : hT.IsChild u v b := by
    rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hab with hvb | hbv
    · exact hvb
    · exact absurd (hT.isAncestor_treeParent_of_isChild hbv ▸
        (gtsNeighbor_eq_treeParent hT hGTS.1).symm)
        (fun h : b = gtsNeighbor hT u v ↦ hbP (h ▸ gtsNeighbor_mem_support hT u v))
  have hv_nbx : v ∉ (hT.uniquePath b x).support := fun hm ↦ by
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_vx
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hm
    have := hT.connected.pos_dist_of_ne hab.ne.symm
    rw [T.dist_comm (u := v) (v := b)] at h1; omega
  have hv_ux : v ∈ (hT.uniquePath u x).support := by
    by_contra hnv; classical
    let w := (hT.uniquePath u x).append (hT.uniquePath b x).reverse
    have hw_sub : (hT.uniquePath u b).support ⊆ w.support := by
      rw [← hT.uniquePath_eq_of_isPath w.toPath.isPath]; exact w.support_toPath_subset_support
    have hmem := hw_sub ((hT.isAncestor_def u v b).mp hchild.isAncestor)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hnv hv_nbx
  exact hx ⟨hT.mem_sector_iff.mpr ((hT.isAncestor_def u v x).mpr hv_ux),
    fun h ↦ hx_supp (h ▸ Walk.end_mem_support _)⟩

/-- A generalized tree shift never increases the diameter of a finite tree. -/
theorem diam_genTreeShift_le {V : Type*} [Finite V] {T : SimpleGraph V} {u v : V}
    (h : IsGTSPair T u v) : (genTreeShift T u v).diam ≤ T.diam := by
  classical
  have hT := h.2.choose; have hT₁ := isTree_genTreeShift h; have : Nonempty V := ⟨u⟩
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_diam (G := genTreeShift T u v); rw [← hxy]
  set B := hT.sector u v \ {v}; have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have huB : u ∉ B := fun hu ↦
    h.1 (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hu.1)).symm
  have hcross : ∀ a b : V, a ∉ B → b ∈ B → (genTreeShift T u v).dist a b ≤ T.diam := by
    intro a b ha hb
    have := hT₁.connected.dist_triangle (u := a) (v := u) (w := b)
    have hau := dist_genTreeShift_le_of_notMem_sector_sdiff hT ha huB
    have := dist_genTreeShift_u_le_of_mem_sector_sdiff hT h.1 hb
    rcases mem_uniquePath_or_u_mem_of_notMem_sector_sdiff h hT ha with ha_uv | hu_av
    · have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_uv
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support
        ((hT.isAncestor_def u v b).mp (hT.mem_sector_iff.mp hb.1))
      have := dist_le_diam hed (u := u) (v := b); rw [T.dist_comm (u := a) (v := u)] at hau; omega
    · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_av
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (mem_uniquePath_v_of_notMem_sector_sdiff_of_mem hT ha hb)
      have := dist_le_diam hed (u := a) (v := b); omega
  by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
  · by_cases hv : v ∈ (hT.uniquePath x y).support
    · have h1 := hT₁.connected.dist_triangle (u := x) (v := u) (w := y)
      rw [SimpleGraph.dist_comm (G := genTreeShift T u v) (u := x) (v := u)] at h1
      have hux := dist_genTreeShift_u_le_of_mem_sector_sdiff hT h.1 hxB
      have := dist_genTreeShift_u_le_of_mem_sector_sdiff hT h.1 hyB
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv
      have := dist_le_diam hed (u := x) (v := y); rw [T.dist_comm (u := v) (v := x)] at hux; omega
    · obtain ⟨q₁, hq₁⟩ := walk_genTreeShift_of_notMem_v hT hv
      exact (hq₁ ▸ dist_le q₁).trans (dist_le_diam hed)
  · rw [SimpleGraph.dist_comm (G := genTreeShift T u v)]; exact hcross y x hyB hxB
  · exact hcross x y hxB hyB
  · exact (dist_genTreeShift_le_of_notMem_sector_sdiff hT hxB hyB).trans (dist_le_diam hed)

/-- A proper GTS on a tree of diameter `≥ 4` yields a tree of diameter `≥ 3`. -/
theorem three_le_diam_genTreeShift_of_four_le_diam {V : Type*} [Finite V] {T : SimpleGraph V}
    {u v : V} (hd : 4 ≤ T.diam) (h : IsProperGTSPair T u v) :
    3 ≤ (genTreeShift T u v).diam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hT := h.1.2.choose; have hT₁ := isTree_genTreeShift h.1
  have := card_pendantFinset_add_three_le_of_four_le_diam hT hd
  have := card_pendantFinset_genTreeShift h
  have hV : 3 ≤ Fintype.card V := by omega
  by_contra hlt; obtain ⟨r, hr⟩ := exists_starGraph_of_isTree_of_diam_le_two hV hT₁ (by omega)
  have hsub : Finset.univ.erase r ⊆ pendantFinset (genTreeShift T u v) := fun w hw ↦ by
    rw [Finset.mem_erase] at hw
    rw [mem_pendantFinset, hr, isTerminalVertex_iff_exists_neighborSet_eq_singleton]
    refine ⟨r, Set.ext fun z ↦ ?_⟩
    simp only [mem_neighborSet, starGraph_adj, Set.mem_singleton_iff, hw.1, false_or]
    exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨fun h2 ↦ hw.1 (h2.trans h1), h1⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hle; omega

/-- The complement of `genTreeShift T u v` is connected whenever `4 ≤ T.diam` and `(u, v)` is a
proper GTS pair. -/
theorem connected_compl_genTreeShift_of_four_le_diam {V : Type*} [Finite V] {T : SimpleGraph V}
    {u v : V} (hd : 4 ≤ T.diam) (h : IsProperGTSPair T u v) : (genTreeShift T u v)ᶜ.Connected :=
  connected_compl_of_three_le_diam (isTree_genTreeShift h.1)
    (three_le_diam_genTreeShift_of_four_le_diam hd h)

/-- Pairwise distance comparisons between `Tᶜ` and `(genTreeShift T u v)ᶜ` under a proper GTS
with `4 ≤ T.diam`. -/
theorem compl_dist_genTreeShift_cases {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hd : 4 ≤ T.diam) (h : IsProperGTSPair T u v)
    {a b : V} (hab : a ≠ b) :
    let S₂ := T.neighborSet v \ {gtsNeighbor hT u v}
    (((a = v ∧ b ∈ S₂) ∨ (b = v ∧ a ∈ S₂)) →
      Tᶜ.dist a b = 2 ∧ (genTreeShift T u v)ᶜ.dist a b = 1) ∧
    (((a = u ∧ b ∈ S₂) ∨ (b = u ∧ a ∈ S₂)) →
      Tᶜ.dist a b = 1 ∧ 2 ≤ (genTreeShift T u v)ᶜ.dist a b) ∧
    (¬ ((a = v ∧ b ∈ S₂) ∨ (b = v ∧ a ∈ S₂)) →
      ¬ ((a = u ∧ b ∈ S₂) ∨ (b = u ∧ a ∈ S₂)) →
      Tᶜ.dist a b ≤ (genTreeShift T u v)ᶜ.dist a b) := by
  have hT₁ := isTree_genTreeShift h.1; have hd₁ := three_le_diam_genTreeShift_of_four_le_diam hd h
  have h1_aux : ∀ {x y : V}, x = v → y ∈ T.neighborSet v \ {gtsNeighbor hT u v} →
      Tᶜ.dist x y = 2 ∧ (genTreeShift T u v)ᶜ.dist x y = 1 := fun {x y} hx hy ↦ by
    rw [hx]; refine ⟨compl_dist_eq_two_of_four_le_diam hT hd hy.1, compl_dist_of_not_adj hy.1.ne ?_⟩
    intro hadj; have hm : y ∈ (genTreeShift T u v).neighborSet v := hadj
    rw [genTreeShift_neighborSet_v hT h.1.1, Set.mem_singleton_iff] at hm; exact hy.2 hm
  have h2_aux : ∀ {x y : V}, x = u → y ∈ T.neighborSet v \ {gtsNeighbor hT u v} →
      Tᶜ.dist x y = 1 ∧ 2 ≤ (genTreeShift T u v)ᶜ.dist x y := fun {x y} hx hy ↦ by
    rw [hx]; obtain ⟨hne, hnadj⟩ := not_adj_left_of_mem_sdiff_gtsNeighbor hT h.1.1 hy
    refine ⟨compl_dist_of_not_adj hne.symm hnadj, two_le_compl_dist_of_adj hT₁ hd₁ ?_⟩
    change y ∈ (genTreeShift T u v).neighborSet u
    rw [genTreeShift_neighborSet_u hT h.1.1]; exact Or.inr hy
  refine ⟨fun h1 ↦ h1.elim (fun ⟨ha, hb⟩ ↦ h1_aux ha hb) fun ⟨hb, ha⟩ ↦ by
      rw [SimpleGraph.dist_comm (G := Tᶜ), SimpleGraph.dist_comm (G := (genTreeShift T u v)ᶜ)]
      exact h1_aux hb ha,
    fun h2 ↦ h2.elim (fun ⟨ha, hb⟩ ↦ h2_aux ha hb) fun ⟨hb, ha⟩ ↦ by
      rw [SimpleGraph.dist_comm (G := Tᶜ), SimpleGraph.dist_comm (G := (genTreeShift T u v)ᶜ)]
      exact h2_aux hb ha,
    fun hnot1 _ ↦ ?_⟩
  rcases compl_dist_eq_one_or_two_of_four_le_diam hT hd hab with h1 | h2
  · rw [h1]; exact (connected_compl_genTreeShift_of_four_le_diam hd h).pos_dist_of_ne hab
  · rw [h2]
    have hadj : T.Adj a b := by
      by_contra hnadj; have := compl_dist_of_not_adj (T := T) hab hnadj; omega
    exact two_le_compl_dist_of_adj hT₁ hd₁ <| mem_edgeSet_genTreeShift_of_ne hT hadj fun z hz heq ↦
      by rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hnot1 (Or.inl ⟨rfl, hz⟩); exact hnot1 (Or.inr ⟨rfl, hz⟩)]

end InvariantsAndShifts

/-! ### 3. Minimal Element of the GTS Poset and GTS Chains -/

section MinimalAndChains

private lemma rotateEdges_singleton_adj {V : Type*} (G : SimpleGraph V) {u v s : V}
    (hs_adj : G.Adj v s) (hsu : s ≠ u) (hns : ¬ G.Adj u s) (x y : V) :
    (G.rotateEdges u v {s}).Adj x y ↔ (G.Adj x y ∧ s(x, y) ≠ s(v, s)) ∨ s(x, y) = s(u, s) := by
  simp only [rotateEdges_adj, Set.mem_singleton_iff, ne_eq, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hadj, hnd⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩)
    · exact Or.inl ⟨hadj, fun h ↦ hnd (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [*])⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨hadj, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine Or.inl ⟨hadj, fun h ↦ hne ?_⟩
      rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp
    · exact Or.inr (Or.inl ⟨rfl, rfl, hs_adj, hsu, hns⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, hs_adj, hsu, hns⟩)

/-- Poset minimality of the path graph (Csikvári 2010): every finite tree not isomorphic to a
path graph is the image of a smaller-pendant tree under a proper generalized tree shift. -/
theorem exists_properGTS_eq_of_not_iso_pathGraph {V : Type*} [Fintype V] {T₁ : SimpleGraph V}
    (hT₁ : T₁.IsTree) (hniso : ¬ Nonempty (T₁ ≃g pathGraph (Fintype.card V))) :
    ∃ T₀ : SimpleGraph V, ∃ u v : V,
      T₀.IsTree ∧ IsProperGTSPair T₀ u v ∧ genTreeShift T₀ u v = T₁ := by
  classical
  have hnt : Nontrivial V := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hniso (hT₁.nonempty_iso_pathGraph_of_degree_le_two fun _ ↦ by
      rw [degree_eq_zero_of_subsingleton]; omega)
  obtain ⟨v, hv_deg⟩ := hT₁.exists_vert_degree_one_of_nontrivial
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, 3 ≤ T₁.degree u₀ := by
    by_contra hno; push Not at hno
    exact hniso (hT₁.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ Nat.lt_succ_iff.mp (hno x))
  let S : Finset V := (hT₁.uniquePath u₀ v).support.toFinset.filter (fun z ↦ 3 ≤ T₁.degree z)
  obtain ⟨u, hu_S, hu_min⟩ := Finset.exists_min_image S (fun z ↦ T₁.dist z v)
    ⟨u₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support _), hu₀⟩⟩
  have hu_supp : u ∈ (hT₁.uniquePath u₀ v).support :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hu_S).1
  have hu_deg : 3 ≤ T₁.degree u := (Finset.mem_filter.mp hu_S).2
  have huv : u ≠ v := fun h ↦ by subst h; omega
  let w₀ := gtsNeighbor hT₁ v u; let w₁ := gtsNeighbor hT₁ u v
  have hs₀_card : 0 < ((T₁.neighborFinset u).erase w₀).card := by
    have := Finset.pred_card_le_card_erase (s := T₁.neighborFinset u) (a := w₀)
    rw [← card_neighborFinset_eq_degree] at hu_deg; omega
  obtain ⟨s₀, hs₀_er⟩ := Finset.card_pos.mp hs₀_card
  have hs₀_ne_w₀ : s₀ ≠ w₀ := (Finset.mem_erase.mp hs₀_er).1
  have hs₀_adj : T₁.Adj u s₀ := (T₁.mem_neighborFinset u s₀).mp (Finset.mem_erase.mp hs₀_er).2
  have hs₀_ne_v : s₀ ≠ v := fun h ↦
    hs₀_ne_w₀ (by subst h; exact (gtsNeighbor_eq_left_of_adj hT₁ hs₀_adj.symm).symm)
  have hs₀_nadj_v : ¬ T₁.Adj v s₀ := fun hvs₀ ↦ by
    have hp : (Walk.cons hs₀_adj (Walk.cons hvs₀.symm .nil) : T₁.Walk u v).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hs₀_ne_v]))
        (by simp [hs₀_adj.ne, huv])
    have heq := (hT₁.uniquePath_eq_of_isPath hp).symm
    exact hs₀_ne_w₀ (by change s₀ = (hT₁.uniquePath u v).getVert 1; rw [heq]; rfl)
  have hs₀_ne_w₁ : s₀ ≠ w₁ := fun h ↦ hs₀_nadj_v (h ▸ gtsNeighbor_adj hT₁ huv)
  have hs₀_nsupp : s₀ ∉ (hT₁.uniquePath u v).support := fun hm ↦ hs₀_ne_w₀ <| by
    change s₀ = (hT₁.uniquePath u v).getVert 1; rw [← walk_snd_eq_getVert_one]
    exact hT₁.isAcyclic.eq_snd_of_adj_start (hT₁.uniquePath_isPath u v) hs₀_adj hm
  let T₀ := T₁.rotateEdges v u {s₀}
  have hT₀_adj : ∀ x y : V,
      T₀.Adj x y ↔ (T₁.Adj x y ∧ s(x, y) ≠ s(u, s₀)) ∨ s(x, y) = s(v, s₀) :=
    rotateEdges_singleton_adj T₁ hs₀_adj hs₀_ne_v hs₀_nadj_v
  have hedges_uv : ∀ e ∈ (hT₁.uniquePath u v).edges, e ∈ T₀.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet, hT₀_adj]; exact Or.inl ⟨(hT₁.uniquePath u v).adj_of_mem_edges he,
        fun heq ↦ hs₀_nsupp (mem_support_of_mem_edges_sym2 he heq)⟩
  let p₀ : T₀.Walk u v := (hT₁.uniquePath u v).transfer T₀ hedges_uv
  have hp₀_path : p₀.IsPath := by
    rw [Walk.isPath_def, Walk.support_transfer]; exact (hT₁.uniquePath_isPath u v).support_nodup
  have hT₀ : T₀.IsTree := isTree_rotateEdges_of_reachable hT₁ p₀.reachable.symm
  have hp₀_eq : hT₀.uniquePath u v = p₀ := (hT₀.uniquePath_eq_of_isPath hp₀_path).symm
  have hw₁_eq : gtsNeighbor hT₀ u v = w₁ := by
    rw [gtsNeighbor_def, ← hT₀.uniquePath_reverse u v, hp₀_eq]; dsimp only [p₀]
    rw [Walk.reverse_transfer, walk_getVert_one_transfer, hT₁.uniquePath_reverse u v]; rfl
  have hT₀_deg_x : ∀ x ∈ (hT₀.uniquePath u v).support, x ≠ u → x ≠ v → T₀.degree x = 2 := by
    intro x hx hxu hxv
    have hx₁ : x ∈ (hT₁.uniquePath u v).support := by rwa [hp₀_eq, Walk.support_transfer] at hx
    have hxs₀ : x ≠ s₀ := fun h ↦ hs₀_nsupp (h ▸ hx₁)
    have hnbr : T₀.neighborFinset x = T₁.neighborFinset x := by
      ext z; simp [mem_neighborFinset, hT₀_adj, hxu, hxv, hxs₀]
    rw [← card_neighborFinset_eq_degree, hnbr, card_neighborFinset_eq_degree]
    have hx_u₀v : x ∈ (hT₁.uniquePath u₀ v).support := by
      have hdrop := hT₁.uniquePath_eq_of_isPath ((hT₁.uniquePath_isPath u₀ v).dropUntil hu_supp)
      exact (hT₁.uniquePath u₀ v).support_dropUntil_subset_support hu_supp (hdrop ▸ hx₁)
    have hlt_dist : T₁.dist x v < T₁.dist u v := by
      have := hT₁.dist_add_dist_eq_of_mem_uniquePath_support hx₁
      have := hT₁.connected.pos_dist_of_ne hxu.symm; omega
    have hx_le2 : T₁.degree x ≤ 2 := by
      by_contra hge3
      have := hu_min x (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx_u₀v, by omega⟩); omega
    obtain ⟨p₁, -, p₂, -, hp12, hap₁, hap₂⟩ :=
      exists_two_adj_mem_support_of_uniquePath hT₁ hx₁ hxu hxv
    have hx_ge2 : 2 ≤ T₁.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨p₁, (T₁.mem_neighborFinset x _).mpr hap₁,
        p₂, (T₁.mem_neighborFinset x _).mpr hap₂, hp12⟩
    omega
  have hGTS : IsGTSPair T₀ u v := (isGTSPair_iff_degree_eq_two T₀ u v).mpr ⟨huv, hT₀, hT₀_deg_x⟩
  have hnot_leaf_u : ¬ T₀.IsTerminalVertex u := by
    have hnbr : T₀.neighborFinset u = (T₁.neighborFinset u).erase s₀ := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, hT₀_adj, Sym2.eq_iff, huv,
        hs₀_adj.ne, false_and, or_false, ne_eq, true_and]; rw [and_comm]
    have hdeg0 : 2 ≤ T₀.degree u := by
      rw [← card_neighborFinset_eq_degree, hnbr,
        Finset.card_erase_of_mem ((T₁.mem_neighborFinset u s₀).mpr hs₀_adj),
        card_neighborFinset_eq_degree]; omega
    rw [isTerminalVertex_iff_degree_eq_one]; omega
  have hnot_leaf_v : ¬ T₀.IsTerminalVertex v := fun hlv ↦ hs₀_ne_w₁ <| hlv.unique
    ((hT₀_adj v s₀).mpr (Or.inr rfl))
    ((hT₀_adj v w₁).mpr (Or.inl ⟨gtsNeighbor_adj hT₁ huv, by simp [huv.symm, hs₀_ne_v.symm]⟩))
  have hS₂_eq : T₀.neighborSet v \ {gtsNeighbor hT₀ u v} = {s₀} := by
    ext z; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hT₀_adj, hw₁_eq]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inr rfl, hs₀_ne_w₁⟩⟩
    rintro ⟨⟨hvz, _⟩ | hpair, hzw⟩
    · exact absurd ((isTerminalVertex_iff_degree_eq_one.mpr hv_deg).unique hvz
        (gtsNeighbor_adj hT₁ huv)) hzw
    · rcases Sym2.eq_iff.mp hpair with ⟨_, hzs⟩ | ⟨hvs, _⟩
      · exact hzs
      · exact absurd hvs.symm hs₀_ne_v
  have hgen_eq : genTreeShift T₀ u v = T₁ := by
    rw [genTreeShift_eq_rotateEdges hT₀ u v, hS₂_eq]
    have hT₀_nadj : ¬ T₀.Adj u s₀ := by simp [hT₀_adj, huv, hs₀_adj.ne]
    ext x y; rw [rotateEdges_singleton_adj T₀ ((hT₀_adj v s₀).mpr (Or.inr rfl)) hs₀_adj.ne'
      hT₀_nadj, hT₀_adj]
    have h_u : s(x, y) = s(u, s₀) → T₁.Adj x y := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      exacts [hs₀_adj, hs₀_adj.symm]
    have h_v : s(x, y) = s(v, s₀) → ¬ T₁.Adj x y := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      exacts [hs₀_nadj_v, fun h1 ↦ hs₀_nadj_v h1.symm]
    tauto
  exact ⟨T₀, u, v, hT₀, ⟨hGTS, hnot_leaf_u, hnot_leaf_v⟩, hgen_eq⟩

/-- Chain of proper generalized tree shifts `T₀ →* T₁` where every intermediate step strictly prior
to the target tree has diameter at least `4`. -/
inductive GTSChain {V : Type*} [Fintype V] : SimpleGraph V → SimpleGraph V → Prop
  | single {T₀ T₁ : SimpleGraph V} {u v : V}
      (hT : T₀.IsTree) (hd : 4 ≤ T₀.diam) (hpair : IsProperGTSPair T₀ u v)
      (hiso : Nonempty (T₁ ≃g genTreeShift T₀ u v)) : GTSChain T₀ T₁
  | tail {T₀ T₁ T₂ : SimpleGraph V} {u v : V}
      (hchain : GTSChain T₀ T₁) (hT : T₁.IsTree) (hd : 4 ≤ T₁.diam)
      (hpair : IsProperGTSPair T₁ u v)
      (hiso : Nonempty (T₂ ≃g genTreeShift T₁ u v)) : GTSChain T₀ T₂

/-- Every finite tree on at least `5` vertices with diameter at least `3` that is not isomorphic to
`pathGraph (Fintype.card V)` is obtained from a path graph via a nonempty `GTSChain` whose
intermediate trees all have diameter at least `4`. -/
theorem exists_gtsChain_from_pathGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 5 ≤ Fintype.card V) (hT : T.IsTree) (hd : 3 ≤ T.diam)
    (hniso : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    ∃ P₀ : SimpleGraph V, Nonempty (P₀ ≃g pathGraph (Fintype.card V)) ∧ GTSChain P₀ T := by
  have hrec : ∀ k : ℕ, ∀ G : SimpleGraph V, G.IsTree → 3 ≤ G.diam →
      ¬ Nonempty (G ≃g pathGraph (Fintype.card V)) → (pendantFinset G).card = k →
      ∃ P₀ : SimpleGraph V, Nonempty (P₀ ≃g pathGraph (Fintype.card V)) ∧ GTSChain P₀ G := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hG hGd hGniso hGk
      obtain ⟨T₀, u, v, hT₀, hpair, heq⟩ := exists_properGTS_eq_of_not_iso_pathGraph hG hGniso
      have := card_pendantFinset_add_two_le_of_three_le_diam hG hGd
      have := card_pendantFinset_genTreeShift hpair
      have hiso : Nonempty (G ≃g genTreeShift T₀ u v) := by rw [heq]; exact ⟨Iso.refl⟩
      by_cases hP₀ : Nonempty (T₀ ≃g pathGraph (Fintype.card V))
      · obtain ⟨φ⟩ := hP₀
        have hd₀ : 4 ≤ T₀.diam := by rw [iso_diam_eq φ, diam_pathGraph (by omega)]; omega
        exact ⟨T₀, ⟨φ⟩, GTSChain.single hT₀ hd₀ hpair hiso⟩
      · have hd₀ := four_le_diam_of_card_pendantFinset_add_three_le hT₀ (by rw [heq] at *; omega)
        obtain ⟨P₀, hP₀_iso, hchain⟩ :=
          ih (pendantFinset T₀).card (by rw [heq] at *; omega) T₀ hT₀ (by omega) hP₀ rfl
        exact ⟨P₀, hP₀_iso, GTSChain.tail hchain hT₀ hd₀ hpair hiso⟩
  exact hrec (pendantFinset T).card T hT hd hniso rfl

end MinimalAndChains

end Papers.arxiv_2306_05155
