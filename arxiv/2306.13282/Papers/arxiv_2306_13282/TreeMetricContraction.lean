module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.TreeLength
public import Papers.arxiv_2306_13282.Metric

import Papers.arxiv_2306_13282.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tree-Metric Contraction and Subdivision

Quotient-free tree-metric contraction and subdivision proving Theorem `\label{kerr2}` from
Eli Berger and Paul Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`,
Section 5, `main.tex:551–643`): every connected graph `G : SimpleGraph V` (`V : Type u`) with
`G.odw ≠ ⊤` admits a `(1, 6 * G.odw.toNat)`-quasi-isometry into a `Type u` tree, whence
`Papers.arxiv_2306_13282.ad G ≤ 6 * G.odw`.

## Main declarations

- `Papers.arxiv_2306_13282.dist_subtree_coe_of_isTree`,
  `Papers.arxiv_2306_13282.mem_uniquePath_subtree_iff_of_isTree`,
  `Papers.arxiv_2306_13282.exists_adj_crossing_sector`,
  `Papers.arxiv_2306_13282.mem_uniquePath_of_mem_of_notMem`,
  `Papers.arxiv_2306_13282.exists_mem_uniquePath_range_of_mem_subtreeHull`,
  `Papers.arxiv_2306_13282.dist_getVert_uniquePath`:
  reusable tree-path, subtree-hull, and sector-crossing helpers.
- `Papers.arxiv_2306_13282.exists_isGraphQuasiIsometry_one_six_mul_odw`: `(1, 6 * G.odw.toNat)`-
  quasi-isometry into a same-universe tree when `G.odw ≠ ⊤`.
- `Papers.arxiv_2306_13282.ad_le_six_mul_odw`: bound `Papers.arxiv_2306_13282.ad G ≤ 6 * G.odw`
  for connected `G`.

## Source correspondence

- `main.tex` (Section 5, lines 551–643):
  `Papers.arxiv_2306_13282.exists_isGraphQuasiIsometry_one_six_mul_odw`,
  `Papers.arxiv_2306_13282.ad_le_six_mul_odw`.

## Formalization notes

None in this module; the quotient-free construction uses `Papers.arxiv_2306_13282.ContrRep` and
`Fin (Papers.arxiv_2306_13282.contrSteps y)` in `Type u` while matching `main.tex:551–643`
verbatim on distances and bounds.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

universe u

/-! ### 1. Shared Tree-Path, Subtree-Hull, and Sector Helpers -/

section TreePathHelpers

private lemma uniquePath_map_subtree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) (u v : H.verts) :
    (hH.isTree.uniquePath u v).map H.hom = hT.uniquePath (H.hom u) (H.hom v) :=
  hT.uniquePath_eq_of_isPath ((hH.isTree.uniquePath_isPath u v).map H.hom_injective)

/-- Distances in the induced tree `H.coe` of a subtree `H` agree with ambient `T`-distances. -/
theorem dist_subtree_coe_of_isTree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) (u v : H.verts) : H.coe.dist u v = T.dist u.1 v.1 := by
  have hlen := congrArg Walk.length (uniquePath_map_subtree hT hH u v)
  rw [Walk.length_map, hH.isTree.uniquePath_length_eq_dist] at hlen
  exact hlen.trans (hT.uniquePath_length_eq_dist u.1 v.1)

/-- Support membership along the unique path in a subtree `H.coe` agrees with support membership
in the ambient tree `T`. -/
theorem mem_uniquePath_subtree_iff_of_isTree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) {u v w : H.verts} :
    w ∈ (hH.isTree.uniquePath u v).support ↔ w.1 ∈ (hT.uniquePath u.1 v.1).support := by
  have hsupp := congrArg Walk.support (uniquePath_map_subtree hT hH u v)
  change (Walk.map H.hom (hH.isTree.uniquePath u v)).support =
    (hT.uniquePath u.1 v.1).support at hsupp
  rw [← hsupp, Walk.support_map, List.mem_map]
  exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨z, hz, hzw⟩ ↦ Subtype.ext hzw ▸ hz⟩

private lemma median_subtree_coe {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) (a b c : H.verts) :
    (hH.isTree.median a b c).1 = hT.median a.1 b.1 c.1 := by
  symm; rw [hT.median_eq_iff]
  exact ⟨(mem_uniquePath_subtree_iff_of_isTree hT hH).mp
      (hH.isTree.median_mem_uniquePath_left a b c),
    (mem_uniquePath_subtree_iff_of_isTree hT hH).mp (hH.isTree.median_mem_uniquePath_mid a b c),
    (mem_uniquePath_subtree_iff_of_isTree hT hH).mp (hH.isTree.median_mem_uniquePath_right a b c)⟩

private lemma dist_add_dist_le_of_mem_support {V : Type*} {G : SimpleGraph V}
    {u v x : V} {p : G.Walk u v} (hx : x ∈ p.support) : G.dist u x + G.dist x v ≤ p.length := by
  classical
  have h1 := G.dist_le (p.takeUntil x hx); have h2 := G.dist_le (p.dropUntil x hx)
  have hlen : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← Walk.length_append, p.take_spec hx]
  omega

/-- Along any walk `p : G.Walk u w` starting outside `hT.sector r y` and ending inside it, some
edge `G.Adj a b` crosses from outside `hT.sector r y` into `hT.sector r y`. -/
theorem exists_adj_crossing_sector {V W : Type*} {G : SimpleGraph V} {T : SimpleGraph W}
    (hT : T.IsTree) (r y : W) (φ : V → W) {u w : V} (p : G.Walk u w)
    (hu : φ u ∉ hT.sector r y) (hw : φ w ∈ hT.sector r y) :
    ∃ a b : V, G.Adj a b ∧ φ a ∉ hT.sector r y ∧ φ b ∈ hT.sector r y := by
  induction p with
  | nil => exact (hu hw).elim
  | @cons a b c hadj q ih =>
    by_cases hmid : φ b ∈ hT.sector r y
    · exact ⟨a, b, hadj, hu, hmid⟩
    · exact ih hmid hw

/-- In a tree `T`, any vertex lying on the unique path `r ↝ b` and avoiding `r ↝ a` lies on the
unique path `a ↝ b`. -/
theorem mem_uniquePath_of_mem_of_notMem {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r a b y : W}
    (ha : y ∉ (hT.uniquePath r a).support) (hb : y ∈ (hT.uniquePath r b).support) :
    y ∈ (hT.uniquePath a b).support := by
  have hsub := hT.verts_pathSubgraph_subset_union r a b
  rw [← hT.mem_verts_pathSubgraph_iff] at ha hb ⊢; exact (hsub hb).resolve_left ha

/-- Every vertex `y ≠ φ v₀` in `T.subtreeHull (Set.range φ)` lies on `hT.uniquePath (φ v₀) (φ w)`
for some `w : V`. -/
theorem exists_mem_uniquePath_range_of_mem_subtreeHull {V W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (φ : V → W) (v₀ : V) {y : W}
    (hy : y ∈ (T.subtreeHull (Set.range φ)).verts) (hne : y ≠ φ v₀) :
    ∃ w : V, y ∈ (hT.uniquePath (φ v₀) (φ w)).support := by
  by_cases hnt : (Set.range φ).Nontrivial
  · rw [hT.verts_subtreeHull_eq_biUnion_diff hnt ⟨v₀, rfl⟩] at hy
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff] at hy
    obtain ⟨t, ⟨⟨w, rfl⟩, _⟩, hyt⟩ := hy
    exact ⟨w, (hT.mem_verts_pathSubgraph_iff).mp hyt⟩
  · have hsub : Set.range φ = {φ v₀} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨v₀, rfl⟩, fun z hz ↦ (Set.not_nontrivial_iff.mp hnt) hz ⟨v₀, rfl⟩⟩
    rw [hsub, verts_subtreeHull_singleton, Set.mem_singleton_iff] at hy; exact (hne hy).elim

/-- Distances from the `k`-th vertex along `hT.uniquePath u v` to `u` and `v` for
`k ≤ T.dist u v`. -/
theorem dist_getVert_uniquePath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (u v : W) {k : ℕ} (hk : k ≤ T.dist u v) :
    T.dist u ((hT.uniquePath u v).getVert k) = k ∧
      T.dist ((hT.uniquePath u v).getVert k) v = T.dist u v - k := by
  classical
  have hlen : (hT.uniquePath u v).length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have htake : (hT.uniquePath u v).take k =
      (hT.uniquePath u ((hT.uniquePath u v).getVert k)).copy rfl rfl :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath u v).take k)
  have h1 := congrArg Walk.length htake
  rw [Walk.take_length, hlen, min_eq_left hk, Walk.length_copy, hT.uniquePath_length_eq_dist] at h1
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
    ((hT.uniquePath u v).getVert_mem_support k)
  exact ⟨h1.symm, by omega⟩

private lemma isAncestor_of_isAncestor_of_dist_le {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r a b x : W} (ha : hT.IsAncestor r a x) (hb : hT.IsAncestor r b x)
    (hle : T.dist r a ≤ T.dist r b) : hT.IsAncestor r a b := by
  classical
  have hsa := hT.uniquePath_append_of_mem_support ha
  have hspl := hT.uniquePath_append_of_mem_support hb
  have ha_get : (hT.uniquePath r x).getVert (T.dist r a) = a := by
    rw [← hsa, Walk.getVert_append]; simp [hT.uniquePath_length_eq_dist]
  by_cases heq : T.dist r a = T.dist r b
  · have hb_get : (hT.uniquePath r x).getVert (T.dist r b) = b := by
      rw [← hspl, Walk.getVert_append]; simp [hT.uniquePath_length_eq_dist]
    have hab : a = b := by rw [← ha_get, heq, hb_get]
    subst hab; exact hT.isAncestor_refl r a
  · have hb_len : (hT.uniquePath r b).length = T.dist r b := hT.uniquePath_length_eq_dist r b
    have ha_in_rb : (hT.uniquePath r x).getVert (T.dist r a) =
        (hT.uniquePath r b).getVert (T.dist r a) := by
      rw [← hspl, Walk.getVert_append]; split_ifs <;> [rfl; omega]
    rw [IsTree.isAncestor_def, ← ha_get, ha_in_rb]; exact (hT.uniquePath r b).getVert_mem_support _

private lemma support_tail_take_subset {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) : ((p.take i).support).tail ⊆ p.support.tail := by
  rw [Walk.support_take]; cases p <;> simp [List.take_subset]

end TreePathHelpers

/-! ### 2. Quotient-Free Tree-Metric Contraction and Subdivision -/

section TreeMetricContraction

variable {I : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree) (r : I) (f : I → ℕ)

private def ContrRep : Type _ := {x : I // x = r ∨ f (hT.treeParent r x) < f x}

private noncomputable def contrSteps (y : ContrRep hT r f) : ℕ :=
  if y.1 = r then 1 else f y.1 - f (hT.treeParent r y.1)

private lemma contrSteps_pos (y : ContrRep hT r f) : 0 < contrSteps hT r f y := by
  unfold contrSteps; split_ifs with h
  · exact Nat.one_pos
  · have hlt : f (hT.treeParent r y.1) < f y.1 := y.2.resolve_left h; omega

private def ContrVert : Type _ := Σ y : ContrRep hT r f, Fin (contrSteps hT r f y)

private noncomputable def contrRoot : ContrVert hT r f :=
  ⟨⟨r, Or.inl rfl⟩, ⟨0, contrSteps_pos hT r f ⟨r, Or.inl rfl⟩⟩⟩

private noncomputable def contrTop (y : ContrRep hT r f) : ContrVert hT r f :=
  ⟨y, ⟨contrSteps hT r f y - 1, Nat.sub_lt (contrSteps_pos hT r f y) Nat.one_pos⟩⟩

private lemma contrVert_eq_root_of_val_eq {s : ContrVert hT r f} (hs : s.1.1 = r) :
    s = contrRoot hT r f := by
  have hsteps : contrSteps hT r f s.1 = 1 := by simp [contrSteps, hs]
  rcases s with ⟨⟨x, hx⟩, ⟨i, hi⟩⟩; dsimp at hsteps hs
  have hi0 : i = 0 := by rw [hsteps] at hi; omega
  subst hs; subst hi0; rfl

private noncomputable def contrDepth : ContrVert hT r f → ℕ
  | ⟨y, i⟩ => if y.1 = r then 0 else f (hT.treeParent r y.1) + (i.1 + 1)

private lemma contrDepth_top (hf_root : f r = 0) (y : ContrRep hT r f) :
    contrDepth hT r f (contrTop hT r f y) = f y.1 := by
  rcases y with ⟨x, hx⟩; by_cases hxr : x = r
  · simp [contrDepth, contrTop, hxr, hf_root]
  · have hlt : f (hT.treeParent r x) < f x := hx.resolve_left hxr
    have hsteps : contrSteps hT r f ⟨x, hx⟩ = f x - f (hT.treeParent r x) := by
      simp [contrSteps, hxr]
    simp only [contrDepth, contrTop, hxr, ↓reduceIte, hsteps]; omega

private noncomputable def contrMap (x : I) : ContrRep hT r f :=
  if hx : x = r then ⟨x, Or.inl hx⟩
  else if hlt : f (hT.treeParent r x) < f x then ⟨x, Or.inr hlt⟩
  else contrMap (hT.treeParent r x)
termination_by T.dist r x
decreasing_by
  have hlen := hT.vertexLength_treeParent_add_one hx
  rw [vertexLength_def, vertexLength_def] at hlen; omega

private lemma f_and_isAncestor_contrMap
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (x : I) :
    f (contrMap hT r f x).1 = f x ∧ hT.IsAncestor r (contrMap hT r f x).1 x := by
  suffices h : ∀ n (x : I), T.dist r x = n →
      f (contrMap hT r f x).1 = f x ∧ hT.IsAncestor r (contrMap hT r f x).1 x from
    h (T.dist r x) x rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x _; rw [contrMap]; by_cases hxr : x = r
    · simp [hxr]
    · simp only [hxr, ↓reduceDIte]; by_cases hlt : f (hT.treeParent r x) < f x
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        have hle : f (hT.treeParent r x) ≤ f x := hf_mono (hT.treeParent_isAncestor hxr)
        have hlen := hT.vertexLength_treeParent_add_one hxr
        rw [vertexLength_def, vertexLength_def] at hlen
        obtain ⟨hf_rec, hanc_rec⟩ := ih (T.dist r (hT.treeParent r x)) (by omega) _ rfl
        exact ⟨hf_rec.trans (by omega), hT.isAncestor_trans hanc_rec (hT.treeParent_isAncestor hxr)⟩

private lemma contrMap_val_eq_self (y : ContrRep hT r f) : contrMap hT r f y.1 = y := by
  rcases y with ⟨x, hx⟩; rw [contrMap]; by_cases hxr : x = r
  · exact Subtype.ext (by simp [hxr])
  · have hlt : f (hT.treeParent r x) < f x := hx.resolve_left hxr
    exact Subtype.ext (by simp [hxr, hlt])

private noncomputable def contrParent (s : ContrVert hT r f) : ContrVert hT r f :=
  if _ : s.1.1 = r then contrRoot hT r f
  else if _ : 0 < s.2.1 then ⟨s.1, ⟨s.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2.2⟩⟩
  else contrTop hT r f (contrMap hT r f (hT.treeParent r s.1.1))

private lemma contrParent_eq_sub
    {y : ContrRep hT r f} {i : Fin (contrSteps hT r f y)} (hyr : y.1 ≠ r) (hi : 0 < i.1) :
    contrParent hT r f ⟨y, i⟩ =
      ⟨y, ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩⟩ := by
  simp only [contrParent, hyr, hi, ↓reduceDIte]; rfl

private lemma contrParent_eq_top
    {y : ContrRep hT r f} {i : Fin (contrSteps hT r f y)} (hyr : y.1 ≠ r) (hi : i.1 = 0) :
    contrParent hT r f ⟨y, i⟩ =
      contrTop hT r f (contrMap hT r f (hT.treeParent r y.1)) := by
  have h0 : ¬ 0 < i.1 := by omega
  simp only [contrParent, hyr, h0, ↓reduceDIte]

private lemma contrDepth_contrParent_add_one
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    {s : ContrVert hT r f} (hs : s ≠ contrRoot hT r f) :
    contrDepth hT r f (contrParent hT r f s) + 1 = contrDepth hT r f s := by
  rcases s with ⟨y, i⟩
  have hyr : y.1 ≠ r := fun h ↦ hs (contrVert_eq_root_of_val_eq hT r f h)
  by_cases hi : 0 < i.1
  · rw [contrParent_eq_sub hT r f hyr hi]; simp only [contrDepth, hyr, ↓reduceIte]; omega
  · rw [contrParent_eq_top hT r f hyr (by omega), contrDepth_top hT r f hf_root,
      (f_and_isAncestor_contrMap hT r f hf_mono _).1]
    simp only [contrDepth, hyr, ↓reduceIte]; omega

private noncomputable def contrGraph
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0) :
    SimpleGraph (ContrVert hT r f) where
  Adj a b := (a ≠ contrRoot hT r f ∧ contrParent hT r f a = b) ∨
    (b ≠ contrRoot hT r f ∧ contrParent hT r f b = a)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨ha, hpa⟩ | ⟨ha, hpa⟩
    all_goals
      have hdep := contrDepth_contrParent_add_one hT r f hf_mono hf_root ha
      rw [hpa] at hdep; omega⟩

private lemma contrGraph_isTree
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0) :
    (contrGraph hT r f hf_mono hf_root).IsTree := by
  let S := contrGraph hT r f hf_mono hf_root
  have hreach_root : ∀ s : ContrVert hT r f, S.Reachable (contrRoot hT r f) s := by
    suffices h : ∀ n (s : ContrVert hT r f), contrDepth hT r f s = n →
        S.Reachable (contrRoot hT r f) s from fun s ↦ h (contrDepth hT r f s) s rfl
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hds; by_cases hs : s = contrRoot hT r f
      · subst hs; exact .refl _
      · have hdep := contrDepth_contrParent_add_one hT r f hf_mono hf_root hs
        exact (ih _ (by omega) _ rfl).trans (Adj.reachable (show S.Adj _ s from Or.inr ⟨hs, rfl⟩))
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ (hreach_root a).symm.trans (hreach_root b),
    ⟨contrRoot hT r f⟩⟩, ?_⟩
  refine isAcyclic_of_forall_adj_le_eq (contrDepth hT r f) fun v u w hvu hvw hu hw ↦ ?_
  have hstep : ∀ {z : ContrVert hT r f}, S.Adj v z → contrDepth hT r f z ≤ contrDepth hT r f v →
      v ≠ contrRoot hT r f ∧ contrParent hT r f v = z := fun hvz hle ↦ by
    rcases hvz with h1 | ⟨hz, hzp⟩
    · exact h1
    · have hdep := contrDepth_contrParent_add_one hT r f hf_mono hf_root hz
      rw [hzp] at hdep; omega
  exact (hstep hvu hu).2.symm.trans (hstep hvw hw).2

private lemma contrGraph_dist_root
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    (s : ContrVert hT r f) :
    (contrGraph hT r f hf_mono hf_root).dist (contrRoot hT r f) s = contrDepth hT r f s := by
  let S := contrGraph hT r f hf_mono hf_root
  change S.dist (contrRoot hT r f) s = contrDepth hT r f s
  apply le_antisymm
  · suffices h : ∀ n (s : ContrVert hT r f), contrDepth hT r f s = n →
        S.dist (contrRoot hT r f) s ≤ n from h (contrDepth hT r f s) s rfl
    intro n; induction n with
    | zero =>
      intro s hds; by_cases hs : s = contrRoot hT r f
      · subst hs; simp
      · have hdep := contrDepth_contrParent_add_one hT r f hf_mono hf_root hs; omega
    | succ n ih =>
      intro s hds; by_cases hs : s = contrRoot hT r f
      · subst hs; simp [contrDepth, contrRoot] at hds
      · have hdep := contrDepth_contrParent_add_one hT r f hf_mono hf_root hs
        have hdist_par := ih (contrParent hT r f s) (by omega)
        have htri := (contrGraph_isTree hT r f hf_mono hf_root).connected.dist_triangle
          (u := contrRoot hT r f) (v := contrParent hT r f s) (w := s)
        have hadj_d : S.dist (contrParent hT r f s) s = 1 :=
          dist_eq_one_iff_adj.mpr (Or.inr ⟨hs, rfl⟩)
        change (contrGraph hT r f hf_mono hf_root).dist _ _ ≤ _ at hdist_par
        dsimp only [S] at htri hadj_d ⊢; omega
  · obtain ⟨p, hp⟩ :=
      (contrGraph_isTree hT r f hf_mono hf_root).connected.exists_walk_length_eq_dist
        (contrRoot hT r f) s
    have hwalk : ∀ {a b : ContrVert hT r f} (q : S.Walk a b),
        (contrDepth hT r f b : ℤ) - (contrDepth hT r f a : ℤ) ≤ q.length := fun q ↦ by
      induction q with
      | nil => simp
      | @cons x y z hxy q' ih =>
        have hstep : (contrDepth hT r f y : ℤ) - (contrDepth hT r f x : ℤ) ≤ 1 := by
          rcases hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
          · have hd := contrDepth_contrParent_add_one hT r f hf_mono hf_root hx; omega
          · have hd := contrDepth_contrParent_add_one hT r f hf_mono hf_root hy; omega
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
    have hq := hwalk p
    have hdr : contrDepth hT r f (contrRoot hT r f) = 0 := by simp [contrDepth, contrRoot]
    change p.length = S.dist (contrRoot hT r f) s at hp; rw [hdr, hp] at hq; omega

private lemma contrGraph_isChild_parent
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    {s : ContrVert hT r f} (hs : s ≠ contrRoot hT r f) :
    (contrGraph_isTree hT r f hf_mono hf_root).IsChild (contrRoot hT r f)
      (contrParent hT r f s) s := by
  rw [(contrGraph_isTree hT r f hf_mono hf_root).isChild_iff_adj_and_dist_eq]
  refine ⟨Or.inr ⟨hs, rfl⟩, ?_⟩; rw [contrGraph_dist_root, contrGraph_dist_root]
  exact (contrDepth_contrParent_add_one hT r f hf_mono hf_root hs).symm

private lemma isAncestor_of_contrGraph_ancestor
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    {a b : ContrVert hT r f}
    (hab : (contrGraph_isTree hT r f hf_mono hf_root).IsAncestor (contrRoot hT r f) a b) :
    hT.IsAncestor r a.1.1 b.1.1 := by
  let hS := contrGraph_isTree hT r f hf_mono hf_root
  suffices h : ∀ n (b : ContrVert hT r f), contrDepth hT r f b = n →
      hS.IsAncestor (contrRoot hT r f) a b → hT.IsAncestor r a.1.1 b.1.1 from
    h (contrDepth hT r f b) b rfl hab
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hdb hab'; by_cases hba : a = b
    · subst hba; exact hT.isAncestor_refl r _
    · have hbr : b ≠ contrRoot hT r f := fun h ↦ hba (hS.isAncestor_root_iff.mp (h ▸ hab'))
      have htp : hS.treeParent (contrRoot hT r f) b = contrParent hT r f b :=
        (hS.treeParent_eq_iff hbr).mpr (contrGraph_isChild_parent hT r f hf_mono hf_root hbr)
      have hpar_anc : hS.IsAncestor (contrRoot hT r f) a (contrParent hT r f b) := by
        rw [← htp]
        exact ((hS.isAncestor_iff_eq_or_isAncestor_treeParent hbr).mp hab').resolve_left hba
      have hdep := contrDepth_contrParent_add_one hT r f hf_mono hf_root hbr
      have h1 := ih (contrDepth hT r f (contrParent hT r f b)) (by omega) _ rfl hpar_anc
      have h2 : hT.IsAncestor r (contrParent hT r f b).1.1 b.1.1 := by
        rcases b with ⟨y, i⟩
        have hyr : y.1 ≠ r := fun hr ↦ hbr (contrVert_eq_root_of_val_eq hT r f hr)
        by_cases hi : 0 < i.1
        · rw [contrParent_eq_sub hT r f hyr hi]; simp
        · rw [contrParent_eq_top hT r f hyr (by omega)]
          exact hT.isAncestor_trans (f_and_isAncestor_contrMap hT r f hf_mono _).2
            (hT.treeParent_isAncestor hyr)
      exact hT.isAncestor_trans h1 h2

private lemma contrGraph_isAncestor_self_top
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    (y : ContrRep hT r f) (i : Fin (contrSteps hT r f y)) :
    (contrGraph_isTree hT r f hf_mono hf_root).IsAncestor (contrRoot hT r f)
      (⟨y, i⟩ : ContrVert hT r f) (contrTop hT r f y) := by
  let hS := contrGraph_isTree hT r f hf_mono hf_root
  suffices h : ∀ k (i : Fin (contrSteps hT r f y)), contrSteps hT r f y - 1 - i.1 = k →
      hS.IsAncestor (contrRoot hT r f) (⟨y, i⟩ : ContrVert hT r f) (contrTop hT r f y) from
    h (contrSteps hT r f y - 1 - i.1) i rfl
  intro k; induction k with
  | zero =>
    intro i hik
    have hi_eq : i = ⟨contrSteps hT r f y - 1, Nat.sub_lt (contrSteps_pos hT r f y) Nat.one_pos⟩ :=
      Fin.ext (by dsimp; have := i.2; omega)
    rw [hi_eq]; exact hS.isAncestor_refl _ _
  | succ k ih =>
    intro i hik
    have hyr : y.1 ≠ r := fun hr ↦ by
      have hs1 : contrSteps hT r f y = 1 := by simp [contrSteps, hr]
      omega
    let i' : Fin (contrSteps hT r f y) := ⟨i.1 + 1, by omega⟩
    let s' : ContrVert hT r f := ⟨y, i'⟩
    have hs'_ne : s' ≠ contrRoot hT r f := fun hs ↦ hyr (congrArg (fun s ↦ s.1.1) hs)
    have hpar : contrParent hT r f s' = ⟨y, i⟩ := by
      rw [contrParent_eq_sub hT r f hyr (by dsimp [i']; omega)]
      exact Sigma.ext rfl (by simp [i'])
    have hchild : hS.IsAncestor (contrRoot hT r f) (⟨y, i⟩ : ContrVert hT r f) s' := by
      rw [← hpar]; exact (contrGraph_isChild_parent hT r f hf_mono hf_root hs'_ne).isAncestor
    exact hS.isAncestor_trans hchild (ih i' (by dsimp [i']; omega))

private lemma contrGraph_isAncestor_top_of_isAncestor
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    {y : ContrRep hT r f} {x : I} (hyx : hT.IsAncestor r y.1 x) :
    (contrGraph_isTree hT r f hf_mono hf_root).IsAncestor (contrRoot hT r f)
      (contrTop hT r f y) (contrTop hT r f (contrMap hT r f x)) := by
  let hS := contrGraph_isTree hT r f hf_mono hf_root
  suffices h : ∀ n (x : I), T.dist r x = n → hT.IsAncestor r y.1 x →
      hS.IsAncestor (contrRoot hT r f) (contrTop hT r f y)
        (contrTop hT r f (contrMap hT r f x)) from h (T.dist r x) x rfl hyx
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hdx hyx'; by_cases hxy : x = y.1
    · subst hxy; rw [contrMap_val_eq_self]; exact hS.isAncestor_refl _ _
    · have hxr : x ≠ r := by rintro rfl; exact hxy (hT.isAncestor_root_iff.mp hyx').symm
      have hy_par : hT.IsAncestor r y.1 (hT.treeParent r x) :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hyx').resolve_left (Ne.symm hxy)
      have hlen := hT.vertexLength_treeParent_add_one hxr
      rw [vertexLength_def, vertexLength_def] at hlen
      have hrec := ih (T.dist r (hT.treeParent r x)) (by omega) _ rfl hy_par
      rw [contrMap]; simp only [hxr, ↓reduceDIte]
      by_cases hlt : f (hT.treeParent r x) < f x
      · simp only [hlt, ↓reduceDIte]
        let s₀ : ContrVert hT r f := ⟨⟨x, Or.inr hlt⟩, ⟨0, contrSteps_pos hT r f _⟩⟩
        have hx0_par := contrParent_eq_top hT r f hxr (y := ⟨x, Or.inr hlt⟩)
          (i := ⟨0, contrSteps_pos hT r f _⟩) rfl
        have hx0_ne : s₀ ≠ contrRoot hT r f := fun h ↦ hxr (congrArg (fun s ↦ s.1.1) h)
        have hchild : hS.IsAncestor (contrRoot hT r f)
            (contrTop hT r f (contrMap hT r f (hT.treeParent r x))) s₀ := by
          rw [← hx0_par]; exact (contrGraph_isChild_parent hT r f hf_mono hf_root hx0_ne).isAncestor
        exact hS.isAncestor_trans hrec
          (hS.isAncestor_trans hchild (contrGraph_isAncestor_self_top hT r f hf_mono hf_root _ _))
      · simp only [hlt, ↓reduceDIte]; exact hrec

private lemma contrGraph_child_sector
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0)
    {a b : ContrVert hT r f}
    (hab : (contrGraph_isTree hT r f hf_mono hf_root).IsAncestor (contrRoot hT r f) a b)
    (hba : b ≠ a) :
    let hS := contrGraph_isTree hT r f hf_mono hf_root
    hS.IsChild (contrRoot hT r f) a (hS.uniquePath a b).snd ∧
      ∀ w ∈ (hS.uniquePath a b).support, w ≠ a →
        w ∈ hS.sector (contrRoot hT r f) (hS.uniquePath a b).snd := by
  let S := contrGraph hT r f hf_mono hf_root; let hS := contrGraph_isTree hT r f hf_mono hf_root
  let p := hS.uniquePath a b; let c := p.snd
  have hadj : S.Adj a c := p.adj_snd (Walk.not_nil_of_ne hba.symm)
  have hspl := hS.uniquePath_append_of_mem_support hab
  have hc_anc : hS.IsAncestor (contrRoot hT r f) c b := by
    rw [IsTree.isAncestor_def, ← hspl]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (p.getVert_mem_support 1))
  have hc_child : hS.IsChild (contrRoot hT r f) a c := by
    rw [hS.isChild_iff_adj_and_dist_eq]; refine ⟨hadj, ?_⟩
    have hadd1 := hS.isAncestor_iff_dist_add_dist_eq.mp hab
    have hadd2 := hS.isAncestor_iff_dist_add_dist_eq.mp hc_anc
    have hadd3 := hS.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support 1)
    have hdc : S.dist a c = 1 := dist_eq_one_iff_adj.mpr hadj
    have htri := hS.connected.dist_triangle (u := contrRoot hT r f) (v := a) (w := c)
    change S.dist (contrRoot hT r f) c ≤ S.dist (contrRoot hT r f) a + S.dist a c at htri
    change S.dist a c + S.dist c b = S.dist a b at hadd3
    dsimp only [S] at hdc htri hadd3 ⊢; omega
  refine ⟨hc_child, fun w hw hwa ↦ ?_⟩
  obtain ⟨i, hgi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi_pos : 1 ≤ i := by
    by_contra h0; have hi0 : i = 0 := by omega
    subst hi0; exact hwa (by simpa [p] using hgi.symm)
  let p_w : S.Walk a w := (p.take i).copy rfl hgi
  have hdisj_p := ((Walk.isPath_append _ p).mp (hspl ▸ hS.uniquePath_isPath _ b)).2.2
  have hpw_isPath : p_w.IsPath := (Walk.isPath_copy _ _ _).mpr ((hS.uniquePath_isPath a b).take i)
  have hpw_path : ((hS.uniquePath (contrRoot hT r f) a).append p_w).IsPath :=
    (Walk.isPath_append _ p_w).mpr ⟨hS.uniquePath_isPath _ _, hpw_isPath.tail, fun z hz hzp ↦
      hdisj_p hz (support_tail_take_subset p i (by simpa [p_w] using hzp))⟩
  have heq_w := hS.uniquePath_eq_of_isPath hpw_path
  have hc_pw : c ∈ p_w.support := by
    have hg1 : (p.take i).getVert 1 = c := by rw [Walk.take_getVert, min_eq_right hi_pos]
    rw [Walk.support_copy, ← hg1]; exact (p.take i).getVert_mem_support 1
  rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← heq_w]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hc_pw)

private lemma contrGraph_dist_eq
    (hf_mono : ∀ ⦃a b : I⦄, hT.IsAncestor r a b → f a ≤ f b) (hf_root : f r = 0) (x z : I) :
    let m := hT.median x z r
    (contrGraph hT r f hf_mono hf_root).dist
        (contrTop hT r f (contrMap hT r f x))
        (contrTop hT r f (contrMap hT r f z)) = (f x - f m) + (f z - f m) := by
  intro m
  let S := contrGraph hT r f hf_mono hf_root; let hS := contrGraph_isTree hT r f hf_mono hf_root
  let a := contrTop hT r f (contrMap hT r f m)
  let b₁ := contrTop hT r f (contrMap hT r f x)
  let b₂ := contrTop hT r f (contrMap hT r f z)
  have hm_x : hT.IsAncestor r m x := by
    rw [IsTree.isAncestor_def, ← hT.uniquePath_reverse x r, Walk.support_reverse, List.mem_reverse]
    exact hT.median_mem_uniquePath_right x z r
  have hm_z : hT.IsAncestor r m z := by
    rw [IsTree.isAncestor_def, ← hT.uniquePath_reverse z r, Walk.support_reverse, List.mem_reverse]
    exact hT.median_mem_uniquePath_mid x z r
  have ha_b₁ := contrGraph_isAncestor_top_of_isAncestor hT r f hf_mono hf_root
    (hT.isAncestor_trans (f_and_isAncestor_contrMap hT r f hf_mono m).2 hm_x)
  have ha_b₂ := contrGraph_isAncestor_top_of_isAncestor hT r f hf_mono hf_root
    (hT.isAncestor_trans (f_and_isAncestor_contrMap hT r f hf_mono m).2 hm_z)
  have hda : S.dist (contrRoot hT r f) a = f m := by
    rw [contrGraph_dist_root, contrDepth_top hT r f hf_root,
      (f_and_isAncestor_contrMap hT r f hf_mono m).1]
  have hdb₁ : S.dist (contrRoot hT r f) b₁ = f x := by
    rw [contrGraph_dist_root, contrDepth_top hT r f hf_root,
      (f_and_isAncestor_contrMap hT r f hf_mono x).1]
  have hdb₂ : S.dist (contrRoot hT r f) b₂ = f z := by
    rw [contrGraph_dist_root, contrDepth_top hT r f hf_root,
      (f_and_isAncestor_contrMap hT r f hf_mono z).1]
  have hd_ab₁ : S.dist a b₁ = f x - f m := by
    have h := hS.isAncestor_iff_dist_add_dist_eq.mp ha_b₁
    change S.dist (contrRoot hT r f) a + S.dist a b₁ = S.dist (contrRoot hT r f) b₁ at h; omega
  have hd_ab₂ : S.dist a b₂ = f z - f m := by
    have h := hS.isAncestor_iff_dist_add_dist_eq.mp ha_b₂
    change S.dist (contrRoot hT r f) a + S.dist a b₂ = S.dist (contrRoot hT r f) b₂ at h; omega
  suffices hsplit : S.dist b₁ b₂ = S.dist b₁ a + S.dist a b₂ by
    change S.dist b₁ b₂ = (f x - f m) + (f z - f m); rw [hsplit, dist_comm, hd_ab₁, hd_ab₂]
  by_cases hb₁a : b₁ = a; · rw [hb₁a, dist_self, zero_add]
  by_cases hb₂a : b₂ = a; · rw [hb₂a, dist_self, add_zero]
  obtain ⟨hc₁_child, hsec₁⟩ := contrGraph_child_sector hT r f hf_mono hf_root ha_b₁ hb₁a
  obtain ⟨hc₂_child, hsec₂⟩ := contrGraph_child_sector hT r f hf_mono hf_root ha_b₂ hb₂a
  have hc_ne : (hS.uniquePath a b₁).snd ≠ (hS.uniquePath a b₂).snd := by
    intro heq; let c := (hS.uniquePath a b₁).snd
    have hc_ne_root : c ≠ contrRoot hT r f := hc₁_child.ne_root
    have hc_par : contrParent hT r f c = a :=
      ((hS.treeParent_eq_iff hc_ne_root).mpr
        (contrGraph_isChild_parent hT r f hf_mono hf_root hc_ne_root)).symm.trans
        (hS.isAncestor_treeParent_of_isChild hc₁_child)
    have hc_val_ne : c.1.1 ≠ r := fun hr ↦ hc_ne_root (contrVert_eq_root_of_val_eq hT r f hr)
    have hc_anc_b₁ : hS.IsAncestor (contrRoot hT r f) c b₁ :=
      (hS.mem_sector_iff).mp (hsec₁ b₁ (Walk.end_mem_support _) hb₁a)
    have hc_anc_b₂' : hS.IsAncestor (contrRoot hT r f) c b₂ := by
      change hS.IsAncestor (contrRoot hT r f) (hS.uniquePath a b₁).snd b₂
      rw [heq, ← hS.mem_sector_iff]; exact hsec₂ b₂ (Walk.end_mem_support _) hb₂a
    rcases c with ⟨yc, ic⟩; dsimp at hc_val_ne hc_par hc_anc_b₁ hc_anc_b₂'
    have hc_i0 : ic.1 = 0 := by
      by_contra hi0; have hpos : 0 < ic.1 := Nat.pos_of_ne_zero hi0
      rw [contrParent_eq_sub hT r f hc_val_ne hpos] at hc_par
      have hfst : yc = contrMap hT r f m := congrArg Sigma.fst hc_par
      have hidx : ic.1 - 1 = (contrTop hT r f (contrMap hT r f m)).2.1 :=
        congrArg (fun s : ContrVert hT r f ↦ s.2.1) hc_par
      dsimp [contrTop] at hidx
      have hic_lt : ic.1 < contrSteps hT r f (contrMap hT r f m) := hfst ▸ ic.2; omega
    rw [contrParent_eq_top hT r f hc_val_ne hc_i0] at hc_par
    have hcm_eq : contrMap hT r f (hT.treeParent r yc.1) = contrMap hT r f m :=
      congrArg (fun s : ContrVert hT r f ↦ s.1) hc_par
    have hf_par_eq : f (hT.treeParent r yc.1) = f m := by
      have h1 := (f_and_isAncestor_contrMap hT r f hf_mono (hT.treeParent r yc.1)).1
      have h2 := (f_and_isAncestor_contrMap hT r f hf_mono m).1
      have h3 : f (contrMap hT r f (hT.treeParent r yc.1)).1 =
          f (contrMap hT r f m).1 := congrArg (fun y : ContrRep hT r f ↦ f y.1) hcm_eq
      omega
    have hf_lt_c : f m < f yc.1 := by rw [← hf_par_eq]; exact yc.2.resolve_left hc_val_ne
    have hcx := hT.isAncestor_trans (isAncestor_of_contrGraph_ancestor hT r f hf_mono hf_root
      hc_anc_b₁) (f_and_isAncestor_contrMap hT r f hf_mono x).2
    have hcz := hT.isAncestor_trans (isAncestor_of_contrGraph_ancestor hT r f hf_mono hf_root
      hc_anc_b₂') (f_and_isAncestor_contrMap hT r f hf_mono z).2
    dsimp only at hcx hcz
    have hdx_c := hT.isAncestor_iff_dist_add_dist_eq.mp hcx
    have hdz_c := hT.isAncestor_iff_dist_add_dist_eq.mp hcz
    have hdx_m := hT.isAncestor_iff_dist_add_dist_eq.mp hm_x
    have hdz_m := hT.isAncestor_iff_dist_add_dist_eq.mp hm_z
    have hmed_xz := hT.dist_add_dist_median x z r
    have htri := hT.connected.dist_triangle (u := x) (v := yc.1) (w := z)
    have hdist_le : T.dist r yc.1 ≤ T.dist r m := by
      dsimp only [m] at hdx_m hdz_m hmed_xz ⊢
      rw [dist_comm (u := x) (v := yc.1)] at htri
      rw [dist_comm (u := x) (v := hT.median x z r)] at hmed_xz; omega
    have hfc_le : f yc.1 ≤ f m := hf_mono (isAncestor_of_isAncestor_of_dist_le hT hcx hm_x hdist_le)
    omega
  have hinter : ∀ w ∈ (hS.uniquePath b₁ a).support, w ∈ (hS.uniquePath a b₂).support → w = a := by
    intro w hw1 hw2; by_contra hwa
    rw [← hS.uniquePath_reverse a b₁, Walk.support_reverse, List.mem_reverse] at hw1
    exact Set.disjoint_left.mp (hS.disjoint_sector_of_isChild_ne hc₁_child hc₂_child hc_ne)
      (hsec₁ w hw1 hwa) (hsec₂ w hw2 hwa)
  have hp_eq := hS.uniquePath_eq_of_isPath
    (walk_isPath_append_of_inter_eq (hS.uniquePath_isPath b₁ a) (hS.uniquePath_isPath a b₂) hinter)
  change S.dist b₁ b₂ = S.dist b₁ a + S.dist a b₂
  rw [← hS.uniquePath_length_eq_dist b₁ b₂, ← hp_eq, Walk.length_append,
    hS.uniquePath_length_eq_dist, hS.uniquePath_length_eq_dist]

end TreeMetricContraction

/-! ### 3. `\label{kerr2}`: `(1, 6 * odw(G))`-Quasi-Isometry from Bounded `odw` -/

section KerrTwo

section KerrTwoClaims

variable {V I₀ : Type*} {G : SimpleGraph V} (hconn : G.Connected)
  {T₀ : SimpleGraph I₀} {B₀ : I₀ → Set V} (hTD₀ : G.IsTreeDecomposition T₀ B₀)
  {k : ℕ} (hdiam : ∀ t : I₀, ∀ u ∈ B₀ t, ∀ v ∈ B₀ t, G.dist u v ≤ k)
  (r₀ : I₀) (rG : V) (hrG : rG ∈ B₀ r₀)
  (β : I₀ → V) (hβ_mem : ∀ t : I₀, β t ∈ B₀ t) (φ : V → I₀) (hφ : ∀ v : V, v ∈ B₀ (φ v))
  (f : I₀ → ℕ) (hf_def : ∀ t : I₀, f t = G.dist (β t) rG)
  (hf_mono : ∀ ⦃s t : I₀⦄, hTD₀.isTree.IsAncestor r₀ s t → f s ≤ f t)

include hconn hdiam hrG hβ_mem hφ hf_def hf_mono in
private lemma kerr2_claim1 {v : V} {t : I₀}
    (ht : t ∈ (hTD₀.isTree.uniquePath r₀ (φ v)).support) :
    f (φ v) - f t ≤ G.dist v (β t) + k ∧ G.dist v (β t) ≤ (f (φ v) - f t) + 3 * k := by
  have ht_le : f t ≤ f (φ v) := hf_mono ht
  have hβv : G.dist (β (φ v)) v ≤ k := hdiam (φ v) (β (φ v)) (hβ_mem (φ v)) v (hφ v)
  refine ⟨?_, ?_⟩
  · have h1 := hconn.dist_triangle (u := β (φ v)) (v := β t) (w := rG)
    have h2 := hconn.dist_triangle (u := β (φ v)) (v := v) (w := β t)
    rw [hf_def (φ v), hf_def t]; omega
  · obtain ⟨P, hP_len⟩ := hconn.exists_walk_length_eq_dist (β (φ v)) rG
    have ht_rev : t ∈ (hTD₀.isTree.uniquePath (φ v) r₀).support := by
      rw [← hTD₀.isTree.uniquePath_reverse r₀ (φ v), Walk.support_reverse, List.mem_reverse]
      exact ht
    obtain ⟨x, hxP, hx_bag⟩ :=
      hTD₀.exists_mem_bag_of_walk_of_mem_path ht_rev (hβ_mem (φ v)) hrG P
    have hsplit : G.dist (β (φ v)) x + G.dist x rG ≤ G.dist (β (φ v)) rG := by
      rw [← hP_len]; exact dist_add_dist_le_of_mem_support hxP
    have htx : G.dist x (β t) ≤ k := hdiam t x hx_bag (β t) (hβ_mem t)
    have h1 := hconn.dist_triangle (u := β t) (v := x) (w := rG)
    have h2 := hconn.dist_triangle (u := v) (v := β (φ v)) (w := β t)
    have h3 := hconn.dist_triangle (u := β (φ v)) (v := x) (w := β t)
    have hc1 : G.dist (β t) x = G.dist x (β t) := dist_comm
    have hc2 : G.dist v (β (φ v)) = G.dist (β (φ v)) v := dist_comm
    rw [hf_def (φ v), hf_def t]; omega

include hconn hdiam hrG hβ_mem hφ hf_def hf_mono in
private lemma kerr2_claim2 (u v : V) :
    let t := hTD₀.isTree.median (φ u) (φ v) r₀
    (f (φ u) - f t) + (f (φ v) - f t) ≤ G.dist u v + 4 * k ∧
      G.dist u v ≤ (f (φ u) - f t) + (f (φ v) - f t) + 6 * k := by
  intro t
  have ht_u : t ∈ (hTD₀.isTree.uniquePath r₀ (φ u)).support := by
    rw [← hTD₀.isTree.uniquePath_reverse (φ u) r₀, Walk.support_reverse, List.mem_reverse]
    exact hTD₀.isTree.median_mem_uniquePath_right (φ u) (φ v) r₀
  have ht_v : t ∈ (hTD₀.isTree.uniquePath r₀ (φ v)).support := by
    rw [← hTD₀.isTree.uniquePath_reverse (φ v) r₀, Walk.support_reverse, List.mem_reverse]
    exact hTD₀.isTree.median_mem_uniquePath_mid (φ u) (φ v) r₀
  have h1u := kerr2_claim1 hconn hTD₀ hdiam r₀ rG hrG β hβ_mem φ hφ f hf_def hf_mono ht_u
  have h1v := kerr2_claim1 hconn hTD₀ hdiam r₀ rG hrG β hβ_mem φ hφ f hf_def hf_mono ht_v
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP_len⟩ := hconn.exists_walk_length_eq_dist u v
    obtain ⟨x, hxP, hx_bag⟩ := hTD₀.exists_mem_bag_of_walk_of_mem_path
      (hTD₀.isTree.median_mem_uniquePath_left (φ u) (φ v) r₀) (hφ u) (hφ v) P
    have hsplit : G.dist u x + G.dist x v ≤ G.dist u v := by
      rw [← hP_len]; exact dist_add_dist_le_of_mem_support hxP
    have htx : G.dist x (β t) ≤ k := hdiam t x hx_bag (β t) (hβ_mem t)
    have htri_u := hconn.dist_triangle (u := u) (v := x) (w := β t)
    have htri_v := hconn.dist_triangle (u := v) (v := x) (w := β t)
    have hc : G.dist v x = G.dist x v := dist_comm; omega
  · have htri := hconn.dist_triangle (u := u) (v := β t) (w := v)
    have hc : G.dist (β t) v = G.dist v (β t) := dist_comm; omega

end KerrTwoClaims

/-- **Theorem `\label{kerr2}` (`main.tex:551–643`)**: Every connected graph `G : SimpleGraph V`
(`V : Type u`) with finite outer diameter-width `G.odw ≠ ⊤` admits a `(1, 6 * G.odw.toNat)`-
quasi-isometry (`Papers.arxiv_2306_13282.IsGraphQuasiIsometry`) into a tree
`T : SimpleGraph W` in `Type u`. -/
theorem exists_isGraphQuasiIsometry_one_six_mul_odw {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) (hfin : G.odw ≠ ⊤) :
    ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
      T.IsTree ∧ IsGraphQuasiIsometry G T 1 (6 * G.odw.toNat : ℝ) φ := by
  classical
  let k : ℕ := G.odw.toNat
  have hodw_le : G.odw ≤ (k : ℕ∞) := (ENat.natCast_toNat hfin).symm.le
  obtain ⟨I, T, X, hTD, hdiam_inf⟩ := odw_le_iff.mp hodw_le
  obtain ⟨hT₀, hTD₀, hne₀⟩ := hTD.exists_nonempty_bags hconn
  let I₀ : Type u := {t : I // (X t).Nonempty}
  let T₀ : SimpleGraph I₀ := T.induce {t : I | (X t).Nonempty}
  let B₀ : I₀ → Set V := fun t ↦ X t.1
  have hdiam₀ : ∀ t : I₀, ∀ u ∈ B₀ t, ∀ v ∈ B₀ t, G.dist u v ≤ k := fun t u hu v hv ↦ by
    have hed := outerDiameter_le_iff.mp hdiam_inf t.1 u hu v hv
    rwa [← (hconn u v).coe_dist_eq_edist, Nat.cast_le] at hed
  let φ₀ : V → I₀ := fun v ↦ Classical.choose (hTD₀.exists_mem_of_vertex v)
  have hφ₀ : ∀ v : V, v ∈ B₀ (φ₀ v) := fun v ↦ Classical.choose_spec (hTD₀.exists_mem_of_vertex v)
  let rG : V := hconn.nonempty.some; let r₀ : I₀ := φ₀ rG
  have hrG : rG ∈ B₀ r₀ := hφ₀ rG
  have hex_min : ∀ t : I₀, ∃ x ∈ B₀ t, ∀ y ∈ B₀ t, G.dist x rG ≤ G.dist y rG := fun t ↦ by
    obtain ⟨x, hx_mem, hxd⟩ := Nat.sInf_mem ((hne₀ t).image (fun y ↦ G.dist y rG))
    exact ⟨x, hx_mem, fun y hy ↦ le_of_eq_of_le hxd (Nat.sInf_le ⟨y, hy, rfl⟩)⟩
  let β : I₀ → V := fun t ↦ Classical.choose (hex_min t)
  have hβ_mem : ∀ t : I₀, β t ∈ B₀ t := fun t ↦ (Classical.choose_spec (hex_min t)).1
  have hβ_min : ∀ t : I₀, ∀ y ∈ B₀ t, G.dist (β t) rG ≤ G.dist y rG :=
    fun t ↦ (Classical.choose_spec (hex_min t)).2
  let f₀ : I₀ → ℕ := fun t ↦ G.dist (β t) rG
  have hf₀_root : f₀ r₀ = 0 := by
    have hle : G.dist (β r₀) rG ≤ G.dist rG rG := hβ_min r₀ rG hrG
    rw [dist_self] at hle; exact Nat.eq_zero_of_le_zero hle
  have hf₀_mono : ∀ ⦃s t : I₀⦄, hT₀.IsAncestor r₀ s t → f₀ s ≤ f₀ t := by
    intro s t hst
    have hst_rev : s ∈ (hT₀.uniquePath t r₀).support := by
      rw [← hT₀.uniquePath_reverse r₀ t, Walk.support_reverse, List.mem_reverse]; exact hst
    obtain ⟨P, hP_len⟩ := hconn.exists_walk_length_eq_dist (β t) rG
    obtain ⟨x, hxP, hx_bag⟩ := hTD₀.exists_mem_bag_of_walk_of_mem_path hst_rev (hβ_mem t) hrG P
    have hsplit : G.dist (β t) x + G.dist x rG ≤ G.dist (β t) rG := by
      rw [← hP_len]; exact dist_add_dist_le_of_mem_support hxP
    have hmin := hβ_min s x hx_bag; simp only [f₀]; omega
  let H₁ : T₀.Subgraph := T₀.subtreeHull (Set.range φ₀)
  have hH₁ : H₁.IsSubtree := hT₀.isSubtree_subtreeHull ⟨r₀, rG, rfl⟩
  let T₁ : SimpleGraph H₁.verts := H₁.coe; let hT₁ : T₁.IsTree := hH₁.isTree
  let φ₁ : V → H₁.verts := fun v ↦ ⟨φ₀ v, T₀.subset_verts_subtreeHull (Set.range φ₀) ⟨v, rfl⟩⟩
  let r₁ : H₁.verts := φ₁ rG; let f₁ : H₁.verts → ℕ := fun x ↦ f₀ x.1
  have hf₁_mono : ∀ ⦃a b : H₁.verts⦄, hT₁.IsAncestor r₁ a b → f₁ a ≤ f₁ b :=
    fun _ _ hab ↦ hf₀_mono ((mem_uniquePath_subtree_iff_of_isTree hT₀ hH₁).mp hab)
  let W : Type u := ContrVert hT₁ r₁ f₁
  let S : SimpleGraph W := contrGraph hT₁ r₁ f₁ hf₁_mono hf₀_root
  let hS : S.IsTree := contrGraph_isTree hT₁ r₁ f₁ hf₁_mono hf₀_root
  let ψ : V → W := fun v ↦ contrTop hT₁ r₁ f₁ (contrMap hT₁ r₁ f₁ (φ₁ v))
  have hdist_S : ∀ x y : V, S.dist (ψ x) (ψ y) =
      (f₀ (φ₀ x) - f₀ (hT₀.median (φ₀ x) (φ₀ y) r₀)) +
        (f₀ (φ₀ y) - f₀ (hT₀.median (φ₀ x) (φ₀ y) r₀)) := fun x y ↦ by
    have hcd := contrGraph_dist_eq hT₁ r₁ f₁ hf₁_mono hf₀_root (φ₁ x) (φ₁ y)
    have hmed : (hT₁.median (φ₁ x) (φ₁ y) r₁).1 = hT₀.median (φ₀ x) (φ₀ y) r₀ :=
      median_subtree_coe hT₀ hH₁ (φ₁ x) (φ₁ y) r₁
    simpa [ψ, f₁, hmed] using hcd
  refine ⟨W, S, ψ, hS, ?_⟩
  rw [isGraphQuasiIsometry_iff_of_connected hconn hS.connected]
  refine ⟨le_rfl, by positivity, fun u v ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := kerr2_claim2 hconn hTD₀ hdiam₀ r₀ rG hrG β hβ_mem φ₀ hφ₀ f₀
      (fun _ ↦ rfl) hf₀_mono u v
    rw [← hdist_S u v] at hlo hhi; refine ⟨?_, ?_⟩
    · rw [div_one, sub_le_iff_le_add]
      have hhi' : (G.dist u v : ℝ) ≤ (S.dist (ψ u) (ψ v) + 6 * k : ℕ) := by exact_mod_cast hhi
      push_cast at hhi'; linarith
    · have hlo' : (S.dist (ψ u) (ψ v) : ℝ) ≤ (G.dist u v + 4 * k : ℕ) := by exact_mod_cast hlo
      push_cast at hlo'; linarith
  · rcases s with ⟨y, i⟩
    by_cases hy : y.1 = r₁
    · have hs_root := contrVert_eq_root_of_val_eq hT₁ r₁ f₁ (s := ⟨y, i⟩) hy
      have hψ_root : ψ rG = contrRoot hT₁ r₁ f₁ := by
        apply contrVert_eq_root_of_val_eq hT₁ r₁ f₁
        dsimp only [ψ, contrTop]; rw [contrMap]; simp [r₁]
      refine ⟨rG, ?_⟩; rw [hs_root, hψ_root, dist_self, Nat.cast_zero]; positivity
    · obtain ⟨w, hw_path⟩ := exists_mem_uniquePath_range_of_mem_subtreeHull hT₀ φ₀ rG y.1.2
        (fun h ↦ hy (Subtype.ext h))
      have hw_sec : φ₁ w ∈ hT₁.sector r₁ y.1 :=
        (mem_uniquePath_subtree_iff_of_isTree hT₀ hH₁).mpr hw_path
      have hr_nsec : φ₁ rG ∉ hT₁.sector r₁ y.1 := by
        rw [IsTree.mem_sector_iff, hT₁.isAncestor_root_iff]; exact hy
      obtain ⟨p⟩ := hconn rG w
      obtain ⟨a, b, hadj, ha_nsec, hb_sec⟩ :=
        exists_adj_crossing_sector hT₁ r₁ y.1 φ₁ p hr_nsec hw_sec
      have hs_anc_b : hS.IsAncestor (contrRoot hT₁ r₁ f₁) ⟨y, i⟩ (ψ b) :=
        hS.isAncestor_trans (contrGraph_isAncestor_self_top hT₁ r₁ f₁ hf₁_mono hf₀_root y i)
          (contrGraph_isAncestor_top_of_isAncestor hT₁ r₁ f₁ hf₁_mono hf₀_root hb_sec)
      have hs_nanc_a : ¬ hS.IsAncestor (contrRoot hT₁ r₁ f₁) ⟨y, i⟩ (ψ a) := by
        intro ha_anc
        exact ha_nsec (hT₁.isAncestor_trans
          (isAncestor_of_contrGraph_ancestor hT₁ r₁ f₁ hf₁_mono hf₀_root ha_anc)
          (f_and_isAncestor_contrMap hT₁ r₁ f₁ hf₁_mono (φ₁ a)).2)
      have hsplit := hS.dist_add_dist_eq_of_mem_uniquePath_support
        (mem_uniquePath_of_mem_of_notMem hS hs_nanc_a hs_anc_b)
      obtain ⟨hlo, _⟩ := kerr2_claim2 hconn hTD₀ hdiam₀ r₀ rG hrG β hβ_mem φ₀ hφ₀ f₀
        (fun _ ↦ rfl) hf₀_mono a b
      rw [← hdist_S a b] at hlo
      have hdab : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hadj
      have hsum_le : S.dist (ψ a) ⟨y, i⟩ + S.dist (ψ b) ⟨y, i⟩ ≤ 4 * k + 1 := by
        have : S.dist (ψ b) ⟨y, i⟩ = S.dist ⟨y, i⟩ (ψ b) := dist_comm; omega
      have hmin : S.dist (ψ a) ⟨y, i⟩ ≤ 6 * k ∨ S.dist (ψ b) ⟨y, i⟩ ≤ 6 * k := by omega
      rcases hmin with hda | hdb
      · exact ⟨a, by exact_mod_cast hda⟩
      · exact ⟨b, by exact_mod_cast hdb⟩

/-- **Corollary of `\label{kerr2}` (`main.tex:551–554`)**: For every connected graph `G`,
`Papers.arxiv_2306_13282.ad G ≤ 6 * G.odw`. -/
theorem ad_le_six_mul_odw {V : Type u} {G : SimpleGraph V} (hconn : G.Connected) :
    ad G ≤ 6 * G.odw := by
  by_cases hfin : G.odw = ⊤
  · have hmul : (6 : ℕ∞) * ⊤ = ⊤ := WithTop.mul_top (by decide)
    rw [hfin, hmul]; exact le_top
  · obtain ⟨W, T, φ, hT, hQI⟩ := exists_isGraphQuasiIsometry_one_six_mul_odw hconn hfin
    have hQI' : IsGraphQuasiIsometry G T 1 ((6 * G.odw.toNat : ℕ) : ℝ) φ := by
      simpa [Nat.cast_mul] using hQI
    have had := ad_le_of_isGraphQuasiIsometry_one hT hQI'
    have hcoe : ((6 * G.odw.toNat : ℕ) : ℕ∞) = 6 * G.odw := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ENat.natCast_toNat hfin]
    exact had.trans_eq hcoe

end KerrTwo

end Papers.arxiv_2306_13282
