module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut

/-!
# Path-Length Lower Bounds in Tree Decompositions of Paths

This module formalizes Lemma 3.1 from Section 3 of
`arXiv_20230223.tex`:

If `P` is a path on at least `(k + 2) ^ h` vertices and `(T, B)` is a tree decomposition of `P`
(or of an ambient graph containing `P`) of width at most `k`, then from every chosen root `r` of
`T` there is a path in `T` of length `h` starting at `r` (so when `T` is finite, its rooted
height at `r` is at least `h`), and the subtree `T.induce (bagFiber B {w | w ∈ p.support})`
induced by the bag fiber of `P` itself contains a path of length `h`.

## Main declarations

* `Papers.arxiv_2302_12106.exists_isPath_from_root_of_isTreeDecompositionOfWidthLe_pathGraph`,
  `Papers.arxiv_2302_12106.le_height_of_isTreeDecompositionOfWidthLe_pathGraph`,
  `Papers.arxiv_2302_12106.exists_isPath_length_eq_of_isTreeDecompositionOfWidthLe_pathGraph`:
  rooted, height, and unrooted path-length lower bounds for width-`≤ k` tree decompositions of
  `pathGraph m`.
* `Papers.arxiv_2302_12106.exists_isPath_from_root_of_isPath_of_isTreeDecompositionOfWidthLe`,
  `Papers.arxiv_2302_12106.exists_isPath_length_eq_of_isPath_of_isTreeDecompositionOfWidthLe`,
  `Papers.arxiv_2302_12106.isTreeDecomposition_induce_bagFiber`,
  `Papers.arxiv_2302_12106.isTreeDecompositionOfWidthLe_induce_bagFiber`,
  `Papers.arxiv_2302_12106.exists_isPath_bagFiber_of_isPath_of_isTreeDecompositionOfWidthLe`:
  ambient-path and bag-fiber subtree specializations.
* `Papers.arxiv_2302_12106.exists_isPath_two_of_isTreeDecompositionOfWidthLe_pathGraph_four`,
  `Papers.arxiv_2302_12106.exists_isTreeDecompositionOfWidthLe_pathGraph_no_isPath_length_one`:
  concrete benchmark and threshold-sharpness checks.

## Source correspondence

Corresponds to `arXiv_20230223.tex`:

* `\label{lem:longpath}` —
  `exists_isPath_from_root_of_isTreeDecompositionOfWidthLe_pathGraph`,
  `le_height_of_isTreeDecompositionOfWidthLe_pathGraph`,
  `exists_isPath_length_eq_of_isTreeDecompositionOfWidthLe_pathGraph`,
  `exists_isPath_from_root_of_isPath_of_isTreeDecompositionOfWidthLe`,
  `exists_isPath_length_eq_of_isPath_of_isTreeDecompositionOfWidthLe`,
  `exists_isPath_bagFiber_of_isPath_of_isTreeDecompositionOfWidthLe`,
  `exists_isPath_two_of_isTreeDecompositionOfWidthLe_pathGraph_four`,
  `exists_isTreeDecompositionOfWidthLe_pathGraph_no_isPath_length_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

section LongPathInTreeDecomp

variable {V I : Type*}

private lemma mem_sector_of_adj_ne_root {T : SimpleGraph I} (hT : T.IsTree) {r u₁ a b : I}
    (hu₁ : hT.IsChild r r u₁) (ha : a ∈ hT.sector r u₁) (hb : b ≠ r) (hadj : T.Adj a b) :
    b ∈ hT.sector r u₁ := by
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
  · exact hT.isAncestor_trans ha hab.isAncestor
  · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hba.ne_root).mp ha with rfl | hpar
    · exact (hb (hba.unique_parent hu₁)).elim
    · rwa [hT.isAncestor_treeParent_of_isChild hba] at hpar

private lemma mem_sector_of_walk_notMem_root {T : SimpleGraph I} (hT : T.IsTree)
    {r u₁ x y : I} (hu₁ : hT.IsChild r r u₁) (p : T.Walk x y) (hr : r ∉ p.support)
    (hx : x ∈ hT.sector r u₁) : y ∈ hT.sector r u₁ := by
  induction p with
  | nil => exact hx
  | @cons a b c hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hr
    have hb_ne : b ≠ r := fun hbr ↦ hr.2 (hbr ▸ rest.start_mem_support)
    exact ih hr.2 (mem_sector_of_adj_ne_root hT hu₁ hx hb_ne hadj)

private lemma subset_sector_of_connected_induce_notMem_root {T : SimpleGraph I}
    (hT : T.IsTree) {r u₁ x₀ : I} {S : Set I} (hu₁ : hT.IsChild r r u₁)
    (hconn : (T.induce S).Connected) (hr : r ∉ S) (hx₀S : x₀ ∈ S)
    (hx₀ : x₀ ∈ hT.sector r u₁) : S ⊆ hT.sector r u₁ := by
  intro y hyS
  obtain ⟨q⟩ := hconn ⟨x₀, hx₀S⟩ ⟨y, hyS⟩
  let ι : T.induce S →g T := ⟨Subtype.val, fun h ↦ h⟩
  have hr_not : r ∉ (q.map ι).support := by
    intro hmem
    rw [Walk.support_map] at hmem
    rcases List.mem_map.mp hmem with ⟨z, -, hzr⟩
    exact hr (hzr ▸ z.2)
  exact mem_sector_of_walk_notMem_root hT hu₁ (q.map ι) hr_not hx₀

private lemma connected_pathGraph_of_pos {L : ℕ} (hL : 0 < L) : (pathGraph L).Connected := by
  have to_zero : ∀ k : ℕ, (hk : k < L) → (pathGraph L).Reachable ⟨0, hL⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ .refl _
    | succ k ih =>
      intro hk
      have hadj : (pathGraph L).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by simp [pathGraph_adj]
      exact (ih (by omega)).trans hadj.reachable
  exact (connected_iff _).mpr
    ⟨fun a b ↦ (to_zero a.val a.isLt).symm.trans (to_zero b.val b.isLt), ⟨⟨0, hL⟩⟩⟩

private def pathBlock {k h m : ℕ} (hm : (k + 2) ^ (h + 1) ≤ m) (c : Fin (k + 2))
    (i : Fin ((k + 2) ^ h)) : Fin m :=
  ⟨c.val * (k + 2) ^ h + i.val, by
    have hmul : (c.val + 1) * (k + 2) ^ h ≤ (k + 2) * (k + 2) ^ h :=
      Nat.mul_le_mul_right ((k + 2) ^ h) c.isLt
    have hsucc := Nat.add_one_mul c.val ((k + 2) ^ h)
    have hpow : (k + 2) ^ (h + 1) = (k + 2) * (k + 2) ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    omega⟩

private lemma pathBlock_eq_iff {k h m : ℕ} (hm : (k + 2) ^ (h + 1) ≤ m)
    {c₁ c₂ : Fin (k + 2)} {i₁ i₂ : Fin ((k + 2) ^ h)} :
    pathBlock hm c₁ i₁ = pathBlock hm c₂ i₂ ↔ c₁ = c₂ ∧ i₁ = i₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hc, hi⟩ ↦ by rw [hc, hi]⟩
  have hval : c₁.val * (k + 2) ^ h + i₁.val = c₂.val * (k + 2) ^ h + i₂.val :=
    congrArg Fin.val heq
  have not_lt {a b j : ℕ} {i : Fin ((k + 2) ^ h)} (hlt : a < b)
      (hsum : a * (k + 2) ^ h + i.val = b * (k + 2) ^ h + j) : False := by
    have hle : (a + 1) * (k + 2) ^ h ≤ b * (k + 2) ^ h := Nat.mul_le_mul_right ((k + 2) ^ h) hlt
    have hsucc := Nat.add_one_mul a ((k + 2) ^ h)
    have hi := i.isLt
    omega
  have hc_eq : c₁.val = c₂.val := by
    rcases lt_trichotomy c₁.val c₂.val with hlt | heq_c | hgt
    · exact (not_lt hlt hval).elim
    · exact heq_c
    · exact (not_lt hgt hval.symm).elim
  rw [hc_eq] at hval
  exact ⟨Fin.ext hc_eq, Fin.ext (Nat.add_left_cancel hval)⟩

private lemma pathBlock_adj {k h m : ℕ} (hm : (k + 2) ^ (h + 1) ≤ m) (c : Fin (k + 2))
    {i j : Fin ((k + 2) ^ h)} (hadj : (pathGraph ((k + 2) ^ h)).Adj i j) :
    (pathGraph m).Adj (pathBlock hm c i) (pathBlock hm c j) := by
  rw [pathGraph_adj] at hadj ⊢
  change (c.val * (k + 2) ^ h + i.val + 1 = c.val * (k + 2) ^ h + j.val) ∨
    (c.val * (k + 2) ^ h + j.val + 1 = c.val * (k + 2) ^ h + i.val)
  omega

private lemma exists_disjoint_range_pathBlock {k h m : ℕ} (hm : (k + 2) ^ (h + 1) ≤ m)
    {S : Set (Fin m)} (hfin : S.Finite) (hcard : S.ncard ≤ k + 1) :
    ∃ c : Fin (k + 2), Disjoint (Set.range (pathBlock hm c)) S := by
  classical
  by_contra hno
  push Not at hno
  have hex : ∀ c : Fin (k + 2), ∃ i : Fin ((k + 2) ^ h), pathBlock hm c i ∈ S := fun c ↦ by
    obtain ⟨x, ⟨i, rfl⟩, hxS⟩ := Set.not_disjoint_iff.mp (hno c)
    exact ⟨i, hxS⟩
  let g : Fin (k + 2) → Fin m := fun c ↦ pathBlock hm c (Classical.choose (hex c))
  have hg_inj : Function.Injective g := fun _ _ heq ↦ ((pathBlock_eq_iff hm).mp heq).1
  let s : Finset (Fin m) := Finset.univ.image g
  have hs_sub : (s : Set (Fin m)) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨c, -, rfl⟩
    exact Classical.choose_spec (hex c)
  have hle : (s : Set (Fin m)).ncard ≤ S.ncard := Set.ncard_le_ncard hs_sub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at hle
  omega

private lemma connected_induce_range_pathBlock {k h m : ℕ} (hm : (k + 2) ^ (h + 1) ≤ m)
    (c : Fin (k + 2)) : ((pathGraph m).induce (Set.range (pathBlock hm c))).Connected := by
  have hL : 0 < (k + 2) ^ h := Nat.pow_pos (by omega)
  have hconnL := connected_pathGraph_of_pos hL
  let ψ : pathGraph ((k + 2) ^ h) →g (pathGraph m).induce (Set.range (pathBlock hm c)) :=
    { toFun := fun i ↦ ⟨pathBlock hm c i, i, rfl⟩
      map_rel' := pathBlock_adj hm c }
  refine (connected_iff _).mpr ⟨?_, ⟨ψ ⟨0, hL⟩⟩⟩
  rintro ⟨_, i₁, rfl⟩ ⟨_, i₂, rfl⟩
  exact (hconnL i₁ i₂).map ψ

/-- If `m ≥ (k + 2) ^ h` and `(T, B)` is a tree decomposition of `pathGraph m` of width at most
`k`, then from every chosen root `r : I` of `T` there exists a path in `T` of length `h` starting
at `r`. -/
theorem exists_isPath_from_root_of_isTreeDecompositionOfWidthLe_pathGraph {m h k : ℕ}
    (hm : (k + 2) ^ h ≤ m) {T : SimpleGraph I} {B : I → Set (Fin m)}
    (hTD : (pathGraph m).IsTreeDecompositionOfWidthLe T B k) (r : I) :
    ∃ (y : I) (q : T.Walk r y), q.IsPath ∧ q.length = h := by
  induction h generalizing I m with
  | zero => exact ⟨r, .nil, Walk.IsPath.nil, rfl⟩
  | succ h ih =>
    obtain ⟨hDecomp, hbags⟩ := isTreeDecompositionOfWidthLe_iff.mp hTD
    have hTree : T.IsTree := hDecomp.isTree
    obtain ⟨c₀, hdisj⟩ := exists_disjoint_range_pathBlock hm (hbags r).1 (hbags r).2
    let φ : Fin ((k + 2) ^ h) → Fin m := pathBlock hm c₀
    have hφ_inj : Function.Injective φ := fun _ _ heq ↦ ((pathBlock_eq_iff hm).mp heq).2
    let A : Set (Fin m) := Set.range φ
    have hF_conn : (T.induce (bagFiber B A)).Connected :=
      hDecomp.connected_bagFiber (connected_induce_range_pathBlock hm c₀)
    have hr_notMem : r ∉ bagFiber B A := by
      rw [mem_bagFiber_iff]
      rintro ⟨x, hxBr, hxA⟩
      exact Set.disjoint_left.mp hdisj hxA hxBr
    obtain ⟨⟨x₀, hx₀⟩⟩ := hF_conn.nonempty
    obtain ⟨u₁, ⟨hu₁, hx₀_sec⟩, -⟩ :=
      (hTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := x₀)).mp
        ⟨hTree.isAncestor_root r x₀, fun hxr ↦ hr_notMem (hxr ▸ hx₀)⟩
    have hsub : bagFiber B A ⊆ hTree.sector r u₁ :=
      subset_sector_of_connected_induce_notMem_root hTree hu₁ hF_conn hr_notMem hx₀ hx₀_sec
    let T' := hTree.sectorGraph r u₁
    have hT' : T'.IsTree := hTree.isTree_sectorGraph r u₁
    let B' : hTree.sector r u₁ → Set (Fin ((k + 2) ^ h)) := fun z ↦ φ ⁻¹' B z.1
    have hTD' : (pathGraph ((k + 2) ^ h)).IsTreeDecompositionOfWidthLe T' B' k := by
      rw [isTreeDecompositionOfWidthLe_iff, isTreeDecomposition_iff]
      refine ⟨⟨hT', ?_, ?_, ?_⟩, fun z ↦ ⟨Set.toFinite _, ?_⟩⟩
      · ext i
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨t, ht⟩ := hDecomp.exists_mem_of_vertex (φ i)
        exact ⟨⟨t, hsub (mem_bagFiber_iff.mpr ⟨φ i, ht, i, rfl⟩)⟩, ht⟩
      · intro i j hadj
        obtain ⟨t, hti, htj⟩ := hDecomp.exists_bag_of_adj (pathBlock_adj hm c₀ hadj)
        exact ⟨⟨t, hsub (mem_bagFiber_iff.mpr ⟨φ i, hti, i, rfl⟩)⟩, hti, htj⟩
      · intro i
        rw [hT'.preconnected_induce_iff_forall_isPath_subset]
        intro a b ha hb q hq w hw
        let ι : T' →g T := ⟨Subtype.val, fun h ↦ hTree.sectorGraph_adj.mp h⟩
        have hwT : w.1 ∈ (q.map ι).support := Walk.support_map ι q ▸ List.mem_map_of_mem hw
        exact (hTree.preconnected_induce_iff_forall_isPath_subset.mp
          (hDecomp.preconnected_fiber (φ i))) ha hb (hq.map Subtype.val_injective) hwT
      · rw [← Set.ncard_image_of_injective (B' z) hφ_inj]
        exact (Set.ncard_le_ncard (Set.image_preimage_subset φ (B z.1)) (hbags z.1).1).trans
          (hbags z.1).2
    obtain ⟨y', q', hq'_path, hq'_len⟩ := ih le_rfl hTD' (hTree.sectorRoot r u₁)
    let ι : T' →g T := ⟨Subtype.val, fun h ↦ hTree.sectorGraph_adj.mp h⟩
    have hq_map_path : (q'.map ι).IsPath := hq'_path.map Subtype.val_injective
    let q₁ : T.Walk u₁ y'.1 := (q'.map ι).copy (hTree.coe_sectorRoot r u₁) rfl
    have hq₁_path : q₁.IsPath := ((q'.map ι).isPath_copy _ _).mpr hq_map_path
    have hr_notMem_q₁ : r ∉ q₁.support := by
      intro hmem
      rw [Walk.support_copy, Walk.support_map] at hmem
      rcases List.mem_map.mp hmem with ⟨z, -, hzr⟩
      have hz_sec : z.1 ∈ hTree.sector r u₁ := z.2
      rw [show z.1 = r from hzr] at hz_sec
      exact hTree.notMem_sector_of_isChild hu₁ hz_sec
    refine ⟨y'.1, .cons hu₁.adj q₁,
      (Walk.cons_isPath_iff hu₁.adj q₁).mpr ⟨hq₁_path, hr_notMem_q₁⟩, ?_⟩
    rw [Walk.length_cons, Walk.length_copy, Walk.length_map, hq'_len]

/-- On a finite index type `I`, if `m ≥ (k + 2) ^ h` and `(T, B)` is a width-`≤ k` tree
decomposition of `pathGraph m`, then the rooted height of `T` at any root `r : I` is at least
`h`. -/
theorem le_height_of_isTreeDecompositionOfWidthLe_pathGraph [Finite I] {m h k : ℕ}
    (hm : (k + 2) ^ h ≤ m) {T : SimpleGraph I} {B : I → Set (Fin m)}
    (hTD : (pathGraph m).IsTreeDecompositionOfWidthLe T B k) (r : I) :
    h ≤ hTD.1.isTree.height r := by
  obtain ⟨y, q, hq_path, hq_len⟩ :=
    exists_isPath_from_root_of_isTreeDecompositionOfWidthLe_pathGraph hm hTD r
  have hTree := hTD.1.isTree
  rw [← hq_len, hTree.uniquePath_eq_of_isPath hq_path, hTree.uniquePath_length_eq_dist,
    ← vertexLength_def]
  exact hTree.vertexLength_le_height r y

/-- If `m ≥ (k + 2) ^ h` and `(T, B)` is a tree decomposition of `pathGraph m` of width at most
`k`, then `T` contains a path of length `h`. -/
theorem exists_isPath_length_eq_of_isTreeDecompositionOfWidthLe_pathGraph {m h k : ℕ}
    (hm : (k + 2) ^ h ≤ m) {T : SimpleGraph I} {B : I → Set (Fin m)}
    (hTD : (pathGraph m).IsTreeDecompositionOfWidthLe T B k) :
    ∃ (x y : I) (q : T.Walk x y), q.IsPath ∧ q.length = h := by
  obtain ⟨r⟩ := (isTreeDecompositionOfWidthLe_iff.mp hTD).1.isTree.connected.nonempty
  obtain ⟨y, q, hq, hlen⟩ :=
    exists_isPath_from_root_of_isTreeDecompositionOfWidthLe_pathGraph hm hTD r
  exact ⟨r, y, q, hq, hlen⟩

private lemma injective_getVert_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : Function.Injective (fun i : Fin p.support.length ↦ p.getVert i.val) := by
  induction p with
  | @nil a =>
    intro ⟨i, hi⟩ ⟨j, hj⟩ _
    have hi1 : i < 1 := hi
    have hj1 : j < 1 := hj
    apply Fin.ext
    change i = j
    omega
  | @cons a b c hadj rest ih =>
    obtain ⟨hrest, ha_notMem⟩ := (Walk.cons_isPath_iff hadj rest).mp hp
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        change a = rest.getVert j' at heq
        exact (ha_notMem (heq ▸ rest.getVert_mem_support j')).elim
    | succ i' =>
      cases j with
      | zero =>
        change rest.getVert i' = a at heq
        exact (ha_notMem (heq.symm ▸ rest.getVert_mem_support i')).elim
      | succ j' =>
        rw [Walk.support_cons, List.length_cons] at hi hj
        have hij := ih hrest (a₁ := ⟨i', Nat.lt_of_succ_lt_succ hi⟩)
          (a₂ := ⟨j', Nat.lt_of_succ_lt_succ hj⟩) heq
        exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hij))

private lemma isTreeDecompositionOfWidthLe_pathGraph_of_isPath {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {T : SimpleGraph I} {B : I → Set V} {k : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T B k) :
    (pathGraph p.support.length).IsTreeDecompositionOfWidthLe T
      (fun t ↦ (fun i : Fin p.support.length ↦ p.getVert i.val) ⁻¹' B t) k := by
  obtain ⟨hDecomp, hbags⟩ := isTreeDecompositionOfWidthLe_iff.mp hTD
  let g : Fin p.support.length → V := fun i ↦ p.getVert i.val
  have hg_inj : Function.Injective g := injective_getVert_of_isPath hp
  rw [isTreeDecompositionOfWidthLe_iff, isTreeDecomposition_iff]
  refine ⟨⟨hDecomp.isTree, ?_, ?_, fun i ↦ hDecomp.preconnected_fiber (g i)⟩,
    fun t ↦ ⟨Set.toFinite _, ?_⟩⟩
  · ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hDecomp.exists_mem_of_vertex (g i)
  · intro i j hadj
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hadjG : G.Adj (g i) (g j) := by
      rcases pathGraph_adj.mp hadj with hij | hji
      · have hi_lt : i.val < p.length := by have := j.isLt; omega
        change G.Adj (p.getVert i.val) (p.getVert j.val)
        rw [← hij]
        exact p.adj_getVert_succ hi_lt
      · have hj_lt : j.val < p.length := by have := i.isLt; omega
        change G.Adj (p.getVert i.val) (p.getVert j.val)
        rw [← hji]
        exact (p.adj_getVert_succ hj_lt).symm
    exact hDecomp.exists_bag_of_adj hadjG
  · rw [← Set.ncard_image_of_injective _ hg_inj]
    exact (Set.ncard_le_ncard (Set.image_preimage_subset g (B t)) (hbags t).1).trans (hbags t).2

/-- If `G` contains a path `p` on at least `(k + 2) ^ h` vertices and `(T, B)` is a tree
decomposition of `G` of width at most `k`, then from every chosen root `r : I` of `T` there exists
a path in `T` of length `h` starting at `r`. -/
theorem exists_isPath_from_root_of_isPath_of_isTreeDecompositionOfWidthLe {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {h k : ℕ} (hm : (k + 2) ^ h ≤ p.support.length)
    {T : SimpleGraph I} {B : I → Set V} (hTD : G.IsTreeDecompositionOfWidthLe T B k) (r : I) :
    ∃ (y : I) (q : T.Walk r y), q.IsPath ∧ q.length = h :=
  exists_isPath_from_root_of_isTreeDecompositionOfWidthLe_pathGraph hm
    (isTreeDecompositionOfWidthLe_pathGraph_of_isPath hp hTD) r

/-- If `G` contains a path `p` on at least `(k + 2) ^ h` vertices and `(T, B)` is a tree
decomposition of `G` of width at most `k`, then `T` contains a path of length `h`. -/
theorem exists_isPath_length_eq_of_isPath_of_isTreeDecompositionOfWidthLe {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {h k : ℕ} (hm : (k + 2) ^ h ≤ p.support.length)
    {T : SimpleGraph I} {B : I → Set V} (hTD : G.IsTreeDecompositionOfWidthLe T B k) :
    ∃ (x y : I) (q : T.Walk x y), q.IsPath ∧ q.length = h :=
  exists_isPath_length_eq_of_isTreeDecompositionOfWidthLe_pathGraph hm
    (isTreeDecompositionOfWidthLe_pathGraph_of_isPath hp hTD)

/-- Restricting a tree decomposition `(T, B)` of `G` to `T.induce (bagFiber B S)` for any connected
induced subgraph `G.induce S` yields a tree decomposition of `G.induce S`. -/
theorem isTreeDecomposition_induce_bagFiber {G : SimpleGraph V} {T : SimpleGraph I} {B : I → Set V}
    (hTD : G.IsTreeDecomposition T B) {S : Set V} (hconn : (G.induce S).Connected) :
    (G.induce S).IsTreeDecomposition (T.induce (bagFiber B S))
      (fun z ↦ Subtype.val ⁻¹' B z.1) := by
  have hTreeS : (T.induce (bagFiber B S)).IsTree :=
    ⟨hTD.connected_bagFiber hconn,
      hTD.isTree.isAcyclic.comap (Embedding.induce _).toHom Subtype.val_injective⟩
  rw [isTreeDecomposition_iff]
  refine ⟨hTreeS, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex x.1
    exact ⟨⟨t, mem_bagFiber_iff.mpr ⟨x.1, ht, x.2⟩⟩, ht⟩
  · intro x y hadj
    obtain ⟨t, htx, hty⟩ := hTD.exists_bag_of_adj hadj
    exact ⟨⟨t, mem_bagFiber_iff.mpr ⟨x.1, htx, x.2⟩⟩, htx, hty⟩
  · intro x
    rw [hTreeS.preconnected_induce_iff_forall_isPath_subset]
    intro a b ha hb q hq w hw
    let ι : T.induce (bagFiber B S) →g T := ⟨Subtype.val, fun h ↦ h⟩
    have hwT : w.1 ∈ (q.map ι).support := Walk.support_map ι q ▸ List.mem_map_of_mem hw
    exact (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
      (hTD.preconnected_fiber x.1)) ha hb (hq.map Subtype.val_injective) hwT

/-- Restricting a width-`≤ k` tree decomposition `(T, B)` of `G` to `T.induce (bagFiber B S)` for
any connected induced subgraph `G.induce S` yields a width-`≤ k` tree decomposition of
`G.induce S`. -/
theorem isTreeDecompositionOfWidthLe_induce_bagFiber {G : SimpleGraph V} {T : SimpleGraph I}
    {B : I → Set V} {k : ℕ} (hTD : G.IsTreeDecompositionOfWidthLe T B k) {S : Set V}
    (hconn : (G.induce S).Connected) :
    (G.induce S).IsTreeDecompositionOfWidthLe (T.induce (bagFiber B S))
      (fun z ↦ Subtype.val ⁻¹' B z.1) k := by
  obtain ⟨hDecomp, hbags⟩ := isTreeDecompositionOfWidthLe_iff.mp hTD
  rw [isTreeDecompositionOfWidthLe_iff]
  refine ⟨isTreeDecomposition_induce_bagFiber hDecomp hconn, fun z ↦ ?_⟩
  refine ⟨(hbags z.1).1.preimage Subtype.val_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset Subtype.val (B z.1)) (hbags z.1).1).trans
    (hbags z.1).2

/-- If `G` contains a path `p` on at least `(k + 2) ^ h` vertices and `(T, B)` is a width-`≤ k`
tree decomposition of `G`, then the induced bag-fiber subtree
`T.induce (bagFiber B {w | w ∈ p.support})` contains a path of length `h`. -/
theorem exists_isPath_bagFiber_of_isPath_of_isTreeDecompositionOfWidthLe {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {h k : ℕ} (hm : (k + 2) ^ h ≤ p.support.length)
    {T : SimpleGraph I} {B : I → Set V} (hTD : G.IsTreeDecompositionOfWidthLe T B k) :
    ∃ (x y : bagFiber B {w : V | w ∈ p.support})
      (q : (T.induce (bagFiber B {w : V | w ∈ p.support})).Walk x y),
        q.IsPath ∧ q.length = h := by
  let S : Set V := {w : V | w ∈ p.support}
  let pS : (G.induce S).Walk ⟨u, p.start_mem_support⟩ ⟨v, p.end_mem_support⟩ :=
    p.induce S fun _ hw ↦ hw
  have hpS_map : pS.map (Embedding.induce S).toHom = p := p.map_induce _
  have hpS_path : pS.IsPath := Walk.IsPath.of_map (hpS_map.symm ▸ hp)
  have hpS_len : pS.support.length = p.support.length := by
    have h := congrArg (fun q ↦ q.support.length) hpS_map
    rwa [Walk.support_map, List.length_map] at h
  have hS_conn : (G.induce S).Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, p.start_mem_support⟩⟩⟩
    have to_start (z : S) : (G.induce S).Reachable ⟨u, p.start_mem_support⟩ z := by
      classical
      have hz : z ∈ pS.support := by
        have hmem : z.1 ∈ (pS.map (Embedding.induce S).toHom).support := hpS_map.symm ▸ z.2
        rw [Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨z', hz', heq⟩
        exact Subtype.ext heq ▸ hz'
      exact ⟨pS.takeUntil z hz⟩
    exact (to_start a).symm.trans (to_start b)
  exact exists_isPath_length_eq_of_isPath_of_isTreeDecompositionOfWidthLe hpS_path
    (hpS_len.symm ▸ hm) (isTreeDecompositionOfWidthLe_induce_bagFiber hTD hS_conn)

end LongPathInTreeDecomp

section PathBenchmarks

/-- Concrete instance on `pathGraph 4` (`(0 + 2) ^ 2 = 4`): every width-`0` tree decomposition of
`pathGraph 4` has a tree containing a path of length `2`. -/
theorem exists_isPath_two_of_isTreeDecompositionOfWidthLe_pathGraph_four {I : Type*}
    {T : SimpleGraph I} {B : I → Set (Fin 4)}
    (hTD : (pathGraph 4).IsTreeDecompositionOfWidthLe T B 0) :
    ∃ (x y : I) (q : T.Walk x y), q.IsPath ∧ q.length = 2 :=
  exists_isPath_length_eq_of_isTreeDecompositionOfWidthLe_pathGraph (h := 2) (k := 0) (by decide)
    hTD

/-- Sharpness of `(k + 2) ^ h` at `h = 1`: for every `k : ℕ`, `pathGraph (k + 1)` has `(k + 2) ^ 1
- 1` vertices and admits a single-bag width-`k` tree decomposition whose tree `(⊥ : SimpleGraph
(Fin 1))` contains no path of length `1`. -/
theorem exists_isTreeDecompositionOfWidthLe_pathGraph_no_isPath_length_one (k : ℕ) :
    ∃ (T : SimpleGraph (Fin 1)) (B : Fin 1 → Set (Fin (k + 1))),
      (pathGraph (k + 1)).IsTreeDecompositionOfWidthLe T B k ∧
      ¬ ∃ (x y : Fin 1) (q : T.Walk x y), q.IsPath ∧ q.length = 1 := by
  refine ⟨⊥, fun _ ↦ Set.univ, ⟨isTreeDecomposition_trivial _, fun _ ↦ ⟨Set.finite_univ, ?_⟩⟩, ?_⟩
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨x, y, q, -, hlen⟩
    cases q with
    | nil => simp at hlen
    | cons hadj _ => exact hadj

end PathBenchmarks

end Papers.arxiv_2302_12106

end
