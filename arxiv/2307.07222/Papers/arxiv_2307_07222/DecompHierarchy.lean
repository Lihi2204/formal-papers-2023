module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.BdrySubPaths

import Mathlib.Tactic.Linarith

/-!
# Ancestor Hierarchy, Leafmost Common Pieces, and Thorup Non-Faulty Labeling (Section 2)

This module constructs the ancestor hierarchy (`homePieces`, `ancPieces`, `explicitPeers`), the
pure-data leafmost common piece selector `selectHsf`, and Thorup non-faulty reachability labels
(`ThorupLabel`, `thorupLabel`, `thorupQuery`) for both the whole graph `G` and every piece
interior `H^\circ`.

## Main definitions

* `Papers.arxiv_2307_07222.DecompTree.homePieces`, `ancPieces`, `explicitPeers`: the `≤ 2`
  rootmost apex/leaf pieces `H_v`, `O(log n)` ancestor pieces, and `O(log^2 n)` explicit peers.
* `Papers.arxiv_2307_07222.selectHsf`: pure-data selector for `H_sf'` and `H_sf`.
* `Papers.arxiv_2307_07222.ThorupLabel`, `thorupLabel`, `thorupQuery`: unified `O(log^2 n)`-word
  Thorup non-faulty reachability labeling.

## Main results

* `Papers.arxiv_2307_07222.DecompTree.selectHsf_spec`: exact pure-data recovery of `H_sf'`,
  `H_sf`, and its sibling `H_fs` when neither vertex is an explicit peer of the other.
* `Papers.arxiv_2307_07222.thorupQuery_correct`, `thorupQuery_univ_correct`,
  `thorupQuery_interior_correct`: exact correctness of Thorup non-faulty queries.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Section 2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph

section AncestorHierarchy

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Descend from piece `q` (where `v ∈ DT.bdry q`) along the unique child containing `v` until
hitting a leaf or a piece where `v ∈ DT.apices`. -/
noncomputable def DecompTree.walkDownAux [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    ℕ → PieceId → PieceId
  | 0, q => q
  | fuel + 1, q =>
    let _ := Classical.propDecidable (DT.isLeaf q ∨ v ∈ DT.apices q)
    let _ := Classical.propDecidable (v ∈ DT.pieceVerts (q ++ [true]))
    if DT.isLeaf q ∨ v ∈ DT.apices q then q
    else if v ∈ DT.pieceVerts (q ++ [true]) then DT.walkDownAux v fuel (q ++ [true])
    else DT.walkDownAux v fuel (q ++ [false])

lemma DecompTree.walkDownAux_spec [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    ∀ (fuel : ℕ) (q : PieceId),
      q ∈ DT.allPieces → DT.depth - q.length ≤ fuel → v ∈ DT.bdry q →
      let res := DT.walkDownAux v fuel q
      res ∈ DT.allPieces ∧ q <+: res ∧ v ∈ DT.bdry res ∧
      (DT.isLeaf res = true ∨ v ∈ DT.apices res) ∧
      ∀ w ∈ DT.allPieces, q <+: w → v ∈ DT.pieceVerts w →
        w <+: res ∨ (res <+: w ∧ res ≠ w ∧ v ∈ DT.apices res) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro q hq hfuel hv_bdry
    have hleaf : DT.isLeaf q = true := by
      by_contra hnl
      have hnl' : DT.isLeaf q = false := Bool.eq_false_iff.mpr hnl
      have hc := DT.child_mem_allPieces_of_not_isLeaf hq hnl' true
      have hlc := DT.length_le_depth hc
      have hlp := DT.length_le_depth hq
      simp only [List.length_append, List.length_singleton] at hlc
      omega
    refine ⟨hq, List.prefix_rfl, hv_bdry, Or.inl hleaf, fun w hw hqw _ ↦ ?_⟩
    by_cases hweq : q = w
    · subst hweq; exact Or.inl List.prefix_rfl
    · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hqw hweq
      have hnl := DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hw)
      rw [hleaf] at hnl; simp at hnl
  | succ k ih =>
    intro q hq hfuel hv_bdry
    dsimp only [DecompTree.walkDownAux]
    split_ifs with hstop hL
    · refine ⟨hq, List.prefix_rfl, hv_bdry, hstop, fun w hw hqw _ ↦ ?_⟩
      by_cases hweq : q = w
      · subst hweq; exact Or.inl List.prefix_rfl
      · rcases hstop with hleaf | hapex
        · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hqw hweq
          have hnl := DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hw)
          rw [hleaf] at hnl; simp at hnl
        · exact Or.inr ⟨hqw, hweq, hapex⟩
    · push Not at hstop
      have hnl : DT.isLeaf q = false := Bool.eq_false_iff.mpr hstop.1
      have hnot_both : ¬ (v ∈ DT.pieceVerts (q ++ [true]) ∧ v ∈ DT.pieceVerts (q ++ [false])) := by
        intro hboth
        exact hstop.2 (DT.mem_apices_iff.mpr ⟨hnl, hv_bdry, hboth.1, hboth.2⟩)
      have hchild_bdry : ∀ b : Bool, v ∈ DT.pieceVerts (q ++ [b]) → v ∈ DT.bdry (q ++ [b]) := by
        intro b hvb
        have hcb := DT.child_mem_allPieces_of_not_isLeaf hq hnl b
        refine (DT.mem_bdry_iff_home_strictPrefix hcb).mpr ⟨hvb, ?_⟩
        obtain ⟨hhq, hne⟩ :=
          mem_strictAncestors_iff.mp ((DT.mem_bdry_iff_home_strictPrefix hq).mp hv_bdry).2
        refine mem_strictAncestors_iff.mpr ⟨hhq.trans ⟨[b], rfl⟩, fun heq ↦ ?_⟩
        have := hhq.length_le; rw [heq] at this; simp at this
      have hR_not : v ∉ DT.pieceVerts (q ++ [false]) := fun hR ↦ hnot_both ⟨hL, hR⟩
      have hcL := DT.child_mem_allPieces_of_not_isLeaf hq hnl true
      obtain ⟨hres_all, hpre_c, hres_b, hres_stop, hres_rel⟩ :=
        ih (q ++ [true]) hcL (by simp; omega) (hchild_bdry true hL)
      refine ⟨hres_all, List.IsPrefix.trans ⟨[true], rfl⟩ hpre_c, hres_b, hres_stop,
        fun w hw hqw hvw ↦ ?_⟩
      by_cases hweq : q = w
      · subst hweq; exact Or.inl (List.IsPrefix.trans ⟨[true], rfl⟩ hpre_c)
      · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hqw hweq
        cases b
        · exact (hR_not (DT.pieceVerts_subset_of_prefix hb hw hvw)).elim
        · exact hres_rel w hw hb hvw
    · push Not at hstop
      have hnl : DT.isLeaf q = false := Bool.eq_false_iff.mpr hstop.1
      have hv_Vq : v ∈ DT.pieceVerts q := (DT.mem_bdry_iff.mp hv_bdry).1
      have hv_union : v ∈ DT.pieceVerts (q ++ [true]) ∪ DT.pieceVerts (q ++ [false]) := by
        rw [← DT.pieceVerts_eq_union_children hq hnl]; exact hv_Vq
      have hchild_bdry : ∀ b : Bool, v ∈ DT.pieceVerts (q ++ [b]) → v ∈ DT.bdry (q ++ [b]) := by
        intro b hvb
        have hcb := DT.child_mem_allPieces_of_not_isLeaf hq hnl b
        refine (DT.mem_bdry_iff_home_strictPrefix hcb).mpr ⟨hvb, ?_⟩
        obtain ⟨hhq, hne⟩ :=
          mem_strictAncestors_iff.mp ((DT.mem_bdry_iff_home_strictPrefix hq).mp hv_bdry).2
        refine mem_strictAncestors_iff.mpr ⟨hhq.trans ⟨[b], rfl⟩, fun heq ↦ ?_⟩
        have := hhq.length_le; rw [heq] at this; simp at this
      have hR : v ∈ DT.pieceVerts (q ++ [false]) := (Finset.mem_union.mp hv_union).resolve_left hL
      have hcR := DT.child_mem_allPieces_of_not_isLeaf hq hnl false
      obtain ⟨hres_all, hpre_c, hres_b, hres_stop, hres_rel⟩ :=
        ih (q ++ [false]) hcR (by simp; omega) (hchild_bdry false hR)
      refine ⟨hres_all, List.IsPrefix.trans ⟨[false], rfl⟩ hpre_c, hres_b, hres_stop,
        fun w hw hqw hvw ↦ ?_⟩
      by_cases hweq : q = w
      · subst hweq; exact Or.inl (List.IsPrefix.trans ⟨[false], rfl⟩ hpre_c)
      · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hqw hweq
        cases b
        · exact hres_rel w hw hb hvw
        · exact (hL (DT.pieceVerts_subset_of_prefix hb hw hvw)).elim

/-- The `≤ 2` rootmost apex/leaf pieces `H_v` associated with vertex `v` (`main.tex` L184). -/
noncomputable def DecompTree.homePieces [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    List PieceId :=
  let h := DT.home v
  if DT.isLeaf h then [h]
  else [DT.walkDownAux v DT.depth (h ++ [true]), DT.walkDownAux v DT.depth (h ++ [false])]

lemma DecompTree.homePieces_spec [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    (DT.homePieces v).length ≤ 2 ∧
    (DT.homePieces v) ≠ [] ∧
    (∀ q ∈ DT.homePieces v, q ∈ DT.allPieces ∧ DT.home v <+: q ∧ v ∈ DT.pieceVerts q ∧
      (DT.isLeaf q = true ∨ v ∈ DT.apices q)) ∧
    (∀ w ∈ DT.allPieces, v ∈ DT.pieceVerts w →
      (∃ q ∈ DT.homePieces v, w <+: q) ∨
      (∃ q ∈ DT.homePieces v, q <+: w ∧ q ≠ w ∧ v ∈ DT.apices q)) := by
  classical
  set h := DT.home v
  have hh_all : h ∈ DT.allPieces := DT.home_mem_allPieces v
  have hv_sep : v ∈ DT.sepVerts h := DT.mem_sepVerts_home v
  have hv_Vh : v ∈ DT.pieceVerts h :=
    DT.interior_subset_pieceVerts h (DT.sepVerts_subset_interior h hv_sep)
  by_cases hleaf : DT.isLeaf h = true
  · simp only [DecompTree.homePieces, h, hleaf, ↓reduceIte]
    refine ⟨by simp, by simp, fun q hq ↦ ?_, fun w hw hvw ↦ ?_⟩
    · simp only [List.mem_singleton] at hq; subst hq
      exact ⟨hh_all, List.prefix_rfl, hv_Vh, Or.inl hleaf⟩
    · rcases DT.home_comparable_of_mem_pieceVerts hw hvw with h1 | ⟨h2, hne⟩
      · exact Or.inl ⟨h, List.mem_singleton.mpr rfl, h1⟩
      · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix h2 hne
        have hnl := DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hb hw)
        rw [hleaf] at hnl; simp at hnl
  · have hnl : DT.isLeaf h = false := Bool.eq_false_iff.mpr hleaf
    simp only [DecompTree.homePieces, h, hnl, Bool.false_eq_true, ↓reduceIte]
    have ⟨hv_L, hv_R⟩ := DT.mem_both_children_of_mem_sepVerts hh_all hnl hv_sep
    have hcL := DT.child_mem_allPieces_of_not_isLeaf hh_all hnl true
    have hcR := DT.child_mem_allPieces_of_not_isLeaf hh_all hnl false
    have hbdry_c : ∀ b : Bool, v ∈ DT.pieceVerts (h ++ [b]) → v ∈ DT.bdry (h ++ [b]) := fun b hvb ↦
      (DT.mem_bdry_iff_home_strictPrefix (DT.child_mem_allPieces_of_not_isLeaf hh_all hnl b)).mpr
        ⟨hvb, mem_strictAncestors_iff.mpr ⟨⟨[b], rfl⟩, fun heq ↦ by
          have := congrArg List.length heq
          simp only [h, List.length_append, List.length_singleton] at this; omega⟩⟩
    obtain ⟨hL_all, hL_pre, hL_b, hL_stop, hL_rel⟩ :=
      DT.walkDownAux_spec v DT.depth (h ++ [true]) hcL (Nat.sub_le _ _) (hbdry_c true hv_L)
    obtain ⟨hR_all, hR_pre, hR_b, hR_stop, hR_rel⟩ :=
      DT.walkDownAux_spec v DT.depth (h ++ [false]) hcR (Nat.sub_le _ _) (hbdry_c false hv_R)
    refine ⟨by simp, by simp, fun q hq ↦ ?_, fun w hw hvw ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨hL_all, List.IsPrefix.trans ⟨[true], rfl⟩ hL_pre,
          (DT.mem_bdry_iff.mp hL_b).1, hL_stop⟩
      · exact ⟨hR_all, List.IsPrefix.trans ⟨[false], rfl⟩ hR_pre,
          (DT.mem_bdry_iff.mp hR_b).1, hR_stop⟩
    · rcases DT.home_comparable_of_mem_pieceVerts hw hvw with h1 | ⟨h2, hne⟩
      · exact Or.inl ⟨_, List.mem_cons_self ..,
          h1.trans (List.IsPrefix.trans ⟨[true], rfl⟩ hL_pre)⟩
      · obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix h2 hne
        cases b
        · rcases hR_rel w hw hb hvw with hpre | hdesc
          · exact Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), hpre⟩
          · exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), hdesc⟩
        · rcases hL_rel w hw hb hvw with hpre | hdesc
          · exact Or.inl ⟨_, List.mem_cons_self .., hpre⟩
          · exact Or.inr ⟨_, List.mem_cons_self .., hdesc⟩

lemma DecompTree.homePieces_of_not_isLeaf [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} (hnl : DT.isLeaf (DT.home v) = false) :
    DT.homePieces v =
      [DT.walkDownAux v DT.depth (DT.home v ++ [true]),
       DT.walkDownAux v DT.depth (DT.home v ++ [false])] := by
  simp [DecompTree.homePieces, hnl]

/-- All ancestor pieces of vertex `v`: weak ancestors of the `≤ 2` pieces in `DT.homePieces v`. -/
noncomputable def DecompTree.ancPiecesList [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    List PieceId :=
  ((DT.homePieces v).flatMap weakAncestors).dedup

/-- Finite set of ancestor pieces of `v`. -/
noncomputable def DecompTree.ancPieces [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    Finset PieceId :=
  (DT.ancPiecesList v).toFinset

lemma DecompTree.mem_ancPieces_iff_mem_ancPiecesList [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {p : PieceId} :
    p ∈ DT.ancPieces v ↔ p ∈ DT.ancPiecesList v := by
  simp only [DecompTree.ancPieces, List.mem_toFinset]

lemma DecompTree.mem_ancPieces_iff [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {p : PieceId} :
    p ∈ DT.ancPieces v ↔ ∃ q ∈ DT.homePieces v, p <+: q := by
  simp only [DecompTree.ancPieces, DecompTree.ancPiecesList, List.mem_toFinset, List.mem_dedup,
    List.mem_flatMap, mem_weakAncestors_iff]

lemma DecompTree.length_ancPiecesList_le [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    (DT.ancPiecesList v).length ≤ 2 * (DT.depth + 1) := by
  have hspec := DT.homePieces_spec v
  calc (DT.ancPiecesList v).length
      ≤ ((DT.homePieces v).flatMap weakAncestors).length :=
        List.Sublist.length_le (List.dedup_sublist _)
    _ = ((DT.homePieces v).map fun q ↦ (weakAncestors q).length).sum := List.length_flatMap
    _ ≤ (DT.homePieces v).length * (DT.depth + 1) := by
        have hgen : ∀ (l : List PieceId), (∀ q ∈ l, q ∈ DT.allPieces) →
            (l.map fun q ↦ (weakAncestors q).length).sum ≤ l.length * (DT.depth + 1) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons q qs ih =>
            intro hall
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul,
              length_weakAncestors]
            have h1 := DT.length_le_depth (hall q (List.mem_cons_self ..))
            have h2 := ih fun r hr ↦ hall r (List.mem_cons_of_mem _ hr)
            omega
        exact hgen _ fun q hq ↦ (hspec.2.2.1 q hq).1
    _ ≤ 2 * (DT.depth + 1) := Nat.mul_le_mul_right _ hspec.1

lemma DecompTree.ancPieces_subset_allPieces [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {p : PieceId} (hp : p ∈ DT.ancPieces v) :
    p ∈ DT.allPieces ∧ v ∈ DT.pieceVerts p := by
  obtain ⟨q, hq, hpq⟩ := DT.mem_ancPieces_iff.mp hp
  obtain ⟨hq_all, _, hv_q, _⟩ := (DT.homePieces_spec v).2.2.1 q hq
  exact ⟨DT.prefix_mem_allPieces hpq hq_all, DT.pieceVerts_subset_of_prefix hpq hq_all hv_q⟩

lemma DecompTree.prefix_home_mem_ancPieces [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {p : PieceId} (hp : p <+: DT.home v) : p ∈ DT.ancPieces v := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (DT.homePieces_spec v).2.1
  exact DT.mem_ancPieces_iff.mpr ⟨q, hq, hp.trans ((DT.homePieces_spec v).2.2.1 q hq).2.1⟩

lemma DecompTree.child_home_mem_ancPieces [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} (hnl : DT.isLeaf (DT.home v) = false) (b : Bool) :
    DT.home v ++ [b] ∈ DT.ancPieces v := by
  have hh_all := DT.home_mem_allPieces v
  have hc_all := DT.child_mem_allPieces_of_not_isLeaf hh_all hnl b
  have ⟨hvL, hvR⟩ := DT.mem_both_children_of_mem_sepVerts hh_all hnl (DT.mem_sepVerts_home v)
  have hvb : v ∈ DT.bdry (DT.home v ++ [b]) :=
    (DT.mem_bdry_iff_home_strictPrefix hc_all).mpr
      ⟨by cases b <;> assumption, mem_strictAncestors_iff.mpr ⟨⟨[b], rfl⟩, fun heq ↦ by
        have := congrArg List.length heq; simp at this⟩⟩
  have hwd := DT.walkDownAux_spec v DT.depth (DT.home v ++ [b]) hc_all (Nat.sub_le _ _) hvb
  refine DT.mem_ancPieces_iff.mpr ⟨DT.walkDownAux v DT.depth (DT.home v ++ [b]), ?_, hwd.2.1⟩
  rw [DT.homePieces_of_not_isLeaf hnl]
  cases b <;> simp

/-- Explicit peer vertices of `v`: `v` itself, all apices of `ancPieces v`, and all vertices of
any leaf piece in `homePieces v`. Size `O(log² n)`. -/
noncomputable def DecompTree.explicitPeers [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    Finset V := by
  classical
  exact insert v
    (((DT.ancPieces v).biUnion fun q ↦ DT.apices q) ∪
     ((DT.homePieces v).toFinset.biUnion fun q ↦ if DT.isLeaf q then DT.pieceVerts q else ∅))

lemma DecompTree.mem_explicitPeers_iff [Finite V] (DT : DecompTree Tri T Finset.univ) {v u : V} :
    u ∈ DT.explicitPeers v ↔
      u = v ∨ (∃ q ∈ DT.ancPieces v, u ∈ DT.apices q) ∨
        (∃ q ∈ DT.homePieces v, DT.isLeaf q = true ∧ u ∈ DT.pieceVerts q) := by
  classical
  simp only [DecompTree.explicitPeers, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    List.mem_toFinset]
  constructor
  · rintro (rfl | ⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨q, hq, hu⟩)
    · split_ifs at hu with hl
      · exact Or.inr (Or.inr ⟨q, hq, hl, hu⟩)
      · exact (Finset.notMem_empty _ hu).elim
  · rintro (rfl | ⟨q, hq, hu⟩ | ⟨q, hq, hl, hu⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨q, hq, hu⟩)
    · exact Or.inr (Or.inr ⟨q, hq, by simp [hl, hu]⟩)

lemma DecompTree.card_explicitPeers_le [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    (DT.explicitPeers v).card ≤ 1 + 2 * (DT.depth + 1) * (2 * DT.depth + 2) + 6 := by
  classical
  have h1 : ((DT.ancPieces v).biUnion fun q ↦ DT.apices q).card ≤
      2 * (DT.depth + 1) * (2 * DT.depth + 2) := by
    calc _ ≤ ∑ q ∈ DT.ancPieces v, (DT.apices q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ DT.ancPieces v, (2 * DT.depth + 2) :=
          Finset.sum_le_sum fun q hq ↦ DT.card_apices_le (DT.ancPieces_subset_allPieces hq).1
      _ = (DT.ancPieces v).card * (2 * DT.depth + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (DT.ancPiecesList v).length * (2 * DT.depth + 2) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      _ ≤ 2 * (DT.depth + 1) * (2 * DT.depth + 2) :=
          Nat.mul_le_mul_right _ (DT.length_ancPiecesList_le v)
  have h2 : ((DT.homePieces v).toFinset.biUnion fun q ↦
      if DT.isLeaf q then DT.pieceVerts q else ∅).card ≤ 6 := by
    have hleaf3 : ∀ q ∈ DT.homePieces v,
        (if DT.isLeaf q then DT.pieceVerts q else ∅).card ≤ 3 := by
      intro q hq
      split_ifs with hl
      · exact DT.card_pieceVerts_le_three_of_isLeaf ((DT.homePieces_spec v).2.2.1 q hq).1 hl
      · simp
    calc _ ≤ ∑ q ∈ (DT.homePieces v).toFinset, (if DT.isLeaf q then DT.pieceVerts q else ∅).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ (DT.homePieces v).toFinset, 3 :=
          Finset.sum_le_sum fun q hq ↦ hleaf3 q (List.mem_toFinset.mp hq)
      _ = (DT.homePieces v).toFinset.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (DT.homePieces v).length * 3 := Nat.mul_le_mul_right 3 (List.toFinset_card_le _)
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (DT.homePieces_spec v).1
      _ = 6 := by norm_num
  have h3 := Finset.card_insert_le v (((DT.ancPieces v).biUnion fun q ↦ DT.apices q) ∪
    ((DT.homePieces v).toFinset.biUnion fun q ↦ if DT.isLeaf q then DT.pieceVerts q else ∅))
  have h4 := Finset.card_union_le ((DT.ancPieces v).biUnion fun q ↦ DT.apices q)
    ((DT.homePieces v).toFinset.biUnion fun q ↦ if DT.isLeaf q then DT.pieceVerts q else ∅)
  change (insert v (((DT.ancPieces v).biUnion fun q ↦ DT.apices q) ∪
    ((DT.homePieces v).toFinset.biUnion fun q ↦ if DT.isLeaf q then DT.pieceVerts q else ∅))).card ≤
    _
  omega

/-- Pure-data selection of the leafmost common piece `H_sf'` below `htf` and the bit `b_s` of the
child `H_sf = H_sf' ++ [b_s]` containing `s` (not `f`), computed purely from `ancS` and `ancF`. -/
@[expose] def selectHsf (ancS ancF : List PieceId) (htf : PieceId) : Option (PieceId × Bool) :=
  let common := ancS.filter fun w ↦ decide (w ∈ ancF ∧ htf <+: w)
  let best := common.foldl (fun acc w ↦
    match acc with
    | none => some w
    | some a => if w.length > a.length then some w else some a) none
  match best with
  | none => none
  | some hsf' =>
    if hsf' ++ [true] ∈ ancS then some (hsf', true)
    else if hsf' ++ [false] ∈ ancS then some (hsf', false)
    else none

private lemma foldl_maxLen_spec (l : List PieceId) (acc : Option PieceId) :
    (∀ m, l.foldl (fun a w ↦
        match a with
        | none => some w
        | some x => if w.length > x.length then some w else some x) acc = some m →
      (acc = some m ∨ m ∈ l) ∧
      (∀ x, acc = some x → x.length ≤ m.length) ∧
      (∀ w ∈ l, w.length ≤ m.length)) ∧
    (l.foldl (fun a w ↦
        match a with
        | none => some w
        | some x => if w.length > x.length then some w else some x) acc = none →
      acc = none ∧ l = []) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨fun m hm ↦ ⟨Or.inl hm, fun x hx ↦ by rw [hx] at hm; rw [Option.some.inj hm],
      fun _ h ↦ by simp at h⟩, fun h ↦ ⟨by simpa using h, rfl⟩⟩
  | cons y tl ih =>
    constructor
    · intro m hm
      rw [List.foldl_cons] at hm
      have ⟨hmem, hacc, htl⟩ := (ih _).1 m hm
      cases acc with
      | none =>
        refine ⟨?_, fun _ h ↦ by simp at h, fun w hw ↦ ?_⟩
        · rcases hmem with h1 | h2
          · right; rw [← Option.some.inj h1]; exact List.mem_cons_self ..
          · right; exact List.mem_cons_of_mem _ h2
        · rcases List.mem_cons.mp hw with rfl | hwt
          · exact hacc w rfl
          · exact htl w hwt
      | some x =>
        dsimp only at hmem hacc
        split_ifs at hmem hacc with hgt
        · refine ⟨?_, fun x' hx' ↦ ?_, fun w hw ↦ ?_⟩
          · rcases hmem with h1 | h2
            · right; rw [← Option.some.inj h1]; exact List.mem_cons_self ..
            · right; exact List.mem_cons_of_mem _ h2
          · rw [← Option.some.inj hx']; exact le_trans (Nat.le_of_lt hgt) (hacc y rfl)
          · rcases List.mem_cons.mp hw with rfl | hwt
            · exact hacc w rfl
            · exact htl w hwt
        · refine ⟨?_, fun x' hx' ↦ ?_, fun w hw ↦ ?_⟩
          · rcases hmem with h1 | h2
            · left; exact h1
            · right; exact List.mem_cons_of_mem _ h2
          · rw [← Option.some.inj hx']; exact hacc x rfl
          · rcases List.mem_cons.mp hw with rfl | hwt
            · exact le_trans (by omega : w.length ≤ x.length) (hacc x rfl)
            · exact htl w hwt
    · intro h
      rw [List.foldl_cons] at h
      have ⟨h1, _⟩ := (ih _).2 h
      cases acc with
      | none => simp at h1
      | some x =>
        dsimp only at h1
        split_ifs at h1

/-- **Correctness of `selectHsf`**: whenever `f ∉ explicitPeers s`, `s ∉ explicitPeers f`, and
`htf ∈ ancPieces s ∩ ancPieces f`, `selectHsf (ancPiecesList s) (ancPiecesList f) htf` returns
`some (hsf', b_s)` where `hsf'` is a leafmost internal piece descending from `htf` containing both
`s` and `f`, `hsf' ++ [b_s] ∈ ancPieces s` avoids `f`, and `hsf' ++ [!b_s] ∈ ancPieces f` avoids
`s`. -/
theorem DecompTree.selectHsf_spec [Finite V] (DT : DecompTree Tri T Finset.univ)
    {s f : V} {htf : PieceId}
    (hf_not : f ∉ DT.explicitPeers s) (hs_not : s ∉ DT.explicitPeers f)
    (hs_htf : htf ∈ DT.ancPieces s) (hf_htf : htf ∈ DT.ancPieces f) :
    ∃ (hsf' : PieceId) (b_s : Bool),
      selectHsf (DT.ancPiecesList s) (DT.ancPiecesList f) htf = some (hsf', b_s) ∧
      htf <+: hsf' ∧ hsf' ∈ DT.ancPieces s ∧ hsf' ∈ DT.ancPieces f ∧
      DT.isLeaf hsf' = false ∧
      hsf' ++ [b_s] ∈ DT.ancPieces s ∧
      s ∈ DT.pieceVerts (hsf' ++ [b_s]) ∧ f ∉ DT.pieceVerts (hsf' ++ [b_s]) ∧
      hsf' ++ [!b_s] ∈ DT.ancPieces f ∧
      f ∈ DT.pieceVerts (hsf' ++ [!b_s]) ∧ s ∉ DT.pieceVerts (hsf' ++ [!b_s]) := by
  classical
  -- Key lemma: ANY piece `w ∈ DT.allPieces` containing BOTH `s` and `f` is internal and in
  -- `ancPieces s ∩ ancPieces f`!
  have hcommon_prop : ∀ w ∈ DT.allPieces, s ∈ DT.pieceVerts w → f ∈ DT.pieceVerts w →
      w ∈ DT.ancPieces s ∧ w ∈ DT.ancPieces f ∧ DT.isLeaf w = false := by
    intro w hw hsw hfw
    have hws : w ∈ DT.ancPieces s := by
      rcases (DT.homePieces_spec s).2.2.2 w hw hsw with ⟨q, hq, hwq⟩ | ⟨q, hq, hqw, _, hsq⟩
      · exact DT.mem_ancPieces_iff.mpr ⟨q, hq, hwq⟩
      · exfalso
        have hq_all := (DT.homePieces_spec s).2.2.1 q hq |>.1
        have hfq : f ∈ DT.pieceVerts q := DT.pieceVerts_subset_of_prefix hqw hw hfw
        rcases (DT.homePieces_spec f).2.2.2 q hq_all hfq with ⟨qf, hqf, hqqf⟩ | ⟨qf, hqf, hqfq, _,
          hfq_ap⟩
        · exact hs_not (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨q, DT.mem_ancPieces_iff.mpr ⟨qf, hqf, hqqf⟩, hsq⟩)))
        · exact hf_not (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨qf, DT.mem_ancPieces_iff.mpr ⟨q, hq, hqfq⟩, hfq_ap⟩)))
    have hwf : w ∈ DT.ancPieces f := by
      rcases (DT.homePieces_spec f).2.2.2 w hw hfw with ⟨q, hq, hwq⟩ | ⟨q, hq, hqw, _, hfq⟩
      · exact DT.mem_ancPieces_iff.mpr ⟨q, hq, hwq⟩
      · exfalso
        have hq_all := (DT.homePieces_spec f).2.2.1 q hq |>.1
        have hsq : s ∈ DT.pieceVerts q := DT.pieceVerts_subset_of_prefix hqw hw hsw
        rcases (DT.homePieces_spec s).2.2.2 q hq_all hsq with ⟨qs, hqs, hqqs⟩ | ⟨qs, hqs, hqsq, _,
          hsq_ap⟩
        · exact hf_not (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨q, DT.mem_ancPieces_iff.mpr ⟨qs, hqs, hqqs⟩, hfq⟩)))
        · exact hs_not (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨qs, DT.mem_ancPieces_iff.mpr ⟨q, hq, hqsq⟩, hsq_ap⟩)))
    have hnl : DT.isLeaf w = false := by
      by_contra hleaf
      have hlt : DT.isLeaf w = true := by cases h : DT.isLeaf w <;> simp_all
      obtain ⟨q, hq, hwq⟩ := DT.mem_ancPieces_iff.mp hws
      have hweq : w = q := by
        by_contra hne
        obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hwq hne
        have hnl' := DT.isLeaf_eq_false_of_child_mem
          (DT.prefix_mem_allPieces hb ((DT.homePieces_spec s).2.2.1 q hq).1)
        rw [hlt] at hnl'; simp at hnl'
      subst hweq
      exact hf_not (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hq, by simp [hlt, hfw]⟩)))
    exact ⟨hws, hwf, hnl⟩
  -- Extract `best = some hsf'` from `selectHsf`
  let common := (DT.ancPiecesList s).filter fun w ↦ decide (w ∈ DT.ancPiecesList f ∧ htf <+: w)
  have hhtf_in : htf ∈ common := by
    refine List.mem_filter.mpr ⟨List.mem_toFinset.mp hs_htf, decide_eq_true ⟨?_, List.prefix_rfl⟩⟩
    exact List.mem_toFinset.mp hf_htf
  cases hbest : common.foldl (fun a w ↦
      match a with
      | none => some w
      | some x => if w.length > x.length then some w else some x) none with
  | none =>
    have hnil := (foldl_maxLen_spec common none).2 hbest |>.2
    rw [hnil] at hhtf_in; simp at hhtf_in
  | some hsf' =>
    have ⟨hmem_or, _, hmax_len⟩ := (foldl_maxLen_spec common none).1 hsf' hbest
    have hhsf'_c : hsf' ∈ common := hmem_or.resolve_left (by simp)
    have hhsf'_s : hsf' ∈ DT.ancPieces s := List.mem_toFinset.mpr (List.mem_filter.mp hhsf'_c).1
    have hhsf'_f : hsf' ∈ DT.ancPieces f :=
      List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp hhsf'_c).2).1
    have hhtf_pre : htf <+: hsf' := (of_decide_eq_true (List.mem_filter.mp hhsf'_c).2).2
    have ⟨hhsf'_all, hs_hsf'⟩ := DT.ancPieces_subset_allPieces hhsf'_s
    have ⟨_, hf_hsf'⟩ := DT.ancPieces_subset_allPieces hhsf'_f
    have hnl : DT.isLeaf hsf' = false := (hcommon_prop hsf' hhsf'_all hs_hsf' hf_hsf').2.2
    -- Neither child of `hsf'` contains BOTH `s` and `f`!
    have hno_both_child : ∀ b : Bool,
        ¬ (s ∈ DT.pieceVerts (hsf' ++ [b]) ∧ f ∈ DT.pieceVerts (hsf' ++ [b])) := by
      intro b ⟨hsb, hfb⟩
      have hcb := DT.child_mem_allPieces_of_not_isLeaf hhsf'_all hnl b
      obtain ⟨hbs, hbf, _⟩ := hcommon_prop (hsf' ++ [b]) hcb hsb hfb
      have hmem : hsf' ++ [b] ∈ common :=
        List.mem_filter.mpr ⟨List.mem_toFinset.mp hbs,
          decide_eq_true ⟨List.mem_toFinset.mp hbf, hhtf_pre.trans ⟨[b], rfl⟩⟩⟩
      have hle := hmax_len _ hmem
      simp at hle
    -- `s` is in ONE child `b_s`, `f` is in the OTHER child `!b_s`!
    have hs_u : s ∈ DT.pieceVerts (hsf' ++ [true]) ∪ DT.pieceVerts (hsf' ++ [false]) := by
      rw [← DT.pieceVerts_eq_union_children hhsf'_all hnl]; exact hs_hsf'
    have hf_u : f ∈ DT.pieceVerts (hsf' ++ [true]) ∪ DT.pieceVerts (hsf' ++ [false]) := by
      rw [← DT.pieceVerts_eq_union_children hhsf'_all hnl]; exact hf_hsf'
    have hex_bs : ∃ b_s : Bool,
        s ∈ DT.pieceVerts (hsf' ++ [b_s]) ∧ f ∉ DT.pieceVerts (hsf' ++ [b_s]) ∧
        f ∈ DT.pieceVerts (hsf' ++ [!b_s]) ∧ s ∉ DT.pieceVerts (hsf' ++ [!b_s]) := by
      rcases Finset.mem_union.mp hs_u with hsT | hsF
      · have hfT : f ∉ DT.pieceVerts (hsf' ++ [true]) := fun h ↦ hno_both_child true ⟨hsT, h⟩
        have hfF : f ∈ DT.pieceVerts (hsf' ++ [false]) :=
          (Finset.mem_union.mp hf_u).resolve_left hfT
        have hsF : s ∉ DT.pieceVerts (hsf' ++ [false]) := fun h ↦ hno_both_child false ⟨h, hfF⟩
        exact ⟨true, hsT, hfT, hfF, hsF⟩
      · have hfF : f ∉ DT.pieceVerts (hsf' ++ [false]) := fun h ↦ hno_both_child false ⟨hsF, h⟩
        have hfT : f ∈ DT.pieceVerts (hsf' ++ [true]) :=
          (Finset.mem_union.mp hf_u).resolve_right hfF
        have hsT : s ∉ DT.pieceVerts (hsf' ++ [true]) := fun h ↦ hno_both_child true ⟨h, hfT⟩
        exact ⟨false, hsF, hfF, hfT, hsT⟩
    obtain ⟨b_s, hs_bs, hf_nbs, hf_nbs', hs_nnbs⟩ := hex_bs
    -- Show `hsf' ++ [b_s] ∈ DT.ancPieces s` and `hsf' ++ [!b_s] ∈ DT.ancPieces f`!
    have hchild_s : hsf' ++ [b_s] ∈ DT.ancPieces s := by
      have hc := DT.child_mem_allPieces_of_not_isLeaf hhsf'_all hnl b_s
      rcases (DT.homePieces_spec s).2.2.2 _ hc hs_bs with
        ⟨q, hq, hpre⟩ | ⟨q, hq, hqw, hne_qw, hsq⟩
      · exact DT.mem_ancPieces_iff.mpr ⟨q, hq, hpre⟩
      · exfalso
        have hq_pre : q <+: hsf' := by
          obtain ⟨t, ht⟩ := hqw
          cases t using List.reverseRecOn with
          | nil => exact (hne_qw (by simpa using ht)).elim
          | append_singleton t' b' =>
            rw [← List.append_assoc] at ht
            exact ⟨t', List.append_inj_left' ht (by simp)⟩
        have hq_ancF : q ∈ DT.ancPieces f := by
          obtain ⟨qf, hqf, hpre_f⟩ := DT.mem_ancPieces_iff.mp hhsf'_f
          exact DT.mem_ancPieces_iff.mpr ⟨qf, hqf, hq_pre.trans hpre_f⟩
        exact hs_not (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨q, hq_ancF, hsq⟩)))
    have hchild_f : hsf' ++ [!b_s] ∈ DT.ancPieces f := by
      have hc := DT.child_mem_allPieces_of_not_isLeaf hhsf'_all hnl (!b_s)
      rcases (DT.homePieces_spec f).2.2.2 _ hc hf_nbs' with ⟨q, hq, hpre⟩ | ⟨q, hq, hqw, hne_qw,
        hfq⟩
      · exact DT.mem_ancPieces_iff.mpr ⟨q, hq, hpre⟩
      · exfalso
        have hq_pre : q <+: hsf' := by
          obtain ⟨t, ht⟩ := hqw
          cases t using List.reverseRecOn with
          | nil => exact (hne_qw (by simpa using ht)).elim
          | append_singleton t' b' =>
            rw [← List.append_assoc] at ht
            exact ⟨t', List.append_inj_left' ht (by simp)⟩
        have hq_ancS : q ∈ DT.ancPieces s := by
          obtain ⟨qs, hqs, hpre_s⟩ := DT.mem_ancPieces_iff.mp hhsf'_s
          exact DT.mem_ancPieces_iff.mpr ⟨qs, hqs, hq_pre.trans hpre_s⟩
        exact hf_not (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨q, hq_ancS, hfq⟩)))
    have hnot_other_s : hsf' ++ [!b_s] ∉ DT.ancPiecesList s := fun hmem ↦
      hs_nnbs (DT.ancPieces_subset_allPieces (List.mem_toFinset.mpr hmem)).2
    have hsel_eq : selectHsf (DT.ancPiecesList s) (DT.ancPiecesList f) htf = some (hsf', b_s) := by
      dsimp only [selectHsf]
      change (match common.foldl (fun a w ↦
          match a with
          | none => some w
          | some x => if w.length > x.length then some w else some x) none with
        | none => none
        | some hsf' =>
          if hsf' ++ [true] ∈ DT.ancPiecesList s then some (hsf', true)
          else if hsf' ++ [false] ∈ DT.ancPiecesList s then some (hsf', false)
          else none) = some (hsf', b_s)
      rw [hbest]
      cases b_s
      · have hT_not : hsf' ++ [true] ∉ DT.ancPiecesList s := by simpa using hnot_other_s
        have hF_in : hsf' ++ [false] ∈ DT.ancPiecesList s := List.mem_toFinset.mp hchild_s
        simp [hT_not, hF_in]
      · have hT_in : hsf' ++ [true] ∈ DT.ancPiecesList s := List.mem_toFinset.mp hchild_s
        simp [hT_in]
    exact ⟨hsf', b_s, hsel_eq, hhtf_pre, hhsf'_s, hhsf'_f, hnl, hchild_s, hs_bs, hf_nbs,
      hchild_f, hf_nbs', hs_nnbs⟩

end AncestorHierarchy

section ThorupNonFaulty

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Pure-data $O(\log^2 n)$-word Thorup non-faulty reachability label (`[Thorup04]`, Section 2):
stores `home v` and for each weak ancestor `a` of `home v` and each separator path index `i` of `a`,
`(a, i, firstReach, lastReach)`. -/
structure ThorupLabel where
  /-- Home piece identifier of the vertex in the decomposition tree. -/
  homeId : PieceId
  /-- List of `(ancestorPiece, sepIdx, firstReach, lastReach)` records. -/
  entries : List (PieceId × ℕ × Option ℕ × Option ℕ)
  deriving DecidableEq

/-- Construct the Thorup non-faulty reachability label of vertex `v` for any subset `W : Set V`. -/
noncomputable def thorupLabel [Finite V] (DT : DecompTree Tri T Finset.univ)
    (W : Set V) (v : V) : ThorupLabel where
  homeId := DT.home v
  entries := (weakAncestors (DT.home v)).flatMap fun a ↦
    (List.finRange (DT.sepPaths a).length).map fun i ↦
      let P := ((DT.sepPaths a)[i.val]'i.isLt).path
      (a, i.val, P.firstReach W v, P.lastReach W v)

lemma length_thorupLabel_le [Finite V] (DT : DecompTree Tri T Finset.univ)
    (W : Set V) (v : V) :
    (thorupLabel DT W v).entries.length ≤ 6 * (DT.depth + 1) ^ 2 := by
  simp only [thorupLabel, List.length_flatMap, List.length_map, List.length_finRange]
  have hgen : ∀ (l : List PieceId),
      (l.map fun a ↦ (DT.sepPaths a).length).sum ≤ l.length * (6 * (DT.depth + 1)) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have h1 := DT.length_sepPaths_le a
      omega
  have h1 := hgen (weakAncestors (DT.home v))
  rw [length_weakAncestors] at h1
  have h2 := DT.length_le_depth (DT.home_mem_allPieces v)
  have h3 : (DT.home v).length + 1 ≤ DT.depth + 1 := by omega
  calc _ ≤ ((DT.home v).length + 1) * (6 * (DT.depth + 1)) := h1
    _ ≤ (DT.depth + 1) * (6 * (DT.depth + 1)) := Nat.mul_le_mul_right _ h3
    _ = 6 * (DT.depth + 1) ^ 2 := by ring

/-- Pure-data lookup of `(a, i)` in a `ThorupLabel`'s entry list. -/
@[expose] def lookupThorupEntry (entries : List (PieceId × ℕ × Option ℕ × Option ℕ))
    (a : PieceId) (i : ℕ) : Option (Option ℕ × Option ℕ) :=
  (entries.find? fun e ↦ e.1 == a && e.2.1 == i).map fun e ↦ e.2.2

/-- Pure-data Thorup non-faulty reachability query (`main.tex` L217). -/
@[expose] def thorupQuery (lu lv : ThorupLabel) : Bool :=
  let lca := commonPrefix lu.homeId lv.homeId
  lu.entries.any fun e ↦
    decide (e.1 <+: lca) &&
      match lookupThorupEntry lv.entries e.1 e.2.1 with
      | none => false
      | some (_, lv_last) => optLeBool e.2.2.1 lv_last

/-- **Exact correctness of Thorup's non-faulty reachability labeling (`[Thorup04]`, `main.tex`
L212--217)**: holds uniformly for ANY subset `W : Set V` such that every piece separator
`DT.sepVerts p` is either completely inside `W` or completely disjoint from `W`. -/
theorem thorupQuery_correct [Finite V] (DT : DecompTree Tri T Finset.univ)
    {W : Set V}
    (hW : ∀ p ∈ DT.allPieces, (∀ x ∈ DT.sepVerts p, x ∈ W) ∨ (∀ x ∈ DT.sepVerts p, x ∉ W))
    (u v : V) :
    thorupQuery (thorupLabel DT W u) (thorupLabel DT W v) = true ↔ ReachableIn G W u v := by
  classical
  -- Helper: key `(a, i)` in `(thorupLabel DT W x).entries` is unique and gives exact `(first,
  -- last)`!
  have hlookup : ∀ (x : V) (a : PieceId) (i : ℕ),
      lookupThorupEntry (thorupLabel DT W x).entries a i =
        if h : a <+: DT.home x ∧ i < (DT.sepPaths a).length then
          some (((DT.sepPaths a)[i]'h.2).path.firstReach W x,
                ((DT.sepPaths a)[i]'h.2).path.lastReach W x)
        else none := by
    intro x a i
    unfold lookupThorupEntry
    by_cases hcond : a <+: DT.home x ∧ i < (DT.sepPaths a).length
    · rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have hmem : (a, i, ((DT.sepPaths a)[i]'hcond.2).path.firstReach W x,
          ((DT.sepPaths a)[i]'hcond.2).path.lastReach W x) ∈ (thorupLabel DT W x).entries := by
        simp only [thorupLabel, List.mem_flatMap, mem_weakAncestors_iff, List.mem_map,
          List.mem_finRange, true_and]
        exact ⟨a, hcond.1, ⟨i, hcond.2⟩, rfl⟩
      cases hf : (thorupLabel DT W x).entries.find? (fun e ↦ e.1 == a && e.2.1 == i) with
      | none =>
        have := List.find?_eq_none.mp hf _ hmem
        simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [thorupLabel, List.mem_flatMap, List.mem_map, List.mem_finRange,
          true_and] at he_mem
        obtain ⟨a', _, ⟨i', hi'⟩, he_eq⟩ := he_mem
        have ha' : a' = a := (congrArg Prod.fst he_eq).trans he_pred.1
        have hi'' : i' = i := (congrArg (fun z ↦ z.2.1) he_eq).trans he_pred.2
        subst ha'; subst hi''
        simp only [Option.map_some, ← he_eq]
    · rw [dite_eq_right_of_eq_false (eq_false hcond)]
      cases hf : (thorupLabel DT W x).entries.find? (fun e ↦ e.1 == a && e.2.1 == i) with
      | none => rfl
      | some e =>
        exfalso
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [thorupLabel, List.mem_flatMap, mem_weakAncestors_iff, List.mem_map,
          List.mem_finRange, true_and] at he_mem
        obtain ⟨a', ha', ⟨i', hi'⟩, he_eq⟩ := he_mem
        have haeq : a' = a := (congrArg Prod.fst he_eq).trans he_pred.1
        have hieq : i' = i := (congrArg (fun z ↦ z.2.1) he_eq).trans he_pred.2
        subst haeq; subst hieq
        exact hcond ⟨ha', hi'⟩
  constructor
  · intro hq
    simp only [thorupQuery, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨e, he_mem, he_lca, he_match⟩ := hq
    simp only [thorupLabel, List.mem_flatMap, mem_weakAncestors_iff, List.mem_map,
      List.mem_finRange, true_and] at he_mem
    obtain ⟨a, ha_u, ⟨i, hi⟩, rfl⟩ := he_mem
    have ha_v : a <+: DT.home v := he_lca.trans (commonPrefix_isPrefix_right _ _)
    have hlk := hlookup v a i
    simp only [ha_v, hi, and_self, ↓reduceDIte] at hlk
    simp only [hlk] at he_match
    set P := ((DT.sepPaths a)[i]'hi).path
    rw [optLeBool_eq_true_iff, OptLe_iff] at he_match
    obtain ⟨j1, j2, hf, hl, hjle⟩ := he_match
    obtain ⟨hj1, hru, _⟩ := DirectedPath.firstReach_eq_some_iff.mp hf
    obtain ⟨hj2, hrv, _⟩ := DirectedPath.lastReach_eq_some_iff.mp hl
    -- Every vertex of `P` belongs to `W` (since `P[j1] ∈ W` and `hW a`)!
    have ha_all : a ∈ DT.allPieces := DT.prefix_mem_allPieces ha_u (DT.home_mem_allPieces u)
    have hP_sub_W : ∀ x ∈ P.verts, x ∈ W := by
      rcases hW a ha_all with hall | hnone
      · exact fun x hx ↦ hall x (((DT.sepPaths a)[i]'hi).subset_sepVerts x hx)
      · exfalso
        exact hnone _ (((DT.sepPaths a)[i]'hi).subset_sepVerts _ (List.getElem_mem hj1))
          hru.right_mem
    have hsub : ReachableIn G W (P.verts[j1]'hj1) (P.verts[j2]'hj2) :=
      P.reachableIn_of_le hjle hj2 fun m hm _ _ ↦ hP_sub_W _ (List.getElem_mem hm)
    exact (hru.trans hsub).trans hrv
  · intro hreach
    obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp hreach
    have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
    have hhead : l.head hne = u := by
      have := List.head?_eq_some_head hne; rw [hh] at this; exact Option.some.inj this.symm
    have hlast : l.getLast hne = v := by
      have := List.getLast?_eq_some_getLast hne; rw [hl] at this; exact Option.some.inj this.symm
    -- Pick a vertex `w* = l[k*]` minimizing `(DT.home w).length`!
    let kFin : Finset (Fin l.length) := Finset.univ
    have hk_ne : kFin.Nonempty := ⟨⟨0, List.length_pos_of_ne_nil hne⟩, Finset.mem_univ _⟩
    obtain ⟨kstar, _, hkstar_min⟩ :=
      Finset.exists_min_image kFin (fun k : Fin l.length ↦ (DT.home (l[k.val]'k.isLt)).length) hk_ne
    set wstar := l[kstar.val]'kstar.isLt
    set a := DT.home wstar
    have ha_all : a ∈ DT.allPieces := DT.home_mem_allPieces wstar
    -- Show `a <+: DT.home u` AND `a <+: DT.home v`!
    have ha_pre_u : a <+: DT.home u := by
      by_contra hnot
      have hlen_le : a.length ≤ (DT.home u).length :=
        hhead ▸ (List.head_eq_getElem_zero hne ▸ hkstar_min ⟨0,
          List.length_pos_of_ne_nil hne⟩ (Finset.mem_univ _))
      have hnu : ¬ DT.home u <+: a := fun h ↦
        hnot (List.IsPrefix.eq_of_length h (le_antisymm h.length_le hlen_le) ▸ List.prefix_rfl)
      obtain ⟨b, hb_a, hb_u⟩ := exists_opposite_children_of_incomparable hnot hnu
      set c := commonPrefix a (DT.home u)
      have hc_lt : c.length < a.length := by
        have h1 := hb_a.length_le; simp at h1; omega
      have hcb_all : c ++ [b] ∈ DT.allPieces := DT.prefix_mem_allPieces hb_a ha_all
      -- `wstar ∈ DT.interior (c ++ [b])`, while `u ∉ DT.interior (c ++ [b])`!
      have hw_in : wstar ∈ DT.interior (c ++ [b]) := DT.mem_interior_of_prefix_home hb_a
      have hu_not : u ∉ DT.interior (c ++ [b]) := by
        intro hu_in
        have h1 := DT.prefix_home_of_mem_interior hcb_all hu_in
        have h2 := isPrefix_commonPrefix_iff.mpr ⟨hb_a, h1⟩
        have := h2.length_le; simp [c] at this
      -- Walk prefix `l.take (kstar.val + 1)` ends at `wstar ∈ interior (c ++ [b])` and starts at
      -- `u ∉ interior (c ++ [b])`!
      let pref := l.take (kstar.val + 1)
      have hpref_len : pref.length = kstar.val + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hpref_ne : pref ≠ [] := by intro h0; rw [h0] at hpref_len; simp at hpref_len
      have hpref_ch : pref.IsChain G.Adj := by
        rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; rw [hpref_len] at hm; simp only [pref,
          List.getElem_take]; exact hch m (by omega)
      have hpref_last : pref.getLast hpref_ne ∈ DT.interior (c ++ [b]) := by
        rw [List.getLast_eq_getElem]; simp only [pref, List.getElem_take, hpref_len,
          Nat.add_sub_cancel]
        exact hw_in
      have hpref_exit : ∃ m, ∃ hm : m < pref.length, pref[m]'hm ∉ DT.interior (c ++ [b]) :=
        ⟨0, by omega, by
          simp only [pref, List.getElem_take]
          rwa [← List.head_eq_getElem_zero hne, hhead]⟩
      obtain ⟨m, hm, _, hm_bdry, _⟩ := DT.walk_last_entry_mem_bdry hcb_all hpref_ch hpref_ne
        hpref_last hpref_exit
      obtain ⟨_, hm_anc⟩ := (DT.mem_bdry_iff_home_strictPrefix hcb_all).mp hm_bdry
      obtain ⟨hm_pre, hm_ne⟩ := mem_strictAncestors_iff.mp hm_anc
      have hm_lt_len : (DT.home (pref[m]'hm)).length < (c ++ [b]).length := by
        have := hm_pre.length_le
        exact lt_of_le_of_ne this fun heq ↦ hm_ne (List.IsPrefix.eq_of_length hm_pre heq)
      simp only [List.length_append, List.length_singleton] at hm_lt_len
      have hm_le_c : (DT.home (pref[m]'hm)).length ≤ c.length := by omega
      have hmin_m := hkstar_min ⟨m, by omega⟩ (Finset.mem_univ _)
      dsimp only at hmin_m
      simp only [pref, List.getElem_take] at hm_le_c
      omega
    have ha_pre_v : a <+: DT.home v := by
      by_contra hnot
      have hlen_le : a.length ≤ (DT.home v).length := by
        have hgl := List.getLast_eq_getElem hne
        have h := hkstar_min ⟨l.length -
          1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one⟩
          (Finset.mem_univ _)
        rwa [← hgl, hlast] at h
      have hnv : ¬ DT.home v <+: a := fun h ↦
        hnot (List.IsPrefix.eq_of_length h (le_antisymm h.length_le hlen_le) ▸ List.prefix_rfl)
      obtain ⟨b, hb_a, hb_v⟩ := exists_opposite_children_of_incomparable hnot hnv
      set c := commonPrefix a (DT.home v)
      have hc_lt : c.length < a.length := by
        have h1 := hb_a.length_le; simp at h1; omega
      have hcb_all : c ++ [b] ∈ DT.allPieces := DT.prefix_mem_allPieces hb_a ha_all
      have hw_in : wstar ∈ DT.interior (c ++ [b]) := DT.mem_interior_of_prefix_home hb_a
      have hv_not : v ∉ DT.interior (c ++ [b]) := by
        intro hv_in
        have h1 := DT.prefix_home_of_mem_interior hcb_all hv_in
        have h2 := isPrefix_commonPrefix_iff.mpr ⟨hb_a, h1⟩
        have := h2.length_le; simp [c] at this
      let suff := l.drop kstar.val
      have hsuff_len : suff.length = l.length - kstar.val := List.length_drop
      have hsuff_ne : suff ≠ [] := by intro h0; rw [h0] at hsuff_len; simp at hsuff_len; omega
      have hsuff_ch : suff.IsChain G.Adj := by
        rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; rw [hsuff_len] at hm; simp only [suff, List.getElem_drop]
        simpa [Nat.add_assoc] using hch (kstar.val + m) (by omega)
      have hsuff_head : suff.head hsuff_ne ∈ DT.interior (c ++ [b]) := by
        rw [List.head_eq_getElem_zero]; simp only [suff, List.getElem_drop, add_zero]; exact hw_in
      have hsuff_exit : ∃ m, ∃ hm : m < suff.length, suff[m]'hm ∉ DT.interior (c ++ [b]) :=
        ⟨suff.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hsuff_ne) Nat.zero_lt_one, by
          simp only [suff, List.getElem_drop]
          have hidx : kstar.val + ((l.drop kstar.val).length - 1) = l.length - 1 := by
            simp only [List.length_drop]; omega
          have heq_v : l[kstar.val + ((l.drop kstar.val).length - 1)]'(by
              simp only [List.length_drop]; omega) = v := by
            calc l[kstar.val + ((l.drop kstar.val).length - 1)]'(by
                    simp only [List.length_drop]; omega)
                = l[l.length - 1]'(by omega) := by congr 1
              _ = l.getLast hne := (List.getLast_eq_getElem hne).symm
              _ = v := hlast
          simpa only [heq_v] using hv_not⟩
      obtain ⟨m, hm, _, hm_bdry, _⟩ := DT.walk_first_exit_mem_bdry hcb_all hsuff_ch hsuff_ne
        hsuff_head hsuff_exit
      obtain ⟨_, hm_anc⟩ := (DT.mem_bdry_iff_home_strictPrefix hcb_all).mp hm_bdry
      obtain ⟨hm_pre, hm_ne⟩ := mem_strictAncestors_iff.mp hm_anc
      have hm_lt_len : (DT.home (suff[m]'hm)).length < (c ++ [b]).length := by
        have := hm_pre.length_le
        exact lt_of_le_of_ne this fun heq ↦ hm_ne (List.IsPrefix.eq_of_length hm_pre heq)
      simp only [List.length_append, List.length_singleton] at hm_lt_len
      have hm_le_c : (DT.home (suff[m]'hm)).length ≤ c.length := by omega
      have hmin_m := hkstar_min ⟨kstar.val + m, by omega⟩ (Finset.mem_univ _)
      dsimp only at hmin_m
      simp only [suff, List.getElem_drop] at hm_le_c
      omega
    have ha_lca : a <+: commonPrefix (DT.home u) (DT.home v) :=
      isPrefix_commonPrefix_iff.mpr ⟨ha_pre_u, ha_pre_v⟩
    -- Find the unique separator path `P = (DT.sepPaths a)[i]` containing `wstar`!
    obtain ⟨esep, hesep, hw_P⟩ := (DT.mem_sepVerts_iff_exists_sepPaths ha_all wstar).mp
      (DT.mem_sepVerts_home wstar)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hesep
    obtain ⟨idx, hidx, hw_idx⟩ := List.getElem_of_mem hw_P
    set P := ((DT.sepPaths a)[i]'hi).path
    -- Prefix `u ⇝ wstar` and suffix `wstar ⇝ v` in `W`!
    have hru : ReachableIn G W u (P.verts[idx]'hidx) := by
      rw [hw_idx, reachableIn_iff_exists_list]
      have hlen_t : (l.take (kstar.val + 1)).length = kstar.val + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      refine ⟨l.take (kstar.val + 1), ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_take hx)⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; rw [hlen_t] at hm; simp only [List.getElem_take]; exact hch m (by omega)
      · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
      · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega : kstar.val < (l.take (kstar.val + 1)).length),
          List.getElem_take]
    have hrv : ReachableIn G W (P.verts[idx]'hidx) v := by
      rw [hw_idx, reachableIn_iff_exists_list]
      refine ⟨l.drop kstar.val, ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_drop hx)⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; simp only [List.length_drop] at hm; simp only [List.getElem_drop]
        simpa [Nat.add_assoc] using hch (kstar.val + m) (by omega)
      · rw [List.head?_drop, List.getElem?_eq_getElem kstar.isLt]
      · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
    have hopt : optLeBool (P.firstReach W u) (P.lastReach W v) = true := by
      rw [optLeBool_eq_true_iff, OptLe_iff]
      cases hf : P.firstReach W u with
      | none => exact (DirectedPath.firstReach_eq_none_iff.mp hf idx hidx hru).elim
      | some j1 =>
        cases hl' : P.lastReach W v with
        | none => exact (DirectedPath.lastReach_eq_none_iff.mp hl' idx hidx hrv).elim
        | some j2 =>
          have h1 := (DirectedPath.firstReach_eq_some_iff.mp hf).2.2 idx hidx hru
          have h2 := (DirectedPath.lastReach_eq_some_iff.mp hl').2.2 idx hidx hrv
          exact ⟨j1, j2, rfl, rfl, le_trans h1 h2⟩
    simp only [thorupQuery, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(a, i, P.firstReach W u, P.lastReach W u), ?_, ha_lca, ?_⟩
    · simp only [thorupLabel, List.mem_flatMap, mem_weakAncestors_iff, List.mem_map,
        List.mem_finRange, true_and]
      exact ⟨a, ha_pre_u, ⟨i, hi⟩, rfl⟩
    · have hlk := hlookup v a i
      simp only [ha_pre_v, hi, and_self, ↓reduceDIte] at hlk
      simpa [hlk] using hopt

/-- Corollary 1: Thorup non-faulty labeling on the entire graph `G` (`W = Set.univ`). -/
theorem thorupQuery_univ_correct [Finite V] (DT : DecompTree Tri T Finset.univ) (u v : V) :
    thorupQuery (thorupLabel DT Set.univ u) (thorupLabel DT Set.univ v) = true ↔
      ReachableIn G Set.univ u v :=
  thorupQuery_correct DT (fun _ _ ↦ Or.inl fun _ _ ↦ trivial) u v

/-- Corollary 2: Thorup non-faulty labeling on any piece interior `DT.interior p`. -/
theorem thorupQuery_interior_correct [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) (u v : V) :
    thorupQuery (thorupLabel DT (DT.interior p : Set V) u)
      (thorupLabel DT (DT.interior p : Set V) v) = true ↔
      ReachableIn G (DT.interior p : Set V) u v := by
  refine thorupQuery_correct DT (fun q hq ↦ ?_) u v
  rcases DT.sepVerts_subset_or_disjoint_interior hp hq with ⟨_, hsub⟩ | ⟨_, hdisj⟩
  · exact Or.inl fun x hx ↦ hsub hx
  · exact Or.inr fun x hx ↦ Finset.disjoint_left.mp hdisj hx

/-- Helper: if every list produced by `f` on elements of `l` has length `≤ B`, then
`(l.flatMap f).length ≤ l.length * B`. -/
lemma length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) {B : ℕ}
    (hf : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    omega

lemma DecompTree.length_le_depth_of_mem_ancPiecesList [Finite V] (DT : DecompTree Tri T Finset.univ)
    {v : V} {p : PieceId} (hp : p ∈ DT.ancPiecesList v) : p.length ≤ DT.depth :=
  DT.length_le_depth
    (DT.ancPieces_subset_allPieces (DT.mem_ancPieces_iff_mem_ancPiecesList.mpr hp)).1

/-- Explicit length and value bounds on `thorupLabel DT W v`. -/
lemma thorupLabel_bounds [Fintype V] (DT : DecompTree Tri T Finset.univ) (W : Set V) (v : V) :
    let l := thorupLabel DT W v
    l.homeId.length ≤ DT.depth ∧
    l.entries.length ≤ 6 * (DT.depth + 1) ^ 2 ∧
    ∀ e ∈ l.entries,
      e.1.length ≤ DT.depth ∧ e.2.1 ≤ 6 * (DT.depth + 1) ∧
      (∀ a, e.2.2.1 = some a → a ≤ Fintype.card V) ∧
      (∀ a, e.2.2.2 = some a → a ≤ Fintype.card V) := by
  refine ⟨DT.length_le_depth (DT.home_mem_allPieces v), length_thorupLabel_le DT W v, ?_⟩
  intro e he
  simp only [thorupLabel, List.mem_flatMap, mem_weakAncestors_iff, List.mem_map, List.mem_finRange,
    true_and] at he
  obtain ⟨a, ha_pre, ⟨i, hi⟩, rfl⟩ := he
  have ha_len : a.length ≤ DT.depth :=
    le_trans ha_pre.length_le (DT.length_le_depth (DT.home_mem_allPieces v))
  have hi_le : i ≤ 6 * (DT.depth + 1) := le_trans (le_of_lt hi) (DT.length_sepPaths_le a)
  have hP_le : ((DT.sepPaths a)[i]'hi).path.verts.length ≤ Fintype.card V :=
    ((DT.sepPaths a)[i]'hi).path.nodup.length_le_card
  exact ⟨ha_len, hi_le,
    fun x hx ↦ le_trans (le_of_lt (DirectedPath.firstReach_eq_some_iff.mp hx).1) hP_le,
    fun x hx ↦ le_trans (le_of_lt (DirectedPath.lastReach_eq_some_iff.mp hx).1) hP_le⟩

end ThorupNonFaulty

end Papers.arxiv_2307_07222
