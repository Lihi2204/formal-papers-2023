module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_16665.PathLengthBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Cycle-Length and Branch-Height Bounds (`arXiv:2311.16665`, Section 3.1.1, Part 2)

This module formalizes the cycle-length upper bound via the second
cycle coloring, the `≤ 18` non-common cycle vertex bound, the branch
height bound `≤ 14`, the unique largest component `cycRootNeComp` on
common cards, and the small-component path length bound `≤ 27`
from Subsection 3.1.1 of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*,
`arXiv:2311.16665`, under standard Lean axioms.

## Source correspondence (`main.tex`)

* Lines 257–295: `two_mul_cycleLen_le_card_add_39`.
* Lines 299–301: `card_cycleSet_sdiff_commonCards_le_18`.
* Lines 305–310: `branchHeight_le_14`.
* Lines 312–317: `path_outside_largest_comp_le_27`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 4. Cycle-Length Upper Bound via Coloring 2 and Non-Common Cycle Vertices -/

private noncomputable def redColoring2 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) : Finset (Fin (cycleLen G)) :=
  have hLpos := cycleLen_pos hG
  Finset.univ.biUnion fun a : Fin (cycleLen G) ↦
    if branchDeg2At G (cycIso a).1 = 0 then ∅
    else insert a
      (((Finset.Icc 11 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦ a + finMod _ hLpos t) ∪
       ((Finset.Icc 10 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦ a - finMod _ hLpos t))

private lemma card_redColoring2_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) :
    (redColoring2 hG cycIso).card ≤ 2 * branchDeg2Count G := by
  have hLpos := cycleLen_pos hG
  calc (redColoring2 hG cycIso).card
      ≤ ∑ a : Fin (cycleLen G),
          (if branchDeg2At G (cycIso a).1 = 0 then ∅
           else insert a
            (((Finset.Icc 11 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦
                a + finMod _ hLpos t) ∪
             ((Finset.Icc 10 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦
                a - finMod _ hLpos t))).card := Finset.card_biUnion_le
    _ ≤ ∑ a : Fin (cycleLen G), 2 * branchDeg2At G (cycIso a).1 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        split_ifs with hk0
        · simp
        · have h1 := Finset.card_insert_le a
            (((Finset.Icc 11 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦
                a + finMod _ hLpos t) ∪
             ((Finset.Icc 10 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦
                a - finMod _ hLpos t))
          have h2 := Finset.card_union_le
            ((Finset.Icc 11 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦ a + finMod _ hLpos t)
            ((Finset.Icc 10 (branchDeg2At G (cycIso a).1 + 9)).image fun t ↦ a - finMod _ hLpos t)
          have h3 := Finset.card_image_le
            (s := Finset.Icc 11 (branchDeg2At G (cycIso a).1 + 9))
            (f := fun t ↦ a + finMod _ hLpos t)
          have h4 := Finset.card_image_le
            (s := Finset.Icc 10 (branchDeg2At G (cycIso a).1 + 9))
            (f := fun t ↦ a - finMod _ hLpos t)
          rw [Nat.card_Icc] at h3 h4; omega
    _ = 2 * branchDeg2Count G := by
        rw [← Finset.mul_sum, sum_branchDeg2At_eq_branchDeg2Count hG cycIso]

private lemma zero_notMem_redColoring2_rotate {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (i₀ : Fin (cycleLen G)) (hi₀ : i₀ ∉ redColoring2 hG cycIso) :
    (⟨0, cycleLen_pos hG⟩ : Fin (cycleLen G)) ∉
      redColoring2 hG (rotateCycleIso hG cycIso i₀) := by
  have := neZero_cycleLen hG
  have hLpos := cycleLen_pos hG
  let z : Fin (cycleLen G) := 0
  intro hz
  rw [redColoring2, Finset.mem_biUnion] at hz
  obtain ⟨a, _, ha⟩ := hz
  apply hi₀
  rw [redColoring2, Finset.mem_biUnion]
  refine ⟨a + i₀, Finset.mem_univ _, ?_⟩
  rw [rotateCycleIso_apply] at ha
  split_ifs at ha with hk0
  · simp at ha
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    have h0 : z + i₀ = i₀ := zero_add i₀
    rcases Finset.mem_insert.mp ha with hza | ha'
    · exact Finset.mem_insert.mpr (Or.inl (by rw [← hza]; exact h0.symm))
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rcases Finset.mem_union.mp ha' with ha1 | ha2
      · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp ha1
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩)
        calc a + i₀ + finMod _ hLpos t = a + finMod _ hLpos t + i₀ := by abel
          _ = z + i₀ := congrArg (· + i₀) hteq
          _ = i₀ := h0
      · obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp ha2
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, ?_⟩)
        calc a + i₀ - finMod _ hLpos t = a - finMod _ hLpos t + i₀ := by abel
          _ = z + i₀ := congrArg (· + i₀) hteq
          _ = i₀ := h0

private lemma branchDeg2At_zero_eq_zero_of_notMem_red2 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring2 hG cycIso) :
    branchDeg2At G (cycIso ⟨0, cycleLen_pos hG⟩).1 = 0 := by
  by_contra hne
  apply hnot
  rw [redColoring2, Finset.mem_biUnion]
  exact ⟨⟨0, cycleLen_pos hG⟩, Finset.mem_univ _, by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; exact Finset.mem_insert_self _ _⟩

private lemma branchDeg2At_left_bound_of_notMem_red2 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring2 hG cycIso)
    {a : Fin (cycleLen G)} (ha : 11 ≤ a.1) :
    branchDeg2At G (cycIso a).1 + 10 ≤ a.1 := by
  have := neZero_cycleLen hG
  have hLpos := cycleLen_pos hG
  by_contra! hlt
  have hk_ne : branchDeg2At G (cycIso a).1 ≠ 0 := by omega
  apply hnot
  rw [redColoring2, Finset.mem_biUnion]
  refine ⟨a, Finset.mem_univ _, ?_⟩
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨a.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩))
  have ha_eq : finMod _ hLpos a.1 = a := by ext; simp [finMod_val, Nat.mod_eq_of_lt a.2]
  rw [ha_eq, sub_self]; rfl

private lemma branchDeg2At_right_bound_of_notMem_red2 {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring2 hG cycIso)
    {a : Fin (cycleLen G)} (ha1 : 1 ≤ a.1) (ha11 : 11 ≤ cycleLen G - a.1) :
    branchDeg2At G (cycIso a).1 + 10 ≤ cycleLen G - a.1 := by
  have := neZero_cycleLen hG
  have hLpos := cycleLen_pos hG
  by_contra! hlt
  have hk_ne : branchDeg2At G (cycIso a).1 ≠ 0 := by omega
  apply hnot
  rw [redColoring2, Finset.mem_biUnion]
  refine ⟨a, Finset.mem_univ _, ?_⟩
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨cycleLen G - a.1, Finset.mem_Icc.mpr ⟨ha11, by omega⟩, ?_⟩))
  have hm : (cycleLen G - a.1) % cycleLen G = cycleLen G - a.1 :=
    Nat.mod_eq_of_lt (by have := a.2; omega)
  rw [Fin.ext_iff, Fin.val_add, finMod_val, hm,
    show a.1 + (cycleLen G - a.1) = cycleLen G by have := a.2; omega, Nat.mod_self]

private lemma branchHeight_add_le_maxPathEdges_deleteVertex {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    {a j : Fin (cycleLen G)} {d : ℕ} (had : a.1 + d < cycleLen G)
    (hj : j.1 < a.1 ∨ a.1 + d < j.1) :
    branchHeight G (cycIso a).1 + d ≤ maxPathEdges (G.deleteVertex (cycIso j).1) := by
  let wj := (cycIso j).1
  obtain ⟨x, p, hp, hbr, hlen⟩ := exists_isPath_length_eq_branchHeight hG (cycIso a).2
  have hua : cycVertNat hG cycIso a.1 = (cycIso a).1 := cycVertNat_fin hG cycIso a
  let p' := p.copy rfl hua.symm
  obtain ⟨q, hq_path, hq_len, hq_sup⟩ := exists_path_branch_append_cycleWalk hG cycIso a.1
    (d := d) (by omega) (p := p') (by simp [p', hp])
    fun z hz ↦ hua.symm ▸ hbr z (Walk.support_copy p rfl hua.symm ▸ hz)
  have hwj_not_q : wj ∉ q.support := fun hm ↦ by
    rw [hq_sup] at hm
    rcases hm with hpz | ⟨t, ht, htz⟩
    · rw [Walk.support_copy] at hpz
      have hroot := (cycRoot_of_mem_cycleSet hG (cycIso j).2).symm.trans
        (mem_branchSet_iff.mp (hbr wj hpz))
      have := congrArg Fin.val (cycIso.injective (Subtype.ext hroot)); omega
    · have ht_lt : a.1 + t < cycleLen G := by omega
      have hsub : (cycIso ⟨a.1 + t, ht_lt⟩).1 = wj :=
        (cycVertNat_fin hG cycIso _).symm.trans htz.symm
      have := congrArg Fin.val (cycIso.injective (Subtype.ext hsub))
      dsimp at this; omega
  have hx_ne : x ≠ wj := fun h ↦ hwj_not_q (h ▸ q.start_mem_support)
  have hend_ne : cycVertNat hG cycIso (a.1 + d) ≠ wj := fun h ↦ hwj_not_q (h ▸ q.end_mem_support)
  have hq_del := length_le_maxPathEdges_of_isPath
    (liftWalkDeleteVertex_isPath hq_path hx_ne hend_ne hwj_not_q)
  rw [liftWalkDeleteVertex_length, hq_len, show p'.length = p.length by simp [p'], hlen] at hq_del
  exact hq_del

private lemma branchHeight_add_right_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hdel_le : maxPathEdges (G.deleteVertex (cycIso ⟨0, cycleLen_pos hG⟩).1) ≤ cycleLen G + 3)
    {a : Fin (cycleLen G)} (ha : 1 ≤ a.1) :
    branchHeight G (cycIso a).1 + (cycleLen G - 1 - a.1) ≤ cycleLen G + 3 :=
  (branchHeight_add_le_maxPathEdges_deleteVertex hG cycIso (a := a) (j := ⟨0, cycleLen_pos hG⟩)
    (d := cycleLen G - 1 - a.1) (by omega) (Or.inl ha)).trans hdel_le

private lemma branchHeight_add_left_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hdel_le : maxPathEdges (G.deleteVertex (cycIso ⟨0, cycleLen_pos hG⟩).1) ≤ cycleLen G + 3)
    {a : Fin (cycleLen G)} (ha : 1 ≤ a.1) :
    branchHeight G (cycIso a).1 + (a.1 - 1) ≤ cycleLen G + 3 := by
  have := neZero_cycleLen hG
  have hLpos := cycleLen_pos hG
  let cycRev := flipCycleIso hG cycIso
  have h0_rev : (cycRev ⟨0, hLpos⟩).1 = (cycIso ⟨0, hLpos⟩).1 := by
    rw [flipCycleIso_apply]; change (cycIso (-(0 : Fin (cycleLen G)))).1 = _; rw [neg_zero]; rfl
  let a' : Fin (cycleLen G) := ⟨cycleLen G - a.1, by have := a.2; omega⟩
  have ha'_eq : (cycRev a').1 = (cycIso a).1 := by
    rw [flipCycleIso_apply]
    congr 2; ext; rw [Fin.val_neg]; dsimp [a']
    split_ifs with h0
    · exfalso; have := congrArg Fin.val h0; simp at this; have := a.2; omega
    · exact Nat.sub_sub_self (by have := a.2; omega)
  have hdel_rev : maxPathEdges (G.deleteVertex (cycRev ⟨0, hLpos⟩).1) ≤ cycleLen G + 3 := by
    rw [h0_rev]; exact hdel_le
  have ha'_pos : 1 ≤ a'.1 := by dsimp [a']; have := a.2; omega
  have hb := branchHeight_add_right_le hG cycRev hdel_rev (a := a') ha'_pos
  rw [ha'_eq] at hb; dsimp [a'] at hb; omega

private lemma maxPathEdges_deleteTwo_middle_le {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (hnot : ⟨0, cycleLen_pos hG⟩ ∉ redColoring2 hG cycIso)
    (hL22 : 22 ≤ cycleLen G) (hb2 : 2 * branchDeg2Count G ≤ cycleLen G - 3)
    (hdel_le : maxPathEdges (G.deleteVertex (cycIso ⟨0, cycleLen_pos hG⟩).1) ≤ cycleLen G + 3)
    {j : Fin (cycleLen G)} (hj1 : 11 ≤ j.1) (hj2 : j.1 ≤ cycleLen G - 11)
    (hj_ne : (cycIso j).1 ≠ (cycIso ⟨0, cycleLen_pos hG⟩).1) :
    maxPathEdges ((G.deleteVertex (cycIso ⟨0, cycleLen_pos hG⟩).1).deleteVertex
      ⟨(cycIso j).1, hj_ne⟩) ≤ cycleLen G - 5 := by
  classical
  let i₀ : Fin (cycleLen G) := ⟨0, cycleLen_pos hG⟩
  let w' := (cycIso i₀).1
  have hw' : w' ∈ cycleSet G := (cycIso i₀).2
  have hk0 : branchDeg2At G w' = 0 := branchDeg2At_zero_eq_zero_of_notMem_red2 hG cycIso hnot
  have hne_sub : Nonempty {u : {z : W // z ≠ w'} // u ≠ ⟨(cycIso j).1, hj_ne⟩} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_unique, Nat.sub_pos_iff_lt]
    have := cycleLen_le_card G; omega
  rw [maxPathEdges_le_iff]
  intro u v P hP
  let P₁ : (G.deleteVertex w').Walk u.1 v.1 := P.map ⟨Subtype.val, fun h ↦ h⟩
  let P_G : G.Walk u.1.1 v.1.1 := P₁.map ⟨Subtype.val, fun h ↦ h⟩
  have hPG_path : P_G.IsPath := (hP.map Subtype.val_injective).map Subtype.val_injective
  have hw'_not : w' ∉ P_G.support := fun hm ↦ by
    rw [Walk.support_map] at hm
    rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.2 hz
  have hwj_not : (cycIso j).1 ∉ P_G.support := fun hm ↦ by
    rw [Walk.support_map, Walk.support_map] at hm
    rcases List.mem_map.mp hm with ⟨z, hz, hz_eq⟩
    rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
    exact y.2 (Subtype.ext hz_eq)
  have hlen_eq : P.length = P_G.length := by
    change P.length = (P₁.map _).length
    rw [Walk.length_map, Walk.length_map]
  rw [hlen_eq]
  rcases unicyclic_path_decomp_avoiding hG cycIso hPG_path hw'_not with
    ⟨i, hi⟩ | ⟨a, b, ha1, hab, u_end, v_end, pa, pb, hpa, hpa_br, hpb, hpb_br, hlen, hcyc⟩
  · by_cases hi0 : i = i₀
    · subst hi0
      cases hcons : P with
      | nil => simp [P_G, P₁, hcons]
      | @cons _ y _ hadj _ =>
        have hu_br : u.1.1 ∈ branchNonRoot G w' :=
          mem_branchNonRoot_iff.mpr ⟨mem_branchSet_iff.mp (hi u.1.1 P_G.start_mem_support), u.1.2⟩
        exact ((adj_and_degree_eq_one_of_branchDeg2At_eq_zero hG hw' hk0 hu_br).2.2
          y.1 hadj).elim
    · have hlen_i := length_le_branchDeg2At_add_two_of_isPath_branchSet hPG_path hi
      have hbi : branchDeg2At G (cycIso i).1 ≤ branchDeg2Count G := by
        rw [← sum_branchDeg2At_eq_branchDeg2Count hG cycIso]
        exact Finset.single_le_sum (f := fun x : Fin (cycleLen G) ↦ branchDeg2At G (cycIso x).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
  · have hj_not_ab : ¬ (a.1 ≤ j.1 ∧ j.1 ≤ b.1) := fun h ↦ hwj_not ((hcyc j).mpr h)
    have hpa_h := length_le_branchHeight_of_isPath hpa hpa_br
    have hpb_h := length_le_branchHeight_of_isPath hpb hpb_br
    have ha_lt := a.2; have hb_lt := b.2
    rcases lt_or_ge b.1 j.1 with hbj | hjb
    · have ha_right := branchHeight_add_right_le hG cycIso hdel_le ha1
      have hb_deg := branchDeg2At_right_bound_of_notMem_red2 hG cycIso hnot (a := b)
        (by omega) (by omega)
      have hpb_deg := branchHeight_le_branchDeg2At_add_one hG (cycIso b).2
      omega
    · have hja : j.1 < a.1 := by omega
      have ha_deg := branchDeg2At_left_bound_of_notMem_red2 hG cycIso hnot (a := a) (by omega)
      have hpa_deg := branchHeight_le_branchDeg2At_add_one hG (cycIso a).2
      have hb_left := branchHeight_add_left_le hG cycIso hdel_le (a := b) (by omega)
      omega

/-- In the tree-vs-unicyclic setting (`k ≥ n / 2 + 2`), the unique cycle of `G` has length at
most `n / 2 + 19.5`, written integrally as `2 * cycleLen G ≤ Fintype.card W + 39`. -/
theorem two_mul_cycleLen_le_card_add_39 {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    2 * cycleLen G ≤ Fintype.card W + 39 := by
  classical
  have hcard : Fintype.card V = Fintype.card W := hcomm.card_vert_eq (by omega)
  by_cases hL22 : cycleLen G < 22
  · have := cycleLen_le_card G; omega
  · have hL_ge22 : 22 ≤ cycleLen G := by omega
    obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
    obtain ⟨cycIso, v', _, hv'S, ⟨e⟩, hnot⟩ := exists_commonCard_notMem_red hT hG φ hScard hk
      hiso (redColoring2 hG) (card_redColoring2_le hG) (zero_notMem_redColoring2_rotate hG)
    let w' := (cycIso ⟨0, cycleLen_pos hG⟩).1
    have hw' : w' ∈ cycleSet G := (cycIso ⟨0, cycleLen_pos hG⟩).2
    have hk0 : branchDeg2At G w' = 0 := branchDeg2At_zero_eq_zero_of_notMem_red2 hG cycIso hnot
    have hdel_le : maxPathEdges (G.deleteVertex w') ≤ cycleLen G + 3 :=
      maxPathEdges_deleteVertex_le_cycleLen_add_three hT hG hk ⟨S, U, φ, hScard, hiso⟩ ⟨e⟩
    have hb2 : 2 * branchDeg2Count G ≤ cycleLen G - 3 := by
      have h1 := four_mul_branchDeg2Count_le hT hG hk ⟨S, U, φ, hScard, hiso⟩
      have h2 := cycleLen_ge_of_isTree_hasCommonCards hT hG ⟨S, U, φ, hScard, hiso⟩
      omega
    let mid : Finset (Fin (cycleLen G)) :=
      Finset.univ.filter fun j : Fin (cycleLen G) ↦ 11 ≤ j.1 ∧ j.1 ≤ cycleLen G - 11
    have hmid_card : mid.card = cycleLen G - 21 := by
      refine (Finset.card_bij (fun j _ ↦ j.1)
        (fun _ hj ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_).trans (by rw [Nat.card_Icc]; omega)
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2⟩, rfl⟩
    have hconn_T : ∀ x₁ y₁ x₂ y₂ : {u : V // u ≠ v'},
        (T.deleteVertex v').Adj x₁ y₁ → (T.deleteVertex v').Adj x₂ y₂ →
        (T.deleteVertex v').Reachable x₁ x₂ := fun _ _ _ _ hx hy ↦
      reachable_of_adj_in_deleteVertex_branchDeg2_zero hG hw' hk0 e hx hy
    let vMap : mid → V := fun j ↦
      have hj_ne : (cycIso j.1).1 ≠ w' := fun h ↦ by
        have hmem := (Finset.mem_filter.mp j.2).2.1
        have := congrArg Fin.val (cycIso.injective (Subtype.ext h)); dsimp at this; omega
      (e.symm ⟨(cycIso j.1).1, hj_ne⟩).1
    have hvMap_inj : Function.Injective vMap := fun j₁ j₂ heq ↦ by
      have hsub : e.symm ⟨(cycIso j₁.1).1, _⟩ = e.symm ⟨(cycIso j₂.1).1, _⟩ := Subtype.ext heq
      have heq_w := congrArg (Subtype.val : {u : W // u ≠ w'} → W) (e.symm.injective hsub)
      exact Subtype.ext (cycIso.injective (Subtype.ext heq_w))
    have hvMap_notS : ∀ j : mid, vMap j ∉ S := fun j hjS ↦ by
      have hj_mem := (Finset.mem_filter.mp j.2).2
      have hj_ne : (cycIso j.1).1 ≠ w' := fun h ↦ by
        have := congrArg Fin.val (cycIso.injective (Subtype.ext h)); dsimp at this; omega
      let wj_del : {u : W // u ≠ w'} := ⟨(cycIso j.1).1, hj_ne⟩
      let vj_del : {u : V // u ≠ v'} := e.symm wj_del
      have hdel_two_T :
          maxPathEdges ((T.deleteVertex v').deleteVertex vj_del) ≤ cycleLen G - 5 := by
        rw [← maxPathEdges_eq_of_iso (e.symm.deleteVertex wj_del)]
        exact maxPathEdges_deleteTwo_middle_le hG cycIso hnot hL_ge22 hb2 hdel_le hj_mem.1
          hj_mem.2 hj_ne
      have lift_twice_le : ∀ {p₁ p₂ : V} (Q : T.Walk p₁ p₂), Q.IsPath → v' ∉ Q.support →
          vj_del.1 ∉ Q.support →
          Q.length ≤ maxPathEdges ((T.deleteVertex v').deleteVertex vj_del) :=
        fun {p₁ p₂} Q hQ hv'_not hvj_not ↦ by
          have hp₁ : p₁ ≠ v' := fun h ↦ hv'_not (h ▸ Q.start_mem_support)
          have hp₂ : p₂ ≠ v' := fun h ↦ hv'_not (h ▸ Q.end_mem_support)
          let Q' := liftWalkDeleteVertex Q hp₁ hp₂ hv'_not
          have hQ' : Q'.IsPath := liftWalkDeleteVertex_isPath hQ hp₁ hp₂ hv'_not
          have hvj_not' : vj_del ∉ Q'.support := fun hm ↦ by
            have hval := List.mem_map_of_mem (f := Subtype.val) hm
            rw [liftWalkDeleteVertex_support_map] at hval; exact hvj_not hval
          have h1 : ⟨p₁, hp₁⟩ ≠ vj_del := fun h ↦ hvj_not' (h ▸ Q'.start_mem_support)
          have h2 : ⟨p₂, hp₂⟩ ≠ vj_del := fun h ↦ hvj_not' (h ▸ Q'.end_mem_support)
          have hlen := length_le_maxPathEdges_of_isPath
            (liftWalkDeleteVertex_isPath hQ' h1 h2 hvj_not')
          rwa [liftWalkDeleteVertex_length, liftWalkDeleteVertex_length] at hlen
      have hT_vj_le : maxPathEdges (T.deleteVertex vj_del.1) ≤ cycleLen G - 3 := by
        have hne_V : Nonempty {u : V // u ≠ vj_del.1} := ⟨⟨v', vj_del.2.symm⟩⟩
        rw [maxPathEdges_le_iff]
        intro a b P hP
        let P_T : T.Walk a.1 b.1 := P.map ⟨Subtype.val, fun h ↦ h⟩
        have hPT_path : P_T.IsPath := hP.map Subtype.val_injective
        have hvj_not_PT : vj_del.1 ∉ P_T.support := fun hm ↦ by
          rw [Walk.support_map] at hm; rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.2 hz
        rw [show P.length = P_T.length from (Walk.length_map _ P).symm]
        by_cases hv'm : v' ∈ P_T.support
        · rcases walk_avoid_split_at_vertex hT.isAcyclic v' hconn_T hPT_path hv'm with
            hle1 | ⟨p₁, p₂, Q, hQ, hv'_not, hQ_sub, hlen⟩
          · omega
          · have hQ2 := lift_twice_le Q hQ hv'_not (fun h ↦ hvj_not_PT (hQ_sub _ h))
            omega
        · have hP2 := lift_twice_le P_T hPT_path hv'm hvj_not_PT
          omega
      obtain ⟨e_j⟩ := hiso ⟨vMap j, hjS⟩
      have hG_ge := cycleLen_sub_two_le_maxPathEdges_deleteVertex hG (φ ⟨vMap j, hjS⟩).1
      rw [← maxPathEdges_eq_of_iso e_j] at hG_ge
      change maxPathEdges (T.deleteVertex vj_del.1) ≥ cycleLen G - 2 at hG_ge
      omega
    have hnon_S : mid.card ≤ (Finset.univ \ S).card := by
      have hsub : Finset.univ.image vMap ⊆ Finset.univ \ S := fun v hv ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvMap_notS j⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hvMap_inj, Finset.card_univ, Fintype.card_coe] at hle
    have hdiff_card : (Finset.univ \ S).card = Fintype.card V - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega

/-- At most `18` vertices of `cycleSet G` fail to correspond to a common card of `T` and `G`. -/
theorem card_cycleSet_sdiff_commonCards_le_18 {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {S : Finset V} {U : Finset W} (φ : S ≃ U)
    {k : ℕ} (hScard : S.card = k) (hk : Fintype.card V / 2 + 2 ≤ k)
    (hiso : ∀ v : S, Nonempty (T.deleteVertex v.1 ≃g G.deleteVertex (φ v).1)) :
    (cycleSet G \ (U : Set W)).ncard ≤ 18 := by
  have hcard : Fintype.card V = Fintype.card W :=
    HasCommonCards.card_vert_eq (by omega) ⟨S, U, φ, hScard, hiso⟩
  have hL_le := two_mul_cycleLen_le_card_add_39 hT hG hk ⟨S, U, φ, hScard, hiso⟩
  obtain ⟨hU_sub, hU_card⟩ := commonCard_subset_cycleSet hT.isAcyclic hG φ hScard hiso
  have hnc_diff := Set.ncard_sdiff hU_sub
  rw [← cycleLen_def, Set.ncard_coe_finset, hU_card] at hnc_diff
  omega

/-- Arithmetic form of `card_cycleSet_sdiff_commonCards_le_18`: `cycleLen G - k ≤ 18`. -/
theorem cycleLen_sub_le_18_of_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) :
    cycleLen G - k ≤ 18 := by
  have hcard : Fintype.card V = Fintype.card W := hcomm.card_vert_eq (by omega)
  have hL_le := two_mul_cycleLen_le_card_add_39 hT hG hk hcomm
  omega

/-! ### 5. Branch Height Bound (`≤ 14`), Card Largest Component, and Small-Component Paths -/

/-- Every branch attached to `cycleSet G` has edge height at most `14` (vertex height `15`). -/
theorem branchHeight_le_14 {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {w : W} (hw : w ∈ cycleSet G) :
    branchHeight G w ≤ 14 := by
  classical
  by_contra! hgt
  have hL := three_le_cycleLen_of_isUnicyclic hG
  have hLpos := cycleLen_pos hG
  have := neZero_cycleLen hG
  obtain ⟨cycIso, h0⟩ := exists_cycleGraph_iso_induce_cycleSet_at hG hw
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  let checkNotU : ∀ (c : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)),
      (c ⟨0, hLpos⟩).1 = w →
      ∀ (d : ℕ) (hd1 : 1 ≤ d), d ≤ 10 → (hdL : d < cycleLen G) →
        (c ⟨cycleLen G - d, by omega⟩).1 ∉ U := fun c hc0 d hd1 hd10 hdL hmem ↦ by
    let w' := (c ⟨cycleLen G - d, by omega⟩).1
    let v := φ.symm ⟨w', hmem⟩
    have hv_iso := hiso v
    have hw'_eq : (φ v).1 = w' := congrArg Subtype.val (φ.apply_symm_apply ⟨w', hmem⟩)
    rw [hw'_eq] at hv_iso
    have hbh_bnd := branchHeight_add_le_maxPathEdges_deleteVertex hG c
      (a := ⟨0, hLpos⟩) (j := ⟨cycleLen G - d, by omega⟩) (d := cycleLen G - 1 - d)
      (by dsimp; omega) (Or.inr (by dsimp; omega))
    have hT_bnd := maxPathEdges_deleteVertex_le_cycleLen_add_three hT hG hk ⟨S, U, φ, hScard, hiso⟩
      hv_iso
    rw [hc0] at hbh_bnd
    dsimp only [w'] at hT_bnd
    omega
  have hnotU_left : ∀ (d : ℕ) (hd1 : 1 ≤ d), d ≤ 10 → (hdL : d < cycleLen G) →
      (cycIso ⟨cycleLen G - d, by omega⟩).1 ∉ U := checkNotU cycIso h0
  have hnotU_right : ∀ (d : ℕ) (hd1 : 1 ≤ d), d ≤ 10 → (hdL : d < cycleLen G) →
      (cycIso ⟨d, hdL⟩).1 ∉ U := fun d hd1 hd10 hdL ↦ by
    let cycRev := flipCycleIso hG cycIso
    have h0_rev : (cycRev ⟨0, hLpos⟩).1 = w := by
      rw [flipCycleIso_apply]
      change (cycIso (-(0 : Fin (cycleLen G)))).1 = w; rw [neg_zero]; exact h0
    have hrev_eq : (cycRev ⟨cycleLen G - d, by omega⟩).1 = (cycIso ⟨d, hdL⟩).1 := by
      rw [flipCycleIso_apply]
      congr 2; ext; rw [Fin.val_neg]; dsimp
      split_ifs with h0'
      · exfalso; have := congrArg Fin.val h0'; simp at this; omega
      · exact Nat.sub_sub_self (by omega)
    rw [← hrev_eq]
    exact checkNotU cycRev h0_rev d hd1 hd10 hdL
  obtain ⟨hU_sub, hU_card⟩ := commonCard_subset_cycleSet hT.isAcyclic hG φ hScard hiso
  by_cases hL21 : cycleLen G ≤ 20
  · let U_fin := Finset.univ.filter fun i : Fin (cycleLen G) ↦ (cycIso i).1 ∈ U
    have hU_fin_card : U_fin.card = k := (card_filter_cycIso_eq cycIso hU_sub).trans hU_card
    have hU_sub0 : U_fin ⊆ {⟨0, hLpos⟩} := fun i hi ↦ by
      rw [Finset.mem_singleton]
      by_contra hi0
      have hi1 : 1 ≤ i.1 := by by_contra! hlt; exact hi0 (Fin.ext (by dsimp; omega))
      have hiU : (cycIso i).1 ∈ U := (Finset.mem_filter.mp hi).2
      by_cases h10 : i.1 ≤ 10
      · exact hnotU_right i.1 hi1 h10 i.2 (by convert hiU)
      · let d := cycleLen G - i.1
        have hieq : i = ⟨cycleLen G - d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        exact hnotU_left d (by omega) (by omega) (by omega) (hieq ▸ hiU)
    have hle1 : U_fin.card ≤ 1 := (Finset.card_le_card hU_sub0).trans (Finset.card_singleton _).le
    omega
  · have hL_ge21 : 21 ≤ cycleLen G := by omega
    let R₁ := (Finset.Icc 1 10).image (fun d : ℕ ↦ finMod _ hLpos d)
    let R₂ := (Finset.Icc 1 10).image (fun d : ℕ ↦ finMod _ hLpos (cycleLen G - d))
    have hdisj : Disjoint R₁ R₂ := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hi1
      obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hi2
      rw [Finset.mem_Icc] at hd₁ hd₂
      have hv := congrArg Fin.val heq
      simp only [finMod_val, Nat.mod_eq_of_lt (by omega : d₁ < cycleLen G),
        Nat.mod_eq_of_lt (by omega : cycleLen G - d₂ < cycleLen G)] at hv
      omega
    have hR_card : (R₁ ∪ R₂).card = 20 := by
      have hinj1 : Set.InjOn (fun d : ℕ ↦ finMod _ hLpos d) (Finset.Icc 1 10 : Set ℕ) :=
        fun d₁ hd₁ d₂ hd₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
          have hv := congrArg Fin.val h
          simpa [finMod_val, Nat.mod_eq_of_lt (by omega : d₁ < cycleLen G),
            Nat.mod_eq_of_lt (by omega : d₂ < cycleLen G)] using hv
      have hinj2 : Set.InjOn (fun d : ℕ ↦ finMod _ hLpos (cycleLen G - d))
          (Finset.Icc 1 10 : Set ℕ) := fun d₁ hd₁ d₂ hd₂ h ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
        have hv := congrArg Fin.val h
        simp only [finMod_val, Nat.mod_eq_of_lt (by omega : cycleLen G - d₁ < cycleLen G),
          Nat.mod_eq_of_lt (by omega : cycleLen G - d₂ < cycleLen G)] at hv
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
        Finset.card_image_of_injOn hinj2, Nat.card_Icc]
    have hsub : ((R₁ ∪ R₂).image (fun i ↦ (cycIso i).1) : Set W) ⊆ cycleSet G \ (U : Set W) := by
      rintro u hu
      rw [Finset.mem_coe, Finset.mem_image] at hu
      obtain ⟨i, hi, rfl⟩ := hu
      refine ⟨(cycIso i).2, ?_⟩
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi1
        rw [Finset.mem_Icc] at hd
        have heq : finMod _ hLpos d = ⟨d, by omega⟩ := by
          ext; simp [finMod_val, Nat.mod_eq_of_lt (by omega : d < cycleLen G)]
        rw [heq]; exact hnotU_right d hd.1 hd.2 (by omega)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi2
        rw [Finset.mem_Icc] at hd
        have heq : finMod _ hLpos (cycleLen G - d) = ⟨cycleLen G - d, by omega⟩ := by
          ext; simp [finMod_val, Nat.mod_eq_of_lt (by omega : cycleLen G - d < cycleLen G)]
        rw [heq]; exact hnotU_left d hd.1 hd.2 (by omega)
    have h20 : 20 ≤ (cycleSet G \ (U : Set W)).ncard := by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦
        cycIso.injective (Subtype.ext h)), hR_card] at hle
      exact hle
    have h18 := card_cycleSet_sdiff_commonCards_le_18 hT hG φ hScard hk hiso
    omega

/-- The canonical large connected component `{z | cycRoot G z.1 ≠ w}` of `G.deleteVertex w` when
`w ∈ cycleSet G` in a unicyclic graph `G`. -/
noncomputable def cycRootNeComp {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    (G.deleteVertex w).ConnectedComponent :=
  let hT := isTree_induce_cycRoot_ne hG hw
  have _ : Nonempty {z : W | cycRoot G z ≠ w} := hT.nonempty
  let z₀ := Classical.arbitrary {z : W | cycRoot G z ≠ w}
  have hz₀ : z₀.1 ≠ w := fun h ↦ z₀.2 (by rw [h, cycRoot_of_mem_cycleSet hG hw])
  (G.deleteVertex w).connectedComponentMk ⟨z₀.1, hz₀⟩

/-- Characterization of vertex membership in `cycRootNeComp hG hw`. -/
theorem mem_supp_cycRootNeComp_iff {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    {z : {u : W // u ≠ w}} :
    z ∈ (cycRootNeComp hG hw).supp ↔ cycRoot G z.1 ≠ w := by
  classical
  let hT := isTree_induce_cycRoot_ne hG hw
  have _ : Nonempty {x : W | cycRoot G x ≠ w} := hT.nonempty
  let z₀ := Classical.arbitrary {x : W | cycRoot G x ≠ w}
  have hz₀ : z₀.1 ≠ w := fun h ↦ z₀.2 (by rw [h, cycRoot_of_mem_cycleSet hG hw])
  dsimp only [cycRootNeComp]
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  constructor
  · rintro ⟨p⟩
    let p_G : G.Walk z.1 z₀.1 := p.map ⟨Subtype.val, fun h ↦ h⟩
    have hw_not : w ∉ p_G.support := fun hm ↦ by
      rw [Walk.support_map] at hm; rcases List.mem_map.mp hm with ⟨x, _, hx⟩; exact x.2 hx
    exact fun h ↦ z₀.2 ((cycRoot_eq_iff_of_walk_avoid hG p_G hw_not).mp h)
  · intro hz_ne
    obtain ⟨q⟩ := hT.connected.preconnected ⟨z.1, hz_ne⟩ z₀
    have hq_not : w ∉ (q.map ⟨Subtype.val, fun h ↦ h⟩).support := fun hm ↦ by
      rw [Walk.support_map] at hm; rcases List.mem_map.mp hm with ⟨x, _, hxw⟩
      change x.1 = w at hxw
      exact x.2 (by rw [hxw, cycRoot_of_mem_cycleSet hG hw])
    exact (liftWalkDeleteVertex (q.map ⟨Subtype.val, fun h ↦ h⟩) z.2 hz₀ hq_not).reachable

/-- Simp-normal characterization of `connectedComponentMk z = cycRootNeComp hG hw`. -/
@[simp]
theorem connectedComponentMk_eq_cycRootNeComp_iff {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    {z : {u : W // u ≠ w}} :
    (G.deleteVertex w).connectedComponentMk z = cycRootNeComp hG hw ↔ cycRoot G z.1 ≠ w := by
  rw [← ConnectedComponent.mem_supp_iff]
  exact mem_supp_cycRootNeComp_iff hG hw

/-- The large component `cycRootNeComp hG hw` and `branchNonRoot G w` partition the vertices of
`G.deleteVertex w`. -/
theorem ncard_cycRootNeComp_add_ncard_branchNonRoot {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    (cycRootNeComp hG hw).supp.ncard + (branchNonRoot G w).ncard = Fintype.card W - 1 := by
  classical
  let A := Finset.univ.filter fun z : {u : W // u ≠ w} ↦ cycRoot G z.1 ≠ w
  let B := Finset.univ.filter fun z : {u : W // u ≠ w} ↦ cycRoot G z.1 = w
  have hA : A.card = (cycRootNeComp hG hw).supp.ncard := by
    rw [← Set.ncard_coe_finset A]; congr 1; ext z
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A]
    exact (mem_supp_cycRootNeComp_iff hG hw).symm
  have hB : B.card = (branchNonRoot G w).ncard := by
    have hB_eq : (B.map ⟨Subtype.val, Subtype.val_injective⟩ : Set W) = branchNonRoot G w := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right,
        mem_branchNonRoot_iff, B]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := B),
      ← Set.ncard_coe_finset, hB_eq]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    exact (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
  have hunion : A ∪ B = Finset.univ := by ext z; simp [A, B, em']
  rw [← hA, ← hB, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Fintype.card_subtype_compl]
  simp

/-- The large component `cycRootNeComp hG hw` contains all `cycleLen G - 1` cycle vertices other
than `w`. -/
theorem cycleLen_sub_one_le_ncard_cycRootNeComp {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    cycleLen G - 1 ≤ (cycRootNeComp hG hw).supp.ncard := by
  classical
  let C' := Finset.univ.filter fun u : W ↦ u ∈ cycleSet G ∧ u ≠ w
  have hC'_card : C'.card = cycleLen G - 1 := by
    have hC_eq : insert w C' = Finset.univ.filter fun u : W ↦ u ∈ cycleSet G := by
      ext u; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, C']
      exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ hw) And.left,
        fun h ↦ by by_cases huw : u = w <;> [exact Or.inl huw; exact Or.inr ⟨h, huw⟩]⟩
    have hw_not : w ∉ C' := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
    have hC_card : (Finset.univ.filter fun u : W ↦ u ∈ cycleSet G).card = cycleLen G := by
      rw [cycleLen_def, ← Set.ncard_coe_finset]; congr 1; ext u; simp
    have := congrArg Finset.card hC_eq
    rw [Finset.card_insert_of_notMem hw_not, hC_card] at this; omega
  have hsub : C' ⊆ (cycRootNeComp hG hw).supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun u hu ↦ by
      obtain ⟨huc, huw⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_map.mpr ⟨⟨u, huw⟩, Set.mem_toFinset.mpr ?_, rfl⟩
      rw [mem_supp_cycRootNeComp_iff, cycRoot_of_mem_cycleSet hG huc]; exact huw
  have hle := (Finset.card_le_card hsub).trans (Finset.card_map _).le
  rw [hC'_card, ← Set.ncard_coe_finset] at hle
  simpa using hle

/-- The non-root branch at `w ∈ cycleSet G` has at most `Fintype.card W - cycleLen G` vertices. -/
theorem ncard_branchNonRoot_le_card_sub_cycleLen {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G) :
    (branchNonRoot G w).ncard ≤ Fintype.card W - cycleLen G := by
  have h1 := ncard_cycRootNeComp_add_ncard_branchNonRoot hG hw
  have h2 := cycleLen_sub_one_le_ncard_cycRootNeComp hG hw
  have h3 := three_le_cycleLen_of_isUnicyclic hG
  have h4 := cycleLen_le_card G
  omega

/-- When `Fintype.card W + 1 < 2 * cycleLen G`, every component of `G.deleteVertex w` other than
`cycRootNeComp hG hw` is strictly smaller than `cycRootNeComp hG hw`. -/
theorem ncard_lt_cycRootNeComp_of_ne {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    (hbig : Fintype.card W + 1 < 2 * cycleLen G)
    {c : (G.deleteVertex w).ConnectedComponent} (hc : c ≠ cycRootNeComp hG hw) :
    c.supp.ncard < (cycRootNeComp hG hw).supp.ncard := by
  have hsub : (Subtype.val '' c.supp) ⊆ branchNonRoot G w := by
    rintro u ⟨z, hz, rfl⟩
    refine mem_branchNonRoot_iff.mpr ⟨?_, z.2⟩
    by_contra hne
    have hz_in : z ∈ (cycRootNeComp hG hw).supp := (mem_supp_cycRootNeComp_iff hG hw).mpr hne
    rw [ConnectedComponent.mem_supp_iff] at hz hz_in
    exact hc (hz.symm.trans hz_in)
  have hle1 : c.supp.ncard ≤ (branchNonRoot G w).ncard := by
    rw [← Set.ncard_image_of_injective c.supp Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 := ncard_branchNonRoot_le_card_sub_cycleLen hG hw
  have hle3 := cycleLen_sub_one_le_ncard_cycRootNeComp hG hw
  have hL3 := three_le_cycleLen_of_isUnicyclic hG
  have hcard := cycleLen_le_card G
  omega

/-- When `Fintype.card W + 1 < 2 * cycleLen G`, `maxCompSize (G.deleteVertex w)` equals the
cardinality of `cycRootNeComp hG hw`. -/
theorem maxCompSize_deleteVertex_eq_ncard_cycRootNeComp {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    (hbig : Fintype.card W + 1 < 2 * cycleLen G) :
    maxCompSize (G.deleteVertex w) = (cycRootNeComp hG hw).supp.ncard := by
  classical
  have hL := three_le_cycleLen_of_isUnicyclic hG
  have hcard := cycleLen_le_card G
  have : Nonempty {u : W // u ≠ w} := by
    apply Fintype.card_pos_iff.mp; rw [Fintype.card_subtype_compl]; simp; omega
  obtain ⟨c, hc⟩ := exists_comp_ncard_eq_maxCompSize (G.deleteVertex w)
  have h1 := ncard_le_maxCompSize (cycRootNeComp hG hw)
  by_cases hceq : c = cycRootNeComp hG hw
  · rw [← hc, hceq]
  · have hlt := ncard_lt_cycRootNeComp_of_ne hG hw hbig hceq; omega

/-- Formula for `maxCompSize (G.deleteVertex w)` in terms of the branch size
`(branchNonRoot G w).ncard`. -/
theorem maxCompSize_deleteVertex_eq_card_sub_ncard_branchNonRoot {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    (hbig : Fintype.card W + 1 < 2 * cycleLen G) :
    maxCompSize (G.deleteVertex w) = Fintype.card W - 1 - (branchNonRoot G w).ncard := by
  rw [maxCompSize_deleteVertex_eq_ncard_cycRootNeComp hG hw hbig]
  have := ncard_cycRootNeComp_add_ncard_branchNonRoot hG hw
  omega

/-- Characterization of the unique maximum-size component of `G.deleteVertex w`. -/
theorem component_eq_cycRootNeComp_iff_ncard_eq_maxCompSize {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    (hbig : Fintype.card W + 1 < 2 * cycleLen G)
    (c : (G.deleteVertex w).ConnectedComponent) :
    c.supp.ncard = maxCompSize (G.deleteVertex w) ↔ c = cycRootNeComp hG hw := by
  rw [maxCompSize_deleteVertex_eq_ncard_cycRootNeComp hG hw hbig]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hlt := ncard_lt_cycRootNeComp_of_ne hG hw hbig hne
  omega

/-- Every simple path contained entirely inside `branchNonRoot G w` has edge length at most `26`. -/
theorem length_le_26_of_isPath_branchNonRoot {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {w x y : W} (hw : w ∈ cycleSet G)
    {p : G.Walk x y} (hp : p.IsPath) (hbr : ∀ z ∈ p.support, z ∈ branchNonRoot G w) :
    p.length ≤ 26 := by
  have h1 := length_le_two_mul_branchHeight_sub_one_of_isPath_branchNonRoot hG hw hp hbr
  have h2 := branchHeight_le_14 hT hG hk hcomm hw
  omega

/-- Every simple path contained entirely inside `branchNonRoot G w` has vertex length at most `27`.
-/
theorem support_length_le_27_of_isPath_branchNonRoot {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {w x y : W} (hw : w ∈ cycleSet G)
    {p : G.Walk x y} (hp : p.IsPath) (hbr : ∀ z ∈ p.support, z ∈ branchNonRoot G w) :
    p.support.length ≤ 27 := by
  rw [Walk.length_support]
  exact Nat.add_le_add_right (length_le_26_of_isPath_branchNonRoot hT hG hk hcomm hw hp hbr) 1

/-- Every simple path in `G.deleteVertex w` disjoint from the large component `cycRootNeComp hG hw`
has edge length at most `26`. -/
theorem path_outside_cycRootNeComp_le_26 {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {w : W} (hw : w ∈ cycleSet G)
    {x y : {u : W // u ≠ w}} {p : (G.deleteVertex w).Walk x y} (hp : p.IsPath)
    (hout : ∀ z ∈ p.support, z ∉ (cycRootNeComp hG hw).supp) :
    p.length ≤ 26 := by
  let p_G : G.Walk x.1 y.1 := p.map ⟨Subtype.val, fun h ↦ h⟩
  have hpG : p_G.IsPath := hp.map Subtype.val_injective
  have hbr : ∀ u ∈ p_G.support, u ∈ branchNonRoot G w := fun u hu ↦ by
    rw [Walk.support_map] at hu
    rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
    refine mem_branchNonRoot_iff.mpr ⟨?_, z.2⟩
    by_contra hne
    exact hout z hz ((mem_supp_cycRootNeComp_iff hG hw).mpr hne)
  have hle := length_le_26_of_isPath_branchNonRoot hT hG hk hcomm hw hpG hbr
  simpa [p_G] using hle

/-- Every simple path in `G.deleteVertex w` outside the unique largest component has vertex length
at most `27` (and edge length at most `26`). -/
theorem path_outside_largest_comp_le_27 {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {w : W} (hw : w ∈ cycleSet G)
    {x y : {u : W // u ≠ w}} {p : (G.deleteVertex w).Walk x y} (hp : p.IsPath)
    (hout : ∀ z ∈ p.support,
      ((G.deleteVertex w).connectedComponentMk z).supp.ncard < maxCompSize (G.deleteVertex w)) :
    p.support.length ≤ 27 := by
  have hcard : Fintype.card V = Fintype.card W := hcomm.card_vert_eq (by omega)
  have hL : Fintype.card W / 2 + 2 ≤ cycleLen G := by
    have := cycleLen_ge_of_isTree_hasCommonCards hT hG hcomm; omega
  have hbig : Fintype.card W + 1 < 2 * cycleLen G := by omega
  have hout' : ∀ z ∈ p.support, z ∉ (cycRootNeComp hG hw).supp := fun z hz hmem ↦ by
    have hlt := hout z hz
    rw [maxCompSize_deleteVertex_eq_ncard_cycRootNeComp hG hw hbig] at hlt
    have hceq : (G.deleteVertex w).connectedComponentMk z = cycRootNeComp hG hw :=
      (ConnectedComponent.mem_supp_iff _ _).mp hmem
    rw [hceq] at hlt; exact lt_irrefl _ hlt
  rw [Walk.length_support]
  exact Nat.add_le_add_right (path_outside_cycRootNeComp_le_26 hT hG hk hcomm hw hp hout') 1

/-- Card-isomorphism form of `path_outside_largest_comp_le_27`: on any graph `H` isomorphic to
`G.deleteVertex w` (such as a common card `T.deleteVertex v`), every simple path outside the
largest component has vertex length at most `27`. -/
theorem path_outside_largest_comp_le_27_of_iso {V W X : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj] {H : SimpleGraph X}
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {w : W} (hw : w ∈ cycleSet G)
    (hiso : Nonempty (H ≃g G.deleteVertex w))
    {x y : X} {p : H.Walk x y} (hp : p.IsPath)
    (hout : ∀ z ∈ p.support, (H.connectedComponentMk z).supp.ncard < maxCompSize H) :
    p.support.length ≤ 27 := by
  obtain ⟨e⟩ := hiso
  let p' := p.map e.toHom
  have hp' : p'.IsPath := hp.map e.injective
  have hout' : ∀ z' ∈ p'.support,
      ((G.deleteVertex w).connectedComponentMk z').supp.ncard < maxCompSize (G.deleteVertex w) :=
    fun z' hz' ↦ by
      rw [Walk.support_map] at hz'
      rcases List.mem_map.mp hz' with ⟨z, hz, rfl⟩
      have hlt := hout z hz
      rw [maxCompSize_eq_of_iso e] at hlt
      have hcomp_eq : (G.deleteVertex w).connectedComponentMk (e z) =
          e.connectedComponentEquiv (H.connectedComponentMk z) := rfl
      have hcard_eq : (e.connectedComponentEquiv (H.connectedComponentMk z)).supp.ncard =
          (H.connectedComponentMk z).supp.ncard := by
        rw [ConnectedComponent.ncard_supp, ConnectedComponent.ncard_supp]
        have hc := Nat.card_congr ((H.connectedComponentMk z).isoEquivSupp e)
        simpa [Nat.card_coe_set_eq] using hc.symm
      change ((G.deleteVertex w).connectedComponentMk (e z)).supp.ncard <
        maxCompSize (G.deleteVertex w)
      rwa [hcomp_eq, hcard_eq]
  have hle := path_outside_largest_comp_le_27 hT hG hk hcomm hw hp' hout'
  simpa [p'] using hle

end Papers.arxiv_2311_16665
