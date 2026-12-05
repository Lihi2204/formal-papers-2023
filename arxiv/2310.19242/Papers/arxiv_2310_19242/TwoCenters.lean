module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.Decompositions

/-!
# Two-Center Monochromatic Spanning Stars

This module formalizes Section 3.5 of Asthana and Goyal
(`arXiv:2310.19242v1`, *"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*).

When every monochromatic spanning star is centered at one of two vertices `u, w`, a cyclic
diagonal pairing between the `n - 1` colors and the `n - 1` vertex slots `V(G) \ {u}` decomposes
`(G, c)` into `n - 1` pairwise edge-disjoint rainbow double-star spanning trees, establishing
`TreesToTrees G c`.

## Main declarations

* `Papers.arxiv_2310_19242.treesToTrees_of_centers_in_pair`,
  `Papers.arxiv_2310_19242.treesToTrees_of_two_centers`,
  `Papers.arxiv_2310_19242.IsMonoSpanningStarColoring.treesToTrees_of_two_centers`: rainbow
  spanning tree decomposition whenever all `V(G).ncard - 1` monochromatic spanning stars are
  centered at one of two vertices `u, w` (covering both `u = w` and `u ≠ w`).

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v1` (`main.tex`):

* Section 3.5 (`\label{thm:samecenter}`, lines 1281–1295 and 1825–2126):
  `treesToTrees_of_centers_in_pair`, `treesToTrees_of_two_centers`,
  `IsMonoSpanningStarColoring.treesToTrees_of_two_centers`.

## Formalization Notes

None.
-/

public section

open Set Function Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### Cyclic Double-Star Construction for Two Centers -/

section TwoCentersTheorem

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι}

private lemma exists_mem_vertexSet_ne [Finite V(G)] (hV : 2 ≤ V(G).ncard) (x : α) :
    ∃ y ∈ V(G), y ≠ x := by
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard_iff_nontrivial (s := V(G))).mp (by omega)
  by_cases hax : a = x
  · exact ⟨b, hb, fun hbx ↦ hab (hax.trans hbx.symm)⟩
  · exact ⟨a, ha, hax⟩

private lemma treesToTrees_of_card_zero [Fintype ι] (hm : Fintype.card ι = 0) :
    TreesToTrees G c := by
  have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
  have hE : E(G) = ∅ := eq_empty_of_forall_notMem fun e _ ↦ hempty.false (c e)
  refine (treesToTrees_def G c).mpr ⟨∅, (isRainbowSpanningTreeDecomp_def G c ∅).mpr ?_⟩
  refine ⟨?_, ?_, pairwise_empty _, ?_⟩
  · rw [encard_empty, hm, Nat.cast_zero]
  · exact fun _ hT ↦ False.elim (notMem_empty _ hT)
  · rw [biUnion_empty, hE]

private lemma treesToTrees_of_distinct_centers [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (hm : 0 < Fintype.card ι)
    {u w : α} (hu : u ∈ V(G)) (hw : w ∈ V(G)) (huw : u ≠ w)
    (hstar : ∀ k : ι,
      IsSpanningStarAt (colorClass G c k) G u ∨ IsSpanningStarAt (colorClass G c k) G w) :
    TreesToTrees G c := by
  classical
  let m : ℕ := Fintype.card ι
  have hm_nz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let eCol : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let Slot : Type u := {v : α // v ∈ V(G) \ {u}}
  have hfin_sub : (V(G) \ {u}).Finite := (Set.toFinite V(G)).sdiff
  have _ : Fintype Slot := hfin_sub.fintype
  have hslot_card : Fintype.card Slot = m := by
    dsimp only [Slot]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hu]
    exact hcard.symm
  let eSlot : Fin m ≃ Slot := (Fintype.equivFinOfCardEq hslot_card).symm
  let center : ι → α := fun k ↦ if IsSpanningStarAt (colorClass G c k) G u then u else w
  have hcenter_star : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k) := fun k ↦ by
    by_cases hk : IsSpanningStarAt (colorClass G c k) G u
    · simp [center, hk]
    · simpa [center, hk] using (hstar k).resolve_left hk
  have hcenter_mem : ∀ k : ι, center k = u ∨ center k = w := fun k ↦ by
    by_cases hk : IsSpanningStarAt (colorClass G c k) G u <;> simp [center, hk]
  let target : ι → Slot → α := fun k v ↦ if v.1 = center k then u else v.1
  have htarget_mem : ∀ k v, target k v ∈ V(G) := fun k v ↦ by
    dsimp only [target]
    split_ifs
    · exact hu
    · exact v.2.1
  have htarget_ne : ∀ k v, target k v ≠ center k := fun k v ↦ by
    dsimp only [target]
    split_ifs with hv
    · intro huc
      exact v.2.2 (hv.trans huc.symm)
    · exact hv
  have htarget_inj : ∀ k, Function.Injective (target k) := fun k v₁ v₂ hEq ↦ by
    dsimp only [target] at hEq
    split_ifs at hEq with h₁ h₂
    · exact Subtype.ext (h₁.trans h₂.symm)
    · exact False.elim (v₂.2.2 hEq.symm)
    · exact False.elim (v₁.2.2 hEq)
    · exact Subtype.ext hEq
  let edgeOf : ι → Slot → β := fun k v ↦
    Classical.choose ((hcenter_star k).existsUnique_isLink (htarget_mem k v) (htarget_ne k v))
  have hedgeOf_spec : ∀ k v,
      (colorClass G c k).IsLink (edgeOf k v) (center k) (target k v) := fun k v ↦
    (Classical.choose_spec
      ((hcenter_star k).existsUnique_isLink (htarget_mem k v) (htarget_ne k v))).1
  have hedgeOf_G : ∀ k v, G.IsLink (edgeOf k v) (center k) (target k v) := fun k v ↦
    (colorClass_isLink_iff.mp (hedgeOf_spec k v)).1
  have hedgeOf_color : ∀ k v, c (edgeOf k v) = k := fun k v ↦
    (colorClass_isLink_iff.mp (hedgeOf_spec k v)).2
  have hedgeOf_mem : ∀ k v, edgeOf k v ∈ E(G) := fun k v ↦ (hedgeOf_G k v).edge_mem
  have hedgeOf_inj : ∀ {k₁ k₂ v₁ v₂}, edgeOf k₁ v₁ = edgeOf k₂ v₂ → k₁ = k₂ ∧ v₁ = v₂ := by
    intro k₁ k₂ v₁ v₂ hEq
    have hk : k₁ = k₂ := by
      rw [← hedgeOf_color k₁ v₁, hEq, hedgeOf_color k₂ v₂]
    subst hk
    have hlink₁ := hedgeOf_spec k₁ v₁
    have hlink₂ := hEq ▸ hedgeOf_spec k₁ v₂
    exact ⟨rfl, htarget_inj k₁ (hlink₁.right_unique hlink₂)⟩
  let edgeSetAt : Fin m → Set β := fun t ↦
    Set.range fun j : Fin m ↦ edgeOf (eCol (t + j)) (eSlot j)
  have hedgeSetAt_sub : ∀ t, edgeSetAt t ⊆ E(G) := by
    rintro t _ ⟨j, rfl⟩; exact hedgeOf_mem _ _
  let T : ι → Graph α β := fun i ↦ G.restrict (edgeSetAt (eCol.symm i))
  have hT_edgeSet : ∀ i, E(T i) = edgeSetAt (eCol.symm i) := fun i ↦ by
    dsimp only [T]
    rw [edgeSet_restrict, inter_eq_right.mpr (hedgeSetAt_sub _)]
  have hT_inj_j : ∀ t : Fin m,
      Function.Injective (fun j : Fin m ↦ edgeOf (eCol (t + j)) (eSlot j)) := by
    intro t j₁ j₂ hEq
    have hc : eCol (t + j₁) = eCol (t + j₂) := (hedgeOf_inj hEq).1
    exact add_left_cancel (eCol.injective hc)
  have hT_rainbow : ∀ i : ι, (T i).IsRainbow c := fun i ↦ by
    dsimp only [T]
    rw [isRainbow_restrict_of_subset (hedgeSetAt_sub _)]
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hceq
    rw [hedgeOf_color, hedgeOf_color] at hceq
    have hj : j₁ = j₂ := add_left_cancel (eCol.injective hceq)
    subst hj; rfl
  have hT_conn : ∀ i : ι, (T i).Connected := fun i ↦ by
    let t := eCol.symm i
    let j₀ : Fin m := eSlot.symm ⟨w, hw, huw.symm⟩
    let e₀ : β := edgeOf (eCol (t + j₀)) (eSlot j₀)
    have he₀_mem : e₀ ∈ edgeSetAt t := ⟨j₀, rfl⟩
    have he₀_link : (T i).IsLink e₀ u w := by
      have hG0 := hedgeOf_G (eCol (t + j₀)) (eSlot j₀)
      have hslot0 : (eSlot j₀).1 = w := congrArg Subtype.val (eSlot.apply_symm_apply _)
      rcases hcenter_mem (eCol (t + j₀)) with hc_u | hc_w
      · have htgt : target (eCol (t + j₀)) (eSlot j₀) = w := by
          dsimp only [target]
          split_ifs with hcond
          · exact absurd (hslot0.symm.trans (hcond.trans hc_u)) huw.symm
          · exact hslot0
        rw [hc_u, htgt] at hG0
        exact ⟨he₀_mem, hG0⟩
      · have htgt : target (eCol (t + j₀)) (eSlot j₀) = u := by
          dsimp only [target]
          split_ifs with hcond
          · rfl
          · exact absurd (hslot0.trans hc_w.symm) hcond
        rw [hc_w, htgt] at hG0
        exact ⟨he₀_mem, hG0.symm⟩
    have huw_reach : (T i).Reachable u w := he₀_link.reachable
    have hreach_u : ∀ x ∈ V(T i), (T i).Reachable u x := fun x hx ↦ by
      rw [vertexSet_restrict] at hx
      by_cases hxu : x = u
      · subst hxu; exact Reachable.refl (by simpa [T] using hu)
      · by_cases hxw : x = w
        · subst hxw; exact huw_reach
        · let j : Fin m := eSlot.symm ⟨x, hx, hxu⟩
          let e : β := edgeOf (eCol (t + j)) (eSlot j)
          have hslotj : (eSlot j).1 = x := congrArg Subtype.val (eSlot.apply_symm_apply _)
          have hne_c : (eSlot j).1 ≠ center (eCol (t + j)) := by
            rw [hslotj]
            rcases hcenter_mem (eCol (t + j)) with hc | hc <;> rw [hc] <;> assumption
          have htgt : target (eCol (t + j)) (eSlot j) = x := by
            dsimp only [target]
            split_ifs with hcond
            · exact absurd hcond hne_c
            · exact hslotj
          have he_link : (T i).IsLink e (center (eCol (t + j))) x := by
            refine ⟨⟨j, rfl⟩, ?_⟩
            simpa [htgt] using hedgeOf_G (eCol (t + j)) (eSlot j)
          rcases hcenter_mem (eCol (t + j)) with hc_u | hc_w
          · rw [hc_u] at he_link; exact he_link.reachable
          · rw [hc_w] at he_link; exact huw_reach.trans he_link.reachable
    exact connected_iff_forall_reachable.mpr ⟨⟨u, by simpa [T] using hu⟩, fun x y hx hy ↦
      (hreach_u x hx).symm.trans (hreach_u y hy)⟩
  have hT_tree : ∀ i : ι, (T i).IsTree := fun i ↦ by
    have hVT : Finite V(T i) := by
      rw [show V(T i) = V(G) from vertexSet_restrict _ _]; infer_instance
    have hET : Finite E(T i) := by
      rw [hT_edgeSet i]; exact (Set.finite_range _).to_subtype
    refine (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ (T i) hVT hET).mpr ⟨hT_conn i, ?_⟩
    rw [show V(T i) = V(G) from vertexSet_restrict _ _, hT_edgeSet i,
      Set.ncard_range_of_injective (hT_inj_j (eCol.symm i)), Nat.card_fin]
    dsimp only [m]
    omega
  have hT_span : ∀ i : ι, (T i).IsRainbowSpanningTree G c := fun i ↦
    ⟨(isSpanningTree_def (T i) G).mpr ⟨G.restrict_isSpanningSubgraph _, hT_tree i⟩,
      hT_rainbow i⟩
  have hT_disj : Pairwise (Disjoint on fun i : ι ↦ E(T i)) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, hT_edgeSet i₁, hT_edgeSet i₂]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨j₁, rfl⟩ ⟨j₂, hEq⟩
    obtain ⟨hcol, hslot⟩ := hedgeOf_inj hEq.symm
    have hj : j₁ = j₂ := eSlot.injective hslot
    subst hj
    have ht : eCol.symm i₁ + j₁ = eCol.symm i₂ + j₁ := eCol.injective hcol
    exact hne (eCol.symm.injective (add_right_cancel ht))
  have hmono : IsMonoSpanningTreeColoring G c :=
    (isMonoSpanningTreeColoring_def G c).mpr fun k ↦ (hcenter_star k).isSpanningTree
  have hfam : IsRainbowSpanningTreeFamily G c T :=
    isRainbowSpanningTreeFamily_of_pairwise_disjoint hmono hT_span hT_disj
  exact (treesToTrees_def G c).mpr
    ⟨Set.range T, hfam.isRainbowSpanningTreeDecomp_range_of_card hcard⟩

/-- **Two-Center Monochromatic Spanning Star Theorem**: if `G` is a
connected finite-vertex multigraph edge-colored with `V(G).ncard - 1` colors (`[Fintype ι]`)
such that every color class `colorClass G c k` is a spanning star of `G` centered at either `u` or
`w`, then `G` admits a rainbow spanning tree decomposition (`TreesToTrees G c`). Both `u = w` and
`u ≠ w` are permitted. -/
theorem treesToTrees_of_centers_in_pair [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    {u w : α} (hstar : ∀ k : ι,
      IsSpanningStarAt (colorClass G c k) G u ∨ IsSpanningStarAt (colorClass G c k) G w) :
    TreesToTrees G c := by
  have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
  by_cases hV2 : 2 ≤ V(G).ncard
  · have hm : 0 < Fintype.card ι := by omega
    have _ : Nonempty ι := Fintype.card_pos_iff.mp hm
    let k₀ : ι := Classical.arbitrary ι
    by_cases hall_u : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G u
    · obtain ⟨w', hw', hwu⟩ := exists_mem_vertexSet_ne hV2 u
      exact treesToTrees_of_distinct_centers hcard hm (hall_u k₀).center_mem hw' hwu.symm
        fun k ↦ Or.inl (hall_u k)
    · push Not at hall_u
      obtain ⟨k₂, hk₂_not_u⟩ := hall_u
      have hk₂_w : IsSpanningStarAt (colorClass G c k₂) G w := (hstar k₂).resolve_left hk₂_not_u
      by_cases hall_w : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G w
      · obtain ⟨u', hu', huw⟩ := exists_mem_vertexSet_ne hV2 w
        exact treesToTrees_of_distinct_centers hcard hm hu' hk₂_w.center_mem huw
          fun k ↦ Or.inr (hall_w k)
      · push Not at hall_w
        obtain ⟨k₁, hk₁_not_w⟩ := hall_w
        have hk₁_u : IsSpanningStarAt (colorClass G c k₁) G u := (hstar k₁).resolve_right hk₁_not_w
        have huw : u ≠ w := by
          intro hEq
          rw [← hEq] at hk₂_w
          exact hk₂_not_u hk₂_w
        exact treesToTrees_of_distinct_centers hcard hm hk₁_u.center_mem hk₂_w.center_mem huw
          hstar
  · have hm0 : Fintype.card ι = 0 := by omega
    exact treesToTrees_of_card_zero hm0

/-- Existential two-center form: if `G` is a connected finite-vertex multigraph edge-colored with
`V(G).ncard - 1` colors and there exist two vertices `u, w` such that every color class is a
spanning star centered at `u` or `w`, then `TreesToTrees G c` holds. -/
theorem treesToTrees_of_two_centers [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (htwo : ∃ u w : α, ∀ k : ι,
      IsSpanningStarAt (colorClass G c k) G u ∨ IsSpanningStarAt (colorClass G c k) G w) :
    TreesToTrees G c :=
  let ⟨_, _, hstar⟩ := htwo
  treesToTrees_of_centers_in_pair hG hcard hstar

/-- If `c` is a monochromatic spanning star coloring of a connected finite-vertex multigraph `G`
using `V(G).ncard - 1` colors and every color-class star has its center in some pair `{u, w}`,
then `TreesToTrees G c` holds. -/
theorem IsMonoSpanningStarColoring.treesToTrees_of_two_centers [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningStarColoring G c)
    (htwo : ∃ u w : α, ∀ k : ι,
      IsStarAt (colorClass G c k) u ∨ IsStarAt (colorClass G c k) w) :
    TreesToTrees G c := by
  obtain ⟨u, w, hstar⟩ := htwo
  refine treesToTrees_of_centers_in_pair hG hcard (u := u) (w := w) fun k ↦ ?_
  rcases hstar k with hu | hw
  · exact Or.inl ((isSpanningStarAt_def _ _ _).mpr
      ⟨hmono.isMonoSpanningTreeColoring.isSpanningTree k, hu⟩)
  · exact Or.inr ((isSpanningStarAt_def _ _ _).mpr
      ⟨hmono.isMonoSpanningTreeColoring.isSpanningTree k, hw⟩)

end TwoCentersTheorem

end Papers.arxiv_2310_19242
