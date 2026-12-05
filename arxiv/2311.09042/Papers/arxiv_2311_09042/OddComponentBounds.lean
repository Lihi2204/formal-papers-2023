module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.OddComponents

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hub-Bridge and Independent-Set Upper Bounds on Odd Components

Proves upper bounds on $\mathrm{odd}(H - X)$ when restoring single vertices, independent finite
sets, or vertex sets adjacent to a connected hub set $K_0$, used in Section 2.2
of Čada, Furuya, Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`).

## Main declarations

- `Papers.arxiv_2311_09042.oddCompCount_insert_le_add_one`: restoring a single vertex `z` with at
  most one neighbour outside `insert z Y` satisfies
  $\mathrm{odd}(H - (Y \cup \{z\})) \le \mathrm{odd}(H - Y) + 1$.
- `Papers.arxiv_2311_09042.oddCompCount_sdiff_finset_le_add`: restoring an independent `Finset`
  `B` whose vertices each have at most one neighbour outside `Y ∪ B` satisfies
  $\mathrm{odd}(H - (Y \cup B)) \le \mathrm{odd}(H - Y) + |B|$.
- `Papers.arxiv_2311_09042.oddCompCount_hub_bridge`: restoring `B` adjacent to a nonempty
  connected hub `K₀` in $H - (Y \cup B)$ when each `z ∈ B` has at most one neighbour outside
  `Y ∪ B ∪ K₀` satisfies $\mathrm{odd}(H - (Y \cup B)) \le \mathrm{odd}(H - Y) + |B|$.

## Source correspondence

- Supporting odd-component upper bounds for Section 2.2 of `arXiv:2311.09042`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Function

variable {W : Type*}

/-- Restoring a single vertex `z` that has at most one neighbour outside `insert z Y` increases
`oddCompCount` by at most `1`. -/
theorem oddCompCount_insert_le_add_one [Finite W] {H : SimpleGraph W} {Y : Set W} {z : W}
    (hzY : z ∉ Y) (hsub : (H.neighborSet z \ insert z Y).Subsingleton) :
    oddCompCount H (insert z Y) ≤ oddCompCount H Y + 1 := by
  classical
  let X := insert z Y
  have hYX : Y ⊆ X := Set.subset_insert z Y
  by_cases hex : ∃ w, H.Adj z w ∧ w ∉ X
  · obtain ⟨w₀, hzw₀, hw₀X⟩ := hex
    let vw₀ := mkDelVert H X hw₀X
    let K₀ := (delGraph H X).connectedComponentMk vw₀
    let vz := mkDelVert H Y hzY
    have hz_uniq : ∀ u : ((⊤ : H.Subgraph).deleteVerts Y).verts,
        (delGraph H Y).Adj vz u → u = liftDelVert hYX vw₀ := by
      intro u hu
      have hadj : H.Adj z u.1 := by
        have := delGraph_adj.mp hu; rwa [mkDelVert_val] at this
      have huX : u.1 ∉ X := by
        rintro (hzu | huY)
        · exact H.loopless.irrefl z (hzu ▸ hadj)
        · exact delVert_notMem u huY
      exact Subtype.ext (by
        simpa [vw₀] using hsub ⟨hadj, huX⟩ ⟨hzw₀, hw₀X⟩)
    let liftComp (C : (delGraph H X).ConnectedComponent) : (delGraph H Y).ConnectedComponent :=
      C.map (liftDelHom hYX)
    have hnotK₀_supp : ∀ C ∉ ({K₀} : Set (delGraph H X).ConnectedComponent),
        (liftComp C).supp = liftDelVert hYX '' C.supp := by
      intro C hCK
      have hCK' : C ≠ K₀ := Set.notMem_singleton_iff.mp hCK
      ext b
      simp only [liftComp, ConnectedComponent.mem_supp_iff, Set.mem_image]
      refine ⟨fun hr ↦ ?_, fun ⟨u, hu, hub⟩ ↦ ?_⟩
      · obtain ⟨u, huC⟩ := C.nonempty_supp
        have hu := (ConnectedComponent.mem_supp_iff C u).mp huC
        have hbu : (delGraph H Y).Reachable (liftDelVert hYX u) b := by
          rw [← hu, ConnectedComponent.map_mk, liftDelHom_apply, ConnectedComponent.eq] at hr
          exact hr.symm
        have hno_z : ∀ {c' d' : ((⊤ : H.Subgraph).deleteVerts Y).verts}
            (q : (delGraph H Y).Walk c' d') (hcX : c'.1 ∉ X)
            (hcC : mkDelVert H X hcX ∈ C.supp),
            d' ≠ vz ∧ ∃ (hdX : d'.1 ∉ X), mkDelVert H X hdX ∈ C.supp := by
          intro c' d' q
          induction q with
          | @nil x =>
            intro hcX hcC
            refine ⟨fun h ↦ hcX ?_, hcX, hcC⟩
            have hv : x.1 = z := by
              have := congrArg Subtype.val h; rwa [mkDelVert_val] at this
            exact Set.mem_insert_iff.mpr (Or.inl hv)
          | @cons x e y hce q ih =>
            intro hcX hcC
            have hez : e ≠ vz := by
              rintro rfl
              have hcw := hz_uniq x hce.symm
              have hcu : mkDelVert H X hcX = vw₀ :=
                Subtype.ext (by simpa [vw₀] using congrArg Subtype.val hcw)
              rw [hcu, ConnectedComponent.mem_supp_iff] at hcC
              exact hCK' hcC.symm
            have heX : e.1 ∉ X := fun h ↦ h.elim
              (fun h' ↦ hez (Subtype.ext (by simp [vz, h']))) (delVert_notMem e)
            have hceX : (delGraph H X).Adj (mkDelVert H X hcX) (mkDelVert H X heX) := by
              rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact delGraph_adj.mp hce
            exact ih heX (C.mem_supp_of_adj_mem_supp hcC hceX)
        have hu_eq : mkDelVert H X (show (liftDelVert hYX u).1 ∉ X by simp [delVert_notMem]) = u :=
          Subtype.ext (by simp)
        obtain ⟨_, hbX, hbC⟩ := hno_z hbu.some (by simp [delVert_notMem]) (hu_eq.symm ▸ huC)
        exact ⟨mkDelVert H X hbX, (ConnectedComponent.mem_supp_iff C _).mp hbC,
          Subtype.ext (by simp)⟩
      · subst hub; rw [← hu, ConnectedComponent.map_mk, liftDelHom_apply]
    have hle := ncard_surviving_le_oddCompCount hYX hnotK₀_supp
    have hsplit := oddCompCount_split_le_of_set (H := H) (X := X) {K₀}
    rw [Set.ncard_singleton] at hsplit
    change oddCompCount H X ≤ oddCompCount H Y + 1
    omega
  · push Not at hex
    have hiso : ∀ u ∈ X \ Y, ∀ w, H.Adj u w → w ∈ Y := by
      intro u hu w huw
      have hu_eq : u = z := hu.1.elim id fun huY ↦ absurd huY hu.2
      subst hu_eq
      exact (hex w huw).elim (fun hwu ↦ absurd (hwu ▸ huw) (H.loopless.irrefl u)) id
    have heq := oddCompCount_sdiff_of_neighbors_subset hYX hiso
    have hsub_z : X \ Y ⊆ {z} := fun u hu ↦
      Set.mem_singleton_iff.mpr (hu.1.elim id fun huY ↦ absurd huY hu.2)
    have hle_z : (X \ Y).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub_z (Set.toFinite _)).trans_eq (Set.ncard_singleton z)
    change oddCompCount H X ≤ oddCompCount H Y + 1
    omega

/-- Iterated version of `oddCompCount_insert_le_add_one` for an independent finset `B` whose
members each have at most one neighbour outside `Y ∪ B`. -/
theorem oddCompCount_sdiff_finset_le_add [Finite W] {H : SimpleGraph W} (Y : Set W)
    (B : Finset W) (hYB : Disjoint (B : Set W) Y)
    (hBind : (B : Set W).Pairwise fun x y ↦ ¬ H.Adj x y)
    (hBext : ∀ z ∈ B, (H.neighborSet z \ (Y ∪ (B : Set W))).Subsingleton) :
    oddCompCount H (Y ∪ (B : Set W)) ≤ oddCompCount H Y + B.card := by
  classical
  induction B using Finset.induction with
  | empty => simp
  | @insert z B' hzB' ih =>
    have hdisj' : Disjoint (B' : Set W) Y :=
      hYB.mono_left (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hBind' : (B' : Set W).Pairwise fun x y ↦ ¬ H.Adj x y :=
      hBind.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hBext' : ∀ u ∈ B', (H.neighborSet u \ (Y ∪ (B' : Set W))).Subsingleton := by
      intro u huB' a ha b hb
      have haz : a ≠ z := fun h ↦
        hBind (Finset.mem_coe.mpr (Finset.mem_insert_of_mem huB'))
          (Finset.mem_coe.mpr (Finset.mem_insert_self z B')) (fun heq ↦ hzB' (heq ▸ huB'))
          (h ▸ ha.1)
      have hbz : b ≠ z := fun h ↦
        hBind (Finset.mem_coe.mpr (Finset.mem_insert_of_mem huB'))
          (Finset.mem_coe.mpr (Finset.mem_insert_self z B')) (fun heq ↦ hzB' (heq ▸ huB'))
          (h ▸ hb.1)
      have ha' : a ∈ H.neighborSet u \ (Y ∪ (insert z B' : Finset W)) := by
        refine ⟨ha.1, fun h ↦ h.elim (fun hY ↦ ha.2 (Or.inl hY)) fun hB ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hu
        · exact haz rfl
        · exact ha.2 (Or.inr hu)
      have hb' : b ∈ H.neighborSet u \ (Y ∪ (insert z B' : Finset W)) := by
        refine ⟨hb.1, fun h ↦ h.elim (fun hY ↦ hb.2 (Or.inl hY)) fun hB ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hu
        · exact hbz rfl
        · exact hb.2 (Or.inr hu)
      exact hBext u (Finset.mem_insert_of_mem huB') ha' hb'
    have heq_ins : insert z (Y ∪ (B' : Set W)) = Y ∪ ((insert z B' : Finset W) : Set W) := by
      ext w; simp only [Finset.coe_insert, Set.mem_insert_iff, Set.mem_union]; tauto
    have hstep := oddCompCount_insert_le_add_one (H := H) (Y := Y ∪ (B' : Set W)) (z := z)
      (fun h ↦ h.elim (fun hY ↦ Set.disjoint_left.mp hYB (Finset.mem_insert_self z B') hY) hzB')
      (heq_ins.symm ▸ hBext z (Finset.mem_insert_self z B'))
    rw [heq_ins] at hstep
    have hih := ih hdisj' hBind' hBext'
    rw [Finset.card_insert_of_notMem hzB']
    omega

/-- Hub-restoration upper bound: if `B` is disjoint from `Y`, `K₀` is nonempty and connected in
`H - (Y ∪ B)`, every vertex in `B` is adjacent to some vertex of `K₀`, and every vertex in `B` has
at most one neighbour outside `Y ∪ B ∪ K₀`, then
`oddCompCount H (Y ∪ B) ≤ oddCompCount H Y + B.ncard`. -/
theorem oddCompCount_hub_bridge [Finite W] {H : SimpleGraph W} {Y B K₀ : Set W}
    (hYB : Disjoint Y B) (hK₀ne : K₀.Nonempty) (hK₀disj : Disjoint K₀ (Y ∪ B))
    (hK₀conn : ∀ x (hx : x ∈ K₀) y (hy : y ∈ K₀),
      (delGraph H (Y ∪ B)).Reachable
        ⟨x, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj hx⟩⟩
        ⟨y, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj hy⟩⟩)
    (hB_K₀ : ∀ z ∈ B, ∃ t ∈ K₀, H.Adj z t)
    (hBext : ∀ z ∈ B, (H.neighborSet z \ (Y ∪ B ∪ K₀)).Subsingleton) :
    oddCompCount H (Y ∪ B) ≤ oddCompCount H Y + B.ncard := by
  classical
  let X := Y ∪ B
  have hYX : Y ⊆ X := Set.subset_union_left
  obtain ⟨t₀, ht₀⟩ := hK₀ne
  let vt₀ := mkDelVert H X (Set.disjoint_left.mp hK₀disj ht₀)
  let Chub : (delGraph H X).ConnectedComponent := (delGraph H X).connectedComponentMk vt₀
  let Kstar : (delGraph H Y).ConnectedComponent :=
    (delGraph H Y).connectedComponentMk (liftDelVert hYX vt₀)
  have hK₀_reach : ∀ x (hx : x ∈ K₀),
      (delGraph H X).Reachable (mkDelVert H X (Set.disjoint_left.mp hK₀disj hx)) vt₀ := by
    intro x hx
    have h1 : (⟨x, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj hx⟩⟩ :
        ((⊤ : H.Subgraph).deleteVerts X).verts) =
        mkDelVert H X (Set.disjoint_left.mp hK₀disj hx) := Subtype.ext (by simp)
    have h2 : (⟨t₀, ⟨Set.mem_univ _, Set.disjoint_left.mp hK₀disj ht₀⟩⟩ :
        ((⊤ : H.Subgraph).deleteVerts X).verts) = vt₀ := Subtype.ext (by simp [vt₀])
    have hr := hK₀conn x hx t₀ ht₀
    rwa [h1, h2] at hr
  have hK₀_in_Chub : ∀ x (hx : x ∈ K₀),
      mkDelVert H X (Set.disjoint_left.mp hK₀disj hx) ∈ Chub.supp := by
    intro x hx
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hK₀_reach x hx
  have hK₀_in_Kstar : ∀ x (hx : x ∈ K₀),
      liftDelVert hYX (mkDelVert H X (Set.disjoint_left.mp hK₀disj hx)) ∈ Kstar.supp := by
    intro x hx
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    simpa [liftDelHom_apply] using (hK₀_reach x hx).map (liftDelHom hYX)
  have hB_in_Kstar : ∀ z (hz : z ∈ B),
      mkDelVert H Y (Set.disjoint_right.mp hYB hz) ∈ Kstar.supp := by
    intro z hz
    obtain ⟨t, htK₀, hzt⟩ := hB_K₀ z hz
    have htK := hK₀_in_Kstar t htK₀
    have hadjY : (delGraph H Y).Adj (mkDelVert H Y (Set.disjoint_right.mp hYB hz))
        (liftDelVert hYX (mkDelVert H X (Set.disjoint_left.mp hK₀disj htK₀))) := by
      rw [delGraph_adj, mkDelVert_val, liftDelVert_val, mkDelVert_val]; exact hzt
    exact Kstar.mem_supp_of_adj_mem_supp htK hadjY.symm
  let hitB : Set (delGraph H X).ConnectedComponent :=
    {C | ∃ z ∈ B, ∃ u ∈ C.supp, H.Adj z u.1 ∧ u.1 ∉ K₀}
  let liftComp (C : (delGraph H X).ConnectedComponent) : (delGraph H Y).ConnectedComponent :=
    C.map (liftDelHom hYX)
  have hno_BK : ∀ {C : (delGraph H X).ConnectedComponent}
      (hCne : C ≠ Chub) (hChit : C ∉ hitB)
      {c d : ((⊤ : H.Subgraph).deleteVerts Y).verts} (q : (delGraph H Y).Walk c d)
      (hcX : c.1 ∉ X) (hcC : mkDelVert H X hcX ∈ C.supp),
      d.1 ∉ B ∧ ∃ (hdX : d.1 ∉ X), mkDelVert H X hdX ∈ C.supp := by
    intro C hCne hChit c d q
    induction q with
    | nil =>
      intro hcX hcC
      exact ⟨fun hcB ↦ hcX (Or.inr hcB), hcX, hcC⟩
    | @cons c e d hce q ih =>
      intro hcX hcC
      have hc_notK₀ : c.1 ∉ K₀ := fun hcK₀ ↦
        hCne (ConnectedComponent.eq_of_common_vertex hcC (hK₀_in_Chub c.1 hcK₀))
      have heB : e.1 ∉ B := fun heB ↦
        hChit ⟨e.1, heB, mkDelVert H X hcX, hcC,
          by rw [mkDelVert_val]; exact (delGraph_adj.mp hce).symm,
          by rw [mkDelVert_val]; exact hc_notK₀⟩
      have heX : e.1 ∉ X := fun h ↦ h.elim (delVert_notMem e) heB
      have hceX : (delGraph H X).Adj (mkDelVert H X hcX) (mkDelVert H X heX) := by
        rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact delGraph_adj.mp hce
      exact ih heX (C.mem_supp_of_adj_mem_supp hcC hceX)
  have hbad_supp : ∀ C ∉ insert Chub hitB,
      (liftComp C).supp = liftDelVert hYX '' C.supp := by
    intro C hC
    have hCne : C ≠ Chub := fun h ↦ hC (Or.inl h)
    have hChit : C ∉ hitB := fun h ↦ hC (Or.inr h)
    ext b
    simp only [liftComp, ConnectedComponent.mem_supp_iff, Set.mem_image]
    refine ⟨fun hr ↦ ?_, fun ⟨u, hu, hub⟩ ↦ ?_⟩
    · obtain ⟨u, huC⟩ := C.nonempty_supp
      have hu := (ConnectedComponent.mem_supp_iff C u).mp huC
      have hbu : (delGraph H Y).Reachable (liftDelVert hYX u) b := by
        rw [← hu, ConnectedComponent.map_mk, liftDelHom_apply, ConnectedComponent.eq] at hr
        exact hr.symm
      have hu_eq : mkDelVert H X (show (liftDelVert hYX u).1 ∉ X by simp [delVert_notMem]) = u :=
        Subtype.ext (by simp)
      obtain ⟨_, hbX, hbC⟩ := hno_BK hCne hChit hbu.some (by simp [delVert_notMem])
        (hu_eq.symm ▸ huC)
      exact ⟨mkDelVert H X hbX, (ConnectedComponent.mem_supp_iff C _).mp hbC,
        Subtype.ext (by simp)⟩
    · subst hub; rw [← hu, ConnectedComponent.map_mk, liftDelHom_apply]
  have hnotBad_ne_Kstar : ∀ C ∉ insert Chub hitB, liftComp C ≠ Kstar := by
    intro C hC heq
    have hCne : C ≠ Chub := fun h ↦ hC (Or.inl h)
    have hChit : C ∉ hitB := fun h ↦ hC (Or.inr h)
    obtain ⟨u, huC⟩ := C.nonempty_supp
    have huK : liftDelVert hYX u ∈ Kstar.supp := by
      rw [← heq, hbad_supp C hC]; exact ⟨u, huC, rfl⟩
    have hreach : (delGraph H Y).Reachable (liftDelVert hYX u) (liftDelVert hYX vt₀) :=
      ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff Kstar _).mp huK)
    have hu_eq : mkDelVert H X (show (liftDelVert hYX u).1 ∉ X by simp [delVert_notMem]) = u :=
      Subtype.ext (by simp)
    obtain ⟨_, ht₀X, ht₀C⟩ := hno_BK hCne hChit hreach.some (by simp [delVert_notMem])
      (hu_eq.symm ▸ huC)
    have hvt₀_eq : mkDelVert H X ht₀X = vt₀ := Subtype.ext (by simp [vt₀])
    rw [hvt₀_eq, ConnectedComponent.mem_supp_iff] at ht₀C
    exact hCne ht₀C.symm
  have hsurvive_le := ncard_surviving_le_oddCompCount hYX hbad_supp
  let witnessB (C : hitB) : B := ⟨C.2.choose, C.2.choose_spec.1⟩
  have hwitnessB_inj : Function.Injective witnessB := by
    intro C₁ C₂ heq
    have hz_eq : C₁.2.choose = C₂.2.choose := congrArg Subtype.val heq
    obtain ⟨_, u₁, hu₁C, hadj₁, hu₁K⟩ := C₁.2.choose_spec
    obtain ⟨_, u₂, hu₂C, hadj₂, hu₂K⟩ := C₂.2.choose_spec
    have hu₁_mem : u₁.1 ∈ H.neighborSet C₁.2.choose \ (Y ∪ B ∪ K₀) :=
      ⟨hadj₁, fun h ↦ h.elim (delVert_notMem u₁) hu₁K⟩
    have hu₂_mem : u₂.1 ∈ H.neighborSet C₁.2.choose \ (Y ∪ B ∪ K₀) :=
      ⟨hz_eq ▸ hadj₂, fun h ↦ h.elim (delVert_notMem u₂) hu₂K⟩
    have hu_eq : u₁ = u₂ := Subtype.ext (hBext C₁.2.choose C₁.2.choose_spec.1 hu₁_mem hu₂_mem)
    subst hu_eq
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hu₁C hu₂C)
  have hhitB_le_B : hitB.ncard ≤ B.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq (s := B)]
    exact Nat.card_le_card_of_injective witnessB hwitnessB_inj
  have hsplit := oddCompCount_split_le_of_set (H := H) (X := X) (insert Chub hitB)
  change oddCompCount H X ≤ oddCompCount H Y + B.ncard
  by_cases hfull :
      ((delGraph H X).oddComponents \ insert Chub hitB).ncard + B.ncard < oddCompCount H X
  · have hChub_odd : Chub ∈ (delGraph H X).oddComponents := by
      by_contra hChub_notOdd
      have hsub' : (delGraph H X).oddComponents ⊆
          ((delGraph H X).oddComponents \ insert Chub hitB) ∪ hitB := by
        rintro C hC
        by_cases hCbad : C ∈ insert Chub hitB
        · rcases hCbad with rfl | hChit
          · exact absurd hC hChub_notOdd
          · exact Or.inr hChit
        · exact Or.inl ⟨hC, hCbad⟩
      have := (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [oddCompCount_def] at hfull; omega
    have hChub_notHit : Chub ∉ hitB := by
      intro hChub_hit
      have hcard_ins := Set.ncard_insert_of_mem hChub_hit
      omega
    have hhitB_eq_B : hitB.ncard = B.ncard := by
      have := Set.ncard_insert_of_notMem hChub_notHit (Set.toFinite _)
      omega
    have hhitB_sub_odd : hitB ⊆ (delGraph H X).oddComponents := by
      by_contra hnsub
      obtain ⟨C₀, hC₀hit, hC₀notOdd⟩ := Set.not_subset.mp hnsub
      have hsub' : (delGraph H X).oddComponents ⊆
          ((delGraph H X).oddComponents \ insert Chub hitB) ∪ insert Chub (hitB \ {C₀}) := by
        intro C hC
        by_cases hCbad : C ∈ insert Chub hitB
        · rcases hCbad with rfl | hChit
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hChit, fun h ↦ hC₀notOdd (h ▸ hC)⟩)
        · exact Or.inl ⟨hC, hCbad⟩
      have := Set.ncard_sdiff_singleton_add_one hC₀hit (Set.toFinite _)
      have := (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have := Set.ncard_insert_le Chub (hitB \ {C₀})
      rw [oddCompCount_def] at hfull; omega
    have hKstar_supp : Kstar.supp =
        (Set.range fun z : ↑B ↦ mkDelVert H Y (Set.disjoint_right.mp hYB z.2)) ∪
        (liftDelVert hYX '' Chub.supp ∪ ⋃ C ∈ hitB, liftDelVert hYX '' C.supp) := by
      ext b
      simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hbK
        by_cases hbB : b.1 ∈ B
        · exact Or.inl ⟨⟨b.1, hbB⟩, mkDelVert_self b⟩
        · right
          have hbX : b.1 ∉ X := fun h ↦ h.elim (delVert_notMem b) hbB
          let vb := mkDelVert H X hbX
          let C := (delGraph H X).connectedComponentMk vb
          have hvb_eq : liftDelVert hYX vb = b := Subtype.ext (by simp [vb])
          by_cases hC_bad : C ∈ insert Chub hitB
          · rcases hC_bad with hCeq | hChit
            · exact Or.inl ⟨vb, (ConnectedComponent.mem_supp_iff _ vb).mpr hCeq, hvb_eq⟩
            · exact Or.inr ⟨C, hChit, vb, (ConnectedComponent.mem_supp_iff C vb).mpr rfl, hvb_eq⟩
          · exfalso
            have hb_img : b ∈ (liftComp C).supp := by
              rw [hbad_supp C hC_bad]
              exact ⟨vb, (ConnectedComponent.mem_supp_iff C vb).mpr rfl, hvb_eq⟩
            exact hnotBad_ne_Kstar C hC_bad (ConnectedComponent.eq_of_common_vertex hb_img hbK)
      · rintro (⟨z, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨C, ⟨z, hzB, u, huC, hadj, _⟩, w, hwC, rfl⟩)
        · exact hB_in_Kstar z.1 z.2
        · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
          simpa [liftDelHom_apply] using hw.map (liftDelHom hYX)
        · have hzK := hB_in_Kstar z hzB
          have hwu : (delGraph H X).Reachable w u := ConnectedComponent.eq.mp
            (((ConnectedComponent.mem_supp_iff C w).mp hwC).trans
              ((ConnectedComponent.mem_supp_iff C u).mp huC).symm)
          have huz : (delGraph H Y).Adj (liftDelVert hYX u)
              (mkDelVert H Y (Set.disjoint_right.mp hYB hzB)) := by
            rw [delGraph_adj, liftDelVert_val, mkDelVert_val]; exact hadj.symm
          have huK := Kstar.mem_supp_of_adj_mem_supp hzK huz.symm
          rw [ConnectedComponent.mem_supp_iff] at huK ⊢
          have h1 : (delGraph H Y).connectedComponentMk (liftDelVert hYX w) =
              (delGraph H Y).connectedComponentMk (liftDelVert hYX u) := by
            simpa [liftDelHom_apply] using ConnectedComponent.sound (hwu.map (liftDelHom hYX))
          exact h1.trans huK
    have hKstar_odd : Odd Kstar.supp.ncard := by
      have hdisj_B : Disjoint
          (Set.range fun z : ↑B ↦ mkDelVert H Y (Set.disjoint_right.mp hYB z.2))
          (liftDelVert hYX '' Chub.supp ∪ ⋃ C ∈ hitB, liftDelVert hYX '' C.supp) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, rfl⟩ (⟨w, _, hw⟩ | hU)
        · exact delVert_notMem w
            (Or.inr ((by simpa using congrArg Subtype.val hw : w.1 = z.1) ▸ z.2))
        · simp only [Set.mem_iUnion, Set.mem_image] at hU
          obtain ⟨_, _, w, _, hw⟩ := hU
          exact delVert_notMem w
            (Or.inr ((by simpa using congrArg Subtype.val hw : w.1 = z.1) ▸ z.2))
      have hdisj_CU : Disjoint (liftDelVert hYX '' Chub.supp)
          (⋃ C ∈ hitB, liftDelVert hYX '' C.supp) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w₁, hw₁, rfl⟩ hU
        simp only [Set.mem_iUnion, Set.mem_image] at hU
        obtain ⟨C, hChit, w₂, hw₂, hval⟩ := hU
        have hw_eq := liftDelVert_injective hYX hval.symm; subst hw_eq
        exact hChub_notHit (ConnectedComponent.eq_of_common_vertex hw₁ hw₂ ▸ hChit)
      have hcB := ncard_range_mkDelVert (H := H) (X := Y) (S := B)
        (fun _ hz ↦ Set.disjoint_right.mp hYB hz)
      have hcChub : (liftDelVert hYX '' Chub.supp).ncard = Chub.supp.ncard :=
        Set.ncard_image_of_injective _ (liftDelVert_injective hYX)
      have hU_odd := odd_ncard_biUnion_liftDelVert_supp_iff hYX hhitB_sub_odd
      rw [hhitB_eq_B] at hU_odd
      rw [hKstar_supp, Set.ncard_union_eq hdisj_B (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj_CU (Set.toFinite _) (Set.toFinite _), hcB, hcChub,
        ← add_assoc, add_comm B.ncard Chub.supp.ncard, add_assoc]
      have hC_odd : Odd Chub.supp.ncard := hChub_odd
      have hBU_even : Even (B.ncard + (⋃ C ∈ hitB, liftDelVert hYX '' C.supp).ncard) :=
        Nat.not_odd_iff_even.mp (by rw [Nat.odd_add, ← Nat.not_odd_iff_even, hU_odd]; tauto)
      exact Nat.odd_add.mpr (iff_of_true hC_odd hBU_even)
    have hle_Y := ncard_surviving_add_one_le_oddCompCount hYX hbad_supp hnotBad_ne_Kstar hKstar_odd
    have := Set.ncard_insert_of_notMem hChub_notHit (Set.toFinite _)
    omega
  · omega

end Papers.arxiv_2311_09042
