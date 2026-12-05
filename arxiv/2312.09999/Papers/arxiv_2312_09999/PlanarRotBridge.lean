module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.GluePlanar
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarExistence
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic

/-!
# Genus-Zero Combinatorial Dart Rotation Bridge for 2-Connected Planar Graphs

Bridges Kuratowski planarity (`SimpleGraph.IsKuratowskiPlanar`) and `2`-vertex-connectivity
(`SimpleGraph.IsVertexConnected 2`) on a finite simple graph to a genus-zero combinatorial dart
rotation system via Kuratowski-to-Wagner transfer, `2`-cut virtual-edge gluing (`GluePlanar`),
and finite `3`-connected planar map existence (`PlanarExistence`) for `arXiv:2312.09999v1`.

## Main declarations

* `exists_genusZero_rot_of_isKuratowskiPlanar_of_isVertexConnected_two`: every finite
  `2`-vertex-connected Kuratowski-planar simple graph admits a genus-zero dart rotation `rot`
  satisfying Euler's formula `|V| - |E(G)| + |F| = 2`.
* `exists_genusZero_rot_completeGraph_fin4`: non-vacuity witness on $K_4$ (`completeGraph (Fin 4)`).

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 2
  (`\label{LePlanar}`, line 138; `\label{LeBipartite}`, line 320) and Section 3 (proof of
  `\label{ThMain}`, lines 556 and 610).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Kuratowski-to-Wagner Planarity Transfer -/

section KuratowskiToWagner

private lemma exists_path_hit_first {U : Type*} {H : SimpleGraph U} {S : Set U}
    {a b : U} (w : H.Walk a b) (hb : b ∈ S) :
    ∃ (y : U) (q : H.Walk a y), y ∈ S ∧ q.IsPath ∧ ∀ z ∈ q.support, z ∈ S → z = y := by
  classical
  induction w with
  | nil => exact ⟨_, .nil, hb, .nil, fun z hz _ ↦ by simpa using hz⟩
  | @cons u v c h w' ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, .nil, hu, .nil, fun z hz _ ↦ by simpa using hz⟩
    · obtain ⟨y, q, hy, _, hfirst⟩ := ih hb
      let r := (Walk.cons h q).toPath
      refine ⟨y, r.1, hy, r.2, fun z hz hzS ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_toPath_subset_support (Walk.cons h q) hz) with
        rfl | hzq
      · exact (hu hzS).elim
      · exact hfirst z hzq hzS

private lemma connected_induce_support {U : Type*} {H : SimpleGraph U} {a b : U}
    (w : H.Walk a b) : (H.induce {v : U | v ∈ w.support}).Connected := by
  classical
  let : Nonempty {v : U | v ∈ w.support} := ⟨⟨a, w.start_mem_support⟩⟩
  have h : ∀ z : {v : U | v ∈ w.support},
      (H.induce {v : U | v ∈ w.support}).Reachable ⟨a, w.start_mem_support⟩ z := fun ⟨z, hz⟩ ↦
    ⟨(w.takeUntil z hz).induce _ fun _ hm ↦ w.support_takeUntil_subset_support hz hm⟩
  exact Connected.mk fun x y ↦ (h x).symm.trans (h y)

private lemma connected_induce_union_of_mem {U : Type*} {H : SimpleGraph U} {A B : Set U}
    (hA : (H.induce A).Connected) (hB : (H.induce B).Connected)
    {v₀ : U} (hvA : v₀ ∈ A) (hvB : v₀ ∈ B) : (H.induce (A ∪ B)).Connected := by
  let : Nonempty (A ∪ B : Set U) := ⟨⟨v₀, Or.inl hvA⟩⟩
  let fA : H.induce A →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inl t.2⟩, id⟩
  let fB : H.induce B →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inr t.2⟩, id⟩
  have h : ∀ z : (A ∪ B : Set U), (H.induce (A ∪ B)).Reachable ⟨v₀, Or.inl hvA⟩ z := fun ⟨_, hz⟩ ↦
    hz.elim (fun hA' ↦ ⟨(hA ⟨v₀, hvA⟩ ⟨_, hA'⟩).some.map fA⟩)
      (fun hB' ↦ ⟨(hB ⟨v₀, hvB⟩ ⟨_, hB'⟩).some.map fB⟩)
  exact Connected.mk fun x y ↦ (h x).symm.trans (h y)

private lemma connected_induce_image_val {V : Type*} {G : SimpleGraph V} {B : Set V}
    {X : Set (B : Set V)} (hX : ((G.induce B).induce X).Connected) :
    (G.induce (Subtype.val '' X)).Connected := by
  let f : (G.induce B).induce X →g G.induce (Subtype.val '' X) :=
    ⟨fun t ↦ ⟨t.1.1, ⟨t.1, t.2, rfl⟩⟩, fun h ↦ h⟩
  let : Nonempty (Subtype.val '' X : Set V) := ⟨f hX.nonempty.some⟩
  exact Connected.mk fun ⟨_, a, ha, hua⟩ ⟨_, b, hb, hvb⟩ ↦
    ⟨((hX ⟨a, ha⟩ ⟨b, hb⟩).some.map f).copy (Subtype.ext hua) (Subtype.ext hvb)⟩

private lemma eq_of_mem_takeUntil_of_mem_dropUntil {U : Type*} [DecidableEq U] {H : SimpleGraph U}
    {a b x : U} {p : H.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) {z : U}
    (h1 : z ∈ (p.takeUntil x hx).support) (h2 : z ∈ (p.dropUntil x hx).support) : z = x := by
  by_contra hzx
  have hnd := hp.support_nodup
  rw [← Walk.take_spec p hx, Walk.support_append, List.nodup_append] at hnd
  refine hnd.2.2 z h1 z ?_ rfl
  cases hq : p.dropUntil x hx with
  | nil => rw [hq, Walk.support_nil, List.mem_singleton] at h2; exact (hzx h2).elim
  | cons _ _ =>
    rw [hq, Walk.support_cons, List.mem_cons] at h2; simpa [hq] using h2.resolve_left hzx

private lemma split_spider_at_leg {U : Type*} {H : SimpleGraph U}
    {x y v₀ v₁ v₂ v₃ : U} {r₀ : H.Walk x v₀} {r₁ : H.Walk x v₁} {r₂ : H.Walk x v₂}
    {q : H.Walk v₃ y} (hr₀ : r₀.IsPath) (hy : y ∈ r₀.support) (hyx : y ≠ x)
    (h01 : ∀ z, z ∈ r₀.support → z ∈ r₁.support → z = x)
    (h02 : ∀ z, z ∈ r₀.support → z ∈ r₂.support → z = x)
    (hq : ∀ z ∈ q.support, (z ∈ r₀.support ∨ z ∈ r₁.support ∨ z ∈ r₂.support) → z = y) :
    ∃ X Y : Set U, (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
      v₀ ∈ X ∧ v₃ ∈ X ∧ v₁ ∈ Y ∧ v₂ ∈ Y ∧ ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b := by
  classical
  let t := r₀.takeUntil y hy; let d := r₀.dropUntil y hy
  have hrev_path : t.reverse.IsPath := (hr₀.takeUntil hy).reverse
  cases hrev : t.reverse with
  | nil => exact (hyx rfl).elim
  | @cons _ w _ hyw t' =>
    rw [hrev, Walk.cons_isPath_iff] at hrev_path
    have ht'_sub : ∀ z, z ∈ t'.support → z ∈ t.support ∧ z ≠ y := fun z hz ↦ by
      have hm : z ∈ t.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz
      rw [Walk.support_reverse, List.mem_reverse] at hm
      exact ⟨hm, fun hzy ↦ hrev_path.2 (hzy ▸ hz)⟩
    refine ⟨{z | z ∈ d.support} ∪ {z | z ∈ q.support},
      ({z | z ∈ t'.support} ∪ {z | z ∈ r₁.support}) ∪ {z | z ∈ r₂.support},
      connected_induce_union_of_mem (connected_induce_support d) (connected_induce_support q)
        d.start_mem_support q.end_mem_support,
      connected_induce_union_of_mem
        (connected_induce_union_of_mem (connected_induce_support t') (connected_induce_support r₁)
          t'.end_mem_support r₁.start_mem_support)
        (connected_induce_support r₂) (Or.inl t'.end_mem_support) r₂.start_mem_support,
      ?_, Or.inl d.end_mem_support, Or.inr q.start_mem_support,
      Or.inl (Or.inr r₁.end_mem_support), Or.inr r₂.end_mem_support,
      y, Or.inl d.start_mem_support, w, Or.inl (Or.inl t'.start_mem_support), hyw⟩
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with hzd | hzq
    · change z ∈ (r₀.dropUntil y hy).support at hzd
      have hzr₀ := r₀.support_dropUntil_subset_support hy hzd
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2
          (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy (ht'_sub z hzt').1 hzd)
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h01 z hzr₀ hzr₁ ▸ hzd)).symm
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h02 z hzr₀ hzr₂ ▸ hzd)).symm
    · have hy_eq : z = y := by
        rcases hzY with (hzt' | hzr₁) | hzr₂
        · exact hq z hzq (Or.inl (r₀.support_takeUntil_subset_support hy (ht'_sub z hzt').1))
        · exact hq z hzq (Or.inr (Or.inl hzr₁))
        · exact hq z hzq (Or.inr (Or.inr hzr₂))
      subst hy_eq
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2 rfl
      · exact hyx (h01 z hy hzr₁)
      · exact hyx (h02 z hy hzr₂)

private lemma connected_four_terminals {U : Type*} {H : SimpleGraph U}
    (hH : H.Connected) (u : Fin 4 → U) :
    (∃ (c : U) (p : ∀ k : Fin 4, H.Walk c (u k)),
      (∀ k, (p k).IsPath) ∧
        ∀ k l, k ≠ l → ∀ z, z ∈ (p k).support → z ∈ (p l).support → z = c) ∨
      (∃ (e : Fin 4 ≃ Fin 4) (X Y : Set U),
        (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
          u (e 0) ∈ X ∧ u (e 1) ∈ X ∧ u (e 2) ∈ Y ∧ u (e 3) ∈ Y ∧
          ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b) := by
  classical
  let p01 := (hH (u 0) (u 1)).some.toPath
  obtain ⟨x, q2, hx, hq2, hq2_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ p01.1.support})
      (hH (u 2) (u 0)).some p01.1.start_mem_support
  let r0 : H.Walk x (u 0) := (p01.1.takeUntil x hx).reverse
  let r1 : H.Walk x (u 1) := p01.1.dropUntil x hx
  let r2 : H.Walk x (u 2) := q2.reverse
  have hr0 : r0.IsPath := (p01.2.takeUntil hx).reverse
  have hr1 : r1.IsPath := p01.2.dropUntil hx
  have hr2 : r2.IsPath := hq2.reverse
  have h01 : ∀ z, z ∈ r0.support → z ∈ r1.support → z = x := fun z h0 h1 ↦
    eq_of_mem_takeUntil_of_mem_dropUntil p01.2 hx
      (by rwa [Walk.support_reverse, List.mem_reverse] at h0) h1
  have h02 : ∀ z, z ∈ r0.support → z ∈ r2.support → z = x := fun z h0 h2 ↦
    hq2_first z (by rwa [Walk.support_reverse, List.mem_reverse] at h2)
      (p01.1.support_takeUntil_subset_support hx
        (by rwa [Walk.support_reverse, List.mem_reverse] at h0))
  have h12 : ∀ z, z ∈ r1.support → z ∈ r2.support → z = x := fun z h1 h2 ↦
    hq2_first z (by rwa [Walk.support_reverse, List.mem_reverse] at h2)
      (p01.1.support_dropUntil_subset_support hx h1)
  obtain ⟨y, q3, hy, hq3, hq3_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support})
      (hH (u 3) x).some (Or.inl r0.start_mem_support)
  by_cases hyx : y = x
  · subst hyx; left
    have hr3 : q3.reverse.IsPath := hq3.reverse
    let p : ∀ k : Fin 4, H.Walk y (u k)
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => q3.reverse
    have h3 : ∀ z, z ∈ q3.reverse.support →
        (z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support) → z = y := fun z hz hS ↦
      hq3_first z (by rwa [Walk.support_reverse, List.mem_reverse] at hz) hS
    refine ⟨y, p, fun k ↦ by fin_cases k <;> assumption, fun k l hkl z hzk hzl ↦ ?_⟩
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hkl rfl).elim | exact h01 z hzk hzl | exact h01 z hzl hzk
      | exact h02 z hzk hzl | exact h02 z hzl hzk | exact h12 z hzk hzl | exact h12 z hzl hzk
      | exact h3 z hzl (Or.inl hzk) | exact h3 z hzl (Or.inr (Or.inl hzk))
      | exact h3 z hzl (Or.inr (Or.inr hzk)) | exact h3 z hzk (Or.inl hzl)
      | exact h3 z hzk (Or.inr (Or.inl hzl)) | exact h3 z hzk (Or.inr (Or.inr hzl))
  · right
    rcases hy with hy0 | hy1 | hy2
    · obtain ⟨X, Y, hX, hY, hXY, h0, h3, h1, h2, hE⟩ :=
        split_spider_at_leg hr0 hy0 hyx h01 h02 hq3_first
      refine ⟨Equiv.swap (1 : Fin 4) 3, X, Y, hX, hY, hXY, ?_, ?_, ?_, ?_, hE⟩ <;>
        simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h1, h3, h0, h2, hE⟩ :=
        split_spider_at_leg hr1 hy1 hyx (fun z ha hb ↦ h01 z hb ha) h12
          (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h2, h3, h0, h1, hE⟩ :=
        split_spider_at_leg hr2 hy2 hyx (fun z ha hb ↦ h02 z hb ha)
          (fun z ha hb ↦ h12 z hb ha) (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]

private theorem isWagnerPlanar_of_isKuratowskiPlanar {V : Type*} {G : SimpleGraph V}
    (hK : G.IsKuratowskiPlanar) : G.IsWagnerPlanar := by
  classical
  have hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
      (fun _ ↦ Set.toFinite _)]
    · exact hK.not_isTopologicalMinor_completeBipartiteGraph_fin3
    · rintro (i | j)
      · refine (Set.ncard_le_ncard (t := Set.range Sum.inr) fun x hx ↦ ?_).trans
          (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
        rcases x with _ | j; · simp [mem_neighborSet] at hx
        · exact ⟨j, rfl⟩
      · refine (Set.ncard_le_ncard (t := Set.range Sum.inl) fun x hx ↦ ?_).trans
          (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
        rcases x with i | _; · exact ⟨i, rfl⟩
        · simp [mem_neighborSet] at hx
  refine ⟨fun h5 ↦ ?_, hnot33⟩
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff _ _).mp h5
  have hedge : ∀ (i j : Fin 5), i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := fun _ _ hij ↦ hBadj hij
  let att : ∀ (i j : Fin 5), i ≠ j → B i := fun i j hij ↦
    if _ : i < j then ⟨(hedge i j hij).choose, (hedge i j hij).choose_spec.1⟩
    else ⟨(hedge j i hij.symm).choose_spec.2.choose,
      (hedge j i hij.symm).choose_spec.2.choose_spec.1⟩
  have hatt_adj : ∀ (i j : Fin 5) (hij : i ≠ j), G.Adj (att i j hij).1 (att j i hij.symm).1 := by
    intro i j hij; dsimp [att]; split_ifs with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact (hedge i j hij).choose_spec.2.choose_spec.2
    · exact (hedge j i hij.symm).choose_spec.2.choose_spec.2.symm
    · exact (hij (le_antisymm (not_lt.mp h2) (not_lt.mp h1))).elim
  have hcase : ∀ i : Fin 5,
      ∃ (c : B i) (p : ∀ (j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk c (att i j hij)),
        (∀ j hij, (p j hij).IsPath) ∧
          ∀ j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ ≠ j₂ →
            ∀ z, z ∈ (p j₁ h₁).support → z ∈ (p j₂ h₂).support → z = c := by
    intro i
    let emb : Fin 4 ↪ Fin 5 := Fin.succAboveEmb i
    have hemb_ne : ∀ k : Fin 4, i ≠ emb k := fun k ↦ (Fin.succAbove_ne i k).symm
    rcases connected_four_terminals (hBconn i) (fun k ↦ att i (emb k) (hemb_ne k)) with
      ⟨c, p, hp_path, hp_disj⟩ | ⟨e, X, Y, hX, hY, hXY, hx0, hx1, hy2, hy3, a, haX, b, hbY, hab⟩
    · have hcongr : ∀ {j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ = j₂ →
          att i j₁ h₁ = att i j₂ h₂ := by rintro j _ _ _ rfl; rfl
      refine ⟨c, fun j hij ↦ (p (Fin.exists_succAbove_eq hij.symm).choose).copy rfl
          (hcongr (hemb_ne _) hij (Fin.exists_succAbove_eq hij.symm).choose_spec),
        fun j hij ↦ by rw [Walk.isPath_def, Walk.support_copy]; exact (hp_path _).support_nodup,
        fun j₁ j₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_⟩
      set k₁ := (Fin.exists_succAbove_eq h₁.symm).choose
      set k₂ := (Fin.exists_succAbove_eq h₂.symm).choose
      have hk₁ : emb k₁ = j₁ := (Fin.exists_succAbove_eq h₁.symm).choose_spec
      have hk₂ : emb k₂ = j₂ := (Fin.exists_succAbove_eq h₂.symm).choose_spec
      rw [Walk.support_copy] at hz₁ hz₂
      exact hp_disj k₁ k₂ (fun h ↦ hne (hk₁.symm.trans (h ▸ hk₂))) z hz₁ hz₂
    · exfalso; apply hnot33
      let X' : Set V := Subtype.val '' X; let Y' : Set V := Subtype.val '' Y
      have hXY' : Disjoint X' Y' := Set.disjoint_image_of_injective Subtype.val_injective hXY
      have hne_all : ∀ k l : Fin 4, k ≠ l → emb (e k) ≠ emb (e l) :=
        fun _ _ hkl ↦ emb.injective.ne (e.injective.ne hkl)
      let M : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl 0 => X' | Sum.inl 1 => B (emb (e 2)) | Sum.inl 2 => B (emb (e 3))
        | Sum.inr 0 => Y' | Sum.inr 1 => B (emb (e 0)) | Sum.inr 2 => B (emb (e 1))
      refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBne _ | exact ⟨a.1, ⟨a, haX, rfl⟩⟩ | exact ⟨b.1, ⟨b, hbY, rfl⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBconn _ | exact connected_induce_image_val hX
          | exact connected_induce_image_val hY
      · intro u v huv
        have hdisj_X : ∀ k : Fin 4, Disjoint X' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2
        have hdisj_Y : ∀ k : Fin 4, Disjoint Y' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2
        rcases u with r | r <;> rcases v with s | s <;> fin_cases r <;> fin_cases s
        all_goals first
          | exact (huv rfl).elim | exact hXY' | exact hXY'.symm
          | exact hdisj_X _ | exact (hdisj_X _).symm | exact hdisj_Y _ | exact (hdisj_Y _).symm
          | exact hBdisj (hne_all _ _ (by decide))
      · have hpair : ∀ (r s : Fin 3), ∃ x ∈ M (Sum.inl r), ∃ y ∈ M (Sum.inr s), G.Adj x y := by
          let hk := fun k : Fin 4 ↦ hemb_ne (e k)
          intro r s; fin_cases r <;> fin_cases s
          · exact ⟨a.1, ⟨a, haX, rfl⟩, b.1, ⟨b, hbY, rfl⟩, hab⟩
          · exact ⟨_, ⟨_, hx0, rfl⟩, _, (att _ i (hk 0).symm).2, hatt_adj i _ (hk 0)⟩
          · exact ⟨_, ⟨_, hx1, rfl⟩, _, (att _ i (hk 1).symm).2, hatt_adj i _ (hk 1)⟩
          · exact ⟨_, (att _ i (hk 2).symm).2, _, ⟨_, hy2, rfl⟩, hatt_adj _ i (hk 2).symm⟩
          · exact hBadj (hne_all 2 0 (by decide))
          · exact hBadj (hne_all 2 1 (by decide))
          · exact ⟨_, (att _ i (hk 3).symm).2, _, ⟨_, hy3, rfl⟩, hatt_adj _ i (hk 3).symm⟩
          · exact hBadj (hne_all 3 0 (by decide))
          · exact hBadj (hne_all 3 1 (by decide))
        rintro (r | r) (s | s) huv
        · simp at huv
        · exact hpair r s
        · obtain ⟨x, hx, y, hy, hxy⟩ := hpair s r; exact ⟨y, hy, x, hx, hxy.symm⟩
        · simp at huv
  apply hK.not_isTopologicalMinor_completeGraph_fin5
  let c : ∀ i : Fin 5, B i := fun i ↦ (hcase i).choose
  let p : ∀ (i j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk (c i) (att i j hij) :=
    fun i ↦ (hcase i).choose_spec.choose
  have hp_path : ∀ i j hij, (p i j hij).IsPath := fun i ↦ (hcase i).choose_spec.choose_spec.1
  have hp_disj : ∀ i j₁ j₂ h₁ h₂, j₁ ≠ j₂ →
      ∀ z, z ∈ (p i j₁ h₁).support → z ∈ (p i j₂ h₂).support → z = c i :=
    fun i ↦ (hcase i).choose_spec.choose_spec.2
  let f : Fin 5 → V := fun i ↦ (c i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have h : (c i).1 = (c j).1 := hij
    by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c i).2 (h ▸ (c j).2)
  let lift : ∀ i : Fin 5, G.induce (B i) →g G := fun _ ↦ ⟨Subtype.val, fun h ↦ h⟩
  let P : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j → G.Walk (f i) (f j) := fun i j hij ↦
    ((p i j hij).map (lift i)).append
      (.cons (hatt_adj i j hij) ((p j i hij.symm).map (lift j)).reverse)
  have hP_mem : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (P hij).support →
      (∃ hz : z ∈ B i, ⟨z, hz⟩ ∈ (p i j hij).support) ∨
        (∃ hz : z ∈ B j, ⟨z, hz⟩ ∈ (p j i hij.symm).support) := by
    intro i j hij z hz; dsimp only [P] at hz
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_reverse, List.mem_reverse, Walk.support_map, Walk.support_map,
      List.mem_map, List.mem_map] at hz
    exact hz.imp (fun ⟨t, ht, h⟩ ↦ h ▸ ⟨t.2, ht⟩) (fun ⟨t, ht, h⟩ ↦ h ▸ ⟨t.2, ht⟩)
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
  · intro i j hij; dsimp only [P]
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨((hp_path i j hij).map (f := lift i) Subtype.val_injective).support_nodup,
      (((hp_path j i hij.symm).map (f := lift j) Subtype.val_injective).reverse).support_nodup,
      fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [Walk.support_map, List.mem_map] at ha
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at hb
    rcases ha with ⟨ta, _, rfl⟩; rcases hb with ⟨tb, _, htb⟩
    exact Set.disjoint_left.mp (hBdisj hij) ta.2 ((show tb.1 = ta.1 from htb) ▸ tb.2)
  · intro i j hij w hw
    rcases hP_mem hij hw with ⟨hz, _⟩ | ⟨hz, _⟩
    · left; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
    · right; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
  · intro i₁ j₁ i₂ j₂ h₁ h₂ hne z hz₁ hz₂
    have haux : ∀ {a b c' d : Fin 5} (hab : a ≠ b) (hcd : c' ≠ d), s(a, b) ≠ s(c', d) →
        (∃ hza : z ∈ B a, ⟨z, hza⟩ ∈ (p a b hab).support) →
        (∃ hzc : z ∈ B c', ⟨z, hzc⟩ ∈ (p c' d hcd).support) → z = f a ∧ z = f c' := by
      intro a b c' d hab hcd hne' ⟨hza, hpa⟩ ⟨hzc, hpc⟩
      obtain rfl : a = c' := by
        by_contra hne_ac; exact Set.disjoint_left.mp (hBdisj hne_ac) hza hzc
      have heq := hp_disj a b d hab hcd (fun h ↦ hne' (by rw [h])) ⟨z, hza⟩ hpa hpc
      exact ⟨congrArg Subtype.val heq, congrArg Subtype.val heq⟩
    rcases hP_mem h₁ hz₁ with h1a | h1b <;> rcases hP_mem h₂ hz₂ with h2a | h2b
    · obtain ⟨e1, e2⟩ := haux h₁ h₂ hne h1a h2a; exact ⟨Or.inl e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := haux h₁ h₂.symm (by rwa [Sym2.eq_swap (a := j₂)]) h1a h2b
      exact ⟨Or.inl e1, Or.inr e2⟩
    · obtain ⟨e1, e2⟩ := haux h₁.symm h₂ (by rwa [Sym2.eq_swap (a := j₁)]) h1b h2a
      exact ⟨Or.inr e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := haux h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := j₁), Sym2.eq_swap (a := j₂)]) h1b h2b
      exact ⟨Or.inr e1, Or.inr e2⟩

end KuratowskiToWagner

/-! ### 2. Genus-Zero Planar Maps for 2-Connected Wagner-Planar Graphs -/

section TwoConnectedPlanarMap

private lemma exists_adj_in_comp_of_twoConnected {W : Type*} {K : SimpleGraph W}
    (h2 : K.IsVertexConnected 2) {x y : W} (hxy : x ≠ y)
    (u : ({x, y}ᶜ : Set W)) {s : W} (hs : s = x ∨ s = y) :
    ∃ w : ({x, y}ᶜ : Set W),
      (K.induce ({x, y}ᶜ : Set W)).connectedComponentMk w =
        (K.induce ({x, y}ᶜ : Set W)).connectedComponentMk u ∧ K.Adj w.1 s := by
  classical
  let s' : W := if s = x then y else x
  have hss' : s ≠ s' := by rcases hs with rfl | rfl <;> simp [s', hxy, hxy.symm]
  have hmem_iff : ∀ z : W, z ∈ ({x, y} : Set W) ↔ z = s ∨ z = s' := fun z ↦ by
    rcases hs with rfl | rfl <;> simp [s', hxy.symm, or_comm]
  have hwalk : ∀ {a c : W} (q : K.Walk a c), c = s → (ha : a ∉ ({x, y} : Set W)) →
      (∀ z ∈ q.support, z ≠ s') →
      ∃ w : ({x, y}ᶜ : Set W),
        (K.induce ({x, y}ᶜ : Set W)).connectedComponentMk w =
          (K.induce ({x, y}ᶜ : Set W)).connectedComponentMk ⟨a, ha⟩ ∧ K.Adj w.1 s := by
    intro a c q; induction q with
    | nil => rintro rfl ha _; exact (ha ((hmem_iff _).mpr (Or.inl rfl))).elim
    | @cons a b c hab rest ih =>
      intro hc ha hq
      by_cases hbs : b = s
      · subst hbs; exact ⟨⟨a, ha⟩, rfl, hab⟩
      · have hb : b ∉ ({x, y} : Set W) := fun h ↦
          ((hmem_iff b).mp h).elim hbs (hq b (by simp [Walk.start_mem_support]))
        have hmk := ConnectedComponent.sound (Adj.reachable
          (show (K.induce ({x, y}ᶜ : Set W)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))
        obtain ⟨w, hw, hadj⟩ := ih hc hb (fun z hz ↦ hq z (by simp [hz]))
        exact ⟨w, hw.trans hmk.symm, hadj⟩
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable u.1 s)
    (s := {s'}) (by simp) (fun h ↦ u.2 ((hmem_iff u.1).mpr (Or.inr h))) (fun h ↦ hss' h)
  exact hwalk p rfl u.2 (fun z hz hzs' ↦ hp z hz hzs')

private lemma isMinor_addEdgeGraph_induce {W : Type*} {K : SimpleGraph W}
    {x y : W} (hxy : x ≠ y) {A E : Set W}
    (hdisj : Disjoint E (A ∪ {x, y})) (hEconn : (K.induce E).Connected)
    (hxE : ∃ a ∈ E, K.Adj a x) (hyE : ∃ b ∈ E, K.Adj b y) :
    let V₁ : Set W := A ∪ {x, y}
    let x₁ : V₁ := ⟨x, Or.inr (Or.inl rfl)⟩; let y₁ : V₁ := ⟨y, Or.inr (Or.inr rfl)⟩
    IsMinor (addEdgeGraph (K.induce V₁) x₁ y₁) K := by
  classical
  intro V₁ x₁ y₁
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hxy (congrArg Subtype.val h)
  let B : V₁ → Set W := fun v ↦ if v = x₁ then insert x E else {v.1}
  have hself : ∀ v : V₁, v.1 ∈ B v := fun v ↦ by
    dsimp only [B]; split_ifs with h; · rw [h]; exact Set.mem_insert x E
    · exact Set.mem_singleton v.1
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr
    ⟨fun v ↦ ⟨v.1, hself v⟩, ?_, ?_, ?_⟩⟩
  · intro v
    by_cases hv : v = x₁
    · rw [show B v = insert x E from ite_eq_left hv]
      obtain ⟨a, haE, hax⟩ := hxE
      let : Nonempty (insert x E : Set W) := ⟨⟨x, Set.mem_insert x E⟩⟩
      have hreach : ∀ z : (insert x E : Set W),
          (K.induce (insert x E)).Reachable z ⟨x, Set.mem_insert x E⟩ := by
        rintro ⟨z, rfl | hzE⟩; · exact .rfl
        · let ι : K.induce E →g K.induce (insert x E) :=
            ⟨fun t ↦ ⟨t.1, Set.mem_insert_of_mem x t.2⟩, fun h ↦ h⟩
          exact ((hEconn ⟨z, hzE⟩ ⟨a, haE⟩).some.map ι).reachable.trans (Adj.reachable
            (show (K.induce (insert x E)).Adj ⟨a, Set.mem_insert_of_mem x haE⟩
              ⟨x, Set.mem_insert x E⟩ from hax))
      exact Connected.mk fun u w ↦ (hreach u).trans (hreach w).symm
    · rw [show B v = {v.1} from ite_eq_right hv]
      let : Nonempty ({v.1} : Set W) := ⟨⟨v.1, rfl⟩⟩
      exact Connected.mk fun a b ↦ (Subtype.ext (a.2.trans b.2.symm) : a = b) ▸ .rfl
  · intro u v huv
    have hnotE : ∀ w : V₁, w.1 ∉ E := fun w hw ↦ Set.disjoint_left.mp hdisj hw w.2
    dsimp only [B]; split_ifs with hu hv
    · exact (huv (hu.trans hv.symm)).elim
    · exact Set.disjoint_singleton_right.mpr fun h ↦ h.elim (fun h' ↦ hv (Subtype.ext h')) (hnotE v)
    · exact Set.disjoint_singleton_left.mpr fun h ↦ h.elim (fun h' ↦ hu (Subtype.ext h')) (hnotE u)
    · exact Set.disjoint_singleton.mpr fun h ↦ huv (Subtype.ext h)
  · intro u v huv
    rw [addEdgeGraph_adj_iff _ hx₁y₁] at huv
    rcases huv with hK | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u.1, hself u, v.1, hself v, hK⟩
    · obtain ⟨b, hbE, hby⟩ := hyE
      exact ⟨b, by simp [B, hbE], y, by simp [B, hx₁y₁.symm, y₁], hby⟩
    · obtain ⟨b, hbE, hby⟩ := hyE
      exact ⟨y, by simp [B, hx₁y₁.symm, y₁], b, by simp [B, hbE], hby.symm⟩

private lemma isVertexConnected_two_addEdgeGraph_induce {W : Type*} [Finite W]
    {K : SimpleGraph W} (h2 : K.IsVertexConnected 2) {x y : W} (hxy : x ≠ y) {A : Set W}
    (hAne : A.Nonempty) (hxA : x ∉ A) (hyA : y ∉ A)
    (hnoedge : ∀ a ∈ A, ∀ b, K.Adj a b → b ∈ A ∪ {x, y}) :
    let V₁ : Set W := A ∪ {x, y}
    let x₁ : V₁ := ⟨x, Or.inr (Or.inl rfl)⟩; let y₁ : V₁ := ⟨y, Or.inr (Or.inr rfl)⟩
    (addEdgeGraph (K.induce V₁) x₁ y₁).IsVertexConnected 2 := by
  classical
  intro V₁ x₁ y₁
  let G₁ := addEdgeGraph (K.induce V₁) x₁ y₁
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hxy (congrArg Subtype.val h)
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · obtain ⟨a, haA⟩ := hAne
    let f : Fin 3 → V₁ | 0 => ⟨a, Or.inl haA⟩ | 1 => x₁ | 2 => y₁
    have hfinj : Function.Injective f := fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp [f, x₁, y₁] at hv <;> first
        | rfl | exact (hxy hv).elim | exact (hxy hv.symm).elim
        | exact (hxA (hv ▸ haA)).elim | exact (hyA (hv ▸ haA)).elim
    have h3 : 3 ≤ Nat.card V₁ := by simpa using Nat.card_le_card_of_injective f hfinj
    rw [ENat.card_eq_coe_natCard]; exact_mod_cast h3
  · have hreenter : ∀ {w z : W} (r : K.Walk w z), w ∉ V₁ → z ∈ V₁ →
        ∃ (m : W) (hm : m ∈ ({x, y} : Set W)) (r' : K.Walk m z),
          r'.length < r.length ∧ ∀ v ∈ r'.support, v ∈ r.support := by
      intro w z r; induction r with
      | nil => intro hw hz; exact (hw hz).elim
      | @cons w w₂ z hww₂ rest ih =>
        intro hw hz
        by_cases hw₂ : w₂ ∈ V₁
        · exact ⟨w₂, hw₂.resolve_left fun ha ↦ hw (hnoedge w₂ ha w hww₂.symm),
            rest, Nat.lt_succ_self _, fun v hv ↦ List.mem_cons_of_mem _ hv⟩
        · obtain ⟨m, hm, r', hlen, hsub⟩ := ih hw₂ hz
          exact ⟨m, hm, r', Nat.lt_succ_of_lt hlen, fun v hv ↦ List.mem_cons_of_mem _ (hsub v hv)⟩
    let S : Set W := Subtype.val '' s
    have hS : S.encard < 2 := by rwa [Subtype.val_injective.encard_image s]
    have hnotS : ∀ {v : V₁}, v ∉ s → v.1 ∉ S := fun hv ⟨_, hu, huv⟩ ↦ hv (Subtype.ext huv ▸ hu)
    have hnot_s : ∀ {v : V₁}, v.1 ∉ S → v ∉ s := fun {v} hv hvs ↦ hv ⟨v, hvs, rfl⟩
    have hind : ∀ (n : ℕ) {u' v' : W} (a b : (sᶜ : Set V₁)) (p : K.Walk u' v'),
        u' = a.1.1 → v' = b.1.1 → p.length ≤ n → (∀ v ∈ p.support, v ∉ S) →
        (G₁.induce sᶜ).Reachable a b := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro u' v' a b p hu' hv' hlen hp
        cases p with
        | nil => exact (show a = b from Subtype.ext (Subtype.ext (hu'.symm.trans hv'))) ▸ .rfl
        | @cons _ w _ haw q =>
          subst hu' hv'; simp only [Walk.length_cons] at hlen
          have hq_av : ∀ v ∈ q.support, v ∉ S := fun v hv ↦ hp v (List.mem_cons_of_mem _ hv)
          by_cases hw : w ∈ V₁
          · have hws : (⟨w, hw⟩ : V₁) ∉ s := hnot_s (hq_av w q.start_mem_support)
            have hadj : (G₁.induce sᶜ).Adj a ⟨⟨w, hw⟩, hws⟩ :=
              (addEdgeGraph_adj_iff _ hx₁y₁ _ _).mpr (Or.inl haw)
            exact hadj.reachable.trans (ih q.length (by omega) ⟨⟨w, hw⟩, hws⟩ b q rfl rfl le_rfl
              hq_av)
          · have ha_xy := a.1.2.resolve_left fun haA ↦ hw (hnoedge a.1.1 haA w haw)
            obtain ⟨m, hm_xy, q', hq'_lt, hq'_sub⟩ := hreenter q hw b.1.2
            have hq'_av : ∀ v ∈ q'.support, v ∉ S := fun v hv ↦ hq_av v (hq'_sub v hv)
            let m' : (sᶜ : Set V₁) := ⟨⟨m, Or.inr hm_xy⟩, hnot_s (hq'_av m q'.start_mem_support)⟩
            have htail := ih q'.length (by omega) m' b q' rfl rfl le_rfl hq'_av
            by_cases ham : a.1.1 = m
            · exact (show a = m' from Subtype.ext (Subtype.ext ham)) ▸ htail
            · have hadj : (G₁.induce sᶜ).Adj a m' := by
                rw [induce_adj, addEdgeGraph_adj_iff _ hx₁y₁]
                rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_xy hm_xy
                rcases ha_xy with hax | hay <;> rcases hm_xy with hmx | hmy
                · exact (ham (hax.trans hmx.symm)).elim
                · exact Or.inr (Or.inl ⟨Subtype.ext hax, Subtype.ext hmy⟩)
                · exact Or.inr (Or.inr ⟨Subtype.ext hay, Subtype.ext hmx⟩)
                · exact (ham (hay.trans hmy.symm)).elim
              exact hadj.reachable.trans htail
    intro u v
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable u.1.1 v.1.1)
      hS (hnotS u.2) (hnotS v.2)
    exact hind p.length u v p rfl rfl le_rfl hp

private noncomputable def glueGraphIsoAddEdge {W : Type*} {K : SimpleGraph W}
    {x y : W} (hxy : x ≠ y) {C : Set W}
    (hnoedge : ∀ a ∈ C, ∀ b, K.Adj a b → b ∈ C ∪ {x, y}) :
    let V₁ : Set W := C ∪ {x, y}; let V₂ : Set W := V₁ᶜ ∪ {x, y}
    let x₁ : V₁ := ⟨x, Or.inr (Or.inl rfl)⟩; let y₁ : V₁ := ⟨y, Or.inr (Or.inr rfl)⟩
    let x₂ : V₂ := ⟨x, Or.inr (Or.inl rfl)⟩; let y₂ : V₂ := ⟨y, Or.inr (Or.inr rfl)⟩
    glueGraph (addEdgeGraph (K.induce V₁) x₁ y₁) (addEdgeGraph (K.induce V₂) x₂ y₂)
      ![x₁, y₁] ![x₂, y₂] ≃g addEdgeGraph K x y := by
  classical
  intro V₁ V₂ x₁ y₁ x₂ y₂
  let p₁ : Fin 2 → V₁ := ![x₁, y₁]; let p₂ : Fin 2 → V₂ := ![x₂, y₂]
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hxy (congrArg Subtype.val h)
  have hx₂y₂ : x₂ ≠ y₂ := fun h ↦ hxy (congrArg Subtype.val h)
  have hmem_p₂ : ∀ u : V₂, u ∈ Set.range p₂ ↔ u.1 = x ∨ u.1 = y := fun u ↦ by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_,
      fun h ↦ h.elim (fun hx ↦ ⟨0, Subtype.ext hx.symm⟩) (fun hy ↦ ⟨1, Subtype.ext hy.symm⟩)⟩
    fin_cases i
    · exact Or.inl (congrArg Subtype.val hi).symm
    · exact Or.inr (congrArg Subtype.val hi).symm
  have hinr_notV₁ : ∀ b : {u : V₂ // u ∉ Set.range p₂}, b.1.1 ∉ V₁ := fun b ↦
    b.1.2.resolve_right fun h ↦ b.2 ((hmem_p₂ b.1).mpr h)
  have hcross : ∀ (a : V₁) (b : {u : V₂ // u ∉ Set.range p₂}),
      (addEdgeGraph K x y).Adj a.1 b.1.1 ↔
        ∃ i : Fin 2, p₁ i = a ∧ (addEdgeGraph (K.induce V₂) x₂ y₂).Adj (p₂ i) b.1 := by
    intro a b
    have hb := hinr_notV₁ b
    have hbx : b.1.1 ≠ x := fun h ↦ hb (h ▸ Or.inr (Or.inl rfl))
    have hby : b.1.1 ≠ y := fun h ↦ hb (h ▸ Or.inr (Or.inr rfl))
    rw [addEdgeGraph_adj_iff _ hxy]; simp only [hbx, hby, and_false, or_false]
    refine ⟨fun hab ↦ ?_, fun ⟨i, hi, hadj⟩ ↦ ?_⟩
    · have haxy : a.1 = x ∨ a.1 = y := by
        simpa using a.2.resolve_left fun haC ↦ hb (hnoedge a.1 haC b.1.1 hab)
      rcases haxy with hax | hay
      · exact ⟨0, Subtype.ext hax.symm,
          (addEdgeGraph_adj_iff _ hx₂y₂ _ _).mpr (Or.inl (show K.Adj x b.1.1 from hax ▸ hab))⟩
      · exact ⟨1, Subtype.ext hay.symm,
          (addEdgeGraph_adj_iff _ hx₂y₂ _ _).mpr (Or.inl (show K.Adj y b.1.1 from hay ▸ hab))⟩
    · rw [addEdgeGraph_adj_iff _ hx₂y₂] at hadj
      fin_cases i <;> rcases hadj with h | ⟨_, h2⟩ | ⟨_, h2⟩ <;> first
        | exact (congrArg Subtype.val hi).symm ▸ (show K.Adj _ b.1.1 from h)
        | exact (hby (congrArg Subtype.val h2)).elim | exact (hbx (congrArg Subtype.val h2)).elim
  refine
    { toFun := Sum.elim (fun a ↦ a.1) (fun b ↦ b.1.1)
      invFun := fun w ↦ if h : w ∈ V₁ then .inl ⟨w, h⟩ else
        .inr ⟨⟨w, Or.inl h⟩, fun hr ↦ ((hmem_p₂ _).mp hr).elim
          (fun hx ↦ h ((show w = x from hx) ▸ Or.inr (Or.inl rfl)))
          (fun hy ↦ h ((show w = y from hy) ▸ Or.inr (Or.inr rfl)))⟩
      left_inv := by rintro (⟨_, hw⟩ | b); · simp [hw]
                     · simp [hinr_notV₁ b]
      right_inv := fun w ↦ by by_cases h : w ∈ V₁ <;> simp [h]
      map_rel_iff' := fun {u v} ↦ ?_ }
  rcases u with a | a <;> rcases v with b | b
  · change (addEdgeGraph K x y).Adj a.1 b.1 ↔ (addEdgeGraph (K.induce V₁) x₁ y₁).Adj a b
    rw [addEdgeGraph_adj_iff _ hxy, addEdgeGraph_adj_iff _ hx₁y₁]; simp [Subtype.ext_iff, x₁, y₁]
  · exact hcross a b
  · change (addEdgeGraph K x y).Adj a.1.1 b.1 ↔
      ∃ i : Fin 2, p₁ i = b ∧ (addEdgeGraph (K.induce V₂) x₂ y₂).Adj a.1 (p₂ i)
    rw [adj_comm, hcross b a]
    exact exists_congr fun i ↦ and_congr_right fun _ ↦ (addEdgeGraph _ _ _).adj_comm (p₂ i) a.1
  · have hax : a.1.1 ≠ x := fun h ↦ hinr_notV₁ a (h ▸ Or.inr (Or.inl rfl))
    have hay : a.1.1 ≠ y := fun h ↦ hinr_notV₁ a (h ▸ Or.inr (Or.inr rfl))
    have hax2 : a.1 ≠ x₂ := fun h ↦ hax (congrArg Subtype.val h)
    have hay2 : a.1 ≠ y₂ := fun h ↦ hay (congrArg Subtype.val h)
    change (addEdgeGraph K x y).Adj a.1.1 b.1.1 ↔ (addEdgeGraph (K.induce V₂) x₂ y₂).Adj a.1 b.1
    rw [addEdgeGraph_adj_iff _ hxy, addEdgeGraph_adj_iff _ hx₂y₂]; simp [hax, hay, hax2, hay2]

private theorem exists_isPlanarMap_of_isWagnerPlanar_of_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h2 : G.IsVertexConnected 2) :
    ∃ R : G.RotationScheme, IsPlanarMap R := by
  classical
  suffices ∀ (n : ℕ) (W : Type _) [Finite W] (K : SimpleGraph W),
      Nat.card W = n → K.IsWagnerPlanar → K.IsVertexConnected 2 →
      ∃ R : K.RotationScheme, IsPlanarMap R from this (Nat.card V) V G rfl hW h2
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ K hcard hKW hK2
    by_cases h3 : n ≤ 3
    · have hge3 : 3 ≤ Nat.card W := hK2.add_one_le_natCard
      let f : W → Fin 4 := Fin.castSucc ∘ Finite.equivFinOfCardEq (by omega : Nat.card W = 3)
      have hfinj : Function.Injective f :=
        (Fin.castSucc_injective 3).comp (Finite.equivFinOfCardEq _).injective
      obtain ⟨R', hP', -⟩ :=
        exists_isPlanarMap_deleteEdges_outside isPlanarMap_k4RotationScheme (Set.range f)
      obtain ⟨RA, hPA, -⟩ := isPlanarMap_induce_of_isolated_compl hP' (Set.range f) fun u hu w h ↦
        (deleteEdges_adj.mp h).2 ⟨u, Sym2.mem_mk_left u w, hu⟩
      let e : ((completeGraph (Fin 4)).deleteEdges {e | ∃ u ∈ e, u ∉ Set.range f}).induce
          (Set.range f) ≃g (⊤ : SimpleGraph W) :=
        { toEquiv := (Equiv.ofInjective f hfinj).symm
          map_rel_iff' := fun {a b} ↦ by
            simp only [top_adj, induce_adj, deleteEdges_adj, completeGraph_eq_top,
              Set.mem_ofPred_eq, not_exists, not_and]
            refine ⟨fun hne ↦ ⟨fun h ↦ hne (congrArg _ (Subtype.ext h)), fun u hu ↦ ?_⟩,
              fun ⟨hne, _⟩ h ↦ hne (congrArg Subtype.val ((Equiv.ofInjective f hfinj).symm.injective
                h))⟩
            exact (Sym2.mem_iff.mp hu).elim (fun h ↦ h ▸ not_not.mpr a.2)
              (fun h ↦ h ▸ not_not.mpr b.2) }
      exact ((e.isPlanarMap_mapRotationScheme (R := RA)).mpr hPA).exists_of_le le_top
    · by_cases hK3 : K.IsVertexConnected 3
      · exact exists_isPlanarMap_of_threeConnected_isWagnerPlanar hK3 hKW
      · have hge4 : 3 + 1 ≤ ENat.card W := by
          rw [ENat.card_eq_coe_natCard]; exact_mod_cast (show 4 ≤ Nat.card W by omega)
        rw [isVertexConnected_iff] at hK3; push Not at hK3
        obtain ⟨S, hS_lt3, hS_disc⟩ := hK3 hge4
        have hS_not_lt2 : ¬ S.encard < 2 := fun h ↦ hS_disc ((isVertexConnected_iff.mp hK2).2 h)
        have hS_eq2 : S.encard = 2 := by
          have hfin : S.encard ≠ ⊤ := ne_top_of_lt hS_lt3
          lift S.encard to ℕ using hfin with k; norm_cast at hS_lt3 hS_not_lt2 ⊢; omega
        obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp hS_eq2
        let H := K.induce ({x, y}ᶜ : Set W)
        have hH_not : ¬ H.Preconnected := hS_disc
        unfold Preconnected at hH_not; push Not at hH_not
        obtain ⟨u₀, v₀, huv₀⟩ := hH_not
        let compSet : ({x, y}ᶜ : Set W) → Set W := fun z₀ ↦
          {w : W | ∃ hw : w ∉ ({x, y} : Set W),
            H.connectedComponentMk ⟨w, hw⟩ = H.connectedComponentMk z₀}
        let C : Set W := compSet u₀; let C₂ : Set W := compSet v₀
        let V₁ : Set W := C ∪ {x, y}; let D : Set W := V₁ᶜ; let V₂ : Set W := D ∪ {x, y}
        have hu₀C : u₀.1 ∈ C := ⟨u₀.2, rfl⟩
        have hC₂D : C₂ ⊆ D := fun w ⟨hw, hwmk⟩ hwV₁ ↦ hwV₁.elim
          (fun ⟨_, hwu⟩ ↦ huv₀ (ConnectedComponent.exact (hwu.symm.trans hwmk))) hw
        have hv₀D : v₀.1 ∈ D := hC₂D ⟨v₀.2, rfl⟩
        have hnoedge_C : ∀ a ∈ C, ∀ b, K.Adj a b → b ∈ V₁ := fun a ⟨ha, hamk⟩ b hab ↦
          if hb : b ∈ ({x, y} : Set W) then Or.inr hb else Or.inl ⟨hb, (ConnectedComponent.sound
            (Adj.reachable (show H.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))).symm.trans hamk⟩
        have hnoedge_D : ∀ a ∈ D, ∀ b, K.Adj a b → b ∈ V₂ := fun a haD b hab ↦
          if hb : b ∈ V₁ then hb.elim (fun hbC ↦ (haD (hnoedge_C b hbC a hab.symm)).elim) Or.inr
          else Or.inl hb
        have hcomp_conn : ∀ z₀ : ({x, y}ᶜ : Set W), (K.induce (compSet z₀)).Connected := fun z₀ ↦ by
          let : Nonempty (compSet z₀) := ⟨⟨z₀.1, z₀.2, rfl⟩⟩
          have hreach : ∀ t : compSet z₀, (K.induce (compSet z₀)).Reachable ⟨z₀.1, z₀.2, rfl⟩ t :=
            fun ⟨t, _, htm⟩ ↦ by
              obtain ⟨p⟩ := ConnectedComponent.exact htm.symm
              refine ⟨(p.map (⟨Subtype.val, fun h ↦ h⟩ : H →g K)).induce _ fun w hw ↦ ?_⟩
              rw [Walk.support_map, List.mem_map] at hw
              rcases hw with ⟨q, hq, rfl⟩
              exact ⟨q.2, (ConnectedComponent.sound (p.takeUntil q hq).reachable).symm⟩
          exact Connected.mk fun a b ↦ (hreach a).symm.trans (hreach b)
        obtain ⟨ax, hax_mk, hax_adj⟩ := exists_adj_in_comp_of_twoConnected hK2 hxy u₀ (Or.inl rfl)
        obtain ⟨ay, hay_mk, hay_adj⟩ := exists_adj_in_comp_of_twoConnected hK2 hxy u₀ (Or.inr rfl)
        obtain ⟨bx, hbx_mk, hbx_adj⟩ := exists_adj_in_comp_of_twoConnected hK2 hxy v₀ (Or.inl rfl)
        obtain ⟨by_, hby_mk, hby_adj⟩ := exists_adj_in_comp_of_twoConnected hK2 hxy v₀ (Or.inr rfl)
        let x₁ : V₁ := ⟨x, Or.inr (Or.inl rfl)⟩; let y₁ : V₁ := ⟨y, Or.inr (Or.inr rfl)⟩
        let x₂ : V₂ := ⟨x, Or.inr (Or.inl rfl)⟩; let y₂ : V₂ := ⟨y, Or.inr (Or.inr rfl)⟩
        let G₁ := addEdgeGraph (K.induce V₁) x₁ y₁; let G₂ := addEdgeGraph (K.induce V₂) x₂ y₂
        have hcard_lt : ∀ {T : Set W} {z : W}, z ∉ T → Nat.card T < n := fun {T z} hz ↦ by
          rw [Nat.card_coe_set_eq, ← hcard, ← Set.ncard_univ (α := W)]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ hz (h ▸ Set.mem_univ z))
            (Set.toFinite _)
        obtain ⟨R₁, hP₁⟩ := ih _ (hcard_lt hv₀D) V₁ G₁ rfl
          (hKW.of_isMinor (isMinor_addEdgeGraph_induce hxy
            (Set.disjoint_left.mpr fun _ hw hw1 ↦ hC₂D hw hw1) (hcomp_conn v₀)
            ⟨bx.1, ⟨bx.2, hbx_mk⟩, hbx_adj⟩ ⟨by_.1, ⟨by_.2, hby_mk⟩, hby_adj⟩))
          (isVertexConnected_two_addEdgeGraph_induce hK2 hxy ⟨u₀.1, hu₀C⟩
            (fun ⟨hx, _⟩ ↦ hx (Or.inl rfl)) (fun ⟨hy, _⟩ ↦ hy (Or.inr rfl)) hnoedge_C)
        obtain ⟨R₂, hP₂⟩ := ih _ (hcard_lt (fun h : u₀.1 ∈ V₂ ↦
            h.elim (fun hD ↦ hD (Or.inl hu₀C)) u₀.2)) V₂ G₂ rfl
          (hKW.of_isMinor (isMinor_addEdgeGraph_induce hxy
            (Set.disjoint_left.mpr fun _ hw hw2 ↦
              hw2.elim (fun hD ↦ hD (Or.inl hw)) (fun hxy' ↦ hw.1 hxy'))
            (hcomp_conn u₀) ⟨ax.1, ⟨ax.2, hax_mk⟩, hax_adj⟩ ⟨ay.1, ⟨ay.2, hay_mk⟩, hay_adj⟩))
          (isVertexConnected_two_addEdgeGraph_induce hK2 hxy ⟨v₀.1, hv₀D⟩
            (fun h ↦ h (Or.inr (Or.inl rfl))) (fun h ↦ h (Or.inr (Or.inr rfl))) hnoedge_D)
        let p₁ : Fin 2 → V₁ := ![x₁, y₁]; let p₂ : Fin 2 → V₂ := ![x₂, y₂]
        have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hxy (congrArg Subtype.val h)
        have hx₂y₂ : x₂ ≠ y₂ := fun h ↦ hxy (congrArg Subtype.val h)
        have hp₁_inj : Function.Injective p₁ := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [p₁, hx₁y₁.symm]
        have hp₂_inj : Function.Injective p₂ := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [p₂, hx₂y₂.symm]
        have hp₁_adj : ∀ i j : Fin 2, G₁.Adj (p₁ i) (p₁ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
          fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [p₁, G₁, addEdgeGraph_adj_iff _ hx₁y₁]
        have hp₂_adj : ∀ i j : Fin 2, G₂.Adj (p₂ i) (p₂ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
          fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [p₂, G₂, addEdgeGraph_adj_iff _ hx₂y₂]
        have hPglue := glueRot_isPlanarMap hP₁ hP₂ (m := 1) le_rfl hp₁_inj hp₂_inj hp₁_adj hp₂_adj
          (fun i hi ↦ by omega) (fun i hi ↦ by omega)
        exact (((glueGraphIsoAddEdge hxy hnoedge_C).isPlanarMap_mapRotationScheme).mpr
          hPglue).exists_of_le le_sup_left

end TwoConnectedPlanarMap

/-! ### 3. Public Genus-Zero Dart Rotation Bridge -/

/-- Every finite `2`-vertex-connected Kuratowski-planar simple graph admits a genus-zero
combinatorial dart rotation `rot : Equiv.Perm G.Dart`: `rot` preserves dart tails, acts
transitively on outgoing darts at each vertex, and its face permutation `rot * dartSymmPerm G`
satisfies Euler's formula `|V| - |E(G)| + |F| = 2`. -/
theorem exists_genusZero_rot_of_isKuratowskiPlanar_of_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hK : G.IsKuratowskiPlanar) (h2 : G.IsVertexConnected 2) :
    ∃ rot : Equiv.Perm G.Dart,
      (∀ d : G.Dart, (rot d).fst = d.fst) ∧
      (∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂) ∧
      (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
        (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (rot * dartSymmPerm G))) : ℤ) = 2 := by
  obtain ⟨R, hP⟩ := exists_isPlanarMap_of_isWagnerPlanar_of_isVertexConnected_two
    (isWagnerPlanar_of_isKuratowskiPlanar hK) h2
  have hconn : G.Connected := h2.connected (by decide)
  have hiso : isoCount G = 0 := by
    have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard
    have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact @Nat.card_of_isEmpty _ ⟨fun ⟨v, hv⟩ ↦ by
      obtain ⟨u, huv⟩ := exists_ne v
      cases (hconn v u).some with | nil => exact huv rfl | cons hadj _ => exact hv _ hadj⟩
  have hcomp : compCount G = 1 := by
    have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hconn.nonempty.some⟩
    have _ : Subsingleton G.ConnectedComponent := ⟨fun c₁ c₂ ↦ ConnectedComponent.ind
      (fun u ↦ ConnectedComponent.ind (fun v ↦ ConnectedComponent.sound (hconn u v)) c₂) c₁⟩
    exact Nat.card_unique
  have hfp : R.facePerm = R.rot * dartSymmPerm G := rfl
  refine ⟨R.rot, R.fst_rot, fun _ _ h ↦ R.sameCycle_of_fst_eq h, ?_⟩
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
    ((permOrbitCount R.facePerm + isoCount G : ℕ) : ℤ) = 2 * (compCount G : ℤ) at hP
  rw [permOrbitCount_def, hfp, hiso, add_zero, hcomp] at hP
  omega

/-- Non-vacuity witness: the complete graph $K_4$ on `Fin 4` is Kuratowski-planar and
`2`-vertex-connected, and therefore admits a genus-zero combinatorial dart rotation. -/
theorem exists_genusZero_rot_completeGraph_fin4 :
    ∃ rot : Equiv.Perm (completeGraph (Fin 4)).Dart,
      (∀ d : (completeGraph (Fin 4)).Dart, (rot d).fst = d.fst) ∧
      (∀ d₁ d₂ : (completeGraph (Fin 4)).Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂) ∧
      (Nat.card (Fin 4) : ℤ) - (Nat.card (completeGraph (Fin 4)).edgeSet : ℤ) +
        (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
          (rot * dartSymmPerm (completeGraph (Fin 4))))) : ℤ) = 2 := by
  refine exists_genusZero_rot_of_isKuratowskiPlanar_of_isVertexConnected_two
    isKuratowskiPlanar_completeGraph_fin_four ?_
  rw [completeGraph_eq_top, isVertexConnected_top_iff]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  norm_num

end Papers.arxiv_2312_09999
