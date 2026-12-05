module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, Nathaniel Harms,
   George B. Mertzios, Viktor Zamaraev, "Graphs with minimum fractional domatic number",
   arXiv:2302.11668, https://arxiv.org/abs/2302.11668. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11668.Dumbbells

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# $C_4$-Dumbbell Configurations

Explicit fractional dominating configurations for $(C_4, C_4)$-dumbbells and $(C_4, H)$-dumbbells,
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11668.admitsConfig_seven_three_of_isDumbbell_cycleGraph_four`: every
  `(C₄, C₄)`-dumbbell admits a `(7, 3)`-configuration.
- `Papers.arxiv_2302_11668.admitsConfig_of_isDumbbell_cycleGraph_four_left`: if `G` is a
  `(C₄, H)`-dumbbell and `H` admits a `(2k + 1, k)`-configuration (`k ≥ 3`), then so does `G`.
- `Papers.arxiv_2302_11668.admitsConfig_of_isDumbbell_cycleGraph_four_right`: symmetric
  right-plate version.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 3.1:
  - `\label{lem:C4C4dumbbell}` and `\label{tab:C4C4}`:
    `admitsConfig_seven_three_of_isDumbbell_cycleGraph_four`.
  - `\label{lem:C4Hdumbbell}`: `admitsConfig_of_isDumbbell_cycleGraph_four_left`,
    `admitsConfig_of_isDumbbell_cycleGraph_four_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11668

open SimpleGraph

private noncomputable def handleModFinset {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (α : ℕ) : Finset V := by
  classical
  exact ((Finset.univ : Finset (Fin p.support.length)).filter
    fun j ↦ (j.1 + 1) % 3 = α).image fun j ↦ p.support[j.1]

private lemma mem_handleModFinset_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (j : Fin p.support.length) (α : ℕ) :
    p.support[j.1] ∈ handleModFinset p α ↔ (j.1 + 1) % 3 = α := by
  classical
  simp only [handleModFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun h ↦ ⟨j, h, rfl⟩⟩
  have hij : i.1 = j.1 := hp.support_nodup.getElem_inj_iff.mp heq
  exact hij ▸ hi

private lemma disjoint_handleModFinset {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {α β : ℕ} (hne : α ≠ β) :
    Disjoint (handleModFinset p α) (handleModFinset p β) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwα hwβ
  simp only [handleModFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hwα
  obtain ⟨j, hjα, rfl⟩ := hwα
  rw [mem_handleModFinset_getElem hp j β] at hwβ
  exact hne (hjα.symm.trans hwβ)

private lemma coe_union_handleModFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    ((handleModFinset p 0 ∪ handleModFinset p 1 ∪ handleModFinset p 2 : Finset V) : Set V) =
      p.toSubgraph.verts := by
  ext w
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Walk.mem_verts_toSubgraph,
    List.mem_iff_getElem]
  constructor
  · have hsub : ∀ α, ∀ z ∈ handleModFinset p α, ∃ i : ℕ, ∃ hi : i < p.support.length,
        p.support[i] = z := by
      intro α z hz
      simp only [handleModFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz
      obtain ⟨j, -, rfl⟩ := hz
      exact ⟨j.1, j.2, rfl⟩
    rintro ((h | h) | h) <;> exact hsub _ w h
  · rintro ⟨i, hi, rfl⟩
    let j : Fin p.support.length := ⟨i, hi⟩
    have hmem : ∀ α, (j.1 + 1) % 3 = α → p.support[i] ∈ handleModFinset p α := by
      intro α hα
      simp only [handleModFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hα, rfl⟩
    have hmod : (j.1 + 1) % 3 = 0 ∨ (j.1 + 1) % 3 = 1 ∨ (j.1 + 1) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    exacts [Or.inl (Or.inl (hmem 0 h0)), Or.inl (Or.inr (hmem 1 h1)), Or.inr (hmem 2 h2)]

private lemma start_mem_handleModFinset {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∈ handleModFinset p 1 := by
  have hpos : 0 < p.support.length := by rw [Walk.length_support]; omega
  have h0 : p.support[0] = u := by cases p <;> rfl
  have hm := (mem_handleModFinset_getElem hp ⟨0, hpos⟩ 1).mpr rfl
  rwa [h0] at hm

private lemma end_mem_handleModFinset {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    v ∈ handleModFinset p (p.support.length % 3) := by
  have hpos : 0 < p.support.length := by rw [Walk.length_support]; omega
  let j : Fin p.support.length := ⟨p.support.length - 1, by omega⟩
  have hj : p.support[j.1] = v := by
    have := p.getLast_support
    rwa [List.getLast_eq_getElem] at this
  have hmod : (j.1 + 1) % 3 = p.support.length % 3 := by
    change (p.support.length - 1 + 1) % 3 = p.support.length % 3
    rw [Nat.sub_add_cancel hpos]
  have hm := (mem_handleModFinset_getElem hp j (p.support.length % 3)).mpr hmod
  rwa [hj] at hm

private lemma adj_support_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i + 1 < p.support.length),
      G.Adj p.support[i] p.support[i + 1]
  | _, _, Walk.nil, i, hi => by simp at hi
  | _, _, @Walk.cons _ _ _ w _ hadj p', 0, _ => by
    have h0 : p'.support[0]'(by rw [Walk.length_support]; omega) = w := by cases p' <;> rfl
    simpa [h0] using hadj
  | _, _, Walk.cons _ p', i + 1, hi => by
    simp only [Walk.support_cons, List.length_cons] at hi
    exact adj_support_succ p' i (by omega)

private lemma dom_handle_mod {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (α : ℕ) (hα : α < 3) {S : Finset V}
    (hR : handleModFinset p α ⊆ S)
    (hu : α = 0 → u ∈ G.setClosedNeighborSet S)
    (hv : (p.support.length + 1) % 3 = α → v ∈ G.setClosedNeighborSet S) :
    ∀ w ∈ p.support, w ∈ G.setClosedNeighborSet S := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  let j : Fin p.support.length := ⟨i, hi⟩
  by_cases h1 : (i + 1) % 3 = α
  · rw [G.mem_setClosedNeighborSet]
    exact Or.inl (Finset.mem_coe.mpr (hR ((mem_handleModFinset_getElem hp j α).mpr h1)))
  · by_cases h2 : (i + 2) % 3 = α
    · by_cases hlast : i + 1 = p.support.length
      · have hveq : p.support[i] = v := by
          have := p.getLast_support
          rw [List.getLast_eq_getElem] at this
          convert this using 2; omega
        rw [hveq]
        exact hv (by omega)
      · have hi' : i + 1 < p.support.length := by omega
        have hmem : p.support[i + 1] ∈ S :=
          hR ((mem_handleModFinset_getElem hp ⟨i + 1, hi'⟩ α).mpr h2)
        rw [G.mem_setClosedNeighborSet]
        exact Or.inr ⟨p.support[i + 1], Finset.mem_coe.mpr hmem, (adj_support_succ p i hi').symm⟩
    · have h0 : i % 3 = α := by omega
      by_cases hi0 : i = 0
      · subst hi0
        have hu_eq : p.support[0] = u := by cases p <;> rfl
        rw [hu_eq]
        exact hu (by omega)
      · have hi' : i - 1 < p.support.length := by omega
        have hmem : p.support[i - 1] ∈ S :=
          hR ((mem_handleModFinset_getElem hp ⟨i - 1, hi'⟩ α).mpr
            (by change (i - 1 + 1) % 3 = α; omega))
        have hadj : G.Adj p.support[i - 1] p.support[i] := by
          convert adj_support_succ p (i - 1) (by omega) using 2; omega
        rw [G.mem_setClosedNeighborSet]
        exact Or.inr ⟨p.support[i - 1], Finset.mem_coe.mpr hmem, hadj⟩

private def fin4ShiftIso (i₀ : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight (-i₀)
  map_rel_iff' := by
    intro a b
    fin_cases i₀ <;> fin_cases a <;> fin_cases b <;> decide

private lemma exists_c4_plate_verts {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (he : Nonempty (H.coe ≃g cycleGraph 4)) {d : V} (hd : d ∈ H.verts) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      H.verts \ {d} = {a, b, c} ∧
      G.Adj a b ∧ G.Adj a c ∧ G.Adj d b ∧ G.Adj d c := by
  obtain ⟨iso₀⟩ := he
  let i₀ : Fin 4 := iso₀ ⟨d, hd⟩
  let iso : H.coe ≃g cycleGraph 4 := iso₀.trans (fin4ShiftIso i₀)
  have hd_zero : iso.symm 0 = ⟨d, hd⟩ := by
    apply iso.injective
    simp [iso, i₀, fin4ShiftIso]
  let b : V := (iso.symm 1).1
  let a : V := (iso.symm 2).1
  let c : V := (iso.symm 3).1
  have hinj : ∀ i j : Fin 4, (iso.symm i).1 = (iso.symm j).1 → i = j :=
    fun i j h ↦ iso.symm.injective (Subtype.ext h)
  have hadj_c4 : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (iso.symm i).1 (iso.symm j).1 :=
    fun i j hij ↦ H.adj_sub ((iso.symm.map_rel_iff).mpr hij)
  refine ⟨a, b, c, fun h ↦ absurd (hinj 2 1 h) (by decide),
    fun h ↦ absurd (hinj 2 3 h) (by decide), fun h ↦ absurd (hinj 1 3 h) (by decide),
    ?_, hadj_c4 2 1 (by decide), hadj_c4 2 3 (by decide), ?_, ?_⟩
  · ext w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hw, hwd⟩
      have hw_eq : (iso.symm (iso ⟨w, hw⟩)).1 = w :=
        congrArg Subtype.val (iso.symm_apply_apply ⟨w, hw⟩)
      have hj0 : iso ⟨w, hw⟩ ≠ 0 := fun h0 ↦
        hwd (by rw [← hw_eq, h0, hd_zero])
      have hc : ∀ k : Fin 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3 := by decide
      rcases hc (iso ⟨w, hw⟩) hj0 with h | h | h
      · exact Or.inr (Or.inl (by rw [← hw_eq, h]))
      · exact Or.inl (by rw [← hw_eq, h])
      · exact Or.inr (Or.inr (by rw [← hw_eq, h]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨(iso.symm 2).2, fun h ↦
          absurd (hinj 2 0 (h.trans (congrArg Subtype.val hd_zero).symm)) (by decide)⟩
      · exact ⟨(iso.symm 1).2, fun h ↦
          absurd (hinj 1 0 (h.trans (congrArg Subtype.val hd_zero).symm)) (by decide)⟩
      · exact ⟨(iso.symm 3).2, fun h ↦
          absurd (hinj 3 0 (h.trans (congrArg Subtype.val hd_zero).symm)) (by decide)⟩
  · have h01 : G.Adj (iso.symm 0).1 b := hadj_c4 0 1 (by decide)
    rwa [hd_zero] at h01
  · have h03 : G.Adj (iso.symm 0).1 c := hadj_c4 0 3 (by decide)
    rwa [hd_zero] at h03

private lemma dom_c4_diff {V : Type*} {G : SimpleGraph V} {a b c d : V} {P : Set V}
    (hP : P = {a, b, c}) (hab : G.Adj a b) (hac : G.Adj a c) (hdb : G.Adj d b) (hdc : G.Adj d c)
    {S : Set V} (hS : a ∈ S ∨ (b ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ d ∈ S) ∨ (c ∈ S ∧ d ∈ S)) :
    ∀ w ∈ P, w ∈ G.setClosedNeighborSet S := by
  rw [hP]
  rintro w (rfl | rfl | rfl) <;> rw [G.mem_setClosedNeighborSet]
  · rcases hS with ha | ⟨hb, -⟩ | ⟨hb, -⟩ | ⟨hc, -⟩
    exacts [Or.inl ha, Or.inr ⟨b, hb, hab.symm⟩, Or.inr ⟨b, hb, hab.symm⟩, Or.inr ⟨c, hc, hac.symm⟩]
  · rcases hS with ha | ⟨hb, -⟩ | ⟨hb, -⟩ | ⟨-, hd⟩
    exacts [Or.inr ⟨a, ha, hab⟩, Or.inl hb, Or.inl hb, Or.inr ⟨d, hd, hdb⟩]
  · rcases hS with ha | ⟨-, hc⟩ | ⟨-, hd⟩ | ⟨hc, -⟩
    exacts [Or.inr ⟨a, ha, hac⟩, Or.inl hc, Or.inr ⟨d, hd, hdc⟩, Or.inl hc]

private lemma dom_c4_end {V : Type*} {G : SimpleGraph V} {b c d : V}
    (hdb : G.Adj d b) (hdc : G.Adj d c) {S : Set V} (hS : d ∈ S ∨ b ∈ S ∨ c ∈ S) :
    d ∈ G.setClosedNeighborSet S := by
  rw [G.mem_setClosedNeighborSet]
  rcases hS with hd | hb | hc
  exacts [Or.inl hd, Or.inr ⟨b, hb, hdb.symm⟩, Or.inr ⟨c, hc, hdc.symm⟩]

private lemma isDominatingSet_of_oriented_parts {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} {u v : V} {p : G.Walk u v}
    (hunion : (H₁.verts \ {u}) ∪ p.toSubgraph.verts ∪ (H₂.verts \ {v}) = Set.univ)
    {S : Set V}
    (h₁ : ∀ w ∈ H₁.verts \ {u}, w ∈ G.setClosedNeighborSet S)
    (hp : ∀ w ∈ p.support, w ∈ G.setClosedNeighborSet S)
    (h₂ : ∀ w ∈ H₂.verts \ {v}, w ∈ G.setClosedNeighborSet S) :
    G.IsDominatingSet S := by
  rw [G.isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
  intro w
  have hw : w ∈ (H₁.verts \ {u}) ∪ p.toSubgraph.verts ∪ (H₂.verts \ {v}) :=
    hunion.symm ▸ Set.mem_univ w
  rcases hw with (hw₁ | hwp) | hw₂
  exacts [h₁ w hw₁, hp w (p.mem_verts_toSubgraph.mp hwp), h₂ w hw₂]

private lemma setClosedNeighborSet_subset_of_subset {V : Type*} {G : SimpleGraph V}
    {S T : Set V} (h : S ⊆ T) :
    G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet T := by
  intro w hw
  rw [G.mem_setClosedNeighborSet] at hw ⊢
  rcases hw with hwS | ⟨y, hyS, hadj⟩
  · exact Or.inl (h hwS)
  · exact Or.inr ⟨y, h hyS, hadj⟩

private lemma mem_seven_multiset {α : Type*} {x a b c d e f g : α}
    (h : x ∈ ({a, b, c, d, e, f, g} : Multiset α)) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f ∨ x = g := by
  simpa [or_assoc] using h

/-- Every `(C₄, C₄)`-dumbbell admits a `(7, 3)`-configuration. -/
theorem admitsConfig_seven_three_of_isDumbbell_cycleGraph_four
    {V : Type*} {G : SimpleGraph V}
    (hd : IsDumbbell G (cycleGraph 4) (cycleGraph 4)) :
    AdmitsConfig G 7 3 := by
  classical
  obtain ⟨H₁, H₂, hdumb, he₁, he₂⟩ := hd
  obtain ⟨u, v, p, hsub, hsup, hbin, hH₁_p, hH₂_p, hdisj⟩ :=
    (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mp hdumb
  have hparts := disjoint_parts_of_oriented hsub hsup hH₁_p hH₂_p hdisj
  have hu₁ : u ∈ H₁.verts := (hH₁_p.symm.subset rfl).1
  have hv₂ : v ∈ H₂.verts := (hH₂_p.symm.subset rfl).1
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hH₁_diff, hab, hac, hub, huc⟩ :=
    exists_c4_plate_verts he₁ hu₁
  obtain ⟨g, e, f, hge_ne, hgf_ne, hef_ne, hH₂_diff, hge, hgf, hve, hvf⟩ :=
    exists_c4_plate_verts he₂ hv₂
  let R := handleModFinset p
  have hu_R1 : u ∈ R 1 := start_mem_handleModFinset hbin.1
  have hv_Rmod : v ∈ R (p.support.length % 3) := end_mem_handleModFinset hbin.1
  have hdisj_R01 : Disjoint (R 0) (R 1) := disjoint_handleModFinset hbin.1 (by decide)
  have hdisj_R02 : Disjoint (R 0) (R 2) := disjoint_handleModFinset hbin.1 (by decide)
  have hdisj_R12 : Disjoint (R 1) (R 2) := disjoint_handleModFinset hbin.1 (by decide)
  have hR_union : ((R 0 ∪ R 1 ∪ R 2 : Finset V) : Set V) = p.toSubgraph.verts :=
    coe_union_handleModFinset p
  have hdisj_12 : Disjoint (H₁.verts \ {u}) (H₂.verts \ {v}) :=
    hparts.2.2.1.mono_right Set.sdiff_subset
  have h9 : ∀ z : V,
      (z = a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z = b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z = c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∈ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∈ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∈ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z = e ∧ z ≠ f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z = f ∧ z ≠ g) ∨
      (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 ∧ z ≠ e ∧ z ≠ f ∧ z = g) := by
    intro z
    have hz_all : z ∈ (H₁.verts \ {u}) ∪ p.toSubgraph.verts ∪ (H₂.verts \ {v}) :=
      hparts.2.2.2.2.symm ▸ Set.mem_univ z
    have hnot_P_of_1 : z ∈ H₁.verts \ {u} → z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 := fun hz₁ ↦ by
      have hnot : z ∉ ((R 0 ∪ R 1 ∪ R 2 : Finset V) : Set V) :=
        hR_union.symm ▸ Set.disjoint_left.mp hparts.1 hz₁
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hnot
      exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩
    have hnot_2_of_1 : z ∈ H₁.verts \ {u} → z ≠ e ∧ z ≠ f ∧ z ≠ g := fun hz₁ ↦ by
      have hnot : z ∉ ({g, e, f} : Set V) := hH₂_diff ▸ Set.disjoint_left.mp hdisj_12 hz₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact ⟨hnot.2.1, hnot.2.2, hnot.1⟩
    have hnot_1_of_P : z ∈ p.toSubgraph.verts → z ≠ a ∧ z ≠ b ∧ z ≠ c := fun hzp ↦ by
      have hnot : z ∉ ({a, b, c} : Set V) := hH₁_diff ▸ Set.disjoint_right.mp hparts.1 hzp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have hnot_2_of_P : z ∈ p.toSubgraph.verts → z ≠ e ∧ z ≠ f ∧ z ≠ g := fun hzp ↦ by
      have hnot : z ∉ ({g, e, f} : Set V) := hH₂_diff ▸ Set.disjoint_right.mp hparts.2.1 hzp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact ⟨hnot.2.1, hnot.2.2, hnot.1⟩
    have hnot_1_of_2 : z ∈ H₂.verts \ {v} → z ≠ a ∧ z ≠ b ∧ z ≠ c := fun hz₂ ↦ by
      have hnot : z ∉ ({a, b, c} : Set V) := hH₁_diff ▸ Set.disjoint_right.mp hdisj_12 hz₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have hnot_P_of_2 : z ∈ H₂.verts \ {v} → z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2 := fun hz₂ ↦ by
      have hnot : z ∉ ((R 0 ∪ R 1 ∪ R 2 : Finset V) : Set V) :=
        hR_union.symm ▸ Set.disjoint_left.mp hparts.2.1 hz₂
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hnot
      exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩
    rcases hz_all with (hz₁ | hzp) | hz₂
    · have hP := hnot_P_of_1 hz₁
      have h2 := hnot_2_of_1 hz₁
      have hz₁' : z = a ∨ z = b ∨ z = c := by simpa [hH₁_diff] using hz₁
      rcases hz₁' with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hab_ne, hac_ne, hP.1, hP.2.1, hP.2.2, h2.1, h2.2.1, h2.2.2⟩
      · exact Or.inr (Or.inl ⟨hab_ne.symm, rfl, hbc_ne, hP.1, hP.2.1, hP.2.2, h2.1, h2.2.1, h2.2.2⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨hac_ne.symm, hbc_ne.symm, rfl, hP.1, hP.2.1, hP.2.2, h2.1, h2.2.1, h2.2.2⟩))
    · have h1 := hnot_1_of_P hzp
      have h2 := hnot_2_of_P hzp
      have hzp' : z ∈ R 0 ∨ z ∈ R 1 ∨ z ∈ R 2 := by rw [← hR_union] at hzp; simpa using hzp
      rcases hzp' with hz0 | hz1 | hz2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, h1.2.1, h1.2.2, hz0,
          Finset.disjoint_left.mp hdisj_R01 hz0, Finset.disjoint_left.mp hdisj_R02 hz0,
          h2.1, h2.2.1, h2.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, h1.2.1, h1.2.2,
          Finset.disjoint_right.mp hdisj_R01 hz1, hz1, Finset.disjoint_left.mp hdisj_R12 hz1,
          h2.1, h2.2.1, h2.2.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, h1.2.1, h1.2.2,
          Finset.disjoint_right.mp hdisj_R02 hz2, Finset.disjoint_right.mp hdisj_R12 hz2, hz2,
          h2.1, h2.2.1, h2.2.2⟩)))))
    · have h1 := hnot_1_of_2 hz₂
      have hP := hnot_P_of_2 hz₂
      have hz₂' : z = g ∨ z = e ∨ z = f := by simpa [hH₂_diff] using hz₂
      rcases hz₂' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h1.1, h1.2.1, h1.2.2, hP.1, hP.2.1, hP.2.2, hge_ne, hgf_ne, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h1.1, h1.2.1, h1.2.2, hP.1, hP.2.1, hP.2.2, rfl, hef_ne, hge_ne.symm⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h1.1, h1.2.1, h1.2.2, hP.1, hP.2.1, hP.2.2, hef_ne.symm, rfl, hgf_ne.symm⟩)))))))
  have hdom_mk : ∀ S : Finset V,
      (a ∈ S ∨ (b ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ u ∈ S) ∨ (c ∈ S ∧ u ∈ S)) →
      (∀ w ∈ p.support, w ∈ G.setClosedNeighborSet S) →
      (g ∈ S ∨ (e ∈ S ∧ f ∈ S) ∨ (e ∈ S ∧ v ∈ S) ∨ (f ∈ S ∧ v ∈ S)) →
      G.IsDominatingSet S :=
    fun S hL hP hR' ↦ isDominatingSet_of_oriented_parts hparts.2.2.2.2
      (dom_c4_diff hH₁_diff hab hac hub huc (by simpa using hL)) hP
      (dom_c4_diff hH₂_diff hge hgf hve hvf (by simpa using hR'))
  have hmod3 : p.support.length % 3 = 0 ∨ p.support.length % 3 = 1 ∨
      p.support.length % 3 = 2 := by omega
  rcases hmod3 with hs0 | hs1 | hs2
  · have hv_R0 : v ∈ R 0 := hs0 ▸ hv_Rmod
    let S₁ : Finset V := R 0 ∪ {b, c, e}
    let S₂ : Finset V := R 0 ∪ R 1 ∪ {c, f}
    let S₃ : Finset V := R 0 ∪ R 1 ∪ {b, e}
    let S₄ : Finset V := R 1 ∪ {b, e, f}
    let S₅ : Finset V := R 2 ∪ {a, g}
    refine ⟨{S₁, S₂, S₃, S₄, S₅, S₅, S₅}, ⟨by decide, by simp, fun S hS ↦ ?_, fun z ↦ ?_⟩⟩
    · rcases mem_seven_multiset hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdom_mk S₁ (Or.inr (Or.inl ⟨by simp [S₁], by simp [S₁]⟩))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inl (by simp [S₁])))) (by omega))
          (Or.inr (Or.inr (Or.inl ⟨by simp [S₁], by simp [S₁, hv_R0]⟩)))
      · exact hdom_mk S₂ (Or.inr (Or.inr (Or.inr ⟨by simp [S₂], by simp [S₂, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hx))
            (by omega) (fun _ ↦ dom_c4_end hve hvf (Or.inl (by simp [S₂, hv_R0]))))
          (Or.inr (Or.inr (Or.inr ⟨by simp [S₂], by simp [S₂, hv_R0]⟩)))
      · exact hdom_mk S₃ (Or.inr (Or.inr (Or.inl ⟨by simp [S₃], by simp [S₃, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hx))
            (by omega) (fun _ ↦ dom_c4_end hve hvf (Or.inl (by simp [S₃, hv_R0]))))
          (Or.inr (Or.inr (Or.inl ⟨by simp [S₃], by simp [S₃, hv_R0]⟩)))
      · exact hdom_mk S₄ (Or.inr (Or.inr (Or.inl ⟨by simp [S₄], by simp [S₄, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (fun _ ↦ dom_c4_end hve hvf (Or.inr (Or.inl (by simp [S₄])))))
          (Or.inr (Or.inl ⟨by simp [S₄], by simp [S₄]⟩))
      all_goals
        exact hdom_mk S₅ (Or.inl (by simp [S₅]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inl (by simp [S₅]))
    · rcases h9 z with ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, rfl, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, rfl, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, rfl, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
      · simp [S₁, S₂, S₃, S₄, S₅, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8]
  · have hv_R1 : v ∈ R 1 := hs1 ▸ hv_Rmod
    let S₁ : Finset V := R 0 ∪ {a, c, g}
    let S₂ : Finset V := R 0 ∪ {b, c, g}
    let S₃ : Finset V := R 1 ∪ {b, g}
    let S₄ : Finset V := R 1 ∪ {c, e}
    let S₅ : Finset V := R 1 ∪ {b, f}
    let S₆ : Finset V := R 2 ∪ {a, e, f}
    refine ⟨{S₁, S₂, S₃, S₄, S₅, S₆, S₆}, ⟨by decide, by simp, fun S hS ↦ ?_, fun z ↦ ?_⟩⟩
    · rcases mem_seven_multiset hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdom_mk S₁ (Or.inl (by simp [S₁]))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inr (by simp [S₁])))) (by omega))
          (Or.inl (by simp [S₁]))
      · exact hdom_mk S₂ (Or.inr (Or.inl ⟨by simp [S₂], by simp [S₂]⟩))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inl (by simp [S₂])))) (by omega))
          (Or.inl (by simp [S₂]))
      · exact hdom_mk S₃ (Or.inr (Or.inr (Or.inl ⟨by simp [S₃], by simp [S₃, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inl (by simp [S₃]))
      · exact hdom_mk S₄ (Or.inr (Or.inr (Or.inr ⟨by simp [S₄], by simp [S₄, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inr (Or.inr (Or.inl ⟨by simp [S₄], by simp [S₄, hv_R1]⟩)))
      · exact hdom_mk S₅ (Or.inr (Or.inr (Or.inl ⟨by simp [S₅], by simp [S₅, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inr (Or.inr (Or.inr ⟨by simp [S₅], by simp [S₅, hv_R1]⟩)))
      all_goals
        exact hdom_mk S₆ (Or.inl (by simp [S₆]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (fun _ ↦ dom_c4_end hve hvf (Or.inr (Or.inl (by simp [S₆])))))
          (Or.inr (Or.inl ⟨by simp [S₆], by simp [S₆]⟩))
    · rcases h9 z with ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, rfl, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, rfl, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, rfl, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h3, h4, h5, h6, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h3, h4, h5, h6, h7, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, S₆, h1, h2, h3, h4, h5, h6, h7, h8]
  · have hv_R2 : v ∈ R 2 := hs2 ▸ hv_Rmod
    let S₁ : Finset V := R 0 ∪ {a, c, e, f}
    let S₂ : Finset V := R 1 ∪ {b, g}
    let S₃ : Finset V := R 1 ∪ {c, g}
    let S₄ : Finset V := R 2 ∪ {a, e}
    let S₅ : Finset V := R 2 ∪ {b, c, f}
    refine ⟨{S₁, S₂, S₂, S₃, S₄, S₄, S₅}, ⟨by decide, by simp, fun S hS ↦ ?_, fun z ↦ ?_⟩⟩
    · rcases mem_seven_multiset hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdom_mk S₁ (Or.inl (by simp [S₁]))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inr (by simp [S₁]))))
            (fun _ ↦ dom_c4_end hve hvf (Or.inr (Or.inl (by simp [S₁])))))
          (Or.inr (Or.inl ⟨by simp [S₁], by simp [S₁]⟩))
      · exact hdom_mk S₂ (Or.inr (Or.inr (Or.inl ⟨by simp [S₂], by simp [S₂, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inl (by simp [S₂]))
      · exact hdom_mk S₂ (Or.inr (Or.inr (Or.inl ⟨by simp [S₂], by simp [S₂, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inl (by simp [S₂]))
      · exact hdom_mk S₃ (Or.inr (Or.inr (Or.inr ⟨by simp [S₃], by simp [S₃, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inl (by simp [S₃]))
      · exact hdom_mk S₄ (Or.inl (by simp [S₄]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inr (Or.inr (Or.inl ⟨by simp [S₄], by simp [S₄, hv_R2]⟩)))
      · exact hdom_mk S₄ (Or.inl (by simp [S₄]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inr (Or.inr (Or.inl ⟨by simp [S₄], by simp [S₄, hv_R2]⟩)))
      · exact hdom_mk S₅ (Or.inr (Or.inl ⟨by simp [S₅], by simp [S₅]⟩))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ hx)
            (by omega) (by omega))
          (Or.inr (Or.inr (Or.inr ⟨by simp [S₅], by simp [S₅, hv_R2]⟩)))
    · rcases h9 z with ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, rfl, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, rfl, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, rfl, h8, h9'⟩ |
          ⟨h1, h2, h3, h4, h5, h6, h7, rfl, h9'⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
      · simp [S₁, S₂, S₃, S₄, S₅, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h8, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h9']
      · simp [S₁, S₂, S₃, S₄, S₅, h1, h2, h3, h4, h5, h6, h7, h8]

@[simp]
private lemma vertexCoverCount_map_union_left {V : Type*} [DecidableEq V] (E : Finset V)
    (M : Multiset (Finset V)) (z : V) :
    vertexCoverCount (M.map (E ∪ ·)) z = if z ∈ E then M.card else vertexCoverCount M z := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M' ih =>
    simp only [Multiset.map_cons, vertexCoverCount_cons, Multiset.card_cons, ih]
    split_ifs <;> simp_all [Nat.add_comm]

private lemma vertexCoverCount_map_insert_ne {V : Type*} [DecidableEq V] {x₀ y : V} (hy : y ≠ x₀)
    (M : Multiset (Finset V)) :
    vertexCoverCount (M.map (insert x₀)) y = vertexCoverCount M y := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons S M' ih => simp [vertexCoverCount_cons, hy, ih]

private lemma list_two_of_map_eq {α β : Type*} {f : α → β} {L : List α} {a b : β}
    (h : L.map f = [a, b]) : ∃ x y : α, L = [x, y] ∧ f x = a ∧ f y = b := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · cases h
  · cases h
  · exact ⟨x, y, rfl, (List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
  · cases h

private lemma list_three_of_map_eq {α β : Type*} {f : α → β} {L : List α} {a b c : β}
    (h : L.map f = [a, b, c]) :
    ∃ x y z : α, L = [x, y, z] ∧ f x = a ∧ f y = b ∧ f z = c := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · exact ⟨x, y, z, rfl, (List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1,
      (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1⟩
  · cases h

private lemma exists_isConfig_vertexCoverCount_eq {W : Type*} {H : SimpleGraph W}
    {m s : ℕ} (hs : s ≤ m) (hH : AdmitsConfig H m s) (x₀ : W) :
    ∃ D : Multiset (Finset W), IsConfig H m s D ∧ vertexCoverCount D x₀ = s := by
  classical
  obtain ⟨D₀, h1m, hcard₀, hdom₀, hcov₀⟩ := hH
  let Din := D₀.filter fun S ↦ x₀ ∈ S
  let Dout := D₀.filter fun S ↦ x₀ ∉ S
  have hsplit : Din + Dout = D₀ := Multiset.filter_add_not (fun S ↦ x₀ ∈ S) D₀
  have hDin_card : Din.card = vertexCoverCount D₀ x₀ := by rw [vertexCoverCount_def]
  have hle_s : Din.card ≤ s := hDin_card ▸ hcov₀ x₀
  have htot : Din.card + Dout.card = m := by rw [← Multiset.card_add, hsplit, hcard₀]
  let t := s - Din.card
  obtain ⟨parts, hcards, hsum⟩ :=
    exists_multiset_parts_of_sum_eq_card Dout [t, Dout.card - t] (by simp; omega)
  obtain ⟨A, B, rfl, hA_card, hB_card⟩ := list_two_of_map_eq hcards
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  let D : Multiset (Finset W) := Din + A.map (insert x₀) + B
  refine ⟨D, ⟨h1m, ?_, fun S hS ↦ ?_, fun y ↦ ?_⟩, ?_⟩
  · simp only [D, Multiset.card_add, Multiset.card_map, hA_card, hB_card]; omega
  · simp only [D, Multiset.mem_add, Multiset.mem_map] at hS
    rcases hS with (hS | ⟨S', hS', rfl⟩) | hS
    · exact hdom₀ S (Multiset.mem_of_le (hsplit ▸ le_self_add) hS)
    · have hS'_mem : S' ∈ D₀ :=
        Multiset.mem_of_le (hsplit ▸ le_add_self) (Multiset.mem_of_le (hsum ▸ le_self_add) hS')
      exact (hdom₀ S' hS'_mem).mono fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz)
    · exact hdom₀ S (Multiset.mem_of_le (hsplit ▸ le_add_self)
        (Multiset.mem_of_le (hsum ▸ le_add_self) hS))
  · by_cases hy : y = x₀
    · subst hy
      have hc1 : vertexCoverCount Din y = Din.card := by
        rw [vertexCoverCount_def,
          Multiset.filter_eq_self.mpr fun S hS ↦ (Multiset.mem_filter.mp hS).2]
      have hc2 : vertexCoverCount (A.map (insert y)) y = A.card := by
        rw [vertexCoverCount_def, Multiset.filter_eq_self.mpr]
        · simp
        · intro S hS
          obtain ⟨S', -, rfl⟩ := Multiset.mem_map.mp hS
          exact Finset.mem_insert_self y S'
      have hc3 : vertexCoverCount B y = 0 := by
        rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro S hS
        exact (Multiset.mem_filter.mp (Multiset.mem_of_le (hsum ▸ le_add_self) hS)).2
      simp only [D, vertexCoverCount_add, hc1, hc2, hc3, hA_card]; omega
    · have heq_all : vertexCoverCount D y = vertexCoverCount D₀ y := by
        simp only [D, vertexCoverCount_add, vertexCoverCount_map_insert_ne hy, add_assoc]
        rw [← vertexCoverCount_add, hsum, ← vertexCoverCount_add, hsplit]
      exact heq_all ▸ hcov₀ y
  · have hc1 : vertexCoverCount Din x₀ = Din.card := by
      rw [vertexCoverCount_def,
        Multiset.filter_eq_self.mpr fun S hS ↦ (Multiset.mem_filter.mp hS).2]
    have hc2 : vertexCoverCount (A.map (insert x₀)) x₀ = A.card := by
      rw [vertexCoverCount_def, Multiset.filter_eq_self.mpr]
      · simp
      · intro S hS
        obtain ⟨S', -, rfl⟩ := Multiset.mem_map.mp hS
        exact Finset.mem_insert_self x₀ S'
    have hc3 : vertexCoverCount B x₀ = 0 := by
      rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro S hS
      exact (Multiset.mem_filter.mp (Multiset.mem_of_le (hsum ▸ le_add_self) hS)).2
    simp only [D, vertexCoverCount_add, hc1, hc2, hc3, hA_card]; omega

/-- If `G` is a `(C₄, H)`-dumbbell and `H` admits a `(2k + 1, k)`-configuration for `k ≥ 3`, then
`G` admits a `(2k + 1, k)`-configuration. -/
theorem admitsConfig_of_isDumbbell_cycleGraph_four_left
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hd : IsDumbbell G (cycleGraph 4) H) {k : ℕ} (hk : 3 ≤ k)
    (hH : AdmitsConfig H (2 * k + 1) k) :
    AdmitsConfig G (2 * k + 1) k := by
  classical
  obtain ⟨H₁, H₂, hdumb, he₁, ⟨iso₂⟩⟩ := hd
  obtain ⟨u, v, p, hsub, hsup, hbin, hH₁_p, hH₂_p, hdisj⟩ :=
    (isDumbbellSubgraphs_iff_oriented G H₁ H₂).mp hdumb
  have hparts := disjoint_parts_of_oriented hsub hsup hH₁_p hH₂_p hdisj
  have hu₁ : u ∈ H₁.verts := (hH₁_p.symm.subset rfl).1
  have hv₂ : v ∈ H₂.verts := (hH₂_p.symm.subset rfl).1
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hH₁_diff, hab, hac, hub, huc⟩ :=
    exists_c4_plate_verts he₁ hu₁
  have hH₂_adm : AdmitsConfig H₂.coe (2 * k + 1) k :=
    (admitsConfig_iff_of_iso iso₂ (2 * k + 1) k).mpr hH
  obtain ⟨D₀, ⟨_, hD₀_card, hD₀_dom, hD₀_cov⟩, hD₀_v⟩ :=
    exists_isConfig_vertexCoverCount_eq (by omega) hH₂_adm ⟨v, hv₂⟩
  let emb : H₂.verts ↪ V := Function.Embedding.subtype _
  let DH : Multiset (Finset V) := D₀.map fun S ↦ S.map emb
  have hDH_sub : ∀ D ∈ DH, (D : Set V) ⊆ H₂.verts := by
    intro D hD z hz
    obtain ⟨S, -, rfl⟩ := Multiset.mem_map.mp hD
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
    exact x.2
  have hDH_dom : ∀ D ∈ DH, ∀ w ∈ H₂.verts, w ∈ G.setClosedNeighborSet D := by
    intro D hD w hw
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hD
    have hdom_w : (⟨w, hw⟩ : H₂.verts) ∈ H₂.coe.setClosedNeighborSet (S : Set H₂.verts) := by
      have heq := (H₂.coe.isDominatingSet_iff_setClosedNeighborSet_eq_univ (S : Set H₂.verts)).mp
        (hD₀_dom S hS)
      rw [heq]; trivial
    rw [H₂.coe.mem_setClosedNeighborSet] at hdom_w
    rw [G.mem_setClosedNeighborSet]
    rcases hdom_w with hwS | ⟨y, hyS, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨w, hw⟩, hwS, rfl⟩))
    · exact Or.inr ⟨y.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hyS, rfl⟩), H₂.adj_sub hadj⟩
  have hDH_cov_mem : ∀ (z : V) (hz : z ∈ H₂.verts),
      vertexCoverCount DH z = vertexCoverCount D₀ ⟨z, hz⟩ := by
    intro z hz
    simp only [DH, vertexCoverCount_def, Multiset.filter_map, Multiset.card_map]
    congr 1; apply Multiset.filter_congr; intro S _
    refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_map.mpr ⟨⟨z, hz⟩, h, rfl⟩⟩
    obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp h
    have hwz : w = ⟨z, hz⟩ := Subtype.ext hweq
    exact hwz ▸ hw
  let Din := DH.filter fun D ↦ v ∈ D
  let Dout := DH.filter fun D ↦ v ∉ D
  have hDH_split : Din + Dout = DH := Multiset.filter_add_not (fun D ↦ v ∈ D) DH
  have hDin_card : Din.card = k := by
    have : Din.card = vertexCoverCount DH v := (vertexCoverCount_def DH v).symm
    rw [this, hDH_cov_mem v hv₂, hD₀_v]
  have hDout_card : Dout.card = k + 1 := by
    have htot : Din.card + Dout.card = 2 * k + 1 := by
      rw [← Multiset.card_add, hDH_split]; simpa [DH] using hD₀_card
    omega
  have hcov_zero_of_notMem : ∀ M : Multiset (Finset V), M ≤ DH → ∀ z ∉ H₂.verts,
      vertexCoverCount M z = 0 := by
    intro M hM z hz
    rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro D hD hzD
    exact hz (hDH_sub D (Multiset.mem_of_le hM hD) hzD)
  have hcov_Dout_v : ∀ M : Multiset (Finset V), M ≤ Dout → vertexCoverCount M v = 0 := by
    intro M hM
    rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro D hD; exact (Multiset.mem_filter.mp (Multiset.mem_of_le hM hD)).2
  let R := handleModFinset p
  have hu_R1 : u ∈ R 1 := start_mem_handleModFinset hbin.1
  have hv_Rmod : v ∈ R (p.support.length % 3) := end_mem_handleModFinset hbin.1
  have hdisj_R01 : Disjoint (R 0) (R 1) := disjoint_handleModFinset hbin.1 (by decide)
  have hdisj_R02 : Disjoint (R 0) (R 2) := disjoint_handleModFinset hbin.1 (by decide)
  have hdisj_R12 : Disjoint (R 1) (R 2) := disjoint_handleModFinset hbin.1 (by decide)
  have hR_union : ((R 0 ∪ R 1 ∪ R 2 : Finset V) : Set V) = p.toSubgraph.verts :=
    coe_union_handleModFinset p
  have hdom_ext : ∀ (E D : Finset V), D ∈ DH →
      (a ∈ E ∨ (b ∈ E ∧ c ∈ E) ∨ (b ∈ E ∧ u ∈ E) ∨ (c ∈ E ∧ u ∈ E)) →
      (∀ w ∈ p.support, w ∈ G.setClosedNeighborSet (E ∪ D : Finset V)) →
      G.IsDominatingSet (E ∪ D : Finset V) := by
    intro E D hD hL hP
    have hsubE : (E : Set V) ⊆ ((E ∪ D : Finset V) : Set V) :=
      Finset.coe_subset.mpr Finset.subset_union_left
    have hsubD : (D : Set V) ⊆ ((E ∪ D : Finset V) : Set V) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    refine isDominatingSet_of_oriented_parts hparts.2.2.2.2 ?_ hP fun w hw ↦ ?_
    · exact fun w hw ↦ setClosedNeighborSet_subset_of_subset hsubE
        (dom_c4_diff hH₁_diff hab hac hub huc (by simpa using hL) w hw)
    · exact setClosedNeighborSet_subset_of_subset hsubD (hDH_dom D hD w hw.1)
  have hv_dom_D : ∀ (E D : Finset V), D ∈ DH → v ∈ G.setClosedNeighborSet (E ∪ D : Finset V) :=
    fun E D hD ↦ setClosedNeighborSet_subset_of_subset
      (Finset.coe_subset.mpr Finset.subset_union_right) (hDH_dom D hD v hv₂)
  have hz_cases : ∀ z : V,
      (z ∈ H₂.verts \ {v} ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2) ∨
      (z = v ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c) ∨
      (z ∉ H₂.verts ∧
        ((z = a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2) ∨
         (z ≠ a ∧ z = b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2) ∨
         (z ≠ a ∧ z ≠ b ∧ z = c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2) ∨
         (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∈ R 0 ∧ z ∉ R 1 ∧ z ∉ R 2) ∨
         (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∈ R 1 ∧ z ∉ R 2) ∨
         (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ R 0 ∧ z ∉ R 1 ∧ z ∈ R 2))) := by
    intro z
    by_cases hzv : z = v
    · subst hzv
      have hnot1 : z ∉ ({a, b, c} : Set V) :=
        hH₁_diff ▸ fun hz₁ ↦ Set.disjoint_left.mp hparts.2.2.1 hz₁ hv₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot1
      exact Or.inr (Or.inl ⟨rfl, hnot1.1, hnot1.2.1, hnot1.2.2⟩)
    · by_cases hz₂ : z ∈ H₂.verts
      · have hz₂' : z ∈ H₂.verts \ {v} := ⟨hz₂, hzv⟩
        have hnot1 : z ∉ ({a, b, c} : Set V) :=
          hH₁_diff ▸ fun hz₁ ↦ Set.disjoint_left.mp hparts.2.2.1 hz₁ hz₂
        have hnotP : z ∉ ((R 0 ∪ R 1 ∪ R 2 : Finset V) : Set V) :=
          hR_union.symm ▸ Set.disjoint_left.mp hparts.2.1 hz₂'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_union,
          Set.mem_union, Finset.mem_coe, not_or] at hnot1 hnotP
        exact Or.inl ⟨hz₂', hnot1.1, hnot1.2.1, hnot1.2.2, hnotP.1.1, hnotP.1.2, hnotP.2⟩
      · right; right; refine ⟨hz₂, ?_⟩
        have hz_all : z ∈ (H₁.verts \ {u}) ∪ p.toSubgraph.verts ∪ (H₂.verts \ {v}) :=
          hparts.2.2.2.2.symm ▸ Set.mem_univ z
        rcases hz_all with (hz₁ | hzp) | hz₂'
        · have hnotP : z ∉ ((R 0 ∪ R 1 ∪ R 2 : Finset V) : Set V) :=
            hR_union.symm ▸ Set.disjoint_left.mp hparts.1 hz₁
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hnotP
          have hz₁' : z = a ∨ z = b ∨ z = c := by simpa [hH₁_diff] using hz₁
          rcases hz₁' with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, hab_ne, hac_ne, hnotP.1.1, hnotP.1.2, hnotP.2⟩
          · exact Or.inr (Or.inl ⟨hab_ne.symm, rfl, hbc_ne, hnotP.1.1, hnotP.1.2, hnotP.2⟩)
          · exact Or.inr (Or.inr (Or.inl
              ⟨hac_ne.symm, hbc_ne.symm, rfl, hnotP.1.1, hnotP.1.2, hnotP.2⟩))
        · have hnot1 : z ∉ ({a, b, c} : Set V) := hH₁_diff ▸ Set.disjoint_right.mp hparts.1 hzp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot1
          have hzp' : z ∈ R 0 ∨ z ∈ R 1 ∨ z ∈ R 2 := by rw [← hR_union] at hzp; simpa using hzp
          rcases hzp' with hz0 | hz1 | hz2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnot1.1, hnot1.2.1, hnot1.2.2, hz0,
              Finset.disjoint_left.mp hdisj_R01 hz0, Finset.disjoint_left.mp hdisj_R02 hz0⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnot1.1, hnot1.2.1, hnot1.2.2,
              Finset.disjoint_right.mp hdisj_R01 hz1, hz1,
              Finset.disjoint_left.mp hdisj_R12 hz1⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnot1.1, hnot1.2.1, hnot1.2.2,
              Finset.disjoint_right.mp hdisj_R02 hz2, Finset.disjoint_right.mp hdisj_R12 hz2,
              hz2⟩))))
        · exact absurd hz₂'.1 hz₂
  have hmod3 : p.support.length % 3 = 0 ∨ p.support.length % 3 = 1 ∨
      p.support.length % 3 = 2 := by omega
  rcases hmod3 with hs0 | hs1 | hs2
  · have hv_R0 : v ∈ R 0 := hs0 ▸ hv_Rmod
    have hv_not_R1 : v ∉ R 1 := Finset.disjoint_left.mp hdisj_R01 hv_R0
    have hv_not_R2 : v ∉ R 2 := Finset.disjoint_left.mp hdisj_R02 hv_R0
    obtain ⟨p_in, hpin_c, hpin_s⟩ :=
      exists_multiset_parts_of_sum_eq_card Din [k / 2, (k + 1) / 2] (by simp [hDin_card]; omega)
    obtain ⟨A₁, A₂, rfl, hA₁c, hA₂c⟩ := list_two_of_map_eq hpin_c
    obtain ⟨p_out, hpout_c, hpout_s⟩ :=
      exists_multiset_parts_of_sum_eq_card Dout [(k + 1) / 3, (k + 2) / 3, (k + 3) / 3]
        (by simp [hDout_card]; omega)
    obtain ⟨B₁, B₂, B₃, rfl, hB₁c, hB₂c, hB₃c⟩ := list_three_of_map_eq hpout_c
    simp only [List.sum_cons, List.sum_nil, add_zero] at hpin_s hpout_s
    let E₁ := R 0 ∪ {b, c}
    let E₂ := R 0 ∪ R 2 ∪ {a}
    let E₃ := R 2 ∪ {a}
    let E₄ := R 1 ∪ {b}
    let E₅ := R 1 ∪ {c}
    let F := A₁.map (E₁ ∪ ·) + A₂.map (E₂ ∪ ·) + B₁.map (E₃ ∪ ·) + B₂.map (E₄ ∪ ·) + B₃.map (E₅ ∪ ·)
    have hA₁_DH : A₁ ≤ DH := (hpin_s ▸ le_self_add).trans (hDH_split ▸ le_self_add)
    have hA₂_DH : A₂ ≤ DH := (hpin_s ▸ le_add_self).trans (hDH_split ▸ le_self_add)
    have hB₁_Dout : B₁ ≤ Dout := hpout_s ▸ le_self_add
    have hB₂_Dout : B₂ ≤ Dout := hpout_s ▸ le_trans le_self_add le_add_self
    have hB₃_Dout : B₃ ≤ Dout := hpout_s ▸ le_trans le_add_self le_add_self
    refine ⟨F, ⟨by omega, ?_, fun S hS ↦ ?_, fun z ↦ ?_⟩⟩
    · simp only [F, Multiset.card_add, Multiset.card_map, hA₁c, hA₂c, hB₁c, hB₂c, hB₃c]; omega
    · simp only [F, Multiset.mem_add, Multiset.mem_map] at hS
      rcases hS with (((⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩
      · exact hdom_ext E₁ D (Multiset.mem_of_le hA₁_DH hD)
          (Or.inr (Or.inl ⟨by simp [E₁], by simp [E₁]⟩))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inl (by simp [E₁])))) (by omega))
      · exact hdom_ext E₂ D (Multiset.mem_of_le hA₂_DH hD) (Or.inl (by simp [E₂]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hx)))
            (by omega) (by omega))
      · exact hdom_ext E₃ D (Multiset.mem_of_le (hB₁_Dout.trans (hDH_split ▸ le_add_self)) hD)
          (Or.inl (by simp [E₃]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · have hDDH := Multiset.mem_of_le (hB₂_Dout.trans (hDH_split ▸ le_add_self)) hD
        exact hdom_ext E₄ D hDDH (Or.inr (Or.inr (Or.inl ⟨by simp [E₄], by simp [E₄, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) fun _ ↦ hv_dom_D E₄ D hDDH)
      · have hDDH := Multiset.mem_of_le (hB₃_Dout.trans (hDH_split ▸ le_add_self)) hD
        exact hdom_ext E₅ D hDDH (Or.inr (Or.inr (Or.inr ⟨by simp [E₅], by simp [E₅, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) fun _ ↦ hv_dom_D E₅ D hDDH)
    · rcases hz_cases z with ⟨hz₂, ha, hb, hc, h0, h1, h2⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨hz_not, h6⟩
      · simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, E₁, E₂, E₃, E₄, E₅,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ha, hb, hc, h0, h1, h2,
          or_self, ↓reduceIte]
        have hsum_all : vertexCoverCount A₁ z + vertexCoverCount A₂ z + vertexCoverCount B₁ z +
            vertexCoverCount B₂ z + vertexCoverCount B₃ z = vertexCoverCount DH z := by
          have h12 : vertexCoverCount A₁ z + vertexCoverCount A₂ z = vertexCoverCount Din z := by
            rw [← vertexCoverCount_add, hpin_s]
          have h345 : vertexCoverCount B₁ z + vertexCoverCount B₂ z + vertexCoverCount B₃ z =
              vertexCoverCount Dout z := by
            rw [add_assoc (vertexCoverCount B₁ z), ← vertexCoverCount_add B₂ B₃ z,
              ← vertexCoverCount_add B₁ (B₂ + B₃) z, hpout_s]
          have hDH' : vertexCoverCount Din z + vertexCoverCount Dout z = vertexCoverCount DH z := by
            rw [← vertexCoverCount_add, hDH_split]
          omega
        rw [hsum_all, hDH_cov_mem z hz₂.1]; exact hD₀_cov ⟨z, hz₂.1⟩
      · have hB₁v := hcov_Dout_v B₁ hB₁_Dout
        have hB₂v := hcov_Dout_v B₂ hB₂_Dout
        have hB₃v := hcov_Dout_v B₃ hB₃_Dout
        simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, E₁, E₂, E₃, E₄, E₅,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ha, hb, hc, hv_R0, hv_not_R1,
          hv_not_R2, or_false, ↓reduceIte, hB₁v, hB₂v, hB₃v, hA₁c, hA₂c]; omega
      · have zA₁ := hcov_zero_of_notMem A₁ hA₁_DH z hz_not
        have zA₂ := hcov_zero_of_notMem A₂ hA₂_DH z hz_not
        have zB₁ := hcov_zero_of_notMem B₁ (hB₁_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        have zB₂ := hcov_zero_of_notMem B₂ (hB₂_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        have zB₃ := hcov_zero_of_notMem B₃ (hB₃_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, zA₁, zA₂, zB₁, zB₂,
          zB₃, hA₁c, hA₂c, hB₁c, hB₂c, hB₃c]
        simp only [E₁, E₂, E₃, E₄, E₅, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases h6 with ⟨rfl, h2, h3, h4, h5, h6'⟩ | ⟨h1, rfl, h3, h4, h5, h6'⟩ |
            ⟨h1, h2, rfl, h4, h5, h6'⟩ | ⟨h1, h2, h3, h4, h5, h6'⟩ |
            ⟨h1, h2, h3, h4, h5, h6'⟩ | ⟨h1, h2, h3, h4, h5, h6'⟩
        · simp [hab_ne, hac_ne, h4, h5, h6']; omega
        · simp [hab_ne.symm, hbc_ne, h4, h5, h6']; omega
        · simp [hac_ne.symm, hbc_ne.symm, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
  · have hv_R1 : v ∈ R 1 := hs1 ▸ hv_Rmod
    have hv_not_R0 : v ∉ R 0 := Finset.disjoint_right.mp hdisj_R01 hv_R1
    have hv_not_R2 : v ∉ R 2 := Finset.disjoint_left.mp hdisj_R12 hv_R1
    obtain ⟨p_in, hpin_c, hpin_s⟩ :=
      exists_multiset_parts_of_sum_eq_card Din [k / 3, (k + 1) / 3, (k + 2) / 3]
        (by simp [hDin_card]; omega)
    obtain ⟨A₁, A₂, A₃, rfl, hA₁c, hA₂c, hA₃c⟩ := list_three_of_map_eq hpin_c
    obtain ⟨p_out, hpout_c, hpout_s⟩ :=
      exists_multiset_parts_of_sum_eq_card Dout [(k + 1) / 2, (k + 2) / 2]
        (by simp [hDout_card]; omega)
    obtain ⟨B₁, B₂, rfl, hB₁c, hB₂c⟩ := list_two_of_map_eq hpout_c
    simp only [List.sum_cons, List.sum_nil, add_zero] at hpin_s hpout_s
    let E₁ := R 1 ∪ {a}
    let E₂ := R 1 ∪ {b}
    let E₃ := R 1 ∪ {c}
    let E₄ := R 0 ∪ {b, c}
    let E₅ := R 2 ∪ {a}
    let F := A₁.map (E₁ ∪ ·) + A₂.map (E₂ ∪ ·) + A₃.map (E₃ ∪ ·) + B₁.map (E₄ ∪ ·) + B₂.map (E₅ ∪ ·)
    have hA₁_DH : A₁ ≤ DH := (hpin_s ▸ le_self_add).trans (hDH_split ▸ le_self_add)
    have hA₂_DH : A₂ ≤ DH := (hpin_s ▸ le_trans le_self_add le_add_self).trans
      (hDH_split ▸ le_self_add)
    have hA₃_DH : A₃ ≤ DH := (hpin_s ▸ le_trans le_add_self le_add_self).trans
      (hDH_split ▸ le_self_add)
    have hB₁_Dout : B₁ ≤ Dout := hpout_s ▸ le_self_add
    have hB₂_Dout : B₂ ≤ Dout := hpout_s ▸ le_add_self
    refine ⟨F, ⟨by omega, ?_, fun S hS ↦ ?_, fun z ↦ ?_⟩⟩
    · simp only [F, Multiset.card_add, Multiset.card_map, hA₁c, hA₂c, hA₃c, hB₁c, hB₂c]; omega
    · simp only [F, Multiset.mem_add, Multiset.mem_map] at hS
      rcases hS with (((⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩
      · exact hdom_ext E₁ D (Multiset.mem_of_le hA₁_DH hD) (Or.inl (by simp [E₁]))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · exact hdom_ext E₂ D (Multiset.mem_of_le hA₂_DH hD)
          (Or.inr (Or.inr (Or.inl ⟨by simp [E₂], by simp [E₂, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · exact hdom_ext E₃ D (Multiset.mem_of_le hA₃_DH hD)
          (Or.inr (Or.inr (Or.inr ⟨by simp [E₃], by simp [E₃, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · exact hdom_ext E₄ D (Multiset.mem_of_le (hB₁_Dout.trans (hDH_split ▸ le_add_self)) hD)
          (Or.inr (Or.inl ⟨by simp [E₄], by simp [E₄]⟩))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inl (by simp [E₄])))) (by omega))
      · have hDDH := Multiset.mem_of_le (hB₂_Dout.trans (hDH_split ▸ le_add_self)) hD
        exact hdom_ext E₅ D hDDH (Or.inl (by simp [E₅]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) fun _ ↦ hv_dom_D E₅ D hDDH)
    · rcases hz_cases z with ⟨hz₂, ha, hb, hc, h0, h1, h2⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨hz_not, h6⟩
      · simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, E₁, E₂, E₃, E₄, E₅,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ha, hb, hc, h0, h1, h2,
          or_self, ↓reduceIte]
        have hsum_all : vertexCoverCount A₁ z + vertexCoverCount A₂ z + vertexCoverCount A₃ z +
            vertexCoverCount B₁ z + vertexCoverCount B₂ z = vertexCoverCount DH z := by
          have h123 : vertexCoverCount A₁ z + vertexCoverCount A₂ z + vertexCoverCount A₃ z =
              vertexCoverCount Din z := by
            rw [add_assoc (vertexCoverCount A₁ z), ← vertexCoverCount_add A₂ A₃ z,
              ← vertexCoverCount_add A₁ (A₂ + A₃) z, hpin_s]
          have h45 : vertexCoverCount B₁ z + vertexCoverCount B₂ z = vertexCoverCount Dout z := by
            rw [← vertexCoverCount_add, hpout_s]
          have hDH' : vertexCoverCount Din z + vertexCoverCount Dout z = vertexCoverCount DH z := by
            rw [← vertexCoverCount_add, hDH_split]
          omega
        rw [hsum_all, hDH_cov_mem z hz₂.1]; exact hD₀_cov ⟨z, hz₂.1⟩
      · have hB₁v := hcov_Dout_v B₁ hB₁_Dout
        have hB₂v := hcov_Dout_v B₂ hB₂_Dout
        simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, E₁, E₂, E₃, E₄, E₅,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ha, hb, hc, hv_R1, hv_not_R0,
          hv_not_R2, or_false, ↓reduceIte, hB₁v, hB₂v, hA₁c, hA₂c, hA₃c]; omega
      · have zA₁ := hcov_zero_of_notMem A₁ hA₁_DH z hz_not
        have zA₂ := hcov_zero_of_notMem A₂ hA₂_DH z hz_not
        have zA₃ := hcov_zero_of_notMem A₃ hA₃_DH z hz_not
        have zB₁ := hcov_zero_of_notMem B₁ (hB₁_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        have zB₂ := hcov_zero_of_notMem B₂ (hB₂_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, zA₁, zA₂, zA₃, zB₁,
          zB₂, hA₁c, hA₂c, hA₃c, hB₁c, hB₂c]
        simp only [E₁, E₂, E₃, E₄, E₅, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases h6 with ⟨rfl, h2, h3, h4, h5, h6'⟩ | ⟨h1, rfl, h3, h4, h5, h6'⟩ |
            ⟨h1, h2, rfl, h4, h5, h6'⟩ | ⟨h1, h2, h3, h4, h5, h6'⟩ |
            ⟨h1, h2, h3, h4, h5, h6'⟩ | ⟨h1, h2, h3, h4, h5, h6'⟩
        · simp [hab_ne, hac_ne, h4, h5, h6']; omega
        · simp [hab_ne.symm, hbc_ne, h4, h5, h6']; omega
        · simp [hac_ne.symm, hbc_ne.symm, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
  · have hv_R2 : v ∈ R 2 := hs2 ▸ hv_Rmod
    have hv_not_R0 : v ∉ R 0 := Finset.disjoint_right.mp hdisj_R02 hv_R2
    have hv_not_R1 : v ∉ R 1 := Finset.disjoint_right.mp hdisj_R12 hv_R2
    obtain ⟨p_out, hpout_c, hpout_s⟩ :=
      exists_multiset_parts_of_sum_eq_card Dout [(k + 1) / 3, (k + 2) / 3, (k + 3) / 3]
        (by simp [hDout_card]; omega)
    obtain ⟨B₁, B₂, B₃, rfl, hB₁c, hB₂c, hB₃c⟩ := list_three_of_map_eq hpout_c
    simp only [List.sum_cons, List.sum_nil, add_zero] at hpout_s
    let E₁ := R 2 ∪ {a}
    let E₂ := R 1 ∪ {b}
    let E₃ := R 1 ∪ {c}
    let E₄ := R 0 ∪ {b, c}
    let F := Din.map (E₁ ∪ ·) + B₁.map (E₂ ∪ ·) + B₂.map (E₃ ∪ ·) + B₃.map (E₄ ∪ ·)
    have hDin_DH : Din ≤ DH := hDH_split ▸ le_self_add
    have hB₁_Dout : B₁ ≤ Dout := hpout_s ▸ le_self_add
    have hB₂_Dout : B₂ ≤ Dout := hpout_s ▸ le_trans le_self_add le_add_self
    have hB₃_Dout : B₃ ≤ Dout := hpout_s ▸ le_trans le_add_self le_add_self
    refine ⟨F, ⟨by omega, ?_, fun S hS ↦ ?_, fun z ↦ ?_⟩⟩
    · simp only [F, Multiset.card_add, Multiset.card_map, hDin_card, hB₁c, hB₂c, hB₃c]; omega
    · simp only [F, Multiset.mem_add, Multiset.mem_map] at hS
      rcases hS with ((⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩
      · exact hdom_ext E₁ D (Multiset.mem_of_le hDin_DH hD) (Or.inl (by simp [E₁]))
          (dom_handle_mod hbin.1 2 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · exact hdom_ext E₂ D (Multiset.mem_of_le (hB₁_Dout.trans (hDH_split ▸ le_add_self)) hD)
          (Or.inr (Or.inr (Or.inl ⟨by simp [E₂], by simp [E₂, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · exact hdom_ext E₃ D (Multiset.mem_of_le (hB₂_Dout.trans (hDH_split ▸ le_add_self)) hD)
          (Or.inr (Or.inr (Or.inr ⟨by simp [E₃], by simp [E₃, hu_R1]⟩)))
          (dom_handle_mod hbin.1 1 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (by omega) (by omega))
      · have hDDH := Multiset.mem_of_le (hB₃_Dout.trans (hDH_split ▸ le_add_self)) hD
        exact hdom_ext E₄ D hDDH (Or.inr (Or.inl ⟨by simp [E₄], by simp [E₄]⟩))
          (dom_handle_mod hbin.1 0 (by decide)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx))
            (fun _ ↦ dom_c4_end hub huc (Or.inr (Or.inl (by simp [E₄]))))
            fun _ ↦ hv_dom_D E₄ D hDDH)
    · rcases hz_cases z with ⟨hz₂, ha, hb, hc, h0, h1, h2⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨hz_not, h6⟩
      · simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, E₁, E₂, E₃, E₄,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ha, hb, hc, h0, h1, h2,
          or_self, ↓reduceIte]
        have hsum_all : vertexCoverCount Din z + vertexCoverCount B₁ z + vertexCoverCount B₂ z +
            vertexCoverCount B₃ z = vertexCoverCount DH z := by
          have h345 : vertexCoverCount B₁ z + vertexCoverCount B₂ z + vertexCoverCount B₃ z =
              vertexCoverCount Dout z := by
            rw [add_assoc (vertexCoverCount B₁ z), ← vertexCoverCount_add B₂ B₃ z,
              ← vertexCoverCount_add B₁ (B₂ + B₃) z, hpout_s]
          have hDH' : vertexCoverCount Din z + vertexCoverCount Dout z = vertexCoverCount DH z := by
            rw [← vertexCoverCount_add, hDH_split]
          omega
        rw [hsum_all, hDH_cov_mem z hz₂.1]; exact hD₀_cov ⟨z, hz₂.1⟩
      · have hB₁v := hcov_Dout_v B₁ hB₁_Dout
        have hB₂v := hcov_Dout_v B₂ hB₂_Dout
        have hB₃v := hcov_Dout_v B₃ hB₃_Dout
        simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, E₁, E₂, E₃, E₄,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ha, hb, hc, hv_R2, hv_not_R0,
          hv_not_R1, or_false, ↓reduceIte, hB₁v, hB₂v, hB₃v, hDin_card]; omega
      · have zDin := hcov_zero_of_notMem Din hDin_DH z hz_not
        have zB₁ := hcov_zero_of_notMem B₁ (hB₁_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        have zB₂ := hcov_zero_of_notMem B₂ (hB₂_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        have zB₃ := hcov_zero_of_notMem B₃ (hB₃_Dout.trans (hDH_split ▸ le_add_self)) z hz_not
        simp only [F, vertexCoverCount_add, vertexCoverCount_map_union_left, zDin, zB₁, zB₂, zB₃,
          hDin_card, hB₁c, hB₂c, hB₃c]
        simp only [E₁, E₂, E₃, E₄, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases h6 with ⟨rfl, h2, h3, h4, h5, h6'⟩ | ⟨h1, rfl, h3, h4, h5, h6'⟩ |
            ⟨h1, h2, rfl, h4, h5, h6'⟩ | ⟨h1, h2, h3, h4, h5, h6'⟩ |
            ⟨h1, h2, h3, h4, h5, h6'⟩ | ⟨h1, h2, h3, h4, h5, h6'⟩
        · simp [hab_ne, hac_ne, h4, h5, h6']
        · simp [hab_ne.symm, hbc_ne, h4, h5, h6']; omega
        · simp [hac_ne.symm, hbc_ne.symm, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']; omega
        · simp [h1, h2, h3, h4, h5, h6']

/-- Symmetric right-plate version of `admitsConfig_of_isDumbbell_cycleGraph_four_left`. -/
theorem admitsConfig_of_isDumbbell_cycleGraph_four_right
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hd : IsDumbbell G H (cycleGraph 4)) {k : ℕ} (hk : 3 ≤ k)
    (hH : AdmitsConfig H (2 * k + 1) k) :
    AdmitsConfig G (2 * k + 1) k :=
  admitsConfig_of_isDumbbell_cycleGraph_four_left hd.symm hk hH

end Papers.arxiv_2302_11668
