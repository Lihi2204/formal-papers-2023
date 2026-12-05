module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cooper McDonald, "A note on
   Hadwiger's conjecture: Another proof that every 4-chromatic graph has a $K_4$ minor",
   arXiv:2308.05277, https://arxiv.org/abs/2308.05277. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Edge-Critical Subgraphs, Almost-3-Colorings, and Connected Odd-Cycle Components

First part of the formalization of Daniel Cooper McDonald, *A note on Hadwiger's conjecture:
Another proof that every 4-chromatic graph has a $K_4$ minor* (`arXiv:2308.05277`).

## Main declarations

- `Papers.arxiv_2308_05277.exists_edgeCritical_four_le_subgraph`: any finite graph that is not
  3-colorable contains a 4-edge-chromatic-critical spanning subgraph `H ≤ G`.
- `Papers.arxiv_2308_05277.exists_almost_threeColoring`: from a 4-edge-chromatic-critical
  graph `H`, extracts an edge `s(x, y) ∈ H.edgeSet` (`H.Adj x y` with
  `(H.deleteEdges {s(x, y)}).chromaticNumber = 3`) and an improper 3-coloring
  `π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)` with `π x = 0` and `π y = 0`.
- `Papers.arxiv_2308_05277.nonempty_edgeSet_induce_color_ne_zero`: `H - π₁` contains at least
  one edge.
- `Papers.arxiv_2308_05277.exists_odd_cycle_induce_color_ne`: for `c ∈ {1, 2}`,
  `H.induce {v | π v ≠ c}` is not bipartite and contains a simple odd cycle.
- `Papers.arxiv_2308_05277.edge_mem_edges_of_odd_walk_induce`: every odd closed walk in
  `H.induce {v | π v ≠ c}` (`c = 1` or `c = 2`) traverses the monochromatic edge `s(x, y)`.
- `Papers.arxiv_2308_05277.recolorComponents`,
  `Papers.arxiv_2308_05277.exists_shared_component_odd_cycles`: constructs the swapped coloring
  `ρ` and produces odd cycles `C₂` in `H - ρ₃` and `C₃` in `H - ρ₂` sharing a connected
  component of `H - ρ₁` via vertices `u₀ ∈ ρ₂` and `v₀ ∈ ρ₃`.

## Source correspondence

Corresponds to `main.tex`, Section , proof
paragraphs 1–3 (lines 78–85):
- Reduction to edge-critical `H` with `χ(H) = 4`, `χ(H - xy) = 3`, and `π`:
  `exists_edgeCritical_four_le_subgraph`, `exists_almost_threeColoring`.
- Existence of an edge in `H - π₁` and odd cycles in `H - π₃` and `H - π₂`:
  `nonempty_edgeSet_induce_color_ne_zero`, `exists_odd_cycle_induce_color_ne`.
- Swapped coloring `ρ` and shared component of `H - ρ₁` meeting odd cycles of `H - ρ₃` and
  `H - ρ₂`: `recolorComponents`, `exists_shared_component_odd_cycles`.
- Edge `xy` in every odd cycle of `H - c₃` and `H - c₂`: `edge_mem_edges_of_odd_walk_induce`.

## Formalization Notes

None (theorem statement unaffected; see `README.md#formalization-notes` for minor proof-text
notation notes).
-/

public section

namespace Papers.arxiv_2308_05277

open SimpleGraph Finset

section EdgeCriticalReduction

variable {V : Type*}

/-- Every finite simple graph `G` that is not 3-colorable contains a spanning subgraph `H ≤ G`
which is 4-edge-chromatic-critical. -/
theorem exists_edgeCritical_four_le_subgraph [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.Colorable 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsEdgeChromaticCritical 4 := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.Colorable 3 ∧ H.edgeSet.ncard = n}
  have hS : S.Nonempty := ⟨G.edgeSet.ncard, G, le_rfl, hG, rfl⟩
  let n₀ := Nat.find hS
  obtain ⟨H, hHG, hHnc, hHcard⟩ := Nat.find_spec hS
  refine ⟨H, hHG, isEdgeChromaticCritical_succ_iff_colorable.mpr ⟨hHnc, fun e he ↦ ?_⟩⟩
  have hlt : (H.deleteEdges {e}).edgeSet.ncard < n₀ := by
    dsimp only [n₀]
    rw [← hHcard]
    have hsub : (H.deleteEdges {e}).edgeSet ⊂ H.edgeSet := by
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨by rw [edgeSet_deleteEdges]; exact Set.sdiff_subset, fun heq ↦ ?_⟩
      have he' : e ∈ (H.deleteEdges {e}).edgeSet := heq.symm ▸ he
      rw [edgeSet_deleteEdges] at he'
      exact he'.2 rfl
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  by_contra hnc'
  exact Nat.find_min hS hlt
    ⟨H.deleteEdges {e}, (deleteEdges_le {e}).trans hHG, hnc', rfl⟩

/-- Any 4-edge-chromatic-critical graph `H` satisfies `χ(H) = 4` and has an edge `s(x, y)` such
that `(H.deleteEdges {s(x, y)}).chromaticNumber = 3` and there exists a proper 3-coloring `π` of
`H.deleteEdges {s(x, y)}` with `π x = 0` and `π y = 0`. -/
theorem exists_almost_threeColoring {H : SimpleGraph V} (hH : H.IsEdgeChromaticCritical 4) :
    ∃ (x y : V), H.Adj x y ∧
      ∃ (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)),
        (H.deleteEdges {s(x, y)}).chromaticNumber = 3 ∧ π x = 0 ∧ π y = 0 := by
  have hH_iff := isEdgeChromaticCritical_succ_iff_colorable.mp hH
  have hne : H.edgeSet.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hempty
    subst hempty
    exact hH_iff.1 ((Colorable.mono (by decide : 1 ≤ 3)) (by simp))
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : H.Adj x y := H.mem_edgeSet.mp he
    have hcol3 : (H.deleteEdges {s(x, y)}).Colorable 3 := hH_iff.2 s(x, y) he
    have hnc2 : ¬ (H.deleteEdges {s(x, y)}).Colorable 2 := by
      intro h2
      exact hH_iff.1 (colorable_succ_of_colorable_deleteEdges h2)
    have hchrom : (H.deleteEdges {s(x, y)}).chromaticNumber = 3 := by
      have h := chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcol3, hnc2⟩
      exact h.trans (by norm_num)
    obtain ⟨π₀⟩ := hcol3
    have hxy_eq : π₀ x = π₀ y := by
      by_contra hne_col
      refine hH_iff.1 ⟨Coloring.mk π₀ fun {a b} hab ↦ ?_⟩
      by_cases hse : s(a, b) = s(x, y)
      · rw [Sym2.eq_iff] at hse
        rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_col
        · exact Ne.symm hne_col
      · exact π₀.valid (deleteEdges_adj.mpr ⟨hab, hse⟩)
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap (π₀ x) 0
    let π := (H.deleteEdges {s(x, y)}).recolorOfEquiv σ π₀
    have hx0 : π x = 0 := by simp [π, σ]
    have hy0 : π y = 0 := by simp [π, σ, ← hxy_eq]
    exact ⟨x, y, hadj, π, hchrom, hx0, hy0⟩

end EdgeCriticalReduction

section AlmostThreeColoring

variable {V : Type*} {H : SimpleGraph V} {x y : V}

/-- Under any 3-coloring `π` of `H - s(x, y)`, every edge of `H` with identically colored endpoints
must be `s(x, y)`. -/
theorem sym2_eq_of_coloring_eq (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    {a b : V} (hab : H.Adj a b) (hcol : π a = π b) : s(a, b) = s(x, y) := by
  by_contra hne
  exact π.valid (deleteEdges_adj.mpr ⟨hab, hne⟩) hcol

/-- No edge of `H` can join two vertices both colored `1` under `π : (H - s(x, y)).Coloring (Fin 3)`
whenever `π x = 0` and `π y = 0`. -/
theorem not_adj_of_color_eq_one (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    (hx : π x = 0) (hy : π y = 0) {a b : V} (ha : π a = 1) (hb : π b = 1) : ¬ H.Adj a b := by
  intro hab
  have hse := sym2_eq_of_coloring_eq π hab (ha.trans hb.symm)
  rw [Sym2.eq_iff] at hse
  rcases hse with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp_all

/-- No edge of `H` can join two vertices both colored `2` under `π : (H - s(x, y)).Coloring (Fin 3)`
whenever `π x = 0` and `π y = 0`. -/
theorem not_adj_of_color_eq_two (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    (hx : π x = 0) (hy : π y = 0) {a b : V} (ha : π a = 2) (hb : π b = 2) : ¬ H.Adj a b := by
  intro hab
  have hse := sym2_eq_of_coloring_eq π hab (ha.trans hb.symm)
  rw [Sym2.eq_iff] at hse
  rcases hse with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp_all

/-- If `H` is not 3-colorable and `π` is a proper 3-coloring of `H - s(x, y)` with `π x = π y = 0`,
then the induced subgraph `H - π₁` (`H.induce {v | π v ≠ 0}`) contains at least one edge. -/
theorem nonempty_edgeSet_induce_color_ne_zero (hH : ¬ H.Colorable 3)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (hx : π x = 0) (hy : π y = 0) :
    (H.induce {v | π v ≠ 0}).edgeSet.Nonempty := by
  classical
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hempty
  have hno_edge : ∀ a b : V, π a ≠ 0 → π b ≠ 0 → ¬ H.Adj a b := by
    intro a b ha hb hab
    have hadj : (H.induce {v | π v ≠ 0}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    rw [hempty] at hadj
    exact hadj
  refine hH ⟨Coloring.mk
    (fun v ↦ if v = y then (2 : Fin 3) else if π v = 0 then 0 else 1) ?_⟩
  intro a b hab
  by_cases hay : a = y
  · have hby : b ≠ y := hay ▸ (H.ne_of_adj hab).symm
    by_cases hb0 : π b = 0 <;> simp [hay, hby, hb0]
  · by_cases hby : b = y
    · by_cases ha0 : π a = 0 <;> simp [hay, hby, ha0]
    · by_cases ha0 : π a = 0 <;> by_cases hb0 : π b = 0
      · have hse := sym2_eq_of_coloring_eq π hab (ha0.trans hb0.symm)
        rw [Sym2.eq_iff] at hse
        rcases hse with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact absurd rfl hby
        · exact absurd rfl hay
      · simp [hay, hby, ha0, hb0]
      · simp [hay, hby, ha0, hb0]
      · exact absurd hab (hno_edge a b ha0 hb0)

/-- If `H` is not 3-colorable and `π` is a proper 3-coloring of `H - s(x, y)` with `π x = π y = 0`,
then neither `H - π₂` (`c = 1`) nor `H - π₃` (`c = 2`) is bipartite. -/
theorem not_isBipartite_induce_color_ne (hH : ¬ H.Colorable 3)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (hx : π x = 0) (hy : π y = 0)
    {c : Fin 3} (hc : c = 1 ∨ c = 2) :
    ¬ (H.induce {v | π v ≠ c}).IsBipartite := by
  classical
  intro hbip
  obtain ⟨col2⟩ :=
    chromaticNumber_le_iff_colorable.mp (chromaticNumber_le_two_iff_isBipartite.mpr hbip)
  refine hH ⟨Coloring.mk
    (fun v ↦ if hv : π v = c then (2 : Fin 3) else (col2 ⟨v, hv⟩).castSucc) ?_⟩
  intro a b hab
  by_cases ha : π a = c <;> by_cases hb : π b = c
  · rcases hc with rfl | rfl
    · exact absurd hab (not_adj_of_color_eq_one π hx hy ha hb)
    · exact absurd hab (not_adj_of_color_eq_two π hx hy ha hb)
  · simp only [ha, ↓reduceDIte, hb, ne_eq]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [ha, ↓reduceDIte, hb, ne_eq]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [ha, ↓reduceDIte, hb, ne_eq, Fin.castSucc_inj]
    exact col2.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab

/-- Version of `not_isBipartite_induce_color_ne` producing an explicit odd simple cycle in
`H.induce {v | π v ≠ c}` for `c ∈ {1, 2}`. -/
theorem exists_odd_cycle_induce_color_ne (hH : ¬ H.Colorable 3)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (hx : π x = 0) (hy : π y = 0)
    {c : Fin 3} (hc : c = 1 ∨ c = 2) :
    ∃ (u : {v | π v ≠ c}) (C : (H.induce {v | π v ≠ c}).Walk u u),
      C.IsCycle ∧ Odd C.length := by
  have hnb := not_isBipartite_induce_color_ne hH π hx hy hc
  rw [isBipartite_iff_not_exists_odd_isCycle, not_not] at hnb
  exact hnb

/-- Every odd closed walk (in particular every odd simple cycle) in `H.induce {v | π v ≠ c}`
(`c ∈ {1, 2}`) must traverse the monochromatic edge `s(x, y)`. -/
theorem edge_mem_edges_of_odd_walk_induce (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    (hx : π x = 0) (hy : π y = 0) {c : Fin 3} (hc : c = 1 ∨ c = 2)
    (hx_mem : π x ≠ c) (hy_mem : π y ≠ c)
    {u : {v | π v ≠ c}} {C : (H.induce {v | π v ≠ c}).Walk u u} (hCodd : Odd C.length) :
    s(⟨x, hx_mem⟩, ⟨y, hy_mem⟩) ∈ C.edges := by
  classical
  let Hc := H.induce {v | π v ≠ c}
  let exy : Sym2 {v | π v ≠ c} := s(⟨x, hx_mem⟩, ⟨y, hy_mem⟩)
  by_contra hnot
  have hsub : ∀ e ∈ C.edges, e ∈ (Hc.deleteEdges {exy}).edgeSet := by
    intro e he
    rw [edgeSet_deleteEdges]
    refine ⟨C.edges_subset_edgeSet he, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    exact hnot he
  let C' : (Hc.deleteEdges {exy}).Walk u u := C.transfer (Hc.deleteEdges {exy}) hsub
  have hC'odd : Odd C'.length := by simpa [C'] using hCodd
  have hbip : (Hc.deleteEdges {exy}).IsBipartite := by
    rw [← chromaticNumber_le_two_iff_isBipartite]
    change (Hc.deleteEdges {exy}).chromaticNumber ≤ ((2 : ℕ) : ℕ∞)
    rw [chromaticNumber_le_iff_colorable]
    refine ⟨Coloring.mk (fun v ↦ if π v.1 = 0 then (0 : Fin 2) else 1) ?_⟩
    intro a b hab
    rw [deleteEdges_adj] at hab
    have habH : H.Adj a.1 b.1 := hab.1
    have hne : s(a, b) ≠ exy := hab.2
    by_cases ha0 : π a.1 = 0 <;> by_cases hb0 : π b.1 = 0
    · have hse := sym2_eq_of_coloring_eq π habH (ha0.trans hb0.symm)
      exfalso
      apply hne
      rw [Sym2.eq_iff] at hse ⊢
      rcases hse with ⟨hax, hby⟩ | ⟨hay, hbx⟩
      · left; exact ⟨Subtype.ext hax, Subtype.ext hby⟩
      · right; exact ⟨Subtype.ext hay, Subtype.ext hbx⟩
    · simp [ha0, hb0]
    · simp [ha0, hb0]
    · have ha_c : π a.1 ≠ c := a.2
      have hb_c : π b.1 ≠ c := b.2
      have hpa_eq : π a.1 = π b.1 := by
        have ha_lt : (π a.1).val < 3 := (π a.1).isLt
        have hb_lt : (π b.1).val < 3 := (π b.1).isLt
        have ha_v0 : (π a.1).val ≠ 0 := Fin.val_ne_of_ne ha0
        have hb_v0 : (π b.1).val ≠ 0 := Fin.val_ne_of_ne hb0
        have ha_vc : (π a.1).val ≠ c.val := Fin.val_ne_of_ne ha_c
        have hb_vc : (π b.1).val ≠ c.val := Fin.val_ne_of_ne hb_c
        rcases hc with rfl | rfl <;> exact Fin.ext (by simp at ha_vc hb_vc; omega)
      have hse := sym2_eq_of_coloring_eq π habH hpa_eq
      rw [Sym2.eq_iff] at hse
      rcases hse with ⟨hax, _⟩ | ⟨hay, _⟩
      · rw [hax] at ha0; exact absurd hx ha0
      · rw [hay] at ha0; exact absurd hy ha0
  have heven := isBipartite_iff_forall_walk_even.mp hbip u C'
  exact Nat.not_even_iff_odd.mpr hC'odd heven

end AlmostThreeColoring

section ComponentRecoloring

variable {V : Type*} {H : SimpleGraph V} {x y : V}

private noncomputable def meetsPi3OddCycle (H : SimpleGraph V)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    (K : (H.induce {v | π v ≠ 0}).ConnectedComponent) : Prop :=
  ∃ (u : {v | π v ≠ 2}) (C : (H.induce {v | π v ≠ 2}).Walk u u)
    (z : {v | π v ≠ 0}),
    C.IsCycle ∧ Odd C.length ∧ (∃ hz : π z.1 ≠ 2, ⟨z.1, hz⟩ ∈ C.support) ∧
      (H.induce {v | π v ≠ 0}).connectedComponentMk z = K

private noncomputable def recolorFn (H : SimpleGraph V)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (v : V) : Fin 3 :=
  if hv : π v = 0 then 0
  else
    have := Classical.propDecidable
    if meetsPi3OddCycle H π ((H.induce {w | π w ≠ 0}).connectedComponentMk ⟨v, hv⟩) then
      π v
    else if π v = 1 then 2 else 1

/-- Constructs the swapped improper 3-coloring `ρ` from `π` by exchanging colors `1` and `2` on
each connected component of `H - π₁` containing no vertex of an odd cycle of `H - π₃`. -/
noncomputable def recolorComponents (H : SimpleGraph V)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) :
    (H.deleteEdges {s(x, y)}).Coloring (Fin 3) :=
  Coloring.mk (recolorFn H π) (by
    classical
    intro a b hab
    rw [deleteEdges_adj] at hab
    have habH : H.Adj a b := hab.1
    have hpi : π a ≠ π b := π.valid (deleteEdges_adj.mpr hab)
    by_cases ha0 : π a = 0 <;> by_cases hb0 : π b = 0
    · exact absurd (ha0.trans hb0.symm) hpi
    · have ha_ne : recolorFn H π a = 0 := by simp [recolorFn, ha0]
      have hb_ne : recolorFn H π b ≠ 0 := by
        simp only [recolorFn, hb0, ↓reduceDIte]
        split_ifs <;> simp [hb0]
      rw [ha_ne]
      exact hb_ne.symm
    · have hb_ne : recolorFn H π b = 0 := by simp [recolorFn, hb0]
      have ha_ne : recolorFn H π a ≠ 0 := by
        simp only [recolorFn, ha0, ↓reduceDIte]
        split_ifs <;> simp [ha0]
      rw [hb_ne]
      exact ha_ne
    · have hcomp : (H.induce {w | π w ≠ 0}).connectedComponentMk ⟨a, ha0⟩ =
          (H.induce {w | π w ≠ 0}).connectedComponentMk ⟨b, hb0⟩ :=
        ConnectedComponent.sound (Adj.reachable (by exact habH))
      simp only [recolorFn, ha0, hb0, ↓reduceDIte, hcomp]
      split_ifs with hm ha1 hb1 ha1'
      · exact hpi
      · exact absurd (ha1.trans hb1.symm) hpi
      · decide
      · decide
      · have ha2 : π a = 2 := Fin.ext (by omega)
        have hb2 : π b = 2 := Fin.ext (by omega)
        exact absurd (ha2.trans hb2.symm) hpi)

private lemma recolorComponents_apply (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (v : V) :
    recolorComponents H π v = recolorFn H π v := rfl

@[simp]
theorem recolorComponents_apply_eq_zero (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    {v : V} (hv : π v = 0) :
    recolorComponents H π v = 0 := by
  rw [recolorComponents_apply]
  simp [recolorFn, hv]

theorem recolorComponents_eq_zero_iff (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (v : V) :
    recolorComponents H π v = 0 ↔ π v = 0 := by
  classical
  rw [recolorComponents_apply]
  unfold recolorFn
  by_cases hv : π v = 0
  · simp [hv]
  · simp only [hv, ↓reduceDIte]
    split_ifs <;> simp [hv]

private lemma length_induce_eq {G : SimpleGraph V} {s : Set V} {a b : V}
    (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ s) :
    (w.induce s hw).length = w.length := by
  have hsup := congrArg List.length (Walk.support_induce w hw)
  simp only [Walk.length_support, List.length_attachWith] at hsup
  omega

private lemma not_exists_odd_cycle_all_color_zero (H : SimpleGraph V)
    (ρ : (H.deleteEdges {s(x, y)}).Coloring (Fin 3))
    {S : Set V} {u : S} {C : (H.induce S).Walk u u} (hC : C.IsCycle)
    (hzero : ∀ w ∈ C.support, ρ w.1 = 0) : False := by
  have hlen : 3 ≤ C.length := hC.three_le_length
  have hle2 : C.edges.length ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ C.edges.length := by omega
    match hedges : C.edges with
    | [] => simp [hedges] at h2
    | [_] => simp [hedges] at h2
    | e₁ :: e₂ :: rest =>
      have hnd : C.edges.Nodup := hC.isTrail.edges_nodup
      rw [hedges] at hnd
      have hne : e₁ ≠ e₂ := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ by simp)
      have he1_mem : e₁ ∈ C.edges := by simp [hedges]
      have he2_mem : e₂ ∈ C.edges := by simp [hedges]
      have hmap : ∀ e ∈ C.edges, Sym2.map Subtype.val e = s(x, y) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : (H.induce S).Adj a b := C.adj_of_mem_edges he
          have ha_mem : a ∈ C.support := C.fst_mem_support_of_mem_edges he
          have hb_mem : b ∈ C.support := C.snd_mem_support_of_mem_edges he
          exact sym2_eq_of_coloring_eq ρ hadj ((hzero a ha_mem).trans (hzero b hb_mem).symm)
      have h12 : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ :=
        (hmap e₁ he1_mem).trans (hmap e₂ he2_mem).symm
      exact hne (Sym2.map.injective Subtype.val_injective h12)
  rw [Walk.length_edges] at hle2
  omega

/-- From `π` (an improper 3-coloring of `H` whose sole monochromatic edge is `s(x, y)` with
`π x = π y = 0`), produces the modified coloring `ρ` together with odd cycles `C₂` in `H - ρ₃`
and `C₃` in `H - ρ₂`, and vertices `u₀ ∈ V(C₂)` (`ρ u₀ = 1`) and `v₀ ∈ V(C₃)` (`ρ v₀ = 2`) lying
in the same connected component of `H - ρ₁`. -/
theorem exists_shared_component_odd_cycles (hH : ¬ H.Colorable 3)
    (π : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)) (hx : π x = 0) (hy : π y = 0) :
    let ρ := recolorComponents H π
    ρ x = 0 ∧ ρ y = 0 ∧
      ∃ (u₂ : {v | ρ v ≠ 2}) (C₂ : (H.induce {v | ρ v ≠ 2}).Walk u₂ u₂)
        (u₃ : {v | ρ v ≠ 1}) (C₃ : (H.induce {v | ρ v ≠ 1}).Walk u₃ u₃)
        (u₀ v₀ : V),
        C₂.IsCycle ∧ Odd C₂.length ∧
        C₃.IsCycle ∧ Odd C₃.length ∧
        ∃ (hu₂ : ρ u₀ ≠ 2) (hv₃ : ρ v₀ ≠ 1) (hu₀ : ρ u₀ ≠ 0) (hv₀ : ρ v₀ ≠ 0),
          ⟨u₀, hu₂⟩ ∈ C₂.support ∧ ⟨v₀, hv₃⟩ ∈ C₃.support ∧
          ρ u₀ = 1 ∧ ρ v₀ = 2 ∧
          (H.induce {v | ρ v ≠ 0}).Reachable ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ := by
  classical
  let ρ := recolorComponents H π
  have hrx : ρ x = 0 := recolorComponents_apply_eq_zero π hx
  have hry : ρ y = 0 := recolorComponents_apply_eq_zero π hy
  refine ⟨hrx, hry, ?_⟩
  obtain ⟨u₃, C₃, hC₃, hC₃odd⟩ :=
    exists_odd_cycle_induce_color_ne hH ρ hrx hry (Or.inl rfl)
  -- Show `C₃` cannot stay entirely inside `{v | π v ≠ 2}`, otherwise its `ρ = 2` vertex
  -- witnesses `meetsPi3OddCycle`, contradicting `ρ = 2 ≠ π`.
  have hex_meets : ∃ (v₀ : V) (hv₃ : ρ v₀ ≠ 1) (hv₀ : ρ v₀ ≠ 0),
      ⟨v₀, hv₃⟩ ∈ C₃.support ∧ ρ v₀ = 2 ∧
      meetsPi3OddCycle H π
        ((H.induce {w | π w ≠ 0}).connectedComponentMk
          ⟨v₀, (recolorComponents_eq_zero_iff π v₀).not.mp hv₀⟩) := by
    have hex_col2 : ∃ w ∈ C₃.support, ρ w.1 = 2 := by
      by_contra hno2
      push Not at hno2
      have hzero : ∀ w ∈ C₃.support, ρ w.1 = 0 := by
        intro w hw
        have h1 : ρ w.1 ≠ 1 := w.2
        have h2 : ρ w.1 ≠ 2 := hno2 w hw
        omega
      exact not_exists_odd_cycle_all_color_zero H ρ hC₃ hzero
    by_contra hnot_meets
    push Not at hnot_meets
    have hpi_ne_two : ∀ w ∈ C₃.support, π w.1 ≠ 2 := by
      intro w hw
      by_cases hw0 : ρ w.1 = 0
      · rw [(recolorComponents_eq_zero_iff π w.1).mp hw0]
        decide
      · have hw2 : ρ w.1 = 2 := by
          have hw1 : ρ w.1 ≠ 1 := w.2
          omega
        have hnotm : ¬ meetsPi3OddCycle H π
            ((H.induce {v | π v ≠ 0}).connectedComponentMk
              ⟨w.1, (recolorComponents_eq_zero_iff π w.1).not.mp hw0⟩) :=
          hnot_meets w.1 w.2 hw0 hw hw2
        have hwpi0 : π w.1 ≠ 0 := (recolorComponents_eq_zero_iff π w.1).not.mp hw0
        have hwρ : ρ w.1 = if π w.1 = 1 then 2 else 1 := by
          change recolorComponents H π w.1 = _
          rw [recolorComponents_apply]
          unfold recolorFn
          simp only [hwpi0, ↓reduceDIte]
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnotm]
          convert rfl
        rw [hw2] at hwρ
        split_ifs at hwρ with h1
        · rw [h1]; decide
        · contradiction
    -- Lift `C₃` into `H` and then induce it into `H.induce {v | π v ≠ 2}`.
    have hC₃H : (C₃.map (Embedding.induce {v | ρ v ≠ 1}).toHom).IsCycle :=
      hC₃.map Subtype.coe_injective
    have hsupp_ne : ∀ z ∈ (C₃.map (Embedding.induce {v | ρ v ≠ 1}).toHom).support, π z ≠ 2 := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hpi_ne_two w hw
    let C' := (C₃.map (Embedding.induce {v | ρ v ≠ 1}).toHom).induce {v | π v ≠ 2} hsupp_ne
    have hC'map : C'.map (Embedding.induce {v | π v ≠ 2}).toHom =
        C₃.map (Embedding.induce {v | ρ v ≠ 1}).toHom :=
      Walk.map_induce _ _
    have hC' : C'.IsCycle := by
      refine Walk.IsCycle.of_map (f := (Embedding.induce {v | π v ≠ 2}).toHom) ?_
      rw [hC'map]
      exact hC₃H
    have hC'odd : Odd C'.length := by
      have hlen : C'.length = C₃.length := by
        dsimp only [C']
        rw [length_induce_eq, Walk.length_map]
      exact hlen ▸ hC₃odd
    obtain ⟨w₀, hw₀_supp, hw₀_col⟩ := hex_col2
    have hw₀_pi0 : π w₀.1 ≠ 0 := by
      intro h0
      have hr0 : ρ w₀.1 = 0 := recolorComponents_apply_eq_zero π h0
      rw [hw₀_col] at hr0
      exact absurd hr0 (by decide)
    have hw₀_pi2 : π w₀.1 ≠ 2 := hpi_ne_two w₀ hw₀_supp
    have hw₀_mem_C' : ⟨w₀.1, hw₀_pi2⟩ ∈ C'.support := by
      rw [Walk.support_induce, List.mem_attachWith, Walk.support_map, List.mem_map]
      exact ⟨w₀, hw₀_supp, rfl⟩
    have hw₀_ne0 : ρ w₀.1 ≠ 0 := by rw [hw₀_col]; decide
    exact hnot_meets w₀.1 w₀.2 hw₀_ne0 hw₀_supp hw₀_col
      ⟨⟨u₃.1, hpi_ne_two u₃ C₃.start_mem_support⟩, C', ⟨w₀.1, hw₀_pi0⟩,
        hC', hC'odd, ⟨hw₀_pi2, hw₀_mem_C'⟩, rfl⟩
  obtain ⟨v₀, hv₃, hv₀, hv₀_supp, hv₀_col, uπ, Cπ, zπ, hCπ, hCπodd, ⟨hzπ_pi2, hzπ_supp⟩, hK⟩ :=
    hex_meets
  -- Transfer the odd cycle `Cπ` in `H - π₃` into `H - ρ₃`.
  have hCπH : (Cπ.map (Embedding.induce {v | π v ≠ 2}).toHom).IsCycle :=
    hCπ.map Subtype.coe_injective
  have hsupp_rho3 :
      ∀ z ∈ (Cπ.map (Embedding.induce {v | π v ≠ 2}).toHom).support, ρ z ≠ 2 := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    change ρ w.1 ≠ 2
    by_cases hw0 : π w.1 = 0
    · rw [recolorComponents_apply_eq_zero π hw0]
      decide
    · have hm : meetsPi3OddCycle H π
          ((H.induce {v | π v ≠ 0}).connectedComponentMk ⟨w.1, hw0⟩) :=
        ⟨uπ, Cπ, ⟨w.1, hw0⟩, hCπ, hCπodd, ⟨w.2, hw⟩, rfl⟩
      have hw_eq : ρ w.1 = π w.1 := by
        change recolorComponents H π w.1 = π w.1
        rw [recolorComponents_apply]
        unfold recolorFn
        simp [hw0, hm]
      rw [hw_eq]
      exact w.2
  let C₂ := (Cπ.map (Embedding.induce {v | π v ≠ 2}).toHom).induce {v | ρ v ≠ 2} hsupp_rho3
  have hC₂map : C₂.map (Embedding.induce {v | ρ v ≠ 2}).toHom =
      Cπ.map (Embedding.induce {v | π v ≠ 2}).toHom :=
    Walk.map_induce _ _
  have hC₂ : C₂.IsCycle := by
    refine Walk.IsCycle.of_map (f := (Embedding.induce {v | ρ v ≠ 2}).toHom) ?_
    rw [hC₂map]
    exact hCπH
  have hC₂odd : Odd C₂.length := by
    have hlen : C₂.length = Cπ.length := by
      dsimp only [C₂]
      rw [length_induce_eq, Walk.length_map]
    exact hlen ▸ hCπodd
  have hzπ_ne0 : ρ zπ.1 ≠ 0 :=
    (recolorComponents_eq_zero_iff π zπ.1).not.mpr zπ.2
  have hzπ_rho2 : ρ zπ.1 ≠ 2 := by
    apply hsupp_rho3
    rw [Walk.support_map, List.mem_map]
    exact ⟨⟨zπ.1, hzπ_pi2⟩, hzπ_supp, rfl⟩
  have hzπ_col1 : ρ zπ.1 = 1 := by omega
  have hzπ_mem_C₂ : ⟨zπ.1, hzπ_rho2⟩ ∈ C₂.support := by
    rw [Walk.support_induce, List.mem_attachWith, Walk.support_map, List.mem_map]
    exact ⟨⟨zπ.1, hzπ_pi2⟩, hzπ_supp, rfl⟩
  -- `zπ` and `v₀` lie in the same connected component of `H - π₁ = H - ρ₁`.
  have hreach_pi : (H.induce {v | π v ≠ 0}).Reachable zπ
      ⟨v₀, (recolorComponents_eq_zero_iff π v₀).not.mp hv₀⟩ :=
    ConnectedComponent.exact hK
  obtain ⟨W_pi⟩ := hreach_pi
  have hW_rho_supp : ∀ w ∈ (W_pi.map (Embedding.induce {v | π v ≠ 0}).toHom).support, ρ w ≠ 0 := by
    intro w hw
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact (recolorComponents_eq_zero_iff π a.1).not.mpr a.2
  let W_rho := (W_pi.map (Embedding.induce {v | π v ≠ 0}).toHom).induce {v | ρ v ≠ 0} hW_rho_supp
  exact ⟨⟨uπ.1, hsupp_rho3 uπ.1 (Walk.start_mem_support _)⟩, C₂, u₃, C₃, zπ.1, v₀,
    hC₂, hC₂odd, hC₃, hC₃odd, hzπ_rho2, hv₃, hzπ_ne0, hv₀, hzπ_mem_C₂, hv₀_supp,
    hzπ_col1, hv₀_col, ⟨W_rho⟩⟩

end ComponentRecoloring

end Papers.arxiv_2308_05277
