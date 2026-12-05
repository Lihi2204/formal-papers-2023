module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevil Anto, Manu Basavaraju, Suresh
   Manjanath Hegde, Shashanka Kulamarva, "Upper bounds on the acyclic chromatic index of
   degenerate graphs", arXiv:2305.01948, https://arxiv.org/abs/2305.01948, DOI:
   https://doi.org/10.1016/j.disc.2024.113898. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Acyclic

/-!
# Partial Edge Colorings and Local Recoloring Operations

This module develops the finite partial edge-coloring calculus on spanning subgraphs `H ≤ G` under
standard Lean axioms:

- `Papers.arxiv_2305_01948.incidentColors` (`F_x(f)`): colors appearing on edges incident to
  vertex `x`.
- `Papers.arxiv_2305_01948.tailColors` (`F_{uv}(f)`): colors on edges incident to `v` other than
  `uv`.
- Local coloring modifications: extending by one edge (`extendEdge` and `extendDelete`),
  single-edge recoloring (`recolorEdge`), and two-edge color exchange (`colorExchange`,
  `IsProperColorExchange`, `IsValidColorExchange`), together with properness and
  incidence-preservation lemmas.

## Main declarations

- `Papers.arxiv_2305_01948.incidentColors`, `Papers.arxiv_2305_01948.mem_incidentColors`,
  `Papers.arxiv_2305_01948.card_incidentColors_eq_degree`.
- `Papers.arxiv_2305_01948.tailColors`, `Papers.arxiv_2305_01948.mem_tailColors`,
  `Papers.arxiv_2305_01948.tailColors_eq_incidentColors_erase`,
  `Papers.arxiv_2305_01948.card_tailColors_eq_degree_sub_one`.
- `Papers.arxiv_2305_01948.extendEdge`, `Papers.arxiv_2305_01948.extendDelete`,
  `Papers.arxiv_2305_01948.recolorEdge`, `Papers.arxiv_2305_01948.colorExchange`,
  `Papers.arxiv_2305_01948.IsProperColorExchange`,
  `Papers.arxiv_2305_01948.IsValidColorExchange`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`), Section 2:
- Definition 1 (lines 74–79, partial edge coloring, `F_x`, `F_{uv}`): `incidentColors`,
  `tailColors`, `tailColors_eq_incidentColors_erase`.
- Definition 4 (lines 94–96, color exchange): `colorExchange`, `IsProperColorExchange`,
  `IsValidColorExchange`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

section PartialColoringSets

variable {V α : Type*}

/-- In a proper edge coloring, `u ↦ f.get x u _` is injective on neighbors of `x`. -/
theorem get_injOn_neighborFinset {H : SimpleGraph V} {f : H.EdgeLabeling α}
    (hf : H.IsProperEdgeColoring f) {x u v : V}
    (hu : H.Adj x u) (hv : H.Adj x v) (hcol : f.get x u hu = f.get x v hv) : u = v :=
  isProperEdgeColoring_iff_forall_adj.mp hf x u v hu hv hcol

variable [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The finset `F_x(f)` of colors appearing on edges incident to vertex `x` under `f`. -/
def incidentColors [DecidableEq α] (f : H.EdgeLabeling α) (x : V) : Finset α :=
  (H.neighborFinset x).attach.image fun ⟨y, hy⟩ ↦
    f.get x y ((H.mem_neighborFinset x y).mp hy)

/-- Definitional expansion of `incidentColors`. -/
theorem incidentColors_def [DecidableEq α] (f : H.EdgeLabeling α) (x : V) :
    incidentColors f x = (H.neighborFinset x).attach.image fun ⟨y, hy⟩ ↦
      f.get x y ((H.mem_neighborFinset x y).mp hy) := by
  rfl

@[simp]
theorem mem_incidentColors [DecidableEq α] {f : H.EdgeLabeling α} {x : V} {c : α} :
    c ∈ incidentColors f x ↔ ∃ y : V, ∃ h : H.Adj x y, f.get x y h = c := by
  simp only [incidentColors, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨y, hy, hcol⟩ ↦ ⟨y, (H.mem_neighborFinset x y).mp hy, hcol⟩,
    fun ⟨y, hy, hcol⟩ ↦ ⟨y, (H.mem_neighborFinset x y).mpr hy, hcol⟩⟩

/-- `#(incidentColors f x) ≤ H.degree x`. -/
theorem card_incidentColors_le_degree [DecidableEq α] (f : H.EdgeLabeling α) (x : V) :
    #(incidentColors f x) ≤ H.degree x := by
  rw [incidentColors, ← card_neighborFinset_eq_degree]
  exact Finset.card_image_le.trans_eq Finset.card_attach

/-- In a proper edge coloring, `#(incidentColors f x) = H.degree x`. -/
theorem card_incidentColors_eq_degree [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) (x : V) :
    #(incidentColors f x) = H.degree x := by
  rw [incidentColors, ← card_neighborFinset_eq_degree]
  refine (Finset.card_image_of_injective _ fun ⟨u, hu⟩ ⟨v, hv⟩ hcol ↦ ?_).trans
    Finset.card_attach
  exact Subtype.ext (get_injOn_neighborFinset hf
    ((H.mem_neighborFinset x u).mp hu) ((H.mem_neighborFinset x v).mp hv) hcol)

/-- The finset `F_{uv}(f)` of colors on edges incident to `v` excluding `uv` (equals
`F_v(f) \ {f(uv)}` when `H.Adj u v` and `f` is proper, and equals `F_v(f)` when `¬ H.Adj u v`). -/
def tailColors [DecidableEq V] [DecidableEq α] (f : H.EdgeLabeling α) (u v : V) : Finset α :=
  ((H.neighborFinset v).erase u).attach.image fun ⟨w, hw⟩ ↦
    f.get v w ((H.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw))

/-- Definitional expansion of `tailColors`. -/
theorem tailColors_def [DecidableEq V] [DecidableEq α] (f : H.EdgeLabeling α) (u v : V) :
    tailColors f u v = ((H.neighborFinset v).erase u).attach.image fun ⟨w, hw⟩ ↦
      f.get v w ((H.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw)) := by
  rfl

@[simp]
theorem mem_tailColors [DecidableEq V] [DecidableEq α] {f : H.EdgeLabeling α} {u v : V}
    {c : α} :
    c ∈ tailColors f u v ↔ ∃ w : V, ∃ h : H.Adj v w, w ≠ u ∧ f.get v w h = c := by
  simp only [tailColors, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase, mem_neighborFinset]
  exact ⟨fun ⟨w, ⟨hne, hadj⟩, hcol⟩ ↦ ⟨w, hadj, hne, hcol⟩,
    fun ⟨w, hadj, hne, hcol⟩ ↦ ⟨w, ⟨hne, hadj⟩, hcol⟩⟩

/-- When `H.Adj u v` in a proper coloring `f`, `tailColors f u v = (incidentColors f v).erase
(f.get u v huv)`. -/
theorem tailColors_eq_incidentColors_erase [DecidableEq V] [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v : V} (huv : H.Adj u v) :
    tailColors f u v = (incidentColors f v).erase (f.get u v huv) := by
  ext c
  simp only [mem_tailColors, Finset.mem_erase, mem_incidentColors]
  constructor
  · rintro ⟨w, hvw, hwu, rfl⟩
    refine ⟨fun heq ↦ hwu ?_, w, hvw, rfl⟩
    exact get_injOn_neighborFinset hf hvw huv.symm (heq.trans (f.get_comm v u huv))
  · rintro ⟨hc, w, hvw, rfl⟩
    refine ⟨w, hvw, fun hwu ↦ hc ?_, rfl⟩
    subst hwu
    exact (f.get_comm v w huv).symm

/-- When `¬ H.Adj u v`, `tailColors f u v = incidentColors f v`. -/
theorem tailColors_eq_incidentColors_of_not_adj [DecidableEq V] [DecidableEq α]
    (f : H.EdgeLabeling α) {u v : V} (huv : ¬ H.Adj u v) :
    tailColors f u v = incidentColors f v := by
  ext c
  simp only [mem_tailColors, mem_incidentColors]
  exact ⟨fun ⟨w, hvw, _, hcol⟩ ↦ ⟨w, hvw, hcol⟩,
    fun ⟨w, hvw, hcol⟩ ↦ ⟨w, hvw, fun hwu ↦ huv ((hwu ▸ hvw).symm), hcol⟩⟩

/-- Every color in `tailColors f u v` lies in `incidentColors f v`. -/
theorem tailColors_subset_incidentColors [DecidableEq V] [DecidableEq α]
    (f : H.EdgeLabeling α) (u v : V) : tailColors f u v ⊆ incidentColors f v := by
  intro c hc
  rw [mem_tailColors] at hc
  rcases hc with ⟨w, hvw, _, hcol⟩
  exact mem_incidentColors.mpr ⟨w, hvw, hcol⟩

/-- `#(tailColors f u v) ≤ H.degree v`. -/
theorem card_tailColors_le_degree [DecidableEq V] [DecidableEq α]
    (f : H.EdgeLabeling α) (u v : V) : #(tailColors f u v) ≤ H.degree v :=
  (Finset.card_le_card (tailColors_subset_incidentColors f u v)).trans
    (card_incidentColors_le_degree f v)

/-- When `H.Adj u v`, `#(tailColors f u v) ≤ H.degree v - 1`. -/
theorem card_tailColors_le_degree_sub_one [DecidableEq V] [DecidableEq α]
    (f : H.EdgeLabeling α) {u v : V} (huv : H.Adj u v) :
    #(tailColors f u v) ≤ H.degree v - 1 := by
  rw [tailColors, ← card_neighborFinset_eq_degree,
    ← Finset.card_erase_of_mem ((H.mem_neighborFinset v u).mpr huv.symm)]
  exact Finset.card_image_le.trans_eq Finset.card_attach

/-- In a proper coloring, when `H.Adj u v`, `#(tailColors f u v) = H.degree v - 1`. -/
theorem card_tailColors_eq_degree_sub_one [DecidableEq V] [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v : V} (huv : H.Adj u v) :
    #(tailColors f u v) = H.degree v - 1 := by
  rw [tailColors_eq_incidentColors_erase hf huv, Finset.card_erase_of_mem,
    card_incidentColors_eq_degree hf]
  exact mem_incidentColors.mpr ⟨u, huv.symm, (f.get_comm v u huv).symm⟩

/-- In a proper edge coloring, the number of neighbors of `x` whose incident edge color satisfies
`P` equals `#((incidentColors f x).filter P)`. -/
theorem card_filter_neighborFinset_eq_card_image [DecidableEq α]
    {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) (x : V)
    (P : α → Prop) [DecidablePred P] :
    #((H.neighborFinset x).filter fun u ↦ ∃ h : H.Adj x u, P (f.get x u h)) =
      #((incidentColors f x).filter P) := by
  refine Finset.card_bij
    (fun u hu ↦ f.get x u ((H.mem_neighborFinset x u).mp (Finset.mem_filter.mp hu).1))
    (fun u hu ↦ Finset.mem_filter.mpr ⟨mem_incidentColors.mpr
      ⟨u, (H.mem_neighborFinset x u).mp (Finset.mem_filter.mp hu).1, rfl⟩,
      let ⟨_, hp⟩ := (Finset.mem_filter.mp hu).2; hp⟩)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ get_injOn_neighborFinset hf
      ((H.mem_neighborFinset x u₁).mp (Finset.mem_filter.mp hu₁).1)
      ((H.mem_neighborFinset x u₂).mp (Finset.mem_filter.mp hu₂).1) heq)
    (fun c hc ↦ ?_)
  obtain ⟨hc_inc, hcP⟩ := Finset.mem_filter.mp hc
  obtain ⟨u, hu, rfl⟩ := mem_incidentColors.mp hc_inc
  exact ⟨u, Finset.mem_filter.mpr ⟨(H.mem_neighborFinset x u).mpr hu, hu, hcP⟩, rfl⟩

end PartialColoringSets

section ModifyColoring

variable {V α : Type*}

/-- Any edge `s(a, b) ≠ s(u, v)` adjacent in `H ⊔ fromEdgeSet {s(u, v)}` is already adjacent
in `H`. -/
theorem adj_of_sup_fromEdgeSet_ne {H : SimpleGraph V} {u v a b : V}
    (hab : (H ⊔ fromEdgeSet {s(u, v)}).Adj a b) (hne : s(a, b) ≠ s(u, v)) : H.Adj a b := by
  rcases hab with h | h
  · exact h
  · simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at h
    exact (hne h.1).elim

/-- Any edge `s(a, b) ≠ s(x, y)` adjacent in `G` remains adjacent in `G.deleteEdges {s(x, y)}`. -/
theorem adj_deleteEdges_singleton_of_ne {G : SimpleGraph V} {x y a b : V}
    (hab : G.Adj a b) (hne : s(a, b) ≠ s(x, y)) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj a b :=
  deleteEdges_adj.mpr ⟨hab, hne⟩

/-- Deleting `{s(x, y)}` and re-adjoining `fromEdgeSet {s(x, y)}` recovers `G` when `G.Adj x y`. -/
theorem deleteEdges_singleton_sup_fromEdgeSet {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    G.deleteEdges ({s(x, y)} : Set (Sym2 V)) ⊔ fromEdgeSet {s(x, y)} = G := by
  ext a b
  simp only [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hab, _⟩ | ⟨hs, _⟩)
    · exact hab
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · intro hab
    by_cases hs : s(a, b) = s(x, y)
    · exact Or.inr ⟨hs, hab.ne⟩
    · exact Or.inl ⟨hab, hs⟩

section DecidableVert

variable [DecidableEq V]

/-- Extend a partial edge coloring `f : H.EdgeLabeling α` by assigning color `c` to the pair
`s(u, v)`. -/
def extendEdge {H : SimpleGraph V} (f : H.EdgeLabeling α) (u v : V) (c : α) :
    (H ⊔ fromEdgeSet {s(u, v)}).EdgeLabeling α := fun ⟨e, he⟩ ↦
  if h : e = s(u, v) then c
  else f ⟨e, by
    induction e using Sym2.ind with | _ a b =>
    exact adj_of_sup_fromEdgeSet_ne he h⟩

/-- Definitional expansion of `extendEdge`. -/
theorem extendEdge_def {H : SimpleGraph V} (f : H.EdgeLabeling α) (u v : V) (c : α) :
    extendEdge f u v c = fun ⟨e, he⟩ ↦
      if h : e = s(u, v) then c
      else f ⟨e, by
        induction e using Sym2.ind with | _ a b =>
        exact adj_of_sup_fromEdgeSet_ne he h⟩ := by
  rfl

@[simp]
theorem extendEdge_get_self {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v : V} (c : α)
    (h : (H ⊔ fromEdgeSet {s(u, v)}).Adj u v) :
    (extendEdge f u v c).get u v h = c := by
  simp [EdgeLabeling.get, extendEdge]

@[simp]
theorem extendEdge_get_symm {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v : V} (c : α)
    (h : (H ⊔ fromEdgeSet {s(u, v)}).Adj v u) :
    (extendEdge f u v c).get v u h = c := by
  simp [EdgeLabeling.get, extendEdge, Sym2.eq_swap]

/-- Value of `extendEdge f u v c` on any edge `s(a, b) ≠ s(u, v)`. -/
theorem extendEdge_get_of_ne {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v a b : V} (c : α)
    (h : (H ⊔ fromEdgeSet {s(u, v)}).Adj a b) (hne : s(a, b) ≠ s(u, v)) :
    (extendEdge f u v c).get a b h = f.get a b (adj_of_sup_fromEdgeSet_ne h hne) := by
  simp [EdgeLabeling.get, extendEdge, hne]

/-- Extend an edge labeling of `G.deleteEdges {s(x, y)}` to all of `G` by assigning color `c` to
the deleted edge `s(x, y)`. -/
def extendDelete {G : SimpleGraph V} {x y : V}
    (f : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α) (c : α) :
    G.EdgeLabeling α := fun ⟨e, he⟩ ↦
  if h : e = s(x, y) then c
  else f ⟨e, by
    induction e using Sym2.ind with | _ a b =>
    exact adj_deleteEdges_singleton_of_ne he h⟩

/-- Definitional expansion of `extendDelete`. -/
theorem extendDelete_def {G : SimpleGraph V} {x y : V}
    (f : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α) (c : α) :
    extendDelete f c = fun ⟨e, he⟩ ↦
      if h : e = s(x, y) then c
      else f ⟨e, by
        induction e using Sym2.ind with | _ a b =>
        exact adj_deleteEdges_singleton_of_ne he h⟩ := by
  rfl

@[simp]
theorem extendDelete_get_self {G : SimpleGraph V} {x y : V}
    (f : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α) (c : α) (h : G.Adj x y) :
    (extendDelete f c).get x y h = c := by
  simp [EdgeLabeling.get, extendDelete]

@[simp]
theorem extendDelete_get_symm {G : SimpleGraph V} {x y : V}
    (f : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α) (c : α) (h : G.Adj y x) :
    (extendDelete f c).get y x h = c := by
  simp [EdgeLabeling.get, extendDelete, Sym2.eq_swap]

/-- Value of `extendDelete f c` on any edge `s(a, b) ≠ s(x, y)`. -/
theorem extendDelete_get_of_ne {G : SimpleGraph V} {x y a b : V}
    (f : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α) (c : α) (h : G.Adj a b)
    (hne : s(a, b) ≠ s(x, y)) :
    (extendDelete f c).get a b h =
      f.get a b (adj_deleteEdges_singleton_of_ne h hne) := by
  simp [EdgeLabeling.get, extendDelete, hne]

/-- Extending a proper edge coloring across a non-adjacent pair `s(u, v)` using a color absent
from `incidentColors f u` and `incidentColors f v` yields a proper edge coloring. -/
theorem isProperEdgeColoring_extendEdge [Fintype V] [DecidableEq α] {H : SimpleGraph V}
    [DecidableRel H.Adj] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v : V}
    {c : α} (hcu : c ∉ incidentColors f u) (hcv : c ∉ incidentColors f v) :
    (H ⊔ fromEdgeSet {s(u, v)}).IsProperEdgeColoring (extendEdge f u v c) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro w z₁ z₂ h₁ h₂ hcol
  change (extendEdge f u v c).get w z₁ h₁ = (extendEdge f u v c).get w z₂ h₂ at hcol
  by_cases hs₁ : s(w, z₁) = s(u, v) <;> by_cases hs₂ : s(w, z₂) = s(u, v)
  · rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (h₁.ne h.symm).elim
  · have h₂' : H.Adj w z₂ := adj_of_sup_fromEdgeSet_ne h₂ hs₂
    simp only [EdgeLabeling.get, extendEdge, hs₁, hs₂, ↓reduceDIte] at hcol
    rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcu (mem_incidentColors.mpr ⟨z₂, h₂', hcol.symm⟩))
    · exact False.elim (hcv (mem_incidentColors.mpr ⟨z₂, h₂', hcol.symm⟩))
  · have h₁' : H.Adj w z₁ := adj_of_sup_fromEdgeSet_ne h₁ hs₁
    simp only [EdgeLabeling.get, extendEdge, hs₁, hs₂, ↓reduceDIte] at hcol
    rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcu (mem_incidentColors.mpr ⟨z₁, h₁', hcol⟩))
    · exact False.elim (hcv (mem_incidentColors.mpr ⟨z₁, h₁', hcol⟩))
  · rw [extendEdge_get_of_ne f c h₁ hs₁, extendEdge_get_of_ne f c h₂ hs₂] at hcol
    exact get_injOn_neighborFinset hf (adj_of_sup_fromEdgeSet_ne h₁ hs₁)
      (adj_of_sup_fromEdgeSet_ne h₂ hs₂) hcol

/-- Extending a proper partial edge coloring on `G.deleteEdges {s(x, y)}` by a color absent at
both `x` and `y` yields a proper edge coloring of `G`. -/
theorem isProperEdgeColoring_extendDelete [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V}
    {f : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hf : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsProperEdgeColoring f) {c : α}
    (hcx : c ∉ incidentColors f x) (hcy : c ∉ incidentColors f y) :
    G.IsProperEdgeColoring (extendDelete f c) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro w z₁ z₂ h₁ h₂ hcol
  change (extendDelete f c).get w z₁ h₁ = (extendDelete f c).get w z₂ h₂ at hcol
  by_cases hs₁ : s(w, z₁) = s(x, y) <;> by_cases hs₂ : s(w, z₂) = s(x, y)
  · rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (h₁.ne h.symm).elim
  · simp only [EdgeLabeling.get, extendDelete, hs₁, hs₂, ↓reduceDIte] at hcol
    rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcx (mem_incidentColors.mpr
        ⟨z₂, adj_deleteEdges_singleton_of_ne h₂ hs₂, hcol.symm⟩))
    · exact False.elim (hcy (mem_incidentColors.mpr
        ⟨z₂, adj_deleteEdges_singleton_of_ne h₂ hs₂, hcol.symm⟩))
  · simp only [EdgeLabeling.get, extendDelete, hs₁, hs₂, ↓reduceDIte] at hcol
    rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcx (mem_incidentColors.mpr
        ⟨z₁, adj_deleteEdges_singleton_of_ne h₁ hs₁, hcol⟩))
    · exact False.elim (hcy (mem_incidentColors.mpr
        ⟨z₁, adj_deleteEdges_singleton_of_ne h₁ hs₁, hcol⟩))
  · rw [extendDelete_get_of_ne f c h₁ hs₁, extendDelete_get_of_ne f c h₂ hs₂] at hcol
    exact get_injOn_neighborFinset hf (adj_deleteEdges_singleton_of_ne h₁ hs₁)
      (adj_deleteEdges_singleton_of_ne h₂ hs₂) hcol

/-- Recolor a single edge `s(u, v)` of `H` to color `c`. -/
def recolorEdge {H : SimpleGraph V} (f : H.EdgeLabeling α) (u v : V) (c : α) :
    H.EdgeLabeling α := fun e ↦
  if e.1 = s(u, v) then c else f e

/-- Definitional expansion of `recolorEdge`. -/
theorem recolorEdge_def {H : SimpleGraph V} (f : H.EdgeLabeling α) (u v : V) (c : α) :
    recolorEdge f u v c = fun e ↦ if e.1 = s(u, v) then c else f e := by
  rfl

@[simp]
theorem recolorEdge_get_self {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v : V} (c : α)
    (h : H.Adj u v) : (recolorEdge f u v c).get u v h = c := by
  simp [EdgeLabeling.get, recolorEdge]

@[simp]
theorem recolorEdge_get_symm {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v : V} (c : α)
    (h : H.Adj v u) : (recolorEdge f u v c).get v u h = c := by
  simp [EdgeLabeling.get, recolorEdge, Sym2.eq_swap]

/-- Value of `recolorEdge f u v c` on any edge `s(a, b) ≠ s(u, v)`. -/
theorem recolorEdge_get_of_ne {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v a b : V} (c : α)
    (h : H.Adj a b) (hne : s(a, b) ≠ s(u, v)) :
    (recolorEdge f u v c).get a b h = f.get a b h := by
  simp [EdgeLabeling.get, recolorEdge, hne]

/-- Recoloring an edge to its existing color leaves `f` unchanged. -/
theorem recolorEdge_self {H : SimpleGraph V} (f : H.EdgeLabeling α) {u v : V} (h : H.Adj u v) :
    recolorEdge f u v (f.get u v h) = f := by
  ext a b hab
  by_cases hne : s(a, b) = s(u, v)
  · simp only [recolorEdge, EdgeLabeling.get, hne, ↓reduceIte]
  · exact recolorEdge_get_of_ne f _ hab hne

/-- `recolorEdge f u v c` is symmetric in `u` and `v`. -/
theorem recolorEdge_symm {H : SimpleGraph V} (f : H.EdgeLabeling α) (u v : V) (c : α) :
    recolorEdge f u v c = recolorEdge f v u c := by
  funext e
  simp [recolorEdge, Sym2.eq_swap]

/-- Incident colors at any vertex `w ∉ {u, v}` are preserved by recoloring `s(u, v)`. -/
theorem incidentColors_recolorEdge_of_ne [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] (f : H.EdgeLabeling α) {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) (c : α) :
    incidentColors (recolorEdge f u v c) w = incidentColors f w := by
  ext col
  simp only [mem_incidentColors]
  refine exists₂_congr fun z hz ↦ ?_
  have hne : s(w, z) ≠ s(u, v) := fun heq ↦
    (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w z)).elim hwu hwv
  rw [recolorEdge_get_of_ne f c hz hne]

/-- Incident colors at `u` after recoloring `s(u, v)` to `c` equal `insert c (tailColors f v u)`. -/
theorem incidentColors_recolorEdge_left [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] (f : H.EdgeLabeling α) {u v : V} (huv : H.Adj u v) (c : α) :
    incidentColors (recolorEdge f u v c) u = insert c (tailColors f v u) := by
  ext col
  simp only [mem_incidentColors, Finset.mem_insert, mem_tailColors]
  constructor
  · rintro ⟨w, huw, rfl⟩
    by_cases hwv : w = v
    · subst hwv; exact Or.inl (recolorEdge_get_self f c huw)
    · have hne : s(u, w) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨_, hwu⟩
        · exact hwv hw
        · exact huw.ne hwu.symm
      exact Or.inr ⟨w, huw, hwv, (recolorEdge_get_of_ne f c huw hne).symm⟩
  · rintro (hcol | ⟨w, huw, hwv, rfl⟩)
    · exact ⟨v, huv, hcol ▸ recolorEdge_get_self f c huv⟩
    · have hne : s(u, w) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨_, hwu⟩
        · exact hwv hw
        · exact huw.ne hwu.symm
      exact ⟨w, huw, recolorEdge_get_of_ne f c huw hne⟩

/-- `tailColors _ a w` is unchanged at any vertex `w ∉ {u, v}` after recoloring `s(u, v)`. -/
theorem tailColors_recolorEdge_of_not_mem [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] (f : H.EdgeLabeling α) {u v : V} (a w : V) (hwu : w ≠ u) (hwv : w ≠ v)
    (c : α) : tailColors (recolorEdge f u v c) a w = tailColors f a w := by
  ext col
  simp only [mem_tailColors]
  refine exists₂_congr fun z hz ↦ and_congr_right fun _ ↦ ?_
  have hne : s(w, z) ≠ s(u, v) := fun heq ↦
    (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w z)).elim hwu hwv
  rw [recolorEdge_get_of_ne f c hz hne]

/-- `tailColors _ u v` excludes `s(u, v)` and is thus preserved by recoloring `s(u, v)`. -/
theorem tailColors_recolorEdge_left [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] (f : H.EdgeLabeling α) (u v : V) (c : α) :
    tailColors (recolorEdge f u v c) u v = tailColors f u v := by
  ext col
  simp only [mem_tailColors]
  refine exists₂_congr fun z hz ↦ and_congr_right fun hne_u ↦ ?_
  have hne : s(v, z) ≠ s(u, v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hzv⟩ | ⟨_, hzu⟩
    · exact hz.ne hzv.symm
    · exact hne_u hzu
  rw [recolorEdge_get_of_ne f c hz hne]

/-- Symmetric form of `tailColors_recolorEdge_left`. -/
theorem tailColors_recolorEdge_right [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] (f : H.EdgeLabeling α) (u v : V) (c : α) :
    tailColors (recolorEdge f u v c) v u = tailColors f v u := by
  rw [recolorEdge_symm]
  exact tailColors_recolorEdge_left f v u c

/-- For any vertex `w ≠ u`, `tailColors _ u w` is unchanged by recoloring `s(u, v)`. -/
theorem tailColors_recolorEdge_of_ne_left [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] (f : H.EdgeLabeling α) {u v w : V} (hwu : w ≠ u) (c : α) :
    tailColors (recolorEdge f u v c) u w = tailColors f u w := by
  by_cases hwv : w = v
  · subst hwv; exact tailColors_recolorEdge_left f u w c
  · exact tailColors_recolorEdge_of_not_mem f u w hwu hwv c

/-- If `c` is outside `tailColors f v u ∪ tailColors f u v`, recoloring `s(u, v)` to `c` produces a
proper edge coloring. -/
theorem isProperEdgeColoring_recolorEdge [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableEq α] {f : H.EdgeLabeling α} (hf : H.IsProperEdgeColoring f) {u v : V}
    {c : α} (hcu : c ∉ tailColors f v u) (hcv : c ∉ tailColors f u v) :
    H.IsProperEdgeColoring (recolorEdge f u v c) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro w z₁ z₂ h₁ h₂ hcol
  change (recolorEdge f u v c).get w z₁ h₁ = (recolorEdge f u v c).get w z₂ h₂ at hcol
  by_cases hs₁ : s(w, z₁) = s(u, v) <;> by_cases hs₂ : s(w, z₂) = s(u, v)
  · rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (h₁.ne h.symm).elim
  · simp only [EdgeLabeling.get, recolorEdge, hs₁, hs₂, ↓reduceIte] at hcol
    rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcu (mem_tailColors.mpr
        ⟨z₂, h₂, fun hz ↦ hs₂ (by subst hz; rfl), hcol.symm⟩))
    · exact False.elim (hcv (mem_tailColors.mpr
        ⟨z₂, h₂, fun hz ↦ hs₂ (by subst hz; exact Sym2.eq_swap), hcol.symm⟩))
  · simp only [EdgeLabeling.get, recolorEdge, hs₁, hs₂, ↓reduceIte] at hcol
    rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hcu (mem_tailColors.mpr
        ⟨z₁, h₁, fun hz ↦ hs₁ (by subst hz; rfl), hcol⟩))
    · exact False.elim (hcv (mem_tailColors.mpr
        ⟨z₁, h₁, fun hz ↦ hs₁ (by subst hz; exact Sym2.eq_swap), hcol⟩))
  · rw [recolorEdge_get_of_ne f c h₁ hs₁, recolorEdge_get_of_ne f c h₂ hs₂] at hcol
    exact get_injOn_neighborFinset hf h₁ h₂ hcol

/-- Color exchange with respect to adjacent edges `s(u, a)` and `s(u, b)`: swaps the colors
assigned to `s(u, a)` and `s(u, b)` and leaves all other edges unchanged. -/
def colorExchange {H : SimpleGraph V} (f : H.EdgeLabeling α) (u a b : V)
    (hua : H.Adj u a) (hub : H.Adj u b) : H.EdgeLabeling α := fun e ↦
  if e.1 = s(u, a) then f.get u b hub
  else if e.1 = s(u, b) then f.get u a hua
  else f e

/-- Definitional expansion of `colorExchange`. -/
theorem colorExchange_def {H : SimpleGraph V} (f : H.EdgeLabeling α) (u a b : V)
    (hua : H.Adj u a) (hub : H.Adj u b) :
    colorExchange f u a b hua hub = fun e ↦
      if e.1 = s(u, a) then f.get u b hub
      else if e.1 = s(u, b) then f.get u a hua
      else f e := by
  rfl

/-- A color exchange with respect to `s(u, a)` and `s(u, b)` is *proper* if the resulting coloring
is a proper edge coloring of `H`. -/
def IsProperColorExchange {H : SimpleGraph V} (f : H.EdgeLabeling α) (u a b : V)
    (hua : H.Adj u a) (hub : H.Adj u b) : Prop :=
  H.IsProperEdgeColoring (colorExchange f u a b hua hub)

/-- Definitional expansion of `IsProperColorExchange`. -/
theorem isProperColorExchange_def {H : SimpleGraph V} (f : H.EdgeLabeling α) (u a b : V)
    (hua : H.Adj u a) (hub : H.Adj u b) :
    IsProperColorExchange f u a b hua hub =
      H.IsProperEdgeColoring (colorExchange f u a b hua hub) := by
  rfl

@[simp, grind =]
theorem isProperColorExchange_iff {H : SimpleGraph V} {f : H.EdgeLabeling α} {u a b : V}
    {hua : H.Adj u a} {hub : H.Adj u b} :
    IsProperColorExchange f u a b hua hub ↔
      H.IsProperEdgeColoring (colorExchange f u a b hua hub) := by
  rfl

/-- A color exchange with respect to `s(u, a)` and `s(u, b)` is *valid* if the resulting coloring
is an acyclic edge coloring of `H`. -/
def IsValidColorExchange {H : SimpleGraph V} (f : H.EdgeLabeling α) (u a b : V)
    (hua : H.Adj u a) (hub : H.Adj u b) : Prop :=
  H.IsAcyclicEdgeColoring (colorExchange f u a b hua hub)

/-- Definitional expansion of `IsValidColorExchange`. -/
theorem isValidColorExchange_def {H : SimpleGraph V} (f : H.EdgeLabeling α) (u a b : V)
    (hua : H.Adj u a) (hub : H.Adj u b) :
    IsValidColorExchange f u a b hua hub =
      H.IsAcyclicEdgeColoring (colorExchange f u a b hua hub) := by
  rfl

@[simp, grind =]
theorem isValidColorExchange_iff {H : SimpleGraph V} {f : H.EdgeLabeling α} {u a b : V}
    {hua : H.Adj u a} {hub : H.Adj u b} :
    IsValidColorExchange f u a b hua hub ↔
      H.IsAcyclicEdgeColoring (colorExchange f u a b hua hub) := by
  rfl

@[simp]
theorem colorExchange_get_left {H : SimpleGraph V} (f : H.EdgeLabeling α) {u a b : V}
    (hua : H.Adj u a) (hub : H.Adj u b) :
    (colorExchange f u a b hua hub).get u a hua = f.get u b hub := by
  simp [EdgeLabeling.get, colorExchange]

@[simp]
theorem colorExchange_get_right {H : SimpleGraph V} (f : H.EdgeLabeling α) {u a b : V}
    (hua : H.Adj u a) (hub : H.Adj u b) :
    (colorExchange f u a b hua hub).get u b hub = f.get u a hua := by
  by_cases hab : a = b
  · subst hab; simp [EdgeLabeling.get, colorExchange]
  · have hne : s(u, b) ≠ s(u, a) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hab h.symm
      · exact hua.ne h
    simp [EdgeLabeling.get, colorExchange, hne]

/-- Value of `colorExchange f u a b` on any edge other than `s(u, a)` and `s(u, b)`. -/
theorem colorExchange_get_of_ne {H : SimpleGraph V} (f : H.EdgeLabeling α) {u a b v w : V}
    (hua : H.Adj u a) (hub : H.Adj u b) (hvw : H.Adj v w)
    (hna : s(v, w) ≠ s(u, a)) (hnb : s(v, w) ≠ s(u, b)) :
    (colorExchange f u a b hua hub).get v w hvw = f.get v w hvw := by
  simp [EdgeLabeling.get, colorExchange, hna, hnb]

end DecidableVert

end ModifyColoring

end Papers.arxiv_2305_01948
