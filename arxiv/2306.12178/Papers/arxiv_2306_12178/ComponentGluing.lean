module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kwaśny and Marcin Stawiski,
   "Breaking small automorphisms by list colourings", arXiv:2306.12178 (v1),
   https://arxiv.org/abs/2306.12178, DOI: https://doi.org/10.1002/jgt.23181.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_12178.Defs

import Mathlib.Tactic.FinCases

/-!
# $K_2$ Obstruction and Connected-Component Gluing (`arXiv:2306.12178v1`)

Characterizations of $K_2$ connected components, the equivalence between `HasNoK2Component` and
`¬ SimpleGraph.HasIsolatedEdge`, the $K_2$-component obstruction showing $D'_s(G) = \top$ and
$D'_{l,s}(G) = \top$ whenever $G$ has a $K_2$ component, and connected-component restriction and
gluing lemmas for edge and total list colourings in
Jakub Kwaśny and Marcin Stawiski, *Breaking small automorphisms by list colourings*
(`arXiv:2306.12178v1`, Sections 1–3).

## Main declarations

- **$K_2$ characterization and isolated-edge equivalence**:
  `isK2Graph_iff_exists_two_adj`, `IsK2Graph.of_iso`, `isK2Graph_iff_of_iso`,
  `isK2Graph_top_fin_two`, `isoConnectedComponent`, `hasNoK2Component_iff_not_isK2Graph`,
  `HasNoK2Component.not_isK2Graph_of_connected`, `HasNoK2Component.of_connected_not_isK2Graph`,
  `HasNoK2Component.of_iso`, `hasNoK2Component_iff_not_hasIsolatedEdge`.
- **$K_2$-component obstruction**:
  `IsK2Graph.not_breaksSmallAuts`, `not_breaksSmallAuts_of_not_hasNoK2Component`,
  `smallDistinguishingIndex_eq_top_of_not_hasNoK2Component`,
  `smallListDistinguishingIndex_eq_top_of_not_hasNoK2Component`.
- **Connected-component restriction and gluing**:
  `autRestrict`, `coe_autRestrict_apply`,
  `IsSmallAut.exists_connectedComponent_fixes_and_isSmallAut`,
  `edgeComponent`, `toComponentEdge`, `glueEdgeLabeling`,
  `glueEdgeLabeling_comp_toSimpleGraph_hom`, `fromLists_glueEdgeLabeling`,
  `breaksSmallAuts_glueEdgeLabeling`, `glueTotalLabeling`, `glueTotalLabeling_inl`,
  `glueTotalLabeling_inr`, `restrictTotalLists`, `restrictTotalLists_inl`,
  `restrictTotalLists_inr`, `fromLists_glueTotalLabeling`, `breaksSmallAuts_glueTotalLabeling`.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Section 1 (`main.tex:50–62`): $K_2$-component obstruction for $D'_s(G)$ and $D'_{l,s}(G)$ and
    reduction to connected components.
  - Section 3 (`main.tex:125–145`): reduction of total list symmetry breaking to connected
    components.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

private theorem edgePreserves_iff_get {V K : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling K} {φ : G ≃g G} :
    EdgePreserves c φ ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v),
      c.get (φ u) (φ v) (φ.map_adj_iff.mpr h) = c.get u v h :=
  PaperLib.SimpleGraph.EdgeLabeling.preservedBy_iff_get

/-! ### 1. $K_2$ Characterization, `HasIsolatedEdge` Equivalence, and $K_2$ Obstruction -/

section K2Obstruction

variable {V W K : Type*}

/-- Concrete vertex-level characterization of `IsK2Graph`: `G` has two adjacent vertices that
exhaust `V`. -/
theorem isK2Graph_iff_exists_two_adj {G : SimpleGraph V} :
    IsK2Graph G ↔ ∃ u v : V, G.Adj u v ∧ ∀ w : V, w = u ∨ w = v := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm 0, e.symm 1, ?_, fun w ↦ ?_⟩
    · exact e.symm.map_adj_iff.mpr (by decide)
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, e w = i := ⟨e w, rfl⟩
      fin_cases i
      · exact Or.inl (e.injective (by simpa using hi))
      · exact Or.inr (e.injective (by simpa using hi))
  · rintro ⟨u, v, huv, hall⟩
    classical
    have hne : u ≠ v := huv.ne
    let toF : V → Fin 2 := fun w ↦ if w = u then 0 else 1
    let invF : Fin 2 → V := fun i ↦ if i = 0 then u else v
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        rcases hall w with rfl | rfl <;> simp [toF, invF, hne.symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [toF, invF, hne.symm]
      map_rel_iff' := fun {a b} ↦ by
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
          simp [toF, hne.symm, huv, huv.symm] }⟩

/-- Transfer of `IsK2Graph` along a graph isomorphism. -/
theorem IsK2Graph.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsK2Graph G) (e : G ≃g H) : IsK2Graph H :=
  let ⟨f⟩ := hG
  ⟨e.symm.trans f⟩

/-- Equivalence of `IsK2Graph` across a graph isomorphism. -/
theorem isK2Graph_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsK2Graph G ↔ IsK2Graph H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The canonical complete graph on `Fin 2` satisfies `IsK2Graph`. -/
theorem isK2Graph_top_fin_two : IsK2Graph (⊤ : SimpleGraph (Fin 2)) :=
  ⟨Iso.refl⟩

/-- Canonical isomorphism `C.toSimpleGraph ≃g G` when `G` is connected. -/
noncomputable def isoConnectedComponent {G : SimpleGraph V} (hG : G.Connected)
    (C : G.ConnectedComponent) : C.toSimpleGraph ≃g G where
  toFun x := x.1
  invFun v := ⟨v, by
    obtain ⟨w, hw⟩ := C.exists_rep
    change v ∈ C.supp
    rw [ConnectedComponent.mem_supp_iff, ← hw]
    exact ConnectedComponent.sound (hG v w)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- On a connected graph `G`, having no $K_2$ component is equivalent to `¬ IsK2Graph G`. -/
theorem hasNoK2Component_iff_not_isK2Graph {G : SimpleGraph V} (hG : G.Connected) :
    HasNoK2Component G ↔ ¬ IsK2Graph G := by
  constructor
  · intro h hK2
    obtain ⟨v⟩ := hG.nonempty
    let C := G.connectedComponentMk v
    exact h C (hK2.of_iso (isoConnectedComponent hG C).symm)
  · intro h C hCK2
    exact h (hCK2.of_iso (isoConnectedComponent hG C))

/-- A connected graph with no $K_2$ component is not isomorphic to $K_2$. -/
theorem HasNoK2Component.not_isK2Graph_of_connected {G : SimpleGraph V}
    (h : HasNoK2Component G) (hG : G.Connected) : ¬ IsK2Graph G :=
  (hasNoK2Component_iff_not_isK2Graph hG).mp h

/-- A connected graph not isomorphic to $K_2$ has no $K_2$ component. -/
theorem HasNoK2Component.of_connected_not_isK2Graph {G : SimpleGraph V}
    (hG : G.Connected) (h : ¬ IsK2Graph G) : HasNoK2Component G :=
  (hasNoK2Component_iff_not_isK2Graph hG).mpr h

/-- Transfer of `HasNoK2Component` along a graph isomorphism. -/
theorem HasNoK2Component.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : HasNoK2Component G) (e : G ≃g H) : HasNoK2Component H := by
  intro C hCK2
  let C' := e.symm.connectedComponentEquiv C
  have heq : e.connectedComponentEquiv C' = C := by
    simp [C']
  let eqvEq : (e.connectedComponentEquiv C').supp ≃ C.supp :=
    { toFun := fun x ↦ ⟨x.1, heq ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, heq.symm ▸ x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let isoSub : C'.toSimpleGraph ≃g C.toSimpleGraph :=
    { toEquiv := (C'.isoEquivSupp e).trans eqvEq
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (e a.1) (e b.1) ↔ G.Adj a.1 b.1
        exact e.map_adj_iff }
  exact hG C' (hCK2.of_iso isoSub.symm)

/-- Having no $K_2$ connected component is equivalent to having no isolated edge in the sense of
`SimpleGraph.HasIsolatedEdge`. -/
theorem hasNoK2Component_iff_not_hasIsolatedEdge {V : Type*} {G : SimpleGraph V} :
    HasNoK2Component G ↔ ¬ G.HasIsolatedEdge := by
  rw [← not_iff_not, not_not, hasNoK2Component_iff, not_forall,
    PaperLib.SimpleGraph.hasIsolatedEdge_iff]
  push Not
  constructor
  · rintro ⟨C, hCK2⟩
    obtain ⟨u', v', huv', hall'⟩ := isK2Graph_iff_exists_two_adj.mp hCK2
    refine ⟨u'.1, v'.1, huv', ?_, ?_⟩
    · ext w
      simp only [mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun huw ↦ ?_, fun hwu ↦ hwu ▸ huv'⟩
      have hwC : w ∈ C := by
        change G.connectedComponentMk w = C
        exact (ConnectedComponent.sound ⟨Walk.cons huw.symm Walk.nil⟩).trans u'.2
      rcases hall' ⟨w, hwC⟩ with hwu' | hwv'
      · exact (huw.ne (congrArg Subtype.val hwu').symm).elim
      · exact congrArg Subtype.val hwv'
    · ext w
      simp only [mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun hvw ↦ ?_, fun hwu ↦ hwu ▸ huv'.symm⟩
      have hwC : w ∈ C := by
        change G.connectedComponentMk w = C
        exact (ConnectedComponent.sound ⟨Walk.cons hvw.symm Walk.nil⟩).trans v'.2
      rcases hall' ⟨w, hwC⟩ with hwu' | hwv'
      · exact congrArg Subtype.val hwu'
      · exact (hvw.ne (congrArg Subtype.val hwv').symm).elim
  · rintro ⟨u, v, huv, hu, hv⟩
    let C := G.connectedComponentMk u
    have huC : u ∈ C := ConnectedComponent.connectedComponentMk_mem
    have hvC : v ∈ C := by
      change G.connectedComponentMk v = C
      exact ConnectedComponent.sound ⟨Walk.cons huv.symm Walk.nil⟩
    have hwalk : ∀ {a b : V} (p : G.Walk a b), a = u ∨ a = v → b = u ∨ b = v := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy q ih =>
        rintro (hx | hx)
        · subst hx
          have hy : y ∈ G.neighborSet x := hxy
          rw [hu, Set.mem_singleton_iff] at hy
          exact ih (Or.inr hy)
        · subst hx
          have hy : y ∈ G.neighborSet x := hxy
          rw [hv, Set.mem_singleton_iff] at hy
          exact ih (Or.inl hy)
    refine ⟨C, isK2Graph_iff_exists_two_adj.mpr ⟨⟨u, huC⟩, ⟨v, hvC⟩, huv, fun w ↦ ?_⟩⟩
    have hreach : G.Reachable u w.1 := ConnectedComponent.exact w.2.symm
    obtain ⟨p⟩ := hreach
    rcases hwalk p (Or.inl rfl) with hwu | hwv
    · exact Or.inl (Subtype.ext hwu)
    · exact Or.inr (Subtype.ext hwv)

/-- Any graph isomorphic to $K_2$ admits a small automorphism (swapping its two vertices) that
fixes its unique edge, so no edge colouring can break all small automorphisms of $K_2$. -/
theorem IsK2Graph.not_breaksSmallAuts {G : SimpleGraph V} (hG : IsK2Graph G)
    (c : G.EdgeLabeling K) : ¬ BreaksSmallAuts c := by
  obtain ⟨u, v, huv, hall⟩ := isK2Graph_iff_exists_two_adj.mp hG
  classical
  have hne : u ≠ v := huv.ne
  let swap : G ≃g G :=
    { toFun := fun w ↦ if w = u then v else u
      invFun := fun w ↦ if w = u then v else u
      left_inv := fun w ↦ by rcases hall w with rfl | rfl <;> simp [hne.symm]
      right_inv := fun w ↦ by rcases hall w with rfl | rfl <;> simp [hne.symm]
      map_rel_iff' := fun {a b} ↦ by
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
          simp [hne.symm, huv, huv.symm] }
  intro hbreak
  have hsmall : IsSmallAut G swap := ⟨u, by simpa [swap] using huv⟩
  obtain ⟨e, he, hce⟩ := by
    simpa [edgeBreaks_iff, edgePreserves_iff] using
      (breaksSmallAuts_iff.mp hbreak) swap hsmall
  apply hce
  congr 1
  ext1
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
    · exact (hab.ne rfl).elim
    · simp [Hom.mapEdgeSet, swap, hne.symm, Sym2.eq_swap]
    · simp [Hom.mapEdgeSet, swap, hne.symm, Sym2.eq_swap]
    · exact (hab.ne rfl).elim

/-- If `G` contains a connected component isomorphic to $K_2$, then swapping the two vertices of
that component while fixing all other vertices produces a small automorphism of `G` fixing every
edge of `G`, so no edge colouring of `G` breaks all small automorphisms. -/
theorem not_breaksSmallAuts_of_not_hasNoK2Component {G : SimpleGraph V}
    (hG : ¬ HasNoK2Component G) (c : G.EdgeLabeling K) : ¬ BreaksSmallAuts c := by
  classical
  rw [hasNoK2Component_iff] at hG
  push Not at hG
  obtain ⟨C, hCK2⟩ := hG
  intro hbreak
  refine hCK2.not_breaksSmallAuts (c.pullback C.toSimpleGraph_hom) ?_
  intro ψ hψsmall
  let extFun (f : C.toSimpleGraph ≃g C.toSimpleGraph) (w : V) : V :=
    if hw : w ∈ C then (f ⟨w, hw⟩).1 else w
  have hext_mem (f : C.toSimpleGraph ≃g C.toSimpleGraph) (w : V) :
      extFun f w ∈ C ↔ w ∈ C := by
    by_cases hw : w ∈ C
    · simp only [extFun, hw, ↓reduceDIte]
      exact ⟨fun _ ↦ trivial, fun _ ↦ (f ⟨w, hw⟩).2⟩
    · simp [extFun, hw]
  have hext_inv (f g : C.toSimpleGraph ≃g C.toSimpleGraph)
      (hfg : ∀ x, f (g x) = x) (w : V) : extFun f (extFun g w) = w := by
    by_cases hw : w ∈ C
    · have hw' : (g ⟨w, hw⟩).1 ∈ C := (g ⟨w, hw⟩).2
      simpa [extFun, hw, hw'] using congrArg Subtype.val (hfg ⟨w, hw⟩)
    · simp [extFun, hw]
  have hadj_mem {a b : V} (hab : G.Adj a b) (ha : a ∈ C) : b ∈ C := by
    change G.connectedComponentMk b = C
    have ha' : G.connectedComponentMk a = C := ha
    exact (ConnectedComponent.sound ⟨Walk.cons hab.symm Walk.nil⟩).trans ha'
  let φ : G ≃g G :=
    { toFun := extFun ψ
      invFun := extFun ψ.symm
      left_inv := hext_inv ψ.symm ψ ψ.left_inv
      right_inv := hext_inv ψ ψ.symm ψ.right_inv
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (extFun ψ a) (extFun ψ b) ↔ G.Adj a b
        by_cases ha : a ∈ C
        · by_cases hb : b ∈ C
          · simp only [extFun, ha, hb, ↓reduceDIte]
            exact ψ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
          · have hnot1 : ¬ G.Adj a b := fun hab ↦ hb (hadj_mem hab ha)
            have hnot2 : ¬ G.Adj (extFun ψ a) (extFun ψ b) := fun hab ↦
              hb ((hext_mem ψ b).mp (hadj_mem hab ((hext_mem ψ a).mpr ha)))
            simp [hnot1, hnot2]
        · by_cases hb : b ∈ C
          · have hnot1 : ¬ G.Adj a b := fun hab ↦ ha (hadj_mem hab.symm hb)
            have hnot2 : ¬ G.Adj (extFun ψ a) (extFun ψ b) := fun hab ↦
              ha ((hext_mem ψ a).mp (hadj_mem hab.symm ((hext_mem ψ b).mpr hb)))
            simp [hnot1, hnot2]
          · simp [extFun, ha, hb] }
  obtain ⟨u, hu⟩ := hψsmall
  have hφsmall : IsSmallAut G φ := ⟨u.1, by
    change G.Adj u.1 (extFun ψ u.1)
    have huC : u.1 ∈ C := u.2
    have huG : G.Adj u.1 (ψ u).1 := hu
    simpa [extFun, huC] using huG⟩
  intro hpresC
  apply hbreak φ hφsmall
  rw [edgePreserves_iff_get]
  intro a b hab
  by_cases ha : a ∈ C
  · have hb : b ∈ C := hadj_mem hab ha
    have hp := edgePreserves_iff_get.mp hpresC (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
    have ha' : φ a = (ψ ⟨a, ha⟩).1 := by simp [φ, extFun, ha]
    have hb' : φ b = (ψ ⟨b, hb⟩).1 := by simp [φ, extFun, hb]
    have heq : s(φ a, φ b) = s((ψ ⟨a, ha⟩).1, (ψ ⟨b, hb⟩).1) := by rw [ha', hb']
    exact Eq.trans (congrArg c (Subtype.ext heq)) hp
  · have hb : b ∉ C := fun hb ↦ ha (hadj_mem hab.symm hb)
    have ha' : φ a = a := by simp [φ, extFun, ha]
    have hb' : φ b = b := by simp [φ, extFun, hb]
    have heq : s(φ a, φ b) = s(a, b) := by rw [ha', hb']
    change c ⟨s(φ a, φ b), _⟩ = c ⟨s(a, b), _⟩
    exact congrArg c (Subtype.ext heq)

section IndexObstruction

universe u

/-- If `G` contains a $K_2$ component, then $D'_s(G) = \top$. -/
theorem smallDistinguishingIndex_eq_top_of_not_hasNoK2Component {V : Type u}
    {G : SimpleGraph V} (hG : ¬ HasNoK2Component G) :
    smallDistinguishingIndex G = ⊤ := by
  rw [smallDistinguishingIndex_def, sInf_eq_top]
  rintro _ ⟨k, ⟨c, hc⟩, rfl⟩
  exact (not_breaksSmallAuts_of_not_hasNoK2Component hG c hc).elim

/-- If `G` contains a $K_2$ component, then $D'_{l,s}(G) = \top$. -/
theorem smallListDistinguishingIndex_eq_top_of_not_hasNoK2Component {V : Type u}
    {G : SimpleGraph V} (hG : ¬ HasNoK2Component G) :
    smallListDistinguishingIndex G = ⊤ := by
  rw [smallListDistinguishingIndex_def, sInf_eq_top]
  rintro _ ⟨k, h, rfl⟩
  obtain ⟨c, _, hc⟩ := h (K := ULift.{u} (Fin k)) (fun _ ↦ Set.univ) (fun _ ↦ by simp)
  exact (not_breaksSmallAuts_of_not_hasNoK2Component hG c hc).elim

end IndexObstruction

end K2Obstruction

/-! ### 2. Connected-Component Restriction and Gluing -/

section ComponentGluing

variable {V K : Type*} {G : SimpleGraph V}

/-- An automorphism `φ : G ≃g G` satisfying `φ.connectedComponentEquiv C = C` restricts to an
automorphism of the induced component graph `C.toSimpleGraph`. -/
def autRestrict (C : G.ConnectedComponent) (φ : G ≃g G)
    (hC : φ.connectedComponentEquiv C = C) : C.toSimpleGraph ≃g C.toSimpleGraph where
  toFun u := ⟨φ u.1, by
    have hu : G.connectedComponentMk u.1 = C := u.2
    change G.connectedComponentMk (φ u.1) = C
    have h1 : φ.connectedComponentEquiv (G.connectedComponentMk u.1) =
        G.connectedComponentMk (φ u.1) := rfl
    rw [← h1, hu, hC]⟩
  invFun u := ⟨φ.symm u.1, by
    have hu : G.connectedComponentMk u.1 = C := u.2
    change G.connectedComponentMk (φ.symm u.1) = C
    have h1 : φ.symm.connectedComponentEquiv (G.connectedComponentMk u.1) =
        G.connectedComponentMk (φ.symm u.1) := rfl
    have hCsym : φ.symm.connectedComponentEquiv C = C :=
      φ.connectedComponentEquiv.symm_apply_eq.mpr hC.symm
    rw [← h1, hu, hCsym]⟩
  left_inv u := Subtype.ext (φ.left_inv u.1)
  right_inv u := Subtype.ext (φ.right_inv u.1)
  map_rel_iff' := fun {a b} ↦ by
    change G.Adj (φ a.1) (φ b.1) ↔ G.Adj a.1 b.1
    exact φ.map_adj_iff

@[simp]
theorem coe_autRestrict_apply (C : G.ConnectedComponent) (φ : G ≃g G)
    (hC : φ.connectedComponentEquiv C = C) (x : C) :
    ((autRestrict C φ hC x : C).1 : V) = φ x.1 := rfl

/-- If `φ : G ≃g G` maps some vertex `v` to a neighbour `φ v`, then the connected component
`C = G.connectedComponentMk v` is fixed setwise by `φ` and `autRestrict C φ hC` is a small
automorphism of `C.toSimpleGraph`. -/
theorem IsSmallAut.exists_connectedComponent_fixes_and_isSmallAut
    {φ : G ≃g G} (hφ : IsSmallAut G φ) :
    ∃ (C : G.ConnectedComponent) (hC : φ.connectedComponentEquiv C = C),
      IsSmallAut C.toSimpleGraph (autRestrict C φ hC) := by
  obtain ⟨v, hv⟩ := hφ
  let C := G.connectedComponentMk v
  have hC : φ.connectedComponentEquiv C = C := by
    change G.connectedComponentMk (φ v) = G.connectedComponentMk v
    exact ConnectedComponent.sound ⟨(Walk.cons hv Walk.nil).reverse⟩
  refine ⟨C, hC, ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩, ?_⟩⟩
  exact hv

/-- For any edge `e : G.edgeSet`, choose the connected component containing its endpoints via
`G.edgeSetEquivSigmaConnectedComponent`. -/
def edgeComponent (e : G.edgeSet) : G.ConnectedComponent :=
  (G.edgeSetEquivSigmaConnectedComponent e).1

/-- View an edge `e : G.edgeSet` as an edge of `(edgeComponent e).toSimpleGraph`. -/
def toComponentEdge (e : G.edgeSet) : (edgeComponent e).toSimpleGraph.edgeSet :=
  (G.edgeSetEquivSigmaConnectedComponent e).2

/-- Glue a family of edge colourings `c : ∀ C, C.toSimpleGraph.EdgeLabeling K` on the connected
components of `G` into a global edge colouring of `G`. -/
def glueEdgeLabeling (c : ∀ C : G.ConnectedComponent, C.toSimpleGraph.EdgeLabeling K) :
    G.EdgeLabeling K :=
  fun e ↦ c (edgeComponent e) (toComponentEdge e)

@[simp]
theorem glueEdgeLabeling_comp_toSimpleGraph_hom
    (c : ∀ C : G.ConnectedComponent, C.toSimpleGraph.EdgeLabeling K)
    (C : G.ConnectedComponent) (e : C.toSimpleGraph.edgeSet) :
    glueEdgeLabeling c (C.toSimpleGraph_hom.mapEdgeSet e) = c C e := by
  have heq : C.toSimpleGraph_hom.mapEdgeSet e =
      G.edgeSetEquivSigmaConnectedComponent.symm ⟨C, e⟩ := by
    ext1
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => rfl
  rw [heq]
  unfold glueEdgeLabeling edgeComponent toComponentEdge
  rw [Equiv.apply_symm_apply]

/-- If `c C` is chosen from the restricted lists on `C` for every component `C`, then
`glueEdgeLabeling c` is chosen from `L`. -/
theorem fromLists_glueEdgeLabeling {L : G.edgeSet → Set K}
    {c : ∀ C : G.ConnectedComponent, C.toSimpleGraph.EdgeLabeling K}
    (hc : ∀ C : G.ConnectedComponent,
      EdgeFromLists (c C) (fun e ↦ L (C.toSimpleGraph_hom.mapEdgeSet e))) :
    EdgeFromLists (glueEdgeLabeling c) L := by
  intro e
  obtain ⟨⟨C, eC⟩, rfl⟩ := G.edgeSetEquivSigmaConnectedComponent.symm.surjective e
  have heq : G.edgeSetEquivSigmaConnectedComponent.symm ⟨C, eC⟩ =
      C.toSimpleGraph_hom.mapEdgeSet eC := by
    ext1
    rcases eC with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => rfl
  rw [heq, glueEdgeLabeling_comp_toSimpleGraph_hom]
  exact hc C eC

/-- If `c C` breaks all small automorphisms of `C.toSimpleGraph` for every component `C`, then
`glueEdgeLabeling c` breaks all small automorphisms of `G`. -/
theorem breaksSmallAuts_glueEdgeLabeling
    {c : ∀ C : G.ConnectedComponent, C.toSimpleGraph.EdgeLabeling K}
    (hc : ∀ C : G.ConnectedComponent, BreaksSmallAuts (c C)) :
    BreaksSmallAuts (glueEdgeLabeling c) := by
  intro φ hsmall hpres
  obtain ⟨C, hC, hsmallC⟩ := hsmall.exists_connectedComponent_fixes_and_isSmallAut
  apply hc C (autRestrict C φ hC) hsmallC
  intro e
  have hmap : C.toSimpleGraph_hom.mapEdgeSet ((autRestrict C φ hC).toHom.mapEdgeSet e) =
      φ.toHom.mapEdgeSet (C.toSimpleGraph_hom.mapEdgeSet e) := by
    ext1
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => rfl
  have hp := hpres (C.toSimpleGraph_hom.mapEdgeSet e)
  rw [← hmap, glueEdgeLabeling_comp_toSimpleGraph_hom,
    glueEdgeLabeling_comp_toSimpleGraph_hom] at hp
  exact hp

/-- Glue a family of total colourings `c : ∀ C, TotalLabeling C.toSimpleGraph K` on the connected
components of `G` into a global total colouring of `G`. -/
def glueTotalLabeling (c : ∀ C : G.ConnectedComponent, TotalLabeling C.toSimpleGraph K) :
    TotalLabeling G K
  | Sum.inl v =>
      c (G.connectedComponentMk v) (Sum.inl ⟨v, ConnectedComponent.connectedComponentMk_mem⟩)
  | Sum.inr e => c (edgeComponent e) (Sum.inr (toComponentEdge e))

@[simp]
theorem glueTotalLabeling_inl
    (c : ∀ C : G.ConnectedComponent, TotalLabeling C.toSimpleGraph K)
    (C : G.ConnectedComponent) (u : C) :
    glueTotalLabeling c (Sum.inl u.1) = c C (Sum.inl u) := by
  rcases u with ⟨v, hv⟩
  have hC : C = G.connectedComponentMk v := hv.symm
  subst hC
  rfl

@[simp]
theorem glueTotalLabeling_inr
    (c : ∀ C : G.ConnectedComponent, TotalLabeling C.toSimpleGraph K)
    (C : G.ConnectedComponent) (e : C.toSimpleGraph.edgeSet) :
    glueTotalLabeling c (Sum.inr (C.toSimpleGraph_hom.mapEdgeSet e)) = c C (Sum.inr e) := by
  change glueEdgeLabeling (fun D ↦ (c D).edgeLabeling) (C.toSimpleGraph_hom.mapEdgeSet e) =
    c C (Sum.inr e)
  exact glueEdgeLabeling_comp_toSimpleGraph_hom (fun D ↦ (c D).edgeLabeling) C e

/-- Restriction of a total list assignment `L : (V ⊕ G.edgeSet) → Set K` to a connected component
`C`. -/
def restrictTotalLists (L : (V ⊕ G.edgeSet) → Set K) (C : G.ConnectedComponent) :
    (C ⊕ C.toSimpleGraph.edgeSet) → Set K
  | Sum.inl u => L (Sum.inl u.1)
  | Sum.inr e => L (Sum.inr (C.toSimpleGraph_hom.mapEdgeSet e))

@[simp]
theorem restrictTotalLists_inl (L : (V ⊕ G.edgeSet) → Set K) (C : G.ConnectedComponent) (u : C) :
    restrictTotalLists L C (Sum.inl u) = L (Sum.inl u.1) := rfl

@[simp]
theorem restrictTotalLists_inr (L : (V ⊕ G.edgeSet) → Set K) (C : G.ConnectedComponent)
    (e : C.toSimpleGraph.edgeSet) :
    restrictTotalLists L C (Sum.inr e) = L (Sum.inr (C.toSimpleGraph_hom.mapEdgeSet e)) := rfl

/-- List preservation for `glueTotalLabeling`. -/
theorem fromLists_glueTotalLabeling {L : (V ⊕ G.edgeSet) → Set K}
    {c : ∀ C : G.ConnectedComponent, TotalLabeling C.toSimpleGraph K}
    (hc : ∀ C : G.ConnectedComponent, (c C).FromLists (restrictTotalLists L C)) :
    (glueTotalLabeling c).FromLists L := by
  rintro (v | e)
  · exact hc (G.connectedComponentMk v) (Sum.inl ⟨v, ConnectedComponent.connectedComponentMk_mem⟩)
  · obtain ⟨⟨C, eC⟩, rfl⟩ := G.edgeSetEquivSigmaConnectedComponent.symm.surjective e
    have heq : G.edgeSetEquivSigmaConnectedComponent.symm ⟨C, eC⟩ =
        C.toSimpleGraph_hom.mapEdgeSet eC := by
      ext1
      rcases eC with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => rfl
    rw [heq, glueTotalLabeling_inr]
    exact hc C (Sum.inr eC)

/-- Componentwise small-automorphism breaking lifts to global `TotalLabeling.BreaksSmallAuts`. -/
theorem breaksSmallAuts_glueTotalLabeling
    {c : ∀ C : G.ConnectedComponent, TotalLabeling C.toSimpleGraph K}
    (hc : ∀ C : G.ConnectedComponent, (c C).BreaksSmallAuts) :
    (glueTotalLabeling c).BreaksSmallAuts := by
  intro φ hsmall hpres
  obtain ⟨C, hC, hsmallC⟩ := hsmall.exists_connectedComponent_fixes_and_isSmallAut
  apply hc C (autRestrict C φ hC) hsmallC
  rintro (u | e)
  · have hp := hpres (Sum.inl u.1)
    simp only [TotalLabeling.mapTotalElem_inl] at hp
    have hu' : ((autRestrict C φ hC u : C).1 : V) = φ u.1 := rfl
    rw [← hu', glueTotalLabeling_inl, glueTotalLabeling_inl] at hp
    exact hp
  · have hmap : C.toSimpleGraph_hom.mapEdgeSet ((autRestrict C φ hC).mapEdgeSet e) =
        φ.mapEdgeSet (C.toSimpleGraph_hom.mapEdgeSet e) := by
      ext1
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => rfl
    have hp := hpres (Sum.inr (C.toSimpleGraph_hom.mapEdgeSet e))
    simp only [TotalLabeling.mapTotalElem_inr] at hp
    rw [← hmap, glueTotalLabeling_inr, glueTotalLabeling_inr] at hp
    exact hp

end ComponentGluing

end Papers.arxiv_2306_12178
