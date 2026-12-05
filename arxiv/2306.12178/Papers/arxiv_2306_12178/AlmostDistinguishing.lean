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

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import Mathlib.SetTheory.Cardinal.Order
import Papers.arxiv_2306_12178.RootedOrbits

/-!
# Rooted Almost-Distinguishing List Edge Colourings (`arXiv:2306.12178v1`)

Formalization of the rooted list edge-colouring lemma (breaking all small automorphisms in
$\mathrm{Aut}(G, r)$ from edge lists of size at least $2$) and its pinned-neighbour root-selection
refinement for Jakub Kwaśny and Marcin Stawiski, *Breaking small automorphisms by list colourings*
(`arXiv:2306.12178v1`).

For a connected locally finite graph $G$ rooted at $r$, the orbits of $\mathrm{Aut}(G, r)$ lie in
finite metric spheres around $r$ and admit a distance-monotone strict total order. Processing the
non-root orbits in order, each connected component $H$ of an induced orbit subgraph $G[A]$ has
strictly smaller vertex degrees in bounded-degree graphs (and finite vertex set in general locally
finite graphs), while a single distinguished back-edge from a chosen component root $r_H \in V(H)$
to an earlier orbit pins $r_H$ under colour-preserving rooted automorphisms.

## Main declarations

- `Papers.arxiv_2306_12178.exists_edgeFromLists_breaksRootedSmallAuts`: every connected locally
  finite graph other than $K_2$ rooted at $r$ admits an edge colouring from any edge lists of
  extended cardinality at least $2$ that breaks all small automorphisms fixing $r$.
- `Papers.arxiv_2306_12178.exists_finset_breaksRootedSmallAuts`: finite-list (`Finset`)
  specialization for edge lists of exact cardinality $2$.
- `Papers.arxiv_2306_12178.exists_pinned_neighbors_for_rooted_extension`: pinned-neighbour
  root-selection refinement choosing two distinct neighbours $x_0 \neq y_0$ of $r$ (for
  $\deg_G(r) \ge 2$) so that the rooted $2$-list colouring remains small-breaking on automorphisms
  fixing both $r$ and $x_0$ even after arbitrarily recolouring the two edges $r x_0$ and $r y_0$.

## Source correspondence

- `main.tex` (`arXiv:2306.12178v1`):
  - Lemma 1 (`main.tex:75–90`): `exists_edgeFromLists_breaksRootedSmallAuts`,
    `exists_finset_breaksRootedSmallAuts`.
  - Section 2 (`main.tex:106–112`, compatible component-root choice in $N_G(r)$ for the unrooted
    $3$-list extension): `exists_pinned_neighbors_for_rooted_extension`.
-/

@[expose] public section

namespace Papers.arxiv_2306_12178

open SimpleGraph

/-! ### 4. Orbit-Glued Edge Colouring and Component-Local Robustness -/

section OrbitGluing

variable {V K : Type*} {G : SimpleGraph V}

private def orbitCompHom {r : V} (A : Orbit G r)
    (H : (G.induce (orbitSet A)).ConnectedComponent) : H.toSimpleGraph →g G where
  toFun z := z.1.1
  map_rel' h := h

private lemma orbitCompHom_injective {r : V} (A : Orbit G r)
    (H : (G.induce (orbitSet A)).ConnectedComponent) :
    Function.Injective (orbitCompHom A H) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

private def IsInternalOrbitEdge (r : V) (e : G.edgeSet) : Prop :=
  ∃ (A : Orbit G r) (H : (G.induce (orbitSet A)).ConnectedComponent)
    (eH : H.toSimpleGraph.edgeSet),
    A ≠ orb G r r ∧ (orbitCompHom A H).mapEdgeSet eH = e

private lemma internalOrbitEdge_color_eq {r : V}
    (cComp : ∀ (A : Orbit G r), A ≠ orb G r r →
      ∀ (H : (G.induce (orbitSet A)).ConnectedComponent), H.toSimpleGraph.EdgeLabeling K)
    {e : G.edgeSet}
    {A A' : Orbit G r} (hA : A ≠ orb G r r) (hA' : A' ≠ orb G r r)
    {H : (G.induce (orbitSet A)).ConnectedComponent}
    {H' : (G.induce (orbitSet A')).ConnectedComponent}
    {eH : H.toSimpleGraph.edgeSet} {eH' : H'.toSimpleGraph.edgeSet}
    (he : (orbitCompHom A H).mapEdgeSet eH = e)
    (he' : (orbitCompHom A' H').mapEdgeSet eH' = e) :
    cComp A hA H eH = cComp A' hA' H' eH' := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair_of_edge eH
  obtain ⟨a', b', hab', rfl⟩ := exists_pair_of_edge eH'
  have hsym : s(a.1.1, b.1.1) = s(a'.1.1, b'.1.1) :=
    congrArg Subtype.val (he.trans he'.symm)
  rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hAA : A = A' := a.1.2.symm.trans (ha ▸ a'.1.2)
    subst hAA
    have ha1 : a.1 = a'.1 := Subtype.ext ha
    have hHH : H = H' := a.2.symm.trans (ha1 ▸ a'.2)
    subst hHH
    have hedge_eq : (⟨s(a, b), hab⟩ : H.toSimpleGraph.edgeSet) = ⟨s(a', b'), hab'⟩ :=
      Subtype.ext (show s(a, b) = s(a', b') by
        rw [orbitCompHom_injective A H ha, orbitCompHom_injective A H hb])
    rw [hedge_eq]
  · have hAA : A = A' := a.1.2.symm.trans (ha ▸ b'.1.2)
    subst hAA
    have ha1 : a.1 = b'.1 := Subtype.ext ha
    have hHH : H = H' := a.2.symm.trans (ha1 ▸ b'.2)
    subst hHH
    have hedge_eq : (⟨s(a, b), hab⟩ : H.toSimpleGraph.edgeSet) = ⟨s(a', b'), hab'⟩ :=
      Subtype.ext (show s(a, b) = s(a', b') by
        rw [orbitCompHom_injective A H ha, orbitCompHom_injective A H hb, Sym2.eq_swap])
    rw [hedge_eq]

private def IsCrossEdgeOf {r : V}
    (A : Orbit G r) (H : (G.induce (orbitSet A)).ConnectedComponent)
    (e : G.edgeSet) : Prop :=
  ∃ (x : H) (y : V) (hxy : G.Adj x.1.1 y), orbLt (orb G r y) A ∧ e = ⟨s(x.1.1, y), hxy⟩

private lemma not_isInternalOrbitEdge_of_isCrossEdgeOf {r : V}
    {A : Orbit G r} {H : (G.induce (orbitSet A)).ConnectedComponent} {e : G.edgeSet}
    (hcross : IsCrossEdgeOf A H e) : ¬ IsInternalOrbitEdge r e := by
  obtain ⟨x, y, hxy, hyLt, rfl⟩ := hcross
  rintro ⟨B, HB, eB, -, heq⟩
  obtain ⟨a, b, hab, heB⟩ := exists_pair_of_edge eB
  rw [heB] at heq
  have hsym : s(a.1.1, b.1.1) = s(x.1.1, y) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hBA : B = A := a.1.2.symm.trans (hx ▸ x.1.2)
    have hBy : orb G r y = B := hy ▸ b.1.2
    exact ne_of_orbLt hyLt (hBy.trans hBA)
  · have hBA : B = A := b.1.2.symm.trans (hy ▸ x.1.2)
    have hBy : orb G r y = B := hx ▸ a.1.2
    exact ne_of_orbLt hyLt (hBy.trans hBA)

private lemma exists_isCrossEdgeOf_of_not_internal
    (hconn : G.Connected) {r : V} {e : G.edgeSet} (hnot : ¬ IsInternalOrbitEdge r e) :
    ∃ (A : Orbit G r) (H : (G.induce (orbitSet A)).ConnectedComponent),
      A ≠ orb G r r ∧ IsCrossEdgeOf A H e := by
  obtain ⟨u, v, huv, rfl⟩ := exists_pair_of_edge e
  have horb_ne : orb G r u ≠ orb G r v := by
    intro horb_eq
    apply hnot
    let A : Orbit G r := orb G r u
    have hA : A ≠ orb G r r := by
      intro hAr
      have hur : u = r := orb_eq_orb_root_iff.mp hAr
      have hvr : v = r := orb_eq_orb_root_iff.mp (horb_eq.symm.trans hAr)
      exact huv.ne (hur.trans hvr.symm)
    let uA : orbitSet A := ⟨u, rfl⟩
    let vA : orbitSet A := ⟨v, horb_eq.symm⟩
    let H := (G.induce (orbitSet A)).connectedComponentMk uA
    have huH : uA ∈ H := ConnectedComponent.connectedComponentMk_mem
    have hvH : vA ∈ H :=
      ConnectedComponent.sound (Adj.reachable (G := G.induce (orbitSet A)) huv.symm)
    exact ⟨A, H, ⟨s(⟨uA, huH⟩, ⟨vA, hvH⟩), huv⟩, hA, rfl⟩
  rcases orbLt_trichotomous (orb G r u) (orb G r v) with hlt | heq | hgt
  · let A : Orbit G r := orb G r v
    have hA : A ≠ orb G r r := fun hAr ↦ not_orbLt_root hconn (orb G r u) (hAr ▸ hlt)
    let vA : orbitSet A := ⟨v, rfl⟩
    let H := (G.induce (orbitSet A)).connectedComponentMk vA
    refine ⟨A, H, hA, ⟨vA, ConnectedComponent.connectedComponentMk_mem⟩, u, huv.symm, hlt, ?_⟩
    exact Subtype.ext Sym2.eq_swap
  · exact (horb_ne heq).elim
  · let A : Orbit G r := orb G r u
    have hA : A ≠ orb G r r := fun hAr ↦ not_orbLt_root hconn (orb G r v) (hAr ▸ hgt)
    let uA : orbitSet A := ⟨u, rfl⟩
    let H := (G.induce (orbitSet A)).connectedComponentMk uA
    exact ⟨A, H, hA, ⟨uA, ConnectedComponent.connectedComponentMk_mem⟩, v, huv, hgt, rfl⟩

private lemma crossEdgeOf_eval_eq {r : V} {α : Type*}
    (f : ∀ (A : Orbit G r), A ≠ orb G r r →
      (G.induce (orbitSet A)).ConnectedComponent → α)
    {e : G.edgeSet}
    {A A' : Orbit G r} (hA : A ≠ orb G r r) (hA' : A' ≠ orb G r r)
    {H : (G.induce (orbitSet A)).ConnectedComponent}
    {H' : (G.induce (orbitSet A')).ConnectedComponent}
    (he : IsCrossEdgeOf A H e) (he' : IsCrossEdgeOf A' H' e) :
    f A hA H = f A' hA' H' := by
  obtain ⟨x, y, hxy, hyLt, rfl⟩ := he
  obtain ⟨x', y', hxy', hy'Lt, heq⟩ := he'
  have hsym : s(x.1.1, y) = s(x'.1.1, y') := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hsym with ⟨hx, -⟩ | ⟨hx, hy⟩
  · have hAA : A = A' := x.1.2.symm.trans (hx ▸ x'.1.2)
    subst hAA
    have hx1 : x.1 = x'.1 := Subtype.ext hx
    have hHH : H = H' := x.2.symm.trans (hx1 ▸ x'.2)
    subst hHH
    rfl
  · have hAy' : orb G r y' = A := hx ▸ x.1.2
    have hA'y : orb G r y = A' := hy ▸ x'.1.2
    rw [hAy'] at hy'Lt
    rw [hA'y] at hyLt
    exact (orbLt_irrefl A (orbLt_trans hy'Lt hyLt)).elim

private lemma isCrossEdgeOf_mapEdgeSet {r : V} {φ : G ≃g G}
    (hfix : FixesRoot G φ r) {A : Orbit G r}
    {H : (G.induce (orbitSet A)).ConnectedComponent}
    (hH : (autInduceOrbit φ hfix A).connectedComponentEquiv H = H)
    {e : G.edgeSet} (he : IsCrossEdgeOf A H e) :
    IsCrossEdgeOf A H (φ.mapEdgeSet e) := by
  obtain ⟨x, y, hxy, hyLt, rfl⟩ := he
  let φH := autRestrict H (autInduceOrbit φ hfix A) hH
  have hx_eq : (φH x).1.1 = φ x.1.1 :=
    congrArg Subtype.val (coe_autRestrict_apply H (autInduceOrbit φ hfix A) hH x)
  have hadj' : G.Adj (φH x).1.1 (φ y) := by
    rw [hx_eq]
    exact φ.map_adj_iff.mpr hxy
  refine ⟨φH x, φ y, hadj', ?_, ?_⟩
  · rwa [orb_map_eq hfix y]
  · ext1
    change s(φ x.1.1, φ y) = s((φH x).1.1, φ y)
    rw [hx_eq]

private def OrbitCompRobust (r : V)
    (rootSel : ∀ (A : Orbit G r), A ≠ orb G r r →
      ∀ (H : (G.induce (orbitSet A)).ConnectedComponent), H)
    (c : G.EdgeLabeling K) : Prop :=
  ∀ (c' : G.EdgeLabeling K) (φ : G ≃g G) (hfix : FixesRoot G φ r)
    (A : Orbit G r) (hA : A ≠ orb G r r)
    (H : (G.induce (orbitSet A)).ConnectedComponent)
    (hH : (autInduceOrbit φ hfix A).connectedComponentEquiv H = H),
    IsSmallAut H.toSimpleGraph (autRestrict H (autInduceOrbit φ hfix A) hH) →
    (∀ eH : H.toSimpleGraph.edgeSet,
      c' ((orbitCompHom A H).mapEdgeSet eH) = c ((orbitCompHom A H).mapEdgeSet eH)) →
    (FixesRoot H.toSimpleGraph
        (autRestrict H (autInduceOrbit φ hfix A) hH) (rootSel A hA H) ∨
      ∀ e : G.edgeSet, IsCrossEdgeOf A H e → c' e = c e) →
    EdgeBreaks c' φ

private lemma exists_orbit_glued_coloring (hconn : G.Connected) (r : V)
    (rootSel : ∀ (A : Orbit G r), A ≠ orb G r r →
      ∀ (H : (G.induce (orbitSet A)).ConnectedComponent), H)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (2 : ℕ∞) ≤ (L e).encard)
    (hcComp : ∀ (A : Orbit G r) (hA : A ≠ orb G r r)
      (H : (G.induce (orbitSet A)).ConnectedComponent),
      ∃ cH : H.toSimpleGraph.EdgeLabeling K,
        EdgeFromLists cH (fun e ↦ L ((orbitCompHom A H).mapEdgeSet e)) ∧
        BreaksRootedSmallAuts cH (rootSel A hA H)) :
    ∃ c : G.EdgeLabeling K,
      EdgeFromLists c L ∧ BreaksRootedSmallAuts c r ∧ OrbitCompRobust r rootSel c := by
  classical
  choose cComp hcCompL hcCompBreak using hcComp
  choose predV hpredAdj hpredLt using fun (A : Orbit G r) (hA : A ≠ orb G r r)
    (H : (G.induce (orbitSet A)).ConnectedComponent) ↦
    exists_pred_orbLt hconn hA (rootSel A hA H).1.2
  let backEdge (A : Orbit G r) (hA : A ≠ orb G r r)
      (H : (G.induce (orbitSet A)).ConnectedComponent) : G.edgeSet :=
    ⟨s((rootSel A hA H).1.1, predV A hA H), hpredAdj A hA H⟩
  choose blue hblue using fun A hA H ↦ exists_mem_of_two_le_encard (hL (backEdge A hA H))
  choose altColor haltMem haltNe using fun (A : Orbit G r) (hA : A ≠ orb G r r)
    (H : (G.induce (orbitSet A)).ConnectedComponent) (e : G.edgeSet) ↦
    exists_mem_ne_of_two_le_encard (hL e) (blue A hA H)
  let crossColor (e : G.edgeSet) (A : Orbit G r) (hA : A ≠ orb G r r)
      (H : (G.induce (orbitSet A)).ConnectedComponent) : K :=
    if e = backEdge A hA H then blue A hA H else altColor A hA H e
  let c : G.EdgeLabeling K := fun e ↦
    if hInt : IsInternalOrbitEdge r e then
      let A := Classical.choose hInt
      let H := Classical.choose (Classical.choose_spec hInt)
      let eH := Classical.choose (Classical.choose_spec (Classical.choose_spec hInt))
      let hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hInt))
      cComp A hsp.1 H eH
    else
      let hEx := exists_isCrossEdgeOf_of_not_internal hconn hInt
      let A := Classical.choose hEx
      let H := Classical.choose (Classical.choose_spec hEx)
      let hsp := Classical.choose_spec (Classical.choose_spec hEx)
      crossColor e A hsp.1 H
  have hc_internal (A : Orbit G r) (hA : A ≠ orb G r r)
      (H : (G.induce (orbitSet A)).ConnectedComponent) (eH : H.toSimpleGraph.edgeSet) :
      c ((orbitCompHom A H).mapEdgeSet eH) = cComp A hA H eH := by
    have hInt : IsInternalOrbitEdge r ((orbitCompHom A H).mapEdgeSet eH) :=
      ⟨A, H, eH, hA, rfl⟩
    simp only [c, hInt, ↓reduceDIte]
    let hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hInt))
    exact internalOrbitEdge_color_eq cComp hsp.1 hA hsp.2 rfl
  have hc_cross (A : Orbit G r) (hA : A ≠ orb G r r)
      (H : (G.induce (orbitSet A)).ConnectedComponent) {e : G.edgeSet}
      (he : IsCrossEdgeOf A H e) : c e = crossColor e A hA H := by
    have hnot : ¬ IsInternalOrbitEdge r e := not_isInternalOrbitEdge_of_isCrossEdgeOf he
    have hEx := exists_isCrossEdgeOf_of_not_internal hconn hnot
    simp only [c, hnot, ↓reduceDIte]
    let hsp := Classical.choose_spec (Classical.choose_spec hEx)
    exact crossEdgeOf_eval_eq (crossColor e) hsp.1 hA hsp.2 he
  have hcL : EdgeFromLists c L := by
    rw [edgeFromLists_iff]
    intro e
    by_cases hInt : IsInternalOrbitEdge r e
    · obtain ⟨A, H, eH, hA, rfl⟩ := hInt
      rw [hc_internal A hA H eH]
      exact edgeFromLists_iff.mp (hcCompL A hA H) eH
    · obtain ⟨A, H, hA, he⟩ := exists_isCrossEdgeOf_of_not_internal hconn hInt
      rw [hc_cross A hA H he]
      by_cases heb : e = backEdge A hA H
      · rw [heb]
        simpa [crossColor] using hblue A hA H
      · simpa [crossColor, heb] using haltMem A hA H e
  have hrobust : OrbitCompRobust r rootSel c := by
    intro c' φ hfix A hA H hH hsmallH hIntEq hFixOrCross
    rw [edgeBreaks_iff]
    intro hpres'
    let φH := autRestrict H (autInduceOrbit φ hfix A) hH
    have hfixH : FixesRoot H.toSimpleGraph φH (rootSel A hA H) := by
      rcases hFixOrCross with hfixH | hCrossEq
      · exact hfixH
      · let e₀ := backEdge A hA H
        have he₀_cross : IsCrossEdgeOf A H e₀ :=
          ⟨rootSel A hA H, predV A hA H, hpredAdj A hA H, hpredLt A hA H, rfl⟩
        have hmap_cross : IsCrossEdgeOf A H (φ.mapEdgeSet e₀) :=
          isCrossEdgeOf_mapEdgeSet hfix hH he₀_cross
        have hcol_eq : c (φ.mapEdgeSet e₀) = blue A hA H := by
          calc c (φ.mapEdgeSet e₀) = c' (φ.mapEdgeSet e₀) := (hCrossEq _ hmap_cross).symm
            _ = c' e₀ := edgePreserves_iff.mp hpres' e₀
            _ = c e₀ := hCrossEq _ he₀_cross
            _ = crossColor e₀ A hA H := hc_cross A hA H he₀_cross
            _ = blue A hA H := by simp [crossColor, e₀]
        have hmap_eq : φ.mapEdgeSet e₀ = e₀ := by
          by_contra hne
          rw [hc_cross A hA H hmap_cross] at hcol_eq
          have hcr : crossColor (φ.mapEdgeSet e₀) A hA H =
              altColor A hA H (φ.mapEdgeSet e₀) := by
            dsimp only [crossColor]
            split_ifs with hif
            · exact (hne hif).elim
            · rfl
          exact haltNe A hA H (φ.mapEdgeSet e₀) (hcr ▸ hcol_eq)
        have hsym : s(φ (rootSel A hA H).1.1, φ (predV A hA H)) =
            s((rootSel A hA H).1.1, predV A hA H) := congrArg Subtype.val hmap_eq
        have hφroot_val : (φH (rootSel A hA H)).1.1 = φ (rootSel A hA H).1.1 :=
          congrArg Subtype.val
            (coe_autRestrict_apply H (autInduceOrbit φ hfix A) hH (rootSel A hA H))
        rw [fixesRoot_iff]
        rcases Sym2.eq_iff.mp hsym with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact orbitCompHom_injective A H (hφroot_val.trans h1)
        · exfalso
          have hA1 : orb G r (φ (rootSel A hA H).1.1) = A :=
            (orb_map_eq hfix _).trans (rootSel A hA H).1.2
          rw [h1] at hA1
          exact ne_of_orbLt (hpredLt A hA H) hA1
    obtain ⟨eH, heH_ne⟩ := edgeBreaks_iff_exists_edge.mp
      (breaksRootedSmallAuts_iff.mp (hcCompBreak A hA H) φH hfixH hsmallH)
    apply heH_ne
    have hmap_int : (orbitCompHom A H).mapEdgeSet (φH.mapEdgeSet eH) =
        φ.mapEdgeSet ((orbitCompHom A H).mapEdgeSet eH) := by
      obtain ⟨a, b, hab, rfl⟩ := exists_pair_of_edge eH
      ext1
      have ha : (φH a).1.1 = φ a.1.1 :=
        congrArg Subtype.val (coe_autRestrict_apply H (autInduceOrbit φ hfix A) hH a)
      have hb : (φH b).1.1 = φ b.1.1 :=
        congrArg Subtype.val (coe_autRestrict_apply H (autInduceOrbit φ hfix A) hH b)
      change s((φH a).1.1, (φH b).1.1) = s(φ a.1.1, φ b.1.1)
      rw [ha, hb]
    calc cComp A hA H (φH.mapEdgeSet eH)
        = c ((orbitCompHom A H).mapEdgeSet (φH.mapEdgeSet eH)) :=
          (hc_internal A hA H (φH.mapEdgeSet eH)).symm
      _ = c' ((orbitCompHom A H).mapEdgeSet (φH.mapEdgeSet eH)) :=
          (hIntEq (φH.mapEdgeSet eH)).symm
      _ = c' (φ.mapEdgeSet ((orbitCompHom A H).mapEdgeSet eH)) := by rw [hmap_int]
      _ = c' ((orbitCompHom A H).mapEdgeSet eH) :=
          edgePreserves_iff.mp hpres' ((orbitCompHom A H).mapEdgeSet eH)
      _ = c ((orbitCompHom A H).mapEdgeSet eH) := hIntEq eH
      _ = cComp A hA H eH := hc_internal A hA H eH
  refine ⟨c, hcL, ?_, hrobust⟩
  rw [breaksRootedSmallAuts_iff]
  intro φ hfix hsmall
  obtain ⟨A, H, hH, hA, hsmallH⟩ := exists_small_orbit_component hfix hsmall
  exact hrobust c φ hfix A hA H hH hsmallH (fun _ ↦ rfl) (Or.inr fun _ _ ↦ rfl)

end OrbitGluing

/-! ### 5. Bounded-Degree Induction and General Locally Finite Rooted Construction -/

section GeneralRooted

private lemma exists_rooted_coloring_of_degree_le.{u, v} (d : ℕ) :
    ∀ {V : Type u} {K : Type v} {G : SimpleGraph V} [G.LocallyFinite],
      G.Connected → (∀ w : V, G.degree w ≤ d) → ∀ (r : V) {L : G.edgeSet → Set K},
        (∀ e : G.edgeSet, (2 : ℕ∞) ≤ (L e).encard) →
        ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksRootedSmallAuts c r := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V K G _ hconn hdeg r L hL
    by_cases hd2 : d ≤ 2
    · exact exists_rooted_coloring_of_degree_le_two hconn (fun w ↦ (hdeg w).trans hd2) r hL
    · have hd_lt : d - 1 < d := by omega
      let rootSel (A : Orbit G r) (_ : A ≠ orb G r r)
          (H : (G.induce (orbitSet A)).ConnectedComponent) : H :=
        ⟨H.out, H.out_eq⟩
      obtain ⟨c, hcL, hbreak, -⟩ := exists_orbit_glued_coloring hconn r rootSel hL
        fun A hA H ↦ by
          let _ : H.toSimpleGraph.LocallyFinite := locallyFiniteOrbitComp H
          have hdegH : ∀ y : H, H.toSimpleGraph.degree y ≤ d - 1 := fun y ↦ by
            have h1 := degree_orbitComponent_lt hconn hA H y
            have h2 := hdeg y.1.1
            omega
          exact ih (d - 1) hd_lt H.connected_toSimpleGraph hdegH (rootSel A hA H)
            (fun e ↦ hL ((orbitCompHom A H).mapEdgeSet e))
      exact ⟨c, hcL, hbreak⟩

private lemma exists_rooted_coloring_with_rootSel {V K : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (r : V)
    (rootSel : ∀ (A : Orbit G r), A ≠ orb G r r →
      ∀ (H : (G.induce (orbitSet A)).ConnectedComponent), H)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (2 : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K,
      EdgeFromLists c L ∧ BreaksRootedSmallAuts c r ∧ OrbitCompRobust r rootSel c := by
  refine exists_orbit_glued_coloring hconn r rootSel hL fun A hA H ↦ ?_
  let _ : H.toSimpleGraph.LocallyFinite := locallyFiniteOrbitComp H
  have hfinA : Finite (orbitSet A) := (finite_orbitSet hconn A).to_subtype
  have hfinH : Finite H := Finite.of_injective (fun y : H ↦ y.1) Subtype.coe_injective
  have hunivFin : (Set.univ : Set H).Finite := Set.finite_univ
  let dH : ℕ := hunivFin.toFinset.sup fun y ↦ H.toSimpleGraph.degree y
  have hdegH : ∀ y : H, H.toSimpleGraph.degree y ≤ dH := fun y ↦
    Finset.le_sup (f := fun z ↦ H.toSimpleGraph.degree z)
      (hunivFin.mem_toFinset.mpr (Set.mem_univ y))
  exact exists_rooted_coloring_of_degree_le dH H.connected_toSimpleGraph hdegH
    (rootSel A hA H) (fun e ↦ hL ((orbitCompHom A H).mapEdgeSet e))

private lemma internalOrbitEdge_ne_incident_root {V : Type*} {G : SimpleGraph V} {r x : V}
    (hrx : G.Adj r x) {A : Orbit G r} (hA : A ≠ orb G r r)
    (H : (G.induce (orbitSet A)).ConnectedComponent) (eH : H.toSimpleGraph.edgeSet) :
    (orbitCompHom A H).mapEdgeSet eH ≠ ⟨s(r, x), hrx⟩ := by
  intro heq
  obtain ⟨a, b, hab, heH⟩ := exists_pair_of_edge eH
  rw [heH] at heq
  have hsym : s(a.1.1, b.1.1) = s(r, x) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hsym with ⟨har, -⟩ | ⟨-, hbr⟩
  · have h1 : orb G r a.1.1 = A := a.1.2
    rw [har] at h1
    exact hA h1.symm
  · have h1 : orb G r b.1.1 = A := b.1.2
    rw [hbr] at h1
    exact hA h1.symm

end GeneralRooted

/-! ### 6. Public Rooted List-Colouring Theorems and Pinned-Neighbour Extension -/

/-- Every connected locally finite simple graph `G` not isomorphic to $K_2$, rooted at an arbitrary
vertex `r`, admits an edge colouring chosen from any assignment of edge lists `L` of extended
cardinality at least `2` that breaks all small automorphisms of `G` fixing `r`. -/
theorem exists_edgeFromLists_breaksRootedSmallAuts
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hnotK2 : ¬ IsK2Graph G) (r : V)
    {L : G.edgeSet → Set K} (hL : ∀ e : G.edgeSet, (2 : ℕ∞) ≤ (L e).encard) :
    ∃ c : G.EdgeLabeling K, EdgeFromLists c L ∧ BreaksRootedSmallAuts c r := by
  by_cases hall1 : ∀ v : V, G.degree v = 1
  · exact (hnotK2 (isK2Graph_of_connected_forall_degree_eq_one hconn r hall1)).elim
  · obtain ⟨c, hcL, hbreak, -⟩ := exists_rooted_coloring_with_rootSel hconn r
      (fun _ _ H ↦ ⟨H.out, H.out_eq⟩) hL
    exact ⟨c, hcL, hbreak⟩

/-- Finite-list (`Finset`) specialization of `exists_edgeFromLists_breaksRootedSmallAuts` for edge
lists of exact cardinality `2`. -/
theorem exists_finset_breaksRootedSmallAuts
    {V K : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hnotK2 : ¬ IsK2Graph G) (r : V)
    {L : G.edgeSet → Finset K} (hL : ∀ e : G.edgeSet, (L e).card = 2) :
    ∃ c : G.EdgeLabeling K, (∀ e : G.edgeSet, c e ∈ L e) ∧ BreaksRootedSmallAuts c r := by
  obtain ⟨c, hcL, hbreak⟩ := exists_edgeFromLists_breaksRootedSmallAuts hconn hnotK2 r
    (L := fun e ↦ (L e : Set K)) fun e ↦ by
      rw [Set.encard_coe_eq_coe_finsetCard, hL e]
      rfl
  exact ⟨c, fun e ↦ edgeFromLists_iff.mp hcL e, hbreak⟩

/-- Pinned-neighbour refinement of the rooted `2`-list edge-colouring construction at a vertex `r`
of degree at least `2` in a connected locally finite graph `G`: there exist two distinct neighbours
`x₀ ≠ y₀` of `r` (chosen solely from `(G, r)` before fixing the colour type or list assignment) such
that for any edge lists `L'` of extended cardinality at least `2`, there is an edge colouring `c`
from `L'` breaking all rooted small automorphisms at `r` whose small-automorphism breaking property
persists for every recolouring `c'` modifying `c` at most on the two edges `s(r, x₀)` and
`s(r, y₀)` against all small automorphisms fixing both `r` and `x₀`. -/
theorem exists_pinned_neighbors_for_rooted_extension
    {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) {r : V} (hr : 2 ≤ G.degree r) :
    ∃ (x₀ y₀ : V) (hx₀ : G.Adj r x₀) (hy₀ : G.Adj r y₀),
      x₀ ≠ y₀ ∧
      ∀ {K : Type*} {L' : G.edgeSet → Set K},
        (∀ e : G.edgeSet, (2 : ℕ∞) ≤ (L' e).encard) →
        ∃ c : G.EdgeLabeling K, EdgeFromLists c L' ∧
          BreaksRootedSmallAuts c r ∧
          ∀ (c' : G.EdgeLabeling K),
            (∀ e : G.edgeSet,
              e ≠ ⟨s(r, x₀), hx₀⟩ → e ≠ ⟨s(r, y₀), hy₀⟩ → c' e = c e) →
            ∀ φ : G ≃g G, FixesRoot G φ r → FixesRoot G φ x₀ →
              IsSmallAut G φ → EdgeBreaks c' φ := by
  classical
  by_cases hex : ∃ (A₀ : Orbit G r) (_ : orbitDist G r A₀ = 1)
      (C₀ : (G.induce (orbitSet A₀)).ConnectedComponent) (u₀ v₀ : C₀), u₀ ≠ v₀
  · obtain ⟨A₀, hA₀_dist, C₀, u₀, v₀, huv₀⟩ := hex
    let x₀ : V := u₀.1.1
    let y₀ : V := v₀.1.1
    have hx₀ : G.Adj r x₀ :=
      dist_eq_one_iff_adj.mp ((dist_eq_orbitDist u₀.1.2).trans hA₀_dist)
    have hy₀ : G.Adj r y₀ :=
      dist_eq_one_iff_adj.mp ((dist_eq_orbitDist v₀.1.2).trans hA₀_dist)
    have hxy₀ : x₀ ≠ y₀ := fun h ↦ huv₀ (orbitCompHom_injective A₀ C₀ h)
    have hA₀_ne : A₀ ≠ orb G r r := by
      intro hAr
      have h0 : orbitDist G r A₀ = 0 := (orbitDist_eq_zero_iff hconn).mpr hAr
      omega
    let rootSel (A : Orbit G r) (_ : A ≠ orb G r r)
        (H : (G.induce (orbitSet A)).ConnectedComponent) : H :=
      if hxH : ∃ z : H, z.1.1 = x₀ then Classical.choose hxH else ⟨H.out, H.out_eq⟩
    refine ⟨x₀, y₀, hx₀, hy₀, hxy₀, fun {K} {L'} hL' ↦ ?_⟩
    obtain ⟨c, hcL, hbreak, hrobust⟩ := exists_rooted_coloring_with_rootSel hconn r rootSel hL'
    refine ⟨c, hcL, hbreak, fun c' hc' φ hfix_r hfix_x₀ hsmall ↦ ?_⟩
    obtain ⟨A, H, hH, hA, hsmallH⟩ := exists_small_orbit_component hfix_r hsmall
    have hIntEq : ∀ eH : H.toSimpleGraph.edgeSet,
        c' ((orbitCompHom A H).mapEdgeSet eH) = c ((orbitCompHom A H).mapEdgeSet eH) := fun eH ↦
      hc' _ (internalOrbitEdge_ne_incident_root hx₀ hA H eH)
        (internalOrbitEdge_ne_incident_root hy₀ hA H eH)
    refine hrobust c' φ hfix_r A hA H hH hsmallH hIntEq ?_
    by_cases hxH : ∃ z : H, z.1.1 = x₀
    · refine Or.inl (fixesRoot_iff.mpr ?_)
      have hroot_val : (rootSel A hA H).1.1 = x₀ := by
        simp only [rootSel, hxH, ↓reduceDIte]; exact Classical.choose_spec hxH
      have hφ_val : (autRestrict H (autInduceOrbit φ hfix_r A) hH (rootSel A hA H)).1.1 =
          φ (rootSel A hA H).1.1 :=
        congrArg Subtype.val
          (coe_autRestrict_apply H (autInduceOrbit φ hfix_r A) hH (rootSel A hA H))
      exact orbitCompHom_injective A H (hφ_val.trans ((congrArg φ hroot_val).trans
        ((fixesRoot_iff.mp hfix_x₀).trans hroot_val.symm)))
    · refine Or.inr fun e heCross ↦ hc' e ?_ ?_
      · intro hex_eq
        have hexCross0 : IsCrossEdgeOf A₀ C₀ ⟨s(r, x₀), hx₀⟩ :=
          ⟨u₀, r, hx₀.symm, orbLt_of_orbitDist_lt (by simp [hA₀_dist]), Subtype.ext Sym2.eq_swap⟩
        exact hxH ((crossEdgeOf_eval_eq (fun _ _ D ↦ ∃ z : D, z.1.1 = x₀)
          hA hA₀_ne (hex_eq ▸ heCross) hexCross0).mpr ⟨u₀, rfl⟩)
      · intro hey_eq
        have heyCross0 : IsCrossEdgeOf A₀ C₀ ⟨s(r, y₀), hy₀⟩ :=
          ⟨v₀, r, hy₀.symm, orbLt_of_orbitDist_lt (by simp [hA₀_dist]), Subtype.ext Sym2.eq_swap⟩
        exact hxH ((crossEdgeOf_eval_eq (fun _ _ D ↦ ∃ z : D, z.1.1 = x₀)
          hA hA₀_ne (hey_eq ▸ heCross) heyCross0).mpr ⟨u₀, rfl⟩)
  · have hcard2 : 1 < (G.neighborFinset r).card := by change 1 < G.degree r; omega
    obtain ⟨x₀, y₀, hx₀_mem, hy₀_mem, hxy₀⟩ := Finset.one_lt_card_iff.mp hcard2
    have hx₀ : G.Adj r x₀ := (G.mem_neighborFinset r x₀).mp hx₀_mem
    have hy₀ : G.Adj r y₀ := (G.mem_neighborFinset r y₀).mp hy₀_mem
    refine ⟨x₀, y₀, hx₀, hy₀, hxy₀, fun {K} {L'} hL' ↦ ?_⟩
    obtain ⟨c, hcL, hbreak, hrobust⟩ := exists_rooted_coloring_with_rootSel hconn r
      (fun _ _ H ↦ ⟨H.out, H.out_eq⟩) hL'
    refine ⟨c, hcL, hbreak, fun c' hc' φ hfix_r _ hsmall ↦ ?_⟩
    obtain ⟨A, H, hH, hA, hsmallH⟩ := exists_small_orbit_component hfix_r hsmall
    have hIntEq : ∀ eH : H.toSimpleGraph.edgeSet,
        c' ((orbitCompHom A H).mapEdgeSet eH) = c ((orbitCompHom A H).mapEdgeSet eH) := fun eH ↦
      hc' _ (internalOrbitEdge_ne_incident_root hx₀ hA H eH)
        (internalOrbitEdge_ne_incident_root hy₀ hA H eH)
    have hdist2 : 2 ≤ orbitDist G r A := by
      have hpos : 0 < orbitDist G r A := orbitDist_pos_of_ne_root hconn hA
      by_contra hlt2
      obtain ⟨z, hzAdj⟩ := isSmallAut_iff.mp hsmallH
      exact hex ⟨A, by omega, H, z, autRestrict H (autInduceOrbit φ hfix_r A) hH z, hzAdj.ne⟩
    have hnot_cross : ∀ {z : V} (hrz : G.Adj r z), ¬ IsCrossEdgeOf A H ⟨s(r, z), hrz⟩ := by
      rintro z hrz ⟨w, y, hwy, -, heq⟩
      have hdw : G.dist r w.1.1 = orbitDist G r A := dist_eq_orbitDist w.1.2
      have hdz : G.dist r z = 1 := dist_eq_one_iff_adj.mpr hrz
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨hrw, -⟩ | ⟨-, hzw⟩
      · rw [← hrw, dist_self] at hdw; omega
      · rw [← hzw] at hdw; omega
    exact hrobust c' φ hfix_r A hA H hH hsmallH hIntEq (Or.inr fun e heCross ↦
      hc' e (fun h ↦ hnot_cross hx₀ (h ▸ heCross)) (fun h ↦ hnot_cross hy₀ (h ▸ heCross)))

end Papers.arxiv_2306_12178
