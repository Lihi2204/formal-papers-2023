module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2308_00477.Examples
public import Papers.arxiv_2308_00477.PartialFrames

/-!
# Partial Epistemic Frames, Categorical Equivalence, and Model Duality

This module formalizes Section 4.1 and Appendix A.3 of Éric Goubault, Roman Kniazev, and Jérémy
Ledent, *A many-sorted epistemic logic for chromatic hypergraphs* (`arXiv:2308.00477v1`), on
canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms:
1. **Frame equivalence (Theorem 25 & Appendix A.3)**: `etaFunctor`, `kappaFunctor`, `kappaEtaIso`,
   `etaKappaIso`, and `partialEpistemicFrameEquivalence`.
2. **Concrete correspondence on $H_1$ (Section 4.1, Figure 4, `colored_hyp_simplex.tikz`)**:
   7 worlds (`card_kappaObj_exampleH1_world`), `kappaObj_exampleH1_rel_iff`, 4 alive worlds per
   agent (`card_kappaObj_exampleH1_aliveWorld`), and `uniqueKappaObjExampleH1EquivClass`.
3. **Model equivalence (Corollary 26)**: `etaModel`, `kappaModel`, `WorldFormula` knowledge laws,
   generalized `partialEpistemicModelEquivalenceOfIsEmpty` for `[∀ a : A, IsEmpty (Ap a)]`, and
   `partialEpistemicModelEquivalence` for `fun _ : A => Empty`.
4. **Equivalence vs. strict isomorphism disproofs (`arxiv.tex:391, 871, 890`)**: refutations showing
   Theorem 25 and Corollary 26 yield equivalences rather than strict isomorphisms
   (`kappaObj_non_injective`, `exists_etaObj_kappaObj_ne`, `kappaFunctor_comp_etaFunctor_ne_id`,
   `kappaModel_non_injective_of_isEmpty`, `exists_etaModel_kappaModel_ne`,
   `kappaModelFunctor_comp_etaModelFunctor_ne_id`), plus `kappaModel_collapses_nonempty_ap`.

## Main declarations
- `Papers.arxiv_2308_00477.etaObj`, `etaFunctor`, `kappaObj`, `kappaFunctor`,
  `partialEpistemicFrameEquivalence`
- `Papers.arxiv_2308_00477.card_kappaObj_exampleH1_world`,
  `card_kappaObj_exampleH1_aliveWorld`, `uniqueKappaObjExampleH1EquivClass`
- `Papers.arxiv_2308_00477.etaModel`, `kappaModel`,
  `partialEpistemicModelEquivalenceOfIsEmpty`, `partialEpistemicModelEquivalence`
- `Papers.arxiv_2308_00477.kappaObj_non_injective`, `kappaFunctor_comp_etaFunctor_ne_id`,
  `kappaModel_non_injective_of_isEmpty`, `kappaModelFunctor_comp_etaModelFunctor_ne_id`,
  `kappaModel_collapses_nonempty_ap`

## Source correspondence
- Section 4.1, Theorem 25 & Appendix A.3 (`arxiv.tex:871–874, 1233`) ↔ `etaFunctor`, `kappaFunctor`,
  `kappaObj_etaObj`, `kappaEtaIso`, `etaKappaIso`, `partialEpistemicFrameEquivalence`
- Section 4.1, Figure 4 (`arxiv.tex:842–855`) ↔ `card_kappaObj_exampleH1_world`,
  `kappaObj_exampleH1_rel_iff`, `kappaObj_exampleH1_rel_self_iff`,
  `card_kappaObj_exampleH1_aliveWorld`, `uniqueKappaObjExampleH1EquivClass`
- Section 4.1, Corollary 26 (`arxiv.tex:890–892`) ↔ `etaModel`, `kappaModel`,
  `partialEpistemicModelEquivalenceOfIsEmpty`, `partialEpistemicModelEquivalence`

## Formalization Notes
- `arxiv.tex:391, 871, 890` (`arXiv:2308.00477v1`, Theorem 25 & Corollary 26): state an
  "isomorphism" of categories (matching `arxiv.tex:391`, while `arxiv.tex:857` writes "equivalence
  of categories"). Since `kappaObj` forgets `View a`, `kappaObj` and `kappaModel` are
  non-injective on objects and `kappaFunctor ⋙ etaFunctor ≠ 𝟭 _` for `[Nonempty A]`.
  Formalized via `partialEpistemicFrameEquivalence`, `partialEpistemicModelEquivalenceOfIsEmpty`,
  and the disproofs above under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_00477

open CategoryTheory

universe u v w₁ w₂

/-! ### Section 4.1 & Appendix A.3: Duality Functors $\eta$ and $\kappa$ and Frame Equivalence -/

section FrameHypergraphEquivalence

variable {A : Type u}

/-- The chromatic hypergraph $\eta(\mathcal{M})$ associated to a partial epistemic frame
$\mathcal{M}$: hyperedges are worlds, `a`-views are equivalence classes $M/{\sim_a}$, and
$\mathrm{pr}_a(w) = [w]_a$ whenever $w \sim_a w$. -/
@[expose, reducible] noncomputable def etaObj (M : PartialEpistemicFrame.{u, v} A) :
    ChromaticHypergraph.{u, v} A where
  Edge := M.World
  View a := M.EquivClass a
  proj a w :=
    let _ := Classical.propDecidable (M.rel a w w)
    if h : M.rel a w w then some (M.mkEquivClass a w h) else none
  proj_surj a c := Quotient.inductionOn c fun ⟨w, hw⟩ => ⟨w, by dsimp; split_ifs; rfl⟩
  exists_proj_isSome w :=
    let ⟨a, hw⟩ := M.exists_rel_self w
    ⟨a, by dsimp; split_ifs with h <;> first | rfl | exact absurd hw h⟩

@[simp, grind =] theorem etaObj_edge (M : PartialEpistemicFrame.{u, v} A) :
    (etaObj M).Edge = M.World := rfl
@[simp] theorem etaObj_view (M : PartialEpistemicFrame.{u, v} A) (a : A) :
    (etaObj M).View a = M.EquivClass a := rfl

/-- When $w \sim_a w$ in $\mathcal{M}$, $\mathrm{pr}_a(w)$ in $\eta(\mathcal{M})$ is $[w]_a$. -/
theorem etaObj_proj_of_rel_self (M : PartialEpistemicFrame.{u, v} A) (a : A) (w : M.World)
    (hw : M.rel a w w) : (etaObj M).proj a w = some (M.mkEquivClass a w hw) := by
  dsimp [etaObj]; split_ifs
  exact congrArg some (rfl : M.mkEquivClass a w hw = M.mkEquivClass a w hw)

/-- When $w \not\sim_a w$ in $\mathcal{M}$, $\mathrm{pr}_a(w)$ in $\eta(\mathcal{M})$ is
`none`. -/
theorem etaObj_proj_of_not_rel_self (M : PartialEpistemicFrame.{u, v} A) (a : A) (w : M.World)
    (hw : ¬ M.rel a w w) : (etaObj M).proj a w = none := by
  dsimp [etaObj]; split_ifs
  exact (rfl : (none : Option (M.EquivClass a)) = none)

/-- Characterization of `(etaObj M).proj a w = some c`. -/
theorem etaObj_proj_eq_some_iff (M : PartialEpistemicFrame.{u, v} A) (a : A) (w : M.World)
    (c : M.EquivClass a) :
    (etaObj M).proj a w = some c ↔ ∃ hw : M.rel a w w, M.mkEquivClass a w hw = c := by
  constructor
  · intro h; by_cases hw : M.rel a w w
    · rw [etaObj_proj_of_rel_self M a w hw] at h; exact ⟨hw, Option.some.inj h⟩
    · rw [etaObj_proj_of_not_rel_self M a w hw] at h; cases h
  · rintro ⟨hw, rfl⟩; exact etaObj_proj_of_rel_self M a w hw

/-- Two worlds share an `a`-view in $\eta(\mathcal{M})$ iff $w \sim_a w'$ in $\mathcal{M}$. -/
theorem etaObj_proj_eq_some_and_eq_some_iff
    (M : PartialEpistemicFrame.{u, v} A) (a : A) (w w' : M.World) :
    (∃ c : (etaObj M).View a,
        (etaObj M).proj a w = some c ∧ (etaObj M).proj a w' = some c) ↔ M.rel a w w' := by
  constructor
  · rintro ⟨c, hw, hw'⟩
    rcases (etaObj_proj_eq_some_iff M a w c).1 hw with ⟨hrw, rfl⟩
    rcases (etaObj_proj_eq_some_iff M a w' _).1 hw' with ⟨hrw', hEq⟩
    exact (M.mkEquivClass_eq_iff a hrw hrw').1 hEq.symm
  · intro hrel
    have hw : M.rel a w w := M.rel_self_left hrel
    have hw' : M.rel a w' w' := M.rel_self_right hrel
    refine ⟨M.mkEquivClass a w hw, etaObj_proj_of_rel_self M a w hw, ?_⟩
    rw [etaObj_proj_of_rel_self M a w' hw']
    exact congrArg some ((M.mkEquivClass_eq_iff a hw' hw).2 (M.rel_symm a hrel))

/-- Action of $\eta$ on morphisms of partial epistemic frames. -/
noncomputable def etaMap {M M' : PartialEpistemicFrame.{u, v} A} (g : M ⟶ M') :
    etaObj M ⟶ etaObj M' where
  mapEdge := g.toFun
  mapView := g.mapEquivClass
  map_proj a w c h := by
    rcases (etaObj_proj_eq_some_iff M a w c).1 h with ⟨hw, rfl⟩
    rw [PartialEpistemicFrame.Hom.mapEquivClass_mk]
    exact etaObj_proj_of_rel_self M' a (g.toFun w) (g.map_rel a hw)

@[simp, grind =] theorem etaMap_mapEdge {M M' : PartialEpistemicFrame.{u, v} A} (g : M ⟶ M') :
    (etaMap g).mapEdge = g.toFun := by rw [etaMap.eq_def]
@[simp, grind =] theorem etaMap_mapView {M M' : PartialEpistemicFrame.{u, v} A} (g : M ⟶ M')
    (a : A) : (etaMap g).mapView a = g.mapEquivClass a := by rw [etaMap.eq_def]

/-- The functor $\eta$ from partial epistemic frames to chromatic hypergraphs. -/
@[expose, reducible] noncomputable def etaFunctor :
    PartialEpistemicFrame.{u, v} A ⥤ ChromaticHypergraph.{u, v} A where
  obj := etaObj
  map := etaMap
  map_id _ := by ext e; simp
  map_comp _ _ := by ext e; simp

@[simp] theorem etaFunctor_obj (M : PartialEpistemicFrame.{u, v} A) :
    etaFunctor.obj M = etaObj M := rfl
@[simp] theorem etaFunctor_map {M M' : PartialEpistemicFrame.{u, v} A} (g : M ⟶ M') :
    etaFunctor.map g = etaMap g := rfl

/-- The partial epistemic frame $\kappa(H)$ associated to a chromatic hypergraph $H$: worlds are
hyperedges, and $e \sim_a e'$ iff $e$ and $e'$ share an `a`-colored vertex. -/
@[expose, reducible] def kappaObj (H : ChromaticHypergraph.{u, v} A) :
    PartialEpistemicFrame.{u, v} A where
  World := H.Edge
  setRel a := {p | ∃ v : H.View a, H.proj a p.1 = some v ∧ H.proj a p.2 = some v}
  rel_symm _ := fun ⟨v, he, he'⟩ => ⟨v, he', he⟩
  rel_trans _ := fun ⟨v, h₁, h₂⟩ ⟨_, h₂', h₃⟩ =>
    ⟨v, h₁, Option.some.inj (h₂'.symm.trans h₂) ▸ h₃⟩
  exists_rel_self e := by
    rcases H.exists_proj_isSome e with ⟨a, ha⟩
    rcases Option.isSome_iff_exists.1 ha with ⟨v, hv⟩
    exact ⟨a, v, hv, hv⟩

@[simp, grind =] theorem kappaObj_world (H : ChromaticHypergraph.{u, v} A) :
    (kappaObj H).World = H.Edge := rfl
@[simp] theorem kappaObj_rel_iff (H : ChromaticHypergraph.{u, v} A) (a : A) (e e' : H.Edge) :
    (kappaObj H).rel a e e' ↔ ∃ v : H.View a, H.proj a e = some v ∧ H.proj a e' = some v :=
  ⟨fun ⟨v, he, he'⟩ => ⟨v, he, he'⟩, fun ⟨v, he, he'⟩ => ⟨v, he, he'⟩⟩

/-- Action of $\kappa$ on morphisms of chromatic hypergraphs. -/
def kappaMap {H H' : ChromaticHypergraph.{u, v} A} (f : H ⟶ H') : kappaObj H ⟶ kappaObj H' where
  toFun := f.mapEdge
  map_rel a := fun ⟨v, he, he'⟩ => ⟨f.mapView a v, f.map_proj a he, f.map_proj a he'⟩

@[simp, grind =] theorem kappaMap_toFun {H H' : ChromaticHypergraph.{u, v} A} (f : H ⟶ H') :
    (kappaMap f).toFun = f.mapEdge := by rw [kappaMap.eq_def]

/-- The functor $\kappa$ from chromatic hypergraphs to partial epistemic frames. -/
@[expose, reducible] def kappaFunctor :
    ChromaticHypergraph.{u, v} A ⥤ PartialEpistemicFrame.{u, v} A where
  obj := kappaObj
  map := kappaMap
  map_id _ := by ext w; simp
  map_comp _ _ := by ext w; simp

@[simp] theorem kappaFunctor_obj (H : ChromaticHypergraph.{u, v} A) :
    kappaFunctor.obj H = kappaObj H := rfl
@[simp] theorem kappaFunctor_map {H H' : ChromaticHypergraph.{u, v} A} (f : H ⟶ H') :
    kappaFunctor.map f = kappaMap f := rfl

/-- For every partial epistemic frame $\mathcal{M}$, $\kappa(\eta(\mathcal{M})) = \mathcal{M}$. -/
theorem kappaObj_etaObj (M : PartialEpistemicFrame.{u, v} A) : kappaObj (etaObj M) = M := by
  cases M with
  | mk World setRel rel_symm rel_trans exists_rel_self =>
    have hrel : (kappaObj (etaObj
        ⟨World, setRel, rel_symm, rel_trans, exists_rel_self⟩)).setRel = setRel := by
      funext a
      ext ⟨w, w'⟩
      exact etaObj_proj_eq_some_and_eq_some_iff
        ⟨World, setRel, rel_symm, rel_trans, exists_rel_self⟩ a w w'
    dsimp [kappaObj] at hrel ⊢; congr

/-- The canonical isomorphism $\kappa(\eta(\mathcal{M})) \cong \mathcal{M}$. -/
def kappaEtaIso (M : PartialEpistemicFrame.{u, v} A) :
    kappaFunctor.obj (etaFunctor.obj M) ≅ M where
  hom := { toFun := _root_.id
           map_rel := fun a {w w'} h => (etaObj_proj_eq_some_and_eq_some_iff M a w w').1 h }
  inv := { toFun := _root_.id
           map_rel := fun a {w w'} h => (etaObj_proj_eq_some_and_eq_some_iff M a w w').2 h }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp, grind =] theorem kappaEtaIso_hom_toFun (M : PartialEpistemicFrame.{u, v} A) :
    (kappaEtaIso M).hom.toFun = _root_.id := by rw [kappaEtaIso.eq_def]
@[simp, grind =] theorem kappaEtaIso_inv_toFun (M : PartialEpistemicFrame.{u, v} A) :
    (kappaEtaIso M).inv.toFun = _root_.id := by rw [kappaEtaIso.eq_def]

/-- Extract the unique `a`-view of an `a`-alive hyperedge in $\kappa(H)$. -/
def aliveWorldToView (H : ChromaticHypergraph.{u, v} A) (a : A)
    (x : (kappaObj H).AliveWorld a) : H.View a :=
  match h : H.proj a x.1 with
  | some v => v
  | none => False.elim (by rcases x.2 with ⟨v, hv, _⟩; rw [h] at hv; cases hv)

theorem proj_aliveWorldToView (H : ChromaticHypergraph.{u, v} A) (a : A)
    (x : (kappaObj H).AliveWorld a) : H.proj a x.1 = some (aliveWorldToView H a x) := by
  dsimp only [aliveWorldToView]; rcases x.2 with ⟨v, hv, _⟩
  split <;> first | assumption | (next h => rw [h] at hv; cases hv)

theorem aliveWorldToView_eq_of_proj_eq_some (H : ChromaticHypergraph.{u, v} A) (a : A)
    (x : (kappaObj H).AliveWorld a) {v : H.View a} (hv : H.proj a x.1 = some v) :
    aliveWorldToView H a x = v :=
  Option.some.inj ((proj_aliveWorldToView H a x).symm.trans hv)

/-- Map from equivalence classes of `a`-alive edges in $\kappa(H)$ to `H.View a`. -/
def equivClassToView (H : ChromaticHypergraph.{u, v} A) (a : A) :
    (kappaObj H).EquivClass a → H.View a :=
  Quotient.lift (aliveWorldToView H a) fun x y ⟨_, hx, hy⟩ =>
    (aliveWorldToView_eq_of_proj_eq_some H a x hx).trans
      (aliveWorldToView_eq_of_proj_eq_some H a y hy).symm

@[simp, grind =] theorem equivClassToView_mkEquivClass (H : ChromaticHypergraph.{u, v} A) (a : A)
    (e : H.Edge) (hw : (kappaObj H).rel a e e) :
    equivClassToView H a ((kappaObj H).mkEquivClass a e hw) = aliveWorldToView H a ⟨e, hw⟩ := by
  rw [equivClassToView.eq_def]; rfl

/-- Map from `H.View a` to equivalence classes of `a`-alive edges in $\kappa(H)$. -/
noncomputable def viewToEquivClass (H : ChromaticHypergraph.{u, v} A) (a : A)
    (v : H.View a) : (kappaObj H).EquivClass a :=
  let e := (H.proj_surj a v).choose
  have he : H.proj a e = some v := (H.proj_surj a v).choose_spec
  have hw : (kappaObj H).rel a e e := ⟨v, he, he⟩
  (kappaObj H).mkEquivClass a e hw

theorem viewToEquivClass_eq_mkEquivClass (H : ChromaticHypergraph.{u, v} A) (a : A)
    {e : H.Edge} {v : H.View a} (he : H.proj a e = some v) (hw : (kappaObj H).rel a e e) :
    viewToEquivClass H a v = (kappaObj H).mkEquivClass a e hw :=
  Quotient.sound ⟨v, (H.proj_surj a v).choose_spec, he⟩

@[simp, grind =] theorem equivClassToView_viewToEquivClass (H : ChromaticHypergraph.{u, v} A)
    (a : A) (v : H.View a) : equivClassToView H a (viewToEquivClass H a v) = v := by
  dsimp only [viewToEquivClass, equivClassToView]
  exact aliveWorldToView_eq_of_proj_eq_some H a
    ⟨(H.proj_surj a v).choose, ⟨v, (H.proj_surj a v).choose_spec, (H.proj_surj a v).choose_spec⟩⟩
    (H.proj_surj a v).choose_spec

@[simp, grind =] theorem viewToEquivClass_equivClassToView (H : ChromaticHypergraph.{u, v} A)
    (a : A) (c : (kappaObj H).EquivClass a) :
    viewToEquivClass H a (equivClassToView H a c) = c := by
  refine Quotient.inductionOn c fun x => ?_
  exact viewToEquivClass_eq_mkEquivClass H a (proj_aliveWorldToView H a x) x.2

/-- The equivalence between the `a`-views of $\eta(\kappa(H))$ and `H.View a`. -/
noncomputable def etaKappaViewEquiv (H : ChromaticHypergraph.{u, v} A) (a : A) :
    (etaObj (kappaObj H)).View a ≃ H.View a where
  toFun := equivClassToView H a
  invFun := viewToEquivClass H a
  left_inv := viewToEquivClass_equivClassToView H a
  right_inv := equivClassToView_viewToEquivClass H a

/-- The canonical isomorphism $\eta(\kappa(H)) \cong H$ of chromatic hypergraphs. -/
noncomputable def etaKappaIso (H : ChromaticHypergraph.{u, v} A) :
    etaFunctor.obj (kappaFunctor.obj H) ≅ H where
  hom := { mapEdge := _root_.id, mapView := equivClassToView H
           map_proj := fun a e c hc => by
             rcases (etaObj_proj_eq_some_iff (kappaObj H) a e c).1 hc with ⟨hw, rfl⟩
             exact proj_aliveWorldToView H a ⟨e, hw⟩ }
  inv := { mapEdge := _root_.id, mapView := viewToEquivClass H
           map_proj := fun a e v hv => by
             have hw : (kappaObj H).rel a e e := ⟨v, hv, hv⟩
             rw [viewToEquivClass_eq_mkEquivClass H a hv hw]
             exact etaObj_proj_of_rel_self (kappaObj H) a e hw }
  hom_inv_id := by ext e; rfl
  inv_hom_id := by ext e; rfl

@[simp, grind =] theorem etaKappaIso_hom_mapEdge (H : ChromaticHypergraph.{u, v} A) :
    (etaKappaIso H).hom.mapEdge = _root_.id := by rw [etaKappaIso.eq_def]
@[simp, grind =] theorem etaKappaIso_inv_mapEdge (H : ChromaticHypergraph.{u, v} A) :
    (etaKappaIso H).inv.mapEdge = _root_.id := by rw [etaKappaIso.eq_def]

/-- The categorical equivalence between partial epistemic frames and chromatic hypergraphs
(Theorem 25). -/
noncomputable def partialEpistemicFrameEquivalence :
    PartialEpistemicFrame.{u, v} A ≌ ChromaticHypergraph.{u, v} A where
  functor := etaFunctor
  inverse := kappaFunctor
  unitIso := NatIso.ofComponents (fun M => (kappaEtaIso M).symm) (fun _ => by ext w; simp)
  counitIso := NatIso.ofComponents etaKappaIso (fun _ => by ext e; simp)
  functor_unitIso_comp _ := by ext e; simp

end FrameHypergraphEquivalence

/-! ### Section 4.1: Concrete Correspondence Example on $H_1$ (`colored_hyp_simplex.tikz`) -/

section ExampleH1Correspondence

/-- The dual partial epistemic frame $\kappa(H_1)$ has 7 worlds (Figure 4). -/
theorem card_kappaObj_exampleH1_world : Fintype.card (kappaObj exampleH1).World = 7 :=
  card_exampleH1_edge

/-- In $\kappa(H_1)$, two worlds are related by $\sim_{\mathrm{ag}}$ iff both contain `ag`. -/
theorem kappaObj_exampleH1_rel_iff (ag : ThreeAgent) (e e' : (kappaObj exampleH1).World) :
    (kappaObj exampleH1).rel ag e e' ↔ ag ∈ e.1 ∧ ag ∈ e'.1 := by
  change (∃ v : Unit, (if ag ∈ e.1 then some () else none) = some v ∧
    (if ag ∈ e'.1 then some () else none) = some v) ↔ ag ∈ e.1 ∧ ag ∈ e'.1
  simp

/-- A world $e$ in $\kappa(H_1)$ is `ag`-alive iff $\mathrm{ag} \in e$. -/
theorem kappaObj_exampleH1_rel_self_iff (ag : ThreeAgent) (e : (kappaObj exampleH1).World) :
    (kappaObj exampleH1).rel ag e e ↔ ag ∈ e.1 := by
  rw [kappaObj_exampleH1_rel_iff, and_self]

/-- Local decidability of `(kappaObj exampleH1).rel` for `card_kappaObj_exampleH1_aliveWorld`. -/
local instance instDecidableRelKappaObjExampleH1 (ag : ThreeAgent)
    (e e' : (kappaObj exampleH1).World) :
    Decidable ((kappaObj exampleH1).rel ag e e') :=
  decidable_of_iff (ag ∈ e.1 ∧ ag ∈ e'.1) (kappaObj_exampleH1_rel_iff ag e e').symm

/-- For each agent $a, b, c$, the domain of $\sim_{\mathrm{ag}}$ in $\kappa(H_1)$ has 4 worlds. -/
theorem card_kappaObj_exampleH1_aliveWorld (ag : ThreeAgent) :
    Fintype.card ((kappaObj exampleH1).AliveWorld ag) = 4 := by
  cases ag <;> decide

/-- For each agent $a, b, c$, $\kappa(H_1)$ has a unique equivalence class. -/
@[instance_reducible] noncomputable def uniqueKappaObjExampleH1EquivClass (ag : ThreeAgent) :
    Unique ((kappaObj exampleH1).EquivClass ag) :=
  (etaKappaViewEquiv exampleH1 ag).unique

end ExampleH1Correspondence

/-! ### Section 4.1: Partial Epistemic Models and Model Equivalence (Corollary 26) -/

section ModelEquivalence

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Embed a partial epistemic model $\mathcal{M}$ into a chromatic hypergraph model
$\eta(\mathcal{M})$ with empty agent valuations and the same world valuation. -/
@[expose, reducible] noncomputable def etaModel (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE where
  toChromaticHypergraph := etaObj M.toPartialEpistemicFrame
  valAgent _ _ := ∅
  valWorld := M.valWorld

@[simp] theorem etaModel_edge (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (etaModel (Ap := Ap) M).Edge = M.World := rfl
@[simp] theorem etaModel_valWorld (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (etaModel (Ap := Ap) M).valWorld = M.valWorld := rfl
@[simp] theorem etaModel_valAgent (M : PartialEpistemicModel.{u, v, w₂} A ApE)
    (a : A) (p : Ap a) : (etaModel (Ap := Ap) M).valAgent a p = ∅ := rfl

/-- In $\eta(\mathcal{M})$, unsafe knowledge $K_a^{\mathrm{unsafe}} \Psi$ holds at $w$ iff
$\Psi$ holds at all worlds $w'$ with $w \sim_a w'$. -/
theorem etaModel_satisfiesWorld_unsafeKnowledge_iff
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World) (a : A)
    (Ψ : WorldFormula A Ap ApE) :
    (etaModel (Ap := Ap) M).satisfiesWorld w (.unsafeKnowledge a Ψ) ↔
      ∀ w' : M.World, M.rel a w w' → (etaModel (Ap := Ap) M).satisfiesWorld w' Ψ := by
  rw [ChromaticHypergraphModel.satisfiesWorld_unsafeKnowledge_iff]
  refine ⟨fun h w' hrel => ?_, fun h c hw w' hw' =>
    h w' ((etaObj_proj_eq_some_and_eq_some_iff M.toPartialEpistemicFrame a w w').1
      ⟨c, hw, hw'⟩)⟩
  rcases (etaObj_proj_eq_some_and_eq_some_iff M.toPartialEpistemicFrame a w w').2 hrel with
    ⟨c, hw, hw'⟩
  exact h c hw w' hw'

/-- In $\eta(\mathcal{M})$, safe knowledge $K_a^{\mathrm{safe}} \Psi$ holds at $w$ iff $w \sim_a w$
and $\Psi$ holds at all worlds $w'$ with $w \sim_a w'$. -/
theorem etaModel_satisfiesWorld_safeKnowledge_iff
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World) (a : A)
    (Ψ : WorldFormula A Ap ApE) :
    (etaModel (Ap := Ap) M).satisfiesWorld w (.safeKnowledge a Ψ) ↔
      M.rel a w w ∧
        ∀ w' : M.World, M.rel a w w' → (etaModel (Ap := Ap) M).satisfiesWorld w' Ψ := by
  rw [ChromaticHypergraphModel.satisfiesWorld_safeKnowledge_iff_alive_and_unsafeKnowledge,
    ChromaticHypergraphModel.satisfiesWorld_alive_iff,
    etaModel_satisfiesWorld_unsafeKnowledge_iff]
  refine and_congr_left' ?_; rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨c, hc⟩ => ((etaObj_proj_eq_some_iff M.toPartialEpistemicFrame a w c).1 hc).1,
    fun hw => ⟨M.mkEquivClass a w hw, etaObj_proj_of_rel_self M.toPartialEpistemicFrame a w hw⟩⟩

/-- Extract a partial epistemic model $\kappa(M)$ from a chromatic hypergraph model $M$. -/
@[expose, reducible] def kappaModel (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    PartialEpistemicModel.{u, v, w₂} A ApE where
  toPartialEpistemicFrame := kappaObj M.toChromaticHypergraph
  valWorld := M.valWorld

@[simp, grind =] theorem kappaModel_world
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) : (kappaModel M).World = M.Edge := rfl
@[simp] theorem kappaModel_valWorld
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (kappaModel M).valWorld = M.valWorld := rfl

/-- Action of $\eta$ on morphisms of partial epistemic models when `∀ a, IsEmpty (Ap a)`. -/
noncomputable def etaModelMapOfIsEmpty {Ap : A → Type w₁} [hAp : ∀ a : A, IsEmpty (Ap a)]
    {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} (g : M ⟶ M') :
    etaModel (Ap := Ap) M ⟶ etaModel (Ap := Ap) M' where
  toHom := etaMap g.toHom
  map_valAgent := fun a p => (hAp a).elim p
  map_valWorld := fun p {w} hw => by change g.toFun w ∈ M'.valWorld p; exact g.map_valWorld p hw

@[simp, grind =] theorem etaModelMapOfIsEmpty_mapEdge {Ap : A → Type w₁}
    [∀ a : A, IsEmpty (Ap a)] {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} (g : M ⟶ M') :
    (etaModelMapOfIsEmpty (Ap := Ap) g).mapEdge = g.toFun := by
  rw [etaModelMapOfIsEmpty.eq_def, etaMap_mapEdge]

/-- The functor $\eta$ on partial epistemic models under `[∀ a : A, IsEmpty (Ap a)]`. -/
@[expose, reducible] noncomputable def etaModelFunctorOfIsEmpty
    {Ap : A → Type w₁} [∀ a : A, IsEmpty (Ap a)] :
    PartialEpistemicModel.{u, v, w₂} A ApE ⥤
      ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE where
  obj := etaModel; map := etaModelMapOfIsEmpty
  map_id _ := by ext e; simp
  map_comp _ _ := by ext e; simp

@[simp] theorem etaModelFunctorOfIsEmpty_obj {Ap : A → Type w₁} [∀ a : A, IsEmpty (Ap a)]
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (etaModelFunctorOfIsEmpty (Ap := Ap)).obj M = etaModel M := rfl
@[simp] theorem etaModelFunctorOfIsEmpty_map {Ap : A → Type w₁} [∀ a : A, IsEmpty (Ap a)]
    {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} (g : M ⟶ M') :
    (etaModelFunctorOfIsEmpty (Ap := Ap)).map g = etaModelMapOfIsEmpty g := rfl

/-- Action of $\kappa$ on morphisms of chromatic hypergraph models for arbitrary `Ap`. -/
def kappaModelMapOfIsEmpty {Ap : A → Type w₁}
    {M M' : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE} (f : M ⟶ M') :
    kappaModel M ⟶ kappaModel M' where
  toHom := kappaMap f.toHom; map_valWorld := f.map_valWorld

@[simp, grind =] theorem kappaModelMapOfIsEmpty_toFun {Ap : A → Type w₁}
    {M M' : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE} (f : M ⟶ M') :
    (kappaModelMapOfIsEmpty f).toFun = f.mapEdge := by
  rw [kappaModelMapOfIsEmpty.eq_def, kappaMap_toFun]

/-- The functor $\kappa$ from chromatic hypergraph models to partial epistemic models. -/
@[expose, reducible] def kappaModelFunctorOfIsEmpty {Ap : A → Type w₁} :
    ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE ⥤
      PartialEpistemicModel.{u, v, w₂} A ApE where
  obj := kappaModel; map := kappaModelMapOfIsEmpty
  map_id _ := by ext w; simp
  map_comp _ _ := by ext w; simp

@[simp] theorem kappaModelFunctorOfIsEmpty_obj {Ap : A → Type w₁}
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (kappaModelFunctorOfIsEmpty (Ap := Ap)).obj M = kappaModel M := rfl
@[simp] theorem kappaModelFunctorOfIsEmpty_map {Ap : A → Type w₁}
    {M M' : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE} (f : M ⟶ M') :
    (kappaModelFunctorOfIsEmpty (Ap := Ap)).map f = kappaModelMapOfIsEmpty f := rfl

/-- Natural isomorphism $\kappa(\eta(\mathcal{M})) \cong \mathcal{M}$ under
`[∀ a : A, IsEmpty (Ap a)]`. -/
noncomputable def kappaEtaModelIsoOfIsEmpty {Ap : A → Type w₁} [∀ a : A, IsEmpty (Ap a)]
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (kappaModelFunctorOfIsEmpty (Ap := Ap)).obj
        ((etaModelFunctorOfIsEmpty (Ap := Ap)).obj M) ≅ M where
  hom := { toHom := (kappaEtaIso M.toPartialEpistemicFrame).hom, map_valWorld := fun _ {_} h => h }
  inv := { toHom := (kappaEtaIso M.toPartialEpistemicFrame).inv, map_valWorld := fun _ {_} h => h }
  hom_inv_id := by ext w; simp
  inv_hom_id := by ext w; simp

@[simp, grind =] theorem kappaEtaModelIsoOfIsEmpty_hom_toFun {Ap : A → Type w₁}
    [∀ a : A, IsEmpty (Ap a)] (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (kappaEtaModelIsoOfIsEmpty (Ap := Ap) M).hom.toFun = _root_.id := by
  rw [kappaEtaModelIsoOfIsEmpty.eq_def]; exact kappaEtaIso_hom_toFun M.toPartialEpistemicFrame
@[simp, grind =] theorem kappaEtaModelIsoOfIsEmpty_inv_toFun {Ap : A → Type w₁}
    [∀ a : A, IsEmpty (Ap a)] (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (kappaEtaModelIsoOfIsEmpty (Ap := Ap) M).inv.toFun = _root_.id := by
  rw [kappaEtaModelIsoOfIsEmpty.eq_def]; exact kappaEtaIso_inv_toFun M.toPartialEpistemicFrame

/-- Natural isomorphism $\eta(\kappa(M)) \cong M$ under `[∀ a : A, IsEmpty (Ap a)]`. -/
noncomputable def etaKappaModelIsoOfIsEmpty {Ap : A → Type w₁} [hAp : ∀ a : A, IsEmpty (Ap a)]
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (etaModelFunctorOfIsEmpty (Ap := Ap)).obj
        ((kappaModelFunctorOfIsEmpty (Ap := Ap)).obj M) ≅ M where
  hom := { toHom := (etaKappaIso M.toChromaticHypergraph).hom
           map_valAgent := fun a p => (hAp a).elim p
           map_valWorld := fun p {e} h => by dsimp; rw [etaKappaIso_hom_mapEdge]; exact h }
  inv := { toHom := (etaKappaIso M.toChromaticHypergraph).inv
           map_valAgent := fun a p => (hAp a).elim p
           map_valWorld := fun p {e} h => by dsimp; rw [etaKappaIso_inv_mapEdge]; exact h }
  hom_inv_id := by ext e; dsimp; simp
  inv_hom_id := by ext e; dsimp; simp

@[simp, grind =] theorem etaKappaModelIsoOfIsEmpty_hom_mapEdge {Ap : A → Type w₁}
    [∀ a : A, IsEmpty (Ap a)] (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (etaKappaModelIsoOfIsEmpty M).hom.mapEdge = _root_.id := by
  rw [etaKappaModelIsoOfIsEmpty.eq_def]; exact etaKappaIso_hom_mapEdge M.toChromaticHypergraph
@[simp, grind =] theorem etaKappaModelIsoOfIsEmpty_inv_mapEdge {Ap : A → Type w₁}
    [∀ a : A, IsEmpty (Ap a)] (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) :
    (etaKappaModelIsoOfIsEmpty M).inv.mapEdge = _root_.id := by
  rw [etaKappaModelIsoOfIsEmpty.eq_def]; exact etaKappaIso_inv_mapEdge M.toChromaticHypergraph

/-- Equivalence between partial epistemic models and chromatic hypergraph models for any
`[∀ a : A, IsEmpty (Ap a)]` (Corollary 26). -/
noncomputable def partialEpistemicModelEquivalenceOfIsEmpty
    {Ap : A → Type w₁} [∀ a : A, IsEmpty (Ap a)] :
    PartialEpistemicModel.{u, v, w₂} A ApE ≌
      ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE where
  functor := etaModelFunctorOfIsEmpty; inverse := kappaModelFunctorOfIsEmpty
  unitIso := NatIso.ofComponents (fun M => (kappaEtaModelIsoOfIsEmpty M).symm)
    (fun _ => by ext w; simp)
  counitIso := NatIso.ofComponents etaKappaModelIsoOfIsEmpty (fun _ => by ext e; simp)
  functor_unitIso_comp _ := by ext e; simp

/-- Action of $\eta$ on morphisms of partial epistemic models with `Ap := fun _ => Empty`. -/
noncomputable def etaModelMap {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} (g : M ⟶ M') :
    etaModel (Ap := fun _ => Empty) M ⟶ etaModel (Ap := fun _ => Empty) M' :=
  etaModelMapOfIsEmpty g

@[simp, grind =] theorem etaModelMap_mapEdge
    {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} (g : M ⟶ M') :
    (etaModelMap g).mapEdge = g.toFun := by rw [etaModelMap.eq_def, etaModelMapOfIsEmpty_mapEdge]

/-- The functor $\eta$ on partial epistemic models for `Ap := fun _ => Empty`. -/
@[expose, reducible] noncomputable def etaModelFunctor :
    PartialEpistemicModel.{u, v, w₂} A ApE ⥤
      ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE where
  obj := etaModel; map := etaModelMap
  map_id _ := by ext e; simp
  map_comp _ _ := by ext e; simp

@[simp] theorem etaModelFunctor_obj (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    etaModelFunctor.obj M = etaModel M := rfl
@[simp] theorem etaModelFunctor_map {M M' : PartialEpistemicModel.{u, v, w₂} A ApE} (g : M ⟶ M') :
    etaModelFunctor.map g = etaModelMap g := rfl

/-- Action of $\kappa$ on morphisms of chromatic hypergraph models with `Ap := fun _ => Empty`. -/
def kappaModelMap
    {M M' : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE} (f : M ⟶ M') :
    kappaModel M ⟶ kappaModel M' := kappaModelMapOfIsEmpty f

@[simp, grind =] theorem kappaModelMap_toFun
    {M M' : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE} (f : M ⟶ M') :
    (kappaModelMap f).toFun = f.mapEdge := by rw [kappaModelMap.eq_def]; simp

/-- The functor $\kappa$ from chromatic hypergraph models with `Ap := fun _ => Empty`. -/
@[expose, reducible] def kappaModelFunctor :
    ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE ⥤
      PartialEpistemicModel.{u, v, w₂} A ApE where
  obj := kappaModel; map := kappaModelMap
  map_id _ := by ext w; simp
  map_comp _ _ := by ext w; simp

@[simp] theorem kappaModelFunctor_obj
    (M : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE) :
    kappaModelFunctor.obj M = kappaModel M := rfl
@[simp] theorem kappaModelFunctor_map
    {M M' : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE} (f : M ⟶ M') :
    kappaModelFunctor.map f = kappaModelMap f := rfl

/-- Natural isomorphism $\kappa(\eta(\mathcal{M})) \cong \mathcal{M}$ (`Ap := fun _ => Empty`). -/
noncomputable def kappaEtaModelIso (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    kappaModelFunctor.obj (etaModelFunctor.obj M) ≅ M := kappaEtaModelIsoOfIsEmpty M

@[simp, grind =] theorem kappaEtaModelIso_hom_toFun (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (kappaEtaModelIso M).hom.toFun = _root_.id := by rw [kappaEtaModelIso.eq_def]; simp
@[simp, grind =] theorem kappaEtaModelIso_inv_toFun (M : PartialEpistemicModel.{u, v, w₂} A ApE) :
    (kappaEtaModelIso M).inv.toFun = _root_.id := by rw [kappaEtaModelIso.eq_def]; simp

/-- Natural isomorphism $\eta(\kappa(M)) \cong M$ (`Ap := fun _ => Empty`). -/
noncomputable def etaKappaModelIso
    (M : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE) :
    etaModelFunctor.obj (kappaModelFunctor.obj M) ≅ M := etaKappaModelIsoOfIsEmpty M

@[simp, grind =] theorem etaKappaModelIso_hom_mapEdge
    (M : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE) :
    (etaKappaModelIso M).hom.mapEdge = _root_.id := by rw [etaKappaModelIso.eq_def]; simp
@[simp, grind =] theorem etaKappaModelIso_inv_mapEdge
    (M : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE) :
    (etaKappaModelIso M).inv.mapEdge = _root_.id := by rw [etaKappaModelIso.eq_def]; simp

/-- Equivalence between partial epistemic models and chromatic hypergraph models with
`Ap := fun _ => Empty` (Corollary 26). -/
noncomputable def partialEpistemicModelEquivalence :
    PartialEpistemicModel.{u, v, w₂} A ApE ≌
      ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE where
  functor := etaModelFunctor; inverse := kappaModelFunctor
  unitIso := NatIso.ofComponents (fun M => (kappaEtaModelIso M).symm) (fun _ => by ext w; simp)
  counitIso := NatIso.ofComponents etaKappaModelIso (fun _ => by ext e; simp)
  functor_unitIso_comp _ := by ext e; simp

end ModelEquivalence

/-! ### Equivalence vs. Strict Isomorphism Disproofs (`arxiv.tex:391, 871, 890`) -/

section StrictIsomorphismDisproofs

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Two-edge chromatic hypergraph with identity projection on `ULift.{v} Bool`. -/
def flipTrueFalseLeft (A : Type u) [Nonempty A] : ChromaticHypergraph.{u, v} A where
  Edge := ULift.{v} Bool; View _ := ULift.{v} Bool; proj _ e := some e
  proj_surj _ v := ⟨v, rfl⟩; exists_proj_isSome _ := let ⟨a⟩ := ‹Nonempty A›; ⟨a, rfl⟩

/-- Two-edge chromatic hypergraph negating the Boolean projection on `ULift.{v} Bool`. -/
def flipTrueFalseRight (A : Type u) [Nonempty A] : ChromaticHypergraph.{u, v} A where
  Edge := ULift.{v} Bool; View _ := ULift.{v} Bool; proj _ e := some ⟨!e.down⟩
  proj_surj _ v := ⟨⟨!v.down⟩, by simp⟩
  exists_proj_isSome _ := let ⟨a⟩ := ‹Nonempty A›; ⟨a, rfl⟩

theorem flipTrueFalseLeft_ne_right (A : Type u) [Nonempty A] :
    flipTrueFalseLeft.{u, v} A ≠ flipTrueFalseRight.{u, v} A := by
  intro h; obtain ⟨a⟩ := ‹Nonempty A›
  have hproj : (flipTrueFalseLeft.{u, v} A).proj ≍ (flipTrueFalseRight.{u, v} A).proj := by rw [h]
  have hval := congrFun (congrFun (eq_of_heq hproj) a) ⟨true⟩
  change (some ⟨true⟩ : Option (ULift.{v} Bool)) = some ⟨false⟩ at hval
  cases congrArg ULift.down (Option.some.inj hval)

theorem kappaObj_flipTrueFalseLeft_eq_right (A : Type u) [Nonempty A] :
    kappaObj (flipTrueFalseLeft.{u, v} A) = kappaObj (flipTrueFalseRight.{u, v} A) := by
  have hrel : (kappaObj (flipTrueFalseLeft.{u, v} A)).setRel =
      (kappaObj (flipTrueFalseRight.{u, v} A)).setRel := by
    funext a; ext ⟨e, e'⟩; constructor
    · rintro ⟨v, he, he'⟩
      dsimp only at he he'
      obtain rfl := Option.some.inj (he.trans he'.symm)
      exact ⟨⟨!e.down⟩, rfl, rfl⟩
    · rintro ⟨v, he, he'⟩
      dsimp only at he he'
      have hbang := congrArg ULift.down (Option.some.inj (he.trans he'.symm))
      have hee' : e = e' := by
        rcases e with ⟨_ | _⟩ <;> rcases e' with ⟨_ | _⟩ <;> first | rfl | cases hbang
      subst hee'; exact ⟨e, rfl, rfl⟩
  dsimp [kappaObj, flipTrueFalseLeft, flipTrueFalseRight]; congr

/-- `kappaObj` is not injective on objects whenever `A` is nonempty (`arxiv.tex:871`). -/
theorem kappaObj_non_injective [Nonempty A] : ¬ Function.Injective (kappaObj.{u, v} (A := A)) :=
  fun hinj => flipTrueFalseLeft_ne_right A (hinj (kappaObj_flipTrueFalseLeft_eq_right A))

/-- Whenever `A` is nonempty, `etaObj (kappaObj H) = H` fails for some `H`. -/
theorem exists_etaObj_kappaObj_ne [Nonempty A] :
    ∃ H : ChromaticHypergraph.{u, v} A, etaObj (kappaObj H) ≠ H := by
  by_contra hAll; push Not at hAll
  exact flipTrueFalseLeft_ne_right A ((hAll _).symm.trans
    ((congrArg etaObj (kappaObj_flipTrueFalseLeft_eq_right A)).trans (hAll _)))

/-- Whenever `A` is nonempty, `kappaFunctor ⋙ etaFunctor ≠ 𝟭 _` (`arxiv.tex:391, 871`). -/
theorem kappaFunctor_comp_etaFunctor_ne_id [Nonempty A] :
    (kappaFunctor.{u, v} (A := A)) ⋙ (etaFunctor.{u, v} (A := A)) ≠
      𝟭 (ChromaticHypergraph.{u, v} A) := by
  intro hId; rcases exists_etaObj_kappaObj_ne (A := A) with ⟨H, hne⟩
  exact hne (congrArg (fun F : ChromaticHypergraph.{u, v} A ⥤ _ => F.obj H) hId)

/-- Chromatic hypergraph model on `flipTrueFalseLeft` with empty valuations. -/
def flipTrueFalseLeftModel (A : Type u) [Nonempty A] (Ap : A → Type w₁) (ApE : Type w₂) :
    ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE where
  Edge := ULift.{v} Bool; View _ := ULift.{v} Bool; proj _ e := some e
  proj_surj _ v := ⟨v, rfl⟩; exists_proj_isSome _ := let ⟨a⟩ := ‹Nonempty A›; ⟨a, rfl⟩
  valAgent _ _ := ∅; valWorld _ := ∅

/-- Chromatic hypergraph model on `flipTrueFalseRight` with empty valuations. -/
def flipTrueFalseRightModel (A : Type u) [Nonempty A] (Ap : A → Type w₁) (ApE : Type w₂) :
    ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE where
  Edge := ULift.{v} Bool; View _ := ULift.{v} Bool; proj _ e := some ⟨!e.down⟩
  proj_surj _ v := ⟨⟨!v.down⟩, by simp⟩
  exists_proj_isSome _ := let ⟨a⟩ := ‹Nonempty A›; ⟨a, rfl⟩
  valAgent _ _ := ∅; valWorld _ := ∅

theorem flipTrueFalseLeftModel_ne_right (A : Type u) [Nonempty A] (Ap : A → Type w₁)
    (ApE : Type w₂) :
    flipTrueFalseLeftModel.{u, v, w₁, w₂} A Ap ApE ≠
      flipTrueFalseRightModel.{u, v, w₁, w₂} A Ap ApE := by
  intro h; obtain ⟨a⟩ := ‹Nonempty A›
  have hproj : (flipTrueFalseLeftModel.{u, v, w₁, w₂} A Ap ApE).proj ≍
      (flipTrueFalseRightModel.{u, v, w₁, w₂} A Ap ApE).proj := by rw [h]
  have hval := congrFun (congrFun (eq_of_heq hproj) a) ⟨true⟩
  change (some ⟨true⟩ : Option (ULift.{v} Bool)) = some ⟨false⟩ at hval
  cases congrArg ULift.down (Option.some.inj hval)

theorem kappaModel_flipTrueFalseLeftModel_eq_right (A : Type u) [Nonempty A] (Ap : A → Type w₁)
    (ApE : Type w₂) :
    kappaModel (flipTrueFalseLeftModel.{u, v, w₁, w₂} A Ap ApE) =
      kappaModel (flipTrueFalseRightModel.{u, v, w₁, w₂} A Ap ApE) := by
  have hL : (flipTrueFalseLeftModel.{u, v, w₁, w₂} A Ap ApE).toChromaticHypergraph =
      flipTrueFalseLeft.{u, v} A := by rw [flipTrueFalseLeftModel.eq_def, flipTrueFalseLeft.eq_def]
  have hR : (flipTrueFalseRightModel.{u, v, w₁, w₂} A Ap ApE).toChromaticHypergraph =
      flipTrueFalseRight.{u, v} A := by
    rw [flipTrueFalseRightModel.eq_def, flipTrueFalseRight.eq_def]
  have hFrame :
      kappaObj (flipTrueFalseLeftModel.{u, v, w₁, w₂} A Ap ApE).toChromaticHypergraph =
        kappaObj (flipTrueFalseRightModel.{u, v, w₁, w₂} A Ap ApE).toChromaticHypergraph := by
    rw [hL, hR]; exact kappaObj_flipTrueFalseLeft_eq_right A
  dsimp [kappaModel, flipTrueFalseLeftModel, flipTrueFalseRightModel]; congr 1

/-- `kappaModel` is not injective on objects whenever `A` is nonempty, for any `Ap` and `ApE`. -/
theorem kappaModel_non_injective [Nonempty A] :
    ¬ Function.Injective (kappaModel.{u, v, w₁, w₂} (A := A) (Ap := Ap) (ApE := ApE)) :=
  fun hinj => flipTrueFalseLeftModel_ne_right A Ap ApE
    (hinj (kappaModel_flipTrueFalseLeftModel_eq_right A Ap ApE))

/-- `kappaModel` is not injective on objects for `Ap := fun _ => Empty` (`arxiv.tex:890`). -/
theorem kappaModel_non_injective_of_isEmpty [Nonempty A] :
    ¬ Function.Injective
      (kappaModel.{u, v, 0, w₂} (A := A) (Ap := fun _ => Empty) (ApE := ApE)) :=
  kappaModel_non_injective (A := A) (Ap := fun _ => Empty) (ApE := ApE)

/-- Whenever `A` is nonempty, `etaModel (kappaModel M) = M` fails for some `M` (any `Ap`, `ApE`). -/
theorem exists_etaModel_kappaModel_ne_general [Nonempty A] :
    ∃ M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE,
      etaModel (Ap := Ap) (kappaModel M) ≠ M := by
  by_contra hAll; push Not at hAll
  exact flipTrueFalseLeftModel_ne_right A Ap ApE ((hAll _).symm.trans
    ((congrArg (etaModel (Ap := Ap)) (kappaModel_flipTrueFalseLeftModel_eq_right A Ap ApE)).trans
      (hAll _)))

/-- Whenever `A` is nonempty, `etaModel (kappaModel M) = M` fails for some model with
`Ap := fun _ => Empty`. -/
theorem exists_etaModel_kappaModel_ne [Nonempty A] :
    ∃ M : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE,
      etaModel (kappaModel M) ≠ M :=
  exists_etaModel_kappaModel_ne_general (A := A) (Ap := fun _ => Empty) (ApE := ApE)

/-- Whenever `A` is nonempty and `[∀ a : A, IsEmpty (Ap a)]`,
`kappaModelFunctorOfIsEmpty ⋙ etaModelFunctorOfIsEmpty ≠ 𝟭 _`. -/
theorem kappaModelFunctorOfIsEmpty_comp_etaModelFunctorOfIsEmpty_ne_id [Nonempty A]
    [∀ a : A, IsEmpty (Ap a)] :
    (kappaModelFunctorOfIsEmpty.{u, v, w₁, w₂} (A := A) (Ap := Ap) (ApE := ApE)) ⋙
        (etaModelFunctorOfIsEmpty.{u, v, w₁, w₂} (A := A) (Ap := Ap) (ApE := ApE)) ≠
      𝟭 (ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) := by
  intro hId
  rcases exists_etaModel_kappaModel_ne_general (A := A) (Ap := Ap) (ApE := ApE) with ⟨M, hne⟩
  exact hne (congrArg (fun F : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE ⥤ _ => F.obj M)
    hId)

/-- Whenever `A` is nonempty, `kappaModelFunctor ⋙ etaModelFunctor ≠ 𝟭 _` (`arxiv.tex:890`). -/
theorem kappaModelFunctor_comp_etaModelFunctor_ne_id [Nonempty A] :
    (kappaModelFunctor.{u, v, w₂} (A := A) (ApE := ApE)) ⋙
        (etaModelFunctor.{u, v, w₂} (A := A) (ApE := ApE)) ≠
      𝟭 (ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE) := by
  intro hId
  rcases exists_etaModel_kappaModel_ne (A := A) (ApE := ApE) with ⟨M, hne⟩
  exact hne (congrArg (fun F : ChromaticHypergraphModel.{u, v, 0, w₂} A (fun _ => Empty) ApE ⥤ _ =>
    F.obj M) hId)

/-- Necessity of empty agent atomic propositions in Corollary 26: if some `Ap a₀` is nonempty,
then there is a single-edge model `M` with `etaModel (kappaModel M)` not isomorphic to `M`. -/
theorem kappaModel_collapses_nonempty_ap (hAp : ∃ a : A, Nonempty (Ap a)) :
    ∃ M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE,
      ¬ Nonempty (etaModel (Ap := Ap) (kappaModel M) ≅ M) := by
  rcases hAp with ⟨a₀, ⟨p₀⟩⟩
  let M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE :=
    { Edge := PUnit.{v + 1}, View _ := PUnit.{v + 1}, proj _ _ := some PUnit.unit
      proj_surj _ _ := ⟨PUnit.unit, rfl⟩, exists_proj_isSome _ := ⟨a₀, rfl⟩
      valAgent _ _ := Set.univ, valWorld _ := ∅ }
  refine ⟨M, fun ⟨e⟩ => ?_⟩
  have hmem : e.inv.mapView a₀ PUnit.unit ∈
      (etaModel (Ap := Ap) (kappaModel M)).valAgent a₀ p₀ :=
    e.inv.map_valAgent a₀ p₀ (Set.mem_univ (PUnit.unit : PUnit.{v + 1}))
  rw [etaModel_valAgent] at hmem; exact hmem

end StrictIsomorphismDisproofs

end Papers.arxiv_2308_00477
