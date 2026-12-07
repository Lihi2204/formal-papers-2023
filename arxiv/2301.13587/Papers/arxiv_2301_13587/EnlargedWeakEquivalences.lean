module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13587.StiffPreservingEquiv

/-!
# Enlarging Weak Equivalences Beyond ×-Homotopy Equivalences (`\mathcal{W}_{new}`)

Formalizes Lemma 4.4(3)–(4) and Theorem 4.5 of Goyal and Santhanam,
*Cofibration category structures on the category of graphs* (`arXiv:2301.13587v2`).

## Main Results

- `FinSymGraph.exists_mem_stiffPreservingEquivProperty_not_isXHomotopyEquiv` (Lemma 4.4(3)):
  there exists a morphism in `\mathcal{W}` that is not a `×`-homotopy equivalence.
- `FinSymGraph.mem_stiffPreservingEquivProperty_of_comp` (Lemma 4.4(4)):
  if `g` and `f ≫ g` lie in `\mathcal{W}`, then `f` lies in `\mathcal{W}`.
- `FinSymGraph.enlargedWeakEquivalences` (`\mathcal{W}_{new}`),
  `FinSymGraph.enlargedWeakEquivalences_hasTwoOutOfSix`, and
  `FinSymGraph.exists_mem_enlargedWeakEquivalences_non_iso_stiffSubgraphs` (Theorem 4.5):
  the smallest 2-out-of-6 class containing `\mathcal{W}` identifies graphs with non-isomorphic
  stiff subgraphs.
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory

namespace FinSymGraph

/-! ### Lemma 4.4(3)–(4): Non-×-Homotopy Examples and Right-Cancellation in `\mathcal{W}` -/

/-- Inclusion `f : K_1^\circ \sqcup K_1^\circ ⟶ lem43LoopStarGraph` sending `0 ↦ 1` and `1 ↦ 2`. -/
@[expose] def lem43CoreToStar : lem43LoopStarCore ⟶ lem43LoopStarGraph where
  toFun := ![(1 : Fin 4), 2]
  map_rel' {i j} h := by
    change i = j at h
    subst h
    fin_cases i <;> decide

/-- **Lemma 4.4(3) (`arXiv:2301.13587v2`, `main.tex:535`)**:
There exists a morphism in `\mathcal{W}` that is not a `×`-homotopy equivalence. -/
theorem exists_mem_stiffPreservingEquivProperty_not_isXHomotopyEquiv :
    ∃ (A B : FinSymGraph) (f : A ⟶ B),
      stiffPreservingEquivProperty f ∧ ¬ IsXHomotopyEquiv f := by
  have hfold1 : lem43LoopStarGraph.FoldsTo (1 : Fin 4) (0 : Fin 4) :=
    ⟨by decide, fun z hz ↦ by
      change finEdgeAdj lem43LoopStarEdges 1 z at hz
      change finEdgeAdj lem43LoopStarEdges 0 z
      revert z hz; decide⟩
  let B₁ := lem43LoopStarGraph.deleteVertex (1 : Fin 4)
  let v2' : B₁.V := ⟨(2 : Fin 4), by decide⟩
  let v0' : B₁.V := ⟨(0 : Fin 4), by decide⟩
  have hfold2 : B₁.FoldsTo v2' v0' := by
    refine ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), fun z hz ↦ ?_⟩
    change B₁.Adj v2' z at hz
    change B₁.Adj v0' z
    rw [deleteVertex_adj] at hz ⊢
    rcases z with ⟨(z : Fin 4), hz1⟩
    dsimp only [v2', v0'] at hz ⊢
    change finEdgeAdj lem43LoopStarEdges 2 z at hz
    change finEdgeAdj lem43LoopStarEdges 0 z
    revert z hz; decide
  let fCore : Fin 4 → Fin 2 := ![0, 0, 0, 1]
  let incCore : Fin 2 → Fin 4 := ![0, 3]
  have eEnd : B₁.deleteVertex v2' ≅ lem43LoopStarCore := digraphIsoToIso
    { toFun := fun x ↦ fCore x.1.1
      invFun := fun i ↦ ⟨⟨incCore i, by revert i; decide⟩, by
        intro heq
        have hval : incCore i = (2 : Fin 4) := congrArg Subtype.val heq
        clear heq
        revert i hval; decide⟩
      left_inv := fun ⟨⟨(x : Fin 4), hx1⟩, hx2⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hx2' : x ≠ 2 := fun h ↦ hx2 (Subtype.ext h)
        clear hx2
        fin_cases x <;> simp_all [incCore, fCore]
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change (fCore u.1.1 = fCore v.1.1) ↔ (B₁.deleteVertex v2').Adj u v
        rw [deleteVertex_adj, deleteVertex_adj]
        rcases u with ⟨⟨(u : Fin 4), hu1⟩, hu2⟩; rcases v with ⟨⟨(v : Fin 4), hv1⟩, hv2⟩
        dsimp only
        have hu1' : u ≠ 1 := hu1
        have hv1' : v ≠ 1 := hv1
        have hu2' : u ≠ 2 := fun h ↦ hu2 (Subtype.ext h)
        have hv2' : v ≠ 2 := fun h ↦ hv2 (Subtype.ext h)
        clear hu1 hv1 hu2 hv2
        change (fCore u = fCore v) ↔ finEdgeAdj lem43LoopStarEdges u v
        fin_cases u <;> fin_cases v <;> first | contradiction | decide }
  have hB₁_folds : FoldsDownTo B₁ lem43LoopStarCore :=
    .step hfold2 (.iso eEnd)
  let S₀ : Set (Fin 4) := {x : Fin 4 | x = 0 ∨ x = 3}
  have eCore : lem43LoopStarGraph.induce S₀ ≅ lem43LoopStarCore := digraphIsoToIso
    { toFun := fun x ↦ fCore x.1
      invFun := fun i ↦ ⟨incCore i, by revert i; decide⟩
      left_inv := fun ⟨(x : Fin 4), hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨(u : Fin 4), hu⟩; rcases v with ⟨(v : Fin 4), hv⟩
        change (fCore u = fCore v) ↔ (lem43LoopStarGraph.induce S₀).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj lem43LoopStarGraph S₀]
        dsimp only
        have hu' : u = 0 ∨ u = 3 := hu
        have hv' : v = 0 ∨ v = 3 := hv
        clear hu hv
        change (fCore u = fCore v) ↔ finEdgeAdj lem43LoopStarEdges u v
        revert u hu' v hv'; decide }
  have hS₀ : lem43LoopStarGraph.IsStiffSubgraph S₀ :=
    ⟨(isStiff_iff_of_iso eCore).mpr isStiff_lem43LoopStarCore,
     .step (by decide) hfold1 (.step (by
       intro h
       rcases h with h | h <;> exact absurd h (by decide)) hfold2 (.univ _ _ (by
       ext ⟨⟨(x : Fin 4), hx1⟩, hx2⟩
       have hx2' : x ≠ 2 := fun h ↦ hx2 (Subtype.ext h)
       change (x = 0 ∨ x = 3) ↔ True
       clear hx2
       fin_cases x <;> simp_all)))⟩
  let S_img : Set (Fin 4) := {x : Fin 4 | x = 1 ∨ x = 2}
  let fT : Fin 4 → Fin 2 := ![0, 0, 1, 0]
  let incT : Fin 2 → Fin 4 := ![1, 2]
  have eImgCore : lem43LoopStarGraph.induce S_img ≅ lem43LoopStarCore := digraphIsoToIso
    { toFun := fun x ↦ fT x.1
      invFun := fun i ↦ ⟨incT i, by revert i; decide⟩
      left_inv := fun ⟨(x : Fin 4), hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨(u : Fin 4), hu⟩; rcases v with ⟨(v : Fin 4), hv⟩
        change (fT u = fT v) ↔ (lem43LoopStarGraph.induce S_img).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj lem43LoopStarGraph S_img]
        dsimp only
        have hu' : u = 1 ∨ u = 2 := hu
        have hv' : v = 1 ∨ v = 2 := hv
        clear hu hv
        change (fT u = fT v) ↔ finEdgeAdj lem43LoopStarEdges u v
        revert u hu' v hv'; decide }
  refine ⟨lem43LoopStarCore, lem43LoopStarGraph, lem43CoreToStar, ?_, ?_⟩
  · refine stiffPreservingEquivProperty_of_stiff_domain lem43CoreToStar isStiff_lem43LoopStarCore
      (by decide)
      (fun i j h ↦ by
        change finEdgeAdj lem43LoopStarEdges (lem43CoreToStar i) (lem43CoreToStar j) at h
        change i = j
        revert i j h; decide)
      hS₀ (S_img := S_img) ?_ ⟨eImgCore ≪≫ eCore.symm⟩
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, S_img]
    fin_cases x <;> decide
  · intro hf
    let fold1 := lem43LoopStarGraph.foldHom (1 : Fin 4) (0 : Fin 4) hfold1
    let fold2 := B₁.foldHom v2' v0' hfold2
    have hcomp : IsXHomotopyEquiv (lem43CoreToStar ≫ fold1 ≫ fold2 ≫ eEnd.hom) :=
      hf.comp ((isXHomotopyEquiv_foldHom lem43LoopStarGraph (1 : Fin 4) (0 : Fin 4) hfold1).comp
        ((isXHomotopyEquiv_foldHom B₁ v2' v0' hfold2).comp (isXHomotopyEquiv_of_isIso eEnd.hom)))
    have hiso : IsIso (lem43CoreToStar ≫ fold1 ≫ fold2 ≫ eEnd.hom) :=
      isIso_of_isXHomotopyEquiv_of_isStiff isStiff_lem43LoopStarCore isStiff_lem43LoopStarCore hcomp
    have hfold1_0 : fold1 (lem43CoreToStar (0 : Fin 2)) = v0' :=
      Subtype.ext (foldHom_apply_self lem43LoopStarGraph (1 : Fin 4) (0 : Fin 4) hfold1)
    have hfold1_1 : fold1 (lem43CoreToStar (1 : Fin 2)) = v2' :=
      Subtype.ext
        (foldHom_apply_of_ne lem43LoopStarGraph (1 : Fin 4) (0 : Fin 4) hfold1 (by decide))
    have hfold2_eq : fold2 v0' = fold2 v2' := by
      apply Subtype.ext
      have hne02 : v0' ≠ v2' := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      rw [foldHom_apply_of_ne B₁ v2' v0' hfold2 hne02, foldHom_apply_self B₁ v2' v0' hfold2]
    have heq01 : (lem43CoreToStar ≫ fold1 ≫ fold2 ≫ eEnd.hom) (0 : Fin 2) =
        (lem43CoreToStar ≫ fold1 ≫ fold2 ≫ eEnd.hom) (1 : Fin 2) := by
      simp only [comp_apply, hfold1_0, hfold1_1, hfold2_eq]
    have h01 : (0 : Fin 2) = (1 : Fin 2) :=
      (isoToDigraphIso (asIso (lem43CoreToStar ≫ fold1 ≫ fold2 ≫ eEnd.hom))).injective heq01
    exact absurd h01 (by decide)

/-- **Lemma 4.4(4) (`arXiv:2301.13587v2`, `main.tex:536`)**:
If `g` and `f ≫ g` belong to `\mathcal{W}`, then `f` belongs to `\mathcal{W}`. -/
theorem mem_stiffPreservingEquivProperty_of_comp {A B C : FinSymGraph} {f : A ⟶ B} {g : B ⟶ C}
    (hg : stiffPreservingEquivProperty g) (hgf : stiffPreservingEquivProperty (f ≫ g)) :
    stiffPreservingEquivProperty f := by
  classical
  intro S_A _ S_B _ hSA hSB T _ _ hT
  obtain ⟨S_C, _, hSC⟩ := exists_isStiffSubgraph C
  obtain ⟨hiso_gf, _⟩ := hgf S_A S_C hSA hSC T hT
  have : IsIso (restrictToImage (f ≫ g) T) := hiso_gf
  have himg_eq : (f ≫ g) '' T = g '' (f '' T) := (Set.image_image g f T).symm
  let eCast : C.induce ((f ≫ g) '' T) ≅ C.induce (g '' (f '' T)) := digraphIsoToIso
    { toFun := fun z ↦ ⟨z.1, himg_eq ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, himg_eq.symm ▸ z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {u v} ↦
        (induce_adj C (g '' (f '' T)) _ _).trans (induce_adj C ((f ≫ g) '' T) u v).symm }
  have hcomp_eq : restrictToImage (f ≫ g) T ≫ eCast.hom =
      restrictToImage f T ≫ restrictToImage g (f '' T) := by
    ext x
    rfl
  have : IsIso (restrictToImage (f ≫ g) T ≫ eCast.hom) := IsIso.comp_isIso
  have hiso_f : IsIso (restrictToImage f T) := by
    refine isIso_restrictToImage_of_inj_refl f T ?_ ?_
    · intro x hx y hy hxy
      have h1 : (restrictToImage (f ≫ g) T ≫ eCast.hom) ⟨x, hx⟩ =
          (restrictToImage (f ≫ g) T ≫ eCast.hom) ⟨y, hy⟩ := by
        rw [hcomp_eq]
        change restrictToImage g (f '' T) (restrictToImage f T ⟨x, hx⟩) =
          restrictToImage g (f '' T) (restrictToImage f T ⟨y, hy⟩)
        have : restrictToImage f T ⟨x, hx⟩ = restrictToImage f T ⟨y, hy⟩ := Subtype.ext hxy
        rw [this]
      have h2 := (isoToDigraphIso (asIso (restrictToImage (f ≫ g) T ≫ eCast.hom))).injective h1
      exact congrArg Subtype.val h2
    · intro x hx y hy hadj
      have hadjC : (C.induce (g '' (f '' T))).Adj
          ((restrictToImage (f ≫ g) T ≫ eCast.hom) ⟨x, hx⟩)
          ((restrictToImage (f ≫ g) T ≫ eCast.hom) ⟨y, hy⟩) := by
        rw [hcomp_eq]
        exact map_adj (restrictToImage g (f '' T)) ((induce_adj _ _ _ _).mpr hadj)
      have hadjA :=
        (isoToDigraphIso (asIso (restrictToImage (f ≫ g) T ≫ eCast.hom))).map_rel_iff.mp hadjC
      exact (induce_adj _ _ _ _).mp hadjA
  have : IsIso (restrictToImage f T) := hiso_f
  obtain ⟨eT⟩ := hT
  obtain ⟨hiso_gfSA, ⟨egfSA⟩⟩ := hgf S_A S_C hSA hSC S_A ⟨Iso.refl _⟩
  obtain ⟨hiso_gSB, ⟨egSB⟩⟩ := hg S_B S_C hSB hSC S_B ⟨Iso.refl _⟩
  have : IsIso (restrictToImage (f ≫ g) S_A) := hiso_gfSA
  have : IsIso (restrictToImage g S_B) := hiso_gSB
  exact ⟨hiso_f,
    ⟨(asIso (restrictToImage f T)).symm ≪≫ eT ≪≫
      asIso (restrictToImage (f ≫ g) S_A) ≪≫ egfSA ≪≫
      egSB.symm ≪≫ (asIso (restrictToImage g S_B)).symm⟩⟩

/-! ### Theorem 4.5: Smallest 2-out-of-6 Enlargement `\mathcal{W}_{new}` -/

/-- **Theorem 4.5 (`arXiv:2301.13587v2`, `main.tex:594–596`)**:
The smallest morphism class `\mathcal{W}_{new}` in `FinSymGraph` containing `\mathcal{W}` and
satisfying the 2-out-of-6 property. -/
@[expose] def enlargedWeakEquivalences : MorphismProperty FinSymGraph :=
  sInf {W : MorphismProperty FinSymGraph |
    stiffPreservingEquivProperty ≤ W ∧ W.HasTwoOutOfSix}

/-- `\mathcal{W} \subseteq \mathcal{W}_{new}`. -/
theorem stiffPreservingEquivProperty_le_enlargedWeakEquivalences :
    stiffPreservingEquivProperty ≤ enlargedWeakEquivalences :=
  le_sInf fun _ h ↦ h.1

/-- `\mathcal{W}_{new}` satisfies the 2-out-of-6 property. -/
theorem enlargedWeakEquivalences_hasTwoOutOfSix :
    enlargedWeakEquivalences.HasTwoOutOfSix :=
  MorphismProperty.HasTwoOutOfSix.sInf fun _ h ↦ h.2

/-- Edge list for graph `D` in Theorem 4.5. -/
abbrev thm44EdgesD : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (3, 3), (4, 4)]

/-- Graph `D` on `{1(0), 2(1), 3(2), 4(3), 5(4)}` in Theorem 4.5 (`arXiv:2301.13587v2`,
Figure 3, `main.tex:600–712`). -/
abbrev thm44GraphD : FinSymGraph :=
  finGraph (finEdgeAdj thm44EdgesD) fun _ _ h ↦ h.symm

/-- Induced subgraph `A = D[{1}]` in Theorem 4.5 (`K_1^\circ`). -/
abbrev thm44GraphA : FinSymGraph :=
  thm44GraphD.induce {x : Fin 5 | x = 0}

/-- Induced subgraph `B = D[{1, 2, 3}]` in Theorem 4.5. -/
abbrev thm44GraphB : FinSymGraph :=
  thm44GraphD.induce {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2}

/-- Induced subgraph `C = D[{1, 2, 3, 4}]` in Theorem 4.5. -/
abbrev thm44GraphC : FinSymGraph :=
  thm44GraphD.induce {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3}

/-- Inclusion `f : A ⟶ B` in Theorem 4.5. -/
@[expose] def thm44F : thm44GraphA ⟶ thm44GraphB where
  toFun x := ⟨x.1, Or.inl x.2⟩
  map_rel' {x y} h :=
    (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} _ _).mpr
      ((induce_adj thm44GraphD {x : Fin 5 | x = 0} x y).mp h)

/-- Inclusion `g : B ⟶ C` in Theorem 4.5. -/
@[expose] def thm44G : thm44GraphB ⟶ thm44GraphC where
  toFun x := ⟨x.1, by rcases x.2 with h | h | h <;> simp [h]⟩
  map_rel' {x y} h :=
    (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3} _ _).mpr
      ((induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} x y).mp h)

/-- Inclusion `h : C ⟶ D` in Theorem 4.5. -/
@[expose] def thm44H : thm44GraphC ⟶ thm44GraphD where
  toFun x := x.1
  map_rel' {x y} h :=
    (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3} x y).mp h

/-- `thm44GraphA` is stiff. -/
theorem thm44GraphA_isStiff : thm44GraphA.IsStiff := by
  intro i j ⟨hne, _⟩
  have hne' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
  rcases i with ⟨(i : Fin 5), hi⟩; rcases j with ⟨(j : Fin 5), hj⟩
  dsimp only [Set.mem_ofPred_eq] at hi hj
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne' | simp_all

/-- `thm44GraphB` is stiff. -/
theorem thm44GraphB_isStiff : thm44GraphB.IsStiff := by
  intro i j ⟨hne, hsub⟩
  have hne' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
  rcases i with ⟨(i : Fin 5), hi⟩; rcases j with ⟨(j : Fin 5), hj⟩
  dsimp only [Set.mem_ofPred_eq] at hi hj
  have hw0 : (0 : Fin 5) ∈ {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} := Or.inl rfl
  have hw1 : (1 : Fin 5) ∈ {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} := Or.inr (Or.inl rfl)
  have hw2 : (2 : Fin 5) ∈ {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} := Or.inr (Or.inr rfl)
  have hex : ∃ w : thm44GraphB.V, thm44GraphB.Adj ⟨i, hi⟩ w ∧ ¬ thm44GraphB.Adj ⟨j, hj⟩ w := by
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hne'
    · refine ⟨⟨(1 : Fin 5), hw1⟩, ?_, ?_⟩
      · rw [induce_adj thm44GraphD]; dsimp only; decide
      · rw [induce_adj thm44GraphD]; dsimp only; decide
    · refine ⟨⟨(0 : Fin 5), hw0⟩, ?_, ?_⟩
      · rw [induce_adj thm44GraphD]; dsimp only; decide
      · rw [induce_adj thm44GraphD]; dsimp only; decide
    · refine ⟨⟨(2 : Fin 5), hw2⟩, ?_, ?_⟩
      · rw [induce_adj thm44GraphD]; dsimp only; decide
      · rw [induce_adj thm44GraphD]; dsimp only; decide
    · exact absurd rfl hne'
    · refine ⟨⟨(0 : Fin 5), hw0⟩, ?_, ?_⟩
      · rw [induce_adj thm44GraphD]; dsimp only; decide
      · rw [induce_adj thm44GraphD]; dsimp only; decide
    · refine ⟨⟨(2 : Fin 5), hw2⟩, ?_, ?_⟩
      · rw [induce_adj thm44GraphD]; dsimp only; decide
      · rw [induce_adj thm44GraphD]; dsimp only; decide
    · refine ⟨⟨(1 : Fin 5), hw1⟩, ?_, ?_⟩
      · rw [induce_adj thm44GraphD]; dsimp only; decide
      · rw [induce_adj thm44GraphD]; dsimp only; decide
    · exact absurd rfl hne'
  obtain ⟨w, hwi, hnwj⟩ := hex
  exact hnwj (@hsub w hwi)

private abbrev thm44Inc4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]
private abbrev thm44Inc3 : Fin 3 → Fin 5 := ![0, 1, 3]
private abbrev thm44Inc2 : Fin 2 → Fin 5 := ![0, 1]

private abbrev thm44C4 : FinSymGraph :=
  finGraph (fun i j ↦ finEdgeAdj thm44EdgesD (thm44Inc4 i) (thm44Inc4 j)) fun _ _ h ↦ h.symm

private abbrev thm44C3 : FinSymGraph :=
  finGraph (fun i j ↦ finEdgeAdj thm44EdgesD (thm44Inc3 i) (thm44Inc3 j)) fun _ _ h ↦ h.symm

private abbrev thm44C2 : FinSymGraph :=
  finGraph (fun i j ↦ finEdgeAdj thm44EdgesD (thm44Inc2 i) (thm44Inc2 j)) fun _ _ h ↦ h.symm

/-- `thm44GraphC` folds down to `thm44GraphA` (`3 → 4 → 1`, `2 → 1`). -/
theorem thm44GraphC_foldsDownTo_A : FoldsDownTo thm44GraphC thm44GraphA := by
  let fC4 : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
  have eC4 : thm44GraphC ≅ thm44C4 := digraphIsoToIso
    { toFun := fun x ↦ fC4 x.1
      invFun := fun i ↦ ⟨thm44Inc4 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        change finEdgeAdj thm44EdgesD (thm44Inc4 (fC4 u)) (thm44Inc4 (fC4 v)) ↔
          (thm44GraphD.induce _).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj]
        change finEdgeAdj thm44EdgesD (thm44Inc4 (fC4 u)) (thm44Inc4 (fC4 v)) ↔
          finEdgeAdj thm44EdgesD u v
        revert u hu v hv; decide }
  have hf1 : thm44C4.FoldsTo (2 : Fin 4) (3 : Fin 4) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj thm44EdgesD (thm44Inc4 2) (thm44Inc4 z) at hz
    change finEdgeAdj thm44EdgesD (thm44Inc4 3) (thm44Inc4 z)
    revert z; decide
  let f43 : Fin 4 → Fin 3 := ![0, 1, 0, 2]
  let g43 : Fin 3 → Fin 4 := ![0, 1, 3]
  have e43 : thm44C4.deleteVertex (2 : Fin 4) ≅ thm44C3 := digraphIsoToIso
    { toFun := fun x ↦ f43 x.1
      invFun := fun i ↦ ⟨g43 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (thm44C4.deleteVertex (2 : Fin 4)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj thm44EdgesD (thm44Inc3 (f43 u)) (thm44Inc3 (f43 v)) ↔
          finEdgeAdj thm44EdgesD (thm44Inc4 u) (thm44Inc4 v)
        revert u hu v hv; decide }
  have hf2 : thm44C3.FoldsTo (2 : Fin 3) (0 : Fin 3) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj thm44EdgesD (thm44Inc3 2) (thm44Inc3 z) at hz
    change finEdgeAdj thm44EdgesD (thm44Inc3 0) (thm44Inc3 z)
    revert z; decide
  let f32 : Fin 3 → Fin 2 := ![0, 1, 0]
  let g32 : Fin 2 → Fin 3 := ![0, 1]
  have e32 : thm44C3.deleteVertex (2 : Fin 3) ≅ thm44C2 := digraphIsoToIso
    { toFun := fun x ↦ f32 x.1
      invFun := fun i ↦ ⟨g32 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (thm44C3.deleteVertex (2 : Fin 3)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj thm44EdgesD (thm44Inc2 (f32 u)) (thm44Inc2 (f32 v)) ↔
          finEdgeAdj thm44EdgesD (thm44Inc3 u) (thm44Inc3 v)
        revert u hu v hv; decide }
  have hf3 : thm44C2.FoldsTo (1 : Fin 2) (0 : Fin 2) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj thm44EdgesD (thm44Inc2 1) (thm44Inc2 z) at hz
    change finEdgeAdj thm44EdgesD (thm44Inc2 0) (thm44Inc2 z)
    revert z; decide
  have eEnd : thm44C2.deleteVertex (1 : Fin 2) ≅ thm44GraphA := digraphIsoToIso
    { toFun := fun x ↦ ⟨thm44Inc2 x.1, by
        rcases x with ⟨x, hx⟩; revert x hx; decide⟩
      invFun := fun _ ↦ ⟨(0 : Fin 2), by decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by revert y hy; decide)
      map_rel_iff' := fun {u v} ↦
        (induce_adj thm44GraphD {x : Fin 5 | x = 0} _ _).trans
          (deleteVertex_adj thm44C2 (1 : Fin 2) u v).symm }
  exact .trans (.iso eC4)
    (.step hf1 (.trans (.iso e43) (.step hf2 (.trans (.iso e32) (.step hf3 (.iso eEnd))))))

private abbrev thm44IncD4 : Fin 4 → Fin 5 := ![0, 1, 3, 4]

private abbrev thm44D4 : FinSymGraph :=
  finGraph (fun i j ↦ finEdgeAdj thm44EdgesD (thm44IncD4 i) (thm44IncD4 j)) fun _ _ h ↦ h.symm

/-- `thm44GraphD` folds down to `thm44GraphB` (`3 → 4 → 1`, leaving `{1, 2, 5} ≅ {1, 2, 3}`). -/
theorem thm44GraphD_foldsDownTo_B : FoldsDownTo thm44GraphD thm44GraphB := by
  have hf1 : thm44GraphD.FoldsTo (2 : Fin 5) (3 : Fin 5) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj thm44EdgesD 2 z at hz
    change finEdgeAdj thm44EdgesD 3 z
    revert z; decide
  let f54 : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]
  let g54 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  have e54 : thm44GraphD.deleteVertex (2 : Fin 5) ≅ thm44D4 := digraphIsoToIso
    { toFun := fun x ↦ f54 x.1
      invFun := fun i ↦ ⟨g54 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (thm44GraphD.deleteVertex (2 : Fin 5)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj thm44EdgesD (thm44IncD4 (f54 u)) (thm44IncD4 (f54 v)) ↔
          finEdgeAdj thm44EdgesD u v
        revert u hu v hv; decide }
  have hf2 : thm44D4.FoldsTo (2 : Fin 4) (0 : Fin 4) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj thm44EdgesD (thm44IncD4 2) (thm44IncD4 z) at hz
    change finEdgeAdj thm44EdgesD (thm44IncD4 0) (thm44IncD4 z)
    revert z; decide
  let f4B : Fin 4 → Fin 5 := ![0, 1, 0, 2]
  let g4B : Fin 5 → Fin 4 := ![0, 1, 3, 0, 0]
  have eEnd : thm44D4.deleteVertex (2 : Fin 4) ≅ thm44GraphB := digraphIsoToIso
    { toFun := fun x ↦ ⟨f4B x.1, by rcases x with ⟨x, hx⟩; revert x hx; decide⟩
      invFun := fun y ↦ ⟨g4B y.1, by rcases y with ⟨y, hy⟩; revert y hy; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by revert y hy; decide)
      map_rel_iff' := fun {u v} ↦ by
        refine (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} _ _).trans
          (Iff.trans ?_ (deleteVertex_adj thm44D4 (2 : Fin 4) u v).symm)
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj thm44EdgesD (f4B u) (f4B v) ↔
          finEdgeAdj thm44EdgesD (thm44IncD4 u) (thm44IncD4 v)
        revert u hu v hv; decide }
  exact .step hf1 (.trans (.iso e54) (.step hf2 (.iso eEnd)))

/-- **Theorem 4.5 (`arXiv:2301.13587v2`, `main.tex:594–596`)**:
The smallest 2-out-of-6 class `\mathcal{W}_{new}` containing `\mathcal{W}` contains a morphism
`thm44F : A ⟶ B` whose domain and codomain have non-isomorphic stiff subgraphs (`|V(A_s)| = 1`
vs. `|V(B_s)| = 3`). -/
theorem exists_mem_enlargedWeakEquivalences_non_iso_stiffSubgraphs :
    ∃ (A B : FinSymGraph) (f : A ⟶ B),
      enlargedWeakEquivalences f ∧
      ∀ (S_A : Set A.V) [Fintype S_A] (S_B : Set B.V) [Fintype S_B],
        A.IsStiffSubgraph S_A → B.IsStiffSubgraph S_B →
        IsEmpty (A.induce S_A ≅ B.induce S_B) := by
  classical
  refine ⟨thm44GraphA, thm44GraphB, thm44F, ?_, ?_⟩
  · have hfg : stiffPreservingEquivProperty (thm44F ≫ thm44G) := by
      let S₀ := (thm44F ≫ thm44G) '' Set.univ
      have eImgA : thm44GraphC.induce S₀ ≅ thm44GraphA := digraphIsoToIso
        { toFun := fun x ↦ ⟨x.1.1, by rcases x with ⟨x, y, _, rfl⟩; exact y.2⟩
          invFun := fun y ↦ ⟨(thm44F ≫ thm44G) y, ⟨y, trivial, rfl⟩⟩
          left_inv := fun x ↦ by rcases x with ⟨x, y, _, rfl⟩; exact Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {u v} ↦
            (induce_adj thm44GraphD {x : Fin 5 | x = 0} _ _).trans
              ((induce_adj thm44GraphD _ u.1 v.1).symm.trans (induce_adj thm44GraphC S₀ u v).symm) }
      have hC_folds : FoldsDownToSubset thm44GraphC S₀ := by
        let fC4 : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
        let eC4 : thm44GraphC ≅ thm44C4 := digraphIsoToIso
          { toFun := fun x ↦ fC4 x.1
            invFun := fun i ↦ ⟨thm44Inc4 i, by revert i; decide⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
            right_inv := fun i ↦ by revert i; decide
            map_rel_iff' := fun {u v} ↦ by
              rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
              change finEdgeAdj thm44EdgesD (thm44Inc4 (fC4 u)) (thm44Inc4 (fC4 v)) ↔
                (thm44GraphD.induce _).Adj ⟨u, hu⟩ ⟨v, hv⟩
              rw [induce_adj]
              change finEdgeAdj thm44EdgesD (thm44Inc4 (fC4 u)) (thm44Inc4 (fC4 v)) ↔
                finEdgeAdj thm44EdgesD u v
              revert u hu v hv; decide }
        have hf1 : thm44C4.FoldsTo (2 : Fin 4) (3 : Fin 4) := by
          refine ⟨by decide, fun z hz ↦ ?_⟩
          change finEdgeAdj thm44EdgesD (thm44Inc4 2) (thm44Inc4 z) at hz
          change finEdgeAdj thm44EdgesD (thm44Inc4 3) (thm44Inc4 z)
          revert z; decide
        let f43 : Fin 4 → Fin 3 := ![0, 1, 0, 2]
        let g43 : Fin 3 → Fin 4 := ![0, 1, 3]
        let e43 : thm44C4.deleteVertex (2 : Fin 4) ≅ thm44C3 := digraphIsoToIso
          { toFun := fun x ↦ f43 x.1
            invFun := fun i ↦ ⟨g43 i, by revert i; decide⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
            right_inv := fun i ↦ by revert i; decide
            map_rel_iff' := fun {u v} ↦ by
              change _ ↔ (thm44C4.deleteVertex (2 : Fin 4)).Adj u v
              rw [deleteVertex_adj]
              rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
              dsimp only
              change finEdgeAdj thm44EdgesD (thm44Inc3 (f43 u)) (thm44Inc3 (f43 v)) ↔
                finEdgeAdj thm44EdgesD (thm44Inc4 u) (thm44Inc4 v)
              revert u hu v hv; decide }
        have hf2 : thm44C3.FoldsTo (2 : Fin 3) (0 : Fin 3) := by
          refine ⟨by decide, fun z hz ↦ ?_⟩
          change finEdgeAdj thm44EdgesD (thm44Inc3 2) (thm44Inc3 z) at hz
          change finEdgeAdj thm44EdgesD (thm44Inc3 0) (thm44Inc3 z)
          revert z; decide
        let f32 : Fin 3 → Fin 2 := ![0, 1, 0]
        let g32 : Fin 2 → Fin 3 := ![0, 1]
        let e32 : thm44C3.deleteVertex (2 : Fin 3) ≅ thm44C2 := digraphIsoToIso
          { toFun := fun x ↦ f32 x.1
            invFun := fun i ↦ ⟨g32 i, by revert i; decide⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
            right_inv := fun i ↦ by revert i; decide
            map_rel_iff' := fun {u v} ↦ by
              change _ ↔ (thm44C3.deleteVertex (2 : Fin 3)).Adj u v
              rw [deleteVertex_adj]
              rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
              dsimp only
              change finEdgeAdj thm44EdgesD (thm44Inc2 (f32 u)) (thm44Inc2 (f32 v)) ↔
                finEdgeAdj thm44EdgesD (thm44Inc3 u) (thm44Inc3 v)
              revert u hu v hv; decide }
        have hf3 : thm44C2.FoldsTo (1 : Fin 2) (0 : Fin 2) := by
          refine ⟨by decide, fun z hz ↦ ?_⟩
          change finEdgeAdj thm44EdgesD (thm44Inc2 1) (thm44Inc2 z) at hz
          change finEdgeAdj thm44EdgesD (thm44Inc2 0) (thm44Inc2 z)
          revert z; decide
        refine FoldsDownToSubset.of_iso eC4 (T := {i : Fin 4 | i = 0}) (fun ⟨x, hx⟩ ↦ ?_) ?_
        · constructor
          · rintro ⟨⟨a, ha⟩, _, hfa⟩
            have hxa : x = a := (congrArg Subtype.val hfa).symm
            subst hxa
            have ha0 : x = 0 := ha
            subst ha0
            rfl
          · intro h0
            have hx0 : x = 0 := by revert x hx h0; decide
            subst hx0
            exact ⟨⟨0, rfl⟩, trivial, Subtype.ext rfl⟩
        refine .step (by decide) hf1 (FoldsDownToSubset.of_iso e43 (T := {i : Fin 3 | i = 0})
          (fun ⟨x, hx⟩ ↦ by change x = 0 ↔ f43 x = 0; revert x hx; decide) ?_)
        refine .step (by decide) hf2 (FoldsDownToSubset.of_iso e32 (T := {i : Fin 2 | i = 0})
          (fun ⟨x, hx⟩ ↦ by change x = 0 ↔ f32 x = 0; revert x hx; decide) ?_)
        refine .step (by decide) hf3 (.univ _ _ ?_)
        ext ⟨x, hx⟩
        change x = 0 ↔ True
        revert x hx; decide
      have hSC : thm44GraphC.IsStiffSubgraph S₀ :=
        ⟨(isStiff_iff_of_iso eImgA).mpr thm44GraphA_isStiff, hC_folds⟩
      exact stiffPreservingEquivProperty_of_stiff_domain (thm44F ≫ thm44G) thm44GraphA_isStiff
        (fun x y h ↦ Subtype.ext (congrArg (fun z : thm44GraphC.V ↦ z.1) h))
        (fun x y h ↦
          (induce_adj thm44GraphD {x : Fin 5 | x = 0} x y).mpr
            ((induce_adj thm44GraphD _ ((thm44F ≫ thm44G).toFun x)
              ((thm44F ≫ thm44G).toFun y)).mp h))
        hSC rfl ⟨Iso.refl _⟩
    have hgh : stiffPreservingEquivProperty (thm44G ≫ thm44H) := by
      let S_img := (thm44G ≫ thm44H) '' Set.univ
      let S_stiff : Set (Fin 5) := {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 4}
      let fD2B : Fin 5 → Fin 5 := ![0, 1, 0, 0, 2]
      let gB2D : Fin 5 → Fin 5 := ![0, 1, 4, 0, 0]
      have eStiffB : thm44GraphD.induce S_stiff ≅ thm44GraphB := digraphIsoToIso
        { toFun := fun x ↦ ⟨fD2B x.1, by rcases x with ⟨x, hx⟩; revert x hx; decide⟩
          invFun := fun y ↦ ⟨gB2D y.1, by rcases y with ⟨y, hy⟩; revert y hy; decide⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by revert y hy; decide)
          map_rel_iff' := fun {u v} ↦ by
            refine (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} _ _).trans
              (Iff.trans ?_ (induce_adj thm44GraphD S_stiff u v).symm)
            rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
            dsimp only
            change finEdgeAdj thm44EdgesD (fD2B u) (fD2B v) ↔ finEdgeAdj thm44EdgesD u v
            revert u hu v hv; decide }
      have eImgB : thm44GraphD.induce S_img ≅ thm44GraphB := digraphIsoToIso
        { toFun := fun x ↦ ⟨x.1, by rcases x with ⟨x, y, _, rfl⟩; exact y.2⟩
          invFun := fun y ↦ ⟨(thm44G ≫ thm44H) y, ⟨y, trivial, rfl⟩⟩
          left_inv := fun x ↦ by rcases x with ⟨x, y, _, rfl⟩; exact Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := fun {u v} ↦
            (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} _ _).trans
              (induce_adj thm44GraphD S_img u v).symm }
      have hD_folds : FoldsDownToSubset thm44GraphD S_stiff := by
        have hf1 : thm44GraphD.FoldsTo (2 : Fin 5) (3 : Fin 5) := by
          refine ⟨by decide, fun z hz ↦ ?_⟩
          change finEdgeAdj thm44EdgesD 2 z at hz
          change finEdgeAdj thm44EdgesD 3 z
          revert z; decide
        let f54 : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]
        let g54 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
        let e54 : thm44GraphD.deleteVertex (2 : Fin 5) ≅ thm44D4 := digraphIsoToIso
          { toFun := fun x ↦ f54 x.1
            invFun := fun i ↦ ⟨g54 i, by revert i; decide⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
            right_inv := fun i ↦ by revert i; decide
            map_rel_iff' := fun {u v} ↦ by
              change _ ↔ (thm44GraphD.deleteVertex (2 : Fin 5)).Adj u v
              rw [deleteVertex_adj]
              rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
              dsimp only
              change finEdgeAdj thm44EdgesD (thm44IncD4 (f54 u)) (thm44IncD4 (f54 v)) ↔
                finEdgeAdj thm44EdgesD u v
              revert u hu v hv; decide }
        have hf2 : thm44D4.FoldsTo (2 : Fin 4) (0 : Fin 4) := by
          refine ⟨by decide, fun z hz ↦ ?_⟩
          change finEdgeAdj thm44EdgesD (thm44IncD4 2) (thm44IncD4 z) at hz
          change finEdgeAdj thm44EdgesD (thm44IncD4 0) (thm44IncD4 z)
          revert z; decide
        let S4 : Set (Fin 4) := {i : Fin 4 | i = 0 ∨ i = 1 ∨ i = 3}
        refine .step (by decide) hf1 (FoldsDownToSubset.of_iso e54 (T := S4)
          (fun ⟨x, hx⟩ ↦ by change x ∈ S_stiff ↔ f54 x ∈ S4; revert x hx; decide) ?_)
        refine .step (by decide) hf2 (.univ _ _ ?_)
        ext ⟨x, hx⟩
        change x ∈ S4 ↔ True
        revert x hx; decide
      have hSD : thm44GraphD.IsStiffSubgraph S_stiff :=
        ⟨(isStiff_iff_of_iso eStiffB).mpr thm44GraphB_isStiff, hD_folds⟩
      exact stiffPreservingEquivProperty_of_stiff_domain (thm44G ≫ thm44H) thm44GraphB_isStiff
        (fun x y h ↦ Subtype.ext h)
        (fun x y h ↦ (induce_adj thm44GraphD {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} x y).mpr h)
        hSD rfl ⟨eImgB ≪≫ eStiffB.symm⟩
    have h26 := (MorphismProperty.hasTwoOutOfSix_iff enlargedWeakEquivalences).mp
      enlargedWeakEquivalences_hasTwoOutOfSix thm44F thm44G thm44H
      (stiffPreservingEquivProperty_le_enlargedWeakEquivalences _ hfg)
      (stiffPreservingEquivProperty_le_enlargedWeakEquivalences _ hgh)
    exact h26.1
  · intro S_A _ S_B _ hSA hSB
    refine ⟨fun e ↦ ?_⟩
    have eUnivA : thm44GraphA ≅ thm44GraphA.induce Set.univ := digraphIsoToIso
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj }
    have eUnivB : thm44GraphB ≅ thm44GraphB.induce Set.univ := digraphIsoToIso
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj }
    obtain ⟨eA⟩ := stiffSubgraph_iso_self (S := Set.univ) (T := S_A)
      ⟨(isStiff_iff_of_iso eUnivA).mp thm44GraphA_isStiff, .univ _ Set.univ rfl⟩ hSA
    obtain ⟨eB⟩ := stiffSubgraph_iso_self (S := S_B) (T := Set.univ)
      hSB ⟨(isStiff_iff_of_iso eUnivB).mp thm44GraphB_isStiff, .univ _ Set.univ rfl⟩
    have hcard := Fintype.card_congr
      (isoToDigraphIso (eUnivA ≪≫ eA ≪≫ e ≪≫ eB ≪≫ eUnivB.symm)).toEquiv
    have hcardA : Fintype.card thm44GraphA.V = 1 := by
      change Fintype.card {x : Fin 5 | x = 0} = 1; decide
    have hcardB : Fintype.card thm44GraphB.V = 3 := by
      change Fintype.card {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2} = 3; decide
    omega

end FinSymGraph

end Papers.arxiv_2301_13587
