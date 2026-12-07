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

public import Papers.arxiv_2301_13587.QuasiCofibrations

/-!
# Stiff-Subgraph-Preserving Weak Equivalences `\mathcal{W}`

Formalizes Definition 4.1, Proposition 4.2, Corollary 4.3, and Lemma 4.4(1)–(2) of Goyal and
Santhanam, *Cofibration category structures on the category of graphs* (`arXiv:2301.13587v2`).

## Main Results

- `FinSymGraph.restrictToImage` and `FinSymGraph.stiffPreservingEquivProperty` (`\mathcal{W}`,
  Definition 4.1, `main.tex:434–436`).
- `FinSymGraph.not_hasTwoOutOfThree_stiffPreservingEquivProperty`,
  `FinSymGraph.not_hasTwoOutOfSix_stiffPreservingEquivProperty`, and
  `FinSymGraph.no_cofibrationCategoryStructure_stiffPreservingEquiv` (Proposition 4.2 &
  Corollary 4.3, `main.tex:441–444, 523–525`): `\mathcal{W}` fails the 2-out-of-3 and
  2-out-of-6 properties.
- `FinSymGraph.stiffPreservingEquivProperty_comp`,
  `FinSymGraph.isIso_mem_stiffPreservingEquivProperty`, and
  `FinSymGraph.unfoldHom_mem_stiffPreservingEquivProperty` (Lemma 4.4(1)–(2),
  `main.tex:529–538`).
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory

namespace FinSymGraph

/-! ### Definition 4.1: Stiff-Subgraph-Preserving Weak Equivalences `\mathcal{W}` -/

/-- Restriction of a graph morphism `f : A ⟶ B` to induced subgraphs `A[T] ⟶ B[f(T)]`. -/
@[expose] def restrictToImage {A B : FinSymGraph} (f : A ⟶ B)
    (T : Set A.V) [Fintype T] [Fintype (f '' T)] :
    A.induce T ⟶ B.induce (f '' T) where
  toFun x := ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  map_rel' h := (induce_adj _ _ _ _).mpr (map_adj f ((induce_adj _ _ _ _).mp h))

/-- **Definition 4.1 (`arXiv:2301.13587v2`, `main.tex:434–436`)**:
The class `\mathcal{W}` of morphisms `f : A ⟶ B` such that for every induced subgraph
`T ⊆ A` isomorphic to a stiff subgraph `A_s`, the restriction `f|_T : A[T] ⟶ B[f(T)]` is an
isomorphism and `B[f(T)]` is isomorphic to a stiff subgraph `B_s`. (Both `T` and `f(T)` are
modeled as induced subgraphs, matching `main.tex:518`, `main.tex:541`, and `main.tex:586`.) -/
@[expose] def stiffPreservingEquivProperty : MorphismProperty FinSymGraph :=
  fun A B f ↦ ∀ (S_A : Set A.V) [Fintype S_A] (S_B : Set B.V) [Fintype S_B],
    A.IsStiffSubgraph S_A → B.IsStiffSubgraph S_B →
    ∀ (T : Set A.V) [Fintype T] [Fintype (f '' T)],
      Nonempty (A.induce T ≅ A.induce S_A) →
      IsIso (restrictToImage f T) ∧ Nonempty (B.induce (f '' T) ≅ B.induce S_B)

theorem isIso_of_bijective_inducedEmbedding {G H : FinSymGraph} (f : G ⟶ H)
    (hbij : Function.Bijective f) (hrefl : ∀ x y : G.V, H.Adj (f x) (f y) → G.Adj x y) :
    IsIso f := by
  let e : G.V ≃ H.V := Equiv.ofBijective f hbij
  have hinv : ∀ u v : H.V, H.Adj u v → G.Adj (e.symm u) (e.symm v) := by
    intro u v hadj
    apply hrefl (e.symm u) (e.symm v)
    have hu : f (e.symm u) = u := e.apply_symm_apply u
    have hv : f (e.symm v) = v := e.apply_symm_apply v
    rw [hu, hv]
    exact hadj
  let g : H ⟶ G := ⟨e.symm, fun {u v} h ↦ hinv u v h⟩
  refine ⟨⟨g, hom_ext fun x ↦ ?_, hom_ext fun y ↦ ?_⟩⟩
  · change e.symm (e x) = x; exact e.symm_apply_apply x
  · change e (e.symm y) = y; exact e.apply_symm_apply y

theorem isIso_restrictToImage_of_inj_refl {A B : FinSymGraph} (f : A ⟶ B)
    (T : Set A.V) [Fintype T] [Fintype (f '' T)]
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y)
    (hrefl : ∀ x ∈ T, ∀ y ∈ T, B.Adj (f x) (f y) → A.Adj x y) :
    IsIso (restrictToImage f T) := by
  refine isIso_of_bijective_inducedEmbedding (restrictToImage f T) ⟨?_, ?_⟩ ?_
  · intro x y h
    exact Subtype.ext (hinj x.1 x.2 y.1 y.2 (congrArg Subtype.val h))
  · rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x y hadj
    exact (induce_adj A T x y).mpr
      (hrefl x.1 x.2 y.1 y.2 ((induce_adj B (f '' T) _ _).mp hadj))

theorem stiffPreservingEquivProperty_of_stiff_domain {A B : FinSymGraph} (f : A ⟶ B)
    (hA : A.IsStiff) (hinj : Function.Injective f)
    (hrefl : ∀ x y : A.V, B.Adj (f x) (f y) → A.Adj x y)
    {S₀ : Set B.V} [Fintype S₀] (hS₀ : B.IsStiffSubgraph S₀)
    {S_img : Set B.V} [Fintype S_img] (himg : S_img = f '' Set.univ)
    (he : Nonempty (B.induce S_img ≅ B.induce S₀)) :
    stiffPreservingEquivProperty f := by
  classical
  intro S_A _ S_B _ hSA hSB T _ _ hT
  have eUnivA : A ≅ A.induce Set.univ := digraphIsoToIso
    { toFun := fun x ↦ ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj }
  obtain ⟨eSA⟩ :=
    stiffSubgraph_iso_self hSA ⟨(isStiff_iff_of_iso eUnivA).mp hA, .univ A Set.univ rfl⟩
  obtain ⟨eT⟩ := hT
  have hcardT : Fintype.card T = Fintype.card A.V := by
    have h1 := Fintype.card_congr (isoToDigraphIso eT).toEquiv
    have h2 := Fintype.card_congr (isoToDigraphIso eSA).toEquiv
    exact h1.trans (h2.trans (Fintype.card_congr (Equiv.Set.univ A.V)))
  have hTunív : ∀ x : A.V, x ∈ T := by
    by_contra! hex
    obtain ⟨x₀, hx₀⟩ := hex
    have hlt : (Finset.univ.filter fun x : A.V ↦ x ∈ T) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ hx₀ ?_⟩
      have : x₀ ∈ Finset.univ.filter fun x : A.V ↦ x ∈ T := by rw [heq]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp this).2
    have hcard_lt : Fintype.card T < Fintype.card A.V := by
      rw [Fintype.card_subtype]
      exact Finset.card_lt_card hlt
    omega
  refine ⟨isIso_restrictToImage_of_inj_refl f T
      (fun x _ y _ h ↦ hinj h) (fun x _ y _ h ↦ hrefl x y h), ?_⟩
  have hTeq : f '' T = S_img := by
    rw [himg]
    ext y
    simp [hTunív]
  have eImg : B.induce (f '' T) ≅ B.induce S_img := digraphIsoToIso
    { toFun := fun y ↦ ⟨y.1, hTeq ▸ y.2⟩
      invFun := fun y ↦ ⟨y.1, hTeq.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {y₁ y₂} ↦
        (induce_adj B S_img _ _).trans (induce_adj B (f '' T) y₁ y₂).symm }
  obtain ⟨e0⟩ := he
  obtain ⟨eB⟩ := stiffSubgraph_iso_self hS₀ hSB
  exact ⟨eImg ≪≫ e0 ≪≫ eB⟩

/-! ### Proposition 4.2 and Corollary 4.3: `\mathcal{W}` Fails 2-out-of-3 and 2-out-of-6 -/

/-- Construct a `FinSymGraph` on `Fin n` from a symmetric relation. -/
abbrev finGraph {n : ℕ} (r : Fin n → Fin n → Prop) (hsymm : ∀ ⦃i j⦄, r i j → r j i) :
    FinSymGraph where
  V := Fin n
  graph := ⟨r⟩
  symm := hsymm

/-- Symmetric adjacency relation generated by an explicit edge list on `Fin n`. -/
abbrev finEdgeAdj {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) : Prop :=
  (i, j) ∈ edges ∨ (j, i) ∈ edges

lemma finEdgeAdj_iff {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    finEdgeAdj edges i j ↔ (i, j) ∈ edges ∨ (j, i) ∈ edges :=
  Iff.rfl

/-- Edge list for `prop42GraphA` in Proposition 4.2. -/
abbrev prop42EdgesA : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (3, 5), (5, 4), (4, 1)]

/-- Graph `A` in Proposition 4.2 (`arXiv:2301.13587`, Figure 1): `C_3` on `{x(0), z(1), y(2)}`
wedged along edge `xz` with `C_5` on `{x(0), 1(3), 2(5), 3(4), z(1)}`. -/
abbrev prop42GraphA : FinSymGraph :=
  finGraph (finEdgeAdj prop42EdgesA) fun _ _ h ↦ h.symm

/-- Edge list for `prop42GraphB` in Proposition 4.2. -/
abbrev prop42EdgesB : List (Fin 11 × Fin 11) :=
  [(7, 0), (1, 7), (0, 5), (0, 2), (0, 3),
   (1, 2), (2, 5), (5, 4), (4, 6), (6, 1),
   (7, 2), (7, 4), (7, 3), (1, 3), (3, 5),
   (0, 8), (8, 10), (10, 9), (9, 3)]

/-- Graph `B = C` in Proposition 4.2 (`arXiv:2301.13587`, Figure 1, without the extraneous chord
`(x, e)` so `B[{a,b,c,d,e,x}] \cong B_s \cong A`). -/
abbrev prop42GraphB : FinSymGraph :=
  finGraph (finEdgeAdj prop42EdgesB) fun _ _ h ↦ h.symm

/-- Graph `A` of Proposition 4.2 is stiff. -/
theorem prop42GraphA_isStiff : prop42GraphA.IsStiff := by
  intro i j ⟨hne, hsub⟩
  have hex : ∃ w : Fin 6, prop42GraphA.Adj i w ∧ ¬ prop42GraphA.Adj j w := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
  obtain ⟨w, hwi, hnwj⟩ := hex
  exact hnwj (@hsub w hwi)

/-- Vertex embedding `Fin 10 → Fin 11` for the 10-vertex fold step of `prop42GraphB`. -/
abbrev prop42Inc10 : Fin 10 → Fin 11 :=
  ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10]

/-- 10-vertex intermediate graph in the folding sequence of `prop42GraphB`. -/
abbrev prop42Graph10 : FinSymGraph :=
  finGraph (fun i j : Fin 10 ↦ finEdgeAdj prop42EdgesB (prop42Inc10 i) (prop42Inc10 j))
    fun _ _ h ↦ h.symm

/-- Vertex embedding `Fin 9 → Fin 11` for the 9-vertex fold step of `prop42GraphB`. -/
abbrev prop42Inc9 : Fin 9 → Fin 11 :=
  ![0, 1, 3, 4, 6, 7, 8, 9, 10]

/-- 9-vertex intermediate graph in the folding sequence of `prop42GraphB`. -/
abbrev prop42Graph9 : FinSymGraph :=
  finGraph (fun i j : Fin 9 ↦ finEdgeAdj prop42EdgesB (prop42Inc9 i) (prop42Inc9 j))
    fun _ _ h ↦ h.symm

/-- Vertex embedding `Fin 8 → Fin 11` for the 8-vertex fold step of `prop42GraphB`. -/
abbrev prop42Inc8 : Fin 8 → Fin 11 :=
  ![0, 1, 3, 6, 7, 8, 9, 10]

/-- 8-vertex intermediate graph in the folding sequence of `prop42GraphB`. -/
abbrev prop42Graph8 : FinSymGraph :=
  finGraph (fun i j : Fin 8 ↦ finEdgeAdj prop42EdgesB (prop42Inc8 i) (prop42Inc8 j))
    fun _ _ h ↦ h.symm

/-- Vertex embedding `Fin 7 → Fin 11` for the 7-vertex fold step of `prop42GraphB`. -/
abbrev prop42Inc7 : Fin 7 → Fin 11 :=
  ![0, 1, 3, 7, 8, 9, 10]

/-- 7-vertex intermediate graph in the folding sequence of `prop42GraphB`. -/
abbrev prop42Graph7 : FinSymGraph :=
  finGraph (fun i j : Fin 7 ↦ finEdgeAdj prop42EdgesB (prop42Inc7 i) (prop42Inc7 j))
    fun _ _ h ↦ h.symm

/-- Vertex embedding `Fin 6 → Fin 11` of `prop42GraphA` into `prop42GraphB`. -/
abbrev prop42Inc6 : Fin 6 → Fin 11 :=
  ![0, 3, 7, 8, 9, 10]

/-- Stiff core vertex subset `{0, 3, 7, 8, 9, 10}` of `prop42GraphB`. -/
abbrev prop42CoreSet : Set (Fin 11) :=
  {x : Fin 11 | x = 0 ∨ x = 3 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10}

/-- `prop42CoreSet` is a stiff subgraph of `prop42GraphB` isomorphic to `prop42GraphA`. -/
theorem prop42CoreSet_isStiffSubgraph :
    ∃ _ : Fintype prop42CoreSet,
      prop42GraphB.IsStiffSubgraph prop42CoreSet ∧
      Nonempty (prop42GraphB.induce prop42CoreSet ≅ prop42GraphA) := by
  have hf1 : prop42GraphB.FoldsTo (2 : Fin 11) (3 : Fin 11) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj prop42EdgesB 2 z at hz
    change finEdgeAdj prop42EdgesB 3 z
    revert z; decide
  let f10 : Fin 11 → Fin 10 := ![0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9]
  let e10 : prop42GraphB.deleteVertex (2 : Fin 11) ≅ prop42Graph10 := digraphIsoToIso
    { toFun := fun x ↦ f10 x.1
      invFun := fun i ↦ ⟨prop42Inc10 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (prop42GraphB.deleteVertex (2 : Fin 11)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj prop42EdgesB (prop42Inc10 (f10 u)) (prop42Inc10 (f10 v)) ↔
          finEdgeAdj prop42EdgesB u v
        revert u hu v hv; decide }
  have hf2 : prop42Graph10.FoldsTo (4 : Fin 10) (6 : Fin 10) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj prop42EdgesB (prop42Inc10 4) (prop42Inc10 z) at hz
    change finEdgeAdj prop42EdgesB (prop42Inc10 6) (prop42Inc10 z)
    revert z; decide
  let f9 : Fin 10 → Fin 9 := ![0, 1, 2, 3, 0, 4, 5, 6, 7, 8]
  let g9 : Fin 9 → Fin 10 := ![0, 1, 2, 3, 5, 6, 7, 8, 9]
  let e9 : prop42Graph10.deleteVertex (4 : Fin 10) ≅ prop42Graph9 := digraphIsoToIso
    { toFun := fun x ↦ f9 x.1
      invFun := fun i ↦ ⟨g9 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (prop42Graph10.deleteVertex (4 : Fin 10)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj prop42EdgesB (prop42Inc9 (f9 u)) (prop42Inc9 (f9 v)) ↔
          finEdgeAdj prop42EdgesB (prop42Inc10 u) (prop42Inc10 v)
        revert u hu v hv; decide }
  have hf3 : prop42Graph9.FoldsTo (3 : Fin 9) (1 : Fin 9) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj prop42EdgesB (prop42Inc9 3) (prop42Inc9 z) at hz
    change finEdgeAdj prop42EdgesB (prop42Inc9 1) (prop42Inc9 z)
    revert z; decide
  let f8 : Fin 9 → Fin 8 := ![0, 1, 2, 0, 3, 4, 5, 6, 7]
  let g8 : Fin 8 → Fin 9 := ![0, 1, 2, 4, 5, 6, 7, 8]
  let e8 : prop42Graph9.deleteVertex (3 : Fin 9) ≅ prop42Graph8 := digraphIsoToIso
    { toFun := fun x ↦ f8 x.1
      invFun := fun i ↦ ⟨g8 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (prop42Graph9.deleteVertex (3 : Fin 9)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj prop42EdgesB (prop42Inc8 (f8 u)) (prop42Inc8 (f8 v)) ↔
          finEdgeAdj prop42EdgesB (prop42Inc9 u) (prop42Inc9 v)
        revert u hu v hv; decide }
  have hf4 : prop42Graph8.FoldsTo (3 : Fin 8) (2 : Fin 8) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj prop42EdgesB (prop42Inc8 3) (prop42Inc8 z) at hz
    change finEdgeAdj prop42EdgesB (prop42Inc8 2) (prop42Inc8 z)
    revert z; decide
  let f7 : Fin 8 → Fin 7 := ![0, 1, 2, 0, 3, 4, 5, 6]
  let g7 : Fin 7 → Fin 8 := ![0, 1, 2, 4, 5, 6, 7]
  let e7 : prop42Graph8.deleteVertex (3 : Fin 8) ≅ prop42Graph7 := digraphIsoToIso
    { toFun := fun x ↦ f7 x.1
      invFun := fun i ↦ ⟨g7 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        change _ ↔ (prop42Graph8.deleteVertex (3 : Fin 8)).Adj u v
        rw [deleteVertex_adj]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only
        change finEdgeAdj prop42EdgesB (prop42Inc7 (f7 u)) (prop42Inc7 (f7 v)) ↔
          finEdgeAdj prop42EdgesB (prop42Inc8 u) (prop42Inc8 v)
        revert u hu v hv; decide }
  have hf5 : prop42Graph7.FoldsTo (1 : Fin 7) (0 : Fin 7) := by
    refine ⟨by decide, fun z hz ↦ ?_⟩
    change finEdgeAdj prop42EdgesB (prop42Inc7 1) (prop42Inc7 z) at hz
    change finEdgeAdj prop42EdgesB (prop42Inc7 0) (prop42Inc7 z)
    revert z; decide
  let fCore : Fin 11 → Fin 6 := ![0, 0, 0, 1, 0, 0, 0, 2, 3, 4, 5]
  have eCoreA : prop42GraphB.induce prop42CoreSet ≅ prop42GraphA := digraphIsoToIso
    { toFun := fun x ↦ fCore x.1
      invFun := fun i ↦ ⟨prop42Inc6 i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        change _ ↔ (prop42GraphB.induce prop42CoreSet).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj]
        dsimp only
        change finEdgeAdj prop42EdgesA (fCore u) (fCore v) ↔ finEdgeAdj prop42EdgesB u v
        revert u hu v hv; decide }
  have hfolds : FoldsDownToSubset prop42GraphB prop42CoreSet := by
    let S10 : Set (Fin 10) := {i : Fin 10 | prop42Inc10 i ∈ prop42CoreSet}
    let S9 : Set (Fin 9) := {i : Fin 9 | prop42Inc9 i ∈ prop42CoreSet}
    let S8 : Set (Fin 8) := {i : Fin 8 | prop42Inc8 i ∈ prop42CoreSet}
    let S7 : Set (Fin 7) := {i : Fin 7 | prop42Inc7 i ∈ prop42CoreSet}
    refine .step (by decide) hf1 (FoldsDownToSubset.of_iso e10 (S := _) (T := S10)
      (fun ⟨x, hx⟩ ↦ by
        change x ∈ prop42CoreSet ↔ prop42Inc10 (f10 x) ∈ prop42CoreSet
        revert x hx; decide) ?_)
    refine .step (by decide) hf2 (FoldsDownToSubset.of_iso e9 (S := _) (T := S9)
      (fun ⟨x, hx⟩ ↦ by
        change prop42Inc10 x ∈ prop42CoreSet ↔ prop42Inc9 (f9 x) ∈ prop42CoreSet
        revert x hx; decide) ?_)
    refine .step (by decide) hf3 (FoldsDownToSubset.of_iso e8 (S := _) (T := S8)
      (fun ⟨x, hx⟩ ↦ by
        change prop42Inc9 x ∈ prop42CoreSet ↔ prop42Inc8 (f8 x) ∈ prop42CoreSet
        revert x hx; decide) ?_)
    refine .step (by decide) hf4 (FoldsDownToSubset.of_iso e7 (S := _) (T := S7)
      (fun ⟨x, hx⟩ ↦ by
        change prop42Inc8 x ∈ prop42CoreSet ↔ prop42Inc7 (f7 x) ∈ prop42CoreSet
        revert x hx; decide) ?_)
    refine .step (by decide) hf5 (.univ _ _ ?_)
    ext ⟨x, hx⟩
    change prop42Inc7 x ∈ prop42CoreSet ↔ True
    revert x hx; decide
  exact ⟨inferInstance, ⟨(isStiff_iff_of_iso eCoreA).mpr prop42GraphA_isStiff, hfolds⟩, ⟨eCoreA⟩⟩

/-- Canonical inclusion `f : A ⟶ B` in Proposition 4.2 (`arXiv:2301.13587`, p. 9). -/
@[expose] def prop42Incl : prop42GraphA ⟶ prop42GraphB where
  toFun := prop42Inc6
  map_rel' {i j} h := by
    change finEdgeAdj prop42EdgesA i j at h
    change finEdgeAdj prop42EdgesB (prop42Inc6 i) (prop42Inc6 j)
    revert i j; decide

/-- Retraction `g : B ⟶ C` (`B = C`) in Proposition 4.2 sending `{a,d,x} ↦ x`, `{c,e,y} ↦ y`,
`{b,z} ↦ z`, and fixing `1, 2, 3`. -/
@[expose] def prop42Retr : prop42GraphB ⟶ prop42GraphB where
  toFun := ![(0 : Fin 11), 0, 3, 3, 0, 7, 7, 7, 8, 9, 10]
  map_rel' {i j} h := by
    change finEdgeAdj prop42EdgesB i j at h
    change finEdgeAdj prop42EdgesB _ _
    revert i j; decide

/-- `prop42Incl` belongs to `\mathcal{W}`. -/
theorem prop42Incl_mem_stiffPreservingEquivProperty :
    stiffPreservingEquivProperty prop42Incl := by
  obtain ⟨_, hCore, _⟩ := prop42CoreSet_isStiffSubgraph
  refine stiffPreservingEquivProperty_of_stiff_domain prop42Incl prop42GraphA_isStiff
    (by decide)
    (fun i j h ↦ by
      change finEdgeAdj prop42EdgesB (prop42Inc6 i) (prop42Inc6 j) at h
      change finEdgeAdj prop42EdgesA i j
      revert i j; decide)
    hCore (S_img := prop42CoreSet) ?_ ⟨Iso.refl _⟩
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, prop42CoreSet]
  fin_cases x <;> decide

/-- `prop42Incl ≫ prop42Retr = prop42Incl`. -/
theorem prop42Incl_comp_prop42Retr : prop42Incl ≫ prop42Retr = prop42Incl := by
  ext i
  fin_cases i <;> decide

/-- `prop42Retr` does NOT belong to `\mathcal{W}`, because `T = {x, a, b, d, c, e}` induces a
copy of `B_s` whose image `{x, z, y}` has only 3 vertices. -/
theorem prop42Retr_not_mem_stiffPreservingEquivProperty :
    ¬ stiffPreservingEquivProperty prop42Retr := by
  intro hmem
  obtain ⟨_, hCore, ⟨eCoreA⟩⟩ := prop42CoreSet_isStiffSubgraph
  let T : Set (Fin 11) :=
    {x : Fin 11 | x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6}
  let fT : Fin 11 → Fin 6 := ![2, 3, 0, 0, 4, 1, 5, 0, 0, 0, 0]
  let incT : Fin 6 → Fin 11 := ![2, 5, 0, 1, 4, 6]
  have eTA : prop42GraphB.induce T ≅ prop42GraphA := digraphIsoToIso
    { toFun := fun x ↦ fT x.1
      invFun := fun i ↦ ⟨incT i, by revert i; decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        change _ ↔ (prop42GraphB.induce T).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj]
        dsimp only
        change finEdgeAdj prop42EdgesA (fT u) (fT v) ↔ finEdgeAdj prop42EdgesB u v
        revert u hu v hv; decide }
  classical
  obtain ⟨_, ⟨eImg⟩⟩ := hmem prop42CoreSet prop42CoreSet hCore hCore T ⟨eTA ≪≫ eCoreA.symm⟩
  have hcard1 : Fintype.card (prop42Retr '' T) = Fintype.card prop42CoreSet :=
    Fintype.card_congr (isoToDigraphIso eImg).toEquiv
  have hcardCore : Fintype.card prop42CoreSet = 6 :=
    (Fintype.card_congr (isoToDigraphIso eCoreA).toEquiv).trans (Fintype.card_fin 6)
  have hcardImg : Fintype.card (prop42Retr '' T) ≤ 3 := by
    have hsub : (Finset.univ.filter fun x : Fin 11 ↦ x ∈ prop42Retr '' T) ⊆ {0, 3, 7} := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp hx).2
      fin_cases y <;> simp_all [T, prop42Retr]
    rw [Fintype.card_subtype]
    exact (Finset.card_le_card hsub).trans (by decide)
  omega

/-- **Proposition 4.2 (`arXiv:2301.13587`, Proposition 4.2)**:
`\mathcal{W}` does not satisfy the 2-out-of-3 property. -/
theorem not_hasTwoOutOfThree_stiffPreservingEquivProperty :
    ¬ stiffPreservingEquivProperty.HasTwoOutOfThreeProperty := by
  intro h23
  have hfg : stiffPreservingEquivProperty (prop42Incl ≫ prop42Retr) := by
    rw [prop42Incl_comp_prop42Retr]
    exact prop42Incl_mem_stiffPreservingEquivProperty
  exact prop42Retr_not_mem_stiffPreservingEquivProperty
    (h23.of_precomp prop42Incl prop42Retr prop42Incl_mem_stiffPreservingEquivProperty hfg)

/-- **Proposition 4.2 (`arXiv:2301.13587`, Proposition 4.2)**:
`\mathcal{W}` does not satisfy the 2-out-of-6 property. -/
theorem not_hasTwoOutOfSix_stiffPreservingEquivProperty :
    ¬ stiffPreservingEquivProperty.HasTwoOutOfSix :=
  fun h26 ↦ not_hasTwoOutOfThree_stiffPreservingEquivProperty h26.hasTwoOutOfThree

/-- **Corollary 4.3 (`arXiv:2301.13587v2`, `main.tex:523–525`)**:
`(FinSymGraph, \mathcal{W})` cannot be equipped with a cofibration category structure. -/
theorem no_cofibrationCategoryStructure_stiffPreservingEquiv
    (S : CofibrationCategoryStructure FinSymGraph)
    (hW : S.weakEquivalences = stiffPreservingEquivProperty) : False :=
  not_hasTwoOutOfSix_stiffPreservingEquivProperty (hW ▸ S.twoOutOfSix)

/-! ### Lemma 4.4(1)–(2): Composition, Isomorphisms, Unfolds, and Fold Counterexample -/

/-- **Lemma 4.4(1) (`arXiv:2301.13587v2`, `main.tex:533`)**:
`\mathcal{W}` is closed under composition. -/
theorem stiffPreservingEquivProperty_comp {A B C : FinSymGraph} {f : A ⟶ B} {g : B ⟶ C}
    (hf : stiffPreservingEquivProperty f) (hg : stiffPreservingEquivProperty g) :
    stiffPreservingEquivProperty (f ≫ g) := by
  classical
  intro S_A _ S_C _ hSA hSC T _ _ hT
  obtain ⟨S_B, _, hSB⟩ := exists_isStiffSubgraph B
  obtain ⟨hiso_f, ⟨efT⟩⟩ := hf S_A S_B hSA hSB T hT
  obtain ⟨hiso_g, ⟨egfT⟩⟩ := hg S_B S_C hSB hSC (f '' T) ⟨efT⟩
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
  have hiso_comp : IsIso (restrictToImage (f ≫ g) T ≫ eCast.hom) := by
    rw [hcomp_eq]
    exact IsIso.comp_isIso
  have hiso_fg : IsIso (restrictToImage (f ≫ g) T) := by
    have := IsIso.comp_isIso (f := restrictToImage (f ≫ g) T ≫ eCast.hom) (h := eCast.inv)
    simpa [Category.assoc] using this
  exact ⟨hiso_fg, ⟨eCast ≪≫ egfT⟩⟩

/-- **Lemma 4.4(2) (`arXiv:2301.13587v2`, `main.tex:534`)**:
Every isomorphism belongs to `\mathcal{W}`. -/
theorem isIso_mem_stiffPreservingEquivProperty {A B : FinSymGraph} (f : A ⟶ B) [IsIso f] :
    stiffPreservingEquivProperty f := by
  intro S_A _ S_B _ hSA hSB T _ _ hT
  let φ := isoToDigraphIso (asIso f)
  refine ⟨isIso_restrictToImage_of_inj_refl f T
      (fun x _ y _ h ↦ φ.injective h) (fun x _ y _ h ↦ φ.map_rel_iff.mp h), ?_⟩
  have hiso : IsIso (restrictToImage f T) := isIso_restrictToImage_of_inj_refl f T
    (fun x _ y _ h ↦ φ.injective h) (fun x _ y _ h ↦ φ.map_rel_iff.mp h)
  obtain ⟨eT⟩ := hT
  obtain ⟨eAB⟩ := stiffSubgraph_iso_of_isXHomotopyEquiv (isXHomotopyEquiv_of_isIso f) hSA hSB
  exact ⟨(asIso (restrictToImage f T)).symm ≪≫ eT ≪≫ eAB⟩

/-- **Lemma 4.4(2) (`arXiv:2301.13587v2`, `main.tex:534`)**:
Every unfold inclusion `G - v ⟶ G` belongs to `\mathcal{W}`. -/
theorem unfoldHom_mem_stiffPreservingEquivProperty (G : FinSymGraph) (v : G.V)
    (hv : ∃ v', G.FoldsTo v v') :
    stiffPreservingEquivProperty (G.unfoldHom v) := by
  intro S_del _ S_G _ hSdel hSG T _ _ hT
  obtain ⟨v', hfold⟩ := hv
  have hemb := isInducedEmbedding_unfoldHom G v
  have hiso : IsIso (restrictToImage (G.unfoldHom v) T) :=
    isIso_restrictToImage_of_inj_refl (G.unfoldHom v) T
      (fun x _ y _ h ↦ hemb.1 h) (fun x _ y _ h ↦ hemb.2 h)
  obtain ⟨eT⟩ := hT
  obtain ⟨eStiff⟩ := stiffSubgraph_iso_of_isXHomotopyEquiv
    (isXHomotopyEquiv_unfoldHom G v v' hfold) hSdel hSG
  exact ⟨hiso, ⟨(asIso (restrictToImage (G.unfoldHom v) T)).symm ≪≫ eT ≪≫ eStiff⟩⟩

/-- Edge list for `lem43LoopStarGraph`. -/
abbrev lem43LoopStarEdges : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 2), (3, 3)]

/-- 4-vertex looped graph on `{0, 1, 2, 3}` with loops at all vertices and edges `(0, 1)`, `(0, 2)`.
Its stiff subgraph is `K_1^\circ \sqcup K_1^\circ` (`{0, 3}`), while `{1, 2} \cong G_s` folds
via `1 ↦ 0` to `{0, 2}` (which has an edge `(0, 2)` and is not isomorphic to `G_s`). -/
abbrev lem43LoopStarGraph : FinSymGraph :=
  finGraph (finEdgeAdj lem43LoopStarEdges) fun _ _ h ↦ h.symm

/-- Disjoint union `K_1^\circ \sqcup K_1^\circ` of two looped vertices. -/
abbrev lem43LoopStarCore : FinSymGraph :=
  finGraph (fun i j : Fin 2 ↦ i = j) fun _ _ h ↦ h.symm

theorem isStiff_lem43LoopStarCore : lem43LoopStarCore.IsStiff := by
  intro i j ⟨hne, hsub⟩
  exact hne (@hsub i rfl).symm

/-- **Counterexample to Lemma 4.4(2) for folds and `\times`-homotopy equivalences**
(`arXiv:2301.13587v2`, `main.tex:534`):
In `lem43LoopStarGraph`, vertex `1` folds to `0`, so `foldHom lem43LoopStarGraph 1 0` is a fold
map (and hence a `\times`-homotopy equivalence), yet it does NOT belong to `\mathcal{W}` because
the stiff subgraph copy `T = {1, 2} \cong K_1^\circ \sqcup K_1^\circ` maps onto `{0, 2}`,
which has an edge between its two vertices. -/
theorem foldHom_loopStar_not_mem_stiffPreservingEquivProperty :
    let hfold : lem43LoopStarGraph.FoldsTo (1 : Fin 4) (0 : Fin 4) :=
      ⟨by decide, fun z hz ↦ by
        change finEdgeAdj lem43LoopStarEdges 1 z at hz
        change finEdgeAdj lem43LoopStarEdges 0 z
        revert z hz; decide⟩
    let f := lem43LoopStarGraph.foldHom (1 : Fin 4) (0 : Fin 4) hfold
    IsXHomotopyEquiv f ∧ ¬ stiffPreservingEquivProperty f := by
  let hfold : lem43LoopStarGraph.FoldsTo (1 : Fin 4) (0 : Fin 4) :=
    ⟨by decide, fun z hz ↦ by
      change finEdgeAdj lem43LoopStarEdges 1 z at hz
      change finEdgeAdj lem43LoopStarEdges 0 z
      revert z hz; decide⟩
  refine ⟨isXHomotopyEquiv_foldHom lem43LoopStarGraph (1 : Fin 4) (0 : Fin 4) hfold,
    fun hmem ↦ ?_⟩
  let S_core : Set (Fin 4) := {x : Fin 4 | x = 0 ∨ x = 3}
  let T : Set (Fin 4) := {x : Fin 4 | x = 1 ∨ x = 2}
  let fCore : Fin 4 → Fin 2 := ![0, 0, 0, 1]
  let incCore : Fin 2 → Fin 4 := ![0, 3]
  have eCore : lem43LoopStarGraph.induce S_core ≅ lem43LoopStarCore := digraphIsoToIso
    { toFun := fun x ↦ fCore x.1
      invFun := fun i ↦ ⟨incCore i, by revert i; decide⟩
      left_inv := fun ⟨(x : Fin 4), hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨(u : Fin 4), hu⟩; rcases v with ⟨(v : Fin 4), hv⟩
        change (fCore u = fCore v) ↔ (lem43LoopStarGraph.induce S_core).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj lem43LoopStarGraph S_core]
        dsimp only
        change (fCore u = fCore v) ↔ finEdgeAdj lem43LoopStarEdges u v
        fin_cases u <;> fin_cases v <;> simp_all [S_core, fCore, finEdgeAdj, lem43LoopStarEdges] }
  let v2' : (lem43LoopStarGraph.deleteVertex (1 : Fin 4)).V := ⟨(2 : Fin 4), by decide⟩
  let v0' : (lem43LoopStarGraph.deleteVertex (1 : Fin 4)).V := ⟨(0 : Fin 4), by decide⟩
  have hf2 : (lem43LoopStarGraph.deleteVertex (1 : Fin 4)).FoldsTo v2' v0' := by
    refine ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), fun z hz ↦ ?_⟩
    change (lem43LoopStarGraph.deleteVertex (1 : Fin 4)).Adj v2' z at hz
    change (lem43LoopStarGraph.deleteVertex (1 : Fin 4)).Adj v0' z
    rw [deleteVertex_adj] at hz ⊢
    rcases z with ⟨(z : Fin 4), hz1⟩
    dsimp only [v2', v0'] at hz ⊢
    change finEdgeAdj lem43LoopStarEdges 2 z at hz
    change finEdgeAdj lem43LoopStarEdges 0 z
    fin_cases z <;> simp_all [finEdgeAdj, lem43LoopStarEdges]
  have eEnd : (lem43LoopStarGraph.deleteVertex (1 : Fin 4)).deleteVertex v2' ≅
      lem43LoopStarCore := digraphIsoToIso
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
        change (fCore u.1.1 = fCore v.1.1) ↔
          ((lem43LoopStarGraph.deleteVertex (1 : Fin 4)).deleteVertex v2').Adj u v
        rw [deleteVertex_adj, deleteVertex_adj]
        rcases u with ⟨⟨(u : Fin 4), hu1⟩, hu2⟩; rcases v with ⟨⟨(v : Fin 4), hv1⟩, hv2⟩
        dsimp only
        have hu2' : u ≠ 2 := fun h ↦ hu2 (Subtype.ext h)
        have hv2' : v ≠ 2 := fun h ↦ hv2 (Subtype.ext h)
        clear hu2 hv2
        change (fCore u = fCore v) ↔ finEdgeAdj lem43LoopStarEdges u v
        fin_cases u <;> fin_cases v <;> simp_all [fCore, finEdgeAdj, lem43LoopStarEdges] }
  have hS_sub : lem43LoopStarGraph.IsStiffSubgraph S_core :=
    ⟨(isStiff_iff_of_iso eCore).mpr isStiff_lem43LoopStarCore,
     .step (by decide) hfold (.step (by
       intro h
       rcases h with h | h <;> exact absurd h (by decide)) hf2 (.univ _ _ (by
       ext ⟨⟨(x : Fin 4), hx1⟩, hx2⟩
       have hx2' : x ≠ 2 := fun h ↦ hx2 (Subtype.ext h)
       change (x = 0 ∨ x = 3) ↔ True
       clear hx2
       fin_cases x <;> simp_all)))⟩
  let fT : Fin 4 → Fin 2 := ![0, 0, 1, 0]
  let incT : Fin 2 → Fin 4 := ![1, 2]
  have eTCore : lem43LoopStarGraph.induce T ≅ lem43LoopStarCore := digraphIsoToIso
    { toFun := fun x ↦ fT x.1
      invFun := fun i ↦ ⟨incT i, by revert i; decide⟩
      left_inv := fun ⟨(x : Fin 4), hx⟩ ↦ Subtype.ext (by revert x hx; decide)
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨(u : Fin 4), hu⟩; rcases v with ⟨(v : Fin 4), hv⟩
        change (fT u = fT v) ↔ (lem43LoopStarGraph.induce T).Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [induce_adj lem43LoopStarGraph T]
        dsimp only
        change (fT u = fT v) ↔ finEdgeAdj lem43LoopStarEdges u v
        fin_cases u <;> fin_cases v <;> simp_all [T, fT, finEdgeAdj, lem43LoopStarEdges] }
  let f := lem43LoopStarGraph.foldHom (1 : Fin 4) (0 : Fin 4) hfold
  let B := lem43LoopStarGraph.deleteVertex (1 : Fin 4)
  let S_del : Set B.V := {x : B.V | x.1 = (0 : Fin 4) ∨ x.1 = (3 : Fin 4)}
  have eDelCore : B.induce S_del ≅ lem43LoopStarCore := digraphIsoToIso
    { toFun := fun x ↦ fCore x.1.1
      invFun := fun i ↦ ⟨⟨incCore i, by revert i; decide⟩, by revert i; decide⟩
      left_inv := fun ⟨⟨(x : Fin 4), hx1⟩, hx2⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        rcases hx2 with hx2 | hx2 <;> cases hx2 <;> rfl
      right_inv := fun i ↦ by revert i; decide
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨⟨(u : Fin 4), hu1⟩, hu2⟩; rcases v with ⟨⟨(v : Fin 4), hv1⟩, hv2⟩
        change (fCore u = fCore v) ↔ (B.induce S_del).Adj ⟨⟨u, hu1⟩, hu2⟩ ⟨⟨v, hv1⟩, hv2⟩
        rw [induce_adj B S_del, deleteVertex_adj lem43LoopStarGraph (1 : Fin 4)]
        dsimp only
        change (fCore u = fCore v) ↔ finEdgeAdj lem43LoopStarEdges u v
        rcases hu2 with hu2 | hu2 <;> rcases hv2 with hv2 | hv2 <;>
          cases hu2 <;> cases hv2 <;> decide }
  have hSdel : B.IsStiffSubgraph S_del :=
    ⟨(isStiff_iff_of_iso eDelCore).mpr isStiff_lem43LoopStarCore,
     .step (by
       intro h
       rcases h with h | h <;> exact absurd h (by decide)) hf2 (.univ _ _ (by
       ext ⟨⟨(x : Fin 4), hx1⟩, hx2⟩
       have hx2' : x ≠ 2 := fun h ↦ hx2 (Subtype.ext h)
       change (x = 0 ∨ x = 3) ↔ True
       clear hx2
       fin_cases x <;> simp_all))⟩
  let v0 : B.V := ⟨(0 : Fin 4), by decide⟩
  let v2 : B.V := ⟨(2 : Fin 4), by decide⟩
  have hv0 : v0 ∈ f '' T :=
    ⟨(1 : Fin 4), Or.inl rfl,
      Subtype.ext (foldHom_apply_self lem43LoopStarGraph (1 : Fin 4) (0 : Fin 4) hfold)⟩
  have hv2 : v2 ∈ f '' T :=
    ⟨(2 : Fin 4), Or.inr rfl,
      Subtype.ext
        (foldHom_apply_of_ne lem43LoopStarGraph (1 : Fin 4) (0 : Fin 4) hfold (by decide))⟩
  have hadj02_B : B.Adj v0 v2 :=
    (deleteVertex_adj lem43LoopStarGraph (1 : Fin 4) v0 v2).mpr (by decide)
  classical
  obtain ⟨_, ⟨eImg⟩⟩ := hmem S_core S_del hS_sub hSdel T ⟨eTCore ≪≫ eCore.symm⟩
  let eFin : B.induce (f '' T) ≅ lem43LoopStarCore := eImg ≪≫ eDelCore
  have hadj02 : (B.induce (f '' T)).Adj ⟨v0, hv0⟩ ⟨v2, hv2⟩ :=
    (induce_adj B (f '' T) _ _).mpr hadj02_B
  have heqFin : isoToDigraphIso eFin ⟨v0, hv0⟩ = isoToDigraphIso eFin ⟨v2, hv2⟩ :=
    (isoToDigraphIso eFin).map_rel_iff.mpr hadj02
  have hvEq : (⟨v0, hv0⟩ : (B.induce (f '' T)).V) = ⟨v2, hv2⟩ :=
    (isoToDigraphIso eFin).injective heqFin
  have h02 : (0 : Fin 4) ≠ (2 : Fin 4) := by decide
  exact h02 (congrArg (fun z : (B.induce (f '' T)).V ↦ (z.1.1 : Fin 4)) hvEq)

/-- Explicit refutation of Lemma 4.4(2) (`arXiv:2301.13587v2`, `main.tex:534`) for fold maps:
there exists a finite graph `G` with a valid fold `v ↦ v'` whose fold morphism
`G.foldHom v v' h` does not lie in `\mathcal{W}`. -/
theorem exists_foldHom_not_mem_stiffPreservingEquivProperty :
    ∃ (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v'),
      ¬ stiffPreservingEquivProperty (G.foldHom v v' h) := by
  have hfold : lem43LoopStarGraph.FoldsTo (1 : Fin 4) (0 : Fin 4) :=
    ⟨by decide, fun z hz ↦ by
      change finEdgeAdj lem43LoopStarEdges 1 z at hz
      change finEdgeAdj lem43LoopStarEdges 0 z
      revert z hz; decide⟩
  exact ⟨lem43LoopStarGraph, (1 : Fin 4), (0 : Fin 4), hfold,
    foldHom_loopStar_not_mem_stiffPreservingEquivProperty.2⟩

/-- Explicit refutation of Lemma 4.4(2) (`arXiv:2301.13587v2`, `main.tex:534`) for
`\times`-homotopy equivalences: `\mathcal{W}_\times` is not a subclass of `\mathcal{W}`. -/
theorem not_xHomotopyEquivProperty_le_stiffPreservingEquivProperty :
    ¬ (xHomotopyEquivProperty ≤ stiffPreservingEquivProperty) := by
  intro hle
  exact foldHom_loopStar_not_mem_stiffPreservingEquivProperty.2
    (hle _ foldHom_loopStar_not_mem_stiffPreservingEquivProperty.1)

end FinSymGraph

end Papers.arxiv_2301_13587
