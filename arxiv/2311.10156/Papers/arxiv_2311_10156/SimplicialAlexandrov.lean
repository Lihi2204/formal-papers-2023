module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cesa, Arash Behboodi, "Algebraic
   Topological Networks via the Persistent Local Homology Sheaf", arXiv:2311.10156 (v1),
   https://arxiv.org/abs/2311.10156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Simplicial Complexes and the Alexandrov Topology

This module formalizes the foundational combinatorial topology setup from Section 2 and Appendix B.1
of Gabriele Cesa and Arash Behboodi, *Algebraic Topological Networks via the Persistent Local
Homology Sheaf* (`arXiv:2311.10156v1`).

Given an abstract simplicial complex `S : AbstractSimplicialComplex V` on a vertex type `V`, we
formalize:
* `k`-simplices (`IsKSimplex`) and the flag (clique) complex of a simple graph (`flagComplex`);
* the open star (`simplexStar`, `setStar`) of a simplex or subset of simplices;
* Alexandrov-open subsets (`IsAlexandrovOpen`, upward-closed sets of faces, characterized as
  unions of simplex stars) and Alexandrov-closed subsets (`IsAlexandrovClosed`, downward-closed
  subcomplexes);
* the induced Alexandrov discrete topological space structure (`alexandrovTopologicalSpace` and
  `alexandrovDiscrete_alexandrovTopologicalSpace`) on `TauCeti.SetLike.Face S`;
* closure (`simplexClosure`), interior (`simplexInterior`), frontier (`simplexFrontier`,
  `cl A \ A`), and boundary (`simplexBoundary`, `cl A ∩ cl (S \ A)`), proving their exact
  coincidence whenever `A` is Alexandrov-open.
-/

public section

namespace Papers.arxiv_2311_10156

universe u

section SimplicialBasics

variable {V : Type u}

/-- A `k`-simplex of an abstract simplicial complex `S` is a face of cardinality `k + 1`
(Section 2 and Appendix B.1). -/
@[expose]
def IsKSimplex (S : AbstractSimplicialComplex V) (k : ℕ) (σ : Finset V) : Prop :=
  σ ∈ S ∧ σ.card = k + 1

lemma isKSimplex_def (S : AbstractSimplicialComplex V) (k : ℕ) (σ : Finset V) :
    IsKSimplex S k σ = (σ ∈ S ∧ σ.card = k + 1) :=
  rfl

@[simp]
lemma isKSimplex_iff {S : AbstractSimplicialComplex V} {k : ℕ} {σ : Finset V} :
    IsKSimplex S k σ ↔ σ ∈ S ∧ σ.card = k + 1 :=
  Iff.rfl

/-- The flag (clique) complex of a simple graph `G` (Section 2), reusing the canonical
`SimpleGraph.cliqueComplex` carrier. -/
@[expose]
noncomputable def flagComplex (G : SimpleGraph V) : AbstractSimplicialComplex V :=
  G.cliqueComplex

lemma flagComplex_def (G : SimpleGraph V) :
    flagComplex G = G.cliqueComplex :=
  rfl

@[simp]
theorem mem_flagComplex_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ flagComplex G ↔ σ.Nonempty ∧ G.IsClique (σ : Set V) :=
  SimpleGraph.mem_cliqueComplex_iff

theorem isKSimplex_flagComplex_iff {G : SimpleGraph V} {k : ℕ} {σ : Finset V} :
    IsKSimplex (flagComplex G) k σ ↔ G.IsNClique (k + 1) σ := by
  rw [isKSimplex_iff, mem_flagComplex_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨_, hclq⟩, hcard⟩
    exact ⟨hclq, hcard⟩
  · rintro ⟨hclq, hcard⟩
    refine ⟨⟨Finset.card_pos.mp ?_, hclq⟩, hcard⟩
    omega

end SimplicialBasics

section AlexandrovOperations

variable {V : Type u}

/-- The open star of a simplex `σ` in `S`: `star σ = {τ ∈ S | σ ⊆ τ}` (Section 2). -/
@[expose]
def simplexStar (S : AbstractSimplicialComplex V) (σ : Finset V) : Set (Finset V) :=
  {τ | τ ∈ S ∧ σ ⊆ τ}

lemma simplexStar_def (S : AbstractSimplicialComplex V) (σ : Finset V) :
    simplexStar S σ = {τ | τ ∈ S ∧ σ ⊆ τ} :=
  rfl

@[simp]
lemma mem_simplexStar_iff {S : AbstractSimplicialComplex V} {σ τ : Finset V} :
    τ ∈ simplexStar S σ ↔ τ ∈ S ∧ σ ⊆ τ :=
  Iff.rfl

theorem simplexStar_subset_faces (S : AbstractSimplicialComplex V) (σ : Finset V) :
    simplexStar S σ ⊆ S.faces :=
  fun _ h => h.1

theorem mem_simplexStar_self {S : AbstractSimplicialComplex V} {σ : Finset V} (hσ : σ ∈ S) :
    σ ∈ simplexStar S σ :=
  ⟨hσ, Finset.Subset.refl σ⟩

theorem simplexStar_anti {S : AbstractSimplicialComplex V} {σ τ : Finset V} (h : σ ⊆ τ) :
    simplexStar S τ ⊆ simplexStar S σ :=
  fun _ hρ => ⟨hρ.1, h.trans hρ.2⟩

/-- The open star of a subset `A ⊆ S` of simplices: `star A = ⋃ σ ∈ A, star σ`
(Appendix B.1). -/
@[expose]
def setStar (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Set (Finset V) :=
  ⋃ σ ∈ A, simplexStar S σ

lemma setStar_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    setStar S A = ⋃ σ ∈ A, simplexStar S σ :=
  rfl

@[simp]
lemma mem_setStar_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)} {τ : Finset V} :
    τ ∈ setStar S A ↔ ∃ σ ∈ A, τ ∈ S ∧ σ ⊆ τ := by
  simp only [setStar, Set.mem_iUnion, mem_simplexStar_iff, exists_prop]

theorem setStar_subset_faces (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    setStar S A ⊆ S.faces := by
  intro τ h
  exact (mem_setStar_iff.mp h).choose_spec.2.1

/-- A subset `A ⊆ S.faces` is Alexandrov-open if it is contained in `S.faces` and upward-closed
under face inclusion in `S` (Section 2 and Appendix B.1). -/
@[expose]
def IsAlexandrovOpen (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Prop :=
  A ⊆ S.faces ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ A → τ ∈ S → σ ⊆ τ → τ ∈ A

lemma isAlexandrovOpen_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    IsAlexandrovOpen S A =
      (A ⊆ S.faces ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ A → τ ∈ S → σ ⊆ τ → τ ∈ A) :=
  rfl

lemma isAlexandrovOpen_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)} :
    IsAlexandrovOpen S A ↔ A ⊆ S.faces ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ A → τ ∈ S → σ ⊆ τ → τ ∈ A :=
  Iff.rfl

/-- Every simplex star is Alexandrov-open. -/
theorem isAlexandrovOpen_simplexStar (S : AbstractSimplicialComplex V) (σ : Finset V) :
    IsAlexandrovOpen S (simplexStar S σ) := by
  refine ⟨simplexStar_subset_faces S σ, ?_⟩
  intro τ ρ hτ hρ hτρ
  exact ⟨hρ, hτ.2.trans hτρ⟩

/-- Every set star is Alexandrov-open. -/
theorem isAlexandrovOpen_setStar (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    IsAlexandrovOpen S (setStar S A) := by
  refine ⟨setStar_subset_faces S A, ?_⟩
  intro τ ρ hτ hρ hτρ
  rcases mem_setStar_iff.mp hτ with ⟨σ, hσA, _, hστ⟩
  exact mem_setStar_iff.mpr ⟨σ, hσA, hρ, hστ.trans hτρ⟩

/-- A subset `A ⊆ S` is Alexandrov-open if and only if it equals the union of the stars of its
elements (Section 2 and Appendix B.1). -/
theorem isAlexandrovOpen_iff_eq_setStar {S : AbstractSimplicialComplex V} {A : Set (Finset V)} :
    IsAlexandrovOpen S A ↔ setStar S A = A := by
  constructor
  · rintro ⟨hsub, hup⟩
    ext τ
    simp only [mem_setStar_iff]
    constructor
    · rintro ⟨σ, hσA, hτS, hστ⟩
      exact hup hσA hτS hστ
    · intro hτA
      exact ⟨τ, hτA, hsub hτA, Finset.Subset.refl τ⟩
  · intro heq
    rw [← heq]
    exact isAlexandrovOpen_setStar S A

theorem isAlexandrovOpen_empty (S : AbstractSimplicialComplex V) :
    IsAlexandrovOpen S ∅ :=
  ⟨Set.empty_subset _, fun _ _ h => False.elim h⟩

theorem isAlexandrovOpen_faces (S : AbstractSimplicialComplex V) :
    IsAlexandrovOpen S S.faces :=
  ⟨Set.Subset.refl _, fun _ _ _ hτ _ => hτ⟩

theorem IsAlexandrovOpen.inter {S : AbstractSimplicialComplex V} {A B : Set (Finset V)}
    (hA : IsAlexandrovOpen S A) (hB : IsAlexandrovOpen S B) :
    IsAlexandrovOpen S (A ∩ B) := by
  refine ⟨Set.inter_subset_left.trans hA.1, ?_⟩
  intro σ τ ⟨hσA, hσB⟩ hτS hστ
  exact ⟨hA.2 hσA hτS hστ, hB.2 hσB hτS hστ⟩

theorem IsAlexandrovOpen.union {S : AbstractSimplicialComplex V} {A B : Set (Finset V)}
    (hA : IsAlexandrovOpen S A) (hB : IsAlexandrovOpen S B) :
    IsAlexandrovOpen S (A ∪ B) := by
  refine ⟨Set.union_subset hA.1 hB.1, ?_⟩
  rintro σ τ (hσA | hσB) hτS hστ
  · exact Or.inl (hA.2 hσA hτS hστ)
  · exact Or.inr (hB.2 hσB hτS hστ)

/-- A subset `A ⊆ S.faces` is Alexandrov-closed if it is a subcomplex of `S`, i.e. downward-closed
under non-empty subfaces (Section 2 and Appendix B.1). -/
@[expose]
def IsAlexandrovClosed (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Prop :=
  A ⊆ S.faces ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ A → τ.Nonempty → τ ⊆ σ → τ ∈ A

lemma isAlexandrovClosed_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    IsAlexandrovClosed S A =
      (A ⊆ S.faces ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ A → τ.Nonempty → τ ⊆ σ → τ ∈ A) :=
  rfl

lemma isAlexandrovClosed_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)} :
    IsAlexandrovClosed S A ↔ A ⊆ S.faces ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ A → τ.Nonempty → τ ⊆ σ → τ ∈ A :=
  Iff.rfl

theorem isAlexandrovClosed_empty (S : AbstractSimplicialComplex V) :
    IsAlexandrovClosed S ∅ :=
  ⟨Set.empty_subset _, fun _ _ h => False.elim h⟩

theorem isAlexandrovClosed_faces (S : AbstractSimplicialComplex V) :
    IsAlexandrovClosed S S.faces :=
  ⟨Set.Subset.refl _, fun _ _ hσ hτ hτσ => (S.isRelLowerSet_faces hσ).2 hτσ hτ⟩

theorem IsAlexandrovClosed.inter {S : AbstractSimplicialComplex V} {A B : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B) :
    IsAlexandrovClosed S (A ∩ B) := by
  refine ⟨Set.inter_subset_left.trans hA.1, ?_⟩
  intro σ τ ⟨hσA, hσB⟩ hτ hτσ
  exact ⟨hA.2 hσA hτ hτσ, hB.2 hσB hτ hτσ⟩

theorem IsAlexandrovClosed.union {S : AbstractSimplicialComplex V} {A B : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B) :
    IsAlexandrovClosed S (A ∪ B) := by
  refine ⟨Set.union_subset hA.1 hB.1, ?_⟩
  rintro σ τ (hσA | hσB) hτ hτσ
  · exact Or.inl (hA.2 hσA hτ hτσ)
  · exact Or.inr (hB.2 hσB hτ hτσ)

/-- Duality between Alexandrov-open and Alexandrov-closed subsets of `S`: a subset `A ⊆ S.faces`
is open if and only if its complement `S.faces \ A` is a subcomplex (closed). -/
theorem isAlexandrovOpen_iff_compl_closed {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    (hA : A ⊆ S.faces) :
    IsAlexandrovOpen S A ↔ IsAlexandrovClosed S (S.faces \ A) := by
  constructor
  · intro hopen
    refine ⟨Set.sdiff_subset, ?_⟩
    intro σ τ ⟨hσS, hσnA⟩ hτne hτσ
    refine ⟨(S.isRelLowerSet_faces hσS).2 hτσ hτne, ?_⟩
    intro hτA
    exact hσnA (hopen.2 hτA hσS hτσ)
  · intro hclosed
    refine ⟨hA, ?_⟩
    intro σ τ hσA hτS hστ
    by_contra hτnA
    have hσne : σ.Nonempty := (S.isRelLowerSet_faces (hA hσA)).1
    have hσdiff := hclosed.2 ⟨hτS, hτnA⟩ hσne hστ
    exact hσdiff.2 hσA

/-- Dual characterization: a subset `A ⊆ S.faces` is closed (a subcomplex) if and only if its
complement `S.faces \ A` is Alexandrov-open. -/
theorem isAlexandrovClosed_iff_compl_open {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    (hA : A ⊆ S.faces) :
    IsAlexandrovClosed S A ↔ IsAlexandrovOpen S (S.faces \ A) := by
  have hdiff : S.faces \ (S.faces \ A) = A := Set.sdiff_sdiff_cancel_left hA
  rw [isAlexandrovOpen_iff_compl_closed Set.sdiff_subset, hdiff]

/-- Every Alexandrov-closed subset `A` of `S` defines a canonical subcomplex
`toSubcomplex S A hA ≤ S` (Appendix B.1). -/
@[expose]
def toSubcomplex (S : AbstractSimplicialComplex V) (A : Set (Finset V))
    (hA : IsAlexandrovClosed S A) : PreAbstractSimplicialComplex V where
  faces := A
  isRelLowerSet_faces := fun {_} hσ => ⟨(S.isRelLowerSet_faces (hA.1 hσ)).1,
    fun _ hτσ hτne => hA.2 hσ hτne hτσ⟩

@[simp]
lemma mem_toSubcomplex_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    {hA : IsAlexandrovClosed S A} {σ : Finset V} :
    σ ∈ toSubcomplex S A hA ↔ σ ∈ A :=
  Iff.rfl

theorem toSubcomplex_le (S : AbstractSimplicialComplex V) (A : Set (Finset V))
    (hA : IsAlexandrovClosed S A) :
    toSubcomplex S A hA ≤ S.toPreAbstractSimplicialComplex :=
  hA.1

/-- The closure `cl A` of a subset `A ⊆ S` is the smallest subcomplex of `S` containing `A`
(Section 2 and Appendix B.1). -/
@[expose]
def simplexClosure (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Set (Finset V) :=
  {τ | τ ∈ S ∧ ∃ σ ∈ A, τ ⊆ σ}

lemma simplexClosure_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    simplexClosure S A = {τ | τ ∈ S ∧ ∃ σ ∈ A, τ ⊆ σ} :=
  rfl

@[simp]
lemma mem_simplexClosure_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    {τ : Finset V} :
    τ ∈ simplexClosure S A ↔ τ ∈ S ∧ ∃ σ ∈ A, τ ⊆ σ :=
  Iff.rfl

theorem isAlexandrovClosed_simplexClosure (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    IsAlexandrovClosed S (simplexClosure S A) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro σ τ ⟨hσS, ρ, hρA, hσρ⟩ hτne hτσ
  exact ⟨(S.isRelLowerSet_faces hσS).2 hτσ hτne, ρ, hρA, hτσ.trans hσρ⟩

theorem subset_simplexClosure {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    (hA : A ⊆ S.faces) :
    A ⊆ simplexClosure S A :=
  fun σ hσ => ⟨hA hσ, σ, hσ, Finset.Subset.refl σ⟩

theorem simplexClosure_minimal {S : AbstractSimplicialComplex V} {A C : Set (Finset V)}
    (hAC : A ⊆ C) (hC : IsAlexandrovClosed S C) :
    simplexClosure S A ⊆ C := by
  rintro τ ⟨hτS, σ, hσA, hτσ⟩
  exact hC.2 (hAC hσA) (S.isRelLowerSet_faces hτS).1 hτσ

theorem simplexClosure_eq_self_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)} :
    simplexClosure S A = A ↔ IsAlexandrovClosed S A := by
  constructor
  · intro heq
    rw [← heq]
    exact isAlexandrovClosed_simplexClosure S A
  · intro hA
    exact Set.Subset.antisymm (simplexClosure_minimal (Set.Subset.refl A) hA)
      (subset_simplexClosure hA.1)

/-- The interior `int A` of a subset `A ⊆ S` is the largest Alexandrov-open set contained in `A`
(Section 2 and Appendix B.1). -/
@[expose]
def simplexInterior (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Set (Finset V) :=
  {σ | σ ∈ S ∧ simplexStar S σ ⊆ A}

lemma simplexInterior_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    simplexInterior S A = {σ | σ ∈ S ∧ simplexStar S σ ⊆ A} :=
  rfl

@[simp]
lemma mem_simplexInterior_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)}
    {σ : Finset V} :
    σ ∈ simplexInterior S A ↔ σ ∈ S ∧ simplexStar S σ ⊆ A :=
  Iff.rfl

theorem isAlexandrovOpen_simplexInterior (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    IsAlexandrovOpen S (simplexInterior S A) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro _ τ ⟨_, hstar⟩ hτS hστ
  exact ⟨hτS, (simplexStar_anti hστ).trans hstar⟩

theorem simplexInterior_subset (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    simplexInterior S A ⊆ A :=
  fun _ h => h.2 (mem_simplexStar_self h.1)

theorem simplexInterior_maximal {S : AbstractSimplicialComplex V} {U A : Set (Finset V)}
    (hUA : U ⊆ A) (hU : IsAlexandrovOpen S U) :
    U ⊆ simplexInterior S A := by
  intro σ hσU
  refine ⟨hU.1 hσU, ?_⟩
  intro τ ⟨hτS, hστ⟩
  exact hUA (hU.2 hσU hτS hστ)

theorem simplexInterior_eq_self_iff {S : AbstractSimplicialComplex V} {A : Set (Finset V)} :
    simplexInterior S A = A ↔ IsAlexandrovOpen S A := by
  constructor
  · intro heq
    rw [← heq]
    exact isAlexandrovOpen_simplexInterior S A
  · intro hA
    exact Set.Subset.antisymm (simplexInterior_subset S A)
      (simplexInterior_maximal (Set.Subset.refl A) hA)

/-- The frontier `∂ A = cl A \ A` as defined in Section 2 (`method.tex`). -/
@[expose]
def simplexFrontier (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Set (Finset V) :=
  simplexClosure S A \ A

lemma simplexFrontier_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    simplexFrontier S A = simplexClosure S A \ A :=
  rfl

/-- The topological boundary `∂ A = cl A ∩ cl (S \ A)` as defined in Appendix B.1
(`apx_simplicial.tex`). -/
@[expose]
def simplexBoundary (S : AbstractSimplicialComplex V) (A : Set (Finset V)) : Set (Finset V) :=
  simplexClosure S A ∩ simplexClosure S (S.faces \ A)

lemma simplexBoundary_def (S : AbstractSimplicialComplex V) (A : Set (Finset V)) :
    simplexBoundary S A = simplexClosure S A ∩ simplexClosure S (S.faces \ A) :=
  rfl

/-- Reconciling Section 2 and Appendix B.1: whenever `A` is Alexandrov-open, its frontier
`cl A \ A` and its topological boundary `cl A ∩ cl (S \ A)` coincide, and form a closed
subcomplex of `cl A`. -/
theorem simplexFrontier_eq_simplexBoundary_of_open {S : AbstractSimplicialComplex V}
    {A : Set (Finset V)} (hA : IsAlexandrovOpen S A) :
    simplexFrontier S A = simplexBoundary S A := by
  have hclosed : IsAlexandrovClosed S (S.faces \ A) :=
    (isAlexandrovOpen_iff_compl_closed hA.1).mp hA
  have hcl : simplexClosure S (S.faces \ A) = S.faces \ A :=
    (simplexClosure_eq_self_iff).mpr hclosed
  ext σ
  simp only [simplexFrontier, simplexBoundary, hcl, Set.mem_sdiff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hσcl, hσnA⟩
    exact ⟨hσcl, (isAlexandrovClosed_simplexClosure S A).1 hσcl, hσnA⟩
  · rintro ⟨hσcl, _, hσnA⟩
    exact ⟨hσcl, hσnA⟩

theorem isAlexandrovClosed_simplexFrontier_of_open {S : AbstractSimplicialComplex V}
    {A : Set (Finset V)} (hA : IsAlexandrovOpen S A) :
    IsAlexandrovClosed S (simplexFrontier S A) := by
  rw [simplexFrontier_eq_simplexBoundary_of_open hA]
  exact (isAlexandrovClosed_simplexClosure S A).inter
    (isAlexandrovClosed_simplexClosure S (S.faces \ A))

theorem simplexFrontier_subset_simplexClosure (S : AbstractSimplicialComplex V)
    (A : Set (Finset V)) :
    simplexFrontier S A ⊆ simplexClosure S A :=
  Set.sdiff_subset

/-- De Morgan identity for complements of unions in `S` (Appendix B.1). -/
theorem faces_diff_union (S : AbstractSimplicialComplex V) (A B : Set (Finset V)) :
    S.faces \ (A ∪ B) = (S.faces \ A) ∩ (S.faces \ B) := by
  ext σ
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  tauto

end AlexandrovOperations

section AlexandrovSpace

variable {V : Type u} (S : AbstractSimplicialComplex V)

/-- The Alexandrov topology on the face type `TauCeti.SetLike.Face S`, whose open sets are the
upward-closed subsets of faces (Appendix B.1, Footnote 5). -/
@[expose, instance_reducible]
def alexandrovTopologicalSpace : TopologicalSpace (TauCeti.SetLike.Face S) where
  IsOpen U := ∀ ⦃σ τ : TauCeti.SetLike.Face S⦄, σ ∈ U → (σ : Finset V) ⊆ τ → τ ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter U W hU hW _ _ hσ hle := ⟨hU hσ.1 hle, hW hσ.2 hle⟩
  isOpen_sUnion ℱ hℱ _ _ := by
    rintro ⟨U, hUℱ, hσU⟩ hle
    exact ⟨U, hUℱ, hℱ U hUℱ hσU hle⟩

theorem isOpen_alexandrovTopologicalSpace_iff (U : Set (TauCeti.SetLike.Face S)) :
    @IsOpen _ (alexandrovTopologicalSpace S) U ↔
      IsAlexandrovOpen S (Subtype.val '' U) := by
  constructor
  · intro hU
    refine ⟨Subtype.coe_image_subset S.faces U, ?_⟩
    rintro _ τ ⟨σ, hσU, rfl⟩ hτS hle
    exact ⟨⟨τ, hτS⟩, hU hσU hle, rfl⟩
  · rintro ⟨_, hup⟩ σ τ hσU hle
    obtain ⟨ρ, hρU, hρeq⟩ := hup ⟨σ, hσU, rfl⟩ τ.2 hle
    have : ρ = τ := Subtype.ext hρeq
    rwa [← this]

/-- The Alexandrov topology on the faces of any simplicial complex is an `AlexandrovDiscrete`
space in the sense of Mathlib. -/
theorem alexandrovDiscrete_alexandrovTopologicalSpace :
    @AlexandrovDiscrete (TauCeti.SetLike.Face S) (alexandrovTopologicalSpace S) := by
  let _ : TopologicalSpace (TauCeti.SetLike.Face S) := alexandrovTopologicalSpace S
  refine AlexandrovDiscrete.mk ?_
  intro ℱ hℱ σ τ hσ hle
  rw [Set.mem_sInter] at hσ ⊢
  intro U hU
  exact hℱ U hU (hσ U hU) hle

end AlexandrovSpace

end Papers.arxiv_2311_10156
