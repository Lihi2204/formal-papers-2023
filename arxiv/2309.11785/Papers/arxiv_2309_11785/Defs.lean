module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kamei, "Cheeger type inequalities
   for high dimensional simplicial complexes", arXiv:2309.11785,
   https://arxiv.org/abs/2309.11785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.LinearAlgebra.Matrix.ChebyshevGossip
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Definitions for Cheeger-Type Inequalities on Simplicial Complexes

Core definitions and basic structural lemmas for Satoshi Kamei,
*Cheeger type inequalities for high dimensional simplicial complexes* (`arXiv:2309.11785`):

* **Graph Cheeger constant** (`Definition 2.1`): `graphCutRatio`, `graphCheegerConst`,
  Hoory–Linial–Wigderson edge-expansion constant `hlwExpansionConst`, and the second largest
  adjacency eigenvalue `adjSecondLargestEigenvalue`.
* **Simplicial complex Cheeger constant** (`Definition 1.1`): `facesOfDim`, `faceDegree`,
  `vertexCodimOneDegree` ($\delta(v)$), `minVertexCodimOneDegree` ($\delta_{\min}$),
  `crossingFaces` ($F(A, V \setminus A)$), `simplicialCutRatio`, and `simplicialCheegerConst`
  ($H(X)$).
* **Embedded graph**: `EmbeddedVertex` ($W$), `embeddedGraph`, codimension-one regularity
  `IsCodimOneRegular` (constant degree $D$), and regularity of the embedded graph (`n * D`).
-/

public section

namespace Papers.arxiv_2309_11785

open SimpleGraph

/-! ### Graph Cheeger Constant (Section 2, Definition 2.1) -/

/-- Cut ratio `|V| * |E(A, V \ A)| / (|A| * |V \ A|)` for a subset `A` of vertices of `G`. -/
noncomputable def graphCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℝ :=
  ((Fintype.card V : ℝ) * ((G.edgeBoundaryFinset A).card : ℝ)) /
    ((A.card : ℝ) * (Aᶜ.card : ℝ))

/-- Definitional equation for `graphCutRatio`. -/
theorem graphCutRatio_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    graphCutRatio G A =
      ((Fintype.card V : ℝ) * ((G.edgeBoundaryFinset A).card : ℝ)) /
        ((A.card : ℝ) * (Aᶜ.card : ℝ)) := by
  unfold graphCutRatio
  rfl

/-- `graphCutRatio` is nonnegative. -/
theorem graphCutRatio_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    0 ≤ graphCutRatio G A := by
  rw [graphCutRatio_def]
  positivity

/-- `graphCutRatio` is invariant under taking complements. -/
theorem graphCutRatio_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    graphCutRatio G Aᶜ = graphCutRatio G A := by
  simp only [graphCutRatio_def, SimpleGraph.edgeBoundaryFinset_compl, compl_compl, mul_comm]

/-- **Definition 2.1**: the Cheeger constant
`h(G) = min_{0 < |A| < |V|} |V| * |E(A, V \ A)| / (|A| * |V \ A|)` of a finite graph `G`. -/
noncomputable def graphCheegerConst {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact if 2 ≤ Fintype.card V then
    sInf ((fun A ↦ graphCutRatio G A) '' {A : Finset V | 0 < A.card ∧ A.card < Fintype.card V})
  else 0

/-- Definitional equation for `graphCheegerConst` with explicit decidability instances. -/
theorem graphCheegerConst_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphCheegerConst G =
      if 2 ≤ Fintype.card V then
        sInf ((fun A ↦ graphCutRatio G A) '' {A : Finset V | 0 < A.card ∧ A.card < Fintype.card V})
      else 0 := by
  unfold graphCheegerConst
  congr!

/-- The set of cut ratios of nonempty proper subsets is nonempty when `2 ≤ |V|`. -/
private theorem graphCutRatio_image_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ((fun A ↦ graphCutRatio G A) ''
      {A : Finset V | 0 < A.card ∧ A.card < Fintype.card V}).Nonempty := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨graphCutRatio G {v}, {v}, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, Finset.card_singleton]
  omega

/-- `graphCheegerConst G` is always nonnegative. -/
theorem graphCheegerConst_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ graphCheegerConst G := by
  classical
  rw [graphCheegerConst_def]
  split_ifs with hV
  · exact Real.sInf_nonneg fun r ⟨A, _, hr⟩ ↦ hr ▸ graphCutRatio_nonneg G A
  · exact le_rfl

/-- `graphCheegerConst G` is at most `graphCutRatio G A` for every nonempty proper subset `A`. -/
theorem graphCheegerConst_le_graphCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V) :
    graphCheegerConst G ≤ graphCutRatio G A := by
  have hV : 2 ≤ Fintype.card V := by omega
  rw [graphCheegerConst_def]
  simp only [hV, ↓reduceIte]
  apply csInf_le
  · exact ⟨0, fun r ⟨B, _, hr⟩ ↦ hr ▸ graphCutRatio_nonneg G B⟩
  · exact ⟨A, ⟨hA_pos, hA_lt⟩, rfl⟩

/-- If `c ≤ graphCutRatio G A` for every nonempty proper subset `A` (and `2 ≤ |V|`), then
`c ≤ graphCheegerConst G`. -/
theorem le_graphCheegerConst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {c : ℝ}
    (hc : ∀ A : Finset V, 0 < A.card → A.card < Fintype.card V → c ≤ graphCutRatio G A) :
    c ≤ graphCheegerConst G := by
  rw [graphCheegerConst_def]
  simp only [hV, ↓reduceIte]
  exact le_csInf (graphCutRatio_image_nonempty G hV) fun r ⟨A, ⟨h1, h2⟩, hr⟩ ↦ hr ▸ hc A h1 h2

/-- When `2 ≤ |V|`, the minimum defining `graphCheegerConst G` is attained by some nonempty proper
subset `A`. -/
theorem exists_minimizer_graphCheegerConst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ∃ A : Finset V, 0 < A.card ∧ A.card < Fintype.card V ∧
      graphCutRatio G A = graphCheegerConst G := by
  let S : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V ↦ 0 < A.card ∧ A.card < Fintype.card V
  have hSne : S.Nonempty := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [Finset.card_singleton]
    omega
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image S (graphCutRatio G) hSne
  rcases (Finset.mem_filter.mp hA_mem).2 with ⟨h1, h2⟩
  refine ⟨A, h1, h2, le_antisymm ?_ (graphCheegerConst_le_graphCutRatio G h1 h2)⟩
  exact le_graphCheegerConst G hV fun B hB1 hB2 ↦
    hA_min B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1, hB2⟩)

/-- Edge-expansion ratio `|E(A, V \ A)| / |A|` (Hoory–Linial–Wigderson). -/
noncomputable def hlwCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℝ :=
  ((G.edgeBoundaryFinset A).card : ℝ) / (A.card : ℝ)

/-- Definitional equation for `hlwCutRatio`. -/
theorem hlwCutRatio_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    hlwCutRatio G A = ((G.edgeBoundaryFinset A).card : ℝ) / (A.card : ℝ) := by
  unfold hlwCutRatio
  rfl

/-- Hoory–Linial–Wigderson edge-expansion constant
`φ(G) = min_{0 < |A| ≤ |V|/2} |E(A, V \ A)| / |A|`. -/
noncomputable def hlwExpansionConst {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact if 2 ≤ Fintype.card V then
    sInf ((fun A ↦ hlwCutRatio G A) ''
      {A : Finset V | 0 < A.card ∧ 2 * A.card ≤ Fintype.card V})
  else 0

/-- Definitional equation for `hlwExpansionConst`. -/
theorem hlwExpansionConst_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hlwExpansionConst G =
      if 2 ≤ Fintype.card V then
        sInf ((fun A ↦ hlwCutRatio G A) ''
          {A : Finset V | 0 < A.card ∧ 2 * A.card ≤ Fintype.card V})
      else 0 := by
  unfold hlwExpansionConst
  congr!

/-- The second largest eigenvalue `λ` of the adjacency matrix of a finite graph `G`. -/
noncomputable def adjSecondLargestEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact Matrix.secondLargestEigenvalue
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ)))

/-- Definitional equation for `adjSecondLargestEigenvalue` when `2 ≤ |V|`. -/
theorem adjSecondLargestEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    adjSecondLargestEigenvalue G =
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues₀
        ⟨1, hV⟩ := by
  let A1 : Matrix V V ℝ := @SimpleGraph.adjMatrix ℝ V G (Classical.decRel G.Adj) _ _
  have hA1 : A1.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (@SimpleGraph.isSymm_adjMatrix ℝ V G (Classical.decRel G.Adj) _ _)
  have hdef : adjSecondLargestEigenvalue G =
      @Matrix.IsHermitian.eigenvalues₀ ℝ _ V _ A1 (Classical.decEq V) hA1 ⟨1, hV⟩ := by
    unfold adjSecondLargestEigenvalue
    rw [@Matrix.secondLargestEigenvalue_def V _ (Classical.decEq V) A1 hA1]
    simp only [hV, ↓reduceDIte]
  rw [hdef]
  let hA2 := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  have hmat : A1 = G.adjMatrix ℝ := by
    ext u v
    simp only [A1, SimpleGraph.adjMatrix_apply]
    split_ifs <;> rfl
  have hlist :
      List.ofFn (@Matrix.IsHermitian.eigenvalues₀ ℝ _ V _ A1 (Classical.decEq V) hA1) =
        List.ofFn hA2.eigenvalues₀ := by
    rw [← @Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀ ℝ _ V _ A1
        (Classical.decEq V) hA1,
      ← hA2.sort_roots_charpoly_eq_eigenvalues₀, hmat]
    congr!
  have hget := congr_arg (fun l : List ℝ ↦ l[1]?) hlist
  have h1 : 1 < Fintype.card V := by omega
  simp only [List.getElem?_ofFn, h1, ↓reduceDIte] at hget
  exact Option.some.inj hget

/-- The second largest adjacency eigenvalue is invariant under graph isomorphisms. -/
theorem adjSecondLargestEigenvalue_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    adjSecondLargestEigenvalue G = adjSecondLargestEigenvalue H := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  by_cases hV : 2 ≤ Fintype.card V
  · have hW : 2 ≤ Fintype.card W := hcard ▸ hV
    rw [adjSecondLargestEigenvalue_def G hV, adjSecondLargestEigenvalue_def H hW]
    let hAG := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    let hAH := Matrix.isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix (α := ℝ))
    have hmat : H.adjMatrix ℝ = (G.adjMatrix ℝ).submatrix e.symm e.symm := by
      ext u v
      simp only [SimpleGraph.adjMatrix_apply, Matrix.submatrix_apply]
      rw [e.symm.map_adj_iff]
    have hchar : (H.adjMatrix ℝ).charpoly = (G.adjMatrix ℝ).charpoly := by
      rw [hmat]
      exact Matrix.charpoly_reindex e.toEquiv (G.adjMatrix ℝ)
    have hlist :
        List.ofFn hAH.eigenvalues₀ = List.ofFn hAG.eigenvalues₀ := by
      rw [← hAH.sort_roots_charpoly_eq_eigenvalues₀,
        ← hAG.sort_roots_charpoly_eq_eigenvalues₀, hchar]
    have hget := congr_arg (fun l : List ℝ ↦ l[1]?) hlist
    have h1V : 1 < Fintype.card V := by omega
    have h1W : 1 < Fintype.card W := by omega
    simp only [List.getElem?_ofFn, h1W, h1V, ↓reduceDIte] at hget
    exact (Option.some.inj hget).symm
  · have hW : ¬ 2 ≤ Fintype.card W := by omega
    unfold adjSecondLargestEigenvalue
    rw [Matrix.secondLargestEigenvalue_def, Matrix.secondLargestEigenvalue_def]
    simp only [hV, hW, ↓reduceDIte]

/-! ### Simplicial Complex Notions (Sections 1–2, Definition 1.1) -/

/-- The finite set of `j`-dimensional faces (cardinality `j + 1`) of a finite abstract simplicial
complex `X`. -/
noncomputable def facesOfDim {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (j : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun σ : Finset V ↦ σ ∈ X ∧ σ.card = j + 1

/-- Membership characterization for `facesOfDim`. -/
@[simp]
theorem mem_facesOfDim {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {j : ℕ} {σ : Finset V} :
    σ ∈ facesOfDim X j ↔ σ ∈ X ∧ σ.card = j + 1 := by
  classical
  simp [facesOfDim]

/-- The degree `deg(σ)` of a face `σ` in `X`: the number of faces of dimension `dim(σ) + 1`
containing `σ`. -/
noncomputable def faceDegree {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (σ : Finset V) : ℕ := by
  classical
  exact ((facesOfDim X σ.card).filter fun τ : Finset V ↦ σ ⊆ τ).card

/-- Definitional equation for `faceDegree`. -/
theorem faceDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (σ : Finset V) :
    faceDegree X σ = ((facesOfDim X σ.card).filter fun τ : Finset V ↦ σ ⊆ τ).card := by
  unfold faceDegree
  congr!

/-- Predicate asserting that every `(n - 1)`-face of `X` has constant degree `D` (is contained in
exactly `D` `n`-faces). -/
def IsCodimOneRegular {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n D : ℕ) : Prop :=
  ∀ σ ∈ facesOfDim X (n - 1), faceDegree X σ = D

/-- Characterization of `IsCodimOneRegular`. -/
theorem isCodimOneRegular_iff {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {n D : ℕ} :
    IsCodimOneRegular X n D ↔ ∀ σ ∈ facesOfDim X (n - 1), faceDegree X σ = D := Iff.rfl

/-- `δ(v)`: the number of `(n - 1)`-faces of `X` containing vertex `v`. -/
noncomputable def vertexCodimOneDegree {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (v : V) : ℕ := by
  classical
  exact ((facesOfDim X (n - 1)).filter fun σ ↦ v ∈ σ).card

/-- Definitional equation for `vertexCodimOneDegree`. -/
theorem vertexCodimOneDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (v : V) :
    vertexCodimOneDegree X n v = ((facesOfDim X (n - 1)).filter fun σ ↦ v ∈ σ).card := by
  unfold vertexCodimOneDegree
  congr!

/-- `δ_min = min_{v ∈ V} δ(v)`: the minimum number of `(n - 1)`-faces containing a vertex of `X`. -/
noncomputable def minVertexCodimOneDegree {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.inf' h (vertexCodimOneDegree X n)
  else 0

/-- `δ_min ≤ δ(v)` for every vertex `v ∈ V`. -/
theorem minVertexCodimOneDegree_le {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (v : V) :
    minVertexCodimOneDegree X n ≤ vertexCodimOneDegree X n v := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  rw [minVertexCodimOneDegree]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (vertexCodimOneDegree X n) (Finset.mem_univ v)

/-- If `c ≤ δ(v)` for all `v ∈ V` and `V` is nonempty, then `c ≤ δ_min`. -/
theorem le_minVertexCodimOneDegree {V : Type*} [Fintype V] [Nonempty V]
    (X : AbstractSimplicialComplex V) (n c : ℕ)
    (hc : ∀ v : V, c ≤ vertexCodimOneDegree X n v) :
    c ≤ minVertexCodimOneDegree X n := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [minVertexCodimOneDegree]
  simp only [hne, ↓reduceDIte]
  exact (Finset.le_inf'_iff _ _).mpr fun v _ ↦ hc v

/-- For a `2`-dimensional simplicial complex, `δ(v)` equals the degree of `v` in the `1`-skeleton
(Section 2 remark). -/
theorem vertexCodimOneDegree_two_eq_degree {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) [DecidableRel X.oneSkeleton.Adj] (v : V) :
    vertexCodimOneDegree X 2 v = X.oneSkeleton.degree v := by
  classical
  rw [vertexCodimOneDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun u _ ↦ ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    have hadj : X.oneSkeleton.Adj v u := (SimpleGraph.mem_neighborFinset X.oneSkeleton v u).mp hu
    have ⟨hne, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj
    refine Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr ⟨hmem, ?_⟩, by simp⟩
    rw [Finset.card_pair hne]
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : v ≠ u₁ := ((SimpleGraph.mem_neighborFinset X.oneSkeleton v u₁).mp hu₁).ne
    have hu1_in : u₁ ∈ ({v, u₂} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in
    exact hu1_in.resolve_left h1.symm
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσ_face, hv_in⟩
    rcases mem_facesOfDim.mp hσ_face with ⟨hσ_mem, hσ_card⟩
    have herase_card : (σ.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv_in, hσ_card]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase_card
    have hu_in_erase : u ∈ σ.erase v := by rw [hu_eq]; simp
    have hne : u ≠ v := (Finset.mem_erase.mp hu_in_erase).1
    have hσ_eq : ({v, u} : Finset V) = σ := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [hv_in]
      · simp only [Finset.mem_insert, Finset.mem_singleton, hxv, false_or]
        have : x ∈ σ.erase v ↔ x = u := by rw [hu_eq, Finset.mem_singleton]
        rw [← this, Finset.mem_erase]
        exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hxv, hx⟩⟩
    refine ⟨u, (SimpleGraph.mem_neighborFinset X.oneSkeleton v u).mpr ?_, hσ_eq⟩
    exact AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hne.symm, hσ_eq.symm ▸ hσ_mem⟩

/-- `F(A, V \ A)`: the set of `n`-faces of `X` containing at least one vertex in `A` and at least
one vertex in `V \ A`. -/
noncomputable def crossingFaces {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (A : Finset V) : Finset (Finset V) :=
  (facesOfDim X n).filter fun ρ ↦ (∃ u ∈ ρ, u ∈ A) ∧ (∃ v ∈ ρ, v ∉ A)

/-- Membership characterization for `crossingFaces`. -/
@[simp]
theorem mem_crossingFaces {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V} {n : ℕ} {A ρ : Finset V} :
    ρ ∈ crossingFaces X n A ↔
      ρ ∈ facesOfDim X n ∧ (∃ u ∈ ρ, u ∈ A) ∧ (∃ v ∈ ρ, v ∉ A) := by
  simp [crossingFaces]

/-- `F(V \ A, A) = F(A, V \ A)`. -/
theorem crossingFaces_compl {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (A : Finset V) :
    crossingFaces X n Aᶜ = crossingFaces X n A := by
  ext ρ
  simp only [mem_crossingFaces, Finset.mem_compl]
  tauto

/-- Simplicial cut ratio `|V| * |F(A, V \ A)| / (|A| * |V \ A|)` (Definition 1.1). -/
noncomputable def simplicialCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (A : Finset V) : ℝ :=
  ((Fintype.card V : ℝ) * ((crossingFaces X n A).card : ℝ)) /
    ((A.card : ℝ) * (Aᶜ.card : ℝ))

/-- Definitional equation for `simplicialCutRatio`. -/
theorem simplicialCutRatio_def {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (A : Finset V) :
    simplicialCutRatio X n A =
      ((Fintype.card V : ℝ) * ((crossingFaces X n A).card : ℝ)) /
        ((A.card : ℝ) * (Aᶜ.card : ℝ)) := by
  unfold simplicialCutRatio
  rfl

/-- `simplicialCutRatio` is nonnegative. -/
theorem simplicialCutRatio_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (A : Finset V) :
    0 ≤ simplicialCutRatio X n A := by
  rw [simplicialCutRatio_def]
  positivity

/-- `simplicialCutRatio` is invariant under complementation. -/
theorem simplicialCutRatio_compl {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (A : Finset V) :
    simplicialCutRatio X n Aᶜ = simplicialCutRatio X n A := by
  simp only [simplicialCutRatio_def, crossingFaces_compl, compl_compl, mul_comm]

/-- **Definition 1.1**: the Cheeger-type constant
`H(X) = min_{0 < |A| < |V|} |V| * |F(A, V \ A)| / (|A| * |V \ A|)` of a finite `n`-dimensional
simplicial complex `X`. -/
noncomputable def simplicialCheegerConst {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) : ℝ := by
  classical
  exact if 2 ≤ Fintype.card V then
    sInf ((fun A ↦ simplicialCutRatio X n A) ''
      {A : Finset V | 0 < A.card ∧ A.card < Fintype.card V})
  else 0

/-- Definitional equation for `simplicialCheegerConst`. -/
theorem simplicialCheegerConst_def {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) :
    simplicialCheegerConst X n =
      if 2 ≤ Fintype.card V then
        sInf ((fun A ↦ simplicialCutRatio X n A) ''
          {A : Finset V | 0 < A.card ∧ A.card < Fintype.card V})
      else 0 := by
  unfold simplicialCheegerConst
  congr!

private theorem simplicialCutRatio_image_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (hV : 2 ≤ Fintype.card V) :
    ((fun A ↦ simplicialCutRatio X n A) ''
      {A : Finset V | 0 < A.card ∧ A.card < Fintype.card V}).Nonempty := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨simplicialCutRatio X n {v}, {v}, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, Finset.card_singleton]
  omega

/-- `simplicialCheegerConst X n` is nonnegative. -/
theorem simplicialCheegerConst_nonneg {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) :
    0 ≤ simplicialCheegerConst X n := by
  classical
  rw [simplicialCheegerConst_def]
  split_ifs with hV
  · exact Real.sInf_nonneg fun r ⟨A, _, hr⟩ ↦ hr ▸ simplicialCutRatio_nonneg X n A
  · exact le_rfl

/-- `H(X)` is at most `simplicialCutRatio X n A` for every nonempty proper subset `A`. -/
theorem simplicialCheegerConst_le_simplicialCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) {A : Finset V}
    (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V) :
    simplicialCheegerConst X n ≤ simplicialCutRatio X n A := by
  have hV : 2 ≤ Fintype.card V := by omega
  rw [simplicialCheegerConst_def]
  simp only [hV, ↓reduceIte]
  apply csInf_le
  · exact ⟨0, fun r ⟨B, _, hr⟩ ↦ hr ▸ simplicialCutRatio_nonneg X n B⟩
  · exact ⟨A, ⟨hA_pos, hA_lt⟩, rfl⟩

/-- If `c ≤ simplicialCutRatio X n A` for every nonempty proper `A` (and `2 ≤ |V|`), then
`c ≤ H(X)`. -/
theorem le_simplicialCheegerConst {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (hV : 2 ≤ Fintype.card V) {c : ℝ}
    (hc : ∀ A : Finset V, 0 < A.card → A.card < Fintype.card V → c ≤ simplicialCutRatio X n A) :
    c ≤ simplicialCheegerConst X n := by
  rw [simplicialCheegerConst_def]
  simp only [hV, ↓reduceIte]
  exact le_csInf (simplicialCutRatio_image_nonempty X n hV) fun r ⟨A, ⟨h1, h2⟩, hr⟩ ↦
    hr ▸ hc A h1 h2

/-- When `2 ≤ |V|`, the minimum defining `H(X)` is attained by some nonempty proper subset `A`. -/
theorem exists_minimizer_simplicialCheegerConst {V : Type*} [Fintype V] [DecidableEq V]
    (X : AbstractSimplicialComplex V) (n : ℕ) (hV : 2 ≤ Fintype.card V) :
    ∃ A : Finset V, 0 < A.card ∧ A.card < Fintype.card V ∧
      simplicialCutRatio X n A = simplicialCheegerConst X n := by
  let S : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V ↦ 0 < A.card ∧ A.card < Fintype.card V
  have hSne : S.Nonempty := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [Finset.card_singleton]
    omega
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image S (simplicialCutRatio X n) hSne
  rcases (Finset.mem_filter.mp hA_mem).2 with ⟨h1, h2⟩
  refine ⟨A, h1, h2, le_antisymm ?_ (simplicialCheegerConst_le_simplicialCutRatio X n h1 h2)⟩
  exact le_simplicialCheegerConst X n hV fun B hB1 hB2 ↦
    hA_min B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1, hB2⟩)

/-! ### Embedded Graph (Sections 1–2) -/

/-- The vertex set `W` of the embedded graph of `X`: the `(n - 1)`-faces of `X`. -/
abbrev EmbeddedVertex {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) : Type _ :=
  {σ : Finset V // σ ∈ facesOfDim X (n - 1)}

/-- The embedded graph of an `n`-dimensional simplicial complex `X`: its vertices are the
`(n - 1)`-faces of `X`, and two distinct `(n - 1)`-faces are adjacent iff they are both contained
in a common `n`-face of `X`. -/
noncomputable def embeddedGraph {V : Type*} [Fintype V]
    (X : AbstractSimplicialComplex V) (n : ℕ) : SimpleGraph (EmbeddedVertex X n) where
  Adj σ τ := σ ≠ τ ∧ ∃ ρ ∈ facesOfDim X n, σ.1 ⊆ ρ ∧ τ.1 ⊆ ρ
  symm := ⟨fun _ _ ⟨hne, ρ, hρ, h1, h2⟩ ↦ ⟨hne.symm, ρ, hρ, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `embeddedGraph`. -/
@[simp]
theorem embeddedGraph_adj {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {n : ℕ} {σ τ : EmbeddedVertex X n} :
    (embeddedGraph X n).Adj σ τ ↔ σ ≠ τ ∧ ∃ ρ ∈ facesOfDim X n, σ.1 ⊆ ρ ∧ τ.1 ⊆ ρ := by
  unfold embeddedGraph
  rfl

/-- Two distinct `(n - 1)`-faces contained in an `n`-face `ρ` uniquely determine `ρ` as their
union. -/
theorem unique_coface_of_embeddedGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 1 ≤ n)
    {σ τ : EmbeddedVertex X n} (hne : σ ≠ τ) {ρ : Finset V}
    (hρ : ρ ∈ facesOfDim X n) (hσ : σ.1 ⊆ ρ) (hτ : τ.1 ⊆ ρ) :
    ρ = σ.1 ∪ τ.1 := by
  have hsub : σ.1 ∪ τ.1 ⊆ ρ := Finset.union_subset hσ hτ
  have hσ_card : σ.1.card = n := by
    have := (mem_facesOfDim.mp σ.2).2; omega
  have hτ_card : τ.1.card = n := by
    have := (mem_facesOfDim.mp τ.2).2; omega
  have hρ_card : ρ.card = n + 1 := (mem_facesOfDim.mp hρ).2
  have hssub : σ.1 ⊂ σ.1 ∪ τ.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro heq
    have hτ_sub : τ.1 ⊆ σ.1 := by rw [heq]; exact Finset.subset_union_right
    have heq_val : τ.1 = σ.1 := Finset.eq_of_subset_of_card_le hτ_sub (by omega)
    exact hne (Subtype.ext heq_val.symm)
  have hlt : σ.1.card < (σ.1 ∪ τ.1).card := Finset.card_lt_card hssub
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Adjacency in `embeddedGraph X n` is equivalent to `σ ≠ τ` and `σ ∪ τ` being an `n`-face. -/
theorem embeddedGraph_adj_iff_union_mem {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 1 ≤ n) {σ τ : EmbeddedVertex X n} :
    (embeddedGraph X n).Adj σ τ ↔ σ ≠ τ ∧ σ.1 ∪ τ.1 ∈ facesOfDim X n := by
  constructor
  · rintro ⟨hne, ρ, hρ, hσ, hτ⟩
    rw [← unique_coface_of_embeddedGraph_adj hn hne hρ hσ hτ]
    exact ⟨hne, hρ⟩
  · rintro ⟨hne, hunion⟩
    exact ⟨hne, σ.1 ∪ τ.1, hunion, Finset.subset_union_left, Finset.subset_union_right⟩

/-- If every `(n - 1)`-face of `X` has degree `D`, then the embedded graph is `(n * D)`-regular
(Section 2, line 148). -/
theorem isRegularOfDegree_embeddedGraph {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {n D : ℕ} (hn : 1 ≤ n)
    (hreg : IsCodimOneRegular X n D) [DecidableRel (embeddedGraph X n).Adj] :
    (embeddedGraph X n).IsRegularOfDegree (n * D) := by
  classical
  intro σ
  have hσ_card : σ.1.card = n := by
    have := (mem_facesOfDim.mp σ.2).2; omega
  have hdeg : faceDegree X σ.1 = D := hreg σ.1 σ.2
  let cofaces : Finset (Finset V) := (facesOfDim X σ.1.card).filter fun ρ ↦ σ.1 ⊆ ρ
  have hcof_card : cofaces.card = D := by
    simpa [cofaces, faceDegree_def] using hdeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hprod : (cofaces ×ˢ σ.1).card = n * D := by
    rw [Finset.card_product, hcof_card, hσ_card, mul_comm]
  rw [← hprod]
  symm
  refine Finset.card_bij
    (fun p hp ↦ (⟨p.1.erase p.2, by
      have hp1 : p.1 ∈ cofaces := (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∈ σ.1 := (Finset.mem_product.mp hp).2
      rcases Finset.mem_filter.mp hp1 with ⟨hρ_face, hσ_sub⟩
      rcases mem_facesOfDim.mp hρ_face with ⟨hρ_mem, hρ_card⟩
      have hcard : (p.1.erase p.2).card = n := by
        rw [Finset.card_erase_of_mem (hσ_sub hp2), hρ_card, hσ_card]; omega
      refine mem_facesOfDim.mpr ⟨?_, by omega⟩
      exact (X.isRelLowerSet_faces hρ_mem).2 (Finset.erase_subset p.2 p.1)
        (Finset.card_pos.mp (by omega))
    ⟩ : EmbeddedVertex X n)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hρ_face, hσ_sub⟩
    rcases mem_facesOfDim.mp hρ_face with ⟨hρ_mem, hρ_card⟩
    rw [SimpleGraph.mem_neighborFinset, embeddedGraph_adj]
    refine ⟨?_, p.1, mem_facesOfDim.mpr ⟨hρ_mem, by omega⟩, hσ_sub, Finset.erase_subset p.2 p.1⟩
    intro heq
    have hval : σ.1 = p.1.erase p.2 := congr_arg Subtype.val heq
    have : p.2 ∈ p.1.erase p.2 := hval ▸ hp2
    exact (Finset.mem_erase.mp this).1 rfl
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1_cof, h1_u⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2_cof, h2_u⟩
    rcases Finset.mem_filter.mp h1_cof with ⟨hρ1_face, hσ_sub1⟩
    rcases Finset.mem_filter.mp h2_cof with ⟨hρ2_face, hσ_sub2⟩
    rcases mem_facesOfDim.mp hρ1_face with ⟨hρ1_mem, hρ1_card⟩
    rcases mem_facesOfDim.mp hρ2_face with ⟨hρ2_mem, hρ2_card⟩
    have herase_eq : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congr_arg Subtype.val heq
    have hne1 : σ ≠ ⟨p₁.1.erase p₁.2, by
        have hc : (p₁.1.erase p₁.2).card = n := by
          rw [Finset.card_erase_of_mem (hσ_sub1 h1_u), hρ1_card, hσ_card]; omega
        refine mem_facesOfDim.mpr ⟨(X.isRelLowerSet_faces hρ1_mem).2 (Finset.erase_subset _ _)
          (Finset.card_pos.mp (by omega)), by omega⟩⟩ := by
      intro h
      have hval : σ.1 = p₁.1.erase p₁.2 := congr_arg Subtype.val h
      have : p₁.2 ∈ p₁.1.erase p₁.2 := hval ▸ h1_u
      exact (Finset.mem_erase.mp this).1 rfl
    have hρ1_eq : p₁.1 = σ.1 ∪ p₁.1.erase p₁.2 :=
      unique_coface_of_embeddedGraph_adj hn hne1
        (mem_facesOfDim.mpr ⟨hρ1_mem, by omega⟩) hσ_sub1 (Finset.erase_subset _ _)
    have hne2 : σ ≠ ⟨p₂.1.erase p₂.2, by
        have hc : (p₂.1.erase p₂.2).card = n := by
          rw [Finset.card_erase_of_mem (hσ_sub2 h2_u), hρ2_card, hσ_card]; omega
        refine mem_facesOfDim.mpr ⟨(X.isRelLowerSet_faces hρ2_mem).2 (Finset.erase_subset _ _)
          (Finset.card_pos.mp (by omega)), by omega⟩⟩ := by
      intro h
      have hval : σ.1 = p₂.1.erase p₂.2 := congr_arg Subtype.val h
      have : p₂.2 ∈ p₂.1.erase p₂.2 := hval ▸ h2_u
      exact (Finset.mem_erase.mp this).1 rfl
    have hρ2_eq : p₂.1 = σ.1 ∪ p₂.1.erase p₂.2 :=
      unique_coface_of_embeddedGraph_adj hn hne2
        (mem_facesOfDim.mpr ⟨hρ2_mem, by omega⟩) hσ_sub2 (Finset.erase_subset _ _)
    have hp1_eq : p₁.1 = p₂.1 := by rw [hρ1_eq, hρ2_eq, herase_eq]
    have hp2_eq : p₁.2 = p₂.2 := by
      by_contra hne
      have : p₁.2 ∈ p₂.1.erase p₂.2 := Finset.mem_erase.mpr ⟨hne, hp1_eq ▸ hσ_sub1 h1_u⟩
      rw [← herase_eq] at this
      exact (Finset.mem_erase.mp this).1 rfl
    exact Prod.ext hp1_eq hp2_eq
  · intro τ hτ
    have hadj : (embeddedGraph X n).Adj σ τ :=
      (SimpleGraph.mem_neighborFinset (embeddedGraph X n) σ τ).mp hτ
    rcases (embeddedGraph_adj_iff_union_mem hn).mp hadj with ⟨_, hunion⟩
    rcases mem_facesOfDim.mp hunion with ⟨hunion_mem, hunion_card⟩
    have hτ_card : τ.1.card = n := by
      have := (mem_facesOfDim.mp τ.2).2; omega
    have hsdiff_card : ((σ.1 ∪ τ.1) \ τ.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.subset_union_right, hunion_card, hτ_card]; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hu_in : u ∈ (σ.1 ∪ τ.1) \ τ.1 := by rw [hu_eq]; simp
    have hu_union : u ∈ σ.1 ∪ τ.1 := (Finset.mem_sdiff.mp hu_in).1
    have hu_not_τ : u ∉ τ.1 := (Finset.mem_sdiff.mp hu_in).2
    have hu_σ : u ∈ σ.1 := (Finset.mem_union.mp hu_union).resolve_right hu_not_τ
    have hcof : σ.1 ∪ τ.1 ∈ cofaces :=
      Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr ⟨hunion_mem, by omega⟩, Finset.subset_union_left⟩
    refine ⟨(σ.1 ∪ τ.1, u), Finset.mem_product.mpr ⟨hcof, hu_σ⟩, ?_⟩
    apply Subtype.ext
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [hu_not_τ]
    · simp only [Finset.mem_erase, hxu, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro hx
        by_contra hx_not
        have : x ∈ (σ.1 ∪ τ.1) \ τ.1 := Finset.mem_sdiff.mpr ⟨hx, hx_not⟩
        rw [hu_eq, Finset.mem_singleton] at this
        exact hxu this
      · intro hx
        exact Finset.subset_union_right hx

/-! ### Positivity and Non-degeneracy under Purity and Connectivity -/

/-- A nonempty pure `n`-dimensional abstract simplicial complex has at least `n + 1` vertices. -/
theorem le_card_of_isPure {V : Type*} [Fintype V] [Nonempty V]
    {X : AbstractSimplicialComplex V} {n : ℕ}
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n) :
    n + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : ({v} : Finset V) ∈ X.toPreAbstractSimplicialComplex := X.singleton_mem v
  obtain ⟨ρ, _, _, hρ_card⟩ := hpure.exists_coface hv
  calc n + 1 = ρ.card := hρ_card.symm
    _ ≤ Fintype.card V := Finset.card_le_univ ρ

/-- Every vertex of a pure `n`-dimensional simplicial complex (`1 ≤ n`) is contained in at least
`n` distinct `(n - 1)`-faces. -/
theorem le_vertexCodimOneDegree_of_isPure {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 1 ≤ n)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n) (v : V) :
    n ≤ vertexCodimOneDegree X n v := by
  classical
  have hv : ({v} : Finset V) ∈ X.toPreAbstractSimplicialComplex := X.singleton_mem v
  obtain ⟨ρ, hρ_mem, hv_sub, hρ_card⟩ := hpure.exists_coface hv
  have hv_in : v ∈ ρ := Finset.singleton_subset_iff.mp hv_sub
  rw [vertexCodimOneDegree_def]
  have hsub : (ρ.erase v).image (fun u ↦ ρ.erase u) ⊆
      (facesOfDim X (n - 1)).filter (fun σ ↦ v ∈ σ) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨u, hu, rfl⟩
    have hu_in : u ∈ ρ := Finset.mem_of_mem_erase hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    refine Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr ⟨?_, ?_⟩, ?_⟩
    · have hne : (ρ.erase u).Nonempty := ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv_in⟩⟩
      exact (X.isRelLowerSet_faces hρ_mem).2 (Finset.erase_subset u ρ) hne
    · rw [Finset.card_erase_of_mem hu_in, hρ_card]; omega
    · exact Finset.mem_erase.mpr ⟨huv.symm, hv_in⟩
  calc n = (ρ.erase v).card := by rw [Finset.card_erase_of_mem hv_in, hρ_card]; omega
    _ = ((ρ.erase v).image (fun u ↦ ρ.erase u)).card := by
        symm
        refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
        have h1 : u₁ ∈ ρ := Finset.mem_of_mem_erase hu₁
        by_contra hne
        have : u₁ ∈ ρ.erase u₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
        rw [← heq] at this
        exact (Finset.mem_erase.mp this).1 rfl
    _ ≤ ((facesOfDim X (n - 1)).filter (fun σ ↦ v ∈ σ)).card := Finset.card_le_card hsub

/-- In a nonempty pure `n`-dimensional simplicial complex (`1 ≤ n`), `n ≤ δ_min`. -/
theorem le_minVertexCodimOneDegree_of_isPure {V : Type*} [Fintype V] [Nonempty V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 1 ≤ n)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n) :
    n ≤ minVertexCodimOneDegree X n :=
  le_minVertexCodimOneDegree X n n fun v ↦ le_vertexCodimOneDegree_of_isPure hn hpure v

/-- A nonempty pure `n`-dimensional simplicial complex (`1 ≤ n`) has at least `n + 1`
`(n - 1)`-faces. -/
theorem le_card_embeddedVertex_of_isPure {V : Type*} [Fintype V] [Nonempty V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 1 ≤ n)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n) :
    n + 1 ≤ Fintype.card (EmbeddedVertex X n) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨ρ, hρ_mem, _, hρ_card⟩ := hpure.exists_coface (X.singleton_mem v)
  rw [Fintype.card_coe]
  have hsub : ρ.image (fun u ↦ ρ.erase u) ⊆ facesOfDim X (n - 1) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨u, hu, rfl⟩
    have hcard : (ρ.erase u).card = n := by rw [Finset.card_erase_of_mem hu, hρ_card]; omega
    refine mem_facesOfDim.mpr ⟨?_, by omega⟩
    have hne : (ρ.erase u).Nonempty := Finset.card_pos.mp (by omega)
    exact (X.isRelLowerSet_faces hρ_mem).2 (Finset.erase_subset u ρ) hne
  calc n + 1 = ρ.card := hρ_card.symm
    _ = (ρ.image (fun u ↦ ρ.erase u)).card := by
        symm
        refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
        by_contra hne
        have : u₁ ∈ ρ.erase u₂ := Finset.mem_erase.mpr ⟨hne, hu₁⟩
        rw [← heq] at this
        exact (Finset.mem_erase.mp this).1 rfl
    _ ≤ (facesOfDim X (n - 1)).card := Finset.card_le_card hsub

/-- Every `(n - 1)`-face in a nonempty pure `n`-dimensional codimension-one `D`-regular simplicial
complex (`1 ≤ n`) has degree `D ≥ 1`. -/
theorem one_le_of_isCodimOneRegular_of_isPure {V : Type*} [Fintype V] [Nonempty V]
    {X : AbstractSimplicialComplex V} {n D : ℕ} (hn : 1 ≤ n)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n)
    (hreg : IsCodimOneRegular X n D) :
    1 ≤ D := by
  classical
  have hW_pos : 0 < Fintype.card (EmbeddedVertex X n) :=
    lt_of_lt_of_le (by omega) (le_card_embeddedVertex_of_isPure hn hpure)
  obtain ⟨⟨σ, hσ⟩⟩ := Fintype.card_pos_iff.mp hW_pos
  have hσ_mem : σ ∈ X := (mem_facesOfDim.mp hσ).1
  have hσ_card : σ.card = n := by have := (mem_facesOfDim.mp hσ).2; omega
  obtain ⟨ρ, hρ_mem, hσ_sub, hρ_card⟩ := hpure.exists_coface hσ_mem
  rw [← hreg σ hσ, faceDegree_def]
  exact Finset.card_pos.mpr ⟨ρ, Finset.mem_filter.mpr
    ⟨mem_facesOfDim.mpr ⟨hρ_mem, by omega⟩, hσ_sub⟩⟩

end Papers.arxiv_2309_11785
