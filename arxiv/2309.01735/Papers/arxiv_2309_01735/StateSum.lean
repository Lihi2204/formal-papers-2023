module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "The
   Dijkgraaf-Witten invariant is a partial case of the photography method", arXiv:2309.01735,
   https://arxiv.org/abs/2309.01735. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import Papers.arxiv_2309_01735.CocycleAndVolume
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Flat $G$-Colorings and the Dijkgraaf--Witten State Sum

This module formalizes Section 2 of Vassily Olegovich Manturov,
*"The Dijkgraaf-Witten invariant is a partial case of the photography method"* (`arXiv:2309.01735`):
flat group colorings on oriented edges of a simplicial complex, ordered $n$-simplex cocycle weights
$W(\sigma, \phi)$, the $(n+1)$-simplex coboundary identity, and the Dijkgraaf--Witten state sum
$$Z_M = \frac{1}{|G|^a} \sum_{\phi} \prod_{i=1}^m W(\sigma_i, \phi)^{\epsilon_i}$$
on an oriented closed $n$-pseudomanifold.

## Main declarations

- `Papers.arxiv_2309_01735.OrientedEdge`,
  `Papers.arxiv_2309_01735.IsFlatEdgeColoring`,
  `Papers.arxiv_2309_01735.FlatColoring`:
  oriented edges of an `AbstractSimplicialComplex` and flat $G$-colorings satisfying the triangle
  product rule and orientation reversal law.
- `Papers.arxiv_2309_01735.simplexEdgeTuple`,
  `Papers.arxiv_2309_01735.simplexWeight`,
  `Papers.arxiv_2309_01735.prod_face_simplexWeight_eq_one`:
  consecutive edge labels along an ordered $n$-simplex, cocycle weight $W(\sigma, \phi)$, and
  vanishing of the alternating coboundary product on every $(n+1)$-simplex.
- `Papers.arxiv_2309_01735.boltzmannWeight`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum`:
  the Boltzmann weight $\prod_{\sigma} W(\sigma, \phi)^{\epsilon_\sigma}$ and the normalized
  Dijkgraaf--Witten state sum $Z_M$.
- `Papers.arxiv_2309_01735.boltzmannWeight_standardSuccSimplexBoundary_eq_one`,
  `Papers.arxiv_2309_01735.dijkgraafWittenStateSum_standardSuccSimplexBoundary`:
  exact evaluation $Z_{\mathrm{DW}}(S^{n+2}) = |G|^{-1}$ on the standard triangulated sphere
  `standardSuccSimplexBoundary (n + 2)` ($n \ge 0$).

## Source correspondence

- `\label{sec:definition}`, `\eqref{eq:DW}` (`DW-photography-3.tex`,
  lines 534--556): `OrientedEdge`, `IsFlatEdgeColoring`, `FlatColoring`, `simplexEdgeTuple`,
  `simplexWeight`, `boltzmannWeight`, `dijkgraafWittenStateSum`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

section FlatColorings

universe u v

/-- An oriented edge of an abstract simplicial complex $K$ is an ordered pair of vertices $(u, v)$
whose underlying set $\{u, v\}$ is a face of $K$. -/
abbrev OrientedEdge {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) :=
  {e : ι × ι // ({e.1, e.2} : Finset ι) ∈ K}

/-- Construct an oriented edge of $K$ from two vertices spanning a face of $K$. -/
def OrientedEdge.mk' {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) {u v : ι}
    (h : ({u, v} : Finset ι) ∈ K) : OrientedEdge K :=
  ⟨(u, v), h⟩

/-- Definitional characterization of `OrientedEdge.mk'`. -/
theorem OrientedEdge.mk'_def {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {u v : ι} (h : ({u, v} : Finset ι) ∈ K) :
    OrientedEdge.mk' K h = ⟨(u, v), h⟩ := by rfl

/-- First and second endpoints of `OrientedEdge.mk'`. -/
@[simp]
theorem OrientedEdge.mk'_val {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {u v : ι} (h : ({u, v} : Finset ι) ∈ K) :
    (OrientedEdge.mk' K h).1 = (u, v) := by rfl

/-- A map $\phi$ from oriented edges of $K$ to a group $G$ is a flat $G$-coloring if:
1. for every triangle $\{v_0, v_1, v_2\} \in K$, $\phi(v_0, v_2) = \phi(v_0, v_1)\phi(v_1, v_2)$;
2. for every oriented edge $(u, v)$, $\phi(v, u) = \phi(u, v)^{-1}$. -/
def IsFlatEdgeColoring {ι : Type u} [DecidableEq ι] {G : Type v}
    (K : AbstractSimplicialComplex ι) [Group G] (φ : OrientedEdge K → G) : Prop :=
  (∀ {v₀ v₁ v₂ : ι} (h₀₁ : ({v₀, v₁} : Finset ι) ∈ K) (h₁₂ : ({v₁, v₂} : Finset ι) ∈ K)
      (h₀₂ : ({v₀, v₂} : Finset ι) ∈ K),
      ({v₀, v₁, v₂} : Finset ι) ∈ K →
        φ ⟨(v₀, v₂), h₀₂⟩ = φ ⟨(v₀, v₁), h₀₁⟩ * φ ⟨(v₁, v₂), h₁₂⟩) ∧
  (∀ {u v : ι} (huv : ({u, v} : Finset ι) ∈ K) (hvu : ({v, u} : Finset ι) ∈ K),
      φ ⟨(v, u), hvu⟩ = (φ ⟨(u, v), huv⟩)⁻¹)

/-- Definitional characterization of `IsFlatEdgeColoring`. -/
theorem isFlatEdgeColoring_def {ι : Type u} [DecidableEq ι] {G : Type v}
    (K : AbstractSimplicialComplex ι) [Group G] (φ : OrientedEdge K → G) :
    IsFlatEdgeColoring K φ ↔
      (∀ {v₀ v₁ v₂ : ι} (h₀₁ : ({v₀, v₁} : Finset ι) ∈ K) (h₁₂ : ({v₁, v₂} : Finset ι) ∈ K)
          (h₀₂ : ({v₀, v₂} : Finset ι) ∈ K),
          ({v₀, v₁, v₂} : Finset ι) ∈ K →
            φ ⟨(v₀, v₂), h₀₂⟩ = φ ⟨(v₀, v₁), h₀₁⟩ * φ ⟨(v₁, v₂), h₁₂⟩) ∧
      (∀ {u v : ι} (huv : ({u, v} : Finset ι) ∈ K) (hvu : ({v, u} : Finset ι) ∈ K),
          φ ⟨(v, u), hvu⟩ = (φ ⟨(u, v), huv⟩)⁻¹) := by
  rfl

/-- A flat $G$-coloring on the oriented edges of an abstract simplicial complex $K$. -/
structure FlatColoring {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (G : Type v) [Group G] where
  /-- Underlying assignment of group elements to oriented edges of $K$. -/
  toFun : OrientedEdge K → G
  /-- Compatibility with triangles and edge orientation reversal. -/
  isFlat : IsFlatEdgeColoring K toFun

namespace FlatColoring

section
variable {ι : Type u} [DecidableEq ι] {G : Type v} {K : AbstractSimplicialComplex ι} [Group G]

/-- Evaluate a flat $G$-coloring on an oriented edge `(u, v)` with proof `huv : {u, v} ∈ K`. -/
def eval (φ : FlatColoring K G) {u v : ι} (huv : ({u, v} : Finset ι) ∈ K) : G :=
  φ.toFun ⟨(u, v), huv⟩

/-- Definitional characterization of `FlatColoring.eval`. -/
theorem eval_def (φ : FlatColoring K G) {u v : ι} (huv : ({u, v} : Finset ι) ∈ K) :
    φ.eval huv = φ.toFun ⟨(u, v), huv⟩ := by rfl

/-- Evaluation depends only on the endpoints `(u, v)` and not on the membership proof. -/
@[simp]
theorem eval_proof_irrel (φ : FlatColoring K G) {u v : ι}
    (h₁ h₂ : ({u, v} : Finset ι) ∈ K) :
    φ.eval h₁ = φ.eval h₂ := by rfl

/-- Congruence of `FlatColoring.eval` under endpoint equalities. -/
theorem eval_congr (φ : FlatColoring K G) {u₁ v₁ u₂ v₂ : ι}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : ({u₁, v₁} : Finset ι) ∈ K) (h₂ : ({u₂, v₂} : Finset ι) ∈ K) :
    φ.eval h₁ = φ.eval h₂ := by
  subst hu hv
  rfl

/-- Extensionality for flat $G$-colorings on oriented edges. -/
@[ext]
theorem ext {φ ψ : FlatColoring K G}
    (h : ∀ {u v : ι} (huv : ({u, v} : Finset ι) ∈ K), φ.eval huv = ψ.eval huv) :
    φ = ψ := by
  cases φ with
  | mk f hf =>
    cases ψ with
    | mk g hg =>
      congr 1
      funext ⟨⟨u, v⟩, huv⟩
      exact h huv

/-- Triangle composition rule for a flat $G$-coloring. -/
theorem eval_triangle (φ : FlatColoring K G) {v₀ v₁ v₂ : ι}
    (h₀₁ : ({v₀, v₁} : Finset ι) ∈ K) (h₁₂ : ({v₁, v₂} : Finset ι) ∈ K)
    (h₀₂ : ({v₀, v₂} : Finset ι) ∈ K) (h : ({v₀, v₁, v₂} : Finset ι) ∈ K) :
    φ.eval h₀₂ = φ.eval h₀₁ * φ.eval h₁₂ :=
  φ.isFlat.1 h₀₁ h₁₂ h₀₂ h

/-- Orientation reversal rule for a flat $G$-coloring. -/
theorem eval_symm (φ : FlatColoring K G) {u v : ι}
    (huv : ({u, v} : Finset ι) ∈ K) (hvu : ({v, u} : Finset ι) ∈ K) :
    φ.eval hvu = (φ.eval huv)⁻¹ :=
  φ.isFlat.2 huv hvu

/-- Every degenerate loop edge `(v, v)` carries the identity element of $G$. -/
@[simp]
theorem eval_self (φ : FlatColoring K G) (v : ι) (hvv : ({v, v} : Finset ι) ∈ K) :
    φ.eval hvv = 1 := by
  have htri : ({v, v, v} : Finset ι) ∈ K := by
    simpa [Finset.insert_eq_of_mem] using hvv
  have hmul := φ.eval_triangle hvv hvv hvv htri
  simpa using hmul

end

/-- The trivial flat $G$-coloring sending every oriented edge to `1 : G`. -/
def one {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) (G : Type v) [Group G] :
    FlatColoring K G where
  toFun _ := 1
  isFlat := ⟨fun _ _ _ _ ↦ (mul_one 1).symm, fun _ _ ↦ inv_one.symm⟩

section
variable {ι : Type u} [DecidableEq ι] {G : Type v} {K : AbstractSimplicialComplex ι} [Group G]

@[simp]
theorem eval_one {u v : ι} (huv : ({u, v} : Finset ι) ∈ K) :
    (one K G).eval huv = 1 := by rfl

/-- Canonical inhabited instance for flat $G$-colorings via the trivial coloring `one K G`. -/
instance instInhabited : Inhabited (FlatColoring K G) :=
  ⟨one K G⟩

/-- Finite type instance for flat $G$-colorings when both `ι` and `G` are finite. -/
noncomputable instance instFintype [Fintype ι] [Fintype G] : Fintype (FlatColoring K G) := by
  classical
  exact Fintype.ofEquiv {f : OrientedEdge K → G // IsFlatEdgeColoring K f}
    { toFun := fun f ↦ ⟨f.1, f.2⟩
      invFun := fun φ ↦ ⟨φ.toFun, φ.isFlat⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end

end FlatColoring

end FlatColorings

section SimplexWeights

universe u v w

variable {ι : Type u} [DecidableEq ι] [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- Any two vertices in a simplicial cell span an edge face of $K$. -/
theorem pair_mem_of_cell {n : ℕ} (σ : RealizationCell K n) (i j : Fin (n + 1)) :
    ({σ.vertexEmbedding i, σ.vertexEmbedding j} : Finset ι) ∈ K := by
  refine K.isRelLowerSet_faces.mem_of_le σ.1.2 ?_ (Finset.insert_nonempty _ _)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact σ.vertexEmbedding_mem i
  · exact σ.vertexEmbedding_mem j

/-- Any three vertices in a simplicial cell span a triangle face of $K$. -/
theorem triple_mem_of_cell {n : ℕ} (σ : RealizationCell K n) (i j k : Fin (n + 1)) :
    ({σ.vertexEmbedding i, σ.vertexEmbedding j, σ.vertexEmbedding k} : Finset ι) ∈ K := by
  refine K.isRelLowerSet_faces.mem_of_le σ.1.2 ?_ (Finset.insert_nonempty _ _)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact σ.vertexEmbedding_mem i
  · exact σ.vertexEmbedding_mem j
  · exact σ.vertexEmbedding_mem k

/-- Consecutive edge labels $(g_0, \dots, g_{n-1}) \in G^n$ extracted from a flat $G$-coloring
$\phi$ along the increasing vertex order $v_0 < v_1 < \dots < v_n$ of an $n$-cell $\sigma$. -/
noncomputable def simplexEdgeTuple {G : Type v} [Group G] {n : ℕ}
    (σ : RealizationCell K n) (φ : FlatColoring K G) : Fin n → G :=
  fun i ↦ φ.eval (pair_mem_of_cell σ i.castSucc i.succ)

/-- Definitional characterization of `simplexEdgeTuple`. -/
theorem simplexEdgeTuple_def {G : Type v} [Group G] {n : ℕ}
    (σ : RealizationCell K n) (φ : FlatColoring K G) :
    simplexEdgeTuple σ φ = fun i ↦ φ.eval (pair_mem_of_cell σ i.castSucc i.succ) := by rfl

/-- Evaluation of `simplexEdgeTuple` at coordinate `i`. -/
@[simp]
theorem simplexEdgeTuple_apply {G : Type v} [Group G] {n : ℕ}
    (σ : RealizationCell K n) (φ : FlatColoring K G) (i : Fin n) :
    simplexEdgeTuple σ φ i = φ.eval (pair_mem_of_cell σ i.castSucc i.succ) := by rfl

/-- The cocycle weight $W(\sigma, \phi) = \alpha[g_1 | \cdots | g_n] \in A$ assigned to an
ordered $n$-simplex $\sigma$ under a flat $G$-coloring $\phi$. -/
noncomputable def simplexWeight {G : Type v} {A : Type w} [Group G] {n : ℕ}
    (α : (Fin n → G) → A) (σ : RealizationCell K n) (φ : FlatColoring K G) : A :=
  α (simplexEdgeTuple σ φ)

/-- Definitional equation for `simplexWeight`. -/
theorem simplexWeight_def {G : Type v} {A : Type w} [Group G] {n : ℕ}
    (α : (Fin n → G) → A) (σ : RealizationCell K n) (φ : FlatColoring K G) :
    simplexWeight α σ φ = α (simplexEdgeTuple σ φ) := by rfl

/-- Deleting the `0`-th vertex of an `(n + 1)`-cell shifts its consecutive edge tuple by one. -/
theorem simplexEdgeTuple_face_zero {G : Type v} [Group G] {n : ℕ}
    (τ : RealizationCell K (n + 1)) (φ : FlatColoring K G) :
    simplexEdgeTuple (τ.face 0) φ = fun i ↦ simplexEdgeTuple τ φ i.succ := by
  ext i
  have hv0 : (τ.face 0).vertexEmbedding i.castSucc = τ.vertexEmbedding i.succ.castSucc := by
    rw [congrFun (RealizationCell.vertexEmbedding_face τ 0)]
    rfl
  have hv1 : (τ.face 0).vertexEmbedding i.succ = τ.vertexEmbedding i.succ.succ := by
    rw [congrFun (RealizationCell.vertexEmbedding_face τ 0)]
    rfl
  exact φ.eval_congr hv0 hv1 _ _

/-- Deleting the `(j + 1)`-st vertex of an `(n + 1)`-cell contracts the consecutive edge tuple via
`Fin.contractNth j (· * ·)` by the triangle product rule on $\tau$. -/
theorem simplexEdgeTuple_face_succ {G : Type v} [Group G] {n : ℕ}
    (τ : RealizationCell K (n + 1)) (φ : FlatColoring K G) (j : Fin (n + 1)) :
    simplexEdgeTuple (τ.face j.succ) φ =
      Fin.contractNth j (· * ·) (simplexEdgeTuple τ φ) := by
  ext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [Fin.contractNth_apply_of_lt j (· * ·) (simplexEdgeTuple τ φ) i hlt]
    have hi1 : i.castSucc.castSucc < j.succ := by
      rw [Fin.lt_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hi2 : i.succ.castSucc < j.succ := by
      rw [Fin.lt_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hv0 : (τ.face j.succ).vertexEmbedding i.castSucc =
        τ.vertexEmbedding i.castSucc.castSucc := by
      rw [congrFun (RealizationCell.vertexEmbedding_face τ j.succ), Function.comp_apply,
        Fin.succAbove_of_castSucc_lt _ _ hi1]
    have hv1 : (τ.face j.succ).vertexEmbedding i.succ =
        τ.vertexEmbedding i.succ.castSucc := by
      rw [congrFun (RealizationCell.vertexEmbedding_face τ j.succ), Function.comp_apply,
        Fin.succAbove_of_castSucc_lt _ _ hi2]
    exact φ.eval_congr hv0 hv1 _ _
  · have hij : i.castSucc = j := Fin.ext heq
    subst hij
    rw [Fin.contractNth_apply_of_eq i.castSucc (· * ·) (simplexEdgeTuple τ φ) i rfl]
    have hi1 : i.castSucc.castSucc < i.castSucc.succ := Fin.castSucc_lt_succ
    have hi2 : i.castSucc.succ ≤ i.succ.castSucc := le_rfl
    have hv0 : (τ.face i.castSucc.succ).vertexEmbedding i.castSucc =
        τ.vertexEmbedding i.castSucc.castSucc := by
      rw [congrFun (RealizationCell.vertexEmbedding_face τ i.castSucc.succ), Function.comp_apply,
        Fin.succAbove_of_castSucc_lt _ _ hi1]
    have hv1 : (τ.face i.castSucc.succ).vertexEmbedding i.succ =
        τ.vertexEmbedding i.succ.succ := by
      rw [congrFun (RealizationCell.vertexEmbedding_face τ i.castSucc.succ), Function.comp_apply,
        Fin.succAbove_of_le_castSucc _ _ hi2]
    dsimp only [simplexEdgeTuple]
    rw [φ.eval_congr hv0 hv1 _ (pair_mem_of_cell τ i.castSucc.castSucc i.succ.succ)]
    exact φ.eval_triangle _ _ _
      (triple_mem_of_cell τ i.castSucc.castSucc i.succ.castSucc i.succ.succ)
  · rw [Fin.contractNth_apply_of_gt j (· * ·) (simplexEdgeTuple τ φ) i hgt]
    have hi1 : j.succ ≤ i.castSucc.castSucc := by
      rw [Fin.le_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hi2 : j.succ ≤ i.succ.castSucc := by
      rw [Fin.le_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hv0 : (τ.face j.succ).vertexEmbedding i.castSucc =
        τ.vertexEmbedding i.castSucc.succ := by
      rw [congrFun (RealizationCell.vertexEmbedding_face τ j.succ), Function.comp_apply,
        Fin.succAbove_of_le_castSucc _ _ hi1]
    have hv1 : (τ.face j.succ).vertexEmbedding i.succ =
        τ.vertexEmbedding i.succ.succ := by
      rw [congrFun (RealizationCell.vertexEmbedding_face τ j.succ), Function.comp_apply,
        Fin.succAbove_of_le_castSucc _ _ hi2]
    exact φ.eval_congr hv0 hv1 _ _

/-- **Coboundary law on an $(n+1)$-simplex**: for any group $n$-cocycle $\alpha$, any $(n+1)$-cell
$\tau$, and any flat $G$-coloring $\phi$, the alternating product of simplex weights over all
$n + 2$ codimension-one faces $\partial_k \tau$ equals $1 \in A$. -/
theorem prod_face_simplexWeight_eq_one {G : Type v} {A : Type w} [Group G] [CommGroup A] {n : ℕ}
    {α : (Fin n → G) → A} (hα : IsGroupCocycle n α)
    (τ : RealizationCell K (n + 1)) (φ : FlatColoring K G) :
    ∏ k : Fin (n + 2), simplexWeight α (τ.face k) φ ^ ((-1 : ℤ) ^ (k : ℕ)) = 1 := by
  rw [Fin.prod_univ_succ]
  have h0 : simplexWeight α (τ.face 0) φ ^ ((-1 : ℤ) ^ ((0 : Fin (n + 2)) : ℕ)) =
      α (fun i ↦ simplexEdgeTuple τ φ i.succ) := by
    simp [simplexWeight, simplexEdgeTuple_face_zero]
  have htail : ∀ j : Fin (n + 1),
      simplexWeight α (τ.face j.succ) φ ^ ((-1 : ℤ) ^ ((j.succ : ℕ))) =
        α (Fin.contractNth j (· * ·) (simplexEdgeTuple τ φ)) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) := by
    intro j
    simp [simplexWeight, simplexEdgeTuple_face_succ]
  rw [h0]
  simp only [htail]
  exact (isGroupCocycle_def n α).mp hα (simplexEdgeTuple τ φ)

end SimplexWeights

section DijkgraafWittenStateSum

universe u v w r

/-- Number of active vertices of an abstract simplicial complex $K$ on a finite vertex type $\iota$.
-/
noncomputable def vertexCount {ι : Type u} [Fintype ι] (K : AbstractSimplicialComplex ι) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun v : ι ↦ ({v} : Finset ι) ∈ K).card

/-- Definitional characterization of `vertexCount`. -/
theorem vertexCount_def {ι : Type u} [Fintype ι] (K : AbstractSimplicialComplex ι) :
    vertexCount K = by
      classical
      exact (Finset.univ.filter fun v : ι ↦ ({v} : Finset ι) ∈ K).card := by
  rfl

/-- Every element of `ι` is an active vertex of an `AbstractSimplicialComplex ι` by `singleton_mem`,
so `vertexCount K = Fintype.card ι`. -/
@[simp]
theorem vertexCount_eq_card {ι : Type u} [Fintype ι] (K : AbstractSimplicialComplex ι) :
    vertexCount K = Fintype.card ι := by
  classical
  unfold vertexCount
  have hAll : (Finset.univ.filter fun v : ι ↦ ({v} : Finset ι) ∈ K) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (K.singleton_mem v)
  rw [hAll, Finset.card_univ]

/-- Boltzmann weight $\prod_{\sigma} W(\sigma, \phi)^{\epsilon_\sigma} \in A$ of a flat
$G$-coloring $\phi$ on an oriented $n$-dimensional simplicial complex $(K, c)$. -/
noncomputable def boltzmannWeight {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G] {A : Type w} [CommGroup A] {n : ℕ}
    (K : AbstractSimplicialComplex ι) (c : TauCeti.OrderedSimplicialChain K ℤ n)
    (α : (Fin n → G) → A) (φ : FlatColoring K G) : A :=
  by
    classical
    exact ∏ σ : RealizationCell K n, simplexWeight α σ φ ^ (c σ)

/-- Definitional characterization of `boltzmannWeight`. -/
theorem boltzmannWeight_def {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {G : Type v} [Group G] {A : Type w} [CommGroup A] {n : ℕ}
    (K : AbstractSimplicialComplex ι) (c : TauCeti.OrderedSimplicialChain K ℤ n)
    (α : (Fin n → G) → A) (φ : FlatColoring K G) :
    boltzmannWeight K c α φ = by
      classical
      exact ∏ σ : RealizationCell K n, simplexWeight α σ φ ^ (c σ) := by
  rfl

/-- Unnormalized Dijkgraaf--Witten state sum
$\sum_{\phi} \chi(\prod_\sigma W(\sigma, \phi)^{c(\sigma)})$
valued in a commutative ring $R$ via a multiplicative character $\chi : A \to^* R$. -/
noncomputable def dijkgraafWittenUnnormalized {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] [Fintype G] {A : Type w} [CommGroup A]
    {R : Type r} [CommRing R] {n : ℕ}
    (K : AbstractSimplicialComplex ι) (c : TauCeti.OrderedSimplicialChain K ℤ n)
    (α : (Fin n → G) → A) (χ : A →* R) : R :=
  by
    classical
    exact ∑ φ : FlatColoring K G, χ (boltzmannWeight K c α φ)

/-- Definitional characterization of `dijkgraafWittenUnnormalized`. -/
theorem dijkgraafWittenUnnormalized_def {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] [Fintype G] {A : Type w} [CommGroup A]
    {R : Type r} [CommRing R] {n : ℕ}
    (K : AbstractSimplicialComplex ι) (c : TauCeti.OrderedSimplicialChain K ℤ n)
    (α : (Fin n → G) → A) (χ : A →* R) :
    dijkgraafWittenUnnormalized K c α χ = by
      classical
      exact ∑ φ : FlatColoring K G, χ (boltzmannWeight K c α φ) := by
  rfl

/-- Normalized Dijkgraaf--Witten invariant
$$Z_M = \frac{1}{|G|^a} \sum_{\phi}
\chi\Big(\prod_{i=1}^m W(\sigma_i, \phi)^{\epsilon_i}\Big) \in R,$$
where $a$ is the number of vertices of $K$ and $\chi : A \to^* R$ embeds the coefficient group $A$
into a field $R$. -/
noncomputable def dijkgraafWittenStateSum {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] [Fintype G] {A : Type w} [CommGroup A]
    {R : Type r} [Field R] {n : ℕ}
    (K : AbstractSimplicialComplex ι) (c : TauCeti.OrderedSimplicialChain K ℤ n)
    (α : (Fin n → G) → A) (χ : A →* R) : R :=
  ((Fintype.card G : R) ^ vertexCount K)⁻¹ * dijkgraafWittenUnnormalized K c α χ

/-- Definitional equation for `dijkgraafWittenStateSum`. -/
theorem dijkgraafWittenStateSum_def {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {G : Type v} [Group G] [Fintype G] {A : Type w} [CommGroup A]
    {R : Type r} [Field R] {n : ℕ}
    (K : AbstractSimplicialComplex ι) (c : TauCeti.OrderedSimplicialChain K ℤ n)
    (α : (Fin n → G) → A) (χ : A →* R) :
    dijkgraafWittenStateSum K c α χ =
      ((Fintype.card G : R) ^ vertexCount K)⁻¹ * dijkgraafWittenUnnormalized K c α χ := by rfl

section StandardSphereEvaluation

private def topSimplexCell (d : ℕ) :
    RealizationCell (⊤ : AbstractSimplicialComplex (Fin (d + 2))) (d + 1) :=
  ⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
    Finset.card_fin (d + 2)⟩

private def sphereCellToTop {d : ℕ} (σ : RealizationCell (standardSuccSimplexBoundary d) d) :
    RealizationCell (⊤ : AbstractSimplicialComplex (Fin (d + 2))) d :=
  ⟨⟨σ.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by omega))⟩, σ.2⟩

private lemma sphereCellToTop_injective (d : ℕ) :
    Function.Injective (sphereCellToTop (d := d)) := by
  intro σ₁ σ₂ h
  apply RealizationCell.ext
  exact congrArg (fun x ↦ x.1.1) h

private lemma vertexEmbedding_eq_of_set_eq {ι : Type*} [LinearOrder ι]
    {K₁ K₂ : AbstractSimplicialComplex ι} {m : ℕ}
    (σ₁ : RealizationCell K₁ m) (σ₂ : RealizationCell K₂ m) (h : σ₁.1.1 = σ₂.1.1) :
    ⇑σ₁.vertexEmbedding = ⇑σ₂.vertexEmbedding := by
  have hf₁ : ⇑σ₁.vertexEmbedding = ⇑(σ₂.1.1.orderEmbOfFin σ₂.2) :=
    Finset.orderEmbOfFin_unique σ₂.2 (fun i ↦ h ▸ σ₁.vertexEmbedding_mem i)
      σ₁.strictMono_vertexEmbedding
  have hf₂ : ⇑σ₂.vertexEmbedding = ⇑(σ₂.1.1.orderEmbOfFin σ₂.2) :=
    Finset.orderEmbOfFin_unique σ₂.2 (fun i ↦ σ₂.vertexEmbedding_mem i)
      σ₂.strictMono_vertexEmbedding
  exact hf₁.trans hf₂.symm

private lemma sphereCellToTop_facet (d : ℕ) (j : Fin (d + 2)) :
    sphereCellToTop (standardSuccSimplexBoundaryFacet d j) = (topSimplexCell d).face j := by
  apply RealizationCell.ext
  have hv : (topSimplexCell d).vertexEmbedding j = j := by
    have hf₁ : ⇑(topSimplexCell d).vertexEmbedding =
        ⇑(Finset.univ.orderEmbOfFin (topSimplexCell d).2) :=
      Finset.orderEmbOfFin_unique (topSimplexCell d).2 (fun i ↦ Finset.mem_univ _)
        (topSimplexCell d).strictMono_vertexEmbedding
    have hf₂ : (id : Fin (d + 2) → Fin (d + 2)) =
        ⇑(Finset.univ.orderEmbOfFin (topSimplexCell d).2) :=
      Finset.orderEmbOfFin_unique (topSimplexCell d).2 (fun i ↦ Finset.mem_univ _)
        strictMono_id
    exact congrFun (hf₁.trans hf₂.symm) j
  change (standardSuccSimplexBoundaryFacet d j).1.1 = ((topSimplexCell d).face j).1.1
  rw [standardSuccSimplexBoundaryFacet_val, RealizationCell.face_val, hv]
  rfl

private noncomputable def facetEquivSphereCell (d : ℕ) :
    Fin (d + 2) ≃ RealizationCell (standardSuccSimplexBoundary d) d :=
  Equiv.ofBijective (standardSuccSimplexBoundaryFacet d) ⟨
    fun j₁ j₂ h ↦ (topSimplexCell d).face_injective
      ((sphereCellToTop_facet d j₁).symm.trans
        ((congrArg sphereCellToTop h).trans (sphereCellToTop_facet d j₂))),
    fun σ ↦ by
      obtain ⟨j, hj⟩ := ((topSimplexCell d).exists_face_eq_iff_subset (sphereCellToTop σ)).mpr
        (Finset.subset_univ _)
      refine ⟨j, sphereCellToTop_injective d ?_⟩
      exact (sphereCellToTop_facet d j).trans hj⟩

private lemma mem_sphere_of_card_le_three {n : ℕ} (s : Finset (Fin (n + 4)))
    (hne : s.Nonempty) (hcard : s.card ≤ 3) :
    s ∈ standardSuccSimplexBoundary (n + 2) := by
  have hlt : s.card < Fintype.card (Fin (n + 4)) := by
    rw [Fintype.card_fin]
    omega
  exact mem_standardSuccSimplexBoundary_iff.mpr
    ⟨hne, Finset.ssubset_univ_iff.mpr ((Finset.card_lt_iff_ne_univ _).mp hlt)⟩

private def liftSphereColoring {G : Type v} [Group G] (n : ℕ)
    (φ : FlatColoring (standardSuccSimplexBoundary (n + 2)) G) :
    FlatColoring (⊤ : AbstractSimplicialComplex (Fin (n + 4))) G where
  toFun e :=
    have hle : ({e.1.1, e.1.2} : Finset (Fin (n + 4))).card ≤ 3 :=
      Finset.card_le_two.trans (by decide)
    φ.eval (mem_sphere_of_card_le_three _ (Finset.insert_nonempty _ _) hle)
  isFlat := by
    refine ⟨?_, ?_⟩
    · intro v₀ v₁ v₂ _ _ _ _
      have htri : ({v₀, v₁, v₂} : Finset (Fin (n + 4))) ∈
          standardSuccSimplexBoundary (n + 2) :=
        mem_sphere_of_card_le_three _ (Finset.insert_nonempty _ _)
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
      exact φ.eval_triangle _ _ _ htri
    · intro u v _ _
      exact φ.eval_symm _ _

/-- On the standard triangulated sphere $S^{n+2} = \partial\Delta^{n+3}$ ($n \ge 0$), the
Boltzmann weight of every flat $G$-coloring with respect to any group $(n+2)$-cocycle $\alpha$
is $1 \in A$. -/
theorem boltzmannWeight_standardSuccSimplexBoundary_eq_one {G : Type v} {A : Type w}
    [Group G] [CommGroup A] (n : ℕ) {α : (Fin (n + 2) → G) → A}
    (hα : IsGroupCocycle (n + 2) α)
    (φ : FlatColoring (standardSuccSimplexBoundary (n + 2)) G) :
    boltzmannWeight (standardSuccSimplexBoundary (n + 2))
      (standardSuccSimplexBoundaryFundamentalChain (n + 2)) α φ = 1 := by
  classical
  unfold boltzmannWeight
  rw [← Equiv.prod_comp (facetEquivSphereCell (n + 2))]
  have hterm : ∀ j : Fin (n + 4),
      simplexWeight α (facetEquivSphereCell (n + 2) j) φ ^
          (standardSuccSimplexBoundaryFundamentalChain (n + 2)
            (facetEquivSphereCell (n + 2) j)) =
        simplexWeight α ((topSimplexCell (n + 2)).face j) (liftSphereColoring n φ) ^
          ((-1 : ℤ) ^ (j : ℕ)) := by
    intro j
    have hinj : Function.Injective (standardSuccSimplexBoundaryFacet (n + 2)) :=
      (facetEquivSphereCell (n + 2)).injective
    have hc : standardSuccSimplexBoundaryFundamentalChain (n + 2)
        (facetEquivSphereCell (n + 2) j) = (-1 : ℤ) ^ (j : ℕ) := by
      change standardSuccSimplexBoundaryFundamentalChain (n + 2)
        (standardSuccSimplexBoundaryFacet (n + 2) j) = (-1 : ℤ) ^ (j : ℕ)
      rw [standardSuccSimplexBoundaryFundamentalChain_def, Finsupp.finsetSum_apply,
        Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hinj.ne hij]
      · simp
    have hw : simplexWeight α (facetEquivSphereCell (n + 2) j) φ =
        simplexWeight α ((topSimplexCell (n + 2)).face j) (liftSphereColoring n φ) := by
      unfold simplexWeight simplexEdgeTuple
      congr 1
      ext i
      have hv_eq : ⇑(facetEquivSphereCell (n + 2) j).vertexEmbedding =
          ⇑((topSimplexCell (n + 2)).face j).vertexEmbedding :=
        vertexEmbedding_eq_of_set_eq _ _
          (congrArg (fun x ↦ x.1.1) (sphereCellToTop_facet (n + 2) j))
      have hv0 := congrFun hv_eq i.castSucc
      have hv1 := congrFun hv_eq i.succ
      change φ.eval _ = φ.eval _
      exact φ.eval_congr hv0 hv1 _ _
    rw [hc, hw]
  simp only [hterm]
  exact prod_face_simplexWeight_eq_one hα (topSimplexCell (n + 2)) (liftSphereColoring n φ)

/-- Ordered prefix product $g_0 g_1 \cdots g_{k-1}$ in a possibly non-abelian group $G$. -/
private def orderedPrefixProd {G : Type v} [Group G] {m : ℕ} (g : Fin m → G) : ℕ → G
  | 0 => 1
  | k + 1 =>
    if hk : k < m then orderedPrefixProd g k * g ⟨k, hk⟩ else orderedPrefixProd g k

private lemma orderedPrefixProd_zero {G : Type v} [Group G] {m : ℕ} (g : Fin m → G) :
    orderedPrefixProd g 0 = 1 := rfl

private lemma orderedPrefixProd_succ_of_lt {G : Type v} [Group G] {m : ℕ} (g : Fin m → G)
    {k : ℕ} (hk : k < m) :
    orderedPrefixProd g (k + 1) = orderedPrefixProd g k * g ⟨k, hk⟩ := by
  simp [orderedPrefixProd, hk]

private noncomputable def sphereEdgeTupleEquiv {G : Type v} [Group G] (n : ℕ) :
    FlatColoring (standardSuccSimplexBoundary (n + 2)) G ≃ (Fin (n + 3) → G) where
  toFun φ i :=
    have hle : ({i.castSucc, i.succ} : Finset (Fin (n + 4))).card ≤ 3 :=
      Finset.card_le_two.trans (by decide)
    φ.eval (mem_sphere_of_card_le_three _ (Finset.insert_nonempty _ _) hle)
  invFun g :=
    { toFun := fun e ↦ (orderedPrefixProd g (e.1.1 : ℕ))⁻¹ * orderedPrefixProd g (e.1.2 : ℕ)
      isFlat := by
        refine ⟨?_, ?_⟩
        · intro v₀ v₁ v₂ _ _ _ _
          group
        · intro u v _ _
          group }
  left_inv φ := by
    ext u v huv
    have hedge : ∀ a b : Fin (n + 4), ({a, b} : Finset (Fin (n + 4))) ∈
        standardSuccSimplexBoundary (n + 2) := fun a b ↦
      mem_sphere_of_card_le_three _ (Finset.insert_nonempty _ _)
        (Finset.card_le_two.trans (by decide))
    have hpref : ∀ m : Fin (n + 4),
        orderedPrefixProd (fun i : Fin (n + 3) ↦
          φ.eval (hedge i.castSucc i.succ)) (m : ℕ) =
        φ.eval (hedge 0 m) := by
      intro m
      induction m using Fin.induction with
      | zero =>
        simp [orderedPrefixProd_zero]
      | succ k ih =>
        rw [Fin.val_succ, orderedPrefixProd_succ_of_lt _ k.isLt]
        change orderedPrefixProd _ (k.castSucc : ℕ) * _ = _
        rw [ih]
        have htri : ({(0 : Fin (n + 4)), k.castSucc, k.succ} : Finset (Fin (n + 4))) ∈
            standardSuccSimplexBoundary (n + 2) :=
          mem_sphere_of_card_le_three _ (Finset.insert_nonempty _ _)
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
        exact (φ.eval_triangle (hedge 0 k.castSucc) (hedge k.castSucc k.succ)
          (hedge 0 k.succ) htri).symm
    change (orderedPrefixProd _ (u : ℕ))⁻¹ * orderedPrefixProd _ (v : ℕ) = φ.eval huv
    rw [hpref u, hpref v]
    have htri : ({u, (0 : Fin (n + 4)), v} : Finset (Fin (n + 4))) ∈
        standardSuccSimplexBoundary (n + 2) :=
      mem_sphere_of_card_le_three _ (Finset.insert_nonempty _ _)
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
    have hsymm : (φ.eval (hedge 0 u))⁻¹ = φ.eval (hedge u 0) := by
      rw [φ.eval_symm (hedge u 0) (hedge 0 u), inv_inv]
    rw [hsymm]
    exact (φ.eval_triangle (hedge u 0) (hedge 0 v) huv htri).symm
  right_inv g := by
    ext i
    change (orderedPrefixProd g (i.castSucc : ℕ))⁻¹ * orderedPrefixProd g (i.succ : ℕ) = g i
    rw [Fin.val_succ, orderedPrefixProd_succ_of_lt g i.isLt]
    exact inv_mul_cancel_left _ _

/-- **Exact evaluation on the $(n+2)$-sphere ($n \ge 0$)**: for any finite group $G$, any group
$(n+2)$-cocycle $\alpha$, and any homomorphism $\chi : A \to^* R$ into a field $R$ where
$|G| \ne 0$ in $R$ (e.g. a field of characteristic zero), the Dijkgraaf--Witten state sum of
`standardSuccSimplexBoundary (n + 2)` equals $|G|^{-1}$. -/
theorem dijkgraafWittenStateSum_standardSuccSimplexBoundary {G : Type v} {A : Type w} {R : Type r}
    [Group G] [Fintype G] [CommGroup A] [Field R] (n : ℕ)
    {α : (Fin (n + 2) → G) → A} (hα : IsGroupCocycle (n + 2) α) (χ : A →* R)
    (hG : (Fintype.card G : R) ≠ 0) :
    dijkgraafWittenStateSum (standardSuccSimplexBoundary (n + 2))
      (standardSuccSimplexBoundaryFundamentalChain (n + 2)) α χ =
      (Fintype.card G : R)⁻¹ := by
  classical
  unfold dijkgraafWittenStateSum dijkgraafWittenUnnormalized
  simp only [boltzmannWeight_standardSuccSimplexBoundary_eq_one n hα, map_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, vertexCount_eq_card,
    Fintype.card_fin]
  have hcard : Fintype.card (FlatColoring (standardSuccSimplexBoundary (n + 2)) G) =
      Fintype.card G ^ (n + 3) := by
    rw [Fintype.card_congr (sphereEdgeTupleEquiv n), Fintype.card_fun, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]
  have hexp : n + 2 + 2 = (n + 3) + 1 := by omega
  rw [hexp, pow_succ, mul_inv_rev]
  calc
    (Fintype.card G : R)⁻¹ * ((Fintype.card G : R) ^ (n + 3))⁻¹ * (Fintype.card G : R) ^ (n + 3)
      = (Fintype.card G : R)⁻¹ *
          (((Fintype.card G : R) ^ (n + 3))⁻¹ * (Fintype.card G : R) ^ (n + 3)) := by ring
    _ = (Fintype.card G : R)⁻¹ * 1 := by
          rw [inv_mul_cancel₀ (pow_ne_zero (n + 3) hG)]
    _ = (Fintype.card G : R)⁻¹ := mul_one _

end StandardSphereEvaluation

end DijkgraafWittenStateSum

end Papers.arxiv_2309_01735
