/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Essential concepts of
   digital topology (digital k-connectivity and k-adjacencis for digital products)",
   arXiv:2309.01438 (v1), https://arxiv.org/abs/2309.01438. Dedicated to the public domain (2023)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Topology.Digital.Category

/-!
# $C$-Compatible and Normal $k$-Adjacencies for Digital Products

This module formalizes the digital-topological product adjacency theory of Sang-Eon Han
(`arXiv:2309.01438v1`, Section 3) for Cartesian products $X \times Y \subseteq
\mathbb{Z}^{n_1 + n_2}$ of lattice digital images $(X, k(t_1, n_1))$ and $(Y, k(t_2, n_2))$.

Specifically, we establish:
1. $\ell_1$ and $\ell_\infty$ norm and distance identities under coordinate concatenation
   `Fin.append`, together with the product carrier `prodCarrier`, the coordinate equivalence
   `prodCarrierEquiv`, and the product digital image `prodImage`.
2. Relational and unit-neighborhood $C$-compatible $k(t, n_1 + n_2)$-adjacencies
   (`IsCCompatibleAdjacency`, `IsNeighborhoodCCompatible`), their equivalence
   (`isCCompatibleAdjacency_iff_isNeighborhoodCCompatible`), and their canonical graph isomorphism
   with Harary's Cartesian (`SimpleGraph.boxProd`, `□`) product
   (`IsCCompatibleAdjacency.boxProdIso`).
3. Relational and unit-neighborhood normal $k(t, n_1 + n_2)$-adjacencies
   (`IsNormalAdjacency`, `IsNeighborhoodNormal`), their equivalence
   (`isNormalAdjacency_iff_isNeighborhoodNormal`), and their canonical graph isomorphism with
   Berge's strong (`SimpleGraph.strongProd`, `⊠`) product (`IsNormalAdjacency.strongProdIso`).
4. General structural laws, sufficient criteria, non-existence obstructions, and finite-tuple
   characterizations on `DigitalImage.ofSimpleClosedCurve`.

## Main declarations

* **Concatenation norms and product digital images**:
  `Papers.«arxiv-2309.01438».intL1Norm_append`, `Papers.«arxiv-2309.01438».intL1Dist_append`,
  `Papers.«arxiv-2309.01438».intLInfNorm_append`, `Papers.«arxiv-2309.01438».intLInfDist_append`,
  `Papers.«arxiv-2309.01438».prodCarrier`, `Papers.«arxiv-2309.01438».prodCarrierEquiv`,
  `Papers.«arxiv-2309.01438».prodImage`,
  `Papers.«arxiv-2309.01438».prodImage_graph_adj_prodCarrierEquiv`.
* **$C$-compatible $k$-adjacency**:
  `Papers.«arxiv-2309.01438».IsCCompatibleAdjacency`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_iff_adj_boxProd`,
  `Papers.«arxiv-2309.01438».IsCCompatibleAdjacency.boxProdIso`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_of_boxProdIso`,
  `Papers.«arxiv-2309.01438».IsNeighborhoodCCompatible`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_iff_isNeighborhoodCCompatible`.
* **Normal $k$-adjacency**:
  `Papers.«arxiv-2309.01438».IsNormalAdjacency`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_iff_adj_strongProd`,
  `Papers.«arxiv-2309.01438».IsNormalAdjacency.strongProdIso`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_of_strongProdIso`,
  `Papers.«arxiv-2309.01438».IsNeighborhoodNormal`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_iff_isNeighborhoodNormal`.
* **Structural criteria, obstructions, and tuple characterizations**:
  `Papers.«arxiv-2309.01438».IsCCompatibleAdjacency.symm`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_comm`,
  `Papers.«arxiv-2309.01438».IsNormalAdjacency.symm`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_comm`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_of_l1_bounds`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_one`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_of_close_imp_adj`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_add_dim`,
  `Papers.«arxiv-2309.01438».lt_of_isCCompatibleAdjacency_of_isNormalAdjacency`,
  `Papers.«arxiv-2309.01438».not_isCCompatibleAdjacency_and_isNormalAdjacency`,
  `Papers.«arxiv-2309.01438».not_isNormalAdjacency_of_close_nonAdj`,
  `Papers.«arxiv-2309.01438».not_isNormalAdjacency_of_close_nonAdj_right`,
  `Papers.«arxiv-2309.01438».not_isCCompatibleAdjacency_of_edge_sum_le`,
  `Papers.«arxiv-2309.01438».not_isCCompatibleAdjacency_of_edge_sum_le_right`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_ofSimpleClosedCurve_iff`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_ofSimpleClosedCurve_iff`,
  `Papers.«arxiv-2309.01438».isCCompatibleAdjacency_intLine_one`,
  `Papers.«arxiv-2309.01438».isNormalAdjacency_intLine_two`,
  `Papers.«arxiv-2309.01438».not_isNormalAdjacency_intLine_one`,
  `Papers.«arxiv-2309.01438».not_isCCompatibleAdjacency_intLine_two`.

## Source correspondence

Corresponds to `main.tex` (`\label{s3}`, `arXiv:2309.01438v1`):
* Cartesian product $(X \times Y, k(t, n_1 + n_2))$ in $\mathbb{Z}^{n_1 + n_2}$ (lines 143–151):
  `prodCarrier`, `prodCarrierEquiv`, `prodImage`.
* Definition 2 (lines 154–162): `IsCCompatibleAdjacency`,
  `isCCompatibleAdjacency_iff_adj_boxProd`, `IsCCompatibleAdjacency.boxProdIso`.
* Definition 3, Equation (3.1) (lines 169–174): `IsNeighborhoodCCompatible`.
* Proposition 3.1 (lines 177–181): `isCCompatibleAdjacency_iff_isNeighborhoodCCompatible`.
* Definition 4 (lines 197–206): `IsNormalAdjacency`, `isNormalAdjacency_iff_adj_strongProd`,
  `IsNormalAdjacency.strongProdIso`.
* Definition 5, Equation (3.2) (lines 215–220): `IsNeighborhoodNormal`.
* Proposition 3.3 (lines 223–228): `isNormalAdjacency_iff_isNeighborhoodNormal`.
-/

public section

open scoped SimpleGraph

namespace Papers.arxiv_2309_01438

open DigitalTopology Combinatorics.Grid

/-! ### 1. Cartesian Concatenation of Lattice Points and Digital Images -/

section ConcatenationAndProdImage

private lemma append_sub_append {n₁ n₂ : ℕ} (x₁ x₂ : Fin n₁ → ℤ) (y₁ y₂ : Fin n₂ → ℤ) :
    Fin.append x₁ y₁ - Fin.append x₂ y₂ = Fin.append (x₁ - x₂) (y₁ - y₂) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

private lemma append_eq_append_iff {n₁ n₂ : ℕ} {x₁ x₂ : Fin n₁ → ℤ} {y₁ y₂ : Fin n₂ → ℤ} :
    Fin.append x₁ y₁ = Fin.append x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  change Fin.appendEquiv n₁ n₂ (x₁, y₁) = Fin.appendEquiv n₁ n₂ (x₂, y₂) ↔ _
  rw [(Fin.appendEquiv n₁ n₂).injective.eq_iff, Prod.mk.injEq]

/-- The $\ell_1$ norm of a concatenated lattice point `Fin.append x y` equals the sum of the
$\ell_1$ norms of `x` and `y`. -/
@[simp, grind =]
theorem intL1Norm_append {n₁ n₂ : ℕ} (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ) :
    intL1Norm (Fin.append x y) = intL1Norm x + intL1Norm y := by
  rw [intL1Norm_def, Fin.sum_univ_add, intL1Norm_def, intL1Norm_def]
  simp

/-- The $\ell_1$ distance between concatenated lattice points equals the sum of their component
$\ell_1$ distances. -/
@[simp, grind =]
theorem intL1Dist_append {n₁ n₂ : ℕ} (x₁ x₂ : Fin n₁ → ℤ) (y₁ y₂ : Fin n₂ → ℤ) :
    intL1Dist (Fin.append x₁ y₁) (Fin.append x₂ y₂) = intL1Dist x₁ x₂ + intL1Dist y₁ y₂ := by
  rw [intL1Dist_def, append_sub_append, intL1Norm_append, ← intL1Dist_def, ← intL1Dist_def]

/-- The $\ell_\infty$ norm of a concatenated lattice point `Fin.append x y` equals the maximum of
the $\ell_\infty$ norms of `x` and `y`. -/
@[simp, grind =]
theorem intLInfNorm_append {n₁ n₂ : ℕ} (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ) :
    intLInfNorm (Fin.append x y) = max (intLInfNorm x) (intLInfNorm y) := by
  refine le_antisymm (intLInfNorm_le_iff.mpr fun i ↦ ?_) (max_le ?_ ?_)
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa using (natAbs_le_intLInfNorm x j).trans (le_max_left _ _)
    · simpa using (natAbs_le_intLInfNorm y j).trans (le_max_right _ _)
  · exact intLInfNorm_le_iff.mpr fun i ↦ by
      simpa using natAbs_le_intLInfNorm (Fin.append x y) (Fin.castAdd n₂ i)
  · exact intLInfNorm_le_iff.mpr fun j ↦ by
      simpa using natAbs_le_intLInfNorm (Fin.append x y) (Fin.natAdd n₁ j)

/-- The $\ell_\infty$ distance between concatenated lattice points equals the maximum of their
component $\ell_\infty$ distances. -/
@[simp, grind =]
theorem intLInfDist_append {n₁ n₂ : ℕ} (x₁ x₂ : Fin n₁ → ℤ) (y₁ y₂ : Fin n₂ → ℤ) :
    intLInfDist (Fin.append x₁ y₁) (Fin.append x₂ y₂) =
      max (intLInfDist x₁ x₂) (intLInfDist y₁ y₂) := by
  rw [intLInfDist_def, append_sub_append, intLInfNorm_append, ← intLInfDist_def,
    ← intLInfDist_def]

/-- The Cartesian product carrier set $X \times Y \subseteq \mathbb{Z}^{n_1 + n_2}$ obtained by
concatenating lattice coordinates via `Fin.appendEquiv`. -/
@[expose]
def prodCarrier (X Y : DigitalImage) : Set (Fin (X.dim + Y.dim) → ℤ) :=
  Fin.appendEquiv X.dim Y.dim '' (X.carrier ×ˢ Y.carrier)

lemma prodCarrier_def (X Y : DigitalImage) :
    prodCarrier X Y = Fin.appendEquiv X.dim Y.dim '' (X.carrier ×ˢ Y.carrier) := by rfl

@[simp, grind =]
lemma mem_prodCarrier_iff {X Y : DigitalImage} {z : Fin (X.dim + Y.dim) → ℤ} :
    z ∈ prodCarrier X Y ↔
      (fun i ↦ z (Fin.castAdd Y.dim i)) ∈ X.carrier ∧
        (fun j ↦ z (Fin.natAdd X.dim j)) ∈ Y.carrier := by
  rw [prodCarrier_def]
  refine ⟨?_, fun ⟨hx, hy⟩ ↦ ⟨(_, _), ⟨hx, hy⟩, Fin.append_castAdd_natAdd⟩⟩
  rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  simpa using ⟨hx, hy⟩

/-- Canonical bijection between `X.carrier × Y.carrier` and `prodCarrier X Y` sending `(x, y)` to
its coordinate concatenation `Fin.append x.1 y.1`. -/
@[expose]
def prodCarrierEquiv (X Y : DigitalImage) : X.carrier × Y.carrier ≃ prodCarrier X Y where
  toFun p := ⟨Fin.append p.1.1 p.2.1, ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
  invFun z :=
    (⟨fun i ↦ z.1 (Fin.castAdd Y.dim i), (mem_prodCarrier_iff.mp z.2).1⟩,
      ⟨fun j ↦ z.1 (Fin.natAdd X.dim j), (mem_prodCarrier_iff.mp z.2).2⟩)
  left_inv p := by rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; ext i <;> simp
  right_inv z := Subtype.ext Fin.append_castAdd_natAdd

lemma prodCarrierEquiv_def (X Y : DigitalImage) (p : X.carrier × Y.carrier) :
    prodCarrierEquiv X Y p =
      ⟨Fin.append p.1.1 p.2.1, ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩ := by rfl

@[simp, grind =]
lemma prodCarrierEquiv_apply (X Y : DigitalImage) (p : X.carrier × Y.carrier) :
    (prodCarrierEquiv X Y p).val = Fin.append p.1.1 p.2.1 := by rfl

@[simp, grind =]
lemma prodCarrierEquiv_symm_apply (X Y : DigitalImage) (z : prodCarrier X Y) :
    (prodCarrierEquiv X Y).symm z =
      (⟨fun i ↦ z.val (Fin.castAdd Y.dim i), (mem_prodCarrier_iff.mp z.2).1⟩,
        ⟨fun j ↦ z.val (Fin.natAdd X.dim j), (mem_prodCarrier_iff.mp z.2).2⟩) := by rfl

/-- The Cartesian product digital image $(X \times Y, k(t, n_1 + n_2))$ in
$\mathbb{Z}^{n_1 + n_2}$ equipped with lattice adjacency parameter $1 \le t \le n_1 + n_2$. -/
@[expose]
def prodImage (X Y : DigitalImage) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    DigitalImage where
  dim := X.dim + Y.dim
  dim_pos := Nat.add_pos_left X.dim_pos Y.dim
  adjParam := t
  adjParam_pos := ht1
  adjParam_le := ht
  carrier := prodCarrier X Y

lemma prodImage_def (X Y : DigitalImage) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    prodImage X Y t ht1 ht =
      ⟨X.dim + Y.dim, Nat.add_pos_left X.dim_pos Y.dim, t, ht1, ht, prodCarrier X Y⟩ := by rfl

@[simp, grind =]
lemma prodImage_dim (X Y : DigitalImage) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    (prodImage X Y t ht1 ht).dim = X.dim + Y.dim := by rfl

@[simp, grind =]
lemma prodImage_adjParam (X Y : DigitalImage) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    (prodImage X Y t ht1 ht).adjParam = t := by rfl

@[simp, grind =]
lemma prodImage_carrier (X Y : DigitalImage) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    (prodImage X Y t ht1 ht).carrier = prodCarrier X Y := by rfl

/-- Adjacency in `(prodImage X Y t ht1 ht).graph` across `prodCarrierEquiv` coincides with ambient
`(X.dim + Y.dim, t)`-grid adjacency of concatenated lattice points. -/
theorem prodImage_graph_adj_prodCarrierEquiv (X Y : DigitalImage) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ X.dim + Y.dim) (p q : X.carrier × Y.carrier) :
    (prodImage X Y t ht1 ht).graph.Adj (prodCarrierEquiv X Y p) (prodCarrierEquiv X Y q) ↔
      (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
        (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) :=
  Iff.rfl

end ConcatenationAndProdImage

/-! ### 2. $C$-Compatible $k$-Adjacency and Harary's Cartesian Graph Product -/

section CCompatibleAdjacency

/-- Relational **$C$-compatible $k(t, n_1 + n_2)$-adjacency** on $X \times Y \subseteq
\mathbb{Z}^{n_1 + n_2}$: $1 \le t \le n_1 + n_2$, and any two distinct points
$p = (x, y) \ne (x', y') = q$ in $X \times Y$ are $k(t, n_1 + n_2)$-adjacent if and only if
either $x = x'$ and $y$ is adjacent to $y'$ in $Y$, or $y = y'$ and $x$ is adjacent to $x'$
in $X$. -/
def IsCCompatibleAdjacency (X Y : DigitalImage) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ X.dim + Y.dim ∧
    ∀ p q : X.carrier × Y.carrier, p ≠ q →
      ((SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
          (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) ↔
        (p.1 = q.1 ∧ Y.graph.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ X.graph.Adj p.1 q.1))

lemma isCCompatibleAdjacency_def (X Y : DigitalImage) (t : ℕ) :
    IsCCompatibleAdjacency X Y t =
      (1 ≤ t ∧ t ≤ X.dim + Y.dim ∧
        ∀ p q : X.carrier × Y.carrier, p ≠ q →
          ((SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
              (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) ↔
            (p.1 = q.1 ∧ Y.graph.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ X.graph.Adj p.1 q.1))) := by rfl

@[simp, grind =]
lemma isCCompatibleAdjacency_iff {X Y : DigitalImage} {t : ℕ} :
    IsCCompatibleAdjacency X Y t ↔
      1 ≤ t ∧ t ≤ X.dim + Y.dim ∧
        ∀ p q : X.carrier × Y.carrier, p ≠ q →
          ((SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
              (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) ↔
            (p.1 = q.1 ∧ Y.graph.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ X.graph.Adj p.1 q.1)) := by rfl

/-- For $1 \le t \le n_1 + n_2$, $t$ defines a $C$-compatible $k(t, n_1 + n_2)$-adjacency on
$X \times Y$ if and only if `prodCarrierEquiv` preserves and reflects adjacency from the
Cartesian (`SimpleGraph.boxProd`, `□`) product `X.graph □ Y.graph` to
`(prodImage X Y t ht1 ht).graph`. -/
theorem isCCompatibleAdjacency_iff_adj_boxProd (X Y : DigitalImage) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    IsCCompatibleAdjacency X Y t ↔
      ∀ p q : X.carrier × Y.carrier,
        ((prodImage X Y t ht1 ht).graph.Adj (prodCarrierEquiv X Y p) (prodCarrierEquiv X Y q) ↔
          (X.graph □ Y.graph).Adj p q) := by
  rw [isCCompatibleAdjacency_iff]
  refine ⟨fun ⟨_, _, h⟩ p q ↦ ?_, fun h ↦ ⟨ht1, ht, fun p q _ ↦ ?_⟩⟩
  · rw [prodImage_graph_adj_prodCarrierEquiv, SimpleGraph.boxProd_adj]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [h p q hpq]; tauto
  · have hpq := h p q
    rw [prodImage_graph_adj_prodCarrierEquiv, SimpleGraph.boxProd_adj] at hpq
    rw [hpq]; tauto

/-- Canonical graph isomorphism
`(X.graph □ Y.graph) ≃g (prodImage X Y t ht1 ht).graph`
induced by `prodCarrierEquiv` whenever `h : IsCCompatibleAdjacency X Y t`. -/
def IsCCompatibleAdjacency.boxProdIso {X Y : DigitalImage} {t : ℕ}
    (h : IsCCompatibleAdjacency X Y t) :
    (X.graph □ Y.graph) ≃g
      (prodImage X Y t (isCCompatibleAdjacency_iff.mp h).1
        (isCCompatibleAdjacency_iff.mp h).2.1).graph where
  toEquiv := prodCarrierEquiv X Y
  map_rel_iff' {p q} :=
    (isCCompatibleAdjacency_iff_adj_boxProd X Y (isCCompatibleAdjacency_iff.mp h).1
      (isCCompatibleAdjacency_iff.mp h).2.1).mp h p q

lemma IsCCompatibleAdjacency.boxProdIso_def {X Y : DigitalImage} {t : ℕ}
    (h : IsCCompatibleAdjacency X Y t) : h.boxProdIso.toEquiv = prodCarrierEquiv X Y := by rfl

@[simp, grind =]
lemma IsCCompatibleAdjacency.boxProdIso_apply {X Y : DigitalImage} {t : ℕ}
    (h : IsCCompatibleAdjacency X Y t) (p : X.carrier × Y.carrier) :
    h.boxProdIso p = prodCarrierEquiv X Y p := by rfl

@[simp, grind =]
lemma IsCCompatibleAdjacency.boxProdIso_symm_apply {X Y : DigitalImage} {t : ℕ}
    (h : IsCCompatibleAdjacency X Y t) (z : prodCarrier X Y) :
    h.boxProdIso.symm z = (prodCarrierEquiv X Y).symm z := by rfl

/-- Converse to `IsCCompatibleAdjacency.boxProdIso`: if `prodCarrierEquiv X Y` underlies a graph
isomorphism `(X.graph □ Y.graph) ≃g (prodImage X Y t ht1 ht).graph`, then
`IsCCompatibleAdjacency X Y t` holds. -/
theorem isCCompatibleAdjacency_of_boxProdIso {X Y : DigitalImage} {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim)
    (e : (X.graph □ Y.graph) ≃g (prodImage X Y t ht1 ht).graph)
    (he : ∀ p : X.carrier × Y.carrier, e p = prodCarrierEquiv X Y p) :
    IsCCompatibleAdjacency X Y t := by
  rw [isCCompatibleAdjacency_iff_adj_boxProd X Y ht1 ht]
  intro p q; rw [← he p, ← he q]; exact e.map_rel_iff

/-- Unit-neighborhood **$C$-compatible $k(t, n_1 + n_2)$-adjacency** on $X \times Y \subseteq
\mathbb{Z}^{n_1 + n_2}$: for every $(x_1, x_2) \in X \times Y$, the unit digital neighborhood of
$(x_1, x_2)$ in $(X \times Y, k(t, n_1 + n_2))$ equals the image under `prodCarrierEquiv X Y` of
$(N_{k_1}(x_1, 1) \times \{x_2\}) \cup (\{x_1\} \times N_{k_2}(x_2, 1))$. -/
def IsNeighborhoodCCompatible (X Y : DigitalImage) (t : ℕ)
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) : Prop :=
  ∀ (x₁ : X.carrier) (x₂ : Y.carrier),
    (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y (x₁, x₂)) 1 =
      prodCarrierEquiv X Y ''
        ((X.graph.digitalNeighborhood x₁ 1 ×ˢ ({x₂} : Set Y.carrier)) ∪
          (({x₁} : Set X.carrier) ×ˢ Y.graph.digitalNeighborhood x₂ 1))

lemma isNeighborhoodCCompatible_def (X Y : DigitalImage) (t : ℕ)
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    IsNeighborhoodCCompatible X Y t ht1 ht =
      (∀ (x₁ : X.carrier) (x₂ : Y.carrier),
        (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y (x₁, x₂)) 1 =
          prodCarrierEquiv X Y ''
            ((X.graph.digitalNeighborhood x₁ 1 ×ˢ ({x₂} : Set Y.carrier)) ∪
              (({x₁} : Set X.carrier) ×ˢ Y.graph.digitalNeighborhood x₂ 1))) := by rfl

@[simp, grind =]
lemma isNeighborhoodCCompatible_iff {X Y : DigitalImage} {t : ℕ}
    {ht1 : 1 ≤ t} {ht : t ≤ X.dim + Y.dim} :
    IsNeighborhoodCCompatible X Y t ht1 ht ↔
      ∀ (x₁ : X.carrier) (x₂ : Y.carrier),
        (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y (x₁, x₂)) 1 =
          prodCarrierEquiv X Y ''
            ((X.graph.digitalNeighborhood x₁ 1 ×ˢ ({x₂} : Set Y.carrier)) ∪
              (({x₁} : Set X.carrier) ×ˢ Y.graph.digitalNeighborhood x₂ 1)) := by rfl

private lemma mem_prodImage_digitalNeighborhood_one_iff (X Y : DigitalImage) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) (p q : X.carrier × Y.carrier) :
    prodCarrierEquiv X Y q ∈
        (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y p) 1 ↔
      q = p ∨
        (prodImage X Y t ht1 ht).graph.Adj (prodCarrierEquiv X Y p) (prodCarrierEquiv X Y q) := by
  let P := prodImage X Y t ht1 ht
  let u : P.carrier := prodCarrierEquiv X Y p
  let v : P.carrier := prodCarrierEquiv X Y q
  change v ∈ P.graph.digitalNeighborhood u 1 ↔ q = p ∨ P.graph.Adj u v
  rw [P.graph.digitalNeighborhood_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
  exact or_congr_left (prodCarrierEquiv X Y).injective.eq_iff

/-- Relational $C$-compatibility of $k(t, n_1 + n_2)$ on $X \times Y$ is equivalent to the
unit-neighborhood decomposition $N_k((x_1, x_2), 1) = (N_{k_1}(x_1, 1) \times \{x_2\}) \cup
(\{x_1\} \times N_{k_2}(x_2, 1))$ at every point $(x_1, x_2) \in X \times Y$. -/
theorem isCCompatibleAdjacency_iff_isNeighborhoodCCompatible (X Y : DigitalImage)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    IsCCompatibleAdjacency X Y t ↔ IsNeighborhoodCCompatible X Y t ht1 ht := by
  rw [isNeighborhoodCCompatible_iff]
  constructor
  · intro h x₁ x₂
    have himg := h.boxProdIso.image_digitalNeighborhood (x₁, x₂) 1
    rw [IsCCompatibleAdjacency.boxProdIso_apply] at himg
    rw [← himg]
    change prodCarrierEquiv X Y '' (X.graph □ Y.graph).digitalNeighborhood (x₁, x₂) 1 = _
    congr 1
    rw [SimpleGraph.digitalNeighborhood_one, SimpleGraph.neighborSet_boxProd,
      X.graph.digitalNeighborhood_one, Y.graph.digitalNeighborhood_one]
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      SimpleGraph.mem_neighborSet, Prod.mk.injEq]
    tauto
  · intro hnbhd
    rw [isCCompatibleAdjacency_iff_adj_boxProd X Y ht1 ht]
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    by_cases hpq : (y₁, y₂) = (x₁, x₂)
    · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
      exact iff_of_false ((prodImage X Y t ht1 ht).graph.loopless.irrefl _)
        ((X.graph □ Y.graph).loopless.irrefl _)
    · have h1 := mem_prodImage_digitalNeighborhood_one_iff X Y ht1 ht (x₁, x₂) (y₁, y₂)
      have h2 := Set.ext_iff.mp (hnbhd x₁ x₂) (prodCarrierEquiv X Y (y₁, y₂))
      have h3 : prodCarrierEquiv X Y (y₁, y₂) ∈
          prodCarrierEquiv X Y ''
            ((X.graph.digitalNeighborhood x₁ 1 ×ˢ ({x₂} : Set Y.carrier)) ∪
              (({x₁} : Set X.carrier) ×ˢ Y.graph.digitalNeighborhood x₂ 1)) ↔
          ((x₁ = y₁ ∨ X.graph.Adj x₁ y₁) ∧ x₂ = y₂) ∨
            (x₁ = y₁ ∧ (x₂ = y₂ ∨ Y.graph.Adj x₂ y₂)) := by
        rw [(prodCarrierEquiv X Y).injective.mem_set_image, Set.mem_union, Set.mem_prod,
          Set.mem_prod, Set.mem_singleton_iff, Set.mem_singleton_iff,
          X.graph.digitalNeighborhood_one, Y.graph.digitalNeighborhood_one,
          Set.mem_insert_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
          SimpleGraph.mem_neighborSet, eq_comm (a := y₁) (b := x₁),
          eq_comm (a := y₂) (b := x₂)]
      have hne : ¬ (x₁ = y₁ ∧ x₂ = y₂) := fun ⟨h₁, h₂⟩ ↦ hpq (Prod.ext h₁.symm h₂.symm)
      have h4 : (((x₁ = y₁ ∨ X.graph.Adj x₁ y₁) ∧ x₂ = y₂) ∨
          (x₁ = y₁ ∧ (x₂ = y₂ ∨ Y.graph.Adj x₂ y₂))) ↔
          (X.graph □ Y.graph).Adj (x₁, x₂) (y₁, y₂) := by
        rw [SimpleGraph.boxProd_adj]
        dsimp only
        tauto
      exact (or_iff_right hpq).symm.trans (h1.symm.trans (h2.trans (h3.trans h4)))

end CCompatibleAdjacency

/-! ### 3. Normal $k$-Adjacency and Berge's Strong Graph Product -/

section NormalAdjacency

/-- Relational **normal $k(t, n_1 + n_2)$-adjacency** on $X \times Y \subseteq
\mathbb{Z}^{n_1 + n_2}$: $1 \le t \le n_1 + n_2$, and any two distinct points
$p = (x, y) \ne (x', y') = q$ in $X \times Y$ are $k(t, n_1 + n_2)$-adjacent if and only if
(1) $x = x'$ and $y$ is adjacent to $y'$ in $Y$, (2) $y = y'$ and $x$ is adjacent to $x'$ in $X$,
or (3) $x$ is adjacent to $x'$ in $X$ and $y$ is adjacent to $y'$ in $Y$. -/
def IsNormalAdjacency (X Y : DigitalImage) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ X.dim + Y.dim ∧
    ∀ p q : X.carrier × Y.carrier, p ≠ q →
      ((SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
          (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) ↔
        (p.1 = q.1 ∧ Y.graph.Adj p.2 q.2) ∨
          (p.2 = q.2 ∧ X.graph.Adj p.1 q.1) ∨
          (X.graph.Adj p.1 q.1 ∧ Y.graph.Adj p.2 q.2))

lemma isNormalAdjacency_def (X Y : DigitalImage) (t : ℕ) :
    IsNormalAdjacency X Y t =
      (1 ≤ t ∧ t ≤ X.dim + Y.dim ∧
        ∀ p q : X.carrier × Y.carrier, p ≠ q →
          ((SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
              (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) ↔
            (p.1 = q.1 ∧ Y.graph.Adj p.2 q.2) ∨
              (p.2 = q.2 ∧ X.graph.Adj p.1 q.1) ∨
              (X.graph.Adj p.1 q.1 ∧ Y.graph.Adj p.2 q.2))) := by rfl

@[simp, grind =]
lemma isNormalAdjacency_iff {X Y : DigitalImage} {t : ℕ} :
    IsNormalAdjacency X Y t ↔
      1 ≤ t ∧ t ≤ X.dim + Y.dim ∧
        ∀ p q : X.carrier × Y.carrier, p ≠ q →
          ((SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
              (Fin.append p.1.1 p.2.1) (Fin.append q.1.1 q.2.1) ↔
            (p.1 = q.1 ∧ Y.graph.Adj p.2 q.2) ∨
              (p.2 = q.2 ∧ X.graph.Adj p.1 q.1) ∨
              (X.graph.Adj p.1 q.1 ∧ Y.graph.Adj p.2 q.2)) := by rfl

/-- For $1 \le t \le n_1 + n_2$, $t$ defines a normal $k(t, n_1 + n_2)$-adjacency on $X \times Y$
if and only if `prodCarrierEquiv` preserves and reflects adjacency from Berge's strong
(`SimpleGraph.strongProd`, `⊠`) graph product `X.graph ⊠ Y.graph` to
`(prodImage X Y t ht1 ht).graph`. -/
theorem isNormalAdjacency_iff_adj_strongProd (X Y : DigitalImage) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    IsNormalAdjacency X Y t ↔
      ∀ p q : X.carrier × Y.carrier,
        ((prodImage X Y t ht1 ht).graph.Adj (prodCarrierEquiv X Y p) (prodCarrierEquiv X Y q) ↔
          (X.graph ⊠ Y.graph).Adj p q) := by
  rw [isNormalAdjacency_iff]
  refine ⟨fun ⟨_, _, h⟩ p q ↦ ?_, fun h ↦ ⟨ht1, ht, fun p q _ ↦ ?_⟩⟩
  · rw [prodImage_graph_adj_prodCarrierEquiv, SimpleGraph.strongProd_adj_iff_three_cases]
    by_cases hpq : p = q
    · subst hpq; simp
    · exact h p q hpq
  · have hpq := h p q
    rwa [prodImage_graph_adj_prodCarrierEquiv,
      SimpleGraph.strongProd_adj_iff_three_cases] at hpq

/-- Canonical graph isomorphism
`(X.graph ⊠ Y.graph) ≃g (prodImage X Y t ht1 ht).graph`
induced by `prodCarrierEquiv` whenever `h : IsNormalAdjacency X Y t`. -/
def IsNormalAdjacency.strongProdIso {X Y : DigitalImage} {t : ℕ}
    (h : IsNormalAdjacency X Y t) :
    (X.graph ⊠ Y.graph) ≃g
      (prodImage X Y t (isNormalAdjacency_iff.mp h).1
        (isNormalAdjacency_iff.mp h).2.1).graph where
  toEquiv := prodCarrierEquiv X Y
  map_rel_iff' {p q} :=
    (isNormalAdjacency_iff_adj_strongProd X Y (isNormalAdjacency_iff.mp h).1
      (isNormalAdjacency_iff.mp h).2.1).mp h p q

lemma IsNormalAdjacency.strongProdIso_def {X Y : DigitalImage} {t : ℕ}
    (h : IsNormalAdjacency X Y t) : h.strongProdIso.toEquiv = prodCarrierEquiv X Y := by rfl

@[simp, grind =]
lemma IsNormalAdjacency.strongProdIso_apply {X Y : DigitalImage} {t : ℕ}
    (h : IsNormalAdjacency X Y t) (p : X.carrier × Y.carrier) :
    h.strongProdIso p = prodCarrierEquiv X Y p := by rfl

@[simp, grind =]
lemma IsNormalAdjacency.strongProdIso_symm_apply {X Y : DigitalImage} {t : ℕ}
    (h : IsNormalAdjacency X Y t) (z : prodCarrier X Y) :
    h.strongProdIso.symm z = (prodCarrierEquiv X Y).symm z := by rfl

/-- Converse to `IsNormalAdjacency.strongProdIso`: if `prodCarrierEquiv X Y` underlies a graph
isomorphism `(X.graph ⊠ Y.graph) ≃g (prodImage X Y t ht1 ht).graph`, then `IsNormalAdjacency X Y t`
holds. -/
theorem isNormalAdjacency_of_strongProdIso {X Y : DigitalImage} {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim)
    (e : (X.graph ⊠ Y.graph) ≃g (prodImage X Y t ht1 ht).graph)
    (he : ∀ p : X.carrier × Y.carrier, e p = prodCarrierEquiv X Y p) :
    IsNormalAdjacency X Y t := by
  rw [isNormalAdjacency_iff_adj_strongProd X Y ht1 ht]
  intro p q; rw [← he p, ← he q]; exact e.map_rel_iff

/-- Unit-neighborhood **normal $k(t, n_1 + n_2)$-adjacency** on $X \times Y \subseteq
\mathbb{Z}^{n_1 + n_2}$: for every $(x_1, x_2) \in X \times Y$, the unit digital neighborhood of
$(x_1, x_2)$ in $(X \times Y, k(t, n_1 + n_2))$ equals the image under `prodCarrierEquiv X Y` of
$N_{k_1}(x_1, 1) \times N_{k_2}(x_2, 1)$. -/
def IsNeighborhoodNormal (X Y : DigitalImage) (t : ℕ)
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) : Prop :=
  ∀ (x₁ : X.carrier) (x₂ : Y.carrier),
    (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y (x₁, x₂)) 1 =
      prodCarrierEquiv X Y ''
        (X.graph.digitalNeighborhood x₁ 1 ×ˢ Y.graph.digitalNeighborhood x₂ 1)

lemma isNeighborhoodNormal_def (X Y : DigitalImage) (t : ℕ)
    (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    IsNeighborhoodNormal X Y t ht1 ht =
      (∀ (x₁ : X.carrier) (x₂ : Y.carrier),
        (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y (x₁, x₂)) 1 =
          prodCarrierEquiv X Y ''
            (X.graph.digitalNeighborhood x₁ 1 ×ˢ Y.graph.digitalNeighborhood x₂ 1)) := by rfl

@[simp, grind =]
lemma isNeighborhoodNormal_iff {X Y : DigitalImage} {t : ℕ}
    {ht1 : 1 ≤ t} {ht : t ≤ X.dim + Y.dim} :
    IsNeighborhoodNormal X Y t ht1 ht ↔
      ∀ (x₁ : X.carrier) (x₂ : Y.carrier),
        (prodImage X Y t ht1 ht).graph.digitalNeighborhood (prodCarrierEquiv X Y (x₁, x₂)) 1 =
          prodCarrierEquiv X Y ''
            (X.graph.digitalNeighborhood x₁ 1 ×ˢ Y.graph.digitalNeighborhood x₂ 1) := by rfl

/-- Relational normality of $k(t, n_1 + n_2)$ on $X \times Y$ is equivalent to the
unit-neighborhood product identity $N_k((x_1, x_2), 1) = N_{k_1}(x_1, 1) \times N_{k_2}(x_2, 1)$
at every point $(x_1, x_2) \in X \times Y$. -/
theorem isNormalAdjacency_iff_isNeighborhoodNormal (X Y : DigitalImage)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ X.dim + Y.dim) :
    IsNormalAdjacency X Y t ↔ IsNeighborhoodNormal X Y t ht1 ht := by
  rw [isNeighborhoodNormal_iff]
  constructor
  · intro h x₁ x₂
    have himg := h.strongProdIso.image_digitalNeighborhood (x₁, x₂) 1
    rw [IsNormalAdjacency.strongProdIso_apply] at himg
    rw [← himg]
    change prodCarrierEquiv X Y '' (X.graph ⊠ Y.graph).digitalNeighborhood (x₁, x₂) 1 = _
    congr 1
    rw [SimpleGraph.digitalNeighborhood_one, X.graph.digitalNeighborhood_one,
      Y.graph.digitalNeighborhood_one]
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_insert_iff, Set.mem_prod, SimpleGraph.mem_neighborSet,
      SimpleGraph.strongProd_adj, Prod.mk.injEq]
    by_cases heq : y₁ = x₁ ∧ y₂ = x₂
    · rcases heq with ⟨rfl, rfl⟩
      simp
    · simp only [ne_eq, Prod.mk.injEq]
      tauto
  · intro hnbhd
    rw [isNormalAdjacency_iff_adj_strongProd X Y ht1 ht]
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    by_cases hpq : (y₁, y₂) = (x₁, x₂)
    · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
      exact iff_of_false ((prodImage X Y t ht1 ht).graph.loopless.irrefl _)
        ((X.graph ⊠ Y.graph).loopless.irrefl _)
    · have h1 := mem_prodImage_digitalNeighborhood_one_iff X Y ht1 ht (x₁, x₂) (y₁, y₂)
      have h2 := Set.ext_iff.mp (hnbhd x₁ x₂) (prodCarrierEquiv X Y (y₁, y₂))
      have h3 : prodCarrierEquiv X Y (y₁, y₂) ∈
          prodCarrierEquiv X Y ''
            (X.graph.digitalNeighborhood x₁ 1 ×ˢ Y.graph.digitalNeighborhood x₂ 1) ↔
          (x₁ = y₁ ∨ X.graph.Adj x₁ y₁) ∧ (x₂ = y₂ ∨ Y.graph.Adj x₂ y₂) := by
        rw [(prodCarrierEquiv X Y).injective.mem_set_image, Set.mem_prod,
          X.graph.digitalNeighborhood_one, Y.graph.digitalNeighborhood_one,
          Set.mem_insert_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
          SimpleGraph.mem_neighborSet, eq_comm (a := y₁) (b := x₁),
          eq_comm (a := y₂) (b := x₂)]
      have hne : (x₁, x₂) ≠ (y₁, y₂) := fun h ↦ hpq h.symm
      have h4 : ((x₁ = y₁ ∨ X.graph.Adj x₁ y₁) ∧ (x₂ = y₂ ∨ Y.graph.Adj x₂ y₂)) ↔
          (X.graph ⊠ Y.graph).Adj (x₁, x₂) (y₁, y₂) := by
        rw [SimpleGraph.strongProd_adj]; dsimp only; tauto
      exact (or_iff_right hpq).symm.trans (h1.symm.trans (h2.trans (h3.trans h4)))

end NormalAdjacency

/-! ### 4. Structural Laws, Sufficient Criteria, Obstructions, and Cycle Characterizations -/

section StructuralLaws

private lemma digitalGridGraph_append_swap_iff {n₁ n₂ t : ℕ}
    {x₁ x₂ : Fin n₁ → ℤ} {y₁ y₂ : Fin n₂ → ℤ} :
    (SimpleGraph.digitalGridGraph (n₁ + n₂) t).Adj (Fin.append x₁ y₁) (Fin.append x₂ y₂) ↔
      (SimpleGraph.digitalGridGraph (n₂ + n₁) t).Adj (Fin.append y₁ x₁) (Fin.append y₂ x₂) := by
  rw [SimpleGraph.digitalGridGraph_adj, SimpleGraph.digitalGridGraph_adj, ne_eq, ne_eq,
    append_eq_append_iff, append_eq_append_iff, intLInfDist_append, intLInfDist_append,
    intL1Dist_append, intL1Dist_append, max_comm, add_comm]
  tauto

/-- Symmetry of $C$-compatible $k(t, n_1 + n_2)$-adjacency with respect to swapping factors. -/
theorem IsCCompatibleAdjacency.symm {X Y : DigitalImage} {t : ℕ}
    (h : IsCCompatibleAdjacency X Y t) : IsCCompatibleAdjacency Y X t := by
  rcases h with ⟨ht1, ht, hadj⟩
  refine ⟨ht1, Nat.add_comm X.dim Y.dim ▸ ht, fun p q hpq ↦ ?_⟩
  have hswap : (p.2, p.1) ≠ (q.2, q.1) := fun heq ↦
    hpq (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  rw [← digitalGridGraph_append_swap_iff, hadj (p.2, p.1) (q.2, q.1) hswap, or_comm]

/-- Swapping the factors $X$ and $Y$ preserves `IsCCompatibleAdjacency`. -/
theorem isCCompatibleAdjacency_comm (X Y : DigitalImage) (t : ℕ) :
    IsCCompatibleAdjacency X Y t ↔ IsCCompatibleAdjacency Y X t :=
  ⟨IsCCompatibleAdjacency.symm, IsCCompatibleAdjacency.symm⟩

/-- Symmetry of normal $k(t, n_1 + n_2)$-adjacency with respect to swapping factors. -/
theorem IsNormalAdjacency.symm {X Y : DigitalImage} {t : ℕ}
    (h : IsNormalAdjacency X Y t) : IsNormalAdjacency Y X t := by
  rcases h with ⟨ht1, ht, hadj⟩
  refine ⟨ht1, Nat.add_comm X.dim Y.dim ▸ ht, fun p q hpq ↦ ?_⟩
  have hswap : (p.2, p.1) ≠ (q.2, q.1) := fun heq ↦
    hpq (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  rw [← digitalGridGraph_append_swap_iff, hadj (p.2, p.1) (q.2, q.1) hswap]
  tauto

/-- Swapping the factors $X$ and $Y$ preserves `IsNormalAdjacency`. -/
theorem isNormalAdjacency_comm (X Y : DigitalImage) (t : ℕ) :
    IsNormalAdjacency X Y t ↔ IsNormalAdjacency Y X t :=
  ⟨IsNormalAdjacency.symm, IsNormalAdjacency.symm⟩

/-- Sufficient $\ell_1$-distance criterion for $C$-compatible $k(t, n_1 + n_2)$-adjacency:
if `max X.adjParam Y.adjParam ≤ t ≤ X.dim + Y.dim`, distinct $\ell_\infty$-close points of $\ell_1$
distance at most $t$ in each factor are adjacent in that factor, and distinct $\ell_\infty$-close
points in $X$ and $Y$ have $\ell_1$ distances bounded below by $m_1$ and $m_2$ with
$t < m_1 + m_2$, then `IsCCompatibleAdjacency X Y t` holds. -/
theorem isCCompatibleAdjacency_of_l1_bounds {X Y : DigitalImage} {t m₁ m₂ : ℕ}
    (hXt : X.adjParam ≤ t) (hYt : Y.adjParam ≤ t) (ht : t ≤ X.dim + Y.dim)
    (hX_adj : ∀ x₁ x₂ : X.carrier,
      x₁ ≠ x₂ → intLInfDist x₁.1 x₂.1 ≤ 1 → intL1Dist x₁.1 x₂.1 ≤ t → X.graph.Adj x₁ x₂)
    (hY_adj : ∀ y₁ y₂ : Y.carrier,
      y₁ ≠ y₂ → intLInfDist y₁.1 y₂.1 ≤ 1 → intL1Dist y₁.1 y₂.1 ≤ t → Y.graph.Adj y₁ y₂)
    (hX_lb : ∀ x₁ x₂ : X.carrier, x₁ ≠ x₂ → intLInfDist x₁.1 x₂.1 ≤ 1 → m₁ ≤ intL1Dist x₁.1 x₂.1)
    (hY_lb : ∀ y₁ y₂ : Y.carrier, y₁ ≠ y₂ → intLInfDist y₁.1 y₂.1 ≤ 1 → m₂ ≤ intL1Dist y₁.1 y₂.1)
    (hlt : t < m₁ + m₂) :
    IsCCompatibleAdjacency X Y t := by
  refine ⟨X.adjParam_pos.trans hXt, ht, fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hpq ↦ ?_⟩
  dsimp only
  rw [SimpleGraph.digitalGridGraph_adj, intLInfDist_append, intL1Dist_append, max_le_iff]
  constructor
  · rintro ⟨_, ⟨hinfX, hinfY⟩, hl1⟩
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ ≠ y₂ := fun hy ↦ hpq (Prod.ext rfl hy)
      rw [intL1Dist_self, zero_add] at hl1
      exact Or.inl ⟨rfl, hY_adj y₁ y₂ hy hinfY hl1⟩
    · by_cases hy : y₁ = y₂
      · subst hy
        rw [intL1Dist_self, add_zero] at hl1
        exact Or.inr ⟨rfl, hX_adj x₁ x₂ hx hinfX hl1⟩
      · have hsum : m₁ + m₂ ≤ intL1Dist x₁.1 x₂.1 + intL1Dist y₁.1 y₂.1 :=
          Nat.add_le_add (hX_lb x₁ x₂ hx hinfX) (hY_lb y₁ y₂ hy hinfY)
        omega
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · rw [DigitalImage.graph_adj] at hy
      refine ⟨fun h ↦ hy.1 (Subtype.ext (append_eq_append_iff.mp h).2), ?_, ?_⟩
      · simp [hy.2.1]
      · simpa using hy.2.2.trans hYt
    · rw [DigitalImage.graph_adj] at hx
      refine ⟨fun h ↦ hx.1 (Subtype.ext (append_eq_append_iff.mp h).1), ?_, ?_⟩
      · simp [hx.2.1]
      · simpa using hx.2.2.trans hXt

/-- Universal $t = 1$ $C$-compatibility: whenever both factors carry nearest-neighbor lattice
adjacency (`X.adjParam = 1` and `Y.adjParam = 1`), `t = 1` ($k(1, n_1 + n_2) = 2(n_1 + n_2)$)
is $C$-compatible on $X \times Y$. -/
theorem isCCompatibleAdjacency_one (X Y : DigitalImage) (hX : X.adjParam = 1)
    (hY : Y.adjParam = 1) : IsCCompatibleAdjacency X Y 1 := by
  refine isCCompatibleAdjacency_of_l1_bounds (m₁ := 1) (m₂ := 1) hX.le hY.le
    (by have := X.dim_pos; omega) ?_ ?_ ?_ ?_ (by decide)
  · intro x₁ x₂ hne hinf hl1; rw [DigitalImage.graph_adj, hX]; exact ⟨hne, hinf, hl1⟩
  · intro y₁ y₂ hne hinf hl1; rw [DigitalImage.graph_adj, hY]; exact ⟨hne, hinf, hl1⟩
  · intro x₁ x₂ hne _
    have h0 : intL1Dist x₁.1 x₂.1 ≠ 0 := mt intL1Dist_eq_zero_iff.mp (Subtype.coe_ne_coe.mpr hne)
    omega
  · intro y₁ y₂ hne _
    have h0 : intL1Dist y₁.1 y₂.1 ≠ 0 := mt intL1Dist_eq_zero_iff.mp (Subtype.coe_ne_coe.mpr hne)
    omega

/-- Sufficient criterion for normal $k(t, n_1 + n_2)$-adjacency: if
`X.adjParam + Y.adjParam ≤ t ≤ X.dim + Y.dim` and every pair of distinct $\ell_\infty$-close
points in $X$ (respectively $Y$) is already adjacent in $X$ (respectively $Y$), then
`IsNormalAdjacency X Y t` holds. -/
theorem isNormalAdjacency_of_close_imp_adj {X Y : DigitalImage} {t : ℕ}
    (hsum : X.adjParam + Y.adjParam ≤ t) (ht : t ≤ X.dim + Y.dim)
    (hX : ∀ x₁ x₂ : X.carrier, x₁ ≠ x₂ → intLInfDist x₁.1 x₂.1 ≤ 1 → X.graph.Adj x₁ x₂)
    (hY : ∀ y₁ y₂ : Y.carrier, y₁ ≠ y₂ → intLInfDist y₁.1 y₂.1 ≤ 1 → Y.graph.Adj y₁ y₂) :
    IsNormalAdjacency X Y t := by
  have ht1 : 1 ≤ t := by have := X.adjParam_pos; omega
  rw [isNormalAdjacency_iff_adj_strongProd X Y ht1 ht]
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  rw [prodImage_graph_adj_prodCarrierEquiv, SimpleGraph.digitalGridGraph_adj,
    SimpleGraph.strongProd_adj, intLInfDist_append, intL1Dist_append, max_le_iff, ne_eq, ne_eq,
    append_eq_append_iff, Prod.mk.injEq]
  dsimp only
  constructor
  · rintro ⟨hne, ⟨hinfX, hinfY⟩, _⟩
    refine ⟨fun h ↦ hne ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩, ?_, ?_⟩
    · by_cases hx : x₁ = x₂
      · exact Or.inl hx
      · exact Or.inr (hX x₁ x₂ hx hinfX)
    · by_cases hy : y₁ = y₂
      · exact Or.inl hy
      · exact Or.inr (hY y₁ y₂ hy hinfY)
  · rintro ⟨hne, hX_or, hY_or⟩
    have hx_bds : intLInfDist x₁.1 x₂.1 ≤ 1 ∧ intL1Dist x₁.1 x₂.1 ≤ X.adjParam := by
      rcases hX_or with rfl | hadjX
      · simp
      · exact (DigitalImage.graph_adj.mp hadjX).2
    have hy_bds : intLInfDist y₁.1 y₂.1 ≤ 1 ∧ intL1Dist y₁.1 y₂.1 ≤ Y.adjParam := by
      rcases hY_or with rfl | hadjY
      · simp
      · exact (DigitalImage.graph_adj.mp hadjY).2
    exact ⟨fun h ↦ hne ⟨Subtype.ext h.1, Subtype.ext h.2⟩, ⟨hx_bds.1, hy_bds.1⟩,
      (Nat.add_le_add hx_bds.2 hy_bds.2).trans hsum⟩

/-- Universal maximal normal adjacency: whenever both factors carry maximal Chebyshev adjacency
(`X.adjParam = X.dim` and `Y.adjParam = Y.dim`), `t = X.dim + Y.dim`
($k(n_1 + n_2, n_1 + n_2) = 3^{n_1 + n_2} - 1$) is a normal adjacency on $X \times Y$. -/
theorem isNormalAdjacency_add_dim (X Y : DigitalImage) (hX : X.adjParam = X.dim)
    (hY : Y.adjParam = Y.dim) : IsNormalAdjacency X Y (X.dim + Y.dim) := by
  refine isNormalAdjacency_of_close_imp_adj (by omega) le_rfl ?_ ?_
  · intro x₁ x₂ hne hinf
    rw [DigitalImage.graph_adj, hX]
    exact ⟨hne, hinf, (intL1Dist_le_mul_intLInfDist x₁.1 x₂.1).trans
      (by simpa using Nat.mul_le_mul_left X.dim hinf)⟩
  · intro y₁ y₂ hne hinf
    rw [DigitalImage.graph_adj, hY]
    exact ⟨hne, hinf, (intL1Dist_le_mul_intLInfDist y₁.1 y₂.1).trans
      (by simpa using Nat.mul_le_mul_left Y.dim hinf)⟩

/-- Strict parameter separation: if $X$ contains an edge $x_1 \sim x_2$ and $Y$ contains an edge
$y_1 \sim y_2$, then every $C$-compatible parameter $t_1$ and every normal parameter $t_2$ on
$X \times Y$ satisfy $t_1 < t_2$. -/
theorem lt_of_isCCompatibleAdjacency_of_isNormalAdjacency {X Y : DigitalImage}
    {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier} {t₁ t₂ : ℕ}
    (hx : X.graph.Adj x₁ x₂) (hy : Y.graph.Adj y₁ y₂)
    (hc : IsCCompatibleAdjacency X Y t₁) (hn : IsNormalAdjacency X Y t₂) :
    t₁ < t₂ := by
  have hpq : (x₁, y₁) ≠ (x₂, y₂) := fun h ↦ hx.ne (congrArg Prod.fst h)
  have hadj₂ : (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t₂).Adj
      (Fin.append x₁.1 y₁.1) (Fin.append x₂.1 y₂.1) :=
    (hn.2.2 (x₁, y₁) (x₂, y₂) hpq).mpr (Or.inr (Or.inr ⟨hx, hy⟩))
  have hnadj₁ : ¬ (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t₁).Adj
      (Fin.append x₁.1 y₁.1) (Fin.append x₂.1 y₂.1) := by
    rw [hc.2.2 (x₁, y₁) (x₂, y₂) hpq]
    rintro (⟨heq, _⟩ | ⟨heq, _⟩)
    · exact hx.ne heq
    · exact hy.ne heq
  rw [SimpleGraph.digitalGridGraph_adj] at hadj₂ hnadj₁
  have hlt₁ : t₁ < intL1Dist (Fin.append x₁.1 y₁.1) (Fin.append x₂.1 y₂.1) := by
    by_contra hle
    exact hnadj₁ ⟨hadj₂.1, hadj₂.2.1, Nat.not_lt.mp hle⟩
  exact hlt₁.trans_le hadj₂.2.2

/-- Mutual exclusivity of $C$-compatible and normal $k(t, n_1 + n_2)$-adjacencies when both factors
contain at least one edge. -/
theorem not_isCCompatibleAdjacency_and_isNormalAdjacency {X Y : DigitalImage}
    {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier} (hx : X.graph.Adj x₁ x₂)
    (hy : Y.graph.Adj y₁ y₂) (t : ℕ) :
    ¬ (IsCCompatibleAdjacency X Y t ∧ IsNormalAdjacency X Y t) :=
  fun ⟨hc, hn⟩ ↦ (lt_of_isCCompatibleAdjacency_of_isNormalAdjacency hx hy hc hn).ne rfl

/-- General obstruction to normal $k(t, n_1 + n_2)$-adjacency: if $X$ contains two distinct
non-adjacent points $x_1 \ne x_2$ with $\|x_1 - x_2\|_\infty \le 1$, and $X, Y$ contain edges
$x_3 \sim x_4$, $y_3 \sim y_4$ with $\|x_1 - x_2\|_1 \le \|x_3 - x_4\|_1 + \|y_3 - y_4\|_1$, then
$X \times Y$ admits no normal $k(t, n_1 + n_2)$-adjacency for any $t \in \mathbb{N}$. -/
theorem not_isNormalAdjacency_of_close_nonAdj {X Y : DigitalImage}
    {x₁ x₂ x₃ x₄ : X.carrier} {y₃ y₄ : Y.carrier}
    (hne : x₁ ≠ x₂) (hinf : intLInfDist x₁.1 x₂.1 ≤ 1) (hnadj : ¬ X.graph.Adj x₁ x₂)
    (hx : X.graph.Adj x₃ x₄) (hy : Y.graph.Adj y₃ y₄)
    (hle : intL1Dist x₁.1 x₂.1 ≤ intL1Dist x₃.1 x₄.1 + intL1Dist y₃.1 y₄.1) (t : ℕ) :
    ¬ IsNormalAdjacency X Y t := by
  intro hn
  have hpq₁ : (x₁, y₃) ≠ (x₂, y₃) := fun h ↦ hne (congrArg Prod.fst h)
  have hnadj_prod : ¬ (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
      (Fin.append x₁.1 y₃.1) (Fin.append x₂.1 y₃.1) := by
    rw [hn.2.2 (x₁, y₃) (x₂, y₃) hpq₁]
    rintro (⟨heq, _⟩ | ⟨_, hadjX⟩ | ⟨hadjX, _⟩)
    · exact hne heq
    · exact hnadj hadjX
    · exact hnadj hadjX
  have hlt : t < intL1Dist x₁.1 x₂.1 := by
    by_contra hge
    apply hnadj_prod
    rw [SimpleGraph.digitalGridGraph_adj, intLInfDist_append, intL1Dist_append]
    refine ⟨fun h ↦ hne (Subtype.ext (append_eq_append_iff.mp h).1), ?_, ?_⟩
    · simp [hinf]
    · simpa using Nat.not_lt.mp hge
  have hpq₂ : (x₃, y₃) ≠ (x₄, y₄) := fun h ↦ hx.ne (congrArg Prod.fst h)
  have hadj_prod : (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
      (Fin.append x₃.1 y₃.1) (Fin.append x₄.1 y₄.1) :=
    (hn.2.2 (x₃, y₃) (x₄, y₄) hpq₂).mpr (Or.inr (Or.inr ⟨hx, hy⟩))
  rw [SimpleGraph.digitalGridGraph_adj, intL1Dist_append] at hadj_prod
  omega

/-- Right-factor symmetric obstruction to normal $k(t, n_1 + n_2)$-adjacency when $Y$ contains a
close non-adjacent pair dominated in $\ell_1$ distance by the sum of two factor edges. -/
theorem not_isNormalAdjacency_of_close_nonAdj_right {X Y : DigitalImage}
    {y₁ y₂ y₃ y₄ : Y.carrier} {x₃ x₄ : X.carrier}
    (hne : y₁ ≠ y₂) (hinf : intLInfDist y₁.1 y₂.1 ≤ 1) (hnadj : ¬ Y.graph.Adj y₁ y₂)
    (hx : X.graph.Adj x₃ x₄) (hy : Y.graph.Adj y₃ y₄)
    (hle : intL1Dist y₁.1 y₂.1 ≤ intL1Dist x₃.1 x₄.1 + intL1Dist y₃.1 y₄.1) (t : ℕ) :
    ¬ IsNormalAdjacency X Y t := fun hn ↦
  not_isNormalAdjacency_of_close_nonAdj hne hinf hnadj hy hx (Nat.add_comm _ _ ▸ hle) t hn.symm

/-- General obstruction to $C$-compatible $k(t, n_1 + n_2)$-adjacency: if $X$ contains an edge
$x_1 \sim x_2$, and $X, Y$ contain distinct $\ell_\infty$-close pairs $x_3 \ne x_4$ and
$y_3 \ne y_4$ with $\|x_3 - x_4\|_1 + \|y_3 - y_4\|_1 \le \|x_1 - x_2\|_1$, then $X \times Y$
admits no $C$-compatible $k(t, n_1 + n_2)$-adjacency for any $t \in \mathbb{N}$. -/
theorem not_isCCompatibleAdjacency_of_edge_sum_le {X Y : DigitalImage}
    {x₁ x₂ x₃ x₄ : X.carrier} {y₃ y₄ : Y.carrier}
    (hx : X.graph.Adj x₁ x₂)
    (hneX : x₃ ≠ x₄) (hinfX : intLInfDist x₃.1 x₄.1 ≤ 1)
    (hneY : y₃ ≠ y₄) (hinfY : intLInfDist y₃.1 y₄.1 ≤ 1)
    (hle : intL1Dist x₃.1 x₄.1 + intL1Dist y₃.1 y₄.1 ≤ intL1Dist x₁.1 x₂.1) (t : ℕ) :
    ¬ IsCCompatibleAdjacency X Y t := by
  intro hc
  have hpq₁ : (x₁, y₃) ≠ (x₂, y₃) := fun h ↦ hx.ne (congrArg Prod.fst h)
  have hadj₁ : (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
      (Fin.append x₁.1 y₃.1) (Fin.append x₂.1 y₃.1) :=
    (hc.2.2 (x₁, y₃) (x₂, y₃) hpq₁).mpr (Or.inr ⟨rfl, hx⟩)
  rw [SimpleGraph.digitalGridGraph_adj, intL1Dist_append, intL1Dist_self, add_zero] at hadj₁
  have hpq₂ : (x₃, y₃) ≠ (x₄, y₄) := fun h ↦ hneX (congrArg Prod.fst h)
  have hadj₂ : (SimpleGraph.digitalGridGraph (X.dim + Y.dim) t).Adj
      (Fin.append x₃.1 y₃.1) (Fin.append x₄.1 y₄.1) := by
    rw [SimpleGraph.digitalGridGraph_adj, intLInfDist_append, intL1Dist_append, max_le_iff]
    exact ⟨fun h ↦ hneX (Subtype.ext (append_eq_append_iff.mp h).1), ⟨hinfX, hinfY⟩,
      hle.trans hadj₁.2.2⟩
  rcases (hc.2.2 (x₃, y₃) (x₄, y₄) hpq₂).mp hadj₂ with ⟨heqX, _⟩ | ⟨heqY, _⟩
  · exact hneX heqX
  · exact hneY heqY

/-- Right-factor symmetric obstruction to $C$-compatible $k(t, n_1 + n_2)$-adjacency when $Y$
contains an edge whose $\ell_1$ length dominates the sum of two $\ell_\infty$-close pairs. -/
theorem not_isCCompatibleAdjacency_of_edge_sum_le_right {X Y : DigitalImage}
    {y₁ y₂ y₃ y₄ : Y.carrier} {x₃ x₄ : X.carrier}
    (hy : Y.graph.Adj y₁ y₂)
    (hneX : x₃ ≠ x₄) (hinfX : intLInfDist x₃.1 x₄.1 ≤ 1)
    (hneY : y₃ ≠ y₄) (hinfY : intLInfDist y₃.1 y₄.1 ≤ 1)
    (hle : intL1Dist x₃.1 x₄.1 + intL1Dist y₃.1 y₄.1 ≤ intL1Dist y₁.1 y₂.1) (t : ℕ) :
    ¬ IsCCompatibleAdjacency X Y t := fun hc ↦
  not_isCCompatibleAdjacency_of_edge_sum_le hy hneY hinfY hneX hinfX
    (Nat.add_comm _ _ ▸ hle) t hc.symm

/-- Indexed-tuple characterization of `IsCCompatibleAdjacency` on digital images
`DigitalImage.ofSimpleClosedCurve`, reducing quantification over carrier subtypes to finite indices
`i₁, j₁ : Fin l₁` and `i₂, j₂ : Fin l₂`. -/
theorem isCCompatibleAdjacency_ofSimpleClosedCurve_iff {n₁ t₁ l₁ n₂ t₂ l₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (ht₁1 : 1 ≤ t₁) (ht₁n : t₁ ≤ n₁) (s₁ : Fin l₁ → (Fin n₁ → ℤ))
    (hn₂ : 1 ≤ n₂) (ht₂1 : 1 ≤ t₂) (ht₂n : t₂ ≤ n₂) (s₂ : Fin l₂ → (Fin n₂ → ℤ)) (t : ℕ) :
    IsCCompatibleAdjacency (DigitalImage.ofSimpleClosedCurve hn₁ ht₁1 ht₁n s₁)
      (DigitalImage.ofSimpleClosedCurve hn₂ ht₂1 ht₂n s₂) t ↔
      1 ≤ t ∧ t ≤ n₁ + n₂ ∧
        ∀ (i₁ j₁ : Fin l₁) (i₂ j₂ : Fin l₂),
          ((SimpleGraph.digitalGridGraph (n₁ + n₂) t).Adj
              (Fin.append (s₁ i₁) (s₂ i₂)) (Fin.append (s₁ j₁) (s₂ j₂)) ↔
            (s₁ i₁ = s₁ j₁ ∧ (SimpleGraph.digitalGridGraph n₂ t₂).Adj (s₂ i₂) (s₂ j₂)) ∨
              (s₂ i₂ = s₂ j₂ ∧ (SimpleGraph.digitalGridGraph n₁ t₁).Adj (s₁ i₁) (s₁ j₁))) := by
  rw [DigitalImage.ofSimpleClosedCurve_def, DigitalImage.ofSimpleClosedCurve_def,
    isCCompatibleAdjacency_iff]; dsimp only
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i₁ j₁ i₂ j₂ ↦ ?_, fun h p q _ ↦ ?_⟩
  · let p : Set.range s₁ × Set.range s₂ :=
      (⟨s₁ i₁, Set.mem_range_self i₁⟩, ⟨s₂ i₂, Set.mem_range_self i₂⟩)
    let q : Set.range s₁ × Set.range s₂ :=
      (⟨s₁ j₁, Set.mem_range_self j₁⟩, ⟨s₂ j₂, Set.mem_range_self j₂⟩)
    by_cases hpq : p = q
    · have h1 : s₁ i₁ = s₁ j₁ := congrArg (Subtype.val ∘ Prod.fst) hpq
      have h2 : s₂ i₂ = s₂ j₂ := congrArg (Subtype.val ∘ Prod.snd) hpq
      simp [h1, h2]
    · simpa only [p, q, Subtype.ext_iff, DigitalImage.graph_adj_iff] using h p q hpq
  · rcases p with ⟨⟨_, i₁, rfl⟩, ⟨_, i₂, rfl⟩⟩; rcases q with ⟨⟨_, j₁, rfl⟩, ⟨_, j₂, rfl⟩⟩
    simpa only [Subtype.ext_iff, DigitalImage.graph_adj_iff] using h i₁ j₁ i₂ j₂

/-- Indexed-tuple characterization of `IsNormalAdjacency` on digital images
`DigitalImage.ofSimpleClosedCurve`, reducing quantification over carrier subtypes to finite indices
`i₁, j₁ : Fin l₁` and `i₂, j₂ : Fin l₂`. -/
theorem isNormalAdjacency_ofSimpleClosedCurve_iff {n₁ t₁ l₁ n₂ t₂ l₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (ht₁1 : 1 ≤ t₁) (ht₁n : t₁ ≤ n₁) (s₁ : Fin l₁ → (Fin n₁ → ℤ))
    (hn₂ : 1 ≤ n₂) (ht₂1 : 1 ≤ t₂) (ht₂n : t₂ ≤ n₂) (s₂ : Fin l₂ → (Fin n₂ → ℤ)) (t : ℕ) :
    IsNormalAdjacency (DigitalImage.ofSimpleClosedCurve hn₁ ht₁1 ht₁n s₁)
      (DigitalImage.ofSimpleClosedCurve hn₂ ht₂1 ht₂n s₂) t ↔
      1 ≤ t ∧ t ≤ n₁ + n₂ ∧
        ∀ (i₁ j₁ : Fin l₁) (i₂ j₂ : Fin l₂),
          ((SimpleGraph.digitalGridGraph (n₁ + n₂) t).Adj
              (Fin.append (s₁ i₁) (s₂ i₂)) (Fin.append (s₁ j₁) (s₂ j₂)) ↔
            (s₁ i₁ = s₁ j₁ ∧ (SimpleGraph.digitalGridGraph n₂ t₂).Adj (s₂ i₂) (s₂ j₂)) ∨
              (s₂ i₂ = s₂ j₂ ∧ (SimpleGraph.digitalGridGraph n₁ t₁).Adj (s₁ i₁) (s₁ j₁)) ∨
              ((SimpleGraph.digitalGridGraph n₁ t₁).Adj (s₁ i₁) (s₁ j₁) ∧
                (SimpleGraph.digitalGridGraph n₂ t₂).Adj (s₂ i₂) (s₂ j₂))) := by
  rw [DigitalImage.ofSimpleClosedCurve_def, DigitalImage.ofSimpleClosedCurve_def,
    isNormalAdjacency_iff]; dsimp only
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i₁ j₁ i₂ j₂ ↦ ?_, fun h p q _ ↦ ?_⟩
  · let p : Set.range s₁ × Set.range s₂ :=
      (⟨s₁ i₁, Set.mem_range_self i₁⟩, ⟨s₂ i₂, Set.mem_range_self i₂⟩)
    let q : Set.range s₁ × Set.range s₂ :=
      (⟨s₁ j₁, Set.mem_range_self j₁⟩, ⟨s₂ j₂, Set.mem_range_self j₂⟩)
    by_cases hpq : p = q
    · have h1 : s₁ i₁ = s₁ j₁ := congrArg (Subtype.val ∘ Prod.fst) hpq
      have h2 : s₂ i₂ = s₂ j₂ := congrArg (Subtype.val ∘ Prod.snd) hpq
      simp [h1, h2]
    · simpa only [p, q, Subtype.ext_iff, DigitalImage.graph_adj_iff] using h p q hpq
  · rcases p with ⟨⟨_, i₁, rfl⟩, ⟨_, i₂, rfl⟩⟩; rcases q with ⟨⟨_, j₁, rfl⟩, ⟨_, j₂, rfl⟩⟩
    simpa only [Subtype.ext_iff, DigitalImage.graph_adj_iff] using h i₁ j₁ i₂ j₂

private lemma intLine_adj_zero_one :
    DigitalImage.intLine.graph.Adj (DigitalImage.intLineGraphEquiv.symm 0)
      (DigitalImage.intLineGraphEquiv.symm 1) := by
  rw [DigitalImage.intLineGraphEquiv.symm.map_rel_iff, SimpleGraph.intLineGraph_adj]; norm_num

/-- On `DigitalImage.intLine × DigitalImage.intLine` ($\mathbb{Z}^2$), $t = 1$ ($4$-adjacency) is
$C$-compatible. -/
theorem isCCompatibleAdjacency_intLine_one :
    IsCCompatibleAdjacency DigitalImage.intLine DigitalImage.intLine 1 :=
  isCCompatibleAdjacency_one DigitalImage.intLine DigitalImage.intLine rfl rfl

/-- On `DigitalImage.intLine × DigitalImage.intLine` ($\mathbb{Z}^2$), $t = 2$ ($8$-adjacency) is
normal. -/
theorem isNormalAdjacency_intLine_two :
    IsNormalAdjacency DigitalImage.intLine DigitalImage.intLine 2 :=
  isNormalAdjacency_add_dim DigitalImage.intLine DigitalImage.intLine rfl rfl

/-- On `DigitalImage.intLine × DigitalImage.intLine` ($\mathbb{Z}^2$), $t = 1$ ($4$-adjacency) is
not normal. -/
theorem not_isNormalAdjacency_intLine_one :
    ¬ IsNormalAdjacency DigitalImage.intLine DigitalImage.intLine 1 :=
  fun hn ↦ not_isCCompatibleAdjacency_and_isNormalAdjacency intLine_adj_zero_one
    intLine_adj_zero_one 1 ⟨isCCompatibleAdjacency_intLine_one, hn⟩

/-- On `DigitalImage.intLine × DigitalImage.intLine` ($\mathbb{Z}^2$), $t = 2$ ($8$-adjacency) is
not $C$-compatible. -/
theorem not_isCCompatibleAdjacency_intLine_two :
    ¬ IsCCompatibleAdjacency DigitalImage.intLine DigitalImage.intLine 2 :=
  fun hc ↦ not_isCCompatibleAdjacency_and_isNormalAdjacency intLine_adj_zero_one
    intLine_adj_zero_one 2 ⟨hc, isNormalAdjacency_intLine_two⟩

end StructuralLaws

end Papers.arxiv_2309_01438
