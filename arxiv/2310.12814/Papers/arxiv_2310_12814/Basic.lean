module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Satyam Guragain, Ravi
   Srivastava, "On Spectrum of Neighbourhood Corona Product of Signed Graphs", arXiv:2310.12814v1,
   https://arxiv.org/abs/2310.12814v1, DOI: https://doi.org/10.1007/978-981-97-6798-4_7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignedSpectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Foundations for the Spectrum of Neighbourhood Corona Products of Signed Graphs

This module establishes the foundational definitions, matrix block decompositions, spectral
multiset and cospectrality predicates, rational-function shift endomorphism, and Schur-complement
Kronecker determinant identities used to formalize Bishal Sonar, Satyam Guragain, and Ravi
Srivastava's paper *On Spectrum of Neighbourhood Corona Product of Signed Graphs*
(`arXiv:2310.12814v1`).

1. **Mark consistency (`IsMarkConsistent`)**: vertex markings compatible with an edge signature
   via `σ(u, v) = μ(u) μ(v)`, implying Harary balance.
2. **Neighbourhood corona product (`nbhdCoronaGraph`, `nbhdCoronaSig`)**: the signed graph
   `Γ₁ * Γ₂` on `V₁ ⊕ (V₂ × V₁)`, decidable adjacency, vertex degree formulas, and edge signs.
3. **Real spectrum multiset and `M`-cospectrality**: `matrixSpectrum` via characteristic
   polynomial roots and eigenvalues of real Hermitian matrices, together with `AreACospectral`,
   `AreQCospectral`, and `AreLCospectral`.
4. **Rational-function shift endomorphism (`shiftRatFunc`)**: lifting `X ↦ X - r` to `RatFunc F`
   and computing shifted coronals.
5. **Kronecker off-diagonal rank-one blocks and Schur reductions**: `kronRowMul`, `kronColMul`,
   exact block decompositions of `D(Γ₁ * Γ₂)`, `A(Γ₁ * Γ₂)`, `Q(Γ₁ * Γ₂)`, and `L(Γ₁ * Γ₂)`,
   mark-consistent off-diagonal identities, and both general-degree and uniform block-Schur
   characteristic polynomial formulas over `RatFunc F`.

## Main declarations

* `Papers.arxiv_2310_12814.IsMarkConsistent`,
  `Papers.arxiv_2310_12814.IsMarkConsistent.isBalanced`
* `Papers.arxiv_2310_12814.nbhdCoronaGraph`, `Papers.arxiv_2310_12814.nbhdCoronaSig`,
  `Papers.arxiv_2310_12814.degree_nbhdCoronaGraph_inl`,
  `Papers.arxiv_2310_12814.degree_nbhdCoronaGraph_inr`
* `Papers.arxiv_2310_12814.matrixSpectrum`, `Papers.arxiv_2310_12814.AreACospectral`,
  `Papers.arxiv_2310_12814.AreQCospectral`, `Papers.arxiv_2310_12814.AreLCospectral`
* `Papers.arxiv_2310_12814.shiftRatFunc`, `Papers.arxiv_2310_12814.shiftRatFunc_coronal`
* `Papers.arxiv_2310_12814.kronRowMul`, `Papers.arxiv_2310_12814.kronColMul`,
  `Papers.arxiv_2310_12814.signedAdjMatrix_nbhdCorona`,
  `Papers.arxiv_2310_12814.signedSignlessLapMatrix_nbhdCorona`,
  `Papers.arxiv_2310_12814.signedLapMatrix_nbhdCorona`,
  `Papers.arxiv_2310_12814.algebraMap_charpoly_fromBlocks_kron_diagonal`,
  `Papers.arxiv_2310_12814.algebraMap_charpoly_fromBlocks_kron_add_smul_one`

## Source correspondence

Corresponds to the preliminary definitions and matrix block-Schur machinery of Sections 1 and 2 of
Bishal Sonar, Satyam Guragain, and Ravi Srivastava, *On Spectrum of Neighbourhood Corona Product
of Signed Graphs* (`arXiv:2310.12814`): vertex markings, cospectrality, the neighbourhood corona
construction and degree formulas, the Schur-complement block lemma, and the `A`, `Q`, and `L`
block decompositions.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial Kronecker

namespace Papers.arxiv_2310_12814

/-! ### 1. Mark Consistency -/

section MarkConsistency

/-- A vertex marking `μ : V → ℤˣ` is *mark-consistent* with an edge signature `σ` on `G` if
every edge sign equals the product of the markings of its endpoints: `σ(u, v) = μ(u) μ(v)`. -/
def IsMarkConsistent {V : Type*} (G : SimpleGraph V) (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), σ.get u v h = μ u * μ v

/-- Definitional expansion of `IsMarkConsistent`. -/
theorem isMarkConsistent_def {V : Type*} (G : SimpleGraph V) (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) :
    IsMarkConsistent G σ μ = ∀ ⦃u v : V⦄ (h : G.Adj u v), σ.get u v h = μ u * μ v :=
  rfl

/-- Characterization of `IsMarkConsistent`. -/
@[simp, grind =]
theorem isMarkConsistent_iff {V : Type*} (G : SimpleGraph V) (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) :
    IsMarkConsistent G σ μ ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v), σ.get u v h = μ u * μ v :=
  Iff.rfl

/-- Applying mark consistency to an adjacent pair `u ~ v`. -/
theorem IsMarkConsistent.get_eq {V : Type*} {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    {μ : V → ℤˣ} (hμ : IsMarkConsistent G σ μ) {u v : V} (h : G.Adj u v) :
    σ.get u v h = μ u * μ v :=
  hμ h

/-- Every signed graph admitting a consistent vertex marking is balanced. -/
theorem IsMarkConsistent.isBalanced {V : Type*} {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    {μ : V → ℤˣ} (hμ : IsMarkConsistent G σ μ) : SimpleGraph.IsBalanced σ :=
  (SimpleGraph.isBalanced_iff_exists_potential σ).mpr ⟨μ, hμ⟩

/-- The constant all-`+1` marking is consistent with the all-positive signature. -/
theorem isMarkConsistent_allPositive_one {V : Type*} (G : SimpleGraph V) :
    IsMarkConsistent G (SimpleGraph.allPositiveSignature G) (fun _ ↦ 1) :=
  fun _ _ _ ↦ by simp

end MarkConsistency

/-! ### 2. Neighbourhood Corona Product of Signed Graphs -/

section NbhdCorona

/-- The underlying simple graph `G₁ * G₂` of the neighbourhood corona product of `G₁` and `G₂`,
on vertex type `V₁ ⊕ (V₂ × V₁)` where `.inr (v, i)` represents vertex `v` in the `i`-th copy
of `G₂`. -/
def nbhdCoronaGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ (V₂ × V₁)) where
  Adj
    | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂
    | .inl u, .inr p => G₁.Adj u p.2
    | .inr p, .inl u => G₁.Adj p.2 u
    | .inr p₁, .inr p₂ => p₁.2 = p₂.2 ∧ G₂.Adj p₁.1 p₂.1
  symm := ⟨by
    rintro (u₁ | p₁) (u₂ | p₂) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ match x with
    | .inl u => G₁.loopless.irrefl u h
    | .inr p => G₂.loopless.irrefl p.1 h.2⟩

/-- Definitional expansion of `nbhdCoronaGraph`. -/
theorem nbhdCoronaGraph_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    nbhdCoronaGraph G₁ G₂ =
      { Adj := fun x y ↦ match x, y with
          | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂
          | .inl u, .inr p => G₁.Adj u p.2
          | .inr p, .inl u => G₁.Adj p.2 u
          | .inr p₁, .inr p₂ => p₁.2 = p₂.2 ∧ G₂.Adj p₁.1 p₂.1
        symm := ⟨by
          rintro (u₁ | p₁) (u₂ | p₂) h
          · exact h.symm
          · exact h.symm
          · exact h.symm
          · exact ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h ↦ match x with
          | .inl u => G₁.loopless.irrefl u h
          | .inr p => G₂.loopless.irrefl p.1 h.2⟩ } :=
  rfl

/-- Decidable adjacency for `nbhdCoronaGraph G₁ G₂`. -/
instance instDecidableRelNbhdCoronaGraphAdj {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (nbhdCoronaGraph G₁ G₂).Adj
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (G₁.Adj u₁ u₂))
  | .inl u, .inr p => inferInstanceAs (Decidable (G₁.Adj u p.2))
  | .inr p, .inl u => inferInstanceAs (Decidable (G₁.Adj p.2 u))
  | .inr p₁, .inr p₂ => inferInstanceAs (Decidable (p₁.2 = p₂.2 ∧ G₂.Adj p₁.1 p₂.1))

/-- Adjacency between two `G₁`-vertices in `nbhdCoronaGraph G₁ G₂`. -/
@[simp, grind =]
theorem nbhdCoronaGraph_adj_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u₁ u₂ : V₁) :
    (nbhdCoronaGraph G₁ G₂).Adj (.inl u₁) (.inl u₂) ↔ G₁.Adj u₁ u₂ :=
  Iff.rfl

/-- Adjacency between a `G₁`-vertex and a copy vertex in `nbhdCoronaGraph G₁ G₂`. -/
@[simp, grind =]
theorem nbhdCoronaGraph_adj_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) (p : V₂ × V₁) :
    (nbhdCoronaGraph G₁ G₂).Adj (.inl u) (.inr p) ↔ G₁.Adj u p.2 :=
  Iff.rfl

/-- Adjacency between a copy vertex and a `G₁`-vertex in `nbhdCoronaGraph G₁ G₂`. -/
@[simp, grind =]
theorem nbhdCoronaGraph_adj_inr_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (p : V₂ × V₁) (u : V₁) :
    (nbhdCoronaGraph G₁ G₂).Adj (.inr p) (.inl u) ↔ G₁.Adj p.2 u :=
  Iff.rfl

/-- Adjacency between two copy vertices in `nbhdCoronaGraph G₁ G₂`. -/
@[simp, grind =]
theorem nbhdCoronaGraph_adj_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (p₁ p₂ : V₂ × V₁) :
    (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inr p₂) ↔ p₁.2 = p₂.2 ∧ G₂.Adj p₁.1 p₂.1 :=
  Iff.rfl

/-- Degree of an original vertex `.inl u` in `nbhdCoronaGraph G₁ G₂`. -/
theorem degree_nbhdCoronaGraph_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj] (u : V₁) :
    (nbhdCoronaGraph G₁ G₂).degree (.inl u) = (Fintype.card V₂ + 1) * G₁.degree u := by
  classical
  have hdeg := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) (nbhdCoronaGraph G₁ G₂) (.inl u)
  have hdeg1 := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) G₁ u
  simp only [Nat.cast_id] at hdeg hdeg1
  rw [hdeg, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [nbhdCoronaGraph_adj_inl_inl, nbhdCoronaGraph_adj_inl_inr]
  simp_rw [← hdeg1]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Degree of a copy vertex `.inr (v, i)` in `nbhdCoronaGraph G₁ G₂`. -/
theorem degree_nbhdCoronaGraph_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj] (v : V₂) (i : V₁) :
    (nbhdCoronaGraph G₁ G₂).degree (.inr (v, i)) = G₂.degree v + G₁.degree i := by
  classical
  have hdeg := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) (nbhdCoronaGraph G₁ G₂) (.inr (v, i))
  have hdeg1 := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) G₁ i
  have hdeg2 := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) G₂ v
  simp only [Nat.cast_id] at hdeg hdeg1 hdeg2
  rw [hdeg, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [nbhdCoronaGraph_adj_inr_inl, nbhdCoronaGraph_adj_inr_inr]
  have hinner : ∀ v' : V₂,
      (∑ i' : V₁, if i = i' ∧ G₂.Adj v v' then 1 else 0) = if G₂.Adj v v' then 1 else 0 := by
    intro v'
    by_cases hv : G₂.Adj v v'
    · simp [hv, Finset.sum_ite_eq]
    · simp [hv]
  simp_rw [hinner]
  rw [← hdeg1, ← hdeg2, add_comm]

/-- Edge signature of the neighbourhood corona product `(G₁, σ₁, μ₁) * (G₂, σ₂, μ₂)`. -/
def nbhdCoronaSig {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    (nbhdCoronaGraph G₁ G₂).EdgeLabeling ℤˣ :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y h ↦ match x, y, h with
      | .inl u₁, .inl u₂, h => σ₁.get u₁ u₂ h
      | .inl u, .inr p, _ => μ₁ u * μ₂ p.1
      | .inr p, .inl u, _ => μ₁ u * μ₂ p.1
      | .inr p₁, .inr p₂, h => σ₂.get p₁.1 p₂.1 h.2)
    (fun x y h ↦ by
      cases x <;> cases y
      · exact SimpleGraph.EdgeLabeling.get_comm _ _ _
      · rfl
      · rfl
      · exact SimpleGraph.EdgeLabeling.get_comm _ _ _)

/-- Definitional expansion of `nbhdCoronaSig`. -/
theorem nbhdCoronaSig_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂ =
      SimpleGraph.EdgeLabeling.mk
        (fun x y h ↦ match x, y, h with
          | .inl u₁, .inl u₂, h => σ₁.get u₁ u₂ h
          | .inl u, .inr p, _ => μ₁ u * μ₂ p.1
          | .inr p, .inl u, _ => μ₁ u * μ₂ p.1
          | .inr p₁, .inr p₂, h => σ₂.get p₁.1 p₂.1 h.2)
        (fun x y h ↦ by
          cases x <;> cases y
          · exact SimpleGraph.EdgeLabeling.get_comm _ _ _
          · rfl
          · rfl
          · exact SimpleGraph.EdgeLabeling.get_comm _ _ _) :=
  rfl

/-- Edge sign of `nbhdCoronaSig` on an internal `G₁`-edge. -/
@[simp, grind =]
theorem nbhdCoronaSig_get_inl_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {u₁ u₂ : V₁} (h : (nbhdCoronaGraph G₁ G₂).Adj (.inl u₁) (.inl u₂)) :
    (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂).get (.inl u₁) (.inl u₂) h =
      σ₁.get u₁ u₂ ((nbhdCoronaGraph_adj_inl_inl G₁ G₂ u₁ u₂).mp h) :=
  rfl

/-- Edge sign of `nbhdCoronaSig` between `.inl u` and `.inr p`. -/
@[simp, grind =]
theorem nbhdCoronaSig_get_inl_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {u : V₁} {p : V₂ × V₁} (h : (nbhdCoronaGraph G₁ G₂).Adj (.inl u) (.inr p)) :
    (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂).get (.inl u) (.inr p) h = μ₁ u * μ₂ p.1 :=
  rfl

/-- Edge sign of `nbhdCoronaSig` between `.inr p` and `.inl u`. -/
@[simp, grind =]
theorem nbhdCoronaSig_get_inr_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {p : V₂ × V₁} {u : V₁} (h : (nbhdCoronaGraph G₁ G₂).Adj (.inr p) (.inl u)) :
    (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂).get (.inr p) (.inl u) h = μ₁ u * μ₂ p.1 :=
  rfl

/-- Edge sign of `nbhdCoronaSig` on an internal edge of a copy of `G₂`. -/
@[simp, grind =]
theorem nbhdCoronaSig_get_inr_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {p₁ p₂ : V₂ × V₁} (h : (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inr p₂)) :
    (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂).get (.inr p₁) (.inr p₂) h =
      σ₂.get p₁.1 p₂.1 ((nbhdCoronaGraph_adj_inr_inr G₁ G₂ p₁ p₂).mp h).2 :=
  rfl

end NbhdCorona

/-! ### 3. Real Spectrum Multiset and `M`-Cospectrality -/

section SpectrumAndCospectrality

/-- The real spectrum of a matrix `M : Matrix V V ℝ`, defined as the multiset of roots of its
characteristic polynomial. -/
noncomputable def matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : Multiset ℝ :=
  M.charpoly.roots

/-- Definitional expansion of `matrixSpectrum`. -/
theorem matrixSpectrum_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    matrixSpectrum M = M.charpoly.roots :=
  rfl

/-- For a real Hermitian matrix `M`, `matrixSpectrum M` is the image of `hM.eigenvalues₀` on
`Fin (Fintype.card V)`. -/
theorem matrixSpectrum_eq_map_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    matrixSpectrum M = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
  rw [matrixSpectrum_def, hM.roots_charpoly_eq_eigenvalues₀]
  rfl

/-- The spectrum multiset of a real Hermitian matrix has cardinality `Fintype.card V`. -/
theorem card_matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (matrixSpectrum M).card = Fintype.card V := by
  rw [matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin]

/-- Membership in `matrixSpectrum M` for a real Hermitian matrix `M` in terms of
`hM.eigenvalues₀`. -/
theorem mem_matrixSpectrum_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (x : ℝ) :
    x ∈ matrixSpectrum M ↔ ∃ i : Fin (Fintype.card V), hM.eigenvalues₀ i = x := by
  rw [matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.mem_map]
  simp

/-- Membership in `matrixSpectrum M` holds if and only if `x` is a root of `M.charpoly`. -/
theorem mem_matrixSpectrum_iff_isRoot {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : ℝ) :
    x ∈ matrixSpectrum M ↔ M.charpoly.IsRoot x := by
  rw [matrixSpectrum_def, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]

/-- Two real Hermitian matrices have the same spectrum multiset if and only if they have the same
characteristic polynomial. -/
theorem matrixSpectrum_eq_iff_charpoly_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {M₁ : Matrix V₁ V₁ ℝ} {M₂ : Matrix V₂ V₂ ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    matrixSpectrum M₁ = matrixSpectrum M₂ ↔ M₁.charpoly = M₂.charpoly := by
  constructor
  · intro h
    have h1 : M₁.charpoly = (M₁.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      simpa [M₁.charpoly_monic.leadingCoeff] using hM₁.splits_charpoly.eq_prod_roots
    have h2 : M₂.charpoly = (M₂.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      simpa [M₂.charpoly_monic.leadingCoeff] using hM₂.splits_charpoly.eq_prod_roots
    have hroots : M₁.charpoly.roots = M₂.charpoly.roots := h
    rw [h1, h2, hroots]
  · intro h
    rw [matrixSpectrum_def, matrixSpectrum_def, h]

/-- Two signed graphs are `A`-cospectral if their real signed adjacency matrices have equal
characteristic polynomials. -/
def AreACospectral {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) : Prop :=
  (G₁.signedAdjMatrix σ₁ ℝ).charpoly = (G₂.signedAdjMatrix σ₂ ℝ).charpoly

/-- Definitional expansion of `AreACospectral`. -/
theorem areACospectral_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    AreACospectral σ₁ σ₂ =
      ((G₁.signedAdjMatrix σ₁ ℝ).charpoly = (G₂.signedAdjMatrix σ₂ ℝ).charpoly) :=
  rfl

/-- `AreACospectral` is equivalent to equality of the `A`-spectrum multisets. -/
theorem areACospectral_iff_matrixSpectrum_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    AreACospectral σ₁ σ₂ ↔
      matrixSpectrum (G₁.signedAdjMatrix σ₁ ℝ) = matrixSpectrum (G₂.signedAdjMatrix σ₂ ℝ) :=
  (matrixSpectrum_eq_iff_charpoly_eq (G₁.isHermitian_signedAdjMatrix σ₁ ℝ)
    (G₂.isHermitian_signedAdjMatrix σ₂ ℝ)).symm

/-- `A`-cospectral signed graphs have the same number of vertices. -/
theorem AreACospectral.card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} (h : AreACospectral σ₁ σ₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  have hdeg := congrArg Polynomial.natDegree h
  rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hdeg

/-- Two signed graphs are `Q`-cospectral if their real signed signless Laplacian matrices have
equal characteristic polynomials. -/
def AreQCospectral {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) : Prop :=
  (G₁.signedSignlessLapMatrix σ₁ ℝ).charpoly = (G₂.signedSignlessLapMatrix σ₂ ℝ).charpoly

/-- Definitional expansion of `AreQCospectral`. -/
theorem areQCospectral_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    AreQCospectral σ₁ σ₂ =
      ((G₁.signedSignlessLapMatrix σ₁ ℝ).charpoly =
        (G₂.signedSignlessLapMatrix σ₂ ℝ).charpoly) :=
  rfl

/-- `AreQCospectral` is equivalent to equality of the `Q`-spectrum multisets. -/
theorem areQCospectral_iff_matrixSpectrum_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    AreQCospectral σ₁ σ₂ ↔
      matrixSpectrum (G₁.signedSignlessLapMatrix σ₁ ℝ) =
        matrixSpectrum (G₂.signedSignlessLapMatrix σ₂ ℝ) :=
  (matrixSpectrum_eq_iff_charpoly_eq (G₁.isHermitian_signedSignlessLapMatrix σ₁ ℝ)
    (G₂.isHermitian_signedSignlessLapMatrix σ₂ ℝ)).symm

/-- `Q`-cospectral signed graphs have the same number of vertices. -/
theorem AreQCospectral.card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} (h : AreQCospectral σ₁ σ₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  have hdeg := congrArg Polynomial.natDegree h
  rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hdeg

/-- Two signed graphs are `L`-cospectral if their real signed Laplacian matrices have equal
characteristic polynomials. -/
def AreLCospectral {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) : Prop :=
  (G₁.signedLapMatrix σ₁ ℝ).charpoly = (G₂.signedLapMatrix σ₂ ℝ).charpoly

/-- Definitional expansion of `AreLCospectral`. -/
theorem areLCospectral_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    AreLCospectral σ₁ σ₂ =
      ((G₁.signedLapMatrix σ₁ ℝ).charpoly = (G₂.signedLapMatrix σ₂ ℝ).charpoly) :=
  rfl

/-- `AreLCospectral` is equivalent to equality of the `L`-spectrum multisets. -/
theorem areLCospectral_iff_matrixSpectrum_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    AreLCospectral σ₁ σ₂ ↔
      matrixSpectrum (G₁.signedLapMatrix σ₁ ℝ) = matrixSpectrum (G₂.signedLapMatrix σ₂ ℝ) :=
  (matrixSpectrum_eq_iff_charpoly_eq (G₁.isHermitian_signedLapMatrix σ₁ ℝ)
    (G₂.isHermitian_signedLapMatrix σ₂ ℝ)).symm

/-- `L`-cospectral signed graphs have the same number of vertices. -/
theorem AreLCospectral.card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {σ₂ : G₂.EdgeLabeling ℤˣ} (h : AreLCospectral σ₁ σ₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  have hdeg := congrArg Polynomial.natDegree h
  rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hdeg

end SpectrumAndCospectrality

/-! ### 4. Rational-Function Shift Endomorphism -/

section ShiftRatFunc

/-- Composition with `X - C r` on `F[X]` is injective. -/
theorem compRingHom_X_sub_C_injective {F : Type*} [Field F] (r : F) :
    Function.Injective (Polynomial.compRingHom (Polynomial.X - Polynomial.C r)) := by
  intro p q h
  have h' := congrArg (fun f : F[X] ↦ f.comp (Polynomial.X + Polynomial.C r)) h
  simpa [Polynomial.comp_assoc] using h'

/-- The field endomorphism of `RatFunc F` induced by `X ↦ X - C r`. -/
noncomputable def shiftRatFunc {F : Type*} [Field F] (r : F) : RatFunc F →+* RatFunc F :=
  IsFractionRing.lift
    (g := (algebraMap F[X] (RatFunc F)).comp
      (Polynomial.compRingHom (Polynomial.X - Polynomial.C r)))
    ((RatFunc.algebraMap_injective F).comp (compRingHom_X_sub_C_injective r))

/-- Definitional expansion of `shiftRatFunc`. -/
theorem shiftRatFunc_def {F : Type*} [Field F] (r : F) :
    shiftRatFunc r = IsFractionRing.lift
      (g := (algebraMap F[X] (RatFunc F)).comp
        (Polynomial.compRingHom (Polynomial.X - Polynomial.C r)))
      ((RatFunc.algebraMap_injective F).comp (compRingHom_X_sub_C_injective r)) :=
  rfl

/-- Action of `shiftRatFunc r` on polynomial elements of `RatFunc F`. -/
theorem shiftRatFunc_algebraMap {F : Type*} [Field F] (r : F) (p : F[X]) :
    shiftRatFunc r (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) (p.comp (Polynomial.X - Polynomial.C r)) := by
  rw [shiftRatFunc_def]
  exact IsFractionRing.lift_algebraMap
    (g := (algebraMap F[X] (RatFunc F)).comp
      (Polynomial.compRingHom (Polynomial.X - Polynomial.C r)))
    ((RatFunc.algebraMap_injective F).comp (compRingHom_X_sub_C_injective r)) p

/-- `shiftRatFunc r` fixes constant rational functions `RatFunc.C a`. -/
@[simp]
theorem shiftRatFunc_C {F : Type*} [Field F] (r a : F) :
    shiftRatFunc r (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C, shiftRatFunc_algebraMap, Polynomial.C_comp, RatFunc.algebraMap_C]

/-- `shiftRatFunc r` sends `RatFunc.X` to `RatFunc.X - RatFunc.C r`. -/
@[simp]
theorem shiftRatFunc_X {F : Type*} [Field F] (r : F) :
    shiftRatFunc r (RatFunc.X : RatFunc F) = RatFunc.X - RatFunc.C r := by
  rw [← RatFunc.algebraMap_X, shiftRatFunc_algebraMap, Polynomial.X_comp, map_sub,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- `shiftRatFunc r` commutes with division in `RatFunc F`. -/
theorem shiftRatFunc_div {F : Type*} [Field F] (r : F) (x y : RatFunc F) :
    shiftRatFunc r (x / y) = shiftRatFunc r x / shiftRatFunc r y :=
  map_div₀ (shiftRatFunc r) x y

/-- Shifting by `0` is the identity endomorphism on `RatFunc F`. -/
theorem shiftRatFunc_zero {F : Type*} [Field F] :
    shiftRatFunc (0 : F) = RingHom.id (RatFunc F) := by
  refine IsFractionRing.ringHom_ext (A := F[X]) fun p ↦ ?_
  simp [shiftRatFunc_algebraMap]

/-- Evaluating `shiftRatFunc 0` leaves every rational function unchanged. -/
@[simp]
theorem shiftRatFunc_zero_apply {F : Type*} [Field F] (x : RatFunc F) :
    shiftRatFunc (0 : F) x = x := by
  rw [shiftRatFunc_zero, RingHom.id_apply]

/-- Action of `shiftRatFunc r` on the matrix coronal `M.coronal μ`. -/
theorem shiftRatFunc_coronal {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (r : F) (M : Matrix V V F) (μ : V → F) :
    shiftRatFunc r (M.coronal μ) =
      (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ
        ((((RatFunc.X : RatFunc F) - RatFunc.C r) • (1 : Matrix V V (RatFunc F)) -
          M.map (RatFunc.C (K := F)))⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i)) := by
  let f := shiftRatFunc r
  let A : Matrix V V (RatFunc F) :=
    (RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - M.map (RatFunc.C (K := F))
  let Ar : Matrix V V (RatFunc F) :=
    ((RatFunc.X : RatFunc F) - RatFunc.C r) • (1 : Matrix V V (RatFunc F)) -
      M.map (RatFunc.C (K := F))
  have hAmap : A.map f = Ar := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, Ar, f]
    · simp [A, Ar, f, hij]
  have hAunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.isUnit_X_smul_one_sub_ratFunc M)
  have hinv_eq : A⁻¹.map f = Ar⁻¹ := by
    have hmul : A⁻¹.map f * Ar = 1 := by
      calc A⁻¹.map f * Ar = A⁻¹.map f * A.map f := by rw [hAmap]
        _ = (A⁻¹ * A).map f := by rw [Matrix.map_mul]
        _ = (1 : Matrix V V (RatFunc F)).map f := by rw [Matrix.nonsing_inv_mul A hAunit]
        _ = 1 := Matrix.map_one f (map_zero f) (map_one f)
    exact (Matrix.inv_eq_left_inv hmul).symm
  have hinv_apply (i x : V) : f (A⁻¹ i x) = Ar⁻¹ i x := by
    rw [← Matrix.map_apply (f := f), hinv_eq]
  have hvec : (fun i ↦ f (RatFunc.C (μ i))) = fun i ↦ RatFunc.C (μ i) := by
    ext i
    simp [f]
  have hmulVec :
      (fun i ↦ f ((A⁻¹ *ᵥ fun j ↦ RatFunc.C (μ j)) i)) = Ar⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i) := by
    ext i
    simp [Matrix.mulVec, dotProduct, hinv_apply, f]
  change f ((fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (A⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i))) =
    (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (Ar⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i))
  calc f ((fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (A⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i)))
      = (fun i ↦ f (RatFunc.C (μ i))) ⬝ᵥ fun i ↦ f ((A⁻¹ *ᵥ fun j ↦ RatFunc.C (μ j)) i) := by
          simp [dotProduct]
    _ = (fun i ↦ RatFunc.C (μ i)) ⬝ᵥ (Ar⁻¹ *ᵥ fun i ↦ RatFunc.C (μ i)) := by
          rw [hvec]; exact congrArg ((fun i ↦ RatFunc.C (μ i)) ⬝ᵥ ·) hmulVec

end ShiftRatFunc

/-! ### 5. Kronecker Rank-One Blocks, Block Decompositions, and Schur Reductions -/

section KronBlocks

/-- Row-Kronecker rank-one block `(vᵀ ⊗ B)` of shape `V₁ × (V₂ × V₁)` defined by
`(kronRowMul v B) u (j, w) = v j * B u w`. -/
def kronRowMul {V₁ V₂ R : Type*} [Mul R] (v : V₂ → R) (B : Matrix V₁ V₁ R) :
    Matrix V₁ (V₂ × V₁) R :=
  Matrix.of fun u p ↦ v p.1 * B u p.2

/-- Definitional expansion of `kronRowMul`. -/
theorem kronRowMul_def {V₁ V₂ R : Type*} [Mul R] (v : V₂ → R) (B : Matrix V₁ V₁ R) :
    kronRowMul v B = Matrix.of fun u p ↦ v p.1 * B u p.2 :=
  rfl

/-- Entrywise formula for `kronRowMul`. -/
@[simp, grind =]
theorem kronRowMul_apply {V₁ V₂ R : Type*} [Mul R] (v : V₂ → R) (B : Matrix V₁ V₁ R)
    (u : V₁) (p : V₂ × V₁) :
    kronRowMul v B u p = v p.1 * B u p.2 :=
  rfl

/-- Column-Kronecker rank-one block `(v ⊗ C)` of shape `(V₂ × V₁) × V₁` defined by
`(kronColMul v C) (j, w) u = v j * C w u`. -/
def kronColMul {V₁ V₂ R : Type*} [Mul R] (v : V₂ → R) (C : Matrix V₁ V₁ R) :
    Matrix (V₂ × V₁) V₁ R :=
  Matrix.of fun p u ↦ v p.1 * C p.2 u

/-- Definitional expansion of `kronColMul`. -/
theorem kronColMul_def {V₁ V₂ R : Type*} [Mul R] (v : V₂ → R) (C : Matrix V₁ V₁ R) :
    kronColMul v C = Matrix.of fun p u ↦ v p.1 * C p.2 u :=
  rfl

/-- Entrywise formula for `kronColMul`. -/
@[simp, grind =]
theorem kronColMul_apply {V₁ V₂ R : Type*} [Mul R] (v : V₂ → R) (C : Matrix V₁ V₁ R)
    (p : V₂ × V₁) (u : V₁) :
    kronColMul v C p u = v p.1 * C p.2 u :=
  rfl

/-- Negation pulls into the matrix factor of `kronRowMul`. -/
theorem kronRowMul_neg {V₁ V₂ R : Type*} [Ring R] (v : V₂ → R) (B : Matrix V₁ V₁ R) :
    -kronRowMul v B = kronRowMul v (-B) := by
  ext u p
  simp

/-- Negation pulls into the matrix factor of `kronColMul`. -/
theorem kronColMul_neg {V₁ V₂ R : Type*} [Ring R] (v : V₂ → R) (C : Matrix V₁ V₁ R) :
    -kronColMul v C = kronColMul v (-C) := by
  ext p u
  simp

/-- Mapping a ring homomorphism over `kronRowMul`. -/
theorem kronRowMul_map {V₁ V₂ R S F : Type*} [Mul R] [Mul S] [FunLike F R S]
    [MulHomClass F R S] (v : V₂ → R) (B : Matrix V₁ V₁ R) (f : F) :
    (kronRowMul v B).map f = kronRowMul (fun j ↦ f (v j)) (B.map f) := by
  ext u p
  simp [map_mul]

/-- Mapping a ring homomorphism over `kronColMul`. -/
theorem kronColMul_map {V₁ V₂ R S F : Type*} [Mul R] [Mul S] [FunLike F R S]
    [MulHomClass F R S] (v : V₂ → R) (C : Matrix V₁ V₁ R) (f : F) :
    (kronColMul v C).map f = kronColMul (fun j ↦ f (v j)) (C.map f) := by
  ext p u
  simp [map_mul]

/-- Contraction of a block-diagonal matrix between `kronRowMul` and `kronColMul`. -/
theorem kronRowMul_mul_blockDiagonal_mul_kronColMul {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [CommSemiring R] (v : V₂ → R) (B C : Matrix V₁ V₁ R)
    (A : V₁ → Matrix V₂ V₂ R) :
    kronRowMul v B * Matrix.blockDiagonal A * kronColMul v C =
      Matrix.of fun u w ↦ ∑ i : V₁, B u i * (v ⬝ᵥ (A i *ᵥ v)) * C i w := by
  ext u w
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, kronRowMul_apply, kronColMul_apply,
    Matrix.blockDiagonal_apply, Matrix.of_apply]
  have hinner : ∀ (q₁ : V₂) (i : V₁),
      (∑ x : V₂, ∑ x_1 : V₁, v x * B u x_1 * if x_1 = i then A x_1 x q₁ else 0) =
        B u i * ∑ x : V₂, v x * A i x q₁ := by
    intro q₁ i
    have hswap : ∀ x : V₂,
        (∑ x_1 : V₁, v x * B u x_1 * if x_1 = i then A x_1 x q₁ else 0) =
          v x * B u i * A i x q₁ := by
      intro x
      simp [mul_ite]
    simp_rw [hswap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
  ring

end KronBlocks

section NbhdCoronaMatrices

/-- Block decomposition of the degree matrix of `nbhdCoronaGraph G₁ G₂`. -/
theorem degMatrix_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (R : Type*) [Ring R] :
    (nbhdCoronaGraph G₁ G₂).degMatrix R =
      Matrix.fromBlocks (((Fintype.card V₂ + 1 : ℕ) : R) • G₁.degMatrix R) 0 0
        (G₂.degMatrix R ⊗ₖ (1 : Matrix V₁ V₁ R) + (1 : Matrix V₂ V₂ R) ⊗ₖ G₁.degMatrix R) := by
  ext (u₁ | p₁) (u₂ | p₂)
  · by_cases h : u₁ = u₂
    · subst h
      simp [SimpleGraph.degMatrix, degree_nbhdCoronaGraph_inl]
    · simp [SimpleGraph.degMatrix, h]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases h : p₁ = p₂
    · subst h
      rcases p₁ with ⟨v, i⟩
      simp [SimpleGraph.degMatrix, degree_nbhdCoronaGraph_inr, add_comm]
    · have hne : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
        by_contra hcon
        push Not at hcon
        exact h (Prod.ext hcon.1 hcon.2)
      rcases hne with h1 | h2
      · simp [SimpleGraph.degMatrix, h, h1]
      · simp [SimpleGraph.degMatrix, h, h2]

/-- Block decomposition of the signed adjacency matrix of `(nbhdCoronaGraph G₁ G₂, nbhdCoronaSig)`.
-/
theorem signedAdjMatrix_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (R : Type*) [Ring R] :
    (nbhdCoronaGraph G₁ G₂).signedAdjMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) R =
      Matrix.fromBlocks (G₁.signedAdjMatrix σ₁ R)
        (kronRowMul (fun v ↦ ((μ₂ v : ℤ) : R)) (SimpleGraph.signDiagMatrix μ₁ R * G₁.adjMatrix R))
        (kronColMul (fun v ↦ ((μ₂ v : ℤ) : R)) (G₁.adjMatrix R * SimpleGraph.signDiagMatrix μ₁ R))
        (G₂.signedAdjMatrix σ₂ R ⊗ₖ (1 : Matrix V₁ V₁ R)) := by
  ext (u₁ | p₁) (u₂ | p₂)
  · by_cases h : G₁.Adj u₁ u₂
    · simp [SimpleGraph.signedAdjMatrix_apply, h]
    · simp [SimpleGraph.signedAdjMatrix_apply, h]
  · simp only [Matrix.fromBlocks_apply₁₂, kronRowMul_apply, SimpleGraph.signedAdjMatrix_apply,
      SimpleGraph.signDiagMatrix_def, Matrix.diagonal_mul, SimpleGraph.adjMatrix_apply]
    by_cases h : G₁.Adj u₁ p₂.2
    · have h' : (nbhdCoronaGraph G₁ G₂).Adj (.inl u₁) (.inr p₂) := h
      rw [dite_eq_left h', nbhdCoronaSig_get_inl_inr, ite_eq_left h, mul_one, mul_comm (μ₁ u₁),
        Units.val_mul, Int.cast_mul]
    · have h' : ¬ (nbhdCoronaGraph G₁ G₂).Adj (.inl u₁) (.inr p₂) := h
      rw [dite_eq_right h', ite_eq_right h, mul_zero, mul_zero]
  · simp only [Matrix.fromBlocks_apply₂₁, kronColMul_apply, SimpleGraph.signedAdjMatrix_apply,
      SimpleGraph.signDiagMatrix_def, Matrix.mul_diagonal, SimpleGraph.adjMatrix_apply]
    by_cases h : G₁.Adj p₁.2 u₂
    · have h' : (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inl u₂) := h
      rw [dite_eq_left h', nbhdCoronaSig_get_inr_inl, ite_eq_left h, one_mul, mul_comm (μ₁ u₂),
        Units.val_mul, Int.cast_mul]
    · have h' : ¬ (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inl u₂) := h
      rw [dite_eq_right h', ite_eq_right h, zero_mul, mul_zero]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.kroneckerMap_apply,
      SimpleGraph.signedAdjMatrix_apply, Matrix.one_apply]
    by_cases hp : p₁.2 = p₂.2
    · by_cases hg : G₂.Adj p₁.1 p₂.1
      · have h' : (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inr p₂) := ⟨hp, hg⟩
        rw [dite_eq_left h', nbhdCoronaSig_get_inr_inr, dite_eq_left hg, ite_eq_left hp, mul_one]
      · have h' : ¬ (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inr p₂) := fun h ↦ hg h.2
        rw [dite_eq_right h', dite_eq_right hg, zero_mul]
    · have h' : ¬ (nbhdCoronaGraph G₁ G₂).Adj (.inr p₁) (.inr p₂) := fun h ↦ hp h.1
      rw [dite_eq_right h', ite_eq_right hp, mul_zero]

/-- Block decomposition of the signed signless Laplacian matrix of
`(nbhdCoronaGraph G₁ G₂, nbhdCoronaSig)`. -/
theorem signedSignlessLapMatrix_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (R : Type*) [Ring R] :
    (nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) R =
      Matrix.fromBlocks ((Fintype.card V₂ : R) • G₁.degMatrix R + G₁.signedSignlessLapMatrix σ₁ R)
        (kronRowMul (fun v ↦ ((μ₂ v : ℤ) : R)) (SimpleGraph.signDiagMatrix μ₁ R * G₁.adjMatrix R))
        (kronColMul (fun v ↦ ((μ₂ v : ℤ) : R)) (G₁.adjMatrix R * SimpleGraph.signDiagMatrix μ₁ R))
        (G₂.signedSignlessLapMatrix σ₂ R ⊗ₖ (1 : Matrix V₁ V₁ R) +
          (1 : Matrix V₂ V₂ R) ⊗ₖ G₁.degMatrix R) := by
  rw [SimpleGraph.signedSignlessLapMatrix_def, degMatrix_nbhdCorona, signedAdjMatrix_nbhdCorona,
    Matrix.fromBlocks_add, zero_add, zero_add]
  congr 1
  · rw [SimpleGraph.signedSignlessLapMatrix_def, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      add_assoc]
  · rw [SimpleGraph.signedSignlessLapMatrix_def, Matrix.add_kronecker]
    abel

/-- Block decomposition of the signed Laplacian matrix of
`(nbhdCoronaGraph G₁ G₂, nbhdCoronaSig)`. -/
theorem signedLapMatrix_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (R : Type*) [Ring R] :
    (nbhdCoronaGraph G₁ G₂).signedLapMatrix (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) R =
      Matrix.fromBlocks ((Fintype.card V₂ : R) • G₁.degMatrix R + G₁.signedLapMatrix σ₁ R)
        (kronRowMul (fun v ↦ ((μ₂ v : ℤ) : R))
          (-(SimpleGraph.signDiagMatrix μ₁ R * G₁.adjMatrix R)))
        (kronColMul (fun v ↦ ((μ₂ v : ℤ) : R))
          (-(G₁.adjMatrix R * SimpleGraph.signDiagMatrix μ₁ R)))
        (G₂.signedLapMatrix σ₂ R ⊗ₖ (1 : Matrix V₁ V₁ R) +
          (1 : Matrix V₂ V₂ R) ⊗ₖ G₁.degMatrix R) := by
  rw [SimpleGraph.signedLapMatrix_def, degMatrix_nbhdCorona, signedAdjMatrix_nbhdCorona]
  ext (u₁ | p₁) (u₂ | p₂)
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, SimpleGraph.signedLapMatrix_def,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_sub_assoc]
  · simp
  · simp
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.kroneckerMap_apply, SimpleGraph.signedLapMatrix_def]
    rw [sub_mul]
    abel

/-- Under mark consistency `IsMarkConsistent G₁ σ₁ μ₁`, `signDiagMatrix μ₁ R * G₁.adjMatrix R`
equals `G₁.signedAdjMatrix σ₁ R * signDiagMatrix μ₁ R`. -/
theorem IsMarkConsistent.signDiagMatrix_mul_adjMatrix {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    (hμ : IsMarkConsistent G₁ σ₁ μ₁) (R : Type*) [Ring R] :
    SimpleGraph.signDiagMatrix μ₁ R * G₁.adjMatrix R =
      G₁.signedAdjMatrix σ₁ R * SimpleGraph.signDiagMatrix μ₁ R := by
  ext u v
  rw [SimpleGraph.signDiagMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.signedAdjMatrix_apply]
  by_cases h : G₁.Adj u v
  · rw [ite_eq_left h, dite_eq_left h, mul_one, hμ.get_eq h, Units.val_mul, Int.cast_mul,
      mul_assoc, ← Int.cast_mul, ← Units.val_mul]
    rcases Int.units_eq_one_or (μ₁ v) with hv | hv <;> simp [hv]
  · rw [ite_eq_right h, dite_eq_right h, mul_zero, zero_mul]

/-- Under mark consistency `IsMarkConsistent G₁ σ₁ μ₁`, `G₁.adjMatrix R * signDiagMatrix μ₁ R`
equals `signDiagMatrix μ₁ R * G₁.signedAdjMatrix σ₁ R`. -/
theorem IsMarkConsistent.adjMatrix_mul_signDiagMatrix {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    (hμ : IsMarkConsistent G₁ σ₁ μ₁) (R : Type*) [Ring R] :
    G₁.adjMatrix R * SimpleGraph.signDiagMatrix μ₁ R =
      SimpleGraph.signDiagMatrix μ₁ R * G₁.signedAdjMatrix σ₁ R := by
  ext u v
  rw [SimpleGraph.signDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.signedAdjMatrix_apply]
  by_cases h : G₁.Adj u v
  · rw [ite_eq_left h, dite_eq_left h, one_mul, hμ.get_eq h, Units.val_mul, Int.cast_mul,
      ← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
    rcases Int.units_eq_one_or (μ₁ u) with hu | hu <;> simp [hu]
  · rw [ite_eq_right h, dite_eq_right h, zero_mul, mul_zero]

/-- Under mark consistency, the product of the two off-diagonal `G₁`-factors equals
`(G₁.signedAdjMatrix σ₁ R) ^ 2`. -/
theorem IsMarkConsistent.offDiag_mul {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} {μ₁ : V₁ → ℤˣ}
    (hμ : IsMarkConsistent G₁ σ₁ μ₁) (R : Type*) [Ring R] :
    (SimpleGraph.signDiagMatrix μ₁ R * G₁.adjMatrix R) *
        (G₁.adjMatrix R * SimpleGraph.signDiagMatrix μ₁ R) =
      G₁.signedAdjMatrix σ₁ R ^ 2 := by
  rw [hμ.signDiagMatrix_mul_adjMatrix R, hμ.adjMatrix_mul_signDiagMatrix R, Matrix.mul_assoc,
    ← Matrix.mul_assoc (SimpleGraph.signDiagMatrix μ₁ R), SimpleGraph.signDiagMatrix_mul_self,
    Matrix.one_mul, sq]

end NbhdCoronaMatrices

section BlockSchurReduction

/-- General-degree block-Schur characteristic polynomial formula over `RatFunc F` for a block
matrix whose bottom-right block is `M₂ ⊗ₖ 1 + 1 ⊗ₖ Matrix.diagonal d₁` and whose off-diagonal
blocks are `kronRowMul μ₂ B₁` and `kronColMul μ₂ C₁`. -/
theorem algebraMap_charpoly_fromBlocks_kron_diagonal
    {V₁ V₂ F : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Field F]
    (M₁ B₁ C₁ : Matrix V₁ V₁ F) (M₂ : Matrix V₂ V₂ F) (μ₂ : V₂ → F) (d₁ : V₁ → F) :
    algebraMap F[X] (RatFunc F)
      (Matrix.fromBlocks M₁ (kronRowMul μ₂ B₁) (kronColMul μ₂ C₁)
        (M₂ ⊗ₖ (1 : Matrix V₁ V₁ F) + (1 : Matrix V₂ V₂ F) ⊗ₖ Matrix.diagonal d₁)).charpoly =
      (∏ i : V₁, shiftRatFunc (d₁ i) (algebraMap F[X] (RatFunc F) M₂.charpoly)) *
        ((RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) - M₁.map (RatFunc.C (K := F)) -
          Matrix.of fun u w ↦ ∑ i : V₁,
            RatFunc.C (B₁ u i) * shiftRatFunc (d₁ i) (M₂.coronal μ₂) * RatFunc.C (C₁ i w)).det := by
  let D := M₂ ⊗ₖ (1 : Matrix V₁ V₁ F) + (1 : Matrix V₂ V₂ F) ⊗ₖ Matrix.diagonal d₁
  let M₂₂ : Matrix (V₂ × V₁) (V₂ × V₁) (RatFunc F) :=
    (RatFunc.X : RatFunc F) • (1 : Matrix (V₂ × V₁) (V₂ × V₁) (RatFunc F)) -
      D.map (RatFunc.C (K := F))
  let K : V₁ → Matrix V₂ V₂ (RatFunc F) := fun i ↦
    ((RatFunc.X : RatFunc F) - RatFunc.C (d₁ i)) • (1 : Matrix V₂ V₂ (RatFunc F)) -
      M₂.map (RatFunc.C (K := F))
  have hM₂₂ : M₂₂ = Matrix.blockDiagonal K := by
    ext ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
    simp only [M₂₂, D, K, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.blockDiagonal_apply,
      smul_eq_mul, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hv : v₁ = v₂ <;> simp [hi, hv]
    ring
  have hK_map (i : V₁) :
      ((RatFunc.X : RatFunc F) • (1 : Matrix V₂ V₂ (RatFunc F)) -
        M₂.map (RatFunc.C (K := F))).map (shiftRatFunc (d₁ i)) = K i := by
    ext v₁ v₂
    by_cases hv : v₁ = v₂
    · subst hv; simp [K]
    · simp [K, hv]
  have hK_det (i : V₁) :
      (K i).det = shiftRatFunc (d₁ i) (algebraMap F[X] (RatFunc F) M₂.charpoly) := by
    rw [← hK_map i, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Matrix.det_X_smul_one_sub_ratFunc M₂]
  have hK_unit (i : V₁) : IsUnit (K i).det := by
    rw [hK_det i, isUnit_iff_ne_zero]
    have hne : algebraMap F[X] (RatFunc F) M₂.charpoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic M₂).ne_zero
    exact (map_ne_zero (shiftRatFunc (d₁ i))).mpr hne
  have hM₂₂_inv : M₂₂⁻¹ = Matrix.blockDiagonal (fun i ↦ (K i)⁻¹) := by
    have hmul : Matrix.blockDiagonal (fun i ↦ (K i)⁻¹) * M₂₂ = 1 := by
      rw [hM₂₂, ← Matrix.blockDiagonal_mul]
      have h1 : (fun i ↦ (K i)⁻¹ * K i) = 1 :=
        funext fun i ↦ Matrix.nonsing_inv_mul (K i) (hK_unit i)
      rw [h1, Matrix.blockDiagonal_one]
    exact Matrix.inv_eq_left_inv hmul
  have hD_char : algebraMap F[X] (RatFunc F) D.charpoly =
      ∏ i : V₁, shiftRatFunc (d₁ i) (algebraMap F[X] (RatFunc F) M₂.charpoly) := by
    rw [← Matrix.det_X_smul_one_sub_ratFunc D]
    change M₂₂.det = _
    rw [hM₂₂, Matrix.det_blockDiagonal]
    exact Finset.prod_congr rfl fun i _ ↦ hK_det i
  have hschur :
      (kronRowMul μ₂ B₁).map (RatFunc.C (K := F)) * M₂₂⁻¹ *
          (kronColMul μ₂ C₁).map (RatFunc.C (K := F)) =
        Matrix.of fun u w ↦ ∑ i : V₁,
          RatFunc.C (B₁ u i) * shiftRatFunc (d₁ i) (M₂.coronal μ₂) * RatFunc.C (C₁ i w) := by
    rw [kronRowMul_map, kronColMul_map, hM₂₂_inv, kronRowMul_mul_blockDiagonal_mul_kronColMul]
    ext u w
    simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shiftRatFunc_coronal (d₁ i) M₂ μ₂]
    rfl
  rw [Matrix.algebraMap_charpoly_fromBlocks, hD_char]
  change _ * (_ - (kronRowMul μ₂ B₁).map (RatFunc.C (K := F)) * M₂₂⁻¹ *
    (kronColMul μ₂ C₁).map (RatFunc.C (K := F))).det = _
  rw [hschur]

/-- Regular/uniform specialization of `algebraMap_charpoly_fromBlocks_kron_diagonal` when
`D₁ = r • 1`, matching `(M₂ + r • 1) ⊗ₖ 1`. -/
theorem algebraMap_charpoly_fromBlocks_kron_add_smul_one
    {V₁ V₂ F : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Field F]
    (M₁ B₁ C₁ : Matrix V₁ V₁ F) (M₂ : Matrix V₂ V₂ F) (μ₂ : V₂ → F) (r : F) :
    algebraMap F[X] (RatFunc F)
      (Matrix.fromBlocks M₁ (kronRowMul μ₂ B₁) (kronColMul μ₂ C₁)
        ((M₂ + r • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F))).charpoly =
      (shiftRatFunc r (algebraMap F[X] (RatFunc F) M₂.charpoly)) ^ Fintype.card V₁ *
        ((RatFunc.X : RatFunc F) • (1 : Matrix V₁ V₁ (RatFunc F)) - M₁.map (RatFunc.C (K := F)) -
          shiftRatFunc r (M₂.coronal μ₂) • (B₁ * C₁).map (RatFunc.C (K := F))).det := by
  have hkron : (M₂ + r • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F) =
      M₂ ⊗ₖ (1 : Matrix V₁ V₁ F) +
        (1 : Matrix V₂ V₂ F) ⊗ₖ Matrix.diagonal (fun _ : V₁ ↦ r) := by
    ext ⟨v₁, i₁⟩ ⟨v₂, i₂⟩
    by_cases hv : v₁ = v₂ <;> by_cases hi : i₁ = i₂ <;> simp [hv, hi]
  have hprod : (∏ _i : V₁, shiftRatFunc r (algebraMap F[X] (RatFunc F) M₂.charpoly)) =
      (shiftRatFunc r (algebraMap F[X] (RatFunc F) M₂.charpoly)) ^ Fintype.card V₁ := by
    rw [Finset.prod_const, Finset.card_univ]
  have hmat : (Matrix.of fun u w ↦ ∑ i : V₁,
        RatFunc.C (B₁ u i) * shiftRatFunc r (M₂.coronal μ₂) * RatFunc.C (C₁ i w)) =
      shiftRatFunc r (M₂.coronal μ₂) • (B₁ * C₁).map (RatFunc.C (K := F)) := by
    ext u w
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hkron, algebraMap_charpoly_fromBlocks_kron_diagonal, hprod, hmat]

/-- Cospectrality invariance for the general-degree Kronecker block matrix: equal `charpoly` and
`coronal` of the second factor yield equal characteristic polynomials. -/
theorem charpoly_fromBlocks_kron_diagonal_eq_of_charpoly_eq_of_coronal_eq
    {V₁ V₂ V₂' F : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₂'] [DecidableEq V₂'] [Field F]
    (M₁ B₁ C₁ : Matrix V₁ V₁ F) (d₁ : V₁ → F)
    {M₂ : Matrix V₂ V₂ F} {M₂' : Matrix V₂' V₂' F} {μ₂ : V₂ → F} {μ₂' : V₂' → F}
    (hchar : M₂.charpoly = M₂'.charpoly) (hcor : M₂.coronal μ₂ = M₂'.coronal μ₂') :
    (Matrix.fromBlocks M₁ (kronRowMul μ₂ B₁) (kronColMul μ₂ C₁)
        (M₂ ⊗ₖ (1 : Matrix V₁ V₁ F) + (1 : Matrix V₂ V₂ F) ⊗ₖ Matrix.diagonal d₁)).charpoly =
      (Matrix.fromBlocks M₁ (kronRowMul μ₂' B₁) (kronColMul μ₂' C₁)
        (M₂' ⊗ₖ (1 : Matrix V₁ V₁ F) + (1 : Matrix V₂' V₂' F) ⊗ₖ Matrix.diagonal d₁)).charpoly := by
  apply RatFunc.algebraMap_injective F
  rw [algebraMap_charpoly_fromBlocks_kron_diagonal, algebraMap_charpoly_fromBlocks_kron_diagonal,
    hchar, hcor]

/-- Cospectrality invariance for the uniform Kronecker block matrix: equal `charpoly` and
`coronal` of the second factor yield equal characteristic polynomials. -/
theorem charpoly_fromBlocks_kron_add_smul_one_eq_of_charpoly_eq_of_coronal_eq
    {V₁ V₂ V₂' F : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₂'] [DecidableEq V₂'] [Field F]
    (M₁ B₁ C₁ : Matrix V₁ V₁ F) (r : F)
    {M₂ : Matrix V₂ V₂ F} {M₂' : Matrix V₂' V₂' F} {μ₂ : V₂ → F} {μ₂' : V₂' → F}
    (hchar : M₂.charpoly = M₂'.charpoly) (hcor : M₂.coronal μ₂ = M₂'.coronal μ₂') :
    (Matrix.fromBlocks M₁ (kronRowMul μ₂ B₁) (kronColMul μ₂ C₁)
        ((M₂ + r • (1 : Matrix V₂ V₂ F)) ⊗ₖ (1 : Matrix V₁ V₁ F))).charpoly =
      (Matrix.fromBlocks M₁ (kronRowMul μ₂' B₁) (kronColMul μ₂' C₁)
        ((M₂' + r • (1 : Matrix V₂' V₂' F)) ⊗ₖ (1 : Matrix V₁ V₁ F))).charpoly := by
  apply RatFunc.algebraMap_injective F
  rw [algebraMap_charpoly_fromBlocks_kron_add_smul_one,
    algebraMap_charpoly_fromBlocks_kron_add_smul_one, hchar, hcor]

end BlockSchurReduction

end Papers.arxiv_2310_12814
