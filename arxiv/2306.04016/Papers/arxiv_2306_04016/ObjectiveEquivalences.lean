module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2306_04016.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Matching Objective Equivalences and Seeded Reduction

This module formalizes the Frobenius, disagreeing-pair, trace, and seeded-reduction objective
equivalences from Sections 2, 3.2, and 6 of Meng, Lou, Lin, Lyzinski, and Fishkind
(`arXiv:2306.04016v2`) under standard Lean axioms:

- **Frobenius & trace (Section 2)**: `frobeniusNormSq`, `unorderedDisagreeingPairCount`,
  `frobeniusNormSq_sub_conj_eq_disagreeingPairCount`, `frobeniusNormSq_sub_conj_eq_trace`,
  `isMaxOn_matchingTraceObj_iff_isMinOn_frobeniusNormSq`.
- **Subgraph bijection vs. `Π_{m,n,K}` (Section 2.1)**: `matrixOfSubgraphBijection`,
  `exists_subgraphBijection_of_mem_partialPermMatrices`,
  `isMaxOn_matchingTraceObj_matrixOfSubgraphBijection_iff`.
- **General `(δ₁, δ₂, δ₃)` equivalence (Section 2, `δ₁ ≠ δ₂`)**:
  `frobeniusNormSq_paramAdjMatrix_sub_conj`, `isMinOn_frobeniusNormSq_paramAdjMatrix_iff`.
- **`{0, 1}` counterexample (Sections 2.1, 3.2)**:
  `exists_counterexample_zeroOneAdj_trace_not_equiv_subgraphMatching` (`Fin 4`, `K = 3`).
- **Seeded reduction (Section 2.1)**: `isMaxOn_matchingTraceObj_fixingSeeds_iff`,
  `reindex_seedDirectSum_mem_partialPermMatrices_iff`, `existsUnique_seedDirectSum_of_fixingSeeds`.
- **Diagonal shift invariance (Section 6)**: `matchingTraceObj_zeroDiag_eq_sub`,
  `isMaxOn_matchingTraceObj_zeroDiag_iff`.

## Source correspondence

`ssSGM.tex`: Section 2 (`\label{sec:gmp}`, lines 132–237), Section 3.2 (lines 424–425), Section
6 (`\label{section:theo}`,
lines 733–746).

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2306_04016

/-! ### Graph Matching Frobenius and Trace Objective Equivalences -/

section ObjectiveEquivalences

/-- The squared Frobenius norm `∑ i, ∑ j, (A i j) ^ 2` of a real `m × n` matrix `A`. -/
@[expose]
def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Definitional equality for `frobeniusNormSq`. -/
lemma frobeniusNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := rfl

/-- `frobeniusNormSq A` equals `Matrix.trace (Aᵀ * A)`. -/
theorem frobeniusNormSq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = Matrix.trace (Aᵀ * A) := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- `frobeniusNormSq A` equals `Matrix.trace (A * Aᵀ)`. -/
theorem frobeniusNormSq_eq_trace_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = Matrix.trace (A * Aᵀ) := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, sq]

/-- The number of unordered disagreeing vertex pairs `{u, v} ⊆ Ω` (represented with `u < v`)
under a bijection `ϕ : Ω ≃ Λ` between vertex subsets `Ω : Finset V` and `Λ : Finset W`. -/
@[expose]
noncomputable def unorderedDisagreeingPairCount {V W : Type*} [LinearOrder V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (Ω : Finset V) (Λ : Finset W) (ϕ : Ω ≃ Λ) : ℕ := by
  classical
  exact ((Ω ×ˢ Ω).filter fun p : V × V ↦
    if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then
      p.1 < p.2 ∧ ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩))
    else False).card

/-- Definitional equality for `unorderedDisagreeingPairCount`. -/
lemma unorderedDisagreeingPairCount_def {V W : Type*} [LinearOrder V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (Ω : Finset V) (Λ : Finset W) (ϕ : Ω ≃ Λ) :
    unorderedDisagreeingPairCount G H Ω Λ ϕ = by
      classical
      exact ((Ω ×ˢ Ω).filter fun p : V × V ↦
        if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then
          p.1 < p.2 ∧ ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩))
        else False).card := rfl

/-- The ordered disagreeing pair count is twice the unordered disagreeing pair count. -/
theorem disagreeingPairCount_eq_two_mul_unordered {V W : Type*} [LinearOrder V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (Ω : Finset V) (Λ : Finset W) (ϕ : Ω ≃ Λ) :
    disagreeingPairCount G H Ω Λ ϕ = 2 * unorderedDisagreeingPairCount G H Ω Λ ϕ := by
  classical
  let pred : V × V → Prop := fun p ↦ if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then
    ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩)) else False
  let S := (Ω ×ˢ Ω).filter pred
  let Slt := S.filter fun p ↦ p.1 < p.2
  let Sgt := S.filter fun p ↦ p.2 < p.1
  have hS_eq : S.card = disagreeingPairCount G H Ω Λ ϕ := by
    rw [disagreeingPairCount_def]; congr 1; ext p; simp [S, pred]
  have hSlt_eq : Slt.card = unorderedDisagreeingPairCount G H Ω Λ ϕ := by
    rw [unorderedDisagreeingPairCount_def]; congr 1; ext p
    simp only [Slt, S, pred, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨⟨hp, hpred⟩, hlt⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hcond⟩ ↦ ?_⟩
    · simp only [hp] at hpred ⊢; exact ⟨hlt, hpred⟩
    · simp only [hp] at hcond; exact ⟨⟨hp, by simp [hp, hcond.2]⟩, hcond.1⟩
  have hunion : Slt ∪ Sgt = S := by
    ext p; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl ⟨hp, hlt⟩
    · exfalso
      have hpΩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hpred := (Finset.mem_filter.mp hp).2
      dsimp [pred] at hpred; simp only [hpΩ, and_self, ↓reduceDIte] at hpred
      have hsub : (⟨p.1, hpΩ.1⟩ : Ω) = ⟨p.2, hpΩ.2⟩ := Subtype.ext heq
      exact hpred ⟨fun g ↦ False.elim (by rw [heq] at g; exact G.loopless.irrefl _ g),
        fun g ↦ False.elim (by rw [hsub] at g; exact H.loopless.irrefl _ g)⟩
    · exact Or.inr ⟨hp, hgt⟩
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap_mem : ∀ p ∈ S, p.swap ∈ S := fun p hp ↦ by
    obtain ⟨hpProd, hpred⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpProd
    dsimp only [pred] at hpred; simp only [hp1, hp2, and_self, ↓reduceDIte] at hpred
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, ?_⟩
    dsimp only [pred]; simp only [Prod.fst_swap, Prod.snd_swap, hp1, hp2, and_self, ↓reduceDIte]
    rwa [G.adj_comm, H.adj_comm]
  have hswap : Sgt.card = Slt.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨hswap_mem p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr
      ⟨hswap_mem p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩)
  rw [← hS_eq, ← hSlt_eq, ← hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]

private lemma partialPerm_row_unique {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) {i : Fin m} {j₁ j₂ : Fin n}
    (h1 : X i j₁ = 1) (h2 : X i j₂ = 1) : j₁ = j₂ := by
  rcases mem_partialPermMatrices_iff.mp hX with ⟨h01, hrow, _, _⟩
  by_contra hne
  have hnn : ∀ j, 0 ≤ X i j := fun j ↦ (h01 i j).elim (fun h ↦ by linarith) fun h ↦ by linarith
  linarith [Finset.add_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne,
    hrow i]

private lemma partialPerm_col_unique {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) {j : Fin n} {i₁ i₂ : Fin m}
    (h1 : X i₁ j = 1) (h2 : X i₂ j = 1) : i₁ = i₂ := by
  rcases mem_partialPermMatrices_iff.mp hX with ⟨h01, _, hcol, _⟩
  by_contra hne
  have hnn : ∀ i, 0 ≤ X i j := fun i ↦ (h01 i j).elim (fun h ↦ by linarith) fun h ↦ by linarith
  linarith [Finset.add_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne,
    hcol j]

private lemma partialPerm_conj_entry {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i₁ i₂ : Fin m) :
    (X * B * Xᵀ) i₁ i₂ = ∑ j₁ : Fin n, ∑ j₂ : Fin n, X i₁ j₁ * B j₁ j₂ * X i₂ j₂ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma partialPerm_conj_entry_of_one {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) (B : Matrix (Fin n) (Fin n) ℝ)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (h1 : X i₁ j₁ = 1) (h2 : X i₂ j₂ = 1) :
    (X * B * Xᵀ) i₁ i₂ = B j₁ j₂ := by
  rw [partialPerm_conj_entry, Finset.sum_eq_single j₁]
  · rw [Finset.sum_eq_single j₂]
    · simp [h1, h2]
    · exact fun j _ hj ↦ by simp [((mem_partialPermMatrices_iff.mp hX).1 i₂ j).elim id fun h ↦
        absurd (partialPerm_row_unique hX h h2) hj]
    · exact fun hm ↦ absurd (Finset.mem_univ j₂) hm
  · exact fun j _ hj ↦ by simp [((mem_partialPermMatrices_iff.mp hX).1 i₁ j).elim id fun h ↦
      absurd (partialPerm_row_unique hX h h1) hj]
  · exact fun hm ↦ absurd (Finset.mem_univ j₁) hm

private lemma partialPerm_conj_entry_of_row_zero {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    {i₁ i₂ : Fin m} (hzero : (∀ j, X i₁ j = 0) ∨ (∀ j, X i₂ j = 0)) :
    (X * B * Xᵀ) i₁ i₂ = 0 := by
  rw [partialPerm_conj_entry]; rcases hzero with h1 | h2
  · exact Finset.sum_eq_zero fun j₁ _ ↦ by simp [h1 j₁]
  · exact Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [h2 j₂]

private lemma partialPerm_support_card {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K)
    (Ω : Finset (Fin m)) (hΩ : ∀ i, i ∈ Ω ↔ ∃ j, X i j = 1) :
    Ω.card = K := by
  classical
  rcases mem_partialPermMatrices_iff.mp hX with ⟨h01, _, _, hsum⟩
  have hrow_eq : ∀ i : Fin m, (∑ j : Fin n, X i j) = if i ∈ Ω then 1 else 0 := fun i ↦ by
    by_cases hi : i ∈ Ω
    · obtain ⟨j₀, hj₀⟩ := (hΩ i).mp hi; simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ (h01 i j).elim id fun h ↦
        absurd (partialPerm_row_unique hX h hj₀) hj) (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
      exact hj₀
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ (h01 i j).elim id fun h ↦ absurd ((hΩ i).mpr ⟨j, h⟩) hi
  have hsum_card : ∑ i : Fin m, ∑ j : Fin n, X i j = (Ω.card : ℝ) := by
    simp_rw [hrow_eq]; rw [← Finset.sum_filter]; simp
  rw [hsum_card] at hsum; exact Nat.cast_injective hsum

/-- **Frobenius objective vs. disagreeing pairs (Section 2)**: for any partial permutation matrix
`X ∈ Π_{m,n,K}` encoding a bijection `ϕ : Ω ≃ Λ` between `K`-element vertex subsets,
`‖signedAdjMatrix G - X * signedAdjMatrix H * Xᵀ‖_F²` equals `4` times the ordered disagreeing
pair count (equivalently `8` times the unordered disagreeing pair count) plus `m² - K²`. -/
theorem frobeniusNormSq_sub_conj_eq_disagreeingPairCount {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K)
    [DecidablePred fun i ↦ ∃ j, X i j = 1]
    {Ω : Finset (Fin m)} (hΩ : Ω = Finset.univ.filter fun i ↦ ∃ j, X i j = 1)
    {Λ : Finset (Fin n)}
    (ϕ : Ω ≃ Λ) (hϕ : ∀ (i : Ω) (j : Λ), ϕ i = j ↔ X i.1 j.1 = 1) :
    frobeniusNormSq (signedAdjMatrix G - X * signedAdjMatrix H * Xᵀ) =
      4 * (disagreeingPairCount G H Ω Λ ϕ : ℝ) + ((m : ℝ) ^ 2 - (K : ℝ) ^ 2) := by
  classical
  let A := signedAdjMatrix G; let B := signedAdjMatrix H; let C := X * B * Xᵀ
  have hΩ_iff : ∀ i, i ∈ Ω ↔ ∃ j, X i j = 1 := fun i ↦ by rw [hΩ]; simp
  have hΩ_card : Ω.card = K := partialPerm_support_card hX Ω hΩ_iff
  let pred : Fin m × Fin m → Prop := fun p ↦
    if h : p.1 ∈ Ω ∧ p.2 ∈ Ω then ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ ⟨p.1, h.1⟩) (ϕ ⟨p.2, h.2⟩)) else False
  have hentry_in : ∀ p ∈ Ω ×ˢ Ω, ((A - C) p.1 p.2) ^ 2 = if pred p then (4 : ℝ) else 0 :=
    fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      dsimp only [pred]; simp only [hp1, hp2, and_self, ↓reduceDIte]
      have hC : C p.1 p.2 = B (ϕ ⟨p.1, hp1⟩).1 (ϕ ⟨p.2, hp2⟩).1 :=
        partialPerm_conj_entry_of_one hX B ((hϕ ⟨p.1, hp1⟩ _).mp rfl) ((hϕ ⟨p.2, hp2⟩ _).mp rfl)
      simp only [Matrix.sub_apply, hC, A, B, signedAdjMatrix_apply]
      by_cases hG : G.Adj p.1 p.2 <;>
        by_cases hH : H.Adj (ϕ ⟨p.1, hp1⟩) (ϕ ⟨p.2, hp2⟩) <;> simp [hG, hH] <;> norm_num
  have hentry_out : ∀ p ∉ Ω ×ˢ Ω, ((A - C) p.1 p.2) ^ 2 = 1 := fun p hp ↦ by
    have hnot : p.1 ∉ Ω ∨ p.2 ∉ Ω := by
      by_contra hall; push Not at hall; exact hp (Finset.mem_product.mpr hall)
    have hzero : (∀ j, X p.1 j = 0) ∨ (∀ j, X p.2 j = 0) := hnot.elim
      (fun h1 ↦ Or.inl fun j ↦ ((mem_partialPermMatrices_iff.mp hX).1 p.1 j).elim id fun h ↦
        absurd ((hΩ_iff p.1).mpr ⟨j, h⟩) h1)
      (fun h2 ↦ Or.inr fun j ↦ ((mem_partialPermMatrices_iff.mp hX).1 p.2 j).elim id fun h ↦
        absurd ((hΩ_iff p.2).mpr ⟨j, h⟩) h2)
    have hC : C p.1 p.2 = 0 := partialPerm_conj_entry_of_row_zero B hzero
    simp only [Matrix.sub_apply, hC, sub_zero, A, signedAdjMatrix_apply]
    by_cases hG : G.Adj p.1 p.2 <;> simp [hG]
  have hsum_in : ∑ p ∈ Ω ×ˢ Ω, ((A - C) p.1 p.2) ^ 2 =
      4 * (disagreeingPairCount G H Ω Λ ϕ : ℝ) := by
    rw [Finset.sum_congr rfl hentry_in, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
    congr 2; rw [disagreeingPairCount_def]; congr 1; ext p; simp [pred]
  have hsum_out : ∑ p ∈ Finset.univ \ (Ω ×ˢ Ω), ((A - C) p.1 p.2) ^ 2 =
      (m : ℝ) ^ 2 - (K : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun p hp ↦ hentry_out p (Finset.mem_sdiff.mp hp).2]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ _))]
    simp [Finset.card_product, hΩ_card, sq]
  rw [frobeniusNormSq_def, ← Fintype.sum_prod_type (f := fun p ↦ ((A - C) p.1 p.2) ^ 2),
    ← Finset.sum_sdiff (Finset.subset_univ (Ω ×ˢ Ω)), hsum_out, hsum_in, add_comm]

/-- **Frobenius objective vs. unordered disagreeing pairs (Section 2)**:
`‖signedAdjMatrix G - X * signedAdjMatrix H * Xᵀ‖_F² = 8 * unorderedDisagreeing + (m² - K²)`. -/
theorem frobeniusNormSq_sub_conj_eq_eight_mul_unordered {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K)
    [DecidablePred fun i ↦ ∃ j, X i j = 1]
    {Ω : Finset (Fin m)} (hΩ : Ω = Finset.univ.filter fun i ↦ ∃ j, X i j = 1)
    {Λ : Finset (Fin n)}
    (ϕ : Ω ≃ Λ) (hϕ : ∀ (i : Ω) (j : Λ), ϕ i = j ↔ X i.1 j.1 = 1) :
    frobeniusNormSq (signedAdjMatrix G - X * signedAdjMatrix H * Xᵀ) =
      8 * (unorderedDisagreeingPairCount G H Ω Λ ϕ : ℝ) + ((m : ℝ) ^ 2 - (K : ℝ) ^ 2) := by
  rw [frobeniusNormSq_sub_conj_eq_disagreeingPairCount G H hX hΩ ϕ hϕ,
    disagreeingPairCount_eq_two_mul_unordered]
  push_cast; ring

private lemma frobeniusNormSq_sub_eq {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq (A - C) =
      frobeniusNormSq A - 2 * Matrix.trace (Aᵀ * C) + frobeniusNormSq C := by
  simp only [frobeniusNormSq_def, Matrix.sub_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun j i ↦ A i j * C i j)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobeniusNormSq_signedAdjMatrix {m : ℕ} (G : SimpleGraph (Fin m)) :
    frobeniusNormSq (signedAdjMatrix G) = (m : ℝ) ^ 2 := by
  classical
  have h1 : ∀ i j : Fin m, (signedAdjMatrix G i j) ^ 2 = 1 := fun i j ↦ by
    simp only [signedAdjMatrix_apply]; by_cases h : G.Adj i j <;> simp [h]
  simp only [frobeniusNormSq_def, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq]

private lemma frobeniusNormSq_conj_signedAdjMatrix {m n K : ℕ}
    (H : SimpleGraph (Fin n)) {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) :
    frobeniusNormSq (X * signedAdjMatrix H * Xᵀ) = (K : ℝ) ^ 2 := by
  classical
  let Ω : Finset (Fin m) := Finset.univ.filter fun i ↦ ∃ j, X i j = 1
  have hΩ_card : Ω.card = K := partialPerm_support_card hX Ω fun i ↦ by simp [Ω]
  let B := signedAdjMatrix H; let C := X * B * Xᵀ
  have hsum_in : ∑ p ∈ Ω ×ˢ Ω, (C p.1 p.2) ^ 2 = (K : ℝ) ^ 2 := by
    have h1 : ∀ p ∈ Ω ×ˢ Ω, (C p.1 p.2) ^ 2 = 1 := fun p hp ↦ by
      obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      obtain ⟨j₂, hj₂⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      have hC : C p.1 p.2 = B j₁ j₂ := partialPerm_conj_entry_of_one hX B hj₁ hj₂
      rw [hC]; by_cases h : H.Adj j₁ j₂ <;> simp [B, h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_product, hΩ_card]; simp [sq]
  have hsum_out : ∑ p ∈ Finset.univ \ (Ω ×ˢ Ω), (C p.1 p.2) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hor : p.1 ∉ Ω ∨ p.2 ∉ Ω := by
      by_contra hall; push Not at hall
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_product.mpr hall)
    have hzero : (∀ j, X p.1 j = 0) ∨ (∀ j, X p.2 j = 0) := hor.elim
      (fun h1 ↦ Or.inl fun j ↦ ((mem_partialPermMatrices_iff.mp hX).1 p.1 j).elim id fun h ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, j, h⟩) h1)
      (fun h2 ↦ Or.inr fun j ↦ ((mem_partialPermMatrices_iff.mp hX).1 p.2 j).elim id fun h ↦
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, j, h⟩) h2)
    have hC : C p.1 p.2 = 0 := partialPerm_conj_entry_of_row_zero B hzero
    rw [hC]; norm_num
  rw [frobeniusNormSq_def, ← Fintype.sum_prod_type (f := fun p ↦ (C p.1 p.2) ^ 2),
    ← Finset.sum_sdiff (Finset.subset_univ (Ω ×ˢ Ω)), hsum_out, hsum_in, zero_add]

/-- **Quadratic trace expansion of the Frobenius graph matching objective (Section 2)**:
for `X ∈ Π_{m,n,K}`, `‖A - X B Xᵀ‖_F² = m² + K² - 2 * tr(A X B Xᵀ)`. -/
theorem frobeniusNormSq_sub_conj_eq_trace {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K) :
    frobeniusNormSq (signedAdjMatrix G - X * signedAdjMatrix H * Xᵀ) =
      (m : ℝ) ^ 2 + (K : ℝ) ^ 2 -
        2 * matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H) X := by
  have hsymm : (signedAdjMatrix G)ᵀ = signedAdjMatrix G := signedAdjMatrix_isSymm G
  have htr : Matrix.trace ((signedAdjMatrix G)ᵀ * (X * signedAdjMatrix H * Xᵀ)) =
      matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H) X := by
    rw [hsymm, matchingTraceObj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [frobeniusNormSq_sub_eq, frobeniusNormSq_signedAdjMatrix G,
    frobeniusNormSq_conj_signedAdjMatrix H hX, htr]
  ring

/-- Minimizing `‖A - X B Xᵀ‖_F²` over `Π_{m,n,K}` is equivalent to maximizing `tr(A X B Xᵀ)`
over `Π_{m,n,K}`. -/
theorem isMaxOn_matchingTraceObj_iff_isMinOn_frobeniusNormSq {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K) :
    IsMaxOn (matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H))
        (partialPermMatrices m n K) X ↔
      IsMinOn (fun Y ↦ frobeniusNormSq (signedAdjMatrix G - Y * signedAdjMatrix H * Yᵀ))
        (partialPermMatrices m n K) X := by
  refine ⟨fun hmax Y hY ↦ ?_, fun hmin Y hY ↦ ?_⟩
  · have hle : matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ X := hmax hY
    change frobeniusNormSq _ ≤ frobeniusNormSq _
    rw [frobeniusNormSq_sub_conj_eq_trace G H hX, frobeniusNormSq_sub_conj_eq_trace G H hY]
    linarith
  · have hle : frobeniusNormSq _ ≤ frobeniusNormSq _ := hmin hY
    change matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ X
    rw [frobeniusNormSq_sub_conj_eq_trace G H hX,
      frobeniusNormSq_sub_conj_eq_trace G H hY] at hle
    linarith

private lemma signedAdjMatrix_eq_zeroDiag_sub_one {m : ℕ} (G : SimpleGraph (Fin m)) :
    signedAdjMatrix G = zeroDiagSignedAdjMatrix G - (1 : Matrix (Fin m) (Fin m) ℝ) := by
  classical
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, signedAdjMatrix_apply,
    zeroDiagSignedAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j <;> simp [hij, hadj]

private lemma partialPerm_mul_transpose_offDiag {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    (X * Xᵀ) i₁ i₂ = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases (mem_partialPermMatrices_iff.mp hX).1 i₁ j with h1 | h1
  · simp [h1]
  · simp [((mem_partialPermMatrices_iff.mp hX).1 i₂ j).elim id fun h ↦
      absurd (partialPerm_col_unique hX h1 h) hne]

private lemma partialPerm_transpose_mul_offDiag {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    (Xᵀ * X) j₁ j₂ = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases (mem_partialPermMatrices_iff.mp hX).1 i j₁ with h1 | h1
  · simp [h1]
  · simp [((mem_partialPermMatrices_iff.mp hX).1 i j₂).elim id fun h ↦
      absurd (partialPerm_row_unique hX h1 h) hne]

private lemma partialPerm_trace_mul_transpose {m n K : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ partialPermMatrices m n K) : Matrix.trace (X * Xᵀ) = (K : ℝ) := by
  rcases mem_partialPermMatrices_iff.mp hX with ⟨h01, _, _, hsum⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have hsq : ∀ (i : Fin m) (j : Fin n), X i j * X i j = X i j := fun i j ↦ by
    rcases h01 i j with h | h <;> simp [h]
  simp_rw [hsq]; exact hsum

/-- **Diagonal shift invariance (Section 6)**: shifting the adjacency matrix diagonal from `-1`
to `0` subtracts the constant `K` from `matchingTraceObj` on `Π_{m,n,K}`. -/
theorem matchingTraceObj_zeroDiag_eq_sub {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K) :
    matchingTraceObj (zeroDiagSignedAdjMatrix G) (zeroDiagSignedAdjMatrix H) X =
      matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H) X - (K : ℝ) := by
  classical
  let A₀ := zeroDiagSignedAdjMatrix G; let B₀ := zeroDiagSignedAdjMatrix H
  have hA : signedAdjMatrix G = A₀ - 1 := signedAdjMatrix_eq_zeroDiag_sub_one G
  have hB : signedAdjMatrix H = B₀ - 1 := signedAdjMatrix_eq_zeroDiag_sub_one H
  have hexpand : (A₀ - 1) * X * (B₀ - 1) * Xᵀ =
      A₀ * X * B₀ * Xᵀ - A₀ * (X * Xᵀ) - X * B₀ * Xᵀ + X * Xᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]; abel
  have htrA : Matrix.trace (A₀ * (X * Xᵀ)) = 0 := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [A₀]
    · rw [partialPerm_mul_transpose_offDiag hX (Ne.symm hik), mul_zero]
  have htrB : Matrix.trace (X * B₀ * Xᵀ) = 0 := by
    have hcyc : Matrix.trace (X * B₀ * Xᵀ) = Matrix.trace (B₀ * (Xᵀ * X)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hcyc]; simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [B₀]
    · rw [partialPerm_transpose_mul_offDiag hX (Ne.symm hjk), mul_zero]
  rw [matchingTraceObj_def, matchingTraceObj_def, hA, hB, hexpand, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, htrA, htrB, partialPerm_trace_mul_transpose hX]
  change Matrix.trace (A₀ * X * B₀ * Xᵀ) =
    Matrix.trace (A₀ * X * B₀ * Xᵀ) - 0 - 0 + (K : ℝ) - (K : ℝ)
  ring

/-- Maximizing `tr(A X B Xᵀ)` over `Π_{m,n,K}` is equivalent to maximizing `tr(A₀ X B₀ Xᵀ)`
over `Π_{m,n,K}` where `A₀, B₀` have `0` diagonal. -/
theorem isMaxOn_matchingTraceObj_zeroDiag_iff {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K) :
    IsMaxOn (matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H))
        (partialPermMatrices m n K) X ↔
      IsMaxOn (matchingTraceObj (zeroDiagSignedAdjMatrix G) (zeroDiagSignedAdjMatrix H))
        (partialPermMatrices m n K) X := by
  refine ⟨fun hmax Y hY ↦ ?_, fun hmax Y hY ↦ ?_⟩
  · have hle : matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ X := hmax hY
    change matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ X
    rw [matchingTraceObj_zeroDiag_eq_sub G H hX, matchingTraceObj_zeroDiag_eq_sub G H hY]
    linarith
  · have hle : matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ X := hmax hY
    change matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ X
    rw [matchingTraceObj_zeroDiag_eq_sub G H hX, matchingTraceObj_zeroDiag_eq_sub G H hY] at hle
    linarith

end ObjectiveEquivalences

/-! ### Discrete Subgraph-Subgraph Bijection vs. `Π_{m,n,K}` Equivalence -/

section SubgraphBijectionCorrespondence

/-- The `m × n` partial permutation matrix encoding `ϕ : Ω ≃ Λ` on `Ω ⊆ Fin m`, `Λ ⊆ Fin n`. -/
@[expose]
def matrixOfSubgraphBijection {m n : ℕ}
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (ϕ : Ω ≃ Λ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hi : i ∈ Ω then
      if hj : j ∈ Λ then if ϕ ⟨i, hi⟩ = ⟨j, hj⟩ then 1 else 0 else 0
    else 0

/-- Definitional equality for `matrixOfSubgraphBijection`. -/
lemma matrixOfSubgraphBijection_def {m n : ℕ}
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (ϕ : Ω ≃ Λ) :
    matrixOfSubgraphBijection Ω Λ ϕ =
      Matrix.of fun i j ↦
        if hi : i ∈ Ω then
          if hj : j ∈ Λ then if ϕ ⟨i, hi⟩ = ⟨j, hj⟩ then 1 else 0 else 0
        else 0 := rfl

/-- Entrywise evaluation of `matrixOfSubgraphBijection`. -/
@[simp]
theorem matrixOfSubgraphBijection_apply {m n : ℕ}
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (ϕ : Ω ≃ Λ) (i : Fin m) (j : Fin n) :
    matrixOfSubgraphBijection Ω Λ ϕ i j =
      if hi : i ∈ Ω then
        if hj : j ∈ Λ then if ϕ ⟨i, hi⟩ = ⟨j, hj⟩ then 1 else 0 else 0
      else 0 := rfl

/-- Characterization of the `1`-entries of `matrixOfSubgraphBijection Ω Λ ϕ`. -/
theorem matrixOfSubgraphBijection_apply_eq_one_iff {m n : ℕ}
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (ϕ : Ω ≃ Λ) (i : Fin m) (j : Fin n) :
    matrixOfSubgraphBijection Ω Λ ϕ i j = 1 ↔
      ∃ (hi : i ∈ Ω) (hj : j ∈ Λ), ϕ ⟨i, hi⟩ = ⟨j, hj⟩ := by
  rw [matrixOfSubgraphBijection_apply]; split_ifs with hi hj hϕ
  · exact ⟨fun _ ↦ ⟨hi, hj, hϕ⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ absurd h zero_ne_one, by rintro ⟨hi', hj', h⟩; simp_all⟩

/-- For `K`-subsets `Ω ⊆ Fin m`, `Λ ⊆ Fin n` and `ϕ : Ω ≃ Λ` (which forces `Λ.card = K`),
`matrixOfSubgraphBijection Ω Λ ϕ ∈ Π_{m,n,K}`. -/
theorem matrixOfSubgraphBijection_mem_partialPermMatrices {m n K : ℕ}
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (hΩ : Ω.card = K) (ϕ : Ω ≃ Λ) :
    matrixOfSubgraphBijection Ω Λ ϕ ∈ partialPermMatrices m n K := by
  rw [mem_partialPermMatrices_iff]
  have hrow : ∀ i : Fin m,
      ∑ j : Fin n, matrixOfSubgraphBijection Ω Λ ϕ i j = if i ∈ Ω then 1 else 0 := fun i ↦ by
    by_cases hi : i ∈ Ω
    · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_single (ϕ ⟨i, hi⟩).1]
      · simp [matrixOfSubgraphBijection_apply, hi, (ϕ ⟨i, hi⟩).2]
      · intro j _ hj; by_cases hjΛ : j ∈ Λ
        · simp [matrixOfSubgraphBijection_apply, hi, hjΛ,
            show ϕ ⟨i, hi⟩ ≠ ⟨j, hjΛ⟩ from fun h ↦ hj (congrArg Subtype.val h).symm]
        · simp [matrixOfSubgraphBijection_apply, hi, hjΛ]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp [hi, Finset.sum_eq_zero]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp only [matrixOfSubgraphBijection_apply]; split_ifs <;> simp
  · rw [hrow i]; split_ifs <;> norm_num
  · by_cases hj : j ∈ Λ
    · rw [Finset.sum_eq_single (ϕ.symm ⟨j, hj⟩).1]
      · simp [matrixOfSubgraphBijection_apply, (ϕ.symm ⟨j, hj⟩).2, hj]
      · intro i _ hi; by_cases hiΩ : i ∈ Ω
        · simp [matrixOfSubgraphBijection_apply, hiΩ, hj,
            show ϕ ⟨i, hiΩ⟩ ≠ ⟨j, hj⟩ from fun h ↦
              hi (congrArg Subtype.val (ϕ.symm_apply_eq.mpr h.symm)).symm]
        · simp [matrixOfSubgraphBijection_apply, hiΩ]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · exact (Finset.sum_eq_zero fun i _ ↦ by
        simp [matrixOfSubgraphBijection_apply, hj]).trans_le zero_le_one
  · simp_rw [hrow, ← Finset.sum_filter]; simp [hΩ]

/-- Every `X ∈ Π_{m,n,K}` decomposes as `matrixOfSubgraphBijection Ω Λ ϕ` for `K`-subsets
`Ω ⊆ Fin m`, `Λ ⊆ Fin n`, and `ϕ : Ω ≃ Λ`. -/
theorem exists_subgraphBijection_of_mem_partialPermMatrices {m n K : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ partialPermMatrices m n K) :
    ∃ (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (ϕ : Ω ≃ Λ),
      Ω.card = K ∧ Λ.card = K ∧ matrixOfSubgraphBijection Ω Λ ϕ = X ∧
      ∀ i j, X i j = 1 ↔ ∃ (hi : i ∈ Ω) (hj : j ∈ Λ), ϕ ⟨i, hi⟩ = ⟨j, hj⟩ := by
  classical
  let Ω := Finset.univ.filter fun i : Fin m ↦ ∃ j : Fin n, X i j = 1
  let Λ := Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin m, X i j = 1
  let toFn : Ω → Λ := fun i ↦ let hj := (Finset.mem_filter.mp i.2).2
    ⟨Classical.choose hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1, Classical.choose_spec hj⟩⟩
  let invFn : Λ → Ω := fun j ↦ let hi := (Finset.mem_filter.mp j.2).2
    ⟨Classical.choose hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1, Classical.choose_spec hi⟩⟩
  have hto : ∀ i : Ω, X i.1 (toFn i).1 = 1 :=
    fun i ↦ Classical.choose_spec (Finset.mem_filter.mp i.2).2
  have hinv : ∀ j : Λ, X (invFn j).1 j.1 = 1 :=
    fun j ↦ Classical.choose_spec (Finset.mem_filter.mp j.2).2
  let ϕ : Ω ≃ Λ := ⟨toFn, invFn,
    fun i ↦ Subtype.ext (partialPerm_col_unique hX (hinv (toFn i)) (hto i)),
    fun j ↦ Subtype.ext (partialPerm_row_unique hX (hto (invFn j)) (hinv j))⟩
  have hϕ_iff : ∀ (i : Ω) (j : Λ), ϕ i = j ↔ X i.1 j.1 = 1 := fun i j ↦
    ⟨by rintro rfl; exact hto i, fun h1 ↦ Subtype.ext (partialPerm_row_unique hX (hto i) h1)⟩
  have hmat : matrixOfSubgraphBijection Ω Λ ϕ = X := by
    ext i j; rw [matrixOfSubgraphBijection_apply]
    rcases (mem_partialPermMatrices_iff.mp hX).1 i j with h0 | h1
    · rw [h0]; split_ifs with hi hj hϕ
      · exact absurd (h0.symm.trans ((hϕ_iff ⟨i, hi⟩ ⟨j, hj⟩).mp hϕ)) zero_ne_one
      all_goals rfl
    · have hi : i ∈ Ω := Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, h1⟩
      have hj : j ∈ Λ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, h1⟩
      simp only [hi, hj, (hϕ_iff ⟨i, hi⟩ ⟨j, hj⟩).mpr h1, ↓reduceDIte, ↓reduceIte, h1]
  have hΩ_card : Ω.card = K := partialPerm_support_card hX Ω fun i ↦ by simp [Ω]
  have hΛ_card : Λ.card = K := by have hc := Fintype.card_congr ϕ; simp at hc; omega
  exact ⟨Ω, Λ, ϕ, hΩ_card, hΛ_card, hmat,
    fun i j ↦ by rw [← hmat, matrixOfSubgraphBijection_apply_eq_one_iff]⟩

/-- Uniqueness of the subgraph bijection `(Ω, Λ, ϕ)` representing `X ∈ Π_{m,n,K}`. -/
theorem subgraphBijection_unique_of_apply_eq_one_iff {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {Ω₁ Ω₂ : Finset (Fin m)} {Λ₁ Λ₂ : Finset (Fin n)}
    (ϕ₁ : Ω₁ ≃ Λ₁) (ϕ₂ : Ω₂ ≃ Λ₂)
    (h₁ : ∀ i j, X i j = 1 ↔ ∃ (hi : i ∈ Ω₁) (hj : j ∈ Λ₁), ϕ₁ ⟨i, hi⟩ = ⟨j, hj⟩)
    (h₂ : ∀ i j, X i j = 1 ↔ ∃ (hi : i ∈ Ω₂) (hj : j ∈ Λ₂), ϕ₂ ⟨i, hi⟩ = ⟨j, hj⟩) :
    Ω₁ = Ω₂ ∧ Λ₁ = Λ₂ ∧ ∀ (i : Fin m) (hi₁ : i ∈ Ω₁) (hi₂ : i ∈ Ω₂),
      (ϕ₁ ⟨i, hi₁⟩ : Fin n) = (ϕ₂ ⟨i, hi₂⟩ : Fin n) := by
  have hΩ : Ω₁ = Ω₂ := Finset.ext fun i ↦
    ⟨fun hi ↦ ((h₂ i _).mp ((h₁ i _).mpr ⟨hi, (ϕ₁ ⟨i, hi⟩).2, Subtype.eta _ _⟩)).1,
     fun hi ↦ ((h₁ i _).mp ((h₂ i _).mpr ⟨hi, (ϕ₂ ⟨i, hi⟩).2, Subtype.eta _ _⟩)).1⟩
  have hΛ : Λ₁ = Λ₂ := Finset.ext fun j ↦
    ⟨fun hj ↦ ((h₂ _ j).mp ((h₁ _ j).mpr ⟨(ϕ₁.symm ⟨j, hj⟩).2, hj, ϕ₁.apply_symm_apply _⟩)).2.1,
     fun hj ↦ ((h₁ _ j).mp ((h₂ _ j).mpr ⟨(ϕ₂.symm ⟨j, hj⟩).2, hj, ϕ₂.apply_symm_apply _⟩)).2.1⟩
  refine ⟨hΩ, hΛ, fun i hi₁ hi₂ ↦ ?_⟩
  obtain ⟨_, _, hpeq⟩ :=
    (h₂ i (ϕ₁ ⟨i, hi₁⟩).1).mp ((h₁ i (ϕ₁ ⟨i, hi₁⟩).1).mpr ⟨hi₁, (ϕ₁ ⟨i, hi₁⟩).2, Subtype.eta _ _⟩)
  exact congrArg Subtype.val hpeq.symm

/-- Exact evaluation of `matchingTraceObj` for `±1`-adjacency matrices at
`matrixOfSubgraphBijection Ω Λ ϕ`: `tr(A X B Xᵀ) = K² - 2 * disagreeingPairCount G H Ω Λ ϕ`. -/
theorem matchingTraceObj_matrixOfSubgraphBijection_eq {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (hΩ : Ω.card = K) (ϕ : Ω ≃ Λ) :
    matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H)
        (matrixOfSubgraphBijection Ω Λ ϕ) =
      (K : ℝ) ^ 2 - 2 * (disagreeingPairCount G H Ω Λ ϕ : ℝ) := by
  classical
  let X := matrixOfSubgraphBijection Ω Λ ϕ
  have hX := matrixOfSubgraphBijection_mem_partialPermMatrices Ω Λ hΩ ϕ
  have hΩ_eq : Ω = Finset.univ.filter fun i ↦ ∃ j, X i j = 1 := Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, X,
      matrixOfSubgraphBijection_apply_eq_one_iff]
    exact ⟨fun hi ↦ ⟨(ϕ ⟨i, hi⟩).1, hi, (ϕ ⟨i, hi⟩).2, Subtype.eta _ _⟩, fun ⟨_, hi, _⟩ ↦ hi⟩
  have hϕ_eq : ∀ (i : Ω) (j : Λ), ϕ i = j ↔ X i.1 j.1 = 1 := fun i j ↦ by
    simp only [X, matrixOfSubgraphBijection_apply_eq_one_iff]
    exact ⟨fun h ↦ ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  linarith [frobeniusNormSq_sub_conj_eq_disagreeingPairCount G H hX hΩ_eq ϕ hϕ_eq,
    frobeniusNormSq_sub_conj_eq_trace G H hX]

/-- Equivalence between maximizing `tr(A X B Xᵀ)` over `Π_{m,n,K}` (for `±1`-adjacency matrices)
and minimizing `disagreeingPairCount G H Ω' Λ' ψ` over all `K`-vertex subgraphs `(Ω', Λ', ψ)`. -/
theorem isMaxOn_matchingTraceObj_matrixOfSubgraphBijection_iff {m n K : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (Ω : Finset (Fin m)) (Λ : Finset (Fin n)) (hΩ : Ω.card = K) (ϕ : Ω ≃ Λ) :
    IsMaxOn (matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H))
        (partialPermMatrices m n K) (matrixOfSubgraphBijection Ω Λ ϕ) ↔
      ∀ (Ω' : Finset (Fin m)) (Λ' : Finset (Fin n)),
        Ω'.card = K → Λ'.card = K → ∀ ψ : Ω' ≃ Λ',
          disagreeingPairCount G H Ω Λ ϕ ≤ disagreeingPairCount G H Ω' Λ' ψ := by
  refine ⟨fun hmax Ω' Λ' hΩ' _ ψ ↦ ?_, fun hmin Y hY ↦ ?_⟩
  · have hle : matchingTraceObj _ _ _ ≤ matchingTraceObj _ _ _ :=
      hmax (matrixOfSubgraphBijection_mem_partialPermMatrices Ω' Λ' hΩ' ψ)
    rw [matchingTraceObj_matrixOfSubgraphBijection_eq G H Ω Λ hΩ ϕ,
      matchingTraceObj_matrixOfSubgraphBijection_eq G H Ω' Λ' hΩ' ψ] at hle
    exact Nat.cast_le.mp (by linarith : (disagreeingPairCount G H Ω Λ ϕ : ℝ) ≤ _)
  · obtain ⟨Ω', Λ', ψ, hΩ', hΛ', hmat, _⟩ :=
      exists_subgraphBijection_of_mem_partialPermMatrices hY
    change matchingTraceObj _ _ Y ≤ matchingTraceObj _ _ _
    rw [← hmat, matchingTraceObj_matrixOfSubgraphBijection_eq G H Ω Λ hΩ ϕ,
      matchingTraceObj_matrixOfSubgraphBijection_eq G H Ω' Λ' hΩ' ψ]
    linarith [Nat.cast_le (α := ℝ).mpr (hmin Ω' Λ' hΩ' hΛ' ψ)]

end SubgraphBijectionCorrespondence

/-! ### General `(δ₁, δ₂, δ₃)` Full Graph Matching Equivalence -/

section GeneralParamGraphMatching

/-- Lift a vertex bijection `ϕ : V ≃ W` between finite types to `Finset.univ ≃ Finset.univ`. -/
@[expose]
def fullSubsetEquiv {V W : Type*} [Fintype V] [Fintype W] (ϕ : V ≃ W) :
    (Finset.univ : Finset V) ≃ (Finset.univ : Finset W) where
  toFun v := ⟨ϕ v.1, Finset.mem_univ _⟩
  invFun w := ⟨ϕ.symm w.1, Finset.mem_univ _⟩
  left_inv v := Subtype.ext (ϕ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (ϕ.apply_symm_apply w.1)

/-- Entrywise evaluation of `fullSubsetEquiv`. -/
@[simp]
theorem fullSubsetEquiv_apply {V W : Type*} [Fintype V] [Fintype W] (ϕ : V ≃ W)
    (v : (Finset.univ : Finset V)) :
    ((fullSubsetEquiv ϕ v : (Finset.univ : Finset W)) : W) = ϕ v.1 := rfl

/-- Entrywise evaluation of `(fullSubsetEquiv ϕ).symm`. -/
@[simp]
theorem fullSubsetEquiv_symm_apply {V W : Type*} [Fintype V] [Fintype W] (ϕ : V ≃ W)
    (w : (Finset.univ : Finset W)) :
    (((fullSubsetEquiv ϕ).symm w : (Finset.univ : Finset V)) : V) = ϕ.symm w.1 := rfl

/-- Every `Y ∈ Π_{n,n,n}` induces a vertex bijection `ψ : Fin n ≃ Fin n` with
`ψ i = j ↔ Y i j = 1`. -/
theorem exists_equiv_of_mem_partialPermMatrices_sq {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y ∈ partialPermMatrices n n n) :
    ∃ ψ : Fin n ≃ Fin n, ∀ i j : Fin n, ψ i = j ↔ Y i j = 1 := by
  obtain ⟨Ω, Λ, ϕ₀, hΩ, hΛ, _, hiff⟩ := exists_subgraphBijection_of_mem_partialPermMatrices hY
  have hmΩ : ∀ i, i ∈ Ω := fun i ↦ Finset.eq_univ_of_card Ω (by simpa using hΩ) ▸ Finset.mem_univ i
  have hmΛ : ∀ j, j ∈ Λ := fun j ↦ Finset.eq_univ_of_card Λ (by simpa using hΛ) ▸ Finset.mem_univ j
  let eΩ : Fin n ≃ Ω := ⟨fun i ↦ ⟨i, hmΩ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
  let eΛ : Λ ≃ Fin n := ⟨Subtype.val, fun j ↦ ⟨j, hmΛ j⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  refine ⟨(eΩ.trans ϕ₀).trans eΛ, fun i j ↦ ?_⟩; rw [hiff i j]
  exact ⟨fun h ↦ ⟨hmΩ i, hmΛ j, Subtype.ext (by simpa [eΩ, eΛ] using h)⟩,
    fun ⟨_, _, h⟩ ↦ by simpa [eΩ, eΛ] using congrArg Subtype.val h⟩

/-- **General `(δ₁, δ₂, δ₃)` graph matching identity (Section 2)**: for `X ∈ Π_{n,n,n}` encoding
`ϕ : Fin n ≃ Fin n`, `‖A - X B Xᵀ‖_F² = (δ₁ - δ₂)^2 * disagreeingPairCount`. -/
theorem frobeniusNormSq_paramAdjMatrix_sub_conj {n : ℕ}
    (G H : SimpleGraph (Fin n)) (δ₁ δ₂ δ₃ : ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ partialPermMatrices n n n)
    (ϕ : Fin n ≃ Fin n) (hϕ : ∀ i j : Fin n, ϕ i = j ↔ X i j = 1) :
    frobeniusNormSq (paramAdjMatrix G δ₁ δ₂ δ₃ - X * paramAdjMatrix H δ₁ δ₂ δ₃ * Xᵀ) =
      (δ₁ - δ₂) ^ 2 *
        (disagreeingPairCount G H Finset.univ Finset.univ (fullSubsetEquiv ϕ) : ℝ) := by
  classical
  let A := paramAdjMatrix G δ₁ δ₂ δ₃; let B := paramAdjMatrix H δ₁ δ₂ δ₃; let C := X * B * Xᵀ
  let pred : Fin n × Fin n → Prop := fun p ↦ ¬(G.Adj p.1 p.2 ↔ H.Adj (ϕ p.1) (ϕ p.2))
  have hentry : ∀ p : Fin n × Fin n,
      ((A - C) p.1 p.2) ^ 2 = if pred p then (δ₁ - δ₂) ^ 2 else 0 := fun p ↦ by
    have hC : C p.1 p.2 = B (ϕ p.1) (ϕ p.2) :=
      partialPerm_conj_entry_of_one hX B ((hϕ p.1 (ϕ p.1)).mp rfl) ((hϕ p.2 (ϕ p.2)).mp rfl)
    simp only [Matrix.sub_apply, hC, A, B, paramAdjMatrix_apply]
    by_cases hp : p.1 = p.2
    · have hG : ¬G.Adj p.1 p.2 := hp ▸ G.loopless.irrefl p.1
      have hH : ¬H.Adj (ϕ p.1) (ϕ p.2) := congrArg ϕ hp ▸ H.loopless.irrefl (ϕ p.1)
      have hnot : ¬pred p := fun h ↦ h ⟨fun g ↦ absurd g hG, fun h' ↦ absurd h' hH⟩
      simp [hp, hnot]
    · have hp' : ϕ p.1 ≠ ϕ p.2 := fun h ↦ hp (ϕ.injective h)
      by_cases hG : G.Adj p.1 p.2 <;> by_cases hH : H.Adj (ϕ p.1) (ϕ p.2) <;>
        simp [pred, hp, hp', hG, hH]
      ring
  rw [frobeniusNormSq_def, ← Fintype.sum_prod_type (f := fun p ↦ ((A - C) p.1 p.2) ^ 2),
    Finset.sum_congr rfl fun p _ ↦ hentry p, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  congr 2; rw [disagreeingPairCount_def]; congr 1; ext p; simp [pred, Finset.mem_filter]

/-- **General `(δ₁, δ₂, δ₃)` graph matching equivalence (Section 2)**: for `δ₁ ≠ δ₂`,
minimizing `‖paramAdjMatrix G δ₁ δ₂ δ₃ - Y * paramAdjMatrix H δ₁ δ₂ δ₃ * Yᵀ‖_F²` over `Π_{n,n,n}`
is equivalent to minimizing `disagreeingPairCount` over all bijections `Fin n ≃ Fin n`. -/
theorem isMinOn_frobeniusNormSq_paramAdjMatrix_iff {n : ℕ}
    (G H : SimpleGraph (Fin n)) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≠ δ₂) (δ₃ : ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ partialPermMatrices n n n)
    (ϕ : Fin n ≃ Fin n) (hϕ : ∀ i j : Fin n, ϕ i = j ↔ X i j = 1) :
    IsMinOn
      (fun Y ↦ frobeniusNormSq (paramAdjMatrix G δ₁ δ₂ δ₃ - Y * paramAdjMatrix H δ₁ δ₂ δ₃ * Yᵀ))
      (partialPermMatrices n n n) X ↔
      ∀ ψ : Fin n ≃ Fin n,
        disagreeingPairCount G H Finset.univ Finset.univ (fullSubsetEquiv ϕ) ≤
          disagreeingPairCount G H Finset.univ Finset.univ (fullSubsetEquiv ψ) := by
  have hpos : 0 < (δ₁ - δ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hδ)
  refine ⟨fun hmin ψ ↦ ?_, fun hmin Y hY ↦ ?_⟩
  · let U : Finset (Fin n) := Finset.univ
    let Y := matrixOfSubgraphBijection U U (fullSubsetEquiv ψ)
    have hY : Y ∈ partialPermMatrices n n n :=
      matrixOfSubgraphBijection_mem_partialPermMatrices U U (by simp [U]) (fullSubsetEquiv ψ)
    have hψ : ∀ i j : Fin n, ψ i = j ↔ Y i j = 1 := fun i j ↦ by
      simp only [Y, U, matrixOfSubgraphBijection_apply_eq_one_iff, Finset.mem_univ,
        exists_true_left]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hle : frobeniusNormSq _ ≤ frobeniusNormSq _ := hmin hY
    rw [frobeniusNormSq_paramAdjMatrix_sub_conj G H δ₁ δ₂ δ₃ hX ϕ hϕ,
      frobeniusNormSq_paramAdjMatrix_sub_conj G H δ₁ δ₂ δ₃ hY ψ hψ] at hle
    exact Nat.cast_le.mp (le_of_mul_le_mul_left hle hpos)
  · obtain ⟨ψ, hψ⟩ := exists_equiv_of_mem_partialPermMatrices_sq hY
    change frobeniusNormSq _ ≤ frobeniusNormSq _
    rw [frobeniusNormSq_paramAdjMatrix_sub_conj G H δ₁ δ₂ δ₃ hX ϕ hϕ,
      frobeniusNormSq_paramAdjMatrix_sub_conj G H δ₁ δ₂ δ₃ hY ψ hψ]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmin ψ)) hpos.le

end GeneralParamGraphMatching

/-! ### `{0, 1}`-Adjacency Counterexample for Subgraph-Subgraph Matching -/

section ZeroOneAdjacencyCounterexample

/-- **Failure of `{0, 1}`-adjacency for subgraph-subgraph matching (Sections 2.1 and 3.2)**:
on `Fin 4` with `K = 3`, `G` having edges `{0, 1}, {0, 2}` and `H` having edge `{0, 1}`,
matching `{0, 1, 2}` to `{0, 1, 2}` maximizes the `{0, 1}`-adjacency trace objective over
`Π_{4,4,3}` (with value `2`), yet has `2` disagreeing pairs whereas matching `{1, 2, 3}` to
`{1, 2, 3}` has `0` disagreeing pairs, so `{0, 1}`-adjacency trace maximization fails to
minimize disagreeing pairs or the `±1`-adjacency Frobenius objective. -/
theorem exists_counterexample_zeroOneAdj_trace_not_equiv_subgraphMatching :
    ∃ (G H : SimpleGraph (Fin 4))
      (Ω₀ Ω₁ : Finset (Fin 4)) (Λ₀ Λ₁ : Finset (Fin 4))
      (ϕ₀ : Ω₀ ≃ Λ₀) (ϕ₁ : Ω₁ ≃ Λ₁),
      Ω₀.card = 3 ∧ Λ₀.card = 3 ∧ Ω₁.card = 3 ∧ Λ₁.card = 3 ∧
      let X₀ := matrixOfSubgraphBijection Ω₀ Λ₀ ϕ₀
      let X₁ := matrixOfSubgraphBijection Ω₁ Λ₁ ϕ₁
      X₀ ∈ partialPermMatrices 4 4 3 ∧ X₁ ∈ partialPermMatrices 4 4 3 ∧
      IsMaxOn (matchingTraceObj (paramAdjMatrix G 1 0 0) (paramAdjMatrix H 1 0 0))
        (partialPermMatrices 4 4 3) X₀ ∧
      disagreeingPairCount G H Ω₀ Λ₀ ϕ₀ = 2 ∧ disagreeingPairCount G H Ω₁ Λ₁ ϕ₁ = 0 ∧
      ¬IsMinOn (fun Y ↦ frobeniusNormSq (signedAdjMatrix G - Y * signedAdjMatrix H * Yᵀ))
        (partialPermMatrices 4 4 3) X₀ ∧
      ¬IsMaxOn (matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H))
        (partialPermMatrices 4 4 3) X₀ := by
  classical
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩, loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩, loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
  let Ω₀ : Finset (Fin 4) := {0, 1, 2}; let Ω₁ : Finset (Fin 4) := {1, 2, 3}
  let ϕ₀ : Ω₀ ≃ Ω₀ := Equiv.refl _; let ϕ₁ : Ω₁ ≃ Ω₁ := Equiv.refl _
  let X₀ := matrixOfSubgraphBijection Ω₀ Ω₀ ϕ₀; let X₁ := matrixOfSubgraphBijection Ω₁ Ω₁ ϕ₁
  have hΩ₀ : Ω₀.card = 3 := by decide
  have hΩ₁ : Ω₁.card = 3 := by decide
  have hX₀_mem := matrixOfSubgraphBijection_mem_partialPermMatrices Ω₀ Ω₀ hΩ₀ ϕ₀
  have hX₁_mem := matrixOfSubgraphBijection_mem_partialPermMatrices Ω₁ Ω₁ hΩ₁ ϕ₁
  let A₀₁ := paramAdjMatrix G 1 0 0; let B₀₁ := paramAdjMatrix H 1 0 0
  have hB₀₁ : ∀ j₁ j₂ : Fin 4,
      B₀₁ j₁ j₂ = if (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0) then (1 : ℝ) else 0 := fun j₁ j₂ ↦ by
    simp only [B₀₁, paramAdjMatrix_apply]; fin_cases j₁ <;> fin_cases j₂ <;> simp [H]
  have hX₀_tr : matchingTraceObj A₀₁ B₀₁ X₀ = 2 := by
    have hX₀_ev : ∀ i j : Fin 4,
        X₀ i j = if (i = 0 ∨ i = 1 ∨ i = 2) ∧ i = j then (1 : ℝ) else 0 := fun i j ↦ by
      simp only [X₀, matrixOfSubgraphBijection_apply, Ω₀, ϕ₀, Equiv.refl_apply]
      fin_cases i <;> fin_cases j <;> simp
    simp only [matchingTraceObj_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, hB₀₁, hX₀_ev]
    simp [A₀₁, paramAdjMatrix_apply, G]; norm_num
  have hmax_01 : IsMaxOn (matchingTraceObj A₀₁ B₀₁) (partialPermMatrices 4 4 3) X₀ := by
    intro Y hY; change matchingTraceObj A₀₁ B₀₁ Y ≤ matchingTraceObj A₀₁ B₀₁ X₀
    rw [hX₀_tr, matchingTraceObj_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hquad : ∀ a b : Fin 4, (Yᵀ * A₀₁ * Y) a b ≤ 1 := fun a b ↦ by
      rcases mem_partialPermMatrices_iff.mp hY with ⟨h01, _, hcol, _⟩
      have hnn : ∀ i j, 0 ≤ Y i j := fun i j ↦
        (h01 i j).elim (fun h ↦ by linarith) fun h ↦ by linarith
      have hA : ∀ i₁ i₂ : Fin 4, A₀₁ i₁ i₂ ≤ 1 := fun i₁ i₂ ↦ by
        simp only [A₀₁, paramAdjMatrix_apply]; split_ifs <;> norm_num
      calc (Yᵀ * A₀₁ * Y) a b = ∑ i₁, ∑ i₂, Y i₁ a * A₀₁ i₁ i₂ * Y i₂ b := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ i₁, ∑ i₂, Y i₁ a * 1 * Y i₂ b := Finset.sum_le_sum fun i₁ _ ↦
            Finset.sum_le_sum fun i₂ _ ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hA i₁ i₂) (hnn i₁ a)) (hnn i₂ b)
        _ = (∑ i₁, Y i₁ a) * (∑ i₂, Y i₂ b) := by
            rw [Finset.sum_mul]; simp [Finset.mul_sum]
        _ ≤ 1 * 1 := mul_le_mul (hcol a) (hcol b)
            (Finset.sum_nonneg fun i₂ _ ↦ hnn i₂ b) zero_le_one
        _ = 1 := one_mul 1
    have htr : Matrix.trace ((Yᵀ * A₀₁ * Y) * B₀₁) = (Yᵀ * A₀₁ * Y) 0 1 + (Yᵀ * A₀₁ * Y) 1 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, hB₀₁]; norm_num
    rw [htr]; linarith [hquad 0 1, hquad 1 0]
  have hd₀ : disagreeingPairCount G H Ω₀ Ω₀ ϕ₀ = 2 := by
    rw [disagreeingPairCount_def,
      ← Finset.card_pair (by decide : ((0, 2) : Fin 4 × Fin 4) ≠ (2, 0))]
    congr 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Ω₀, ϕ₀, G, H]
  have hd₁ : disagreeingPairCount G H Ω₁ Ω₁ ϕ₁ = 0 := by
    rw [disagreeingPairCount_def, ← Finset.card_empty (α := Fin 4 × Fin 4)]
    congr 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Ω₁, ϕ₁, G, H]
  have hnot_max : ¬IsMaxOn (matchingTraceObj (signedAdjMatrix G) (signedAdjMatrix H))
      (partialPermMatrices 4 4 3) X₀ := fun hmax ↦ by
    have hle := hmax hX₁_mem; change matchingTraceObj _ _ X₁ ≤ matchingTraceObj _ _ X₀ at hle
    rw [matchingTraceObj_matrixOfSubgraphBijection_eq G H Ω₀ Ω₀ hΩ₀ ϕ₀,
      matchingTraceObj_matrixOfSubgraphBijection_eq G H Ω₁ Ω₁ hΩ₁ ϕ₁, hd₀, hd₁] at hle
    norm_num at hle
  exact ⟨G, H, Ω₀, Ω₁, Ω₀, Ω₁, ϕ₀, ϕ₁, hΩ₀, hΩ₀, hΩ₁, hΩ₁, hX₀_mem, hX₁_mem, hmax_01, hd₀, hd₁,
    fun hmin ↦
      hnot_max ((isMaxOn_matchingTraceObj_iff_isMinOn_frobeniusNormSq G H hX₀_mem).mpr hmin),
    hnot_max⟩

end ZeroOneAdjacencyCounterexample

/-! ### Seeded Feasibility and Objective Equivalence -/

section SeededEquivalence

/-- Feasibility equivalence for seeded direct-sum matrices:
`I_s ⊕ X` (reindexed to `Fin (s + c) × Fin (s + d)`) lies in `Π_{s+c, s+d, s+e}` if and only
if `X ∈ Π_{c,d,e}`. -/
theorem reindex_seedDirectSum_mem_partialPermMatrices_iff {s c d e : ℕ}
    (X : Matrix (Fin c) (Fin d) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (seedDirectSum (s := s) X) ∈
        partialPermMatrices (s + c) (s + d) (s + e) ↔
      X ∈ partialPermMatrices c d e := by
  rw [mem_partialPermMatrices_iff, mem_partialPermMatrices_iff]
  let S := seedDirectSum (s := s) X; let P := Matrix.reindex finSumFinEquiv finSumFinEquiv S
  have hr_inl (i : Fin s) : ∑ q, S (Sum.inl i) q = 1 := by rw [Fintype.sum_sum_type]; simp [S]
  have hr_inr (i) : ∑ q, S (Sum.inr i) q = ∑ j, X i j := by rw [Fintype.sum_sum_type]; simp [S]
  have hc_inl (j : Fin s) : ∑ p, S p (Sum.inl j) = 1 := by rw [Fintype.sum_sum_type]; simp [S]
  have hc_inr (j) : ∑ p, S p (Sum.inr j) = ∑ i, X i j := by rw [Fintype.sum_sum_type]; simp [S]
  have h01 : (∀ i j, P i j = 0 ∨ P i j = 1) ↔ (∀ i j, X i j = 0 ∨ X i j = 1) :=
    ⟨fun h i j ↦ by simpa [P, S] using h (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)),
     fun h i j ↦ by
       dsimp only [P, Matrix.reindex_apply, Matrix.submatrix_apply]
       rcases finSumFinEquiv.symm i with i₁ | i₁ <;> rcases finSumFinEquiv.symm j with j₁ | j₁
       · simp only [S, seedDirectSum_inl_inl]; split_ifs <;> simp
       · simp [S]
       · simp [S]
       · simp only [S, seedDirectSum_inr_inr]; exact h i₁ j₁⟩
  have hrow : (∀ i, ∑ j, P i j ≤ 1) ↔ (∀ i, ∑ j, X i j ≤ 1) := by
    have hsum (p) : ∑ j, P (finSumFinEquiv p) j = ∑ q, S p q := by
      rw [← finSumFinEquiv.sum_comp]; simp [P]
    refine ⟨fun h i ↦ by have hi := h (finSumFinEquiv (Sum.inr i)); rwa [hsum, hr_inr] at hi,
      fun h i ↦ ?_⟩
    rw [← finSumFinEquiv.apply_symm_apply i, hsum]
    rcases finSumFinEquiv.symm i with i₁ | i₁ <;> [rw [hr_inl]; exact (hr_inr i₁).symm ▸ h i₁]
  have hcol : (∀ j, ∑ i, P i j ≤ 1) ↔ (∀ j, ∑ i, X i j ≤ 1) := by
    have hsum (q) : ∑ i, P i (finSumFinEquiv q) = ∑ p, S p q := by
      rw [← finSumFinEquiv.sum_comp]; simp [P]
    refine ⟨fun h j ↦ by have hj := h (finSumFinEquiv (Sum.inr j)); rwa [hsum, hc_inr] at hj,
      fun h j ↦ ?_⟩
    rw [← finSumFinEquiv.apply_symm_apply j, hsum]
    rcases finSumFinEquiv.symm j with j₁ | j₁ <;> [rw [hc_inl]; exact (hc_inr j₁).symm ▸ h j₁]
  have htot : ∑ i : Fin (s + c), ∑ j : Fin (s + d), P i j =
      (s : ℝ) + ∑ i : Fin c, ∑ j : Fin d, X i j := by
    rw [← finSumFinEquiv.sum_comp]; simp_rw [← finSumFinEquiv.sum_comp, P, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]; simp [hr_inl, hr_inr]
  rw [h01, hrow, hcol, htot]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.cast_add]; constructor <;> intro h <;> linarith

/-- Every `P ∈ Π_{s+c, s+d, s+e}` fixing the first `s` seeds decomposes uniquely as
`Matrix.reindex finSumFinEquiv finSumFinEquiv (seedDirectSum (s := s) X)` for
`X ∈ Π_{c,d,e}`. -/
theorem existsUnique_seedDirectSum_of_fixingSeeds {s c d e : ℕ}
    {P : Matrix (Fin (s + c)) (Fin (s + d)) ℝ}
    (hP : P ∈ partialPermMatrices (s + c) (s + d) (s + e))
    (hseed : ∀ i : Fin s, P (Fin.castAdd c i) (Fin.castAdd d i) = 1) :
    ∃! X : Matrix (Fin c) (Fin d) ℝ,
      X ∈ partialPermMatrices c d e ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv (seedDirectSum (s := s) X) = P := by
  let Pb := Matrix.submatrix P finSumFinEquiv finSumFinEquiv
  let X : Matrix (Fin c) (Fin d) ℝ := Pb.toBlocks₂₂
  have hseedEq : seedDirectSum (s := s) X = Pb := by
    ext p q; rcases p with i | i <;> rcases q with j | j
    · by_cases hij : i = j
      · subst hij; simpa [Pb, finSumFinEquiv_apply_left] using (hseed i).symm
      · simp only [seedDirectSum_inl_inl, hij, ↓reduceIte]
        have h01 := (mem_partialPermMatrices_iff.mp hP).1 (Fin.castAdd c i) (Fin.castAdd d j)
        exact (h01.elim id fun h1 ↦ absurd (Fin.castAdd_inj.mp
          (partialPerm_row_unique hP (hseed i) h1)) hij).symm
    · have h01 := (mem_partialPermMatrices_iff.mp hP).1 (Fin.castAdd c i) (Fin.natAdd s j)
      simpa [Pb, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using
        (h01.elim id fun h1 ↦ absurd (congrArg Fin.val (partialPerm_row_unique hP (hseed i) h1))
          (by simp; omega)).symm
    · have h01 := (mem_partialPermMatrices_iff.mp hP).1 (Fin.natAdd s i) (Fin.castAdd d j)
      simpa [Pb, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using
        (h01.elim id fun h1 ↦ absurd (congrArg Fin.val (partialPerm_col_unique hP h1 (hseed j)))
          (by simp; omega)).symm
    · simp [X, Matrix.toBlocks₂₂]
  have hreidx : Matrix.reindex finSumFinEquiv finSumFinEquiv (seedDirectSum (s := s) X) = P := by
    rw [hseedEq]; ext i j; simp [Pb]
  refine ⟨X, ⟨(reindex_seedDirectSum_mem_partialPermMatrices_iff X).mp (hreidx ▸ hP), hreidx⟩, ?_⟩
  rintro Y ⟨_, hYeq⟩; ext i j
  simpa [X, Pb, Matrix.toBlocks₂₂] using
    congrFun (congrFun hYeq (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))

/-- Exact trace objective equivalence for seeded direct-sum matrices:
`tr(A_full (I_s ⊕ X) B_full (I_s ⊕ X)ᵀ) = seededMatchingObj A B X` under `finSumFinEquiv`. -/
theorem matchingTraceObj_reindex_seedDirectSum {s c d : ℕ}
    (A_full : Matrix (Fin (s + c)) (Fin (s + c)) ℝ)
    (B_full : Matrix (Fin (s + d)) (Fin (s + d)) ℝ)
    (X : Matrix (Fin c) (Fin d) ℝ) :
    matchingTraceObj A_full B_full
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (seedDirectSum (s := s) X)) =
      seededMatchingObj
        (Matrix.submatrix A_full finSumFinEquiv finSumFinEquiv)
        (Matrix.submatrix B_full finSumFinEquiv finSumFinEquiv) X := by
  let A := Matrix.submatrix A_full finSumFinEquiv finSumFinEquiv
  let B := Matrix.submatrix B_full finSumFinEquiv finSumFinEquiv
  have hA : A_full = A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp [A]
  have hB : B_full = B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by ext i j; simp [B]
  rw [matchingTraceObj_def, seededMatchingObj_def, matchingTraceObj_def, Matrix.transpose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply]
  conv_lhs => rw [hA, hB]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact finSumFinEquiv.symm.sum_comp (fun k ↦ (A * seedDirectSum (s := s) X * B *
    (seedDirectSum (s := s) X)ᵀ) k k)

/-- **Seeded subgraph-subgraph matching equivalence**: maximizing
`matchingTraceObj A_full B_full P` over `P ∈ Π_{s+c, s+d, s+e}` fixing the `s` seed pairs
`(Fin.castAdd c i, Fin.castAdd d i)` is equivalent to maximizing `seededMatchingObj A B X` over
`X ∈ Π_{c,d,e}`. -/
theorem isMaxOn_matchingTraceObj_fixingSeeds_iff {s c d e : ℕ}
    (A_full : Matrix (Fin (s + c)) (Fin (s + c)) ℝ)
    (B_full : Matrix (Fin (s + d)) (Fin (s + d)) ℝ)
    (X : Matrix (Fin c) (Fin d) ℝ) :
    IsMaxOn (matchingTraceObj A_full B_full)
        {P ∈ partialPermMatrices (s + c) (s + d) (s + e) |
          ∀ i : Fin s, P (Fin.castAdd c i) (Fin.castAdd d i) = 1}
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (seedDirectSum (s := s) X)) ↔
      IsMaxOn
        (seededMatchingObj
          (Matrix.submatrix A_full finSumFinEquiv finSumFinEquiv)
          (Matrix.submatrix B_full finSumFinEquiv finSumFinEquiv))
        (partialPermMatrices c d e) X := by
  refine ⟨fun hmax Y hY ↦ ?_, fun hmax P hP ↦ ?_⟩
  · change seededMatchingObj _ _ Y ≤ seededMatchingObj _ _ X
    have hle := hmax ⟨(reindex_seedDirectSum_mem_partialPermMatrices_iff Y).mpr hY, fun i ↦ by simp⟩
    change matchingTraceObj _ _ _ ≤ matchingTraceObj _ _ _ at hle
    rwa [matchingTraceObj_reindex_seedDirectSum, matchingTraceObj_reindex_seedDirectSum] at hle
  · change matchingTraceObj _ _ P ≤ matchingTraceObj _ _ _
    obtain ⟨Y, ⟨hY_mem, hYeq⟩, _⟩ := existsUnique_seedDirectSum_of_fixingSeeds hP.1 hP.2
    rw [← hYeq, matchingTraceObj_reindex_seedDirectSum, matchingTraceObj_reindex_seedDirectSum]
    exact hmax hY_mem

end SeededEquivalence

end Papers.arxiv_2306_04016
