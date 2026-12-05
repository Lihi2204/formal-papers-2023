module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2310_17613.StaircaseParity

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Chromatic Polynomials of Staircase Graphs and Parity-Pair Matrix Correspondence

This module formalizes Section 3 of `arXiv:2310.17613v1` (`main.tex` lines 388–676) under
standard Lean axioms:

1. **The $4$-cycle ladder $C_4^{2d+2}$ (`fourCycleLadder`)**:
   Specializes `Combinatorics.Grid.rectGridGraph (d + 1) 2` to the chain of $d$ edge-sharing
   $4$-cycles ($2d + 2$ vertices) and proves for all $d \ge 0$ that
   `chromaticPolynomial (fourCycleLadder d) = X * (X - 1) * (X ^ 2 - 3 * X + 3) ^ d`
   (`chromaticPolynomial_fourCycleLadder`).
2. **Staircase Ferrers chromatic polynomials and chromatic number**:
   Verifies the candidate formula
   `X * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 3) ^ ((ℓ - 1).choose 2)` at `ℓ = 3`
   (`chromaticPolynomial_staircaseGraph_three`) and `ℓ = 4`
   (`chromaticPolynomial_staircaseGraph_four`), proves genuine counterexamples for every `ℓ ≥ 5`
   (`chromaticPolynomial_staircaseGraph_ne_printed`) — both by degree mismatch and by an exact
   `3`-colouring count `8856 ≠ 17496` at `ℓ = 5`
   (`eval_three_chromaticPolynomial_staircaseGraph_five`) — deduces the sharp characterization
   `(staircaseGraph ℓ).chromaticPolynomial = printedStaircaseChromaticPoly ℓ ↔ ℓ = 3 ∨ ℓ = 4`
   for `3 ≤ ℓ` (`chromaticPolynomial_staircaseGraph_eq_printed_iff`), and proves
   `(staircaseGraph ℓ).chromaticNumber = 2` for `2 ≤ ℓ` (`chromaticNumber_staircaseGraph`).
3. **Parity-pair matrix correspondence in $\mathrm{GL}_2(\mathbb{C})$ and Example 3.9**:
   Defines the $2 \times 2$ integer matrix `parityPairMatrix` via `Matrix.of`, embeds it into
   `GL (Fin 2) K` over any characteristic-zero field `K` (`parityPairMatrixGL`) and specifically
   `GL (Fin 2) ℂ` (`parityPairMatrixGLComplex`), proves non-injectivity and column-sum failure on
   unconstrained odd-first staircase pairs (`unconstrained_oddFirst_staircase_counterexample`),
   establishes the canonical bijections `parityPair_matrix_bijection` and
   `parityPair_matrix_bijection_complex` together with determinant `k ^ 2` and column-sum vertex
   counts `2 * k ^ 2 - k` and `2 * k ^ 2 + k` (`parityPair_matrix_det_and_col_sums`), and
   verifies the concrete `k = 3` parity pair `(9, 6)` and `(12, 9)` (`example_parityPair_five_six`).

## Main declarations

- `Papers.«arxiv-2310.17613».fourCycleLadder`,
  `Papers.«arxiv-2310.17613».chromaticPolynomial_fourCycleLadder`.
- `Papers.«arxiv-2310.17613».printedStaircaseChromaticPoly`,
  `Papers.«arxiv-2310.17613».printedStaircaseChromaticPoly_eq_choose`,
  `Papers.«arxiv-2310.17613».chromaticPolynomial_staircaseGraph_two`,
  `Papers.«arxiv-2310.17613».chromaticPolynomial_staircaseGraph_three`,
  `Papers.«arxiv-2310.17613».chromaticPolynomial_staircaseGraph_four`,
  `Papers.«arxiv-2310.17613».eval_three_chromaticPolynomial_staircaseGraph_five`,
  `Papers.«arxiv-2310.17613».chromaticPolynomial_staircaseGraph_ne_printed`,
  `Papers.«arxiv-2310.17613».chromaticPolynomial_staircaseGraph_eq_printed_iff`,
  `Papers.«arxiv-2310.17613».chromaticNumber_staircaseGraph`.
- `Papers.«arxiv-2310.17613».parityPairMatrix`,
  `Papers.«arxiv-2310.17613».parityPairMatrixGL`,
  `Papers.«arxiv-2310.17613».parityPairMatrixGLComplex`,
  `Papers.«arxiv-2310.17613».det_parityPairMatrix`,
  `Papers.«arxiv-2310.17613».isParityPair_iff_isConsecutiveStaircase_and_odd`,
  `Papers.«arxiv-2310.17613».unconstrained_oddFirst_staircase_counterexample`,
  `Papers.«arxiv-2310.17613».parityPair_matrix_bijection`,
  `Papers.«arxiv-2310.17613».parityPair_matrix_bijection_complex`,
  `Papers.«arxiv-2310.17613».parityPair_matrix_det_and_col_sums`,
  `Papers.«arxiv-2310.17613».example_parityPair_five_six`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, lines 388–676):

- Section 3, Lemma 3.1 (lines 393–428): `fourCycleLadder`, `chromaticPolynomial_fourCycleLadder`.
- Section 3, Theorem 3.2 (lines 430–506): `printedStaircaseChromaticPoly`,
  `printedStaircaseChromaticPoly_eq_choose`, `chromaticPolynomial_staircaseGraph_three`,
  `chromaticPolynomial_staircaseGraph_four`, `chromaticPolynomial_staircaseGraph_ne_printed`,
  `eval_three_chromaticPolynomial_staircaseGraph_five`,
  `chromaticPolynomial_staircaseGraph_eq_printed_iff` (plus `ℓ = 2` boundary
  `chromaticPolynomial_staircaseGraph_two`, `chromaticPolynomial_staircaseGraph_two_ne_printed`).
- Section 3, Corollary 3.3 (lines 507–509): `chromaticNumber_staircaseGraph`.
- Section 3, Theorem 3.7 (lines 593–601, with setup at lines 591–592): `parityPairMatrix`,
  `parityPairMatrix_entries_eq_mu_kappa`, `parityPairMatrix_col_sums`,
  `parityPairMatrix_col_sums_eq_quad`, `det_parityPairMatrix`, `parityPairMatrixGL`,
  `parityPairMatrixGLComplex`, `isParityPair_iff_isConsecutiveStaircase_and_odd`,
  `not_isParityPair_staircasePartition_three_five`,
  `unconstrained_oddFirst_staircase_counterexample`, `parityPair_matrix_bijection`,
  `parityPair_matrix_bijection_complex`, `parityPair_matrix_det_and_col_sums`.
- Section 3, Example 3.9 (lines 605–676): `example_parityPair_five_six`.
-/

@[expose] public section

namespace Papers.arxiv_2310_17613

open Polynomial

/-! ### 1. The 4-Cycle Ladder and Lemma 3.1 -/

/-- The `m`-rung `4`-cycle ladder graph $G_m$ (`m : ℕ`) on `Fin (m + 1) × Fin 2` (`2m + 2`
vertices), realized as the canonical `(m + 1) × 2` rectangular grid graph
`Combinatorics.Grid.rectGridGraph (m + 1) 2`. -/
abbrev fourCycleLadder (m : ℕ) : SimpleGraph (Fin (m + 1) × Fin 2) :=
  Combinatorics.Grid.rectGridGraph (m + 1) 2

/-- Adjacency characterization for `fourCycleLadder m`. -/
theorem fourCycleLadder_adj_iff {m : ℕ} {u v : Fin (m + 1) × Fin 2} :
    (fourCycleLadder m).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) := by
  rw [Combinatorics.Grid.rectGridGraph_adj_iff]
  rcases u with ⟨i₁, b₁⟩; rcases v with ⟨i₂, b₂⟩
  refine or_congr (and_congr_right' ?_) Iff.rfl
  dsimp only
  fin_cases b₁ <;> fin_cases b₂ <;> decide

private theorem card_adj_pair_ne (K : ℕ) (hK : 2 ≤ K) (a b : Fin K) (hab : a ≠ b) :
    Fintype.card {cd : Fin K × Fin K // cd.1 ≠ a ∧ cd.2 ≠ b ∧ cd.1 ≠ cd.2} =
      (K - 1) * (K - 2) + 1 := by
  classical
  let S : Finset (Fin K × Fin K) :=
    (Finset.univ.erase a) ×ˢ (Finset.univ.erase b)
  let D : Finset (Fin K × Fin K) :=
    ((Finset.univ.erase a).erase b).image (fun x ↦ (x, x))
  have hsub : D ⊆ S := by
    rintro ⟨x, y⟩ hxy
    rcases Finset.mem_image.mp hxy with ⟨z, hz, hzx⟩
    rcases Prod.mk.inj hzx with ⟨rfl, rfl⟩
    have hz1 := Finset.mem_erase.mp hz
    have hz2 := Finset.mem_erase.mp hz1.2
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hz2.1, Finset.mem_univ _⟩,
      Finset.mem_erase.mpr ⟨hz1.1, Finset.mem_univ _⟩⟩
  have hfilt : Fintype.card {cd : Fin K × Fin K // cd.1 ≠ a ∧ cd.2 ≠ b ∧ cd.1 ≠ cd.2} =
      (S \ D).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨c, d⟩, hca, hdb, hcd⟩ ↦
          ⟨(c, d), Finset.mem_sdiff.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩,
                Finset.mem_erase.mpr ⟨hdb, Finset.mem_univ _⟩⟩,
              fun hmem ↦ by
                rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
                exact hcd ((Prod.mk.inj hz).1.symm.trans (Prod.mk.inj hz).2)⟩⟩
        invFun := fun ⟨⟨c, d⟩, hmem⟩ ↦
          let hm := Finset.mem_sdiff.mp hmem
          let hp := Finset.mem_product.mp hm.1
          ⟨(c, d), (Finset.mem_erase.mp hp.1).1, (Finset.mem_erase.mp hp.2).1, fun hcd ↦ by
            apply hm.2
            dsimp only at hcd
            subst c
            exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hp.2).1, Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hp.1).1, Finset.mem_univ _⟩⟩, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hS_card : S.card = (K - 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, sq]
  have hD_card : D.card = K - 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS_card, hD_card]
  have hK1 : 1 ≤ K := by omega
  have hD_le : K - 2 ≤ (K - 1) ^ 2 := by
    zify [hK, hK1]
    nlinarith [show (2 : ℤ) ≤ K by omega]
  zify [hK, hK1, hD_le]
  ring

private theorem card_fourCycleLadder_colorings_succ (m k : ℕ) :
    Fintype.card ((fourCycleLadder (m + 1)).Coloring (Fin k)) =
      Fintype.card ((fourCycleLadder m).Coloring (Fin k)) * ((k - 1) * (k - 2) + 1) := by
  rcases k with _ | _ | k'
  · have : IsEmpty ((fourCycleLadder m).Coloring (Fin 0)) :=
      ⟨fun C ↦ Fin.elim0 (C (0, 0))⟩
    have : IsEmpty ((fourCycleLadder (m + 1)).Coloring (Fin 0)) :=
      ⟨fun C ↦ Fin.elim0 (C (0, 0))⟩
    simp
  · have hm : IsEmpty ((fourCycleLadder m).Coloring (Fin 1)) := ⟨fun C ↦ by
      have hadj : (fourCycleLadder m).Adj (0, 0) (0, 1) :=
        fourCycleLadder_adj_iff.mpr (.inl ⟨rfl, Fin.zero_ne_one⟩)
      exact C.valid hadj (Subsingleton.elim _ _)⟩
    have hm1 : IsEmpty ((fourCycleLadder (m + 1)).Coloring (Fin 1)) := ⟨fun C ↦ by
      have hadj : (fourCycleLadder (m + 1)).Adj (0, 0) (0, 1) :=
        fourCycleLadder_adj_iff.mpr (.inl ⟨rfl, Fin.zero_ne_one⟩)
      exact C.valid hadj (Subsingleton.elim _ _)⟩
    simp [Fintype.card_eq_zero]
  · set K := k' + 2
    have hfib : (fourCycleLadder (m + 1)).Coloring (Fin K) ≃
        Σ C : (fourCycleLadder m).Coloring (Fin K),
          {cd : Fin K × Fin K //
            cd.1 ≠ C (Fin.last m, 0) ∧ cd.2 ≠ C (Fin.last m, 1) ∧ cd.1 ≠ cd.2} :=
      { toFun := fun C ↦
          ⟨SimpleGraph.Coloring.mk
              (fun p ↦ C (p.1.castSucc, p.2))
              fun {u v} huv ↦ by
                refine C.valid ?_
                rw [fourCycleLadder_adj_iff] at huv ⊢
                rcases huv with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
                · exact .inl ⟨congrArg Fin.castSucc h1, h2⟩
                · exact .inr ⟨h1, .inl (by simpa using h2)⟩
                · exact .inr ⟨h1, .inr (by simpa using h2)⟩,
            ⟨(C (Fin.last (m + 1), 0), C (Fin.last (m + 1), 1)),
              fun h ↦ C.valid
                (show (fourCycleLadder (m + 1)).Adj ((Fin.last m).castSucc, 0)
                    (Fin.last (m + 1), 0) from
                  fourCycleLadder_adj_iff.mpr (.inr ⟨rfl, .inl (by simp)⟩))
                (by exact h.symm),
              fun h ↦ C.valid
                (show (fourCycleLadder (m + 1)).Adj ((Fin.last m).castSucc, 1)
                    (Fin.last (m + 1), 1) from
                  fourCycleLadder_adj_iff.mpr (.inr ⟨rfl, .inl (by simp)⟩))
                (by exact h.symm),
              C.valid (fourCycleLadder_adj_iff.mpr (.inl ⟨rfl, Fin.zero_ne_one⟩))⟩⟩
        invFun := fun ⟨C, cd⟩ ↦
          SimpleGraph.Coloring.mk
            (fun p ↦
              if hp : (p.1 : ℕ) ≤ m then C (⟨p.1, Nat.lt_succ_of_le hp⟩, p.2)
              else match p.2 with | 0 => cd.1.1 | 1 => cd.1.2)
            fun {u v} huv ↦ by
              rcases u with ⟨i, b₁⟩
              rcases v with ⟨j, b₂⟩
              have hi := i.isLt
              have hj := j.isLt
              rw [fourCycleLadder_adj_iff] at huv
              dsimp only at huv
              by_cases him : (i : ℕ) ≤ m <;> by_cases hjm : (j : ℕ) ≤ m
              · simp only [him, hjm, ↓reduceDIte]
                refine C.valid ?_
                rw [fourCycleLadder_adj_iff]
                rcases huv with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
                · exact .inl ⟨Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h1), h2⟩
                · exact .inr ⟨h1, .inl (by simpa using h2)⟩
                · exact .inr ⟨h1, .inr (by simpa using h2)⟩
              · rcases huv with ⟨h1, _⟩ | ⟨h1, h2 | h2⟩
                · exfalso; have := congrArg Fin.val h1; omega
                · subst h1
                  have hi_last : (⟨i, Nat.lt_succ_of_le him⟩ : Fin (m + 1)) = Fin.last m :=
                    Fin.ext (by simp [Fin.val_last]; omega)
                  simp only [him, hjm, ↓reduceDIte, hi_last]
                  fin_cases b₁
                  · exact cd.2.1.symm
                  · exact cd.2.2.1.symm
                · omega
              · rcases huv with ⟨h1, _⟩ | ⟨h1, h2 | h2⟩
                · exfalso; have := congrArg Fin.val h1; omega
                · omega
                · subst h1
                  have hj_last : (⟨j, Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)) = Fin.last m :=
                    Fin.ext (by simp [Fin.val_last]; omega)
                  simp only [him, hjm, ↓reduceDIte, hj_last]
                  fin_cases b₁
                  · exact cd.2.1
                  · exact cd.2.2.1
              · rcases huv with ⟨_, hne⟩ | ⟨_, h2 | h2⟩
                · simp only [him, hjm, ↓reduceDIte]
                  fin_cases b₁ <;> fin_cases b₂
                  · exact absurd rfl hne
                  · exact cd.2.2.2
                  · exact cd.2.2.2.symm
                  · exact absurd rfl hne
                · omega
                · omega
        left_inv := fun C ↦ DFunLike.ext _ _ fun ⟨i, b⟩ ↦ by
          have hi := i.isLt
          change (if hp : (i : ℕ) ≤ m then
            C ((⟨i, Nat.lt_succ_of_le hp⟩ : Fin (m + 1)).castSucc, b)
            else match b with
            | 0 => C (Fin.last (m + 1), 0)
            | 1 => C (Fin.last (m + 1), 1)) = C (i, b)
          by_cases him : (i : ℕ) ≤ m
          · simp only [him, ↓reduceDIte]
            congr 1
          · have him_eq : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; omega)
            subst him_eq
            simp only [him, ↓reduceDIte]
            fin_cases b <;> rfl
        right_inv := fun ⟨C, ⟨⟨c, d⟩, hc, hd, hcd⟩⟩ ↦ by
          rw [Sigma.ext_iff]
          constructor
          · refine DFunLike.ext _ _ fun ⟨i, b⟩ ↦ ?_
            change (if hp : (i.castSucc : ℕ) ≤ m then
              C (⟨i.castSucc, Nat.lt_succ_of_le hp⟩, b)
              else match b with | 0 => c | 1 => d) = C (i, b)
            split_ifs with h
            · simp only [Fin.val_castSucc, Fin.eta]
            · exfalso; exact h (Nat.le_of_lt_succ i.isLt)
          · refine (Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr (Prod.ext ?_ ?_)
            · have h0 : (if hp : ((Fin.last m).castSucc : ℕ) ≤ m then
                  C (⟨(Fin.last m).castSucc, Nat.lt_succ_of_le hp⟩, 0) else c) =
                  C (Fin.last m, 0) := by
                split_ifs with h
                · simp only [Fin.val_castSucc, Fin.eta]
                · exfalso; exact h (by simp [Fin.val_castSucc, Fin.val_last])
              have h1 : (if hp : ((Fin.last m).castSucc : ℕ) ≤ m then
                  C (⟨(Fin.last m).castSucc, Nat.lt_succ_of_le hp⟩, 1) else d) =
                  C (Fin.last m, 1) := by
                split_ifs with h
                · simp only [Fin.val_castSucc, Fin.eta]
                · exfalso; exact h (by simp [Fin.val_castSucc, Fin.val_last])
              change (x.1 ≠ (if hp : ((Fin.last m).castSucc : ℕ) ≤ m then
                C (⟨(Fin.last m).castSucc, Nat.lt_succ_of_le hp⟩, 0) else c) ∧
                x.2 ≠ (if hp : ((Fin.last m).castSucc : ℕ) ≤ m then
                  C (⟨(Fin.last m).castSucc, Nat.lt_succ_of_le hp⟩, 1) else d) ∧
                x.1 ≠ x.2) ↔
                (x.1 ≠ C (Fin.last m, 0) ∧ x.2 ≠ C (Fin.last m, 1) ∧ x.1 ≠ x.2)
              rw [h0, h1]
            · change (if hp : (Fin.last (m + 1) : ℕ) ≤ m then
                C (⟨Fin.last (m + 1), Nat.lt_succ_of_le hp⟩, 0) else c) = c
              split_ifs with h
              · exfalso; simp [Fin.val_last] at h
              · rfl
            · change (if hp : (Fin.last (m + 1) : ℕ) ≤ m then
                C (⟨Fin.last (m + 1), Nat.lt_succ_of_le hp⟩, 1) else d) = d
              split_ifs with h
              · exfalso; simp [Fin.val_last] at h
              · rfl }
    rw [Fintype.card_congr hfib, Fintype.card_sigma]
    have hadj_m : (fourCycleLadder m).Adj (Fin.last m, 0) (Fin.last m, 1) :=
      fourCycleLadder_adj_iff.mpr (.inl ⟨rfl, Fin.zero_ne_one⟩)
    simp_rw [fun C : (fourCycleLadder m).Coloring (Fin K) ↦
      card_adj_pair_ne K (by omega) (C (Fin.last m, 0)) (C (Fin.last m, 1)) (C.valid hadj_m)]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- For every `m : ℕ`, the chromatic polynomial of the `4`-cycle ladder `fourCycleLadder m` is
`X * (X - 1) * (X ^ 2 - 3 * X + 3) ^ m`. -/
theorem chromaticPolynomial_fourCycleLadder (m : ℕ) :
    (fourCycleLadder m).chromaticPolynomial =
      X * (X - 1) * (X ^ 2 - 3 * X + 3) ^ m := by
  symm
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  induction m with
  | zero =>
    have hiso : fourCycleLadder 0 ≃g ⊤ :=
      { toEquiv :=
          { toFun := fun p ↦ p.2
            invFun := fun b ↦ (0, b)
            left_inv := fun ⟨i, b⟩ ↦ Prod.ext (Fin.eq_zero i).symm rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := by
          intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
          have hi : i₁ = i₂ := (Fin.eq_zero i₁).trans (Fin.eq_zero i₂).symm
          subst hi
          simp only [Equiv.coe_fn_mk, SimpleGraph.top_adj, fourCycleLadder_adj_iff]
          constructor
          · intro h
            exact .inl ⟨trivial, h⟩
          · intro h
            rcases h with ⟨_, h⟩ | ⟨_, h | h⟩
            · exact h
            · omega
            · omega }
    have hpoly : (fourCycleLadder 0).chromaticPolynomial = X * (X - 1) := by
      rw [hiso.chromaticPolynomial_eq, SimpleGraph.chromaticPolynomial_top, Fintype.card_fin,
        descPochhammer_succ_right, descPochhammer_one]
      simp [sub_eq_add_neg]
    rw [pow_zero, mul_one, ← hpoly, SimpleGraph.eval_chromaticPolynomial_natCast]
  | succ m ih =>
    rcases k with _ | _ | k'
    · have : IsEmpty ((fourCycleLadder (m + 1)).Coloring (Fin 0)) :=
        ⟨fun C ↦ Fin.elim0 (C (0, 0))⟩
      simp
    · have : IsEmpty ((fourCycleLadder (m + 1)).Coloring (Fin 1)) := ⟨fun C ↦ by
        have hadj : (fourCycleLadder (m + 1)).Adj (0, 0) (0, 1) :=
          fourCycleLadder_adj_iff.mpr (.inl ⟨rfl, Fin.zero_ne_one⟩)
        exact C.valid hadj (Subsingleton.elim _ _)⟩
      simp [Fintype.card_eq_zero]
    · set K := k' + 2
      rw [pow_succ, ← mul_assoc, eval_mul, ih, card_fourCycleLadder_colorings_succ, Nat.cast_mul]
      congr 1
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
      have hK1 : 1 ≤ K := by omega
      have hK2 : 2 ≤ K := by omega
      zify [hK1, hK2]
      ring

/-! ### 2. Staircase Ferrers Chromatic Polynomials (Theorem 3.2 & Erratum) -/

/-- The candidate staircase chromatic polynomial
`X * (X - 1)^3 * (X^2 - 3 * X + 3)^((ℓ - 1) * (ℓ - 2) / 2)`. -/
noncomputable def printedStaircaseChromaticPoly (ℓ : ℕ) : Polynomial ℤ :=
  X * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 3) ^ ((ℓ - 1) * (ℓ - 2) / 2)

/-- Definitional formula for `printedStaircaseChromaticPoly`. -/
theorem printedStaircaseChromaticPoly_def (ℓ : ℕ) :
    printedStaircaseChromaticPoly ℓ =
      X * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 3) ^ ((ℓ - 1) * (ℓ - 2) / 2) :=
  rfl

/-- Binomial-exponent form of `printedStaircaseChromaticPoly`:
`X * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 3) ^ ((ℓ - 1).choose 2)`. -/
theorem printedStaircaseChromaticPoly_eq_choose (ℓ : ℕ) :
    printedStaircaseChromaticPoly ℓ =
      X * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 3) ^ ((ℓ - 1).choose 2) := by
  rw [printedStaircaseChromaticPoly_def, Nat.choose_two_right]
  rcases ℓ with _ | _ | k <;> simp

/-- Exact chromatic polynomial of `staircaseGraph 2` (`X * (X - 1) ^ 2`), since `staircaseGraph 2`
is a path tree on `3` vertices (`natDegree = 3 ≠ 4`). -/
theorem chromaticPolynomial_staircaseGraph_two :
    (staircaseGraph 2).chromaticPolynomial = X * (X - 1) ^ 2 := by
  have hiso : staircaseGraph 2 ≃g SimpleGraph.pathGraph 3 :=
    { toEquiv :=
        { toFun := fun c ↦
            if c.1 = (1, 0) then 0 else if c.1 = (0, 0) then 1 else 2
          invFun := fun i ↦ match i with
            | 0 => ⟨(1, 0), by simp⟩
            | 1 => ⟨(0, 0), by simp⟩
            | 2 => ⟨(0, 1), by simp⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, hc⟩
            rw [mem_staircase_iff] at hc
            rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> first | omega | rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      map_rel_iff' := by
        rintro ⟨⟨a₁, b₁⟩, hc₁⟩ ⟨⟨a₂, b₂⟩, hc₂⟩
        rw [mem_staircase_iff] at hc₁ hc₂
        rcases a₁ with _ | _ | _ <;> rcases b₁ with _ | _ | _ <;>
          rcases a₂ with _ | _ | _ <;> rcases b₂ with _ | _ | _ <;>
          first
          | omega
          | simp [SimpleGraph.pathGraph_adj, staircaseGraph_def, ferrersGraph_adj_iff] }
  rw [hiso.chromaticPolynomial_eq,
    SimpleGraph.IsTree.chromaticPolynomial_eq (SimpleGraph.isTree_pathGraph.mpr (by omega)),
    Fintype.card_fin]

private theorem card_ne_fin (K : ℕ) (a : Fin K) :
    Fintype.card {x : Fin K // x ≠ a} = K - 1 := by
  have heq : Fintype.card {x : Fin K // x ≠ a} = (Finset.univ.erase a).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- The chromatic polynomial of `staircaseGraph 2` differs from `printedStaircaseChromaticPoly 2`
(`eval 3 = 12 ≠ 24`). -/
theorem chromaticPolynomial_staircaseGraph_two_ne_printed :
    (staircaseGraph 2).chromaticPolynomial ≠ printedStaircaseChromaticPoly 2 := by
  intro h
  have heval := congrArg (eval (3 : ℤ)) h
  rw [chromaticPolynomial_staircaseGraph_two, printedStaircaseChromaticPoly_def] at heval
  norm_num at heval

private theorem staircaseGraph_adj_split {ℓ : ℕ} {c₁ c₂ : YoungDiagram.staircase ℓ} :
    (staircaseGraph ℓ).Adj c₁ c₂ ↔
      ((c₁.1.1 = c₂.1.1 ∧ (c₁.1.2 + 1 = c₂.1.2 ∨ c₂.1.2 + 1 = c₁.1.2)) ∨
        (c₁.1.2 = c₂.1.2 ∧ (c₁.1.1 + 1 = c₂.1.1 ∨ c₂.1.1 + 1 = c₁.1.1))) := by
  rw [staircaseGraph_def, ferrersGraph_adj_iff]
  constructor
  · intro h
    omega
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) <;> simp_all <;> omega

private theorem staircaseGraph_adj_elim {ℓ : ℕ} {c₁ c₂ : YoungDiagram.staircase ℓ}
    (hc : (staircaseGraph ℓ).Adj c₁ c₂)
    {P : YoungDiagram.staircase ℓ → YoungDiagram.staircase ℓ → Prop}
    (hV1 : ∀ a b (ha : a + b < ℓ) (hb : a + (b + 1) < ℓ),
      P ⟨(a, b), mem_staircase_iff.mpr ha⟩ ⟨(a, b + 1), mem_staircase_iff.mpr hb⟩)
    (hV2 : ∀ a b (ha : a + (b + 1) < ℓ) (hb : a + b < ℓ),
      P ⟨(a, b + 1), mem_staircase_iff.mpr ha⟩ ⟨(a, b), mem_staircase_iff.mpr hb⟩)
    (hH1 : ∀ a b (ha : a + b < ℓ) (hb : a + 1 + b < ℓ),
      P ⟨(a, b), mem_staircase_iff.mpr ha⟩ ⟨(a + 1, b), mem_staircase_iff.mpr hb⟩)
    (hH2 : ∀ a b (ha : a + 1 + b < ℓ) (hb : a + b < ℓ),
      P ⟨(a + 1, b), mem_staircase_iff.mpr ha⟩ ⟨(a, b), mem_staircase_iff.mpr hb⟩) :
    P c₁ c₂ := by
  have hc₁ := mem_staircase_iff.mp c₁.2
  have hc₂ := mem_staircase_iff.mp c₂.2
  rw [staircaseGraph_adj_split] at hc
  rcases c₁ with ⟨⟨a₁, b₁⟩, _⟩
  rcases c₂ with ⟨⟨a₂, b₂⟩, _⟩
  dsimp only at hc hc₁ hc₂
  rcases hc with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> rcases h with rfl | rfl
  · exact hV1 a₁ b₁ hc₁ hc₂
  · exact hV2 a₁ b₂ hc₁ hc₂
  · exact hH1 a₁ b₁ hc₁ hc₂
  · exact hH2 a₂ b₁ hc₁ hc₂

private def staircase3ColorMap {K : ℕ} (C : (fourCycleLadder 1).Coloring (Fin K))
    (u v : Fin K) (c : YoungDiagram.staircase 3) : Fin K :=
  match c.1 with
  | (2, 0) => u
  | (0, 2) => v
  | (a, b) => C (Fin.ofNat 2 a, Fin.ofNat 2 b)

private theorem staircase3ColorMap_valid {K : ℕ} (C : (fourCycleLadder 1).Coloring (Fin K))
    {u v : Fin K} (hu : u ≠ C (1, 0)) (hv : v ≠ C (0, 1))
    {c₁ c₂ : YoungDiagram.staircase 3} (hc : (staircaseGraph 3).Adj c₁ c₂) :
    staircase3ColorMap C u v c₁ ≠ staircase3ColorMap C u v c₂ := by
  refine staircaseGraph_adj_elim
    (P := fun x y ↦ staircase3ColorMap C u v x ≠ staircase3ColorMap C u v y) hc ?_ ?_ ?_ ?_
  · intro a₁ b₁ hc₁ hc₂
    have ha : a₁ = 0 ∨ a₁ = 1 := by omega
    have hb : b₁ = 0 ∨ b₁ = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | omega | exact hv.symm | exact C.valid (by rw [fourCycleLadder_adj_iff]; simp)
  · intro a₁ b₂ hc₁ hc₂
    have ha : a₁ = 0 ∨ a₁ = 1 := by omega
    have hb : b₂ = 0 ∨ b₂ = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | omega | exact hv | exact C.valid (by rw [fourCycleLadder_adj_iff]; simp)
  · intro a₁ b₁ hc₁ hc₂
    have ha : a₁ = 0 ∨ a₁ = 1 := by omega
    have hb : b₁ = 0 ∨ b₁ = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | omega | exact hu.symm | exact C.valid (by rw [fourCycleLadder_adj_iff]; simp)
  · intro a₂ b₁ hc₁ hc₂
    have ha : a₂ = 0 ∨ a₂ = 1 := by omega
    have hb : b₁ = 0 ∨ b₁ = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | omega | exact hu | exact C.valid (by rw [fourCycleLadder_adj_iff]; simp)

/-- Exact chromatic polynomial of `staircaseGraph 3`:
`(staircaseGraph 3).chromaticPolynomial = X * (X - 1)^3 * (X^2 - 3X + 3)`. -/
theorem chromaticPolynomial_staircaseGraph_three :
    (staircaseGraph 3).chromaticPolynomial = printedStaircaseChromaticPoly 3 := by
  symm
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [printedStaircaseChromaticPoly_def, show (3 - 1) * (3 - 2) / 2 = 1 by decide, pow_one]
  rcases k with _ | _ | k'
  · have : IsEmpty ((staircaseGraph 3).Coloring (Fin 0)) :=
      ⟨fun C ↦ Fin.elim0 (C ⟨(0, 0), by simp⟩)⟩
    simp
  · have : IsEmpty ((staircaseGraph 3).Coloring (Fin 1)) := ⟨fun C ↦ by
      have hadj : (staircaseGraph 3).Adj ⟨(0, 0), by simp⟩ ⟨(0, 1), by simp⟩ := by
        rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inl rfl⟩
      exact C.valid hadj (Subsingleton.elim _ _)⟩
    simp
  · set K := k' + 2
    have hfib : (staircaseGraph 3).Coloring (Fin K) ≃
        Σ C : (fourCycleLadder 1).Coloring (Fin K),
          {u : Fin K // u ≠ C (1, 0)} × {v : Fin K // v ≠ C (0, 1)} :=
      { toFun := fun C ↦
          ⟨SimpleGraph.Coloring.mk
              (fun p ↦ C ⟨((p.1 : ℕ), (p.2 : ℕ)), by
                have h1 := p.1.isLt; have h2 := p.2.isLt; rw [mem_staircase_iff]; omega⟩)
              fun {p₁ p₂} hp ↦ by
                rw [fourCycleLadder_adj_iff] at hp
                rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
                refine C.valid ?_; rw [staircaseGraph_adj_split]
                fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
                  simp_all,
            ⟨⟨C ⟨(2, 0), by simp⟩,
                C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩)⟩,
              ⟨C ⟨(0, 2), by simp⟩,
                C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩)⟩⟩⟩
        invFun := fun ⟨C, u, v⟩ ↦
          SimpleGraph.Coloring.mk (staircase3ColorMap C u.1 v.1)
            (fun hc ↦ staircase3ColorMap_valid C u.2 v.2 hc)
        left_inv := fun C ↦ DFunLike.ext _ _ fun ⟨⟨a, b⟩, hc⟩ ↦ by
          have := mem_staircase_iff.mp hc
          have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
          have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | omega | rfl
        right_inv := fun ⟨C, ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
          have hsig : ∀ (D : (fourCycleLadder 1).Coloring (Fin K)) (hD : D = C)
              (x : {u' : Fin K // u' ≠ D (1, 0)} × {v' : Fin K // v' ≠ D (0, 1)})
              (hx : x.1.1 = u ∧ x.2.1 = v),
              (⟨D, x⟩ : Σ C : (fourCycleLadder 1).Coloring (Fin K),
                {u : Fin K // u ≠ C (1, 0)} × {v : Fin K // v ≠ C (0, 1)}) =
                ⟨C, ⟨u, hu⟩, ⟨v, hv⟩⟩ := by
            rintro _ rfl ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨rfl, rfl⟩; rfl
          refine hsig _ (DFunLike.ext _ _ fun p ↦ ?_) _ ⟨rfl, rfl⟩
          rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl }
    have hcard : Fintype.card ((staircaseGraph 3).Coloring (Fin K)) =
        Fintype.card ((fourCycleLadder 1).Coloring (Fin K)) * (K - 1) ^ 2 := by
      rw [Fintype.card_congr hfib, Fintype.card_sigma]
      simp_rw [Fintype.card_prod, card_ne_fin]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
    have h4 := SimpleGraph.eval_chromaticPolynomial_natCast (fourCycleLadder 1) K
    rw [chromaticPolynomial_fourCycleLadder, pow_one] at h4
    rw [hcard, Nat.cast_mul, ← h4]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_add, eval_ofNat]
    have hK : 1 ≤ K := by omega
    zify [hK]; ring

private def staircase4ColorMap {K : ℕ} (C₀ : (fourCycleLadder 1).Coloring (Fin K))
    (p₁ p₂ q₁ q₂ u v : Fin K) (c : YoungDiagram.staircase 4) : Fin K :=
  match c.1 with
  | (0, 3) => u | (3, 0) => v | (0, 2) => p₁ | (1, 2) => p₂ | (2, 1) => q₁ | (2, 0) => q₂
  | (a, b) => C₀ (Fin.ofNat 2 a, Fin.ofNat 2 b)

private theorem staircase4ColorMap_valid {K : ℕ} (C₀ : (fourCycleLadder 1).Coloring (Fin K))
    {p₁ p₂ q₁ q₂ u v : Fin K} (hp : p₁ ≠ C₀ (0, 1) ∧ p₂ ≠ C₀ (1, 1) ∧ p₁ ≠ p₂)
    (hq : q₁ ≠ C₀ (1, 1) ∧ q₂ ≠ C₀ (1, 0) ∧ q₁ ≠ q₂) (hu : u ≠ p₁) (hv : v ≠ q₂)
    {c₁ c₂ : YoungDiagram.staircase 4} (hc : (staircaseGraph 4).Adj c₁ c₂) :
    staircase4ColorMap C₀ p₁ p₂ q₁ q₂ u v c₁ ≠
      staircase4ColorMap C₀ p₁ p₂ q₁ q₂ u v c₂ := by
  refine staircaseGraph_adj_elim
    (P := fun x y ↦
      staircase4ColorMap C₀ p₁ p₂ q₁ q₂ u v x ≠ staircase4ColorMap C₀ p₁ p₂ q₁ q₂ u v y)
    hc ?_ ?_ ?_ ?_
  · intro a₁ b₁ hc₁ hc₂
    have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | omega | exact hp.1.symm | exact hu.symm | exact hp.2.1.symm | exact hq.2.2.symm
      | exact C₀.valid (by rw [fourCycleLadder_adj_iff]; simp)
  · intro a₁ b₂ hc₁ hc₂
    have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    have hb : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | omega | exact hp.1 | exact hu | exact hp.2.1 | exact hq.2.2
      | exact C₀.valid (by rw [fourCycleLadder_adj_iff]; simp)
  · intro a₁ b₁ hc₁ hc₂
    have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | omega | exact hp.2.2 | exact hq.2.1.symm | exact hq.1.symm | exact hv.symm
      | exact C₀.valid (by rw [fourCycleLadder_adj_iff]; simp)
  · intro a₂ b₁ hc₁ hc₂
    have ha : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
    have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | omega | exact hp.2.2.symm | exact hq.2.1 | exact hq.1 | exact hv
      | exact C₀.valid (by rw [fourCycleLadder_adj_iff]; simp)

/-- Exact chromatic polynomial of `staircaseGraph 4`:
`(staircaseGraph 4).chromaticPolynomial = X * (X - 1)^3 * (X^2 - 3X + 3)^3`. -/
theorem chromaticPolynomial_staircaseGraph_four :
    (staircaseGraph 4).chromaticPolynomial = printedStaircaseChromaticPoly 4 := by
  symm
  refine SimpleGraph.eq_chromaticPolynomial_of_eval_natCast fun k ↦ ?_
  rw [printedStaircaseChromaticPoly_def, show (4 - 1) * (4 - 2) / 2 = 3 by decide]
  rcases k with _ | _ | k'
  · have : IsEmpty ((staircaseGraph 4).Coloring (Fin 0)) :=
      ⟨fun C ↦ Fin.elim0 (C ⟨(0, 0), by simp⟩)⟩
    simp
  · have : IsEmpty ((staircaseGraph 4).Coloring (Fin 1)) := ⟨fun C ↦ by
      have hadj : (staircaseGraph 4).Adj ⟨(0, 0), by simp⟩ ⟨(0, 1), by simp⟩ := by
        rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inl rfl⟩
      exact C.valid hadj (Subsingleton.elim _ _)⟩
    simp
  · set K := k' + 2
    have hfib : (staircaseGraph 4).Coloring (Fin K) ≃
        Σ (x : Σ C : (fourCycleLadder 1).Coloring (Fin K),
            {p : Fin K × Fin K // p.1 ≠ C (0, 1) ∧ p.2 ≠ C (1, 1) ∧ p.1 ≠ p.2} ×
            {q : Fin K × Fin K // q.1 ≠ C (1, 1) ∧ q.2 ≠ C (1, 0) ∧ q.1 ≠ q.2}),
          {u : Fin K // u ≠ x.2.1.1.1} × {v : Fin K // v ≠ x.2.2.1.2} :=
      { toFun := fun C ↦
          let C₀ : (fourCycleLadder 1).Coloring (Fin K) :=
            SimpleGraph.Coloring.mk
              (fun p ↦ C ⟨((p.1 : ℕ), (p.2 : ℕ)), by
                have h1 := p.1.isLt; have h2 := p.2.isLt; rw [mem_staircase_iff]; omega⟩)
              fun {p₁ p₂} hp ↦ C.valid (by
                rw [fourCycleLadder_adj_iff] at hp
                rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
                rw [staircaseGraph_adj_split]
                fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
                  simp_all)
          let p : {p : Fin K × Fin K // p.1 ≠ C₀ (0, 1) ∧ p.2 ≠ C₀ (1, 1) ∧ p.1 ≠ p.2} :=
            ⟨(C ⟨(0, 2), by simp⟩, C ⟨(1, 2), by simp⟩),
              C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩),
              C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩),
              C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inl rfl⟩)⟩
          let q : {q : Fin K × Fin K // q.1 ≠ C₀ (1, 1) ∧ q.2 ≠ C₀ (1, 0) ∧ q.1 ≠ q.2} :=
            ⟨(C ⟨(2, 1), by simp⟩, C ⟨(2, 0), by simp⟩),
              C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩),
              C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩),
              C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩)⟩
          ⟨⟨C₀, p, q⟩,
            ⟨C ⟨(0, 3), by simp⟩,
              C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩)⟩,
            ⟨C ⟨(3, 0), by simp⟩,
              C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩)⟩⟩
        invFun := fun ⟨⟨C₀, p, q⟩, u, v⟩ ↦
          SimpleGraph.Coloring.mk
            (staircase4ColorMap C₀ p.1.1 p.1.2 q.1.1 q.1.2 u.1 v.1)
            (fun hc ↦ staircase4ColorMap_valid C₀ p.2 q.2 u.2 v.2 hc)
        left_inv := fun C ↦ DFunLike.ext _ _ fun ⟨⟨a, b⟩, hc⟩ ↦ by
          have := mem_staircase_iff.mp hc
          have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
          have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            first | omega | rfl
        right_inv := fun ⟨⟨C₀, ⟨⟨p1, p2⟩, hp1, hp2, hp12⟩, ⟨⟨q1, q2⟩, hq1, hq2, hq12⟩⟩,
            ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
          dsimp only
          have hsig1 : ∀ (D : (fourCycleLadder 1).Coloring (Fin K)) (hD : D = C₀)
              (p' : {r : Fin K × Fin K // r.1 ≠ D (0, 1) ∧ r.2 ≠ D (1, 1) ∧ r.1 ≠ r.2})
              (q' : {r : Fin K × Fin K // r.1 ≠ D (1, 1) ∧ r.2 ≠ D (1, 0) ∧ r.1 ≠ r.2})
              (hp : p'.1 = (p1, p2)) (hq : q'.1 = (q1, q2)),
              (⟨D, p', q'⟩ : Σ C : (fourCycleLadder 1).Coloring (Fin K),
                {p : Fin K × Fin K // p.1 ≠ C (0, 1) ∧ p.2 ≠ C (1, 1) ∧ p.1 ≠ p.2} ×
                {q : Fin K × Fin K // q.1 ≠ C (1, 1) ∧ q.2 ≠ C (1, 0) ∧ q.1 ≠ q.2}) =
                ⟨C₀, ⟨(p1, p2), hp1, hp2, hp12⟩, ⟨(q1, q2), hq1, hq2, hq12⟩⟩ := by
            rintro _ rfl ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩ hpe hqe; cases hpe; cases hqe; rfl
          have hmk : ∀ f : (fourCycleLadder 1).Coloring (Fin K),
              (∀ p, f p = C₀ p) → f = C₀ := fun f h ↦ DFunLike.ext f C₀ h
          have hsig2 : ∀ (x' : Σ C : (fourCycleLadder 1).Coloring (Fin K),
                {p : Fin K × Fin K // p.1 ≠ C (0, 1) ∧ p.2 ≠ C (1, 1) ∧ p.1 ≠ p.2} ×
                {q : Fin K × Fin K // q.1 ≠ C (1, 1) ∧ q.2 ≠ C (1, 0) ∧ q.1 ≠ q.2})
              (hx' : x' = ⟨C₀, ⟨(p1, p2), hp1, hp2, hp12⟩, ⟨(q1, q2), hq1, hq2, hq12⟩⟩)
              (y' : {u' : Fin K // u' ≠ x'.2.1.1.1} × {v' : Fin K // v' ≠ x'.2.2.1.2})
              (hy' : y'.1.1 = u ∧ y'.2.1 = v),
              (⟨x', y'⟩ : Σ x : _, {u : Fin K // u ≠ x.2.1.1.1} × {v : Fin K // v ≠ x.2.2.1.2}) =
                ⟨⟨C₀, ⟨(p1, p2), hp1, hp2, hp12⟩, ⟨(q1, q2), hq1, hq2, hq12⟩⟩,
                  ⟨u, hu⟩, ⟨v, hv⟩⟩ := by
            rintro _ rfl ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨rfl, rfl⟩; rfl
          refine hsig2 _ (hsig1 _ (hmk _ fun p ↦ ?_) _ _ rfl rfl) _ ⟨rfl, rfl⟩
          rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl }
    have hcard_base : ∀ C₀ : (fourCycleLadder 1).Coloring (Fin K),
        Fintype.card ({p : Fin K × Fin K // p.1 ≠ C₀ (0, 1) ∧ p.2 ≠ C₀ (1, 1) ∧ p.1 ≠ p.2} ×
          {q : Fin K × Fin K // q.1 ≠ C₀ (1, 1) ∧ q.2 ≠ C₀ (1, 0) ∧ q.1 ≠ q.2}) =
          ((K - 1) * (K - 2) + 1) ^ 2 := fun C₀ ↦ by
      rw [Fintype.card_prod,
        card_adj_pair_ne K (by omega) (C₀ (0, 1)) (C₀ (1, 1))
          (C₀.valid (by rw [fourCycleLadder_adj_iff]; decide)),
        card_adj_pair_ne K (by omega) (C₀ (1, 1)) (C₀ (1, 0))
          (C₀.valid (by rw [fourCycleLadder_adj_iff]; decide)), ← pow_two]
    have hcard : Fintype.card ((staircaseGraph 4).Coloring (Fin K)) =
        Fintype.card ((fourCycleLadder 1).Coloring (Fin K)) *
          ((K - 1) * (K - 2) + 1) ^ 2 * (K - 1) ^ 2 := by
      rw [Fintype.card_congr hfib, Fintype.card_sigma]
      simp_rw [Fintype.card_prod, card_ne_fin]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
      simp_rw [hcard_base, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [sq]; ring
    have h4 := SimpleGraph.eval_chromaticPolynomial_natCast (fourCycleLadder 1) K
    rw [chromaticPolynomial_fourCycleLadder, pow_one] at h4
    rw [hcard, Nat.cast_mul, Nat.cast_mul, ← h4]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_add, eval_ofNat]
    have hK1 : 1 ≤ K := by omega
    have hK2 : 2 ≤ K := by omega
    zify [hK1, hK2]; ring

private theorem card_grid33_colorings_three :
    Fintype.card ((Combinatorics.Grid.rectGridGraph 3 3).Coloring (Fin 3)) = 246 := by
  have heqv : (Combinatorics.Grid.rectGridGraph 3 3).Coloring (Fin 3) ≃
      Σ (c : Fin 3) (N S W E : {x : Fin 3 // x ≠ c}),
        {x : Fin 3 // x ≠ N.1 ∧ x ≠ W.1} × {x : Fin 3 // x ≠ N.1 ∧ x ≠ E.1} ×
        {x : Fin 3 // x ≠ S.1 ∧ x ≠ W.1} × {x : Fin 3 // x ≠ S.1 ∧ x ≠ E.1} :=
    { toFun := fun C ↦
        ⟨C (1, 1),
          ⟨C (1, 2), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (1, 0), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (0, 1), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (2, 1), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (0, 2), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide),
            C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (2, 2), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide),
            C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (0, 0), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide),
            C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩,
          ⟨C (2, 0), C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide),
            C.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)⟩⟩
      invFun := fun ⟨c, N, S, W, E, nw, ne, sw, se⟩ ↦
        SimpleGraph.Coloring.mk
          (fun p ↦ match (p.1 : ℕ), (p.2 : ℕ) with
            | 1, 1 => c | 1, 2 => N.1 | 1, 0 => S.1 | 0, 1 => W.1 | 2, 1 => E.1
            | 0, 2 => nw.1 | 2, 2 => ne.1 | 0, 0 => sw.1 | 2, 0 => se.1 | _, _ => c)
          fun {p₁ p₂} hp ↦ by
            rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hp
            rcases p₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩; rcases p₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
            rcases hp with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
              replace h1 := congrArg Fin.val h1 <;> dsimp only at h1 h2
            · have h1a : a₂ = a₁ := by omega
              have h1b : b₂ = b₁ + 1 := by omega
              subst a₂ b₂
              have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
              have hb : b₁ = 0 ∨ b₁ = 1 := by omega
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
                first
                | exact sw.2.2 | exact nw.2.2.symm | exact S.2 | exact N.2.symm
                | exact se.2.2 | exact ne.2.2.symm
            · have h2a : a₂ = a₁ := by omega
              have h2b : b₁ = b₂ + 1 := by omega
              subst a₂ b₁
              have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
              have hb : b₂ = 0 ∨ b₂ = 1 := by omega
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
                first
                | exact sw.2.2.symm | exact nw.2.2 | exact S.2.symm | exact N.2
                | exact se.2.2.symm | exact ne.2.2
            · have h3b : b₂ = b₁ := by omega
              have h3a : a₂ = a₁ + 1 := by omega
              subst b₂ a₂
              have ha : a₁ = 0 ∨ a₁ = 1 := by omega
              have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact sw.2.1 | exact W.2 | exact nw.2.1
                | exact se.2.1.symm | exact E.2.symm | exact ne.2.1.symm
            · have h4b : b₂ = b₁ := by omega
              have h4a : a₁ = a₂ + 1 := by omega
              subst b₂ a₁
              have ha : a₂ = 0 ∨ a₂ = 1 := by omega
              have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 := by omega
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact sw.2.1.symm | exact W.2.symm | exact nw.2.1.symm
                | exact se.2.1 | exact E.2 | exact ne.2.1
      left_inv := fun C ↦ DFunLike.ext _ _ fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr heqv]; simp_rw [Fintype.card_sigma, Fintype.card_prod]; decide

private theorem card_staircase5_colorings_three :
    Fintype.card ((staircaseGraph 5).Coloring (Fin 3)) = 8856 := by
  let G₃₃ := Combinatorics.Grid.rectGridGraph 3 3
  have hfib : (staircaseGraph 5).Coloring (Fin 3) ≃
      Σ (x : Σ C₀ : G₃₃.Coloring (Fin 3),
          {p : Fin 3 × Fin 3 // p.1 ≠ C₀ (0, 2) ∧ p.2 ≠ C₀ (1, 2) ∧ p.1 ≠ p.2} ×
          {q : Fin 3 × Fin 3 // q.1 ≠ C₀ (2, 1) ∧ q.2 ≠ C₀ (2, 0) ∧ q.1 ≠ q.2}),
        {u : Fin 3 // u ≠ x.2.1.1.1} × {v : Fin 3 // v ≠ x.2.2.1.2} :=
    { toFun := fun C ↦
        let C₀ : G₃₃.Coloring (Fin 3) :=
          SimpleGraph.Coloring.mk
            (fun p ↦ C ⟨((p.1 : ℕ), (p.2 : ℕ)), by
              have h1 := p.1.isLt; have h2 := p.2.isLt; rw [mem_staircase_iff]; omega⟩)
            fun {p₁ p₂} hp ↦ C.valid (by
              rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hp
              rcases p₁ with ⟨i₁, j₁⟩
              rcases p₂ with ⟨i₂, j₂⟩
              rw [staircaseGraph_adj_split]
              fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
                simp_all)
        let p : {p : Fin 3 × Fin 3 // p.1 ≠ C₀ (0, 2) ∧ p.2 ≠ C₀ (1, 2) ∧ p.1 ≠ p.2} :=
          ⟨(C ⟨(0, 3), by simp⟩, C ⟨(1, 3), by simp⟩),
            C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩),
            C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩),
            C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inl rfl⟩)⟩
        let q : {q : Fin 3 × Fin 3 // q.1 ≠ C₀ (2, 1) ∧ q.2 ≠ C₀ (2, 0) ∧ q.1 ≠ q.2} :=
          ⟨(C ⟨(3, 1), by simp⟩, C ⟨(3, 0), by simp⟩),
            C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩),
            C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩),
            C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩)⟩
        ⟨⟨C₀, p, q⟩,
          ⟨C ⟨(0, 4), by simp⟩,
            C.valid (by rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inr rfl⟩)⟩,
          ⟨C ⟨(4, 0), by simp⟩,
            C.valid (by rw [staircaseGraph_adj_split]; exact .inr ⟨rfl, .inr rfl⟩)⟩⟩
      invFun := fun ⟨⟨C₀, p, q⟩, u, v⟩ ↦
        SimpleGraph.Coloring.mk
          (fun c ↦
            match c.1 with
            | (0, 4) => u.1
            | (4, 0) => v.1
            | (0, 3) => p.1.1
            | (1, 3) => p.1.2
            | (3, 1) => q.1.1
            | (3, 0) => q.1.2
            | (a, b) => C₀ (Fin.ofNat 3 a, Fin.ofNat 3 b))
          fun {c₁ c₂} hc ↦ by
            have hc₁ := mem_staircase_iff.mp c₁.2
            have hc₂ := mem_staircase_iff.mp c₂.2
            rw [staircaseGraph_adj_split] at hc
            rcases c₁ with ⟨⟨a₁, b₁⟩, _⟩
            rcases c₂ with ⟨⟨a₂, b₂⟩, _⟩
            dsimp only at hc hc₁ hc₂ ⊢
            rcases hc with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> rcases h with rfl | rfl
            · have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
              have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 := by omega
              rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
                first
                | omega
                | exact u.2.symm | exact p.2.1.symm | exact p.2.2.1.symm | exact q.2.2.2.symm
                | exact C₀.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp)
            · have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
              have hb : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2 ∨ b₂ = 3 := by omega
              rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
                first
                | omega
                | exact u.2 | exact p.2.1 | exact p.2.2.1 | exact q.2.2.2
                | exact C₀.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp)
            · have ha : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
              have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 := by omega
              rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
                first
                | omega
                | exact v.2.symm | exact q.2.1.symm | exact q.2.2.1.symm | exact p.2.2.2
                | exact C₀.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp)
            · have ha : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 ∨ a₂ = 3 := by omega
              have hb : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 := by omega
              rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
                first
                | omega
                | exact v.2 | exact q.2.1 | exact q.2.2.1 | exact p.2.2.2.symm
                | exact C₀.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; simp)
      left_inv := fun C ↦ DFunLike.ext _ _ fun ⟨⟨a, b⟩, hc⟩ ↦ by
        have := mem_staircase_iff.mp hc
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> first | omega | rfl
      right_inv := fun ⟨⟨C₀, ⟨⟨p1, p2⟩, hp1, hp2, hp12⟩, ⟨⟨q1, q2⟩, hq1, hq2, hq12⟩⟩,
          ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
        dsimp only
        have hsig1 : ∀ (D : G₃₃.Coloring (Fin 3)) (hD : D = C₀)
            (p' : {r : Fin 3 × Fin 3 // r.1 ≠ D (0, 2) ∧ r.2 ≠ D (1, 2) ∧ r.1 ≠ r.2})
            (q' : {r : Fin 3 × Fin 3 // r.1 ≠ D (2, 1) ∧ r.2 ≠ D (2, 0) ∧ r.1 ≠ r.2})
            (hp : p'.1 = (p1, p2)) (hq : q'.1 = (q1, q2)),
            (⟨D, p', q'⟩ : Σ C : G₃₃.Coloring (Fin 3),
              {p : Fin 3 × Fin 3 // p.1 ≠ C (0, 2) ∧ p.2 ≠ C (1, 2) ∧ p.1 ≠ p.2} ×
              {q : Fin 3 × Fin 3 // q.1 ≠ C (2, 1) ∧ q.2 ≠ C (2, 0) ∧ q.1 ≠ q.2}) =
              ⟨C₀, ⟨(p1, p2), hp1, hp2, hp12⟩, ⟨(q1, q2), hq1, hq2, hq12⟩⟩ := by
          rintro _ rfl ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩ hpe hqe
          cases hpe; cases hqe; rfl
        have hmk : ∀ f : G₃₃.Coloring (Fin 3),
            (∀ p, f p = C₀ p) → f = C₀ := fun f h ↦ DFunLike.ext f C₀ h
        have hsig2 : ∀ (x' : Σ C : G₃₃.Coloring (Fin 3),
              {p : Fin 3 × Fin 3 // p.1 ≠ C (0, 2) ∧ p.2 ≠ C (1, 2) ∧ p.1 ≠ p.2} ×
              {q : Fin 3 × Fin 3 // q.1 ≠ C (2, 1) ∧ q.2 ≠ C (2, 0) ∧ q.1 ≠ q.2})
            (hx' : x' = ⟨C₀, ⟨(p1, p2), hp1, hp2, hp12⟩, ⟨(q1, q2), hq1, hq2, hq12⟩⟩)
            (y' : {u' : Fin 3 // u' ≠ x'.2.1.1.1} × {v' : Fin 3 // v' ≠ x'.2.2.1.2})
            (hy' : y'.1.1 = u ∧ y'.2.1 = v),
            (⟨x', y'⟩ : Σ x : _, {u : Fin 3 // u ≠ x.2.1.1.1} × {v : Fin 3 // v ≠ x.2.2.1.2}) =
              ⟨⟨C₀, ⟨(p1, p2), hp1, hp2, hp12⟩, ⟨(q1, q2), hq1, hq2, hq12⟩⟩,
                ⟨u, hu⟩, ⟨v, hv⟩⟩ := by
          rintro _ rfl ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨rfl, rfl⟩; rfl
        refine hsig2 _ (hsig1 _ (hmk _ fun p ↦ ?_) _ _ rfl rfl) _ ⟨rfl, rfl⟩
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> rfl }
  have hcard_base : ∀ C₀ : G₃₃.Coloring (Fin 3),
      Fintype.card ({p : Fin 3 × Fin 3 // p.1 ≠ C₀ (0, 2) ∧ p.2 ≠ C₀ (1, 2) ∧ p.1 ≠ p.2} ×
        {q : Fin 3 × Fin 3 // q.1 ≠ C₀ (2, 1) ∧ q.2 ≠ C₀ (2, 0) ∧ q.1 ≠ q.2}) = 9 := fun C₀ ↦ by
    rw [Fintype.card_prod,
      card_adj_pair_ne 3 (by decide) (C₀ (0, 2)) (C₀ (1, 2))
        (C₀.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide)),
      card_adj_pair_ne 3 (by decide) (C₀ (2, 1)) (C₀ (2, 0))
        (C₀.valid (by rw [Combinatorics.Grid.rectGridGraph_adj_iff]; decide))]
  rw [Fintype.card_congr hfib, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_ne_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
  simp_rw [hcard_base, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card (G₃₃.Coloring (Fin 3)) = 246 from card_grid33_colorings_three]
  norm_num

/-- Evaluation of the chromatic polynomial of `staircaseGraph 5` at `3` equals `8856`, whereas
`printedStaircaseChromaticPoly 5` evaluates at `3` to `17496`. -/
theorem eval_three_chromaticPolynomial_staircaseGraph_five :
    (staircaseGraph 5).chromaticPolynomial.eval (3 : ℤ) = 8856 ∧
      (printedStaircaseChromaticPoly 5).eval (3 : ℤ) = 17496 := by
  refine ⟨?_, ?_⟩
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      SimpleGraph.eval_chromaticPolynomial_natCast (staircaseGraph 5) 3,
      card_staircase5_colorings_three]
    norm_num
  · rw [printedStaircaseChromaticPoly_def, show (5 - 1) * (5 - 2) / 2 = 6 by decide]
    norm_num

private theorem natDegree_printedStaircaseChromaticPoly (ℓ : ℕ) :
    (printedStaircaseChromaticPoly ℓ).natDegree = 4 + 2 * ((ℓ - 1) * (ℓ - 2) / 2) := by
  have hm1 : ((X - 1 : Polynomial ℤ)).Monic := monic_X_sub_C 1
  have hm2 : ((X ^ 2 - 3 * X + 3 : Polynomial ℤ)).Monic := by
    rw [show (X ^ 2 - 3 * X + 3 : Polynomial ℤ) = X ^ 2 + (-3 * X + 3) by ring]
    refine (monic_X_pow 2).add_of_left ?_
    have hdeg : (-3 * X + 3 : Polynomial ℤ).degree ≤ (1 : WithBot ℕ) := by
      refine (degree_add_le _ _).trans (max_le ?_ ?_)
      · rw [show (-3 * X : Polynomial ℤ) = C (-3) * X by simp]
        exact degree_C_mul_X_le (-3 : ℤ)
      · exact degree_C_le.trans (by decide)
    refine lt_of_le_of_lt hdeg ?_
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hnd1 : ((X - 1 : Polynomial ℤ)).natDegree = 1 := natDegree_X_sub_C 1
  have hnd2 : ((X ^ 2 - 3 * X + 3 : Polynomial ℤ)).natDegree = 2 := by
    have hlt : (-3 * X + 3 : Polynomial ℤ).natDegree < (X ^ 2 : Polynomial ℤ).natDegree := by
      rw [natDegree_X_pow]
      have hnd_lin : (-3 * X + 3 : Polynomial ℤ).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · simp
      omega
    rw [show (X ^ 2 - 3 * X + 3 : Polynomial ℤ) = X ^ 2 + (-3 * X + 3) by ring,
      natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  rw [printedStaircaseChromaticPoly_def,
    (monic_X.mul (hm1.pow 3)).natDegree_mul' (hm2.pow _).ne_zero,
    monic_X.natDegree_mul' (hm1.pow 3).ne_zero, natDegree_X, hm1.natDegree_pow,
    hm2.natDegree_pow, hnd1, hnd2]
  ring

/-- For every `ℓ ≥ 5`, the chromatic polynomial of `staircaseGraph ℓ` differs from
`printedStaircaseChromaticPoly ℓ` due to a strict degree gap. -/
theorem chromaticPolynomial_staircaseGraph_ne_printed {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    (staircaseGraph ℓ).chromaticPolynomial ≠ printedStaircaseChromaticPoly ℓ := by
  intro heq
  have hdeg := congrArg Polynomial.natDegree heq
  rw [SimpleGraph.natDegree_chromaticPolynomial, card_cells_youngDiagram,
    YoungDiagram.card_staircase, natDegree_printedStaircaseChromaticPoly] at hdeg
  have htwo_tr := two_mul_triangularNumber ℓ
  have heven : 2 ∣ (ℓ - 1) * (ℓ - 2) := by
    refine ⟨triangularNumber (ℓ - 2), ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ ℓ by omega)
    rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega, mul_comm,
      two_mul_triangularNumber]
  have hdiv : 2 * ((ℓ - 1) * (ℓ - 2) / 2) = (ℓ - 1) * (ℓ - 2) := Nat.mul_div_cancel' heven
  rw [← triangularNumber_def, hdiv] at hdeg
  have hbound : 2 * triangularNumber ℓ < 2 * (4 + (ℓ - 1) * (ℓ - 2)) := by
    rw [htwo_tr]
    have hge1 : 1 ≤ ℓ := by omega
    have hge2 : 2 ≤ ℓ := by omega
    zify [hge1, hge2]
    nlinarith
  omega

/-- For `3 ≤ ℓ`, the chromatic polynomial of `staircaseGraph ℓ` equals
`printedStaircaseChromaticPoly ℓ` if and only if `ℓ = 3 ∨ ℓ = 4`. -/
theorem chromaticPolynomial_staircaseGraph_eq_printed_iff {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (staircaseGraph ℓ).chromaticPolynomial = printedStaircaseChromaticPoly ℓ ↔
      ℓ = 3 ∨ ℓ = 4 := by
  constructor
  · intro heq
    by_contra! hne
    exact chromaticPolynomial_staircaseGraph_ne_printed (by omega) heq
  · rintro (rfl | rfl)
    · exact chromaticPolynomial_staircaseGraph_three
    · exact chromaticPolynomial_staircaseGraph_four

/-- For every `ℓ ≥ 2`, `(staircaseGraph ℓ).chromaticNumber = 2`. -/
theorem chromaticNumber_staircaseGraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (staircaseGraph ℓ).chromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 from rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨⟨SimpleGraph.Coloring.mk
      (fun c ↦ ⟨(c.1.1 + c.1.2) % 2, Nat.mod_lt _ (by omega)⟩) fun {c₁ c₂} hc ↦ ?_⟩, ?_⟩
  · rw [staircaseGraph_adj_split] at hc
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    rcases hc with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  · rintro ⟨C⟩
    have h00 : (0, 0) ∈ YoungDiagram.staircase ℓ := mem_staircase_iff.mpr (by omega)
    have h01 : (0, 1) ∈ YoungDiagram.staircase ℓ := mem_staircase_iff.mpr (by omega)
    have hadj : (staircaseGraph ℓ).Adj ⟨(0, 0), h00⟩ ⟨(0, 1), h01⟩ := by
      rw [staircaseGraph_adj_split]; exact .inl ⟨rfl, .inl rfl⟩
    exact C.valid hadj (Subsingleton.elim _ _)

/-! ### 3. Parity-Pair Matrix Correspondence (Theorem 3.7 & Example 3.9) -/

/-- The `2 × 2` integer matrix associated with parameter `k : ℕ` (`k = colorBalance p₁.parts.card`
for a parity pair `(p₁, p₂)`): columns `[k^2, k^2 - k]^T` (`p₁`) and `[k^2 + k, k^2]^T` (`p₂`). -/
def parityPairMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(k : ℤ) ^ 2, (k : ℤ) ^ 2 + k], ![(k : ℤ) ^ 2 - k, (k : ℤ) ^ 2]]

/-- Definitional formula for `parityPairMatrix`. -/
theorem parityPairMatrix_def (k : ℕ) :
    parityPairMatrix k =
      Matrix.of ![![(k : ℤ) ^ 2, (k : ℤ) ^ 2 + k], ![(k : ℤ) ^ 2 - k, (k : ℤ) ^ 2]] :=
  rfl

/-- Entries of `parityPairMatrix k` match `μCard` and `κCard` of the odd (`2k - 1`) and even
(`2k`) staircase components of the parity pair. -/
theorem parityPairMatrix_entries_eq_mu_kappa {k : ℕ} (hk : 1 ≤ k) :
    parityPairMatrix k 0 0 = (μCard (2 * k - 1) : ℤ) ∧
      parityPairMatrix k 1 0 = (κCard (2 * k - 1) : ℤ) ∧
      parityPairMatrix k 0 1 = (μCard (2 * k) : ℤ) ∧
      parityPairMatrix k 1 1 = (κCard (2 * k) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * (m + 1) by rfl,
    μCard_two_mul_add_one, κCard_two_mul_add_one, μCard_two_mul, κCard_two_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [parityPairMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast
      ring

/-- Column sums of `parityPairMatrix k` count the vertices of the two graphs in the parity pair
`(staircasePartition (2k - 1), staircasePartition (2k))`. -/
theorem parityPairMatrix_col_sums {k : ℕ} (hk : 1 ≤ k) :
    parityPairMatrix k 0 0 + parityPairMatrix k 1 0 = (triangularNumber (2 * k - 1) : ℤ) ∧
      parityPairMatrix k 0 1 + parityPairMatrix k 1 1 = (triangularNumber (2 * k) : ℤ) := by
  have h := parityPairMatrix_entries_eq_mu_kappa hk
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, ← Nat.cast_add, ← Nat.cast_add,
    μCard_add_κCard, μCard_add_κCard]
  exact ⟨rfl, rfl⟩

/-- Explicit quadratic column-sum formulas `2 * k ^ 2 - k` and `2 * k ^ 2 + k` of
`parityPairMatrix k`, matching `triangularNumber (2 * k - 1)` and `triangularNumber (2 * k)`. -/
theorem parityPairMatrix_col_sums_eq_quad {k : ℕ} (hk : 1 ≤ k) :
    parityPairMatrix k 0 0 + parityPairMatrix k 1 0 = 2 * (k : ℤ) ^ 2 - k ∧
      parityPairMatrix k 0 1 + parityPairMatrix k 1 1 = 2 * (k : ℤ) ^ 2 + k ∧
      (triangularNumber (2 * k - 1) : ℤ) = 2 * (k : ℤ) ^ 2 - k ∧
      (triangularNumber (2 * k) : ℤ) = 2 * (k : ℤ) ^ 2 + k := by
  have hcol := parityPairMatrix_col_sums hk
  have h0 : parityPairMatrix k 0 0 + parityPairMatrix k 1 0 = 2 * (k : ℤ) ^ 2 - k := by
    simp only [parityPairMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : parityPairMatrix k 0 1 + parityPairMatrix k 1 1 = 2 * (k : ℤ) ^ 2 + k := by
    simp only [parityPairMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact ⟨h0, h1, hcol.1.symm.trans h0, hcol.2.symm.trans h1⟩

/-- The determinant of `parityPairMatrix k` is `k ^ 2`. -/
@[simp]
theorem det_parityPairMatrix (k : ℕ) : (parityPairMatrix k).det = (k : ℤ) ^ 2 := by
  rw [parityPairMatrix_def, Matrix.det_fin_two_of]
  ring

/-- For every characteristic-zero field `K` and `1 ≤ k`, `(parityPairMatrix k).map Int.cast`
embeds into `GL (Fin 2) K` with determinant `(k : K) ^ 2`. -/
noncomputable def parityPairMatrixGL (K : Type*) [Field K] [CharZero K] {k : ℕ}
    (hk : 1 ≤ k) : GL (Fin 2) K where
  val := (parityPairMatrix k).map Int.cast
  inv := (k : K)⁻¹ ^ 2 •
    Matrix.of ![![(k : K) ^ 2, -((k : K) ^ 2 + k)], ![-((k : K) ^ 2 - k), (k : K) ^ 2]]
  val_inv := by
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, parityPairMatrix_def] <;>
      field_simp <;> ring
  inv_val := by
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, parityPairMatrix_def] <;>
      field_simp <;> ring

/-- Underlying `2 × 2` matrix of `parityPairMatrixGL K hk`. -/
@[simp]
theorem coe_parityPairMatrixGL (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    ((parityPairMatrixGL K hk : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (parityPairMatrix k).map Int.cast :=
  rfl

/-- Determinant of `parityPairMatrixGL K hk` in `Kˣ` equals `(k : K) ^ 2`. -/
@[simp]
theorem det_parityPairMatrixGL (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    Matrix.GeneralLinearGroup.det (parityPairMatrixGL K hk) =
      Units.mk0 ((k : K) ^ 2) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) := by
  ext
  change ((parityPairMatrix k).map (Int.cast : ℤ → K)).det = (k : K) ^ 2
  rw [Matrix.det_fin_two]
  simp [parityPairMatrix_def]
  ring

/-- Specialization of `parityPairMatrixGL` to the complex general linear group `GL (Fin 2) ℂ`. -/
noncomputable abbrev parityPairMatrixGLComplex {k : ℕ} (hk : 1 ≤ k) : GL (Fin 2) ℂ :=
  parityPairMatrixGL ℂ hk

/-- The first partition of any parity pair `(p₁, p₂)` has at least one part. -/
theorem IsParityPair.one_le_card_parts {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} (hpar : IsParityPair p₁ p₂) : 1 ≤ p₁.parts.card := by
  by_contra hlt
  have hzero : p₁.parts.card = 0 := by omega
  obtain ⟨hp₁, hp₂, hcard⟩ := isConsecutiveStaircase_iff_card_parts.mp hpar.1
  have hn₁ : n₁ = triangularNumber 0 := hzero ▸ hp₁.eq_staircase_of_card_parts.2.2
  have hn₂ : n₂ = triangularNumber 1 := by
    have h2 := hp₂.eq_staircase_of_card_parts.2.2
    rwa [hcard, hzero] at h2
  have hmod := hpar.2
  rw [hn₁, hn₂] at hmod
  revert hmod
  decide

/-- Equivalence between `IsParityPair p₁ p₂` and `IsConsecutiveStaircase p₁ p₂` with
`Odd p₁.parts.card`. -/
theorem isParityPair_iff_isConsecutiveStaircase_and_odd {n₁ n₂ : ℕ} {p₁ : n₁.Partition}
    {p₂ : n₂.Partition} :
    IsParityPair p₁ p₂ ↔ IsConsecutiveStaircase p₁ p₂ ∧ Odd p₁.parts.card := by
  constructor
  · intro hpar
    have hodd : InOddPosition p₁ ∧ InEvenPosition p₂ :=
      ((isConsecutiveStaircase_tfae hpar.1).out 1 2).mp hpar
    exact ⟨hpar.1, hodd.1.2⟩
  · rintro ⟨hcons, hodd⟩
    obtain ⟨hp₁, hp₂, hlen⟩ := isConsecutiveStaircase_iff_card_parts.mp hcons
    have hiff : IsParityPair p₁ p₂ ↔ InOddPosition p₁ ∧ InEvenPosition p₂ :=
      (isConsecutiveStaircase_tfae hcons).out 1 2
    exact hiff.mpr ⟨⟨hp₁, hodd⟩, ⟨hp₂, hlen ▸ hodd.add_odd odd_one⟩⟩

/-- Negative witness: `(staircasePartition 3, staircasePartition 5)` (`6` and `15` vertices) is not
a parity pair (neither consecutive nor equal parity), complementing `(p₄, p₅)`. -/
theorem not_isParityPair_staircasePartition_three_five :
    ¬ IsParityPair (staircasePartition 3) (staircasePartition 5) := by
  rw [isParityPair_iff]
  rintro ⟨_, hmod⟩
  revert hmod
  decide

/-- Counterexample on unconstrained pairs of staircase partitions `(p₁, p₂)` with
`Odd p₁.parts.card`: `(staircasePartition 3, staircasePartition 4)` and
`(staircasePartition 3, staircasePartition 5)` are distinct pairs that share the same ceiling
parameter `k = ⌈(3 : ℚ) / 2⌉₊ = 2` (so the assignment `(p₁, p₂) ↦ parityPairMatrixGL ℂ _` is not
injective without the consecutiveness / parity-pair relation), and for the second pair the second
column sum `2 * k ^ 2 + k = 10` does not equal the vertex count `15` of `staircasePartition 5`. -/
theorem unconstrained_oddFirst_staircase_counterexample :
    let p₃ := staircasePartition 3
    let p₄ := staircasePartition 4
    let p₅ := staircasePartition 5
    let k := ⌈(p₃.parts.card : ℚ) / 2⌉₊
    IsStaircase p₃ ∧ IsStaircase p₄ ∧ IsStaircase p₅ ∧ Odd p₃.parts.card ∧
      ((⟨triangularNumber 3, p₃⟩, ⟨triangularNumber 4, p₄⟩) :
        (Σ n₁ : ℕ, Nat.Partition n₁) × (Σ n₂ : ℕ, Nat.Partition n₂)) ≠
        (⟨triangularNumber 3, p₃⟩, ⟨triangularNumber 5, p₅⟩) ∧
      k = 2 ∧
      parityPairMatrix k 0 1 + parityPairMatrix k 1 1 = 10 ∧
      (Fintype.card (YoungDiagram.ofPartition p₅) : ℤ) = 15 ∧
      parityPairMatrix k 0 1 + parityPairMatrix k 1 1 ≠
        (Fintype.card (YoungDiagram.ofPartition p₅) : ℤ) := by
  dsimp only
  have hk : ⌈((staircasePartition 3).parts.card : ℚ) / 2⌉₊ = 2 := by
    rw [← colorBalance_eq_natCeil_half, card_parts_staircasePartition, colorBalance_eq_div]
  refine ⟨isStaircase_staircasePartition (by omega), isStaircase_staircasePartition (by omega),
    isStaircase_staircasePartition (by omega), ?_, ?_, hk, ?_, ?_, ?_⟩
  · rw [card_parts_staircasePartition]; exact ⟨1, rfl⟩
  · intro heq
    have h2 := congrArg (fun x : (Σ n₁ : ℕ, Nat.Partition n₁) × (Σ n₂ : ℕ, Nat.Partition n₂) ↦
      x.2.1) heq
    dsimp only at h2; revert h2; decide
  · rw [hk, parityPairMatrix_def]; decide
  · rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition]; decide
  · rw [hk, parityPairMatrix_def, card_cells_youngDiagram, YoungDiagram.card_ofPartition]; decide

private theorem eq_staircasePartition_of_isStaircase {n r : ℕ} (p : n.Partition)
    (hp : IsStaircase p) (hcard : p.parts.card = r) (hn : n = triangularNumber r) :
    (⟨n, p⟩ : Σ m : ℕ, Nat.Partition m) = ⟨triangularNumber r, staircasePartition r⟩ := by
  subst hn; congr 1
  have hyd : YoungDiagram.ofPartition p = YoungDiagram.ofPartition (staircasePartition r) := by
    rw [hp.eq_staircase_of_card_parts.2.1, hcard, ofPartition_staircasePartition]
  exact YoungDiagram.ofPartition_injective hyd

private theorem eq_of_parityPairMatrix_map_eq (K : Type*) [CommRing K] [CharZero K] {j k : ℕ}
    (h : (parityPairMatrix j).map (Int.cast : ℤ → K) = (parityPairMatrix k).map Int.cast) :
    j = k := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K ↦ A 0 0) h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) K ↦ A 0 1) h
  dsimp only [Matrix.map_apply, parityPairMatrix_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  push_cast at h00 h01
  have hsub : (j : K) = (k : K) := by
    calc (j : K) = ((j : K) ^ 2 + j) - (j : K) ^ 2 := by ring
      _ = ((k : K) ^ 2 + k) - (k : K) ^ 2 := by rw [h01, h00]
      _ = (k : K) := by ring
  exact Nat.cast_injective hsub

/-- Canonical bijection over any characteristic-zero field `K` between the set of staircase parity
pairs `(p₁, p₂)` and the set of `2 × 2` invertible matrices in `GL (Fin 2) K` of the form
`Matrix.of ![![k^2, k^2 + k], ![k^2 - k, k^2]]` (`1 ≤ k`), sending `(p₁, p₂)` to
`k = colorBalance p₁.parts.card = ⌈(p₁.parts.card : ℚ) / 2⌉₊`. -/
noncomputable def parityPair_matrix_bijection (K : Type*) [Field K] [CharZero K] :
    {P : (Σ n₁ : ℕ, Nat.Partition n₁) × (Σ n₂ : ℕ, Nat.Partition n₂) //
        IsParityPair P.1.2 P.2.2} ≃
      {M : GL (Fin 2) K //
        ∃ k : ℕ, 1 ≤ k ∧
          (M : Matrix (Fin 2) (Fin 2) K) = (parityPairMatrix k).map Int.cast} where
  toFun P :=
    ⟨parityPairMatrixGL K (k := colorBalance P.1.1.2.parts.card)
        (colorBalance_pos P.2.one_le_card_parts),
      colorBalance P.1.1.2.parts.card,
      colorBalance_pos P.2.one_le_card_parts,
      coe_parityPairMatrixGL K _⟩
  invFun M :=
    let k := Classical.choose M.2
    let hk : 1 ≤ k := (Classical.choose_spec M.2).1
    ⟨(⟨triangularNumber (2 * k - 1), staircasePartition (2 * k - 1)⟩,
        ⟨triangularNumber (2 * k), staircasePartition (2 * k)⟩),
      by
        rw [isParityPair_iff, isConsecutiveStaircase_iff_card_parts]
        refine ⟨⟨isStaircase_staircasePartition (by omega),
            isStaircase_staircasePartition (by omega), ?_⟩, ?_⟩
        · simp only [card_parts_staircasePartition]; omega
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have h1 := two_mul_triangularNumber (2 * m + 1)
          have h2 := two_mul_triangularNumber (2 * m + 2)
          have hsum : triangularNumber (2 * m + 1) + triangularNumber (2 * m + 2) =
              2 * (2 * (m + 1) ^ 2) := by
            have hlin : 2 * (triangularNumber (2 * m + 1) + triangularNumber (2 * m + 2)) =
                2 * (2 * (2 * (m + 1) ^ 2)) := by rw [mul_add, h1, h2]; ring
            omega
          have hrw1 : 2 * k - 1 = 2 * m + 1 := by omega
          have hrw2 : 2 * k = 2 * m + 2 := by omega
          dsimp only; rw [hrw1, hrw2]; omega⟩
  left_inv := by
    rintro ⟨⟨⟨n₁, p₁⟩, ⟨n₂, p₂⟩⟩, hpar⟩
    dsimp only at hpar; ext1; dsimp only
    set k := colorBalance p₁.parts.card
    have hk_def : k = colorBalance p₁.parts.card := rfl
    have hk_ge : 1 ≤ k := colorBalance_pos hpar.one_le_card_parts
    have hM : ∃ j : ℕ, 1 ≤ j ∧
        ((parityPairMatrixGL K (k := k) hk_ge : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
          (parityPairMatrix j).map Int.cast :=
      ⟨k, hk_ge, coe_parityPairMatrixGL K hk_ge⟩
    let j := Classical.choose hM
    have hj_spec := Classical.choose_spec hM
    have hj_eq : j = k :=
      eq_of_parityPairMatrix_map_eq K (hj_spec.2.symm.trans (coe_parityPairMatrixGL K hk_ge))
    obtain ⟨hp₁, hp₂, hcard⟩ := isConsecutiveStaircase_iff_card_parts.mp hpar.1
    have hodd : InOddPosition p₁ ∧ InEvenPosition p₂ :=
      ((isConsecutiveStaircase_tfae hpar.1).out 1 2).mp hpar
    obtain ⟨m, hm⟩ := hodd.1.2
    have hcb : colorBalance p₁.parts.card = m + 1 := by rw [colorBalance_eq_div, hm]; omega
    have hk_eq : k = m + 1 := hk_def.trans hcb
    have hr₁ : p₁.parts.card = 2 * j - 1 := by rw [hj_eq, hk_eq, hm]; omega
    have hr₂ : p₂.parts.card = 2 * j := by rw [hcard, hr₁]; have := hj_spec.1; omega
    exact Prod.ext
      (eq_staircasePartition_of_isStaircase p₁ hp₁ hr₁
        (hr₁ ▸ hp₁.eq_staircase_of_card_parts.2.2)).symm
      (eq_staircasePartition_of_isStaircase p₂ hp₂ hr₂
        (hr₂ ▸ hp₂.eq_staircase_of_card_parts.2.2)).symm
  right_inv := by
    rintro ⟨M, k, hk, hM⟩
    apply Subtype.ext; apply Units.ext; dsimp only
    let j := Classical.choose (⟨k, hk, hM⟩ : ∃ j : ℕ, 1 ≤ j ∧
      (M : Matrix (Fin 2) (Fin 2) K) = (parityPairMatrix j).map Int.cast)
    have hj_spec := Classical.choose_spec (⟨k, hk, hM⟩ : ∃ j : ℕ, 1 ≤ j ∧
      (M : Matrix (Fin 2) (Fin 2) K) = (parityPairMatrix j).map Int.cast)
    have hj_eq : j = k := eq_of_parityPairMatrix_map_eq K (hj_spec.2.symm.trans hM)
    have hcb : colorBalance (staircasePartition (2 * j - 1)).parts.card = k := by
      rw [card_parts_staircasePartition, colorBalance_eq_div, hj_eq]; omega
    rw [coe_parityPairMatrixGL, hcb, ← hM]

/-- Complex general linear group bijection between the set of staircase parity pairs `(p₁, p₂)` and
the subcollection of `GL (Fin 2) ℂ` consisting of `Matrix.of ![![k^2, k^2 + k], ![k^2 - k, k^2]]`
indexed by `k = ⌈(p₁.parts.card : ℚ) / 2⌉₊` over odd-position staircase partitions `p₁`. -/
noncomputable def parityPair_matrix_bijection_complex :
    {P : (Σ n₁ : ℕ, Nat.Partition n₁) × (Σ n₂ : ℕ, Nat.Partition n₂) //
        IsParityPair P.1.2 P.2.2} ≃
      {M : GL (Fin 2) ℂ //
        ∃ (n₁ : ℕ) (p₁ : n₁.Partition), InOddPosition p₁ ∧
          (M : Matrix (Fin 2) (Fin 2) ℂ) =
            (parityPairMatrix ⌈(p₁.parts.card : ℚ) / 2⌉₊).map Int.cast} :=
  (parityPair_matrix_bijection ℂ).trans <|
    Equiv.subtypeEquivRight fun M ↦ by
      constructor
      · rintro ⟨k, hk, hM⟩
        refine ⟨triangularNumber (2 * k - 1), staircasePartition (2 * k - 1), ?_, ?_⟩
        · rw [inOddPosition_iff, card_parts_staircasePartition]
          exact ⟨isStaircase_staircasePartition (by omega), ⟨k - 1, by omega⟩⟩
        · have hceil :
              ⌈((staircasePartition (2 * k - 1)).parts.card : ℚ) / 2⌉₊ = k := by
            rw [← colorBalance_eq_natCeil_half, card_parts_staircasePartition, colorBalance_eq_div]
            omega
          rwa [hceil]
      · rintro ⟨n₁, p₁, hp₁, hM⟩
        refine ⟨⌈(p₁.parts.card : ℚ) / 2⌉₊, ?_, hM⟩
        rw [← colorBalance_eq_natCeil_half]
        obtain ⟨m, hm⟩ := hp₁.2
        exact colorBalance_pos (by omega)

/-- Under `parityPair_matrix_bijection_complex`, every parity pair `(p₁, p₂)` maps to the matrix in
`GL (Fin 2) ℂ` with parameter `k = ⌈(p₁.parts.card : ℚ) / 2⌉₊`, determinant `(k : ℂ) ^ 2`, and
column sums `2 * k ^ 2 - k` and `2 * k ^ 2 + k` counting the vertices of `partitionGraph p₁` and
`partitionGraph p₂`. -/
theorem parityPair_matrix_det_and_col_sums {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition)
    (hpar : IsParityPair p₁ p₂) :
    let P : {P : (Σ n₁ : ℕ, Nat.Partition n₁) × (Σ n₂ : ℕ, Nat.Partition n₂) //
        IsParityPair P.1.2 P.2.2} := ⟨(⟨n₁, p₁⟩, ⟨n₂, p₂⟩), hpar⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ := ((parityPair_matrix_bijection_complex P).1 : _)
    let k : ℕ := ⌈(p₁.parts.card : ℚ) / 2⌉₊
    M = (parityPairMatrix k).map Int.cast ∧
      M.det = (k : ℂ) ^ 2 ∧
      M 0 0 + M 1 0 = 2 * (k : ℂ) ^ 2 - k ∧
      M 0 1 + M 1 1 = 2 * (k : ℂ) ^ 2 + k ∧
      2 * (k : ℤ) ^ 2 - k = Fintype.card (YoungDiagram.ofPartition p₁) ∧
      2 * (k : ℤ) ^ 2 + k = Fintype.card (YoungDiagram.ofPartition p₂) := by
  dsimp only
  set k := ⌈(p₁.parts.card : ℚ) / 2⌉₊
  have hk_eq : colorBalance p₁.parts.card = k := colorBalance_eq_natCeil_half p₁.parts.card
  have hk_cb : 1 ≤ colorBalance p₁.parts.card := colorBalance_pos hpar.one_le_card_parts
  have hk_pos : 1 ≤ k := hk_eq ▸ hk_cb
  have hM : (((parityPair_matrix_bijection_complex ⟨(⟨n₁, p₁⟩, ⟨n₂, p₂⟩), hpar⟩).1 :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (parityPairMatrix k).map Int.cast := by
    change ((parityPairMatrixGL ℂ hk_cb : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (parityPairMatrix k).map Int.cast
    rw [coe_parityPairMatrixGL, hk_eq]
  obtain ⟨hp₁, hp₂, hlen⟩ := isConsecutiveStaircase_iff_card_parts.mp hpar.1
  obtain ⟨m, hm⟩ := (isParityPair_iff_isConsecutiveStaircase_and_odd.mp hpar).2
  have hk_m : k = m + 1 := by rw [← hk_eq, colorBalance_eq_div, hm]; omega
  have hr₁ : p₁.parts.card = 2 * k - 1 := by omega
  have hr₂ : p₂.parts.card = 2 * k := by omega
  have hquad := parityPairMatrix_col_sums_eq_quad hk_pos
  have hc₁ : Fintype.card (YoungDiagram.ofPartition p₁) = triangularNumber (2 * k - 1) := by
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition,
      hp₁.eq_staircase_of_card_parts.2.2, hr₁]
  have hc₂ : Fintype.card (YoungDiagram.ofPartition p₂) = triangularNumber (2 * k) := by
    rw [card_cells_youngDiagram, YoungDiagram.card_ofPartition,
      hp₂.eq_staircase_of_card_parts.2.2, hr₂]
  refine ⟨hM, ?_, ?_, ?_, hc₁ ▸ hquad.2.2.1.symm, hc₂ ▸ hquad.2.2.2.symm⟩ <;>
    · rw [hM]
      try rw [Matrix.det_fin_two]
      simp only [Matrix.map_apply, parityPairMatrix_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring

/-- Concrete verification for the parity pair `(staircasePartition 5, staircasePartition 6)` at
parameter `k = ⌈(5 : ℚ) / 2⌉₊ = 3`: two-colour separation sizes `(9, 6)` and `(12, 9)`, integer
matrix `Matrix.of ![![9, 12], ![6, 9]]` of determinant `9`, and vertex counts `15` and `21`. -/
theorem example_parityPair_five_six :
    IsParityPair (staircasePartition 5) (staircasePartition 6) ∧
      μCard 5 = 9 ∧ κCard 5 = 6 ∧
      μCard 6 = 12 ∧ κCard 6 = 9 ∧
      ⌈((staircasePartition 5).parts.card : ℚ) / 2⌉₊ = 3 ∧
      parityPairMatrix 3 = Matrix.of ![![9, 12], ![6, 9]] ∧
      (parityPairMatrix 3).det = 9 ∧
      triangularNumber 5 = 15 ∧ triangularNumber 6 = 21 := by
  refine ⟨⟨isConsecutiveStaircase_staircasePartition (by omega), by decide⟩,
    (μCard_two_mul_add_one 2).trans (by decide), κCard_two_mul_add_one 2,
    μCard_two_mul 3, (κCard_two_mul 3).trans (by decide), ?_, ?_,
    (det_parityPairMatrix 3).trans (by decide), by decide, by decide⟩
  · rw [← colorBalance_eq_natCeil_half, card_parts_staircasePartition, colorBalance_eq_div]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [parityPairMatrix_def]

end Papers.arxiv_2310_17613
