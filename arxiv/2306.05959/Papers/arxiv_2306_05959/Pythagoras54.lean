module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne,
   "On the Pythagoras number for polynomials of degree 4 in 5 variables",
   arXiv:2306.05959 (v1), https://arxiv.org/abs/2306.05959v1. Original paper copyright (c) 2023
   Santiago Laplagne, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2306_05959.FiveVarForm
public import Papers.arxiv_2306_05959.TriangularSOS

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Impossibility of 7 Squares, Orthogonal Uniqueness, and $p(5, 4) \ge 8$

This module formalizes the second half of Proposition 2.5, Remark 2.6, and the main theorem of
`arXiv:2306.05959v1`:

1. **Linear independence of the 36 pairwise products $p_j p_k$ ($1 \le j \le k \le 8$)**:
   `eq_zero_of_sum_mul_laplagneP5_eq_zero` and the resulting Gram-matrix rigidity
   `transpose_mul_self_eq_one_of_sum_sq_laplagneG5` ($A^T A = I_8$ for every finite SOS
   decomposition $g = \sum_{i=1}^t q_i^2$).
2. **Triangular impossibility and Proposition 2.5**: `no_upperTrapezoidal_seven_sum_sq_laplagneG5`
   and `not_hasSOSLengthAtMost_seven_laplagneG5` ($\neg \mathrm{HasSOSLengthAtMost}\,7\,g$).
3. **Main Theorem ($p(5, 4) \ge 8$)**: `eight_le_pythagorasNumber_five_four`
   ($8 \le \mathrm{pythagorasNumber}\,5\,4$).
4. **Uniqueness up to orthogonal transformations and Gram spectrahedron rigidity (Remark 2.6)**:
   `orthogonalGroup_of_eight_sum_sq_eq`, `laplagneGramMatrix5`,
   `laplagneGramMatrix5_mem_gramSpectrahedron`, `gramSpectrahedron_laplagneG5Hom_eq_singleton`,
   `existsUnique_mem_gramSpectrahedron_laplagneG5`,
   `not_exists_mem_gramSpectrahedron_rank_le_seven_laplagneG5`, and
   `rank_eq_eight_of_mem_gramSpectrahedron_laplagneG5`.

## Main declarations

* `Papers.arxiv_2306_05959.eq_zero_of_sum_mul_laplagneP5_eq_zero`.
* `Papers.arxiv_2306_05959.transpose_mul_self_eq_one_of_sum_sq_laplagneG5`.
* `Papers.arxiv_2306_05959.no_upperTrapezoidal_seven_sum_sq_laplagneG5`.
* `Papers.arxiv_2306_05959.not_hasSOSLengthAtMost_seven_laplagneG5`.
* `Papers.arxiv_2306_05959.eight_le_pythagorasNumber_five_four`.
* `Papers.arxiv_2306_05959.orthogonalGroup_of_eight_sum_sq_eq`.
* `Papers.arxiv_2306_05959.laplagneGramMatrix5`,
  `Papers.arxiv_2306_05959.laplagneGramMatrix5_mem_gramSpectrahedron`,
  `Papers.arxiv_2306_05959.gramSpectrahedron_laplagneG5Hom_eq_singleton`,
  `Papers.arxiv_2306_05959.existsUnique_mem_gramSpectrahedron_laplagneG5`,
  `Papers.arxiv_2306_05959.not_exists_mem_gramSpectrahedron_rank_le_seven_laplagneG5`,
  `Papers.arxiv_2306_05959.rank_eq_eight_of_mem_gramSpectrahedron_laplagneG5`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Abstract (line 188) & Section 1 (`\label{introduction}`, lines 209–214):
  `eight_le_pythagorasNumber_five_four`.
* Section 2.1, Proposition 2.5 (lines 287–365):
  `eq_zero_of_sum_mul_laplagneP5_eq_zero`, `transpose_mul_self_eq_one_of_sum_sq_laplagneG5`,
  `no_upperTrapezoidal_seven_sum_sq_laplagneG5`, `not_hasSOSLengthAtMost_seven_laplagneG5`.
* Section 2.1, Remark 2.6 (lines 367–370):
  `orthogonalGroup_of_eight_sum_sq_eq`, `laplagneGramMatrix5`,
  `laplagneGramMatrix5_mem_gramSpectrahedron`, `gramSpectrahedron_laplagneG5Hom_eq_singleton`,
  `existsUnique_mem_gramSpectrahedron_laplagneG5`,
  `not_exists_mem_gramSpectrahedron_rank_le_seven_laplagneG5`,
  `rank_eq_eight_of_mem_gramSpectrahedron_laplagneG5`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

private lemma eval_sum_mul_laplagneP5_eq_zero {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hsum : ∑ j : Fin 8, ∑ k : Fin 8, M j k • (laplagneP5 j * laplagneP5 k) = 0)
    (x : Fin 5 → ℝ) :
    ∑ j : Fin 8, ∑ k : Fin 8, M j k * (eval x (laplagneP5 j) * eval x (laplagneP5 k)) = 0 := by
  have h := congrArg (eval x) hsum
  simpa [map_sum, smul_eq_C_mul, map_mul, eval_C] using h

private lemma eq_zero_block44_of_sum_mul_laplagneP5_eq_zero {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M.IsSymm)
    (hsum : ∑ j : Fin 8, ∑ k : Fin 8, M j k • (laplagneP5 j * laplagneP5 k) = 0) :
    ∀ a b : Fin 4, M (Fin.natAdd 4 a) (Fin.natAdd 4 b) = 0 := by
  have hev := eval_sum_mul_laplagneP5_eq_zero hsum
  have hQ2 : ∀ y₀ y₁ y₂ y₃ : ℝ,
      ∑ a : Fin 4, ∑ b : Fin 4,
        M (Fin.natAdd 4 a) (Fin.natAdd 4 b) *
          ((![y₀, y₁, y₂, y₃] a) * (![y₀, y₁, y₂, y₃] b)) = 0 := by
    intro y₀ y₁ y₂ y₃
    have hgoal :
        M 4 4 * (y₀ * y₀) + M 4 5 * (y₀ * y₁) + M 4 6 * (y₀ * y₂) + M 4 7 * (y₀ * y₃) +
          (M 4 5 * (y₀ * y₁) + M 5 5 * (y₁ * y₁) + M 5 6 * (y₁ * y₂) + M 5 7 * (y₁ * y₃)) +
          (M 4 6 * (y₀ * y₂) + M 5 6 * (y₁ * y₂) + M 6 6 * (y₂ * y₂) + M 6 7 * (y₂ * y₃)) +
          (M 4 7 * (y₀ * y₃) + M 5 7 * (y₁ * y₃) + M 6 7 * (y₂ * y₃) + M 7 7 * (y₃ * y₃)) = 0 := by
      have hp := hev ![y₀, y₁, y₂, y₃, 1]
      have hm := hev ![y₀, y₁, y₂, y₃, -1]
      have h0 := hev ![y₀, y₁, y₂, y₃, 0]
      simp [Fin.sum_univ_eight, laplagneP5_def, hM.apply 4 5, hM.apply 4 6,
        hM.apply 4 7, hM.apply 5 6, hM.apply 5 7, hM.apply 6 7] at hp hm h0
      linarith
    simpa [Fin.sum_univ_four, Fin.natAdd, mul_comm,
      hM.apply 4 5, hM.apply 4 6, hM.apply 4 7, hM.apply 5 6, hM.apply 5 7, hM.apply 6 7]
      using hgoal
  have h44 : M 4 4 = 0 := by have h := hQ2 1 0 0 0; simpa [Fin.sum_univ_four] using h
  have h55 : M 5 5 = 0 := by have h := hQ2 0 1 0 0; simpa [Fin.sum_univ_four] using h
  have h66 : M 6 6 = 0 := by have h := hQ2 0 0 1 0; simpa [Fin.sum_univ_four] using h
  have h77 : M 7 7 = 0 := by have h := hQ2 0 0 0 1; simpa [Fin.sum_univ_four] using h
  have h45 : M 4 5 = 0 := by
    have h := hQ2 1 1 0 0; simp [Fin.sum_univ_four, hM.apply 4 5, h44, h55] at h; linarith
  have h46 : M 4 6 = 0 := by
    have h := hQ2 1 0 1 0; simp [Fin.sum_univ_four, hM.apply 4 6, h44, h66] at h; linarith
  have h47 : M 4 7 = 0 := by
    have h := hQ2 1 0 0 1; simp [Fin.sum_univ_four, hM.apply 4 7, h44, h77] at h; linarith
  have h56 : M 5 6 = 0 := by
    have h := hQ2 0 1 1 0; simp [Fin.sum_univ_four, hM.apply 5 6, h55, h66] at h; linarith
  have h57 : M 5 7 = 0 := by
    have h := hQ2 0 1 0 1; simp [Fin.sum_univ_four, hM.apply 5 7, h55, h77] at h; linarith
  have h67 : M 6 7 = 0 := by
    have h := hQ2 0 0 1 1; simp [Fin.sum_univ_four, hM.apply 6 7, h66, h77] at h; linarith
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.natAdd, hM.apply 4 5, hM.apply 4 6, hM.apply 4 7,
      hM.apply 5 6, hM.apply 5 7, hM.apply 6 7,
      h44, h55, h66, h77, h45, h46, h47, h56, h57, h67]

private lemma eq_zero_block04_of_sum_mul_laplagneP5_eq_zero {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M.IsSymm)
    (hsum : ∑ j : Fin 8, ∑ k : Fin 8, M j k • (laplagneP5 j * laplagneP5 k) = 0)
    (hb44 : ∀ a b : Fin 4, M (Fin.natAdd 4 a) (Fin.natAdd 4 b) = 0) :
    ∀ j a : Fin 4, M (Fin.castAdd 4 j) (Fin.natAdd 4 a) = 0 := by
  have hev := eval_sum_mul_laplagneP5_eq_zero hsum
  have h44 : M 4 4 = 0 := hb44 0 0
  have h55 : M 5 5 = 0 := hb44 1 1
  have h66 : M 6 6 = 0 := hb44 2 2
  have h77 : M 7 7 = 0 := hb44 3 3
  have h45 : M 4 5 = 0 := hb44 0 1
  have h46 : M 4 6 = 0 := hb44 0 2
  have h47 : M 4 7 = 0 := hb44 0 3
  have h56 : M 5 6 = 0 := hb44 1 2
  have h57 : M 5 7 = 0 := hb44 1 3
  have h67 : M 6 7 = 0 := hb44 2 3
  have hQ1 : ∀ y₀ y₁ y₂ y₃ : ℝ,
      ∑ a : Fin 4, ∑ j : Fin 4,
        M (Fin.castAdd 4 j) (Fin.natAdd 4 a) * (![y₀, y₁, y₂, y₃] a) *
          eval ![y₀, y₁, y₂, y₃, 0] (laplagneP5 (Fin.castAdd 4 j)) = 0 := by
    intro y₀ y₁ y₂ y₃
    have hp := hev ![y₀, y₁, y₂, y₃, 1]
    have h0 := hev ![y₀, y₁, y₂, y₃, 0]
    simp [Fin.sum_univ_eight, laplagneP5_def,
      hM.apply 0 4, hM.apply 0 5, hM.apply 0 6, hM.apply 0 7,
      hM.apply 1 4, hM.apply 1 5, hM.apply 1 6, hM.apply 1 7,
      hM.apply 2 4, hM.apply 2 5, hM.apply 2 6, hM.apply 2 7,
      hM.apply 3 4, hM.apply 3 5, hM.apply 3 6, hM.apply 3 7,
      hM.apply 4 5, hM.apply 4 6, hM.apply 4 7, hM.apply 5 6, hM.apply 5 7, hM.apply 6 7,
      h44, h55, h66, h77, h45, h46, h47, h56, h57, h67] at hp h0
    simp [Fin.sum_univ_four, Fin.castAdd, Fin.natAdd, laplagneP5_def]
    linarith
  have e1000 := hQ1 1 0 0 0
  have e0100 := hQ1 0 1 0 0
  have e0010 := hQ1 0 0 1 0
  have e0001 := hQ1 0 0 0 1
  have e1100 := hQ1 1 1 0 0
  have e1m100 := hQ1 1 (-1) 0 0
  have e1010 := hQ1 1 0 1 0
  have e10m10 := hQ1 1 0 (-1) 0
  have e0110 := hQ1 0 1 1 0
  have e01m10 := hQ1 0 1 (-1) 0
  have e1001 := hQ1 1 0 0 1
  have e100m1 := hQ1 1 0 0 (-1)
  have e0101 := hQ1 0 1 0 1
  have e010m1 := hQ1 0 1 0 (-1)
  have e0011 := hQ1 0 0 1 1
  have e001m1 := hQ1 0 0 1 (-1)
  have e1110 := hQ1 1 1 1 0
  have e1101 := hQ1 1 1 0 1
  have e1011 := hQ1 1 0 1 1
  have e0111 := hQ1 0 1 1 1
  simp [Fin.sum_univ_four, Fin.castAdd, Fin.natAdd, laplagneP5_def] at e1000 e0100 e0010 e0001
  simp [Fin.sum_univ_four, Fin.castAdd, Fin.natAdd, laplagneP5_def] at e1100 e1m100 e1010 e10m10
  simp [Fin.sum_univ_four, Fin.castAdd, Fin.natAdd, laplagneP5_def] at e0110 e01m10 e1001 e100m1
  simp [Fin.sum_univ_four, Fin.castAdd, Fin.natAdd, laplagneP5_def] at e0101 e010m1 e0011 e001m1
  simp [Fin.sum_univ_four, Fin.castAdd, Fin.natAdd, laplagneP5_def] at e1110 e1101 e1011 e0111
  norm_num at e1000 e0100 e0010 e0001 e1100 e1m100 e1010 e10m10
  norm_num at e0110 e01m10 e1001 e100m1 e0101 e010m1 e0011 e001m1
  norm_num at e1110 e1101 e1011 e0111
  have h04 : M 0 4 = 0 := by linarith
  have h34 : M 3 4 = 0 := by linarith
  have h15 : M 1 5 = 0 := by linarith
  have h26 : M 2 6 = 0 := by linarith
  have h14 : M 1 4 = 0 := by linarith
  have h05 : M 0 5 = 0 := by linarith
  have h35 : M 3 5 = 0 := by linarith
  have h24 : M 2 4 = 0 := by linarith
  have h06 : M 0 6 = 0 := by linarith
  have h36 : M 3 6 = 0 := by linarith
  have h25 : M 2 5 = 0 := by linarith
  have h16 : M 1 6 = 0 := by linarith
  have h07 : M 0 7 = 0 := by linarith
  have h37 : M 3 7 = 0 := by linarith
  have h17 : M 1 7 = 0 := by linarith
  have h27 : M 2 7 = 0 := by linarith
  intro j a
  fin_cases j <;> fin_cases a <;>
    simp [Fin.castAdd, Fin.natAdd, h04, h05, h06, h07, h14, h15, h16, h17,
      h24, h25, h26, h27, h34, h35, h36, h37]

private lemma eq_zero_block00_of_sum_mul_laplagneP5_eq_zero {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M.IsSymm)
    (hsum : ∑ j : Fin 8, ∑ k : Fin 8, M j k • (laplagneP5 j * laplagneP5 k) = 0) :
    ∀ j k : Fin 4, M (Fin.castAdd 4 j) (Fin.castAdd 4 k) = 0 := by
  have hev := eval_sum_mul_laplagneP5_eq_zero hsum
  have z1000 := hev ![1, 0, 0, 0, 0]
  have z0100 := hev ![0, 1, 0, 0, 0]
  have z0010 := hev ![0, 0, 1, 0, 0]
  have z0001 := hev ![0, 0, 0, 1, 0]
  have z1100 := hev ![1, 1, 0, 0, 0]
  have z1m100 := hev ![1, -1, 0, 0, 0]
  have z1010 := hev ![1, 0, 1, 0, 0]
  have z10m10 := hev ![1, 0, -1, 0, 0]
  have z0110 := hev ![0, 1, 1, 0, 0]
  have z01m10 := hev ![0, 1, -1, 0, 0]
  have z1110 := hev ![1, 1, 1, 0, 0]
  have z1001 := hev ![1, 0, 0, 1, 0]
  simp [Fin.sum_univ_eight, laplagneP5_def, hM.apply 0 1, hM.apply 0 2, hM.apply 0 3,
    hM.apply 1 2, hM.apply 1 3, hM.apply 2 3] at z1000 z0100 z0010 z0001 z1100 z1m100
  simp [Fin.sum_univ_eight, laplagneP5_def, hM.apply 0 1, hM.apply 0 2, hM.apply 0 3,
    hM.apply 1 2, hM.apply 1 3, hM.apply 2 3] at z1010 z10m10 z0110 z01m10 z1110 z1001
  norm_num at z1000 z0100 z0010 z0001 z1100 z1m100 z1010 z10m10 z0110 z01m10 z1110 z1001
  have h11 : M 1 1 = 0 := by linarith
  have h22 : M 2 2 = 0 := by linarith
  have h12 : M 1 2 = 0 := by linarith
  have h33 : M 3 3 = 0 := by linarith
  have h00 : M 0 0 = 0 := by linarith
  have h01 : M 0 1 = 0 := by linarith
  have h02 : M 0 2 = 0 := by linarith
  have h03 : M 0 3 = 0 := by linarith
  have h13 : M 1 3 = 0 := by linarith
  have h23 : M 2 3 = 0 := by linarith
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [Fin.castAdd, hM.apply 0 1, hM.apply 0 2, hM.apply 0 3,
      hM.apply 1 2, hM.apply 1 3, hM.apply 2 3,
      h00, h11, h22, h33, h01, h02, h03, h12, h13, h23]

/-- Linear independence of the 36 symmetric pairwise products $p_j p_k$ ($1 \le j \le k \le 8$) in
$\mathbb{R}[x_1, \dots, x_5]$: any symmetric $8 \times 8$ matrix $M$ satisfying
$\sum_{j, k} M_{jk} p_j p_k = 0$ is identically zero. -/
theorem eq_zero_of_sum_mul_laplagneP5_eq_zero {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M.IsSymm)
    (hsum : ∑ j : Fin 8, ∑ k : Fin 8, M j k • (laplagneP5 j * laplagneP5 k) = 0) :
    M = 0 := by
  have hb44 := eq_zero_block44_of_sum_mul_laplagneP5_eq_zero hM hsum
  have hb04 := eq_zero_block04_of_sum_mul_laplagneP5_eq_zero hM hsum hb44
  have hb00 := eq_zero_block00_of_sum_mul_laplagneP5_eq_zero hM hsum
  ext j k
  refine Fin.addCases (m := 4) (n := 4) (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j <;>
    refine Fin.addCases (m := 4) (n := 4) (fun k₀ ↦ ?_) (fun k₁ ↦ ?_) k
  · exact hb00 j₀ k₀
  · exact hb04 j₀ k₁
  · rw [hM.apply]
    exact hb04 k₀ j₁
  · exact hb44 j₁ k₁

/-- Gram matrix rigidity for `laplagneG5`: in any finite sum-of-squares decomposition
`laplagneG5 = ∑ i : Fin t, q i ^ 2`, writing `q i = ∑ j : Fin 8, A i j • laplagneP5 j` gives
`Aᵀ * A = 1`. -/
theorem transpose_mul_self_eq_one_of_sum_sq_laplagneG5 {t : ℕ}
    {q : Fin t → MvPolynomial (Fin 5) ℝ} (hsum : laplagneG5 = ∑ i, q i ^ 2) :
    ∃ A : Matrix (Fin t) (Fin 8) ℝ,
      (∀ i, q i = ∑ j : Fin 8, A i j • laplagneP5 j) ∧ Aᵀ * A = 1 := by
  have hex : ∀ i : Fin t, ∃ l : Fin 8 →₀ ℝ, Finsupp.linearCombination ℝ laplagneP5 l = q i := by
    intro i
    have hmem : q i ∈ Submodule.span ℝ (laplagneP5 '' Set.univ) := by
      rw [Set.image_univ]; exact mem_span_laplagneP5_of_sum_sq_eq hsum i
    obtain ⟨l, -, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmem
    exact ⟨l, hl⟩
  choose l hl using hex
  let A : Matrix (Fin t) (Fin 8) ℝ := Matrix.of fun i j ↦ l i j
  have hq_eq : ∀ i : Fin t, q i = ∑ j : Fin 8, A i j • laplagneP5 j := fun i ↦ by
    rw [← hl i, Finsupp.linearCombination_apply]
    simpa only [A, Matrix.of_apply] using
      Finsupp.sum_fintype (l i) (fun j a ↦ a • laplagneP5 j) (fun _ ↦ zero_smul ℝ _)
  refine ⟨A, hq_eq, ?_⟩
  have hgram : ∑ j : Fin 8, ∑ k : Fin 8,
      ((Aᵀ * A - (1 : Matrix (Fin 8) (Fin 8) ℝ)) j k) • (laplagneP5 j * laplagneP5 k) = 0 := by
    have h1 : ∑ i : Fin t, q i ^ 2 =
        ∑ j : Fin 8, ∑ k : Fin 8, (Aᵀ * A) j k • (laplagneP5 j * laplagneP5 k) := by
      calc ∑ i : Fin t, q i ^ 2
          = ∑ i : Fin t, (∑ j : Fin 8, A i j • laplagneP5 j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hq_eq i]
        _ = ∑ i : Fin t, ∑ j : Fin 8, ∑ k : Fin 8,
              (A i j * A i k) • (laplagneP5 j * laplagneP5 k) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_smul_comm, mul_smul]
        _ = ∑ j : Fin 8, ∑ k : Fin 8, (Aᵀ * A) j k • (laplagneP5 j * laplagneP5 k) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_smul]
            simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h2 : laplagneG5 =
        ∑ j : Fin 8, ∑ k : Fin 8, (1 : Matrix (Fin 8) (Fin 8) ℝ) j k •
          (laplagneP5 j * laplagneP5 k) := by
      rw [laplagneG5_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hdiff : ∑ j : Fin 8, ∑ k : Fin 8, (Aᵀ * A) j k • (laplagneP5 j * laplagneP5 k) -
        ∑ j : Fin 8, ∑ k : Fin 8, (1 : Matrix (Fin 8) (Fin 8) ℝ) j k •
          (laplagneP5 j * laplagneP5 k) = 0 := by
      rw [← h1, ← h2, ← hsum, sub_self]
    simpa only [← Finset.sum_sub_distrib, Matrix.sub_apply, sub_smul] using hdiff
  have hsymm : (Aᵀ * A - 1).IsSymm := by
    ext j k
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      mul_comm, eq_comm]
  exact sub_eq_zero.mp (eq_zero_of_sum_mul_laplagneP5_eq_zero hsymm hgram)

/-- Triangular form impossibility: there is no upper-trapezoidal matrix
`U : Matrix (Fin 7) (Fin 8) ℝ` representing `laplagneG5` as a sum of 7 squares. -/
theorem no_upperTrapezoidal_seven_sum_sq_laplagneG5 :
    ¬ ∃ U : Matrix (Fin 7) (Fin 8) ℝ,
      U.IsUpperTrapezoidal ∧
        laplagneG5 = ∑ i : Fin 7, (∑ j : Fin 8, U i j • laplagneP5 j) ^ 2 := by
  rintro ⟨U, -, hsum⟩
  obtain ⟨A, -, hATA⟩ := transpose_mul_self_eq_one_of_sum_sq_laplagneG5 hsum
  have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin A) := by
    intro hinj
    have hle : Module.finrank ℝ (Fin 8 → ℝ) ≤ Module.finrank ℝ (Fin 7 → ℝ) := by
      rw [← LinearMap.finrank_range_of_inj hinj]
      exact Submodule.finrank_le _
    simp at hle
  obtain ⟨v, w, hvw, hne⟩ := Function.not_injective_iff.mp hnot_inj
  have hker : A.mulVec (v - w) = 0 := by
    change Matrix.mulVecLin A (v - w) = 0
    rw [map_sub, hvw, sub_self]
  have hzero : v - w = 0 := by
    calc v - w = (1 : Matrix (Fin 8) (Fin 8) ℝ).mulVec (v - w) := (Matrix.one_mulVec _).symm
      _ = (Aᵀ * A).mulVec (v - w) := by rw [hATA]
      _ = Aᵀ.mulVec (A.mulVec (v - w)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hker, Matrix.mulVec_zero]
  exact hne (sub_eq_zero.mp hzero)

/-- The quartic form `laplagneG5` cannot be decomposed as a sum of 7 squares. -/
theorem not_hasSOSLengthAtMost_seven_laplagneG5 : ¬ HasSOSLengthAtMost 7 laplagneG5 := by
  rintro ⟨q, hsum⟩
  obtain ⟨U, hU, hUsum⟩ := exists_upperTrapezoidal_sum_sq
    isHomogeneous_laplagneP5 hsum (mem_span_laplagneP5_of_sum_sq_eq hsum)
  exact no_upperTrapezoidal_seven_sum_sq_laplagneG5 ⟨U, hU, hUsum⟩

/-- The Pythagoras number of quinary real quartics satisfies $p(5, 4) \ge 8$. -/
theorem eight_le_pythagorasNumber_five_four : 8 ≤ pythagorasNumber 5 4 :=
  le_pythagorasNumber_of_not_hasSOSLengthAtMost
    isHomogeneous_laplagneG5
    laplagneG5_hasSOSLengthAtMost_eight.isSumSq
    not_hasSOSLengthAtMost_seven_laplagneG5

/-- Every 8-square decomposition `laplagneG5 = ∑ i : Fin 8, q i ^ 2` is related to `laplagneP5`
by an orthogonal matrix `A ∈ Matrix.orthogonalGroup (Fin 8) ℝ`. -/
theorem orthogonalGroup_of_eight_sum_sq_eq {q : Fin 8 → MvPolynomial (Fin 5) ℝ}
    (hsum : laplagneG5 = ∑ i, q i ^ 2) :
    ∃ A ∈ Matrix.orthogonalGroup (Fin 8) ℝ,
      ∀ i, q i = ∑ j : Fin 8, A i j • laplagneP5 j := by
  obtain ⟨A, hq_eq, hATA⟩ := transpose_mul_self_eq_one_of_sum_sq_laplagneG5 hsum
  refine ⟨A, ?_, hq_eq⟩
  rwa [Matrix.mem_orthogonalGroup_iff']

/-- The canonical rank-8 Gram matrix of `laplagneG5Hom` in `basis52`. -/
noncomputable def laplagneGramMatrix5 : Matrix (Fin 15) (Fin 15) ℝ :=
  let P : Matrix (Fin 8) (Fin 15) ℝ := Matrix.of fun i j ↦ basis52.repr (laplagneP5Hom i) j
  Pᴴ * P

/-- The canonical Gram matrix `laplagneGramMatrix5` lies in the Gram spectrahedron of
`laplagneG5Hom` in `basis52`. -/
theorem laplagneGramMatrix5_mem_gramSpectrahedron :
    laplagneGramMatrix5 ∈ gramSpectrahedron basis52 laplagneG5Hom := by
  let P : Matrix (Fin 8) (Fin 15) ℝ := Matrix.of fun i j ↦ basis52.repr (laplagneP5Hom i) j
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self P, Subtype.ext ?_⟩
  change (homogeneousGramMap basis52 (Pᴴ * P) : MvPolynomial (Fin 5) ℝ) = laplagneG5
  rw [homogeneousGramMap_conjTranspose_mul_self, laplagneG5_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrepr := congrArg Subtype.val (basis52.sum_repr (laplagneP5Hom k))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
  change (∑ i : Fin 15, basis52.repr (laplagneP5Hom k) i •
    (basis52 i : MvPolynomial (Fin 5) ℝ)) ^ 2 = (laplagneP5 k) ^ 2
  rw [hrepr]
  rfl

/-- The Gram spectrahedron of `laplagneG5Hom` in `basis52` is the singleton
`{laplagneGramMatrix5}`. -/
theorem gramSpectrahedron_laplagneG5Hom_eq_singleton :
    gramSpectrahedron basis52 laplagneG5Hom = {laplagneGramMatrix5} := by
  ext G
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hG ↦ ?_, fun hG ↦ hG ▸ laplagneGramMatrix5_mem_gramSpectrahedron⟩
  obtain ⟨hG_psd, hG_map⟩ := mem_gramSpectrahedron_iff.mp hG
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG_psd
  let q : Fin 15 → MvPolynomial (Fin 5) ℝ :=
    fun k ↦ ∑ j : Fin 15, B k j • (basis52 j : MvPolynomial (Fin 5) ℝ)
  have hsum : laplagneG5 = ∑ k : Fin 15, q k ^ 2 := by
    have hval := congrArg Subtype.val hG_map
    rw [homogeneousGramMap_conjTranspose_mul_self] at hval
    exact hval.symm
  obtain ⟨A, hq_eq, hATA⟩ := transpose_mul_self_eq_one_of_sum_sq_laplagneG5 hsum
  let P : Matrix (Fin 8) (Fin 15) ℝ := Matrix.of fun i j ↦ basis52.repr (laplagneP5Hom i) j
  have hB : B = A * P := by
    ext k j
    have hhom :
        ∑ j' : Fin 15, B k j' • basis52 j' = ∑ i : Fin 8, A k i • laplagneP5Hom i := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact hq_eq k
    have hrepr := congrArg (fun x ↦ basis52.equivFun x j) hhom
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
    simpa only [Matrix.mul_apply, P, Matrix.of_apply] using hrepr
  calc Bᴴ * B
      = Bᵀ * B := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = (A * P)ᵀ * (A * P) := by rw [hB]
    _ = Pᵀ * ((Aᵀ * A) * P) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ]
    _ = Pᵀ * P := by rw [hATA, Matrix.one_mul]
    _ = Pᴴ * P := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = laplagneGramMatrix5 := rfl

/-- The Gram spectrahedron of `laplagneG5Hom` in `basis52` consists of a unique matrix. -/
theorem existsUnique_mem_gramSpectrahedron_laplagneG5 :
    ∃! A : Matrix (Fin 15) (Fin 15) ℝ, A ∈ gramSpectrahedron basis52 laplagneG5Hom := by
  refine ⟨laplagneGramMatrix5, laplagneGramMatrix5_mem_gramSpectrahedron, fun A hA ↦ ?_⟩
  simpa only [gramSpectrahedron_laplagneG5Hom_eq_singleton, Set.mem_singleton_iff] using hA

/-- The Gram spectrahedron of `laplagneG5Hom` in `basis52` contains no matrix of rank at most 7. -/
theorem not_exists_mem_gramSpectrahedron_rank_le_seven_laplagneG5 :
    ¬ ∃ A ∈ gramSpectrahedron basis52 laplagneG5Hom, A.rank ≤ 7 := by
  rw [exists_mem_gramSpectrahedron_rank_le_iff basis52]
  exact not_hasSOSLengthAtMost_seven_laplagneG5

/-- Every matrix in the Gram spectrahedron of `laplagneG5Hom` in `basis52` has rank 8. -/
theorem rank_eq_eight_of_mem_gramSpectrahedron_laplagneG5
    {A : Matrix (Fin 15) (Fin 15) ℝ}
    (hA : A ∈ gramSpectrahedron basis52 laplagneG5Hom) :
    A.rank = 8 := by
  have hle : A.rank ≤ 8 := by
    obtain ⟨G, hG, hGr⟩ :=
      (exists_mem_gramSpectrahedron_rank_le_iff basis52 (f := laplagneG5Hom) (r := 8)).mpr
        laplagneG5_hasSOSLengthAtMost_eight
    have h1 : A = laplagneGramMatrix5 := by
      simpa only [gramSpectrahedron_laplagneG5Hom_eq_singleton, Set.mem_singleton_iff] using hA
    have h2 : G = laplagneGramMatrix5 := by
      simpa only [gramSpectrahedron_laplagneG5Hom_eq_singleton, Set.mem_singleton_iff] using hG
    exact (h1.trans h2.symm) ▸ hGr
  have hnot : ¬ A.rank ≤ 7 := fun h7 ↦
    not_exists_mem_gramSpectrahedron_rank_le_seven_laplagneG5 ⟨A, hA, h7⟩
  omega

end Papers.arxiv_2306_05959
