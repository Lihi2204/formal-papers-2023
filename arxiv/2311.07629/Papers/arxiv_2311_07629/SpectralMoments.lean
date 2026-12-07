/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Eero Räty, Benny Sudakov,
   István Tomon, "Note on the second eigenvalue of regular graphs", arXiv:2311.07629,
   https://arxiv.org/abs/2311.07629v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.SpectralGraph.SquareSumConjecture

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Spectral Moments and Cubic-Moment Eigenvalue Bounds for Regular Graphs

This module formalizes the trace-based linear, quadratic, and cubic eigenvalue moment estimates,
the cubic-to-quadratic Cauchy–Schwarz inequality, the preliminary two-regime lower bound on
$\lambda_2$, and the product lemma $(1 + \lambda_2)\lvert \lambda_n \rvert \ge d / 4$ from
Section 2 of Balla, Räty, Sudakov, and Tomon (*Note on the second eigenvalue of regular graphs*,
`arXiv:2311.07629v2`).

## Main declarations

- **Spectral moment basics & nonnegativity**: `Papers.arxiv_2311_07629.adjEigenvalues_zero_eq`,
  `Papers.arxiv_2311_07629.sum_adjEigenvalues_sq_eq_mul_card`,
  `Papers.arxiv_2311_07629.sum_adjEigenvalues_cube_nonneg`,
  `Papers.arxiv_2311_07629.ne_top_of_isRegularOfDegree_lt`,
  `Papers.arxiv_2311_07629.nonnegEigenvalueCount`,
  `Papers.arxiv_2311_07629.nonnegEigenvalueCount_def`.
- **Linear, quadratic, and cubic spectral moment equations (`equ:sum1`, `equ:sum2`, `equ:sum3`)**:
  `Papers.arxiv_2311_07629.sum_abs_neg_adjEigenvalues_eq`,
  `Papers.arxiv_2311_07629.sum_abs_neg_adjEigenvalues_le`,
  `Papers.arxiv_2311_07629.sum_sq_neg_adjEigenvalues_eq`,
  `Papers.arxiv_2311_07629.le_sum_sq_neg_adjEigenvalues`,
  `Papers.arxiv_2311_07629.sum_cube_abs_neg_adjEigenvalues_le_sum`,
  `Papers.arxiv_2311_07629.sum_cube_abs_neg_adjEigenvalues_le`.
- **Cubic-moment Cauchy–Schwarz & preliminary lower bound**:
  `Papers.arxiv_2311_07629.sq_sum_sq_le_sum_mul_sum_cube`,
  `Papers.arxiv_2311_07629.prod_cubic_moment_ineq`,
  `Papers.arxiv_2311_07629.expanded_cubic_moment_ineq`,
  `Papers.arxiv_2311_07629.second_eigenvalue_ge_min_bound`.
- **Product lemma (`lemma:product`)**:
  `Papers.arxiv_2311_07629.one_add_second_eigenvalue_mul_abs_last_ge`.

## Source correspondence

Corresponds to Section 2 (`\label{equ:sum1}`, and the cubic-moment derivation) of
`arXiv:2311.07629v2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2311_07629

/-! ### 1. Basic Spectral Identities and Nonnegativity for Regular Graphs -/

/-- A `d`-regular finite simple graph with `d + 1 < |V|` is not the complete graph `⊤`. -/
theorem ne_top_of_isRegularOfDegree_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (hlt : d + 1 < Fintype.card V) :
    G ≠ ⊤ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  intro htop
  have h1 : G.degree v = d := hd.degree_eq v
  have h2 : Fintype.card V - 1 ≤ G.degree v := by
    classical
    have hsub : Finset.univ.erase v ⊆ G.neighborFinset v := by
      intro u hu
      rw [Finset.mem_erase] at hu
      rw [SimpleGraph.mem_neighborFinset, htop, SimpleGraph.top_adj]
      exact hu.1.symm
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard_le
    exact hcard_le
  omega

section SpectralBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `d`-regular finite simple graph on a nonempty vertex type, the largest real adjacency
eigenvalue equals `d`. -/
theorem adjEigenvalues_zero_eq [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = d := by
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, hd.adjSpectralRadius_eq]

/-- For a `d`-regular finite simple graph on `V`, the sum of squared adjacency eigenvalues equals
`d * |V|`. -/
theorem sum_adjEigenvalues_sq_eq_mul_card {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = (d : ℝ) * Fintype.card V := by
  rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  have hdeg : 2 * G.edgeFinset.card = Fintype.card V * d := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hd.degree_eq]
  exact_mod_cast (by rw [hdeg, mul_comm] : (2 * G.edgeFinset.card : ℕ) = d * Fintype.card V)

/-- The sum of cubes of the real adjacency eigenvalues of any finite simple graph is nonnegative
(as `tr(A^3) = 6 * triangleCount(G) ≥ 0`). -/
theorem sum_adjEigenvalues_cube_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 := by
  rw [G.sum_adjEigenvalues_cube_eq_six_mul_triangleCount]
  positivity

/-- The number `K` of nonnegative real adjacency eigenvalues of a finite simple graph `G`. -/
noncomputable def nonnegEigenvalueCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i}

/-- Definitional unfolding of `nonnegEigenvalueCount`. -/
theorem nonnegEigenvalueCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    nonnegEigenvalueCount G = #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i} :=
  rfl

/-- An index `i` is strictly below `nonnegEigenvalueCount G` if and only if
`0 ≤ G.adjEigenvalues i`. -/
theorem lt_nonnegEigenvalueCount_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    i.1 < nonnegEigenvalueCount G ↔ 0 ≤ G.adjEigenvalues i := by
  rw [nonnegEigenvalueCount_def]
  exact Tuple.lt_card_ge_iff_apply_ge_of_antitone G.adjEigenvalues_antitone (j := i) (a := (0 : ℝ))

/-- An index `i` satisfies `nonnegEigenvalueCount G ≤ i.1` if and only if
`G.adjEigenvalues i < 0`. -/
theorem nonnegEigenvalueCount_le_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    nonnegEigenvalueCount G ≤ i.1 ↔ G.adjEigenvalues i < 0 := by
  rw [← not_lt, lt_nonnegEigenvalueCount_iff, not_le]

/-- When `2 ≤ |V|` and `G ≠ ⊤`, at least `2` adjacency eigenvalues of `G` are nonnegative. -/
theorem two_le_nonnegEigenvalueCount_of_ne_top {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    2 ≤ nonnegEigenvalueCount G := by
  have hlam2 : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hlt : (⟨1, by omega⟩ : Fin (Fintype.card V)).1 < nonnegEigenvalueCount G :=
    (lt_nonnegEigenvalueCount_iff G ⟨1, by omega⟩).mpr hlam2
  exact hlt

/-- For a `d`-regular graph with `1 ≤ d`, the least adjacency eigenvalue `λ_n` is strictly
negative, and hence `nonnegEigenvalueCount G < |V|`. -/
theorem adjEigenvalues_last_neg [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  by_contra! hnn
  have hall : ∀ i : Fin (Fintype.card V), 0 ≤ G.adjEigenvalues i := fun i ↦
    hnn.trans (G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt))
  have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
  have h0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hall j).mp hsum ⟨0, Fintype.card_pos⟩
      (Finset.mem_univ _)
  rw [adjEigenvalues_zero_eq hd] at h0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  linarith

end SpectralBasics

/-! ### 2. Linear, Quadratic, and Cubic Eigenvalue Moment Inequalities -/

section MomentEquations

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma split_fin_sum_three {n : ℕ} (hn : 2 ≤ n) (K : ℕ) (_hK2 : 2 ≤ K)
    (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ +
        (∑ i : Fin n with 1 ≤ i.1 ∧ i.1 < K, f i) +
        (∑ i : Fin n with K ≤ i.1, f i) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let S1 : Finset (Fin n) := Finset.univ.filter fun i ↦ 1 ≤ i.1 ∧ i.1 < K
  let S2 : Finset (Fin n) := Finset.univ.filter fun i ↦ K ≤ i.1
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have herase : Finset.univ.erase i0 = S1 ∪ S2 := by
    ext ⟨iv, hiv⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, ne_eq, Fin.mk.injEq, S1, S2, i0]
    omega
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0), herase, Finset.sum_union hdisj12]
  simp only [S1, S2]
  ring

private lemma card_filter_ico_le {n : ℕ} (K : ℕ) :
    (#(Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 < K) : ℝ) ≤ n := by
  have hle : #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 < K) ≤
      #(Finset.univ : Finset (Fin n)) := Finset.card_filter_le _ _
  rw [Finset.card_univ, Fintype.card_fin] at hle
  exact_mod_cast hle

/-- **Equation (`equ:sum1`) — identity part**: for a `d`-regular graph on `n ≥ 2` vertices with
`G ≠ ⊤` and `K = nonnegEigenvalueCount G`,
`d + ∑_{1 ≤ i < K} λ_i = ∑_{K ≤ i} |λ_i|`. -/
theorem sum_abs_neg_adjEigenvalues_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let K := nonnegEigenvalueCount G
    (d : ℝ) + (∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i) =
      ∑ i : Fin (Fintype.card V) with K ≤ i.1, |G.adjEigenvalues i| := by
  intro K
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK2 : 2 ≤ K := two_le_nonnegEigenvalueCount_of_ne_top hcard hne
  have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := G.sum_adjEigenvalues_eq_zero
  rw [split_fin_sum_three hcard K hK2] at hsum
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ = d := adjEigenvalues_zero_eq hd
  have hneg : ∑ i : Fin (Fintype.card V) with K ≤ i.1, |G.adjEigenvalues i| =
      -∑ i : Fin (Fintype.card V) with K ≤ i.1, G.adjEigenvalues i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : G.adjEigenvalues i < 0 :=
      (nonnegEigenvalueCount_le_iff G i).mp (Finset.mem_filter.mp hi).2
    exact abs_of_neg hlt
  rw [h0] at hsum
  linarith

/-- **Equation (`equ:sum1`) — inequality part**:
`∑_{K ≤ i} |λ_i| ≤ d + n * λ_2`. -/
theorem sum_abs_neg_adjEigenvalues_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let K := nonnegEigenvalueCount G
    ∑ i : Fin (Fintype.card V) with K ≤ i.1, |G.adjEigenvalues i| ≤
      (d : ℝ) + (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ := by
  intro K
  rw [← sum_abs_neg_adjEigenvalues_eq hd hcard hne]
  have hlam2 : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hmid : ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ≤
      (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ := by
    calc ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i
        ≤ ∑ _i : Fin (Fintype.card V) with 1 ≤ _i.1 ∧ _i.1 < K,
            G.adjEigenvalues ⟨1, by omega⟩ := by
          refine Finset.sum_le_sum fun i hi ↦ G.adjEigenvalues_antitone ?_
          exact (Finset.mem_filter.mp hi).2.1
      _ = (#(Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.1 ∧ i.1 < K) : ℝ) *
            G.adjEigenvalues ⟨1, by omega⟩ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ :=
          mul_le_mul_of_nonneg_right (card_filter_ico_le K) hlam2
  linarith

/-- **Equation (`equ:sum2`) — identity part**:
`d * n - d^2 - ∑_{1 ≤ i < K} λ_i^2 = ∑_{K ≤ i} λ_i^2`. -/
theorem sum_sq_neg_adjEigenvalues_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let K := nonnegEigenvalueCount G
    (d : ℝ) * Fintype.card V - (d : ℝ) ^ 2 -
        (∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 2) =
      ∑ i : Fin (Fintype.card V) with K ≤ i.1, G.adjEigenvalues i ^ 2 := by
  intro K
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK2 : 2 ≤ K := two_le_nonnegEigenvalueCount_of_ne_top hcard hne
  have hsq : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = (d : ℝ) * Fintype.card V :=
    sum_adjEigenvalues_sq_eq_mul_card hd
  rw [split_fin_sum_three hcard K hK2 (fun i ↦ G.adjEigenvalues i ^ 2)] at hsq
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ = d := adjEigenvalues_zero_eq hd
  rw [h0] at hsq
  linarith

/-- **Equation (`equ:sum2`) — inequality part**:
`d * n - d^2 - n * λ_2^2 ≤ ∑_{K ≤ i} λ_i^2`. -/
theorem le_sum_sq_neg_adjEigenvalues {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let K := nonnegEigenvalueCount G
    (d : ℝ) * Fintype.card V - (d : ℝ) ^ 2 -
        (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
      ∑ i : Fin (Fintype.card V) with K ≤ i.1, G.adjEigenvalues i ^ 2 := by
  intro K
  rw [← sum_sq_neg_adjEigenvalues_eq hd hcard hne]
  have hlam2 : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hmid : ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 2 ≤
      (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ ^ 2 := by
    calc ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 2
        ≤ ∑ _i : Fin (Fintype.card V) with 1 ≤ _i.1 ∧ _i.1 < K,
            G.adjEigenvalues ⟨1, by omega⟩ ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmem := (Finset.mem_filter.mp hi).2
          have hnn : 0 ≤ G.adjEigenvalues i := (lt_nonnegEigenvalueCount_iff G i).mp hmem.2
          have hle : G.adjEigenvalues i ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
            G.adjEigenvalues_antitone hmem.1
          exact sq_le_sq' (by linarith) hle
      _ = (#(Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.1 ∧ i.1 < K) : ℝ) *
            G.adjEigenvalues ⟨1, by omega⟩ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ ^ 2 :=
          mul_le_mul_of_nonneg_right (card_filter_ico_le K) (sq_nonneg _)
  linarith

/-- **Equation (`equ:sum3`) — middle inequality**:
`∑_{K ≤ i} |λ_i|^3 ≤ d^3 + ∑_{1 ≤ i < K} λ_i^3`. -/
theorem sum_cube_abs_neg_adjEigenvalues_le_sum {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let K := nonnegEigenvalueCount G
    ∑ i : Fin (Fintype.card V) with K ≤ i.1, |G.adjEigenvalues i| ^ 3 ≤
      (d : ℝ) ^ 3 + ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 3 := by
  intro K
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK2 : 2 ≤ K := two_le_nonnegEigenvalueCount_of_ne_top hcard hne
  have hcube : 0 ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 :=
    sum_adjEigenvalues_cube_nonneg G
  rw [split_fin_sum_three hcard K hK2 (fun i ↦ G.adjEigenvalues i ^ 3)] at hcube
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ = d := adjEigenvalues_zero_eq hd
  have hneg : ∑ i : Fin (Fintype.card V) with K ≤ i.1, |G.adjEigenvalues i| ^ 3 =
      -∑ i : Fin (Fintype.card V) with K ≤ i.1, G.adjEigenvalues i ^ 3 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : G.adjEigenvalues i < 0 :=
      (nonnegEigenvalueCount_le_iff G i).mp (Finset.mem_filter.mp hi).2
    rw [abs_of_neg hlt]
    ring
  rw [h0] at hcube
  linarith

/-- **Equation (`equ:sum3`) — full bound**:
`∑_{K ≤ i} |λ_i|^3 ≤ d^3 + n * λ_2^3`. -/
theorem sum_cube_abs_neg_adjEigenvalues_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let K := nonnegEigenvalueCount G
    ∑ i : Fin (Fintype.card V) with K ≤ i.1, |G.adjEigenvalues i| ^ 3 ≤
      (d : ℝ) ^ 3 + (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ ^ 3 := by
  intro K
  refine (sum_cube_abs_neg_adjEigenvalues_le_sum hd hcard hne).trans ?_
  have hlam2 : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hmid : ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 3 ≤
      (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ ^ 3 := by
    calc ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 3
        ≤ ∑ _i : Fin (Fintype.card V) with 1 ≤ _i.1 ∧ _i.1 < K,
            G.adjEigenvalues ⟨1, by omega⟩ ^ 3 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmem := (Finset.mem_filter.mp hi).2
          have hnn : 0 ≤ G.adjEigenvalues i := (lt_nonnegEigenvalueCount_iff G i).mp hmem.2
          have hle : G.adjEigenvalues i ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
            G.adjEigenvalues_antitone hmem.1
          exact pow_le_pow_left₀ hnn hle 3
      _ = (#(Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.1 ∧ i.1 < K) : ℝ) *
            G.adjEigenvalues ⟨1, by omega⟩ ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) * G.adjEigenvalues ⟨1, by omega⟩ ^ 3 :=
          mul_le_mul_of_nonneg_right (card_filter_ico_le K) (pow_nonneg hlam2 3)
  linarith

end MomentEquations

/-! ### 3. Cubic-Moment Cauchy–Schwarz Inequality and Two-Regime Lower Bound -/

section PreliminaryBound

/-- For any finite family of nonnegative real numbers `x_i`,
`(∑ i ∈ s, x_i^2)^2 ≤ (∑ i ∈ s, x_i) * (∑ i ∈ s, x_i^3)`. -/
theorem sq_sum_sq_le_sum_mul_sum_cube {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i ^ 2) ^ 2 ≤ (∑ i ∈ s, x i) * (∑ i ∈ s, x i ^ 3) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (x i))
    (fun i ↦ x i * Real.sqrt (x i))
  have h1 : ∑ i ∈ s, Real.sqrt (x i) * (x i * Real.sqrt (x i)) = ∑ i ∈ s, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc Real.sqrt (x i) * (x i * Real.sqrt (x i))
        = x i * (Real.sqrt (x i) * Real.sqrt (x i)) := by ring
      _ = x i * x i := by rw [Real.mul_self_sqrt (hx i hi)]
      _ = x i ^ 2 := (sq (x i)).symm
  have h2 : ∑ i ∈ s, Real.sqrt (x i) ^ 2 = ∑ i ∈ s, x i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hx i hi)
  have h3 : ∑ i ∈ s, (x i * Real.sqrt (x i)) ^ 2 = ∑ i ∈ s, x i ^ 3 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc (x i * Real.sqrt (x i)) ^ 2
        = x i ^ 2 * Real.sqrt (x i) ^ 2 := by ring
      _ = x i ^ 2 * x i := by rw [Real.sq_sqrt (hx i hi)]
      _ = x i ^ 3 := by ring
  rw [h1, h2, h3] at hcs
  exact hcs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cubic-moment product inequality**: for any `d`-regular graph `G` on `n ≥ 2` vertices with
`G ≠ ⊤`, `2 * d ≤ n`, and `λ_2 ≤ √(d / 2)`, we have
`(d * n - d^2 - n * λ_2^2)^2 ≤ (d + n * λ_2) * (d^3 + n * λ_2^3)`. -/
theorem prod_cubic_moment_ineq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤)
    (h2d : 2 * d ≤ Fintype.card V)
    (hlam2 : G.adjEigenvalues ⟨1, by omega⟩ ≤ Real.sqrt ((d : ℝ) / 2)) :
    let n : ℝ := Fintype.card V
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    (d * n - (d : ℝ) ^ 2 - n * lam2 ^ 2) ^ 2 ≤
      (d + n * lam2) * ((d : ℝ) ^ 3 + n * lam2 ^ 3) := by
  intro n lam2
  let K := nonnegEigenvalueCount G
  let S_neg : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ K ≤ i.1
  have hcs := sq_sum_sq_le_sum_mul_sum_cube S_neg (fun i ↦ |G.adjEigenvalues i|)
    fun i _ ↦ abs_nonneg _
  have hsum1 : ∑ i ∈ S_neg, |G.adjEigenvalues i| ≤ d + n * lam2 :=
    sum_abs_neg_adjEigenvalues_le hd hcard hne
  have hsum2_eq : ∑ i ∈ S_neg, |G.adjEigenvalues i| ^ 2 =
      ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs _
  have hsum2 : d * n - (d : ℝ) ^ 2 - n * lam2 ^ 2 ≤ ∑ i ∈ S_neg, |G.adjEigenvalues i| ^ 2 := by
    rw [hsum2_eq]
    exact le_sum_sq_neg_adjEigenvalues hd hcard hne
  have hsum3 : ∑ i ∈ S_neg, |G.adjEigenvalues i| ^ 3 ≤ (d : ℝ) ^ 3 + n * lam2 ^ 3 :=
    sum_cube_abs_neg_adjEigenvalues_le hd hcard hne
  have hlam2_sq : lam2 ^ 2 ≤ (d : ℝ) / 2 := by
    have hnn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
    calc lam2 ^ 2 ≤ Real.sqrt ((d : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hnn hlam2 2
      _ = (d : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hlhs_nn : 0 ≤ d * n - (d : ℝ) ^ 2 - n * lam2 ^ 2 := by
    have hn_nn : 0 ≤ n := Nat.cast_nonneg _
    have h2dr : 2 * (d : ℝ) ≤ n := by
      have hcast : ((2 * d : ℕ) : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr h2d
      push_cast at hcast
      exact hcast
    have h1 : n * lam2 ^ 2 ≤ n * ((d : ℝ) / 2) := mul_le_mul_of_nonneg_left hlam2_sq hn_nn
    nlinarith
  have h1_nn : 0 ≤ ∑ i ∈ S_neg, |G.adjEigenvalues i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3_nn : 0 ≤ (d : ℝ) ^ 3 + n * lam2 ^ 3 := by
    have hnn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
    positivity
  calc (d * n - (d : ℝ) ^ 2 - n * lam2 ^ 2) ^ 2
      ≤ (∑ i ∈ S_neg, |G.adjEigenvalues i| ^ 2) ^ 2 := pow_le_pow_left₀ hlhs_nn hsum2 2
    _ ≤ (∑ i ∈ S_neg, |G.adjEigenvalues i|) * (∑ i ∈ S_neg, |G.adjEigenvalues i| ^ 3) := hcs
    _ ≤ (d + n * lam2) * ((d : ℝ) ^ 3 + n * lam2 ^ 3) :=
        mul_le_mul hsum1 hsum3 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3)
          (h1_nn.trans hsum1)

/-- **Expanded cubic-moment inequality**: under `1 ≤ d`, `2 * d ≤ n`, `G ≠ ⊤`, and
`λ_2 ≤ √(d / 2)`, expanding `prod_cubic_moment_ineq` and dividing by `d * n > 0` gives
`d * (n - 2 * d) ≤ λ_2 * ((d - λ_2)^2 + 2 * n * λ_2)`. -/
theorem expanded_cubic_moment_ineq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤)
    (h2d : 2 * d ≤ Fintype.card V)
    (hlam2 : G.adjEigenvalues ⟨1, by omega⟩ ≤ Real.sqrt ((d : ℝ) / 2)) :
    let n : ℝ := Fintype.card V
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    (d : ℝ) * (n - 2 * d) ≤ lam2 * ((d - lam2) ^ 2 + 2 * n * lam2) := by
  intro n lam2
  have hprod := prod_cubic_moment_ineq hd hcard hne h2d hlam2
  change (d * n - (d : ℝ) ^ 2 - n * lam2 ^ 2) ^ 2 ≤
    (d + n * lam2) * ((d : ℝ) ^ 3 + n * lam2 ^ 3) at hprod
  have hdn_pos : 0 < (d : ℝ) * n := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact mul_pos hd_pos hn_pos
  have hid : (d + n * lam2) * ((d : ℝ) ^ 3 + n * lam2 ^ 3) -
      (d * n - (d : ℝ) ^ 2 - n * lam2 ^ 2) ^ 2 =
      ((d : ℝ) * n) * (lam2 * ((d - lam2) ^ 2 + 2 * n * lam2) - (d : ℝ) * (n - 2 * d)) := by
    ring
  have hdiff_nn : 0 ≤ ((d : ℝ) * n) *
      (lam2 * ((d - lam2) ^ 2 + 2 * n * lam2) - (d : ℝ) * (n - 2 * d)) := by
    linarith
  have hfactor : 0 ≤ lam2 * ((d - lam2) ^ 2 + 2 * n * lam2) - (d : ℝ) * (n - 2 * d) :=
    nonneg_of_mul_nonneg_right hdiff_nn hdn_pos
  linarith

/-- **Non-asymptotic two-regime lower bound**: for any `d`-regular graph `G` on `n ≥ 2` vertices
with `G ≠ ⊤`, `1 ≤ d`, and `2 * d ≤ n`,
`min (n / (2 * d) - 1) ((√d / 2) * √(1 - 2 * d / n)) ≤ λ_2`. -/
theorem second_eigenvalue_ge_min_bound {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤)
    (h2d : 2 * d ≤ Fintype.card V) :
    let n : ℝ := Fintype.card V
    min (n / (2 * (d : ℝ)) - 1) ((Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n)) ≤
      G.adjEigenvalues ⟨1, by omega⟩ := by
  intro n
  set lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlam2_nn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  by_cases hupper : lam2 ≤ Real.sqrt ((d : ℝ) / 2)
  · have hexp := expanded_cubic_moment_ineq hd hd1 hcard hne h2d hupper
    change (d : ℝ) * (n - 2 * d) ≤ lam2 * ((d - lam2) ^ 2 + 2 * n * lam2) at hexp
    have hlam2_le_d : lam2 ≤ d := by
      calc lam2 = G.adjEigenvalues ⟨1, by omega⟩ := rfl
        _ ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
            G.adjEigenvalues_antitone (Fin.zero_le _)
        _ = d := adjEigenvalues_zero_eq hd
    have hsq_le : (d - lam2) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have h1 : 0 ≤ (d : ℝ) - lam2 := sub_nonneg.mpr hlam2_le_d
      have h2 : (d : ℝ) - lam2 ≤ d := sub_le_self _ hlam2_nn
      exact pow_le_pow_left₀ h1 h2 2
    have hquad_le : (d : ℝ) * (n - 2 * d) ≤ 2 * lam2 * max ((d : ℝ) ^ 2) (2 * n * lam2) := by
      have hmax1 : (d - lam2) ^ 2 ≤ max ((d : ℝ) ^ 2) (2 * n * lam2) :=
        hsq_le.trans (le_max_left _ _)
      have hmax2 : 2 * n * lam2 ≤ max ((d : ℝ) ^ 2) (2 * n * lam2) := le_max_right _ _
      have hsum_le : (d - lam2) ^ 2 + 2 * n * lam2 ≤ 2 * max ((d : ℝ) ^ 2) (2 * n * lam2) := by
        linarith
      calc (d : ℝ) * (n - 2 * d)
          ≤ lam2 * ((d - lam2) ^ 2 + 2 * n * lam2) := hexp
        _ ≤ lam2 * (2 * max ((d : ℝ) ^ 2) (2 * n * lam2)) :=
            mul_le_mul_of_nonneg_left hsum_le hlam2_nn
        _ = 2 * lam2 * max ((d : ℝ) ^ 2) (2 * n * lam2) := by ring
    rcases le_total (2 * n * lam2) ((d : ℝ) ^ 2) with hmax | hmax
    · rw [max_eq_left hmax] at hquad_le
      refine min_le_of_left_le ?_
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      have hdiv : n - 2 * (d : ℝ) ≤ 2 * lam2 * (d : ℝ) := by
        have hmul : (d : ℝ) * (n - 2 * (d : ℝ)) ≤ (d : ℝ) * (2 * lam2 * (d : ℝ)) := by
          linarith
        exact le_of_mul_le_mul_left hmul hd_pos
      linarith
    · rw [max_eq_right hmax] at hquad_le
      refine min_le_of_right_le ?_
      have hsq_ge : (d : ℝ) * (n - 2 * d) / (4 * n) ≤ lam2 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hsqrt_le : Real.sqrt ((d : ℝ) * (n - 2 * d) / (4 * n)) ≤ lam2 := by
        rw [← Real.sqrt_sq hlam2_nn]
        exact Real.sqrt_le_sqrt hsq_ge
      have hrewrite : Real.sqrt ((d : ℝ) * (n - 2 * d) / (4 * n)) =
          (Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n) := by
        have h1 : (d : ℝ) * (n - 2 * d) / (4 * n) =
            ((d : ℝ) / 4) * (1 - 2 * (d : ℝ) / n) := by
          field_simp [hn_pos.ne']
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_div hd_pos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [hrewrite] at hsqrt_le
  · push Not at hupper
    refine min_le_of_right_le ?_
    have h1_le : 1 - 2 * (d : ℝ) / n ≤ 1 := sub_le_self _ (by positivity)
    have hsqrt1 : Real.sqrt (1 - 2 * (d : ℝ) / n) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt h1_le
    have hhalf_lt : Real.sqrt d / 2 < Real.sqrt ((d : ℝ) / 2) := by
      rw [Real.sqrt_div hd_pos.le]
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_pos.mpr (by norm_num))
        hsqrt2
    have hprod_le : (Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n) ≤ Real.sqrt d / 2 :=
      mul_le_of_le_one_right (by positivity) hsqrt1
    linarith

end PreliminaryBound

/-! ### 4. Product Lemma (`lemma:product`) -/

section ProductLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Eigenvalue product bound**: for any `d`-regular graph `G` on `n ≥ 2` vertices with
`G ≠ ⊤`, `1 ≤ d`, and `2 * d ≤ n`,
`(1 + λ_2) * |λ_n| ≥ d / 4`. -/
theorem one_add_second_eigenvalue_mul_abs_last_ge {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤)
    (h2d : 2 * d ≤ Fintype.card V) :
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    let lamN : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩
    (d : ℝ) / 4 ≤ (1 + lam2) * |lamN| := by
  intro lam2 lamN
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n : ℝ := Fintype.card V
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2dr : 2 * (d : ℝ) ≤ n := by
    have hcast : ((2 * d : ℕ) : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr h2d
    push_cast at hcast
    exact hcast
  have hdr_le_n : (d : ℝ) ≤ n := by linarith
  have hlam2_nn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hlamN_neg : lamN < 0 := adjEigenvalues_last_neg hd hd1
  have habs_lamN : |lamN| = -lamN := abs_of_neg hlamN_neg
  let K := nonnegEigenvalueCount G
  let S_neg : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ K ≤ i.1
  have hsum1 : ∑ i ∈ S_neg, |G.adjEigenvalues i| =
      (d : ℝ) + ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i :=
    (sum_abs_neg_adjEigenvalues_eq hd hcard hne).symm
  have hsum2_eq : ∑ i ∈ S_neg, |G.adjEigenvalues i| ^ 2 =
      ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs _
  have hsum_sq_le_abs : ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 ≤
      |lamN| * ∑ i ∈ S_neg, |G.adjEigenvalues i| := by
    rw [← hsum2_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_neg : G.adjEigenvalues i < 0 :=
      (nonnegEigenvalueCount_le_iff G i).mp (Finset.mem_filter.mp hi).2
    have hi_le : |G.adjEigenvalues i| ≤ |lamN| := by
      rw [abs_of_neg hi_neg, habs_lamN]
      exact neg_le_neg (G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt))
    calc |G.adjEigenvalues i| ^ 2 = |G.adjEigenvalues i| * |G.adjEigenvalues i| := sq _
      _ ≤ |lamN| * |G.adjEigenvalues i| := mul_le_mul_of_nonneg_right hi_le (abs_nonneg _)
  by_cases hcase : lam2 ≤ Real.sqrt d / 2
  · have hnd4 : (d : ℝ) * n / 4 ≤ ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 := by
      have hlam2_sq : lam2 ^ 2 ≤ (d : ℝ) / 4 := by
        calc lam2 ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := pow_le_pow_left₀ hlam2_nn hcase 2
          _ = (d : ℝ) / 4 := by rw [div_pow, Real.sq_sqrt hd_pos.le]; norm_num
      have hle2 := le_sum_sq_neg_adjEigenvalues hd hcard hne
      change (d : ℝ) * n - (d : ℝ) ^ 2 - n * lam2 ^ 2 ≤
        ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 at hle2
      have h1 : n * lam2 ^ 2 ≤ n * ((d : ℝ) / 4) := mul_le_mul_of_nonneg_left hlam2_sq hn_pos.le
      nlinarith
    have habs_le_n : ∑ i ∈ S_neg, |G.adjEigenvalues i| ≤ n * (1 + lam2) := by
      have h1 := sum_abs_neg_adjEigenvalues_le hd hcard hne
      change ∑ i ∈ S_neg, |G.adjEigenvalues i| ≤ (d : ℝ) + n * lam2 at h1
      nlinarith
    have hchain : (d : ℝ) * n / 4 ≤ n * ((1 + lam2) * |lamN|) := by
      calc (d : ℝ) * n / 4
          ≤ ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 := hnd4
        _ ≤ |lamN| * ∑ i ∈ S_neg, |G.adjEigenvalues i| := hsum_sq_le_abs
        _ ≤ |lamN| * (n * (1 + lam2)) :=
            mul_le_mul_of_nonneg_left habs_le_n (abs_nonneg _)
        _ = n * ((1 + lam2) * |lamN|) := by ring
    have hmul : (d : ℝ) / 4 * n ≤ (1 + lam2) * |lamN| * n := by linarith
    exact le_of_mul_le_mul_right hmul hn_pos
  · push Not at hcase
    by_contra! hlt
    have hsqrt_pos : 0 < Real.sqrt d / 2 := by positivity
    have h1lam2_pos : 0 < 1 + lam2 := by linarith
    have habs_lt_lam2 : |lamN| < lam2 := by
      have h1 : |lamN| < (d : ℝ) / (4 * (1 + lam2)) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have h2 : (d : ℝ) / (4 * (1 + lam2)) < Real.sqrt d / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hsq : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd_pos.le).symm
        nlinarith
      linarith
    let S : ℝ := ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
      (lt_nonnegEigenvalueCount_iff G i).mp (Finset.mem_filter.mp hi).2.2
    have hmid_sq : ∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 2 ≤
        lam2 * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hmem := (Finset.mem_filter.mp hi).2
      have hnn : 0 ≤ G.adjEigenvalues i := (lt_nonnegEigenvalueCount_iff G i).mp hmem.2
      have hle : G.adjEigenvalues i ≤ lam2 := G.adjEigenvalues_antitone hmem.1
      calc G.adjEigenvalues i ^ 2 = G.adjEigenvalues i * G.adjEigenvalues i := sq _
        _ ≤ lam2 * G.adjEigenvalues i := mul_le_mul_of_nonneg_right hle hnn
    have hneg_sq : ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 ≤ |lamN| * ((d : ℝ) + S) := by
      simpa [S, ← hsum1] using hsum_sq_le_abs
    have htotal_sq : (d : ℝ) * n - (d : ℝ) ^ 2 ≤ lam2 * S + |lamN| * ((d : ℝ) + S) := by
      have heq2 := sum_sq_neg_adjEigenvalues_eq hd hcard hne
      change (d : ℝ) * n - (d : ℝ) ^ 2 -
        (∑ i : Fin (Fintype.card V) with 1 ≤ i.1 ∧ i.1 < K, G.adjEigenvalues i ^ 2) =
        ∑ i ∈ S_neg, G.adjEigenvalues i ^ 2 at heq2
      linarith
    have hdS_le : (d : ℝ) + S ≤ n * |lamN| := by
      rw [← hsum1]
      calc ∑ i ∈ S_neg, |G.adjEigenvalues i|
          ≤ ∑ _i ∈ S_neg, |lamN| := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_neg : G.adjEigenvalues i < 0 :=
              (nonnegEigenvalueCount_le_iff G i).mp (Finset.mem_filter.mp hi).2
            rw [abs_of_neg hi_neg, habs_lamN]
            exact neg_le_neg (G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt i.isLt))
        _ = (S_neg.card : ℝ) * |lamN| := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * |lamN| := by
            have hle : S_neg.card ≤ Fintype.card V := by
              simpa [Finset.card_univ] using Finset.card_filter_le
                (Finset.univ : Finset (Fin (Fintype.card V))) (fun i ↦ K ≤ i.1)
            have hle_r : (S_neg.card : ℝ) ≤ n := Nat.cast_le.mpr hle
            exact mul_le_mul_of_nonneg_right hle_r (abs_nonneg _)
    have hquad_lt : lam2 * S + |lamN| * ((d : ℝ) + S) < n * ((d : ℝ) / 4) := by
      have h1 : lam2 * S + |lamN| * ((d : ℝ) + S) ≤ lam2 * ((d : ℝ) + S) := by
        have hS_abs : |lamN| * ((d : ℝ) + S) ≤ lam2 * ((d : ℝ) + S) :=
          mul_le_mul_of_nonneg_right habs_lt_lam2.le (by linarith)
        nlinarith
      have h2 : lam2 * ((d : ℝ) + S) ≤ lam2 * (n * |lamN|) :=
        mul_le_mul_of_nonneg_left hdS_le hlam2_nn
      have h3 : lam2 * |lamN| < (d : ℝ) / 4 := by
        have h4 : lam2 * |lamN| ≤ (1 + lam2) * |lamN| := by nlinarith [abs_nonneg lamN]
        linarith
      have h4 : n * (lam2 * |lamN|) < n * ((d : ℝ) / 4) :=
        mul_lt_mul_of_pos_left h3 hn_pos
      linarith
    have hnd2 : n * ((d : ℝ) / 2) ≤ (d : ℝ) * n - (d : ℝ) ^ 2 := by nlinarith
    have hnd_lt : n * ((d : ℝ) / 4) < n * ((d : ℝ) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hn_pos
    linarith

end ProductLemma

end Papers.arxiv_2311_07629
