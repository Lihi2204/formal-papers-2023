/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kwan and Yuval Wigderson, "The
   inertia bound is far from tight", arXiv:2312.04925 (v3), https://arxiv.org/abs/2312.04925v3.
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Analysis.Matrix.SymmetricScaling
import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import PaperLib.Probability.Moments.FourthMomentDeviation

/-!
# Inertia Bound Lower Bounds for $C_4$-Free and Girth-$\ge 5$ Graphs

This module formalizes Section 3 of Kwan–Wigderson (*The inertia bound is far from tight*,
arXiv:2312.04925), proving linear lower bounds on `hA.nonnegInertia` (`n_{≥ 0}(A)`) for every
Hermitian weighted adjacency matrix `A ∈ G.hermitianWeightedAdjSet` of a finite simple graph `G`:

1. **Girth / $C_4$-free clean bridge**:
   `5 ≤ G.egirth ↔ G.CliqueFree 3 ∧ (cycleGraph 4).Free G`, and preservation of `H.Free` and
   `k ≤ G.egirth` under induced subgraphs `G.comap f`.
2. **Normalized case (`lem:normalized case`)**: if every row of `B ∈ G.hermitianWeightedAdjSet`
   has `L²` norm `1`, then `(√3 - 3 / 2) * |V| ≤ n_{≥ 0}(B)` when `G` is $C_4$-free, and
   `|V| / 4 ≤ n_{≥ 0}(B)` when `5 ≤ G.egirth`.
3. **Main theorem (`thm:main`)**: removing the unit row-norm hypothesis by Csima–Datta symmetric
   matrix scaling (`Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_of_card_add_lt`),
   Sylvester's law of inertia, and Cauchy interlacing induction on principal submatrices.
4. **Intended-domain witness**: explicit nonzero complex Hermitian weighted adjacency matrix on
   `cycleGraph 5` jointly satisfying all hypotheses of the main theorem.

## Main declarations

- `SimpleGraph.five_le_egirth_iff`
- `SimpleGraph.Free.comap`, `SimpleGraph.le_egirth_comap`
- `SimpleGraph.normalized_c4Free_nonnegInertia`, `SimpleGraph.normalized_girthFive_nonnegInertia`
- `SimpleGraph.c4Free_nonnegInertia_ge`, `SimpleGraph.girthFive_nonnegInertia_ge`
- `SimpleGraph.cycleGraph_five_nonnegInertia_witness`

## Source correspondence

All labels below refer to `main.tex`, Section
`\label{sec:proof main}` and Theorem `\label{thm:main}`:

- `\label{lem:normalized case}` (`\label{lemit:C4-free}`, `\label{lemit:girth-5}`):
  `SimpleGraph.normalized_c4Free_nonnegInertia`, `SimpleGraph.normalized_girthFive_nonnegInertia`.
- `\label{thm:main}` (`\label{thmit:C4-free}`, `\label{thmit:girth-5}`):
  `SimpleGraph.c4Free_nonnegInertia_ge`, `SimpleGraph.girthFive_nonnegInertia_ge`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2312_04925

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Girth, $C_4$-Freeness, and Induced Subgraph Pullbacks -/

section GirthBridge

/-- A simple graph has extended girth at least `5` if and only if it is triangle-free and
$C_4$-free. -/
theorem five_le_egirth_iff {V : Type*} {G : SimpleGraph V} :
    5 ≤ G.egirth ↔ G.CliqueFree 3 ∧ (cycleGraph 4).Free G := by
  have htri : G.CliqueFree 3 ↔
      ¬ ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 3 := by
    rw [← is3Clique_iff_exists_cycle_length_three]
    simp only [CliqueFree, not_exists]
  have hc4 : (cycleGraph 4).Free G ↔
      ¬ ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 4 := by
    rw [Free, cycleGraph_isContained_iff (by norm_num : 2 < 4)]
  rw [le_egirth, htri, hc4]
  constructor
  · intro h5
    refine ⟨fun ⟨u, w, hw, hlen⟩ ↦ ?_, fun ⟨u, w, hw, hlen⟩ ↦ ?_⟩
    · have hle := h5 u w hw
      rw [hlen] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)
    · have hle := h5 u w hw
      rw [hlen] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)
  · rintro ⟨hno3, hno4⟩ u w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := fun h3eq ↦ hno3 ⟨u, w, hw, h3eq⟩
    have hne4 : w.length ≠ 4 := fun h4eq ↦ hno4 ⟨u, w, hw, h4eq⟩
    have h5 : 5 ≤ w.length := by omega
    exact_mod_cast h5

/-- Being `H`-free is preserved under pullback `G.comap f` along an injective map `f : U ↪ V`. -/
theorem Free.comap {V W U : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hfree : H.Free G) (f : U ↪ V) : H.Free (G.comap f) := by
  intro ⟨c⟩
  have hcopy : Copy (G.comap f) G := ⟨⟨f, fun h ↦ h⟩, f.injective⟩
  exact hfree ⟨hcopy.comp c⟩

/-- Lower bounds on extended girth are preserved under pullback `G.comap f` along an injective
map `f : U ↪ V`. -/
theorem le_egirth_comap {V U : Type*} {G : SimpleGraph V} {k : ℕ∞}
    (hk : k ≤ G.egirth) (f : U ↪ V) : k ≤ (G.comap f).egirth := by
  have hcont : G.comap f ⊑ G := ⟨⟨⟨f, fun h ↦ h⟩, f.injective⟩⟩
  exact hk.trans hcont.egirth_le

end GirthBridge

/-! ### 2. Normalized Spectral Moments and Lemma `lem:normalized case` -/

section NormalizedCase

private lemma sum_eigenvalues₀_pow_eq_re_trace {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℂ} (hB : B.IsHermitian) (m : ℕ) :
    ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ m = ((B ^ m).trace).re := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hsum_eig : ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ m =
      ∑ i : V, hB.eigenvalues i ^ m := by
    refine (Equiv.sum_comp e.symm (fun k ↦ hB.eigenvalues₀ k ^ m)).symm.trans ?_
    rfl
  rw [hsum_eig]
  have haeval : Polynomial.aeval B (Polynomial.X ^ m : Polynomial ℝ) = B ^ m := by
    simp
  have hdiag := hB.aeval_eq_conj_diagonal (Polynomial.X ^ m : Polynomial ℝ)
  rw [haeval] at hdiag
  let U : Matrix V V ℂ := (hB.eigenvectorUnitary : Matrix V V ℂ)
  let D : Matrix V V ℂ := Matrix.diagonal fun i ↦ ((hB.eigenvalues i ^ m : ℝ) : ℂ)
  have hdiag' : B ^ m = U * D * Uᴴ := by
    simpa [U, D, RCLike.algebraMap_eq_ofReal] using hdiag
  have hunit : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have htr : (B ^ m).trace = D.trace := by
    rw [hdiag', Matrix.trace_mul_comm (U * D) Uᴴ, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
  rw [htr]
  simp only [D, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]

private lemma card_gt_zero_eigenvalues₀_le_nonnegInertia {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℂ} (hB : B.IsHermitian) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < hB.eigenvalues₀ i).card ≤
      hB.nonnegInertia := by
  rw [hB.nonnegInertia_def, hB.card_eigenvalues_eq_card_eigenvalues₀ (fun x : ℝ ↦ 0 ≤ x)]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact le_of_lt hi

private lemma sum_eigenvalues₀_eq_zero_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B : Matrix V V ℂ} (hB : B.IsHermitian)
    (hmem : B ∈ G.hermitianWeightedAdjSet) :
    ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i = 0 := by
  have h1 := sum_eigenvalues₀_pow_eq_re_trace hB 1
  simp only [pow_one] at h1
  rw [h1, Matrix.trace]
  have hdiag : ∀ i : V, B i i = 0 := (mem_hermitianWeightedAdjSet_iff.mp hmem).2.1
  simp [hdiag]

private lemma sum_eigenvalues₀_sq_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℂ} (hB : B.IsHermitian) (hrow : ∀ i : V, ∑ j : V, ‖B i j‖ ^ 2 = 1) :
    ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ 2 = (Fintype.card V : ℝ) := by
  rw [sum_eigenvalues₀_pow_eq_re_trace hB 2, pow_two, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hterm : ∀ i j : V, (B i j * B j i).re = ‖B i j‖ ^ 2 := by
    intro i j
    have hji : B j i = star (B i j) :=
      (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq j) i :
        star (B i j) = B j i).symm
    rw [hji]
    change (B i j * starRingEnd ℂ (B i j)).re = ‖B i j‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma sum_eigenvalues₀_cube_eq_zero_of_cliqueFree_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hcf : G.CliqueFree 3) {B : Matrix V V ℂ}
    (hB : B.IsHermitian) (hmem : B ∈ G.hermitianWeightedAdjSet) :
    ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ 3 = 0 := by
  rw [sum_eigenvalues₀_pow_eq_re_trace hB 3, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  rw [Matrix.trace]
  have hzero : ∀ i j k : V, B i j * B j k * B k i = 0 := by
    intro i j k
    by_contra hnz
    have hij_nz : B i j ≠ 0 := fun h ↦ hnz (by simp [h])
    have hjk_nz : B j k ≠ 0 := fun h ↦ hnz (by simp [h])
    have hki_nz : B k i ≠ 0 := fun h ↦ hnz (by simp [h])
    have hm := mem_hermitianWeightedAdjSet_iff.mp hmem
    have hij_ne : i ≠ j := fun h ↦ hij_nz (h ▸ hm.2.1 i)
    have hjk_ne : j ≠ k := fun h ↦ hjk_nz (h ▸ hm.2.1 j)
    have hki_ne : k ≠ i := fun h ↦ hki_nz (h ▸ hm.2.1 k)
    have hij_adj : G.Adj i j := by_contra fun hna ↦ hij_nz (hm.2.2 i j hij_ne hna)
    have hjk_adj : G.Adj j k := by_contra fun hna ↦ hjk_nz (hm.2.2 j k hjk_ne hna)
    have hki_adj : G.Adj k i := by_contra fun hna ↦ hki_nz (hm.2.2 k i hki_ne hna)
    exact hcf {i, j, k} (is3Clique_triple_iff.mpr ⟨hij_adj, hki_adj.symm, hjk_adj⟩)
  have htr : ∀ i : V, (B * B * B) i i = 0 := fun i ↦ by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ ↦ hzero i j k
  simp [htr]

private lemma sum_eigenvalues₀_pow_four_le_of_c4Free {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} (hfree : (cycleGraph 4).Free G) {B : Matrix V V ℂ}
    (hB : B.IsHermitian) (hmem : B ∈ G.hermitianWeightedAdjSet)
    (hrow : ∀ i : V, ∑ j : V, ‖B i j‖ ^ 2 = 1) :
    ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ 4 ≤ 2 * (Fintype.card V : ℝ) := by
  classical
  rw [sum_eigenvalues₀_pow_eq_re_trace hB 4, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  have hB2 : (B ^ 2).IsHermitian := by
    rw [pow_two]
    exact Matrix.isHermitian_mul_conjTranspose_self B |> fun h ↦ by
      simpa [hB.eq] using h
  have htr_eq : ((B ^ 2 * B ^ 2).trace).re = ∑ i : V, ∑ l : V, ‖(B ^ 2) i l‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hli : (B ^ 2) l i = star ((B ^ 2) i l) :=
      (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB2.eq l) i :
        star ((B ^ 2) i l) = (B ^ 2) l i).symm
    rw [hli]
    change ((B ^ 2) i l * starRingEnd ℂ ((B ^ 2) i l)).re = ‖(B ^ 2) i l‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [htr_eq]
  have hdiag : ∀ i : V, ‖(B ^ 2) i i‖ ^ 2 = 1 := by
    intro i
    have hii : (B ^ 2) i i = 1 := by
      rw [pow_two, Matrix.mul_apply]
      have hterm : ∀ j : V, B i j * B j i = ((‖B i j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
        have hji : B j i = star (B i j) :=
          (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq j) i :
            star (B i j) = B j i).symm
        rw [hji]
        change B i j * starRingEnd ℂ (B i j) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hrow i, Complex.ofReal_one]
    rw [hii, norm_one, one_pow]
  have hoff : ∀ i l : V, i ≠ l →
      ‖(B ^ 2) i l‖ ^ 2 = ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 := by
    intro i l hil
    have hBil : (B ^ 2) i l = ∑ j : V, B i j * B j l := by rw [pow_two, Matrix.mul_apply]
    rw [hBil]
    let S : Finset V := Finset.univ.filter fun j : V ↦ B i j * B j l ≠ 0
    have hS_sub : S ⊆ G.neighborFinset i ∩ G.neighborFinset l := by
      intro j hj
      have hj_nz : B i j * B j l ≠ 0 := (Finset.mem_filter.mp hj).2
      have hij_nz : B i j ≠ 0 := fun h ↦ hj_nz (by simp [h])
      have hjl_nz : B j l ≠ 0 := fun h ↦ hj_nz (by simp [h])
      have hm := mem_hermitianWeightedAdjSet_iff.mp hmem
      have hij_ne : i ≠ j := fun h ↦ hij_nz (h ▸ hm.2.1 i)
      have hjl_ne : j ≠ l := fun h ↦ hjl_nz (h ▸ hm.2.1 j)
      have hij_adj : G.Adj i j := by_contra fun hna ↦ hij_nz (hm.2.2 i j hij_ne hna)
      have hjl_adj : G.Adj j l := by_contra fun hna ↦ hjl_nz (hm.2.2 j l hjl_ne hna)
      simp only [Finset.mem_inter, mem_neighborFinset]
      exact ⟨hij_adj, hjl_adj.symm⟩
    have hcn : (G.neighborFinset i ∩ G.neighborFinset l).card ≤ 1 :=
      (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree) hil
    have hS_card : S.card ≤ 1 := (Finset.card_le_card hS_sub).trans hcn
    rcases Finset.card_le_one_iff_subset_singleton.mp hS_card with ⟨j₀, hj₀⟩
    have hvanish : ∀ j : V, j ≠ j₀ → B i j * B j l = 0 := by
      intro j hjne
      by_contra hnz
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
      exact hjne (Finset.mem_singleton.mp (hj₀ hjS))
    have hsum_eq : ∑ j : V, B i j * B j l = B i j₀ * B j₀ l :=
      Finset.sum_eq_single j₀ (fun j _ hjne ↦ hvanish j hjne)
        (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hnorm_sum_eq :
        ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 = ‖B i j₀‖ ^ 2 * ‖B j₀ l‖ ^ 2 := by
      refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)
      have h0 : ‖B i j * B j l‖ ^ 2 = 0 := by
        rw [hvanish j hjne, norm_zero, zero_pow two_ne_zero]
      simpa [norm_mul, mul_pow] using h0
    rw [hsum_eq, hnorm_sum_eq, norm_mul, mul_pow]
  have hsplit : ∑ i : V, ∑ l : V, ‖(B ^ 2) i l‖ ^ 2 =
      (Fintype.card V : ℝ) +
        ∑ i : V, ∑ l ∈ Finset.univ.erase i, ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 := by
    have h1 : ∀ i : V, ∑ l : V, ‖(B ^ 2) i l‖ ^ 2 =
        1 + ∑ l ∈ Finset.univ.erase i, ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ (fun l ↦ ‖(B ^ 2) i l‖ ^ 2) (Finset.mem_univ i), hdiag i]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      exact hoff i l (Finset.mem_erase.mp hl).1.symm
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hoff_le :
      ∑ i : V, ∑ l ∈ Finset.univ.erase i, ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 ≤
        (Fintype.card V : ℝ) := by
    calc ∑ i : V, ∑ l ∈ Finset.univ.erase i, ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2
        ≤ ∑ i : V, ∑ l : V, ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun l _ _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
      _ = ∑ j : V, (∑ i : V, ‖B i j‖ ^ 2) * (∑ l : V, ‖B j l‖ ^ 2) := by
          have hswap : ∀ i : V, ∑ l : V, ∑ j : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 =
              ∑ j : V, ∑ l : V, ‖B i j‖ ^ 2 * ‖B j l‖ ^ 2 := fun i ↦ Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul_sum]
      _ = ∑ j : V, (1 : ℝ) * 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcol : ∑ i : V, ‖B i j‖ ^ 2 = 1 := by
            have hsym : ∀ i : V, ‖B i j‖ = ‖B j i‖ := fun i ↦ by
              have hij : B i j = star (B j i) :=
                (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq i) j :
                  star (B j i) = B i j).symm
              rw [hij, norm_star]
            simp_rw [hsym]
            exact hrow j
          rw [hcol, hrow j]
      _ = (Fintype.card V : ℝ) := by simp
  linarith

/-- **Normalized $C_4$-free inertia bound (`lem:normalized case`, part (i))**: if `G` is $C_4$-free
and `B ∈ G.hermitianWeightedAdjSet` has unit row `L²` norms, then
`(√3 - 3 / 2) * |V| ≤ n_{≥ 0}(B)`. -/
theorem normalized_c4Free_nonnegInertia {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (cycleGraph 4).Free G) {B : Matrix V V ℂ}
    (hB : B.IsHermitian) (hmem : B ∈ G.hermitianWeightedAdjSet)
    (hrow : ∀ i : V, ∑ j : V, ‖B i j‖ ^ 2 = 1) :
    (Real.sqrt 3 - 3 / 2) * Fintype.card V ≤ hB.nonnegInertia := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hn : 0 < Fintype.card V := Fintype.card_pos
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
    have h1 := sum_eigenvalues₀_eq_zero_of_mem hB hmem
    have h2 := sum_eigenvalues₀_sq_eq_card hB hrow
    have h4_sum := sum_eigenvalues₀_pow_four_le_of_c4Free hfree hB hmem hrow
    have h4 : (∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ 4) / Fintype.card V ≤ 2 :=
      (div_le_iff₀ hn_pos).mpr h4_sum
    have hkw := ProbabilityTheory.card_gt_zero_ge_of_fourth_moment_le_two_fin hn h1 h2 h4
    have hle : ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        0 < hB.eigenvalues₀ i).card : ℝ) ≤ hB.nonnegInertia := by
      exact_mod_cast card_gt_zero_eigenvalues₀_le_nonnegInertia hB
    exact hkw.trans hle

/-- **Normalized girth-$\ge 5$ inertia bound (`lem:normalized case`, part (ii))**:
if `5 ≤ G.egirth` and `B ∈ G.hermitianWeightedAdjSet` has unit row `L²` norms, then
`|V| / 4 ≤ n_{≥ 0}(B)`. -/
theorem normalized_girthFive_nonnegInertia {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hgirth : 5 ≤ G.egirth) {B : Matrix V V ℂ}
    (hB : B.IsHermitian) (hmem : B ∈ G.hermitianWeightedAdjSet)
    (hrow : ∀ i : V, ∑ j : V, ‖B i j‖ ^ 2 = 1) :
    (Fintype.card V : ℝ) / 4 ≤ hB.nonnegInertia := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hn : 0 < Fintype.card V := Fintype.card_pos
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
    obtain ⟨hcf, hfree⟩ := five_le_egirth_iff.mp hgirth
    have h1 := sum_eigenvalues₀_eq_zero_of_mem hB hmem
    have h2 := sum_eigenvalues₀_sq_eq_card hB hrow
    have h3 := sum_eigenvalues₀_cube_eq_zero_of_cliqueFree_three hcf hB hmem
    have h4_sum := sum_eigenvalues₀_pow_four_le_of_c4Free hfree hB hmem hrow
    have h4 : (∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i ^ 4) / Fintype.card V ≤ 2 :=
      (div_le_iff₀ hn_pos).mpr h4_sum
    have hq := ProbabilityTheory.quarter_mul_le_card_gt_zero_of_third_moment_eq_zero_fin
      hn h1 h2 h3 h4
    have hle : ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        0 < hB.eigenvalues₀ i).card : ℝ) ≤ hB.nonnegInertia := by
      exact_mod_cast card_gt_zero_eigenvalues₀_le_nonnegInertia hB
    exact hq.trans hle

end NormalizedCase

/-! ### 3. Main Inertia Bounds via Matrix Scaling (`thm:main`) -/

section MainTheorem

private lemma submatrix_three_block_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {S T : Finset (Fin n)} (hzero : ∀ s ∈ S, ∀ t ∈ T, A s t = 0) :
    let S₁ := S \ T
    let K := S ∩ T
    let T₁ := T \ S
    let U := S ∪ T
    let e : (S₁ ⊕ K ⊕ T₁) ≃ U :=
      { toFun := fun x ↦ match x with
          | .inl a => ⟨a.1, Finset.mem_union_left T (Finset.sdiff_subset a.2)⟩
          | .inr (.inl a) => ⟨a.1, Finset.mem_union_left T (Finset.inter_subset_left a.2)⟩
          | .inr (.inr a) => ⟨a.1, Finset.mem_union_right S (Finset.sdiff_subset a.2)⟩
        invFun := fun u ↦
          if huS : u.1 ∈ S then
            if huT : u.1 ∈ T then .inr (.inl ⟨u.1, Finset.mem_inter.mpr ⟨huS, huT⟩⟩)
            else .inl ⟨u.1, Finset.mem_sdiff.mpr ⟨huS, huT⟩⟩
          else
            .inr (.inr ⟨u.1, Finset.mem_sdiff.mpr
              ⟨(Finset.mem_union.mp u.2).resolve_left huS, huS⟩⟩)
        left_inv := fun x ↦ by
          rcases x with a | (a | a)
          · have ha := Finset.mem_sdiff.mp a.2
            simp [ha.1, ha.2]
          · have ha := Finset.mem_inter.mp a.2
            simp [ha.1, ha.2]
          · have ha := Finset.mem_sdiff.mp a.2
            simp [ha.2]
        right_inv := fun u ↦ by
          by_cases huS : u.1 ∈ S <;> by_cases huT : u.1 ∈ T <;> simp [huS, huT] }
    let f : (S₁ ⊕ K ⊕ T₁) ↪ Fin n :=
      e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let f₁ : S₁ ↪ Fin n := Function.Embedding.subtype (· ∈ S₁)
    let f₂ : T₁ ↪ Fin n := Function.Embedding.subtype (· ∈ T₁)
    A.submatrix f f =
      (A.submatrix f₁ f₁).fromBlocks 0 0
        ((0 : Matrix K K ℂ).fromBlocks 0 0 (A.submatrix f₂ f₂)) := by
  intro S₁ K T₁ U e f f₁ f₂
  have hzero' : ∀ t ∈ T, ∀ s ∈ S, A t s = 0 := fun t ht s hs ↦ by
    have hts : A t s = star (A s t) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq t) s).symm
    rw [hts, hzero s hs t ht, star_zero]
  ext x y
  rcases x with a | (a | a) <;> rcases y with b | (b | b)
  · rfl
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
    exact hzero a.1 (Finset.sdiff_subset a.2) b.1 (Finset.inter_subset_right b.2)
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
    exact hzero a.1 (Finset.sdiff_subset a.2) b.1 (Finset.sdiff_subset b.2)
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    exact hzero' a.1 (Finset.inter_subset_right a.2) b.1 (Finset.sdiff_subset b.2)
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    exact hzero a.1 (Finset.inter_subset_left a.2) b.1 (Finset.inter_subset_right b.2)
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact hzero a.1 (Finset.inter_subset_left a.2) b.1 (Finset.sdiff_subset b.2)
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    exact hzero' a.1 (Finset.sdiff_subset a.2) b.1 (Finset.sdiff_subset b.2)
  · simp only [f, f₁, f₂, e, Matrix.submatrix_apply, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact hzero' a.1 (Finset.sdiff_subset a.2) b.1 (Finset.inter_subset_left b.2)
  · rfl

private lemma nonnegInertia_ge_fin_of_normalized {c : ℝ} (hc0 : 0 ≤ c) (hc_half : c ≤ 1 / 2)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (hP_comap : ∀ {m n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n),
      P G → P (G.comap f))
    (hP_norm : ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, P G → ∀ {B : Matrix (Fin n) (Fin n) ℂ}
      (hB : B.IsHermitian), B ∈ G.hermitianWeightedAdjSet →
      (∀ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 = 1) → c * n ≤ hB.nonnegInertia)
    (n : ℕ) :
    ∀ {G : SimpleGraph (Fin n)}, P G → ∀ {A : Matrix (Fin n) (Fin n) ℂ}
      (hA : A.IsHermitian), A ∈ G.hermitianWeightedAdjSet → c * n ≤ hA.nonnegInertia := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hPG A hA hmem
    rcases le_or_gt n 1 with hn1 | hn1
    · interval_cases n
      · simp
      · have hA0 : A = 0 := by
          ext i j
          fin_cases i; fin_cases j
          exact (mem_hermitianWeightedAdjSet_iff.mp hmem).2.1 0
        have hinert : hA.nonnegInertia = 1 := by
          rw [Matrix.IsHermitian.nonnegInertia_congr hA0 hA Matrix.isHermitian_zero,
            Matrix.IsHermitian.nonnegInertia_zero, Fintype.card_fin]
        rw [hinert]
        simp only [Nat.cast_one, mul_one]
        linarith
    · let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ‖A i j‖ ^ 2
      have hM_symm : M.IsSymm := by
        ext i j
        have hij : A i j = star (A j i) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.eq i) j).symm
        simp [M, hij]
      have hM_nonneg : ∀ i j : Fin n, 0 ≤ M i j := fun i j ↦ sq_nonneg _
      by_cases hHall : ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty →
          (∀ s ∈ S, ∀ t ∈ T, M s t = 0) → S.card + T.card < n
      · have hHall' : ∀ S T : Finset (Fin n), S.Nonempty → T.Nonempty →
            (∀ s ∈ S, ∀ t ∈ T, M s t = 0) → S.card + T.card < Fintype.card (Fin n) := by
          simpa [Fintype.card_fin] using hHall
        obtain ⟨d, hd_pos, hd_ds⟩ :=
          Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_of_card_add_lt
            hM_symm hM_nonneg hHall'
        let Z : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)
        have hZ_unit : IsUnit Z.det := by
          rw [Matrix.det_diagonal]
          refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
          exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd_pos i)).ne'
        let B : Matrix (Fin n) (Fin n) ℂ := Z * A * Zᴴ
        have hB : B.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose Z hA
        have hB_inert : hB.nonnegInertia = hA.nonnegInertia :=
          hA.nonnegInertia_mul_mul_conjTranspose hZ_unit
        have hZ_conj : Zᴴ = Z := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Z, Matrix.conjTranspose_apply]
          · simp [Z, Matrix.conjTranspose_apply, hij, Ne.symm hij]
        have hB_entry : ∀ i j : Fin n,
            B i j = (Real.sqrt (d i) : ℂ) * A i j * (Real.sqrt (d j) : ℂ) := by
          intro i j
          simp [B, hZ_conj, Z, Matrix.diagonal_mul, Matrix.mul_diagonal]
        have hB_mem : B ∈ G.hermitianWeightedAdjSet := by
          rw [mem_hermitianWeightedAdjSet_iff]
          have hm := mem_hermitianWeightedAdjSet_iff.mp hmem
          refine ⟨hB, fun i ↦ ?_, fun i j hij hna ↦ ?_⟩
          · rw [hB_entry, hm.2.1 i, mul_zero, zero_mul]
          · rw [hB_entry, hm.2.2 i j hij hna, mul_zero, zero_mul]
        have hB_row : ∀ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 = 1 := by
          intro i
          have hterm : ∀ j : Fin n, ‖B i j‖ ^ 2 = d i * M i j * d j := fun j ↦ by
            rw [hB_entry]
            have hsdi : 0 ≤ Real.sqrt (d i) := Real.sqrt_nonneg _
            have hsdj : 0 ≤ Real.sqrt (d j) := Real.sqrt_nonneg _
            calc ‖(Real.sqrt (d i) : ℂ) * A i j * (Real.sqrt (d j) : ℂ)‖ ^ 2
                = (Real.sqrt (d i) * ‖A i j‖ * Real.sqrt (d j)) ^ 2 := by
                  simp [Complex.norm_real, Real.norm_of_nonneg hsdi, Real.norm_of_nonneg hsdj]
              _ = Real.sqrt (d i) ^ 2 * ‖A i j‖ ^ 2 * Real.sqrt (d j) ^ 2 := by ring
              _ = d i * M i j * d j := by
                  rw [Real.sq_sqrt (hd_pos i).le, Real.sq_sqrt (hd_pos j).le]
                  rfl
          simp_rw [hterm]
          have hrow_ds := hd_ds.rowSum_eq_one i
          simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using hrow_ds
        rw [← hB_inert]
        exact hP_norm hPG hB hB_mem hB_row
      · push Not at hHall
        obtain ⟨S, T, hS_ne, hT_ne, hM_zero, hcard_ge⟩ := hHall
        have hA_zero : ∀ s ∈ S, ∀ t ∈ T, A s t = 0 := by
          intro s hs t ht
          have h0 : M s t = 0 := hM_zero s hs t ht
          simpa [M] using h0
        set S₁ := S \ T
        set K := S ∩ T
        set T₁ := T \ S
        set U := S ∪ T
        let e : (S₁ ⊕ K ⊕ T₁) ≃ U :=
          { toFun := fun x ↦ match x with
              | .inl a => ⟨a.1, Finset.mem_union_left T (Finset.sdiff_subset a.2)⟩
              | .inr (.inl a) => ⟨a.1, Finset.mem_union_left T (Finset.inter_subset_left a.2)⟩
              | .inr (.inr a) => ⟨a.1, Finset.mem_union_right S (Finset.sdiff_subset a.2)⟩
            invFun := fun u ↦
              if huS : u.1 ∈ S then
                if huT : u.1 ∈ T then .inr (.inl ⟨u.1, Finset.mem_inter.mpr ⟨huS, huT⟩⟩)
                else .inl ⟨u.1, Finset.mem_sdiff.mpr ⟨huS, huT⟩⟩
              else
                .inr (.inr ⟨u.1, Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_union.mp u.2).resolve_left huS, huS⟩⟩)
            left_inv := fun x ↦ by
              rcases x with a | (a | a)
              · have ha := Finset.mem_sdiff.mp a.2; simp [ha.1, ha.2]
              · have ha := Finset.mem_inter.mp a.2; simp [ha.1, ha.2]
              · have ha := Finset.mem_sdiff.mp a.2; simp [ha.2]
            right_inv := fun u ↦ by
              by_cases huS : u.1 ∈ S <;> by_cases huT : u.1 ∈ T <;> simp [huS, huT] }
        let f : (S₁ ⊕ K ⊕ T₁) ↪ Fin n :=
          e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
        let f₁ : S₁ ↪ Fin n := Function.Embedding.subtype (· ∈ S₁)
        let f₂ : T₁ ↪ Fin n := Function.Embedding.subtype (· ∈ T₁)
        have hblock : A.submatrix f f =
            (A.submatrix f₁ f₁).fromBlocks 0 0
              ((0 : Matrix K K ℂ).fromBlocks 0 0 (A.submatrix f₂ f₂)) :=
          submatrix_three_block_eq hA hA_zero
        have hinert_sub : (hA.submatrix f).nonnegInertia ≤ hA.nonnegInertia :=
          hA.nonnegInertia_submatrix_le f
        have hinert_eq : (hA.submatrix f).nonnegInertia =
            (hA.submatrix f₁).nonnegInertia + Fintype.card K +
              (hA.submatrix f₂).nonnegInertia := by
          have hblock_inert := Matrix.IsHermitian.nonnegInertia_fromBlocks_three_zero
            (k := K) (hA.submatrix f₁) (hA.submatrix f₂)
          have hcongr := Matrix.IsHermitian.nonnegInertia_congr hblock (hA.submatrix f)
            ((hA.submatrix f₁).fromBlocks Matrix.conjTranspose_zero
              ((Matrix.isHermitian_zero (n := K) (α := ℂ)).fromBlocks
                Matrix.conjTranspose_zero (hA.submatrix f₂)))
          exact hcongr.trans hblock_inert
        have hS₁_lt : S₁.card < n := by
          have hdisj : Disjoint S₁ T := disjoint_sdiff_self_left
          have hle : (S₁ ∪ T).card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ T)
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hT_pos : 0 < T.card := hT_ne.card_pos
          omega
        have hT₁_lt : T₁.card < n := by
          have hdisj : Disjoint T₁ S := disjoint_sdiff_self_left
          have hle : (T₁ ∪ S).card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (T₁ ∪ S)
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hS_pos : 0 < S.card := hS_ne.card_pos
          omega
        let e₁ : Fin S₁.card ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
        let g₁ : Fin S₁.card ↪ Fin n := e₁.toEmbedding.trans f₁
        have hB₁_inert :
            (hA.submatrix g₁).nonnegInertia ≤ (hA.submatrix f₁).nonnegInertia := by
          have hsub : (A.submatrix f₁ f₁).submatrix e₁ e₁ = A.submatrix g₁ g₁ := rfl
          have hle := (hA.submatrix f₁).nonnegInertia_submatrix_le e₁.toEmbedding
          exact (Matrix.IsHermitian.nonnegInertia_congr hsub
            ((hA.submatrix f₁).submatrix e₁) (hA.submatrix g₁)).symm.trans_le hle
        have hIH₁ := ih S₁.card hS₁_lt (hP_comap g₁ hPG) (hA.submatrix g₁)
          (hermitianWeightedAdjSet_submatrix hmem g₁)
        have hS₁_bound : c * (S₁.card : ℝ) ≤ (hA.submatrix f₁).nonnegInertia :=
          hIH₁.trans (by exact_mod_cast hB₁_inert)
        let e₂ : Fin T₁.card ≃ T₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe T₁)).symm
        let g₂ : Fin T₁.card ↪ Fin n := e₂.toEmbedding.trans f₂
        have hB₂_inert :
            (hA.submatrix g₂).nonnegInertia ≤ (hA.submatrix f₂).nonnegInertia := by
          have hsub : (A.submatrix f₂ f₂).submatrix e₂ e₂ = A.submatrix g₂ g₂ := rfl
          have hle := (hA.submatrix f₂).nonnegInertia_submatrix_le e₂.toEmbedding
          exact (Matrix.IsHermitian.nonnegInertia_congr hsub
            ((hA.submatrix f₂).submatrix e₂) (hA.submatrix g₂)).symm.trans_le hle
        have hIH₂ := ih T₁.card hT₁_lt (hP_comap g₂ hPG) (hA.submatrix g₂)
          (hermitianWeightedAdjSet_submatrix hmem g₂)
        have hT₁_bound : c * (T₁.card : ℝ) ≤ (hA.submatrix f₂).nonnegInertia :=
          hIH₂.trans (by exact_mod_cast hB₂_inert)
        have hK_eq : Fintype.card K = K.card := Fintype.card_coe K
        have hS_sum : S₁.card + K.card = S.card := Finset.card_sdiff_add_card_inter S T
        have hT_sum : T₁.card + K.card = T.card := by
          simpa [T₁, K, Finset.inter_comm] using Finset.card_sdiff_add_card_inter T S
        have hcard_real :
            (n : ℝ) ≤ (S₁.card : ℝ) + (T₁.card : ℝ) + 2 * (K.card : ℝ) := by
          exact_mod_cast (by omega : n ≤ S₁.card + T₁.card + 2 * K.card)
        have hcK : 2 * c * (K.card : ℝ) ≤ (K.card : ℝ) := by
          have h2c : 2 * c ≤ 1 := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) K.card]
        have hinert_real :
            ((hA.submatrix f₁).nonnegInertia : ℝ) + (K.card : ℝ) +
              ((hA.submatrix f₂).nonnegInertia : ℝ) ≤ (hA.nonnegInertia : ℝ) := by
          have hle : (hA.submatrix f₁).nonnegInertia + K.card +
              (hA.submatrix f₂).nonnegInertia ≤ hA.nonnegInertia := by
            rw [← hK_eq, ← hinert_eq]
            exact hinert_sub
          exact_mod_cast hle
        calc c * (n : ℝ)
            ≤ c * ((S₁.card : ℝ) + (T₁.card : ℝ) + 2 * (K.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard_real hc0
          _ = c * (S₁.card : ℝ) + c * (T₁.card : ℝ) + 2 * c * (K.card : ℝ) := by ring
          _ ≤ ((hA.submatrix f₁).nonnegInertia : ℝ) +
              ((hA.submatrix f₂).nonnegInertia : ℝ) + (K.card : ℝ) := by linarith
          _ ≤ (hA.nonnegInertia : ℝ) := by linarith

/-- **Main inertia bound for $C_4$-free graphs (`thm:main`, part (i))**: for every finite
$C_4$-free simple graph `G` and every Hermitian weighted adjacency matrix
`A ∈ G.hermitianWeightedAdjSet`, `(√3 - 3 / 2) * |V| ≤ n_{≥ 0}(A)`. -/
theorem c4Free_nonnegInertia_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (cycleGraph 4).Free G) {A : Matrix V V ℂ}
    (hA : A.IsHermitian) (hmem : A ∈ G.hermitianWeightedAdjSet) :
    (Real.sqrt 3 - 3 / 2) * Fintype.card V ≤ hA.nonnegInertia := by
  have hbeta_pos : 0 ≤ Real.sqrt 3 - 3 / 2 := ProbabilityTheory.fourthMomentBeta_pos.le
  have hbeta_half : Real.sqrt 3 - 3 / 2 ≤ 1 / 2 := by
    have hsq : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  have hfin := nonnegInertia_ge_fin_of_normalized hbeta_pos hbeta_half
    (fun {n} H ↦ (cycleGraph 4).Free H) (fun f hH ↦ Free.comap hH f)
    (fun {n} {H} hH {B} hB hm hr ↦ by
      simpa [Fintype.card_fin] using normalized_c4Free_nonnegInertia hH hB hm hr)
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  have hinert_le : (hA.submatrix e.toEmbedding).nonnegInertia ≤ hA.nonnegInertia :=
    hA.nonnegInertia_submatrix_le e.toEmbedding
  have hbound := hfin n (Free.comap hfree e.toEmbedding) (hA.submatrix e.toEmbedding)
    (hermitianWeightedAdjSet_submatrix hmem e.toEmbedding)
  exact hbound.trans (by exact_mod_cast hinert_le)

/-- **Main inertia bound for girth-$\ge 5$ graphs (`thm:main`, part (ii))**: for every finite
simple graph `G` with `5 ≤ G.egirth` and every Hermitian weighted adjacency matrix
`A ∈ G.hermitianWeightedAdjSet`, `|V| / 4 ≤ n_{≥ 0}(A)`. -/
theorem girthFive_nonnegInertia_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hgirth : 5 ≤ G.egirth) {A : Matrix V V ℂ}
    (hA : A.IsHermitian) (hmem : A ∈ G.hermitianWeightedAdjSet) :
    (Fintype.card V : ℝ) / 4 ≤ hA.nonnegInertia := by
  have hfin := nonnegInertia_ge_fin_of_normalized (c := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (fun {n} H ↦ 5 ≤ H.egirth) (fun f hH ↦ le_egirth_comap hH f)
    (fun {n} {H} hH {B} hB hm hr ↦ by
      simpa [Fintype.card_fin, div_eq_mul_inv, mul_comm] using
        normalized_girthFive_nonnegInertia hH hB hm hr)
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  have hinert_le : (hA.submatrix e.toEmbedding).nonnegInertia ≤ hA.nonnegInertia :=
    hA.nonnegInertia_submatrix_le e.toEmbedding
  have hbound := hfin n (le_egirth_comap hgirth e.toEmbedding) (hA.submatrix e.toEmbedding)
    (hermitianWeightedAdjSet_submatrix hmem e.toEmbedding)
  have hbound' : (Fintype.card V : ℝ) / 4 ≤ (hA.submatrix e.toEmbedding).nonnegInertia := by
    simpa [div_eq_mul_inv, mul_comm] using hbound
  exact hbound'.trans (by exact_mod_cast hinert_le)

end MainTheorem

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness on `cycleGraph 5`: a nonzero strictly complex Hermitian weighted
adjacency matrix `A` on `cycleGraph 5` (which satisfies `5 ≤ egirth` and `(cycleGraph 4).Free`)
jointly satisfies every hypothesis of both parts of `thm:main` and achieves
`5 / 4 ≤ n_{≥ 0}(A)`. -/
theorem cycleGraph_five_nonnegInertia_witness :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℂ) (hA : A.IsHermitian),
      A ≠ 0 ∧ 5 ≤ (cycleGraph 5).egirth ∧ (cycleGraph 4).Free (cycleGraph 5) ∧
      A ∈ (cycleGraph 5).hermitianWeightedAdjSet ∧
      (5 : ℝ) / 4 ≤ hA.nonnegInertia ∧
      (Real.sqrt 3 - 3 / 2) * 5 ≤ hA.nonnegInertia := by
  let A : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then Complex.I
    else if i = 1 ∧ j = 0 then -Complex.I
    else if (cycleGraph 5).Adj i j then 1
    else 0
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, cycleGraph_adj]
  have hA_ne : A ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [A] at h01
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    revert a b c hab hac hbc
    decide
  have hc4 : (cycleGraph 4).Free (cycleGraph 5) := by
    rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
    decide
  have hgirth : 5 ≤ (cycleGraph 5).egirth := five_le_egirth_iff.mpr ⟨hcf, hc4⟩
  have hmem : A ∈ (cycleGraph 5).hermitianWeightedAdjSet := by
    rw [mem_hermitianWeightedAdjSet_iff]
    refine ⟨hA, fun u ↦ ?_, fun u v huv hna ↦ ?_⟩
    · fin_cases u <;> simp [A]
    · have hadj01 : (cycleGraph 5).Adj 0 1 := by decide
      have hadj10 : (cycleGraph 5).Adj 1 0 := by decide
      have hne01 : ¬ (u = 0 ∧ v = 1) := by
        rintro ⟨rfl, rfl⟩
        exact hna hadj01
      have hne10 : ¬ (u = 1 ∧ v = 0) := by
        rintro ⟨rfl, rfl⟩
        exact hna hadj10
      simp [A, hne01, hne10, hna]
  have hg5 : (5 : ℝ) / 4 ≤ hA.nonnegInertia := by
    simpa [Fintype.card_fin] using girthFive_nonnegInertia_ge hgirth hA hmem
  have hc4_bound : (Real.sqrt 3 - 3 / 2) * 5 ≤ hA.nonnegInertia := by
    simpa [Fintype.card_fin] using c4Free_nonnegInertia_ge hc4 hA hmem
  exact ⟨A, hA, hA_ne, hgirth, hc4, hmem, hg5, hc4_bound⟩

end Witness

end SimpleGraph

end Papers.arxiv_2312_04925
