module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.Defs
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perturbed Complete Bipartite Graphs and Spectral Gap Density

Formalization of `paper-clean.tex:252-342` (`K_{m,m}^{-e}`, `K_{m,m}^{+e}`, middle eigenvalues
and spectral gap density for `K_{m₁, m₂}`).

## Main declarations

- **Edge-deleted balanced complete bipartite graphs (`K_{m,m}^{-e}`)**:
  `connected_completeEquipartiteMinusEdge`, `charpoly_adjMatrix_completeEquipartiteMinusEdge`,
  `roots_charpoly_completeEquipartiteMinusEdge`, `lambdaPlus_completeEquipartiteMinusEdge`,
  `lambdaMinus_completeEquipartiteMinusEdge`, `spectralGap_completeEquipartiteMinusEdge`,
  `two_mul_sqrt_lt_spectralGap_completeEquipartiteMinusEdge`,
  `spectralGap_completeEquipartiteMinusEdge_lt_two_mul_sqrt`,
  `tendsto_spectralGap_completeEquipartiteMinusEdge`.
- **Edge-added balanced complete bipartite graphs (`K_{m,m}^{+e}`) and `m = 2` counterexample**:
  `completeBipartitePlusEdgeCubic`, `charpoly_adjMatrix_completeBipartitePlusEdge_two`,
  `completeBipartitePlusEdge_two_counterexample`, `charpoly_adjMatrix_completeBipartitePlusEdge`,
  `exists_roots_completeBipartitePlusEdgeCubic`, `lambdaMinus_completeBipartitePlusEdge`,
  `lambdaPlus_completeBipartitePlusEdge_isRoot`, `roots_charpoly_completeBipartitePlusEdge`,
  `lambdaPlus_completeBipartitePlusEdge_asymptotic_bound`,
  `lambdaPlus_completeBipartitePlusEdge_isBigO`, `tendsto_lambdaPlus_completeBipartitePlusEdge`,
  `tendsto_spectralGap_completeBipartitePlusEdge`,
  `tendsto_spectralIndex_completeBipartitePlusEdge`.
- **Complete bipartite middle eigenvalues and density**: `avgDegree_completeBipartiteGraph`,
  `completeBipartiteGraph_middle_eigenvalues_sub_le_sqrt_avgDegree`,
  `completeBipartiteGraph_one_one_middle_eigenvalues_counterexample`,
  `exists_completeBipartiteGraph_spectralGap_mem_Icc`.

## Source correspondence

- `paper-clean.tex:254-311`: Proposition `\label{Km1m2-e}` (`completeEquipartiteMinusEdge 2 m`).
- `paper-clean.tex:317-325`: Proposition `\label{Km1m2+e}` (`completeBipartitePlusEdge m`).
- `paper-clean.tex:329-331`: Remark citing `\cite{FoPi}` (`completeBipartiteGraph`).
- `paper-clean.tex:336-342`: Density of `Λ^{gap}` for complete bipartite graphs.

## Formalization Notes

- `paper-clean.tex:317-325` (`arXiv:2306.06860`, Proposition `\label{Km1m2+e}`): the proposition
  is stated for `K_{m,m}^{+e}` of order `2m` without restricting to `m ≥ 3`. At `m = 2`,
  `completeBipartitePlusEdge 2` is connected on `4` vertices with characteristic polynomial
  `X * (X + 1) * (X ^ 2 - X - 4)`: `0` has multiplicity `1` (not `0`), `0` is a root of the
  cubic `λ^2 * (1 - λ) - 2 * (2 - 2 - 2 * λ)`, and `λ_+(K_{2,2}^{+e}) = (1 + √17) / 2 > 1`. The
  repaired ordering and asymptotic statement holds for `3 ≤ m`, with the `m = 2` counterexample
  formalized in `completeBipartitePlusEdge_two_counterexample`.
- `paper-clean.tex:329-331` (`arXiv:2306.06860`, Remark citing `\cite{FoPi}`): the bound
  `λ_{m/2} - λ_{1+m/2} ≤ √d` for `K_{m₁, m₂}` is stated without `m ≥ 4` (or evenness of `m` for
  1-based indexing). At `m₁ = m₂ = 1` (`K_{1,1} ≅ K_2`, even order `m = 2`), `d = 1` and
  `λ_1 - λ_2 = 1 - (-1) = 2 > 1 = √d`. The repaired bound under `4 ≤ m₁ + m₂` and
  `Even (m₁ + m₂)` is proved in `completeBipartiteGraph_middle_eigenvalues_sub_le_sqrt_avgDegree`,
  with the `K_{1,1}` counterexample formalized in
  `completeBipartiteGraph_one_one_middle_eigenvalues_counterexample`.
-/

public section

namespace Papers.arxiv_2306_06860

open scoped Polynomial Matrix

private lemma exists_adjEigenvalues_eq_of_mem_roots {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ}
    (hr : r ∈ (G.adjMatrix ℝ).charpoly.roots) :
    ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = r := by
  rw [G.roots_charpoly_adjMatrix_real] at hr
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hr; exact ⟨i, hi⟩

private lemma adjEigenvalues_mem_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ∈ (G.adjMatrix ℝ).charpoly.roots := by
  rw [G.roots_charpoly_adjMatrix_real]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩

private lemma lambdaPlus_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ} (hr : 0 < r)
    (hmem : r ∈ (G.adjMatrix ℝ).charpoly.roots)
    (hmin : ∀ x ∈ (G.adjMatrix ℝ).charpoly.roots, 0 < x → r ≤ x) : lambdaPlus G = r :=
  lambdaPlus_eq_of_mem_of_le (exists_adjEigenvalues_eq_of_mem_roots hmem) hr
    fun i hi ↦ hmin _ (adjEigenvalues_mem_roots G i) hi

private lemma lambdaMinus_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ} (hr : r < 0)
    (hmem : r ∈ (G.adjMatrix ℝ).charpoly.roots)
    (hmax : ∀ x ∈ (G.adjMatrix ℝ).charpoly.roots, x < 0 → x ≤ r) : lambdaMinus G = r :=
  lambdaMinus_eq_of_mem_of_ge (exists_adjEigenvalues_eq_of_mem_roots hmem) hr
    fun i hi ↦ hmax _ (adjEigenvalues_mem_roots G i) hi

private lemma adjEigenvalues_eq_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin (Fintype.card V) → ℝ)
    (hf : Antitone f) (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val) :
    G.adjEigenvalues = f := by
  rw [G.adjEigenvalues_def]
  have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort, List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

private lemma quad_factor_of_sum_prod (a b s p : ℝ) (hs : a + b = -s) (hp : a * b = p) :
    Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C p =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [show s = -(a + b) by linarith, ← hp, map_neg, map_add, map_mul]; ring

private lemma roots_X_pow_mul_add_one_mul {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0) :
    (Polynomial.X ^ n * (Polynomial.X + 1) * p).roots =
      Multiset.replicate n 0 + (-1 ::ₘ p.roots) := by
  have h1 : (Polynomial.X : ℝ[X]) ^ n ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
  have h2 : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := by
    simpa using (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) hp),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_pow, Multiset.nsmul_singleton,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) by simp,
    Polynomial.roots_X_sub_C, add_assoc, Multiset.singleton_add]

private lemma roots_X_pow_mul_four {n : ℕ} (a b c d : ℝ) :
    (Polynomial.X ^ n * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
      ((Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d))).roots =
      Multiset.replicate n 0 + {a, b, c, d} := by
  have h1 : (Polynomial.X : ℝ[X]) ^ n ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
  have ha := Polynomial.X_sub_C_ne_zero a; have hb := Polynomial.X_sub_C_ne_zero b
  have hc := Polynomial.X_sub_C_ne_zero c; have hd := Polynomial.X_sub_C_ne_zero d
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 (mul_ne_zero ha hb)) (mul_ne_zero hc hd)),
    Polynomial.roots_mul (mul_ne_zero h1 (mul_ne_zero ha hb)),
    Polynomial.roots_mul (mul_ne_zero ha hb), Polynomial.roots_mul (mul_ne_zero hc hd),
    Polynomial.roots_X_pow, Multiset.nsmul_singleton, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; abel

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, neg_mul,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]; ring

/-! ### 1. Edge-Deleted Balanced Complete Bipartite Graph `K_{m,m}^{-e}` -/

section MinusEdge

/-- For `2 ≤ m`, the edge-deleted balanced complete bipartite graph `K_{m,m}^{-e}` is connected. -/
theorem connected_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.completeEquipartiteMinusEdge 2 m).Connected := by
  have : Nonempty (Fin 2 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  refine ⟨fun u v ↦ ?_⟩; let hub : Fin 2 × Fin m := (0, ⟨1, by omega⟩)
  have hreach : ∀ x : Fin 2 × Fin m,
      (SimpleGraph.completeEquipartiteMinusEdge 2 m).Reachable hub x := by
    rintro ⟨xi, xj⟩; fin_cases xi
    · exact ((by simp [hub] : (SimpleGraph.completeEquipartiteMinusEdge 2 m).Adj hub
        (1, ⟨1, by omega⟩)).reachable).trans (by simp :
        (SimpleGraph.completeEquipartiteMinusEdge 2 m).Adj (1, ⟨1, by omega⟩) (0, xj)).reachable
    · exact (by simp [hub] :
        (SimpleGraph.completeEquipartiteMinusEdge 2 m).Adj hub (1, xj)).reachable
  exact (hreach u).symm.trans (hreach v)

private def minusEdgeSize (m : ℕ) (i : Fin 4) : ℕ := if i.1 < 2 then 1 else m - 1

private def minusEdgeEquiv (m : ℕ) (hm : 2 ≤ m) :
    (Σ i : Fin 4, Fin (minusEdgeSize m i)) ≃ Fin 2 × Fin m where
  toFun u :=
    ⟨⟨u.1.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨if u.1.1 < 2 then 0 else u.2.1 + 1, by
      have hu := u.2.isLt; simp only [minusEdgeSize] at hu; split_ifs at hu ⊢ <;> omega⟩⟩
  invFun v :=
    if v.2.1 = 0 then ⟨⟨v.1.1, by omega⟩, ⟨0, by simp [minusEdgeSize, v.1.isLt]⟩⟩
    else ⟨⟨v.1.1 + 2, by omega⟩,
      ⟨v.2.1 - 1, by have hv := v.2.isLt; simp [minusEdgeSize]; omega⟩⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; simp only [minusEdgeSize] at hj; interval_cases i
    · have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simp
    · have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simp
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; by_cases hj0 : j = 0
    · subst hj0; interval_cases i <;> simp
    · dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
      interval_cases i <;> ext <;> simp <;> omega

/-- Exact characteristic polynomial of `K_{m,m}^{-e}` for `2 ≤ m`:
`X ^ (2 * m - 4) * (X ^ 2 + (m - 1) * X - (m - 1)) * (X ^ 2 - (m - 1) * X - (m - 1))`. -/
theorem charpoly_adjMatrix_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    ((SimpleGraph.completeEquipartiteMinusEdge 2 m).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (2 * m - 4) *
        (Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) - 1) * Polynomial.X -
          Polynomial.C ((m : ℝ) - 1)) *
        (Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) - 1) * Polynomial.X -
          Polynomial.C ((m : ℝ) - 1)) := by
  let p : Fin 4 → ℕ := minusEdgeSize m; let e := minusEdgeEquiv m hm
  let b : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if i.1 % 2 ≠ j.1 % 2 ∧ i.1 + j.1 ≠ 1 then 1 else 0
  have hadj (u v : Σ i : Fin 4, Fin (minusEdgeSize m i)) :
      (SimpleGraph.completeEquipartiteMinusEdge 2 m).Adj (e u) (e v) ↔
        u.1.1 % 2 ≠ v.1.1 % 2 ∧ u.1.1 + v.1.1 ≠ 1 := by
    simp only [SimpleGraph.completeEquipartiteMinusEdge_adj, ne_eq, Fin.ext_iff,
      e, minusEdgeEquiv, Equiv.coe_fn_mk]
    have hu4 := u.1.isLt; have hv4 := v.1.isLt
    split_ifs <;> simp only [and_true, true_and, and_false, false_and,
      or_self, not_false_eq_true] <;> omega
  have hre : Matrix.reindex e.symm e.symm
      ((SimpleGraph.completeEquipartiteMinusEdge 2 m).adjMatrix ℝ) =
      Matrix.blockEquitableMatrix p 0 b := by
    ext u v; rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      SimpleGraph.adjMatrix_apply, Matrix.blockEquitableMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hfst : u.1 = v.1
      · have hnot : ¬ (SimpleGraph.completeEquipartiteMinusEdge 2 m).Adj (e u) (e v) := by
          rw [hadj, hfst]; omega
        simp only [huv, hfst, ↓reduceIte, hnot, Pi.zero_apply]
      · simp only [huv, hfst, ↓reduceIte, hadj u v, b, Matrix.of_apply]
  have hp : ∀ i : Fin 4, 1 ≤ p i := fun i ↦ by dsimp [p, minusEdgeSize]; split_ifs <;> omega
  rw [← Matrix.charpoly_reindex e.symm
      ((SimpleGraph.completeEquipartiteMinusEdge 2 m).adjMatrix ℝ),
    hre, Matrix.charpoly_blockEquitableMatrix p hp 0 b]
  have hprod : (∏ i : Fin 4, (Polynomial.X + Polynomial.C ((0 : Fin 4 → ℝ) i)) ^ (p i - 1)) =
      Polynomial.X ^ (2 * m - 4) := by
    rw [Fin.prod_univ_four]
    change (Polynomial.X + Polynomial.C 0) ^ (1 - 1) * (Polynomial.X + Polynomial.C 0) ^ (1 - 1) *
      (Polynomial.X + Polynomial.C 0) ^ (m - 1 - 1) *
      (Polynomial.X + Polynomial.C 0) ^ (m - 1 - 1) = _
    simp only [map_zero, add_zero, Nat.sub_self, pow_zero, one_mul, ← pow_add]; congr 1; omega
  let Q := Matrix.blockEquitableQuotient p 0 b
  have hsub0 : Q.charmatrix.submatrix Fin.succ (0 : Fin 4).succAbove =
      Matrix.of ![![Q.charmatrix 1 1, Q.charmatrix 1 2, Q.charmatrix 1 3],
        ![Q.charmatrix 2 1, Q.charmatrix 2 2, Q.charmatrix 2 3],
        ![Q.charmatrix 3 1, Q.charmatrix 3 2, Q.charmatrix 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub3 : Q.charmatrix.submatrix Fin.succ (3 : Fin 4).succAbove =
      Matrix.of ![![Q.charmatrix 1 0, Q.charmatrix 1 1, Q.charmatrix 1 2],
        ![Q.charmatrix 2 0, Q.charmatrix 2 1, Q.charmatrix 2 2],
        ![Q.charmatrix 3 0, Q.charmatrix 3 1, Q.charmatrix 3 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ00 : Q.charmatrix 0 0 = Polynomial.X := by
    simp [Q, Matrix.charmatrix_apply_eq, Matrix.blockEquitableQuotient_apply]
  have hQ01 : Q.charmatrix 0 1 = 0 := by
    simp [Q, Matrix.charmatrix_apply_ne, Matrix.blockEquitableQuotient_apply, b]
  have hQ02 : Q.charmatrix 0 2 = 0 := by
    simp [Q, Matrix.charmatrix_apply_ne, Matrix.blockEquitableQuotient_apply, b]
  have hQ03 : Q.charmatrix 0 3 = -Polynomial.C ((m : ℝ) - 1) := by
    simp [Q, Matrix.charmatrix_apply_ne, Matrix.blockEquitableQuotient_apply, p, minusEdgeSize, b,
      Nat.cast_sub (by omega : 1 ≤ m)]
  have hdet0 : (Q.charmatrix.submatrix Fin.succ (0 : Fin 4).succAbove).det = Polynomial.X *
      (Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) - 1) ^ 2 - Polynomial.C ((m : ℝ) - 1)) := by
    rw [hsub0, Matrix.det_fin_three]; simp [Q, Matrix.charmatrix,
      Matrix.blockEquitableQuotient_apply, p, minusEdgeSize, b, Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  have hdet3 : (Q.charmatrix.submatrix Fin.succ (3 : Fin 4).succAbove).det =
      -(Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) - 1)) := by
    rw [hsub3, Matrix.det_fin_three]; simp [Q, Matrix.charmatrix,
      Matrix.blockEquitableQuotient_apply, p, minusEdgeSize, b, Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  have hQchar : Q.charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) - 1) * Polynomial.X - Polynomial.C ((m : ℝ) - 1)) *
      (Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) - 1) * Polynomial.X -
        Polynomial.C ((m : ℝ) - 1)) := by
    rw [Matrix.charpoly, det_fin_four, hQ00, hQ01, hQ02, hQ03, hdet0, hdet3]; ring
  rw [hprod, hQchar]; ring

private lemma minusEdge_r1_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2 := by
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
  linarith [Real.lt_sqrt_of_sq_lt (by nlinarith : ((m : ℝ) - 1) ^ 2 < (m : ℝ) ^ 2 + 2 * m - 3)]

/-- Exact eigenvalue multiset of `K_{m,m}^{-e}` for `2 ≤ m`: `2 * m - 4` zeros and
`±(1 - m ± √(m^2 + 2m - 3)) / 2`. -/
theorem roots_charpoly_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    ((SimpleGraph.completeEquipartiteMinusEdge 2 m).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (2 * m - 4) 0 +
        {(1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2,
          (1 - (m : ℝ) - Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2,
          -((1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2),
          -((1 - (m : ℝ) - Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2)} := by
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
  set d := Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)
  set r₁ := (1 - (m : ℝ) + d) / 2; set r₂ := (1 - (m : ℝ) - d) / 2
  have hsq : d ^ 2 = (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 := Real.sq_sqrt (by nlinarith)
  have hprod : r₁ * r₂ = -((m : ℝ) - 1) := by
    dsimp [r₁, r₂]; rw [show ((1 - (m : ℝ) + d) / 2) * ((1 - (m : ℝ) - d) / 2) =
      ((1 - m) ^ 2 - d ^ 2) / 4 by ring, hsq]; ring
  have hfac1 :
      Polynomial.X ^ 2 + Polynomial.C ((m : ℝ) - 1) * Polynomial.X - Polynomial.C ((m : ℝ) - 1) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [sub_eq_add_neg, ← map_neg]
    exact quad_factor_of_sum_prod r₁ r₂ ((m : ℝ) - 1) (-((m : ℝ) - 1))
      (by dsimp [r₁, r₂]; ring) hprod
  have hfac2 :
      Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) - 1) * Polynomial.X - Polynomial.C ((m : ℝ) - 1) =
        (Polynomial.X - Polynomial.C (-r₁)) * (Polynomial.X - Polynomial.C (-r₂)) := by
    rw [show Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) - 1) * Polynomial.X -
        Polynomial.C ((m : ℝ) - 1) = Polynomial.X ^ 2 + Polynomial.C (-((m : ℝ) - 1)) *
        Polynomial.X + Polynomial.C (-((m : ℝ) - 1)) by simp; ring]
    exact quad_factor_of_sum_prod (-r₁) (-r₂) (-((m : ℝ) - 1)) (-((m : ℝ) - 1))
      (by dsimp [r₁, r₂]; ring) (by rw [neg_mul_neg]; exact hprod)
  rw [charpoly_adjMatrix_completeEquipartiteMinusEdge hm, hfac1, hfac2, roots_X_pow_mul_four]

/-- For `2 ≤ m`, `lambdaPlus (K_{m,m}^{-e}) = (1 - m + √(m^2 + 2m - 3)) / 2`. -/
theorem lambdaPlus_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    lambdaPlus (SimpleGraph.completeEquipartiteMinusEdge 2 m) =
      (1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2 := by
  set r₁ := (1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2 with hr₁
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hd0 : 0 ≤ Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) := Real.sqrt_nonneg _
  refine lambdaPlus_of_roots_eq (minusEdge_r1_pos hm)
    (by rw [roots_charpoly_completeEquipartiteMinusEdge hm, ← hr₁]; simp) fun x hx hpos ↦ ?_
  rw [roots_charpoly_completeEquipartiteMinusEdge hm] at hx
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton] at hx
  dsimp [r₁]; rcases hx with ⟨-, h0⟩ | h | h | h | h <;> linarith

/-- For `2 ≤ m`, `lambdaMinus (K_{m,m}^{-e}) = -(1 - m + √(m^2 + 2m - 3)) / 2`. -/
theorem lambdaMinus_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    lambdaMinus (SimpleGraph.completeEquipartiteMinusEdge 2 m) =
      -((1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2) := by
  set r₁ := (1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) / 2 with hr₁
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hd0 : 0 ≤ Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) := Real.sqrt_nonneg _
  refine lambdaMinus_of_roots_eq (neg_lt_zero.mpr (minusEdge_r1_pos hm))
    (by rw [roots_charpoly_completeEquipartiteMinusEdge hm, ← hr₁]; simp) fun x hx hneg ↦ ?_
  rw [roots_charpoly_completeEquipartiteMinusEdge hm] at hx
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton] at hx
  dsimp [r₁]; rcases hx with ⟨-, h0⟩ | h | h | h | h <;> linarith

/-- For `2 ≤ m`, `spectralGap (K_{m,m}^{-e}) = 1 - m + √(m^2 + 2m - 3)`. -/
theorem spectralGap_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    spectralGap (SimpleGraph.completeEquipartiteMinusEdge 2 m) =
      1 - (m : ℝ) + Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) := by
  rw [spectralGap_def, lambdaPlus_completeEquipartiteMinusEdge hm,
    lambdaMinus_completeEquipartiteMinusEdge hm]; ring

/-- Lower bound for `spectralGap (K_{m,m}^{-e})` (`2 ≤ m`):
`2 * √(1 - 2 / (m + 1)) < spectralGap (K_{m,m}^{-e})`. -/
theorem two_mul_sqrt_lt_spectralGap_completeEquipartiteMinusEdge {m : ℕ} (hm : 2 ≤ m) :
    2 * Real.sqrt (1 - 2 / ((m : ℝ) + 1)) <
      spectralGap (SimpleGraph.completeEquipartiteMinusEdge 2 m) := by
  rw [spectralGap_completeEquipartiteMinusEdge hm]
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set q := Real.sqrt (1 - 2 / ((m : ℝ) + 1))
  have hq_sq : q ^ 2 = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
    rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one hm1]; linarith)]; field_simp; ring
  have hq_lt : q < (m : ℝ) / ((m : ℝ) + 1) := by
    refine (Real.sqrt_lt' (div_pos (by linarith) hm1)).mpr ?_
    rw [show 1 - 2 / ((m : ℝ) + 1) = ((m : ℝ) - 1) / ((m : ℝ) + 1) by field_simp; ring,
      div_pow, div_lt_div_iff₀ hm1 (sq_pos_of_pos hm1)]; nlinarith
  have hmul := mul_lt_mul_of_pos_left hq_lt (by linarith : (0 : ℝ) < 4 * ((m : ℝ) - 1))
  have hsum : 4 * q ^ 2 + 4 * ((m : ℝ) - 1) * q < 4 * ((m : ℝ) - 1) := by
    rw [hq_sq]
    have hid : 4 * (((m : ℝ) - 1) / ((m : ℝ) + 1)) +
        4 * ((m : ℝ) - 1) * ((m : ℝ) / ((m : ℝ) + 1)) = 4 * ((m : ℝ) - 1) := by
      field_simp; ring
    linarith
  have hsq : ((m : ℝ) - 1 + 2 * q) ^ 2 < (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 := by
    linarith [show ((m : ℝ) - 1 + 2 * q) ^ 2 =
      ((m : ℝ) - 1) ^ 2 + 4 * ((m : ℝ) - 1) * q + 4 * q ^ 2 by ring,
      show (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 = ((m : ℝ) - 1) ^ 2 + 4 * ((m : ℝ) - 1) by ring]
  linarith [Real.lt_sqrt_of_sq_lt hsq]

/-- Upper bound for `spectralGap (K_{m,m}^{-e})` (`2 ≤ m`):
`spectralGap (K_{m,m}^{-e}) < 2 * √(1 - 1 / m)`. -/
theorem spectralGap_completeEquipartiteMinusEdge_lt_two_mul_sqrt {m : ℕ} (hm : 2 ≤ m) :
    spectralGap (SimpleGraph.completeEquipartiteMinusEdge 2 m) <
      2 * Real.sqrt (1 - 1 / (m : ℝ)) := by
  rw [spectralGap_completeEquipartiteMinusEdge hm]
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; have hm0 : (0 : ℝ) < m := by linarith
  set q := Real.sqrt (1 - 1 / (m : ℝ))
  have hq_sq : q ^ 2 = ((m : ℝ) - 1) / (m : ℝ) := by
    rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one hm0]; linarith)]; field_simp
  have hq_gt : ((m : ℝ) - 1) / (m : ℝ) < q := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [show 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) by field_simp,
      div_pow, div_lt_div_iff₀ (sq_pos_of_pos hm0) hm0]; nlinarith
  have hmul := mul_lt_mul_of_pos_left hq_gt (by linarith : (0 : ℝ) < 4 * ((m : ℝ) - 1))
  have hsum : 4 * ((m : ℝ) - 1) < 4 * q ^ 2 + 4 * ((m : ℝ) - 1) * q := by
    rw [hq_sq]
    have hid : 4 * (((m : ℝ) - 1) / (m : ℝ)) +
        4 * ((m : ℝ) - 1) * (((m : ℝ) - 1) / (m : ℝ)) = 4 * ((m : ℝ) - 1) := by
      field_simp; ring
    linarith
  have hsq : (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 < ((m : ℝ) - 1 + 2 * q) ^ 2 := by
    linarith [show ((m : ℝ) - 1 + 2 * q) ^ 2 =
      ((m : ℝ) - 1) ^ 2 + 4 * ((m : ℝ) - 1) * q + 4 * q ^ 2 by ring,
      show (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 = ((m : ℝ) - 1) ^ 2 + 4 * ((m : ℝ) - 1) by ring]
  linarith [(Real.sqrt_lt' (by have := Real.sqrt_nonneg (1 - 1 / (m : ℝ)); linarith)).mpr hsq]

/-- Limit of the spectral gap of `K_{m,m}^{-e}`: `Λ^{gap}(K_{m,m}^{-e}) → 2` as `m → ∞`. -/
theorem tendsto_spectralGap_completeEquipartiteMinusEdge :
    Filter.Tendsto
      (fun m : ℕ ↦ spectralGap (SimpleGraph.completeEquipartiteMinusEdge 2 m))
      Filter.atTop (nhds 2) := by
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simp_rw [div_eq_mul_inv, ← one_div]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 : Filter.Tendsto (fun m : ℕ ↦ 2 * Real.sqrt (1 - 2 / ((m : ℝ) + 1)))
      Filter.atTop (nhds 2) := by
    simpa [Real.sqrt_one] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).sqrt
  have h1m : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim2 : Filter.Tendsto (fun m : ℕ ↦ 2 * Real.sqrt (1 - 1 / (m : ℝ)))
      Filter.atTop (nhds 2) := by
    simpa [Real.sqrt_one] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1m).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 hlim2
    (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦
      (two_mul_sqrt_lt_spectralGap_completeEquipartiteMinusEdge hm).le⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦
      (spectralGap_completeEquipartiteMinusEdge_lt_two_mul_sqrt hm).le⟩)

end MinusEdge

/-! ### 2. Edge-Added Balanced Complete Bipartite Graph `K_{m,m}^{+e}` -/

section PlusEdge

/-- The cubic polynomial `X ^ 3 - X ^ 2 - m ^ 2 * X + m * (m - 2)` governing the non-`-1`,
non-`0` eigenvalues of `completeBipartitePlusEdge m`. -/
noncomputable def completeBipartitePlusEdgeCubic (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) ^ 2) * Polynomial.X +
    Polynomial.C ((m : ℝ) * ((m : ℝ) - 2))

/-- Definitional unfolding of `completeBipartitePlusEdgeCubic`. -/
theorem completeBipartitePlusEdgeCubic_def (m : ℕ) :
    completeBipartitePlusEdgeCubic m =
      Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) ^ 2) * Polynomial.X +
        Polynomial.C ((m : ℝ) * ((m : ℝ) - 2)) := by rfl

/-- Evaluation formula for `completeBipartitePlusEdgeCubic`. -/
@[simp, grind =]
theorem completeBipartitePlusEdgeCubic_eval (m : ℕ) (x : ℝ) :
    (completeBipartitePlusEdgeCubic m).eval x =
      x ^ 3 - x ^ 2 - (m : ℝ) ^ 2 * x + (m : ℝ) * ((m : ℝ) - 2) := by
  rw [completeBipartitePlusEdgeCubic_def]; simp

/-- Equivalence between `completeBipartitePlusEdgeCubic m` and `-(λ^2 (1 - λ) - m(m - 2 - m λ))`.
-/
theorem completeBipartitePlusEdgeCubic_eval_eq_neg_paperForm (m : ℕ) (x : ℝ) :
    (completeBipartitePlusEdgeCubic m).eval x =
      -(x ^ 2 * (1 - x) - (m : ℝ) * ((m : ℝ) - 2 - (m : ℝ) * x)) := by
  rw [completeBipartitePlusEdgeCubic_eval]; ring

private def plusEdgeTwoEquiv : (Σ _ : Fin 2, Fin 2) ≃ Fin 2 × Fin 2 where
  toFun u := (u.1, u.2); invFun v := ⟨v.1, v.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Characteristic polynomial of `K_{2,2}^{+e}`: `X * (X + 1) * (X ^ 2 - X - 4)`. -/
theorem charpoly_adjMatrix_completeBipartitePlusEdge_two :
    ((completeBipartitePlusEdge 2).adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X - 4) := by
  let p : Fin 2 → ℕ := fun _ ↦ 2; let d : Fin 2 → ℝ := 0; let c : Fin 2 → ℝ := ![1, 0]
  let b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hre : Matrix.reindex plusEdgeTwoEquiv.symm plusEdgeTwoEquiv.symm
      ((completeBipartitePlusEdge 2).adjMatrix ℝ) =
      Matrix.shiftedBlockEquitableMatrix p d c b := by
    ext ⟨i, a⟩ ⟨j, a'⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases a' <;>
      simp [Matrix.reindex_apply, plusEdgeTwoEquiv, SimpleGraph.adjMatrix_apply,
        completeBipartitePlusEdge_adj, Matrix.shiftedBlockEquitableMatrix_apply, p, d, c, b]
  rw [← Matrix.charpoly_reindex plusEdgeTwoEquiv.symm
      ((completeBipartitePlusEdge 2).adjMatrix ℝ),
    hre, Matrix.charpoly_shiftedBlockEquitableMatrix p (fun _ ↦ by decide) d c b,
    Fin.prod_univ_two]
  have hQ : (Matrix.shiftedBlockEquitableQuotient p d c b).charpoly =
      Polynomial.X ^ 2 - Polynomial.X - 4 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, Matrix.shiftedBlockEquitableQuotient_apply, p, d, c, b, map_ofNat]
    ring
  rw [hQ]; simp only [p, d, c, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.reduceSub, pow_one, zero_sub, sub_zero, map_zero, map_neg, map_one]; ring

/-- Counterexample witness at `m = 2`: `completeBipartitePlusEdge 2` is connected on `4` vertices
with characteristic polynomial `X * (X + 1) * (X ^ 2 - X - 4)`, `0` has multiplicity `1` (not `0`),
`0` is a root of `completeBipartitePlusEdgeCubic 2`, `lambdaPlus = (1 + √17) / 2 > 1`,
`lambdaMinus = -1`, and `spectralGap = (3 + √17) / 2`. -/
theorem completeBipartitePlusEdge_two_counterexample :
    (completeBipartitePlusEdge 2).Connected ∧
      Fintype.card (Fin 2 × Fin 2) = 4 ∧
      ((completeBipartitePlusEdge 2).adjMatrix ℝ).charpoly =
        Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X - 4) ∧
      (completeBipartitePlusEdgeCubic 2).IsRoot 0 ∧
      (Finset.univ.filter fun i ↦ (completeBipartitePlusEdge 2).adjEigenvalues i = 0).card = 1 ∧
      lambdaPlus (completeBipartitePlusEdge 2) = (1 + Real.sqrt 17) / 2 ∧
      1 < lambdaPlus (completeBipartitePlusEdge 2) ∧
      lambdaMinus (completeBipartitePlusEdge 2) = -1 ∧
      spectralGap (completeBipartitePlusEdge 2) = (3 + Real.sqrt 17) / 2 := by
  let r₁ := (1 + Real.sqrt 17) / 2; let r₂ := (1 - Real.sqrt 17) / 2
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h4lt : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hfac : Polynomial.X ^ 2 - Polynomial.X - 4 =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have hprod : r₁ * r₂ = -4 := by
      dsimp [r₁, r₂]; rw [show ((1 + Real.sqrt 17) / 2) * ((1 - Real.sqrt 17) / 2) =
        (1 - Real.sqrt 17 ^ 2) / 4 by ring, hsq17]; norm_num
    rw [show (Polynomial.X ^ 2 - Polynomial.X - 4 : ℝ[X]) =
      Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C (-4) by
      simp only [map_neg, map_one, map_ofNat]; ring]
    exact quad_factor_of_sum_prod r₁ r₂ (-1) (-4) (by dsimp [r₁, r₂]; ring) hprod
  have hroots : ((completeBipartitePlusEdge 2).adjMatrix ℝ).charpoly.roots = {0, -1, r₁, r₂} := by
    rw [charpoly_adjMatrix_completeBipartitePlusEdge_two, hfac,
      show Polynomial.X * (Polynomial.X + 1) * ((Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂)) = Polynomial.X ^ 1 * (Polynomial.X + 1) *
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) by ring,
      roots_X_pow_mul_add_one_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
        (Polynomial.X_sub_C_ne_zero r₂)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁)
        (Polynomial.X_sub_C_ne_zero r₂)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.replicate_one, Multiset.singleton_add, Multiset.insert_eq_cons]
  have hmult0 : (Finset.univ.filter fun i ↦
      (completeBipartitePlusEdge 2).adjEigenvalues i = 0).card = 1 := by
    have heq : (Finset.univ.filter fun i ↦ (completeBipartitePlusEdge 2).adjEigenvalues i = 0).card
        = (((completeBipartitePlusEdge 2).adjMatrix ℝ).charpoly.roots.filter (· = 0)).card := by
      rw [(completeBipartitePlusEdge 2).roots_charpoly_adjMatrix_real, Multiset.filter_map,
        Multiset.card_map]; rfl
    rw [heq, hroots]
    simp [show r₁ ≠ 0 by dsimp [r₁]; linarith, show r₂ ≠ 0 by dsimp [r₂]; linarith]
  have hlp : lambdaPlus (completeBipartitePlusEdge 2) = r₁ := by
    refine lambdaPlus_of_roots_eq (by dsimp [r₁]; linarith) (by rw [hroots]; simp) fun x hx _ ↦ ?_
    rw [hroots] at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    dsimp [r₁, r₂] at *; rcases hx with h | h | h | h <;> linarith
  have hlm : lambdaMinus (completeBipartitePlusEdge 2) = -1 := by
    refine lambdaMinus_of_roots_eq (by norm_num) (by rw [hroots]; simp) fun x hx _ ↦ ?_
    rw [hroots] at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    dsimp [r₁, r₂] at *; rcases hx with h | h | h | h <;> linarith
  refine ⟨connected_completeBipartitePlusEdge (by decide), by simp,
    charpoly_adjMatrix_completeBipartitePlusEdge_two, by simp [Polynomial.IsRoot.def],
    hmult0, hlp, by rw [hlp]; dsimp [r₁]; linarith, hlm,
    by rw [spectralGap_def, hlp, hlm]; dsimp [r₁]; ring⟩

private def plusEdgeSize (m : ℕ) (i : Fin 3) : ℕ :=
  if i.1 = 0 then 2 else if i.1 = 1 then m - 2 else m

private def plusEdgeToFun (m : ℕ) (hm : 3 ≤ m) (u : Σ i : Fin 3, Fin (plusEdgeSize m i)) :
    Fin 2 × Fin m :=
  ⟨⟨if u.1.1 < 2 then 0 else 1, by split_ifs <;> omega⟩,
    ⟨if u.1.1 = 1 then u.2.1 + 2 else u.2.1, by
      have hu := u.2.isLt; simp only [plusEdgeSize] at hu; split_ifs at hu ⊢ <;> omega⟩⟩

private def plusEdgeInvFun (m : ℕ) (hm : 3 ≤ m) (v : Fin 2 × Fin m) :
    Σ i : Fin 3, Fin (plusEdgeSize m i) :=
  if v.1.1 = 0 then
    if v.2.1 < 2 then ⟨0, ⟨min v.2.1 1, by simp [plusEdgeSize]⟩⟩
    else ⟨1, ⟨v.2.1 - 2, by have hv := v.2.isLt; simp [plusEdgeSize]; omega⟩⟩
  else ⟨2, ⟨v.2.1, by simp [plusEdgeSize]⟩⟩

private def plusEdgeThreeEquiv (m : ℕ) (hm : 3 ≤ m) :
    (Σ i : Fin 3, Fin (plusEdgeSize m i)) ≃ Fin 2 × Fin m where
  toFun := plusEdgeToFun m hm
  invFun := plusEdgeInvFun m hm
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; simp only [plusEdgeSize] at hj; interval_cases i
    · have hj2 : j < 2 := by simpa using hj
      interval_cases j <;> simp [plusEdgeToFun, plusEdgeInvFun]
    · simp [plusEdgeToFun, plusEdgeInvFun]
    · simp [plusEdgeToFun, plusEdgeInvFun]
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; interval_cases i
    · by_cases hj2 : j < 2
      · have hinv : plusEdgeInvFun m hm (⟨0, hi⟩, ⟨j, hj⟩) =
            ⟨0, ⟨min j 1, by simp [plusEdgeSize]⟩⟩ := by simp [plusEdgeInvFun, hj2]
        rw [hinv]; interval_cases j <;> simp [plusEdgeToFun]
      · have hinv : plusEdgeInvFun m hm (⟨0, hi⟩, ⟨j, hj⟩) =
            ⟨1, ⟨j - 2, by simp [plusEdgeSize]; omega⟩⟩ := by simp [plusEdgeInvFun, hj2]
        rw [hinv]; ext <;> simp [plusEdgeToFun]; omega
    · have hinv : plusEdgeInvFun m hm (⟨1, hi⟩, ⟨j, hj⟩) =
          ⟨2, ⟨j, by simp only [plusEdgeSize]; exact hj⟩⟩ := by simp [plusEdgeInvFun]
      rw [hinv]; simp [plusEdgeToFun]

/-- Characteristic polynomial of `K_{m,m}^{+e}` (`2 ≤ m`):
`X ^ (2 * m - 4) * (X + 1) * completeBipartitePlusEdgeCubic m`. -/
theorem charpoly_adjMatrix_completeBipartitePlusEdge {m : ℕ} (hm : 2 ≤ m) :
    ((completeBipartitePlusEdge m).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (2 * m - 4) * (Polynomial.X + 1) * completeBipartitePlusEdgeCubic m := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [charpoly_adjMatrix_completeBipartitePlusEdge_two, completeBipartitePlusEdgeCubic_def]
    simp only [Nat.reduceMul, Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat]
    norm_num; simp only [map_ofNat]; ring
  let p : Fin 3 → ℕ := plusEdgeSize m; let d : Fin 3 → ℝ := 0; let c : Fin 3 → ℝ := ![1, 0, 0]
  let b : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i.1 < 2 ↔ j.1 < 2) then 0 else 1
  let e := plusEdgeThreeEquiv m hm3
  have hadj (u v : Σ i : Fin 3, Fin (plusEdgeSize m i)) :
      (completeBipartitePlusEdge m).Adj (e u) (e v) ↔
        (u ≠ v ∧ u.1.1 = 0 ∧ v.1.1 = 0) ∨ ¬ (u.1.1 < 2 ↔ v.1.1 < 2) := by
    rcases u with ⟨⟨ui, hui⟩, ⟨uj, huj⟩⟩
    rcases v with ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩
    simp only [plusEdgeSize] at huj hvj
    have hsigma : (⟨⟨ui, hui⟩, ⟨uj, huj⟩⟩ : Σ i : Fin 3, Fin (plusEdgeSize m i)) ≠
        ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ ↔ ¬ (ui = vi ∧ uj = vj) := by
      rw [ne_eq, not_iff_not]
      exact ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩,
        fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
    rw [hsigma]
    simp only [completeBipartitePlusEdge_adj, e, plusEdgeThreeEquiv, Equiv.coe_fn_mk,
      plusEdgeToFun]
    interval_cases ui <;> interval_cases vi
    · have huj2 : uj < 2 := by simpa using huj
      have hvj2 : vj < 2 := by simpa using hvj
      interval_cases uj <;> interval_cases vj <;> simp
    all_goals simp
  have hre : Matrix.reindex e.symm e.symm ((completeBipartitePlusEdge m).adjMatrix ℝ) =
      Matrix.shiftedBlockEquitableMatrix p d c b := by
    ext u v; rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      SimpleGraph.adjMatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
    by_cases huv : u = v
    · subst huv; rw [ite_eq_right_iff.mpr (by intro h; have := (hadj u u).mp h; tauto)]; simp [d]
    · by_cases hfst : u.1 = v.1
      · simp only [huv, hfst, ↓reduceIte, hadj u v, c]
        rcases h1 : v.1 with ⟨vi, hvi⟩
        have h2 : u.1.1 = vi := by rw [hfst, h1]
        have h3 : v.1.1 = vi := by rw [h1]
        interval_cases vi <;> simp [huv]
      · have hnot : ¬ (u.1.1 = 0 ∧ v.1.1 = 0) := fun ⟨h1, h2⟩ ↦ hfst (Fin.ext (h1.trans h2.symm))
        simp only [huv, hfst, ↓reduceIte, hadj u v, b, Matrix.of_apply,
          show ¬ (u ≠ v ∧ u.1.1 = 0 ∧ v.1.1 = 0) from fun h ↦ hnot h.2, false_or, ite_not]
  have hp : ∀ i : Fin 3, 1 ≤ p i := fun i ↦ by dsimp [p, plusEdgeSize]; split_ifs <;> omega
  rw [← Matrix.charpoly_reindex e.symm ((completeBipartitePlusEdge m).adjMatrix ℝ),
    hre, Matrix.charpoly_shiftedBlockEquitableMatrix p hp d c b]
  have hprod : (∏ i : Fin 3, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1)) =
      Polynomial.X ^ (2 * m - 4) * (Polynomial.X + 1) := by
    rw [Fin.prod_univ_three]
    change (Polynomial.X - Polynomial.C (0 - 1)) ^ (2 - 1) *
      (Polynomial.X - Polynomial.C (0 - 0)) ^ (m - 2 - 1) *
      (Polynomial.X - Polynomial.C (0 - 0)) ^ (m - 1) = _
    simp only [zero_sub, sub_zero, map_neg, map_one, map_zero, sub_neg_eq_add, Nat.reduceSub,
      pow_one]
    rw [mul_assoc, ← pow_add, show m - 2 - 1 + (m - 1) = 2 * m - 4 by omega, mul_comm]
  have hQ : (Matrix.shiftedBlockEquitableQuotient p d c b).charpoly =
      completeBipartitePlusEdgeCubic m := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, Matrix.shiftedBlockEquitableQuotient_apply, p, plusEdgeSize, d, c, b,
      Nat.cast_sub (by omega : 2 ≤ m), completeBipartitePlusEdgeCubic_def]; ring
  rw [hQ, hprod]; ring

private lemma completeBipartitePlusEdgeCubic_monic (m : ℕ) :
    (completeBipartitePlusEdgeCubic m).Monic := by
  rw [completeBipartitePlusEdgeCubic_def,
    show Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) ^ 2) * Polynomial.X +
        Polynomial.C ((m : ℝ) * ((m : ℝ) - 2)) =
      Polynomial.X ^ 3 + (-Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) ^ 2) * Polynomial.X +
        Polynomial.C ((m : ℝ) * ((m : ℝ) - 2))) by ring]
  exact (Polynomial.monic_X_pow 3).add_of_left (by compute_degree!)

private lemma completeBipartitePlusEdgeCubic_natDegree (m : ℕ) :
    (completeBipartitePlusEdgeCubic m).natDegree = 3 := by
  rw [completeBipartitePlusEdgeCubic_def]; compute_degree!

private lemma ivt_root_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hfa : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases hfa with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, hfx⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, hfx⟩

/-- For `3 ≤ m`, `completeBipartitePlusEdgeCubic m` splits over `ℝ` into three distinct real roots
`λ₃ < -1 < 0 < λ₂ < 1 < m < λ₁`. -/
theorem exists_roots_completeBipartitePlusEdgeCubic {m : ℕ} (hm : 3 ≤ m) :
    ∃ lam3 lam2 lam1 : ℝ,
      -(m : ℝ) - 1 < lam3 ∧ lam3 < -1 ∧ 0 < lam2 ∧ lam2 < 1 ∧
      (m : ℝ) < lam1 ∧ lam1 < (m : ℝ) + 1 ∧
      (completeBipartitePlusEdgeCubic m).roots = {lam3, lam2, lam1} ∧
      completeBipartitePlusEdgeCubic m =
        (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam2) *
          (Polynomial.X - Polynomial.C lam1) := by
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hc := (completeBipartitePlusEdgeCubic m).continuous
  obtain ⟨lam3, ⟨h3a, h3b⟩, hf3⟩ := @ivt_root_Ioo _ hc (-(m : ℝ) - 1) (-1) (by linarith)
    (Or.inl ⟨by rw [completeBipartitePlusEdgeCubic_eval]; nlinarith,
      by rw [completeBipartitePlusEdgeCubic_eval]; nlinarith⟩)
  obtain ⟨lam2, ⟨h2a, h2b⟩, hf2⟩ := @ivt_root_Ioo _ hc 0 1 (by norm_num)
    (Or.inr ⟨by rw [completeBipartitePlusEdgeCubic_eval]; nlinarith,
      by rw [completeBipartitePlusEdgeCubic_eval]; nlinarith⟩)
  obtain ⟨lam1, ⟨h1a, h1b⟩, hf1⟩ := @ivt_root_Ioo _ hc (m : ℝ) ((m : ℝ) + 1) (by linarith)
    (Or.inl ⟨by rw [completeBipartitePlusEdgeCubic_eval]; nlinarith,
      by rw [completeBipartitePlusEdgeCubic_eval]; nlinarith⟩)
  have hne := (completeBipartitePlusEdgeCubic_monic m).ne_zero
  have hr3 := (Polynomial.mem_roots hne).mpr hf3; have hr2 := (Polynomial.mem_roots hne).mpr hf2
  have hr1 := (Polynomial.mem_roots hne).mpr hf1
  have hle : ({lam3, lam2, lam1} : Multiset ℝ) ≤ (completeBipartitePlusEdgeCubic m).roots :=
    (Multiset.le_iff_subset (by simp [show lam3 ≠ lam2 by linarith, show lam3 ≠ lam1 by linarith,
      show lam2 ≠ lam1 by linarith])).mpr fun x hx ↦ by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  have hroots_eq : (completeBipartitePlusEdgeCubic m).roots = {lam3, lam2, lam1} :=
    (Multiset.eq_of_le_of_card_le hle ((Polynomial.card_roots' _).trans_eq
      (by rw [completeBipartitePlusEdgeCubic_natDegree]; simp))).symm
  have hsplits : (completeBipartitePlusEdgeCubic m).Splits := Polynomial.splits_iff_card_roots.mpr
    (by rw [hroots_eq, completeBipartitePlusEdgeCubic_natDegree]; simp)
  have hprod : completeBipartitePlusEdgeCubic m =
      (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam2) *
        (Polynomial.X - Polynomial.C lam1) := by
    have hsp := hsplits.eq_prod_roots
    rw [(completeBipartitePlusEdgeCubic_monic m).leadingCoeff, map_one, one_mul, hroots_eq] at hsp
    simpa [mul_assoc] using hsp
  exact ⟨lam3, lam2, lam1, h3a, h3b, h2a, h2b, h1a, h1b, hroots_eq, hprod⟩

private lemma roots_charpoly_completeBipartitePlusEdge_of_cubic {m : ℕ} (hm : 3 ≤ m)
    {s : Multiset ℝ} (hs : (completeBipartitePlusEdgeCubic m).roots = s) :
    ((completeBipartitePlusEdge m).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (2 * m - 4) 0 + (-1 ::ₘ s) := by
  rw [charpoly_adjMatrix_completeBipartitePlusEdge (hm.trans' (by decide)),
    roots_X_pow_mul_add_one_mul (completeBipartitePlusEdgeCubic_monic m).ne_zero, hs]

/-- For `3 ≤ m`, the largest negative eigenvalue of `K_{m,m}^{+e}` is `lambdaMinus = -1`. -/
theorem lambdaMinus_completeBipartitePlusEdge {m : ℕ} (hm : 3 ≤ m) :
    lambdaMinus (completeBipartitePlusEdge m) = -1 := by
  obtain ⟨lam3, lam2, lam1, -, h3b, h2a, -, h1a, -, hroots_c, -⟩ :=
    exists_roots_completeBipartitePlusEdgeCubic hm
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hroots := roots_charpoly_completeBipartitePlusEdge_of_cubic hm hroots_c
  refine lambdaMinus_of_roots_eq (by norm_num) (by rw [hroots]; simp) fun x hx hneg ↦ ?_
  rw [hroots] at hx
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with ⟨-, h0⟩ | h | h | h | h <;> linarith

/-- For `3 ≤ m`, `lambdaPlus (K_{m,m}^{+e})` is the unique root `λ₂ ∈ (0, 1)` of
`completeBipartitePlusEdgeCubic m`. -/
theorem lambdaPlus_completeBipartitePlusEdge_isRoot {m : ℕ} (hm : 3 ≤ m) :
    (completeBipartitePlusEdgeCubic m).IsRoot (lambdaPlus (completeBipartitePlusEdge m)) ∧
      0 < lambdaPlus (completeBipartitePlusEdge m) ∧
      lambdaPlus (completeBipartitePlusEdge m) < 1 := by
  obtain ⟨lam3, lam2, lam1, -, h3b, h2a, h2b, h1a, -, hroots_c, -⟩ :=
    exists_roots_completeBipartitePlusEdgeCubic hm
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hroots := roots_charpoly_completeBipartitePlusEdge_of_cubic hm hroots_c
  have hlp : lambdaPlus (completeBipartitePlusEdge m) = lam2 := by
    refine lambdaPlus_of_roots_eq h2a (by rw [hroots]; simp) fun x hx hpos ↦ ?_
    rw [hroots] at hx
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with ⟨-, h0⟩ | h | h | h | h <;> linarith
  rw [hlp]; exact ⟨(Polynomial.mem_roots (completeBipartitePlusEdgeCubic_monic m).ne_zero).mp
    (by rw [hroots_c]; simp), h2a, h2b⟩

/-- Complete spectrum decomposition of `K_{m,m}^{+e}` (`3 ≤ m`): `2 * m - 4` zeros, `-1`, and
the three cubic roots `λ₃ < -1 < 0 < λ₊ < 1 < m < λ₁`. -/
theorem roots_charpoly_completeBipartitePlusEdge {m : ℕ} (hm : 3 ≤ m) :
    ∃ lam3 lam1 : ℝ,
      -(m : ℝ) - 1 < lam3 ∧ lam3 < -1 ∧ (m : ℝ) < lam1 ∧ lam1 < (m : ℝ) + 1 ∧
      (completeBipartitePlusEdgeCubic m).IsRoot lam3 ∧
      (completeBipartitePlusEdgeCubic m).IsRoot lam1 ∧
      ((completeBipartitePlusEdge m).adjMatrix ℝ).charpoly.roots =
        Multiset.replicate (2 * m - 4) 0 +
          {-1, lam3, lambdaPlus (completeBipartitePlusEdge m), lam1} := by
  obtain ⟨lam3, lam2, lam1, h3a, h3b, -, -, h1a, h1b, hroots_c, -⟩ :=
    exists_roots_completeBipartitePlusEdgeCubic hm
  obtain ⟨hlp_root, hlp0, hlp1⟩ := lambdaPlus_completeBipartitePlusEdge_isRoot hm
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hlp_eq : lambdaPlus (completeBipartitePlusEdge m) = lam2 := by
    have hmem :=
      (Polynomial.mem_roots (completeBipartitePlusEdgeCubic_monic m).ne_zero).mpr hlp_root
    rw [hroots_c] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> linarith
  have hne := (completeBipartitePlusEdgeCubic_monic m).ne_zero
  refine ⟨lam3, lam1, h3a, h3b, h1a, h1b,
    (Polynomial.mem_roots hne).mp (by rw [hroots_c]; simp),
    (Polynomial.mem_roots hne).mp (by rw [hroots_c]; simp), ?_⟩
  rw [hlp_eq]; exact roots_charpoly_completeBipartitePlusEdge_of_cubic hm hroots_c

private lemma cubic_eval_one_sub {m : ℕ} (hm : 0 < m) (c : ℝ) :
    (completeBipartitePlusEdgeCubic m).eval
        (1 - (2 * (1 / (m : ℝ)) + 2 * (1 / (m : ℝ)) ^ 3 - c * (1 / (m : ℝ)) ^ 4)) =
      -c * (1 / (m : ℝ)) ^ 2 - 2 * (1 / (m : ℝ)) ^ 3 + c * (1 / (m : ℝ)) ^ 4 +
        2 * (2 * (1 / (m : ℝ)) + 2 * (1 / (m : ℝ)) ^ 3 - c * (1 / (m : ℝ)) ^ 4) ^ 2 -
        (2 * (1 / (m : ℝ)) + 2 * (1 / (m : ℝ)) ^ 3 - c * (1 / (m : ℝ)) ^ 4) ^ 3 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [completeBipartitePlusEdgeCubic_eval]; field_simp [hm0]; ring

private lemma cubic_pos_at_approx {u : ℝ} (hu0 : 0 < u) (hu3 : u ≤ 1 / 3) :
    let z := 2 * u + 2 * u ^ 3; 0 < -2 * u ^ 3 + 2 * z ^ 2 - z ^ 3 := by
  intro z
  have hu2 : u ^ 2 ≤ 1 / 9 := by nlinarith
  have hz_hi : z ≤ 20 / 9 * u := by dsimp [z]; nlinarith
  have hz2 : 4 * u ^ 2 ≤ z ^ 2 := by dsimp [z]; nlinarith [pow_nonneg hu0.le 3]
  have hz3 : z ^ 3 ≤ 8000 / 729 * u ^ 3 :=
    (pow_le_pow_left₀ (by dsimp [z]; positivity) hz_hi 3).trans_eq (by ring)
  have hu3_le : u ^ 3 ≤ 1 / 3 * u ^ 2 := by nlinarith [sq_nonneg u]
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu0
  linarith

private lemma cubic_neg_at_upper {u : ℝ} (hu0 : 0 < u) (hu3 : u ≤ 1 / 3) :
    let y := 2 * u + 2 * u ^ 3 - 20 * u ^ 4;
    -20 * u ^ 2 - 2 * u ^ 3 + 20 * u ^ 4 + 2 * y ^ 2 - y ^ 3 < 0 := by
  intro y
  have hu2 : u ^ 2 ≤ 1 / 9 := by nlinarith
  have hu3u : u ^ 3 ≤ u / 9 := by nlinarith
  have hu4u : u ^ 4 ≤ u / 27 := by nlinarith [show u ^ 3 ≤ 1 / 27 by nlinarith]
  have hy0 : 0 < y := by dsimp [y]; linarith [pow_pos hu0 3]
  have hy_hi : y ≤ 20 / 9 * u := by dsimp [y]; linarith [pow_nonneg hu0.le 4]
  have hy2 : y ^ 2 ≤ 400 / 81 * u ^ 2 :=
    (pow_le_pow_left₀ hy0.le hy_hi 2).trans_eq (by ring)
  have hu4_le : u ^ 4 ≤ 1 / 9 * u ^ 2 := by nlinarith [sq_nonneg u]
  linarith [sq_pos_of_pos hu0, pow_pos hu0 3, pow_pos hy0 3]

/-- Explicit `O(m⁻⁴)` error estimate (`3 ≤ m`):
`|λ₊(K_{m,m}^{+e}) - (1 - 2 / m - 2 / m^3)| ≤ 20 / m^4`. -/
theorem lambdaPlus_completeBipartitePlusEdge_asymptotic_bound {m : ℕ} (hm : 3 ≤ m) :
    |lambdaPlus (completeBipartitePlusEdge m) - (1 - 2 / (m : ℝ) - 2 / ((m : ℝ) ^ 3))| ≤
      20 / ((m : ℝ) ^ 4) := by
  obtain ⟨lam3, lam2, lam1, -, h3b, -, -, h1a, -, hroots_c, hfac⟩ :=
    exists_roots_completeBipartitePlusEdgeCubic hm
  obtain ⟨hlp_root, hlp0, hlp1⟩ := lambdaPlus_completeBipartitePlusEdge_isRoot hm
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hlp_eq : lambdaPlus (completeBipartitePlusEdge m) = lam2 := by
    have hmem :=
      (Polynomial.mem_roots (completeBipartitePlusEdgeCubic_monic m).ne_zero).mpr hlp_root
    rw [hroots_c] at hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> linarith
  have hsign : ∀ x : ℝ, -1 ≤ x → x ≤ (m : ℝ) →
      ((completeBipartitePlusEdgeCubic m).eval x > 0 → x < lam2) ∧
      ((completeBipartitePlusEdgeCubic m).eval x < 0 → lam2 < x) := fun x hx1 hxm ↦ by
    have hev : (completeBipartitePlusEdgeCubic m).eval x =
        (x - lam3) * (x - lam2) * (x - lam1) := by rw [hfac]; simp
    have hprod : (x - lam3) * (x - lam1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [hev]; exact ⟨fun hp ↦ by nlinarith, fun hn ↦ by nlinarith⟩
  set u : ℝ := 1 / (m : ℝ)
  have hu0 : 0 < u := one_div_pos.mpr (by linarith)
  have hu3 : u ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm3
  have hu2 : u ^ 2 ≤ 1 / 9 := by nlinarith
  have hu3_le : u ^ 3 ≤ 1 / 27 := by nlinarith
  let x₀ : ℝ := 1 - (2 * u + 2 * u ^ 3 - 0 * u ^ 4)
  let x₁ : ℝ := 1 - (2 * u + 2 * u ^ 3 - 20 * u ^ 4)
  have hev0 : 0 < (completeBipartitePlusEdgeCubic m).eval x₀ := by
    dsimp [x₀]; rw [cubic_eval_one_sub (by omega)]; simpa [u] using cubic_pos_at_approx hu0 hu3
  have hev1 : (completeBipartitePlusEdgeCubic m).eval x₁ < 0 := by
    dsimp [x₁]; rw [cubic_eval_one_sub (by omega)]; exact cubic_neg_at_upper hu0 hu3
  have hlo : x₀ < lam2 :=
    (hsign x₀ (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith [pow_pos hu0 3])).1 hev0
  have hhi : lam2 < x₁ := (hsign x₁ (by dsimp [x₁]; nlinarith [pow_pos hu0 4])
    (by dsimp [x₁]; nlinarith [pow_pos hu0 3, pow_pos hu0 4])).2 hev1
  rw [hlp_eq, show 1 - 2 / (m : ℝ) - 2 / ((m : ℝ) ^ 3) = x₀ by dsimp [x₀, u]; ring, abs_le]
  have hdiff : x₁ - x₀ = 20 / ((m : ℝ) ^ 4) := by dsimp [x₀, x₁, u]; ring
  constructor <;> linarith

/-- `O(m⁻⁴)` asymptotic expansion of `lambdaPlus (K_{m,m}^{+e})`:
`λ₊(K_{m,m}^{+e}) - (1 - 2 / m - 2 / m^3) = O(m⁻⁴)` as `m → ∞`. -/
theorem lambdaPlus_completeBipartitePlusEdge_isBigO :
    (fun m : ℕ ↦
        lambdaPlus (completeBipartitePlusEdge m) - (1 - 2 / (m : ℝ) - 2 / ((m : ℝ) ^ 3)))
      =O[Filter.atTop] (fun m : ℕ ↦ ((m : ℝ) ^ (-4 : ℤ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show |(m : ℝ) ^ (-4 : ℤ)| = ((m : ℝ) ^ 4)⁻¹ by
    rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast]
    exact abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg m) 4)), ← div_eq_mul_inv]
  exact lambdaPlus_completeBipartitePlusEdge_asymptotic_bound hm

/-- Limit of `λ₊(K_{m,m}^{+e})` as `m → ∞`: `λ₊(K_{m,m}^{+e}) → 1`. -/
theorem tendsto_lambdaPlus_completeBipartitePlusEdge :
    Filter.Tendsto (fun m : ℕ ↦ lambdaPlus (completeBipartitePlusEdge m))
      Filter.atTop (nhds 1) := by
  have h2_3 : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) ^ 3)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, inv_pow] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3)
  have h20_4 : Filter.Tendsto (fun m : ℕ ↦ (20 : ℝ) / ((m : ℝ) ^ 4)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, inv_pow] using (tendsto_const_nhds (x := (20 : ℝ))).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 4)
  have hmain : Filter.Tendsto
      (fun m : ℕ ↦ 1 - (2 : ℝ) / (m : ℝ) - 2 / ((m : ℝ) ^ 3)) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat 2)).sub h2_3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmain.sub h20_4)
    (by simpa using hmain.add h20_4)
    (Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ by
      linarith [(abs_le.mp (lambdaPlus_completeBipartitePlusEdge_asymptotic_bound hm)).1]⟩)
    (Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ by
      linarith [(abs_le.mp (lambdaPlus_completeBipartitePlusEdge_asymptotic_bound hm)).2]⟩)

/-- Limit of `Λ^{gap}(K_{m,m}^{+e})` as `m → ∞`: `Λ^{gap}(K_{m,m}^{+e}) → 2`. -/
theorem tendsto_spectralGap_completeBipartitePlusEdge :
    Filter.Tendsto (fun m : ℕ ↦ spectralGap (completeBipartitePlusEdge m))
      Filter.atTop (nhds 2) := by
  have hev : (fun m : ℕ ↦ lambdaPlus (completeBipartitePlusEdge m) + 1) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ spectralGap (completeBipartitePlusEdge m)) :=
    Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ by
      dsimp only; rw [spectralGap_def, lambdaMinus_completeBipartitePlusEdge hm]; ring⟩
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact (tendsto_lambdaPlus_completeBipartitePlusEdge.add tendsto_const_nhds).congr' hev

/-- Limit of `Λ^{ind}(K_{m,m}^{+e})` as `m → ∞`: `Λ^{ind}(K_{m,m}^{+e}) → 1`. -/
theorem tendsto_spectralIndex_completeBipartitePlusEdge :
    Filter.Tendsto (fun m : ℕ ↦ spectralIndex (completeBipartitePlusEdge m))
      Filter.atTop (nhds 1) := by
  have hev : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ spectralIndex (completeBipartitePlusEdge m)) :=
    Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ by
      obtain ⟨-, hpos, hlt⟩ := lambdaPlus_completeBipartitePlusEdge_isRoot hm
      dsimp only; rw [spectralIndex_def, lambdaMinus_completeBipartitePlusEdge hm, abs_of_pos hpos,
        abs_neg, abs_one, max_eq_right hlt.le]⟩
  exact (tendsto_const_nhds (x := (1 : ℝ))).congr' hev

end PlusEdge

/-! ### 3. Complete Bipartite Middle Eigenvalues and Spectral Gap Density -/

section CompleteBipartiteAndDensity

private def completeBipartiteIsoMultipartiteFin (m₁ m₂ : ℕ) :
    completeBipartiteGraph (Fin m₁) (Fin m₂) ≃g
      SimpleGraph.completeMultipartiteGraphFin ![m₁, m₂] where
  toFun | .inl a => ⟨0, a⟩ | .inr b => ⟨1, b⟩
  invFun | ⟨0, a⟩ => .inl a | ⟨1, b⟩ => .inr b
  left_inv v := by rcases v with a | b <;> rfl
  right_inv u := by rcases u with ⟨i, a⟩; fin_cases i <;> rfl
  map_rel_iff' := by rintro (a | b) (a' | b') <;> simp

private lemma completeBipartiteGraph_charpoly {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    ((completeBipartiteGraph (Fin m₁) (Fin m₂)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (m₁ + m₂ - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m₁ : ℝ) * (m₂ : ℝ))) := by
  rw [(completeBipartiteIsoMultipartiteFin m₁ m₂).charpoly_adjMatrix_eq ℝ]
  exact SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin_two hm₁ hm₂

private lemma completeBipartiteGraph_adjEigenvalues {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj]
    (i : Fin (Fintype.card (Fin m₁ ⊕ Fin m₂))) :
    (completeBipartiteGraph (Fin m₁) (Fin m₂)).adjEigenvalues i =
      if i.1 = 0 then Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))
      else if i.1 ≤ m₁ + m₂ - 2 then 0 else -Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  let s : ℝ := Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm₁) (Nat.cast_pos.mpr hm₂))
  let f : Fin (Fintype.card (Fin m₁ ⊕ Fin m₂)) → ℝ := fun k ↦
    if k.1 = 0 then s else if k.1 ≤ m₁ + m₂ - 2 then 0 else -s
  have hcard : Fintype.card (Fin m₁ ⊕ Fin m₂) = m₁ + m₂ := by simp
  have hf_anti : Antitone f := fun a b (hab : a.1 ≤ b.1) ↦ by
    dsimp only [f]; split_ifs <;> first | omega | linarith
  have hroots : ((completeBipartiteGraph (Fin m₁) (Fin m₂)).adjMatrix ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [completeBipartiteGraph_charpoly hm₁ hm₂,
      show Polynomial.X ^ 2 - Polynomial.C ((m₁ : ℝ) * (m₂ : ℝ)) =
        (Polynomial.X - Polynomial.C s) * (Polynomial.X + Polynomial.C s) by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ (m₁ : ℝ) * (m₂ : ℝ))]; simp [s]; ring]
    have h1 : (Polynomial.X : ℝ[X]) ^ (m₁ + m₂ - 2) ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
    have h2 := Polynomial.X_sub_C_ne_zero s
    have h3 : Polynomial.X + Polynomial.C s ≠ 0 := (Polynomial.monic_X_add_C s).ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero h1 (mul_ne_zero h2 h3)),
      Polynomial.roots_mul (mul_ne_zero h2 h3), Polynomial.roots_X_pow, Multiset.nsmul_singleton,
      Polynomial.roots_X_sub_C,
      show Polynomial.X + Polynomial.C s = Polynomial.X - Polynomial.C (-s) by simp,
      Polynomial.roots_X_sub_C]
    let L : List ℝ := s :: (List.replicate (m₁ + m₂ - 2) 0 ++ [-s])
    have hcongr : List.ofFn f = L := by
      refine List.ext_getElem (by simp [L, List.length_ofFn, hcard]; omega) fun k hk1 _ ↦ ?_
      rw [List.length_ofFn, hcard] at hk1
      by_cases hk0 : k = 0
      · subst hk0; simp [L, f]
      · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp only [hk', List.getElem_ofFn, L, List.getElem_cons_succ]
        by_cases hkm : k ≤ m₁ + m₂ - 2
        · rw [List.getElem_append_left (by simp; omega)]
          simp [f, show k' + 1 ≤ m₁ + m₂ - 2 by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [f, show ¬ (k' + 1 ≤ m₁ + m₂ - 2) by omega]
    have hsplit : Multiset.map f Finset.univ.val =
        {s} + Multiset.replicate (m₁ + m₂ - 2) 0 + {-s} := by
      rw [Fin.univ_val_map, hcongr]
      simp only [L, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate,
        Multiset.coe_nil, ← Multiset.singleton_add, add_zero, add_assoc]
    rw [hsplit]; abel
  exact congrFun (adjEigenvalues_eq_of_roots_eq _ f hf_anti hroots) i

private lemma completeBipartiteGraph_spectralGap {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    spectralGap (completeBipartiteGraph (Fin m₁) (Fin m₂)) =
      2 * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  let G := completeBipartiteGraph (Fin m₁) (Fin m₂); let s := Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm₁) (Nat.cast_pos.mpr hm₂))
  have hcard : Fintype.card (Fin m₁ ⊕ Fin m₂) = m₁ + m₂ := by simp
  have hlp : lambdaPlus G = s := by
    refine lambdaPlus_eq_of_mem_of_le
      ⟨⟨0, by rw [hcard]; omega⟩, by rw [completeBipartiteGraph_adjEigenvalues hm₁ hm₂]; simp [s]⟩
      hs_pos fun i hi ↦ ?_
    rw [completeBipartiteGraph_adjEigenvalues hm₁ hm₂] at hi ⊢; split_ifs at hi ⊢ <;> linarith
  have hlm : lambdaMinus G = -s := by
    refine lambdaMinus_eq_of_mem_of_ge ⟨⟨m₁ + m₂ - 1, by rw [hcard]; omega⟩, by
      rw [completeBipartiteGraph_adjEigenvalues hm₁ hm₂]
      simp [s, show m₁ + m₂ - 1 ≠ 0 by omega, show ¬ (m₁ + m₂ - 1 ≤ m₁ + m₂ - 2) by omega]⟩
      (neg_lt_zero.mpr hs_pos) fun i hi ↦ ?_
    rw [completeBipartiteGraph_adjEigenvalues hm₁ hm₂] at hi ⊢; split_ifs at hi ⊢ <;> linarith
  rw [spectralGap_def, hlp, hlm]; ring

/-- Average vertex degree of `completeBipartiteGraph (Fin m₁) (Fin m₂)`:
`(∑ v, degree v) / (m₁ + m₂) = 2 * m₁ * m₂ / (m₁ + m₂)`. -/
theorem avgDegree_completeBipartiteGraph (m₁ m₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    (∑ v : Fin m₁ ⊕ Fin m₂, ((completeBipartiteGraph (Fin m₁) (Fin m₂)).degree v : ℝ)) /
        (Fintype.card (Fin m₁ ⊕ Fin m₂) : ℝ) =
      2 * (m₁ : ℝ) * (m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ)) := by
  have hdeg_l : ∀ a : Fin m₁,
      (completeBipartiteGraph (Fin m₁) (Fin m₂)).degree (.inl a) = m₂ := fun a ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (completeBipartiteGraph (Fin m₁) (Fin m₂)).neighborFinset (.inl a) =
        Finset.univ.map ⟨.inr, Sum.inr_injective⟩ by ext (x | y) <;> simp,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_r : ∀ b : Fin m₂,
      (completeBipartiteGraph (Fin m₁) (Fin m₂)).degree (.inr b) = m₁ := fun b ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (completeBipartiteGraph (Fin m₁) (Fin m₂)).neighborFinset (.inr b) =
        Finset.univ.map ⟨.inl, Sum.inl_injective⟩ by ext (x | y) <;> simp,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  simp only [hdeg_l, hdeg_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    nsmul_eq_mul]; ring

/-- Fowler–Pisanski middle-eigenvalue difference bound for `K_{m₁, m₂}` (`1 ≤ m₁`, `1 ≤ m₂`,
`4 ≤ m₁ + m₂`, `Even (m₁ + m₂)`): both middle eigenvalues `λ_{m/2}` and `λ_{m/2 + 1}` vanish, so
their difference is `0 ≤ √d`. -/
theorem completeBipartiteGraph_middle_eigenvalues_sub_le_sqrt_avgDegree
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hsum : 4 ≤ m₁ + m₂)
    (heven : Even (m₁ + m₂))
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    let G := completeBipartiteGraph (Fin m₁) (Fin m₂)
    let m := m₁ + m₂
    let d : ℝ := 2 * (m₁ : ℝ) * (m₂ : ℝ) / (m : ℝ)
    G.adjEigenvalues ⟨m / 2 - 1, by simp [m]; omega⟩ = 0 ∧
      G.adjEigenvalues ⟨m / 2, by simp [m]; omega⟩ = 0 ∧
      G.adjEigenvalues ⟨m / 2 - 1, by simp [m]; omega⟩ -
        G.adjEigenvalues ⟨m / 2, by simp [m]; omega⟩ ≤ Real.sqrt d := by
  intro G m d; obtain ⟨k, hk⟩ := heven
  have h1 : G.adjEigenvalues ⟨m / 2 - 1, by simp [m]; omega⟩ = 0 := by
    rw [completeBipartiteGraph_adjEigenvalues hm₁ hm₂]
    simp only [m]; split_ifs <;> first | omega | rfl
  have h2 : G.adjEigenvalues ⟨m / 2, by simp [m]; omega⟩ = 0 := by
    rw [completeBipartiteGraph_adjEigenvalues hm₁ hm₂]
    simp only [m]; split_ifs <;> first | omega | rfl
  refine ⟨h1, h2, ?_⟩; rw [h1, h2, sub_self]; exact Real.sqrt_nonneg d

/-- Counterexample at `m₁ = m₂ = 1` (`K_{1,1}`) to the unguarded Fowler–Pisanski remark
(`paper-clean.tex:329-331`) when `m < 4`: `completeBipartiteGraph (Fin 1) (Fin 1)` is
connected and bipartite of even order `m = 2` with average vertex degree `d = 1`, yet
`λ_{m/2} - λ_{1+m/2} = 1 - (-1) = 2 > 1 = √d`. -/
theorem completeBipartiteGraph_one_one_middle_eigenvalues_counterexample
    {_ : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 1)).Adj} :
    let G := completeBipartiteGraph (Fin 1) (Fin 1)
    let m : ℕ := 1 + 1
    let d : ℝ :=
      (∑ v : Fin 1 ⊕ Fin 1, (G.degree v : ℝ)) / (Fintype.card (Fin 1 ⊕ Fin 1) : ℝ)
    G.Connected ∧ G.IsBipartite ∧ Even m ∧ d = 1 ∧
      G.adjEigenvalues ⟨m / 2 - 1, by simp [m]⟩ = 1 ∧
      G.adjEigenvalues ⟨m / 2, by simp [m]⟩ = -1 ∧
      Real.sqrt d <
        G.adjEigenvalues ⟨m / 2 - 1, by simp [m]⟩ - G.adjEigenvalues ⟨m / 2, by simp [m]⟩ ∧
      ¬ (G.adjEigenvalues ⟨m / 2 - 1, by simp [m]⟩ - G.adjEigenvalues ⟨m / 2, by simp [m]⟩ ≤
          Real.sqrt d) := by
  intro G m d
  have hconn : G.Connected :=
    { nonempty := ⟨.inl 0⟩
      preconnected := fun u v ↦ by
        rcases u with a | b <;> rcases v with a' | b'
        · rw [Subsingleton.elim a a']
        · exact SimpleGraph.Adj.reachable (by simp [G])
        · exact SimpleGraph.Adj.reachable (by simp [G])
        · rw [Subsingleton.elim b b'] }
  have hbip : G.IsBipartite :=
    ⟨⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), by rintro (a | b) (a' | b') <;> simp [G]⟩⟩
  have heven : Even m := ⟨1, rfl⟩
  have hd : d = 1 := by
    dsimp [d, G]; rw [avgDegree_completeBipartiteGraph 1 1]; norm_num
  have he1 : G.adjEigenvalues ⟨m / 2 - 1, by simp [m]⟩ = 1 := by
    rw [completeBipartiteGraph_adjEigenvalues (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)]
    simp [m]
  have he2 : G.adjEigenvalues ⟨m / 2, by simp [m]⟩ = -1 := by
    rw [completeBipartiteGraph_adjEigenvalues (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)]
    simp [m]
  have hlt : Real.sqrt d <
      G.adjEigenvalues ⟨m / 2 - 1, by simp [m]⟩ - G.adjEigenvalues ⟨m / 2, by simp [m]⟩ := by
    rw [hd, he1, he2, Real.sqrt_one]; norm_num
  exact ⟨hconn, hbip, heven, hd, he1, he2, hlt, not_le.mpr hlt⟩

section Density

/-- Decidable adjacency instance for `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs (Decidable
    (v.isLeft = true ∧ w.isRight = true ∨ v.isRight = true ∧ w.isLeft = true))

/-- Density of `Λ^{gap}` in complete bipartite graphs: for any `0 ≤ δ < γ < 1`, there exist
`m₁, m₂ ≥ 1` such that `m₁ + m₂ - γ ≤ Λ^{gap}(K_{m₁, m₂}) ≤ m₁ + m₂ - δ`. -/
theorem exists_completeBipartiteGraph_spectralGap_mem_Icc
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hδγ : δ < γ) (hγ : γ < 1) :
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
      (m₁ + m₂ : ℝ) - γ ≤ spectralGap (completeBipartiteGraph (Fin m₁) (Fin m₂)) ∧
      spectralGap (completeBipartiteGraph (Fin m₁) (Fin m₂)) ≤ (m₁ + m₂ : ℝ) - δ := by
  let a : ℝ := Real.sqrt δ; let b : ℝ := Real.sqrt γ
  have ha0 : 0 ≤ a := Real.sqrt_nonneg δ
  have hab : a < b := Real.sqrt_lt_sqrt hδ hδγ
  have hb1 : b < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hγ)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (2 * (b - a)))
  let k : ℕ := max k₀ 1; have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hgap : 1 < 2 * (k : ℝ) * (b - a) := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * (b - a))).mp
      (lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_left k₀ 1))); linarith
  let x : ℝ := 2 * (k : ℝ) * a + a ^ 2; let j : ℕ := Nat.ceil x
  have hj_lo : x ≤ (j : ℝ) := Nat.le_ceil x
  have hj_hi : (j : ℝ) < 2 * (k : ℝ) * b + b ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    have hba2 : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) hab; dsimp [j]; linarith
  let m₁ : ℕ := k ^ 2; let m₂ : ℕ := k ^ 2 + j
  have hm₁ : 1 ≤ m₁ := one_le_pow₀ hk1; have hm₂ : 1 ≤ m₂ := by dsimp [m₂]; omega
  have hm₂_lo : ((k : ℝ) + a) ^ 2 ≤ (m₂ : ℝ) := by
    calc ((k : ℝ) + a) ^ 2 = (k : ℝ) ^ 2 + x := by dsimp [x]; ring
      _ ≤ (k : ℝ) ^ 2 + (j : ℝ) := by linarith
      _ = (m₂ : ℝ) := by dsimp [m₂]; push_cast; ring
  have hm₂_hi : (m₂ : ℝ) ≤ ((k : ℝ) + b) ^ 2 := by
    calc (m₂ : ℝ) = (k : ℝ) ^ 2 + (j : ℝ) := by dsimp [m₂]; push_cast; ring
      _ ≤ (k : ℝ) ^ 2 + (2 * (k : ℝ) * b + b ^ 2) := by linarith
      _ = ((k : ℝ) + b) ^ 2 := by ring
  have hlo : (k : ℝ) + a ≤ Real.sqrt (m₂ : ℝ) := Real.le_sqrt_of_sq_le hm₂_lo
  have hhi : Real.sqrt (m₂ : ℝ) ≤ (k : ℝ) + b := Real.sqrt_le_iff.mpr ⟨by positivity, hm₂_hi⟩
  have hm₁_sq : Real.sqrt (m₁ : ℝ) = (k : ℝ) := by
    dsimp [m₁]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg k)
  have hsq_lo : δ ≤ (Real.sqrt (m₂ : ℝ) - Real.sqrt (m₁ : ℝ)) ^ 2 := by
    rw [← Real.sq_sqrt hδ]; exact sq_le_sq' (by linarith) (by linarith)
  have hsq_hi : (Real.sqrt (m₂ : ℝ) - Real.sqrt (m₁ : ℝ)) ^ 2 ≤ γ := by
    rw [← Real.sq_sqrt (hδ.trans hδγ.le)]; exact sq_le_sq' (by linarith) (by linarith)
  have hdiff_sq : (Real.sqrt (m₂ : ℝ) - Real.sqrt (m₁ : ℝ)) ^ 2 =
      (m₁ : ℝ) + (m₂ : ℝ) - 2 * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
    rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg m₂), Real.sq_sqrt (Nat.cast_nonneg m₁),
      Real.sqrt_mul (Nat.cast_nonneg m₁)]; ring
  rw [hdiff_sq] at hsq_lo hsq_hi
  refine ⟨m₁, m₂, hm₁, hm₂, ?_, ?_⟩ <;> · rw [completeBipartiteGraph_spectralGap hm₁ hm₂]; linarith

end Density

end CompleteBipartiteAndDensity

end Papers.arxiv_2306_06860
