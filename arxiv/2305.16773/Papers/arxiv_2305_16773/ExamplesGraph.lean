module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Compression
public import Papers.arxiv_2305_16773.ZeroSpectrum
public import Papers.arxiv_2305_16773.AcyclicSpectrum

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Graph-Theoretic and Matrix Examples (Sections 2 and 3)

Formalization of the graph-theoretic and matrix examples from Sections 2 and 3 of
*Geometric and spectral analysis on weighted digraphs* (`arXiv:2305.16773v1`), together with
characteristic-polynomial computations and spectral discrepancy verifications for `exa:w_digrph`:

1. `exa:graphs_1` (`fig:e_2_2`): `graphs1Exa`, a 5-vertex, 6-arc multidigraph with a bidirectional
   edge and a self-loop, together with its in/out/total degrees and neighborhoods.
2. `exa:w_digrph` (`fig:exa:w_digrph`): `wDigrphExa`, a 4-vertex, 5-arc weighted digraph with
   exact matrix entries (`adjInMatrix`, `adjOutMatrix`, `adjMatrix`, `lapInMatrix`,
   `lapOutMatrix`, `lapTotalMatrix`), exact characteristic polynomials of `lapIn` and `lapOut`,
   and counterexamples to the source text's displayed matrix entries and spectrum claim
   `{-0.5, 0, 0, 3}` for `L⁻`.
3. `exa:chains` (`fig:exa:chains`): `chainsExa`, a 6-vertex, 8-arc digraph with two sources, two
   sinks, stream `{2, 3}`, and four maximal chains.
4. `exa:sss`: the directed paths `directedPathGraph n` (`n ≥ 2`), the directed cycles
   `directedCycleGraph n` (`n ≥ 3`), and the 8-vertex digraph `sssEightExa` (`fig:exa:sss`).
5. `exa:counter_exa_1s1f` (`fig:exa:counter_exa_1s1f`): `diamondExa`, a 4-vertex diamond with a
   unique source, unique sink, and unique directed component that is not `d`-connected.
-/

public section

namespace Papers.arxiv_2305_16773

open Finset

section Helpers

private theorem reaches_iff_of_rel {n : ℕ} {A : Type*} (G : WeightedDigraph (Fin n) A)
    (R : Fin n → Fin n → Prop)
    (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (hadj : ∀ u v, G.adjDigraph.Adj u v → R u v)
    (hback : ∀ u v, R u v → G.Reaches u v)
    (u v : Fin n) : G.Reaches u v ↔ R u v := by
  refine ⟨fun h ↦ ?_, hback u v⟩
  rw [WeightedDigraph.reaches_iff] at h
  induction h with
  | refl => exact hrefl u
  | tail _ hxy ih => exact htrans _ _ _ ih (hadj _ _ hxy)

private theorem arcMeasure_inArcs_eq_sum {V A : Type*} [Fintype A] [DecidableEq V]
    (G : WeightedDigraph V A) (w v : V) :
    G.arcMeasure (G.inArcs {w} {v}) =
      ∑ a : A, if G.graph.src a = w ∧ G.graph.tgt a = v then G.mA a else 0 := by
  classical
  rw [WeightedDigraph.arcMeasure_def, ← Finset.sum_filter]
  congr 1
  ext a
  simp [WeightedDigraph.mem_inArcs]

private theorem arcMeasure_outArcs_eq_sum {V A : Type*} [Fintype A] [DecidableEq V]
    (G : WeightedDigraph V A) (w v : V) :
    G.arcMeasure (G.outArcs {w} {v}) =
      ∑ a : A, if G.graph.tgt a = w ∧ G.graph.src a = v then G.mA a else 0 := by
  classical
  rw [WeightedDigraph.arcMeasure_def, ← Finset.sum_filter]
  congr 1
  ext a
  simp [WeightedDigraph.mem_outArcs]

private theorem arcMeasure_inEdges_eq_sum {V A : Type*} [Fintype A] [DecidableEq V]
    (G : WeightedDigraph V A) (v : V) :
    G.arcMeasure (G.graph.inEdges v) =
      ∑ a : A, if G.graph.tgt a = v then G.mA a else 0 := by
  rw [WeightedDigraph.arcMeasure_def, DirectedMultigraph.inEdges_def, Finset.sum_filter]

private theorem arcMeasure_outEdges_eq_sum {V A : Type*} [Fintype A] [DecidableEq V]
    (G : WeightedDigraph V A) (v : V) :
    G.arcMeasure (G.graph.outEdges v) =
      ∑ a : A, if G.graph.src a = v then G.mA a else 0 := by
  rw [WeightedDigraph.arcMeasure_def, DirectedMultigraph.outEdges_def, Finset.sum_filter]

private theorem charpoly_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) :
    M.charpoly = Polynomial.X - Polynomial.C (M 0 0) := by
  have hupp : M.IsUpperTriangular := fun i j hij ↦ by
    exfalso
    fin_cases i
    fin_cases j
    exact lt_irrefl _ hij
  rw [Matrix.charpoly_of_isUpperTriangular M hupp, Fin.prod_univ_one]

private theorem charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
      Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

end Helpers

/-! ### Example 1: `exa:graphs_1` (`fig:e_2_2`) -/

section ExaGraphs1

/-- Five-vertex, six-arc multidigraph from `exa:graphs_1` (`fig:e_2_2`): arcs `0 → 1`, `1 → 2`,
`2 → 1`, `2 → 3`, `2 → 4`, and the self-loop `1 → 1`. -/
def graphs1Exa : DirectedMultigraph (Fin 5) (Fin 6) where
  src := ![0, 1, 2, 2, 2, 1]
  tgt := ![1, 2, 1, 3, 4, 1]

@[simp] theorem graphs1Exa_src (a : Fin 6) :
    graphs1Exa.src a = ![0, 1, 2, 2, 2, 1] a := by
  rw [graphs1Exa]

@[simp] theorem graphs1Exa_tgt (a : Fin 6) :
    graphs1Exa.tgt a = ![1, 2, 1, 3, 4, 1] a := by
  rw [graphs1Exa]

theorem graphs1Exa_indeg :
    graphs1Exa.indeg 0 = 0 ∧ graphs1Exa.indeg 1 = 3 ∧ graphs1Exa.indeg 2 = 1 ∧
      graphs1Exa.indeg 3 = 1 ∧ graphs1Exa.indeg 4 = 1 := by
  simp only [DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def, graphs1Exa_tgt]
  decide

theorem graphs1Exa_outdeg :
    graphs1Exa.outdeg 0 = 1 ∧ graphs1Exa.outdeg 1 = 2 ∧ graphs1Exa.outdeg 2 = 3 ∧
      graphs1Exa.outdeg 3 = 0 ∧ graphs1Exa.outdeg 4 = 0 := by
  simp only [DirectedMultigraph.outdeg_def, DirectedMultigraph.outEdges_def, graphs1Exa_src]
  decide

theorem graphs1Exa_deg :
    (WeightedDigraph.ofCombinatorial graphs1Exa).deg 0 = 1 ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).deg 1 = 5 ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).deg 2 = 4 ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).deg 3 = 1 ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).deg 4 = 1 := by
  simp only [WeightedDigraph.deg_def, WeightedDigraph.ofCombinatorial_graph]
  rcases graphs1Exa_indeg with ⟨hi0, hi1, hi2, hi3, hi4⟩
  rcases graphs1Exa_outdeg with ⟨ho0, ho1, ho2, ho3, ho4⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem graphs1Exa_inNeighbors :
    (WeightedDigraph.ofCombinatorial graphs1Exa).inNeighbors 0 = ∅ ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).inNeighbors 1 = {0, 1, 2} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).inNeighbors 2 = {1} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).inNeighbors 3 = {2} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).inNeighbors 4 = {2} := by
  simp only [Set.ext_iff, WeightedDigraph.mem_inNeighbors,
    WeightedDigraph.ofCombinatorial_graph, graphs1Exa_src, graphs1Exa_tgt,
    Set.mem_empty_iff_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩ <;>
    · fin_cases u <;> decide

theorem graphs1Exa_outNeighbors :
    (WeightedDigraph.ofCombinatorial graphs1Exa).outNeighbors 0 = {1} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).outNeighbors 1 = {1, 2} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).outNeighbors 2 = {1, 3, 4} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).outNeighbors 3 = ∅ ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).outNeighbors 4 = ∅ := by
  simp only [Set.ext_iff, WeightedDigraph.mem_outNeighbors,
    WeightedDigraph.ofCombinatorial_graph, graphs1Exa_src, graphs1Exa_tgt,
    Set.mem_empty_iff_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩ <;>
    · fin_cases u <;> decide

theorem graphs1Exa_neighbors :
    (WeightedDigraph.ofCombinatorial graphs1Exa).neighbors 0 = {1} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).neighbors 1 = {0, 1, 2} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).neighbors 2 = {1, 3, 4} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).neighbors 3 = {2} ∧
      (WeightedDigraph.ofCombinatorial graphs1Exa).neighbors 4 = {2} := by
  simp only [Set.ext_iff, WeightedDigraph.mem_neighbors,
    WeightedDigraph.ofCombinatorial_graph, graphs1Exa_src, graphs1Exa_tgt,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩ <;>
    · fin_cases u <;> decide

end ExaGraphs1

/-! ### Example 2: `exa:w_digrph` (`fig:exa:w_digrph`) -/

section ExaWDigrph

/-- Four-vertex, five-arc weighted digraph from `exa:w_digrph` (`fig:exa:w_digrph`), with vertex
weights `1, 2, 3, 4` and arc weights `1, 2, 3, 4, 5` on arcs `0 → 0`, `0 → 1`, `1 → 0`, `1 → 2`,
`1 → 3`. -/
def wDigrphExa : WeightedDigraph (Fin 4) (Fin 5) where
  graph :=
    { src := ![0, 0, 1, 1, 1]
      tgt := ![0, 1, 0, 2, 3] }
  mV := ![1, 2, 3, 4]
  mA := ![1, 2, 3, 4, 5]
  mV_pos v := by fin_cases v <;> norm_num
  mA_pos a := by fin_cases a <;> norm_num

@[simp] theorem wDigrphExa_src (a : Fin 5) :
    wDigrphExa.graph.src a = ![0, 0, 1, 1, 1] a := by
  rw [wDigrphExa]

@[simp] theorem wDigrphExa_tgt (a : Fin 5) :
    wDigrphExa.graph.tgt a = ![0, 1, 0, 2, 3] a := by
  rw [wDigrphExa]

@[simp] theorem wDigrphExa_mV (v : Fin 4) :
    wDigrphExa.mV v = ![1, 2, 3, 4] v := by
  rw [wDigrphExa]

@[simp] theorem wDigrphExa_mA (a : Fin 5) :
    wDigrphExa.mA a = ![1, 2, 3, 4, 5] a := by
  rw [wDigrphExa]

private theorem two_div_sqrt_two :
    (2 : ℂ) / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  field_simp [hs]
  exact hsq.symm

private theorem sqrt_three_mul_sqrt_two :
    (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt 6 : ℂ) := by
  have h : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  exact_mod_cast h

private theorem sqrt_two_mul_sqrt_three :
    (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) = (Real.sqrt 6 : ℂ) := by
  rw [mul_comm, sqrt_three_mul_sqrt_two]

private theorem sqrt_four_mul_sqrt_two :
    (Real.sqrt 4 : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt 8 : ℂ) := by
  have h : Real.sqrt 4 * Real.sqrt 2 = Real.sqrt 8 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  exact_mod_cast h

private theorem sqrt_two_mul_sqrt_four :
    (Real.sqrt 2 : ℂ) * (Real.sqrt 4 : ℂ) = (Real.sqrt 8 : ℂ) := by
  rw [mul_comm, sqrt_four_mul_sqrt_two]

private theorem sqrt_two_add_three_div :
    (Real.sqrt 2 : ℂ) + 3 / (Real.sqrt 2 : ℂ) = 5 / (Real.sqrt 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  field_simp [hs]
  linear_combination hsq

theorem wDigrphExa_adjInMatrix :
    wDigrphExa.adjInMatrix =
      !![(1 : ℂ), 3 / (Real.sqrt 2 : ℂ), 0, 0;
         (Real.sqrt 2 : ℂ), 0, 0, 0;
         0, 4 / (Real.sqrt 6 : ℂ), 0, 0;
         0, 5 / (Real.sqrt 8 : ℂ), 0, 0] := by
  ext v w
  rw [WeightedDigraph.adjInMatrix_apply, arcMeasure_inArcs_eq_sum, Fin.sum_univ_five]
  fin_cases v <;> fin_cases w <;>
    simp [wDigrphExa_src, wDigrphExa_tgt, wDigrphExa_mV, wDigrphExa_mA] <;>
    norm_num [two_div_sqrt_two, sqrt_three_mul_sqrt_two, sqrt_four_mul_sqrt_two]

theorem wDigrphExa_adjOutMatrix :
    wDigrphExa.adjOutMatrix =
      !![(1 : ℂ), (Real.sqrt 2 : ℂ), 0, 0;
         3 / (Real.sqrt 2 : ℂ), 0, 4 / (Real.sqrt 6 : ℂ), 5 / (Real.sqrt 8 : ℂ);
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext v w
  rw [WeightedDigraph.adjOutMatrix_apply, arcMeasure_outArcs_eq_sum, Fin.sum_univ_five]
  fin_cases v <;> fin_cases w <;>
    simp [wDigrphExa_src, wDigrphExa_tgt, wDigrphExa_mV, wDigrphExa_mA] <;>
    norm_num [two_div_sqrt_two, sqrt_two_mul_sqrt_three, sqrt_two_mul_sqrt_four]

theorem wDigrphExa_adjMatrix :
    wDigrphExa.adjMatrix =
      !![(2 : ℂ), 5 / (Real.sqrt 2 : ℂ), 0, 0;
         5 / (Real.sqrt 2 : ℂ), 0, 4 / (Real.sqrt 6 : ℂ), 5 / (Real.sqrt 8 : ℂ);
         0, 4 / (Real.sqrt 6 : ℂ), 0, 0;
         0, 5 / (Real.sqrt 8 : ℂ), 0, 0] := by
  rw [WeightedDigraph.adjMatrix_eq_add, wDigrphExa_adjInMatrix, wDigrphExa_adjOutMatrix]
  ext v w
  fin_cases v <;> fin_cases w <;>
    (simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
     solve | ring | linear_combination sqrt_two_add_three_div)

theorem wDigrphExa_lapInMatrix :
    wDigrphExa.lapInMatrix =
      !![(3 : ℂ), -(3 / (Real.sqrt 2 : ℂ)), 0, 0;
         -(Real.sqrt 2 : ℂ), 1, 0, 0;
         0, -(4 / (Real.sqrt 6 : ℂ)), (4 / 3 : ℂ), 0;
         0, -(5 / (Real.sqrt 8 : ℂ)), 0, (5 / 4 : ℂ)] := by
  ext v w
  simp only [WeightedDigraph.lapInMatrix_apply, arcMeasure_inEdges_eq_sum,
    arcMeasure_inArcs_eq_sum, Fin.sum_univ_five]
  fin_cases v <;> fin_cases w <;>
    simp [wDigrphExa_src, wDigrphExa_tgt, wDigrphExa_mV, wDigrphExa_mA] <;>
    norm_num [two_div_sqrt_two, sqrt_three_mul_sqrt_two, sqrt_four_mul_sqrt_two]

theorem wDigrphExa_lapInMatrix_zero_zero :
    wDigrphExa.lapInMatrix 0 0 = 3 ∧ wDigrphExa.lapInMatrix 0 0 ≠ 2 := by
  rw [wDigrphExa_lapInMatrix]
  norm_num

theorem wDigrphExa_lapOutMatrix :
    wDigrphExa.lapOutMatrix =
      !![(2 : ℂ), -(Real.sqrt 2 : ℂ), 0, 0;
         -(3 / (Real.sqrt 2 : ℂ)), 6, -(4 / (Real.sqrt 6 : ℂ)), -(5 / (Real.sqrt 8 : ℂ));
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext v w
  simp only [WeightedDigraph.lapOutMatrix_apply, arcMeasure_outEdges_eq_sum,
    arcMeasure_outArcs_eq_sum, Fin.sum_univ_five]
  fin_cases v <;> fin_cases w <;>
    simp [wDigrphExa_src, wDigrphExa_tgt, wDigrphExa_mV, wDigrphExa_mA] <;>
    norm_num [two_div_sqrt_two, sqrt_two_mul_sqrt_three, sqrt_two_mul_sqrt_four]

theorem wDigrphExa_lapOutMatrix_entries :
    wDigrphExa.lapOutMatrix 0 0 = 2 ∧
      wDigrphExa.lapOutMatrix 1 0 = -(3 / (Real.sqrt 2 : ℂ)) ∧
      wDigrphExa.lapOutMatrix 1 1 = 6 ∧
      wDigrphExa.lapOutMatrix 1 2 = -(4 / (Real.sqrt 6 : ℂ)) ∧
      wDigrphExa.lapOutMatrix 1 3 = -(5 / (Real.sqrt 8 : ℂ)) := by
  rw [wDigrphExa_lapOutMatrix]
  simp

theorem wDigrphExa_lapTotalMatrix :
    wDigrphExa.lapTotalMatrix =
      !![(5 : ℂ), -(5 / (Real.sqrt 2 : ℂ)), 0, 0;
         -(5 / (Real.sqrt 2 : ℂ)), 7, -(4 / (Real.sqrt 6 : ℂ)), -(5 / (Real.sqrt 8 : ℂ));
         0, -(4 / (Real.sqrt 6 : ℂ)), (4 / 3 : ℂ), 0;
         0, -(5 / (Real.sqrt 8 : ℂ)), 0, (5 / 4 : ℂ)] := by
  rw [WeightedDigraph.lapTotalMatrix_eq_add, wDigrphExa_lapInMatrix, wDigrphExa_lapOutMatrix]
  ext v w
  fin_cases v <;> fin_cases w <;>
    (simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
     solve | ring | linear_combination -sqrt_two_add_three_div)

theorem wDigrphExa_lapIn_charpoly :
    wDigrphExa.lapIn.charpoly =
      Polynomial.X * (Polynomial.X - 4) * (Polynomial.X - Polynomial.C (4 / 3 : ℂ)) *
        (Polynomial.X - Polynomial.C (5 / 4 : ℂ)) := by
  let b : Fin 4 → Fin 3 := ![2, 2, 1, 0]
  have htri : wDigrphExa.lapInMatrix.BlockTriangular b := by
    intro i j hij
    rw [wDigrphExa_lapInMatrix]
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have himg : Finset.image b Finset.univ = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true, b]
    fin_cases k <;> decide
  have hchar : wDigrphExa.lapIn.charpoly =
      (wDigrphExa.lapInMatrix.toSquareBlock b 0).charpoly *
        (wDigrphExa.lapInMatrix.toSquareBlock b 1).charpoly *
        (wDigrphExa.lapInMatrix.toSquareBlock b 2).charpoly := by
    rw [← LinearMap.charpoly_toMatrix wDigrphExa.lapIn WeightedL2.onb.toBasis,
      ← WeightedDigraph.lapInMatrix_def, htri.charpoly, himg, Fin.prod_univ_three]
  let e0 : {i : Fin 4 // b i = 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨3, rfl⟩
      left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e1 : {i : Fin 4 // b i = 1} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨2, rfl⟩
      left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e2 : {i : Fin 4 // b i = 2} ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.1, by obtain ⟨x, hx⟩ := i; fin_cases x <;> simp [b] at hx ⊢⟩
      invFun := fun j ↦ ⟨⟨j.1, by omega⟩, by fin_cases j <;> rfl⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hb0 : (wDigrphExa.lapInMatrix.toSquareBlock b 0).charpoly =
      Polynomial.X - Polynomial.C (5 / 4 : ℂ) := by
    rw [← Matrix.charpoly_reindex e0, charpoly_fin_one]
    change Polynomial.X - Polynomial.C (wDigrphExa.lapInMatrix 3 3) = _
    rw [wDigrphExa_lapInMatrix]
    simp
  have hb1 : (wDigrphExa.lapInMatrix.toSquareBlock b 1).charpoly =
      Polynomial.X - Polynomial.C (4 / 3 : ℂ) := by
    rw [← Matrix.charpoly_reindex e1, charpoly_fin_one]
    change Polynomial.X - Polynomial.C (wDigrphExa.lapInMatrix 2 2) = _
    rw [wDigrphExa_lapInMatrix]
    simp
  have hb2 : (wDigrphExa.lapInMatrix.toSquareBlock b 2).charpoly =
      Polynomial.X * (Polynomial.X - 4) := by
    rw [← Matrix.charpoly_reindex e2, charpoly_fin_two_eq]
    have h00 : ((wDigrphExa.lapInMatrix.toSquareBlock b 2).reindex e2 e2) 0 0 = 3 := by
      change wDigrphExa.lapInMatrix 0 0 = 3; rw [wDigrphExa_lapInMatrix]; simp
    have h11 : ((wDigrphExa.lapInMatrix.toSquareBlock b 2).reindex e2 e2) 1 1 = 1 := by
      change wDigrphExa.lapInMatrix 1 1 = 1; rw [wDigrphExa_lapInMatrix]; simp
    have h01 : ((wDigrphExa.lapInMatrix.toSquareBlock b 2).reindex e2 e2) 0 1 =
        -(3 / (Real.sqrt 2 : ℂ)) := by
      change wDigrphExa.lapInMatrix 0 1 = _; rw [wDigrphExa_lapInMatrix]; simp
    have h10 : ((wDigrphExa.lapInMatrix.toSquareBlock b 2).reindex e2 e2) 1 0 =
        -(Real.sqrt 2 : ℂ) := by
      change wDigrphExa.lapInMatrix 1 0 = _; rw [wDigrphExa_lapInMatrix]; simp
    rw [h00, h11, h01, h10]
    have hprod : (3 : ℂ) * 1 - -(3 / (Real.sqrt 2 : ℂ)) * -(Real.sqrt 2 : ℂ) = 0 := by
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
      ring
    rw [hprod]
    norm_num [Polynomial.C_ofNat]
    ring
  rw [hchar, hb0, hb1, hb2]
  ring

theorem wDigrphExa_lapOut_charpoly :
    wDigrphExa.lapOut.charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 8 * Polynomial.X + 9) := by
  let b : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  have htri : wDigrphExa.lapOutMatrix.BlockTriangular b := by
    intro i j hij
    rw [wDigrphExa_lapOutMatrix]
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have himg : Finset.image b Finset.univ = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true, b]
    fin_cases k <;> decide
  have hchar : wDigrphExa.lapOut.charpoly =
      (wDigrphExa.lapOutMatrix.toSquareBlock b 0).charpoly *
        (wDigrphExa.lapOutMatrix.toSquareBlock b 1).charpoly *
        (wDigrphExa.lapOutMatrix.toSquareBlock b 2).charpoly := by
    rw [← LinearMap.charpoly_toMatrix wDigrphExa.lapOut WeightedL2.onb.toBasis,
      ← WeightedDigraph.lapOutMatrix_def, htri.charpoly, himg, Fin.prod_univ_three]
  let e0 : {i : Fin 4 // b i = 0} ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.1, by obtain ⟨x, hx⟩ := i; fin_cases x <;> simp [b] at hx ⊢⟩
      invFun := fun j ↦ ⟨⟨j.1, by omega⟩, by fin_cases j <;> rfl⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let e1 : {i : Fin 4 // b i = 1} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨2, rfl⟩
      left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  let e2 : {i : Fin 4 // b i = 2} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨3, rfl⟩
      left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [b] at hi ⊢
      right_inv := fun j ↦ by fin_cases j; rfl }
  have hb0 : (wDigrphExa.lapOutMatrix.toSquareBlock b 0).charpoly =
      Polynomial.X ^ 2 - 8 * Polynomial.X + 9 := by
    rw [← Matrix.charpoly_reindex e0, charpoly_fin_two_eq]
    have h00 : ((wDigrphExa.lapOutMatrix.toSquareBlock b 0).reindex e0 e0) 0 0 = 2 := by
      change wDigrphExa.lapOutMatrix 0 0 = 2; rw [wDigrphExa_lapOutMatrix]; simp
    have h11 : ((wDigrphExa.lapOutMatrix.toSquareBlock b 0).reindex e0 e0) 1 1 = 6 := by
      change wDigrphExa.lapOutMatrix 1 1 = 6; rw [wDigrphExa_lapOutMatrix]; simp
    have h01 : ((wDigrphExa.lapOutMatrix.toSquareBlock b 0).reindex e0 e0) 0 1 =
        -(Real.sqrt 2 : ℂ) := by
      change wDigrphExa.lapOutMatrix 0 1 = _; rw [wDigrphExa_lapOutMatrix]; simp
    have h10 : ((wDigrphExa.lapOutMatrix.toSquareBlock b 0).reindex e0 e0) 1 0 =
        -(3 / (Real.sqrt 2 : ℂ)) := by
      change wDigrphExa.lapOutMatrix 1 0 = _; rw [wDigrphExa_lapOutMatrix]; simp
    rw [h00, h11, h01, h10]
    have hprod : (2 : ℂ) * 6 - -(Real.sqrt 2 : ℂ) * -(3 / (Real.sqrt 2 : ℂ)) = 9 := by
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
      ring
    rw [hprod]
    norm_num [Polynomial.C_ofNat]
  have hb1 : (wDigrphExa.lapOutMatrix.toSquareBlock b 1).charpoly = Polynomial.X := by
    rw [← Matrix.charpoly_reindex e1, charpoly_fin_one]
    change Polynomial.X - Polynomial.C (wDigrphExa.lapOutMatrix 2 2) = _
    rw [wDigrphExa_lapOutMatrix]
    simp
  have hb2 : (wDigrphExa.lapOutMatrix.toSquareBlock b 2).charpoly = Polynomial.X := by
    rw [← Matrix.charpoly_reindex e2, charpoly_fin_one]
    change Polynomial.X - Polynomial.C (wDigrphExa.lapOutMatrix 3 3) = _
    rw [wDigrphExa_lapOutMatrix]
    simp
  rw [hchar, hb0, hb1, hb2]
  ring

theorem wDigrphExa_neg_half_not_mem_spectrum_lapOut :
    (-(1 / 2 : ℂ)) ∉ spectrum ℂ wDigrphExa.lapOut := by
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    wDigrphExa_lapOut_charpoly]
  simp
  norm_num

theorem wDigrphExa_three_not_mem_spectrum_lapOut :
    (3 : ℂ) ∉ spectrum ℂ wDigrphExa.lapOut := by
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    wDigrphExa_lapOut_charpoly]
  simp
  norm_num

end ExaWDigrph

/-! ### Example 3: `exa:chains` (`fig:exa:chains`) -/

section ExaChains

/-- Six-vertex, eight-arc digraph from `exa:chains` (`fig:exa:chains`) with arcs `0 → 2`, `1 → 2`,
`2 → 3`, `3 → 2`, `3 → 4`, `3 → 5`, `1 → 5`, and `3 → 3`. -/
def chainsExa : DirectedMultigraph (Fin 6) (Fin 8) where
  src := ![0, 1, 2, 3, 3, 3, 1, 3]
  tgt := ![2, 2, 3, 2, 4, 5, 5, 3]

@[simp] theorem chainsExa_src (a : Fin 8) :
    chainsExa.src a = ![0, 1, 2, 3, 3, 3, 1, 3] a := by
  rw [chainsExa]

@[simp] theorem chainsExa_tgt (a : Fin 8) :
    chainsExa.tgt a = ![2, 2, 3, 2, 4, 5, 5, 3] a := by
  rw [chainsExa]

private def chainsReachRel (u v : Fin 6) : Prop :=
  u = v ∨ ((u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5))

private instance : DecidableRel chainsReachRel := by
  intro u v
  unfold chainsReachRel
  infer_instance

private theorem chainsExa_reaches_iff (u v : Fin 6) :
    (WeightedDigraph.ofCombinatorial chainsExa).Reaches u v ↔ chainsReachRel u v := by
  let G := WeightedDigraph.ofCombinatorial chainsExa
  refine reaches_iff_of_rel G chainsReachRel (fun v ↦ .inl rfl) ?_ ?_ ?_ u v
  · intro a b c hab hbc; revert a b c hab hbc; decide
  · intro a b hab
    rw [WeightedDigraph.adjDigraph_adj] at hab
    simp only [G, WeightedDigraph.ofCombinatorial_graph, chainsExa_src, chainsExa_tgt] at hab
    revert a b hab; decide
  · have h23 : G.Reaches 2 3 := G.reaches_of_arc 2 (by simp [G]) (by simp [G])
    have h32 : G.Reaches 3 2 := G.reaches_of_arc 3 (by simp [G]) (by simp [G])
    have h02 : G.Reaches 0 2 := G.reaches_of_arc 0 (by simp [G]) (by simp [G])
    have h12 : G.Reaches 1 2 := G.reaches_of_arc 1 (by simp [G]) (by simp [G])
    have h34 : G.Reaches 3 4 := G.reaches_of_arc 4 (by simp [G]) (by simp [G])
    have h35 : G.Reaches 3 5 := G.reaches_of_arc 5 (by simp [G]) (by simp [G])
    have h24 : G.Reaches 2 4 := G.reaches_trans h23 h34
    have h25 : G.Reaches 2 5 := G.reaches_trans h23 h35
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [chainsReachRel] at hab
    · exact G.reaches_refl 0
    · exact h02
    · exact G.reaches_trans h02 h23
    · exact G.reaches_trans h02 h24
    · exact G.reaches_trans h02 h25
    · exact G.reaches_refl 1
    · exact h12
    · exact G.reaches_trans h12 h23
    · exact G.reaches_trans h12 h24
    · exact G.reaches_trans h12 h25
    · exact G.reaches_refl 2
    · exact h23
    · exact h24
    · exact h25
    · exact h32
    · exact G.reaches_refl 3
    · exact h34
    · exact h35
    · exact G.reaches_refl 4
    · exact G.reaches_refl 5

private theorem chainsExa_scc_cases (C : (WeightedDigraph.ofCombinatorial chainsExa).SCC) :
    C.carrier = {0} ∨ C.carrier = {1} ∨ C.carrier = {2, 3} ∨
      C.carrier = {4} ∨ C.carrier = {5} := by
  let G := WeightedDigraph.ofCombinatorial chainsExa
  obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C
  have hmem : ∀ w : Fin 6, w ∈ (G.adjDigraph.toSCC v).carrier ↔
      chainsReachRel w v ∧ chainsReachRel v w := fun w ↦ by
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, chainsExa_reaches_iff, chainsExa_reaches_iff]
  fin_cases v
  · left; ext w; rw [hmem]; revert w; decide
  · right; left; ext w; rw [hmem]; revert w; decide
  · right; right; left; ext w; rw [hmem]; revert w; decide
  · right; right; left; ext w; rw [hmem]; revert w; decide
  · right; right; right; left; ext w; rw [hmem]; revert w; decide
  · right; right; right; right; ext w; rw [hmem]; revert w; decide

theorem chainsExa_sources :
    (WeightedDigraph.ofCombinatorial chainsExa).IsSourceSCC ({0} : Set (Fin 6)) ∧
      (WeightedDigraph.ofCombinatorial chainsExa).IsSourceSCC ({1} : Set (Fin 6)) ∧
      ∀ F : Set (Fin 6), (WeightedDigraph.ofCombinatorial chainsExa).IsSourceSCC F →
        F = {0} ∨ F = {1} := by
  let G := WeightedDigraph.ofCombinatorial chainsExa
  have h0_scc : (G.adjDigraph.toSCC 0).carrier = ({0} : Set (Fin 6)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, chainsExa_reaches_iff, chainsExa_reaches_iff]
    revert w; decide
  have h1_scc : (G.adjDigraph.toSCC 1).carrier = ({1} : Set (Fin 6)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, chainsExa_reaches_iff, chainsExa_reaches_iff]
    revert w; decide
  have hF0 : G.IsSourceSCC ({0} : Set (Fin 6)) := by
    refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 0, h0_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  have hF1 : G.IsSourceSCC ({1} : Set (Fin 6)) := by
    refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 1, h1_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  refine ⟨hF0, hF1, fun F hF ↦ ?_⟩
  obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSourceSCC_iff.mp hF
  rcases chainsExa_scc_cases C with h | h | h | h | h
  · exact .inl h
  · exact .inr h
  · exfalso
    have h0 := hclosed 0 (by rw [h]; simp)
    simp [h] at h0
  · exfalso
    have h3 := hclosed 4 (by rw [h]; simp)
    simp [h] at h3
  · exfalso
    have h3 := hclosed 5 (by rw [h]; simp)
    simp [h] at h3

theorem chainsExa_sinks :
    (WeightedDigraph.ofCombinatorial chainsExa).IsSinkSCC ({4} : Set (Fin 6)) ∧
      (WeightedDigraph.ofCombinatorial chainsExa).IsSinkSCC ({5} : Set (Fin 6)) ∧
      ∀ S : Set (Fin 6), (WeightedDigraph.ofCombinatorial chainsExa).IsSinkSCC S →
        S = {4} ∨ S = {5} := by
  let G := WeightedDigraph.ofCombinatorial chainsExa
  have h4_scc : (G.adjDigraph.toSCC 4).carrier = ({4} : Set (Fin 6)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, chainsExa_reaches_iff, chainsExa_reaches_iff]
    revert w; decide
  have h5_scc : (G.adjDigraph.toSCC 5).carrier = ({5} : Set (Fin 6)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, chainsExa_reaches_iff, chainsExa_reaches_iff]
    revert w; decide
  have hS4 : G.IsSinkSCC ({4} : Set (Fin 6)) := by
    refine WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 4, h4_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  have hS5 : G.IsSinkSCC ({5} : Set (Fin 6)) := by
    refine WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 5, h5_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  refine ⟨hS4, hS5, fun S hS ↦ ?_⟩
  obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSinkSCC_iff.mp hS
  rcases chainsExa_scc_cases C with h | h | h | h | h
  · exfalso
    have h2 := hclosed 0 (by rw [h]; simp)
    simp [h] at h2
  · exfalso
    have h2 := hclosed 1 (by rw [h]; simp)
    simp [h] at h2
  · exfalso
    have h4 := hclosed 4 (by rw [h]; simp)
    simp [h] at h4
  · exact .inl h
  · exact .inr h

theorem chainsExa_stream :
    (WeightedDigraph.ofCombinatorial chainsExa).stream = ({2, 3} : Set (Fin 6)) := by
  ext v
  rw [WeightedDigraph.mem_stream]
  rcases chainsExa_sources with ⟨hF0, hF1, hallF⟩
  rcases chainsExa_sinks with ⟨hS4, hS5, hallS⟩
  constructor
  · rintro ⟨hF, hS⟩
    have hv0 : v ≠ 0 := fun h ↦ hF {0} hF0 (h ▸ rfl)
    have hv1 : v ≠ 1 := fun h ↦ hF {1} hF1 (h ▸ rfl)
    have hv4 : v ≠ 4 := fun h ↦ hS {4} hS4 (h ▸ rfl)
    have hv5 : v ≠ 5 := fun h ↦ hS {5} hS5 (h ▸ rfl)
    fin_cases v <;> solve
      | simp
      | exact absurd rfl hv0
      | exact absurd rfl hv1
      | exact absurd rfl hv4
      | exact absurd rfl hv5
  · intro hv
    refine ⟨fun F hF hvF ↦ ?_, fun S hS hvS ↦ ?_⟩
    · rcases hallF F hF with rfl | rfl <;>
        exact (by revert v hv hvF; decide : False)
    · rcases hallS S hS with rfl | rfl <;>
        exact (by revert v hv hvS; decide : False)

private theorem chainsExa_isMaximalChain_aux (a b : Fin 6) (ha : a = 0 ∨ a = 1)
    (hb : b = 4 ∨ b = 5) :
    (WeightedDigraph.ofCombinatorial chainsExa).IsMaximalChain ({a, 2, 3, b} : Set (Fin 6)) := by
  let G := WeightedDigraph.ofCombinatorial chainsExa
  rw [WeightedDigraph.isMaximalChain_iff, WeightedDigraph.isChain_iff]
  refine ⟨fun u hu v hv ↦ ?_, fun W hW hsub ↦ ?_⟩
  · rw [chainsExa_reaches_iff, chainsExa_reaches_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      · revert u v hu hv; decide
  · apply Set.Subset.antisymm _ hsub
    intro w hw
    have haW : a ∈ W := hsub (by simp)
    have hbW : b ∈ W := hsub (by simp)
    have hcmpa := (WeightedDigraph.isChain_iff.mp hW) a haW w hw
    have hcmpb := (WeightedDigraph.isChain_iff.mp hW) b hbW w hw
    rw [chainsExa_reaches_iff, chainsExa_reaches_iff] at hcmpa hcmpb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      · fin_cases w <;> solve | simp | (exfalso; revert hcmpa hcmpb; decide)

theorem chainsExa_maximalChains :
    (WeightedDigraph.ofCombinatorial chainsExa).IsMaximalChain ({0, 2, 3, 4} : Set (Fin 6)) ∧
      (WeightedDigraph.ofCombinatorial chainsExa).IsMaximalChain ({0, 2, 3, 5} : Set (Fin 6)) ∧
      (WeightedDigraph.ofCombinatorial chainsExa).IsMaximalChain ({1, 2, 3, 4} : Set (Fin 6)) ∧
      (WeightedDigraph.ofCombinatorial chainsExa).IsMaximalChain ({1, 2, 3, 5} : Set (Fin 6)) :=
  ⟨chainsExa_isMaximalChain_aux 0 4 (.inl rfl) (.inl rfl),
   chainsExa_isMaximalChain_aux 0 5 (.inl rfl) (.inr rfl),
   chainsExa_isMaximalChain_aux 1 4 (.inr rfl) (.inl rfl),
   chainsExa_isMaximalChain_aux 1 5 (.inr rfl) (.inr rfl)⟩

/-- Complete classification of the four maximal chains in Example `exa:chains`. -/
theorem chainsExa_isMaximalChain_iff (U : Set (Fin 6)) :
    (WeightedDigraph.ofCombinatorial chainsExa).IsMaximalChain U ↔
      U = {0, 2, 3, 4} ∨ U = {0, 2, 3, 5} ∨ U = {1, 2, 3, 4} ∨ U = {1, 2, 3, 5} := by
  let G := WeightedDigraph.ofCombinatorial chainsExa
  constructor
  · intro hU
    obtain ⟨hchain, hmax⟩ := WeightedDigraph.isMaximalChain_iff.mp hU
    have h01 : ¬((0 : Fin 6) ∈ U ∧ (1 : Fin 6) ∈ U) := by
      rintro ⟨h0, h1⟩
      have hcmp := WeightedDigraph.isChain_iff.mp hchain 0 h0 1 h1
      rw [chainsExa_reaches_iff, chainsExa_reaches_iff] at hcmp
      exact (by revert hcmp; decide : False)
    have h45 : ¬((4 : Fin 6) ∈ U ∧ (5 : Fin 6) ∈ U) := by
      rintro ⟨h4, h5⟩
      have hcmp := WeightedDigraph.isChain_iff.mp hchain 4 h4 5 h5
      rw [chainsExa_reaches_iff, chainsExa_reaches_iff] at hcmp
      exact (by revert hcmp; decide : False)
    rcases chainsExa_maximalChains with ⟨hM04, hM05, hM14, hM15⟩
    have hsub_eq : ∀ W : Set (Fin 6), G.IsMaximalChain W → U ⊆ W → U = W := fun W hW hsub ↦
      (hmax W (WeightedDigraph.isMaximalChain_iff.mp hW).1 hsub).symm
    have hsub_of : ∀ (a b : Fin 6), (∀ v ∈ U, v = 0 ∨ v = 1 → v = a) →
        (∀ v ∈ U, v = 4 ∨ v = 5 → v = b) → U ⊆ ({a, 2, 3, b} : Set (Fin 6)) := by
      intro a b ha hb v hv
      have hv6 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by fin_cases v <;> simp
      rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ha 0 hv (.inl rfl)]; exact Set.mem_insert a _
      · rw [ha 1 hv (.inr rfl)]; exact Set.mem_insert a _
      · exact Set.mem_insert_of_mem a (Set.mem_insert 2 _)
      · exact Set.mem_insert_of_mem a (Set.mem_insert_of_mem 2 (Set.mem_insert 3 _))
      · rw [hb 4 hv (.inl rfl)]
        exact Set.mem_insert_of_mem a
          (Set.mem_insert_of_mem 2 (Set.mem_insert_of_mem 3 (Set.mem_singleton b)))
      · rw [hb 5 hv (.inr rfl)]
        exact Set.mem_insert_of_mem a
          (Set.mem_insert_of_mem 2 (Set.mem_insert_of_mem 3 (Set.mem_singleton b)))
    have h0_imp : (0 : Fin 6) ∈ U → ∀ v ∈ U, v = 0 ∨ v = 1 → v = 0 := by
      rintro h0 v hv (rfl | rfl)
      · rfl
      · exact absurd ⟨h0, hv⟩ h01
    have h0_not : (0 : Fin 6) ∉ U → ∀ v ∈ U, v = 0 ∨ v = 1 → v = 1 := by
      rintro h0 v hv (rfl | rfl)
      · exact absurd hv h0
      · rfl
    have h4_imp : (4 : Fin 6) ∈ U → ∀ v ∈ U, v = 4 ∨ v = 5 → v = 4 := by
      rintro h4 v hv (rfl | rfl)
      · rfl
      · exact absurd ⟨h4, hv⟩ h45
    have h4_not : (4 : Fin 6) ∉ U → ∀ v ∈ U, v = 4 ∨ v = 5 → v = 5 := by
      rintro h4 v hv (rfl | rfl)
      · exact absurd hv h4
      · rfl
    by_cases h0 : (0 : Fin 6) ∈ U <;> by_cases h4 : (4 : Fin 6) ∈ U
    · exact .inl (hsub_eq _ hM04 (hsub_of 0 4 (h0_imp h0) (h4_imp h4)))
    · exact .inr (.inl (hsub_eq _ hM05 (hsub_of 0 5 (h0_imp h0) (h4_not h4))))
    · exact .inr (.inr (.inl (hsub_eq _ hM14 (hsub_of 1 4 (h0_not h0) (h4_imp h4)))))
    · exact .inr (.inr (.inr (hsub_eq _ hM15 (hsub_of 1 5 (h0_not h0) (h4_not h4)))))
  · rintro (rfl | rfl | rfl | rfl)
    · exact chainsExa_maximalChains.1
    · exact chainsExa_maximalChains.2.1
    · exact chainsExa_maximalChains.2.2.1
    · exact chainsExa_maximalChains.2.2.2

end ExaChains

/-! ### Example 4: `exa:sss` (`P_n`, `C_n`, and `fig:exa:sss`) -/

section ExaSSS

/-- Oriented path `P_n` on `Fin n` with `n - 1` arcs `i → i + 1` (`exa:sss` (i)). -/
def directedPathGraph (n : ℕ) : DirectedMultigraph (Fin n) (Fin (n - 1)) where
  src i := ⟨i.1, by omega⟩
  tgt i := ⟨i.1 + 1, by omega⟩

@[simp] theorem directedPathGraph_src (n : ℕ) (i : Fin (n - 1)) :
    (directedPathGraph n).src i = ⟨i.1, by omega⟩ := by
  rw [directedPathGraph]

@[simp] theorem directedPathGraph_tgt (n : ℕ) (i : Fin (n - 1)) :
    (directedPathGraph n).tgt i = ⟨i.1 + 1, by omega⟩ := by
  rw [directedPathGraph]

theorem directedPathGraph_adj_iff {n : ℕ} (u v : Fin n) :
    (WeightedDigraph.ofCombinatorial (directedPathGraph n)).adjDigraph.Adj u v ↔
      v.1 = u.1 + 1 := by
  rw [WeightedDigraph.adjDigraph_adj]
  constructor
  · rintro ⟨i, hs, ht⟩
    simp only [WeightedDigraph.ofCombinatorial_graph, directedPathGraph_src,
      directedPathGraph_tgt, Fin.ext_iff] at hs ht
    omega
  · intro hv
    refine ⟨⟨u.1, by omega⟩, ?_, ?_⟩ <;>
      simp [Fin.ext_iff, hv]

theorem directedPathGraph_reaches_iff {n : ℕ} (u v : Fin n) :
    (WeightedDigraph.ofCombinatorial (directedPathGraph n)).Reaches u v ↔ u ≤ v := by
  let G := WeightedDigraph.ofCombinatorial (directedPathGraph n)
  rw [WeightedDigraph.reaches_iff]
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hxy ih =>
      exact le_trans ih (Nat.le_of_lt (by rw [(directedPathGraph_adj_iff _ _).mp hxy]; omega))
  · intro huv
    have hstep : ∀ k : ℕ, ∀ x y : Fin n, x.1 + k = y.1 →
        Relation.ReflTransGen G.adjDigraph.Adj x y := by
      intro k
      induction k with
      | zero =>
        intro x y hxy
        have : x = y := Fin.ext (by omega)
        subst this
        exact .refl
      | succ k ih =>
        intro x y hxy
        let x' : Fin n := ⟨x.1 + 1, by omega⟩
        have hadj : G.adjDigraph.Adj x x' := (directedPathGraph_adj_iff x x').mpr rfl
        exact .head hadj (ih x' y (by dsimp [x']; omega))
    exact hstep (v.1 - u.1) u v (by change u.1 ≤ v.1 at huv; omega)

theorem directedPathGraph_isDConnected (n : ℕ) :
    (WeightedDigraph.ofCombinatorial (directedPathGraph n)).IsDConnected := by
  rw [WeightedDigraph.isDConnected_iff_forall_reaches]
  intro u v
  simp only [directedPathGraph_reaches_iff]
  exact le_total u v

theorem directedPathGraph_not_isStronglyConnected {n : ℕ} (hn : 2 ≤ n) :
    ¬ (WeightedDigraph.ofCombinatorial (directedPathGraph n)).IsStronglyConnected := by
  rw [WeightedDigraph.isStronglyConnected_iff_forall_reaches]
  intro h
  have h10 := (directedPathGraph_reaches_iff (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩).mp
    (h ⟨1, by omega⟩ ⟨0, by omega⟩)
  change (1 : ℕ) ≤ 0 at h10
  omega

private theorem directedPathGraph_scc_eq_singleton {n : ℕ} (v : Fin n) :
    ((WeightedDigraph.ofCombinatorial (directedPathGraph n)).adjDigraph.toSCC v).carrier =
      {v} := by
  ext w
  rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
    ← WeightedDigraph.reaches_iff, directedPathGraph_reaches_iff, directedPathGraph_reaches_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

theorem directedPathGraph_unique_source {n : ℕ} (hn : 2 ≤ n) :
    (WeightedDigraph.ofCombinatorial (directedPathGraph n)).IsSourceSCC
        ({⟨0, by omega⟩} : Set (Fin n)) ∧
      ∀ F : Set (Fin n), (WeightedDigraph.ofCombinatorial (directedPathGraph n)).IsSourceSCC F →
        F = {⟨0, by omega⟩} := by
  let G := WeightedDigraph.ofCombinatorial (directedPathGraph n)
  let v₀ : Fin n := ⟨0, by omega⟩
  refine ⟨?_, ?_⟩
  · refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC v₀, ?_⟩, fun a ha ↦ ?_⟩
    · exact directedPathGraph_scc_eq_singleton v₀
    · simp only [Set.mem_singleton_iff, WeightedDigraph.ofCombinatorial_graph,
        directedPathGraph_tgt, Fin.ext_iff] at ha
      omega
  · intro F hF
    obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSourceSCC_iff.mp hF
    obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C
    have hv_scc := directedPathGraph_scc_eq_singleton v
    rw [hv_scc] at hclosed ⊢
    by_cases hv : v.1 = 0
    · congr 1; exact Fin.ext hv
    · exfalso
      let a : Fin (n - 1) := ⟨v.1 - 1, by omega⟩
      have ha_tgt : G.graph.tgt a ∈ ({v} : Set (Fin n)) := by
        simp [G, a, Fin.ext_iff]; omega
      have ha_src := hclosed a ha_tgt
      simp [a, Fin.ext_iff] at ha_src
      omega

theorem directedPathGraph_unique_sink {n : ℕ} (hn : 2 ≤ n) :
    (WeightedDigraph.ofCombinatorial (directedPathGraph n)).IsSinkSCC
        ({⟨n - 1, by omega⟩} : Set (Fin n)) ∧
      ∀ S : Set (Fin n), (WeightedDigraph.ofCombinatorial (directedPathGraph n)).IsSinkSCC S →
        S = {⟨n - 1, by omega⟩} := by
  let G := WeightedDigraph.ofCombinatorial (directedPathGraph n)
  let vn : Fin n := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · refine WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC vn, ?_⟩, fun a ha ↦ ?_⟩
    · exact directedPathGraph_scc_eq_singleton vn
    · simp only [Set.mem_singleton_iff, WeightedDigraph.ofCombinatorial_graph,
        directedPathGraph_src, Fin.ext_iff] at ha
      omega
  · intro S hS
    obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSinkSCC_iff.mp hS
    obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C
    have hv_scc := directedPathGraph_scc_eq_singleton v
    rw [hv_scc] at hclosed ⊢
    by_cases hv : v.1 = n - 1
    · congr 1; exact Fin.ext hv
    · exfalso
      let a : Fin (n - 1) := ⟨v.1, by omega⟩
      have ha_src : G.graph.src a ∈ ({v} : Set (Fin n)) := by
        simp [G, a]
      have ha_tgt := hclosed a ha_src
      simp [a, Fin.ext_iff] at ha_tgt

theorem directedPathGraph_stream {n : ℕ} (hn : 2 ≤ n) :
    (WeightedDigraph.ofCombinatorial (directedPathGraph n)).stream =
      {v : Fin n | v.1 ≠ 0 ∧ v.1 ≠ n - 1} := by
  obtain ⟨hF0, hallF⟩ := directedPathGraph_unique_source hn
  obtain ⟨hSn, hallS⟩ := directedPathGraph_unique_sink hn
  ext v
  rw [WeightedDigraph.mem_stream]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hF, hS⟩
    refine ⟨fun hv0 ↦ hF _ hF0 (by simp [Fin.ext_iff, hv0]),
      fun hvn ↦ hS _ hSn (by simp [Fin.ext_iff, hvn])⟩
  · rintro ⟨hv0, hvn⟩
    refine ⟨fun F hF hvF ↦ ?_, fun S hS hvS ↦ ?_⟩
    · rw [hallF F hF, Set.mem_singleton_iff, Fin.ext_iff] at hvF
      exact hv0 hvF
    · rw [hallS S hS, Set.mem_singleton_iff, Fin.ext_iff] at hvS
      exact hvn hvS

/-- Oriented cycle `C_n` on `Fin n` with arcs `i → (i + 1) mod n` (`exa:sss` (ii)). -/
def directedCycleGraph (n : ℕ) : DirectedMultigraph (Fin n) (Fin n) where
  src i := i
  tgt i := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

@[simp] theorem directedCycleGraph_src (n : ℕ) (i : Fin n) :
    (directedCycleGraph n).src i = i := by
  rw [directedCycleGraph]

@[simp] theorem directedCycleGraph_tgt (n : ℕ) (i : Fin n) :
    (directedCycleGraph n).tgt i = ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rw [directedCycleGraph]

theorem directedCycleGraph_isStronglyConnected {n : ℕ} (hn : 3 ≤ n) :
    (WeightedDigraph.ofCombinatorial (directedCycleGraph n)).IsStronglyConnected := by
  let G := WeightedDigraph.ofCombinatorial (directedCycleGraph n)
  have hn0 : 0 < n := by omega
  rw [WeightedDigraph.isStronglyConnected_iff_forall_reaches]
  have hstep : ∀ k : ℕ, ∀ u : Fin n,
      G.Reaches u ⟨(u.1 + k) % n, Nat.mod_lt _ hn0⟩ := by
    intro k
    induction k with
    | zero =>
      intro u
      have hu : (⟨(u.1 + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = u := by
        ext; simp [Nat.mod_eq_of_lt u.isLt]
      rw [hu]
      exact G.reaches_refl u
    | succ k ih =>
      intro u
      let w : Fin n := ⟨(u.1 + k) % n, Nat.mod_lt _ hn0⟩
      have hw : G.Reaches w ⟨(u.1 + (k + 1)) % n, Nat.mod_lt _ hn0⟩ := by
        refine G.reaches_of_arc w (by simp [G]) ?_
        ext
        simp [G, w, Nat.add_assoc, Nat.mod_add_mod]
      exact G.reaches_trans (ih u) hw
  intro u v
  have hk := hstep (v.1 + (n - u.1)) u
  have hv : (⟨(u.1 + (v.1 + (n - u.1))) % n, Nat.mod_lt _ hn0⟩ : Fin n) = v := by
    ext
    dsimp only
    have hlt : u.1 < n := u.isLt
    rw [show u.1 + (v.1 + (n - u.1)) = v.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt v.isLt]
  rwa [hv] at hk

theorem directedCycleGraph_unique_source_sink_stream {n : ℕ} (hn : 3 ≤ n) :
    (WeightedDigraph.ofCombinatorial (directedCycleGraph n)).IsSourceSCC (Set.univ : Set (Fin n)) ∧
      (∀ F : Set (Fin n),
        (WeightedDigraph.ofCombinatorial (directedCycleGraph n)).IsSourceSCC F → F = Set.univ) ∧
      (WeightedDigraph.ofCombinatorial (directedCycleGraph n)).IsSinkSCC (Set.univ : Set (Fin n)) ∧
      (∀ S : Set (Fin n),
        (WeightedDigraph.ofCombinatorial (directedCycleGraph n)).IsSinkSCC S → S = Set.univ) ∧
      (WeightedDigraph.ofCombinatorial (directedCycleGraph n)).stream = ∅ := by
  let G := WeightedDigraph.ofCombinatorial (directedCycleGraph n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsc := directedCycleGraph_isStronglyConnected hn
  obtain ⟨C, hC, _⟩ := G.isStronglyConnected_iff_unique_scc.mp hsc
  have hsub : Subsingleton G.SCC := G.isStronglyConnected_iff_subsingleton_scc.mp hsc
  have hsrc : G.IsSourceSCC Set.univ :=
    WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨C, hC⟩, fun _ _ ↦ Set.mem_univ _⟩
  have hsnk : G.IsSinkSCC Set.univ :=
    WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨C, hC⟩, fun _ _ ↦ Set.mem_univ _⟩
  refine ⟨hsrc, fun F hF ↦ ?_, hsnk, fun S hS ↦ ?_, ?_⟩
  · obtain ⟨⟨C', rfl⟩, _⟩ := WeightedDigraph.isSourceSCC_iff.mp hF
    rw [Subsingleton.elim C' C, hC]
  · obtain ⟨⟨C', rfl⟩, _⟩ := WeightedDigraph.isSinkSCC_iff.mp hS
    rw [Subsingleton.elim C' C, hC]
  · ext v
    simp only [WeightedDigraph.mem_stream, Set.mem_empty_iff_false, iff_false, not_and]
    intro hF _
    exact hF Set.univ hsrc (Set.mem_univ v)

/-- Eight-vertex digraph from `exa:sss` (`fig:exa:sss`), with vertices `u₁, u₂, u₃, v₁, v₂, v₃,
w₁, w₂` indexed `0..7` and ten arcs `0 → 2, 2 → 1, 1 → 0, 1 → 4, 0 → 3, 3 → 5, 5 → 4, 4 → 3,
5 → 7, 3 → 6`. -/
def sssEightExa : DirectedMultigraph (Fin 8) (Fin 10) where
  src := ![0, 2, 1, 1, 0, 3, 5, 4, 5, 3]
  tgt := ![2, 1, 0, 4, 3, 5, 4, 3, 7, 6]

@[simp] theorem sssEightExa_src (a : Fin 10) :
    sssEightExa.src a = ![0, 2, 1, 1, 0, 3, 5, 4, 5, 3] a := by
  rw [sssEightExa]

@[simp] theorem sssEightExa_tgt (a : Fin 10) :
    sssEightExa.tgt a = ![2, 1, 0, 4, 3, 5, 4, 3, 7, 6] a := by
  rw [sssEightExa]

private def sssReachRel (u v : Fin 8) : Prop :=
  u = v ∨ u.1 < 3 ∨ (3 ≤ u.1 ∧ u.1 < 6 ∧ 3 ≤ v.1)

private instance : DecidableRel sssReachRel := by
  intro u v
  unfold sssReachRel
  infer_instance

private theorem sssEightExa_reaches_iff (u v : Fin 8) :
    (WeightedDigraph.ofCombinatorial sssEightExa).Reaches u v ↔ sssReachRel u v := by
  let G := WeightedDigraph.ofCombinatorial sssEightExa
  refine reaches_iff_of_rel G sssReachRel (fun v ↦ .inl rfl) ?_ ?_ ?_ u v
  · intro a b c hab hbc; revert a b c hab hbc; decide
  · intro a b hab
    rw [WeightedDigraph.adjDigraph_adj] at hab
    simp only [G, WeightedDigraph.ofCombinatorial_graph, sssEightExa_src, sssEightExa_tgt] at hab
    revert a b hab; decide
  · have h02 : G.Reaches 0 2 := G.reaches_of_arc 0 (by simp [G]) (by simp [G])
    have h21 : G.Reaches 2 1 := G.reaches_of_arc 1 (by simp [G]) (by simp [G])
    have h10 : G.Reaches 1 0 := G.reaches_of_arc 2 (by simp [G]) (by simp [G])
    have h03 : G.Reaches 0 3 := G.reaches_of_arc 4 (by simp [G]) (by simp [G])
    have h35 : G.Reaches 3 5 := G.reaches_of_arc 5 (by simp [G]) (by simp [G])
    have h54 : G.Reaches 5 4 := G.reaches_of_arc 6 (by simp [G]) (by simp [G])
    have h43 : G.Reaches 4 3 := G.reaches_of_arc 7 (by simp [G]) (by simp [G])
    have h57 : G.Reaches 5 7 := G.reaches_of_arc 8 (by simp [G]) (by simp [G])
    have h36 : G.Reaches 3 6 := G.reaches_of_arc 9 (by simp [G]) (by simp [G])
    have h01 : G.Reaches 0 1 := G.reaches_trans h02 h21
    have h12 : G.Reaches 1 2 := G.reaches_trans h10 h02
    have h20 : G.Reaches 2 0 := G.reaches_trans h21 h10
    have h34 : G.Reaches 3 4 := G.reaches_trans h35 h54
    have h53 : G.Reaches 5 3 := G.reaches_trans h54 h43
    have h45 : G.Reaches 4 5 := G.reaches_trans h43 h35
    have h37 : G.Reaches 3 7 := G.reaches_trans h35 h57
    have hfrom0 : ∀ v : Fin 8, G.Reaches 0 v := fun v ↦ by
      fin_cases v
      · exact G.reaches_refl 0
      · exact h01
      · exact h02
      · exact h03
      · exact G.reaches_trans h03 h34
      · exact G.reaches_trans h03 h35
      · exact G.reaches_trans h03 h36
      · exact G.reaches_trans h03 h37
    have hfrom3 : ∀ v : Fin 8, 3 ≤ v.1 → G.Reaches 3 v := fun v hv ↦ by
      fin_cases v <;> simp at hv
      · exact G.reaches_refl 3
      · exact h34
      · exact h35
      · exact h36
      · exact h37
    intro a b hab
    fin_cases a <;> dsimp only [sssReachRel] at hab
    · exact hfrom0 b
    · exact G.reaches_trans h10 (hfrom0 b)
    · exact G.reaches_trans h20 (hfrom0 b)
    · rcases hab with rfl | h | ⟨_, _, h3⟩
      · exact G.reaches_refl 3
      · exact absurd h (by decide)
      · exact hfrom3 b h3
    · rcases hab with rfl | h | ⟨_, _, h3⟩
      · exact G.reaches_refl 4
      · exact absurd h (by decide)
      · exact G.reaches_trans h43 (hfrom3 b h3)
    · rcases hab with rfl | h | ⟨_, _, h3⟩
      · exact G.reaches_refl 5
      · exact absurd h (by decide)
      · exact G.reaches_trans h53 (hfrom3 b h3)
    · rcases hab with rfl | h | ⟨_, h, _⟩
      · exact G.reaches_refl 6
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rcases hab with rfl | h | ⟨_, h, _⟩
      · exact G.reaches_refl 7
      · exact absurd h (by decide)
      · exact absurd h (by decide)

private theorem sssEightExa_scc_cases (C : (WeightedDigraph.ofCombinatorial sssEightExa).SCC) :
    C.carrier = {0, 1, 2} ∨ C.carrier = {3, 4, 5} ∨ C.carrier = {6} ∨ C.carrier = {7} := by
  let G := WeightedDigraph.ofCombinatorial sssEightExa
  obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C
  have hmem : ∀ w : Fin 8, w ∈ (G.adjDigraph.toSCC v).carrier ↔
      sssReachRel w v ∧ sssReachRel v w := fun w ↦ by
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, sssEightExa_reaches_iff, sssEightExa_reaches_iff]
  fin_cases v
  · left; ext w; rw [hmem]; revert w; decide
  · left; ext w; rw [hmem]; revert w; decide
  · left; ext w; rw [hmem]; revert w; decide
  · right; left; ext w; rw [hmem]; revert w; decide
  · right; left; ext w; rw [hmem]; revert w; decide
  · right; left; ext w; rw [hmem]; revert w; decide
  · right; right; left; ext w; rw [hmem]; revert w; decide
  · right; right; right; ext w; rw [hmem]; revert w; decide

theorem sssEightExa_not_isDConnected_not_isStronglyConnected :
    ¬ (WeightedDigraph.ofCombinatorial sssEightExa).IsDConnected ∧
      ¬ (WeightedDigraph.ofCombinatorial sssEightExa).IsStronglyConnected := by
  let G := WeightedDigraph.ofCombinatorial sssEightExa
  have hnd : ¬ G.IsDConnected := by
    rw [WeightedDigraph.isDConnected_iff_forall_reaches]
    intro h
    rcases h 6 7 with h67 | h76
    · rw [sssEightExa_reaches_iff] at h67; revert h67; decide
    · rw [sssEightExa_reaches_iff] at h76; revert h76; decide
  exact ⟨hnd, fun hsc ↦ hnd hsc.isDConnected⟩

theorem sssEightExa_sources_sinks_stream :
    (WeightedDigraph.ofCombinatorial sssEightExa).IsSourceSCC ({0, 1, 2} : Set (Fin 8)) ∧
      (∀ F : Set (Fin 8), (WeightedDigraph.ofCombinatorial sssEightExa).IsSourceSCC F →
        F = {0, 1, 2}) ∧
      (WeightedDigraph.ofCombinatorial sssEightExa).IsSinkSCC ({6} : Set (Fin 8)) ∧
      (WeightedDigraph.ofCombinatorial sssEightExa).IsSinkSCC ({7} : Set (Fin 8)) ∧
      (∀ S : Set (Fin 8), (WeightedDigraph.ofCombinatorial sssEightExa).IsSinkSCC S →
        S = {6} ∨ S = {7}) ∧
      (WeightedDigraph.ofCombinatorial sssEightExa).stream = ({3, 4, 5} : Set (Fin 8)) := by
  let G := WeightedDigraph.ofCombinatorial sssEightExa
  have h0_scc : (G.adjDigraph.toSCC 0).carrier = ({0, 1, 2} : Set (Fin 8)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, sssEightExa_reaches_iff, sssEightExa_reaches_iff]
    revert w; decide
  have h6_scc : (G.adjDigraph.toSCC 6).carrier = ({6} : Set (Fin 8)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, sssEightExa_reaches_iff, sssEightExa_reaches_iff]
    revert w; decide
  have h7_scc : (G.adjDigraph.toSCC 7).carrier = ({7} : Set (Fin 8)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, sssEightExa_reaches_iff, sssEightExa_reaches_iff]
    revert w; decide
  have hF0 : G.IsSourceSCC ({0, 1, 2} : Set (Fin 8)) := by
    refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 0, h0_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha ⊢
  have hS6 : G.IsSinkSCC ({6} : Set (Fin 8)) := by
    refine WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 6, h6_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  have hS7 : G.IsSinkSCC ({7} : Set (Fin 8)) := by
    refine WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 7, h7_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  have hallF : ∀ F : Set (Fin 8), G.IsSourceSCC F → F = {0, 1, 2} := by
    intro F hF
    obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSourceSCC_iff.mp hF
    rcases sssEightExa_scc_cases C with h | h | h | h
    · exact h
    · exfalso
      have h0 := hclosed 4 (by rw [h]; simp [G])
      simp [G, h] at h0
    · exfalso
      have h3 := hclosed 9 (by rw [h]; simp [G])
      simp [G, h] at h3
    · exfalso
      have h5 := hclosed 8 (by rw [h]; simp [G])
      simp [G, h] at h5
  have hallS : ∀ S : Set (Fin 8), G.IsSinkSCC S → S = {6} ∨ S = {7} := by
    intro S hS
    obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSinkSCC_iff.mp hS
    rcases sssEightExa_scc_cases C with h | h | h | h
    · exfalso
      have h3 := hclosed 4 (by rw [h]; simp [G])
      simp [G, h] at h3
    · exfalso
      have h6 := hclosed 9 (by rw [h]; simp [G])
      simp [G, h] at h6
    · exact .inl h
    · exact .inr h
  refine ⟨hF0, hallF, hS6, hS7, hallS, ?_⟩
  ext v
  rw [WeightedDigraph.mem_stream]
  constructor
  · rintro ⟨hF, hS⟩
    have hvF : v ∉ ({0, 1, 2} : Set (Fin 8)) := hF _ hF0
    have hv6 : v ≠ 6 := fun h ↦ hS _ hS6 (h ▸ rfl)
    have hv7 : v ≠ 7 := fun h ↦ hS _ hS7 (h ▸ rfl)
    fin_cases v <;> solve
      | simp
      | (exfalso; apply hvF; simp)
      | exact absurd rfl hv6
      | exact absurd rfl hv7
  · intro hv
    refine ⟨fun F hF hvF ↦ ?_, fun S hS hvS ↦ ?_⟩
    · rw [hallF F hF] at hvF; revert v hv hvF; decide
    · rcases hallS S hS with rfl | rfl <;> (revert v hv hvS; decide)

theorem sssEightExa_maximalChains :
    (WeightedDigraph.ofCombinatorial sssEightExa).IsMaximalChain
        ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 8)) ∧
      (WeightedDigraph.ofCombinatorial sssEightExa).IsMaximalChain
        ({0, 1, 2, 3, 4, 5, 7} : Set (Fin 8)) ∧
      ∀ U : Set (Fin 8), (WeightedDigraph.ofCombinatorial sssEightExa).IsMaximalChain U →
        U = {0, 1, 2, 3, 4, 5, 6} ∨ U = {0, 1, 2, 3, 4, 5, 7} := by
  let G := WeightedDigraph.ofCombinatorial sssEightExa
  have hmc6 : G.IsMaximalChain ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 8)) := by
    rw [WeightedDigraph.isMaximalChain_iff, WeightedDigraph.isChain_iff]
    refine ⟨fun u hu v hv ↦ ?_, fun W hW hsub ↦ ?_⟩
    · rw [sssEightExa_reaches_iff, sssEightExa_reaches_iff]
      revert u v hu hv; decide
    · apply Set.Subset.antisymm _ hsub
      intro w hw
      have h6W : (6 : Fin 8) ∈ W := hsub (by simp)
      have hcmp := (WeightedDigraph.isChain_iff.mp hW) 6 h6W w hw
      rw [sssEightExa_reaches_iff, sssEightExa_reaches_iff] at hcmp
      fin_cases w <;> solve | simp | (exfalso; revert hcmp; decide)
  have hmc7 : G.IsMaximalChain ({0, 1, 2, 3, 4, 5, 7} : Set (Fin 8)) := by
    rw [WeightedDigraph.isMaximalChain_iff, WeightedDigraph.isChain_iff]
    refine ⟨fun u hu v hv ↦ ?_, fun W hW hsub ↦ ?_⟩
    · rw [sssEightExa_reaches_iff, sssEightExa_reaches_iff]
      revert u v hu hv; decide
    · apply Set.Subset.antisymm _ hsub
      intro w hw
      have h7W : (7 : Fin 8) ∈ W := hsub (by simp)
      have hcmp := (WeightedDigraph.isChain_iff.mp hW) 7 h7W w hw
      rw [sssEightExa_reaches_iff, sssEightExa_reaches_iff] at hcmp
      fin_cases w <;> solve | simp | (exfalso; revert hcmp; decide)
  refine ⟨hmc6, hmc7, fun U hU ↦ ?_⟩
  by_cases h6 : (6 : Fin 8) ∈ U
  · left
    have h7 : (7 : Fin 8) ∉ U := fun h7 ↦ by
      have hcmp := (WeightedDigraph.isChain_iff.mp
        (WeightedDigraph.isMaximalChain_iff.mp hU).1) 6 h6 7 h7
      rw [sssEightExa_reaches_iff, sssEightExa_reaches_iff] at hcmp
      revert hcmp; decide
    have hsub : U ⊆ ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 8)) := fun w hw ↦ by
      fin_cases w <;> solve | simp | exact absurd hw h7
    exact ((WeightedDigraph.isMaximalChain_iff.mp hU).2 _
      (WeightedDigraph.isMaximalChain_iff.mp hmc6).1 hsub).symm
  · right
    have hsub : U ⊆ ({0, 1, 2, 3, 4, 5, 7} : Set (Fin 8)) := fun w hw ↦ by
      fin_cases w <;> solve | simp | exact absurd hw h6
    exact ((WeightedDigraph.isMaximalChain_iff.mp hU).2 _
      (WeightedDigraph.isMaximalChain_iff.mp hmc7).1 hsub).symm

end ExaSSS

/-! ### Example 5: `exa:counter_exa_1s1f` (`fig:exa:counter_exa_1s1f`) -/

section ExaDiamond

/-- Four-vertex diamond digraph from `exa:counter_exa_1s1f` (`fig:exa:counter_exa_1s1f`) with
arcs `0 → 1`, `0 → 2`, `1 → 3`, and `2 → 3`. -/
def diamondExa : DirectedMultigraph (Fin 4) (Fin 4) where
  src := ![0, 0, 1, 2]
  tgt := ![1, 2, 3, 3]

@[simp] theorem diamondExa_src (a : Fin 4) :
    diamondExa.src a = ![0, 0, 1, 2] a := by
  rw [diamondExa]

@[simp] theorem diamondExa_tgt (a : Fin 4) :
    diamondExa.tgt a = ![1, 2, 3, 3] a := by
  rw [diamondExa]

private def diamondReachRel (u v : Fin 4) : Prop :=
  u = 0 ∨ v = 3 ∨ u = v

private instance : DecidableRel diamondReachRel := by
  intro u v
  unfold diamondReachRel
  infer_instance

private theorem diamondExa_reaches_iff (u v : Fin 4) :
    (WeightedDigraph.ofCombinatorial diamondExa).Reaches u v ↔ diamondReachRel u v := by
  let G := WeightedDigraph.ofCombinatorial diamondExa
  refine reaches_iff_of_rel G diamondReachRel (fun v ↦ .inr (.inr rfl)) ?_ ?_ ?_ u v
  · intro a b c hab hbc; revert a b c hab hbc; decide
  · intro a b hab
    rw [WeightedDigraph.adjDigraph_adj] at hab
    simp only [G, WeightedDigraph.ofCombinatorial_graph, diamondExa_src, diamondExa_tgt] at hab
    revert a b hab; decide
  · have h01 : G.Reaches 0 1 := G.reaches_of_arc 0 (by simp [G]) (by simp [G])
    have h02 : G.Reaches 0 2 := G.reaches_of_arc 1 (by simp [G]) (by simp [G])
    have h13 : G.Reaches 1 3 := G.reaches_of_arc 2 (by simp [G]) (by simp [G])
    have h23 : G.Reaches 2 3 := G.reaches_of_arc 3 (by simp [G]) (by simp [G])
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [diamondReachRel] at hab
    · exact G.reaches_refl 0
    · exact h01
    · exact h02
    · exact G.reaches_trans h01 h13
    · exact G.reaches_refl 1
    · exact h13
    · exact G.reaches_refl 2
    · exact h23
    · exact G.reaches_refl 3

theorem diamondExa_unique_source_sink_dirComponent_not_isDConnected :
    (WeightedDigraph.ofCombinatorial diamondExa).IsSourceSCC ({0} : Set (Fin 4)) ∧
      (∃! F : Set (Fin 4), (WeightedDigraph.ofCombinatorial diamondExa).IsSourceSCC F) ∧
      (WeightedDigraph.ofCombinatorial diamondExa).IsSinkSCC ({3} : Set (Fin 4)) ∧
      (∃! S : Set (Fin 4), (WeightedDigraph.ofCombinatorial diamondExa).IsSinkSCC S) ∧
      (∃! U : Set (Fin 4), ∃ F S : Set (Fin 4),
        (WeightedDigraph.ofCombinatorial diamondExa).AreConnectedSourceSink F S ∧
          U = (WeightedDigraph.ofCombinatorial diamondExa).dirComponentVerts F S) ∧
      (WeightedDigraph.ofCombinatorial diamondExa).dirComponentVerts
        ({0} : Set (Fin 4)) ({3} : Set (Fin 4)) = Set.univ ∧
      ¬ (WeightedDigraph.ofCombinatorial diamondExa).IsDConnected := by
  let G := WeightedDigraph.ofCombinatorial diamondExa
  have hscc : ∀ C : G.SCC, ∃ v : Fin 4, C.carrier = {v} := fun C ↦ by
    obtain ⟨v, rfl⟩ := G.adjDigraph.toSCC_surjective C
    refine ⟨v, ?_⟩
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, diamondExa_reaches_iff, diamondExa_reaches_iff,
      Set.mem_singleton_iff]
    revert v w; decide
  have h0_scc : (G.adjDigraph.toSCC 0).carrier = ({0} : Set (Fin 4)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, diamondExa_reaches_iff, diamondExa_reaches_iff]
    revert w; decide
  have h3_scc : (G.adjDigraph.toSCC 3).carrier = ({3} : Set (Fin 4)) := by
    ext w
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff,
      ← WeightedDigraph.reaches_iff, diamondExa_reaches_iff, diamondExa_reaches_iff]
    revert w; decide
  have hF0 : G.IsSourceSCC ({0} : Set (Fin 4)) := by
    refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 0, h0_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  have huniqF : ∃! F : Set (Fin 4), G.IsSourceSCC F := by
    refine ⟨{0}, hF0, fun F hF ↦ ?_⟩
    obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSourceSCC_iff.mp hF
    obtain ⟨v, hv⟩ := hscc C
    rw [hv]
    fin_cases v
    · rfl
    · exfalso
      have h0 := hclosed 0 (by rw [hv]; simp [G])
      simp [G, hv] at h0
    · exfalso
      have h0 := hclosed 1 (by rw [hv]; simp [G])
      simp [G, hv] at h0
    · exfalso
      have h1 := hclosed 2 (by rw [hv]; simp [G])
      simp [G, hv] at h1
  have hS3 : G.IsSinkSCC ({3} : Set (Fin 4)) := by
    refine WeightedDigraph.isSinkSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC 3, h3_scc⟩, fun a ha ↦ ?_⟩
    fin_cases a <;> simp [G] at ha
  have huniqS : ∃! S : Set (Fin 4), G.IsSinkSCC S := by
    refine ⟨{3}, hS3, fun S hS ↦ ?_⟩
    obtain ⟨⟨C, rfl⟩, hclosed⟩ := WeightedDigraph.isSinkSCC_iff.mp hS
    obtain ⟨v, hv⟩ := hscc C
    rw [hv]
    fin_cases v
    · exfalso
      have h1 := hclosed 0 (by rw [hv]; simp [G])
      simp [G, hv] at h1
    · exfalso
      have h3 := hclosed 2 (by rw [hv]; simp [G])
      simp [G, hv] at h3
    · exfalso
      have h3 := hclosed 3 (by rw [hv]; simp [G])
      simp [G, hv] at h3
    · rfl
  have huniqU := (G.unique_dirComponentVerts_iff).mpr ⟨huniqF, huniqS⟩
  have hP013 : G.adjDigraph.IsDirectedPathFromTo [0, 1, 3] 0 3 := by
    rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(G.adjDigraph_adj 0 1).mpr ⟨0, by simp [G], by simp [G]⟩,
      (G.adjDigraph_adj 1 3).mpr ⟨2, by simp [G], by simp [G]⟩⟩
  have hP023 : G.adjDigraph.IsDirectedPathFromTo [0, 2, 3] 0 3 := by
    rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(G.adjDigraph_adj 0 2).mpr ⟨1, by simp [G], by simp [G]⟩,
      (G.adjDigraph_adj 2 3).mpr ⟨3, by simp [G], by simp [G]⟩⟩
  have huniv : G.dirComponentVerts ({0} : Set (Fin 4)) ({3} : Set (Fin 4)) = Set.univ := by
    ext v
    simp only [WeightedDigraph.mem_dirComponentVerts, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    fin_cases v
    · exact ⟨0, rfl, 3, rfl, [0, 1, 3], hP013, by simp⟩
    · exact ⟨0, rfl, 3, rfl, [0, 1, 3], hP013, by simp⟩
    · exact ⟨0, rfl, 3, rfl, [0, 2, 3], hP023, by simp⟩
    · exact ⟨0, rfl, 3, rfl, [0, 1, 3], hP013, by simp⟩
  have hnot : ¬ G.IsDConnected := by
    rw [WeightedDigraph.isDConnected_iff_forall_reaches]
    intro h
    rcases h 1 2 with h12 | h21
    · rw [diamondExa_reaches_iff] at h12; revert h12; decide
    · rw [diamondExa_reaches_iff] at h21; revert h21; decide
  exact ⟨hF0, huniqF, hS3, huniqS, huniqU, huniv, hnot⟩

end ExaDiamond

end Papers.arxiv_2305_16773
