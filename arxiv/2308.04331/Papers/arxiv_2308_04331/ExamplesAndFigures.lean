module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Preserving Sparsity and Privacy in
   Straggler-Resilient Distributed Matrix Computations", arXiv:2308.04331 (v1),
   https://arxiv.org/abs/2308.04331. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2308_04331.PrivacyLeakage
public import Papers.arxiv_2308_04331.SparseScheme
public import Papers.arxiv_2308_04331.WeightBound

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

/-!
# Examples, Figures, and Numerical Experiment Parameters

Formalization under standard Lean axioms of the concrete distributed matrix-vector multiplication
examples, bipartite Hall matching illustration, and numerical experiment parameter evaluations in
Das, Ramamoorthy, Love, and Brinton (`arXiv:2308.04331v1`).

## Main declarations

* `Papers.«arxiv-2308.04331».example1_optWeight`, `Papers.«arxiv-2308.04331».fig1Support`,
  `Papers.«arxiv-2308.04331».example1Alg1MatrixQ`, `Papers.«arxiv-2308.04331».example1Alg1Matrix`,
  `Papers.«arxiv-2308.04331».example1Fig1MatrixQ`, `Papers.«arxiv-2308.04331».example1Fig1Matrix`,
  `Papers.«arxiv-2308.04331».example1Alg1Matrix_weight`,
  `Papers.«arxiv-2308.04331».example1Alg1Matrix_resilient`,
  `Papers.«arxiv-2308.04331».example1Fig1Matrix_weight`,
  `Papers.«arxiv-2308.04331».example1Fig1Matrix_resilient`,
  `Papers.«arxiv-2308.04331».example2_union_card`: optimal weight $\hat{\omega}_A = 2$,
  support allocations, explicit nonsingular $6 \times 4$ real encoding matrices resilient to $s = 2$
  stragglers, and subset coverage verification for $n = 6, k_A = 4$.
* `Papers.«arxiv-2308.04331».fig2BipartiteGraph`,
  `Papers.«arxiv-2308.04331».fig2BipartiteGraph_isBipartiteWith`,
  `Papers.«arxiv-2308.04331».fig2BipartiteGraph_left_degree`,
  `Papers.«arxiv-2308.04331».fig2BipartiteGraph_hall`,
  `Papers.«arxiv-2308.04331».fig2PerfectMatching`,
  `Papers.«arxiv-2308.04331».fig2PerfectMatching_isPerfectMatching`: $3$-regular bipartite graph
  on $5 + 5$ vertices, Hall's condition across all subsets, and an explicit perfect matching.
* `Papers.«arxiv-2308.04331».example3_optWeight`, `Papers.«arxiv-2308.04331».fig3Support`,
  `Papers.«arxiv-2308.04331».alg1Support_eq_fig3Support`,
  `Papers.«arxiv-2308.04331».example3_exists_resilient`,
  `Papers.«arxiv-2308.04331».example4_weight_comparison`: support equality, existence of a
  $3$-straggler-resilient weight-$3$ encoding matrix, and $25\%$ weight reduction over
  $\min(s + 1, k_A) = 4$ for $n = 12, k_A = 9, s = 3$.
* `Papers.«arxiv-2308.04331».numExp_system1_params`,
  `Papers.«arxiv-2308.04331».numExp_system2_params`,
  `Papers.«arxiv-2308.04331».numExp_system2_nonzero_counts`,
  `Papers.«arxiv-2308.04331».privacyPlot_tradeoff_system1`,
  `Papers.«arxiv-2308.04331».privacyPlot_tradeoff_system2`: coding weights, LCM block counts,
  nonzero entry counts at $99\%$ sparsity, and strict monotonicity and vanishing of approximate
  privacy leakage for the two experimental systems ($n = 30, s = 5$ and $n = 36, s = 8$).

## Source correspondence

* `arXiv:2308.04331v1` (`Submission.tex`, `matrixvector_n_6_new.tex`, `bipartite_2.tex`,
  `matrixvector_opt_n_12.tex`, `num_exp_double.tex`, `privacy.tex`):
  * Section III, Example 1 (`\label{ex:toy_matvec}`) & Figure 1 (`\label{matvec6_new}`):
    `example1_optWeight`, `fig1Support`, `example1Alg1MatrixQ`, `example1Alg1Matrix`,
    `example1Fig1MatrixQ`, `example1Fig1Matrix`, `example1Alg1Matrix_weight`,
    `example1Alg1Matrix_resilient`, `example1Fig1Matrix_weight`, `example1Fig1Matrix_resilient`.
  * Section IV-A, Example 2 (`Submission.tex` line 350): `example2_union_card`.
  * Section IV-A, Figure 2 (`bipartite_2.tex`, `\label{fig:hall_bipartite}`):
    `fig2BipartiteGraph`, `fig2BipartiteGraph_isBipartiteWith`, `fig2BipartiteGraph_left_degree`,
    `fig2BipartiteGraph_hall`, `fig2PerfectMatching`, `fig2PerfectMatching_isPerfectMatching`.
  * Section IV-A, Example 3 (`\label{ex:12_3}`), Figure 3 (`matrixvector_opt_n_12.tex`,
    `\label{matvec12_opt}`), & Example 4 (`Submission.tex` line 389):
    `example3_optWeight`, `fig3Support`, `alg1Support_eq_fig3Support`,
    `example3_exists_resilient`, `example4_weight_comparison`.
  * Section V (`num_exp_double.tex`, `\label{sec:numexp}`) & Figure 4 (`privacy.tex`,
    `\label{privacy_plot}`):
    `numExp_system1_params`, `numExp_system2_params`, `numExp_system2_nonzero_counts`,
    `privacyPlot_tradeoff_system1`, `privacyPlot_tradeoff_system2`.

-/

@[expose] public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2308_04331

section Helpers

private def detFinInt : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A =>
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) * A 0 j * detFinInt (A.submatrix Fin.succ j.succAbove)

private lemma det_eq_detFinInt : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), A.det = detFinInt A
  | 0, A => by simp [detFinInt]
  | n + 1, A => by
    rw [Matrix.det_succ_row_zero, detFinInt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [det_eq_detFinInt]

private lemma hasHomogeneousWeight_intCast {n k_A ω : ℕ}
    (M : Matrix (Fin n) (Fin k_A) ℤ)
    (h : ∀ w : Fin n, #(Finset.univ.filter (fun q : Fin k_A ↦ M w q ≠ 0)) = ω) :
    HasHomogeneousWeight (M.map (Int.castRingHom ℝ)) ω := by
  intro w
  have hsupp : workerSupport (M.map (Int.castRingHom ℝ)) w =
      Finset.univ.filter (fun q : Fin k_A ↦ M w q ≠ 0) := by
    ext q
    simp [mem_workerSupport_iff]
  rw [hsupp, h w]

private lemma workerSupport_intCast_eq {n k_A : ℕ}
    (M : Matrix (Fin n) (Fin k_A) ℤ) (supp : Fin n → Finset (Fin k_A))
    (h : ∀ w : Fin n, Finset.univ.filter (fun q : Fin k_A ↦ M w q ≠ 0) = supp w)
    (w : Fin n) :
    workerSupport (M.map (Int.castRingHom ℝ)) w = supp w := by
  have hsupp : workerSupport (M.map (Int.castRingHom ℝ)) w =
      Finset.univ.filter (fun q : Fin k_A ↦ M w q ≠ 0) := by
    ext q
    simp [mem_workerSupport_iff]
  rw [hsupp, h w]

private lemma isStragglerResilient_of_intFourTuple_det
    {t c : ℕ} (M : Matrix (Fin 6) (Fin 4) ℤ)
    (hdet : ∀ a b c d : Fin 6, a < b → b < c → c < d →
      detFinInt (M.submatrix (fun r : Fin 4 ↦
        match r with | 0 => a | 1 => b | 2 => c | 3 => d) id) ≠ 0) :
    IsStragglerResilient ℝ t c 4 6 (M.map (Int.castRingHom ℝ)) 2 := by
  let C : Matrix (Fin 6) (Fin 4) ℝ := M.map (Int.castRingHom ℝ)
  refine isStragglerResilient_of_submatrix_inv (by decide : 4 ≤ 6) C fun I hI ↦ ?_
  let emb : Fin 4 ↪o Fin 6 := I.orderEmbOfFin hI
  have hab : emb 0 < emb 1 := emb.strictMono (by decide)
  have hbc : emb 1 < emb 2 := emb.strictMono (by decide)
  have hcd : emb 2 < emb 3 := emb.strictMono (by decide)
  have hemb : (emb : Fin 4 → Fin 6) =
      fun r : Fin 4 ↦ match r with | 0 => emb 0 | 1 => emb 1 | 2 => emb 2 | 3 => emb 3 := by
    ext r
    rcases r with ⟨r, hr⟩
    rcases r with _ | _ | _ | _ | r
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  have hdetZ : (M.submatrix emb id).det ≠ 0 := by
    rw [det_eq_detFinInt, hemb]
    exact hdet (emb 0) (emb 1) (emb 2) (emb 3) hab hbc hcd
  let N : Matrix (Fin 4) (Fin 4) ℝ := C.submatrix emb id
  have hmap : ((Int.castRingHom ℝ) (M.submatrix emb id).det) = N.det := by
    rw [RingHom.map_det]
    rfl
  have hdetR : N.det ≠ 0 := by
    rw [← hmap]
    simpa using hdetZ
  have hunit : IsUnit N.det := Ne.isUnit hdetR
  let e : Fin 4 ≃ I := (I.orderIsoOfFin hI).toEquiv
  let D : Matrix (Fin 4) I ℝ := Matrix.of fun q w ↦ N⁻¹ q (e.symm w)
  refine ⟨D, ?_⟩
  ext q q'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hsum : (∑ w : I, D q w * C w.1 q') = (N⁻¹ * N) q q' := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv e (fun r ↦ N⁻¹ q r * N r q')
      (fun w ↦ D q w * C w.1 q') fun r ↦ ?_).symm
    dsimp only [D, N]
    rw [Matrix.of_apply, e.symm_apply_apply]
    rfl
  rw [hsum, Matrix.nonsing_inv_mul N hunit]

private lemma card_neighborFinset_eq_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.neighborFinset v) = #(Finset.univ.filter fun w ↦ G.Adj v w) := by
  classical
  congr 1
  ext w
  simp

end Helpers

/-! ### Six-worker distributed matrix-vector system -/

section SixWorkerSystem

/-- Optimal coding weight $\hat{\omega}_A = 2$ for $k_A = 4$ block-columns and $s = 2$
stragglers. -/
theorem example1_optWeight : optWeight 4 2 = 2 := by
  rw [optWeight_eq_div (by decide)]

/-- Worker block-column support assignment on six workers and four block-columns. -/
def fig1Support (w : Fin 6) : Finset (Fin 4) :=
  match w with
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {3, 0}
  | 4 => {0, 2}
  | 5 => {1, 3}

/-- Defining equation for `fig1Support`. -/
theorem fig1Support_def (w : Fin 6) :
    fig1Support w =
      match w with
      | 0 => {0, 1}
      | 1 => {1, 2}
      | 2 => {2, 3}
      | 3 => {3, 0}
      | 4 => {0, 2}
      | 5 => {1, 3} := rfl

/-- Every worker in `fig1Support` combines exactly two block-columns. -/
@[simp, grind =]
theorem card_fig1Support (w : Fin 6) : #(fig1Support w) = 2 := by
  revert w
  decide

/-- Every subset of at most four workers under `fig1Support` covers at least as many
block-columns. -/
theorem fig1Support_hall_condition (U : Finset (Fin 6)) (hU : #U ≤ 4) :
    #U ≤ #(U.biUnion fig1Support) := by
  revert U
  decide

/-- Integer $6 \times 4$ matrix realizing the cyclic-and-block support assignment for
$k_A = 4, s = 2$. -/
def example1Alg1MatrixZ : Matrix (Fin 6) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 3 => 3
    | 4, 0 => 1
    | 4, 1 => 2
    | 5, 2 => 1
    | 5, 3 => 2
    | _, _ => 0

/-- Defining equation for `example1Alg1MatrixZ`. -/
theorem example1Alg1MatrixZ_def :
    example1Alg1MatrixZ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => 1
        | 1, 1 => 1
        | 1, 2 => 1
        | 2, 2 => 1
        | 2, 3 => 1
        | 3, 0 => 1
        | 3, 3 => 3
        | 4, 0 => 1
        | 4, 1 => 2
        | 5, 2 => 1
        | 5, 3 => 2
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `example1Alg1MatrixZ`. -/
@[simp, grind =]
theorem example1Alg1MatrixZ_apply (i : Fin 6) (j : Fin 4) :
    example1Alg1MatrixZ i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 2 => 1
      | 2, 3 => 1
      | 3, 0 => 1
      | 3, 3 => 3
      | 4, 0 => 1
      | 4, 1 => 2
      | 5, 2 => 1
      | 5, 3 => 2
      | _, _ => 0 := rfl

/-- Concrete $6 \times 4$ rational encoding matrix realizing the cyclic-and-block support
assignment for $k_A = 4, s = 2$. -/
def example1Alg1MatrixQ : Matrix (Fin 6) (Fin 4) ℚ :=
  example1Alg1MatrixZ.map (Int.castRingHom ℚ)

/-- Defining equation for `example1Alg1MatrixQ`. -/
theorem example1Alg1MatrixQ_def :
    example1Alg1MatrixQ = example1Alg1MatrixZ.map (Int.castRingHom ℚ) := rfl

/-- Entrywise evaluation of `example1Alg1MatrixQ`. -/
@[simp, grind =]
theorem example1Alg1MatrixQ_apply (i : Fin 6) (j : Fin 4) :
    example1Alg1MatrixQ i j = (example1Alg1MatrixZ i j : ℚ) := rfl

/-- Real $6 \times 4$ encoding matrix cast from `example1Alg1MatrixQ`. -/
noncomputable def example1Alg1Matrix : Matrix (Fin 6) (Fin 4) ℝ :=
  example1Alg1MatrixQ.map (Rat.castHom ℝ)

/-- Defining equation for `example1Alg1Matrix`. -/
theorem example1Alg1Matrix_def :
    example1Alg1Matrix = example1Alg1MatrixQ.map (Rat.castHom ℝ) := rfl

/-- Entrywise evaluation of `example1Alg1Matrix`. -/
@[simp, grind =]
theorem example1Alg1Matrix_apply (i : Fin 6) (j : Fin 4) :
    example1Alg1Matrix i j = (example1Alg1MatrixQ i j : ℝ) := rfl

/-- Integer $6 \times 4$ matrix realizing the support assignment `fig1Support`. -/
def example1Fig1MatrixZ : Matrix (Fin 6) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 3 => 2
    | 4, 0 => 1
    | 4, 2 => 2
    | 5, 1 => 1
    | 5, 3 => 3
    | _, _ => 0

/-- Defining equation for `example1Fig1MatrixZ`. -/
theorem example1Fig1MatrixZ_def :
    example1Fig1MatrixZ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => 1
        | 1, 1 => 1
        | 1, 2 => 1
        | 2, 2 => 1
        | 2, 3 => 1
        | 3, 0 => 1
        | 3, 3 => 2
        | 4, 0 => 1
        | 4, 2 => 2
        | 5, 1 => 1
        | 5, 3 => 3
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `example1Fig1MatrixZ`. -/
@[simp, grind =]
theorem example1Fig1MatrixZ_apply (i : Fin 6) (j : Fin 4) :
    example1Fig1MatrixZ i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 2 => 1
      | 2, 3 => 1
      | 3, 0 => 1
      | 3, 3 => 2
      | 4, 0 => 1
      | 4, 2 => 2
      | 5, 1 => 1
      | 5, 3 => 3
      | _, _ => 0 := rfl

/-- Concrete $6 \times 4$ rational encoding matrix realizing the support assignment
`fig1Support`. -/
def example1Fig1MatrixQ : Matrix (Fin 6) (Fin 4) ℚ :=
  example1Fig1MatrixZ.map (Int.castRingHom ℚ)

/-- Defining equation for `example1Fig1MatrixQ`. -/
theorem example1Fig1MatrixQ_def :
    example1Fig1MatrixQ = example1Fig1MatrixZ.map (Int.castRingHom ℚ) := rfl

/-- Entrywise evaluation of `example1Fig1MatrixQ`. -/
@[simp, grind =]
theorem example1Fig1MatrixQ_apply (i : Fin 6) (j : Fin 4) :
    example1Fig1MatrixQ i j = (example1Fig1MatrixZ i j : ℚ) := rfl

/-- Real $6 \times 4$ encoding matrix cast from `example1Fig1MatrixQ`. -/
noncomputable def example1Fig1Matrix : Matrix (Fin 6) (Fin 4) ℝ :=
  example1Fig1MatrixQ.map (Rat.castHom ℝ)

/-- Defining equation for `example1Fig1Matrix`. -/
theorem example1Fig1Matrix_def :
    example1Fig1Matrix = example1Fig1MatrixQ.map (Rat.castHom ℝ) := rfl

/-- Entrywise evaluation of `example1Fig1Matrix`. -/
@[simp, grind =]
theorem example1Fig1Matrix_apply (i : Fin 6) (j : Fin 4) :
    example1Fig1Matrix i j = (example1Fig1MatrixQ i j : ℝ) := rfl

private lemma example1Alg1Matrix_eq_intCast :
    example1Alg1Matrix = example1Alg1MatrixZ.map (Int.castRingHom ℝ) := by
  ext i j
  simp

private lemma example1Fig1Matrix_eq_intCast :
    example1Fig1Matrix = example1Fig1MatrixZ.map (Int.castRingHom ℝ) := by
  ext i j
  simp

private lemma alg1Support_four_two_eq (w : Fin 6) :
    alg1Support 4 2 w =
      match w with
      | 0 => {0, 1}
      | 1 => {1, 2}
      | 2 => {2, 3}
      | 3 => {3, 0}
      | 4 => {0, 1}
      | 5 => {2, 3} := by
  ext q
  rw [mem_alg1Support_iff (by decide), optWeight_eq_div (by decide)]
  revert w q
  decide

/-- The nonzero support of `example1Alg1Matrix` matches `alg1Support 4 2` at every worker. -/
theorem workerSupport_example1Alg1Matrix (w : Fin 6) :
    workerSupport example1Alg1Matrix w = alg1Support 4 2 w := by
  rw [example1Alg1Matrix_eq_intCast]
  refine workerSupport_intCast_eq example1Alg1MatrixZ (alg1Support 4 2) ?_ w
  intro u
  rw [alg1Support_four_two_eq]
  revert u
  decide

/-- The nonzero support of `example1Fig1Matrix` matches `fig1Support` at every worker. -/
theorem workerSupport_example1Fig1Matrix (w : Fin 6) :
    workerSupport example1Fig1Matrix w = fig1Support w := by
  rw [example1Fig1Matrix_eq_intCast]
  exact workerSupport_intCast_eq example1Fig1MatrixZ fig1Support (by decide) w

/-- Every worker row of `example1Alg1Matrix` has exact nonzero weight $2$. -/
theorem example1Alg1Matrix_weight : HasHomogeneousWeight example1Alg1Matrix 2 := by
  rw [example1Alg1Matrix_eq_intCast]
  exact hasHomogeneousWeight_intCast example1Alg1MatrixZ (by decide)

/-- The concrete encoding matrix `example1Alg1Matrix` is resilient to any $s = 2$ stragglers
out of $n = 6$ workers. -/
theorem example1Alg1Matrix_resilient {t c : ℕ} :
    IsStragglerResilient ℝ t c 4 6 example1Alg1Matrix 2 := by
  rw [example1Alg1Matrix_eq_intCast]
  refine isStragglerResilient_of_intFourTuple_det example1Alg1MatrixZ ?_
  decide

/-- Every worker row of `example1Fig1Matrix` has exact nonzero weight $2$. -/
theorem example1Fig1Matrix_weight : HasHomogeneousWeight example1Fig1Matrix 2 := by
  rw [example1Fig1Matrix_eq_intCast]
  exact hasHomogeneousWeight_intCast example1Fig1MatrixZ (by decide)

/-- The concrete encoding matrix `example1Fig1Matrix` is resilient to any $s = 2$ stragglers
out of $n = 6$ workers. -/
theorem example1Fig1Matrix_resilient {t c : ℕ} :
    IsStragglerResilient ℝ t c 4 6 example1Fig1Matrix 2 := by
  rw [example1Fig1Matrix_eq_intCast]
  refine isStragglerResilient_of_intFourTuple_det example1Fig1MatrixZ ?_
  decide

/-- Verification of Hall's neighborhood cardinality bound for the three-worker subset
$U = \{0, 1, 4\}$ under `alg1Support 4 2`. -/
theorem example2_union_card :
    let U : Finset (Fin 6) := {0, 1, 4}
    #U = 3 ∧
      U.biUnion (alg1Support 4 2) = {0, 1, 2} ∧
      #U ≤ #(U.biUnion (alg1Support 4 2)) := by
  dsimp only
  rw [funext alg1Support_four_two_eq]
  decide

end SixWorkerSystem

/-! ### Bipartite graph and perfect matching illustration -/

section BipartiteMatchingExample

/-- Boolean adjacency indicator between left equation vertices and right unknown vertices. -/
def fig2AdjBool (i j : Fin 5) : Bool :=
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 1 | 1, 3 => true
  | 2, 0 | 2, 3 | 2, 4 => true
  | 3, 1 | 3, 2 | 3, 4 => true
  | 4, 2 | 4, 3 | 4, 4 => true
  | _, _ => false

/-- Defining equation for `fig2AdjBool`. -/
theorem fig2AdjBool_def (i j : Fin 5) :
    fig2AdjBool i j =
      match i, j with
      | 0, 0 | 0, 1 | 0, 2 => true
      | 1, 0 | 1, 1 | 1, 3 => true
      | 2, 0 | 2, 3 | 2, 4 => true
      | 3, 1 | 3, 2 | 3, 4 => true
      | 4, 2 | 4, 3 | 4, 4 => true
      | _, _ => false := rfl

/-- Bipartite graph on $5 + 5$ vertices connecting equation vertices `Sum.inl i` to
participating unknown vertices `Sum.inr j` with left neighborhood size $3$. -/
def fig2BipartiteGraph : SimpleGraph (Fin 5 ⊕ Fin 5) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => fig2AdjBool i j = true
    | Sum.inr j, Sum.inl i => fig2AdjBool i j = true
    | _, _ => False
  symm := ⟨by
    rintro (i | j) (i' | j') h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | j) h
    · exact h
    · exact h⟩

/-- Decidable adjacency instance for `fig2BipartiteGraph`. -/
instance : DecidableRel fig2BipartiteGraph.Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (fig2AdjBool i j = true))
  | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable (fig2AdjBool i j = true))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Defining equation for adjacency in `fig2BipartiteGraph`. -/
theorem fig2BipartiteGraph_adj_def (u v : Fin 5 ⊕ Fin 5) :
    fig2BipartiteGraph.Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inr j => fig2AdjBool i j = true
      | Sum.inr j, Sum.inl i => fig2AdjBool i j = true
      | _, _ => False := Iff.rfl

/-- Left-to-right adjacency simplification in `fig2BipartiteGraph`. -/
@[simp, grind =]
theorem fig2BipartiteGraph_adj_inl_inr (i j : Fin 5) :
    fig2BipartiteGraph.Adj (Sum.inl i) (Sum.inr j) ↔ fig2AdjBool i j = true :=
  Iff.rfl

/-- Right-to-left adjacency simplification in `fig2BipartiteGraph`. -/
@[simp, grind =]
theorem fig2BipartiteGraph_adj_inr_inl (j i : Fin 5) :
    fig2BipartiteGraph.Adj (Sum.inr j) (Sum.inl i) ↔ fig2AdjBool i j = true :=
  Iff.rfl

/-- Same-side vertices on the left are not adjacent in `fig2BipartiteGraph`. -/
@[simp, grind =]
theorem fig2BipartiteGraph_adj_inl_inl (i i' : Fin 5) :
    fig2BipartiteGraph.Adj (Sum.inl i) (Sum.inl i') ↔ False :=
  Iff.rfl

/-- Same-side vertices on the right are not adjacent in `fig2BipartiteGraph`. -/
@[simp, grind =]
theorem fig2BipartiteGraph_adj_inr_inr (j j' : Fin 5) :
    fig2BipartiteGraph.Adj (Sum.inr j) (Sum.inr j') ↔ False :=
  Iff.rfl

/-- `fig2BipartiteGraph` is bipartite with respect to the canonical left and right parts
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem fig2BipartiteGraph_isBipartiteWith :
    fig2BipartiteGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h)
  mem_of_adj u v hadj := by
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim hadj
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim hadj

/-- Every equation vertex on the left of `fig2BipartiteGraph` has degree $3$. -/
theorem fig2BipartiteGraph_left_degree :
    ∀ i : Fin 5, fig2BipartiteGraph.degree (Sum.inl i) = 3 := by
  intro i
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    card_neighborFinset_eq_filter fig2BipartiteGraph (Sum.inl i)]
  revert i
  decide

/-- Every unknown vertex on the right of `fig2BipartiteGraph` has degree $3$. -/
theorem fig2BipartiteGraph_right_degree :
    ∀ j : Fin 5, fig2BipartiteGraph.degree (Sum.inr j) = 3 := by
  intro j
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    card_neighborFinset_eq_filter fig2BipartiteGraph (Sum.inr j)]
  revert j
  decide

/-- Hall's marriage condition holds for every subset `S` of left vertices in
`fig2BipartiteGraph`. -/
theorem fig2BipartiteGraph_hall :
    ∀ S : Finset (Fin 5),
      #S ≤ #(S.biUnion fun i ↦
        (Finset.univ.filter fun j : Fin 5 ↦ fig2BipartiteGraph.Adj (Sum.inl i) (Sum.inr j))) := by
  decide

/-- Matching bijection on `Fin 5` pairing `(0, 1, 2, 3, 4)` with `(0, 1, 3, 2, 4)`. -/
def fig2MatchTarget (i : Fin 5) : Fin 5 :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4

/-- Defining equation for `fig2MatchTarget`. -/
theorem fig2MatchTarget_def (i : Fin 5) :
    fig2MatchTarget i =
      match i with
      | 0 => 0
      | 1 => 1
      | 2 => 3
      | 3 => 2
      | 4 => 4 := rfl

/-- Spanning subgraph of `fig2BipartiteGraph` pairing equation vertices `(0, 1, 2, 3, 4)` with
unknown vertices `(0, 1, 3, 2, 4)` respectively. -/
def fig2PerfectMatching : fig2BipartiteGraph.Subgraph where
  verts := Set.univ
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => fig2MatchTarget i = j
    | Sum.inr j, Sum.inl i => fig2MatchTarget i = j
    | _, _ => False
  adj_sub {u v} h := by
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim h
    · have hadj : ∀ a b : Fin 5, fig2MatchTarget a = b → fig2AdjBool a b = true := by decide
      exact hadj i j' h
    · have hadj : ∀ a b : Fin 5, fig2MatchTarget a = b → fig2AdjBool a b = true := by decide
      exact hadj i' j h
    · exact False.elim h
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro (i | j) (i' | j') h
    · exact h
    · exact h
    · exact h
    · exact h⟩

/-- The vertex set of `fig2PerfectMatching` is all of `Fin 5 ⊕ Fin 5`. -/
@[simp, grind =]
theorem fig2PerfectMatching_verts : fig2PerfectMatching.verts = Set.univ := rfl

/-- Adjacency characterization for `fig2PerfectMatching`. -/
@[simp, grind =]
theorem fig2PerfectMatching_adj (u v : Fin 5 ⊕ Fin 5) :
    fig2PerfectMatching.Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inr j => fig2MatchTarget i = j
      | Sum.inr j, Sum.inl i => fig2MatchTarget i = j
      | _, _ => False := Iff.rfl

/-- `fig2PerfectMatching` is a perfect matching of `fig2BipartiteGraph`. -/
theorem fig2PerfectMatching_isPerfectMatching : fig2PerfectMatching.IsPerfectMatching := by
  refine ⟨fun v hv ↦ ?_, fun _ ↦ Set.mem_univ _⟩
  clear hv
  rcases v with i | j
  · refine ⟨Sum.inr (fig2MatchTarget i), rfl, ?_⟩
    rintro (i' | j') h
    · exact False.elim h
    · exact congrArg Sum.inr (Eq.symm h)
  · refine ⟨Sum.inl (fig2MatchTarget j), ?_, ?_⟩
    · have hinvol : ∀ a : Fin 5, fig2MatchTarget (fig2MatchTarget a) = a := by decide
      exact hinvol j
    · rintro (i' | j') h
      · have huniq : ∀ a b : Fin 5, fig2MatchTarget b = a → b = fig2MatchTarget a := by decide
        exact congrArg Sum.inl (huniq j i' h)
      · exact False.elim h

end BipartiteMatchingExample

/-! ### Twelve-worker distributed matrix-vector system -/

section TwelveWorkerSystem

/-- Optimal coding weight $\hat{\omega}_A = 3$ for $k_A = 9$ block-columns and $s = 3$
stragglers. -/
theorem example3_optWeight : optWeight 9 3 = 3 := by
  rw [optWeight_eq_div (by decide)]

/-- Worker block-column support assignment on twelve workers and nine block-columns. -/
def fig3Support (w : Fin 12) : Finset (Fin 9) :=
  match w with
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {2, 3, 4}
  | 3 => {3, 4, 5}
  | 4 => {4, 5, 6}
  | 5 => {5, 6, 7}
  | 6 => {6, 7, 8}
  | 7 => {7, 8, 0}
  | 8 => {8, 0, 1}
  | 9 => {0, 1, 2}
  | 10 => {3, 4, 5}
  | 11 => {6, 7, 8}

/-- Defining equation for `fig3Support`. -/
theorem fig3Support_def (w : Fin 12) :
    fig3Support w =
      match w with
      | 0 => {0, 1, 2}
      | 1 => {1, 2, 3}
      | 2 => {2, 3, 4}
      | 3 => {3, 4, 5}
      | 4 => {4, 5, 6}
      | 5 => {5, 6, 7}
      | 6 => {6, 7, 8}
      | 7 => {7, 8, 0}
      | 8 => {8, 0, 1}
      | 9 => {0, 1, 2}
      | 10 => {3, 4, 5}
      | 11 => {6, 7, 8} := rfl

/-- Every worker in `fig3Support` combines exactly three block-columns. -/
@[simp, grind =]
theorem card_fig3Support (w : Fin 12) : #(fig3Support w) = 3 := by
  revert w
  decide

/-- The cyclic-and-block assignment `alg1Support 9 3` coincides with `fig3Support` on all
twelve workers. -/
theorem alg1Support_eq_fig3Support : ∀ w : Fin 12, alg1Support 9 3 w = fig3Support w := by
  intro w
  ext q
  rw [mem_alg1Support_iff (by decide), optWeight_eq_div (by decide)]
  revert w q
  decide

/-- There exists a $12 \times 9$ real encoding matrix realizing `fig3Support` with homogeneous
weight $3$ that is resilient to any $s = 3$ stragglers. -/
theorem example3_exists_resilient {t c : ℕ} :
    ∃ C : Matrix (Fin 12) (Fin 9) ℝ,
      (∀ w, workerSupport C w = fig3Support w) ∧
      HasHomogeneousWeight C 3 ∧
      IsStragglerResilient ℝ t c 9 12 C 3 := by
  obtain ⟨C, hsupp, hwt, hres⟩ :=
    exists_alg1_isStragglerResilient (F := ℝ) t c (by decide : 1 ≤ 9) 3
  refine ⟨C, fun w ↦ (hsupp w).trans (alg1Support_eq_fig3Support w), ?_, hres⟩
  simpa [example3_optWeight] using hwt

/-- Weight comparison for $n = 12, k_A = 9, s = 3$: optimal weight $3$ strictly improves upon
$\min(s + 1, k_A) = 4$, achieving a $25\%$ reduction. -/
theorem example4_weight_comparison :
    optWeight 9 3 = 3 ∧
      min (3 + 1) 9 = 4 ∧
      optWeight 9 3 < min (3 + 1) 9 ∧
      ((4 - 3 : ℚ) / 4 = 1 / 4) := by
  rw [example3_optWeight]
  refine ⟨rfl, by decide, by decide, by norm_num⟩

end TwelveWorkerSystem

/-! ### Numerical experiment parameters and privacy trade-off -/

section NumericalExperiments

/-- System parameter identities for $n = 30, s = 5, k_A = 25$ on $r = 31500$ columns:
optimal weight $\hat{\omega}_A = 5 < \min(s + 1, k_A)$, LCM block count $150$, and
block-column width $1260$. -/
theorem numExp_system1_params :
    optWeight 25 5 = 5 ∧
      optWeight 25 5 < min (5 + 1) 25 ∧
      Nat.lcm 30 25 = 150 ∧
      31500 = 25 * 1260 := by
  rw [optWeight_eq_div (by decide)]
  decide

/-- System parameter identities for $n = 36, s = 8, k_A = 28$ on $r = 31500$ columns:
optimal weight $\hat{\omega}_A = 7 < \min(s + 1, k_A)$, LCM block count $252$, and
block-column width $1125$. -/
theorem numExp_system2_params :
    optWeight 28 8 = 7 ∧
      optWeight 28 8 < min (8 + 1) 28 ∧
      Nat.lcm 36 28 = 252 ∧
      31500 = 28 * 1125 := by
  rw [optWeight_eq_div (by decide)]
  decide

/-- Approximate nonzero entry counts transmitted per worker at $99\%$ matrix sparsity
($\eta = 1/100$) on a $40000 \times 31500$ matrix with $k_A = 28$ for dense ($28$),
$(s + 1)$-sparse ($9$), and optimal-weight ($7$) encodings. -/
theorem numExp_system2_nonzero_counts :
    (1 / 100 : ℚ) * 28 * (40000 * 31500 / 28) = 12600000 ∧
      (1 / 100 : ℚ) * 9 * (40000 * 31500 / 28) = 4050000 ∧
      (1 / 100 : ℚ) * 7 * (40000 * 31500 / 28) = 3150000 := by
  norm_num

/-- Approximate mutual information leakage for the $n = 30, s = 5, k_A = 25, \omega_A = 5$
system at $99\%$ sparsity on a $40000 \times 31500$ matrix over an alphabet of size $q \ge 2$
is strictly decreasing in the mask density $\mu_S$ and vanishes at $\mu_S = 1$. -/
theorem privacyPlot_tradeoff_system1 {q : ℕ} (hq : 2 ≤ q) :
    StrictAnti (fun μ_S : ℝ ↦ approxLeakage 5 (1 / 100) μ_S 31500 40000 25 q) ∧
      approxLeakage 5 (1 / 100) 1 31500 40000 25 q = 0 :=
  ⟨approxLeakage_strictAnti (by decide) (by norm_num) (by decide) (by decide) (by decide) hq,
    approxLeakage_at_one 5 (1 / 100) 31500 40000 25 q⟩

/-- Approximate mutual information leakage for the $n = 36, s = 8, k_A = 28, \omega_A = 7$
system at $99\%$ sparsity on a $40000 \times 31500$ matrix over an alphabet of size $q \ge 2$
is strictly decreasing in the mask density $\mu_S$ and vanishes at $\mu_S = 1$. -/
theorem privacyPlot_tradeoff_system2 {q : ℕ} (hq : 2 ≤ q) :
    StrictAnti (fun μ_S : ℝ ↦ approxLeakage 7 (1 / 100) μ_S 31500 40000 28 q) ∧
      approxLeakage 7 (1 / 100) 1 31500 40000 28 q = 0 :=
  ⟨approxLeakage_strictAnti (by decide) (by norm_num) (by decide) (by decide) (by decide) hq,
    approxLeakage_at_one 7 (1 / 100) 31500 40000 28 q⟩

end NumericalExperiments

end Papers.arxiv_2308_04331

end
