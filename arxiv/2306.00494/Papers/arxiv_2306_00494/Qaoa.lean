module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moises Ponce, Rebekah Herrman, Phillip C.
   Lotshaw, Sarah Powers, George Siopsis, Travis Humble, James Ostrowski, "Graph decomposition
   techniques for solving combinatorial optimization problems with variational quantum
   algorithms", arXiv:2306.00494 (v1), https://arxiv.org/abs/2306.00494v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.IsingQaoaExpectation
public import Papers.arxiv_2306_00494.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# QAOA MaxCut Hamiltonian, Approximation Ratio, Uniform Sampling, and Ising Expectations

Quantum Approximate Optimization Algorithm (QAOA) formulation for MaxCut, approximation ratio
bounds, uniform optimal-solution sampling probabilities, and closed-form depth-`1` Ising
expectation values for `arXiv:2306.00494v1`, built on canonical `QuantumInformation.QubitSpace`,
`QuantumInformation.pauliZOp`, `QuantumInformation.diagBasisOp`, `QuantumInformation.plusState`,
`QuantumInformation.qaoaMixerHamiltonian`, `QuantumInformation.qaoaLayer`,
`QuantumInformation.qaoaState`, `QuantumInformation.qaoaEnergy`, and
`QuantumInformation.bornProb` carriers:

1. **Finite-vertex equivalence transfer**: `WeightedSimpleGraph.mapEquiv` transporting arbitrary
   finite vertex types across `e : V ≃ V'` (in particular `e : V ≃ Fin n`), preserving
   `weightedCut`, `maxWeightedCut`, and optimal bitstring counts.
2. **MaxCut clause operators and cost Hamiltonians**: `maxCutClauseOp`,
   `weightedMaxCutHamiltonian`, `maxCutHamiltonian`, projector and diagonal-operator identities,
   and exact bridges to `weightedCut` and `QuantumInformation.qaoaEnergy`.
3. **QAOA initial state, random-cut baseline, and approximation ratio**: mixer-eigenstate and
   normalization properties of `QuantumInformation.plusState`, expected unweighted cut
   `|E| / 2` at `p = 0` or zero angles, `qaoaApproxRatio`, `shiftedQaoaApproxRatio`, and upper
   and lower approximation-ratio bounds in `[0, 1]`.
4. **Uniform optimal-solution sampling probability**: `optimalMaxCutFinset`, `optimalBornProb`,
   exact uniform formula `N_opt / 2^n` in `QuantumInformation.plusState`, and strict `2^(n - n')`
   probability enhancement under qubit reduction `n' < n`.
5. **Single-layer Ising QAOA expectations and vertex-field counterexample**: `isingVertexTermOp`,
   `isingEdgeTermOp`, `graphIsingPotential`, exact neighbor-product formulas for `<C_i>` and
   `<C_{ij}>` in `QuantumInformation.qaoaLayer`, vanishing `<C_i> = 0` when `J_{ii} = 0`, and
   the connected `K_2` counterexample `appendixA_vertex_expectation_unscaled_sin_counterexample`.

## Main declarations

- `Papers.arxiv_2306_00494.WeightedSimpleGraph.mapEquiv`
- `Papers.arxiv_2306_00494.maxCutClauseOp`,
  `Papers.arxiv_2306_00494.weightedMaxCutHamiltonian`,
  `Papers.arxiv_2306_00494.maxCutHamiltonian`
- `Papers.arxiv_2306_00494.weightedMaxCutHamiltonian_eq_diagBasisOp`,
  `Papers.arxiv_2306_00494.maxCutHamiltonian_eq_weightedMaxCutHamiltonian`,
  `Papers.arxiv_2306_00494.expectationValue_weightedMaxCutHamiltonian_qaoaState`
- `Papers.arxiv_2306_00494.qaoaApproxRatio`,
  `Papers.arxiv_2306_00494.shiftedQaoaApproxRatio`,
  `Papers.arxiv_2306_00494.qaoaApproxRatio_le_one`,
  `Papers.arxiv_2306_00494.zero_le_qaoaApproxRatio`,
  `Papers.arxiv_2306_00494.qaoaEnergy_weightedCut_ofSimpleGraph_zero_angles_plusState`
- `Papers.arxiv_2306_00494.optimalMaxCutFinset`,
  `Papers.arxiv_2306_00494.optimalBornProb`,
  `Papers.arxiv_2306_00494.optimalBornProb_plusState`,
  `Papers.arxiv_2306_00494.optimalBornProb_plusState_lt_of_lt`
- `Papers.arxiv_2306_00494.isingVertexTermOp`,
  `Papers.arxiv_2306_00494.isingEdgeTermOp`,
  `Papers.arxiv_2306_00494.graphIsingPotential`,
  `Papers.arxiv_2306_00494.expectationValue_isingVertexTermOp_qaoaLayer_plusState`,
  `Papers.arxiv_2306_00494.expectationValue_isingEdgeTermOp_qaoaLayer_plusState`,
  `Papers.arxiv_2306_00494.appendixA_vertex_expectation_unscaled_sin_counterexample`,
  `Papers.arxiv_2306_00494.appendixA_edge_unpunctured_sdiff_counterexample`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2306.00494v1`):
- `\label{subsec:qaoabackground}` (lines 274–307): QAOA alternating unitaries, mixer-eigenstate
  initial state `|+>^n`, expected cost `<H_C>`, and approximation ratio `<H_C> / C_max`.
- `\label{subsec:cobackground}` (lines 308–348): MaxCut edge clause operators
  `C_{i,j} = (1 / 2)(I - Z_i Z_j)` and cost Hamiltonian `H_C = ∑_{e_{i,j}} C_{i,j}`.
- `\label{H1-1}` (Section IV.B, lines 908–917): uniform initial-state optimal-solution
  probability `P_uniform^opt = N^opt / 2^n` and probability increase under qubit reduction.
- `\label{app:formula}` (Appendix A, lines 958–974): closed-form single-layer (`p = 1`) Ising
  QAOA expectation values `<C_i>` and `<C_{ij}>` following Ozaeta, van Dam, and McMahon (2022).

## Formalization Notes

In `Main.tex` (`arXiv:2306.00494v1`, Appendix A
`\label{app:formula}`):
1. Line 966 writes `<C_i> = J_{ii} sin(2β) sin(2γ) ∏_{(ik) ∈ E} cos(2γ J_{ik})`, omitting the
   diagonal field factor `J_{ii}` inside `sin(2γ J_{ii})` from Ozaeta, van Dam, and McMahon
   (2022); `appendixA_vertex_expectation_unscaled_sin_counterexample` exhibits a connected
   `2`-vertex weighted graph (`K_2` with `J_{00} = 2`, `J_{11} = 0`, `J_{01} = 2` at
   `γ = β = π / 4`) where the quantum expectation `<C_0>` equals `0` while the unscaled formula
   evaluates to `-2`, and `expectationValue_isingVertexTermOp_qaoaLayer_plusState` proves the
   repaired formula with `sin(2γ J_{ii})`.
2. Line 971 writes subscript `(i, j) ∈ E, k ≠ j` on the first neighbor product (a typographical
   slip for `(i, k) ∈ E, k ≠ j`), and line 972 writes `(ik) ∈ E, (jk) ∉ E` and
   `(jk) ∈ E, (ik) ∉ E` without explicitly excluding `k = j` and `k = i` (which satisfy
   `(ij) ∈ E` and `(jj) ∉ E` on loopless graphs when `i` and `j` are adjacent; see
   `appendixA_edge_unpunctured_sdiff_counterexample`);
   `expectationValue_isingEdgeTermOp_qaoaLayer_plusState` proves the exact formula on
   `(W.graph.neighborFinset i).erase j`, `(W.graph.neighborFinset j).erase i`, and
   `W.graph.neighborFinset i \ insert j (W.graph.neighborFinset j)`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00494

open Finset PaperLib
open scoped BigOperators

/-! ### 1. Equivalence Transfer for Finite Weighted Graphs -/

namespace WeightedSimpleGraph

section MapEquiv

variable {V V' : Type*}

/-- Transport a `WeightedSimpleGraph V` across a vertex equivalence `e : V ≃ V'`. -/
def mapEquiv (W : WeightedSimpleGraph V) (e : V ≃ V') : WeightedSimpleGraph V' where
  graph := W.graph.comap e.symm
  weights := W.weights.submatrix e.symm e.symm
  isSymm := W.isSymm.submatrix e.symm
  eq_zero_of_not_adj _ _ hne hnadj := W.eq_zero_of_not_adj (e.symm.injective.ne hne) hnadj

@[simp]
theorem mapEquiv_graph (W : WeightedSimpleGraph V) (e : V ≃ V') :
    (W.mapEquiv e).graph = W.graph.comap e.symm := rfl

@[simp]
theorem mapEquiv_weights (W : WeightedSimpleGraph V) (e : V ≃ V') (u v : V') :
    (W.mapEquiv e).weights u v = W.weights (e.symm u) (e.symm v) := rfl

@[simp]
theorem mapEquiv_vertexWeight (W : WeightedSimpleGraph V) (e : V ≃ V') (u : V') :
    (W.mapEquiv e).vertexWeight u = W.vertexWeight (e.symm u) := by
  rw [vertexWeight_def, vertexWeight_def, mapEquiv_weights]

@[simp]
theorem mapEquiv_edgeWeight (W : WeightedSimpleGraph V) (e : V ≃ V') (u v : V') :
    (W.mapEquiv e).edgeWeight u v = W.edgeWeight (e.symm u) (e.symm v) := by
  classical
  rw [edgeWeight_def, edgeWeight_def, mapEquiv_weights]
  exact if_congr e.symm.injective.eq_iff.symm rfl rfl

end MapEquiv

end WeightedSimpleGraph

section MapEquivCut

variable {V V' : Type*} [Fintype V] [Fintype V']

/-- Transporting `W` along `e : V ≃ V'` pulls `weightedCut` back along `e`. -/
@[simp]
theorem weightedCut_mapEquiv (W : WeightedSimpleGraph V) (e : V ≃ V') (z : V' → Bool) :
    weightedCut (W.mapEquiv e) z = weightedCut W (z ∘ e) := by
  rw [weightedCut_eq_half_sum_ne, weightedCut_eq_half_sum_ne]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun u ↦ Fintype.sum_equiv e.symm _ _ fun v ↦ by simp

/-- Transporting `W` along `e : V ≃ V'` preserves `maxWeightedCut`. -/
@[simp]
theorem maxWeightedCut_mapEquiv (W : WeightedSimpleGraph V) (e : V ≃ V') :
    maxWeightedCut (W.mapEquiv e) = maxWeightedCut W := by
  refine le_antisymm ?_ ?_
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      rw [weightedCut_mapEquiv]
      exact weightedCut_le_maxWeightedCut W (z ∘ e)
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      have hle := weightedCut_le_maxWeightedCut (W.mapEquiv e) (z ∘ e.symm)
      have hcomp : (z ∘ e.symm) ∘ e = z := by ext v; simp
      rwa [weightedCut_mapEquiv, hcomp] at hle

/-- Bitstring optimality on `W.mapEquiv e` is equivalent to optimality of `z ∘ e` on `W`. -/
theorem isMaxWeightedCutBitstring_mapEquiv_iff (W : WeightedSimpleGraph V) (e : V ≃ V')
    (z : V' → Bool) :
    IsMaxWeightedCutBitstring (W.mapEquiv e) z ↔ IsMaxWeightedCutBitstring W (z ∘ e) := by
  rw [isMaxWeightedCutBitstring_def, isMaxWeightedCutBitstring_def, weightedCut_mapEquiv,
    maxWeightedCut_mapEquiv]

end MapEquivCut

/-! ### 2. MaxCut Clause Operators and Cost Hamiltonians -/

section MaxCutHamiltonian

private lemma half_one_sub_bitSpin_mul (a b : Bool) :
    (1 / 2 : ℝ) * (1 - QuantumInformation.bitSpin a * QuantumInformation.bitSpin b) =
      if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> norm_num

private lemma sum_sum_op_eq_two_smul_sum_edgeFinset {V M : Type*} [Fintype V]
    [AddCommGroup M] [Module ℝ M] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → M)
    (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0)
    (hnadj : ∀ u v, u ≠ v → ¬ G.Adj u v → f u v = 0) :
    (∑ u : V, ∑ v : V, f u v) = (2 : ℝ) • ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsymm⟩ e := by
  classical
  let D : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ G.Adj p.1 p.2
  have hD : (∑ u : V, ∑ v : V, f u v) = ∑ p ∈ D, f p.1 p.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hadj
    · rfl
    · by_cases heq : p.1 = p.2
      · rw [heq, hdiag]
      · exact hnadj p.1 p.2 heq hadj
  rw [hD, Finset.smul_sum]
  have hmaps : ∀ p ∈ D, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦
    G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := G.mem_edgeFinset.mp he
  have hfib : D.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
      ⟨h.elim (fun ⟨rfl, rfl⟩ ↦ hab) (fun ⟨rfl, rfl⟩ ↦ hab.symm), h⟩⟩
  have hpair : (a, b) ≠ (b, a) := fun h ↦ hab.ne (Prod.mk.inj h).1
  rw [hfib, Finset.sum_pair hpair, Sym2.lift_mk, hsymm b a, two_smul]

/-- Two-qubit MaxCut clause projector `C_{i,j} = (1 / 2)(I - Z_i Z_j)` on `QubitSpace n`. -/
noncomputable def maxCutClauseOp {n : ℕ} (i j : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((1 / 2 : ℝ) : ℂ) •
    (LinearMap.id - (QuantumInformation.pauliZOp i).comp (QuantumInformation.pauliZOp j))

theorem maxCutClauseOp_def {n : ℕ} (i j : Fin n) :
    maxCutClauseOp i j =
      ((1 / 2 : ℝ) : ℂ) •
        (LinearMap.id - (QuantumInformation.pauliZOp i).comp (QuantumInformation.pauliZOp j)) :=
  rfl

/-- Diagonal computational-basis representation of `maxCutClauseOp i j` with cut indicator
eigenvalues `1_{z_i ≠ z_j}`. -/
theorem maxCutClauseOp_eq_diagBasisOp {n : ℕ} (i j : Fin n) :
    maxCutClauseOp i j =
      QuantumInformation.diagBasisOp (fun z ↦ if z i ≠ z j then 1 else 0) := by
  ext ψ z
  rw [maxCutClauseOp_def]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    QuantumInformation.pauliZOp_apply, QuantumInformation.diagBasisOp_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  have hspin : ((1 / 2 : ℝ) : ℂ) *
      (ψ.ofLp z - (QuantumInformation.bitSpin (z i) : ℂ) *
        ((QuantumInformation.bitSpin (z j) : ℂ) * ψ.ofLp z)) =
      (((1 / 2 : ℝ) * (1 - QuantumInformation.bitSpin (z i) *
        QuantumInformation.bitSpin (z j)) : ℝ) : ℂ) * ψ.ofLp z := by
    push_cast
    ring
  rw [hspin, half_one_sub_bitSpin_mul]

/-- Pointwise coordinate evaluation of `maxCutClauseOp i j`. -/
@[simp]
theorem maxCutClauseOp_apply {n : ℕ} (i j : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (z : Fin n → Bool) :
    (maxCutClauseOp i j ψ).ofLp z = if z i ≠ z j then ψ.ofLp z else 0 := by
  rw [maxCutClauseOp_eq_diagBasisOp, QuantumInformation.diagBasisOp_apply]
  split_ifs <;> simp

/-- Symmetry of `maxCutClauseOp` in its two qubit indices. -/
theorem maxCutClauseOp_symm {n : ℕ} (i j : Fin n) :
    maxCutClauseOp i j = maxCutClauseOp j i := by
  rw [maxCutClauseOp_eq_diagBasisOp, maxCutClauseOp_eq_diagBasisOp]
  congr 1
  ext z
  exact if_congr ne_comm rfl rfl

@[simp]
theorem maxCutClauseOp_self {n : ℕ} (i : Fin n) : maxCutClauseOp i i = 0 := by
  ext ψ z
  simp

/-- Every MaxCut clause operator `maxCutClauseOp i j` is symmetric (Hermitian). -/
theorem isSymmetric_maxCutClauseOp {n : ℕ} (i j : Fin n) :
    (maxCutClauseOp i j).IsSymmetric := by
  rw [maxCutClauseOp_eq_diagBasisOp]
  exact QuantumInformation.isSymmetric_diagBasisOp _

/-- Every MaxCut clause operator `maxCutClauseOp i j` is an orthogonal projector (`C² = C`). -/
@[simp]
theorem maxCutClauseOp_comp_self {n : ℕ} (i j : Fin n) :
    (maxCutClauseOp i j).comp (maxCutClauseOp i j) = maxCutClauseOp i j := by
  rw [maxCutClauseOp_eq_diagBasisOp, QuantumInformation.diagBasisOp_comp]
  congr 1
  ext z
  by_cases h : z i ≠ z j <;> simp [h]

/-- Action of `maxCutClauseOp i j` on a computational basis ket `|z⟩`. -/
theorem maxCutClauseOp_ket {n : ℕ} (i j : Fin n) (z : Fin n → Bool) :
    maxCutClauseOp i j (QuantumInformation.ket z) =
      if z i ≠ z j then QuantumInformation.ket z else 0 := by
  rw [maxCutClauseOp_eq_diagBasisOp, QuantumInformation.diagBasisOp_ket]
  by_cases h : z i ≠ z j <;> simp [h]

/-- Weighted MaxCut cost Hamiltonian `(1 / 2) ∑_{i, j, i ≠ j} W.weights i j • C_{i,j}` on
`QubitSpace n`. -/
noncomputable def weightedMaxCutHamiltonian {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then (W.weights i j : ℂ) • maxCutClauseOp i j else 0

theorem weightedMaxCutHamiltonian_def {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    weightedMaxCutHamiltonian W =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then (W.weights i j : ℂ) • maxCutClauseOp i j else 0 := rfl

/-- Undirected `edgeFinset` sum expansion of `weightedMaxCutHamiltonian W`. -/
theorem weightedMaxCutHamiltonian_eq_sum_edgeFinset {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    [DecidableRel W.graph.Adj] :
    weightedMaxCutHamiltonian W =
      ∑ e ∈ W.graph.edgeFinset,
        Sym2.lift ⟨fun i j ↦ (W.weights i j : ℂ) • maxCutClauseOp i j,
          fun i j ↦ by beta_reduce; rw [W.weights_symm i j, maxCutClauseOp_symm i j]⟩ e := by
  rw [weightedMaxCutHamiltonian_def]
  have hinner : (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then (W.weights i j : ℂ) • maxCutClauseOp i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (W.edgeWeight i j : ℂ) • maxCutClauseOp i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · rw [W.edgeWeight_of_ne hij]
        simp [hij]
  rw [hinner, sum_sum_op_eq_two_smul_sum_edgeFinset W.graph
    (fun i j ↦ (W.edgeWeight i j : ℂ) • maxCutClauseOp i j)
    (fun i j ↦ by rw [W.edgeWeight_symm i j, maxCutClauseOp_symm i j])
    (fun i ↦ by simp)
    (fun i j _ hnadj ↦ by rw [W.edgeWeight_eq_zero_of_not_adj hnadj]; simp),
    smul_smul]
  norm_num
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk, W.edgeWeight_of_ne (W.graph.mem_edgeFinset.mp he).ne]

/-- `weightedMaxCutHamiltonian W` is the diagonal computational-basis operator with classical
eigenvalue function `weightedCut W`. -/
theorem weightedMaxCutHamiltonian_eq_diagBasisOp {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    weightedMaxCutHamiltonian W = QuantumInformation.diagBasisOp (weightedCut W) := by
  rw [weightedMaxCutHamiltonian_def]
  have hterm : ∀ i j : Fin n,
      (if i ≠ j then (W.weights i j : ℂ) • maxCutClauseOp i j else 0) =
        QuantumInformation.diagBasisOp (fun z ↦ if i ≠ j ∧ z i ≠ z j then W.weights i j else 0) :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp [show (fun _ : Fin n → Bool ↦ (0 : ℝ)) = 0 from rfl]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, true_and,
          maxCutClauseOp_eq_diagBasisOp, ← QuantumInformation.diagBasisOp_smul]
        congr 1
        ext z
        simp [Pi.smul_apply, mul_ite]
  simp_rw [hterm, QuantumInformation.sum_diagBasisOp]
  rw [← Complex.coe_smul, ← QuantumInformation.diagBasisOp_smul]
  congr 1
  ext z
  rw [Pi.smul_apply, smul_eq_mul, weightedCut_def]

/-- Every weighted MaxCut cost Hamiltonian is symmetric (Hermitian). -/
theorem isSymmetric_weightedMaxCutHamiltonian {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    (weightedMaxCutHamiltonian W).IsSymmetric := by
  rw [weightedMaxCutHamiltonian_eq_diagBasisOp]
  exact QuantumInformation.isSymmetric_diagBasisOp _

/-- Unweighted MaxCut cost Hamiltonian `H_C = ∑_{e ∈ E(G)} C_e` summing `maxCutClauseOp` once over
each undirected edge of `G`. -/
noncomputable def maxCutHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  by classical exact ∑ e ∈ G.edgeFinset, Sym2.lift ⟨maxCutClauseOp, maxCutClauseOp_symm⟩ e

/-- Explicit `edgeFinset` sum representation of `maxCutHamiltonian G` for any decidability
instance on `G.Adj`. -/
theorem maxCutHamiltonian_eq_sum_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    maxCutHamiltonian G =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨maxCutClauseOp, maxCutClauseOp_symm⟩ e := by
  unfold maxCutHamiltonian
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- The unweighted `maxCutHamiltonian G` coincides with `weightedMaxCutHamiltonian` on
`WeightedSimpleGraph.ofSimpleGraph G`. -/
theorem maxCutHamiltonian_eq_weightedMaxCutHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) :
    maxCutHamiltonian G = weightedMaxCutHamiltonian (WeightedSimpleGraph.ofSimpleGraph G) := by
  classical
  rw [maxCutHamiltonian_eq_sum_edgeFinset, weightedMaxCutHamiltonian_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeFinset.mp he
  simp [Sym2.lift_mk, WeightedSimpleGraph.ofSimpleGraph_weights, huv]

/-- Diagonal computational-basis representation of `maxCutHamiltonian G`. -/
theorem maxCutHamiltonian_eq_diagBasisOp {n : ℕ} (G : SimpleGraph (Fin n)) :
    maxCutHamiltonian G =
      QuantumInformation.diagBasisOp (weightedCut (WeightedSimpleGraph.ofSimpleGraph G)) := by
  rw [maxCutHamiltonian_eq_weightedMaxCutHamiltonian, weightedMaxCutHamiltonian_eq_diagBasisOp]

/-- The quantum expectation value of `weightedMaxCutHamiltonian W` in the depth-`p` QAOA state
equals `QuantumInformation.qaoaEnergy (weightedCut W) γ β ψ₀`. -/
theorem expectationValue_weightedMaxCutHamiltonian_qaoaState {n p : ℕ}
    (W : WeightedSimpleGraph (Fin n)) (γ β : Fin p → ℝ)
    (ψ₀ : QuantumInformation.QubitSpace n) :
    QuantumInformation.expectationValue (weightedMaxCutHamiltonian W)
        (QuantumInformation.qaoaState (weightedCut W) γ β ψ₀) =
      QuantumInformation.qaoaEnergy (weightedCut W) γ β ψ₀ := by
  rw [weightedMaxCutHamiltonian_eq_diagBasisOp, QuantumInformation.qaoaEnergy_def]

end MaxCutHamiltonian

/-! ### 3. QAOA Initial State, Random-Cut Baseline, and Approximation Ratio -/

section ApproximationRatio

private lemma expectationValue_sum_finset {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (A : ι → H →ₗ[ℂ] H) (ψ : H) :
    QuantumInformation.expectationValue (∑ i ∈ s, A i) ψ =
      ∑ i ∈ s, QuantumInformation.expectationValue (A i) ψ :=
  map_sum (QuantumInformation.expectationValueLinearMap ψ) A s

private lemma weightedCut_nonneg_of_weights_nonneg {V : Type*} [Fintype V]
    {W : WeightedSimpleGraph V} (hW : ∀ u v : V, u ≠ v → 0 ≤ W.weights u v) (z : V → Bool) :
    0 ≤ weightedCut W z := by
  classical
  rw [weightedCut_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs with h
  · exact hW u v h.1
  · exact le_rfl

/-- Starting from `QuantumInformation.plusState` (which is normalized and an eigenstate of
`QuantumInformation.qaoaMixerHamiltonian` with eigenvalue `n`), every depth-`p` QAOA state for
`weightedCut W` is normalized. -/
theorem isNormalizedState_qaoaState_weightedCut_plusState {n p : ℕ}
    (W : WeightedSimpleGraph (Fin n)) (γ β : Fin p → ℝ) :
    QuantumInformation.IsNormalizedState
      (QuantumInformation.qaoaState (weightedCut W) γ β QuantumInformation.plusState) ∧
      QuantumInformation.qaoaMixerHamiltonian (QuantumInformation.plusState (n := n)) =
        (n : ℂ) • QuantumInformation.plusState :=
  ⟨QuantumInformation.isNormalizedState_plusState.qaoaState (weightedCut W) γ β,
    QuantumInformation.qaoaMixerHamiltonian_plusState⟩

/-- For distinct qubits `i ≠ j`, the uniform superposition `plusState` cuts `(i, j)` with expected
value `1 / 2`. -/
theorem expectationValue_maxCutClauseOp_plusState {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    QuantumInformation.expectationValue (maxCutClauseOp i j)
        (QuantumInformation.plusState (n := n)) = 1 / 2 := by
  rw [maxCutClauseOp_def, QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_sub,
    QuantumInformation.isNormalizedState_plusState.expectationValue_id,
    QuantumInformation.expectationValue_pauliZZ_plusState hij]
  ring

/-- Expected value of `weightedMaxCutHamiltonian W` in `QuantumInformation.plusState`: equals half
the total undirected edge weight of `W`. -/
theorem expectationValue_weightedMaxCutHamiltonian_plusState {n : ℕ}
    (W : WeightedSimpleGraph (Fin n)) [DecidableRel W.graph.Adj] :
    QuantumInformation.expectationValue (weightedMaxCutHamiltonian W)
        QuantumInformation.plusState =
      (∑ e ∈ W.graph.edgeFinset, Sym2.lift ⟨W.edgeWeight, W.edgeWeight_symm⟩ e) / 2 := by
  rw [weightedMaxCutHamiltonian_eq_sum_edgeFinset, expectationValue_sum_finset, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (W.graph.mem_edgeFinset.mp he).ne
  simp only [Sym2.lift_mk, QuantumInformation.expectationValue_real_smul,
    expectationValue_maxCutClauseOp_plusState huv, W.edgeWeight_of_ne huv]
  ring

/-- At zero QAOA angles (and in particular at circuit depth `p = 0`), preparing `plusState` on an
unweighted graph `G` achieves expected cut `(G.edgeFinset.card : ℝ) / 2` (half the edges). -/
theorem qaoaEnergy_weightedCut_ofSimpleGraph_zero_angles_plusState {n p : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    QuantumInformation.qaoaEnergy (weightedCut (WeightedSimpleGraph.ofSimpleGraph G))
        (0 : Fin p → ℝ) (0 : Fin p → ℝ) QuantumInformation.plusState =
      (G.edgeFinset.card : ℝ) / 2 := by
  rw [QuantumInformation.qaoaEnergy_def, QuantumInformation.qaoaState_def,
    QuantumInformation.qaoaUnitary_zero_angles, LinearMap.id_apply,
    ← weightedMaxCutHamiltonian_eq_diagBasisOp]
  rw [@expectationValue_weightedMaxCutHamiltonian_plusState n
    (WeightedSimpleGraph.ofSimpleGraph G) ‹DecidableRel G.Adj›]
  congr 1
  calc ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨(WeightedSimpleGraph.ofSimpleGraph G).edgeWeight,
          (WeightedSimpleGraph.ofSimpleGraph G).edgeWeight_symm⟩ e
      = ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          induction e using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          simp [Sym2.lift_mk, huv]
    _ = (G.edgeFinset.card : ℝ) := by simp

/-- Depth-`0` specialization: for any `γ β : Fin 0 → ℝ`, the QAOA energy of an unweighted graph
`G` in `plusState` equals `(G.edgeFinset.card : ℝ) / 2`. -/
theorem qaoaEnergy_weightedCut_ofSimpleGraph_fin_zero_plusState {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ β : Fin 0 → ℝ) :
    QuantumInformation.qaoaEnergy (weightedCut (WeightedSimpleGraph.ofSimpleGraph G)) γ β
        QuantumInformation.plusState = (G.edgeFinset.card : ℝ) / 2 := by
  rw [Subsingleton.elim γ 0, Subsingleton.elim β 0]
  exact qaoaEnergy_weightedCut_ofSimpleGraph_zero_angles_plusState G

/-- QAOA approximation ratio `<H_C> / C_max` for weighted MaxCut on `W` at depth `p`, parameter
schedules `(γ, β)`, and initial state `ψ₀`. -/
noncomputable def qaoaApproxRatio {n p : ℕ} (W : WeightedSimpleGraph (Fin n)) (γ β : Fin p → ℝ)
    (ψ₀ : QuantumInformation.QubitSpace n) : ℝ :=
  QuantumInformation.qaoaEnergy (weightedCut W) γ β ψ₀ / maxWeightedCut W

theorem qaoaApproxRatio_def {n p : ℕ} (W : WeightedSimpleGraph (Fin n)) (γ β : Fin p → ℝ)
    (ψ₀ : QuantumInformation.QubitSpace n) :
    qaoaApproxRatio W γ β ψ₀ =
      QuantumInformation.qaoaEnergy (weightedCut W) γ β ψ₀ / maxWeightedCut W := rfl

/-- Shifted QAOA approximation ratio `(<H_{C'}> + ĉ) / C_max` comparing the QAOA expected cut on
a reduced `n'`-qubit graph `W'` plus reweighting offset `chat` against `maxWeightedCut W`. -/
noncomputable def shiftedQaoaApproxRatio {V : Type*} [Fintype V] {n' p : ℕ}
    (W : WeightedSimpleGraph V) (W' : WeightedSimpleGraph (Fin n')) (chat : ℝ)
    (γ β : Fin p → ℝ) (ψ₀ : QuantumInformation.QubitSpace n') : ℝ :=
  (QuantumInformation.qaoaEnergy (weightedCut W') γ β ψ₀ + chat) / maxWeightedCut W

theorem shiftedQaoaApproxRatio_def {V : Type*} [Fintype V] {n' p : ℕ}
    (W : WeightedSimpleGraph V) (W' : WeightedSimpleGraph (Fin n')) (chat : ℝ)
    (γ β : Fin p → ℝ) (ψ₀ : QuantumInformation.QubitSpace n') :
    shiftedQaoaApproxRatio W W' chat γ β ψ₀ =
      (QuantumInformation.qaoaEnergy (weightedCut W') γ β ψ₀ + chat) / maxWeightedCut W := rfl

@[simp]
theorem shiftedQaoaApproxRatio_self_zero {n p : ℕ} (W : WeightedSimpleGraph (Fin n))
    (γ β : Fin p → ℝ) (ψ₀ : QuantumInformation.QubitSpace n) :
    shiftedQaoaApproxRatio W W 0 γ β ψ₀ = qaoaApproxRatio W γ β ψ₀ := by
  simp [shiftedQaoaApproxRatio_def, qaoaApproxRatio_def]

/-- Rayleigh–Ritz upper bound `qaoaEnergy (weightedCut W) γ β ψ₀ ≤ maxWeightedCut W` for any
normalized initial state `ψ₀`. -/
theorem qaoaEnergy_weightedCut_le_maxWeightedCut {n p : ℕ} (W : WeightedSimpleGraph (Fin n))
    (γ β : Fin p → ℝ) {ψ₀ : QuantumInformation.QubitSpace n}
    (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    QuantumInformation.qaoaEnergy (weightedCut W) γ β ψ₀ ≤ maxWeightedCut W :=
  QuantumInformation.qaoaEnergy_le (weightedCut_le_maxWeightedCut W) γ β hψ₀

/-- Equivalence transfer of the QAOA MaxCut energy bound to any finite vertex type `V` via
`e : V ≃ Fin n`. -/
theorem qaoaEnergy_weightedCut_mapEquiv_le_maxWeightedCut {V : Type*} [Fintype V] {n p : ℕ}
    (W : WeightedSimpleGraph V) (e : V ≃ Fin n) (γ β : Fin p → ℝ)
    {ψ₀ : QuantumInformation.QubitSpace n} (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    QuantumInformation.qaoaEnergy (weightedCut (W.mapEquiv e)) γ β ψ₀ ≤ maxWeightedCut W := by
  simpa only [maxWeightedCut_mapEquiv] using
    qaoaEnergy_weightedCut_le_maxWeightedCut (W.mapEquiv e) γ β hψ₀

/-- Nonnegativity of `qaoaEnergy (weightedCut W) γ β ψ₀` when off-diagonal edge weights are
nonnegative and `ψ₀` is normalized. -/
theorem zero_le_qaoaEnergy_weightedCut {n p : ℕ} {W : WeightedSimpleGraph (Fin n)}
    (hW : ∀ u v : Fin n, u ≠ v → 0 ≤ W.weights u v) (γ β : Fin p → ℝ)
    {ψ₀ : QuantumInformation.QubitSpace n} (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    0 ≤ QuantumInformation.qaoaEnergy (weightedCut W) γ β ψ₀ :=
  QuantumInformation.le_qaoaEnergy (weightedCut_nonneg_of_weights_nonneg hW) γ β hψ₀

/-- Whenever `0 < maxWeightedCut W` and `ψ₀` is normalized, `qaoaApproxRatio W γ β ψ₀ ≤ 1`. -/
theorem qaoaApproxRatio_le_one {n p : ℕ} {W : WeightedSimpleGraph (Fin n)}
    (hmax : 0 < maxWeightedCut W) (γ β : Fin p → ℝ)
    {ψ₀ : QuantumInformation.QubitSpace n} (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    qaoaApproxRatio W γ β ψ₀ ≤ 1 := by
  rw [qaoaApproxRatio_def, div_le_one hmax]
  exact qaoaEnergy_weightedCut_le_maxWeightedCut W γ β hψ₀

/-- Whenever `0 < maxWeightedCut W`, off-diagonal edge weights of `W` are nonnegative, and `ψ₀`
is normalized, `0 ≤ qaoaApproxRatio W γ β ψ₀`. -/
theorem zero_le_qaoaApproxRatio {n p : ℕ} {W : WeightedSimpleGraph (Fin n)}
    (hmax : 0 < maxWeightedCut W) (hW : ∀ u v : Fin n, u ≠ v → 0 ≤ W.weights u v)
    (γ β : Fin p → ℝ) {ψ₀ : QuantumInformation.QubitSpace n}
    (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    0 ≤ qaoaApproxRatio W γ β ψ₀ := by
  rw [qaoaApproxRatio_def]
  exact div_nonneg (zero_le_qaoaEnergy_weightedCut hW γ β hψ₀) hmax.le

/-- For any valid graph decomposition satisfying `maxWeightedCut W' + chat ≤ maxWeightedCut W`
with `0 < maxWeightedCut W` and normalized `ψ₀`, `shiftedQaoaApproxRatio W W' chat γ β ψ₀ ≤ 1`. -/
theorem shiftedQaoaApproxRatio_le_one {V : Type*} [Fintype V] {n' p : ℕ}
    {W : WeightedSimpleGraph V} {W' : WeightedSimpleGraph (Fin n')} {chat : ℝ}
    (hmax : 0 < maxWeightedCut W) (hdecomp : maxWeightedCut W' + chat ≤ maxWeightedCut W)
    (γ β : Fin p → ℝ) {ψ₀ : QuantumInformation.QubitSpace n'}
    (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    shiftedQaoaApproxRatio W W' chat γ β ψ₀ ≤ 1 := by
  rw [shiftedQaoaApproxRatio_def, div_le_one hmax]
  linarith [qaoaEnergy_weightedCut_le_maxWeightedCut W' γ β hψ₀]

/-- Equivalence transfer of the upper approximation-ratio bound along `e : V ≃ Fin n`. -/
theorem qaoaApproxRatio_mapEquiv_le_one {V : Type*} [Fintype V] {n p : ℕ}
    {W : WeightedSimpleGraph V} (e : V ≃ Fin n) (hmax : 0 < maxWeightedCut W)
    (γ β : Fin p → ℝ) {ψ₀ : QuantumInformation.QubitSpace n}
    (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) :
    qaoaApproxRatio (W.mapEquiv e) γ β ψ₀ ≤ 1 :=
  qaoaApproxRatio_le_one (by rwa [maxWeightedCut_mapEquiv]) γ β hψ₀

end ApproximationRatio

/-! ### 4. Uniform Optimal-Solution Sampling Probability -/

section OptimalSampling

/-- Finite set of optimal MaxCut bitstrings `z : V → Bool` attaining `maxWeightedCut W`. -/
noncomputable def optimalMaxCutFinset {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) : Finset (V → Bool) :=
  @Finset.filter (V → Bool) (IsMaxWeightedCutBitstring W)
    (Classical.decPred (IsMaxWeightedCutBitstring W)) Finset.univ

@[simp]
theorem mem_optimalMaxCutFinset {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) (z : V → Bool) :
    z ∈ optimalMaxCutFinset W ↔ IsMaxWeightedCutBitstring W z := by
  unfold optimalMaxCutFinset
  simp

/-- Every finite weighted graph admits at least one optimal MaxCut bitstring. -/
theorem optimalMaxCutFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) : (optimalMaxCutFinset W).Nonempty := by
  obtain ⟨z, hz⟩ := exists_weightedCut_eq_maxWeightedCut W
  exact ⟨z, (mem_optimalMaxCutFinset W z).mpr hz⟩

/-- The number of optimal MaxCut bitstrings of any finite weighted graph is positive. -/
theorem card_optimalMaxCutFinset_pos {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) : 0 < (optimalMaxCutFinset W).card :=
  Finset.card_pos.mpr (optimalMaxCutFinset_nonempty W)

/-- On any nonempty vertex set, global bit-flip symmetry `z ≠ bitFlipAll z` guarantees at least
`2` distinct optimal MaxCut bitstrings. -/
theorem two_le_card_optimalMaxCutFinset {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (W : WeightedSimpleGraph V) : 2 ≤ (optimalMaxCutFinset W).card := by
  obtain ⟨z, hz⟩ := optimalMaxCutFinset_nonempty W
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : z ≠ bitFlipAll z := fun h ↦ by
    have hv := congr_fun h v₀
    cases hzv : z v₀ <;> simp [hzv] at hv
  have hz' : bitFlipAll z ∈ optimalMaxCutFinset W :=
    (mem_optimalMaxCutFinset W _).mpr ((mem_optimalMaxCutFinset W z).mp hz).bitFlipAll
  have hsub : ({z, bitFlipAll z} : Finset (V → Bool)) ⊆ optimalMaxCutFinset W := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hz
    · exact (Finset.mem_singleton.mp hw') ▸ hz'
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- Transporting `W` across `e : V ≃ V'` preserves the number of optimal MaxCut bitstrings. -/
@[simp]
theorem card_optimalMaxCutFinset_mapEquiv {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (W : WeightedSimpleGraph V) (e : V ≃ V') :
    (optimalMaxCutFinset (W.mapEquiv e)).card = (optimalMaxCutFinset W).card := by
  refine Finset.card_bij (fun z _ ↦ z ∘ e)
    (fun z hz ↦ (mem_optimalMaxCutFinset W _).mpr
      ((isMaxWeightedCutBitstring_mapEquiv_iff W e z).mp
        ((mem_optimalMaxCutFinset _ z).mp hz)))
    (fun z₁ _ z₂ _ h ↦ ?_)
    (fun w hw ↦ ⟨w ∘ e.symm, ?_, ?_⟩)
  · ext u'
    simpa using congr_fun h (e.symm u')
  · have hcomp : (w ∘ e.symm) ∘ e = w := by ext v; simp
    exact (mem_optimalMaxCutFinset _ _).mpr
      ((isMaxWeightedCutBitstring_mapEquiv_iff W e _).mpr
        (hcomp.symm ▸ (mem_optimalMaxCutFinset W w).mp hw))
  · ext v
    simp

/-- Born-rule probability `∑_{z ∈ optimalMaxCutFinset W} |ψ(z)|²` of observing an optimal MaxCut
bitstring when measuring `ψ : QubitSpace n` in the computational basis. -/
noncomputable def optimalBornProb {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  ∑ z ∈ optimalMaxCutFinset W, QuantumInformation.bornProb ψ z

theorem optimalBornProb_def {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    (ψ : QuantumInformation.QubitSpace n) :
    optimalBornProb W ψ = ∑ z ∈ optimalMaxCutFinset W, QuantumInformation.bornProb ψ z := rfl

/-- `optimalBornProb W ψ` is always nonnegative. -/
theorem optimalBornProb_nonneg {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    (ψ : QuantumInformation.QubitSpace n) : 0 ≤ optimalBornProb W ψ :=
  Finset.sum_nonneg fun z _ ↦ QuantumInformation.bornProb_nonneg ψ z

/-- For any normalized quantum state `ψ`, `optimalBornProb W ψ ≤ 1`. -/
theorem optimalBornProb_le_one {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    optimalBornProb W ψ ≤ 1 := by
  rw [optimalBornProb_def, ← hψ.sum_bornProb_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg (QuantumInformation.bornProb_nonneg ψ)

/-- In the QAOA initial uniform superposition `plusState`, the probability of observing an optimal
MaxCut solution equals `N_opt / 2^n`. -/
theorem optimalBornProb_plusState {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    optimalBornProb W QuantumInformation.plusState =
      ((optimalMaxCutFinset W).card : ℝ) / (2 : ℝ) ^ n := by
  rw [optimalBornProb_def]
  simp_rw [QuantumInformation.bornProb_plusState]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Equivalence transfer of the uniform optimal-solution sampling formula to any `n`-vertex graph
`W : WeightedSimpleGraph V` via `e : V ≃ Fin n`. -/
theorem optimalBornProb_mapEquiv_plusState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (W : WeightedSimpleGraph V) (e : V ≃ Fin n) :
    optimalBornProb (W.mapEquiv e) QuantumInformation.plusState =
      ((optimalMaxCutFinset W).card : ℝ) / (2 : ℝ) ^ n := by
  rw [optimalBornProb_plusState, card_optimalMaxCutFinset_mapEquiv]

/-- The uniform initial state `plusState` has strictly positive optimal-solution observation
probability on every finite weighted graph. -/
theorem optimalBornProb_plusState_pos {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    0 < optimalBornProb W QuantumInformation.plusState := by
  rw [optimalBornProb_plusState]
  have hcard : (0 : ℝ) < (optimalMaxCutFinset W).card :=
    Nat.cast_pos.mpr (card_optimalMaxCutFinset_pos W)
  positivity

/-- Exact `2^(n - n')` scaling of uniform optimal-solution probability under qubit reduction
`n' ≤ n` when optimal-solution multiplicity is preserved. -/
theorem optimalBornProb_plusState_eq_two_pow_sub_mul {n n' : ℕ}
    (W : WeightedSimpleGraph (Fin n)) (W' : WeightedSimpleGraph (Fin n')) (hle : n' ≤ n)
    (hcard : (optimalMaxCutFinset W').card = (optimalMaxCutFinset W).card) :
    optimalBornProb W' QuantumInformation.plusState =
      (2 : ℝ) ^ (n - n') * optimalBornProb W QuantumInformation.plusState := by
  rw [optimalBornProb_plusState, optimalBornProb_plusState, hcard]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - n') * (2 : ℝ) ^ n' := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  field_simp

/-- Lower-bound factor `2^(n - n')` on uniform optimal-solution probability when reducing from
`n` to `n' ≤ n` qubits with `(optimalMaxCutFinset W).card ≤ (optimalMaxCutFinset W').card`. -/
theorem two_pow_sub_mul_optimalBornProb_plusState_le {n n' : ℕ}
    (W : WeightedSimpleGraph (Fin n)) (W' : WeightedSimpleGraph (Fin n')) (hle : n' ≤ n)
    (hcard : (optimalMaxCutFinset W).card ≤ (optimalMaxCutFinset W').card) :
    (2 : ℝ) ^ (n - n') * optimalBornProb W QuantumInformation.plusState ≤
      optimalBornProb W' QuantumInformation.plusState := by
  rw [optimalBornProb_plusState, optimalBornProb_plusState]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - n') * (2 : ℝ) ^ n' := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hcast : ((optimalMaxCutFinset W).card : ℝ) ≤ (optimalMaxCutFinset W').card := by
    exact_mod_cast hcard
  have hsimp : (2 : ℝ) ^ (n - n') * (((optimalMaxCutFinset W).card : ℝ) / (2 : ℝ) ^ n) =
      ((optimalMaxCutFinset W).card : ℝ) / (2 : ℝ) ^ n' := by
    rw [hpow]
    field_simp
  rw [hsimp]
  exact div_le_div_of_nonneg_right hcast (by positivity)

/-- Strict enhancement of uniform optimal-solution sampling probability when reducing from `n`
qubits to `n' < n` qubits (`2^(n - n') > 1`) with nondecreasing optimal-solution count. -/
theorem optimalBornProb_plusState_lt_of_lt {n n' : ℕ}
    (W : WeightedSimpleGraph (Fin n)) (W' : WeightedSimpleGraph (Fin n')) (hlt : n' < n)
    (hcard : (optimalMaxCutFinset W).card ≤ (optimalMaxCutFinset W').card) :
    optimalBornProb W QuantumInformation.plusState <
      optimalBornProb W' QuantumInformation.plusState := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (n - n') :=
    one_lt_pow₀ (by norm_num) (Nat.sub_ne_zero_of_lt hlt)
  have hpos := optimalBornProb_plusState_pos W
  calc optimalBornProb W QuantumInformation.plusState
      = 1 * optimalBornProb W QuantumInformation.plusState := (one_mul _).symm
    _ < (2 : ℝ) ^ (n - n') * optimalBornProb W QuantumInformation.plusState :=
        mul_lt_mul_of_pos_right hgt hpos
    _ ≤ optimalBornProb W' QuantumInformation.plusState :=
        two_pow_sub_mul_optimalBornProb_plusState_le W W' hlt.le hcard

end OptimalSampling

/-! ### 5. Single-Layer (`p = 1`) Ising QAOA Expectations and `K_2` Counterexample -/

section IsingExpectation

/-- Graph Ising single-vertex observable `C_i = J_{ii} Z_i` on `QubitSpace n`. -/
def isingVertexTermOp {n : ℕ} (W : WeightedSimpleGraph (Fin n)) (i : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (W.weights i i : ℂ) • QuantumInformation.pauliZOp i

theorem isingVertexTermOp_def {n : ℕ} (W : WeightedSimpleGraph (Fin n)) (i : Fin n) :
    isingVertexTermOp W i = (W.weights i i : ℂ) • QuantumInformation.pauliZOp i := rfl

/-- Graph Ising two-vertex coupling observable `C_{ij} = J_{ij} Z_i Z_j` (with off-diagonal weight
`W.edgeWeight i j`) on `QubitSpace n`. -/
noncomputable def isingEdgeTermOp {n : ℕ} (W : WeightedSimpleGraph (Fin n)) (i j : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (W.edgeWeight i j : ℂ) • ((QuantumInformation.pauliZOp i).comp (QuantumInformation.pauliZOp j))

theorem isingEdgeTermOp_def {n : ℕ} (W : WeightedSimpleGraph (Fin n)) (i j : Fin n) :
    isingEdgeTermOp W i j =
      (W.edgeWeight i j : ℂ) •
        ((QuantumInformation.pauliZOp i).comp (QuantumInformation.pauliZOp j)) := rfl

@[simp]
theorem isingEdgeTermOp_self {n : ℕ} (W : WeightedSimpleGraph (Fin n)) (i : Fin n) :
    isingEdgeTermOp W i i = 0 := by
  simp [isingEdgeTermOp_def]

/-- Classical undirected graph Ising potential
`E_W(z) = (1 / 2) ∑_{i,j} W.edgeWeight i j s(z_i) s(z_j) + ∑_i W.vertexWeight i s(z_i)`. -/
noncomputable def graphIsingPotential {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    (Fin n → Bool) → ℝ :=
  QuantumInformation.pairwiseIsingPotential (Matrix.of W.edgeWeight) W.vertexWeight 0

theorem graphIsingPotential_def {n : ℕ} (W : WeightedSimpleGraph (Fin n)) :
    graphIsingPotential W =
      QuantumInformation.pairwiseIsingPotential (Matrix.of W.edgeWeight) W.vertexWeight 0 := rfl

/-- Depth-`1` QAOA expected energy of `graphIsingPotential W` decomposes into expectations of
`isingEdgeTermOp W i j` and `isingVertexTermOp W i`. -/
theorem qaoaEnergy_graphIsingPotential_fin_one {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    (γ β : Fin 1 → ℝ) :
    QuantumInformation.qaoaEnergy (graphIsingPotential W) γ β QuantumInformation.plusState =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          QuantumInformation.expectationValue (isingEdgeTermOp W i j)
            (QuantumInformation.qaoaLayer (graphIsingPotential W) (γ 0) (β 0)
              QuantumInformation.plusState)) +
        ∑ i : Fin n,
          QuantumInformation.expectationValue (isingVertexTermOp W i)
            (QuantumInformation.qaoaLayer (graphIsingPotential W) (γ 0) (β 0)
              QuantumInformation.plusState) := by
  rw [graphIsingPotential_def,
    QuantumInformation.qaoaEnergy_pairwiseIsingPotential_fin_one
      (fun k ↦ by simp) W.vertexWeight 0 γ β,
    add_zero]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [isingEdgeTermOp_def, QuantumInformation.expectationValue_real_smul, Matrix.of_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [isingVertexTermOp_def, QuantumInformation.expectationValue_real_smul, W.vertexWeight_def]

private lemma prod_cos_edgeWeight_erase {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    [DecidableRel W.graph.Adj] (γ : ℝ) (i : Fin n) :
    (∏ k ∈ Finset.univ.erase i, Real.cos (2 * γ * W.edgeWeight i k)) =
      ∏ k ∈ W.graph.neighborFinset i, Real.cos (2 * γ * W.weights i k) := by
  have hsub : W.graph.neighborFinset i ⊆ Finset.univ.erase i := fun k hk ↦
    Finset.mem_erase.mpr ⟨((W.graph.mem_neighborFinset i k).mp hk).ne', Finset.mem_univ k⟩
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [W.edgeWeight_of_ne ((W.graph.mem_neighborFinset i k).mp hk).ne]
  · intro k _ hnot
    have hnadj : ¬ W.graph.Adj i k := fun h ↦ hnot ((W.graph.mem_neighborFinset i k).mpr h)
    simp [W.edgeWeight_eq_zero_of_not_adj hnadj]

private lemma prod_cos_edgeWeight_erase_erase {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    [DecidableRel W.graph.Adj] (γ : ℝ) (i j : Fin n) :
    (∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * W.edgeWeight i k)) =
      ∏ k ∈ (W.graph.neighborFinset i).erase j, Real.cos (2 * γ * W.weights i k) := by
  have hsub : (W.graph.neighborFinset i).erase j ⊆ (Finset.univ.erase i).erase j := fun k hk ↦ by
    obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr
      ⟨hkj, Finset.mem_erase.mpr
        ⟨((W.graph.mem_neighborFinset i k).mp hki).ne', Finset.mem_univ k⟩⟩
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki := (Finset.mem_erase.mp hk).2
    rw [W.edgeWeight_of_ne ((W.graph.mem_neighborFinset i k).mp hki).ne]
  · intro k hk hnot
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hnadj : ¬ W.graph.Adj i k := fun hadj ↦
      hnot (Finset.mem_erase.mpr ⟨hkj, (W.graph.mem_neighborFinset i k).mpr hadj⟩)
    simp [W.edgeWeight_eq_zero_of_not_adj hnadj]

private lemma prod_cos_edgeWeight_linear {n : ℕ} (W : WeightedSimpleGraph (Fin n))
    [DecidableRel W.graph.Adj] (γ s : ℝ)
    (hs : ∀ x : ℝ, Real.cos (2 * γ * (s * x)) = Real.cos (2 * γ * x)) (i j : Fin n) :
    (∏ k ∈ (Finset.univ.erase i).erase j,
        Real.cos (2 * γ * (W.edgeWeight i k + s * W.edgeWeight j k))) =
      (∏ k ∈ W.graph.neighborFinset i \ insert j (W.graph.neighborFinset j),
          Real.cos (2 * γ * W.weights i k)) *
        (∏ k ∈ W.graph.neighborFinset j \ insert i (W.graph.neighborFinset i),
          Real.cos (2 * γ * W.weights j k)) *
        (∏ k ∈ W.graph.neighborFinset i ∩ W.graph.neighborFinset j,
          Real.cos (2 * γ * (W.weights i k + s * W.weights j k))) := by
  let U := (Finset.univ.erase i).erase j
  let Ei := W.graph.neighborFinset i \ insert j (W.graph.neighborFinset j)
  let Ej := W.graph.neighborFinset j \ insert i (W.graph.neighborFinset i)
  let Tij := W.graph.neighborFinset i ∩ W.graph.neighborFinset j
  have hEi : Ei ⊆ U := fun k hk ↦ by
    obtain ⟨hni, hnj⟩ := Finset.mem_sdiff.mp hk
    have hkj : k ≠ j := fun h ↦ hnj (h ▸ Finset.mem_insert_self j (W.graph.neighborFinset j))
    exact Finset.mem_erase.mpr
      ⟨hkj, Finset.mem_erase.mpr
        ⟨((W.graph.mem_neighborFinset i k).mp hni).ne', Finset.mem_univ k⟩⟩
  have hEj : Ej ⊆ U := fun k hk ↦ by
    obtain ⟨hnj, hni⟩ := Finset.mem_sdiff.mp hk
    have hki : k ≠ i := fun h ↦ hni (h ▸ Finset.mem_insert_self i (W.graph.neighborFinset i))
    exact Finset.mem_erase.mpr
      ⟨((W.graph.mem_neighborFinset j k).mp hnj).ne',
        Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  have hTij : Tij ⊆ U := fun k hk ↦ by
    obtain ⟨hni, hnj⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_erase.mpr
      ⟨((W.graph.mem_neighborFinset j k).mp hnj).ne',
        Finset.mem_erase.mpr ⟨((W.graph.mem_neighborFinset i k).mp hni).ne', Finset.mem_univ k⟩⟩
  have hdisj_ij : Disjoint Ei Ej := Finset.disjoint_left.mpr fun k hkEi hkEj ↦
    (Finset.mem_sdiff.mp hkEi).2 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hkEj).1)
  have hdisj_T : Disjoint (Ei ∪ Ej) Tij := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_left.mpr fun k hkEi hkT ↦
        (Finset.mem_sdiff.mp hkEi).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hkT).2),
      Finset.disjoint_left.mpr fun k hkEj hkT ↦
        (Finset.mem_sdiff.mp hkEj).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hkT).1)⟩
  have hsub : Ei ∪ Ej ∪ Tij ⊆ U :=
    Finset.union_subset (Finset.union_subset hEi hEj) hTij
  have hzero : ∀ k ∈ U, k ∉ Ei ∪ Ej ∪ Tij →
      Real.cos (2 * γ * (W.edgeWeight i k + s * W.edgeWeight j k)) = 1 := by
    intro k hkU hnot
    have hkj : k ≠ j := Finset.ne_of_mem_erase hkU
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkU)
    have hnadj_i : ¬ W.graph.Adj i k := fun hadj_i ↦ by
      by_cases hadj_j : W.graph.Adj j k
      · exact hnot (Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(W.graph.mem_neighborFinset i k).mpr hadj_i,
            (W.graph.mem_neighborFinset j k).mpr hadj_j⟩))
      · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨(W.graph.mem_neighborFinset i k).mpr hadj_i,
            fun hm ↦ (Finset.mem_insert.mp hm).elim hkj
              (fun h ↦ hadj_j ((W.graph.mem_neighborFinset j k).mp h))⟩)))
    have hnadj_j : ¬ W.graph.Adj j k := fun hadj_j ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨(W.graph.mem_neighborFinset j k).mpr hadj_j,
          fun hm ↦ (Finset.mem_insert.mp hm).elim hki
            (fun h ↦ hnadj_i ((W.graph.mem_neighborFinset i k).mp h))⟩)))
    simp [W.edgeWeight_eq_zero_of_not_adj hnadj_i, W.edgeWeight_eq_zero_of_not_adj hnadj_j]
  rw [← Finset.prod_subset hsub hzero, Finset.prod_union hdisj_T, Finset.prod_union hdisj_ij]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      obtain ⟨hni, hnj⟩ := Finset.mem_sdiff.mp hk
      have hadj_i := (W.graph.mem_neighborFinset i k).mp hni
      have hnadj_j : ¬ W.graph.Adj j k := fun h ↦
        hnj (Finset.mem_insert_of_mem ((W.graph.mem_neighborFinset j k).mpr h))
      rw [W.edgeWeight_of_ne hadj_i.ne, W.edgeWeight_eq_zero_of_not_adj hnadj_j, mul_zero, add_zero]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      obtain ⟨hnj, hni⟩ := Finset.mem_sdiff.mp hk
      have hadj_j := (W.graph.mem_neighborFinset j k).mp hnj
      have hnadj_i : ¬ W.graph.Adj i k := fun h ↦
        hni (Finset.mem_insert_of_mem ((W.graph.mem_neighborFinset i k).mpr h))
      rw [W.edgeWeight_eq_zero_of_not_adj hnadj_i, W.edgeWeight_of_ne hadj_j.ne, zero_add, hs]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    obtain ⟨hni, hnj⟩ := Finset.mem_inter.mp hk
    rw [W.edgeWeight_of_ne ((W.graph.mem_neighborFinset i k).mp hni).ne,
      W.edgeWeight_of_ne ((W.graph.mem_neighborFinset j k).mp hnj).ne]

/-- Closed-form single-layer (`p = 1`) Ising QAOA expectation of the vertex term `C_i = J_{ii} Z_i`
in `QuantumInformation.plusState` (with the diagonal field factor `J_{ii}` inside `sin(2γ J_{ii})`).
-/
theorem expectationValue_isingVertexTermOp_qaoaLayer_plusState {n : ℕ}
    (W : WeightedSimpleGraph (Fin n)) [DecidableRel W.graph.Adj] (γ β : ℝ) (i : Fin n) :
    QuantumInformation.expectationValue (isingVertexTermOp W i)
        (QuantumInformation.qaoaLayer (graphIsingPotential W) γ β QuantumInformation.plusState) =
      W.weights i i * Real.sin (2 * β) * Real.sin (2 * γ * W.weights i i) *
        ∏ k ∈ W.graph.neighborFinset i, Real.cos (2 * γ * W.weights i k) := by
  have hJ : (Matrix.of W.edgeWeight).IsSymm := Matrix.IsSymm.ext fun a b ↦ W.edgeWeight_symm b a
  have hdiag : ∀ k : Fin n, (Matrix.of W.edgeWeight) k k = 0 := fun k ↦ by simp
  rw [isingVertexTermOp_def, graphIsingPotential_def, QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_pauliZOp_qaoaLayer_plusState
      hJ hdiag W.vertexWeight 0 γ β i,
    W.vertexWeight_def]
  have hprod : (∏ k ∈ Finset.univ.erase i, Real.cos (2 * γ * (Matrix.of W.edgeWeight) i k)) =
      ∏ k ∈ W.graph.neighborFinset i, Real.cos (2 * γ * W.weights i k) :=
    prod_cos_edgeWeight_erase W γ i
  rw [hprod]
  ring

/-- When vertex `i` has zero diagonal field (`W.weights i i = 0`, as in pure MaxCut), the
single-layer Ising QAOA expectation of `isingVertexTermOp W i` vanishes. -/
theorem expectationValue_isingVertexTermOp_qaoaLayer_plusState_of_zero {n : ℕ}
    (W : WeightedSimpleGraph (Fin n)) (γ β : ℝ) {i : Fin n} (hi : W.weights i i = 0) :
    QuantumInformation.expectationValue (isingVertexTermOp W i)
        (QuantumInformation.qaoaLayer (graphIsingPotential W) γ β QuantumInformation.plusState) =
      0 := by
  simp [isingVertexTermOp_def, hi]

/-- Closed-form single-layer (`p = 1`) Ising QAOA expectation of the edge term
`C_{ij} = J_{ij} Z_i Z_j` for distinct vertices `i ≠ j` in `QuantumInformation.plusState`,
expressed over punctured neighborhoods, exclusive neighborhoods, and common neighbors (triangles).
-/
theorem expectationValue_isingEdgeTermOp_qaoaLayer_plusState {n : ℕ}
    (W : WeightedSimpleGraph (Fin n)) [DecidableRel W.graph.Adj] (γ β : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    QuantumInformation.expectationValue (isingEdgeTermOp W i j)
        (QuantumInformation.qaoaLayer (graphIsingPotential W) γ β QuantumInformation.plusState) =
      (W.weights i j * Real.sin (4 * β) / 2) * Real.sin (2 * γ * W.weights i j) *
          (Real.cos (2 * γ * W.weights i i) *
              (∏ k ∈ (W.graph.neighborFinset i).erase j, Real.cos (2 * γ * W.weights i k)) +
            Real.cos (2 * γ * W.weights j j) *
              (∏ k ∈ (W.graph.neighborFinset j).erase i, Real.cos (2 * γ * W.weights j k))) -
        (W.weights i j / 2) * Real.sin (2 * β) ^ 2 *
          (∏ k ∈ W.graph.neighborFinset i \ insert j (W.graph.neighborFinset j),
            Real.cos (2 * γ * W.weights i k)) *
          (∏ k ∈ W.graph.neighborFinset j \ insert i (W.graph.neighborFinset i),
            Real.cos (2 * γ * W.weights j k)) *
          (Real.cos (2 * γ * (W.weights i i + W.weights j j)) *
              (∏ k ∈ W.graph.neighborFinset i ∩ W.graph.neighborFinset j,
                Real.cos (2 * γ * (W.weights i k + W.weights j k))) -
            Real.cos (2 * γ * (W.weights i i - W.weights j j)) *
              (∏ k ∈ W.graph.neighborFinset i ∩ W.graph.neighborFinset j,
                Real.cos (2 * γ * (W.weights i k - W.weights j k)))) := by
  have hJ : (Matrix.of W.edgeWeight).IsSymm := Matrix.IsSymm.ext fun a b ↦ W.edgeWeight_symm b a
  have hdiag : ∀ k : Fin n, (Matrix.of W.edgeWeight) k k = 0 := fun k ↦ by simp
  rw [isingEdgeTermOp_def, graphIsingPotential_def, QuantumInformation.expectationValue_real_smul,
    QuantumInformation.expectationValue_pauliZZ_qaoaLayer_plusState
      hJ hdiag W.vertexWeight 0 γ β hij,
    W.edgeWeight_of_ne hij, W.vertexWeight_def, W.vertexWeight_def]
  simp only [Matrix.of_apply]
  rw [W.edgeWeight_of_ne hij, prod_cos_edgeWeight_erase_erase W γ i j,
    prod_cos_edgeWeight_erase_erase W γ j i]
  have hplus := prod_cos_edgeWeight_linear W γ 1 (fun x ↦ by rw [one_mul]) i j
  have hminus := prod_cos_edgeWeight_linear W γ (-1)
    (fun x ↦ by rw [neg_one_mul, mul_neg, Real.cos_neg]) i j
  simp only [one_mul] at hplus
  simp only [neg_one_mul, ← sub_eq_add_neg] at hminus
  rw [hplus, hminus]
  ring

/-- Connected `2`-vertex weighted complete graph `K_2` with edge weight `2` and vertex weights
`J_{00} = 2`, `J_{11} = 0`. -/
def appendixAK2Graph : WeightedSimpleGraph (Fin 2) where
  graph := ⊤
  weights := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i ≠ j then 2 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  eq_zero_of_not_adj _ _ hne hnadj := (hnadj hne).elim

@[simp]
theorem appendixAK2Graph_graph : appendixAK2Graph.graph = ⊤ := rfl

/-- Computable decidability of adjacency in `appendixAK2Graph.graph`. -/
instance instDecidableRelAppendixAK2GraphAdj : DecidableRel appendixAK2Graph.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- The underlying graph of `appendixAK2Graph` (`K_2`) is connected. -/
theorem appendixAK2Graph_connected : appendixAK2Graph.graph.Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  by_cases huv : u = v
  · subst huv; exact .rfl
  · exact SimpleGraph.Adj.reachable huv

/-- On the connected weighted graph `appendixAK2Graph` at angles `γ = π / 4` and `β = π / 4`, the
quantum expectation `<C_0>` equals `0`, whereas omitting the factor `J_{00}` inside `sin(2γ J_{00})`
yields `-2 ≠ 0`. -/
theorem appendixA_vertex_expectation_unscaled_sin_counterexample :
    appendixAK2Graph.graph.Connected ∧
      0 < appendixAK2Graph.weights 0 1 ∧
      QuantumInformation.expectationValue (isingVertexTermOp appendixAK2Graph 0)
          (QuantumInformation.qaoaLayer (graphIsingPotential appendixAK2Graph)
            (Real.pi / 4) (Real.pi / 4) QuantumInformation.plusState) = 0 ∧
      appendixAK2Graph.weights 0 0 * Real.sin (2 * (Real.pi / 4)) *
          Real.sin (2 * (Real.pi / 4)) *
          (∏ k ∈ appendixAK2Graph.graph.neighborFinset 0,
            Real.cos (2 * (Real.pi / 4) * appendixAK2Graph.weights 0 k)) = -2 ∧
      QuantumInformation.expectationValue (isingVertexTermOp appendixAK2Graph 0)
          (QuantumInformation.qaoaLayer (graphIsingPotential appendixAK2Graph)
            (Real.pi / 4) (Real.pi / 4) QuantumInformation.plusState) ≠
        appendixAK2Graph.weights 0 0 * Real.sin (2 * (Real.pi / 4)) *
          Real.sin (2 * (Real.pi / 4)) *
          (∏ k ∈ appendixAK2Graph.graph.neighborFinset 0,
            Real.cos (2 * (Real.pi / 4) * appendixAK2Graph.weights 0 k)) := by
  have hw00 : appendixAK2Graph.weights 0 0 = 2 := by simp [appendixAK2Graph]
  have hw01 : appendixAK2Graph.weights 0 1 = 2 := by simp [appendixAK2Graph]
  have hnbhd : appendixAK2Graph.graph.neighborFinset 0 = {1} := by decide
  have hhalf : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hpi : 2 * (Real.pi / 4) * (2 : ℝ) = Real.pi := by ring
  have hexp :
      QuantumInformation.expectationValue (isingVertexTermOp appendixAK2Graph 0)
        (QuantumInformation.qaoaLayer (graphIsingPotential appendixAK2Graph)
          (Real.pi / 4) (Real.pi / 4) QuantumInformation.plusState) = 0 := by
    rw [expectationValue_isingVertexTermOp_qaoaLayer_plusState, hw00, hpi, Real.sin_pi]
    ring
  have hunscaled :
      appendixAK2Graph.weights 0 0 * Real.sin (2 * (Real.pi / 4)) *
        Real.sin (2 * (Real.pi / 4)) *
        (∏ k ∈ appendixAK2Graph.graph.neighborFinset 0,
          Real.cos (2 * (Real.pi / 4) * appendixAK2Graph.weights 0 k)) = -2 := by
    rw [hw00, hnbhd, Finset.prod_singleton, hw01, hpi, hhalf, Real.sin_pi_div_two, Real.cos_pi]
    ring
  refine ⟨appendixAK2Graph_connected, by linarith, hexp, hunscaled, ?_⟩
  rw [hexp, hunscaled]
  norm_num

/-- Connected `2`-vertex unit-weight complete graph `K_2` with unit diagonal fields
`J_{00} = J_{11} = J_{01} = 1`. -/
def appendixAEdgeK2Graph : WeightedSimpleGraph (Fin 2) where
  graph := ⊤
  weights := Matrix.of fun _ _ ↦ 1
  isSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  eq_zero_of_not_adj _ _ hne hnadj := (hnadj hne).elim

@[simp]
theorem appendixAEdgeK2Graph_graph : appendixAEdgeK2Graph.graph = ⊤ := rfl

/-- Computable decidability of adjacency in `appendixAEdgeK2Graph.graph`. -/
instance instDecidableRelAppendixAEdgeK2GraphAdj :
    DecidableRel appendixAEdgeK2Graph.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- The underlying graph of `appendixAEdgeK2Graph` (`K_2`) is connected. -/
theorem appendixAEdgeK2Graph_connected : appendixAEdgeK2Graph.graph.Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  by_cases huv : u = v
  · subst huv; exact .rfl
  · exact SimpleGraph.Adj.reachable huv

/-- On the connected weighted graph `appendixAEdgeK2Graph` at angles `γ = π / 4` and `β = π / 4`,
the quantum expectation `<C_{01}>` equals `1`, whereas omitting `k ≠ j` and `k ≠ i` in the
exclusive-neighbor products `N(i) \ N(j)` and `N(j) \ N(i)` yields `0 ≠ 1`. -/
theorem appendixA_edge_unpunctured_sdiff_counterexample :
    appendixAEdgeK2Graph.graph.Connected ∧
      0 < appendixAEdgeK2Graph.weights 0 1 ∧
      QuantumInformation.expectationValue (isingEdgeTermOp appendixAEdgeK2Graph 0 1)
          (QuantumInformation.qaoaLayer (graphIsingPotential appendixAEdgeK2Graph)
            (Real.pi / 4) (Real.pi / 4) QuantumInformation.plusState) = 1 ∧
      (∏ k ∈ appendixAEdgeK2Graph.graph.neighborFinset 0 \
            appendixAEdgeK2Graph.graph.neighborFinset 1,
          Real.cos (2 * (Real.pi / 4) * appendixAEdgeK2Graph.weights 0 k)) = 0 := by
  have hw : ∀ i j : Fin 2, appendixAEdgeK2Graph.weights i j = 1 := fun _ _ ↦ rfl
  have hpunc0 : appendixAEdgeK2Graph.graph.neighborFinset 0 \
      insert 1 (appendixAEdgeK2Graph.graph.neighborFinset 1) = ∅ := by decide
  have hpunc1 : appendixAEdgeK2Graph.graph.neighborFinset 1 \
      insert 0 (appendixAEdgeK2Graph.graph.neighborFinset 0) = ∅ := by decide
  have hinter : appendixAEdgeK2Graph.graph.neighborFinset 0 ∩
      appendixAEdgeK2Graph.graph.neighborFinset 1 = ∅ := by decide
  have hsdiff0 : appendixAEdgeK2Graph.graph.neighborFinset 0 \
      appendixAEdgeK2Graph.graph.neighborFinset 1 = {1} := by decide
  have h4 : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
  have h2 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hsum : Real.pi / 2 * ((1 : ℝ) + 1) = Real.pi := by ring
  have hexp :
      QuantumInformation.expectationValue (isingEdgeTermOp appendixAEdgeK2Graph 0 1)
        (QuantumInformation.qaoaLayer (graphIsingPotential appendixAEdgeK2Graph)
          (Real.pi / 4) (Real.pi / 4) QuantumInformation.plusState) = 1 := by
    rw [expectationValue_isingEdgeTermOp_qaoaLayer_plusState _ _ _ (by decide : (0 : Fin 2) ≠ 1)]
    simp only [hw, hpunc0, hpunc1, hinter, Finset.prod_empty, h4, h2, hsum, sub_self, mul_zero,
      Real.sin_pi, Real.sin_pi_div_two, Real.cos_pi, Real.cos_zero]
    norm_num
  have hunpunc :
      (∏ k ∈ appendixAEdgeK2Graph.graph.neighborFinset 0 \
            appendixAEdgeK2Graph.graph.neighborFinset 1,
          Real.cos (2 * (Real.pi / 4) * appendixAEdgeK2Graph.weights 0 k)) = 0 := by
    rw [hsdiff0, Finset.prod_singleton, hw, mul_one, h2, Real.cos_pi_div_two]
  exact ⟨appendixAEdgeK2Graph_connected, by rw [hw]; norm_num, hexp, hunpunc⟩

end IsingExpectation

end Papers.arxiv_2306_00494
