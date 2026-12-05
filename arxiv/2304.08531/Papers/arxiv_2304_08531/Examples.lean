module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08531.CircuitGraph
public import Papers.arxiv_2304_08531.SymplecticMechanics
public import Papers.arxiv_2304_08531.Quantization
public import Papers.arxiv_2304_08531.CanonicalReduction
public import Papers.arxiv_2304_08531.FiniteCircuits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Worked Superconducting Circuit Benchmarks (Sections 1.1, 2.5, 4.1–4.2, Appendix B)

This module formalizes worked circuit benchmarks from Section 1.1, Section 2.5
(`\label{sec:tree}`), Sections 4.1–4.2 (`\label{sec:examples}`), and Appendix B
(`\label{app:noether}`) of Andrew Osborne, Trevyn Larson, Sarah Jones, Ray W. Simmonds, András
Gyenis, and Andrew Lucas, *"Symplectic geometry and circuit quantization"* (`arXiv:2304.08531v1`),
under standard Lean axioms, together with compiling counterexamples for the Appendix A.1
cyclomatic cycle-count discrepancy (`tripleCapIndCircuit_cycles_erratum`) and the Appendix B
matrix sign discrepancy (`seriesCapInd_eqB2_sign_erratum`). Finite-graph constructors live in
`Papers.«arxiv-2304.08531».FiniteCircuits`; Sections 4.3–4.6 are formalized in
`Papers.«arxiv-2304.08531».Benchmarks`.

## Main declarations

* Section 1.1 (`parallelCapIndCircuit`): parallel $C_1$–$C_2$–$L$ circuit, capacitive loop
  constraint $q_0/C_1 - q_1/C_2 = 0$, spanning-tree reduction, and reduced Hamiltonian.
* Section 2.5 (`fig2Circuit_forest_witness`): explicit capacitive spanning forests $\mathcal{F}_1$
  and $\mathcal{F}_2$ for `fig2Circuit` and verification of Eqs. (2.41)–(2.43).
* Section 4.1 (`seriesInductorQpsCircuit`, `seriesCapJjCircuit`) and Appendix B
  (`seriesCapIndCircuit`, `seriesCapIndQuantumHamiltonian`): inductively shunted island reduction,
  capacitively shunted island Noether reduction, and 2-mode Schwartz-space quantum Hamiltonian.
* Section 4.2 (`dualmonCircuit`): dualmon qubit circuit and reduced Hamiltonian.
* Appendix A.1, Corollary 9 erratum witness (`tripleCapIndCircuit`,
  `tripleCapIndCircuit_invariants`, `tripleCapIndCircuit_cycles_erratum`): connected circuit
  demonstrating $|\Delta_C| > b_1(C)$ when parallel capacitive cycles are present.

## Source correspondence

* Section 1.1, Eqs. (1.1)–(1.3): `parallelCapIndCircuit`, `parallelCapIndCircuit_invariants`,
  `parallelCapIndCircuit_forest_coords`, `parallelCapIndCircuit_loop_constraint`,
  `parallelCapIndCircuit_hamiltonian_reduction`.
* Section 2.5, Fig. 2 & Fig. 4, Eqs. (2.41)–(2.43): `fig2Forest₁`, `fig2Forest₂`,
  `fig2Forest₁_isSpanningForest`, `fig2Forest₂_isSpanningForest`, `fig2Circuit_forest_witness`.
* Section 4.1, Example 1, Fig. 5a, Eqs. (4.1)–(4.7): `seriesInductorQpsCircuit`,
  `seriesInductorQpsCircuit_invariants`, `seriesInductorQpsCircuit_right_null_constraint`,
  `seriesInductorQpsCircuit_right_null_of_eom`, `seriesInductorQpsCircuit_hamiltonian_reduction`.
* Section 4.1, Example 2, Fig. 5b, Eqs. (4.8)–(4.14): `seriesCapJjCircuit`,
  `seriesCapJjCircuit_invariants`, `seriesCapJjCircuit_two_mode_lagrangian`,
  `seriesCapJjCircuit_noether_reduction`.
* Appendix B (`\label{app:noether}`), Eqs. (B1)–(B4): `seriesCapIndCircuit`,
  `seriesCapIndQuantumHamiltonian`, `seriesCapIndQuantumHamiltonian_apply`,
  `seriesCapInd_eqB2_sign_erratum`.
* Section 4.2, Fig. 6a, Eqs. (4.15)–(4.19): `dualmonCircuit`, `dualmonCircuit_invariants`,
  `dualmonCircuit_capIncidenceMatrix`, `dualmonCircuit_hamiltonian_reduction`.
* Appendix A.1, Corollary 9 (`main-long.tex`, lines 1051–1063): `tripleCapIndCircuit`,
  `tripleCapIndCircuit_invariants`, `tripleCapIndCircuit_cycles_erratum`.
-/

@[expose] public section

open Set Function Matrix
open scoped Graph

namespace Papers.arxiv_2304_08531

/-! ### Section 1.1: Parallel Capacitors and Inductor (`parallelCapIndCircuit`) -/

section Section1_1

/-- Tail incidence map for the two-node parallel $C_1$–$C_2$–$L$ circuit. -/
def parallelCapIndTail : Fin 3 → Fin 2 := fun _ ↦ 0

/-- Head incidence map for the two-node parallel $C_1$–$C_2$–$L$ circuit. -/
def parallelCapIndHead : Fin 3 → Fin 2 := fun _ ↦ 1

/-- Connectedness of the parallel $C_1$–$C_2$–$L$ multigraph. -/
theorem parallelCapIndGraph_connected :
    (finCircuitGraph parallelCapIndTail parallelCapIndHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (G := finCircuitGraph parallelCapIndTail parallelCapIndHead)
      (e := 0) (Or.inl ⟨rfl, rfl⟩)

/-- Two-node, three-branch circuit with two parallel capacitive branches (`0 → 1` with $C_1, C_2$)
and one parallel inductive branch (`0 → 1` with $L$). -/
def parallelCapIndCircuit : Circuit (Fin 2) (Fin 3) :=
  finCircuit parallelCapIndTail parallelCapIndHead {e : Fin 3 | e.1 < 2}
    parallelCapIndGraph_connected

/-- `Fintype` instance on vertices of `parallelCapIndCircuit.graph`. -/
instance instFintypeVertexParallelCapIndCircuit : Fintype V(parallelCapIndCircuit.graph) :=
  Fintype.ofEquiv (Fin 2) (Equiv.Set.univ (Fin 2)).symm

/-- `Fintype` instance on edges of `parallelCapIndCircuit.graph`. -/
instance instFintypeEdgeParallelCapIndCircuit : Fintype E(parallelCapIndCircuit.graph) :=
  Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm

/-- Equivalence `Fin 2 ≃ E(parallelCapIndCircuit.capSubgraph)`. -/
def parallelCapIndCapEdgeEquiv : Fin 2 ≃ E(parallelCapIndCircuit.capSubgraph) :=
  finCapEdgeEquivLt parallelCapIndTail parallelCapIndHead (by decide) parallelCapIndGraph_connected

/-- Equivalence `Fin 2 ≃ V(parallelCapIndCircuit.capSubgraph)`. -/
def parallelCapIndVertEquiv : Fin 2 ≃ V(parallelCapIndCircuit.capSubgraph) :=
  finCapVertEquiv parallelCapIndTail parallelCapIndHead {e : Fin 3 | e.1 < 2}
    parallelCapIndGraph_connected

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 1 \\ -1 & 1 \end{pmatrix}$ of
`parallelCapIndCircuit`. -/
theorem parallelCapIndCircuit_capIncidenceMatrix :
    (parallelCapIndCircuit.capIncidenceMatrix ℝ).submatrix
        parallelCapIndCapEdgeEquiv parallelCapIndVertEquiv =
      !![(-1 : ℝ), 1; -1, 1] := by
  refine finCircuit_capIncidenceMatrix_eq parallelCapIndTail parallelCapIndHead
    {e : Fin 3 | e.1 < 2} parallelCapIndGraph_connected (fun i ↦ ⟨i.1, by omega⟩)
    parallelCapIndCapEdgeEquiv (fun _ ↦ rfl) parallelCapIndVertEquiv (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i <;> fin_cases v <;> norm_num [parallelCapIndHead, parallelCapIndTail]

/-- Topological invariants of `parallelCapIndCircuit`: $|\Gamma_I| = 1$,
$\mathrm{rank}(\Omega) = 1$, $b_1(C) = 1$, $g = 1$, and $|\Gamma_C| = 1$. -/
theorem parallelCapIndCircuit_invariants :
    Fintype.card parallelCapIndCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (parallelCapIndCircuit.capIncidenceMatrix ℝ) = 1 ∧
      parallelCapIndCircuit.capCycleRank = 1 ∧
      parallelCapIndCircuit.capGenus = 1 ∧
      Fintype.card parallelCapIndCircuit.capShuntedIslands = 1 := by
  refine finCircuit_invariants_of_single_islands parallelCapIndCircuit rfl
    parallelCapIndCapEdgeEquiv 0 (fun z ↦ ?_) 0 (fun z ↦ ?_) (by decide) (by decide)
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (e := 0) ⟨(parallelCapIndCapEdgeEquiv 0).2.2, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (e := 2)
        ⟨(finCircuit_indEdges_iff parallelCapIndTail parallelCapIndHead {e : Fin 3 | e.1 < 2}
          parallelCapIndGraph_connected 2).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩

/-- Capacitive spanning tree $\mathcal{T} = \{e_0\}$ of `parallelCapIndCircuit`. -/
def parallelCapIndTree : Graph (Fin 2) (Fin 3) :=
  parallelCapIndCircuit.capSubgraph.restrict {0}

/-- `Fintype` instance on edges of `parallelCapIndTree`. -/
noncomputable instance instFintypeEdgeParallelCapIndTree : Fintype E(parallelCapIndTree) :=
  instFintypeEdgeSetRestrict parallelCapIndCircuit.capSubgraph {0}

/-- Proof that `parallelCapIndTree` is a spanning forest of `parallelCapIndCircuit.capSubgraph`. -/
theorem parallelCapIndTree_isSpanningForest :
    parallelCapIndTree.IsSpanningForest parallelCapIndCircuit.capSubgraph := by
  have heEq : E(parallelCapIndTree) ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, ⟨⟨trivial, by change (0 : Fin 3).1 < 2; decide⟩, Set.mem_singleton 0⟩⟩
      left_inv := fun ⟨e, he⟩ ↦ by have h0 : e = 0 := Set.mem_singleton_iff.mp he.2; subst h0; rfl
      right_inv := fun i ↦ by fin_cases i; rfl }
  refine isSpanningForest_restrict_of_bucket parallelCapIndCircuit.capSubgraph
    parallelCapIndCircuit.vertexSet_capSubgraph {0}
    (by change Fintype.card E(parallelCapIndTree) + 1 = 2
        rw [Fintype.card_congr heEq, Fintype.card_fin])
    (fun _ ↦ 0) (fun _ ↦ 0)
    (fun i ↦ by fin_cases i; rfl) (reach_all_of_root _ 0 fun z ↦ ?_)
    (reach_all_of_root _ 0 fun z ↦ ?_)
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (e := 0)
        ⟨Set.mem_singleton 0, by change (0 : Fin 3).1 < 2; decide, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (e := 0) ⟨(parallelCapIndCapEdgeEquiv 0).2.2, Or.inl ⟨rfl, rfl⟩⟩

/-- Spanning-tree coordinates $Q = q_0 + q_1$ and $\Phi = \varphi_1 - \varphi_0$ on
`parallelCapIndTree`. -/
theorem parallelCapIndCircuit_forest_coords (q : E(parallelCapIndCircuit.capSubgraph) → ℝ)
    (φ : V(parallelCapIndCircuit.capSubgraph) → ℝ) :
    let f₀ : E(parallelCapIndTree) :=
      ⟨0, ⟨⟨trivial, by change (0 : Fin 3).1 < 2; decide⟩, Set.mem_singleton 0⟩⟩
    forestCharges parallelCapIndCircuit parallelCapIndTree_isSpanningForest q f₀ =
        q (parallelCapIndCapEdgeEquiv 0) + q (parallelCapIndCapEdgeEquiv 1) ∧
      forestFluxes parallelCapIndCircuit parallelCapIndTree_isSpanningForest φ f₀ =
        φ (parallelCapIndVertEquiv 1) - φ (parallelCapIndVertEquiv 0) := by
  intro f₀
  constructor
  · rw [forestCharges_apply, ← Fintype.sum_equiv parallelCapIndCapEdgeEquiv _ _ (fun _ ↦ rfl),
      Fin.sum_univ_two]
    have hK0 : fundPathMatrix parallelCapIndCircuit parallelCapIndTree_isSpanningForest
        (parallelCapIndCapEdgeEquiv 0) f₀ = 1 :=
      fundPathMatrix_self_forest parallelCapIndCircuit parallelCapIndTree_isSpanningForest
        (parallelCapIndCapEdgeEquiv 0) f₀ rfl
    have hK1 : fundPathMatrix parallelCapIndCircuit parallelCapIndTree_isSpanningForest
        (parallelCapIndCapEdgeEquiv 1) f₀ = 1 := by
      have ht : (parallelCapIndCircuit.capOrientation.tail
          (parallelCapIndCapEdgeEquiv 1) : Fin 2) = 0 := by rw [capOrientation_coe_tail]; rfl
      have hh : (parallelCapIndCircuit.capOrientation.head
          (parallelCapIndCapEdgeEquiv 1) : Fin 2) = 1 := by rw [capOrientation_coe_head]; rfl
      have hdir : (parallelCapIndCircuit.capOrientation.tail
          ⟨f₀.1, parallelCapIndTree_isSpanningForest.le.edgeSet_mono f₀.2⟩ : Fin 2) =
          (parallelCapIndCircuit.capOrientation.tail (parallelCapIndCapEdgeEquiv 1) : Fin 2) := by
        rw [ht, capOrientation_coe_tail]; rfl
      have hne1 : (parallelCapIndCircuit.capOrientation.tail
          (parallelCapIndCapEdgeEquiv 1) : Fin 2) ≠
          (parallelCapIndCircuit.capOrientation.head
          (parallelCapIndCapEdgeEquiv 1) : Fin 2) := by rw [ht, hh]; decide
      refine fundPathMatrix_eq_one_of_parallel_link parallelCapIndCircuit
        parallelCapIndTree_isSpanningForest (parallelCapIndCapEdgeEquiv 1) f₀ ?_ hne1 hdir
      rw [ht, hh]
      exact ⟨Set.mem_singleton 0, by change (0 : Fin 3).1 < 2; decide, Or.inl ⟨rfl, rfl⟩⟩
    change (fundPathMatrix parallelCapIndCircuit parallelCapIndTree_isSpanningForest
        (parallelCapIndCapEdgeEquiv 0) f₀ : ℝ) * q (parallelCapIndCapEdgeEquiv 0) +
      (fundPathMatrix parallelCapIndCircuit parallelCapIndTree_isSpanningForest
        (parallelCapIndCapEdgeEquiv 1) f₀ : ℝ) * q (parallelCapIndCapEdgeEquiv 1) = _
    rw [hK0, hK1]; simp
  · rw [forestFluxes_apply]
    have ht : parallelCapIndCircuit.capOrientation.tail
        ⟨f₀.1, parallelCapIndTree_isSpanningForest.le.edgeSet_mono f₀.2⟩ =
        parallelCapIndVertEquiv 0 := Subtype.ext (by rw [capOrientation_coe_tail]; rfl)
    have hh : parallelCapIndCircuit.capOrientation.head
        ⟨f₀.1, parallelCapIndTree_isSpanningForest.le.edgeSet_mono f₀.2⟩ =
        parallelCapIndVertEquiv 1 := Subtype.ext (by rw [capOrientation_coe_head]; rfl)
    rw [hh, ht]

/-- Capacitive loop voltage constraint $q_0 / C_1 - q_1 / C_2 = 0$ for `parallelCapIndCircuit`. -/
theorem parallelCapIndCircuit_loop_constraint {C₁ C₂ : ℝ} (q : Fin 2 → ℝ) (φ_dot : Fin 2 → ℝ)
    (heom : ∀ e : Fin 2,
      ((finIncidenceMatrix parallelCapIndTail parallelCapIndHead).submatrix
        (fun i : Fin 2 ↦ (⟨i.1, by omega⟩ : Fin 3)) id *ᵥ φ_dot) e = q e / (![C₁, C₂] e)) :
    q 0 / C₁ - q 1 / C₂ = 0 := by
  let A := finIncidenceMatrix parallelCapIndTail parallelCapIndHead
  let capIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1, by omega⟩
  let l : Fin 2 → ℝ := ![1, -1]
  have hl : l ᵥ* (A.submatrix capIdx id) = 0 := by
    ext v; fin_cases v <;> simp [l, A, capIdx, finIncidenceMatrix_apply, Matrix.vecMul,
      dotProduct, parallelCapIndTail, parallelCapIndHead]
  have hcon := left_null_constraint hl heom
  rw [Fin.sum_univ_two] at hcon; simpa [l, sub_eq_add_neg] using hcon

/-- Reduced Hamiltonian $H = \frac{Q^2}{2(C_1 + C_2)} + \frac{\Phi^2}{2L}$ and Lagrangian
reduction for `parallelCapIndCircuit`. -/
theorem parallelCapIndCircuit_hamiltonian_reduction {C₁ C₂ L : ℝ}
    (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (hsum : C₁ + C₂ ≠ 0)
    (q : Fin 2 → ℝ) (φ φ_dot : Fin 2 → ℝ) (hloop : q 0 / C₁ - q 1 / C₂ = 0) :
    let A := finIncidenceMatrix parallelCapIndTail parallelCapIndHead
    let capIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1, by omega⟩
    let indIdx : Unit → Fin 3 := fun _ ↦ 2
    let Q := q 0 + q 1
    let Φ := φ 1 - φ 0
    totalCircuitEnergy A indIdx
        (fun i x ↦ linearCapEnergy (![C₁, C₂] i) x) (fun _ x ↦ linearIndEnergy L x) q φ =
      Q ^ 2 / (2 * (C₁ + C₂)) + Φ ^ 2 / (2 * L) ∧
    circuitLagrangian A capIdx indIdx
        (fun i x ↦ linearCapEnergy (![C₁, C₂] i) x) (fun _ x ↦ linearIndEnergy L x) q φ φ_dot =
      Q * (φ_dot 1 - φ_dot 0) - (Q ^ 2 / (2 * (C₁ + C₂)) + Φ ^ 2 / (2 * L)) := by
  intro A capIdx indIdx Q Φ
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, Q₀ = q 0 + q 1 := ⟨_, rfl⟩
  have h1 : q 0 * C₂ = q 1 * C₁ := by have h' := hloop; field_simp at h'; linarith
  have hq0 : q 0 = C₁ * Q₀ / (C₁ + C₂) := by rw [hQ₀]; field_simp; linarith
  have hq1 : q 1 = C₂ * Q₀ / (C₁ + C₂) := by rw [hQ₀]; field_simp; linarith
  have hind : (A *ᵥ φ) 2 = φ 1 - φ 0 := by rw [finIncidenceMatrix_mulVec_eq]; rfl
  have hcap_sum : linearCapEnergy C₁ (q 0) + linearCapEnergy C₂ (q 1) =
      (q 0 + q 1) ^ 2 / (2 * (C₁ + C₂)) := by
    rw [← hQ₀, linearCapEnergy_def, linearCapEnergy_def, hq0, hq1]; simp only [div_pow]; field_simp
  have hetot : totalCircuitEnergy A indIdx
      (fun i x ↦ linearCapEnergy (![C₁, C₂] i) x) (fun _ x ↦ linearIndEnergy L x) q φ =
      Q ^ 2 / (2 * (C₁ + C₂)) + Φ ^ 2 / (2 * L) := by
    simp only [totalCircuitEnergy_def, Fintype.sum_unique, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, indIdx, hind,
      linearIndEnergy_def, hcap_sum, Q, Φ]
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) = Q * (φ_dot 1 - φ_dot 0) := by
    rw [dotProduct_submatrix_finIncidenceMatrix_mulVec, Fin.sum_univ_two]
    simp only [parallelCapIndHead, parallelCapIndTail, Q]; ring
  refine ⟨hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

end Section1_1

/-! ### Section 2.5: Spanning-Forest Witness on the Six-Node Benchmark Circuit -/

section Section2_5

/-- First capacitive spanning forest $\mathcal{F}_1 = \{e_0, e_1, e_2\}$ of
`fig2Circuit.capSubgraph`. -/
def fig2Forest₁ : Graph (Fin 6) (Fin 8) :=
  fig2Circuit.capSubgraph.restrict {0, 1, 2}

/-- Second capacitive spanning forest $\mathcal{F}_2 = \{e_0, e_1, e_3\}$ of
`fig2Circuit.capSubgraph`. -/
def fig2Forest₂ : Graph (Fin 6) (Fin 8) :=
  fig2Circuit.capSubgraph.restrict {0, 1, 3}

/-- `Fintype` instance on edges of `fig2Forest₁`. -/
noncomputable instance instFintypeEdgeFig2Forest₁ : Fintype E(fig2Forest₁) :=
  instFintypeEdgeSetRestrict fig2Circuit.capSubgraph {0, 1, 2}

/-- `Fintype` instance on edges of `fig2Forest₂`. -/
noncomputable instance instFintypeEdgeFig2Forest₂ : Fintype E(fig2Forest₂) :=
  instFintypeEdgeSetRestrict fig2Circuit.capSubgraph {0, 1, 3}

private def fig2BucketEx (x : Fin 6) : Fin 3 :=
  if x.1 < 3 then 0 else if x.1 < 5 then 1 else 2

private def fig2RepEx : Fin 3 → Fin 6 := ![0, 3, 5]

private lemma fig2_reach_of_sub {H : Graph (Fin 6) (Fin 8)} (hV : V(H) = Set.univ)
    (hr01 : H.Reachable 0 1) (hr12 : H.Reachable 1 2) (hr34 : H.Reachable 3 4)
    (hstep : ∀ u w e, H.IsLink e u w → fig2BucketEx u = fig2BucketEx w)
    (a b : Fin 6) : H.Reachable a b ↔ fig2BucketEx a = fig2BucketEx b := by
  refine ⟨fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons u w z e he p ih => exact (hstep u w e he).trans ih
  · have hr01' : H.Reachable ⟨0, by decide⟩ ⟨1, by decide⟩ := hr01
    have hr12' : H.Reachable ⟨1, by decide⟩ ⟨2, by decide⟩ := hr12
    have hr34' : H.Reachable ⟨3, by decide⟩ ⟨4, by decide⟩ := hr34
    fin_cases a <;> fin_cases b
    all_goals
      simp only [fig2BucketEx] at hb
      first | exact absurd hb (by decide)
            | exact Graph.Reachable.refl (by rw [hV]; trivial)
            | exact hr01' | exact hr01'.symm | exact hr12' | exact hr12'.symm
            | exact hr01'.trans hr12' | exact (hr01'.trans hr12').symm
            | exact hr34' | exact hr34'.symm

/-- Membership in `fig2Circuit.capEdges` from index `< 4`. -/
theorem fig2Circuit_mem_capEdges {e : Fin 8} (h : e.1 < 4) : e ∈ fig2Circuit.capEdges := h

private lemma fig2CapSubgraph_reach (a b : Fin 6) :
    fig2Circuit.capSubgraph.Reachable a b ↔ fig2BucketEx a = fig2BucketEx b := by
  refine fig2_reach_of_sub fig2Circuit.vertexSet_capSubgraph
    (Graph.IsLink.reachable (e := 0) ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩)
    (Graph.IsLink.reachable (e := 1) ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩)
    (Graph.IsLink.reachable (e := 2) ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩)
    (fun u w e he ↦ ?_) a b
  have hcap : e.1 < 4 ∧ ((u = fig2Tail e ∧ w = fig2Head e) ∨ (u = fig2Head e ∧ w = fig2Tail e)) :=
    he
  fin_cases e
  all_goals first | exact absurd hcap.1 (by decide)
                  | (rcases hcap.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private lemma fig2Forest_reach (e3 : Fin 8) (he3 : e3 = 2 ∨ e3 = 3) (a b : Fin 6) :
    (fig2Circuit.capSubgraph.restrict ({0, 1, e3} : Set (Fin 8))).Reachable a b ↔
      fig2BucketEx a = fig2BucketEx b := by
  let F := fig2Circuit.capSubgraph.restrict ({0, 1, e3} : Set (Fin 8))
  refine fig2_reach_of_sub
    (by dsimp [F]; rw [Graph.vertexSet_restrict, fig2Circuit.vertexSet_capSubgraph]; rfl)
    (Graph.IsLink.reachable (G := F) (e := 0)
      ⟨by simp, ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩)
    (Graph.IsLink.reachable (G := F) (e := 1)
      ⟨by simp, ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩)
    (Graph.IsLink.reachable (G := F) (e := e3)
      ⟨by simp, by rcases he3 with rfl | rfl <;>
        exact ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩)
    (fun u w e he ↦ ?_) a b
  have he_mem : e = 0 ∨ e = 1 ∨ e = e3 := by simpa using he.1
  have hlink : (u = fig2Tail e ∧ w = fig2Head e) ∨ (u = fig2Head e ∧ w = fig2Tail e) := he.2.2
  rcases he_mem with rfl | rfl | rfl
  · rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases he3 with rfl | rfl <;> (rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

/-- `fig2Forest₁` ($\{e_0, e_1, e_2\}$) is a spanning forest of `fig2Circuit.capSubgraph`. -/
theorem fig2Forest₁_isSpanningForest :
    fig2Forest₁.IsSpanningForest fig2Circuit.capSubgraph := by
  have heEq : E(fig2Forest₁) ≃ Fin 3 :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, by
        have hm : e ∈ ({0, 1, 2} : Set (Fin 8)) := he.2; fin_cases e <;> simp_all⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩,
        ⟨⟨trivial, fig2Circuit_mem_capEdges (Nat.lt_trans i.2 (by decide))⟩,
          by fin_cases i <;> decide⟩⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        have hm : e ∈ ({0, 1, 2} : Set (Fin 8)) := he.2; fin_cases e <;> simp_all
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  exact isSpanningForest_restrict_of_bucket fig2Circuit.capSubgraph
    fig2Circuit.vertexSet_capSubgraph {0, 1, 2}
    (by change Fintype.card E(fig2Forest₁) + 3 = 6
        rw [Fintype.card_congr heEq, Fintype.card_fin])
    fig2BucketEx fig2RepEx (fun i ↦ by fin_cases i <;> decide)
    (fig2Forest_reach 2 (Or.inl rfl)) fig2CapSubgraph_reach

/-- `fig2Forest₂` ($\{e_0, e_1, e_3\}$) is a spanning forest of `fig2Circuit.capSubgraph`. -/
theorem fig2Forest₂_isSpanningForest :
    fig2Forest₂.IsSpanningForest fig2Circuit.capSubgraph := by
  have heEq : E(fig2Forest₂) ≃ Fin 3 :=
    { toFun := fun e ↦ if e.1 = 0 then 0 else if e.1 = 1 then 1 else 2
      invFun := fun
        | 0 => ⟨0, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩
        | 1 => ⟨1, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩
        | 2 => ⟨3, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        have hm : e ∈ ({0, 1, 3} : Set (Fin 8)) := he.2; fin_cases e <;> simp_all
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  exact isSpanningForest_restrict_of_bucket fig2Circuit.capSubgraph
    fig2Circuit.vertexSet_capSubgraph {0, 1, 3}
    (by change Fintype.card E(fig2Forest₂) + 3 = 6
        rw [Fintype.card_congr heEq, Fintype.card_fin])
    fig2BucketEx fig2RepEx (fun i ↦ by fin_cases i <;> decide)
    (fig2Forest_reach 3 (Or.inr rfl)) fig2CapSubgraph_reach

/-- Spanning-forest witness on `fig2Circuit`: both $\mathcal{F}_1 = \{0, 1, 2\}$ and
$\mathcal{F}_2 = \{0, 1, 3\}$ are spanning forests of `fig2Circuit.capSubgraph`, on
$\mathcal{F}_1$ we have $Q_{e_2} = q_{e_2} + q_{e_3}$ and $\Phi_{e_2} = \varphi_{v_4} -
\varphi_{v_3}$, and the kinetic pairing matches the spanning-forest pairing. -/
theorem fig2Circuit_forest_witness (q : E(fig2Circuit.capSubgraph) → ℝ)
    (φ φ_dot : V(fig2Circuit.capSubgraph) → ℝ) :
    fig2Forest₁.IsSpanningForest fig2Circuit.capSubgraph ∧
      fig2Forest₂.IsSpanningForest fig2Circuit.capSubgraph ∧
      forestCharges fig2Circuit fig2Forest₁_isSpanningForest q
          ⟨2, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩ =
        q ⟨2, ⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩⟩ +
          q ⟨3, ⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩⟩ ∧
      forestFluxes fig2Circuit fig2Forest₁_isSpanningForest φ
          ⟨2, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩ =
        φ ⟨4, trivial⟩ - φ ⟨3, trivial⟩ ∧
      q ⬝ᵥ (fig2Circuit.capIncidenceMatrix ℝ *ᵥ φ_dot) =
        forestCharges fig2Circuit fig2Forest₁_isSpanningForest q ⬝ᵥ
          forestFluxes fig2Circuit fig2Forest₁_isSpanningForest φ_dot := by
  let eCap : Fin 4 ≃ E(fig2Circuit.capSubgraph) :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, ⟨trivial, fig2Circuit_mem_capEdges i.2⟩⟩
      invFun := fun e ↦ ⟨e.1.1, e.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let f₀ : E(fig2Forest₁) := ⟨0, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩
  let f₁ : E(fig2Forest₁) := ⟨1, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩
  let f₂ : E(fig2Forest₁) := ⟨2, ⟨⟨trivial, fig2Circuit_mem_capEdges (by decide)⟩, by decide⟩⟩
  have hK0 : fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 0) f₂ = 0 :=
    fundPathMatrix_ne_forest fig2Circuit fig2Forest₁_isSpanningForest (eCap 0) f₀ f₂ rfl
      (by decide)
  have hK1 : fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 1) f₂ = 0 :=
    fundPathMatrix_ne_forest fig2Circuit fig2Forest₁_isSpanningForest (eCap 1) f₁ f₂ rfl
      (by decide)
  have hK2 : fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 2) f₂ = 1 :=
    fundPathMatrix_self_forest fig2Circuit fig2Forest₁_isSpanningForest (eCap 2) f₂ rfl
  have hK3 : fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 3) f₂ = 1 := by
    have ht : (fig2Circuit.capOrientation.tail (eCap 3) : Fin 6) = 3 := by
      rw [capOrientation_coe_tail]; rfl
    have hh : (fig2Circuit.capOrientation.head (eCap 3) : Fin 6) = 4 := by
      rw [capOrientation_coe_head]; rfl
    have hdir : (fig2Circuit.capOrientation.tail
        ⟨f₂.1, fig2Forest₁_isSpanningForest.le.edgeSet_mono f₂.2⟩ : Fin 6) =
        (fig2Circuit.capOrientation.tail (eCap 3) : Fin 6) := by
      rw [ht, capOrientation_coe_tail]; rfl
    have hne3 : (fig2Circuit.capOrientation.tail (eCap 3) : Fin 6) ≠
        (fig2Circuit.capOrientation.head (eCap 3) : Fin 6) := by rw [ht, hh]; decide
    refine fundPathMatrix_eq_one_of_parallel_link fig2Circuit fig2Forest₁_isSpanningForest
      (eCap 3) f₂ ?_ hne3 hdir
    rw [ht, hh]
    exact ⟨by decide, ⟨fig2Circuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩
  refine ⟨fig2Forest₁_isSpanningForest, fig2Forest₂_isSpanningForest, ?_, ?_,
    dotProduct_capIncidenceMatrix_mulVec_eq_forest fig2Circuit fig2Forest₁_isSpanningForest q φ_dot⟩
  · rw [forestCharges_apply, ← Fintype.sum_equiv eCap _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
    change (fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 0) f₂ : ℝ) * q (eCap 0) +
      (fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 1) f₂ : ℝ) * q (eCap 1) +
      (fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 2) f₂ : ℝ) * q (eCap 2) +
      (fundPathMatrix fig2Circuit fig2Forest₁_isSpanningForest (eCap 3) f₂ : ℝ) * q (eCap 3) = _
    rw [hK0, hK1, hK2, hK3]; simp [eCap]
  · rw [forestFluxes_apply]
    have ht : fig2Circuit.capOrientation.tail
        ⟨2, fig2Forest₁_isSpanningForest.le.edgeSet_mono f₂.2⟩ = ⟨3, trivial⟩ :=
      Subtype.ext (by rw [capOrientation_coe_tail]; rfl)
    have hh : fig2Circuit.capOrientation.head
        ⟨2, fig2Forest₁_isSpanningForest.le.edgeSet_mono f₂.2⟩ = ⟨4, trivial⟩ :=
      Subtype.ext (by rw [capOrientation_coe_head]; rfl)
    rw [hh, ht]

end Section2_5

/-! ### Section 4.1 (Example 1): Inductively Shunted Island (`seriesInductorQpsCircuit`) -/

section Section4_1_Example1

/-- Tail incidence map for the series-inductor QPS circuit:
`e₀ : 0 → 2` (QPS), `e₁ : 0 → 1` ($L_1$), `e₂ : 2 → 1` ($L_2$). -/
def seriesInductorQpsTail : Fin 3 → Fin 3 := ![0, 0, 2]

/-- Head incidence map for the series-inductor QPS circuit. -/
def seriesInductorQpsHead : Fin 3 → Fin 3 := ![2, 1, 1]

/-- Connectedness of the series-inductor QPS multigraph. -/
theorem seriesInductorQpsGraph_connected :
    (finCircuitGraph seriesInductorQpsTail seriesInductorQpsHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (G := finCircuitGraph seriesInductorQpsTail seriesInductorQpsHead)
      (e := 1) (Or.inl ⟨rfl, rfl⟩)
  · exact Graph.IsLink.reachable (G := finCircuitGraph seriesInductorQpsTail seriesInductorQpsHead)
      (e := 0) (Or.inl ⟨rfl, rfl⟩)

/-- Three-node, three-branch circuit with one QPS branch (`e₀ : 0 → 2`) and two series inductors
(`e₁ : 0 → 1` with $L_1$, `e₂ : 2 → 1` with $L_2$). -/
def seriesInductorQpsCircuit : Circuit (Fin 3) (Fin 3) :=
  finCircuit seriesInductorQpsTail seriesInductorQpsHead {0} seriesInductorQpsGraph_connected

/-- `Fintype` instance on vertices of `seriesInductorQpsCircuit.graph`. -/
instance instFintypeVertexSeriesInductorQpsCircuit : Fintype V(seriesInductorQpsCircuit.graph) :=
  Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm

/-- `Fintype` instance on edges of `seriesInductorQpsCircuit.graph`. -/
instance instFintypeEdgeSeriesInductorQpsCircuit : Fintype E(seriesInductorQpsCircuit.graph) :=
  Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm

/-- Equivalence `Fin 1 ≃ E(seriesInductorQpsCircuit.capSubgraph)`. -/
def seriesInductorQpsCapEdgeEquiv : Fin 1 ≃ E(seriesInductorQpsCircuit.capSubgraph) where
  toFun _ := ⟨0, ⟨trivial, Set.mem_singleton 0⟩⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv e := by
    obtain ⟨e', he'⟩ := e
    have h0 : e' = 0 := Set.mem_singleton_iff.mp he'.2
    subst h0; rfl

/-- Equivalence `Fin 3 ≃ V(seriesInductorQpsCircuit.capSubgraph)`. -/
def seriesInductorQpsVertEquiv : Fin 3 ≃ V(seriesInductorQpsCircuit.capSubgraph) :=
  finCapVertEquiv seriesInductorQpsTail seriesInductorQpsHead {0}
    seriesInductorQpsGraph_connected

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 0 & 1 \end{pmatrix}$ of
`seriesInductorQpsCircuit`. -/
theorem seriesInductorQpsCircuit_capIncidenceMatrix :
    (seriesInductorQpsCircuit.capIncidenceMatrix ℝ).submatrix
        seriesInductorQpsCapEdgeEquiv seriesInductorQpsVertEquiv =
      !![(-1 : ℝ), 0, 1] := by
  refine finCircuit_capIncidenceMatrix_eq seriesInductorQpsTail seriesInductorQpsHead {0}
    seriesInductorQpsGraph_connected (fun _ ↦ 0) seriesInductorQpsCapEdgeEquiv
    (fun _ ↦ rfl) seriesInductorQpsVertEquiv (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i; fin_cases v <;> norm_num [seriesInductorQpsHead, seriesInductorQpsTail]

private def seriesInductorQpsBucket : Fin 3 → Fin 2 := ![0, 1, 0]
private def seriesInductorQpsRep : Fin 2 → Fin 3 := ![0, 1]

private lemma seriesInductorQps_cap_reach (a b : Fin 3) :
    seriesInductorQpsCircuit.capSubgraph.Reachable a b ↔
      seriesInductorQpsBucket a = seriesInductorQpsBucket b := by
  have hr02 : seriesInductorQpsCircuit.capSubgraph.Reachable 0 2 :=
    Graph.IsLink.reachable (G := seriesInductorQpsCircuit.capSubgraph) (e := 0)
      ⟨Set.mem_singleton 0, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons u w z e he p ih =>
      have he0 : e = 0 := Set.mem_singleton_iff.mp he.1; subst he0
      exact (by rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide :
        seriesInductorQpsBucket u = seriesInductorQpsBucket w).trans ih
  · fin_cases a <;> fin_cases b <;> simp only [seriesInductorQpsBucket] at hb
    all_goals first | exact absurd hb (by decide) | exact Graph.Reachable.refl trivial
                    | exact hr02 | exact hr02.symm

/-- Topological invariants of `seriesInductorQpsCircuit`: $|\Gamma_I| = 2$,
$\mathrm{rank}(\Omega) = 1$, $b_1(C) = 0$, $g = -1$, and $|\Gamma_C| = 1$. -/
theorem seriesInductorQpsCircuit_invariants :
    Fintype.card seriesInductorQpsCircuit.indShuntedIslands = 2 ∧
      Matrix.rank (seriesInductorQpsCircuit.capIncidenceMatrix ℝ) = 1 ∧
      seriesInductorQpsCircuit.capCycleRank = 0 ∧
      seriesInductorQpsCircuit.capGenus = -1 ∧
      Fintype.card seriesInductorQpsCircuit.capShuntedIslands = 1 := by
  refine finCircuit_invariants_of_buckets seriesInductorQpsCircuit rfl
    seriesInductorQpsCapEdgeEquiv
    seriesInductorQpsBucket seriesInductorQpsRep (fun i ↦ by fin_cases i <;> decide)
    seriesInductorQps_cap_reach (fun _ ↦ 0) (fun _ ↦ 0) (fun i ↦ by fin_cases i; rfl)
    (reach_all_of_root _ 1 fun z ↦ ?_) (by decide) (by decide)
  fin_cases z
  · exact (Graph.IsLink.reachable (G := seriesInductorQpsCircuit.indSubgraph) (e := 1)
      ⟨(finCircuit_indEdges_iff seriesInductorQpsTail seriesInductorQpsHead {0}
        seriesInductorQpsGraph_connected 1).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩).symm
  · exact Graph.Reachable.refl trivial
  · exact (Graph.IsLink.reachable (G := seriesInductorQpsCircuit.indSubgraph) (e := 2)
      ⟨(finCircuit_indEdges_iff seriesInductorQpsTail seriesInductorQpsHead {0}
        seriesInductorQpsGraph_connected 2).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩).symm

/-- Right nullspace constraint for `seriesInductorQpsCircuit`: the inductively shunted
island `{1}` (`r = ![0, 1, 0]`) yields $(\phi_0 - \phi_1)/L_1 + (\phi_2 - \phi_1)/L_2 = 0$,
which solves uniquely for $\phi_1 = (L_2\phi_0 + L_1\phi_2)/(L_1 + L_2)$. -/
theorem seriesInductorQpsCircuit_right_null_constraint {L₁ L₂ : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hsum : L₁ + L₂ ≠ 0) (φ : Fin 3 → ℝ) :
    ((φ 0 - φ 1) / L₁ + (φ 2 - φ 1) / L₂ = 0 ↔
      φ 1 = (L₂ * φ 0 + L₁ * φ 2) / (L₁ + L₂)) := by
  constructor
  · intro h; field_simp at h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Right null vector derivation of the inductive flux constraint from `right_null_constraint` on
`seriesInductorQpsCircuit`. -/
theorem seriesInductorQpsCircuit_right_null_of_eom {L₁ L₂ : ℝ} (φ : Fin 3 → ℝ) (dq : Fin 1 → ℝ)
    (heom : ∀ v : Fin 3,
      ∑ e : Fin 2, finIncidenceMatrix seriesInductorQpsTail seriesInductorQpsHead
          (![1, 2] e) v * (![(φ 1 - φ 0) / L₁, (φ 1 - φ 2) / L₂] e) +
        ∑ e : Fin 1,
          finIncidenceMatrix seriesInductorQpsTail seriesInductorQpsHead 0 v * dq e = 0) :
    (φ 0 - φ 1) / L₁ + (φ 2 - φ 1) / L₂ = 0 := by
  let A := finIncidenceMatrix seriesInductorQpsTail seriesInductorQpsHead
  let capIdx : Fin 1 → Fin 3 := fun _ ↦ 0
  let indIdx : Fin 2 → Fin 3 := ![1, 2]
  let r : Fin 3 → ℝ := ![0, 1, 0]
  have hr : (A.submatrix capIdx id) *ᵥ r = 0 := by
    ext i; fin_cases i
    simp [A, capIdx, r, finIncidenceMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      seriesInductorQpsTail, seriesInductorQpsHead]
  have hcon := right_null_constraint (A := A) (capIdx := capIdx) (indIdx := indIdx)
    (r := r) (dq := dq) (dE_I := ![(φ 1 - φ 0) / L₁, (φ 1 - φ 2) / L₂]) hr
    (fun v ↦ by simpa [A, capIdx, indIdx] using heom v)
  rw [Fin.sum_univ_three] at hcon
  simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, one_mul, zero_add, Fin.sum_univ_two, indIdx,
    A, finIncidenceMatrix_apply, seriesInductorQpsTail, seriesInductorQpsHead] at hcon
  norm_num at hcon; linear_combination -hcon

/-- Series-inductor energy and Hamiltonian reduction for `seriesInductorQpsCircuit`: substituting
$\phi_1 = (L_2\phi_0 + L_1\phi_2)/(L_1 + L_2)$ gives $E_I = \Phi^2 / (2(L_1 + L_2))$ and
$H = E_{\mathrm{QPS}}(Q) + E_{\mathrm{ind}}(L_1 + L_2, \Phi)$ with $Q = q_0$ and
$\Phi = \phi_2 - \phi_0$. -/
theorem seriesInductorQpsCircuit_hamiltonian_reduction {E_Q e_charge L₁ L₂ : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hsum : L₁ + L₂ ≠ 0)
    (q : Unit → ℝ) (φ φ_dot : Fin 3 → ℝ)
    (hφ₁ : φ 1 = (L₂ * φ 0 + L₁ * φ 2) / (L₁ + L₂)) :
    let A := finIncidenceMatrix seriesInductorQpsTail seriesInductorQpsHead
    let capIdx : Unit → Fin 3 := fun _ ↦ 0
    let indIdx : Fin 2 → Fin 3 := ![1, 2]
    let Q := q ()
    let Φ := φ 2 - φ 0
    totalCircuitEnergy A indIdx
        (fun _ x ↦ qpsEnergy E_Q e_charge x)
        (fun i x ↦ linearIndEnergy (![L₁, L₂] i) x) q φ =
      qpsEnergy E_Q e_charge Q + linearIndEnergy (L₁ + L₂) Φ ∧
    circuitLagrangian A capIdx indIdx
        (fun _ x ↦ qpsEnergy E_Q e_charge x)
        (fun i x ↦ linearIndEnergy (![L₁, L₂] i) x) q φ φ_dot =
      Q * (φ_dot 2 - φ_dot 0) - (qpsEnergy E_Q e_charge Q + linearIndEnergy (L₁ + L₂) Φ) := by
  intro A capIdx indIdx Q Φ
  have h1 : (A *ᵥ φ) 1 = φ 1 - φ 0 := by rw [finIncidenceMatrix_mulVec_eq]; rfl
  have h2 : (A *ᵥ φ) 2 = φ 1 - φ 2 := by rw [finIncidenceMatrix_mulVec_eq]; rfl
  have hind_sum : linearIndEnergy L₁ (φ 1 - φ 0) + linearIndEnergy L₂ (φ 1 - φ 2) =
      linearIndEnergy (L₁ + L₂) (φ 2 - φ 0) := by
    rw [linearIndEnergy_def, linearIndEnergy_def, linearIndEnergy_def, hφ₁]; field_simp; ring
  have hetot : totalCircuitEnergy A indIdx
      (fun _ x ↦ qpsEnergy E_Q e_charge x)
      (fun i x ↦ linearIndEnergy (![L₁, L₂] i) x) q φ =
      qpsEnergy E_Q e_charge Q + linearIndEnergy (L₁ + L₂) Φ := by
    simp only [totalCircuitEnergy_def, Fintype.sum_unique, Fin.sum_univ_two, indIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2, hind_sum, Q, Φ]
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) = Q * (φ_dot 2 - φ_dot 0) :=
    dotProduct_unit_submatrix_finIncidenceMatrix_mulVec
      seriesInductorQpsTail seriesInductorQpsHead 0 q φ_dot
  refine ⟨hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

end Section4_1_Example1

/-! ### Section 4.1 (Example 2) & Appendix B: Capacitively Shunted Island (`seriesCapJjCircuit`,
`seriesCapIndCircuit`) -/

section Section4_1_Example2

/-- Tail incidence map for the series-capacitor JJ / inductor circuit:
`e₀ : 0 → 1` ($C_1$), `e₁ : 1 → 2` ($C_2$), `e₂ : 2 → 0` ($E_J$ or $L$). -/
def seriesCapTail : Fin 3 → Fin 3 := ![0, 1, 2]

/-- Head incidence map for the series-capacitor JJ / inductor circuit. -/
def seriesCapHead : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Connectedness of the series-capacitor multigraph. -/
theorem seriesCapGraph_connected : (finCircuitGraph seriesCapTail seriesCapHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (G := finCircuitGraph seriesCapTail seriesCapHead)
      (e := 0) (Or.inl ⟨rfl, rfl⟩)
  · exact (Graph.IsLink.reachable (G := finCircuitGraph seriesCapTail seriesCapHead)
      (e := 2) (Or.inl ⟨rfl, rfl⟩)).symm

/-- Three-node, three-branch circuit with two series capacitors (`e₀ : 0 → 1`, `e₁ : 1 → 2`) and
one Josephson junction (`e₂ : 2 → 0`). -/
def seriesCapJjCircuit : Circuit (Fin 3) (Fin 3) :=
  finCircuit seriesCapTail seriesCapHead {e : Fin 3 | e.1 < 2} seriesCapGraph_connected

/-- Same three-node circuit graph with a linear inductor $L$ on `e₂`. -/
abbrev seriesCapIndCircuit : Circuit (Fin 3) (Fin 3) := seriesCapJjCircuit

/-- `Fintype` instance on vertices of `seriesCapJjCircuit.graph`. -/
instance instFintypeVertexSeriesCapJjCircuit : Fintype V(seriesCapJjCircuit.graph) :=
  Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm

/-- `Fintype` instance on edges of `seriesCapJjCircuit.graph`. -/
instance instFintypeEdgeSeriesCapJjCircuit : Fintype E(seriesCapJjCircuit.graph) :=
  Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 1 & 0 \\ 0 & -1 & 1 \end{pmatrix}$
of `seriesCapJjCircuit`. -/
theorem seriesCapJjCircuit_capIncidenceMatrix :
    (seriesCapJjCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt seriesCapTail seriesCapHead (by decide) seriesCapGraph_connected)
        (finCapVertEquiv seriesCapTail seriesCapHead {e : Fin 3 | e.1 < 2}
          seriesCapGraph_connected) =
      !![(-1 : ℝ), 1, 0; 0, -1, 1] := by
  refine finCircuit_capIncidenceMatrix_eq seriesCapTail seriesCapHead {e : Fin 3 | e.1 < 2}
    seriesCapGraph_connected (fun i ↦ ⟨i.1, by omega⟩) _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i <;> fin_cases v <;> norm_num [seriesCapHead, seriesCapTail]

/-- Sign discrepancy witness for the series-capacitor incidence matrix: replacing row 1
`(0, -1, 1)` by `(0, 1, -1)` yields a distinct matrix whose pairing reverses the sign of
`q 1 * (φ_dot 2 - φ_dot 1)`. -/
theorem seriesCapInd_eqB2_sign_erratum :
    let Ω_B2 : Matrix (Fin 2) (Fin 3) ℝ := !![(-1 : ℝ), 1, 0; 0, 1, -1]
    Ω_B2 ≠ !![(-1 : ℝ), 1, 0; 0, -1, 1] ∧
      ∀ (q : Fin 2 → ℝ) (φ_dot : Fin 3 → ℝ),
        q ⬝ᵥ (Ω_B2 *ᵥ φ_dot) = q 0 * (φ_dot 1 - φ_dot 0) + q 1 * (φ_dot 1 - φ_dot 2) := by
  intro Ω_B2
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h11 := congrFun (congrFun h 1) 1; dsimp [Ω_B2] at h11; norm_num at h11
  · intro q φ_dot
    norm_num [Ω_B2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three]
    ring

private def seriesCapIndBucket : Fin 3 → Fin 2 := ![0, 1, 0]

private lemma seriesCapJj_ind_reach (a b : Fin 3) :
    seriesCapJjCircuit.indSubgraph.Reachable a b ↔
      seriesCapIndBucket a = seriesCapIndBucket b := by
  have hr20 : seriesCapJjCircuit.indSubgraph.Reachable 2 0 :=
    Graph.IsLink.reachable (G := seriesCapJjCircuit.indSubgraph) (e := 2)
      ⟨(finCircuit_indEdges_iff seriesCapTail seriesCapHead {e : Fin 3 | e.1 < 2}
        seriesCapGraph_connected 2).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons u w z e he p ih =>
      have he2 : e = 2 := by
        have hlt : ¬ e.1 < 2 :=
          (finCircuit_indEdges_iff seriesCapTail seriesCapHead {e : Fin 3 | e.1 < 2}
            seriesCapGraph_connected e).mp he.1
        fin_cases e <;> simp_all
      subst he2
      exact (by rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide :
        seriesCapIndBucket u = seriesCapIndBucket w).trans ih
  · fin_cases a <;> fin_cases b <;> simp only [seriesCapIndBucket] at hb
    all_goals first | exact absurd hb (by decide) | exact Graph.Reachable.refl trivial
                    | exact hr20 | exact hr20.symm

/-- Topological invariants of `seriesCapJjCircuit`: $|\Gamma_I| = 1$, $\mathrm{rank}(\Omega) = 2$,
$b_1(C) = 0$, $g = 0$, and $|\Gamma_C| = 2$. -/
theorem seriesCapJjCircuit_invariants :
    Fintype.card seriesCapJjCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (seriesCapJjCircuit.capIncidenceMatrix ℝ) = 2 ∧
      seriesCapJjCircuit.capCycleRank = 0 ∧
      seriesCapJjCircuit.capGenus = 0 ∧
      Fintype.card seriesCapJjCircuit.capShuntedIslands = 2 := by
  have h01 : seriesCapJjCircuit.capSubgraph.Reachable 0 1 :=
    Graph.IsLink.reachable (G := seriesCapJjCircuit.capSubgraph) (e := 0)
      ⟨(finCapEdgeEquivLt seriesCapTail seriesCapHead
        (by decide) seriesCapGraph_connected 0).2.2, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : seriesCapJjCircuit.capSubgraph.Reachable 1 2 :=
    Graph.IsLink.reachable (G := seriesCapJjCircuit.capSubgraph) (e := 1)
      ⟨(finCapEdgeEquivLt seriesCapTail seriesCapHead
        (by decide) seriesCapGraph_connected 1).2.2, Or.inl ⟨rfl, rfl⟩⟩
  refine finCircuit_invariants_of_cap_connected seriesCapJjCircuit rfl
    (finCapEdgeEquivLt seriesCapTail seriesCapHead (by decide) seriesCapGraph_connected)
    0 (fun z ↦ ?_) seriesCapIndBucket (fun i ↦ ⟨i.1, by omega⟩)
    (fun i ↦ by fin_cases i <;> decide) seriesCapJj_ind_reach (by decide) (by decide)
  fin_cases z
  · exact Graph.Reachable.refl trivial
  · exact h01
  · exact h01.trans h12

/-- Two-mode Lagrangians for `seriesCapJjCircuit` and `seriesCapIndCircuit` in tree coordinates
$\Phi_0 = \varphi_1 - \varphi_0$ and $\Phi_1 = \varphi_2 - \varphi_1$, where
$\varphi_0 - \varphi_2 = -(\Phi_0 + \Phi_1)$. -/
theorem seriesCapJjCircuit_two_mode_lagrangian (C₁ C₂ E_J φ₀ L : ℝ)
    (q : Fin 2 → ℝ) (φ φ_dot : Fin 3 → ℝ) :
    let A := finIncidenceMatrix seriesCapTail seriesCapHead
    let capIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1, by omega⟩
    let indIdx : Unit → Fin 3 := fun _ ↦ 2
    let Φ₀ := φ 1 - φ 0
    let Φ₁ := φ 2 - φ 1
    φ 0 - φ 2 = -(Φ₀ + Φ₁) ∧
    circuitLagrangian A capIdx indIdx
        (fun i x ↦ linearCapEnergy (![C₁, C₂] i) x)
        (fun _ x ↦ jjEnergy E_J φ₀ x) q φ φ_dot =
      q 0 * (φ_dot 1 - φ_dot 0) + q 1 * (φ_dot 2 - φ_dot 1) -
        linearCapEnergy C₁ (q 0) - linearCapEnergy C₂ (q 1) - jjEnergy E_J φ₀ (Φ₀ + Φ₁) ∧
    circuitLagrangian A capIdx indIdx
        (fun i x ↦ linearCapEnergy (![C₁, C₂] i) x)
        (fun _ x ↦ linearIndEnergy L x) q φ φ_dot =
      q 0 * (φ_dot 1 - φ_dot 0) + q 1 * (φ_dot 2 - φ_dot 1) -
        linearCapEnergy C₁ (q 0) - linearCapEnergy C₂ (q 1) - linearIndEnergy L (Φ₀ + Φ₁) := by
  intro A capIdx indIdx Φ₀ Φ₁
  have hind : (A *ᵥ φ) 2 = -(Φ₀ + Φ₁) := by
    rw [finIncidenceMatrix_mulVec_eq]; dsimp [seriesCapHead, seriesCapTail, Φ₀, Φ₁]; ring
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) =
      q 0 * (φ_dot 1 - φ_dot 0) + q 1 * (φ_dot 2 - φ_dot 1) := by
    rw [dotProduct_submatrix_finIncidenceMatrix_mulVec, Fin.sum_univ_two]
    simp only [capIdx, seriesCapHead, seriesCapTail]; rfl
  have hjj : jjEnergy E_J φ₀ (-(Φ₀ + Φ₁)) = jjEnergy E_J φ₀ (Φ₀ + Φ₁) := by
    have hneg : 2 * Real.pi * -(Φ₀ + Φ₁) / φ₀ = -(2 * Real.pi * (Φ₀ + Φ₁) / φ₀) := by ring
    rw [jjEnergy_def, jjEnergy_def, hneg, Real.cos_neg]
  have hlind : linearIndEnergy L (-(Φ₀ + Φ₁)) = linearIndEnergy L (Φ₀ + Φ₁) := by
    rw [linearIndEnergy_def, linearIndEnergy_def]; ring
  refine ⟨by dsimp [Φ₀, Φ₁]; ring, ?_, ?_⟩
  · simp only [circuitLagrangian_def, totalCircuitEnergy_def, Fintype.sum_unique,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      indIdx, hind, hjj, hkin]; ring
  · simp only [circuitLagrangian_def, totalCircuitEnergy_def, Fintype.sum_unique,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      indIdx, hind, hlind, hkin]; ring

/-- Noether charge conservation $\dot{q}_0 - \dot{q}_1 = 0$ at node $v_1$ and 1-DOF reduced energy
for `seriesCapJjCircuit`. -/
theorem seriesCapJjCircuit_noether_reduction (C₁ C₂ E_J φ₀ Q : ℝ)
    (dE_I : Unit → ℝ) (dq : Fin 2 → ℝ) (φ : Fin 3 → ℝ)
    (heom1 : ∑ e : Unit, finIncidenceMatrix seriesCapTail seriesCapHead 2 1 * dE_I e +
      ∑ e : Fin 2, finIncidenceMatrix seriesCapTail seriesCapHead (⟨e.1, by omega⟩) 1 * dq e = 0) :
    dq 0 - dq 1 = 0 ∧
      totalCircuitEnergy (finIncidenceMatrix seriesCapTail seriesCapHead) (fun _ : Unit ↦ 2)
        (fun i x ↦ linearCapEnergy (![C₁, C₂] i) x) (fun _ x ↦ jjEnergy E_J φ₀ x)
        (fun _ : Fin 2 ↦ Q) φ =
      (1 / C₁ + 1 / C₂) * Q ^ 2 / 2 + jjEnergy E_J φ₀ ((φ 1 - φ 0) + (φ 2 - φ 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_unique (ι := Unit), Fin.sum_univ_two] at heom1
    simp only [finIncidenceMatrix_apply, seriesCapHead, seriesCapTail] at heom1
    norm_num at heom1; linarith
  · have hind : (finIncidenceMatrix seriesCapTail seriesCapHead *ᵥ φ) 2 =
        -((φ 1 - φ 0) + (φ 2 - φ 1)) := by
      rw [finIncidenceMatrix_mulVec_eq]; dsimp [seriesCapHead, seriesCapTail]; ring
    have hjj : jjEnergy E_J φ₀ (-((φ 1 - φ 0) + (φ 2 - φ 1))) =
        jjEnergy E_J φ₀ ((φ 1 - φ 0) + (φ 2 - φ 1)) := by
      have hneg : 2 * Real.pi * -((φ 1 - φ 0) + (φ 2 - φ 1)) / φ₀ =
          -(2 * Real.pi * ((φ 1 - φ 0) + (φ 2 - φ 1)) / φ₀) := by ring
      rw [jjEnergy_def, jjEnergy_def, hneg, Real.cos_neg]
    simp only [totalCircuitEnergy_def, Fintype.sum_unique, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hind, hjj, linearCapEnergy_def]; ring

private lemma chargeOperator_sq_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (ħ : ℝ) (j : ι)
    (ψ : SchwartzMap (ι → ℝ) ℂ) (x : ι → ℝ) :
    chargeOperator ħ j (chargeOperator ħ j ψ) x =
      -(ħ : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single j 1) := by
  let ev : ((ι → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))
  have hev : HasFDerivAt (ev ∘ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ))
      (ev.comp (fderiv ℝ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ) x)) x :=
    ev.hasFDerivAt.comp x (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ).differentiableAt.hasFDerivAt
  have hfun : (ev ∘ (SchwartzMap.fderivCLM ℝ (ι → ℝ) ℂ ψ)) = ⇑(coordDerivOp j ψ) := rfl
  rw [hfun] at hev
  have hcd : fderiv ℝ (chargeOperator ħ j ψ) x =
      (-Complex.I * (ħ : ℂ)) • fderiv ℝ (coordDerivOp j ψ) x := by
    change fderiv ℝ ((-Complex.I * (ħ : ℂ)) • ⇑(coordDerivOp j ψ)) x = _
    exact fderiv_const_smul (coordDerivOp j ψ).differentiableAt (-Complex.I * (ħ : ℂ))
  simp only [chargeOperator_apply, hcd, smul_apply, smul_eq_mul, hev.fderiv]
  change -Complex.I * (ħ : ℂ) * (-Complex.I * (ħ : ℂ) *
    fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single j 1)) = _
  calc -Complex.I * (ħ : ℂ) * (-Complex.I * (ħ : ℂ) *
      fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single j 1))
    _ = Complex.I ^ 2 * (ħ : ℂ) ^ 2 *
        fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single j 1) := by ring
    _ = -(ħ : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ ψ) x (Pi.single j 1) (Pi.single j 1) := by
        rw [Complex.I_sq]; ring

/-- Quantized 2-mode Schwartz-space Hamiltonian
$\hat{H} = \frac{\hat{Q}_0^2}{2C_1} + \frac{\hat{Q}_1^2}{2C_2} +
\frac{(\hat{\Phi}_0 + \hat{\Phi}_1)^2}{2L}$ for `seriesCapIndCircuit`. -/
noncomputable def seriesCapIndQuantumHamiltonian (ħ C₁ C₂ L : ℝ) :
    SchwartzMap (Fin 2 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin 2 → ℝ) ℂ :=
  ((1 / (2 * C₁) : ℝ) : ℂ) • (chargeOperator ħ 0).comp (chargeOperator ħ 0) +
  ((1 / (2 * C₂) : ℝ) : ℂ) • (chargeOperator ħ 1).comp (chargeOperator ħ 1) +
  ((1 / (2 * L) : ℝ) : ℂ) •
    (fluxOperator (0 : Fin 2) + fluxOperator (1 : Fin 2)).comp
      (fluxOperator (0 : Fin 2) + fluxOperator (1 : Fin 2))

/-- Differential-operator action of `seriesCapIndQuantumHamiltonian` on Schwartz wavefunctions
$\psi(\Phi_0, \Phi_1)$. -/
theorem seriesCapIndQuantumHamiltonian_apply (ħ C₁ C₂ L : ℝ)
    (ψ : SchwartzMap (Fin 2 → ℝ) ℂ) (Φ : Fin 2 → ℝ) :
    seriesCapIndQuantumHamiltonian ħ C₁ C₂ L ψ Φ =
      (-(ħ : ℂ) ^ 2 / (2 * (C₁ : ℂ))) *
          fderiv ℝ (fderiv ℝ ψ) Φ (Pi.single 0 1) (Pi.single 0 1) +
        (-(ħ : ℂ) ^ 2 / (2 * (C₂ : ℂ))) *
          fderiv ℝ (fderiv ℝ ψ) Φ (Pi.single 1 1) (Pi.single 1 1) +
        (1 / (2 * (L : ℂ))) * ((Φ 0 : ℂ) + (Φ 1 : ℂ)) ^ 2 * ψ Φ := by
  simp only [seriesCapIndQuantumHamiltonian, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, chargeOperator_sq_apply,
    fluxOperator_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]; ring

end Section4_1_Example2

/-! ### Section 4.2: Dualmon Qubit (`dualmonCircuit`) -/

section Section4_2

/-- Two-node, two-branch dualmon circuit with one QPS branch (`e₀ : 0 → 1`) and one Josephson
junction (`e₁ : 0 → 1`). -/
def dualmonCircuit : Circuit (Fin 2) (Fin 2) := twoNodeSingleCapCircuit 2 (by decide)

/-- `Fintype` instance on vertices of `dualmonCircuit.graph`. -/
instance instFintypeVertexDualmonCircuit : Fintype V(dualmonCircuit.graph) :=
  inferInstanceAs (Fintype V((twoNodeSingleCapCircuit 2 (by decide)).graph))

/-- `Fintype` instance on edges of `dualmonCircuit.graph`. -/
instance instFintypeEdgeDualmonCircuit : Fintype E(dualmonCircuit.graph) :=
  inferInstanceAs (Fintype E((twoNodeSingleCapCircuit 2 (by decide)).graph))

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 1 \end{pmatrix}$ of
`dualmonCircuit`. -/
theorem dualmonCircuit_capIncidenceMatrix :
    (dualmonCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt (twoNodeTail 2) (twoNodeHead 2) (by decide)
          (twoNodeGraph_connected (by decide)))
        (finCapVertEquiv (twoNodeTail 2) (twoNodeHead 2) {e : Fin 2 | e.1 < 1}
          (twoNodeGraph_connected (by decide))) =
      !![(-1 : ℝ), 1] :=
  twoNodeSingleCapCircuit_capIncidenceMatrix (by decide)

/-- Topological invariants of `dualmonCircuit`: $|\Gamma_I| = 1$, $\mathrm{rank}(\Omega) = 1$,
$b_1(C) = 0$, $g = 0$, and $|\Gamma_C| = 1$. -/
theorem dualmonCircuit_invariants :
    Fintype.card dualmonCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (dualmonCircuit.capIncidenceMatrix ℝ) = 1 ∧
      dualmonCircuit.capCycleRank = 0 ∧
      dualmonCircuit.capGenus = 0 ∧
      Fintype.card dualmonCircuit.capShuntedIslands = 1 :=
  twoNodeSingleCapCircuit_invariants (m := 2) (by decide) (by decide)

/-- Dualmon Lagrangian and Hamiltonian reduction: $H = E_{\mathrm{QPS}}(Q) + E_{\mathrm{JJ}}(\Phi)$
with $Q = q_0$ and $\Phi = \phi_1 - \phi_0$. -/
theorem dualmonCircuit_hamiltonian_reduction (E_Q e_charge E_J φ₀ : ℝ)
    (q : Unit → ℝ) (φ φ_dot : Fin 2 → ℝ) :
    let A := finIncidenceMatrix (twoNodeTail 2) (twoNodeHead 2)
    let capIdx : Unit → Fin 2 := fun _ ↦ 0
    let indIdx : Unit → Fin 2 := fun _ ↦ 1
    let Q := q ()
    let Φ := φ 1 - φ 0
    totalCircuitEnergy A indIdx
        (fun _ x ↦ qpsEnergy E_Q e_charge x) (fun _ x ↦ jjEnergy E_J φ₀ x) q φ =
      qpsEnergy E_Q e_charge Q + jjEnergy E_J φ₀ Φ ∧
    circuitLagrangian A capIdx indIdx
        (fun _ x ↦ qpsEnergy E_Q e_charge x) (fun _ x ↦ jjEnergy E_J φ₀ x) q φ φ_dot =
      Q * (φ_dot 1 - φ_dot 0) - (qpsEnergy E_Q e_charge Q + jjEnergy E_J φ₀ Φ) :=
  twoNodeSingleCapCircuit_reduction_m2 (qpsEnergy E_Q e_charge) (jjEnergy E_J φ₀) q φ φ_dot

end Section4_2

/-! ### Appendix A.1, Corollary 9 Erratum Witness (`tripleCapIndCircuit`) -/

section AppendixA_1_Erratum

private theorem walkChain_mem_neg_one_zero_one_of_nodup {α β : Type*} {G : Graph α β}
    [DecidableEq β] (o : G.Orientation) {u w : α} {p : G.Walk u w}
    (hp : p.edges.Nodup) (f : E(G)) :
    walkChain o p f ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  induction p with
  | nil => simp
  | @cons x y z e h q ih =>
    rw [Graph.Walk.edges_cons, List.nodup_cons] at hp
    have hq0 : walkChain o q ⟨e, h.edge_mem⟩ = 0 :=
      walkChain_apply_eq_zero_of_notMem_edges o q hp.1
    rw [walkChain_cons, Pi.add_apply]
    by_cases hf : f = ⟨e, h.edge_mem⟩
    · subst hf; rw [hq0, add_zero]; split_ifs <;> simp [Pi.single_eq_same]
    · have h0 : (if (o.tail ⟨e, h.edge_mem⟩ : α) = x ∧ (o.head ⟨e, h.edge_mem⟩ : α) = y
          then Pi.single (M := fun _ : E(G) ↦ ℤ) ⟨e, h.edge_mem⟩ 1
          else -Pi.single (M := fun _ : E(G) ↦ ℤ) ⟨e, h.edge_mem⟩ 1) f = 0 := by
        split_ifs <;> simp [Pi.single_eq_of_ne hf]
      rw [h0, zero_add]
      exact ih hp.2

/-- Finiteness of `C.capCycleChainSet` for every circuit `C` with finitely many edges. -/
theorem Circuit.finite_capCycleChainSet {α β : Type*} (C : Circuit α β)
    [Finite E(C.graph)] [DecidableEq β] :
    C.capCycleChainSet.Finite := by
  classical
  have _ : Fintype E(C.graph) := Fintype.ofFinite E(C.graph)
  have _ : Fintype E(C.capSubgraph) := Circuit.instFintypeEdgeSetCapSubgraph C
  have hpi : (Set.univ.pi (fun _ : E(C.capSubgraph) ↦ ({-1, 0, 1} : Set ℤ))).Finite :=
    Set.Finite.pi fun _ ↦ by simp
  refine hpi.subset ?_
  rintro v ⟨u, p, hp, rfl⟩ f _
  exact walkChain_mem_neg_one_zero_one_of_nodup C.capOrientation
    ((Graph.Walk.isCycle_def p).mp hp).2.1 f

/-- Two-node, four-branch connected circuit with three parallel capacitive branches
(`0 → 1` on edges `0, 1, 2`) and one parallel inductive branch (`0 → 1` on edge `3`). -/
def tripleCapIndCircuit : Circuit (Fin 2) (Fin 4) :=
  finCircuit (twoNodeTail 4) (twoNodeHead 4) {e : Fin 4 | e.1 < 3}
    (twoNodeGraph_connected (by decide))

/-- `Fintype` instance on vertices of `tripleCapIndCircuit.graph`. -/
instance instFintypeVertexTripleCapIndCircuit : Fintype V(tripleCapIndCircuit.graph) :=
  inferInstanceAs (Fintype V(finCircuitGraph (twoNodeTail 4) (twoNodeHead 4)))

/-- `Fintype` instance on edges of `tripleCapIndCircuit.graph`. -/
instance instFintypeEdgeTripleCapIndCircuit : Fintype E(tripleCapIndCircuit.graph) :=
  inferInstanceAs (Fintype E(finCircuitGraph (twoNodeTail 4) (twoNodeHead 4)))

/-- Topological invariants of `tripleCapIndCircuit`: $|\Gamma_I| = 1$, $\mathrm{rank}(\Omega) = 1$,
$b_1(C) = 2$, $g = 2$, and $|\Gamma_C| = 1$. -/
theorem tripleCapIndCircuit_invariants :
    Fintype.card tripleCapIndCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (tripleCapIndCircuit.capIncidenceMatrix ℝ) = 1 ∧
      tripleCapIndCircuit.capCycleRank = 2 ∧
      tripleCapIndCircuit.capGenus = 2 ∧
      Fintype.card tripleCapIndCircuit.capShuntedIslands = 1 := by
  let eCap := finCapEdgeEquivLt (nC := 3) (twoNodeTail 4) (twoNodeHead 4) (by decide)
    (twoNodeGraph_connected (by decide))
  refine finCircuit_invariants_of_single_islands tripleCapIndCircuit rfl eCap 0 (fun z ↦ ?_)
    0 (fun z ↦ ?_) (by decide) (by decide)
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := tripleCapIndCircuit.capSubgraph) (e := 0)
        ⟨show (0 : Fin 4).1 < 3 by decide, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := tripleCapIndCircuit.indSubgraph) (e := 3)
        ⟨(finCircuit_indEdges_iff (twoNodeTail 4) (twoNodeHead 4) {e : Fin 4 | e.1 < 3}
          (twoNodeGraph_connected (by decide)) 3).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩

private lemma tripleCapInd_cycle_mem (i j : Fin 4) (hi : i.1 < 3) (hj : j.1 < 3) (hne : i ≠ j) :
    let ei : E(tripleCapIndCircuit.capSubgraph) := ⟨i, ⟨trivial, hi⟩⟩
    let ej : E(tripleCapIndCircuit.capSubgraph) := ⟨j, ⟨trivial, hj⟩⟩
    Pi.single ei (1 : ℤ) - Pi.single ej 1 ∈ tripleCapIndCircuit.capCycleChainSet := by
  classical
  intro ei ej
  have hli : tripleCapIndCircuit.capSubgraph.IsLink i 0 1 := ⟨hi, Or.inl ⟨rfl, rfl⟩⟩
  have hlj : tripleCapIndCircuit.capSubgraph.IsLink j 1 0 := ⟨hj, Or.inr ⟨rfl, rfl⟩⟩
  let p : tripleCapIndCircuit.capSubgraph.Walk 0 0 := .cons i hli (.cons j hlj .nil)
  have hp : p.IsCycle := by
    rw [Graph.Walk.isCycle_def]
    refine ⟨by simp [p], ?_, ?_⟩
    · simp [p, hne]
    · simp [p]
  refine ⟨0, p, hp, ?_⟩
  ext e
  simp only [p, walkChain_cons, walkChain_nil, add_zero]
  have heqi : (⟨i, hli.edge_mem⟩ : E(tripleCapIndCircuit.capSubgraph)) = ei := rfl
  have heqj : (⟨j, hlj.edge_mem⟩ : E(tripleCapIndCircuit.capSubgraph)) = ej := rfl
  have hti : (tripleCapIndCircuit.capOrientation.tail ei : Fin 2) = 0 := by
    rw [capOrientation_coe_tail]; rfl
  have hhi : (tripleCapIndCircuit.capOrientation.head ei : Fin 2) = 1 := by
    rw [capOrientation_coe_head]; rfl
  have htj : (tripleCapIndCircuit.capOrientation.tail ej : Fin 2) = 0 := by
    rw [capOrientation_coe_tail]; rfl
  have hcondj : ¬ ((tripleCapIndCircuit.capOrientation.tail ej : Fin 2) = 1 ∧
      (tripleCapIndCircuit.capOrientation.head ej : Fin 2) = 0) := by
    intro ⟨ht, _⟩; rw [htj] at ht; exact absurd ht (by decide)
  rw [heqi, heqj]
  simp only [hti, hhi, hcondj, and_self, ite_true, ite_false, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, sub_eq_add_neg]

/-- Counterexample on `tripleCapIndCircuit`: `capCycleChainSet` is finite with at least `3`
distinct cycle chains (`{0,1}`, `{0,2}`, `{1,2}`), strictly exceeding `capCycleRank = 2`, so
`capGenus - 1 ≠ |Δ_C| - |Γ_I|`. -/
theorem tripleCapIndCircuit_cycles_erratum :
    tripleCapIndCircuit.capCycleChainSet.Finite ∧
      tripleCapIndCircuit.capCycleRank < tripleCapIndCircuit.capCycleChainSet.ncard ∧
      tripleCapIndCircuit.capGenus - 1 ≠
        (tripleCapIndCircuit.capCycleChainSet.ncard : ℤ) -
          (Fintype.card tripleCapIndCircuit.indShuntedIslands : ℤ) := by
  classical
  have hfin := tripleCapIndCircuit.finite_capCycleChainSet
  have hinv := tripleCapIndCircuit_invariants
  have h0lt : (0 : Fin 4).1 < 3 := by decide
  have h1lt : (1 : Fin 4).1 < 3 := by decide
  have h2lt : (2 : Fin 4).1 < 3 := by decide
  let e0 : E(tripleCapIndCircuit.capSubgraph) := ⟨0, ⟨trivial, h0lt⟩⟩
  let e1 : E(tripleCapIndCircuit.capSubgraph) := ⟨1, ⟨trivial, h1lt⟩⟩
  let e2 : E(tripleCapIndCircuit.capSubgraph) := ⟨2, ⟨trivial, h2lt⟩⟩
  let c01 : E(tripleCapIndCircuit.capSubgraph) → ℤ := Pi.single e0 1 - Pi.single e1 1
  let c02 : E(tripleCapIndCircuit.capSubgraph) → ℤ := Pi.single e0 1 - Pi.single e2 1
  let c12 : E(tripleCapIndCircuit.capSubgraph) → ℤ := Pi.single e1 1 - Pi.single e2 1
  have hc01 : c01 ∈ tripleCapIndCircuit.capCycleChainSet :=
    tripleCapInd_cycle_mem 0 1 h0lt h1lt (by decide)
  have hc02 : c02 ∈ tripleCapIndCircuit.capCycleChainSet :=
    tripleCapInd_cycle_mem 0 2 h0lt h2lt (by decide)
  have hc12 : c12 ∈ tripleCapIndCircuit.capCycleChainSet :=
    tripleCapInd_cycle_mem 1 2 h1lt h2lt (by decide)
  have h01 : e0 ≠ e1 := by simp [e0, e1, Subtype.ext_iff]
  have h02 : e0 ≠ e2 := by simp [e0, e2, Subtype.ext_iff]
  have h12 : e1 ≠ e2 := by simp [e1, e2, Subtype.ext_iff]
  have h01_02 : c01 ≠ c02 := by
    intro h; have hv := congrFun h e2
    simp [c01, c02, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
      Pi.single_eq_of_ne h12.symm] at hv
  have h01_12 : c01 ≠ c12 := by
    intro h; have hv := congrFun h e0
    simp [c01, c12, Pi.single_eq_same, Pi.single_eq_of_ne h01,
      Pi.single_eq_of_ne h02] at hv
  have h02_12 : c02 ≠ c12 := by
    intro h; have hv := congrFun h e0
    simp [c02, c12, Pi.single_eq_same, Pi.single_eq_of_ne h01,
      Pi.single_eq_of_ne h02] at hv
  have hsub : ({c01, c02, c12} : Set (E(tripleCapIndCircuit.capSubgraph) → ℤ)) ⊆
      tripleCapIndCircuit.capCycleChainSet := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard3 : ({c01, c02, c12} : Set (E(tripleCapIndCircuit.capSubgraph) → ℤ)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01_02, h01_12]),
      Set.ncard_pair h02_12]
  have hge3 : 3 ≤ tripleCapIndCircuit.capCycleChainSet.ncard := by
    rw [← hcard3]; exact Set.ncard_le_ncard hsub hfin
  refine ⟨hfin, by omega, by omega⟩

end AppendixA_1_Erratum

end Papers.arxiv_2304_08531
