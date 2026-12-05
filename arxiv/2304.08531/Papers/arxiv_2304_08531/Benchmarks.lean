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

public import Papers.arxiv_2304_08531.Examples
public import Papers.arxiv_2304_08531.ForestTransition
public import Papers.arxiv_2304_08531.SymplecticReduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked Circuit Benchmarks (Sections 4.3–4.6): CPB, Fluxonium, Tunable Transmon, Singular QPS

This module formalizes the remaining worked superconducting-circuit benchmarks from Sections
4.3–4.6 (`\label{sec:examples}`) of Andrew Osborne, Trevyn Larson, Sarah Jones, Ray W. Simmonds,
András Gyenis, and Andrew Lucas, *"Symplectic geometry and circuit quantization"*
(`arXiv:2304.08531v1`), under standard Lean axioms, together with compiling counterexamples
for the Section 4.4 sign errata.

## Main declarations

* Section 4.3 (`cpbCircuit`): offset-charge-sensitive transmon / Cooper-pair box, capacitive loop
  constraint, Noether charge reduction, reduced Hamiltonian, and single-edge spanning-tree exchange
  witness.
* Section 4.4 (`fluxoniumCircuit`): flux-biased fluxonium circuit, reduced energy and Hamiltonian,
  and sign-discrepancy witnesses for Eqs. (4.32)–(4.35).
* Section 4.5 (`tunableTransmonCircuit`): flux-tunable transmon with time-dependent external flux
  batteries, loop constraint, Type-2 generating function, and irrotational gauge reduction.
* Section 4.6 (`singularQpsCircuit`, `singularQpsCircuit_not_injective`, `regularizedQpsCircuit`):
  non-injectivity of the branch-charge relation in the singular parallel QPS circuit and
  analytical 2-mode Hamiltonian after series-inductance regularization.

## Source correspondence

* Section 4.3, Fig. 6(b), Eqs. (4.20)–(4.31): `cpbCircuit`, `cpbCircuit_capIncidenceMatrix`,
  `cpbCircuit_invariants`, `cpbCircuit_forest_coords`, `cpbCircuit_loop_constraint`,
  `cpbCircuit_noether_charge`, `cpbCircuit_hamiltonian_reduction`,
  `cpbCircuit_singleEdge_exchange_witness`.
* Section 4.4, Fig. 6(c), Eqs. (4.32)–(4.35): `fluxoniumCircuit`,
  `fluxoniumCircuit_capIncidenceMatrix`, `fluxoniumCircuit_invariants`,
  `fluxoniumCircuit_energy_reduction`, `fluxoniumCircuit_lagrangian_reduction`,
  `fluxonium_lagrangian_cap_sign_erratum`, `fluxonium_bias_sign_erratum`.
* Section 4.5, Fig. 8, Eqs. (4.36)–(4.43c): `tunableTransmonCircuit`,
  `tunableTransmonCircuit_capIncidenceMatrix`, `tunableTransmonCircuit_invariants`,
  `tunableTransmonCircuit_loop_constraint`, `tunableTransmonCircuit_hamiltonian_reduction`,
  `tunableTransmon_generatingFunction_derivs`, `tunableTransmon_irrotational_gauge`.
* Section 4.6, Fig. 7(a)–(b), Eqs. (4.44)–(4.50): `singularQpsCircuit`,
  `singularQpsCircuit_capIncidenceMatrix`, `singularQpsCircuit_invariants`,
  `singularQpsCircuit_loop_constraint`, `singularQpsCircuit_not_injective`,
  `singularQpsCircuit_hamiltonian`, `regularizedQpsCircuit`,
  `regularizedQpsCircuit_capIncidenceMatrix`, `regularizedQpsCircuit_invariants`,
  `regularizedQpsCircuit_hamiltonian`.
-/

@[expose] public section

open Set Function Matrix
open scoped Graph

namespace Papers.arxiv_2304_08531

/-! ### Section 4.3: Offset-Charge-Sensitive Transmon / Cooper-Pair Box (`cpbCircuit`) -/

section Section4_3

/-- Tail incidence map for the offset-charge transmon / Cooper-pair box:
`e₀ : 0 → 1` ($C$), `e₁ : 1 → 2` ($C_c$), `e₂ : 2 → 0` ($V_g$), `e₃ : 0 → 1` ($E_J$). -/
def cpbTail : Fin 4 → Fin 3 := ![0, 1, 2, 0]

/-- Head incidence map for the offset-charge transmon / Cooper-pair box. -/
def cpbHead : Fin 4 → Fin 3 := ![1, 2, 0, 1]

/-- Connectedness of the Cooper-pair box multigraph. -/
theorem cpbGraph_connected : (finCircuitGraph cpbTail cpbHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (G := finCircuitGraph cpbTail cpbHead) (e := 0) (Or.inl ⟨rfl, rfl⟩)
  · exact (Graph.IsLink.reachable (G := finCircuitGraph cpbTail cpbHead)
      (e := 2) (Or.inl ⟨rfl, rfl⟩)).symm

/-- Three-node, four-branch Cooper-pair box circuit with three capacitive branches
(`0 → 1`, `1 → 2`, `2 → 0`) and one Josephson junction (`0 → 1`). -/
def cpbCircuit : Circuit (Fin 3) (Fin 4) :=
  finCircuit cpbTail cpbHead {e : Fin 4 | e.1 < 3} cpbGraph_connected

/-- `Fintype` instance on vertices of `cpbCircuit.graph`. -/
instance instFintypeVertexCpbCircuit : Fintype V(cpbCircuit.graph) :=
  Fintype.ofEquiv (Fin 3) (Equiv.Set.univ (Fin 3)).symm

/-- `Fintype` instance on edges of `cpbCircuit.graph`. -/
instance instFintypeEdgeCpbCircuit : Fintype E(cpbCircuit.graph) :=
  Fintype.ofEquiv (Fin 4) (Equiv.Set.univ (Fin 4)).symm

/-- Capacitive incidence matrix $\Omega$ of `cpbCircuit`. -/
theorem cpbCircuit_capIncidenceMatrix :
    (cpbCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt cpbTail cpbHead (by decide) cpbGraph_connected)
        (finCapVertEquiv cpbTail cpbHead {e : Fin 4 | e.1 < 3} cpbGraph_connected) =
      !![(-1 : ℝ), 1, 0; 0, -1, 1; 1, 0, -1] := by
  refine finCircuit_capIncidenceMatrix_eq cpbTail cpbHead {e : Fin 4 | e.1 < 3}
    cpbGraph_connected (fun i ↦ ⟨i.1, by omega⟩) _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i <;> fin_cases v <;> norm_num [cpbHead, cpbTail]

private def cpbIndBucket : Fin 3 → Fin 2 := ![0, 0, 1]

private lemma cpb_ind_reach (a b : Fin 3) :
    cpbCircuit.indSubgraph.Reachable a b ↔ cpbIndBucket a = cpbIndBucket b := by
  have hr01 : cpbCircuit.indSubgraph.Reachable 0 1 :=
    Graph.IsLink.reachable (G := cpbCircuit.indSubgraph) (e := 3)
      ⟨(finCircuit_indEdges_iff cpbTail cpbHead {e : Fin 4 | e.1 < 3}
        cpbGraph_connected 3).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons u w z e he p ih =>
      have he3 : e = 3 := by
        have hlt : ¬ e.1 < 3 :=
          (finCircuit_indEdges_iff cpbTail cpbHead {e : Fin 4 | e.1 < 3}
            cpbGraph_connected e).mp he.1
        fin_cases e <;> simp_all
      subst he3
      exact (by rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide :
        cpbIndBucket u = cpbIndBucket w).trans ih
  · fin_cases a <;> fin_cases b <;> simp only [cpbIndBucket] at hb
    all_goals first | exact absurd hb (by decide) | exact Graph.Reachable.refl trivial
                    | exact hr01 | exact hr01.symm

/-- Topological invariants of `cpbCircuit`: $|\Gamma_I| = 1$, $\mathrm{rank}(\Omega) = 2$,
$b_1(C) = 1$, $g = 1$, and $|\Gamma_C| = 2$. -/
theorem cpbCircuit_invariants :
    Fintype.card cpbCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (cpbCircuit.capIncidenceMatrix ℝ) = 2 ∧
      cpbCircuit.capCycleRank = 1 ∧
      cpbCircuit.capGenus = 1 ∧
      Fintype.card cpbCircuit.capShuntedIslands = 2 := by
  have h01 : cpbCircuit.capSubgraph.Reachable 0 1 :=
    Graph.IsLink.reachable (G := cpbCircuit.capSubgraph) (e := 0)
      ⟨(finCapEdgeEquivLt cpbTail cpbHead (by decide) cpbGraph_connected 0).2.2,
        Or.inl ⟨rfl, rfl⟩⟩
  have h20 : cpbCircuit.capSubgraph.Reachable 2 0 :=
    Graph.IsLink.reachable (G := cpbCircuit.capSubgraph) (e := 2)
      ⟨(finCapEdgeEquivLt cpbTail cpbHead (by decide) cpbGraph_connected 2).2.2,
        Or.inl ⟨rfl, rfl⟩⟩
  refine finCircuit_invariants_of_cap_connected cpbCircuit rfl
    (finCapEdgeEquivLt cpbTail cpbHead (by decide) cpbGraph_connected)
    0 (fun z ↦ ?_) cpbIndBucket (fun i ↦ ⟨i.1 * 2, by omega⟩)
    (fun i ↦ by fin_cases i <;> decide) cpb_ind_reach (by decide) (by decide)
  fin_cases z
  · exact Graph.Reachable.refl trivial
  · exact h01
  · exact h20.symm

/-- Spanning tree $\mathcal{T}_{01} = \{e_0, e_1\}$ of `cpbCircuit.capSubgraph`. -/
def cpbTree01 : Graph (Fin 3) (Fin 4) := cpbCircuit.capSubgraph.restrict {0, 1}

/-- Alternative spanning tree $\mathcal{T}_{12} = \{e_1, e_2\}$ obtained by single-edge exchange
of $e_0$ for $e_2$. -/
def cpbTree12 : Graph (Fin 3) (Fin 4) := cpbCircuit.capSubgraph.restrict {1, 2}

/-- `Fintype` instance on edges of `cpbTree01`. -/
noncomputable instance instFintypeEdgeCpbTree01 : Fintype E(cpbTree01) :=
  instFintypeEdgeSetRestrict cpbCircuit.capSubgraph {0, 1}

/-- `Fintype` instance on edges of `cpbTree12`. -/
noncomputable instance instFintypeEdgeCpbTree12 : Fintype E(cpbTree12) :=
  instFintypeEdgeSetRestrict cpbCircuit.capSubgraph {1, 2}

/-- Membership in `cpbCircuit.capEdges` from index `< 3`. -/
theorem cpbCircuit_mem_capEdges {e : Fin 4} (h : e.1 < 3) : e ∈ cpbCircuit.capEdges := h

/-- Proof that `cpbTree01` ($\{e_0, e_1\}$) is a spanning forest of `cpbCircuit.capSubgraph`. -/
theorem cpbTree01_isSpanningForest : cpbTree01.IsSpanningForest cpbCircuit.capSubgraph := by
  have heEq : E(cpbTree01) ≃ Fin 2 :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, by
        have hm : e ∈ ({0, 1} : Set (Fin 4)) := he.2; fin_cases e <;> simp_all⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩,
        ⟨⟨trivial, cpbCircuit_mem_capEdges (Nat.lt_trans i.2 (by decide))⟩,
          by fin_cases i <;> decide⟩⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        have hm : e ∈ ({0, 1} : Set (Fin 4)) := he.2; fin_cases e <;> simp_all
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hr01 : cpbTree01.Reachable 0 1 :=
    Graph.IsLink.reachable (G := cpbTree01) (e := 0)
      ⟨by simp, cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr12 : cpbTree01.Reachable 1 2 :=
    Graph.IsLink.reachable (G := cpbTree01) (e := 1)
      ⟨by simp, cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr01C : cpbCircuit.capSubgraph.Reachable 0 1 :=
    Graph.IsLink.reachable (G := cpbCircuit.capSubgraph) (e := 0)
      ⟨cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr12C : cpbCircuit.capSubgraph.Reachable 1 2 :=
    Graph.IsLink.reachable (G := cpbCircuit.capSubgraph) (e := 1)
      ⟨cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  refine isSpanningForest_restrict_of_bucket cpbCircuit.capSubgraph
    cpbCircuit.vertexSet_capSubgraph {0, 1}
    (by change Fintype.card E(cpbTree01) + 1 = 3; rw [Fintype.card_congr heEq, Fintype.card_fin])
    (fun _ ↦ 0) (fun _ ↦ 0) (fun i ↦ by fin_cases i; rfl)
    (reach_all_of_root _ 0 fun z ↦ by
      fin_cases z
      · exact Graph.Reachable.refl trivial
      · exact hr01
      · exact hr01.trans hr12)
    (reach_all_of_root _ 0 fun z ↦ by
      fin_cases z
      · exact Graph.Reachable.refl trivial
      · exact hr01C
      · exact hr01C.trans hr12C)

/-- Proof that `cpbTree12` ($\{e_1, e_2\}$) is a spanning forest of `cpbCircuit.capSubgraph`. -/
theorem cpbTree12_isSpanningForest : cpbTree12.IsSpanningForest cpbCircuit.capSubgraph := by
  have heEq : E(cpbTree12) ≃ Fin 2 :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.1 - 1, by
        have hm : e ∈ ({1, 2} : Set (Fin 4)) := he.2; fin_cases e <;> simp_all⟩
      invFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩,
        ⟨⟨trivial, cpbCircuit_mem_capEdges (by fin_cases i <;> decide)⟩,
          by fin_cases i <;> decide⟩⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        have hm : e ∈ ({1, 2} : Set (Fin 4)) := he.2; fin_cases e <;> simp_all
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hr12 : cpbTree12.Reachable 1 2 :=
    Graph.IsLink.reachable (G := cpbTree12) (e := 1)
      ⟨by simp, cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr20 : cpbTree12.Reachable 2 0 :=
    Graph.IsLink.reachable (G := cpbTree12) (e := 2)
      ⟨by simp, cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr01C : cpbCircuit.capSubgraph.Reachable 0 1 :=
    Graph.IsLink.reachable (G := cpbCircuit.capSubgraph) (e := 0)
      ⟨cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr12C : cpbCircuit.capSubgraph.Reachable 1 2 :=
    Graph.IsLink.reachable (G := cpbCircuit.capSubgraph) (e := 1)
      ⟨cpbCircuit_mem_capEdges (by decide), Or.inl ⟨rfl, rfl⟩⟩
  refine isSpanningForest_restrict_of_bucket cpbCircuit.capSubgraph
    cpbCircuit.vertexSet_capSubgraph {1, 2}
    (by change Fintype.card E(cpbTree12) + 1 = 3; rw [Fintype.card_congr heEq, Fintype.card_fin])
    (fun _ ↦ 0) (fun _ ↦ 0) (fun i ↦ by fin_cases i; rfl)
    (reach_all_of_root _ 0 fun z ↦ by
      fin_cases z
      · exact Graph.Reachable.refl trivial
      · exact (hr12.trans hr20).symm
      · exact hr20.symm)
    (reach_all_of_root _ 0 fun z ↦ by
      fin_cases z
      · exact Graph.Reachable.refl trivial
      · exact hr01C
      · exact hr01C.trans hr12C)

private lemma cpbTree01_fundPathMatrix_e2 (f : E(cpbTree01)) :
    fundPathMatrix cpbCircuit cpbTree01_isSpanningForest
        ⟨2, ⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩⟩ f = -1 := by
  let f₀ : E(cpbTree01) := ⟨0, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
  let f₁ : E(cpbTree01) := ⟨1, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
  let e₂ : E(cpbCircuit.capSubgraph) := ⟨2, ⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩⟩
  have hlink1 : cpbTree01.IsLink 1 2 1 :=
    ⟨by simp, cpbCircuit_mem_capEdges (by decide), Or.inr ⟨rfl, rfl⟩⟩
  have hlink0 : cpbTree01.IsLink 0 1 0 :=
    ⟨by simp, cpbCircuit_mem_capEdges (by decide), Or.inr ⟨rfl, rfl⟩⟩
  let p : cpbTree01.Walk 2 0 := .cons 1 hlink1 (.cons 0 hlink0 .nil)
  have hp : p.IsPath := by rw [Graph.Walk.isPath_def]; simp [p]
  have htail : (2 : Fin 3) = (cpbCircuit.capOrientation.tail e₂).1 := by
    rw [capOrientation_coe_tail]; rfl
  have hhead : (0 : Fin 3) = (cpbCircuit.capOrientation.head e₂).1 := by
    rw [capOrientation_coe_head]; rfl
  let p' : cpbTree01.Walk (cpbCircuit.capOrientation.tail e₂).1
      (cpbCircuit.capOrientation.head e₂).1 := htail ▸ hhead ▸ p
  have hp' : p'.IsPath := isPath_cast htail hhead hp
  have hfund : fundPath cpbCircuit cpbTree01_isSpanningForest e₂ = p' :=
    fundPath_eq_of_isPath cpbCircuit cpbTree01_isSpanningForest e₂ hp'
  have hwalk_eq : walkChain (cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le) p' =
      walkChain (cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le) p :=
    walkChain_cast _ htail hhead p
  rw [fundPathMatrix_def]; dsimp only
  rw [hfund, hwalk_eq]
  simp only [p, walkChain_cons, walkChain_nil, add_zero]
  have h0 : f₀.1 ≠ f₁.1 := by decide
  have hlink1_eq : (⟨1, hlink1.edge_mem⟩ : E(cpbTree01)) = f₁ := rfl
  have hlink0_eq : (⟨0, hlink0.edge_mem⟩ : E(cpbTree01)) = f₀ := rfl
  have h1t : ((cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le).tail f₁ :
      Fin 3) = 1 := by
    rw [capOrientation_restrict_coe_tail]; rfl
  have h0t : ((cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le).tail f₀ :
      Fin 3) = 0 := by
    rw [capOrientation_restrict_coe_tail]; rfl
  have h1cond : ¬ (((cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le).tail f₁ :
        Fin 3) = 2 ∧
      ((cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le).head f₁ :
        Fin 3) = 1) := by
    intro ⟨ht, _⟩; rw [h1t] at ht; exact absurd ht (by decide)
  have h0cond : ¬ (((cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le).tail f₀ :
        Fin 3) = 1 ∧
      ((cpbCircuit.capOrientation.restrict cpbTree01_isSpanningForest.le).head f₀ :
        Fin 3) = 0) := by
    intro ⟨ht, _⟩; rw [h0t] at ht; exact absurd ht (by decide)
  rw [hlink1_eq, hlink0_eq]
  simp only [h1cond, h0cond, ite_false, Pi.add_apply, Pi.neg_apply]
  have hff : f = f₀ ∨ f = f₁ := by
    have hm : f.1 ∈ ({0, 1} : Set (Fin 4)) := f.2.2
    rcases hm with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  rcases hff with rfl | rfl
  · simp [Pi.single_eq_same, Pi.single_eq_of_ne (Subtype.ext_iff.not.mpr h0)]
  · simp [Pi.single_eq_same, Pi.single_eq_of_ne (Subtype.ext_iff.not.mpr h0.symm)]

/-- Spanning-tree coordinates $Q_0 = q_0 - q_2$, $Q_1 = q_1 - q_2$,
$\Phi_0 = \varphi_1 - \varphi_0$, $\Phi_1 = \varphi_2 - \varphi_1$ on `cpbTree01`. -/
theorem cpbCircuit_forest_coords (q : E(cpbCircuit.capSubgraph) → ℝ)
    (φ : V(cpbCircuit.capSubgraph) → ℝ) :
    let f₀ : E(cpbTree01) := ⟨0, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
    let f₁ : E(cpbTree01) := ⟨1, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
    let e₀ : E(cpbCircuit.capSubgraph) := ⟨0, ⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩⟩
    let e₁ : E(cpbCircuit.capSubgraph) := ⟨1, ⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩⟩
    let e₂ : E(cpbCircuit.capSubgraph) := ⟨2, ⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩⟩
    forestCharges cpbCircuit cpbTree01_isSpanningForest q f₀ = q e₀ - q e₂ ∧
      forestCharges cpbCircuit cpbTree01_isSpanningForest q f₁ = q e₁ - q e₂ ∧
      forestFluxes cpbCircuit cpbTree01_isSpanningForest φ f₀ =
        φ ⟨1, trivial⟩ - φ ⟨0, trivial⟩ ∧
      forestFluxes cpbCircuit cpbTree01_isSpanningForest φ f₁ =
        φ ⟨2, trivial⟩ - φ ⟨1, trivial⟩ := by
  intro f₀ f₁ e₀ e₁ e₂
  let eCap : Fin 3 ≃ E(cpbCircuit.capSubgraph) :=
    finCapEdgeEquivLt cpbTail cpbHead (by decide : 3 ≤ 4) cpbGraph_connected
  have he0 : e₀ = eCap 0 := rfl
  have he1 : e₁ = eCap 1 := rfl
  have he2 : e₂ = eCap 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [forestCharges_apply, ← Fintype.sum_equiv eCap _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    change (fundPathMatrix cpbCircuit cpbTree01_isSpanningForest (eCap 0) f₀ : ℝ) * q (eCap 0) +
      (fundPathMatrix cpbCircuit cpbTree01_isSpanningForest (eCap 1) f₀ : ℝ) * q (eCap 1) +
      (fundPathMatrix cpbCircuit cpbTree01_isSpanningForest (eCap 2) f₀ : ℝ) * q (eCap 2) = _
    rw [fundPathMatrix_self_forest cpbCircuit cpbTree01_isSpanningForest (eCap 0) f₀ rfl,
      fundPathMatrix_ne_forest cpbCircuit cpbTree01_isSpanningForest (eCap 1) f₁ f₀ rfl
        (by decide : (1 : Fin 4) ≠ 0),
      ← he2, cpbTree01_fundPathMatrix_e2 f₀]
    norm_num [← he0, ← he2]; ring
  · rw [forestCharges_apply, ← Fintype.sum_equiv eCap _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    change (fundPathMatrix cpbCircuit cpbTree01_isSpanningForest (eCap 0) f₁ : ℝ) * q (eCap 0) +
      (fundPathMatrix cpbCircuit cpbTree01_isSpanningForest (eCap 1) f₁ : ℝ) * q (eCap 1) +
      (fundPathMatrix cpbCircuit cpbTree01_isSpanningForest (eCap 2) f₁ : ℝ) * q (eCap 2) = _
    rw [fundPathMatrix_ne_forest cpbCircuit cpbTree01_isSpanningForest (eCap 0) f₀ f₁ rfl
        (by decide : (0 : Fin 4) ≠ 1),
      fundPathMatrix_self_forest cpbCircuit cpbTree01_isSpanningForest (eCap 1) f₁ rfl,
      ← he2, cpbTree01_fundPathMatrix_e2 f₁]
    norm_num [← he1, ← he2]; ring
  · rw [forestFluxes_apply]
    have ht : cpbCircuit.capOrientation.tail
        ⟨f₀.1, cpbTree01_isSpanningForest.le.edgeSet_mono f₀.2⟩ = ⟨0, trivial⟩ :=
      Subtype.ext (by rw [capOrientation_coe_tail]; rfl)
    have hh : cpbCircuit.capOrientation.head
        ⟨f₀.1, cpbTree01_isSpanningForest.le.edgeSet_mono f₀.2⟩ = ⟨1, trivial⟩ :=
      Subtype.ext (by rw [capOrientation_coe_head]; rfl)
    rw [hh, ht]
  · rw [forestFluxes_apply]
    have ht : cpbCircuit.capOrientation.tail
        ⟨f₁.1, cpbTree01_isSpanningForest.le.edgeSet_mono f₁.2⟩ = ⟨1, trivial⟩ :=
      Subtype.ext (by rw [capOrientation_coe_tail]; rfl)
    have hh : cpbCircuit.capOrientation.head
        ⟨f₁.1, cpbTree01_isSpanningForest.le.edgeSet_mono f₁.2⟩ = ⟨2, trivial⟩ :=
      Subtype.ext (by rw [capOrientation_coe_head]; rfl)
    rw [hh, ht]

/-- Capacitive loop constraint $q_0/C + q_1/C_c + V_g = 0$ for `cpbCircuit`. -/
theorem cpbCircuit_loop_constraint {C C_c V_g : ℝ} (q : Fin 3 → ℝ) (φ_dot : Fin 3 → ℝ)
    (heom : ∀ e : Fin 3,
      ((finIncidenceMatrix cpbTail cpbHead).submatrix (fun i : Fin 3 ↦ ⟨i.1, by omega⟩) id *ᵥ
          φ_dot) e = ![q 0 / C, q 1 / C_c, V_g] e) :
    q 0 / C + q 1 / C_c + V_g = 0 := by
  let A := finIncidenceMatrix cpbTail cpbHead
  let capIdx : Fin 3 → Fin 4 := fun i ↦ ⟨i.1, by omega⟩
  let l : Fin 3 → ℝ := ![1, 1, 1]
  have hl : l ᵥ* (A.submatrix capIdx id) = 0 := by
    ext v; fin_cases v <;> simp [l, A, capIdx, finIncidenceMatrix_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, cpbTail, cpbHead]
  have hcon := left_null_constraint hl heom
  rw [Fin.sum_univ_three] at hcon
  simpa [l] using hcon

/-- Noether charge conservation $\dot{q}_1 - \dot{q}_2 = 0$ at node $v_2$ for `cpbCircuit`. -/
theorem cpbCircuit_noether_charge (dE_I : Unit → ℝ) (dq : Fin 3 → ℝ)
    (heom2 : ∑ e : Unit, finIncidenceMatrix cpbTail cpbHead 3 2 * dE_I e +
      ∑ e : Fin 3, finIncidenceMatrix cpbTail cpbHead (⟨e.1, by omega⟩) 2 * dq e = 0) :
    dq 1 - dq 2 = 0 := by
  rw [Fintype.sum_unique (ι := Unit), Fin.sum_univ_three] at heom2
  simp only [finIncidenceMatrix_apply, cpbHead, cpbTail] at heom2
  norm_num at heom2; linarith

/-- Reduced Cooper-pair box Lagrangian and Hamiltonian:
$H = \frac{(Q - C_c V_g)^2}{2(C + C_c)} - E_J\cos(2\pi\Phi/\phi_0)$ (up to a constant offset
$- \frac{1}{2} C_c V_g^2$). -/
theorem cpbCircuit_hamiltonian_reduction {C C_c V_g E_J φ₀ : ℝ}
    (hC : C ≠ 0) (hCc : C_c ≠ 0) (hsum : C + C_c ≠ 0)
    (Q φ₀' φ₁' φ₂' φ₀_dot φ₁_dot φ₂_dot : ℝ) :
    let q₂ := -(Q / C + V_g) / (1 / C + 1 / C_c)
    let q : Fin 3 → ℝ := ![Q + q₂, q₂, q₂]
    let φ : Fin 3 → ℝ := ![φ₀', φ₁', φ₂']
    let φ_dot : Fin 3 → ℝ := ![φ₀_dot, φ₁_dot, φ₂_dot]
    let A := finIncidenceMatrix cpbTail cpbHead
    let capIdx : Fin 3 → Fin 4 := fun i ↦ ⟨i.1, by omega⟩
    let indIdx : Unit → Fin 4 := fun _ ↦ 3
    let Φ := φ₁' - φ₀'
    let Φ_dot := φ₁_dot - φ₀_dot
    q 0 / C + q 1 / C_c + V_g = 0 ∧
      totalCircuitEnergy A indIdx
          (fun i x ↦ if i = 0 then linearCapEnergy C x
            else if i = 1 then linearCapEnergy C_c x else x * V_g)
          (fun _ x ↦ jjEnergy E_J φ₀ x) q φ =
        (Q - C_c * V_g) ^ 2 / (2 * (C + C_c)) + jjEnergy E_J φ₀ Φ -
          C_c * V_g ^ 2 / 2 ∧
      circuitLagrangian A capIdx indIdx
          (fun i x ↦ if i = 0 then linearCapEnergy C x
            else if i = 1 then linearCapEnergy C_c x else x * V_g)
          (fun _ x ↦ jjEnergy E_J φ₀ x) q φ φ_dot =
        Q * Φ_dot - ((Q - C_c * V_g) ^ 2 / (2 * (C + C_c)) + jjEnergy E_J φ₀ Φ -
          C_c * V_g ^ 2 / 2) := by
  intro q₂ q φ φ_dot A capIdx indIdx Φ Φ_dot
  have hq2_eq : q₂ = -(Q * C_c + V_g * C * C_c) / (C + C_c) := by
    have hinv : 1 / C + 1 / C_c = (C + C_c) / (C * C_c) := by field_simp; ring
    dsimp [q₂]; rw [hinv]; field_simp
  have hloop : q 0 / C + q 1 / C_c + V_g = 0 := by
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, hq2_eq]
    field_simp; ring
  have hind : (A *ᵥ φ) 3 = Φ := by rw [finIncidenceMatrix_mulVec_eq]; rfl
  have hetot : totalCircuitEnergy A indIdx
      (fun i x ↦ if i = 0 then linearCapEnergy C x
        else if i = 1 then linearCapEnergy C_c x else x * V_g)
      (fun _ x ↦ jjEnergy E_J φ₀ x) q φ =
      (Q - C_c * V_g) ^ 2 / (2 * (C + C_c)) + jjEnergy E_J φ₀ Φ -
        C_c * V_g ^ 2 / 2 := by
    rw [totalCircuitEnergy_def, Fintype.sum_unique (ι := Unit), Fin.sum_univ_three]
    simp only [q, indIdx, hind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      linearCapEnergy_def, hq2_eq]
    norm_num; field_simp; ring
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) = Q * Φ_dot := by
    rw [dotProduct_submatrix_finIncidenceMatrix_mulVec, Fin.sum_univ_three]
    simp only [q, capIdx, φ_dot, cpbHead, cpbTail, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Φ_dot]
    norm_num; ring
  refine ⟨hloop, hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

/-- Single-edge exchange witness `cpbTree01 → cpbTree12` on `cpbCircuit`: exchanging $e_0$ for
$e_2$ with $\mathcal{A} = \{e_1\}$ gives $K_{e_2 e_0}(\mathcal{T}_{01}) = -1$,
$K_{e_2 e_1}(\mathcal{T}_{01}) = -1$, and transition matrix entry
$\Sigma_{\mathbb{Z}}(\mathcal{T}_{01}, \mathcal{T}_{12})_{e_0, e_1} = -1$ (matching
$-K_{e_2 e_1}(\mathcal{T}_{01}) / K_{e_2 e_0}(\mathcal{T}_{01}) = -(-1)/(-1) = -1$). -/
theorem cpbCircuit_singleEdge_exchange_witness :
    let hF01 := cpbTree01_isSpanningForest
    let hF12 := cpbTree12_isSpanningForest
    let f₀_01 : E(cpbTree01) := ⟨0, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
    let f₁_01 : E(cpbTree01) := ⟨1, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
    let f₁_12 : E(cpbTree12) := ⟨1, ⟨⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩, by decide⟩⟩
    let e₂ : E(cpbCircuit.capSubgraph) := ⟨2, ⟨trivial, cpbCircuit_mem_capEdges (by decide)⟩⟩
    IsSingleEdgeExchange cpbTree01 cpbTree12 ∧
      fundPathMatrix cpbCircuit hF01 e₂ f₀_01 = -1 ∧
      fundPathMatrix cpbCircuit hF01 e₂ f₁_01 = -1 ∧
      forestTransitionMatrixInt cpbCircuit hF01 hF12 f₀_01 f₁_12 = -1 := by
  intro hF01 hF12 f₀_01 f₁_01 f₁_12 e₂
  have hEF01 : E(cpbTree01) = insert 0 ({1} : Set (Fin 4)) := by
    ext e; constructor
    · intro he; exact he.2
    · intro he; exact ⟨⟨trivial, by rcases he with rfl | rfl <;>
        exact cpbCircuit_mem_capEdges (by decide)⟩, he⟩
  have hEF12 : E(cpbTree12) = insert 2 ({1} : Set (Fin 4)) := by
    ext e; constructor
    · intro he
      rcases he.2 with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · intro he; refine ⟨⟨trivial, ?_⟩, ?_⟩
      · rcases he with rfl | rfl <;> exact cpbCircuit_mem_capEdges (by decide)
      · rcases he with rfl | rfl <;> simp
  have hK0 := cpbTree01_fundPathMatrix_e2 f₀_01
  have hK1 := cpbTree01_fundPathMatrix_e2 f₁_01
  have hrow := forestTransitionMatrixInt_exchange_pivot_row cpbCircuit hF01 hF12
    (by simp : (0 : Fin 4) ∉ ({1} : Set (Fin 4))) hEF01 hEF12 f₁_12
    (by decide : f₁_12.1 ≠ (2 : Fin 4))
  have hf0_eq : (⟨0, hEF01 ▸ Set.mem_insert 0 ({1} : Set (Fin 4))⟩ : E(cpbTree01)) = f₀_01 := rfl
  have he2_eq : (⟨2, hF12.le.edgeSet_mono (hEF12 ▸ Set.mem_insert 2 ({1} : Set (Fin 4)))⟩ :
      E(cpbCircuit.capSubgraph)) = e₂ := rfl
  have hf1_eq : (⟨f₁_12.1, hEF01 ▸ Set.mem_insert_of_mem 0
      ((Set.mem_insert_iff.mp (hEF12 ▸ f₁_12.2)).resolve_left
        (by decide : f₁_12.1 ≠ (2 : Fin 4)))⟩ : E(cpbTree01)) = f₁_01 := rfl
  rw [hf0_eq, he2_eq, hf1_eq, hK0, hK1] at hrow
  norm_num at hrow
  exact ⟨⟨0, 2, {1}, by decide, by simp, by simp, hEF01, hEF12⟩, hK0, hK1, hrow⟩

end Section4_3

/-! ### Section 4.4: External Flux in Fluxonium (`fluxoniumCircuit`) -/

section Section4_4

/-- Two-node, three-branch fluxonium circuit: `e₀ : 0 → 1` ($C$), `e₁ : 0 → 1` ($E_J$),
`e₂ : 0 → 1` ($L$ with inductive bias). -/
def fluxoniumCircuit : Circuit (Fin 2) (Fin 3) := twoNodeSingleCapCircuit 3 (by decide)

/-- `Fintype` instance on vertices of `fluxoniumCircuit.graph`. -/
instance instFintypeVertexFluxoniumCircuit : Fintype V(fluxoniumCircuit.graph) :=
  inferInstanceAs (Fintype V((twoNodeSingleCapCircuit 3 (by decide)).graph))

/-- `Fintype` instance on edges of `fluxoniumCircuit.graph`. -/
instance instFintypeEdgeFluxoniumCircuit : Fintype E(fluxoniumCircuit.graph) :=
  inferInstanceAs (Fintype E((twoNodeSingleCapCircuit 3 (by decide)).graph))

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 1 \end{pmatrix}$ of
`fluxoniumCircuit`. -/
theorem fluxoniumCircuit_capIncidenceMatrix :
    (fluxoniumCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt (twoNodeTail 3) (twoNodeHead 3) (by decide)
          (twoNodeGraph_connected (by decide)))
        (finCapVertEquiv (twoNodeTail 3) (twoNodeHead 3) {e : Fin 3 | e.1 < 1}
          (twoNodeGraph_connected (by decide))) =
      !![(-1 : ℝ), 1] :=
  twoNodeSingleCapCircuit_capIncidenceMatrix (by decide)

/-- Topological invariants of `fluxoniumCircuit`: $|\Gamma_I| = 1$, $\mathrm{rank}(\Omega) = 1$,
$b_1(C) = 0$, $g = 0$, and $|\Gamma_C| = 1$. -/
theorem fluxoniumCircuit_invariants :
    Fintype.card fluxoniumCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (fluxoniumCircuit.capIncidenceMatrix ℝ) = 1 ∧
      fluxoniumCircuit.capCycleRank = 0 ∧
      fluxoniumCircuit.capGenus = 0 ∧
      Fintype.card fluxoniumCircuit.capShuntedIslands = 1 :=
  twoNodeSingleCapCircuit_invariants (m := 3) (by decide) (by decide)

/-- Completing the square for the fluxonium inductive and external-bias energy:
$\frac{\Phi^2}{2L} + M I_s \Phi = \frac{(\Phi - \phi_{\mathrm{ext}})^2}{2L} -
\frac{\phi_{\mathrm{ext}}^2}{2L}$ when $\phi_{\mathrm{ext}} = -L M I_s$. -/
theorem fluxoniumCircuit_energy_reduction {L M I_s φ₀ E_J C Q Φ : ℝ} (hL : L ≠ 0) :
    let φ_ext := -(L * M * I_s)
    linearCapEnergy C Q + jjEnergy E_J φ₀ Φ + linearIndEnergy L Φ + M * I_s * Φ =
      linearCapEnergy C Q + jjEnergy E_J φ₀ Φ + linearIndEnergy L (Φ - φ_ext) -
        φ_ext ^ 2 / (2 * L) := by
  intro φ_ext; simp only [linearCapEnergy_def, linearIndEnergy_def, φ_ext]; field_simp; ring

/-- Exact fluxonium Lagrangian obtained from `circuitLagrangian`:
$L = Q\dot{\Phi} - \frac{Q^2}{2C} + E_J\cos(2\pi\Phi/\phi_0) -
\frac{(\Phi - \phi_{\mathrm{ext}})^2}{2L} + \frac{\phi_{\mathrm{ext}}^2}{2L}$. -/
theorem fluxoniumCircuit_lagrangian_reduction {C L M I_s E_J φ₀ : ℝ} (hL : L ≠ 0)
    (q : Unit → ℝ) (φ φ_dot : Fin 2 → ℝ) :
    let A := finIncidenceMatrix (twoNodeTail 3) (twoNodeHead 3)
    let capIdx : Unit → Fin 3 := fun _ ↦ 0
    let indIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1 + 1, by omega⟩
    let Q := q ()
    let Φ := φ 1 - φ 0
    let φ_ext := -(L * M * I_s)
    circuitLagrangian A capIdx indIdx (fun _ x ↦ linearCapEnergy C x)
        (fun i x ↦ ![jjEnergy E_J φ₀ x, linearIndEnergy L x + M * I_s * x] i) q φ φ_dot =
      Q * (φ_dot 1 - φ_dot 0) - linearCapEnergy C Q - jjEnergy E_J φ₀ Φ -
        linearIndEnergy L (Φ - φ_ext) + φ_ext ^ 2 / (2 * L) := by
  intro A capIdx indIdx Q Φ φ_ext
  have hred := twoNodeSingleCapCircuit_reduction_m3 (linearCapEnergy C)
    (jjEnergy E_J φ₀) (fun x ↦ linearIndEnergy L x + M * I_s * x) q φ φ_dot
  have hlag_eq : circuitLagrangian A capIdx indIdx (fun _ x ↦ linearCapEnergy C x)
      (fun i x ↦ ![jjEnergy E_J φ₀ x, linearIndEnergy L x + M * I_s * x] i) q φ φ_dot =
      circuitLagrangian A capIdx indIdx (fun _ x ↦ linearCapEnergy C x)
        (fun i x ↦ ![jjEnergy E_J φ₀,
          fun x ↦ linearIndEnergy L x + M * I_s * x] i x) q φ φ_dot := by
    congr 1; funext i x; fin_cases i <;> rfl
  rw [hlag_eq, hred.2]
  simp only [linearCapEnergy_def, linearIndEnergy_def, φ_ext]; field_simp; ring

/-- Sign discrepancy witness for the fluxonium Lagrangian capacitive term: writing $+Q^2/(2C)$
instead of $-Q^2/(2C)$ in $L$ disagrees with $L = -E_{\mathrm{tot}} + Q\dot{\Phi}$ by $Q^2/C$
whenever $C \neq 0$ and $Q \neq 0$. -/
theorem fluxonium_lagrangian_cap_sign_erratum {C L M I_s E_J φ₀ Q Φ Φ_dot : ℝ}
    (hC : C ≠ 0) (hL : L ≠ 0) (hQ : Q ≠ 0) :
    let A := finIncidenceMatrix (twoNodeTail 3) (twoNodeHead 3)
    let capIdx : Unit → Fin 3 := fun _ ↦ 0
    let indIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1 + 1, by omega⟩
    let L_source := Q * Φ_dot + Q ^ 2 / (2 * C) + E_J * Real.cos (2 * Real.pi * Φ / φ₀) -
      (Φ - (-(L * M * I_s))) ^ 2 / (2 * L)
    let L_true := Q * Φ_dot - Q ^ 2 / (2 * C) + E_J * Real.cos (2 * Real.pi * Φ / φ₀) -
      (Φ - (-(L * M * I_s))) ^ 2 / (2 * L)
    L_true =
        circuitLagrangian A capIdx indIdx (fun _ x ↦ linearCapEnergy C x)
            (fun i x ↦ ![jjEnergy E_J φ₀ x, linearIndEnergy L x + M * I_s * x] i)
            (fun _ ↦ Q) ![0, Φ] ![0, Φ_dot] -
          (L * M * I_s) ^ 2 / (2 * L) ∧
      L_source - L_true = Q ^ 2 / C ∧
      L_source ≠ L_true := by
  intro A capIdx indIdx L_source L_true
  have hred := fluxoniumCircuit_lagrangian_reduction (C := C) (M := M) (I_s := I_s)
    (E_J := E_J) (φ₀ := φ₀) hL (fun _ ↦ Q) ![0, Φ] ![0, Φ_dot]
  have hlag_eq : L_true =
      circuitLagrangian A capIdx indIdx (fun _ x ↦ linearCapEnergy C x)
          (fun i x ↦ ![jjEnergy E_J φ₀ x, linearIndEnergy L x + M * I_s * x] i)
          (fun _ ↦ Q) ![0, Φ] ![0, Φ_dot] -
        (L * M * I_s) ^ 2 / (2 * L) := by
    rw [hred]
    simp only [linearCapEnergy_def, jjEnergy_def, linearIndEnergy_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    ring
  have hdiff : L_source - L_true = Q ^ 2 / C := by dsimp [L_source, L_true]; ring
  refine ⟨hlag_eq, hdiff, fun h ↦ ?_⟩
  rw [h, sub_self] at hdiff
  exact div_ne_zero (pow_ne_zero 2 hQ) hC hdiff.symm

/-- Sign discrepancy witness for the fluxonium bias coupling: $E = -M I_s \Phi$ produces
$+M I_s \Phi$ in $L$, completing the square to $-\frac{1}{2L}(\Phi - L M I_s)^2$ (plus constant),
rather than $-\frac{1}{2L}(\Phi - \phi_{\mathrm{ext}})^2$ with $\phi_{\mathrm{ext}} = -L M I_s$. -/
theorem fluxonium_bias_sign_erratum {L M I_s Φ : ℝ} (hL : L ≠ 0) (hM : M ≠ 0)
    (hI : I_s ≠ 0) (hΦ : Φ ≠ 0) :
    let L_of_434 := -(Φ ^ 2 / (2 * L)) - M * I_s * (-Φ)
    let L_of_435 := -(Φ ^ 2 / (2 * L)) - M * I_s * Φ
    L_of_434 = -(Φ - L * M * I_s) ^ 2 / (2 * L) + (L * M * I_s) ^ 2 / (2 * L) ∧
      L_of_435 = -(Φ - (-(L * M * I_s))) ^ 2 / (2 * L) + (-(L * M * I_s)) ^ 2 / (2 * L) ∧
      L_of_434 ≠ L_of_435 := by
  intro L_of_434 L_of_435
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · dsimp [L_of_434]; field_simp; ring
  · dsimp [L_of_435]; field_simp; ring
  · have h0 : 2 * M * I_s * Φ = 0 := by dsimp [L_of_434, L_of_435] at h; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hM) hI) hΦ h0

end Section4_4

/-! ### Section 4.5: Flux-Tunable Transmon (`tunableTransmonCircuit`) -/

section Section4_5

/-- Tail incidence map for the 4-node, 6-branch flux-tunable transmon:
capacitors `e₀ : 0 → 3` ($C$), `e₁ : 2 → 1` ($C$); flux batteries `e₂ : 3 → 2`
($\alpha\phi_{\mathrm{ext}}$), `e₃ : 1 → 0` ($\beta\phi_{\mathrm{ext}}$); JJs `e₄ : 3 → 0`
($E_{J1}$), `e₅ : 1 → 2` ($E_{J2}$). -/
def tunableTransmonTail : Fin 6 → Fin 4 := ![0, 2, 3, 1, 3, 1]

/-- Head incidence map for the flux-tunable transmon. -/
def tunableTransmonHead : Fin 6 → Fin 4 := ![3, 1, 2, 0, 0, 2]

/-- Connectedness of the flux-tunable transmon multigraph. -/
theorem tunableTransmonGraph_connected :
    (finCircuitGraph tunableTransmonTail tunableTransmonHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  have h03 : (finCircuitGraph tunableTransmonTail tunableTransmonHead).Reachable 0 3 :=
    Graph.IsLink.reachable (e := 0) (Or.inl ⟨rfl, rfl⟩)
  have h32 : (finCircuitGraph tunableTransmonTail tunableTransmonHead).Reachable 3 2 :=
    Graph.IsLink.reachable (e := 2) (Or.inl ⟨rfl, rfl⟩)
  have h21 : (finCircuitGraph tunableTransmonTail tunableTransmonHead).Reachable 2 1 :=
    Graph.IsLink.reachable (e := 1) (Or.inl ⟨rfl, rfl⟩)
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact (h03.trans h32).trans h21
  · exact h03.trans h32
  · exact h03

/-- Four-node, six-branch flux-tunable transmon with four capacitive branches `{0, 1, 2, 3}`
(two capacitors and two voltage batteries) and two Josephson junctions `{4, 5}`. -/
def tunableTransmonCircuit : Circuit (Fin 4) (Fin 6) :=
  finCircuit tunableTransmonTail tunableTransmonHead {e : Fin 6 | e.1 < 4}
    tunableTransmonGraph_connected

/-- `Fintype` instance on vertices of `tunableTransmonCircuit.graph`. -/
instance instFintypeVertexTunableTransmonCircuit : Fintype V(tunableTransmonCircuit.graph) :=
  Fintype.ofEquiv (Fin 4) (Equiv.Set.univ (Fin 4)).symm

/-- `Fintype` instance on edges of `tunableTransmonCircuit.graph`. -/
instance instFintypeEdgeTunableTransmonCircuit : Fintype E(tunableTransmonCircuit.graph) :=
  Fintype.ofEquiv (Fin 6) (Equiv.Set.univ (Fin 6)).symm

/-- Capacitive incidence matrix $\Omega$ of `tunableTransmonCircuit`. -/
theorem tunableTransmonCircuit_capIncidenceMatrix :
    (tunableTransmonCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt tunableTransmonTail tunableTransmonHead (by decide)
          tunableTransmonGraph_connected)
        (finCapVertEquiv tunableTransmonTail tunableTransmonHead {e : Fin 6 | e.1 < 4}
          tunableTransmonGraph_connected) =
      !![(-1 : ℝ), 0, 0, 1; 0, 1, -1, 0; 0, 0, 1, -1; 1, -1, 0, 0] := by
  refine finCircuit_capIncidenceMatrix_eq tunableTransmonTail tunableTransmonHead
    {e : Fin 6 | e.1 < 4} tunableTransmonGraph_connected (fun i ↦ ⟨i.1, by omega⟩)
    _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i <;> fin_cases v <;>
    norm_num [tunableTransmonHead, tunableTransmonTail]

private def tunableTransmonIndBucket : Fin 4 → Fin 2 := ![0, 1, 1, 0]

private lemma tunableTransmon_ind_reach (a b : Fin 4) :
    tunableTransmonCircuit.indSubgraph.Reachable a b ↔
      tunableTransmonIndBucket a = tunableTransmonIndBucket b := by
  have hr30 : tunableTransmonCircuit.indSubgraph.Reachable 3 0 :=
    Graph.IsLink.reachable (G := tunableTransmonCircuit.indSubgraph) (e := 4)
      ⟨(finCircuit_indEdges_iff tunableTransmonTail tunableTransmonHead {e : Fin 6 | e.1 < 4}
        tunableTransmonGraph_connected 4).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩
  have hr12 : tunableTransmonCircuit.indSubgraph.Reachable 1 2 :=
    Graph.IsLink.reachable (G := tunableTransmonCircuit.indSubgraph) (e := 5)
      ⟨(finCircuit_indEdges_iff tunableTransmonTail tunableTransmonHead {e : Fin 6 | e.1 < 4}
        tunableTransmonGraph_connected 5).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => rfl
    | @cons u w z e he p ih =>
      have he45 : e = 4 ∨ e = 5 := by
        have hlt : ¬ e.1 < 4 :=
          (finCircuit_indEdges_iff tunableTransmonTail tunableTransmonHead {e : Fin 6 | e.1 < 4}
            tunableTransmonGraph_connected e).mp he.1
        fin_cases e <;> simp_all
      exact (by rcases he45 with rfl | rfl <;>
        (rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) :
        tunableTransmonIndBucket u = tunableTransmonIndBucket w).trans ih
  · fin_cases a <;> fin_cases b <;> simp only [tunableTransmonIndBucket] at hb
    all_goals first | exact absurd hb (by decide) | exact Graph.Reachable.refl trivial
                    | exact hr30 | exact hr30.symm | exact hr12 | exact hr12.symm

/-- Topological invariants of `tunableTransmonCircuit`: $|\Gamma_I| = 1$,
$\mathrm{rank}(\Omega) = 3$, $b_1(C) = 1$, $g = 1$, and $|\Gamma_C| = 2$. -/
theorem tunableTransmonCircuit_invariants :
    Fintype.card tunableTransmonCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (tunableTransmonCircuit.capIncidenceMatrix ℝ) = 3 ∧
      tunableTransmonCircuit.capCycleRank = 1 ∧
      tunableTransmonCircuit.capGenus = 1 ∧
      Fintype.card tunableTransmonCircuit.capShuntedIslands = 2 := by
  let eCap := finCapEdgeEquivLt (nC := 4) tunableTransmonTail tunableTransmonHead (by decide)
    tunableTransmonGraph_connected
  have h03 : tunableTransmonCircuit.capSubgraph.Reachable 0 3 :=
    Graph.IsLink.reachable (G := tunableTransmonCircuit.capSubgraph) (e := 0)
      ⟨(eCap 0).2.2, Or.inl ⟨rfl, rfl⟩⟩
  have h32 : tunableTransmonCircuit.capSubgraph.Reachable 3 2 :=
    Graph.IsLink.reachable (G := tunableTransmonCircuit.capSubgraph) (e := 2)
      ⟨(eCap 2).2.2, Or.inl ⟨rfl, rfl⟩⟩
  have h21 : tunableTransmonCircuit.capSubgraph.Reachable 2 1 :=
    Graph.IsLink.reachable (G := tunableTransmonCircuit.capSubgraph) (e := 1)
      ⟨(eCap 1).2.2, Or.inl ⟨rfl, rfl⟩⟩
  refine finCircuit_invariants_of_cap_connected tunableTransmonCircuit rfl eCap 0 (fun z ↦ ?_)
    tunableTransmonIndBucket ![0, 1] (fun i ↦ by fin_cases i <;> decide)
    tunableTransmon_ind_reach (by decide) (by decide)
  fin_cases z
  · exact Graph.Reachable.refl trivial
  · exact (h03.trans h32).trans h21
  · exact h03.trans h32
  · exact h03

/-- Capacitive loop constraint $q_0/C + q_1/C + \alpha\dot{\phi}_{\mathrm{ext}} +
\beta\dot{\phi}_{\mathrm{ext}} = 0$ for `tunableTransmonCircuit`. -/
theorem tunableTransmonCircuit_loop_constraint {C α β φ_ext_dot : ℝ}
    (q : Fin 4 → ℝ) (φ_dot : Fin 4 → ℝ)
    (heom : ∀ e : Fin 4,
      ((finIncidenceMatrix tunableTransmonTail tunableTransmonHead).submatrix
        (fun i : Fin 4 ↦ ⟨i.1, by omega⟩) id *ᵥ φ_dot) e =
        ![q 0 / C, q 1 / C, α * φ_ext_dot, β * φ_ext_dot] e) :
    q 0 / C + q 1 / C + (α + β) * φ_ext_dot = 0 := by
  let A := finIncidenceMatrix tunableTransmonTail tunableTransmonHead
  let capIdx : Fin 4 → Fin 6 := fun i ↦ ⟨i.1, by omega⟩
  let l : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hl : l ᵥ* (A.submatrix capIdx id) = 0 := by
    ext v; fin_cases v <;> simp [l, A, capIdx, finIncidenceMatrix_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, tunableTransmonTail, tunableTransmonHead]
  have hcon := left_null_constraint hl heom
  rw [Fin.sum_univ_four] at hcon
  simp only [l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, one_mul] at hcon
  norm_num at hcon
  linarith

/-- Reduced Lagrangian and Hamiltonian for `tunableTransmonCircuit` under $\alpha + \beta = 1$,
$Q = q_0 - q_1$, $\Phi = \varphi_2 - \varphi_0$, with capacitive loop constraint
$q_0 + q_1 = -C\dot{\phi}_{\mathrm{ext}}$ and battery branch fluxes
$\varphi_2 - \varphi_3 = \alpha\phi_{\mathrm{ext}}$ and
$\varphi_0 - \varphi_1 = \beta\phi_{\mathrm{ext}}$, holding identically for arbitrary
Lagrange-multiplier battery charges `q₂ q₃`. -/
theorem tunableTransmonCircuit_hamiltonian_reduction
    {C α β φ_ext φ_ext_dot E_J1 E_J2 φ₀ : ℝ} (hC : C ≠ 0) (hαβ : α + β = 1)
    (Q q₂ q₃ φ₀_val φ₂_val φ₀_dot φ₂_dot : ℝ) :
    let q₀ := (Q - C * φ_ext_dot) / 2
    let q₁ := -(Q + C * φ_ext_dot) / 2
    let Φ := φ₂_val - φ₀_val
    let Φ_dot := φ₂_dot - φ₀_dot
    let φ₁_dot := φ₀_dot - β * φ_ext_dot
    let φ₃_dot := φ₂_dot - α * φ_ext_dot
    let q : Fin 4 → ℝ := ![q₀, q₁, q₂, q₃]
    let φ : Fin 4 → ℝ := ![φ₀_val, φ₀_val - β * φ_ext, φ₂_val, φ₂_val - α * φ_ext]
    let φ_dot : Fin 4 → ℝ := ![φ₀_dot, φ₁_dot, φ₂_dot, φ₃_dot]
    let A := finIncidenceMatrix tunableTransmonTail tunableTransmonHead
    let capIdx : Fin 4 → Fin 6 := fun i ↦ ⟨i.1, by omega⟩
    let indIdx : Fin 2 → Fin 6 := ![4, 5]
    let H_eff := Q ^ 2 / (4 * C) + jjEnergy E_J1 φ₀ (Φ - α * φ_ext) +
      jjEnergy E_J2 φ₀ (Φ + β * φ_ext) + (α - β) / 2 * Q * φ_ext_dot
    q 0 - q 1 = Q ∧
      q 0 + q 1 = -(C * φ_ext_dot) ∧
      circuitLagrangian A capIdx indIdx
          (fun i x ↦ if i.1 < 2 then linearCapEnergy C x
            else if i = 2 then α * φ_ext_dot * x else β * φ_ext_dot * x)
          (fun i x ↦ ![jjEnergy E_J1 φ₀ x, jjEnergy E_J2 φ₀ x] i) q φ φ_dot =
        Q * Φ_dot - H_eff + C * φ_ext_dot ^ 2 / 4 := by
  intro q₀ q₁ Φ Φ_dot φ₁_dot φ₃_dot q φ φ_dot A capIdx indIdx H_eff
  have hind4 : (A *ᵥ φ) 4 = -(Φ - α * φ_ext) := by
    rw [finIncidenceMatrix_mulVec_eq]; dsimp [tunableTransmonHead, tunableTransmonTail, φ, Φ]; ring
  have hind5 : (A *ᵥ φ) 5 = Φ + β * φ_ext := by
    rw [finIncidenceMatrix_mulVec_eq]; dsimp [tunableTransmonHead, tunableTransmonTail, φ, Φ]; ring
  have hjj1 : jjEnergy E_J1 φ₀ (-(Φ - α * φ_ext)) = jjEnergy E_J1 φ₀ (Φ - α * φ_ext) := by
    have hneg : 2 * Real.pi * -(Φ - α * φ_ext) / φ₀ =
        -(2 * Real.pi * (Φ - α * φ_ext) / φ₀) := by ring
    rw [jjEnergy_def, jjEnergy_def, hneg, Real.cos_neg]
  have hcap_sum : linearCapEnergy C q₀ + linearCapEnergy C q₁ =
      Q ^ 2 / (4 * C) + C * φ_ext_dot ^ 2 / 4 := by
    simp only [linearCapEnergy_def, q₀, q₁]; field_simp; ring
  have hetot : totalCircuitEnergy A indIdx
      (fun i x ↦ if i.1 < 2 then linearCapEnergy C x
        else if i = 2 then α * φ_ext_dot * x else β * φ_ext_dot * x)
      (fun i x ↦ ![jjEnergy E_J1 φ₀ x, jjEnergy E_J2 φ₀ x] i) q φ =
      Q ^ 2 / (4 * C) + C * φ_ext_dot ^ 2 / 4 +
        α * φ_ext_dot * q₂ + β * φ_ext_dot * q₃ +
        jjEnergy E_J1 φ₀ (Φ - α * φ_ext) + jjEnergy E_J2 φ₀ (Φ + β * φ_ext) := by
    rw [totalCircuitEnergy_def, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [q, indIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, hind4, hind5, hjj1]
    norm_num; linarith
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) =
      q₀ * (φ₃_dot - φ₀_dot) + q₁ * (φ₁_dot - φ₂_dot) +
        q₂ * (φ₂_dot - φ₃_dot) + q₃ * (φ₀_dot - φ₁_dot) := by
    rw [dotProduct_submatrix_finIncidenceMatrix_mulVec, Fin.sum_univ_four]
    simp only [q, capIdx, φ_dot, tunableTransmonHead, tunableTransmonTail, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  refine ⟨by dsimp [q, q₀, q₁]; ring, by dsimp [q, q₀, q₁]; ring, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]
  have hval : q₀ * (φ₃_dot - φ₀_dot) + q₁ * (φ₁_dot - φ₂_dot) +
      q₂ * (φ₂_dot - φ₃_dot) + q₃ * (φ₀_dot - φ₁_dot) -
      (Q ^ 2 / (4 * C) + C * φ_ext_dot ^ 2 / 4 + α * φ_ext_dot * q₂ + β * φ_ext_dot * q₃) =
      Q * Φ_dot - (Q ^ 2 / (4 * C) + (α - β) / 2 * Q * φ_ext_dot) +
        C * φ_ext_dot ^ 2 / 4 := by
    have hα : α = 1 - β := by linarith
    dsimp [q₀, q₁, Φ_dot, φ₁_dot, φ₃_dot]
    rw [hα]; ring
  dsimp [H_eff]; linarith

/-- Type-2 canonical transformation `G(Φ, Q̃, t) = Q̃ * (Φ - φ_ext(t) / 2)` transforming the
asymmetric gauge $(\alpha = 1, \beta = 0)$ into the irrotational gauge
$(\alpha = 1/2, \beta = 1/2)$, removing the $\frac{1}{2} Q \dot{\phi}_{\mathrm{ext}}$ term. -/
theorem tunableTransmon_generatingFunction_derivs
    (φ_ext : ℝ → ℝ) (φ_ext_dot : ℝ) (t Φ Q_tilde : ℝ)
    (hφ : HasDerivAt φ_ext φ_ext_dot t) :
    let G : ℝ → ℝ → ℝ → ℝ := fun Φ' Q' s ↦ Q' * (Φ' - φ_ext s / 2)
    HasDerivAt (fun Φ' ↦ G Φ' Q_tilde t) Q_tilde Φ ∧
      HasDerivAt (fun Q' ↦ G Φ Q' t) (Φ - φ_ext t / 2) Q_tilde ∧
      HasDerivAt (fun s ↦ G Φ Q_tilde s) (-(Q_tilde * φ_ext_dot / 2)) t := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun Φ' : ℝ ↦ Φ' - φ_ext t / 2) 1 Φ :=
      (hasDerivAt_id Φ).sub_const (φ_ext t / 2)
    simpa [G, mul_one] using hlin.const_mul Q_tilde
  · simpa [G, one_mul] using (hasDerivAt_id Q_tilde).mul_const (Φ - φ_ext t / 2)
  · have hdiv : HasDerivAt (fun s ↦ Φ - φ_ext s / 2) (-(φ_ext_dot / 2)) t := by
      convert (hasDerivAt_const t Φ).fun_sub (hφ.div_const 2) using 1
      ring
    convert hdiv.const_mul Q_tilde using 1; ring

/-- Gauge transformation identity `H̃(Φ̃, Q̃) = H(Φ, Q) + ∂G/∂t` relating $\alpha = 1, \beta = 0$
to the irrotational gauge $\alpha = 1/2, \beta = 1/2$. -/
theorem tunableTransmon_irrotational_gauge (C E_J1 E_J2 φ₀ Φ Q_tilde φ_ext φ_ext_dot : ℝ) :
    let H_asym := Q_tilde ^ 2 / (4 * C) + jjEnergy E_J1 φ₀ (Φ - φ_ext) +
      jjEnergy E_J2 φ₀ Φ + (1 : ℝ) / 2 * Q_tilde * φ_ext_dot
    let Φ_tilde := Φ - φ_ext / 2
    let H_irrot := Q_tilde ^ 2 / (4 * C) + jjEnergy E_J1 φ₀ (Φ_tilde - φ_ext / 2) +
      jjEnergy E_J2 φ₀ (Φ_tilde + φ_ext / 2)
    H_irrot = H_asym + (-(Q_tilde * φ_ext_dot / 2)) := by
  intro H_asym Φ_tilde H_irrot
  have h1 : Φ_tilde - φ_ext / 2 = Φ - φ_ext := by dsimp [Φ_tilde]; ring
  have h2 : Φ_tilde + φ_ext / 2 = Φ := by dsimp [Φ_tilde]; ring
  dsimp [H_irrot, H_asym]
  rw [h1, h2]
  ring

end Section4_5

/-! ### Section 4.6: Singular QPS Circuit and Series-Inductance Regularization -/

section Section4_6

/-- Tail incidence map for the singular parallel QPS circuit:
`e₀ : 0 → 1` ($C$), `e₁ : 1 → 0` (QPS), `e₂ : 0 → 1` ($L$). -/
def singularQpsTail : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Head incidence map for the singular parallel QPS circuit. -/
def singularQpsHead : Fin 3 → Fin 2 := ![1, 0, 1]

/-- Connectedness of the singular parallel QPS multigraph. -/
theorem singularQpsGraph_connected :
    (finCircuitGraph singularQpsTail singularQpsHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (e := 0) (Or.inl ⟨rfl, rfl⟩)

/-- Two-node, three-branch singular parallel QPS circuit: `e₀ : 0 → 1` ($C$), `e₁ : 1 → 0` (QPS),
`e₂ : 0 → 1` ($L$). -/
def singularQpsCircuit : Circuit (Fin 2) (Fin 3) :=
  finCircuit singularQpsTail singularQpsHead {e : Fin 3 | e.1 < 2} singularQpsGraph_connected

/-- `Fintype` instance on vertices of `singularQpsCircuit.graph`. -/
instance instFintypeVertexSingularQpsCircuit : Fintype V(singularQpsCircuit.graph) :=
  inferInstanceAs (Fintype V(finCircuitGraph singularQpsTail singularQpsHead))

/-- `Fintype` instance on edges of `singularQpsCircuit.graph`. -/
instance instFintypeEdgeSingularQpsCircuit : Fintype E(singularQpsCircuit.graph) :=
  inferInstanceAs (Fintype E(finCircuitGraph singularQpsTail singularQpsHead))

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$ of
`singularQpsCircuit`. -/
theorem singularQpsCircuit_capIncidenceMatrix :
    (singularQpsCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt singularQpsTail singularQpsHead (by decide) singularQpsGraph_connected)
        (finCapVertEquiv singularQpsTail singularQpsHead {e : Fin 3 | e.1 < 2}
          singularQpsGraph_connected) =
      !![(-1 : ℝ), 1; 1, -1] := by
  refine finCircuit_capIncidenceMatrix_eq singularQpsTail singularQpsHead {e : Fin 3 | e.1 < 2}
    singularQpsGraph_connected (fun i ↦ ⟨i.1, by omega⟩) _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i <;> fin_cases v <;> norm_num [singularQpsHead, singularQpsTail]

/-- Topological invariants of `singularQpsCircuit`: $|\Gamma_I| = 1$, $\mathrm{rank}(\Omega) = 1$,
$b_1(C) = 1$, $g = 1$, and $|\Gamma_C| = 1$. -/
theorem singularQpsCircuit_invariants :
    Fintype.card singularQpsCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (singularQpsCircuit.capIncidenceMatrix ℝ) = 1 ∧
      singularQpsCircuit.capCycleRank = 1 ∧
      singularQpsCircuit.capGenus = 1 ∧
      Fintype.card singularQpsCircuit.capShuntedIslands = 1 := by
  let eCap := finCapEdgeEquivLt (nC := 2) singularQpsTail singularQpsHead (by decide)
    singularQpsGraph_connected
  refine finCircuit_invariants_of_single_islands singularQpsCircuit rfl eCap 0 (fun z ↦ ?_)
    0 (fun z ↦ ?_) (by decide) (by decide)
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := singularQpsCircuit.capSubgraph) (e := 0)
        ⟨(eCap 0).2.2, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := singularQpsCircuit.indSubgraph) (e := 2)
        ⟨(finCircuit_indEdges_iff singularQpsTail singularQpsHead {e : Fin 3 | e.1 < 2}
          singularQpsGraph_connected 2).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩

/-- Capacitive loop voltage constraint $V_Q \sin(2\pi q_1 / (2e)) + q_0 / C = 0$ and shifted form
with $Q = q_0 - q_1$ for `singularQpsCircuit`. -/
theorem singularQpsCircuit_loop_constraint {C V_Q e_charge : ℝ}
    (q : Fin 2 → ℝ) (φ_dot : Fin 2 → ℝ)
    (heom : ∀ e : Fin 2,
      ((finIncidenceMatrix singularQpsTail singularQpsHead).submatrix
        (fun i : Fin 2 ↦ ⟨i.1, by omega⟩) id *ᵥ φ_dot) e =
        ![q 0 / C, V_Q * Real.sin (2 * Real.pi * q 1 / (2 * e_charge))] e) :
    q 0 / C + V_Q * Real.sin (2 * Real.pi * q 1 / (2 * e_charge)) = 0 ∧
      V_Q * Real.sin (2 * Real.pi * q 1 / (2 * e_charge)) + ((q 0 - q 1) + q 1) / C = 0 := by
  let A := finIncidenceMatrix singularQpsTail singularQpsHead
  let capIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1, by omega⟩
  let l : Fin 2 → ℝ := ![1, 1]
  have hl : l ᵥ* (A.submatrix capIdx id) = 0 := by
    ext v; fin_cases v <;> simp [l, A, capIdx, finIncidenceMatrix_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, singularQpsTail, singularQpsHead]
  have hcon := left_null_constraint hl heom
  rw [Fin.sum_univ_two] at hcon
  have h451 : q 0 / C + V_Q * Real.sin (2 * Real.pi * q 1 / (2 * e_charge)) = 0 := by
    simpa [l] using hcon
  refine ⟨h451, ?_⟩
  have hsub : (q 0 - q 1) + q 1 = q 0 := by ring
  rw [hsub]; linarith

/-- Non-injectivity of the branch-charge constraint $q_1 \mapsto V_Q \sin(2\pi q_1 / (2e)) + q_1/C$:
whenever $2\pi C V_Q / (2e) > 1$ (and $e > 0$, $C > 0$), the map fails to be injective and there
exists an admissible $Q$ with distinct solutions $q_1 \neq q_2$ satisfying
$V_Q \sin(2\pi q_i / (2e)) + (Q + q_i) / C = 0$. -/
theorem singularQpsCircuit_not_injective {C V_Q e_charge : ℝ}
    (hC : 0 < C) (he : 0 < e_charge)
    (hcrit : 1 < 2 * Real.pi * C * V_Q / (2 * e_charge)) :
    let F : ℝ → ℝ := fun x ↦ V_Q * Real.sin (2 * Real.pi * x / (2 * e_charge)) + x / C
    (∃ q₁ q₂ : ℝ, q₁ ≠ q₂ ∧ F q₁ = F q₂) ∧
      (∃ Q q₁ q₂ : ℝ, q₁ ≠ q₂ ∧
        V_Q * Real.sin (2 * Real.pi * q₁ / (2 * e_charge)) + (Q + q₁) / C = 0 ∧
        V_Q * Real.sin (2 * Real.pi * q₂ / (2 * e_charge)) + (Q + q₂) / C = 0) := by
  intro F
  have hpi : 0 < Real.pi := Real.pi_pos
  have hVQ : 0 < V_Q := by
    by_contra hle; push Not at hle
    have hnum : 2 * Real.pi * C * V_Q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    have : 2 * Real.pi * C * V_Q / (2 * e_charge) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
    linarith
  have hcont : Continuous F := by fun_prop
  have hderiv_at : ∀ x : ℝ, HasDerivAt F
      (V_Q * Real.cos (2 * Real.pi * x / (2 * e_charge)) * (2 * Real.pi / (2 * e_charge)) +
        1 / C) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y / (2 * e_charge))
        (2 * Real.pi / (2 * e_charge)) x := by
      have harg : (fun y : ℝ ↦ 2 * Real.pi * y / (2 * e_charge)) =
          fun y ↦ (2 * Real.pi / (2 * e_charge)) * y := by funext y; ring
      rw [harg]; simpa using (hasDerivAt_id x).const_mul (2 * Real.pi / (2 * e_charge))
    have h1 := (((Real.hasDerivAt_sin _).comp x hlin).const_mul V_Q).fun_add
      (by simpa [one_div] using (hasDerivAt_id x).div_const C)
    convert h1 using 1
    · funext y; dsimp [F]
    · ring
  have hde_neg : V_Q * Real.cos (2 * Real.pi * e_charge / (2 * e_charge)) *
      (2 * Real.pi / (2 * e_charge)) + 1 / C < 0 := by
    have hpi_eq : 2 * Real.pi * e_charge / (2 * e_charge) = Real.pi := by field_simp
    rw [hpi_eq, Real.cos_pi]
    have hmul : 2 * e_charge < 2 * Real.pi * C * V_Q := (one_lt_div (by positivity)).mp hcrit
    have h1 : 1 / C < V_Q * (2 * Real.pi / (2 * e_charge)) := by
      rw [div_lt_iff₀ hC]; calc
        1 = (2 * e_charge) / (2 * e_charge) := by field_simp
        _ < (2 * Real.pi * C * V_Q) / (2 * e_charge) := div_lt_div_of_pos_right hmul (by positivity)
        _ = V_Q * (2 * Real.pi / (2 * e_charge)) * C := by ring
    linarith
  let g : ℝ → ℝ := fun x ↦
    V_Q * Real.cos (2 * Real.pi * x / (2 * e_charge)) * (2 * Real.pi / (2 * e_charge)) + 1 / C
  have hg_cont : Continuous g := by fun_prop
  have h_open : ∀ᶠ x in nhds e_charge, g x < 0 :=
    hg_cont.continuousAt.eventually (gt_mem_nhds hde_neg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_open
  let x₁ : ℝ := e_charge + min (δ / 2) (e_charge / 2)
  have hx1_gt : e_charge < x₁ := by
    have : 0 < min (δ / 2) (e_charge / 2) := lt_min (by positivity) (by positivity)
    linarith
  have hx1_lt : x₁ < e_charge + δ := by
    have : min (δ / 2) (e_charge / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hmv : ∃ c ∈ Set.Ioo e_charge x₁, deriv F c = (F x₁ - F e_charge) / (x₁ - e_charge) :=
    exists_deriv_eq_slope F hx1_gt hcont.continuousOn
      (fun z _ ↦ (hderiv_at z).differentiableAt.differentiableWithinAt)
  obtain ⟨c, hc_mem, hslope⟩ := hmv
  have hc_dist : dist c e_charge < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    linarith [hc_mem.2]
  have hdc_neg : deriv F c < 0 := by
    rw [(hderiv_at c).deriv]; exact hδ hc_dist
  have hFx1_lt : F x₁ < F e_charge := by
    have hsub : (F x₁ - F e_charge) / (x₁ - e_charge) < 0 := hslope ▸ hdc_neg
    have hden : 0 < x₁ - e_charge := sub_pos.mpr hx1_gt
    by_contra hle; push Not at hle
    have hnn : 0 ≤ (F x₁ - F e_charge) / (x₁ - e_charge) := div_nonneg (sub_nonneg.mpr hle) hden.le
    linarith
  have hFe_pos : F e_charge = e_charge / C := by
    have hpi_eq : 2 * Real.pi * e_charge / (2 * e_charge) = Real.pi := by field_simp
    dsimp [F]; rw [hpi_eq, Real.sin_pi, mul_zero, zero_add]
  let M : ℝ := e_charge + 2 * C * V_Q + e_charge
  have hFM_gt : F e_charge < F M := by
    have hsin_ge : -1 ≤ Real.sin (2 * Real.pi * M / (2 * e_charge)) := Real.neg_one_le_sin _
    have h1 : -V_Q + M / C ≤ F M := by
      dsimp [F]; nlinarith [mul_le_mul_of_nonneg_left hsin_ge hVQ.le]
    have h2 : e_charge / C < -V_Q + M / C := by
      have : -V_Q + M / C - e_charge / C = V_Q + e_charge / C := by dsimp [M]; field_simp; ring
      have hpos : 0 < V_Q + e_charge / C := add_pos hVQ (div_pos he hC)
      linarith
    linarith
  have hx1_lt_M : x₁ < M := by
    have hle : min (δ / 2) (e_charge / 2) ≤ e_charge / 2 := min_le_right _ _
    have hCV : 0 < 2 * C * V_Q := by positivity
    dsimp [x₁, M]; linarith
  have hivt := intermediate_value_Icc hx1_lt_M.le hcont.continuousOn
  have hmem_Icc : F e_charge ∈ Set.Icc (F x₁) (F M) := ⟨hFx1_lt.le, hFM_gt.le⟩
  obtain ⟨q₂, hq2_mem, hFq2⟩ := hivt hmem_Icc
  have hne_eq : e_charge ≠ q₂ := ne_of_lt (lt_of_lt_of_le hx1_gt hq2_mem.1)
  refine ⟨⟨e_charge, q₂, hne_eq, hFq2.symm⟩, -(C * F e_charge), e_charge, q₂, hne_eq, ?_, ?_⟩
  · dsimp [F] at *; field_simp; ring
  · have hFq2' : F q₂ = F e_charge := hFq2
    rw [← hFq2']
    dsimp [F] at *; field_simp; ring

/-- Energy and Lagrangian/Hamiltonian reduction for `singularQpsCircuit` when branch charges
satisfy $q_0 = Q + q_1$ and $Q = q_0 - q_1$. -/
theorem singularQpsCircuit_hamiltonian (C E_Q e_charge L Q q₁ φ₀ φ₁ φ₀_dot φ₁_dot : ℝ) :
    let A := finIncidenceMatrix singularQpsTail singularQpsHead
    let capIdx : Fin 2 → Fin 3 := fun i ↦ ⟨i.1, by omega⟩
    let indIdx : Unit → Fin 3 := fun _ ↦ 2
    let Φ := φ₁ - φ₀
    let H := (Q + q₁) ^ 2 / (2 * C) - E_Q * Real.cos (2 * Real.pi * q₁ / (2 * e_charge)) +
      Φ ^ 2 / (2 * L)
    totalCircuitEnergy A indIdx
        (fun i x ↦ if i = 0 then linearCapEnergy C x else qpsEnergy E_Q e_charge x)
        (fun _ x ↦ linearIndEnergy L x) ![Q + q₁, q₁] ![φ₀, φ₁] = H ∧
      circuitLagrangian A capIdx indIdx
          (fun i x ↦ if i = 0 then linearCapEnergy C x else qpsEnergy E_Q e_charge x)
          (fun _ x ↦ linearIndEnergy L x) ![Q + q₁, q₁] ![φ₀, φ₁] ![φ₀_dot, φ₁_dot] =
        Q * (φ₁_dot - φ₀_dot) - H := by
  intro A capIdx indIdx Φ H
  have hind : (A *ᵥ ![φ₀, φ₁]) 2 = Φ := by
    rw [finIncidenceMatrix_mulVec_eq]; rfl
  have hetot : totalCircuitEnergy A indIdx
      (fun i x ↦ if i = 0 then linearCapEnergy C x else qpsEnergy E_Q e_charge x)
      (fun _ x ↦ linearIndEnergy L x) ![Q + q₁, q₁] ![φ₀, φ₁] = H := by
    rw [totalCircuitEnergy_def, Fintype.sum_unique (ι := Unit), Fin.sum_univ_two]
    simp only [indIdx, hind, Matrix.cons_val_zero, Matrix.cons_val_one,
      linearCapEnergy_def, qpsEnergy_def, linearIndEnergy_def, Φ, H]
    norm_num; ring
  have hkin : (![Q + q₁, q₁] : Fin 2 → ℝ) ⬝ᵥ
      (A.submatrix capIdx id *ᵥ ![φ₀_dot, φ₁_dot]) = Q * (φ₁_dot - φ₀_dot) := by
    rw [dotProduct_submatrix_finIncidenceMatrix_mulVec, Fin.sum_univ_two]
    simp only [capIdx, singularQpsHead, singularQpsTail, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  refine ⟨hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

/-- Tail incidence map for the regularized 3-node, 4-branch QPS circuit:
`e₀ : 0 → 1` ($C$), `e₁ : 2 → 0` (QPS), `e₂ : 0 → 1` ($L$), `e₃ : 2 → 1` ($L_S$). -/
def regularizedQpsTail : Fin 4 → Fin 3 := ![0, 2, 0, 2]

/-- Head incidence map for the regularized QPS circuit. -/
def regularizedQpsHead : Fin 4 → Fin 3 := ![1, 0, 1, 1]

/-- Connectedness of the regularized QPS multigraph. -/
theorem regularizedQpsGraph_connected :
    (finCircuitGraph regularizedQpsTail regularizedQpsHead).Connected := by
  refine connected_finCircuitGraph_of_root _ _ 0 fun z ↦ ?_
  fin_cases z
  · exact Graph.Reachable.refl (Set.mem_univ 0)
  · exact Graph.IsLink.reachable (e := 0) (Or.inl ⟨rfl, rfl⟩)
  · exact (Graph.IsLink.reachable (e := 1) (Or.inl ⟨rfl, rfl⟩)).symm

/-- Three-node, four-branch regularized QPS circuit: capacitive edges `{0, 1}` ($C$ on `0 → 1`,
QPS on `2 → 0`) form a spanning tree (no capacitive loop), while `{2, 3}` are inductive ($L$ on
`0 → 1`, $L_S$ on `2 → 1`). -/
def regularizedQpsCircuit : Circuit (Fin 3) (Fin 4) :=
  finCircuit regularizedQpsTail regularizedQpsHead {e : Fin 4 | e.1 < 2}
    regularizedQpsGraph_connected

/-- `Fintype` instance on vertices of `regularizedQpsCircuit.graph`. -/
instance instFintypeVertexRegularizedQpsCircuit : Fintype V(regularizedQpsCircuit.graph) :=
  inferInstanceAs (Fintype V(finCircuitGraph regularizedQpsTail regularizedQpsHead))

/-- `Fintype` instance on edges of `regularizedQpsCircuit.graph`. -/
instance instFintypeEdgeRegularizedQpsCircuit : Fintype E(regularizedQpsCircuit.graph) :=
  inferInstanceAs (Fintype E(finCircuitGraph regularizedQpsTail regularizedQpsHead))

/-- Capacitive incidence matrix $\Omega = \begin{pmatrix} -1 & 1 & 0 \\ 1 & 0 & -1 \end{pmatrix}$
of `regularizedQpsCircuit`. -/
theorem regularizedQpsCircuit_capIncidenceMatrix :
    (regularizedQpsCircuit.capIncidenceMatrix ℝ).submatrix
        (finCapEdgeEquivLt regularizedQpsTail regularizedQpsHead (by decide)
          regularizedQpsGraph_connected)
        (finCapVertEquiv regularizedQpsTail regularizedQpsHead {e : Fin 4 | e.1 < 2}
          regularizedQpsGraph_connected) =
      !![(-1 : ℝ), 1, 0; 1, 0, -1] := by
  refine finCircuit_capIncidenceMatrix_eq regularizedQpsTail regularizedQpsHead
    {e : Fin 4 | e.1 < 2} regularizedQpsGraph_connected (fun i ↦ ⟨i.1, by omega⟩)
    _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) _ ?_
  intro i v; fin_cases i <;> fin_cases v <;> norm_num [regularizedQpsHead, regularizedQpsTail]

/-- Topological invariants of `regularizedQpsCircuit`: $|\Gamma_I| = 1$,
$\mathrm{rank}(\Omega) = 2$, $b_1(C) = 0$, $g = 0$, and $|\Gamma_C| = 1$. -/
theorem regularizedQpsCircuit_invariants :
    Fintype.card regularizedQpsCircuit.indShuntedIslands = 1 ∧
      Matrix.rank (regularizedQpsCircuit.capIncidenceMatrix ℝ) = 2 ∧
      regularizedQpsCircuit.capCycleRank = 0 ∧
      regularizedQpsCircuit.capGenus = 0 ∧
      Fintype.card regularizedQpsCircuit.capShuntedIslands = 1 := by
  let eCap := finCapEdgeEquivLt (nC := 2) regularizedQpsTail regularizedQpsHead (by decide)
    regularizedQpsGraph_connected
  refine finCircuit_invariants_of_single_islands regularizedQpsCircuit rfl eCap 0 (fun z ↦ ?_)
    1 (fun z ↦ ?_) (by decide) (by decide)
  · fin_cases z
    · exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (G := regularizedQpsCircuit.capSubgraph) (e := 0)
        ⟨(eCap 0).2.2, Or.inl ⟨rfl, rfl⟩⟩
    · exact (Graph.IsLink.reachable (G := regularizedQpsCircuit.capSubgraph) (e := 1)
        ⟨(eCap 1).2.2, Or.inl ⟨rfl, rfl⟩⟩).symm
  · fin_cases z
    · exact (Graph.IsLink.reachable (G := regularizedQpsCircuit.indSubgraph) (e := 2)
        ⟨(finCircuit_indEdges_iff regularizedQpsTail regularizedQpsHead {e : Fin 4 | e.1 < 2}
          regularizedQpsGraph_connected 2).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩).symm
    · exact Graph.Reachable.refl trivial
    · exact (Graph.IsLink.reachable (G := regularizedQpsCircuit.indSubgraph) (e := 3)
        ⟨(finCircuit_indEdges_iff regularizedQpsTail regularizedQpsHead {e : Fin 4 | e.1 < 2}
          regularizedQpsGraph_connected 3).mpr (by decide), Or.inl ⟨rfl, rfl⟩⟩).symm

/-- Analytical 2-mode Hamiltonian and Lagrangian for `regularizedQpsCircuit`:
$H = \frac{Q_0^2}{2C} + \frac{\Phi_0^2}{2L} + \frac{(\Phi_0 + \Phi_1)^2}{2L_S} -
E_Q \cos\!\left(2\pi \frac{Q_1}{2e}\right)$ with $\Phi_0 = \varphi_1 - \varphi_0$ and
$\Phi_1 = \varphi_0 - \varphi_2$ (so $\varphi_1 - \varphi_2 = \Phi_0 + \Phi_1$). -/
theorem regularizedQpsCircuit_hamiltonian (C L L_S E_Q e_charge : ℝ)
    (q : Fin 2 → ℝ) (φ φ_dot : Fin 3 → ℝ) :
    let A := finIncidenceMatrix regularizedQpsTail regularizedQpsHead
    let capIdx : Fin 2 → Fin 4 := fun i ↦ ⟨i.1, by omega⟩
    let indIdx : Fin 2 → Fin 4 := ![2, 3]
    let Q₀ := q 0
    let Q₁ := q 1
    let Φ₀ := φ 1 - φ 0
    let Φ₁ := φ 0 - φ 2
    totalCircuitEnergy A indIdx
        (fun i x ↦ if i = 0 then linearCapEnergy C x else qpsEnergy E_Q e_charge x)
        (fun i x ↦ linearIndEnergy (![L, L_S] i) x) q φ =
      Q₀ ^ 2 / (2 * C) + Φ₀ ^ 2 / (2 * L) + (Φ₀ + Φ₁) ^ 2 / (2 * L_S) -
        E_Q * Real.cos (2 * Real.pi * Q₁ / (2 * e_charge)) ∧
    circuitLagrangian A capIdx indIdx
        (fun i x ↦ if i = 0 then linearCapEnergy C x else qpsEnergy E_Q e_charge x)
        (fun i x ↦ linearIndEnergy (![L, L_S] i) x) q φ φ_dot =
      Q₀ * (φ_dot 1 - φ_dot 0) + Q₁ * (φ_dot 0 - φ_dot 2) -
        (Q₀ ^ 2 / (2 * C) + Φ₀ ^ 2 / (2 * L) + (Φ₀ + Φ₁) ^ 2 / (2 * L_S) -
          E_Q * Real.cos (2 * Real.pi * Q₁ / (2 * e_charge))) := by
  intro A capIdx indIdx Q₀ Q₁ Φ₀ Φ₁
  have hind2 : (A *ᵥ φ) 2 = Φ₀ := by rw [finIncidenceMatrix_mulVec_eq]; rfl
  have hind3 : (A *ᵥ φ) 3 = Φ₀ + Φ₁ := by
    rw [finIncidenceMatrix_mulVec_eq]; dsimp [regularizedQpsHead, regularizedQpsTail, Φ₀, Φ₁]; ring
  have hetot : totalCircuitEnergy A indIdx
      (fun i x ↦ if i = 0 then linearCapEnergy C x else qpsEnergy E_Q e_charge x)
      (fun i x ↦ linearIndEnergy (![L, L_S] i) x) q φ =
      Q₀ ^ 2 / (2 * C) + Φ₀ ^ 2 / (2 * L) + (Φ₀ + Φ₁) ^ 2 / (2 * L_S) -
        E_Q * Real.cos (2 * Real.pi * Q₁ / (2 * e_charge)) := by
    rw [totalCircuitEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [indIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      hind2, hind3, linearCapEnergy_def, qpsEnergy_def, linearIndEnergy_def, Q₀, Q₁]
    norm_num; ring
  have hkin : q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) =
      Q₀ * (φ_dot 1 - φ_dot 0) + Q₁ * (φ_dot 0 - φ_dot 2) := by
    rw [dotProduct_submatrix_finIncidenceMatrix_mulVec, Fin.sum_univ_two]
    simp only [capIdx, regularizedQpsHead, regularizedQpsTail, Q₀, Q₁]; rfl
  refine ⟨hetot, ?_⟩
  rw [circuitLagrangian_def, hetot, hkin]; ring

end Section4_6

end Papers.arxiv_2304_08531
